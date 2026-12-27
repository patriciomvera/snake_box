import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2223214 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1144045712696983726) (lf 286725) (lf 286725)) (node (lf 30239724216359) (lf 3416479) (lf 30239724216359) (lf 30239724216359)) (lf 69823216705567) (lf 14564368585)) (node (node (lf 270353) (lf 8389615675) (lf 270353) (lf 270353)) (node (lf 7315234853) (lf 14362001415) (lf 7315234853) (lf 7315234853)) (lf 47834058006599) (lf 12913288357382577569822)) (node (node (lf 7896026205551489900678) (lf 3490067) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93091568025196665124454420) (lf 138548666662936) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1679437) (lf 130307766132901)) (node (node (lf 86441664369572614550798358) (lf 3178833) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 136901614182553) (lf 16643981376) (lf 136901614182553) (lf 136901614182553)) (lf 48933972254741) (lf 61030076801067))) (node (node (node (lf 565253) (lf 958547) (lf 565253) (lf 565253)) (node (lf 6715398561535624495238) (lf 11274616837) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 4362592317) (lf 104576584825608357357961290)) (node (node (lf 12013723795) (lf 8523800687) (lf 12013723795) (lf 12013723795)) (node (lf 4228243499) (lf 17046757502) (lf 4228243499) (lf 4228243499)) (lf 8486466154191170060422) (lf 14967087321)) (node (node (lf 101715094446217) (lf 3195173) (lf 101715094446217) (lf 101715094446217)) (node (lf 93696104730989123407855654) (lf 139649252048936) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1695823) (lf 131407277777095)) (node (node (lf 10625612834976808796176) (lf 3391835) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 103916399648939) (lf 126458065109076) (lf 103916399648939) (lf 103916399648939)) (lf 990910679573217476) (lf 62129722712109))) (node (node (node (lf 79791760533807327459983364) (lf 8389599349) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160357) (lf 14630469637) (lf 128105521160357) (lf 128105521160357)) (lf 13624729795) (lf 999919527894007962)) (node (node (lf 117108525670547) (lf 8389599297) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416622121) (lf 14362001425) (lf 35737416622121) (lf 35737416622121)) (lf 119311039013063) (lf 6778806307)) (node (node (lf 120407060603027) (lf 3391797) (lf 120407060603027) (lf 120407060603027)) (node (lf 855785096552431766) (lf 12214337590) (lf 855785096552431766) (lf 855785096552431766)) (lf 8781650092566125297862) (lf 62129454243881)) (node (node (lf 15235063971) (lf 3408231) (lf 15235063971) (lf 15235063971)) (node (lf 33539064504349) (lf 128657491050586) (lf 33539064504349) (lf 33539064504349)) (lf 122610110882003) (lf 139104127590605))) (node (node (node (lf 1679517) (lf 8523800631) (lf 1679517) (lf 1679517)) (node (lf 129204227498147) (lf 1187847) (lf 129204227498147) (lf 129204227498147)) (lf 125907571876035) (lf 139103053766813)) (node (node (lf 30238650327059) (lf 3547567) (lf 30238650327059) (lf 30238650327059)) (node (lf 12282405043) (lf 17046683665) (lf 12282405043) (lf 12282405043)) (lf 8560262142083443769480) (lf 8634112179769926238370)) (node (node (lf 10537361557) (lf 3522875) (lf 10537361557) (lf 10537361557)) (node (lf 31339638497305) (lf 119859250413626) (lf 31339638497305) (lf 31339638497305)) (lf 6107586627) (lf 128108608659625)) (node (node (lf 99517145063587) (lf 3391859) (lf 99517145063587) (lf 99517145063587)) (node (lf 1135011022429913260) (lf 15704391786) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 48934106505241) (lf 69826572574799)))) (node (node (node (node (lf 1597573) (lf 7584211053) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 3408255) (lf 56628540203047) (lf 56628540203047)) (lf 140200551866551) (lf 119311307448473)) (node (node (lf 1319057) (lf 8255266907) (lf 1319057) (lf 1319057)) (node (lf 15906218155) (lf 15301927012) (lf 15906218155) (lf 15906218155)) (lf 56630687948871) (lf 14967070879)) (node (node (lf 18143619768329) (lf 3277079) (lf 18143619768329) (lf 18143619768329)) (node (lf 101716973740181) (lf 102265856147496) (lf 101716973740181) (lf 101716973740181)) (lf 7315497029) (lf 1062977070778040484)) (node (node (lf 14966595743) (lf 3391829) (lf 14966595743) (lf 14966595743)) (node (lf 1116994424628641944) (lf 117661166649416) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 102762974726248130400632852) (lf 109412288167125515646877738))) (node (node (node (lf 1613957) (lf 974931) (lf 1613957) (lf 1613957)) (node (lf 8486322024707295297670) (lf 12214255621) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4362575905) (lf 122610379350227)) (node (node (lf 7748434236364146507923) (lf 17114710238) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449600047) (lf 11275477032) (lf 7449600047) (lf 7449600047)) (lf 44535120453701) (lf 14967054497)) (node (node (lf 7969714099905612644488) (lf 3375401) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 93696104730988573316399126) (lf 109963242962996) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 7449862223) (lf 1071984270166999238)) (node (node (lf 725166411895472272) (lf 3342685) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 105015911276699) (lf 138552693194836) (lf 105015911276699) (lf 105015911276699)) (lf 990910679573102740) (lf 68726792478765))) (node (node (node (lf 7379382255801213173892) (lf 8389566565) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118009301034123400) (lf 15435874309) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15235375299) (lf 51133398294557)) (node (node (lf 117110136316053) (lf 3187075) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318457409680) (lf 15301640209) (lf 97318457409680) (lf 97318457409680)) (lf 119310502125705) (lf 7181459523)) (node (node (lf 120409073868947) (lf 3522869) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339772813353) (lf 119858981978166) (lf 31339772813353) (lf 31339772813353)) (lf 12396576851988690042896) (lf 66528037642341)) (node (node (lf 12013887651) (lf 3539303) (lf 12013887651) (lf 12013887651)) (node (lf 35738221977629) (lf 139652607492186) (lf 35738221977629) (lf 35738221977629)) (lf 118211661586583) (lf 1067481769849749676))) (node (node (node (lf 1302673) (lf 2039929) (lf 1302673) (lf 1302673)) (node (lf 129205167055019) (lf 11274616839) (lf 129205167055019) (lf 129205167055019)) (lf 117111747322053) (lf 16980353229)) (node (node (lf 84023517438318590189256710) (lf 3326217) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550856883) (lf 100065759117336) (lf 12550856883) (lf 12550856883)) (lf 58829979639883) (lf 57731139018789)) (node (node (lf 12684894365) (lf 3408193) (lf 12684894365) (lf 12684894365)) (node (lf 66524816023593) (lf 12483166266) (lf 66524816023593) (lf 66524816023593)) (lf 14295916739) (lf 136904835899593)) (node (node (lf 125906229436579) (lf 3539315) (lf 125906229436579) (lf 125906229436579)) (node (lf 1564735) (lf 16643981424) (lf 1564735) (lf 1564735)) (lf 66526426865689) (lf 61030076833839)))) (node (node (node (node (lf 1335443) (lf 62129856716849) (lf 1335443) (lf 1335443)) (node (lf 127004935774371) (lf 1089543) (lf 127004935774371) (lf 127004935774371)) (lf 140200551833759) (lf 16711884953)) (node (node (lf 1812127763) (lf 114852565098911132447113276) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 15704580202) (lf 12684992677) (lf 12684992677)) (lf 118211393167559) (lf 17114587343)) (node (node (lf 84628054252196339615170568) (lf 3490073) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 101716973625493) (lf 117659019165736) (lf 101716973625493) (lf 101716973625493)) (lf 14832738507) (lf 1892455)) (node (node (lf 12819095703) (lf 3539285) (lf 12819095703) (lf 12819095703)) (node (lf 94905178124558541550665770) (lf 128656283091016) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 119311307530437) (lf 1071986469458690218))) (node (node (node (lf 319495) (lf 811091) (lf 319495) (lf 319495)) (node (lf 89464347826477860678582308) (lf 524293) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 5033730115) (lf 122610245066955)) (node (node (lf 46731190509587) (lf 140203706269886) (lf 46731190509587) (lf 46731190509587)) (node (lf 11745452199) (lf 12215001142) (lf 11745452199) (lf 11745452199)) (lf 99135754527527676485877828) (lf 122060556402848)) (node (node (lf 1269787) (lf 3506473) (lf 1269787) (lf 1269787)) (node (lf 105015777091751) (lf 125356405981236) (lf 105015777091751) (lf 105015777091751)) (lf 14966989007) (lf 1071983720075411622)) (node (node (lf 6644080675) (lf 3342691) (lf 6644080675) (lf 6644080675)) (node (lf 855787295844155546) (lf 126458199326806) (lf 855787295844155546) (lf 855787295844155546)) (lf 52232775720983) (lf 68727060930605))) (node (node (node (lf 9887797121271134814212) (lf 7852564533) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831894059) (lf 917509) (lf 58827831894059) (lf 58827831894059)) (lf 55530236715075) (lf 14832853205)) (node (node (lf 7822230218758660702340) (lf 3260675) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3691421747) (lf 15704342545) (lf 3691421747) (lf 3691421747)) (lf 119310502109321) (lf 15772459235)) (node (node (lf 981886983952621714) (lf 3473719) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35737953558553) (lf 12214730806) (lf 35737953558553) (lf 35737953558553)) (lf 941365585509941392) (lf 66527500738601)) (node (node (lf 55528088969251) (lf 3457387) (lf 55528088969251) (lf 55528088969251)) (node (lf 103916399665325) (lf 136354743648356) (lf 103916399665325) (lf 103916399665325)) (lf 972895731106496662) (lf 1957999))) (node (node (node (lf 1433735) (lf 16712007896) (lf 1433735) (lf 1433735)) (node (lf 1053944579064430763) (lf 12214255623) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7822338331541218279556) (lf 9298154428528259072156)) (node (node (lf 118208171548823) (lf 3293453) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550824083) (lf 116558433779736) (lf 12550824083) (lf 12550824083)) (lf 129206375243971) (lf 107598678058756990325784612)) (node (node (lf 14832607389) (lf 3457347) (lf 14832607389) (lf 14832607389)) (node (lf 101717107974297) (lf 13422362688) (lf 101717107974297) (lf 101717107974297)) (lf 14430134419) (lf 1117020816129425608)) (node (node (lf 125906229502117) (lf 3424633) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823350956091) (lf 139654620758136) (lf 69823350956091) (lf 69823350956091)) (lf 136903762043093) (lf 140203773485287)))) (node (node (node (node (lf 1089541) (lf 111225344864161882050265136) (lf 1089541) (lf 1089541)) (node (lf 100617059360931) (lf 1089553) (lf 100617059360931) (lf 100617059360931)) (lf 1144019321196232862) (lf 52233044189211)) (node (node (lf 10403094675) (lf 16980345020) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 16644104312) (lf 1433647) (lf 1433647)) (lf 127008023044291) (lf 140202699612319)) (node (node (lf 101715631349911) (lf 3178785) (lf 101715631349911) (lf 101715631349911)) (node (lf 828761849185206420) (lf 128654135607336) (lf 828761849185206420) (lf 828761849185206420)) (lf 15906513101) (lf 108203214782563847118569510)) (node (node (lf 1318945) (lf 3473751) (lf 1318945) (lf 1318945)) (node (lf 94905178124557991190806554) (lf 139651399532616) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 117112149942421) (lf 1941613))) (node (node (node (lf 1368199) (lf 1859795) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678565896) (lf 14227767301) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 13356277955) (lf 999920078253867210)) (node (node (lf 46732801155093) (lf 8523817073) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452263) (lf 13422362641) (lf 16040452263) (lf 16040452263)) (lf 114912455614661) (lf 1859683)) (node (node (lf 50031738740763) (lf 3244331) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642742935) (lf 136351522422836) (lf 105015642742935) (lf 105015642742935)) (lf 16040714443) (lf 57731273498697)) (node (node (lf 6644129827) (lf 3457381) (lf 6644129827) (lf 6644129827)) (node (lf 35738222026805) (lf 138552827412566) (lf 35738222026805) (lf 35738222026805)) (lf 103367511432038939215151126) (lf 130307900350669))) (node (node (node (lf 1286277) (lf 8121147479) (lf 1286277) (lf 1286277)) (node (lf 96218878664867) (lf 16912449541) (lf 96218878664867) (lf 96218878664867)) (lf 55530505183301) (lf 121510733455565)) (node (node (lf 47830433718291) (lf 3416479) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959873587) (lf 16643981329) (lf 3959873587) (lf 3959873587)) (lf 8560262142083443769540) (lf 15504007363)) (node (node (lf 4093878293) (lf 3391803) (lf 4093878293) (lf 4093878293)) (node (lf 66524279136281) (lf 12482773050) (lf 66524279136281) (lf 66524279136281)) (lf 5704933443) (lf 62129453998121)) (node (node (lf 55528894308389) (lf 3441009) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100906021021) (lf 15435956326) (lf 139100906021021) (lf 139100906021021)) (lf 48934106603593) (lf 62129856929839))) (node (node (node (lf 1695919) (lf 136904768684216) (lf 1695919) (lf 1695919)) (node (lf 3020251173) (lf 1105984) (lf 3020251173) (lf 3020251173)) (lf 8412670172896167501956) (lf 52232909938719)) (node (node (lf 118209782210711) (lf 3244303) (lf 118209782210711) (lf 118209782210711)) (node (lf 93089501971846011145191444) (lf 126454038577176) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 129207314768067) (lf 128108474425541)) (node (node (lf 6375612447) (lf 3408201) (lf 6375612447) (lf 6375612447)) (node (lf 136901614297241) (lf 15301640256) (lf 136901614297241) (lf 136901614297241)) (lf 1744981) (lf 1117020815994978472)) (node (node (lf 8412526040113757855876) (lf 3187075) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 34638576148527) (lf 14564384921) (lf 140203773485231))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1076488969238724782) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628003282983) (lf 3441021) (lf 56628003282983) (lf 56628003282983)) (lf 96114251527134608856825886) (lf 16711885013)) (node (node (lf 401425) (lf 8523833451) (lf 401425) (lf 401425)) (node (lf 90673421238059478307651620) (lf 14362402902) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 56630151028807) (lf 14967070935)) (node (node (lf 7896026205551422750854) (lf 3522835) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93091568025198314593222676) (lf 139648178307096) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 6241755211) (lf 128108474179749)) (node (node (lf 10805829787) (lf 3211601) (lf 10805829787) (lf 10805829787)) (node (lf 833265998702641304) (lf 16912449600) (lf 833265998702641304) (lf 833265998702641304)) (lf 64327135043605) (lf 58830516477995))) (node (node (node (lf 1122437) (lf 958515) (lf 1122437) (lf 1122437)) (node (lf 8486285992611741450374) (lf 11275378728) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738356162593) (lf 104576584825608357357961242)) (node (node (lf 14161207443) (lf 8523735103) (lf 14161207443) (lf 14161207443)) (node (lf 7449468971) (lf 10200743953) (lf 7449468971) (lf 7449468971)) (lf 8486466157489772093574) (lf 14967087313)) (node (node (lf 119309428007061) (lf 3227941) (lf 119309428007061) (lf 119309428007061)) (node (lf 93696104730989123407855638) (lf 100067638165556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 5436465223) (lf 131407277777063)) (node (node (lf 10805829789) (lf 3440987) (lf 10805829789) (lf 10805829789)) (node (lf 103916399648923) (lf 128657088397396) (lf 103916399648923) (lf 103916399648923)) (lf 990910679573217428) (lf 68726792478821))) (node (node (node (lf 79791760605864921497911300) (lf 8121131109) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6789194545579406164104) (lf 14630821978) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14161600707) (lf 1810525)) (node (node (lf 117110136283283) (lf 8389533761) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737416605737) (lf 14362484822) (lf 35737416605737) (lf 35737416605737)) (lf 128107132035271) (lf 7181492323)) (node (node (lf 120409073885339) (lf 3424565) (lf 120409073885339) (lf 120409073885339)) (node (lf 855784546461073558) (lf 109963377180726) (lf 855784546461073558) (lf 855784546461073558)) (lf 1712209) (lf 66527500755017)) (node (node (lf 11476983971) (lf 3424615) (lf 11476983971) (lf 11476983971)) (node (lf 68723570860085) (lf 14630649946) (lf 68723570860085) (lf 68723570860085)) (lf 119311441748167) (lf 139104127590573))) (node (node (node (lf 1679533) (lf 7986798679) (lf 1679533) (lf 1679533)) (node (lf 129205167038635) (lf 1105937) (lf 129205167038635) (lf 129205167038635)) (lf 117111747289283) (lf 14832804045)) (node (node (lf 47830836371475) (lf 3383707) (lf 47830836371475) (lf 47830836371475)) (node (lf 12550840499) (lf 17046839422) (lf 12550840499) (lf 12550840499)) (lf 8560262142083443753096) (lf 1876069)) (node (node (lf 12684861595) (lf 3178813) (lf 12684861595) (lf 12684861595)) (node (lf 66524279119913) (lf 125356808634426) (lf 66524279119913) (lf 66524279119913)) (lf 6107586579) (lf 136904835915977)) (node (node (lf 125905424130211) (lf 3424627) (lf 125905424130211) (lf 125905424130211)) (node (lf 1135011022429913244) (lf 136355146301546) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 66526426882073) (lf 69826572574767)))) (node (node (node (node (lf 1204359) (lf 62129856946257) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 3441023) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200551866543) (lf 136903762026649)) (node (node (lf 1450129) (lf 8255266875) (lf 1450129) (lf 1450129)) (node (lf 11879686309) (lf 15435874311) (lf 11879686309) (lf 11879686309)) (lf 98530627489893313900199942) (lf 14967038159)) (node (node (lf 48932092846103) (lf 3375385) (lf 48932092846103) (lf 48932092846103)) (node (lf 103915996995733) (lf 11274813480) (lf 103915996995733) (lf 103915996995733)) (lf 7315628109) (lf 1044961022799544484)) (node (node (lf 10671579287) (lf 3424597) (lf 10671579287) (lf 10671579287)) (node (lf 1116994424494424216) (lf 119860189937736) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 102762974708232082422267924) (lf 131407546245347))) (node (node (node (lf 1105927) (lf 974899) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 12214902838) (lf 1384489) (lf 1384489)) (lf 96716463925156082222497824) (lf 122610379350219)) (node (node (lf 1220629) (lf 17114710206) (lf 1220629) (lf 1220629)) (node (lf 11879702695) (lf 12080021521) (lf 11879702695) (lf 11879702695)) (lf 57729259987013) (lf 14966988961)) (node (node (lf 7969822186296669536392) (lf 3408169) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015777091763) (lf 116560312827956) (lf 105015777091763) (lf 105015777091763)) (lf 100949364644900102929465414) (lf 1071984270166999206)) (node (node (lf 1335331) (lf 3318163) (lf 1335331) (lf 1335331)) (node (lf 105015911211163) (lf 139652204838996) (lf 105015911211163) (lf 105015911211163)) (lf 1761367) (lf 68727060930661))) (node (node (node (lf 7379454313395251101828) (lf 8389566549) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034107016) (lf 15436128358) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8338874188302428700867) (lf 68725718556749)) (node (node (lf 117110136348821) (lf 3195139) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318457376912) (lf 15302008932) (lf 97318457376912) (lf 97318457376912)) (lf 119311039013061) (lf 7181459491)) (node (node (lf 837756402579759250) (lf 3359031) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339772813337) (lf 125356540198966) (lf 31339772813337) (lf 31339772813337)) (lf 12396716465226540220432) (lf 62129454227529)) (node (node (lf 8338730055520019054755) (lf 3359083) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723839311925) (lf 126459138850916) (lf 68723839311925) (lf 68723839311925)) (lf 122609976533143) (lf 1135037413930401964))) (node (node (node (lf 1433745) (lf 8120901689) (lf 1433745) (lf 1433745)) (node (lf 129205167022243) (lf 11275395112) (lf 129205167022243) (lf 129205167022243)) (lf 125907840344261) (lf 16980353181)) (node (node (lf 100615582834835) (lf 3178765) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282388643) (lf 102264782405656) (lf 12282388643) (lf 12282388643)) (lf 58829979607107) (lf 107598678076773038304280644)) (node (node (lf 14832378013) (lf 3440961) (lf 14832378013) (lf 14832378013)) (node (lf 66524816023577) (lf 136351925076026) (lf 66524816023577) (lf 66524816023577)) (lf 14295916691) (lf 136904835899561)) (node (node (lf 99517413531813) (lf 3252619) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738356244535) (lf 16912449648) (lf 35738356244535) (lf 35738356244535)) (lf 66526426767385) (lf 69826438324303)))) (node (node (node (node (lf 1597587) (lf 7584194641) (lf 1597587) (lf 1597587)) (node (lf 100617059377319) (lf 1106053) (lf 100617059377319) (lf 100617059377319)) (lf 860289795624386718) (lf 136903761928345)) (node (node (lf 3422740499) (lf 139104127525053) (lf 3422740499) (lf 3422740499)) (node (lf 15906218149) (lf 917511) (lf 15906218149) (lf 15906218149)) (lf 127007486189767) (lf 17114587295)) (node (node (lf 84628054252200188107210760) (lf 3522841) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103915996881045) (lf 119858042454056) (lf 103915996881045) (lf 103915996881045)) (lf 15906480331) (lf 108203214782563847118798918)) (node (node (lf 14966579351) (lf 3359063) (lf 14966579351) (lf 14966579351)) (node (lf 94905178124558541550665754) (lf 13422690376) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 119311307530389) (lf 1071986469458493610))) (node (node (node (lf 581639) (lf 811059) (lf 581639) (lf 581639)) (node (lf 89464347790445215167578120) (lf 1089600) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 5570601027) (lf 122610245066907)) (node (node (lf 46732801122323) (lf 8523849849) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226795) (lf 12483436602) (lf 12819226795) (lf 12819226795)) (lf 99135754527523827993837576) (lf 122060556337312)) (node (node (lf 50029859676187) (lf 3522857) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015777091735) (lf 126455917625396) (lf 105015777091735) (lf 105015777091735)) (lf 16040730831) (lf 1908841)) (node (node (lf 2886000675) (lf 3375461) (lf 2886000675) (lf 2886000675)) (node (lf 846779546229620890) (lf 128657222615126) (lf 846779546229620890) (lf 846779546229620890)) (lf 47834326425623) (lf 110016824881924623630434348))) (node (node (node (lf 1286289) (lf 7852433461) (lf 1286289) (lf 1286289)) (node (lf 58827831861283) (lf 1089648) (lf 58827831861283) (lf 58827831861283)) (lf 46734412128323) (lf 14832853197)) (node (node (lf 7822230220957683957892) (lf 3293443) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959857203) (lf 15704662122) (lf 3959857203) (lf 3959857203)) (lf 128106595131529) (lf 15369789635)) (node (node (lf 1286173) (lf 3506487) (lf 1286173) (lf 1286173)) (node (lf 66524816023607) (lf 136351656640566) (lf 66524816023607) (lf 66524816023607)) (lf 1728595) (lf 57731139051561)) (node (node (lf 55528894275619) (lf 3342701) (lf 55528894275619) (lf 55528894275619)) (node (lf 103916399665309) (lf 138553766936676) (lf 103916399665309) (lf 103916399665309)) (lf 999917878962077846) (lf 62129856929895))) (node (node (node (lf 1695879) (lf 16712007864) (lf 1695879) (lf 1695879)) (node (lf 1053944579064422562) (lf 12214919222) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8412634141899923931268) (lf 1826911)) (node (node (lf 118209782161559) (lf 3326221) (lf 118209782161559) (lf 118209782161559)) (node (lf 6863008549520194945170) (lf 117657945423896) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 129207314784459) (lf 107598678076771388835266596)) (node (node (lf 8117414157133615939732) (lf 3211591) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136901614297269) (lf 14227767360) (lf 136901614297269) (lf 136901614297269)) (lf 14698569923) (lf 1117020816129425576)) (node (node (lf 6641602578041397330052) (lf 3449251) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738356211759) (lf 139654889193596) (lf 35738356211759) (lf 35738356211759)) (lf 119311441764505) (lf 131407411994831)))) (node (node (node (node (lf 73733) (lf 974965) (lf 73733) (lf 73733)) (node (lf 127005338427555) (lf 1187973) (lf 127005338427555) (lf 127005338427555)) (lf 1144019320927797406) (lf 51133398212635)) (node (node (lf 12013707411) (lf 139104060407996) (lf 12013707411) (lf 12013707411)) (node (lf 3288719403) (lf 16912449543) (lf 3288719403) (lf 3288719403)) (lf 127008023109831) (lf 140202699579599)) (node (node (lf 101715094462601) (lf 3211553) (lf 101715094462601) (lf 101715094462601)) (node (lf 846776247694688404) (lf 11275206696) (lf 846776247694688404) (lf 846776247694688404)) (lf 14832738501) (lf 131407277777123)) (node (node (lf 35736342749209) (lf 3490135) (lf 35736342749209) (lf 35736342749209)) (node (lf 105016045559987) (lf 117661971955796) (lf 105016045559987) (lf 105016045559987)) (lf 121510599237829) (lf 62129722712165))) (node (node (node (lf 1630343) (lf 1859763) (lf 1630343) (lf 1630343)) (node (lf 101716168335525) (lf 14228168788) (lf 101716168335525) (lf 101716168335525)) (lf 13624713411) (lf 999920078253867162)) (node (node (lf 46732801187861) (lf 8523817025) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040583343) (lf 13422960712) (lf 16040583343) (lf 16040583343)) (lf 119310502125765) (lf 6913040483)) (node (node (lf 50031738707987) (lf 3309867) (lf 50031738707987) (lf 50031738707987)) (node (lf 855785096552530086) (lf 138550545711156) (lf 855785096552530086) (lf 855785096552530086)) (lf 14966972615) (lf 57731273498665)) (node (node (lf 11208532131) (lf 3506533) (lf 11208532131) (lf 11208532131)) (node (lf 35738222026797) (lf 139652339056726) (lf 35738222026797) (lf 35738222026797)) (lf 103367511405016791359471638) (lf 130307900350637))) (node (node (node (lf 1417349) (lf 8121147447) (lf 1417349) (lf 1417349)) (node (lf 102816082665643) (lf 16912523388) (lf 102816082665643) (lf 102816082665643)) (lf 55531042054213) (lf 139103053766869)) (node (node (lf 30238650343447) (lf 3449251) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691405347) (lf 16644186232) (lf 3691405347) (lf 3691405347)) (lf 7969930299079227113608) (lf 15504007331)) (node (node (lf 6241361941) (lf 3440955) (lf 6241361941) (lf 6241361941)) (node (lf 35737953542185) (lf 109963645616186) (lf 35737953542185) (lf 35737953542185)) (lf 6107619411) (lf 66527500509225)) (node (node (lf 55528894341157) (lf 3457393) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100905971885) (lf 136354877866086) (lf 139100905971885) (lf 139100905971885)) (lf 66526426882133) (lf 69826572574823))) (node (node (node (lf 927837191354318982) (lf 8523849851) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009387) (lf 13422878792) (lf 4094009387) (lf 4094009387)) (lf 1630279) (lf 69825364451407)) (node (node (lf 6715326495144419672198) (lf 3260687) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93091568025198314593337380) (lf 128653061865496) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 981897982156300482) (lf 128108474425509)) (node (node (lf 2080595991) (lf 3457353) (lf 2080595991) (lf 2080595991)) (node (lf 101716973658265) (lf 15435874368) (lf 101716973658265) (lf 101716973658265)) (lf 46734814781461) (lf 1925227)) (node (node (lf 1368103) (lf 3219847) (lf 1368103) (lf 1368103)) (lf 34638576148511) (lf 136903762043081) (lf 140203773452495))))) (node (node (node (node (node (lf 1204357) (lf 1144045712696787118) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 3359103) (lf 56628540153895) (lf 56628540153895)) (lf 105015911309487) (lf 14564368537)) (node (node (lf 663569) (lf 8523833435) (lf 663569) (lf 663569)) (node (lf 11611234469) (lf 14630838362) (lf 11611234469) (lf 11611234469)) (lf 56630687899719) (lf 14967070927)) (node (node (lf 1253401) (lf 3178773) (lf 1253401) (lf 1253401)) (node (lf 103916265447603) (lf 98967321215016) (lf 103916265447603) (lf 103916265447603)) (lf 5436448837) (lf 130307497435301)) (node (node (lf 10805829783) (lf 3342673) (lf 10805829783) (lf 10805829783)) (node (lf 1116994424628740264) (lf 17046683712) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 102762974726248130400632900) (lf 109412288176133265261609034))) (node (node (node (lf 1220741) (lf 1007735) (lf 1220741) (lf 1220741)) (node (lf 8486322021408760414342) (lf 12080021509) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 4362592305) (lf 104576584816600607743361050)) (node (node (lf 12013756563) (lf 115457101795695841518534718) (lf 12013756563) (lf 12013756563)) (node (lf 4228243495) (lf 10201735192) (lf 4228243495) (lf 4228243495)) (lf 8486466157489704943750) (lf 14967087265)) (node (node (lf 101715631349897) (lf 3162407) (lf 101715631349897) (lf 101715631349897)) (node (lf 93696104703966975552176150) (lf 102266661453876) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 6375989319) (lf 128108608413863)) (node (node (lf 10805829785) (lf 3473755) (lf 10805829785) (lf 10805829785)) (node (lf 103916399583387) (lf 14227996756) (lf 103916399583387) (lf 103916399583387)) (lf 972894631594852500) (lf 59930565189709))) (node (node (node (lf 110512261243017) (lf 8121131093) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560081976655523119240) (lf 15301640197) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15235342531) (lf 51133398294605)) (node (node (lf 99516339658901) (lf 8121098305) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446957) (lf 14630469649) (lf 62126769446957) (lf 62126769446957)) (lf 114912455614601) (lf 6913024067)) (node (node (lf 102815008776339) (lf 3473717) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515577) (lf 116560447045686) (lf 1515577) (lf 1515577)) (lf 62127843434569) (lf 66527500754985)) (node (node (lf 12013854883) (lf 3457383) (lf 12013854883) (lf 12013854883)) (node (lf 68723570860077) (lf 136354072559706) (lf 68723570860077) (lf 68723570860077)) (lf 122609976631495) (lf 1135037413930598604))) (node (node (node (lf 918828892453732484) (lf 7986798647) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102816082649251) (lf 1187975) (lf 102816082649251) (lf 102816082649251)) (lf 125907840311491) (lf 16980353237)) (node (node (lf 47832446984211) (lf 3211529) (lf 47832446984211) (lf 47832446984211)) (node (lf 12148170915) (lf 92369177608216) (lf 12148170915) (lf 12148170915)) (lf 1663051) (lf 59930430971973)) (node (node (lf 14832345243) (lf 3277119) (lf 14832345243) (lf 14832345243)) (node (lf 66524279119897) (lf 126456320278586) (lf 66524279119897) (lf 66524279119897)) (lf 14430150867) (lf 136904835915945)) (node (node (lf 99517413499043) (lf 3473779) (lf 99517413499043) (lf 99517413499043)) (node (lf 1135011022429847708) (lf 138554169589866) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 66526426865737) (lf 69826438324327)))) (node (node (node (node (lf 1335431) (lf 7584211025) (lf 1335431) (lf 1335431)) (node (lf 96218610196643) (lf 57349) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866527) (lf 16711885001)) (node (node (lf 1712273) (lf 8255135803) (lf 1712273) (lf 1712273)) (node (lf 12685025453) (lf 15436144742) (lf 12685025453) (lf 12685025453)) (lf 98531217785703672605851654) (lf 17114587351)) (node (node (lf 48930482233353) (lf 3408153) (lf 48930482233353) (lf 48930482233353)) (node (lf 103916265447589) (lf 109962437656616) (lf 103916265447589) (lf 103916265447589)) (lf 14027432139) (lf 1062975421309026468)) (node (node (lf 12819095707) (lf 3473749) (lf 12819095707) (lf 12819095707)) (node (lf 1531963) (lf 125357748158536) (lf 1531963) (lf 1531963)) (lf 102762974726246480931749908) (lf 131407546245323))) (node (node (node (lf 73735) (lf 1007715) (lf 73735) (lf 73735)) (node (lf 22542605918217) (lf 12482723845) (lf 22542605918217) (lf 22542605918217)) (lf 1597507) (lf 121510733439179)) (node (node (lf 29138736029715) (lf 17114579134) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819243183) (lf 12080783412) (lf 12819243183) (lf 12819243183)) (lf 40136939708425) (lf 122060556402896)) (node (node (lf 7969822190145161576584) (lf 3424553) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101717107957927) (lf 117659824472116) (lf 101717107957927) (lf 101717107957927)) (lf 14027448523) (lf 1044962122311188646)) (node (node (lf 2617548835) (lf 3342687) (lf 2617548835) (lf 2617548835)) (node (lf 855787295844221098) (lf 119861129461846) (lf 855787295844221098) (lf 855787295844221098)) (lf 48934106587159) (lf 62129722662989))) (node (node (node (lf 368669) (lf 8389566517) (lf 368669) (lf 368669)) (node (lf 1400875) (lf 15704342533) (lf 1400875) (lf 1400875)) (lf 1613893) (lf 68725718556701)) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 97318323159184) (lf 15435874321) (lf 97318323159184) (lf 97318323159184)) (lf 128107132035269) (lf 106993846205060452603936802)) (node (node (lf 981871590655615122) (lf 3408183) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279136309) (lf 126456051843126) (lf 66524279136309) (lf 66524279136309)) (lf 14027448521) (lf 62129454227497)) (node (node (lf 1351717) (lf 3391851) (lf 1351717) (lf 1351717)) (node (lf 68723839311917) (lf 128658162139236) (lf 68723839311917) (lf 68723839311917)) (lf 999917878962176198) (lf 9298226494919463764140))) (node (node (node (lf 1695889) (lf 113643491687329514818043960) (lf 1695889) (lf 1695889)) (node (lf 837765199746654370) (lf 12080021511) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377215173) (lf 139103053717709)) (node (node (lf 118207768879251) (lf 3195149) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282388627) (lf 10201071640) (lf 12282388627) (lf 12282388627)) (lf 120410416455883) (lf 107598678076773038304280612)) (node (node (lf 12684861589) (lf 3522881) (lf 12684861589) (lf 12684861589)) (node (lf 66524279021593) (lf 138550948364346) (lf 66524279021593) (lf 66524279021593)) (lf 14698602707) (lf 128108474212521)) (node (node (lf 125905692598437) (lf 3375481) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356244527) (lf 17046683760) (lf 35738356244527) (lf 35738356244527)) (lf 14564384981) (lf 69826438324271)))) (node (node (node (node (lf 1597603) (lf 7584194609) (lf 1597603) (lf 1597603)) (node (lf 127005338443943) (lf 139269) (lf 127005338443943) (lf 127005338443943)) (lf 1144019321196298414) (lf 1794139)) (node (node (lf 82814444134824463330082835) (lf 16980476124) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906349229) (lf 1106032) (lf 15906349229) (lf 15906349229)) (lf 127008023060679) (lf 140202699612375)) (node (node (lf 84628054252200188107194376) (lf 3408159) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 846777897163571364) (lf 125355600674856) (lf 846777897163571364) (lf 846777897163571364)) (lf 14027432133) (lf 108203214782563847118798886)) (node (node (lf 14966841503) (lf 3408215) (lf 14966841503) (lf 14966841503)) (node (lf 94905178124558541550600218) (lf 136352864600136) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 121510330785989) (lf 1062978719843958954))) (node (node (node (lf 1122439) (lf 679987) (lf 1122439) (lf 1122439)) (node (lf 89464347826474012186542088) (lf 13422362629) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 6644359235) (lf 122610245001371)) (node (node (lf 29139004497941) (lf 8523849841) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452267) (lf 524305) (lf 16040452267) (lf 16040452267)) (lf 99135754527527676485877768) (lf 122060287901856)) (node (node (lf 32437539397651) (lf 3162411) (lf 32437539397651) (lf 32437539397651)) (node (lf 101717107859607) (lf 128654940913716) (lf 101717107859607) (lf 101717107859607)) (lf 13893198023) (lf 62129454243941)) (node (node (lf 3422871587) (lf 3391845) (lf 3422871587) (lf 3422871587)) (node (lf 855786745484361882) (lf 14362214486) (lf 855786745484361882) (lf 855786745484361882)) (lf 65426780905495) (lf 110016824881924623227781164))) (node (node (node (lf 1417361) (lf 8523817079) (lf 1417361) (lf 1417361)) (node (lf 10994520702001000833058) (lf 16643981317) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042021443) (lf 16980353243)) (node (node (lf 7822230220957885309060) (lf 3326211) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3557187619) (lf 917521) (lf 3557187619) (lf 3557187619)) (lf 128107668971721) (lf 15369789603)) (node (node (lf 2214830107) (lf 3522871) (lf 2214830107) (lf 2214830107)) (node (lf 31339772715033) (lf 138550679928886) (lf 31339772715033) (lf 31339772715033)) (lf 5839167571) (lf 66528037642313)) (node (node (lf 29140078370853) (lf 3285391) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100906021045) (lf 139653278580836) (lf 139100906021045) (lf 139100906021045)) (lf 999917328870719638) (lf 69826572574827))) (node (node (node (lf 1433759) (lf 16711876792) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 12483354682) (lf 1417261) (lf 1417261)) (lf 8412670170696942895236) (lf 52232909938767)) (node (node (lf 100615985488019) (lf 3162383) (lf 100615985488019) (lf 100615985488019)) (node (lf 1482805) (lf 119856968712216) (lf 1482805) (lf 1482805)) (lf 120410416439491) (lf 107598678076773038304034852)) (node (node (lf 1302559) (lf 3342663) (lf 1302559) (lf 1302559)) (node (lf 101717107875993) (lf 14362001472) (lf 101717107875993) (lf 101717107875993)) (lf 14698569875) (lf 1049465172316979368)) (node (node (lf 8412490009117514285188) (lf 3473785) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356211743) (lf 14564384969) (lf 131407411994799)))) (node (node (node (node (lf 172037) (lf 1007733) (lf 172037) (lf 172037)) (node (lf 127005875298467) (lf 10200743941) (lf 127005875298467) (lf 127005875298467)) (lf 35738356260913) (lf 52232909905995)) (node (node (lf 14161191059) (lf 139104060407996) (lf 14161191059) (lf 14161191059)) (node (lf 7449485359) (lf 16912539772) (lf 7449485359) (lf 7449485359)) (lf 7896134315035445444742) (lf 140202699579551)) (node (node (lf 88520954912905) (lf 3244321) (lf 88520954912905) (lf 88520954912905)) (node (lf 846777897163456660) (lf 136350717116456) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906480325) (lf 128108608643271)) (node (node (lf 35736342732825) (lf 3539287) (lf 35736342732825) (lf 35736342732825)) (node (lf 105016045559979) (lf 119860995244116) (lf 105016045559979) (lf 105016045559979)) (lf 119311307415701) (lf 68727060930667))) (node (node (node (lf 1122313) (lf 1728691) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 14362001413) (lf 128104447402149) (lf 128104447402149)) (lf 14161584323) (lf 999920078253801626)) (node (node (lf 83418980840616371454885892) (lf 8523751489) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8781505959783715651750) (lf 14227767313) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128106595147973) (lf 7181475939)) (node (node (lf 120407194837147) (lf 3457325) (lf 120407194837147) (lf 120407194837147)) (node (lf 855785096552530070) (lf 139650057355316) (lf 855785096552530070) (lf 855785096552530070)) (lf 16040714439) (lf 66528037642343)) (node (node (lf 11476967587) (lf 3539301) (lf 11476967587) (lf 11476967587)) (node (lf 35738222026781) (lf 125358956118106) (lf 35738222026781) (lf 35738222026781)) (lf 103367511432038939215052822) (lf 139104127639757))) (node (node (node (lf 1679493) (lf 8523800679) (lf 1679493) (lf 1679493)) (node (lf 129204361732267) (lf 17046683653) (lf 129204361732267) (lf 129204361732267)) (lf 55531042086981) (lf 121510733455517)) (node (node (lf 47830836387863) (lf 3482023) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959840803) (lf 16912449553) (lf 3959840803) (lf 3959840803)) (lf 8560226109437932765320) (lf 15772442819)) (node (node (lf 6241624093) (lf 3473723) (lf 6241624093) (lf 6241624093)) (node (lf 35737953542169) (lf 116560715481146) (lf 35737953542169) (lf 35737953542169)) (lf 5839151171) (lf 136904835916005)) (node (node (lf 88253503491431971867082756) (lf 3482023) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100905971869) (lf 138553901154406) (lf 139100905971869) (lf 139100905971869)) (lf 48934106603545) (lf 62129856897103))) (node (node (node (lf 1187857) (lf 8389615723) (lf 1187857) (lf 1187857)) (node (lf 3288703013) (lf 14227767303) (lf 3288703013) (lf 3288703013)) (lf 47833655337027) (lf 69825364451359)) (node (node (lf 7895918115861830975622) (lf 3293455) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93091568025198314593337364) (lf 10201464856) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1053955576194228418) (lf 130307497681093)) (node (node (lf 4228112407) (lf 3490121) (lf 4228112407) (lf 4228112407)) (node (lf 136901614280873) (lf 15704342592) (lf 136901614280873) (lf 136901614280873)) (lf 51133264076869) (lf 59930565173323)) (node (node (lf 30239321546787) (lf 3375485) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705591) (lf 119311441666201) (lf 140203773452463))))) (node (node (node (node (node (lf 1335429) (lf 1144045712428351662) (lf 1335429) (lf 1335429)) (node (lf 56628540137507) (lf 3383707) (lf 56628540137507) (lf 56628540137507)) (lf 105015911309471) (lf 136903762026697)) (node (node (lf 1187977) (lf 8523833403) (lf 1187977) (lf 1187977)) (node (lf 12684992683) (lf 15301640199) (lf 12684992683) (lf 12684992683)) (lf 56630687883331) (lf 17114587355)) (node (node (lf 13745439023113) (lf 3227927) (lf 13745439023113) (lf 13745439023113)) (node (lf 101716973740197) (lf 100066832859176) (lf 101716973740197) (lf 101716973740197)) (lf 6241755205) (lf 1062977070778040516)) (node (node (lf 12819112095) (lf 3375445) (lf 12819112095) (lf 12819112095)) (node (lf 1116994424628740248) (lf 116561655005256) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 102762089264516544363790356) (lf 109412288176133265261609002))) (node (node (node (lf 1351813) (lf 974947) (lf 1351813) (lf 1351813)) (node (lf 8486322024707362447494) (lf 12080685108) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 4362592289) (lf 104576584825607806998102042)) (node (node (lf 14161240211) (lf 140203773386943) (lf 14161240211) (lf 14161240211)) (node (lf 7449468967) (lf 11274616849) (lf 7449468967) (lf 7449468967)) (lf 1646665) (lf 14967054545)) (node (node (lf 6789122479188201341064) (lf 3227943) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 93696104730989123407757334) (lf 12080119860) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7449731143) (lf 131407143297191)) (node (node (lf 10805813401) (lf 3490139) (lf 10805813401) (lf 10805813401)) (node (lf 105015911276715) (lf 136353669906516) (lf 105015911276715) (lf 105015911276715)) (lf 990909030104334484) (lf 59930565189677))) (node (node (node (lf 6198790635083801870468) (lf 8121131061) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118005452542083208) (lf 15301910628) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14161633475) (lf 68725718605909)) (node (node (lf 117108525703317) (lf 3162371) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446953) (lf 14630920282) (lf 62126769446953) (lf 62126769446953)) (lf 128107668906183) (lf 6913024035)) (node (node (lf 120409073901723) (lf 3506485) (lf 120409073901723) (lf 120409073901723)) (node (lf 35737953558581) (lf 117659958689846) (lf 35737953558581) (lf 35737953558581)) (lf 62127843418185) (lf 57731273269289)) (node (node (lf 15235080355) (lf 3506535) (lf 15235080355) (lf 15235080355)) (node (lf 35738221977645) (lf 138553095848026) (lf 35738221977645) (lf 35738221977645)) (lf 122609976631447) (lf 1135037413930598572))) (node (node (node (lf 9961593105864873607174) (lf 7986667575) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361715875) (lf 10201653272) (lf 129204361715875) (lf 129204361715875)) (lf 125908377182403) (lf 14832803997)) (node (node (lf 47832447049751) (lf 3227913) (lf 47832447049751) (lf 47832447049751)) (node (lf 12148170899) (lf 98966247473176) (lf 12148170899) (lf 12148170899)) (lf 58829979623499) (lf 59930430971941)) (node (node (lf 10805813397) (lf 3350935) (lf 10805813397) (lf 10805813397)) (node (lf 35737953443865) (lf 128655343566906) (lf 35737953443865) (lf 35737953443865)) (lf 14698586323) (lf 128108608430249)) (node (node (lf 125905692565667) (lf 3506547) (lf 125905692565667) (lf 125905692565667)) (node (lf 1135011022027194524) (lf 139653681234026) (lf 1135011022027194524) (lf 1135011022027194524)) (lf 48933972287513) (lf 61030076833871)))) (node (node (node (node (lf 1597575) (lf 7584210993) (lf 1597575) (lf 1597575)) (node (lf 100616656707747) (lf 1105925) (lf 100616656707747) (lf 100616656707747)) (lf 140200551833775) (lf 14564270233)) (node (node (lf 1204243) (lf 2072701) (lf 1204243) (lf 1204243)) (node (lf 15906250925) (lf 15704342535) (lf 15906250925) (lf 15906250925)) (lf 127007083520195) (lf 14967038111)) (node (node (lf 84628054252200188107210772) (lf 3473689) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103916265447573) (lf 116559507521576) (lf 103916265447573) (lf 103916265447573)) (lf 13758980293) (lf 1062977070777794724)) (node (node (lf 14966579355) (lf 3490133) (lf 14966579355) (lf 14966579355)) (node (lf 94902964506261946789871642) (lf 126457259802696) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 102762974726248130400518164) (lf 1071986469458690250))) (node (node (node (lf 188423) (lf 1007667) (lf 188423) (lf 188423)) (node (lf 26940786647049) (lf 12483338298) (lf 26940786647049) (lf 26940786647049)) (lf 4765294659) (lf 121510733439131)) (node (node (lf 46730922074131) (lf 140203706269886) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040468655) (lf 12214255633) (lf 16040468655) (lf 16040468655)) (lf 48933703852041) (lf 999920078052524192)) (node (node (lf 7969822190145161560200) (lf 3457321) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101717107957911) (lf 119858847760436) (lf 101717107957911) (lf 101717107957911)) (lf 14027448519) (lf 1071984270166769830)) (node (node (lf 2885984291) (lf 3514795) (lf 2885984291) (lf 2885984291)) (node (lf 855787295844221082) (lf 125358687682646) (lf 855787295844221082) (lf 855787295844221082)) (lf 52232775721031) (lf 62129722662957))) (node (node (node (lf 630829) (lf 7852564565) (lf 630829) (lf 630829)) (node (lf 58827831877675) (lf 15704563818) (lf 58827831877675) (lf 58827831877675)) (lf 46734143692867) (lf 12839492372788972978204)) (node (node (lf 7822122132367603810436) (lf 3227907) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466419) (lf 15436226662) (lf 1466419) (lf 1466419)) (lf 128107668906181) (lf 15504023779)) (node (node (lf 981886983952629915) (lf 3424567) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35737953558569) (lf 128655075131446) (lf 35737953558569) (lf 35737953558569)) (lf 14027432137) (lf 66527500738633)) (node (node (lf 29139809902627) (lf 3441003) (lf 29139809902627) (lf 29139809902627)) (node (lf 95509714830349899919622172) (lf 15301738596) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 999917878962176150) (lf 1135037413527748780))) (node (node (node (lf 1302663) (lf 136904835801273) (lf 1302663) (lf 1302663)) (node (lf 1053937981860438178) (lf 12080701492) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377247941) (lf 139103053717661)) (node (node (lf 100615985504407) (lf 3244301) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550824099) (lf 109961363914776) (lf 12550824099) (lf 12550824099)) (lf 120410282221763) (lf 107598382910851810972958756)) (node (node (lf 14832345237) (lf 3547567) (lf 14832345237) (lf 14832345237)) (node (lf 101717107974313) (lf 139650460008506) (lf 101717107974313) (lf 101717107974313)) (lf 14430134467) (lf 136904835670185)) (node (node (lf 125906229469349) (lf 3408249) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738356244511) (lf 138555109113976) (lf 35738356244511) (lf 35738356244511)) (lf 119311441764553) (lf 69826438291535)))) (node (node (node (node (lf 873787397950718084) (lf 62129722499121) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875314855) (lf 1187845) (lf 127005875314855) (lf 127005875314855)) (lf 1144019321196298398) (lf 52233044189259)) (node (node (lf 10134659219) (lf 16980476092) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 16643981319) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127007486173379) (lf 140202699612367)) (node (node (lf 101715094462613) (lf 3522847) (lf 101715094462613) (lf 101715094462613)) (node (lf 846777897163571348) (lf 126455112319016) (lf 846777897163571348) (lf 846777897163571348)) (lf 14832771277) (lf 108203214755541699262988326)) (node (node (lf 8191210140627843104918) (lf 3424599) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 94905178115550791936065562) (lf 138551887888456) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 121510330785941) (lf 1071985919098699946))) (node (node (node (lf 1237127) (lf 111830139851395718072385586) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678582280) (lf 13422862408) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 97322144410151951708749891) (lf 120410684874907)) (node (node (lf 46731190542357) (lf 8523849793) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226791) (lf 1187904) (lf 12819226791) (lf 12819226791)) (lf 99135754527527676485861384) (lf 120960776274080)) (node (node (lf 50031738724379) (lf 3195179) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642841239) (lf 12080513076) (lf 105015642841239) (lf 105015642841239)) (lf 14966972619) (lf 66527500755045)) (node (node (lf 3422904355) (lf 3424613) (lf 3422904355) (lf 3422904355)) (node (lf 1548349) (lf 136353804124246) (lf 1548349) (lf 1548349)) (lf 103367511432038939215151174) (lf 139104127639781))) (node (node (node (lf 1679505) (lf 8121147495) (lf 1679505) (lf 1679505)) (node (lf 10994736874783114616866) (lf 16644087928) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 46734412161093) (lf 14832853149)) (node (node (lf 1237015) (lf 3350935) (lf 1237015) (lf 1237015)) (node (lf 3557187603) (lf 1187952) (lf 3557187603) (lf 3557187603)) (lf 128107132035209) (lf 15772475619)) (node (node (lf 2214830101) (lf 3359035) (lf 2214830101) (lf 2214830101)) (node (lf 66524279136297) (lf 139650191573046) (lf 66524279136297) (lf 66524279136297)) (lf 6107603027) (lf 66528037642281)) (node (node (lf 55528357437477) (lf 3408241) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100906021037) (lf 128658296356966) (lf 139100906021037) (lf 139100906021037)) (lf 1777753) (lf 62129856929871))) (node (node (node (lf 1695903) (lf 136904768684216) (lf 1695903) (lf 1695903)) (node (lf 3288703019) (lf 524295) (lf 3288703019) (lf 3288703019)) (lf 8412670172895966150788) (lf 69825364451415)) (node (node (lf 118209782145171) (lf 3211535) (lf 118209782145171) (lf 118209782145171)) (node (lf 64324987297813) (lf 125354526933016) (lf 64324987297813) (lf 64324987297813)) (lf 129207314800843) (lf 130307766132963)) (node (node (lf 2214846487) (lf 3375433) (lf 2214846487) (lf 2214846487)) (node (lf 136901614297257) (lf 14630469696) (lf 136901614297257) (lf 136901614297257)) (lf 8043744303020015894674) (lf 1117020816129196200)) (node (node (lf 8412526040113556504708) (lf 3506553) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823350956087) (lf 16711885015) (lf 140203773485263)))) (node (node (node (node (lf 303109) (lf 958563) (lf 303109) (lf 303109)) (node (lf 127005875364007) (lf 10201636888) (lf 127005875364007) (lf 127005875364007)) (lf 35738356260897) (lf 52232909840411)) (node (node (lf 10403111059) (lf 2089087) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 17046683655) (lf 3154468903) (lf 3154468903)) (lf 8486430125394151096454) (lf 9371950412022486253726)) (node (node (lf 101715631349909) (lf 3178789) (lf 101715631349909) (lf 101715631349909)) (node (lf 1499191) (lf 138549740404776) (lf 1499191) (lf 1499191)) (lf 15906611405) (lf 128108608643239)) (node (node (lf 10625473221738958618640) (lf 3359067) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 105016045559963) (lf 125358553464916) (lf 105016045559963) (lf 105016045559963)) (lf 121510330671253) (lf 62129722712141))) (node (node (node (lf 40134926082057) (lf 15168323762) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160359) (lf 14362386518) (lf 128105521160359) (lf 128105521160359)) (lf 15235326147) (lf 990912328639266970)) (node (node (lf 117108257235091) (lf 8389599345) (lf 117108257235091) (lf 117108257235091)) (node (lf 1450033) (lf 14228267092) (lf 1450033) (lf 1450033)) (lf 110514274869385) (lf 6778806339)) (node (node (lf 102814874558611) (lf 3375413) (lf 102814874558611) (lf 102814874558611)) (node (lf 828762948696850582) (lf 102266795671606) (lf 828762948696850582) (lf 828762948696850582)) (lf 16040845519) (lf 62129454243913)) (node (node (lf 12013838499) (lf 3359079) (lf 12013838499) (lf 12013838499)) (node (lf 68723839311931) (lf 126458467762266) (lf 68723839311931) (lf 68723839311931)) (lf 103367511432038389123694614) (lf 139104127639725))) (node (node (node (lf 1417373) (lf 8523800663) (lf 1417373) (lf 1417373)) (node (lf 102815948431523) (lf 17046741118) (lf 102815948431523) (lf 102815948431523)) (lf 117111478853827) (lf 139103053766861)) (node (node (lf 47832447000599) (lf 3514795) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959840787) (lf 16912621692) (lf 3959840787) (lf 3959840787)) (lf 8560262138234951729288) (lf 15772442787)) (node (node (lf 10805813403) (lf 3506491) (lf 10805813403) (lf 10805813403)) (node (lf 66524816023605) (lf 117660227125306) (lf 66524816023605) (lf 66524816023605)) (lf 5839151123) (lf 128108608659657)) (node (node (lf 88255274378863047984037892) (lf 3359091) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 851282596235411612) (lf 139653412798566) (lf 851282596235411612) (lf 851282596235411612)) (lf 66526426882121) (lf 62129856897071))) (node (node (node (lf 139273) (lf 8389615707) (lf 139273) (lf 139273)) (node (lf 4094042157) (lf 14228185172) (lf 4094042157) (lf 4094042157)) (lf 56629748359235) (lf 69825364418639)) (node (node (lf 7896026202252887867526) (lf 3326223) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93091568007182266614972436) (lf 136349643374616) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 1053962173398221003) (lf 130307766132933)) (node (node (lf 6375596055) (lf 3539279) (lf 6375596055) (lf 6375596055)) (node (lf 136901614280857) (lf 917568) (lf 136901614280857) (lf 136901614280857)) (lf 51133264076821) (lf 59930565173291)) (node (node (lf 56627600613411) (lf 3391869) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705583) (lf 136903762043033) (lf 1144045712696983758))))))
set_option maxRecDepth 524288 in
private def p2223214 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x249c06f8a2901ba042c06b80011462041400f801d0c0628e44878a2510a6341c4c6898f11ba237c4dc894705f20bfc1db83cb07720b3c4198a59145a285c010801f0032283444b889902ca1e6428f80650de61f0c522490f993234240fd8a5910963412000ca29000228c40cc8cef144a008400f801d003621d44388d2306ee1ccc51a8a21192e08e4495893111b2237c4a0898912fa0be425b83cb0a86296435b86430cca161c51c40019462006c00e8115121e23744bd892f1452008400f887510e2348c1bb8733146a288464a84b3046a08e41608485000132fe2b68d14942b0d1443a4927947a17dc49349f1906a162a493ca3101ae28f44938a5d142e283c34685d310e222b44548c710e42061c67649338872127a2c7c37310ed042e6928a310216295406b89f1147908ce4708932821728c451e810b01ae08cc5148a15197e163a496c9f3125932be65e89b28b1f175c6778105141e00646918a350bce28e42b28c7f0ba21a2c24f8013087216942d08667019908ce51e85d701ae249c52e858f197e337c5248a3910ca179c51a88710d1a1da43b785d314a22914510847b0d76007c00d8caf058e08cc63287169a67333c6434d318bae21c2696c021003e31ba65aca31068a008400d835d06ce28945108c99042e21cc52487330ede218c51a8d2d090a32d44e34d2f8d761c4a696c73303f6085c3b7876b149228d452284851a571aec38b46f59a0e28e2377c6ef103e1bd2694c2170e55349e1748409075d342664c8cff03f634246824d2581be28a42eb85e30bc2042c52a8a351a47008400f801b10ea33bc4388377144a1ccc3b18769144228c45288a49148a0b1c42886bb04721bc4690cd131255347e34d8c5e9a3b12543944d1b856e01ea68cc5f719dd258e4298c80879f258c1e74d179402250268ac6830b9d32fe2eb8cdf197d344e50089b49a23306c4944d0f935e244265fca390bce28d43468c93892a174a2c7c5d710e2324c51a85e70b1d324e0fd8c931a2127c66878cbe91b7236c4f84d1194921dbc1028a209a1f17a42c7ccdf1471161e2c388210b1d3436399801f0036325c11c4d0b87aa0eba684ca0f00320b8464c8373056e21d443986031472213c522875d0ed6088c00881bb062a0c641ee80ce9a0f008400e8d00941b285c00c8a0c9a0b008400f801d003632641b9887510e6180c3068733147228d42aa858b131223644958979046a12cc5108485042e2922681c46f00c934062aa858a99ff0b841b9833c99fb251411a8cfb91ba24ba67cc837127e281c4ef4cf78d1a22b267ac4630b4133ce3e1806499e328044ff4cef86e621d2676c5f70d1a1ad42e785d30ade14bc43884c3093d3276010801d193933ae2fb887499d315942e84ce78eca338a672cc1b127d338e1be887299c323644e04cdf8aca17b466ec68d0b9d336e3e8872a99af159c66b4cd986ee21ca66bc6510c752526470894899ab162c669c8df131d334623d85d0999f162c666c9b913ba2632665c98f199326bc4a34cc794022622662c37d10ed330e6238944998317dc4384cbf9176297265eca07140932ee34a85d498df1aec3784a15924e2972506c8990766225c335851f18dd249e45e8a508607180435b4001942a00045068067041623e44f5892685f30be4411830292af238c4ab4cb9892a326a65bc75d10e132d62598cb391be25f2658c7b7112d32be3a08a50995b295451888c514a132ae24485b70a521c4a654c60310e1329e452899713e6282a652c4950e59328e3038ca18ed221c264fc8630ab619d424485b6993b155c2c54c9b8aca17bc2e84c958042006c64a4c9985c20dcc19f4c97858e294264ac4b30a4612da649c4950ec617ec39688390ba13246423886c991f0b4c1e182fa991b0b441a4820505fe1c5c49f8c8b940e26fa644c51b00c9321e427845b0de1321635d86ec9907184443a4c819112155c41b4c638a22318a63fc5650be2173a14dc29b04a931f638587090a3a11c2638c53d18e131ee3fe853d00f531e635e879b0f0d31de10887650e5931d64c489b50b161bc405581cd063531ce50389ca98e30aec03d4c6f85120192636c1fb039531ae13283b498d30d1c39a882d104a0b1c10281d90e2a319e1188c65937e281c4944c638a262252630c83d074618ea12dc25b0761317e3fd88a898bb1b5441f4c5b81ce03946294c5986421c5462bc95118ab27744e24c53840e0824606cc0d0005314629c88a8989f02ac2c44c4d839a1c32625c40d0d3a22c2624c1490c75311e46e89b8988b037c1914c43840a0c82620c5b90b1230fe61b8992987b0e9c41f4c3b8dae20fa61cc8d91312162261bc8e3130d30d638687070ed607ca619c73310e130c600181db183930be32f8064985b0f6460a4c2b8f221e5c14a851300c930a660a8896984f23dc612c051119a23b2611c7d30e2930864638002983f000c60ec051118e27e44754c1b940e252a60cc7490dd9305e49a89f9130130563df87bd00c9304e42382fa980b20ec6024c11892a1732607c8630e25303603388cb13f623da605c8f700cd302621f843b0f1d301e07985d0980b085c3964c0383c20c62600c1ef0e152ffe1af8b4097fb2d045fdc369160d2fe65fb8b4106be2c8a5fbc34d06a62c9a5facbf517a22f6c39a8be897eb2fd45e5873d179d2fd639b874917b1) (ReplayFast.packedGroup 6 0x27dc46f891111da19346cc4c1d8112021c0348a6501920c6409382e705c2040a326c64303b22ab40e6844d0a0e193405580c902f22a92476c55f05be20da326c319107a169a0bcc36d03a2075c2eb8a61142e01f455b8601157600fc22881150006067460e41239afe2b6c6c080b515521d4442181d9155a27844da8989039a2b4c35e85d700a6286c55f85551b2210cc0918da90632116c0558abb0b12183c067808f0c9a2ada091cad31312278405a8aa903ae07440ec8aad1afe36044da8adb10861d4455f8d910d7a15542198859039a175c5308a1700fa01b402b805314360d140bc8adf02462a946c6864311da0c6c63a80cf08aa004c047809d0132000c27e88c7119223ac02886490c7e2b1a6c6cd911b1a162422a8d9c91db2b4c4c489b5016a2aa40eb81d103b22ab46bf8adb0ea2360435e89e110862afc2aa8d91068a05e456f83d515662164445883705be2adc6cc864d8c8607440eb8a61142e0234044807d08aa000c46388c911d601443248ac711761acc3438ae282f3210c2eb885910da27dc46f891113da238c4c98abf1b22155435e8a61142e01f43d186eb1ade115455d860f154a36742c4864d00a223ac47688c9119a231c48d800301b216e4087817911820682091c12306e20c6c6cd8ab09b5b1c8c1a14d819b022b0a6d5c44d0b4d36066bf8adb136a2b4c2f688430d7a2afc56b85f51b01364635e87a508ba1baa6c6c6bd0dd6161c2c287a51b5535fe05a8aa903b22ab44f089b51312073456986bd1b2235fc6c68ac30bf617c455d8abf0ea6213c6ca4dab8ab236726c6c5d715a636a46c6490b9296281c4854da98d7a213c2aa84330b1602ac18c4d7f95a61af41b98ab1156e35fc6d586eb0ea62aec30385fb157e2b0c2aa8da89b5720844278dab157e17c45614dab956e0dcc5588d8d1b53219c56986bd0bae213c2c5843301560c6c6c38ab31b4f0f5456f8da591862b5a6c8cd911b47183455d443385c210cc6d0c867156136765308a1700fa02bc05b8c1e9b370f545598d8791160b6441b4433859e0b8c41b888b156502d64f081cd15a61af437185d714c2285c045808700fa015c02a8d87159e35ec56d8765048a092c0fd8217068a0df41c08ab1156e2ab4552885103a6076c1688ad70f921e6c6cd8d9f1586037c4338d9d064a10cc2aa855f12962afc00188e30c0e231c4858abb119202d422c8d769b3f17ec2f88abb08b62afa6cec867106e21f44448adf158e195444a4d9b90a226d44c485d70dd61d2c55d86070bf62afc6808ac29b332b5c6cbc8430d7a1e6c3a486ea9b2b35fc37544ad8b7612b408840b5833a02d40874c2793f6232a482cc2700cd02f648280bc9b1f037c1924d87936a073456986bd0e222b5c3cd87351b1e1bac6c38adb1b27231455b4d87889a361c55d8d9188b636326c7c843109e2b6c6c6c603157d361e046808b010e01b40358a650bf61dbc122824b09ba0ddc6c34d8b85a20c8a6c4c0b505f9340605c8d009b0f08a400a84a49b0b215c4364d8386be0b4c1dc8c129af335e456d4d8195761e6c6b74d7f8f362b5a6becadb1af72adc6bcc8c515ad35de47580509aeb19cc3594d738aaa02e42c44d718ece0db45544d6f8e9e35b622d86ea9ad702e46b4cccf0dd5358e6b18aba984323246104d67890a16da6afcd5f15bd35963a48ad69ac71d5456b4d6181720bf26afc8c1156d357622d86eb199a1612316c83f088e353431688949ab7093c12986230c4204dc09d84eb09ce307a6acccc30dd9355e415881b017207641b082fe87c710ec287847687c30f8c02f83e09aab159c31d4d53814203ea6a8c2170491353e28c85150e0d353663184fa8f9b147c032866b0f99352e28d84709a9317dc5d74d478c1a17dc5c44d458a3611da617cc2f1a8a2c343a68b8c9a8b1d643a58b149a8702240468ac30bee1ad26a0cbaf0e6a2ec269bcd3714d62c6c586807b0e7e1fec58b4d379a821d643a38a951a6e2f626a0ca7b172601ec3a087fb171d30be6178bce9a7f1ccc0138029146e1d1c3a98a4b148e34f6367870a9a770d8401f8114985f2e4c3a98b1a93971984617461d912227f447189cb13be1e1430e88369a73124c3944d378ff601ea4a0cd07128133a62f98ce89a6b083c19f4d2593ba25ea68ac21d067d343646f89f69a130a440324a1586fe21ca37aca550dea000450e86111429325e39987690ec624c237aca550002287464b8a250dea206c40f885310a228e4522860b10ea000450e860b01ae0de41c08a291462288468a8a3d10e21ccc3b4875d1a1a28d45248929090a342268ac56510e21744399875d1a1a11ec52489291a13081447189bf0e2d1bd60008a1d192e28946848a3d1906007c00e8379070228a45188a2105a20bfc4a0894711b2237c495898f1a1a21c42eb860b0de934260008a1d0bfe21d40008a1d0bfe325c512801f003a0de41c08a291462288416882ff128223644958d0d10e1341e500892a9a0b281c4d9499793e6265a676c5d710e932d661f85b6995b281c4c94c978002287464ac37f190528b61bf8874941b17fc43a497d858e08e24b2cc8b136524c65248d2d148923ee47d89d512c9249e2a186b2921f121438948ff8da220fa46bc5530ba900060008cac8217019c46b88fe8003249c06f8a290216035c65a80008de726fc50389768003)) (q (ReplayFast.packedGroup 6 0x27844e6899311c626cc4c38585089a1c3456586bd19021e1c16e86e50f4e36326bcc5dd11560edc2aa89f7155a2adc6bf85b901be2ac46778d789aff21644338adb1ad70dcc5584d5f868a16e406f8ab11a1b33bc1b78adb155221b43ab8ad693ef17742aa8853017210cc66589f6995f01a402980a7029930de43a833d15b62ac442c8c1d81be16e24fbc08d010e01ac5328055068a0bf441582d105a616dc5588ab308f60d0c1da826f0fe22b3c1118485047e138455d497b80d2299405180fc861f20e455f8ac30aaa0234044808700d2299402a8a1b061e2ab460c8129025e035c0518103068a005c1ba8379088610f40f98adb09b61c3442c85db15762b2c2dc874f13363434648430f95860224043806914ca28b456d884510b2176c1878129025e028c1b88102861f1554044808701560c3a4b1cabf158615543398089010e2b5c4fb8aa512c62b6c42288590bb630740558c19061f10cc1878987025a238c06b897a983b0224043806914ca04a409783331839258e044808700d2299443a896306f230640948c1d8146040a60cc0531436027406949f780aa014c2ee8d9315b6258c55683df10a602e420484331562261c4dac86701be238c4bdc9930b71232646482fc92db005400886290d1a15da4b1c06b00d20f5467784129223116c2c248f7876e0bea476c6870d6523ae2aa858491c3022c04383771aa12326656893e918f15d40a5464d995e1bb22dac7d1115116ce1bb833e886715542c442c1843a1cc2117c21d0e5905e632a8898824f210c60c412391c225b205acad30d7a073405a88d9121a24ac4a68969138235ec56d8123156e0b040bc8aa903b22ab409382e306320c5405583d50bee2b7c5618611154a0d9c2da80d701be2ac419e8409116e2b8a093c6bd039a05e455481d9155a2adc2eb8ab3024e02ac2fb8ac302122a943058613157e2aec427855508b61d4c2c5898d11ba26e46ca4109956e2aa45598127015617dc56181cd0bae0d9c2da8d5f01ae037c18a8ab1076e326419e81fb07d221cc399822f021208dc1638ad6845f0d9c08a822f0855049e0e68089010e0c6416782e115620d3c1f5832301ae049c5528d5f08650b0655b81231af62b6c05a88d9129a2b4c1a282c1155a0dcc1bf8ab1154a16cc55983eb05b20c8c06f84328b6735ec56d8ad3016a23644a68123156e0b04556837f154a0dcc558837d15520d1448681cd05c616cc56180df0b6a02ac6d3831a8b6b175c088803f1b4516ce6bd85f715b50b064378345039a1af42eb808b010e21440ec8aa906ee0e041228ab1154a07ec16883250642037c1f483f715862b8c2f88d9f157e22b405c8695158e155c4b1858b186e277a116c2d9064505e604580870486092c0fd87330eca2b5c6118ace82472adc0918d7b15b602d446c8979121a073456986bd15ae1e6c1608179155208b46d1454786e60b8418a41799052206c2eb808b010e092c0bc837d07022ac45568aa510ce2b0c2f88d9f1ad62afa160c2c1157608b45548765159e218c219c5f7158508b60eb81d104590b062fd87631586218c567422d8bae17dc301861115862afc552845b007e12cc25b88cd0b6a151c6ce8367022105e6045808706ee092a091cd7b15b6073456b87330116021c3a6874b15522aec12585fb06ee368456140bd8fca1c5205acab715a602d45548d7f15b6360442c812302f202f430281d9155a0c3c18288430bae1d441a2886d13da238c4c989b5039a1af4046808900d6299402a8a1b0712230456f83d504e222ec57186650c021acc44a8abb0ce61a1c3cc8ac70dd6156c22685b70b4e121441c856b0ad22b3c00b821d039502f66bf8adb1086175c6c08859016a2aa43a88179068a21b44fa88dd12f627b4471894b0246076455689e1039a2b4c35e80bd154a03241b8860906362ac455b8abb059e20f417184331566156c1f588c1158e0c8c1908adf0b6608b432d8dab096502f66bf8adb1086175c6c08859016a2aa43a88179068a21b44fb88df122227b4471894b024615e40ec8aad03a227840e68ad30d7a298450b82c106360b3c1708433156215742af80df064a000c326822d118e044c464815701790b066bf8adb1086175c6c08859016a2aa43a88179068a21b44fb88df122227d446e897b024607440eb89b515a61af45308a1700fa02ac32680d9156e0b0408a819d0c022aec4668003118e232447580510f4a116437548cd88a211f425942c1816a2aa4160812291971574610464d868a175c08882c1807e180455d4179824635fc56d8d8110b216ac05a8aa90ea2210c0ec8aad039a175c60e8aa506da21b44f689f711c6237c4a5891102f20c5418e82cf05c202ac55880df064a08b40884179824636046bf8adb108602d455489ff13c22b4c1db864d02f22b7c43e87a3112105e642185d710b21d440e681d9155a16ac60e8aa506da21b44fb88df122227d446e897b125e27b4471894b03a21af45308a1700fa01a453283d5156e2acc44588ed0c022aec01f8d5f063202ac0618115022203f40bb80df156205e423e84810006232c19f88cd03f623dc11b82c100cd05e601f87510bae12cc25a850502f1357e16782e11562037c63ac3eb0645193605a8aa903b22ab46c081231afe2b6c42c8751108627844da8ad30d7a175c6af83d5156e2acc1b4888b10da) (q (ReplayFast.packedGroup 6 0x42411c4d9380fa22a4035805500da02ac05c8aad06e60b8418b831910e6224c0f4875d0df618b413687951005363635e86ec9b030c8c62d832091f323e40334d078aca30424ffcd0713fd01f603e8d7f95be35e66d28ab69ae3201c3c74d6b85c60eba6b2c0c9025d01f6332807c9ac71f4c6afc6c30e25334606b8cd09a1b0b4417d4d05876e1e6444b4c6f815631ba670c3e90fa222aa65ac0c306350e161c280c9071131be22685a498831d6c41f4c3f90a207646424c379a0a252a03ec07d0d1a238a60ec5ff145930663ae880694c31e643754a1781720bfa4fbc2050e29238e4718ae2938b081441b871519c227824e1ca0b129f27cc4a7496d917a2b5a497c9f31385238e4718ad69223213c0ec82fb1986321a471c8bd156d237e17f85810de1237602a8a1b037e07ca46cc99b135e254a3adc01100261b82314c995140227822dfc0b906e62ab21bac8630aaa121422d85b7187e1612075c73515ad01f63508d7d10ea01f45618abf0ce6190c044808700a6286c1a280eb155a0dd4552812906f20e0405580d315622aa4009886705a221c455f885315860234043806d14ca015c50d84ab159611dc0ec82ff128e237c4c784330bb22aec3b184a509b512ae2aa87690eba2aec56785d9090a32d4219437581d62ab442983450aaa177405c8433130e26244c6898f11c6236446e88df132624ac4dc894706da2ac41bb8ab7155221c41ba85b710c6355c567875d15950dd63998375159e1d8c3ae8abb15962b5c01f81d912f90dd6399847b011a021c2428abb0ed2136c565844d03b231ba1b6c867183903ae1a2855519de35fc1bf837d15622a945548ab701be17742dc89931332238c46e8929130e271443880eb157600fc1b68acb109e24421b6c7330eba2b3c56b820506630b1c11b40eb8e66023404387690ec62b2c567884f0d7608142c28717089a11ec26d407d81ae2afc56185550ce6190c0468089010e0db4556885300fa2b6c42c85db0b720cc44c980ab0172238c552898713da04bc2c28345089a324439984e31ac501f655f86430ce60db4556885301ae01f4561855500d229940758aa5020203f42ee80b905da10cc4c388e3132616e442f886315c62b3c438883f10ea1c6c19988aa81d72ab4044808700a6286c1ba80eb06f2034c097437581ae2afc5618555011a0224043806914ca015c50d8ab10206219c16880110026025c04f80a1025e0d141c08aa9156e0dd44a988df133616e42df85d908f62aec270876908ee136a1bac06b00aa0c94191820507d20fdc1f58acf15c62acc45583b50fe209ba1b6c089010e01a4532837506da2b6c677810106fe04ba1b6c0d7158615540468089010e01a4532884510b2176c2dc899311c6261c4f68585089a0db4080812f068a0dec3ad436d889a2b0c2ed8859108a18a4173801301d62a94497896d1576116c565831903de2aa41b684aa92db2b0c42c808d010e01b453284e309b61ccc2528d7110d924be0468087068a0dbc3adc86d15521ccc3ad84e3157518a6044808700d2299407e810306e204ba1bac0d7158601a453280ab012e040c6778adb0bb60cc62aa884510b2310203ecabf158615543398643011a0224043806d00d2299402b8053143618a4338869f12da1a84657807d112e24bc19880d70146040c4bd8017088610f426d8abb0bb20dd4516837115b604bc42c80ab18810dd655f85d90aaa02240438aad183204bc1a2837506f22aa456d875b10b232442dc8963995a27b2198c897125e2afc04480870662176c2ee8adb154a04a45168c18925f20f455f805314362114429884f15b62ab45658871145a1c0418d809d019d0cc655f8963068a0234044808714ca286c1988aa5025202ac04e8c190866005c516837b1afe2624221843d15b62aa446c84db13de2aec255c75b10d90cc655f883d12c60d1444b85550ce6023404389f70b0a10cc22680ab01722ab46bf831b039a0cc41d78ab71566285c4f689f511c623744c9892f0b7216dc06f810708f62ac426d834306de2aec0fd8aa9095608d250bcd7f068a285c6af8ab11336037c1f582d911be254c19143319afe0d1444b883d0ce601ac02a83e9114e0cc44c9899b11c6237c4d989ed12a6285c55880df064620cc53082d904de0ecc5594a61839a1e6402a8a1b0f6e2b5c56581f50dda0df43a48ada942f0d1468649f7957e20f44b18673130e238c4c989f7114e285c19880b91afe2ab24fbc98911b227bc4c388e31326155445583af156e2acc5308d5f155a0ee44fb4a6190b2219c4318adb15622b3c6d68870942f263c46f8947130e238c4c983450ce6229c198882b10ce35fc5588aad08120bf455b83b915650cc641c8abf0aaa02340438057143616e42db80df08f62ac41988731159e121455d84db09c21bfc21e847692c721d46be430f815602e418b8aac80fb18a4657805700a61a84338806900da1a7c4b68ac7107a20e455f8ac30aaa19cc321889312c60c3c55285dd12f601f443a8c3715b62adc4c9884510b20dac471898713da1614436844d0e6635943838aca80fb177445587d100da18b46bc899311c6261c03e8aad0dcb214c6b9407d932a23644d089590bba0edc2aa8a61142e01f4035805507aa0c346bf8ab7156609b4446879515a6356c3728823108a0e4456d83eb1ad51b96446899511b2) (ReplayFast.packedGroup 6 0xe46a800291a7234c00148d191a2000a467c8cf000536064328d808c3b21f430e4d5b9116356a640c6bd190132364328c8c88071f6c2014c2b90c630aa488c753122136be4288dae9b4b213c6d249658d7625926aec7391ab932ae4318caa98b700bc62d4c538062314a620c0a51881281639f8a0486eb213c1ba4ddf8da2380a6ebc8671bad35be4278d6e9b231cd46f544178ebe105a6a9c2eb1bbd342e1718d0a987f1cec61f4c8f909e364263dc84d191d068601d8c7a81d300bc0744081810206820cfc081033d077600f81dc83bf007c0ef420b8062082a245c03309151236019848c8a9302142a44c778db631da020c01b0081152e042854a8087006c0214933807624ca6a5c0291a9523863b288e09a8b00a46a24551806e354a252c03b0949127601d849c894300ec25044a38076128a24fc03b093d11d60148474809700d402542cd811a1542066c0250199034601280d0819f009406740d3804a034a165c08b05950a6e04582cc835302240d44047806a011a024c035009109de13b829a98e300ec63840fb806e03ea07ec03701f9040601b810081ff00dc07f42278072089a110c0390441040e01b810288e300a423840d5804a0352164c08b059107e601381f8844b00e41124229807208a2111c039044511de014847688e700a42394479805211e20fbc02703ed07d601381f483e7009c0f94dad8a1e36b21f1c02907c538463b588769c1f13dc31c4e0d89361cc2705c4390e5927464ee89d09c1312542fa84d89c0f01140974e0583f611ec396494393e6250a4e6ca011399380e3dc878f0a1e1c1a47ac8f500cd3806144826e9abf12146af42a985520a9c19048f180a226ac4784dff85a2219c06f834b064a23642de48e591ca309e61380029bfb037c5784dfb8e5a07ec1924df990ca081c363871491f7153c35744038fba1f7c03388fb080537de3b785fb10ed37d623087069be715b441f4c2b98561c4a6f8c54309b537be3b588729bdb156c5ce4c2b906216ea3e3c3b5075a058c61547c58f8a018c3e34c41814e31026f5c6bb10ba1f6c38a4de9842e0cea6f3c2d907fa0e4a6f2cde510c2219c5dd4de5968e217c5ab4de3967e219c5af4de197be217c5d84ddf843a0d0a6eec06100be1f226edc5670cb622646aa8dd98c720a540b18c6300c9105e36784930e590c3e41188211036037c1878dd6882b105c03a8414845f1b6c1174dd781be17842dd4dd58cde19b40324dd38cd219ac0324dd180c2018c1ef4dcf86320c540b680ce98fb31f4014870a9abb1aec6ae4dcd869e372e16c8dc987d60c826e3c2cf107d27864f088369b8b078c3844da190ca08146d087129a3700e468d4dc3804a00a42d24dc1882222b26dfc2d305a22cfa6dec85310a22e7a6ddc5650be2168a640c45b19021bac62389e49b5f07646d78c3e9b732a6403d4db7832217526dac013002a264a6d9c63b0c7a111c27e4db18d761af45eb4d8782c618fa314c8671b0e18a41b64d219a4208d247ac9f911e936be66182fa9b5b10ec27e49658e2625943754dab906e18a42db4da9804a00a42d34da785a60bea6d2c585199a1bc26d1c409068526fe43189be9b43315c1904d9f816a35fa6cec2d11889366e39a86ea931727cc4c54d9985d220fa4dbc9f3136d341e2f78d069b2b030c18b495592de25526a1c6d10e0d3326052814a995f1b3c5594ab78fe222a2559c2e1107d281635d87ab1ad902d632a80b493b7167c09449bf8b6e1c4c4dccc551331264e179883e931f0f5420940b5816a01f44c4c08d01121ad24bdc75d0e5525b637d883e866f0cdc41f494b93ba276a316c5650b9902d603e80b50213350c6be40eb931e332417e40b58bae2b1c03e86430ab635ec56d86030c1a2afc55d81091596213c22d8585130e263450389dd137e26e4471884f11521f4405a8acf10c612140758d2e816b1fc456b8ad3016a1d2c255c79b1b1904266bd8adb00ae014c30186710c1a2aec3088aa5157e01f4035806900da042440e881b103e208c4298aad156e25b457188a9115a1f441f484ab1562104c06f835105c60f541918897129a1e643db8a0115a6200c4e687870d9e20fc1268caf076512ae1f487d100d601b41b982e1081221cc55987330eba2b3c40184850f6e1b4438988970c5a27041db8795140209344ac8390861f236419141099af62b6c02b80530c0619c43068abb0c222a9455f8ac70ab6175c03580690c860424571888510be19dc4a58aad156e0c3c558841b01be0d441b683f7132a266c50089af1342254c311832302620b3c16c8d0b15650c3e571885f154a16ac03580690c860dcc1708873095602ac187831907aa1bec41f841912f633fa4a5c85f017210cc25589871312281c5008993140a24341b685b7156211ec2428acf0d9e23843948aa9156e1f4469d84271149042602b80531af62b6c301867100fa22b41f488a90c1a2aec3088aa5157e16ac2eb806b00aa01b43218ab702122acc2048ab106a2252c55682e307aa225c3db88030d9e20fc65783b304de364e00880150aed252e06f886701720b4421983231836261a084cab700fa22b42eb806b00d2190c1c684131b2610cc4c38989131e281c50089af129624344958969128e0424556835d07720b4c17e4109956e0dcc43987330eba1dac56b8acf1552218c1b382c7007e)))) (q (q (ReplayFast.packedGroup 6 0xbb441f4eeb97c61af45e84ee98dbe20fa773c03f09653b960c7863e9dc7087c3984ee18f6e226a6c4c7b70e19100616983c11b110ffe20083ff1815398e16c8e629dbf2ab4005800f001a275276ec0f306793b6e35d873b0de13b6600689a69daf00344f14001803a006c00081109dab11b43874ed3928e343c0884ed188da1682767c1cf183d3b3623385a09d9702ec1804ec99b223b1e62a88fc9d8b149c2db4ec38d7a2cd2760cb350faa2cda75fc0b702293af632183b711313aee44c88970f86272a75cc6c10d7e309a75bc6d10e113ad60e1826c9d67184c6504eb18aaa2eea757cb8507d62d5a756c0eb08653aae48089b30dd93aa62ff8e569d4f311c37645fd8bfa12542e84ea5843a126c7444ea388b6162a041c07f010608e214ec29d054e08c2750c45b0ddd3a7e2fd8e529d3b1f6c5bd4e9b979e1f545e64e9996fa1f545bf4e978d7a2eca74ac45b0b0d3a4e2ff8a1e9d23184c72945598ab21b244814e8f8aaa16e2746c55512053a2e05d82fc9d13003c00580389d0f1b443dd870c9d0b00fc25b4ddb83b21bba6ecc899112a376431d4d878cb6226444a82950ace36a46ed8d870f6e1f04032816302da18fc2d385371b59361e32d8899112a0a542b38da91bb6361c0b6806518c618fc04c8e1c9b0f0a542b3865b1b52168c2d386070a3a11cc032843b1b0d3a0e3638c0c8af70bfc418857b0de13a063ae8d3c9cff2de43ae8b7a8f671ecc02889d29cfb17c44384c6f9a26345c3788c6f05fd39ee2b285f31cf303cc2e74e778d9239d62b0897e9ce7080c0ff8c0c9ce31c2c383829303e539b63db8e6d1baa2252737c205017939b63e186d1112e0a44143870d0f221e5423385391a9939ae00e801f05fd39a64ad89a31ab60e42484c44d039a34f2468c8d11211399e00a81bb18f9399624289be9cc70ff41914e618a7a127272fc6cf0eba1ca272ec56908ce112a1ddc6bd12fd0a0e0eb83bb0586093c1414e5b919e24e412b4e598c16395e1bc88749cab04ec60f4e538ec621c2563cac7001e002c006899e9ca325bc6398d5b0f0d0a0e3d382829c9f0de44394e4d910e22345e44907920e23e2725c1fb046d3926631844b0a3a146c44a4e478f322252722c55b0b71390e721836906be2c12721cb0b06c62c9a531c3b914c53906443888516c138fe16c832084bb09743c94e3d8d361a740074e3b9c5211142e847c784d61f1a71ccb6716fa0fac1c94e3793c623044f44e35831e0532719c46f0e1938c615a82b9039538be10d87309c5b01e429b8797142609b2715c88110fa2d9a714c03b006e1742713c1930201389629d84a49c4721fc43e8bc0817b1b0c42e80bc9c430fc41fe8b409c37386c5f387a317a9387e3e987849c3b063c0a54e1b97ce38545ea4e199b621e8c3754e1793be26ac70ac6bd0dd52a465488be10f462f3a709c027004a0c62701c6df1bd70b9441f4daf910221ec5b74d5d8ad21b7441f4c81832603f263dc46909b52a8622f84da953b064c0814a998db21ca23abc74d0eae2f42024c08700912a5654a8b0706a22b9254ac367069e2ba2548c79d0f562f32546c005000e0bca544caf501be2d22542c6dd0dbe005a541c5a502de1682315c07d0cb218aa53fc0f7067929ee43f888116c1299e00882e714cd29e6030814a94eb009c012831c94e700ec01c8730941f06f45074a6f95ce0de45914a6b83b231ea315c62b0cba284c0324a678186299618c8317052207d2531c2d306b6076417d4a5b89f2112a521c60714471da443b4a138f1e0a243cb4a0f850a07ca503c1d7190928164278c8094031cec6d749fb909e35724fcc84b14090dd62ec8374802f294c00b49f3947e27e24f5ca3b13e527a651989ea93cf28ac4f449e594b6279a4f1ca5713c9278652f89e293bf293c4f049dd946e277a4eaca2713b926c650f89d4935f292c4d849ab948e26ba4d3ca231355268651789a6933f290c4d0407b943601ea4cdca1b133d259e50c899a806b008c01a402b942200aa025c01912cd0126011804a808f008c023404380460122016c07f0059010603f8042805b00b40204043805a010a03dca1300f5003e007807a801b003403d400b801601ea00bca95002d27e6541801693e729fc00b49eb94f2005a4f4ca73002d279e54e801693cb2a6400b49e39542005a4f0ca91002d277e53d801693bb29bc00b49d594ce005a4d8ca8d002d26be5448016935729ac00b49a794ea005a4d0ca85002d267e53280169337298c00b407180e2005a037c06f002d00ee01d8016807300e400b4035806a005a015c02b002d259e507801680e701cc00b4037806e005a028c96700a1000e4b3800291d3259c47440679356019a469c9ab11a523464ea88d0919f27ac467492393d6248a483c9eb120d239e4f588e6926f27ec49b492193f6248249ac9f9126924964fc8924920727cc481497f940227824b8ca011341256650089589203281c480496f940e267a0c0c96f030102564b7809492c325bc4b0491392de244a477c9af11dd24f64d789a6922f26bc4cd443793ba10da141c9dd050520de4f48836922b279c41b490393c620da480c9df106d23f64f288368d9b26c4366452b92fe14aa21bc971086d0a0e49e82828303245c0c048f3922a060204ac903012923be480809480cf23f4033405191e6014246ac8ef00a1) (q (ReplayFast.packedGroup 6 0xcac22a84871b4a177450f837906fe28ac51989d5040a0b1c0ec8c670e2d0cae00380050656177450f837906fe28cc1798fa5117a297a546c029004600243518e2509b50cae35d8863109e15540048007000a0cac54682e906f228bc4d8888d1f592a3635d8863059e28ac1028a8d14be22147644a8d94560d1416788ad1f4a0fa45468f8f06fe287a195c863068a0b3c50c8a11003219d433b8a5f115a3e941f4832b145e28ac4468f811b010dd63328a3b147e001400480070caa267c7d98fb5148e213c1a285550c860b3c2ec845b0b0a261c60d8cad06ea21c430886a113623ea433b8a5f115a0fa41958a2b1f63219c6224fa98012001c0028fa906da217c4f38a5f065622b21baca3f0cca28ec2ec80050012001c32a899f1f663ed45238643004a008c43783750ce61a947d88a1f06f22a7409443759f661ccc3218a3f0cca28ec2aa85d9000a00240038655133e3ed4523845b06ea292c3b28017134e369435e89df156e297c45e8a329b4b213c2c2898d188e1bac6d2879903b2225c1828a2686eb15542ec884f08b616144c38c8b10c61aec24283750e2619dc3e888a914bd3ed61a28a3b0aaa0b3c41d80290012001c02e8005004e3be438587690eba1dac3db8733146e26bc4d38017149e176424286c30fa626fc339867714be22b41f4832b1b4228aa7d9ca3f0cca28ec2aa80050012001c32a899f0c860b3c41d805d004e21cc43a85d70c22183435089b1146e3ecc5238ef90eba224c3db89af14ea293c43189d511121b0c4298f371ae53ece43a85d710e60b3c0048007000a213c22d8fb10cee297c7d28a2f077628cc17089d506ba0ee47bd4fb18aaa213c22d8585131a349467d8c47130e32b43998009000e00141ba836d1496279c3b282e1134e005c4ea803f1d0a0d840ec8ddb102e08e27d7c009000e0014399875d0eca291c00b8f6b134d3ea62eb8009000e00141b68d670b6e279c525847b1f513eb62aa82cf0012001c002897f122a2654669836d1ae6279c1708a269f571edc77c4fa990760cb4437872c9f4f1d8c24e4fa5915a28cc45482bb07d21f44167883b00b600a4004800700ba001401382e305d210341cd89d5145601ec44b83470ff61fdc4d78a4f0f921b0c38587690ed61ccc51b89a7090a36827d1c7ab002d3e863b788769f3f117422a8c1e9f3b1b0c4df4f9b8a6e18fa7ccc2e11f2f0ba41ef4f958012001c0028a8d060a320c1dd89b09f2706342094f91907a17c46e143bb945e28ac1678009000e001443a85d714660fac1a883bb0ce63e3c34689f29f1f286c0048007000a219c06f832312a6245c1b68e8f0ab627ac6c3899e877728ac5198351145e0fac4398875059e22a42fb86030c1a28fc51d8a370aaa219c06f8323129a254c48b8dd7090a292c3ae87f1148e293c427888b07753e360d486a9030e22b26b3c8631acd303e3e98c0e9e3f17b478f4d8d83b636327c5c7bb0f7201927c4c6f30969108e10280df10c612143a3803f1bae26644ce8cfb1226255411b811308460c9a7c3c487091230327c2c3db07ba0192644c897112a0f6c1ee8c889a13225c44a870902e234227c1c9871322306c4898323083e043a7bfc3d707b23dfa7c0c955106d3dfe6ea80650a3a22527becd870cb6226444a83d707b214740324f0d8aaa17747864f7b8aaa177405c80eb0b153de65f98f739ee62fb27bbc9c10e293dd61d782870769100e16887350d7630fc500820513660f2c6458c1b0e2a0c94190817d08053dce4618b849ee30a7c0d982549edf35ac1d982b31c013db60f787089ed7214435e8f2509553da619182a507ea23d27b3c83305f514c6332889511320a5429880651ecb14647b1c6ad0d6e06240d4453182d205b42984f6188120eb27afc84f08b6155c7aecf250dd530c60e98c309eb70dcc19d4f5990a60f0c3238f5785fa332c2c44f558d361fec4584f538db21b6c4ef42a586460a941924f518aba11f42dd4f4f842e0ddc1234f4d815a0b5c17e4d038b4616940b88d0298471b0c6114f4b801a003c01b4f49804a00a42d44f478ba214ec4994f458bd617845db4f4385fe330c76d4f418b4e2e8a79fc5570c4506be0d7827904ad3cf63a48b149da70a8c605401b803a006c37a8e6b1da6287279dc91313393ce62c58f3799a624526b0c35d1ac114c633285a90d6e1ac4298851510e213341664f358aaa2c3a799c29507bd36ee6dd85a50cc63cc625e843908e53cbe2b386510b453cb63a684aa9e570edc6d344ab83b212aa794cccb0b153c9e2a186b49e4b311c47e4cf38f8233ca041c08303b22b224c4c6d10f6e009c014870c80fb01f44c44f23804a00a451d86650b5101f6044808d00fa1ada790c6651e3f15942d14f1d8aae0b4c059813b11dd3c6e019802f0b753c66361897e9e2f195434186b09e2b01444c24ecb8c4e188409d81370c8a307a1e0c2d307823b2a789c45d0f5a376a788c79b0dd53c3e322858486c70d8c1ad8b809e1b02e42c54f0b88da1c1a784c2051c7d3c1e36381ff0e293c1621d8f038a1e11ca780c97709613bfe36787769dfb159c32d85a29447184c5114efb8a1e18fa77cc7090e1a1da42384ef786c2358277ac0ab0aa61692779c55d0b6d25de6568976891725cc2454c118bf6304270ece1d0c7d3bc63038ed09dcb3b9431c4eef8e1a283c3ca4eed8aea) (ReplayFast.packedGroup 6 0x28ec2c3864310a6041417a8009000e00144a28c471c8e3ea44f24e47928a311c0828009000e001443a887107061ccc3b2876f135e28dc35d845b1c8e1baa2c3ca33000a001c00485871f8f27944618a529d2b179c74a4fa985ea0024003800510ea21c41c1876b0ede1d9400b8a471f5228da2c3c5f7020a28ac1688a33068e0bd40048007000a3eec43a887110a602e41c187330ed61dbc3b28a47146e26bc22d85e70d76161c4c68991188e25243758d0505f93dde1028f769f8b1da47e1c60d10e13a4e0ec87531d253f0611087308dd3211c48a883712fe334c4a489ef0b160bfc3748c909f7f159c2d34f23800a002400389eb0c0a3c8a6e1c5651b853ef635e86c3148e32dc5254fbb8012001c00289eb0c063c8a7dac3231f2b339417e4f9192aa0c921ddc47b0776254a75ec5571d793dae60d83249e5312146eb4ec98e9a3daa75ec0b91eb1241e0048007000a155c2aa890698b321941028c5900b60d141a48e13144d369662b8e3e80b70024003800500b6278c668c017118a27a24e2c7d30d862712609c009000e00143218655133e10ce2ab858882bb05740ac843294eb002400380050d7a1aec4ef87f114950e861d0826c920f27cc34a899e89571a1c45644a983b60f1c609442187ee0c82195c69300f5016e0048007000a27a42108a2705c20cac53a82e300b2016c1f28f950853297c1bac009000e00141ba432b865617dc43887330842289c1708a2b05c628bc51983eb0012001c002837d134e0dfc4d88305068a0cac7c88a3b059e20f400b8429149632dc3b18a47146e213c2f3803f08b6230c4f288990c8619544cf85571b4a16144138987131a306c692832319a212ca214c421144e28cc0048007000a0df44d382c710e21ccc1708a2b05c628bc1f5837f13620d1419582cf040a2194190895119f6315411b803f13ba1da452386bb1b223ed438a4421865633040028007001236a44f2832b1f2228ec42982cf1076017401387331d9228dc2558a471df21d743b587b7135e269c00b8a4f0d861f4c75e8a330952108421489e70bce3aa450f44a98012001c00284ab148e1dac4d3801714660b1c19585ab1d7a1d744d78da913ca20ec013805d1f223be43db8a4f0fa61b0c3cc8ec9146e1ccc51d82cf1432284405c80b3143e17fc72b8a2b040a219438a89c9125e25544ec8325064220640be80e907e6151448344298012001c00284ab148e1dac4d3801714660b1c1958ebd0eba26bc6d489e51076009c02e8f911df21edc52787d30d861e647648a370e6628ec42982f5059e016c02c84290842279c1748a2f07be0ee444c82fd0c8625142c3858912963154414881909521c4a210c20510ca1c544e089c91a2e255417e8421064110a60048007000a12ac523876b134e005c51982c706563af43ae89af1b52279441d802700ba3e4477c87b7149e1f4c3cc8ec9146e1ccc51d8853059e20f44c689911296244c4a4881905fa150c45e84290bee297c69d88750d1a287c2e781190d693af60048007000a0d6c4f44e9388b6214c64382ff10623ca2255ca331d2612ac5294e9386560d141ae8e9310e912ae7648a3706563e4451d845b0e66001400380091b52279442982cf09561d944d786bb1f7226c405c85e71d7a1bac3cc8895112e190c1db80eb0b0d3af642982cf137626f4669894905fa3af42c34fb98bfe3ede1c08874895728cc7648a3706563e4451d845b0dc61ccc0028007001236a44f28853059e269c3ba81d9058e12ac4dd89bd1a26334c119894913ae08e417d83b71132225c32187990caa267c2ab8585095e206445e8fb58fa2297c7d6c68d115112ae22d885305ea20ec02d80590012001c02e80051bb612ac3cc89df112a225c1ef83a10f221e543f9865509f53b263998005000e00246d489e506563e4451d8853059e17ec3b4876f0ec621d452389a7135e005c1a281d91f5a26f461f8799112e0edc76482fb145625141028a3319f63ece16382309f5b0d141958f911476214c167823312920bfc05c8a1f06f228cc51582c7040a08c26d4c009000e00146d480169f5327e44d74fa5916a005a79dcf3b02213e66242803f0e6602e42ee8555128a24fc4a38d25195a334c68784b51ace162469d8f978a8619cc32181990d650cae00380050012005c003800500120cac4f28da9918628ca546c9150777245c6eb432b947e016c02c8009000e00141958899151a21d430889b107763e644f34d81890a31863618c0e877721d42eb8899076e0b3c41e8009000e001418f886701be28cc1a88c61144e0b8c51783bb07d6297c7c783230cee221c339894d133e256431d81311bcd318618f8a3306a20edc41e8da914760b3c0048007000a0bd446482f30ce631847d2899f0cee297a546c32b11320edc44a8799107a36a451d8a3f059e00240038005068a0c144ea88531d9228ac6c08673151a267c7da8a471192287c308838110e2269c39981d914020bec52589451ca6311c51b845b1bb5232642985550bba02e4464836c951b36040028007146600243438a8c9b030cac44c8d811d930c1402d80591f2d3606003800500120cac44c8305147e0bcc5198fa5151b297c1bac8bd002d0cae51f8009000e001432186650caa28ec4cf85551f660d147da8a4706ea277430688711ca61ccc3b789af002e269c43186bb151a))) (q (ReplayFast.packedGroup 6 0x3d246b94019920e291c4288a19142200644dd89bd19a6252417f82f91faa20d416b82d507923ea43218f9f0b193d262eb86651e913f6e3f888aa999f062c07e402990a21d4c22d8ccf1c6d008e3b18029004612542fd84de9fab0f1c0ed82f89f8f127c2ea4f9781ba3e5a0c0c13907de06027cbc6791d1d3e3e16181d704613e0e02c80290046002426d84a51c4a01dc7094f4f87720b4c5004e9381f20d0a1bac22305720dd271bc1d91d2620cc6434c5988a21afc378407b80f60172609c60310e9009e02e8023004e293e3b28f4e947f38dc4f249898c7214fc3c74927855a0b22483c009000e00144838fce80f7103c208807a920f017402c8009000e00140128c5913aa26bc00b8da91312293c36187d318260de41bb89b1134e28cc3a088bd14be3f147dd8a3710a6179c05c803f120e17dc7c68a3f090a155449349078012001400389b11f76179c00b89af149e1f4c36189071d0219cc3468e65147d3a0602e8059115222b415d8803082214cc709c1a90d69304e0048007000a005c62c89af1b52262452787d30d8600944ea805910e637bc43a87330ed2269c2eb8a37146622f452f8fbb0bee18444298a3f13623e342428555007e02e4493cc0f137e27044e38673198e32cc60989270969370e00b89e5118627a26c4c9b90b7534fe15b822298b300a40138e80981b0ae4111402580ba016c012802706e60c62529c1b5035a0bea517c6d11b11017602e8a52945723642dd45238a46152a02ec009000e001402e89e3144f23145194817902e12da4cfc44f183d01765178009000e00144cf805d0bee27ca02eca330012001c002805d144e016c012802706320df44d38017058e0dfc4d8831b076e267c2eb8e1314562864508801910ce037c62c832312a2254c4a78cfb1a1e245c4b5842b0336230c4f2860d1f760f547c78a371a7e155401f8f511bae08dc088852503fa08040578c0c98b328cc0048007000a0174513801714560b644d08f831186279255bc03f129a25444a98cc71a4a343c48b88eb1d0a044c7cb8e8e949706646ba499f933e206c4148a2b10b6295c0028009000e219c4f988651496218452f805d144e016c012802706320df44d3837f1362370c51d8009000e001434688711ca632dc55b8733002e28dc5238a4f007e179c22d879b1c2e26ec6698cb30b0a316425b499f80ba289c5198a2b0012001c002899f05b226847e38f8380b600940138d1187aa0c6a4cfca2f133d31662a186430d5929d643e8f18945f28ac51983f71f06297a4cfca330012001c002899f1f8d0cae348832a933f0174513805b004a009c709831b07aa28bc0048005000e0c647e68a5706fe26c45198a2b00b23eec00b88bd14be286c4cf888d14ea22a4339868d147e17747c74a759c263f3452b8a330012001c0028017117a297c438873300ba289c02d8025004e0c641be89a7058e0dfc4d88a2b18b228dc01f8a75148e32dc4d782050642344411b4a75946e1ccc0048007000a005c3718a750eea3d7c3f8879b149d31663e888710e66002400380051f8a394c52389af14ea316250dc6550d0e1ac445681870351241e50d8009000e00142a985570aaa241c4cf89f30b9a22a44568f17197e06146384fbd8bba0db2709c05d144e016c1a28e129f5f155c32385889f57035c7ee4f23878e075417d46ab9246077a02eca330012001c002805d1f8d0dd6158879080bb01741ba8a5e8b0f0aec20d405d8b0e287c0028009000e1aac4f985f9004a3c8451582d10d1a22a47c1805d1f9d2a76462801680bb0024003805d000a009c6418381153a269a355c587143e28ac1688009000e017400280270b563c8c7ed86111faa0e044d3837514be36a47c186ab11522a767f186b914ea3ef45238fab13bd1aae51582d10b0e287c7ed8009000e00142d586111faa0e044d3837514be36a47f388711e4628ec2aa886700b600a401280230d0e2a742bb81291f5e20fc35286ab1c4a225426d86f70ee93e0e5198a2b00b601640048007000a0fa41f588ad1156268434886930d0e3e0a7f3c82d1fce22b41f48fe29fcf016c02c8009000e001434886930d0e38d403d899f111222344ef89a11fcb09a420583b49fc71844438873300ba22a445687d10576316452587fb1ca601ec16681a50d693ebe02d8009000e00144388faf1876277a1bac37514653f8643382d1068e0fd407383229d9f07547674e8b90a60f247454fdf8cfe12042db4fdd833204a27edc009000e00147e74f238b0e287c0048007000a15e47918d729fb3230c00b4fd78ce622a27eac02500460014095812f1fa706140814fd18eca21da7e7c9e31f9b3f345194587800a001c0048a330b0e278c7e6c8c514a53f2e44486c312293e0e71a807b056a0ed2723c5f11b85161e51582d114660d1c0048007000a161c51f886701be36a47dd8853017217747c188c901d60bf425686730c86251c4ee8d0f0c1a391a7c1c587147e36a47dd85dd0172214c51580df10ce0b4451983471f523e0c60944ad8aaa177405c88531ef60bf449f8947195a343c2564da9800a001c0048d739b522792075c0b90bba03ac6b94e47821e066435845878bee370c51d85870c8602e4429810514560b44519834705ea3ea417e8e47148e3f2643a88710ed60e0a7d4c009000e00141db83cb11322792723c5f71b86) (q (ReplayFast.packedGroup 6 0xc14565845b0e9635a2182cabf00da01ac0348edf10a62b0c3c5875d10e60d14182870b18fa113421e8dc71ef50c163ae8abf00da01ac0348edf01722b0c2aa81cd0e0a0c1417c88e1127e26d45584053876e2a9455d8abf15861e643c5806b00d201b440f883300a62b2c3db8ad30d862b3c3ae8873068a022c76f8f7b119211345588d3d11c20c163c58e7111ba364c62e408b861a0c143858c7d010f10f441f4053904e207c44f8abf0aaa2a942eb86e308b61af435d8ad3159e3f6c3f88ad70e96021c4d989bb0b7e32b466988730b6e0db42c5876508f62ac4055842900a60b8410e8a64810f2a943c5806b00d21bbc0e680871552376c556898f06e60b847b3808b107d021e2eb878b00d601a4036876511c2021c3948ab1131e07ec23d8dff1dbd16fe2aa89b3137632b4669836d0b1616fc5584fdd8e7e1b0c7ee5003816a22526cfc319012e295a222c445093d35ee1a1823f067935e62aa8e649adb10fc23b4ae3909e1d2c6b64adf829218fa56dc43f08e5100e43284028f1701f480186d1159635e456f8d7b15b6367c44a8ad70dae2b3c39a878b0f321ae457188a90ce60422800c349140104262eb86030c1a042455f8abb10c61554427848520012b8e56b8d9f011a022457187db0c0617dc30686110d662afc5618abb154a19cc2aa8fdca00735e456f8d7b15b6367c44a86b9011a022402a805715a62b5c3e486cf0dee2b3c43887d320062afc2fb860d0c221acc5618abb154a19cc2aa873f1fb9400e6bd8adb1af22b7c6cf889500aa015c3e486f71951400622d85b70dd63ffe68989949ffb10fc513410995861a340844ffb92fe25346224ff98192168a6acc75303b235645314ff787aa0b8c1d64ff58f361e12781cc091e0534fe19f8d3f06793fce0b78d4b1fe3004c0674fef84d61e527f4c319062a05b47f44fed87a20f4c0324feb85ca1b5418c83150e121c2c0b6851d1fd30a540324fe785de0bc44f34cc58eca33127f1c37d06fe011a372c5dd0dc93f762f08e649adb1e6c6b64fcd8aca3f327e7c6d50e193f362f885a09f77147c0b880649f530b744bf4f9b87ae225a7c5ca4707ba22627c2c81f103a1e7c27387849f0726dc4a18e890de1085610a872a9ca322247284f7f95620034005800f13cd3df64598b8311762fca459c8b311822e126e4cb8316da37245aa4f6787ba0c641708f67148e01a40358ae3131e3f6a7b3c2e705ca0f6c1ea86d71ece1fc43fa8ae313c209b46ea84f10f293d9e17382e50dae1e3c3c88a7309e20e840358dd49e97032418b4f498ace3e6c6aa4f0981463202779caa5001a003c00589b09d770b441a383209d5320f419d833f032203f2752c16d01993a2640f8f669d032ca459b8b2d0e7e12144df8e6d8fa62cd2723ce3b10ce0c84191820501be2be271dcbb116be2194784405380aa014c20483de99130c64045c09d14ad021e0458087048a21bc121442f885e3bca002c005191138a60028f7c9bb300147bf4dd5800a3e126e9c0051e9533ce0028cf29b9f00147c54c29800a30a2684c0051a11340e0028d028a6300142984da9800a37626b9c0051d7533460028ea4986b00147444c31800a39b23e3c0050f8d01c600280708c570014315406f800a01ba01bc005006d01ce00280728073001401c4c2d800a38a201dc005007529ce0028a72983f001471d4c15800a375252fc0051ba5295e0028dce8f9b00143e649cb800a272a525c005186901960028064948f001460a4a3b800a30b2476c08d011223b251bc17102ca0ec2201c3490805266e4cd86010cca226441e8665143e28ec51385a7133605b418586050199289e28e84729337001451d8665143e20f44cd85a10a3a11cc51b8c15144e226251dca3b19a2180c4f14a3b800a287c4cd8cf3146f199441e85a3146705b444c4a27852a20f43e48ddd08d216842d386090616033250fc66511292866002883d1431286e28784fa87430a1c1d0428d851a0b2250cc5f11c5128460b1814a920f0a14136480992fe27bc436452582ca0532214c6d70e610cae002899b182a0f743df8dd311310a7618b831b06fa07d2087c01713c222f44f4407b88ba1154618405d8b7614942dc405b84060a7438a40598b72292c087402383ae074460f4019800a00e401b82cf05a20b4c4f38da3134100260e982d505fd001e06f810e800b0024003800513d210a400c80231f9a295c014c60d1ca500666d4805d004600642d5890700b601640048007000a3f3452b8fbb0c1a15e472b8a1b1f0615dc2a6883f00f61b8445588ad0ff20caa011cda900463f347dd8a568047008c51b4027917627a2011c009000e00147e7805d0046287c012c6111cad008e0038005001200944ea8907148e116c00c8555109e008c05c858b004e269c1b08028804f263462389871916241c523845b109e00640048007000a009c4d786bb090a218c39c86eb0e26202400b458d817200a200cc009000e00144f98007000a002402e8017144e295c2fb8cef13aa391c51d8023120e291c43a8ea910e20d141bb89b10e6628cc4d380b91422076400c8e531c6e28da011c009000e00147e78023143e175c72b805c8047175c0048007000a04142c68a3b0bba179c2f489f313ba295c01189e9142300240038005002e22f452f868d19ee22a474087f700f516360048007000a) (ReplayFast.packedGroup 6 0xec397509980a6197432c8064a12f15942f985a4a12b20f42b4856b0632078401b5093819205a40b58f4b107a168a848c0531baa225c847c29306353b5e029800f1dad36e602986970d3236e2846c8ab1f320d0a845c8390a3a147c2d3508980a607bc7b6870b0a3a3fa2843cbed07ee2dfa842c6b10d6a145c16650838d1a33dc45482bb082640bc0c385d309861ad2815c0530d1a33dc454840d18e217342e9857101f53fb60298feca0170a54149831c9db3014c52387908a4f014c0078ed8883b014c19f872d20161caa1e7c5390ada19044da863904ff0594815417d917e23045bf4159812e03ea02dc349040a219439d86bb10a2076437889b3137a322c60d82331292238c38b8321064a016c11882fb05fe149c0be827f083a056447a83cea1030ae41104f019e0216ea66ec5f719b941fe02986630cce019283ec2ed002232641b9809714c941ee5f58bf320f322f45c150778cb218fa83ad07517e621fc5e4507590f622145e3507397d621ec5f65071978a22145f8432b80a6002c007832a84db1e543c782b504d941be029800d0016003c4d0506980a6418c83483db14bd41b63c787930dbe41ae159826ca0d3014c831866b1851419e5b4888d17854196029865f0cc23754614506380a63e2c44a4f7d9efa2fba830c05308da3b44383870b1506147c1498064a0bf08143a387168b7b12142f088631ffa26e42de505d8a6a110427d413580a613cc0328657027a18ea058c7650e5502566128c27016204d404a4ca58ece329282dc0f70685275617882ef13a9416600980fca0af1ff445850558d621acc2fa82cca057062c815505382ce06a2828c75f0e55413e208840f1dbd413659b88c5164d412e35e8808a093280c4c588ea9c0f0e047035047859a1ab2822c47b137d410e2fb85cca08325fc50488a4a07f22dc593503d88b6121439c8964a07715542ec89faa0732cec81bcb37206b230c5935033964a0b6459150318a2213f263ac34718e940be0c88412a05b2da43d58b62a057027c0a5502980a622b480588a8a04f1ce439a8b929ba7014c0058dd2a04b076467e4d9b8d76366a736cb371cda2cca811c88920433b1c6b1501f84260cea80cc40f2031407634d901b8fee22a280cc7f91155405e15d880280b30b442aa80df017217741a58fb1129a254c6638d0f122e162432180589f2b3e547d8501599f2298a809c053001a003c00589e4a023137c270851508ed403e4618b72a01b0ab4124500b832231c2804cb75200f230c5da50058d3622b2801cbaf16ea2ed458883cb0f560d6c5004f99857230d27c3c0f90b9d30d60298c349d97223476544038f56100a4e2c7411389108e2f084229eb3155c7ac40698aca01a202bc35100ad232616888c89c331dec70c4d9d869636726c6c7a71b193cb64288f2c94ff0bb453f480180a6058403247ff8ffe01e44004ecb8aae3b2a637c85118dd38de4298f98938b21944e24abb90a22aea011c7531c6d007e00f802280f7007c03d4423869e108a019c0331f0d3d661698f589ce700c47394fdd8fa63f7202bc85f00ad3af61698ebc81d7214c0754f7b90a63dea464c34b119138664248e189feb1af47fa4a1790a6285a210c861084136764338d9c9e9f0d6c7a74fdf90be3f7a7cbc5dd1f2d3c8e1ad8f229e271d347894d8d90a2363277bc8531ded281e39d8a069cef222473b4e2d8a7e38b260fc839183d3ff639f8d8095c71af45714faf90963eba004c851001138be36d8e2e94c721445314de7910e379a7f7c6df1fdd10a63f884289e4317b47904f6185d23d8272ec6d31cb93ad61588eb48d0314d434043a18dfa3ff20e4c1c90741241e0de89069ea71b5c7a94f918a7e22b27b3c8c316f53b165bd8e0b91862f624d7c053001a002c00789ae9bff230c5e749e980a60034005800f13d134e669c8dc69bb7014c3fd81a11a361cb2667c09f199d371e029800b001e00345394d1b80a6346a61ac00d1869288e1bc8a229aff0734226870e9afb11b42d34d0d802207a452b4cfd868e343266dce0b08e132ee177883e8b87170c4384c49807e0d9c11c4447888e13ea622c2e908120cea615c0110199303e429803f19fa285a56bc2e114ae367c0088d3e95a702e41a582fc959f03241bd8318959707141104ac383f6336a55fcf9113912aee1a481d91bb6330c6d34ab1837a07d2556c3d511352aa630485a2954b02ac18e49b58ada32ea4d6c01101a508b61f5822c92fb0dcc43948ed85a20c920d6c6c1035a1bb2471c6bb0e2923860fc81ca91bb0b847ad478b8f5e35da340c441093d192e2b8883e8b7f121461545299096192c182c4570b09014e0298d7e82131d7443940b581ae33fa046c41b03860ed2045c10b135a1a02044c5291d8901f62ba8c4880db1d64035c03f06ce25f2034c83d0ae2033c18d405787ee311202ac4f90c71014e6be90030f32023404480b50d6619cc03e85d70bee180c306861115862afc55d8aa50aaa238c476889900a601545678d671332315402b8acb0e72042202bc4850f6e2b5c569873f181d01561db8abb0f162b5c036805515961d74045887280ab2b5c55f8ac30aaa1e643c5806b00d2015402b86e3109e116c3a587c90dd63f6c4dd85bf131e334c47082e10b1620fc0558d9314c901b655f8ac30aaa2aec3cc806b00d201b476f88530172))))) (q (q (q (ReplayFast.packedGroup 6 0x12842b38f49073e050c1d580150c7213b423980650ede45440e0883e95372f4c54d8add17ba2c7c5aa8b3b00b70b4402d515180f20b2c14b514f8db620fa7cecbb517da2f645f0914d0fca3e728a6cbd9090a2e4a6f0c85d1bc136c66d88bcd0d862f2a89bcbed116e2dfa31ac87b10fa2f9a11fc23f05de01dc31a86d50e0612847a4846d0756072c858913689431a1431a9145094144ee4318de0894344ec38186d5047e0bbc00a84710942143c7f7863d0ffe0eac39181caa2771b541778df28c6b005489d8f49229a13b431a852d228611ca8a6d13b0ace44fe3428638a2771a1400a847508ee133c28a86ac8a832edc5d78bb51b2e2eca11fc2ef00f2005420486970a8208fc89d86d50ed21c0c3ae876b107e089c2b381cb08e20eac287863ca2771a5c89d856718a3314431c513b802a1a5c23b83e308ea145489f84cf22754526424884b173d451e8a3886710ca2ec28a3cb4710c62d322a0c54109da429c44d45418c7a0e7c44d423f85de451c36a823f0ace20fa11fd1470e061b5434b840905de01e462f823f0eda089c0e583ab18a218f211fc7030daa102417780150e6611c43bb850f1fde18e431e85530ada0eac1cf81cb047e0c542a0914922972fac5c188c517dd45260be884d22822d4c5ed8b9517c62fa45db82d1090a21f48104541967605f459c44a18e061b54177801508e2143c28a863d0a820eac25087250395451e34b8c5f0ee245162669143899e1ab28a0c85516a6219c5db513f8c72159c23b84750a2a12f42a0513d8d12061c357513ba1f21ab289ccc53064144de15b841aa26b1e6c899c6bd1eb944c65ee8647177d0fee0ec835b046901562b9805487f30fe41fd8c0a888b20e436785d10b9e14ec222420384061fa438a512f8d1e1a2c87dc00d21f544b628a851b0d6d408636190209a230b8c6884d69909e35a26c2c8431b0944ae2b38f491b5a18fa894c65b0ace35cc44a87b719e6058c0b68f490c7e36b42d348b391662e0445b8bf0a24f23ac2c28557175941863009060a24b1fc445851098d9e0844884512383c631f218ec1eb0639448642c839290b7032484b485590b62154888cb511cab23145a04e0d8d9e1d843954859826e395242bc6db0db2279a42ac85910aa215c7069110a23f0bb4175899aa0c31b3c3af9060a22344443fd87fd21da104434988aca22322ac454840f08221a448764e0d90ae383442a5107915e44441a1872719a1087e34e869b223e087c883883b05d6444c3985107843e0d0c88385cb1c5d447e176800b043e416a706c68d1a3e22b488d840f082238340058a9ca23b03cc2fc85d319ee22a42088c70a237103c208800e9507169454180cc980b1d9c2478c04a2331a444545117918a2cda84ec7fb21392a7654e89e8a22b104407783409eb302e45ac8f591705444e24c803aa22303e486f51079d260d0c82d90df21ce441c01b510f8bd217945774e9388223a4a886c44f1d95442e22b899ea1fb43e487e51098ec21cb2883c4990e61441635b868b0599440e16686b6a20303dc87350ff8a2213fa42ac8551c7943f60ca853f057643ee005800f13c143e629f81950576003275fc19d1d7d43de2268d96a1eb03dc2b885d4a1e706640894e3d970a23145f647278d3a03e420880751aa61c9c71e85d50ae201ba878c2e106de37a2706c21d0db600343fd8e0ca1df05a40d450ed801e002c00689f2a1b70b841b790da99a3087c66885d48a4712cc29184b690af215c8758bd885930924123828b059143ae4628b7aa03f0b841b7901ea1d3019423785a0a1cf1b6c36c8036a1cb295c06790e380be07d2870c40f0675437e3fd87fd1ba543760f88fe90e1938f671e856f0ba9124624885d2826b1a2409a50db842e0cfa86cc51d00c9435e2b38d550c72050c2798064a1ab0f5c41e88970512149405383b29d6b20e43cb8a131d69434e50a8a2d0c261dd2868c37906ee011a867c5f10c594336332889886b30d64576835315d10d661b583591681432e445888916c1083e754820f0071432667986ff02da16a2863c897112a43163368dd494d73cb46618a6aa1870a1c13850c1834a10440778196a17f078c38550bd94c6214435d8cf89cc31cac730872ca177011c26d426784ce003285cc8c5176942de41e81e507b60c6a85ac7310e561d7c24e50b38ffa22aa858c21d041e1dda719d0b107b60f7471950b1907a0c6c854859719e6226a857c565176a42b64628b74a1570ecc0c6814ca15320f4065831aa14f0f641eb8064a14b226444a83d919e5428e27389049c6720e40328cf31c650e1618a8385063542862428daaa13f0d3c16d81fd08413eee424884d16612aa605f8aa880a7014c7dd4fe380a63f8a7f4c0531fd13e2e0298f8a9fd7014c7f5400580a60012714c0531c5137660298dd89bab014c6ea4cf380a633ca6e7c0531b9d30a60298c289a13014c6844d0380a6340a298c0530a6136a60298da89ae7014c6b94d8780a6361a668c05319a130c60298c308f8f014c3e3400d80a60032005c0530015003e029800e9c7b014c71e4c1580a6305252fc05314bd1f3602987cc9a6f014c69b49cb80a6272a0d0c0530341011e02980468087014c0214c7180a631c2032c05300c9291e0298a469477014c51d452587660eb40c68524a13b124c397509b80a630d4005800f001a) (q (ReplayFast.packedGroup 6 0x36e48d886f911821da48de8adf2342106c174883f0ae6370a8d0cadf234227a400791a79fb2404a460c23f118226d26dcc07905660ab48bc8dad15be18fc038839f028611948dd48c19182128229bc00b0a6e2b7e2ba8ade918346c420591a70d2e36e44f488c12025469e20591b100fa469c8d089e92026230476b4cb585ce32d28e1d1c31752214c59d51c3909a212c595518390aa460c5f851c1900a371a8dfd1b917553b067608b3ca37b143c21d84709c772d1c71d8b10936b22544da51bb852e01924dac9b520f546e65cc85d9177546de5f38b9917da2eec5ef84850aaa1b0c3e989bea35721144208ba8943b0b846cf833e8003000450e49b5897a1be411f91ab0ace1a1c4da51ab8d0e46aa8dacba317362d145c38ba115e2463c5d251b396ea2dc45bd8ffd16fd46c603b8dad22d146be16983b9072546ae11f91ab235e15cc2ba917900de104a8d7c63b0c7206346d691ad80f2104a8d5c4bd0e061be411f8411136a20f42b98575007200d401b91a7067e18f4276814b00c2058c0af84711df20c6c267876d02520e2a4dac83f0c7618e405291a6897b12f44da823f225605248d3839f113641ec2b386870c7146a62f88c2ca34f36b421d8072936b22544da51a385c20c627ddcfbb2345270e4e188a4a34b12144b251a397a6214459d49b5936a41ea8ccc37710e945b621c849c936b1a1c4da4e1d971a2d2c5e68bcb175e463c57b49b5897a44ac0c684ed0ace18e4287843b1c3912f644a84bc916715544df44bd916645b41f19169047e12f44da841a9f831d947e04fa58016005a4dac4bd136a3e941f1916923321a14007519988ea1d8c3708d990aea385a83cc0371a7d3e961f1807d0c7215cc70bc9e51f4a27824dac4bd0941009e34290fb001e002c0138ed6897b45241f19169097a1134399840923423dfc4f4800f0016374c809847513be26ac4da87a321da385c43389b31916230476b87630ede005c29389af17ff081461148b3a2da0f8c11f82bb056e102c20291790c7e18e40a4839f00e222744594bf797ee2d4c1a38b8097ef2fdc5ff48b3887e12f4226873320f212843b1876f116541e68a487330d061cc483c8e1b97ce2fb470d8bbb17be2e644d98c8b1ff945b611f919907c645a420c83e3234229e48b651a18d2e18e48cfc5730aea01ca53cc00f001629e423b5199912a46628cec84f108a2f428cdd19b110e220c5b3519b96de222c5f35199847e4662276c09909d946661f191790c72465e343907aa32b4574807915d0aaa45fe4618b749c5738ac5b6888b17c945e62b9857500e13c465e98be51e222faa70dce1b17e52386266851508f112f625e843908e908fe11f88e1231600348bf9179047e23848c5800d081644ac1cf917b913641ee83d8f73a3023dca8b8d17116ae21945ef5179847e23848c5800d05660aec2b3917b0daa1c0c3c88dad22f218e28c9cb9717ca2f745dc8beb1602463c5aa51799a36003415986d522f146465f48bdb172a2f8c5a98bb715fe463e06f85bca31b4634420884d167146365f788471675462e0ca818d1aa946261638b78a30f0ccc43a518590a21bc28beca9122fa2f4a8c1c85510c22d4a8bdd17b22ff1b7c8b9517b80ea23842b38015002244ac0a584ed00c238768b1847291c308fc00a8e1d11c21b543818aad22de00340a381950c7a36b4279826b08e21e443af8806a2df0bbc15b916b84ca072a556c40b081a0032470ce1d05de08fc00a844d0e6611dc1f1847500c2018c28a8fef099e134c3568195001a346c132840b080a45ac8b7876f11662ab48bd88e0916745248bf88b320f3460483c8beaa30322d489b517f8d0637928becbe50f362faa8b7c195001a101420582651a360bbc00884a1155a034c8bd81cb03f209048b7810302563d8a8b7c56d22dd45ee41c916f91360e7c31f516b84ca0bbc3b186db0ece072c0fc8aad0941459e5ec913d917a2dea459cb2117e62f7c5f38bed16ae386c10289b31916308a31ac6351165387600a8011227a20e437c847707c6018470e8638a27b08fc8b584cd099e45bc38191671b5a45cc89e800ca2e70aec1598790a2cf459c8b98195001a346c159917983960bac3438414a2ef21044258ba6a2e718f409e800d1a360acc0e5883d0c7145be11f916b099e005423b83e322d201848b3806322de45cc3b781f922eb33bc20a5173912a1282459c8b317e545c642e8861169945be008814b22db1a1c31e5149a2922f4c4278ba8a2d7005423a84710daa1c0c030850f22cf459c8b4c195031a18f28b3c011001a346c0a582b30c7e20f40e551658822103c0064c5180ee01e420c44ed82c2052a11fc077047e01e420c84ed0ace1a5c6285163899e168a8aacb33165a2cd47fe8b28a2871cc40e2883e89db00548aa84ed0a5a14dc8a18470a2c304ac096816701a5457e3618714a2a721548a98bb6a2bb2e942aa8bb4a2b72e8c3618ba0a2ab08fc03c807722aa10628accb5f0aaa2d728abc4cf097a17328aac23f00ee005400886972276052c030815f08e2133c26686aea2a721544318bdaa2771a5c31e4e198de2386459a81d91631378689d8de117753df6420884317a522ce43d888317c912864598f7c847f0bbc250856718ba1a1411f515186fa0c527a4ca9117da2f645f08bcf176a45346f087e51092259211fc2ef047e) (ReplayFast.packedGroup 6 0x4836178883ea41714ec29f8730a413097c0e5520785a22d447968b06a40b2fb45908b5705a22712901c2d120410eae1d58b1ea38301c4039806f238148068438b50a2d720f441c916aa3ff471c5a3426b84d60ed270ece1d179d47f628a8f62a2d70034106916aa3f7051c344863c9e03121478051f9895641ea8fbcb4510962d528fad17904dd45ae8b5800ca3ab475407e51f3a34234fa8dbd1b7175547c658289f7164547be5b491ed91862d626b8d145131235c28f5ce3707863bda8f4cbcb162e2dec5318b32a3cf0b841b991a3107e0704532518f96b62d945b48b5f15d62cfc8c78b66a3cb2dec1f58b4ca3c72c3c5b98b2b0f563d3a8f0c31b062a0dfc0674cc9907a18fc7728cc8a3bf127c2e94dcd840a373288fc56d0d0618e27a2d11f107d178e19d8117068512f625e8f450bc62e228eecc351ba60d028edc53b093d476604f80369d5f3abc5b751d5832647528ebc3f716b147560c5863c9d633ac45d551d38d1218f40c186b2931313dc4c451d1967a0d7c5c24e9d9d3a2dfa8e7c2e106de0c528e6c163199144fe27b913e8487010c1c38242a3972ec41b68af8843320f41a18c35043200e24dacb9315fa2d448a68dd6872f0e5c5db8ba70bba2bfa1cbc9b51736178c57842a1872e0e4c15082569cd739ac51251c996be2d1c5ba83eb1c75471e5a18d671699086641e8219068546ae41e8e3122f145de8bb91ab17dd47164a7895aa3772dfc1f58b50a2eb45d45a25189a3122c528d8c2d916a546a66e38e2f14e5468604b8036a317210c5cf517587d62dca8b1c38914c945163c782b50f2909763fc825c9a032ee45d48b3b1a022c0287ec8b516a141b645a8b7ea0672f444288b389fa72d641fb8b3e9e071b7c1308794918318e4460863e9d2f2ee45ee8d67172d30266df903294cf20f41a1833b06e23c22460c18f09d912f657985df15dd11de0978a671fa604aa1f0cf0508e6146c31c43ab83b22cea1cec00b02950e6e1f58b78847f08fc3ed87d517ad08fe5ec87e517c1009e11f839b075615cc1ce843f0876009c28d83e11efa3e6c83d43e18ae63a5c460439b804e146c78184770df21c0c1f042cb88160b2c1cd883e88ef009c28d865108ed0eae21f843b0ae61e548b98c09075619040ca84bc9e07009c11f880713973e6c4e54e9788161a5c00748c1918219021cec195073938b641f82f105de30b245fce97175d22ee5dc8b3b16aa367458043a78322374a1cdc3a707360a5a1f0c6511df101f62b9807c855b20fc70182e700dd01f600984f900f908fe11f8703004e146c7168195117e3c0c45d86850cae1954350800f00ca0acc156829722ea0f8277dcb21167a3bdc58148bb9e063bec01348b9917622e45bf4f7d8cae0192781c6871c593bee32a84a09dc32ea42aa8bb89c5b009c45f80130ae610ec03e4e0f82de05c418d48bf804e194445f4dc386de468a61ecb5f01be2baa60cd155166d29e65f28b9717722f747fe8bea947f0aec45448bf847e1c0c37c88bf004d26d62f485db15e522fe32a851b1df2201a43dc2d91389201e0be853797de2fa44618b8082fb05f45c188c517d5133e1b891a2897b14fc007447587860efc593423f804e194411f441b8eb601f21f1cf7d17a221245f7407d80fa19021cec077031a36b4320423f804e19540138d4507c641ec009807d0ae61a1c320407d82ca06340a54027847e106c25e84750df245cc1ce807d08ce159c8c588bf10f614dc03980270eba201c2678790917f159c43d88a7187a1e4243dc5671aaa0ea447f439d9dc20f5c1ec839d00ca143c3ca407d883611d437c9173047e01f443d8195117e1da401348bf90f6065425e841b08ea1be48b9807d047e46f451f853f1832009a43dc07d083611d437c8703097a015445f84f31df2128203ec4750df212f420d807d114e28fc3c88631099f0e9c47f407d897a103420d84750df245cc381823f00aa01f445f807313ca13cc77c817d1dad11d625e84750ace133c44d83d707b20e7c77d8064899f26d423a918b097a29e42678537083608fc399887b08be385a43dd18b0a6e19cc2b383e91e0a28fc31f87d10a7e43f41d5800f202621ec3ca89dd004e1ae436b89af10ba2294505892f121e46a487649b58d0e29e2267c4750ace12f420d823f057626d451f84cf1e0929e623a85670c7245147824475897a106c11f83e322d22b7c45f89b5147e229c29f800f08ea01cc0138763100d28fe3c7879310720eac31f49b58576302403848bf8c7218f441c83ab0f2912f625e88bf2316106c37c9173083222fc8c5841b097a1be4236846f0d0e159c8b98d551b86052c0af863909ee0b3435948bf883612f437c9173047e28fc0ca8e2d001e002c4da8769002e22fc44a9012917f065400588bf1dad28fe20d84bd0df245cc11f8055136a1da453c8dc3112a28fa6e1c5751c1e002a53cc18d00de15d431d49b5a37a26d423844bd897a08fc20d8a792316106411f841b14f2462c3438aa98ace18e431d8f0509da458a25ec23f083629e42b382bb097a30247818071099f133c2668aa90b4603047b14db9908e210c5984a7987c645a425e8a79233e18e4716853f1ada018c8364a7987c629e4007863f08ee20e44dac06304d912f615d825d20d9106e44a84bd136a1be420d8567225623061d4883e883708fc25e8703136a))) (q (ReplayFast.packedGroup 6 0x45fa929d14716d22ed48ae8b93229a2bf45a888811bae2aa44ca51ef88223e646e98c989eef45240af87330eea183483d84ab19de22a48a387d10ff2104c0ba818724a609d48f786bb11023ddc3d5900f118628c455a8a7716ea02545a052d9a5b22dba96ec8b525b93dde58d8b5115523dda94cc00b25314b8616c8b42a5bf1fdc83752dd96362d445548b7f129a373296dc1cd0156468a96cc8b516d14b5e1b08f7a88ef03241bf860b08ed47ae16991ea9c6f38dc77b526d9bae037c1aa926d13392a3616c8a8c9a67245c48a4c878bb217845784aa588b634cc16789011366261c6438aa50b1534ce22d8317062a02ac0e68d32a5ab06ec01c4f359e6a2c42969c3731c060b848f3883f1a7e1b748d0415b998e056c47552d197522dcc45b8baaa59b004c07d415b82b6162a340c5f70ada32fc2e6868104fd4a8e5b68b97163e2e0c9518b548ee323f441b8c5512aa243c913415fa42e4b34403865502be1dc4244c7b71129025616c86bb0aaa23f441b8f5d18aa117422a87130e2a37e4244820918b6025460552cf8ace196c6d452cd900e48fc90b43cf91520f3c456465f8f82197c44a415b82b6193a965c48520410f3e1e7901684ff18e413f8640a5930b4c4299020a4e3222c169883711fa25844e891af1c3e04c4938528981764a227dac0e501663ed2963c95b07253a368a98e8d176d4b163e181e70e194b0e5b98b27142e2bb2960c53909f94afe5ec92bd96fe2d446e68b1aa5772f5c5be8b4f1b9a2c6291fc65511524ab495d857502f222b4508923f202d4aee32a8da8a47f14e431e51ad8aea15cc8cf923e89eb01dc8d6414b80ee004c27a814b0c81057e32a84d511521fdc3fc815f0c7a4ae63c68894a56f0fac7d852b593d20fac7bf52b381ce302a8e7c1eb239d4ac65bf83b9166d4abe29e8539089601ca956c07700ea200a955c91b033d4aa66e7878d0cae04f431e43cf8a7a0f3a948c1e900dd387e3618e1ea3bb1aec4804d7b915a0aec94840efa3ba03bc1708d7a825b061c0c8812c9f47002c0068fa313552aa68ae929b16a113b655484eca54f2db45d48bb916aa155416c8900918f018428f88c6a54b2ea45dc86e516754a7e5ed923d253d4a8e24292a19b9a315c82f415f8306057c1ce4fbf830e104a6aacedf078641ba276cd5509da3efa4d4c4f71351400616c83c320014a7e6e68b52a53b222c939529b85b225fa03fcacd00fe2ae294cc00d001e26aa94bcb8d17962e7c9098baea52b2e845cd9235170d4a4e20788aaa5231044809524f8d2a06440c68641098e493a947c40b0f8e01c24c4c6dd09f22622282c05f0a094a3634a88a894b715cc52d528b881a2ab4007800b13d54a26059807a82ef05dc0cf52878cb6159c44c889507aa375428e851311823efa942c6bb25091986523866114762262942cc8500f61baa636c24d18d9396e0a48072853f0a7c72d528389f201c2940c0c71e5d435e5bd835f166541968329062942707ac03249a99426435a327c0511352193a107c5730aea083a1a6c34d1b1549fe5d2927d916a2ea293dcbb5116a2ee293cc6091ff149de05584cea4130bbc90452758de2330c67e457b85a2220c35d81d9069239bc2bd89c0875f0acc1d7527385a62402938c4e50c7949be16980ea918f18e4463863ca4db2554193526b929a0c822bdcd131a2e15ec4bf52698022033a933c75b241912d62b385a0810b2d7c1698b2c80ff021403f8ac1090a12d2552c1cd154949966ea88988f8f1b7c17787c6a1af426486b45278016149a926cdd51135296e36e8a5a9563159c300924c850b0a14558526382be06a2887cb1513ee2d2a2f5d10f15e217ac5c340bd97b202f45f050dd80c64372930c0c31f7d497e16c91af18ea05ec0488c52a4ab01dc3448db2a3e70b8438683190da61b548f94c4d8e021ee47f444c78baa131c2e7454b8f323132282c56701964952085c10b130a12cc25a85050a95497637f8026a4b715542115259880e10140065257840a39bc1688c570841495684c85a6a4a73df426ac6b309aa1ac276bc00b1dad4946006800f001643b42ef89dc9fcf0ba47f34f7d8ca63df2927c6810ba93f1e0078dd31f8d493632885a0a497176473250f5a1ea492a3f2c7e5137d492e92585d49ad735ac1d982b304dd492e36986d5006d49262b9800f028e1902923c077248b061484252439c423aba920cb1117622ecc5a3820522bd48fe0388802a47b21545ed886516a548ee7f682e323c148e65878205168948de8af8719090a2e4291ac6bb121d47e601d80370ba5009e01384ab23f248ce32a907aa4630a1c3ca522fa2e22f7c5908be7170a2d5c5b78bff245b315c6e6522b97d621245e752299d022cca6decdbd1656213c598522796b62c345c78b431b9a2dc28cec2b505621cc212dc3d704b5462e8ce918b174d47e644a91f8a44b1a14344800ea4470b8c41f51b3a3662df28fcc02723f148865d28bb516a2232457e521f97222c645d98b3517462bec2aa858d243b17642ee8aeea4372e345cf85e715ed48661688a009b1f2d146c78af087370e6c5b15217917238f65f88be9117a2e0245cc8b91c7922ce24285d91165485659581d9161d484e2aa8d6697fb2ff41a98357161526262b98ee51312451400751b7a37e46da908cb4f1766232457d426b85de09aa907c1470769) (q (ReplayFast.packedGroup 6 0x2da45ec8bcf166e2dfc67292bc841f2c6c5b48b3716fe4ac41ad82d3041d3556598879b1669335e1b98ad689ab0a4c44b4037806e135432a81790cbe22543db8cf314b7058c0b48db30c7a14b43594a0f970e214c59444f39ae6197c6ea44d5806e13cc32a8179112a0a546e883df0f92058c0b4863d0d6613dc26a82cc918f184c72b47cf9e6e1612279c03709db19540bc88951baa144c28c91d3118d060e149900b03060c52263cb1b17c22d4473789c912aa4af20c1c09b019d00de01b815f9d8a2f7201bc15f030649744b6815f03061da483d87cf0ed6497401b873309560fa445487d1098e451c2768b6d172e2c7c5dc8b3b16aa12141a482051b4a1c62276c15f03061da483d87cf006e49743b584c723860ab40af87690f9e451c25588a905761f443b5925d0e661fdc83c84ed16b641bc86981870c224212276c76b095622a43fb90370da2302415d83e90ed2104c95481870e1a421450786110f2a13cc166900f09da2c44583805915c913b61e188c316e22dd471b8aec898f470c01284c716da2fac5d48b97163e2ee459d8dc917060b4c4318e2b0772335a263c8a90fa2470c2638a5b1c5640d48bf886323da1ccc80783c305a613b48bf8cd725c913b679a8b0d162213b458c4cd78e66155471b848520422bea52dc8a90956104463882bb0fee335c52d90ed209e45946aa800b1de60b4c4f589dd1c6e269a6e4c8a90fee35ea66bc8ad1152406420892de9563374c005916089db1b0c1e744c7966e2da45da8ba516362e4c8f58afc879f3b1c4874183879e131c3288ab1099a1acc66b818309d932d61f5925e898f057c1e785670ca225b42768f051dc90f3e0af907b079e15b426387cf8ada3dda1e7c037079e30247dd815f228e32d43b787cf16da2f4c58f8b5516760d241028b831b9233966728a628f9f4ba40af876f0f9d32d683d80371f761ccc30a8cb514b22b745f58bd317522e5c5dc85b502b532d61e79147006e302483d815f1f761ccc65a8bcf173e2d8c5c68b4b16622ebc4408485078615548108bcd16f20d1c25584f511521fe42098187210a184457b80df095932d61e7914720f600dc7dd8733196a403c6f5c5b525c532d67dd85b51bd50f3e83d815f006e3eec3998615079e12ac45485050ede32d45b68bd3163e2cec5c18d7b1e9e1fdc8be4cb5a5d21f3e3e78e0323da1bee3d586bb110232d44318555118640dc58582d30df5380e35d8b69176a457458d8b3716fe220443182d3202914163e88fbb0a0a10442078e03179e2e7c5b18b8d16622ebc440848505a6218c2aa9021179a1fdc88d9165001626aa701c7d11aba380c6f54e1790c640f2701c7d125c6218c8bf4deb8d762da45da915d17262cdc4408863246a0b4c7634d5da01e2e921e7c15f0ada131c2b683cf115a406480e84111f8d32d659682d320051f3e5d291e316b91bee7928c3e8def116c7ae4681976a2e945e7903b1725141652c8add17d62f4c5d48b9702b62ee2269d2a51601083e5da8ba501d62bf201bc20f006e49744b6815e838f1b546f54037841e00dc0af837d182500de01b820f02be1dd40e38f49228e134c8d642ad855a22b2269c5670e66380c4b6844d004e11a422f84d30f321f3c14a829308ee32d44f289f31356269c4d889a113ce1aec42486eb06aa037c16c82051ed626ca0e3c20f02be071c8d64449847e1f4c5f341c78eea159c0e3802708d2117c3e78295052632d47018e16838f057c3ba86070ace16940618e031c2e35741848874806f083c2b3815f06e60b840e3925d0ed6141413f90dd213201947e692610b42182c1f2831503d234fc01b84ef23a909fe37d86f723e5071e170815f06e6083c2b386811e9220fc91687c50eb6009c282827f0dc2071c0e08c991eb6468c20880c901f909fe170883f0296112488d827f19fd48b645688a920321fdc8f746818d0246b63e2802712db159c32886030b411a0617083730ace380c9698d5d0ede0f8470b9261018642640f591a2841f41ec4b6820f09560ab645484f5202d083e4b6907b02be083c3b4925d0da21a0425588a90ff21fdc2518a5b08264aa4156870d0aea4a4283cd1470e662da45da8b1b229a2d441028719245a2dfa686c00d1f4925b683d815f041e1dac1b982e120f2320c4548ad71a1a46b44b6507985c249743688c4d156647cc2ba857303d241e27c4cf890e25434e5af915916122cfc5758485040a375c4dc8718a1770b94686420f841e41ec7a4c56d02be3d243b78f77915a0f3c454924f203a0aec7e34f498ada057c3ba84c78bf6131c70dd0290b99106e22d8b98841f45240af87330c2a083c5b68a5915ba2fac5e98ba917721aec431907b11521f440ad8b970ede183458f8cef17062d5491689f682b71554431845b0bb248d48d289c10f5e1eb40ad420f9eee1f14013820f1c364b9a107c15f095622a4956901718e214cc29c8f4906fa320c27a82e1041e20fc20d86389e931dd4869860d2175386e7bb815f0e664b743b78e1b116a49fc5c9845b1e91386e8a48bab1732116c70d52dda5b237847bb8db11c56452497692dd1ef14bb60af877525d718346774f779eee4ba65e788c316f14b9e5e788b517a93dde8a4815f0e661aec7bb876f06fa41ec2558c8311521f443fc87f723de451c929900f25c74b8c972c8c316e14b8e3d5845b234a) (ReplayFast.packedGroup 6 0x2e62156d2a10f32183495182ad1d6215548ae88bd16e94a8e3cc888723362e143db8bd51e9e2c843edc76f10e10ab630692a110a60b4c480883712fe26cc49f895514120ab495192a5004a46ac3ed92bca54b0b4c4388769188230fc9318b0aa5470b4c5c2928d164200946e68b56855b0b4c156926f251a46ac91087db8fb62292950cb7317564a4645e8ba4a51f465c3f4528d970a35845814c4196f2358457b4a118c7e3104508528596060db45ab52758016003c93a52818016003c00689dca4ff0e046f75275801a27aa938c7d3174549be3b78cd8a4db24fc65691cca4c70ee41698d6114c62b926bfc013002a0bca180c85301723c346bf830095a7214c569525f93a223f23f4c03717b61fa432a925f0d761b0c5e8848917c5497e3f48655006e2e048a98bb7174e497c5e8889517d21edc45e923f17e1497e32a888f16d60ee4169855510a62f6c56c8a550c2a2fa492f88bd17c62fc48af87d10ff21fdc0ad8ed7172a498457f8d61127e306c7bb8dc116a5498630781a50d61497e5f4865516d62f6c3bd879b247e49c41f88bf0a4af214c6bb88d51842248c05982fd06020d6c0ef525387de46ba927c0bb0b1149063d781db19090256427809482b7213c0ad4057910e015a7dac8531f6915ee429857a80b3214c02c40efa03e03ba8d2c739234911d6168847494af15b452b427f8df209fa10fc40f043d432639c90c897ff1d045ff4f0d90a63c3282dc2ed20b530c68948c309fb71fc494686d71fb6347c454869d248139be3b786131cdd490e3f888a90d0e1b5c34888ab032a490668d87311b8e0acc3cb91730a26417289cc8630646039c0729138812b219c04a4ab78bba2ada0adc74b02b532d64328cb49cd32224734523790a24a12841c5f521051ba642a86e880af219c02b43cf90c60f3a91ac86325453ed64338fb48af721942bd50238d86408a02cc86700b148be4289274a45b219c9364ead90a63ab2077c37b01dd469643191a4a43b451c9204d01a3863402607c361181d14c6301853088eb214c23a521390ca4a8213fc6cf04fd47ce4319236a3df0d6c92b4d6b85c635aa10fc7fd043d450e36d9142a123018c8484f8390a23e0a6acc8511ab13dbe1718f6e9ac3214c6b04e17909e385a7d1c00f1f4547b615d91ee9abf218c6af50c990c648d24fbc86513ed2ffe4328bfe8b1b179c2c6489391264322101c6c30405243e431890ea0bf219482f432b801a0caa63ac2d118e90f0642983c0a3d71814940434d90aa0d328e6c5d9242543d63fc928e88931c4422450c1907243d203ec07d00a937364328dcca0a31a4c86042c18db60b026c2c6cf20a11cde39b8d84a23b1a3488e50778ace41da731c8611cc5324642a8c9090db215443651ab871a490a546c6831519460636a92c4a2bf1a1c45444b58cb612d25fbc2f517ed44be41c91aa897b21a425e503d913e46027f9c68d225d3c262cf8ff287470e8c8e649d585c627522e3c5c71e11286e21d8a1a80a70a540294eb78f6e3ada3f4c037100d083e3f4820922bd00de01b820f207a19542768179112a3744523816302d221c431e86b30c1a13dc1664fc78da21edc3838fc70e11478e41c857318f9472e5ef922f0e822c82554cbcf109e2aa28ded1cb169946b65cd8b7315e23ddc5a250dd97aa2eec5d58b6f16062e147588b57109e0b647c08f76a1a7144c3e450798bfe21da81ec20f14b719542768179112a0a546e88a5b07bd40d65ea8735245d3fae17e929d127d3e561dc929d127e35826fecdfd1735083e01b8cc1041d381e70387470e7e2c6a703cb930e822c326e4c5130e0d232e2af88ca8c9f07a47f545058a0e193a23ac0b906963e52156c6131c0d083e2828475041e2e0c5d48b6d006e470c59d82d307720ab47278b011ac2251462a907b1b9221c43068a78855b1414156907a9fb31844737420f8a0a083c23ad07b006e25f4156420fa0f6470c2828037095622a4439887105761834156841106ee34dc1078b7b16b22dfc5b98b7516e22c9c4f488810aaa121416987f716fa218c810420f8a0a00dc43982ad06ee21c42558611068a11d4107900888eb230c5b4420f882222a410786d10fee3bb488d91651fb1083e23a90170a6614e46ae8f49120e190c107926f2069241e35992630c790ab601b88710c1a12ac45482bb055a104c36892a90e0e1c248de8906a06f3c941a88ae6a02b113c739500383d231f27e3d1bd1ed74514483c9070f2937ae27a88b08a0b1414546907a8a0b14145dc907b0a0a2f745e98ba915ba29648a480370c2a22a43e888710c1a2e5c39c815b17d52a362b688798bee1bee2e790292085141628285f71eb514169748d5d229200dc2828b65205a4b645af88a90fa2385c7e18b5a8a0b3b147b586fb204e41ec01b897d0c2a12ac28288a88df7451c7b58d5d229200dc43c86110df521e68a386bb1102494c45a87351bd62a3237dc87907020dfc37d8ce49eef0b641a892b69ed718347adc03710e13d264618afc9e6f2ec490e8bb116662c5c57c8b8f0aaa16361b0858c951b3ac45cc8bbb16062d5c2428a8c9e6b116c7bd4f25868e0d2c576405785b225fc4a680569d530a440324a5785c215d42b98ea925aa295a763c09902c2033a737c38110ed380e35d845b0f9d36965998b2b16622cb481d8b288d031a045ec4ce59636)))) (q (q (ReplayFast.packedGroup 6 0x26bc80990ed002e1eac70b43a98fee14e4299917d120e4c7498d864311861a021d2c3a5044a1a1c01b84ab081a102420588a9151a325402193030b6614e429989070752194c32b8f7d0aea48ea1d2c2250d0e00dc4e584ab081a22a454685050c220e943fb85390a66241c7be83a9107a15cc8cf862f1a96079c12f8fcf07ce0eca1d4c64102920ea48fa883e874b103420583e91dbe2aa487a8da3202643b41d28ef28a0b1a1c4e584ab0812102c45488710ed6497411384d30a661ab47be85051072467c0f392088a0b14e465d8641029247d495744d3881a0fde2058aad21ea003c00591a6857b14bc35a424b808a0e048b04225844a1a0c9898036844b21a4125822520f61954156c3d511310a6e3618786844b0ab4112933126520a6c737907b0caa226444a923307ae429c1cf851303f218fc41c916f22f10a6e998822507d20ab430a932d057a0fdc14d906d079640fa1fbcbab17762e145ab8b3d16060e961e58474857b2ee45d48a5917e62b745c18b5516762c041fb8d9d0bba0f241e3894d198e134c2828d00844b0ab4112932e853749ec32792d107ee22d49888475207d089683d903500f24cc499482ad0c1a195444c88950cc239bc1db83d7214e1e643ff90d30536153c28e83a5057a089400a84a509b21ccc2bd8bdf170a2f545ab8b3d16424bec90c457ba6664bdc5b9857b16f14bde45e92f6a6672d0445e8b50a06b0ab4999932e87ef2e0c1fb9034a6674cc499482ad20f648ce4e586611cde1a143448edf21f626bc006800b2532149c39d9232a6630ab4012932fa0f64cb6306865511320f64853932b8a9e3d8a994d0fd20f54c9e5ba8b4115da4c962aa8fbca3eb1b4c36a807287cf42241f343a584ca0e948fa863ea6470b441e7521fa43e2f32990cccf076915ee5bd8b0b164e2df42bd8b40a467149c4f4800f135e48cc7bf531d96e62dec5ba8b711c2e2de298dcbb917522f745e98e17172d496e7798527253243b494092751dbe15542c65233a3de277a81acbb917522cec23a8b009c3b005473845b393d243b49409275135e3dfc779925b0a4d0ab643485b304970ab412545b3a46641ec9898673263a4c6c2d99035112a1e646bc823f236a387498f92a51c2e459a6bcc6111f6e32063ba88708b6741ec98e93130ce64c6c11f90351b621a243428899112a00941ec83d5214e144c28c8adf1ec632042eb85b325fe4c7c9528d791e6f4a445b94d799af23cdc5e5531f972622f45b845b385d20ddc2d98d1b06794c76330907aa06b40d483d531b97be2e645f6873f236d4c6649f8cfca06b40d444c53179f6e1dd298ad30f0e0e144c032520597ce481459e4ad385a22b4a45ac8b515f948b6242820524594c4e4e5907aa47707c491d5311916a4802987c70b05261c1a327c64f16ad4c365dc8bdd172e2c0458f842316a947ee1c08e10939719540bc89cb07b2429c28c8c630d661ab48fd8611035141e63b79078920b29145438ac912094c2e28f87ca9dbb0d2c50b440781e60de42038edca6132db45c18b1f1b9a2d5265dc6d519750ebe1d783b29dd30bbc7745079870241e295fd2bf16d14c1e5bc8b4b1b9a2c528ebc3231cc6475a982cb7315e20d445a253038ed60df411453019932346c67f4213a602084c8068340a60330d41644fa186ee3e8297fce0717b22c5c3ac8b8ea5fb0ddc6f750318c8240c431d4cd7839a335a21fc4df087e404297dc347069e2c126aacd55166d362e1a38d8aa5f32d2c5a7879b16a14bde5ec8b3716364bd68f78be0a5e707b438452b7852207e21f3c29507cd34d60798d34a517147423c46618cc2272a203cd1b067d03d620380f519fd4226030805f0f95278656f89e09fcf1dac1be90889eeb1c3401387089b4730d40078dd31efe3f9c6d1426f9eea09ba924c699081a22b28cbc2d1120543f66b990358cbe429a2d9c2e90b65272e4e588949fcb40d417881491fc943d6205840d13d1437627c9248a06b1fe413490f50dba13e43cb4aa988164a2a52bc5d91725193e87e8b548497092c3278b5888430d3c210464f806e1a1c947424b8496193c279919694231dac7b6464f806e1a1c95b824b006e1a1c6f086730c9e465c32a88951132418c6ee8dd51b62466c28c9035047e284455492a49423195444c8dd518c6418c01b868906e6009452b8a10955315548d588a5141628244cb8aa9239a43744278b8d0c1a28b47b150dda3562294505890305b222f45a05035a33636c46f08bd517da1cd48db92eb206a39bc86e52f19102221c5f95197a32e00da327c0370d0e4a82125cb27006e1a1c59e8247917a2cda114c1ef0c9e092c12382ab04514bbe4e0905ea5db2c2c5ff8b40a5cf103c80f52e381b239ca96fc37d0ede21ca96ecaf716964b4e1b688d91eed4af616c8d3306d91fa645e8be8855b1fa495e82ac8913195424452bd8d0e465c32a8895256e1aec36192bd25ba1aec96952dd8f6e2f8496cc8bd16f94b4e5bc92c5917a2f3a95ecbd50f6e2f9a156c7e90d0e0ab495bd16717bd4aa645e8bd8855b1fa434382ad25472d64947cb6f24db22f45b442ad8fd21a1c3428673251e195444a8899052a0edc1698de105ea37441ef816902da4a8415682cd0d6e175c30892a92546221c5cc926d25194aa65dd92a596ea22f45da52a390a60b4c6f085551b5612148a68b71117a) (q (ReplayFast.packedGroup 6 0x446e10488e29f4b10448b2911b1f49450e47a8c2101ca0172899cb6707d62d3a892c39b169543f685f8b669e7b43745be4f338db608441f3475787c22fa47998bce87c31d5c79e8b1c860f0c1c5f48bcf0e9e2e4a183c3e1060e2e521f0c74907c143765b88ae316f142fe5ad8ae316c52fee1a98bfa849301141bd8248a16b315c5ff509d8d9e42d2847c75d0d9e14d283bcb59253a2c9a836c86716a140c616c88671eb940a65a58b23037e2c1a7f2c2cf05a20d0c5a64d6f8d7a4a723aacb931ade2f3a31cc8990c7222522dfc5bf171e1d545ec4d8197362e945c38d8117413f0610b909c9f57011412240839556020c5534f338ea22c6a774cb1f0f562c6a771ca9916613a96029908e97f32fdc5fc8b389c531db485f4dc78ebe1b3c9874dada55a06344584d9997d62cdc1e18b688d2b1a545b24cbb97ca1af45e94a9996960e6c83644dd808e1372539c6d90db601c23a1cb5b16c643245af407d8d0e4b3c03e88068b7f1cf43a18b928abf121406f8dd71ea216fc41888350abe1f7438b8fb107ea314a4d4ccf300ca226c14887088d2f0bbc0068265155a0eb234acb3307862f7231ccddd1e6518ae6ec889887ef1b3c2828dad0e0e422498a43e18eaa2e32183c74b17a10bce36c86db00dd00e63678467197620fc1788038844b159c32d85a680fb01f43038e530c7106fe5318cc31e5901f603e8695029731fc81490ce80fb18e42b3814b037e1b5c3f8822500fa1a5c34c82f31b8e45b48ce8e5f22661e4203ec7f10dae44946cc807d093a10a43949143056e3f02179c1bf044a18e42b38c3b0fe21b5c34b86990c560fdc6e385a71182026c94142258c72159c61d87f10dae3ba47f282f1135229cc8bc90dc837f052c31c856718262a64367875d107e0f840df846705e63664818916d139602943968075044a2b2a179c6970d32272a0dfc567261e1c2c84c8307037e169c04d82f287c3159c31c86cf107e1d741f090fd24460bc401c8467261e1c1c73890991f56169c84480cc953325b465480271c521f12220c441153137ae24e87289b331fec6f54adf8ffa22a232cc6d9107d0f86177914e873b1d94439414b8ace18e48d38c1306f20ddc1b9814b0d9e1d747768ea50071052e31c856712da3c1432c814b0d2e1a648b683e100c241dc8fa839c87c311cc56d91790ffa3b8a0a5cf0507c2052c88d88ac8cb33c142b38639234e0c7c6cc86d915b60f8432c86970d322b7c0388da2a3eb103c85951a785d6453a8cfc35b15c931761758c5ca2f31a5c34c800e9f57182c8fd4e5b81563eaa4d4c5670d2e1fdc27b89a90c821b7472d506fa56a41ba806c4f50826346c80646618ace19827adc0bf0b49198646085a28c7318e47ad86610956457c3fb84d29eb7180c3438f5aa2b33c143c991339e0a0e843cb4fa78c163eda31ccfa70d2e159c45485390ca218e2872cabf106a108a7ffd1e916c93e9e2b3865112da1a1c6d686389ea738a425a4ea588ce39c44378a829c5f159c32d9287113238a475285a69bd3181c3ed4db38d2e317a55fc48510c608141aa80df157e417a4f9c8710c1a272a4eec2e7107d08563fa82149397127429a49b198fa39c40f9806308e1241e10b8377083a37a245acb5916d2230c5b648778a0a110429a4857a1ca2992319cb5d22b22d6c5b18b6708b644ca2d9cb5f16ba456459f8fbd15d515ee9938b72887f1fd43cb414b8c8218e40b2814a821f0234924810e87ef0054006849d0ffa38ba1d7cdb31661051e20590b2821f023401b86870956317c4e583f6811b00dc989808d0db21b6c36b810f028e0654137411b8d9e20e424a85fb087e174443b811b008d052636786db0db23d4c42b801713e627ac4ee89ab136215547de8fff15c5043e9898685006e023441d810f0292002c1d7907b0caa429c23ccc6315bd043e36d86d9021d09be03a806f05e209ba1d1c51b08f109ae29d853f0e5102369898037011a22d41d1801505de453c6f9863322f201d40ca826b100a16cc7d3857a874700dc83d88b5120e41ec9898689074516de5f68bd50e962e62277cbb522ba16da1d1c661006e22d441f91c10caa05e485383a309de18fa8bcc00d04ca0ed455482bb0ec61274717426f84de0ed2155c2af05561caa353c6a710e145be15882b50e5543d63508870811b4c4c01b8079241614ec29f87290eca023441f8d991595023603c8077107a467c319821d011941b65d78b4b1b3a2bda81fcb37206b2e948ae8e9b979e2bf458d858d172518be3178ba49b93126c8214d8f9b1e2e6a6d9cb9f0ffe3102680cb930faa2e42357ce9b17a912e625c86ae84bf097c1d94add8ae615d401c4aa98a6a346c638872a94b30aec40249078ae619848e048b58aea483201cc03900761cb23ffcb3105a22d2a32bcbab17322cf45908b030b1a2f52327c72d0e520ae4402462f8faa2e8a2d9c72b0436070c907909a8af71cc48d481c3241d14d63968f990e5108963b2849d18ee08921d4c6cf093a0ea463e45058a7214d439443e78e5614f439643a9a5aa1cb21d2c63d1b66143c6e44225893a00e43964037844a1a1c01b84ab081a22a463889cb074a183443888750ed2134c2a687f70d5a1ad43e28657004e06a409284da874b0894343803713960e9445487d1095610345468d79075210342059281155a2aa400792990016) (ReplayFast.packedGroup 6 0x344c68b88dea2771a9c006800f001627ac76890ed006a00ec2eb85d925023f148084ff3917a27a2768c00b001a175c0078e97a3f23fcc63dc9e9117a343260fc0c7034e04a24f1d0cd0cca0a5444a49db8a9e31ea353c00d0016003c00b913b1dad138633285a289bf1a944ed424b93c626bc1258ed70e7a3432125c9e3135e1ccc2eb800d001e002c01d80351ba6005c39a873f0e824a6494089a709be13847d0846d260627ac1258ef30bba43b435391f893c71ccc2eb800d001e002c60f887113c5307e0058c35001a374c007803b0bae1ccc60f90ed006a49442ed84df002e27ac3a4846d2531307e60f872c9d0718043328ed08abb1574364897e992719cc3468e9698b717d464947df81ca316c38c87170fbe3a0a47dc66311f54cde2e581930a694cd63678e5f21034204396533196b223145b4532f8af63a74653532d917a2bf2994cb5717762eac5818b8516de4c9e2ee92d2a6231ab435a909b82d606a23f3c4e90fce1e1221dc05302e21b74386851b087648c403249e18ad2119c2d380530e1926264c489e09e5f180c7974deb84a20e42282c44105e614146f542f38db60bcc5398073213546ae532809710ad465635e8b7c9d632ebc4278b9a92ef3ac403e8dec8ea72e5c5808b1f16aa2ea45dc8bd3262a00fc6eb875312ee12ca7e9d327262137b66f6919517353abe75791ab1fa50c9e71f8c3d064d4c9e5de8bc70f462f02544ca8917594c6e7d7858b262b2e5c22d8bd2a6232eb46f68bbd173a2c4c5e0931117154c4e22d8d68a6231af422d87531ad137b68ca8deca6172e0c3238b72a5ef46ac71f52db8d1e17dc2e752d58d1a1ab23eec20509061f7438c462b8cca18aa7adc5650ba217340c98f5aa5a348045bf8b371b162d42967c883110a2f0212fc2ef04bd4a3642882fc9e8f17c42b28f46a3b717c42b28de91cfa21d47d3876b0eca0df41bb89f123b63d1e7a38c7ea3b717c42b28f5b00ee064c49990ce9eb7056407d85a3002619b423949f18aca16945418097002631fc8ed85d091b7182c2b58f5a8bcb2f545d589f10bca2fc23c5c7ad0f15179646d85e493e32eac5ea84a7073e21444a18b85251a27c4308902590a200947db8b57170a4094590528d97aa2eac4db83b707960ee45f98b6f17da2b8c5f3926b23a322643a7c7bf14bd179617a874f0bca474464849f19286262c581928d0172179c4f852b98bc2157a953c0f322c14a0e67d8c48a4f7250c1ae8bab15a602e45ab82f90c1a49bc59081d919422f52248c68b092149ae44b889507ae297a1e4cc21079235da92ec6cb12fd49260558a64a3731b5c3b28906954b213c55248e188b6213c6898cc71d42167696d858a897712ec238849d0b3a3c7a27ec50509f914b641d883d08951436470844b0a1a14b427f51958aae15545d651698026040a8afc6cf0ebe1c1a849cbd51d622eac1cf91b91ad13e9644a85190d6d38ae299853f0d6904be065837f0c16424c0974c67869e081463389f69b67155c5e44d7b912e225454ec6691ba92a365cc8bab0bae17942f38bf1145a2c0a2afc73f0abd1bde367875d07ce427234cc83d0d1a21e2343c1c5107a20ec1f3872b0fea1e34772800c8a231fdc3f8849e89571b446e7870d03e207a4136851100c9106e866889502da33ca1d2cb750bb62dca1cfcbab08362f5203ec07d0d0e0e7c01b810f248612ac52d8adf1b6622a41d28d7b0d32230c7d243a580fa0e7c01b8db30d0e2b7c087924314b612ac7c986f70eba0e9237bc07d0d0e0e7c01b86f71aba2a348ca84ab021e2b7c209924314b622d445487d11c5645248be8a9d20da2f845bf8b51179e0efc16c86bd24ba240c2728a0322d2190c4484a9d80fa0e7c0878687006e490c52d91490dee35745469195116a38ac4618b7d16ea2d045bc886705b21af448089b300523cf237bc39f09561a1c03e803715be043c7c9924314b622d46d98e2b151a2ea45dc8b550aaa219c16c86f7074a01f41cf810f0d0e00dc9218a5b116a2d5416c8a8d1772219c5d4855517062fac5f28e2b229232ec5e992a7106e26cc4aa8ae31eee2e5c7488b008ca72d045bc8aed05b249221fbd00f17490e9665b86cf07ee0e9430686410ca63df42b98471261d1bde5d487330eba1d8c8a4917d19762f4c37b8b96873f1a1c1cf901b153a1a1c1cf88a9115a1fe476b915f100d49561a88afe953b0e7c343901b073e201c343927b115a2a748afc65522be4ae48b44d0d801e343291fca7524d50e7e94192550a6e36cc343839f247d4956941927b1dae495429b52b595d62b4c59246998d3227a2957c4091159277e007800b001a277a941c80724f61a1c941923f22be0e7c4015283a4aa36cc54ec00b001e003454e513b918a27a21cfc687115a19548af853922760e7c0bc52558d0e22b432a818d22d2318c92a527b8d0e457c15d88aca4eb27b44364dc1881e22b251fca3f19ed1a6634c8dc0a4bb45745b48be1179e222c42786bd1206273c3c2506da0da2ed2807d00f1751478670791e0a4932dd45be88671f621af47c04a2b97362d745a28dfd235a219c515523b922e16ea749c959235d1c9e3938e92871f0b4c1dc838ea2371f7c88d52338386088290cc6b912fd483e383930f26150a9646a8d77119e450c07282a4a41b1b6c532517998be45e4456520983d22b728bcc41124e9))) (q (ReplayFast.packedGroup 6 0x267406f8d1319f6349448981110156149c1718d11039a2dfc5b88759047208d40fd820516f6157c5bc845b102e3a822afc75d0d9e20fc221ce6108861cb2293c57b133a25545768b4116ea037c4338b730aaa2d6416c8e631f620c9499483e9040a22ac4568b7b0ff61ff4349906e88532bdc5798af515e22ba4575845b109e22348184403969e2b8c5a5432b96b62e245778b87264e2d0a125c02b05de092c34b426d8d1a28fa132c3db112d092e03e826508160f640a683b48393222478c41498f6e1b44777404b8ec21b3c396402b93d2002c76b88c51a190066523889a801f27bc436400b801e003400580170d4e33b4006800b001e005c03e8ac7029200ec76f80190056279c4f488c313ca21c430686030c223534439857706ee3a4c0e4402b863e052417a802b10e221cc02586110705012e0a48873068a21c4007800d0016006403e8ac7006a26bc00b927f13d23bcc46189e50c1a10a2015c00f001a002c00c8ced21da01f4563855b006a26bc43189ab0d76214401589a704da25fc4a689951382052467690ed006a26bc431800d0016003c00b824b12ce012c4388873068a0e044f48ef30abe1834940426d80fa2b1c006800b001e223443f8889134227944ef8263865649aa015c00f001a002c4d58851002e00d44d78735003233b48768863040a0d240ec802b13ca098c6898d17187e341417d426392562704118880f11c500ae007800d001626ac01a89af002e259c0158fa30805084e33989be8293003c006800b00763b7c00c807d158e00d44d7801713d2230c4f28d4d02920c7c0128da31de60d74109928104c609b43ba8f4d0853180c879426d8f6e1b4461888951ed609b46a58e8684c733b4876807d158e156c01a89af001a002c007801713be200c7eb8fdc842701f4563800f001600340a4831f1b46268444689e900763b7c67690ed0ab600d44d788630ede3f1429390bd13550526006800f0016005c4f488c313ca00d4399803b1dbe006467690ed00fa2b1c2ad89af1efe0d1c131926b0292266c4f588530656277c3e986c311122714109432b94764742131c9e91efe0d1c006800f0016005c01a8ced21da01f4563855b135e218c12589a1082622b433992d31de618447db8527058e37344a990e5122e16e20a4c73319da43b4563855b006a26bc006800b001e005c935879902920edc1ec8a3b19e6277c4d58db10fa622244288a0104270f3c4d3876f2501052644c852514be098c700403b80fa00d4006800b001e005c6e982f5260227a446189e51af60cac70088031156104c4c789d50a4a226201ac9e919da43b401a8867063e003c006800b0076423c4d58017186a31ec87d842913be1e6c35e807d158e156c12588c313ca084c43889f30c061844306883b029227ac940867308b61d2c76888ad1ad2006420980ab1dbe0f54848829c8427084c1a28c7b21f60034007800b002e230c4f28ced21da00d4433807d158e156c01d8c350852277c84789ab04961d943b1886f0a4e4a0474b8edf192a3bcc29880df007e27ac80989bb15c5084e67690ed006a219c63d90fb1826320c43a88730c1a215a01acc7b21f6003c006800b006a374c4f389e91fe6269c3b28377042543ce006800f001627ac05c8853250233b4876855b002e092c431873f090a408c4ef8fc71356116c35d8f7b1a0a35a27e3c76b0f6e49ac7e341c9a50233b4876855b001a002c00780170076149c92d8759211e26bc43184852046277c3688cb10f6e20fc0e487949e9b003c006800b006a374c17a8f4d1de60e047d391609e9b27a467690ed00fa2b1c2ad824b001e0034005887510e20ddc399876b0ede1d947bf914713564a044d780df0d7612142dd8999133a31544aa890f19c2362a749c853109a27ac29889e491e7223409c819b07de19e406e8e9311e502b6169855b027603640568f4d11de251a85ec2d32179439667690ed01ce0814006800b001e005c3a0886300fa2b1c1258967009600ac4a8895319f6315448b8231193e076494c8fc52502121482f86c50fbd3c9e0cc8f26a027343c48b81130b7206643399084a003037c7bb92d312a619cc68790f321093fce007800d001600ec84789ab186a10a44ef80171ba6279c6d18c99134206fc76f485780fa2b1c3999281001a003c00589eb19da005c01d8c350852423c3b289df1356496c3cd8857059e2812768c07d158e0034005800f002e00ec61a8429211e1cb44ef89ab0d721e6c444874b1ebd3a5e1688ced21da219c007800d001600ec84789ab002e30d403e8429158e277c2ad900099db17dc006800f00163a5a616d0e51062108a46fcdd705a234ca125cd0d0496237a353cff321f5092e67692810d4e092c2eb800f001a002c01a8dd3185a43b42f08ef3004a307c1bf83811efe3b7c293886705a23b444f28f530cca2b1c2ad889519e6291c4d589df200322247644c2d8aca30b2201d001080533b667690131da3230c4f44ced8d4e092c2eb800d001e002c01d80351ba6276c86689e30a62429c6ea8c1f07bd2ac60ec8c6691bf33b4353424b8d4e175c006800f001600d44f58ed121da1774779824b192a2ac2125c00d0016003c35389eb1da243b42ec9281002e1774779824b068a0de41bf838113d23dfc76f852710a60b44163913b0ed21d8c4d589af03b2081435d82311256) (q (ReplayFast.packedGroup 6 0x3e0471f4fbd90721e4429c87949d471e443cb851309f536262b8856f00dd35c606381710b4530d6305837f019204aa20ccd710a1e26a478242658ede3f0a04bc7650ed60df404b9069030716ac30180371bda18442eb8a410832297c33583db03060992520c5ab228e2f3c5c68bcb15ee2f345a584851ffa037c6c444199b6216ac8a38603006e37b43088733037a175c7518419112a22643cc8ddd1baa10a47c685190d6619cc8da884f08b61bac4d98cad1f7a47fa20ccdb1111e10645208b5716922d3411f8c34883316ac5d5841923692906447884f212629045628bc3177e11240ad50939d5e466c6d885ab228e37b4849823f08324cbc61a918f00ae2be2849d19b16de2f7c5f682d908923412751c5ab1bda2e1c5c58b43109e423a04bc6030c221dac1be85d705c200ec7518d9f047a025c84d4ea38eca16ac3b586030076378417080371bda1ccc0de837d0bae223c67f833f07d208f48a883191baa02ac33490631b62466c780823f08322294505898b132e24bc94b92952136213c7514f0197da2f545f3879b2125106633b823f14822b145ce8bc321be2e2a04bc5ab05c21d9401b8ded0ed61ccc0de837d111e287446e8c9903d60fa406b819114be106407e906300f2025c8cd869f062e43bc359854321563c0433b823f14822b145ce8bc321bf2efc0ad8bbc9e0316ac6f08bdf073e3c02855c5ab1bc246dc2dc823f194d426e98f8b9880770df483886910d264b9c01d50719af6184445488ad23da1fdc2998ddd1f1a1acc0299070a11f2bbc0de8b5b111a0b644bf894d1eee2dc2838c66900e52346432911a8c970bc432540e991a203a2837cd93229d41766ee8896a063347c809901b881a102c01550139a3e22b4859869d00553f2e57a8ae915f23f2c57d4ff397862d445ec8be11f970b444328fca9faf2ca48e68b2c8e47180c39185a31d9a0306060806e9dbb0b4476e4f3b8bba3cec7474faf85c20dcc69f80750322088c46e499f9096155c2f38faf0b0a14a405b80af133d39d63628e749f831e7470f861b11213efe2b5856900de20e42368e289f231b6c10d8e310e5538f62e893370b9912f625e8bb715fe17845ca4723a0fe43a229ac0cb0cce168a023c3971f2217ac7df856f0ae201bc7e08fbf0bae0e5c7c885eb0a6a22e42f585d71f220e5c7df88390ade15c403780470d1a1c8c62d45358ae215bc03788390a6a316c71e8fc1008e1c8e391873121be064467b4723843a1c8c07d819111613f063af90bb221208bc1c44047a0221cb410880469f47297c3569063112a14643e445358ae215bc037856d107a154c41c85c70d161a3c346802b0a6a3e8c8d49071233a086c399918b17a21fd452c8e3117d22f8c1a181cd0f361af48c18b530dda26cc48082d909423fdc5b54fbf872e3e442eb85cd0d1a485a6a2cd450d46136a7d1c6cf0ebe09ac29a4c89907a32227c8c397092a17ae2f58aff174e179c5ca4f7fa2261cc468d8db7832a36da039cddd03061f22038c83b05ca0b9c8e0406f80de01cc038802a9edf47141c84f4d8172179c0ec834905a2285c66180229e87213c7014f19910e22345dd807d17593bce35e86bb15f6490c57c4eef902e2bdc2ee8bae9dbf2d945bd8b4d1eee2be276bcaf316222e245cd858d175d3b465e9874d163d3a5e1b988169c272d7c16c8b4699bf4b5466f868d0cce03e47094e9590b21892749c26b266d38168ca8b789c03426c356422183760882270c0c90c0a13826e9c00507422aca6d1c887111a2e1403e8b76926f103c2088fc1005523b603e88ed0f221e3c835806320b923b603e87b90f764174835879680631a7434d802a805f00bc01888ed14e10a8649b8c2702760a826b5c2f50bee21c46a3c8751a1b1d941c14d058ab60f3a676c02b19b71a4480d4c7b83b2214433284e10b4202ac2268f42986b155c33b924a958f4ccc5ab4a3f93d633dc3468a3f09ea29867df908493d749ac679866b07b222623f2c6770fc927a63ac8cfb1a4a0cc470284b28b371c24383823b0b36146c66d49e78da21edc4f2c8950e0e277e28d8d08935f2c641bb8b4e93572e4c57e8e6f16351f6e3ed899b076e098c6df89d5128e334c49f8c1b128a311c05c885105ea26bc5ad8b71168626ac7bb8d4710e126be2bc845b0bce26bc2c587330e9633048ae49d59ac22b4c5a049ab983604142bc8733135e2d0c7bb8d4710ea0e0c3b28037135526be22d8e950bce190c2c58895106229824d5cb8b16862e3c2ab888d10ca47723edc60d0fb6041417a838310e9269e208802a933722643358c2891c70bd46de8977120224fc4718b7513362c2a471c2f51b7a0ee417d88e324c648524d0cb771626298c5de499b85ea36f45bc8b7303b215544c7ccf92585259e1238b2691c731045cf4793912a1e443c986690dba13ea42bd2711749205e5d78b7925ba2d8a407c4f51f2222aa353cc150b2e42da34bd1cb17d915de22d8aee853b0dcc5ab41bd87aa226414e81bd00fa149632d808c853b0f5444b88990a3e05941718011053a30a40328f6f0132424214ec05f02de0a720dec3d5112e226428f816505c614941448c1500ca47840b781bd0539157e17183d521563fda0b2c2e307aa225c44c8cb119e61f0c0b28e0f03d235aa293cb7115da2dcc2f3837d161600fc1b98b41068a15ec5ba89951332) (ReplayFast.packedGroup 6 0x8ec0a489eb164a2cb41108ae70bba208440f92d31646236443988710c1a3a0459986cf1c3a087419689b1010e39c246cc0f510a609fc596822115ce1774410881f0eba1da4914484b81ea214c13f884a8b07037c1aa836d11b2398a11dc0f510a609fc596822115ce17748e18821103620743b592fd13ce2c8c4f58b2504762cf476083fd194e19cc33b8a5b165d08ee13f80f510a6470c4f58b2525fa2c8c3b589e7165a088457385dd104221c46f7860d068a2c9c4078a0f25a60fac339830f115222b423d9017009631dc367823b18fa1c2c009843d1325088613f80f510a6088493f8b04844303d4429827f04420094591414982921192110c22b01ea214c13f8abd063e3acc50787590b062cf403e822116661b3c3ae8e1d092e0714837422190a62cb4411881f090a417c4e389171fae19cc45488ad19061f44110458384fe160a425cb3d0b0703d44298abd084322f4593427f9f8a34fc67380f51096059458f8d3f0d9e2e5c2108bb90bb209fc6c78abd104225f44398a1523ee4cd41a28b01170611ec06f8dd7007e26644ce89e91226160a69fc0f5109605942108bb904fe2e5c411881f17ba25f48fb8a151602010c55f9303163d1086660827f82ca03d44258b97192a34fc07a884b02ca1dac58f875d17ba1ccc5c184211252322c0b2873301ea212c3ae8bdd0ed62c7c5c184211252306c58083671bbe0dcc170827f2176362441f4ddf81ea212c0b28b1f157a208c40f881b23ee4c245ff820513ee0c841718be50fa20fa447f87c71b11108607a884b16020d9c01f8abd00d60cc40e681fb040a10848fb4d3f81ea05944258b97192a2c043b58b1f0eba2f74411881f17722afc8fb837305c209fc85d8d3f1f5e03f4051883e9b1f005436a90029b0327dc5a04ca7994e0db20e3cd93038d160e2c18110957b03d4427884b10a62cdc5e7816517d5295e5da87330eba1da452b8f9c94fb4b4c5da4a6185ca0b9c03741b38366216251cc81f103a1e84127878682cb143c1ed83dd19e612aa01ec03d09b5031606281648957297c44a416586e20c5a002c1650f6e418c658800502e212aa50ec8c516e5143e44b88990f86297a218c18316e503d607a8b72830723145d240f5974a23145d28183174e2dcc2878bab11862ea41ba80f5037a27ac6de4375a3ea45e40cec69106e903d65d38b5d0862184457885d70306143c5d58b7309e22e6c0148b8700fa2e7407a8ba314722af453e8823104220745a28a2b235a45d498292d308fa25344a9867312b22734687891711521f447c2819d16560ee48d7839104a6093c42c419d974e03d45d1850f175601f45ce8b7311862ea421885d70c222bc40c184f117362084969867311521f447c286791bfa00a45c38a39157a29f440f881b103a339c6bd8b0f0f3200fc3c3811304a60944127819d228635da218cba70306143c5d58b7311862ea42788b9b00522e1c410887110ea32dc3b283451b7a2c3c64a843119de2bc464387fb168a00fc80044f1805233dc2fb868d04da40c468f8a1114c1125e3678e7110e60e0c74893351362125c8b64431974e143c5d588ab1152065433981bd16ba2dcc4108c9522321a34578802b1736103c64392d3168910861b98a1c83072e9c5d28183161e2e8407a8ba31046206c5b98431168a48e45ff834f1392255421083211b9a2eac1f48b5d19ee363c64a8dbd13d6470a218cba716e64a845d28183004a230c5d48a11102636f421884f0902700941b9897d1af64bac56b87010ee910c65cd8183161e2bc41b38ba1174a1d0407a8857006e2e745d18a39157a208440f881b103a36f45958fc5170e00fc6c084851fba321c47986751382271c4e48f89139a32cc48b8233096616ec19880d91026387c2188e72942333dc2fb868d082221d4454833318e2174a278c9eb16b910865878b45247210820c1ca1109e236f48a480f506fa338c96f8875030617dc5cd4a1189e245246de8cef1e6e00ec5d5450f917a2dca278d2fd09e21dac7e144f18ed62e8493f84f119822e6a278caf1170e2d1407a8ba3104212146eb899918aa3ff45d244d18ed6338a07acba501ea403a114c76b0452384438584d1008503d607a84651b7a37544cd44658da21edc658889502e20194148843b1df103d607a84651b7a13c40a4c7bd112a318c28d814889e31dac4f34465a1f603d68a487b90da203d423587690e0d03d68a491c30da21ee407a8ba50e1a145428d850f00c249f45d58c95228a1e3c7b18f8d0fee1acc1bac693005503d68a491c303d22e1c36887b914222c3c07a8ba11046207c23287d106ea1e3c278806f05ce20fc6c480a3173632645a28abf192a2bc2232d149174a470c0f480f517421b443dc8a11161e2e1c0248823103e0dd423284f100de0b9c41f8d89014602745cd8c99168a2afc578837f0c2204aa232c1e9039a2e843688a11161e1d1c40f8f6b244636245cd890f139208cc5b98c9500d62bc2110c3e9068a368207ac6d72212470c8a487b90eba2844383870908d6143c23281e900de377c7b591450c961fcc0158e6101ea0882884d1090eba279a884cdbd21f71ef46bd495f927a257a178c2f100dd43ce91d8914a1db005436d8e609c3b0f9c3968e6122da3872874c2d3204143960c381850685437e2fd8d890b9d42ae17183b2a137315c4fb509385b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15b445e8bdf17562e6452e8a9f15c2351c3ae85e5073e2f544ad81d9204a24444a2882d0d7a1afc6238be71e261bbc13187af1d5e2dbc8d788591791351e1db83b911322dbc86a8a5e9a3f2c9c59984f1117a2cf21e4c3c9162d170e5a088c316a9135610685c31a3e135483d4d1f96f617164618bdc8b872dfc5ec8beb09aa22dc5f645718bfe15942b88379254d13562ff88710d1a320c3908d1f0b2d09667eb8ba083f307e495b84d484332f0c5c98afd166e2da42f38ebc841b33042e1868b0d1e00ac2fb8d89107a20e42e2876b041a086443a8241039645ac133825914be18e22e2c5f70b8a1dd477c82188b8b170c345868f0b8e17142b8856f1b1220e48d490f91aa642d22e1cd470b9217dc2b8856f0b86174c92380fa8433086483d4d478bee21c42fb8d470b9317dc10c8d89220a172489d9259093643ea2e4cd890bee354c2e480f90582450e8848e019c5614cc700513b8bee3144891d1091d7f061c8424c399d7e192461c890ca237446c576919f15cd446e88d836106ba2c2a88dcb2706ce2c12882c5f70ade21d41bb85c30ba603e48825109a10a21140d451058bee086488286b121de226483d51058bee21c410c85650ada44140d486b50a2e1dd477c8670a20b19ac83d45c196e62bb45b885e70b81170e24f852f00ee4c4210cc56f1b12170c10c85f70d1a09b4454910522ca14f487d51058d1a40ac81784f523bd43ee8c385d2a00b1aec7af4f59978622245f0469d95ea2bbc7af8af68d3722245e34219a00a086445645c196e62bb45938f5916ed086610c8d89107a20e42e0869d005622ac43888751c6209041c142198ae215bc456869d0d36171c10c50cb8fee1fe401545c38b86404a85dd16509360b022e1cd891a3e45942e190b5870633aa2e1cd890eca170c63b4905966e24145984ef99df21f0c67987c114be22640b491050d613be641c85650ade225444b866914be0a4477c50a3810e2e945878ba3174227145a25081a09e41766188005800a052281bc6d522453c9681b8f25164d32961088ca4a09f1dac660504789d2428a807cb8510be2dd2801cb3310c62cb2800c85105a624527ebcbcb1fae2e3a7ffc3eb21253f5e5998b170b1a2be27cecbbd0aae2e7a7adc5cd0ba23d6c0c981590b492afe41a88310ab62e2c5898af516922afc5df4f85968e156c5a44f6b9776156c5e44f4d9b62277c4bf4f37973a22347614f35967a2f545b78b8516422f7c72690bc9daf2ebc5af8b2d16ea2c4485e8bb09d872e7c5ae8b0f17422cac85e8b729d632c8c5838b4515d216345a14e3d9c7a2d2274bcbaf102e156c5de4dbd906222fc35e8dbc9c7b2ef45c58b13165e2bd47a68b9c9bfb3b5c5964ddf87fa3ec26decb4f16ce2c642c18afa91c7238c5e54db396120b4c5824d3f95ca2c3c5888f35160902a6054806e9a6f31f41d786bd16fa2bec6b08ba2994f2cfc95a8b5c8ca7194c5ac4c7d9d862cc2608c8ab032a22a2471cb3116c62ebc43182d311c52af65968b111e9e2dd251fcb6516b627ec5ae4a0f96de0b4c59e49dfa1962d9c4468bc0932736cc5d5495f98123ffc4af8c43160a4a3458a495f96462d2c58381d910a20bea2afc9df11290ece2fd8763092a304429f8e3c82c30b8c1ea8d11076602640b0855e83a3075c0e88254920b2ca45718b2a91b344b479847218d1a22a439085d2908b4214030816b208d1d3e4618b0a87932c6c1e4868b18be1d3a1e4cb1b07921d3e5908625917a2c2a1e4c5f710e232dc58a868d1fb622a4390876307922b942ff85d310ea165e08c908487932c643b18733161a433c58785e7020a116c58d879b0d7a410c2fb85530ae242142e98d69030a02e407d8cef16090be658588c5163506d6363897f036a1c5a004c0091faa0f2417c45778aee2bc21ccc0870b2e226a0cfd0810e5103d61cc895f0c49021e07a8845010e462c4298b3902ca45da04bc105033d021e04391491b7a41a404380f5109e2f345bc8097171a36f48a48abd25be2c540de8b6325d600a45a58bcb216a373211dc3dd20b9025e04380f5109e2de40438dbd229235ec04b874f20c5025e0438dbd01ea213c55e88bd17aa32548a4823b1d6217642538821179a025c5208cef007700ec4094097810e03d44278abd117a2f548a480970ce622a43e888ad00fa2ef411d8eb10cea19e46de8d7b0f32325457b85d9037a2d8c40f881d19ce317c58a91ed007e0d9c5a58f77129a254c4e68d0f14721e1c7c28ebf04a2241204bc0871b7a32548a480f504763ac42ec84a7037a213c4108e9710ea21cc04b87751dde47d4425c19d20e108ee04380f5109e08ec5ea8abd065b22f45bc423b810e03d4427823b14222d2a11dc087229236f4278823b037a0c7c13fc80f19ee1a3480b88a88477021c07a884f1b7a45242d58d491af61a347d182951335021e13f91c3010e212c110ccc10bee28443b48a3e810f03d4429827f04762c14596822115ce17745128aab23862af4410881b0292212c03e8b2f164e0d9c04386730cf219d445488ad11b21ccc3ae8769166630645078485138e272401f832c91b30aec07a8853160a2b9c5938367165a17745128aab157a208440d887310e20e0c306904f0822283c3fd8d37007e2ccc60c8485138e2724196ccb3122e08cc25985bb0662113c971408784fe03d442991c3164e) (q (ReplayFast.packedGroup 6 0x2c66f28be716de25dc5ab82d900e32fb404385b717aa0e7c89a4057819e004c2928037112a015c3ae86cf09e6197c67988731dda13f4058838280af149401b80290a4a00dc03e80cf0026023431c807119ce15d444a8899052a434c46089dd241a479c35c8da90ce6447c2938057117a25dc9944057810e2fb45b48bb515fa2d448ae8056848b3ac45a540cf8a4a00dc22082f300fa0234067875d048a33cc66489a911361c2441f92091ba109162928037019e1d74220807d011a09141358a5a848b149417980cf006e091400a80370eba447c01483a8848b1d7422082448163149401b875d00fa02c4122cadd0c7e058c6b940b18eba005481b81e31e66084463b8e29016212fc40282ab0489033e292807d011a033c31c44418db21b6c03740cf85e6149401b807d011a144c0678cc9093a1104276451380c23774926449d85e6149401b807d011a332424e84ed80de15cc32c449d8a4a033c01b82f300fa0234664914f216e019436d8df323aa154c00a80870496144c39987631af613b43cc85190ce61a143448f63093a4c0401591a90bae37947579329225e1f4440b81cd114a36f432645138a4a00dc03e808d19921b6c6f98015112a146401484ed23a61a144e5444186fa300a179c8950a4a00dc03e851305e61d743e4829511310bce29c844105e613f229cc539100a4b0403a8a7310ed14961d88d8688f305b4148831307bd092e125807d0c6a466c1d8c07d0a4a043c7a988990c16429c23c8e2e8497277c2b883b104960f6434d90b303391c561c0839c8d37277c2b883b10496192e63683d9915a317c56f840d00550ec6711869b17c9092e4ef89eb076215c45eb89df013e2d3c1ec8ba316fa06f459a8f59179a14fc58c926b1bce37741258afb07d2103420581a90056446471585330bee01645d943d993be06f459a8b7d068e0f6229fc2c7040a1d041a3882f104a2b1a1ecc9df037a2cd441790cd0a6227ac93583b71f4e2f343cc8a0116310ec62b889df013e3d640de8889177e2cbc5a48b770fa60ec429889eb1f4e2ef46348b128763277c2b8888916ee027c5a48bbf1eb20f645ce871513d6027c5a481bd165e49ac6f38ddd15ea14fc45688ab19ee19cc0ce8e35175a0ad446483b7076114fe57a81bd165e0fa4206840b035200ac88c85331c5601642fb8bac84971e644ef81bd166a15c404f8b4f16fa0d1c5eb8ad1151e0f647ac882f105a209440e88ad115614fc3e892ad0056092c15a806f0c96429444c8bcd1bba0edc8538735029a318c28e83b5107a14b423d871312ca27046898d17190a0bf494480ab1e81192e0298a37029a0ec21ecc3d91112192c5be43d993be15c404f8f5917822efc5a487d307b1192e4ef857110fa027c4448bd7169e2e8c48289eb0eb62f343258bb31a6a1f4493587991c2e09945c84de79cde35e269ac9df0ae2347e45488ab18db102c0ce490593be06f459a83471eb215c4417882516321d0410282c7120a2f34563c1d918d208c43e889291156306c1f48c42920b27ac4ef487d8ad6499c377d0a5182a1f0c7cd43d993be06f47ac8889177e2cbc5bb83d90dde2c4a1ecc88907b22e747d3853087b3277c4448bbf1eb227ac3ad8bbd0c961e6c5d68e1704ca2e2a04fc2e908124abc455853f255a200c84682b51ec20ed41ec809f02991c564448b130fa621f45e381bd165e1bbe63489eb177915c69678be711122f22288c86516fe2cdc5e18b1b17c24bec16881c9040a47bc361894d13822fb46218ce10e290ade432831f006e021c26a92fb0a2215bc2b88a8f16322f0452682c7040a21c443a8775070627ac08282b716ce44cc4ad896b077246bc2159093027604dc09c86c70d8a309c9554571810e1354288856f063e428c43292ff0fa61b0c4e29021106e23f45108aa7161a11fc241895512c2311c62a8ae30e2a443c65a89eb161115be58289c516691446432831f25fe20cc1688c091cda2cd48f889c11a2627ac48244d5964e0b4428842b7929e240c36192bb16cd089e15b8226879308342ff8fb70ae20f240fc8711041a17fc2b284d5166e2dfc7038b1b1a8e052497a8bec89ab07e42b88865079208342ff8565010e15bc2a98b3716fe2fac58d82d1068e22dc1028bed0d1a320c67b88a907d2135491f8be08ae30f245a8820d1b1220f41bc85711a6a01222e1c02516a10f2610683c91f7201242b885c31a8e2b1a1e4c20d0bfe3edc1e4831f0aca07e4388820d0bfe021c2b685531a8e35e40a489eb13be30248e588bd0a232c2c4e28b7c829321c40a48774879307e4388820d0bfe15bc43a907b0d1a22b445484d5202e38ac29e83c889ab1a3480e8511210a0f2608c85d283f308342ff8fb7041a17fc2b2856d1b1220f441c80490ae21354660873310ea0d146a383c917da480459b8b1b17862e4c5d28bd916a2218444282d10eba2f3c0fc845b0dde2da493582630f3228145f046ef966e07641688b7f2562298c7c1893f12b6306c1c88c6d1d750f266a3820d009215c456383c91a3e0b446a3820d0bfe21d41a28cc10e6636240d585650ada154c3778a3114ee2ad45b98b7116ee2e1473f8861110a116c0ec8ec916fa098c4cd8b59076e2aec7c189110f5e1eb44ad86bf10b2379a6a3ccc109e208843ba46ef9a3e0b4410685ff10ea0d146608733009215c46c481ab0aca) (ReplayFast.packedGroup 6 0x8bc02d83791ee60bce6228409115a22ac34986911f3108be58d8b69045e2fb41798a23179e016c4408b7f0236184c0748bd9145a396488e8b3722ba42f2179c11b0c2603a45168eb319c908be81e805b845e2ed402d8c1d166d016e5f5822f176a41e458d8b7f06b60bd408d861301d22f640828ad51526231c43a88711d662d443998bcf19ca0b4410288510d7607641c6805b076211345e182f30a22154c2ab8ba518de425c4e081171a5611ec67442f385a208141798ad515260e3402d844d17d6076435d885106b6129c3bd82c3174a117419a81531d1602ec6148a47128a3234853889519f611ec28b803d07f50cd656a8a5111aa1ecc4738c85005a3482179c85106b63c8c4a08f8e845f2fac08d8613094e03a408282f3166e39bc4d588c716a221c47598733179e08bc67242f38c2628b2161c0f907ae28ec60a889481f322643378c2881d300940d98bed019a03a45da8ad5152629445a88b7f210e03e45e78c83068a0e041bf8b1b166e0b4442881d9116e2fac7488b93009230bc308822f16d2221c9588a630586251449f85d9188e32f460d8957174a3164968909f25ee3f841c880d701ca16c42d688cf0402093460f88a5065e23e43e887eb0d723b645f042c394a22a4c56a80cd17da2d445bf8b3710a2076445b8beb176a298c4a2893f188e306c6568c5925a2427c97b8fe101ca233c10088f9090219fc7ef84ef0ab63d4c5e1422f90a20ec4935826317861e641258be10ab61af415541b38366490c12541b381d206cc5f587151d220124106822f179e2dfc58d8bb500fa2f0c2ad82f30f32225c1db802520da2d449218be10d7a0b0c197c2d103b2240498c42f385e60c7c2e142f381d21c547488049041a08bc6178bcf16362ed403e8bc30ab641b45a8924317c21af415582c3992a2cda155c2d103b23aaa117cbcf010e214472c8477166d08363ae8e4f01f106ce0748bb500fa2f0c2ad888f10fe00948368b5116fe03e43089243179e48ac5168be122fa2cdc35e83cb05a206cc4808a03127e224467e864703b22e941d48b1a836741b48cb8b5081f332dc93f875d0d9e3acc3058a15092e399c70e40ed8c1621d2074c20d0eca2c6c3ae8bcf0bfe06cc0fc873301da03a403e8bc3172603e45a88ad5152629448188a2d1fb620fc8098b691812419c43a8b3717c235fc1f492b1068a2dfc0ec86bd14c648bc4888d59127e113422c8451174a1e9c4ab88db143246bc0d58858841b17fc43840ed8ec617f417980ed21cd03a62ff8a2d01d228320fcc4410e3a03b42e840e9836617fc074844101da174438e887081d30e045c985ff196e30bc5f680f916fe0e0458d85ff116e2fac0d9810501d22f0c78b8119197d03a65288a93019a2fb459b8b5105a22dfc8438cb7179e076442888b717d616ac44281f916d24ac45318945127e311c60d895718b2427c9688393027204ec07441f9996e2f3c9358e2d04c61e6424c8e4917c2429c50290cd174906ce506837f0e223a7c0fc40cd90aa2fa45f6885d10be21845ec8bb516a2033407cc37901e603e441e8d151b1103e61bc85ff1cf2301c24d81b3032a03e441d8406836729fc20240f98bfe301c24d8e79032a101c63882eb05da3dfa066cbed10c22d4442f8bb510ba2f6408d885517d206cc117820d019a1b3c3ae82ab01f24b6a155caa907ce09ac19c8cd0845f2fb44308b5110be2ed442a8d1917d106ce5f6885f176a21545f485f703662fb44308b5110be2ed442e8bd9023621545f48cef041a03342e685d10d9e1d7474941b397da21845a8885d17b221545f481b3045e163c39288dc845f06cc5f6822f019b21545f48bed10be2ed408d820d166e03345d2886116a221745ec882905563a6a117c85d17b2215465b8be883672fb442f8bb510aa17dc5f440cd97da21845a8885f176a21745ec885517d217c42b2822f0eba06cc1618e7b219e1c9419788dd15063cc4030851b019a168a197cbed10be2ed442a8be9058621845a88c7f0be2461a161cbed10ba2f6411781b3088221545f4885f176a15942f8886116a20b0c905849b0ba20cd443a42c397da21845a8885f176a159442e8bd9045e06cc42a8be9058610142f885d109e60cbc43a44f397da217c5da885d17b208bc0d98565088220fa202d1130b96354a161c4410aca065401582bb234e3dfa0d9c85517d221745ec875d179e1d9458d873310be2ed42b285f110c22d4408d8b931056209c40d882515aa2a4c52880f705da31fc2e8853b0e4a41f482d833f166e0fa40ca834506f207646378b7f00562bf44958405007e08e41fd8b6905864ac45318945127e1a0c62389571786461462c91af072211640d944ed832a2aa2117cbed10be2ed442a8e7d17d1046e42a8be9045e2fb442e885f10c22f645da8b510ec617ec24a811b1936159407b844105e508be2768bd910c608bc5da44ed90aa2fa430688551ca62fa208dc85517d2218408d8fa116a108be42a8be91d3e2f644328a1116a1046e42a8be910ba217c4308bd9176a2d443b18495023608bc6c482f2897f2f544248bf2893b20ec6ca844083ef1d941bb81f687673c945748b2306ba2d021d4c60b07023f42179c3b31a390aae3b283771bee469c02181f7949e354414581f6819f1d2c6b4408d80fa41ec02bc6550a4a00dc03e808d00ae184465b8a2d0c71))) (q (ReplayFast.packedGroup 6 0x1ee43db87990da204f444f8167107a0b8417182e502863254130869907d20bc44bb82e70346104c3fc88a90ce61aa46508229261a0cac8038c8705dd0bc6333872285cf203c44f8977075221c43b482cd108a08a4339930d06560b9c643900685cf0cac17882e714050ea644f8977228e203c2eb860d059a08a498682f11406253c46192be85e34c3453d808705de19cc359864311220efc45a42efa61a230c45a8afd14fa2d42173c215129e265c8e48d671dbd085654a8aed16160d545a04167827a059c0f3c261081a102c6764167827a373c3dc81e70ed21c04626886f1c1e10140b481670635079e7e18873192a079c368813d107e3f9c02a87bb1b9e1ee43db8799198221c44078603059a021c6c7844704c241ac10a87970c861fe445386b3034600aa130c8ad11561fe40ce4215901e0d1441f855307d241ac114930d0f2e1fe44538215005607340d18e0f0d65085653d821484532dec5ba8aed16162d049168b70842b3d2410a8b6516122d7c5ad8423167d08568a392ff077e2244501892d129e489c8e492bf1eee01ac58341e786e631344be41978bc24b4a0a1c37d03de08a43088e10828344c45d0413d8f6e41ea09ac21503cd043e3e881fb1c1903fe0a0806e81a34bc46d78b6c80ab1edc03e800d094100d638081ca801b1eec7be8dcf0da2003400880130aea050431d913f0e461a0c34480370eba27ca006c7bb1efa1b44006806f0ae6015427c92250e4600dc3ae916f087d0036087807d1b9e1ee401a800d05ca07a47f4837f06e61054068803701963cba068c1e905ca1b4441f875d1f2237cc2b3813523c603fc0f381a3032d00d63dd8f7d021e373c3dc86d1100204f479780370eba1a1c41f8637006a1fcc75a83e6801b1eec7be8dcf0da203442b3856d006e1d7409a863d09ee1e34282897b1cbe050c30681bb001a34f40d184b8826b1a243428631006b00d4133843e81a31eec7be8dcf0c7e18ec89f81350f1a1a0c0158143006e47ac0688f2e8287005410d86f681a3373c0b387bb1efa44fc3dc80d11de2180c881410f84c2050c087426180fa1edc25041439b9e050c3dd8567213218fc27c88ff04bb0bbc17841e780561fcc69c40e98bea124202dc96310d9009e42a87511086412a00bc611004e005c5d280e9006e2f0c2ab808700b62f644388e571f6e28b43998b5102921442013c871004e28b459b8e5705a22d42013c017174a016c5c98027176a17640748bd9090a218c83d8733006e2f0c5f5864705ce155c0438ad5152629447018bcf0ed62c6c64a8c83166e2dfc1a283cb1d5a02ec0f3894d1382097472b8b5084bb2dfc58d8bd9040a3aec670871883cf0f2c2ec88630c8e155c7018cc71a2e25fc73a85291e461b1c92b4027a0f6016c64a868d07921bea00bc60b03ce2dfc00b8bc300fa159c1d48bed04ba009c0468a4704c109765bf8017178601f45f6825d04c322dc5f5425d8c16005c5e18567075201f40f3805b01d23bf402b865b148e02fc5428418802f005c3058870802f0fec5f681e701d2016c7d387750dfe1c0c37c81e708ce11bc7d38b1b0c2a39645a880ed166e0b44305805b172603a45ec8a1f17d6213400b859520fe09745f0826112660b2c5da868d0b990b2e242855b080d0986348880f059622b212eccdb143609740ce802b034a421200bcfa71636182c43a861503ce39645a880ed166e0b4402d8b9301d22f642028119023e069c7a385a300ca2ed42a9856b090a005c2038be104c23ef450d8f02880f219436181c925dd101635886b70d220b321fdcb7f01da2cdc72c8b510c16016c074889f20f63edc3998bd916361dd48f78c3117c10ea6063865d0b45079e305887503ce2fac7d38b1b1cb22d44305805b172603a45ec83fb129a254468b8c550752207c82f847b229a2ed42b29097022e17421fdcb5117b2219495f86ef19010ea60f38beb01da2cdc72c8b511f4e2c6c1a482d10c160ea42d280ab05fa0bfc95881d916d21bbc5e743a98c16079c5f584b501da2cdc72c8b511f4e2c6c1a4805b01d22f6470388db05a2154c2b48511002e0ea42d480ab018e0bf41db8018875315a43368c150f7e3c0c1308fbd09f5079e02d8fa701d22f6470388db01da2cdc72c8b510c162e4c447884d05ce0ea40f380ab212e16942d48bb51072154c2b48643090a005c5bf83cb07f627f449f88910a9633f21fdcb7f16a22f6458d820505a221946458c1b12021c6495f8ebb0d861f441f487c717c1079e7d383a9111e0b9c0768b37109a39645a88b1b0692236c16880e917b2219430583fb0b4a16a42a98569002e2dfc1e582fd127e41fc48081e70d863a1c5f043fb81da2cdc4268e5916a23e9c58d834901d22f64102805b1c0e0b44432860b226e21d45bf811707960bf44a2893f18aa306c75d83e911561f4438c847b229a33a45da43a981d2016c3058c8085cf2fac43f907300fa2f0a076c37f01d904be064837f0c1601240978d65186a06141d48c1d020611dc173846f1e963aa418c43a9986a0dfc3058d65030a236c42d8102866b0324267422f8aae2e9202dce6f16fe184c58d822f16a20cd402d8eb3179e03a45ec873b0d760fa42128a2d11562cdc3e88ab080b7016c58d80e917b208bc5a8820516fe046c64a8b37109a0f2c75d894d1a2e33f40ec8eb3179d0cd67b9805a845f) (q (ReplayFast.packedGroup 6 0x1ca085c5e1090a156c4318979132a16ec64f80dd0215061618f82b7254621c4584807d16c22d8c5b28775075206145af855b065e22d21d4c875068a28b445a8b2518120cbc2a98c7a856f4a8c45a8b5d006e2d845b28b630aae0adc197c6bb01a21834039858f10e2266c5ac8b3f0ede0edc4328b09065e2c9454e9062856f00dc5b08b5d16c62d945ad8b69056e0ea45b68d7915d614a4321889500e6163c7c587db164914a65ae845b0aae021c4fd85850f321e6c4c8889716ce25241db858f1af6329a1d4cb5d0aae2d8c8168647147d0ade5ad85d70bb2179c5af8aeb262e3302110ccf31a1108361668d7480e701cc9988b6a80e72d6403e8b6116ce2da40398b6302ca08845af8fc50ab62d6c1068895113233cc3e083b702d21014301861115d60adc5b28fdd0ce622a445686b30a66405a15bcb2515d60d745ae8b5b16be1d7408482b71ef6358422689451a7a33ec0e6806d16120ddc59f8de3187a12b215bc75d0d9e01f41678dbf107e241c17883a8841b01cc5b18165164a3f145ad807d16c208845af855b16d22d9c321866b0cd219946798b5d041a2bac372898719163ff45b286cf0eba3422106cb6901a2009493f820d0c222cfc15b8b6480e72da403e8b6116ce034435e8073115622a4339819d0d1a103c5af8b3f0ab614a4321866521ea021c5ae87330a8e00a43b78b6516121f4c4e289f71812271c64a89170b65151e3718b5b217e116c2ec862d137514a603988ab11520674207868d0ce630443718b6916ce18e444c8dd5192a43bc29885b31f4a2d744ca860d1a2642fa039cb6916ce1e6c37187d10c26377403986391132375464a85190a623d8c5ae860d0bee3e345ad8b5f0d66385c0ce88a721662d92039c6130fa22d9c35e86e316d2190c3e6851f0cca014c149808716ba14a45928c950a8e01cc5758b3f101e0df4584874d0c6600a45b28803202e182c43289f704da22b470989c7187a19cc2ee89171d1d18ce3718b6916b642fc6a3845b0bce26ec5af862d99a623aa294c66516d22d9c3cd86e301a20bd43168b3f101e3024294462d8cca2d7432186e316d218b45b346138dc62da45b388951af6190c3328b2516ba184c59f862d804a28445758b5f0dca26346238f2d21fa49bc58446139af62c9444a866516d22d9c3cd86e301a20c7c168880f0a53182c27880291bc62d6c3a585288c1701f45b08b5d0aae021c5b48b670f361b8c0688b651006405c43289c50e6a09b44568b090a521dbc87a40d181a2182c2d6c5ad13bd03465b680d100fa29ea305c61316b218b45b7858f20d22da459f8b2526622dac44a92430c1619a43328b650fa211945ae8b630fb631a45758b090c6318447db462da4da2d62309cb590c26163c947461396b21efc52f8b690f7a291c45e88c516de2dac130899b0c16203c45381690d621acc30682cc8c1701f453d8b6d13360edc5b49069164a2d6441785ff0f321edc5b1858f167e0d1c4628b6b24862d945008b091bce2bac29887db16b917fe4cd807d09560a1c88c87928bfb3c844cd889502da291a2f8ca610635075e3a587af03ae3a82261c64320c506162b285fb19823374346904322ae130c2d286b5030a05622e5ce3303d2034a078c68f01e2316a2e1c7af078e076c74481268b5b01f48cd42ff85ae02cc17f458f82ce40642bac19d115915ce36c86db23410fe616c88cf184e23e41fc8dea8ae30b34297868b0c5915b6043898713fa16244488ba88ad71c7c10e854b81a620fa152c867054914ee07387de8a73446c4714529810e18ca293cee10ea50cbe428832e85572144155409f80fa027a292c0b71871146e44592c88a2f219c95e451390923862035d2ff00d50ea606983a8834716ac0d145118d861f92282c07d131113f6069872289f321943ee44f790c2475a279c0cd25a1063e0c78dac89df0b447da44b985b2377a25ac6c30fcd09be4328c42828b051413744978e6a4902062c2e10189106e332841a89231cd4468420f90ca083a244c5691d9911de244805685db301406140d38ad20bb2061c2eb01a501be061806e827f04fc0374145828a01ba07bc0f700dd02fe05f806e814b0294037409b813601ba053c0a700dd0286050806e813b027403742ed8ad601ba04cc09900dd034e176806e8147028c037408f811e01ba009c01301a50536009814c82a3004c0a8401180220532223c01102a103ee00880fa81fb004407e41038022040a220c01d0aaa15e404380210b1501ae58b8af9171e2f640358b7a88472fac2118b1e887f0d9c7d9442380d62e5a20cd30b16ed105670088a8827b1edc8a580558f6e015409e8143082a10643b587b925fa3f6483d887104c2079c30683b307d213d42e082cd0846109659d8ba917722d5402c8b008847230c10c8d5c8833413c0a1441582861dac6544407802e2bf20a1c7b7028641ea1fdcb770aae2dca1d4c9b1087a39c2178cd9318b90bbe9868b8285cf031c30581288347451c8de91c70b72359c06f8aee828704f46e787b904c2059c0a18c130cce180c6518383034e10120b3d019082233b20a1c1e704c201546e787b90da2203c0a181a70c223acc0248845080a1a340ce8693114e05bc1598797025245a427d4143827a079c13083e900aa373c3dc87b70f323f242fb83a90d52068c45487f9082504f602a87bb1b9e) (ReplayFast.packedGroup 6 0x19cc45787d10b8e1b0c3ce82f113823ff451a8ab9170e2e2c5778b430c8e19645ff82d9161a18742688ce3078a290439980948b8f2e4457d8f29169d0bc64e68cc7010e1b0c3ce8a750f0e0b6416e824f16922d0c5748aaf14522d14111c647133d06d64318087132a266462a81b51ffa4b8453a41b5933231544ca8cf1198e218c0438a8f15a229345e08b9117462bec32384850e7e06d44cf83c50f6222420f9c65f10c61c4405083bb04c2227c2fb860312ee183430885d711ba25f41b982e119fe035c6cf823d0376088c15c88af0ce616e44cc8c55016b230c8d940a1800e197c130889f0bee180c4bb80870c1a175c03e85750e2a218c0508a7917ca2f1c5cb89c1138e0724242891705a60b642dd8b3b016a2d52050c65f0e2a218c2ba83bb04c2092c44f85f70c0625dc043860d0c22175c03e88ab115a1f44339819d0d221a8415c8899112a0edc3cc80a1034646d44ca8d1303e6059474b8f3d1c2e0caa0f9cc090a5a25fc36192108143226444a8295076e128c456867311564ab43e88863000e092c44f8977010e175c03e88dd0c72374417892fd09fe4bfc0f9911b014221bc296871f05a6423406b85c70b7220fc90c89948e3f021c41d82cf0e16113438f8afb15ea2bbc3618d048e3f3dec5d18fdd170d14b659a86c31d010286439833b06821bfc29680a08e2b15d41dd80070cbe098444f85f70c0625dc043860d0c22175c03e8bdd171e2efc5d08af9115622b4339819d0d420ae444c8895076e1e6438a8b4d11ba2ccc05c871f08ae2f2c391c74b2625115e59982d30c222be43018ba1159a2924545860d171e021c67992fd16f6446c0a98b171ac23dec0568945089e115a38fcb3305a6184457c860317422b345248a8b0c1a2e3c5eb80871b621b2467992fd16f6446c0a98b171ac23dec38bc0ad128a115e22b8cfb1d9e01aa38ac24b0a2e23246d8816516651c0e6738d8f033d1be6433883721e6255423d8dfa8777001c37c857517b108665c98afd174a001c12580870e261b3c084875d0e060d14419821919ce25f46c78b512376067c1dd8fb08e272f0c323888f17262f841258a91179e116c37d9127185e262c6738a031b322242381cafd174a001c04386cf02121d741a2821919ce25f46c78b5120da067c16c80df08f643ca37dc45b0f46449c6668e148df318345c98603174a09845f0865f0d861be45e78739115622b43e8867311651be61308be10d86197c431860d17262b545288a930c222bf403e8bc30c062e94125889f0bee25dc04385d70df2072437b82d317d6059459b46f99726121438889951382359c6eb867316a222bc97e87d125fe243a37bc647198e33c40e482dd133e0f143d488908d532f34548903a8d372f2c548845b20922242344ca910c8e40ea343cb5515d22d245a28b071d7a338c591465f8bee197c5da4683840a3ffa32fc5f722fe09842fb8bb30aea2ec4361861115e6180c5cd807d175a18345c48a81147a2b04125889f12ee021c2eb8bb9115a2ed40ce86a10e7e0a6432f8899112a2cb41db879901720ce45a3809f010a4c4c6a48cf325fa2dd488d81531622358401f8945128e33ec4e88d0f00da387c08a81d50336411a2bad0b30ae919fe2fb90088cbf17dc5da90b30cbd199e8bf8bb88cbf09842fb8bb30c062e6c3068b890496227c4bb808717621b0c32f8bb9037a05944558d4905722b8c46e89b3228e384c480465f8bee45fa1eccd792211051e1ec8147033919763b28d28821700fc4e0810a8cb3156c33c80dd0b7119363478f86854f1c5c15387128c7b0dc47a545df90aa156c2ef88088c771cec16881d905f6251449f8c55183627dc451826e867321941688cf915a50b0616080f706721b6439846379a361cba31ac5dd0c8e037c6eb90f3132a0b6c663899e8c670b6c92e4631833a22ba1abc2d906ae009a0c5c63103160042318d1d903160532316c41d0675184e3468ceb220e0ccc66e42ed8eca241c1768e4f05d60b8402181f6800f22d45ac8007251d182e3088870800f001c92180728a8f0dcc170821d0a8d16ce1b383308a8f0cec64c8535832203f2294c06123f9145630185651f9a14d47b1841f8a2a15c2197c1bb03e50bb617691b88407298441f418586ce00fc3678cfb13d224240364007830a3f145ac800724da0cbc5b7410b8406042a003c007192a107c5af8b65167e001c3188b090c222d6c294803716c2021c60482cb16ce14a40a488b4883f2cfc5ac80070c622c24068852916ba00dc5b08557010e06145b28b69083e0f2460488bd138a2dbc5b3869911fd107e60e800796ca2cfc5ac8b5b030a2bac0218351000e17dc5b4873f083e4c0c584803f040a151c198441f9f920612003cb59167e2bac1a88b5b0a522d742f3804316ca219401b8b610aae06145af8c3d090a30b42dd8b09132a26749818d171226255459292b51b3a02e420f80068a8f24a46458bff16ce420445a452996d214a45b788bd16b114a60c2852900e622d2294cc3111690ade369806e830b0adc0c2852906ee304a294c185056e14a48ed88b48a530adc95181851bd22d6c5ac8b3f0c622bac1a88b6510ca01f45b08b5f187a156c24285e10b7626644ce8c5512aa1d0c3e888ab07d23ec4609837d1811052e346814a875303e48629062830b0adc30192a3030a2cfc197c8b50b1e)))) (q (q (ReplayFast.packedGroup 6 0x180c4bb860d0c22175c03e8107171e2e8457c8b4d08b60b640ad894d1dbd056e5d08087198e3d348938f0d0c8605048318b32820f01f42fb86110c1a180c043889f12ee024c00380b5228e175c81386bb02ba068c339810705b2058c689897f1a5a29ec44688a9158a2e2c5ce87d102b5058e049800700fa175c2fb86030c22183444f8977228e021c05a902702ba041c16c81a30ce61aec04a83e9129a25e44e0807f1956058c51a8b8717162bbc446867901be367448a90f306522ca46698487211e314c057931a82c716d486441078d76021c5a28b4316922ba422d8485111a16ec0b18979138212c425990c9020e202c989416388b61aec6898cc712fe27e420191271812130c5aa415d8d7617dc8a38603010e18342eb89951332344c6928c5502ba2d145a1845b090a4324258880b0dd505764ce8955132a024c003889f0bee180c4bb80870c2201f416c897f111a2bd47bb8b76816b451c8338bd916a20ba435d82d91a65024e04a889f0bee180c4bb860d0c22051c2058409033a22a43e8815d01262f3c5da8bd917260ba44dc90c88127079c0a3815d1b62024c04a840d081600ac0ce88a90fa214cc125840907d2227c2fb860312ee021c30686110bae01f405a8a4102c606f493587991bba3e3435986431b4a09ec5d08b87168a1cfc991427b836e2bbc02c8b42836f116c3a58e171ad202e457c4163810e2ea45ee8b9722fa4c548d2415d81260254205819d1152103401585330812051c1f4889f0bee180c4bb860d0c2227ac21284d105dd02d62fb91470c1a180c5c48bad17362ecc5d88b4717721cfc0de926b13d62cb43cc8d4905a22812049c0950816067445487d103ce092c2048147113e17dc30189770c1a18442eb807d10d2058c05a89c1138e32cc48b82e922fe33c41748f67139a331c8a380870b8e1e7453a8e1f05364b940db82e90f3a451c78d80870e7e121403f85bb0dea024c544861709d6139c44888cf1aba057413d88d485d326d45da40b5812a1034205802b033a22a43e885330812079c0a383e90c1a184430185f7236602d45da8bd9174a2bf45c98b51185a01648648b1b183213445e740b58c1a051c2fb81e70169058e2eb82e9236607cc2eb82e9236646d48a3824b010e058c1e688c3176a2f648a68be117862bf45498a5115aa2d44361863485d3271c48b81a3200e15ea0b1d1b50496021c0b189c1138e33c44b889cd122e068c8de8bad17662ed47e086470c45058e8d988c3176a2f6457e922116a243245208c2d166e134458d4095913e17dc30189770c1a18442eb807d04c2197c04a8147115622b43e892ad0ce6067434886a1056a02840d191b5133231540da81bd05c6464c1da83ad2366058c0a68011014e20fc35c86e109a24bfc0f988b31c1507ce4618b92836b227c4bb88ad0ce6068c4cc8c55132a331c48b91b5010e01f40da8c1914f23f2c85288991e1a29041db845b11922d0a0dac89f12ee068c4ca8cc7122e46d4043807d1d8a14b47f98fcb0dca191c5448bc10b7a2e2a050c2e92642423204ac65f04c2092c44f85f70c0625dc043860d0c22175c03e80070776028444780950aea06d42e081f316662e3c5d08af902821a541b0869b25fa2c5a0f9c24b010e218c30e81f314da2cd48aa8a2515562cac5738725165107ce04388630c3a223c12582d3078607cc5c88b8715de1b0c3ce8647017224042b641f3810e218c30e824b0e2a1214811872f03e6191c97e86a88c3b092c5978b8b05a61c5430e45c18496021c11e87150b82218c242872f0e3e2cbc169861c8e5f021c5d190e916551c7e38f8a6d166a45545128aab15ce1c9637b89c08e3f146c75e8afa8e2b4bfc3a5873f25fa2f2a0dac0070496227c4bb807d228e30241d9823d036a1cfc2e0cb330b822efa0dac23d010e18740da8b330b832e8475e8af8836b021c0da85c10b8d18765df92cb178117062429022878b223c03e83451186170211ecb8b16522e1c75e8aee83e72f045d18afb166a2c641b08ebc812b197c13086110c0617dc04a81f310ce08f45eb8b4f19ce0b841e2423d81420eec3ce857504790f164be837319fe151c3ae91aa847b07cc04a80a1111e09841258603010e183430885f700fa05048a388dd12fa0dcc1708cff1b3e073411e81bb1f5e41648d08317076e01ac4ff889083e7025405083bb000e197c130824b113e17dc3018977010e183430885d700fa07cc4ca8cc719e218743ce8575171e2a2c1e286cb1f5118764ca8cc71332021c5eb8bc117222e8c57d8ce70c8e2c64475845b179a1d740c28b7c83e70254050865f04c2227c2fb860312ee021c30686110bae01f40f9861d198e1c545eb8bc117222e8c57d8b4f19ce191c6eb88eb08f6116c5e6875d1b1e4cd238ac5d70c06184444f85f712ee197c0f980a10776230c5a086030c22183444f85f712ee098432f83bb012a175c0f9861d1a26021c00380a11186092c16c897f0d721af45bd8b7116e62bb479e8e7f1bae11ec38143c5911e021c5248acd177e2e8457c814104460f14448461d929a175c3018611113e17dc4bb865f03e602542ba8ede85e33ddc5bc41f391ba25f41b982e119fe035c6cf85b9047a06ec33991ab115e0424606409581420eec003865f04c2092c44f85f70c0625dc043860d0c22175c03e871110c607cc0da8f1b0346) (q (ReplayFast.packedGroup 6 0x33e01d809318120004921824b012a227c2fb860312ee021c30686110bae0d14437810b027a033c5c48b9b17662cb46a488bf01721e6c39140cf8bae092c1a2886f019e001a09ec0012486024c44f85f70c0625dc306861100fa2bbc57b8ef315f61d2c3cd8428819f021c44f89771812042c09e8b4516864be45a78b23169602e422d86bd019d04f660483e9113e25dc04380df1f621be44a68c7d1a2e194c1dc8d3682172ed457e8b5117c22f3c06f86bd0df100ee0009243012602541f4889f0bee180c4bb860d0c22175c03e81090eba1b3c01d84f5000a109433f83c5043100ee00086cf0eba042404980950c1a184427a8383155213b40c380050d66297c3e1859a800b353c16640018126001c04a83e9113e17dc3018977010e183430885d700fa00045c48bad17362bcc5d88f190076451c5a3810b165a0d2c75e80b9177205046a480050d422dd444a807f027a2eca0a0c6bb08b63354800410b8bee0004049803b1c26451c0038f19176218445798603173601f45d6860d171202541f4889f12ee021c0858bb902ca35ec5da8d491a821e64802410b9c262d1c8a380071e322ec45408a3d1582175c3238f431a921344588803f0e8e0d541028e3b212625344a886c7198e33ec111823504fa08da01dc5f700022dd401d9007177100ee2eb85f70c06021c44f8977012a0fa40498007000218345c4807d175a2e6c3088af316ea163c5d9807f02ca00ea03fcf19150228f45608b2d010a02e41dc8d61127e251c4ab896f19a646bc1c885890b16186430d824f04a64432000c093000e025444f85f70c0625dc043860d0c22175c03e80010b1e103c125819d00fe22a43e8810b25fa0ddc43990710e6618e404086430282055c6aa8da482af36c416983cf17ae2f645e5879b036d05065778b7116520b4c1dc835d01d5042e04a8001081e067403f88a90fa2104401585210b1e092c0498007113e17dc3018977010e183430885d700fa204c97f80810282218c0858aef16e22e4459486c305a63e52085d11b021620cc36186c5151e2b445268bc115f62c6459a8b7d007e0ee447980ad25ae14940758e730a0e3b3c607414180fa180c3068093000e00042c7824b012a103c0ce807f11521f4440992ff0102184488d889f0bee25dc5df8af916f6096459982d3077203ac22b86431129042e88d8863090a243c1e789c713920b4c16f8db31966245c1198ae7166e2c9c5128aab165e00fc2598f97202a0cc2040c08717422e1c5ce915b16560b4c682407f812a000420784110056163c04985f70c06183430885d70102001c44f897700fa4bfc1fb807f17ba2e0c5cb8b0117ca2fac53c8b1f10c6121428d89c9058e2cec1198cd7189101fe125808700fe331c220815f10c6042c0f988c317862bf45498ad50dee2f82085cb7115da2ddc53b8b7d156a1bda03fd2ff12f2270403f91b31186036697f8bd917862bf45498b9317c22c6c431810a810314841258007113e25dc03e92fd06ee03644ca89c1010229e48d988c317b2359c5c940d9a2fa36c400380871a26057c4318f4d05a621cc39980d901162ea4083d3151e2103665d28b93179e238459b408b9a26230c79e8b728103021c03e8979132a27048d98a79077e02045c78ba102821a6a040c89f03e625dc4318f1b1b6212142dd817f0102432439c885700fe0a9c344808a81032f347fe8bce8003024c003809507d2227c2fb860312ee021c30686110bae01f48a38107010224344a68979132a27040d18673000a036416c815709a23c9445d8edf235a056c0008a7b047a2a8c57a86750c8e44e4362844f0f9d055e44f897702ae2c345728f29162d055e00382d9042a391a06cc1a30ce601f45a28b4316922ba45578a29169a121433c86750b7603640ab8b070e8e00fc259844f1ce616d438c4157845613443b583b30d0d001604980950c1a180c454880f000a405a040c1070bee451c0498007113e180c4bb80870c1a18440408b4516862ba45a68157169e2d045a888c316aa00167e3800482af01f45a4888d14e228a455781c90dee30240b28b548103256408385f7228e024c003809507d2227c3018977010e183430885d700fa0b640ae8b8f177e2e8457c888d12fe058c5eb855d0d96020458b84d116662dec1dc84748103037c03e8bbf111a2b345248a8b05b200fc1aa8fb112a6343c48b811302223e5c02e8157017202bc1fc8b33184e059448d8bdd077e02020b1c6030bee024c00382d9113e25dc0ae81070c1a18445bd8bd902c6001413dc8c32619058e02a861115f2180c5d08d17198e024c30684d10ed63f1c34a8301166505760838093000e02541f4889f0bee180c4bb80870c1a18442eb807d02c605745778b7106a22e4c13d84d11f8e08f45cb427b918600145cb416385b2451c125897f0d86171c57d899d12aa056a0aec4850126001c16c8cc7020e17dc8a3809507d2227c3018977010e183430885d700fa28ac220815d05d23c6c2dd8dd70e7e2a245518aed111a39d464f853b139225546e6913915ca13441d9415d812a041c2fb8603113e25dc0498611000e0fa4306899d12aa056c2038aed1b9a2b942688fc7118622ea0adcf771b3a08a42688b26820f17dc0498007113e180c4bb860d0c22041c5c68bcb16962bdc2428dd7133a255417841078bee451c0498007113e) (ReplayFast.packedGroup 6 0x490c0ad8bb3176a06fc5ba415b8052000443a88710e421a341e48dc90b2e35aa0abcfad165904f6115813d25f60d24593413d90ce051c921803b000201f409e8b35165e21c401487331aaa2ca45028b2b2072052e3328638827b219c2d5822b063e051c0039243049600ec000807d113e214409e802910ea0e0c31c81b30c8619944bb8ec917222e8c5be845b0bb2298c6659126827b219c0a380072486092c01d800100fa21c4399917d00fe156c1558cbb0d7a024e0498be082272ee45da8a6b1765024e4618b7c80ff2f1c5e18a6b178100ee049803b081e067445480930076103c208802b033a000471585330d5a05ac01281a88077024c0008e5715ee024c2c78bcd000201fc4568cf70aea19cc5d78bcb179e3f745c68fa10126163c6d880a100fa2ef4067803b113e4ba429c853117a5028620482f3255e22ac67b83790d26067434882b50141024e01d800125d22f4c4388093010e14c4866866513c6025c31c83df2486069c0638d790d6e13342d440978cca4334298800110ea18ac04ad0a70b52047c7d2409380fe2f3c01d8b3116f22d2c1a387ff00fa2ef40678a4515920004049814703ce2f2c5e68865138a072458a894d132a27046f3826515ee40ac5c692b9175d024e03e8bbd019e02549748bd300fe00ec3ff8b79166229145438ac90002001c892880f0772024c5e686390c8639a433988ad11520aec80b841300523afa049c00700fa2ef45bc80cf012a256c01d8b31224a46bc09d8139026e0ee44b5800110ea2f3c5a58347148a2a1c9218bcb01261b143638c271236044c8c48383012e10aa089d24304c24ba45e9880f000201f46f382650a62448c90d86730d1a3a5a049cb4b179621945bc803b16620ee49748bd300fe0d1c3ff807d177a033c4808683127e2c546f38092819f092c44681e701a1025603f8b4b00761ffc04a814703ce2f2c6d88865120502564a7894313164ba45e9807f00762cc45bc8b4b068e1ffc5228a871592000400383b905fa0bec0498fb7162a4c1c5e59243005213c45e68639171a2ebc321866510ce2e7c05980bb0ab217641828ece812700ec29883ae80ff01f45de8f9d0ab6052c5d7403b96f200ec6ff8bd2807700046778c9500fa14c40de8f9d173e01fc67b803b115901fe64a8531173e01f47ce81bd000233bc00d82bb04da22a401dc6731ddd006e0de800119de203c6bd8c95033a22a48918fa300521efc401400180fa227c2eb85f70c061844306808712ee02541f48093000e0004921824b0036339c03f815d0076033c5c68d4916962bdc58a803f05b2219c06f83550646042c4a986b91a1e245c0898dd706da066423d8673033e317c0b1886f02bd00ee01d807f00360254301840f06e6212a067c5f70c06184404a83e90126001c00092430496006c673807f0076022c6bd8799113e25dc043860d0bae033c083cc2f00fa007c5c48bad1766384c5888bb508b600fc57189b3137631cc4ab8cd31966449c25b864311320edc1c9861b101a3fd200fcc2f00fa041c5a18b49155e29c45a78b51160e116c201803f0d7a35a44dd89bd016e02bc6698cb30466449c4668645003e01b410a8652820f0b6443380df020e1af45c88b1908b60d5455b8fb0820f219c0858f5d06aa116c586408b913e25dc0438ba306ea2e6c5788b45161e2e7c35e82d906aa042a01dc00100361834673807f185e490c049889f0bee180c4bb80870c22175c03e803b06e60b842a391ab14ca326405581fb01162dc45b98b7916fa106437d8b8281173f4c6178087020e2ea45c38af1174a2c3c01f808b125616ca083d31b131a311c09e8cbb020d00ee03f80012486006c8be803b0c1a339c617824b0126001c04a83e9113e17dc3018977010e18442eb807d042a13d4329815708f6056c35c883910761b6c36c81b704322b7c7c9902f07ee02a40558fd32636261c60d81f316962bdc16c8fb083e745f46178d69262607cc98a42198d26229c31b41b790761ae46738007113e25dc04385d700fa21bc38d920d115202ac3398e9706564c4c21485171689056e03e85d70bee180c308860d113e25dc04a83e901260004921801b19ce01fc0ab847b09ea056c10c8693036d086627a84131a361ff43984157842a092c04381570ca506de04a818710de01fc000801b19ce490c30686110c0617dc03e816302ba057a0b1c83d14c2143435983a321fe112a0afc83f14ca322404e90e31fe10576172906e82b70fa410a824b113e25dc043865309ea01f4554807502b61cb40cf8acb20dd056e043847b02af28ac293813d91861c4a03fc0010036490c04980950c1a180c2fb81090eba1b3c0b283730e0613d455484ed000a45b40c3920f0d65006e00080950036103c208819d18be00aa01dc5f70cfe2ee200dc03b0126302400092430496001c04a83e9113e17dc3018977010e183430885d700fa006c35c80cf00fe2d1c5a28b4316462d2c22d83b30ca60ee47bd407f9812092c00380871e4a194c0858b89175a2e6c03f8bb2819f184409e8afc803700ec0498c090002490c1258007012a0fa444f85f70c0625dc30686110bae01f443480cf073a40fc71e813d048a006c1aa834b1609006e6fe80df010e487c7d8810b129a254c63e86bd0d92331c68b801b173e2b245438b150dca100476e8f1d0c8a3b3a085c8671ff5))) (q (ReplayFast.packedGroup 6 0x2ba40198b430bc23e1443a837d1a3e001c01d8d7b115614c4834879907d2021c00f8b44811700cc017800110ea0df44388cef192a347c003803b00fa1dd492181030ce6022c5b88b7715da2dd45be85e10ab61af43148087109214c45c1408b8076347c000802f192a33bc438887506fa00cc3ba92430496001c1f5815b030204f45c48af3176a2ee45d985310f36021c04585e7020d04f60178c9502b6060468f800707d600046778033007621c443a837d00fa0d143ba81030ce6490c12582d90e66219c0cb8d7b0a621e64043808b027a3bcc34e4197972e065c580418180fa37b42988bb90ab62f1a0adc0011a3e00bc6778033192a00ec438887506fa01f41a28775020619cc9218007200e056c2ad816b91862f0a0adc849049604f44618406827b0fac16c810b25a61af42f08b9081bb156c08540339156347c000802f19de21c4399887506fa1d8c64a813d228e00ec1a280831152067414c86731fc6001c03e815b169a2d245578a2916a22c1c5a08ae9168e2d547c286bb019e0b1c6bd853120d21e640438b45169e17743e989bf08f605ac16f82dd0066066c32c80dd030226720b5c9031eba27642268df11031056e68f8001005e33bc438887506fa1d8c64a813d228e00ec1a28083000e01f416c815b177e2ec476f8bdd0ab625342989069010e3d320adcd1f000e0b641f48001192a33bc4388875068a0df43b1813d010601f435d815b20ce2f0c2038beb033e2ed20adc6bb1a3e001c16c800119de21c4399887506fa1d8c64a813d228e0d1404188a9033a0acc11384f507d219cc7f1807d02b605ac1028e4712a2254c4a78cfb18aa245c4b58d2b08f641a45c18bb916022f1c163843f06624c9406f855b039a2ea42dc810d08560edc0db84db1542286c530879706361b7c03741b78d4613342d485a1061220e40d9c1cb01a505ae000887506fa0d1464a807d16262b945888b1f019e156c1d4816a82b7001c16c807d0496056c5898ae516222c7c0cfc55b0a6205ae043810a82b7092c00382d900fa391c4a8895318aa245c5ff8bc117662bec5f2855b264a14c4851413d9a3e420a041c07d14f62124003808307d247948dd82611186044e5858b7716822dd45be855b10f5020e8a38a7b1092020c5858b7716f62d045ba82050ab61aec8494083a28e29ec424900711862f0c5a88b1b17b2156c35d8682805f055c09e8d1f000200bc089808317621a341e48cdd115e064427a83d8810704f40898b7b005e2e3c0ab8b4d00fa2efc0008d1f000e156c0418de702062be433981968227044c593802f1652055c591807d165e04f468f8007000235e457381030ce61a34596855b032d044e01d802f0002055c0ad813d1a3e01f40418de7020619cc34681131bda14c40b58667176905ae2ad8163978e2f0c4618b768227451c42886bb000e01f405a811316862d245748b47019e178485041138d762144089800110ea0d1403e83eb02c62e245c58aef019e042a0b1c8510d76000443a834502c6120c242847f1e322b0451e890312fe3ffc4ad894d1969058e1dc88510d76000443a834502c63c64579897f0672230c4a691ad0a622ee20b1c3eb00fa058c446819715e9058e428810b1b56321c46185311601044e6d18b7116822bb44328915122e3ca45ba4103915e13d48914083805e0004438813d0ee900be0008875068a21c4399815702b604f468f800700fa227c1328113115622a41f486730d1a451c6728103049636c431c86430cca021c4bb8901106e3d3476b8903136624a449f8955138205ac64b8083134247a495d802f25da0ee47344103800221d41328157022622ac608911900560e0c09e88a90d1a451c15983e9068a21c4399815b1a3e001c01d807d113e266c2ff83b70f32291c0298153034e05b435b84cd09ae16a4094808712ee3cdc06b91690206353404787970d72058c0cf8bbf16662d3406782aa833f01f45008b2f16462c9c067868282c72c5c5828b07154e29a41918c37246d044e132800110e221d41a2873302ae056c09e8d1f007601f47dd811311521a341c180172072067c58b8b1f16262c4477486bb14f6156c0b1419f9a3e001c0cf81b30786230c5008b7a83672f747a78b82833f0984454819d05661a348a38d1f000e01f43cc87ab0f222f1c5ee8bb917062d5435c80cf0ab61a0a089c265000221d41a2815b027a347c003803b033e06cc089903883673eb458841139f5a044a0cfc24b04ca00044388875068a1ccc003803b00fa01fa0b5cb33165e2c8c59b855b0add01fe8be8db11f7640e40b5855b00fe2c4a0b5c11b02c62f5c5ee8a6b162d058e431890113661bb461f874f0755046e5bf8b1b023642f45ec415f97622ecc5dc87a31579056e68f815a82bb0b4c81c413d828e04f40adc157181104f609e8157a2323044949802a827b04f401d81570456051c0039243169e2d448148b4082af0004438887500521d941a28b1b161a2c1c0128b0b02ae2c4434c83c90c25055e0a38007160a0ee42d58d3f0a62230c58f413d8076000409e88710eca2c14921800110e21d9458c86bd16361e6c03e8b1314d22a9c5108029161a1ccc18f8147000e092c428815b1622219c2ad89011eba26cc22884590dda36340e9885902ae0fa4859863082af219c41b8961235e2c2a09ec31f007604f40ab8147000e) (q (ReplayFast.packedGroup 6 0x92c399802f003e1f4401d807d00fe46d4016800701060494033408388b615dc5c485dd036901fe000887510e2006c3ba824106ee35e46d8824b0e6600bc00f87d1007614c48be8067089a168441c883d0365019e42891470dd63d744d98c8b00cd00f603e85531bda168c2d09053225a1012019c01b003e06746bc802f0d26000443a88710eea0ddc080914704821fe46d8824b056a0abc15c88a70ce60d1439987d10076190c019917d0f8a3eec8c9803d20fe0a5c1db8891140626dc4a1892f0dd63064226806712063bd417e406785a23f945a190c9168d00f634088c3263900ce00f87f904960ad400d802f007601f444785310cd6297c0c0802d000e0f5c12d83ad029a0972016d1b5010e451c6d8838d181202d447e8c4718aa3cf460c83b906562b8c908401b805e007c3e8803b000201f400d8673033a1fe43fe824b1b6221c443a82650e660d140168033000e00f45368a2515562cbc5938b33160a2cd46aa9003165a033c2ad86390c861a8c3328e51010e3b0c4d986830dd62c8c537844d21a2177482284da807b00cc003800110ea0d14438873304ca007c00d819d0ff21ff46d8824b0d221a4c01787d1007601f464a8cef1fc6451c0418181020e14c46bd823b010e1e640d480671132297c33484ff007a3fc4752883b107a0b3c47e897f1eba31544a6844d243a4afc95d844b1dbe11ec81040679baa014c7d24033800221d400f801b033a0ad43fe88a70d221a4c017807d00ce00cc64a8fe305c60eb41da8fed07a643bc0a6854f0d6e00f62528d448067227c017806712ee021c00f801b033a1ff40509147071a00b40008875068a21c439982650ff236c412582b50532229c3488693094e1f4401d807d16462c9c5998b37160a35542b791f1058e00cc10282cf139249ac1d683b504663774853814d046e153c28e84a50079019e016801f0036067415a82b9114e025c81c800110ea21c464a82e3075a0f4418683d320fe06dc7b14033858e058c4fb8c67118627044978be5139a276470f8c79096a206427381d1182e1522016c00110ea0d14438873304ca007c00d819d0ff21ff46d8802f0fa200ec03e806703b200b42a988351bda31bc4e0807f014200cc90e407f80fa00bc0168ded05ea000443a834510e21ccc132801f003606743fc824b0ffa00ec003814b019d00b6033801f003606743fc802f007601f403f8bad16ea2ecc5da802d037e001a03fc03b00ce076400088710e66007c00d819d0ff21ff46d8824b0fa201f403f8bbf17862ddc43190bd058e001c63380a1169101fe033809b13460bd40008875068a21c43998265003e006c0ce87f90ffa36c412582990ce600bc01d807d005a001c169811b00fe18e43218a5f0cca188c3108275026e04e408280251a4604cc4318a8b159a411c5eb413383b2214417a8db112023b24761893f142e2bea082c2d310a2451c4bf8ec9129a4aea016c0670136273c17a800110ea0d14438873304ca007c00d819d0ff21ff46d8824b094e00bc3e8803b0142451c1c18105002e00b4092c79924d645f2016c1d910a20aac3768a2914e22d045a789bd058e3b247fa823304720b5c16a84eb11ca00b2033c09b139e268c01d885105ea0004438873304ca007c00d819d0ff21ff46d8824b053219cc01787d100fa2c5c5858b1114422a9c5348b1316322c6c431855b11863fd463c879b163e13a427584e7024a0e340508097160e0b4447e89151d4e0b442ad82f503a6076c12a9215127623c44698067017604cc07288ee824b001c31c86431ab5026e01d885105ea000443a834510e21ccc132801f003606743fc87fd1b62092c017807d024a076458b8b111626218c2ad809b120602846d94125928626dc42886ed0f3245f493588971e56001a04dc9b71206481c1688b4e80673e142ad89f7177d006e00f88ad05760fa4019802f0076000403e889f10e221d47298265068a04f400d8125000e056c2c7899b0826451c1c183b7030e339493086b50cd6199426b808712ee04a40558013135a026c04e883f0d7205744468da3177e2d24589853f165d0576604897f1202253449f895e82b7000480b92ad09ea009420a4125915a007c15d813d00360004438873304ca394c43a802f007601f444f81e70812103493580970496405c6d89147070631c43cc808712ee153471586ad024a297c33484db21aa35b4226883f059e3d7209ec00110e21ccc1328e5310ea22b400f87d1007604f41c681e70812134c2068db10a9a38ac29e9311024a325400b84db089a2a6c28989b31186322c5858d8116f504f60008875068a21c439982651ca6007c456802f0fa200ec03e8007027a163c041810797062d545ee8b1f0d76041a09ec0070496405c0678cef09e9041e84d8dcc8067007c019808b1159033e0af807f82ba01fa045c2bb074d00ce00f800100ee15347159311023221d2017c01f00021a3443a802f006601dc2a680e9011638aa019c02f0d1a330401990df115a2ab48b29082806700bc6608763003e00cc136802a811704649884033a55a0644130402f8002007c660868d005e1ff43fd8721248a00aa017c001198221d4346877506fa0f2443c401f8002347c0178c9519de00cc00f868d0205007e017800119de022c5a0801f16aa230c5a8401f80fa00040178cef01162d240678b47192a) (ReplayFast.packedGroup 6 0x409486b702de004c016c66520f5007e166851900c6292a00dc5f710ea0f2408c801b0ce6421435a852f2085006e2fb8875022e046406b80250eba47ec00b8001003627ac83d401b800245c42fb8875068a001c757907b1e2e3c847268149239608fc4528a0b129e398c99940018002006c43888750ed2007c64a80330792337408c802c806700cc125801b003e00940008017192a21d443887690ed601241a28cb700fa451c01e803b00aa001c604806b00fe2a2c5248acd177e2e3c58b8b4d23ca2ccc2ad82c711860ee45ee8067010e428c2ec84ef0102267441b86c90d96309c04180850ce606742dc829925650216000801b196e00cc02a80931151020e2a287d7090213a433a852a81030ee44a4895502460bf41168e5b085501fe6048733113e1f4c361807f00ce230c91a407fa28e021c4bb877080d70154003803b007a00cc125801b003e00940008017192a21c43b587690dc601f473f8b2702261b0c043884d246a019e50f88932199015601d803d0036007c0128c95000221c43b587690dc601f44f580551cfe2dc45bb8b0b17062d04593884d05a20b2a02ac01b13d6000400f8017196e171400d89eb003e005c64a805511862cea02ac01b13d600ec01e801f004a000465b91470066092c00b88710ed61da4399807d00aa2c345898b1f160e12142ad884d2405015601d86c30002006c65b80331a3e4ab43e889eb007a007c0129147002e21c43b4876b009221d41a2873300fa0b1c4618b9714f22d545e38485138e272449782d1040a0b2c633855b1b42245c119895513b2021c0e683e906620c9445680d7033a1a446498c1f056a128c25788190f32015433186a509be13fc0948fcf1cba02fa02ac48904ba0ed40088099014e168a01dc03d0036007c0128001196e00cc00b8c9510e21dac3b4873300fa2f0458c8bd716fa2cd402a89eb007501565a7820505a22e442428b7d149a2b44547824b000e44cc1dc8dcd242625344a8881f0d8a1b1c68b895918aa3c8c71c839123e613e415081391da500f6019803d176500ce00d801f004a00044388769196e079c13080550da2203c8b98032807b006c00f8025168e0004438876b162232dc5d8887516ea005c1a288c317fe2ee44e489eb12aa4722016c68d0b9a0af4842401f803600044388769196e007c0f382610b1e015436884f522e60674891401f803600044388769196e007c346802d007a040c9569142807b1a3400d800110e21da443a83730b92193482191090a5e4c42016c001014240aa00fc001003621c43b58769196e01f400f8bb1177e2f645bd855b005a3f240b2827a805b006c00088710ed632dc58b8b7b17b22be43b48b8f00fa2efc43a834506e602845998007005a24ac03581d5039e00f429885c4807b0ee416985e1007e156c5668a491516021c5d080ad25ae1494885402d8142001c000801b196e21d41b98b3307720b4c438876b162e2be45ec8d1711863bdc5ee85311741007e00f801b000221c43b587690e6632dc03e802d16fe2dc45bb8b7523662df45768b0b0fa612142ad8863138e00fc2f089bf122e3e243398dd70a862d049888075255a1044318402d803e092c00d800110e21dac3b4887500fa00f458d8b11161a2c4c58c8ae51ffa12142ad89c7122e375c5838373014236cc461802d163d00f601e8bb511862bcc00d800110e21da45c48181177227ac0b28531000e0214596808717360ee477b80b90bce251c6698d0f0b1234ec32181991f4a101201ec01f0496006c00088710ed21ccc65b807d10c600f40338b8b15de2e4c2ad87d311862e5c4f581650a62001c594808701020b4c1dc883712923bda033c01f00360004438876b0ed21ccc65b807d00ce001c0508d1f13d62afc3e882ef121e230c4e3891705d1019e242801f007a092c00d800110e21dac3b48733196e01f41c6921300ce060403f8083012e33bc0b282ee812f000400d8cb71f922b9c7ee81570ce6024e0ad88ac810700f41258485242601f4000801b196e21c439987690ed6019c03f8ffd139208cc4e38d0f0fa6218c17a82d30a36408404085311602108c7ee803f0bc20bdc3398f891e4e34ea03fc01b00fa2f0c5f58b5102ca00b41698b3680cf121403388c3166e33bc5a8406785a621340b588630ab6408c53a8ad501b100f6125801b000221c43b4887500fa2f045f08b9115f630b45a7837301422cd400382d3005a00ee4618be4805b000443887330a62055c04387d11a09007e00d800110e21dac3b48875196e20cc00f803b0d8600b45c88b1917662df457d8be506e602842988b35000e456c1dc8e368077007c4198831103e000400d8875068a21c43b58769196e01f45d88a8b14922b345df8b8f17ae2f7457c8b7b162e00fc2f086c913d60594298800716662e841dc8ef725ae149438b401f8002006c65b801e805b1b0c5a78b9116322ecc5be8c2d15f5007e76286c30125006e000801f003600b464a803b0ffa1fec0ce9123115900ee016800110ea0df4438801b0ee900b600d801f000200b43fe87fb0aea00ce0ce802b005f01dc75f402d805a22b4000801b003e35e489180771c0100b6000887510e2006c017801f0ce61a4c0ce88a70ff20ae415a8d790eea0ddc0808033007a00b45948b33165a2b9c2f0852c805b000443a887100361dd41bb8d791b62))))) (q (q (q (ReplayFast.packedGroup 6 0x1b42c4858b022a073c0ea8645089e109c89040598af2264c5e48fc3198202844f580070af23f0c66091bf17762e645c2808717ce2fb412588730c160d1458180a701622d5c7578de51eee037c08589530d721b0c48b8bdf0b7611ec394864f0e0614cc02c8b3c81632c0c2bc808715c2297454f897d25fa2cf459083b901d602b496b82c70eb23bec3248645089e25147679282814f001c16c829d141d02865dd8be717aa1af45f6857913262f24043807f04962e641cf85b71e0246fc57189b3137631cc6568cd31fea449c305861716064a1405c897d167901fe03f888f012d01fe08280a10002029c03f87d1024a3dac3058ca90052010c0588b5712fa048c32b86cf1cbe387408c821d087226c2058c31f000202845f980a700522e6403f887310e2175c3058b03195204145dd80d904962e1409781bd06fa001c0588b211eee06144a8412f814200045c28105177601fc0538bf30c162c0c06f886710e60d140148b9919522eac0928f6b17ce092c76082d1095a01c41dc89eb000d049603e805717e5048e527865d042e0ddc6a8883b06760a2c49341198e1606ec738411390761b6c36c806f2419040e05c9312814f028406c8001014d0366050800117d902d64328682814301fc0508ca90c5d028608180d9020a2ed481e8beb00ae02d433b889f019a156c20380a116a2037c2dc899d12aa08fc03f80291a0221cc08983451636398c01f8b691e7606f405c8ec08227338c279410580fe3302081c07f1a61028606c903d17d6101c00b823f113e01fc3e8897d10e63b0474c834506ee00a46548cc1206a18bc5da89eb0d9e25ec003821d07720b4c738844d1ef5024e36c86db00dd01fe0508e99020601fc00d80a1020a1f540494105814222f45f040958c0621d4332862b219a025429841038036015c05080b5047e1d743b185570ab618bc081801f1765040e050801b00ae02d42ab862f0ab608fc3b1875d0faa007c5da40b597861f545e0407f820a0284317810300fe006c44f80b51d8206f400382dd05b220cc11f875d0d5e1d8c680845b010e1d9438880570e66092c3ea87ed14a22b542038bc316362d442f3803f06e62a946ea85011d320d9c2928107125625e42918981130a0144492820b1f1d041e6898cc70b3a1bc2082c0a101b22f82081c8a1014101fe050862f010e227c11f875d0d5e1d8c3b2801b00ae092c081810517c22a3c5268ad117822c645c88afb08b6179c03f8d13198e25fc0eb858b0d7e1b0405788cf0b0a02dc32288d480ff028411f876516321d8c5c8810315f600fc2f3889f0eba1abc22d801b00ae2f045f08733049624ac4bc84b70966202c23d8f5f0d7201fc1b38e98820b02843178087113e08fc3ae86af0ec61d9400d80570e66092c3ea86bd14a22b542038bc316362e4c4bf8f5f0bce00fc22d89790f4e1e943e785230c923c52081c0a101b2005a05ac0a1047e1d943ae87630c5e02d406cc8bd1d3102d600b8e9a8143000400d80570e662fb45f380a70eca1d743b186af17321e6c35e80b5004a2c0c0678bab13260e7c32b85e706e60b846778d690bee0282067c0250a6102d65f6880d014e1d8c5cc875d0d5e1d945908be700361ccc0678bab073e02d4571801313762c0c65985e71d0902d602b899316ae2f9c35e8bed0f36092c0588de5037a02d2067c01b16ae2f9c5f680a70eba1abc35e879b0ec61d9459080570e66092c00f8f6b1bca0aac760812f0a6102d61558b3c814f11245ef40a18a8e492204dc8830faa3fd2007c8550e8a07240074097810a201a049c0170a6102464208843108e2e0c5bc8055164d0216447801a810719d433c88f880ff1f444088e4b0e61019e36989e080ab015401ecc1507b600f202ac5cb00aa33cc06583dd0b4e1c1423385f080ab019c02a806b80d61c34189889c80d71b5415b40678b96169c02ac46f249900f63378c1519e607c401e831b10762984233870c807b30540f8866f19e6167c3869181056d00ee3469054805b315c137401f8aca007c821868f000200b400985f71f9a3c7c82986b7225a15c200fc5f71cfa159400980010076007c3269053005a23647e6403b8aca17dc6dd401f8bee39f4009801f1e1214a4798401f8bee21d473e801f002634344f8401f8aca004c2fb8e7d10ea1454677837d0cc61dd400f80338e3a1264101401f8aca17dc82185d10d1e056496684730b49004e2fb8a2d002e17dc1e4801319821ccc00d802510ea35e47dc834503f2007c019803b18121084003888700023abc0438733117a2de45b88a3114ee2c2c5a08b7310c200f41db899b02f22df41fd8ec8807b116c0ec8887157624446d38f830f5e1e6c40a86c10d7e251449f895b19f6306c1c98391046213dc048829e807717dc93583b12516098c71684990b9a392401d40338bee21d41a28fb9004a0f240008b8517aa2e6459e8b2103b22eac2f2895b00663a844de8949204a298c1db8b6f133605e4935928b1c5a226424c851f0b9a00ee225868b09fd00ce0008b5705a22b8452e8a9f170a1e643d787ad24d6001c75783b9112a244432a882d0d821afc8908bc8803f17dc7908665023e1adc20f8fcc8037000483d40138bee21c43ae85f723f601241e480010036173c2e884450d1624cc24f8015003e004c0d386a500661c34525829122f500ce679907a8027) (q (ReplayFast.packedGroup 6 0x37742fc85191f1a1aca0c0c60f09b9058e0c6844680b7016c05381c105ca485c03e8d93107d016e05381c103ca06ec0f481e105ca41fc0b192870752485c8668a1f07aa37541ee830d08f2146428e85a90c021de418386050bae20fc2a98f8d03021acc10a90ed0ce6464474b90af1086016c0d14181867e060419d4197867e14d419d4163900e029e0f281e903c200040cb907b05ea000405381bd006e001c0b192a503361dd498f8a1512fa2afc7109333045222f40cc419b8c1a297c8348c9510ea0c340cd416394be41a460e81630bee33041868775033722746ee932b0f91065e17a8001014e07940f481e10052325483d931f037a41a452f800700ae065c2fb8875061a22746ee8f650f91065e95285472666066445e8b771616065c5764199880e2c6c5e181978bc2156c0c2c6770b05060620880fc82d746c45b5416390e621d42fd8774826b1d9c36b81348017298441e80c90015057e1ea90cc82bb18144f18665219a13842d08d711bb20f7a038c071152600040af8a9e8047179c05c802280e3057454b4037806e180c038415f917a29da0aeca93118a29da0adc2e1042e43c41b790db083a15cc18b41558ff64462075c6db01d5052641c8442828700f42d3846f08ce37542f841238abe457a082d0a72199040e56781e101a502c622f85a080932b5455a88c5117a048c56c400d800222f4004400b88be1692004c04904ca00340248def001a012497e8b570ed63f64581800b10e217dc5dd80df1bca00245f98bab17320d141be8b3d170a0b441e584ac801301243b589e7001100360058bab00920e7c006876501620d141be838110e20ddc59e8b030bee2e145ab82d117763dec1e583b917e604145b740b180920e74006cbd500162e645ef80370e721aec4c9800d177617dc5f6800910ea002c5d58b9900920df41c08377167a2c0c06c87db0f562fca006cbdf10c62e640058bab0bb200dc4c98bc917aa021c5f68009001a2fcc13190691af22dbc59e8b031c9a02e40a0400d8c8e1eac81d400b8016002408186031732012443a887106fa1dac3b28b3d17aa007c5ef8de110a21aec5dd8f6b090a0032046c6651f150036024838106ee2c0c46f8b568017002c5ea808d001a0022046c0490ca202340a18008811b078c0f684fc801725b42b386510c061b8c0468f05227e1984772911f0762002c5dd84bf01621e647f7850482871b447ba413d8d762eba099c0c10b4d04be13584ec824b2e946b0840682470004570411b8dae0bb208cc07d094103ee6838cb9032603ea08ac707261e1f2a07fc6c105ba2402075c0bf0b490356148816d00c9030e061883e814303fc060912b0449021657e8b7f16a23ddc5da406d8a9e11ac271404997da00240248bd520ba41ea024c0090ef602845cc8b210eb2012452e8a9f010a2fcc131899b20d2001c5c283b7167a0b1c0ec885106b6298c4a2893f1a2e311c67d8c1b12ae25a462c806d04622c0c012861100262d5c7578de5177631d40fe82010856035c072819902523084469816d123224ec1ef817704ea055412b838e816311343718b9904d245643e887f5234a2f7a050c0a1014f2cf4004906920f502860048fc50052183459082f5170a0d6c7bc807104c6001c05380eb0141029e0148bdf1f8a3de40048bd516422e1413180071e9e1e6444a866b0c1a01c417a80250a6221d40588de1014e20e441d86df0dba035432680f7029e02a2082c263001103ae0008009167a040c075876908da050c6a141038002393483a82c301a103ae0008bd517be2c845c280091ef2199416185fd000e37847b590bc814f029c50f801a814f000483d80871f860d143b187690e661834000926b000e393405088c71a4603ac0678a9f15c200245c28b2117be2cf45e480a717aa264c5d580b11606266c1638d57077249ec50081d9112a25144d187ad0f5e190c52f8c4719f60a1c76d82310f2a11540ff84e51d29033e7e187690ec6001c0008e4d01d60d1405088c7019e459a075cbc3179e2cdc117811a819f217445e83fb010e2de45858b270d760764169898e81433934043917119ca02c44b380a1076e0ee4999899b16f60fec26a40b193263cd2050c967117a4ccc5bc8b0b16f61aec31d40719ea600da02cc07900ea1a7a004cf7917ce2fb402c8bd500122eac3018071167a025429880071f6e2e140df8b2080e300245d58603145a00242988baa80b300245d58f79019e00245d586031ef221c43b589eb196e1a5a004c57917da01fc042812517e62f244c9805901421ccc2bc8be717da01fc1258bd50f361af40588b3d00122e6406c8b03004a004c5ab8de505a201c206cc5e70205002603f8bed01622cf45f3879b170a15e40438ae114ba2a7c12587630ede2f7c5909205187e0d6c0ec8025136626f45818c73129202e47fa82ff09d6139c00440b18e662f9c12581bd01622e643b1876f25d6472a058c1bd000e1af43cd8579010e2b8452e8a9f094e2b8c22d8a8d136626ec6b48c7319a631e47fa8585049e094c28184eb0c9235dc61080af192a2c0a050c733170a15e45f3824b13d61d743b58769000e2f7c59091cb17320b1c0128b0301420dcc6778ad70bee07345dd8c4918ca357a050cb21160600fc1b385e70af2021c5708a5d153e2cf450783b901723bec4a2893f128e33ec4ab8cd31a1e) (ReplayFast.packedGroup 6 0x72c18681e5182a2262054c087107e1b6c36c806f015101860c68163029e05440308144814b00f40478b8101420acc00c84090fd22fc200cc06b050a0b8404380a50636032c00c806505120e6461d883f0db609ca00cc08700c619b400c8270814b0ea486140a1900e023e43a837f003614c4043405f966e21445e74039810e32a401e81012066463436780390e0e021c9878c150f821c2c02f80d30ad215940dd8e61011e18042d4408f810e305406a889880bf021c080918d007a40cc3678039261e305420d85a6807300f408090330d9e4634043846d08de119c02f80390b3e28cc4d4405f84d23d1201cc03d020240cc043846f0d9e463408689a908da2e0401c80d30aca16440a4821b17d222f45f88105101e06744224039807a04340809033010e119c23786cf107e168c01c81c507ce12ec3964039807a2d4c5c081012066021c01c8b6b07d62ce41dc86cf107e2fdc237918d1352017c2338a5509ca208c40f881b103a029431f8bc502563adc3848be301421e64273808f0722256c4ae894f13a2372c5618786825700f40809033231a1c1444a410d807a0404819808708de1b3c095918c8203058408686db010e1b64037883b026601ac080813f02620516043806f1baa0c6c84881f4826304c4043413f810e04cc08686db0db201bc09f815a8203021c41c84e1020104fe6ea8131a116431a080c03d16a62e045db86d717c61b6c04386d900de20ec41c8a5509ca208c4108aff026202a40808e27032219040a28bc516d60fac7bb823d129e187c30d81c303a904c601e8b810db6021c36c806f026208f45b583d5027e344424e838903d63054032908b113508f601e8aff16a62edc411881d07d63ddc4a689590726070e1db814282c3043436d80870db201bc41c813302c2169c2d185ef0742431a0b0c0870db61b64037883b21223052086c133021a0584530883d010e19b423185a7061643320b0c133010e3754866410d8266021c41f80d304ba04346ea831b21520e6403282890396084410e8384821b097411e803d010e20fc2b28bb70ace2f140698133012e208c410881b103a19b413081fb0422070c10e8b1d02c22d4c5b5826b0b52032457f80df06aa0c944a6895112a6253c4ac8cfb122e25ac5f48b81070a0b1c19883eb076e10ac08683930c3e0db2135c0870b260c64302838884c3021c41f80d304ba3e4409981cb218e021c03187bd02be09c212ec83f010e034c2b2805a847b021c41f85650ad2034c0998595047a06ec730824388d2499211ec0870b3200f42b38bc501a606ac2b284e5026601ac5e88a551046206c40e831b1a220c645c083b71baa2dac1a285010a3a11a413490ed04c22d4c0fd81c3163a0fac6e5823d129a25445f18959050613ac0ff8392826700f429b412b8cde0882087c25303fd02865f1866f085a13ac0508bc4812f04ac14b809719e6021c3378133007a09ac5f487b717c61f0c3cc828b167229543999129214a2f145b584eb09ce0a7423684670e0a2e5439f875917b62c7414f824301a6023c8528b6b010e208c40f881b103a22647a283b716a62fdc5c083eb0722256c4ae894f13a2372c08787868487021c1088899242e097470685650ffa168c7a2828d0be6090a14fc0870cde28ca14ec12b012e021c14b8cf30cde28cc0958297012e33cc043866f02661ccc385803d04d62fa42d485a701a6078c58e87590c022e52099c08710721b4c36a86fd02650a5e135812b012e00f43998be913ca1ccc04386cf112a225c5ed8c150e7e0a4476a8b94811f093c129808e851704ac035809684cb0994585412b807a04ac819826b810e1ccc654412b812e00f4043826b17d20c1c1f0827b02564334300827d9baa0f74995412b81920dec304804524f24254095427b8cca021a13ac601265509be41e810284d71ccc0438c330c0e338c617426981a6159410e814884c309740694097812e0982132cb710eb22dfa130c733007a2fbc438803d17de09845ee80870c0e2e5c39f8bea84c300f45f7808704c22f4c1328607172e1d2c91542659f763314768922a84c300f45f78cb70c06021a12ec21121d9096e20789a684b317b466f42578de63b9a12ac137045d09163868eff0e1d023e237846700ca023c0a98082807b05f41228087007a211c8264143a19a021a035c087007b01ac043803d02862272035cdd508de1f04035414399e6021c2e580cb02850916421824196f223145e740e381c6073a11fc6090b5108f636f879480d7021c2e5803d00d6169a0a1c1430e0a169a0a1d0a90196050a11ccfbf1af908de0b5923d120108d676f8bb0827b04f45d8423396ee22f45e14083839e06ca038c1bf036501260388049010508c6038804907f108be0248071208d08a6024878a844f01c40248f9e844b01c402482a48447012489c421980e2232a105c04900e24a22101c04900e248da0ffc071009221620fcc0710092394203dc071009201ea0f9c04900e23da20f8c07100923b2a0f6c0711d71079e038804907fd000e038800283af01c461341d5809201c473441d180e2233a0e7c071184107060388049181506fe024807111e901460248050836f012446a41b5809230920d9c0491aed068e03880491ab5067e1498fe883371d1c48740a7814e201c02d80a703ca07a452f9063242e1a3444a8fa30f92))) (q (ReplayFast.packedGroup 6 0x49ac04a8799174a30fc2ab80b9136626f46458c731202252405e8f070f0a1e1c16b8fd51ee213ac0e88938826304cc0958001001204c496c41338c1a04ac97588710ede21d40148037000200241318531019d04c63068875068a348c97588710ed21ccc0008029006e028404984a70012259c09882d505ae0b4c003926b0f320cb43ea8f2d1366344c63989d7013631e427484eb09ce075c0e889831272152413b8818826300040048029227a000400487d50c1a21d41a28d2310e21da43998029006e028404984a710ba0cb4081c79b1e5a3b244d9855b0ac2158c6458c731a5e3c1c25a810282570004014860d10ea0d14438876f0e6600241c181bd20d2001c757802d25523abc0169171117a131a016cb7d16fe2d045bd8b0b05b200b208cc45d0c8a23aa089d1b905d607da086c1ed038104162ab8f3881970864065410383ae122a080c07d0dae1fc439587290926123c75182b1246503ee23d8d2e81db02cc05d808281d727bc4f68e751836088a06acb7f06a62d42065c459036502fe6dc9032815319940b6829500ca3e9428c86ad031214742d0856921de1ab40c4816d00ca032408e83df13b6347c0d08e24814b20e42d140a18012092c83a82631c81025e000809384660022047c0790ffa427203ac81b103a0ff44e184b880c31214288403d84a2093c117403585d6065a005c0350036002a01ac00b006a00f400b806100020024035c96710a20cb2030c0ed010d016e0498b78807b021c298800a805b00b45ff4039810e19943018095219a225429882951bba28b41ef40358016021c019c6650c0632a428788931129002e0438035231a287c01e8087006a40cc8c68c3117c61bbc5b58033178a002c5ed8a55103a1e6467987c302a619bc5f488990fa60edc0b4816d17023c7c5db8039163a08e45ca8ffd1382273402d8253053500e601e80871e3e2edc5c083b718622f8c3e98a55012e207c163803901a606ac02d89c113ae066c40c8b950a860c0a02dc7d309ce13ac411881d12b2273451c829b03fe09441c983ef045d00e601e80871e3e2edc04b8e830b4e340c0ae8b95089a175c57f848504ae3ff201ac03d17d2485c01e808700720f8c1d48be30476431c01a800b17b6208433292650a3a146402d84e10b422bfc30085ed172a2edc7c68d751fb9016e043883d01a615940818f630b2618047c680751aea464201ac03907c600f40058bdb010e2c7401a8839107a034c2b2806b1702485c5f4805b0752431c44c926517c614643e9806102ae0cd49568e3121de0674359406b8d4e034a01ad21700d600e41f1803d00162f6c04b808717d213848668a1f1baa0f741d4851d0a322f8c2d087d30bae18042f68f8d172a2edc3598673006901ae01c827b07c5018601e8b5300720f8c0058bdb012e207c4fb89c912aa4a7c1568b6a807301ac40340338066046201ac821103e3992019c03d010e00cc9439032806744a4043400b807a00cc01c800b20664634043808f006a034c0304035807a002c0199033231a00d4047803900c3021c44a841b0dfe169a01ac08f00c200e401e800b006640cc3af918d010e208441e8565176e02843778895113233cc3e0889302d2175c90b860515fe02942b58034814b2e045b58b53101e083496940358d9e021c8fa8a1f0dde09c401a40a18f862252047c0330016021c332918c80c300f4019800b2066463461880868067021c3018875001600e43ae8fbb0eca13940438033107620f40308383011e199404a863881272144593408f810e03e41618d71148e48c41ef4061810e01847dd403380721d7400580871f7600cc030c3790a6100ce01c875d0016021c7dd87650ec60e0c019856900c2225444c8a27052a16a40b6809507bd018604386651f7500ce043883f229e1b6407580bf15b619b42d1400b810e00cc301800a8067021c01985ed001500ce0058039010e04cc035806101a6164c01980750c021de203ac1e11b8500ce005808700c2164c069883d107204cc035803d176e00cc57f8039104620745a986010ef22e040f082111a220c6c0e58b6b076e09347bb83eb1edd0186099808700c2024c41f830b0285018609980870cca050c2d38dd50a3a287a019c00b0c0a021a00cc2e10c79002e01c8087011e02840358019019200cc7fc866d182a3754030800b0ef20dec18e40618142021c00c80331ff230540649090806700e404780a100d6006404380c9107a034c08190b7182a16a412187788033023c01c803d010e00645db85650066174403082e1220220fa030c039011e00f400c8bb7010e159401980a100d63d6c04380a1007201ac047803d00322edc07d8d0719721d9c0c981590aa2458a00cc08f0142021c2d58019097a199413e81430141006605080870cca0284156803d011e2bfc050806b010e20845b5801916a62e04969867313c63e8a00cc0a10b56021c332801921e2436c0c880a880330284272806b01960b8401c80870ad601840528343067602a403a90e50032035441c80d303960c4418681e50b52226c0b990d881ab021c41f85730b4502a604380fd20b201be069806f0b45029605084e500d6032c1708039010e15ac03080a50666064408980fd0a9502961708039010e15ac050833f014a02a2030c2e1199e436c03083428197021c32d86608153021c054883901a6) (q (ReplayFast.packedGroup 6 0x1d7c36780751bb6061c0c8812f00fa011400d875f0d9e4984307806d025205bc110867080eb1d7c367812f115101663af86cf0fe204d47068729081a0844476401ba0c211b46e3801b0c0241fc2d4401b9f7e11b46e3875f1a7a01d41978d85082e20f43678f0b00b2006c06385e31b9e096c52c401b907a1d7c7df807500b201fc00d85310715006e00d838a80b3106c3af80751f7e1b3c78580930002290c02c83830242047c08b82e71b9d024e7df875f00ea164c2b2856901a6024c25040598b263efc2368dc70ebe34f403a832f1b0a105c2b2856701a61b3c78588052112045402c8c2b00da047447d40938ebe11b469e8dc7065e1b3c7858101011e422408a8c2b1a9e138c08e819d11f501fe3af86cf0c5a11b46e3875f1a7a085c10e832f01a632ba03ac46d01a607a469e406b81a616842d1846901820192030c88912fe0b7c02d405f81121f640e040579caa2d4a01fc6bd0bbd00e6001911116a500de444890303a900ce0438ba70aae0722018c20907e60c82014c6ab036d009627386450c41008e59a80b915f5007e015868b2621005e10f8030802742ec24d8d8905821752006c25b2119000e00b800d000600040048017006e001c1f888870052006c5288407019a2cdc5c9906900fe015c5f080930026021c5d285570bce007c66085f70e6621d4677834506fa2d4458d803f0a4a008c5e7875d17b21b0c341402385b2155c443845b0d7a281401290930f4e1e9433d8201036a01d200fc4070bce015c049855717c201fc066800907e2221c5da867725a622945a88a0906e625f43998a57179e116c35e8106802741a402b8b930026000400486650c06145443a8cef176a0df40cc8b50800700dc0038017003600a40008009003e1b8c23b8097001a03345c98033080e0d7452883b905a60fc44438087174a049401c85570172179c49f89471eae32f44ab8cd3235e0e442c58139027618640dc844f114a075c00182a30f0207043f786cc803f005c0008009117a005c01b800707720b4c17a800100120fc4443801b0052004c5e7840700be2e4c1ae801f0a622e94092845b0fb625147bd8c47176a008c2fb91991635007e00080cd179e002403f805717c2024c35e8039003e2ed42ad8677208100e65d281250aae33e201bc017003600a40098001001206f4131926b076227ac04a824b00721e64049803700c2218412382d1117a2f3c5f0840717262e9422d86bd0172179c08240378002006c0de80170052002498f806b006e259a035c001012a4a4400440378002006c01489eb006e005c0098009258a00041d880930aae0c7c935879904c627ac004932d0b1a036435e8db1163226bc1ce40378e6633646174017803600a40098001002e06f4131926b076227ac04a879901262dc45bf8aed164e2df45bc874b006e2dca030cb51169e2c8c5a58ae916862d143a580378d7a01aa00bc01b0052005a016c32312160442012c6e3110e3d7482083fd25f1005e003801316e22bb400b8477006e015c6c3817916f241945b983b7164e02e416987db0236446c585928d1986008a00bc01315da2dc400380010012024c00b906916fa00945bc84d100aa099458583fb16e6179c030821516823abc016875d198206145ba406180020024677897d0bee39fc0308b7480eb221c0f381c10cfa410202dcc7312021e143c382dd008713ac2738042804b41a45be807f0002024c0098aed14622dfc5b88009110e1b8c3a5879b0d7a00941fd8b7321ba179c98989b3015e02dc639809b18f213ac27382530087093c0414025a0d22df435e86e300fe004c5768b7100020024443801f0c062dd443a8cef0ab619dc2f08345168201d428b40178002024c0098aed16fe2dc40218b27002e01fc5be805b01421d2c3cd86bd00d60092050c50f16f1016e0098aed16e20edc02d8b79014200cc5b940a181422de40038b2705a628c40008009110e214c2ab85e7017a24fc65e8cad20ee1b0c36486cb16f639fc0848cc1068a2dd405686771fbe075c0f388a4817b275477b92fd16150286000800910ba403c73f8cc080b72c9c0098aed16fe2dc43a5879b0d7a016c035c55701b1016e00980258a622dca00bcb2715da00040048007110e266c6e88531010e11941fd8b7316f202e42f3858d0fb62c2c0898b7b10ba0502009c0010012184464a8013004a005c7db88751bca0d1405e806b0206024c05080cf1462016c5a08b0b164e2dd416881d90ab619dc7648b7d1336098c1db80071d5e369c49f8cbd1836240445284f70fc61f8407380e50219040e3088c950caa015c1d88179112a374452381a70d621adc34282cc819f003400b40bd8c2221d41a2802500023edc00b800913d632dc82e80071d5e22f4016406b8002005c196800880530004004801b094e00a430688710ed21dbc05e8c95004a005c1968001001200dc4b3806b019e45c443a834510e21ccc050809303b200345188b411d3a2dec10282d11b22040c4e08b7d1a2e23dc4cd40cf8002189400440bd8c1a21c43b78001001202f43128b1a817b183400d812b25d621c43b7876910ea00a401b8001001204c45e78bd916fe2cdc02f80bd000e033c7a78799143d02f609592eb02622cdc3068b7f00522f6400080cd080e04cc5f088710ed22f3c03f8db110ea0d146918733006e02840498009071a) (ReplayFast.packedGroup 6 0x22243bd8009022a1e14021878680271ce450240098f3206440848009143e040a004c799005206540c88109022204343d08013020a15540048033024a050c08880cd0d8615e40438115014249ac44a815700e6059412d88890226190c4018101115a0a641dc82d30ce6240c01b89a307de3cfc12a862080670024014814304b615d2004c0090066148400981050aaa15e40438111021a1e7c3d081950322042408a8799014249ac44a869100e6059445681231112044c321810107d2033409282d3077202d4361895b012a46bc1c8813704a20662019c013032a0644084810d0f3200cc0aa8142806704140838555019a0494242873f035a0444935807302ca146c08040138af206540c8810900521e6407b868b03724304009803300ee17540a1833719ed01de6c4801503c606ec38640338bea00ca009c02901ee01e403b80130a9a17d407480f3003d004e0098cf7001300240d0810c8027065407b868b005206e48608013002a362419b85d48027065407b868b0052064408481b9218215e43cc80cf002606f202cc579010e190c2198058837b49ac62840cf819e1c1c0ddcd4b112906e629e8157028506b600481a1917a044a07bc0290336050a019c76d034236242e880331bea03da0cdc25b19ed05362fa81068133053404c40f58d9203d2014c029032204244f5819481eb1b2c00e40b58aae156448186cb0efe1df40ff80f4805316b40dc81110f32044c0dd8159032a064408681090f421e7c0a1819b0dc6001c08083b9021e0fac0818087022a02842ab814f019a1b0c05a929d00ba424c49f80bb040e00a467e419b8256053e25581230d9e143c03182910336053c0d68470837706540c88165021106e63cc8191143e04220dbc6c3090a43ca0c9c013032506b621e8db483431b546e24199837e06620cdc6cf0ec24bca08dc6430b0900d60dd81e3023600d20ccc7a10f3e06ca028c05113a61ed20cbc2d1021d005e1ea8ff71a163b1c18b831b06de0a12009c25b0ff6005c0094195822204343cd80c68147430c0e54035806a028c19f4193802e3d5445890570e4e00aa0c8c1110f3a0432091c75f0d9e048a071c55b123e248c0df80490b7210bc071418f964e445c080406193de01844f6418d97f6043c1a7811680df04a4082810f000e05042ad909280bb0b4c7f54057964e0d94576815900ae050c02e869300de063c828418b8122368c939408185a2020205ac34f016902a60548a1e8313447412c40259112009200dc4090035004630a8010829b18540a641858c2a13ea02cc65500b102061a380808303222c118403d911200f2054c0a9219905f64298f5682f3214c19c417391160d5a0b7c35f0b8504663348fa480ff1d54086407d80fa01fa012c557004900c6432803081db213c08c401d803a03b20b5c18109b100be0ca802e80430084113408d86e20232000c0010ece24da0b3c8890969058e428849681ab03540864161874a044a0adc2f9022d027e0c390ee80bb015c86b8b7f0e7a2c9c1b28aed0122390c42a8159068a21ac0be88b90b1e01f402c911d02ae2df404f85ad00e601745ba87d10d860b4c81183cf20ee23f448a847b16e226cc62a8917008a183c61181fb02b6103c6e083410ce6035c722415b96fe00ac164854d0eda136c87b8b7880af05640ad88b902ae47d402b415b868a05647218b2706ca2bb410b9115117100ce36986d501ed000e001803282b3000c5fc40bf800602fa0a8c0030ead053e00182448293000c11b4145800605aa0a1c003242d05060018eea827f000c1834135800612f2023c003008d04ce00185ea8263000c746412b800648f2094c0032281049600191528243000c2a0411f800642c208ec00306c5046e001838a822f000c58e411580062952089c003170104460018be2821f000c5a9410d80062fa2084c00317dd041e0018b94820b000c5db410380062e9a080c0031671039e0018afe819f000c3bb40cd80062f6a063c00317a1031600187728183000c5fa40bd80060d645a99255170102c60018806815f17a42c28589016e089a048c0031702024404340ad85b23e0411640a180fa016201ec787007a1e1204dc24f021d025e8658586812b0b4c09c8903258d001e0038b6a801300245f8408389d6139c041406b982a01aa049c35f095102361708dd5018a284c18a407f85c60dc420480c51a4e062c19e407593da306c4f7884710aa0b441a6897f01ae235a037c167115901b650f90cd011a0f542d6406b81a602c4035405d8aa605746f6405996ee025c5e288c51785015e3fd802a8097468c02081bb006901060698cf500dd00b61fa81c0804706b416d83208037163c68f809f115a1ff40ce400180361d7c367807d025e016403a8ddb0322103403f8001180207bc7b681c708d61184530883f013a0c6c6ea829521120f92000c89f00361b3c3af812f00ea376c0c8807f12ee10340c382bb00b20fa41158711094e01b40008387005a008c0fd804b0592132426286b4805b2ed48568bb68047008c57e8b51166e2da495884751749008e1cb91410766302402b83270046254c48b85bb01be024a011c3970b5a021c193894d12a6345c4bf89171cd610d404980df00ba12344b9897511d201040168023143a2e9a011c0af00461b2c0eb409395fe2314576407f994a12546c485d480db)))) (q (q (ReplayFast.packedGroup 6 0xd6307814302ca41a411d8065006a15d2015c02b00fa018c042c5d70286002c67b911d033609b420881330a9a007a03ed06902ca018c01585d700d3050c6bd868d19ee3eb4136823b1f4601dc03282950526203c2098069202e03c4017406380560186005805782c2060c2ed90b8806b1d9c1bd8045025a4032015c1650055005e170814300160f54204807d002d00ae42a81430142002c0438d7b0f3241a411d80650b5a01cc218824100ae055c17080990fa24ab46d880c100c623145188b7d16f6004c5b8806110da0d1401a89c1184607ec870819d005615340358a5f0cd2067a035c6ad0d66183c7c640358aae21546898cc7139a25fc01a87850f0e0b7c16e81cd049e020c04791a280c328c42ab885513de27b40308d13198e25fc07f804d0c9200d416f80af0b12073493b8aec80c7050c834824100ae02640608db102ae4ab43e8800b086208ec03280730b5a35ec3cc88550142021c5bf8a5117c22f640098b9300d621b41b5836915fa056c3078045011a018c28c851d1f46138c26d869118e203ba035ca510aae21544f789ed00c2344c663897f01fe013432486ed05be02bc035858880af050c050800b20d210c42ab823b00ca01cc2d68d7b0f3221540438085118a1d245be8b410d7a0b640b9897f120228147ae8b0b138227bc4c38b71089a21b41a280bd0c1e0114052854f0f92499402b900a814b138c26d876708f6029a042c1430142002c83484310aae08ec03280730b5a35ec42a808716fe2f845a880d50192019c35e8173212625344f780ad163607ec43680d70e66030409f8575014a1f2414782931f5602143468c5a814b018c28c851d124e382412480848133055c2ba87fb04b5023e3248c4e80d702ac57e81cd099d019e5f08b510d7a4a6a032cd7b01420f54171889914be0a247528ff721561034008809880b71edc44a8cb102e21b443c8878f050e318c03240138aae1b0c39c801308b627ec37582df0c92016602d89b28043115401081d103fe19240248f3e80af02ac02c404b8aae192492740418f2a0614148843a807f07040df81b5045211746cd40398a12142c47540358d7a049a006c55708ba3c3a005c00b001a0b0c07c8dd10286028433289e307be05b40b480350c021ac403580a50d221a4c00a8267030a432c3cb4035801a03e4161800b0286278c1ef816d02a6199444a87990b1e30240ac92430082063c05083b7186202fc0258039006a044c0638007020a039c06683eb111a1aec06e4035826a04fc0948c0902b202fc0618c911a26345c4f6893105f6306c11a80851dc61aec4628d9b02c6074c5b88b5916ea032c0c5400d801a050c00586650c02010405485a908da18ac0a5400d801a1bbc0058143031e199486689e3008237441ef8169080a175c3028067006a04940ac8039007e16fc0478c90806b050c866800d0dde002c4f183df02d21994020841b112a055c01a8056811f27d44f68c55183646cc462808480cf1994020841b112a43342ba81550d9e0b343598693033a04bc68d870100ce023a006c143001a031c0838041020a02d406681250e7212140508041020a156c08888890cca002c05f818f021a18e4810801b032d030e4a689ef15321cdc11a400d8186050c86683b700821994005818f00aa02fc0608639001a006c3158135192227bc4fa89ed0072345c62a8cad05a20bf48d980ab118a169c2a982e88187050c05ac665001615d4325863880af1f0c60a80568147045400481110fa600f204dc88d0272494a048cb69176a2f645a880c9111a327c73a822280f32da46b78be080db124462b8030806b034c00a883d1072374420286050b2200d43858e31023e028a02bc5a708ce1bf4061405586be015a025c665112a181403c815c808315942f6868d00ed00fe08990cd076e199444a800b007e18140068cf30f8205a4202403f8142044444481050ab6063c1688107022a04d407380df007e42940398f7707d64b4c479894d12a619d44ac891707260e447a8813b04a6060201fc0df01420444444855b031e0b4405f8141036e042c06683e90ae9006644680d0801b0574069883d0c0a199444a89e30142002c3e486391bba146408c86ad034a1a440ce8011203631aa005c03f001600640a1800d219900fe33290cd24ca012c05a400b80aa19941d4804102860284866815f013635ec036926504760edc03987990a3214047b185ed00720b6401f81110282002a01fc2d9027e03a40488b7916ea2dc401f8b7c81d323141f580ce8137026c6bd400d85c2375433683dd1af6055c28e851903123d8c7c686b30d221a4c12d800d1f32299c82c80fd2342169a067c5ad179e2da45f08afd16a22ed442182d90d7a0372064d1bb16d102d66ea866d07ba09d2053cd6316f5026e064860509c201e603c85a8810b02145b4404b8192012a03cc43d144d002e08983eb111204540738f630bda180408281071eee03744a6800b061e25644e6878908fa026c1c940779c36173a025c469047d010603b8345219a375433680790032468c79080a70096034c300804080f343346ea866d07ba01dc17083450192050c50f81570a323d8c7c686b30d221a4c0ce8f9921c101066e985a68033199419a80190c0a029c0208dd480ef02f4021826f09c1010e0c68bfd022500b61f9802c80672bf46cb8afa8053) (q (ReplayFast.packedGroup 6 0x2840088111111205040048013031e043c16881590016040c2ab80c7022604540438015019a04ac0018901122a23f44a68987127e24f44e88031009600340b3801f036606d40f981bf005a05ec070817f0642189c1038082803f076c1e38cfc802b00440a08009002605640a180a10016040c2ab80c70226063c0438575028e203c1f48007077200543468fad04da022c2098c5b020e04fc01780d90bf2039a00ac007022222240a0810f05a2155c0638115020a04a403784ef12fe240447e809500ba25344ca8987127e274405d800d1b4e294c01481db0552022403840118286004c0c7800b00aa004404c80c1002a324400ec08500ad00560a18013031e00442c7801b00e60b4c04c8db10b5a2154050800b010e27bc4bf8557086100460a180a1001600842eb801100ae1a3467b8fad203a01dc04b8d89030e04644cd80150d62061452f80531e050046010801d0286004413f8061004100462eb81430142002c02b868d19ee3eb400f902b00ee406c6c485331c5649ac96a81a714be014c008825e804300740098143031e015442a80a1113e002c0438021018221b44f789f518aa098c6048019005633dc7d680970fa2009c4bf85530aae36dc5cf80fb1741009e12086bb004e2f62015c0c1010e21b44f78d13126227b46568c1b10aa25dc04889ed195a27bc42a897f027a009c5a58bcb0736327c07540278d7643aa010c01d0286009c67b8fad0042203c80b40218286009c67b83e91f5a1a3400e8db10026063c02a88550142002c043901b0182148429e886d13de27d44f68d13198e345c62a8c1b126200ac2ab804b004225fc4448b7d17c22d3c5e68bd702de0c8c248803f01ae036c2e985f915f500ae5d18b45111201d2013c01d0026050c0c780a1113e002c4bb8db100aa215404380c110da27bc4f68d13198e10c40258021120222245f088c516f9008606087ff05a20b5c97c8203169900760a18575028e13d400e85d70042008e3468fad04da022c2098c5b005d008600e80130286051c60480170bb602842ab92430b5a01cc0c7805510aa002c0438161176622fc1dc890100ba26cc2c08120803b050c92181470b5a01cc0098c090aea13d40c7805510aa02840058087002e155c00e868d1f5a09b4045841318b604fc017886d0bf227bc6898d1712fe38141dc8d8305fa2754620820b006500760a180172486051c03980130aea0fa400580a10aae063c02a8855010e00745be8b7916fe1af43a4818b24e900760c780550482063c0508557010e007446285ad10aa019c03c89ef127e32443738d82803b302446283b90aae16b442a808714a22f845a880cf00f22ed435e80271366261c49f84ef0dd2424c47e807f1636012c0768d830126294c00e860f0ece011403d8083085a10dc23d9010802f002c218401382ca00ac0638013004600d406686bb0286028400b8007111a002c0818557022604540438d7b20d2055c042810d01821e6408887d1020a049470b8107011a045c06282c700c6011c4ae89a500b223f401082df0099016635d8d9b12ca26cc2d781f880430b7416f888d08ba00841f68064809b1aec446804d00b2281a032c2df05ba11540e7845d111a00840d981ff04a20ef41ca4047988e252c62a8e151032358c2268543008d018e0098023006a050c0158085020a35ec3cc80c7019a002c08181570fa2385c083808d018a049406080870c8615f493289650a9e1474023c47b02d500d604c8142804741a40a180a1001600ac0818557004604ac0a081111112021c01a814511fa274448a893d019a000c4e081491366001c00480c70026175c08a8069021a030408287d31b363184021cc790afa16bc0d14035828608ec03240238056043c0898063000e0fac0a280130016011c0a180a1022222240a08009018e175c0818557022a021c034810502521764480891511fa25fc08389b3127a253401a8043022e0544037822d00460a0c7ae8c8f040201f2031c1470285004e0b28012803f4ab462540138056031c00981430142002c08185571af61a3467b8fad04da41a411d879900c60b840c9911d0336104406685330352007c35985f50c8627ec08340638056050c834823b00ca001c0a0811100263eb43e88d7b0f3204341368cf70d1a031c050800b0206155c08a880f082640bc034901702ea316c2fc8107027e039c5719313136602dc639803c8027018c1708143001635ec0b29069013208ec0098a5f00a60a4c848831506e249a47f886e1013a2aca009c14300c602640b2802b0016021c08a8103018e41a40888d7b0f320334092801b000e16b405081570fa2004c083808d018a03040a0823b020a155c932851d0a9e05ac035847b042502360a1816520d208ec04c81571af602346e088030a9a01ac52f8053239d0236348819d04b6407a031c02b020a04a4015810f0286028400581030aae044c08a80871af60594834823b0f32031c088814100ca2224003814507d625fc480891511fa25344c3893d01da018c021811702a238fc05681fd04020a0c7ae807d81ca0082031c02b0016040c0a19069022204340b280c70282021c05088890aae08ec0328145120226cc5718107021e044c003897f129a3ddc0738903139e27044ca8d7b0f32045417a822b006a03340608c9f041e1f4c6fc8d9b05361bb4071824f03b9) (ReplayFast.packedGroup 5 0x602007c11507d613bc002894d1fc226541688557001e24fc4ab929d07221b24365824f0449003e08a83eb09de00144a68fe11b9631d44ca896908ea0b442ab8cfd05fa294c00786c901ea0744162891d02ee10aa007c11511fa240c4e8895b00520e4402f8279036900161f582d10aae345c4ac89711cee18cc4bf8cfd0722074413c878304a201240f840018002004c0a1818f00aa215400180a10016021c0078b7316f62dfc2ab89eb0a1e1cf400c8b59076e21b416989ef12fe07246638d171d122df40e68004801f050c00780010026063c02a885500061b8c050800b010e223c4f5850f02ae163c00c83b70fa201cc16980170aae23145288bd917c21b0c94e88fd120601744c3893f13a2256c05d80b905f6026c57e803d223a0a045da803900a1003e00080130286063c02a80030142002c04389eb0a1e302400c83b71ba2005c4628b5116d203240078be100231edc368805b112a12ac3fb82870081003e5ec855710aa1b0c00781c9253a3ffc41b8179163627bc49f81fb15fa324417d87330b7e07347d5860f008a0afc04040058f6e28bc44a844d023500060a1857507d2000c4f580130a1e37441db8099101e028400c924300e63024367818f00aa227c0058087029e1f0c679805302d200ec4bb8431002227bc6488733025e1ac435980050982132c000872d065e1c2a008c855198e345c4ac897112fe327417d82fd07220e4c0d880b304f204e400f88c516822df40088b74803f02cc4b8895916a22f845da80119cee03d40c086750049000e0a18013031e02840058087002204540898103018e155c001801b02ae163c04c80070b5a043406087d1001204440a080cd05a6007c0828125026200348108f5d1346273c021401f8286163c004809902ae4ab4050800b0206155c009818f0d1a44740cd80e70a6603640a69310801b0b4c2ab8115024a04c4480895b139e261c04d804b0079000e0a180a1001600440818557018e044c08a8013031e021c087815905a2000c3bd924304c6043406080cd0256001c00c806d0d76240448183eb077226cc49f895b05fa369c1c88e8b016606bc10189350451000e0a18013031e004408782d102b2028400581030aae031c0898115010e00240888141111200342eb8021019a04ac001890111fa25344d9893f13a200c4745801f02ce008c3468cf71f5a01dc1f487d11b12362c3c281ab045e03840414023819a002c0818113022a004c0c78087020a3f8401f810c8043175c00981590016040c0898143031e02840438575028e203c1f48007004600561dc8889021e0b442ab8115020a04a4056805d0b6215fc01b400d8286))) (q (ReplayFast.packedGroup 4 0x94c128893f12b6273c04d81670146070474583c1124204740ef4007800a0004005801c800b000c00981430142143c0028dd10022005c0878113000a001c1f5800f019a050c005810300260564000818f0142021c08886c304fe005200bc0050006004c0a180a10a1e37440088005001e050c000800b04fe015a007c0130006050c2878dd10002175c00586cf0aea053c679805302d21ac4202875f025d00164f5800280030004002400da4be1e1a000c1430142002c00081030aae044c0018013031e021c4f5850f0132055c2c7800700320edc06687d10012044416986c3001a1a3467b911d0336039c04f853306ba02e4359864302f900160018013028602844f5850f1ba20044000810f0226050c00189eb000e0fac28783b701420064009818f05a20564086800b0206155c0438111000a033409586c311fa017404a89d10176028a002c001021e044c0a1800313d6001c1f5850f076e004c6e880a10032063c1688159021a002c0818557022a1b8c043814f101e33cc029815302d200ec082812909de00144a68fe1001e191400f893f1286255c94e81d50d921b2c00b401f809e0fac2778005129a3f846e58c7512d211d41688cfd14a6007c36481d1039e247448f817703be0b1c215401f8c8a155c3e78903006e114c4ad80178cea) (q (ReplayFast.packedGroup 1 0x28400580070206155c0868113000a000400186e30026063c04380990036055c2c78085003201cc06687d10012044409282d30d86003494e8131049e) (ReplayFast.packedGroup 0 0xb10286)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223214 : (runProg 6 (evenMask 217) (s2223214,get4 s2223214 0) p2223214).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  intro h64 h96 h112 h120 h122 h123 h125
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223214 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2854 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z903,Z3875,Z903,Z903⟩,Z1550,(R u112 Z2260 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u57 Z3112 57),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1076 6),Z3959,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1751,(R Z2406 u48 48)⟩,⟨⟨Z525,Z3408,Z525,Z525⟩,⟨Z1294,Z4030,Z1294,Z1294⟩,Z1905,Z2580⟩,⟨⟨Z709,Z3689,Z709,Z709⟩,⟨Z1421,(R Z4099 u96 96),Z1421,Z1421⟩,Z2132,Z2713⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z2917 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z945,Z3905,Z945,Z945⟩,(R u64 Z1591 64),Z2297⟩,⟨⟨(R u65 Z408 65),(R u64 Z3216 64),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1124 7),Z3978,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1796,(R u112 Z2462 112)⟩,⟨⟨Z567,Z3489,Z567,Z567⟩,⟨Z1344,Z4047,Z1344,Z1344⟩,Z1958,Z2626⟩,⟨⟨(R Z763 u48 48),Z3735,(R Z763 u48 48),(R Z763 u48 48)⟩,⟨Z1459,Z4117,Z1459,Z1459⟩,(R Z2164 u122 122),Z2757⟩⟩,⟨⟨⟨Z163,(R u57 Z2947 57),Z163,Z163⟩,⟨Z992,Z3921,Z992,Z992⟩,(R u65 Z1679 65),(R Z2328 u125 125)⟩,⟨⟨Z454,(R u64 Z3277 64),Z454,Z454⟩,⟨Z1168,Z3995,Z1168,Z1168⟩,Z1830,(R u57 Z2497 57)⟩,⟨⟨Z613,Z3564,Z613,Z613⟩,⟨(R Z1373 u123 123),(R Z4064 u96 96),(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2005,Z2654⟩,⟨⟨(R u65 Z828 65),Z3786,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1487,Z4135,Z1487,Z1487⟩,Z2197,Z2796⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z3012 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1037,Z3940,Z1037,Z1037⟩,Z1722,Z2365⟩,⟨⟨Z486,Z3339,Z486,Z486⟩,⟨(R u121 Z1246 121),Z4013,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1850,Z2537⟩,⟨⟨(R u70 Z664 70),Z3596,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1389,Z4081,Z1389,Z1389⟩,(R u57 Z2081 57),Z2677⟩,⟨⟨Z873,Z3835,Z873,Z873⟩,⟨(R Z1529 u96 96),(R Z4158 u120 120),(R Z1529 u96 96),(R Z1529 u96 96)⟩,Z2232,Z2814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z2861 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z916,Z3882,Z916,Z916⟩,Z1573,Z2264⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z3122 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1093 70),Z3966,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1763,(R u112 Z2412 112)⟩,⟨⟨Z532,Z3427,Z532,Z532⟩,⟨Z1298,Z4034,Z1298,Z1298⟩,(R u6 Z1924 6),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z721 71),Z3708,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1426 u96 96),Z4103,(R Z1426 u96 96),(R Z1426 u96 96)⟩,Z2140,Z2725⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z2921 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z950,Z3909,Z950,Z950⟩,(R u64 Z1603 64),Z2303⟩,⟨⟨Z417,(R (R (R Z3258 u123 123) u125 125) u128 128),Z417,Z417⟩,⟨(R u7 Z1130 7),Z3982,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1800,(R u112 Z2468 112)⟩,⟨⟨Z575,Z3508,Z575,Z575⟩,⟨Z1348,Z4051,Z1348,Z1348⟩,(R u7 Z1978 7),(R Z2641 u123 123)⟩,⟨⟨(R Z786 u96 96),Z3749,(R Z786 u96 96),(R Z786 u96 96)⟩,⟨Z1466,Z4121,Z1466,Z1466⟩,(R Z2169 u122 122),Z2762⟩⟩,⟨⟨⟨Z189,(R u57 Z2951 57),Z189,Z189⟩,⟨Z1002,Z3927,Z1002,Z1002⟩,(R u65 Z1685 65),Z2336⟩,⟨⟨Z463,Z3318,Z463,Z463⟩,⟨(R (R Z1213 u96 96) u120 120),Z4001,(R (R Z1213 u96 96) u120 120),(R (R Z1213 u96 96) u120 120)⟩,Z1834,(R u57 Z2505 57)⟩,⟨⟨Z625,Z3570,Z625,Z625⟩,⟨Z1377,Z4068,Z1377,Z1377⟩,(R Z2033 u48 48),Z2658⟩,⟨⟨(R u65 Z835 65),Z3792,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1493,Z4139,Z1493,Z1493⟩,Z2211,(R Z2802 u120 120)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3052,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1045,Z3945,Z1045,Z1045⟩,Z1730,(R u112 Z2369 112)⟩,⟨⟨Z496,Z3359,Z496,Z496⟩,⟨(R u121 Z1255 121),Z4017,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1866,Z2557⟩,⟨⟨(R u70 Z673 70),Z3615,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1393,(R Z4086 u120 120),Z1393,Z1393⟩,(R u121 Z2098 121),Z2687⟩,⟨⟨Z880,Z3841,Z880,Z880⟩,⟨Z1534,(R Z4162 u120 120),Z1534,Z1534⟩,Z2239,Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2869,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,Z3897,Z928,Z928⟩,Z1579,(R u112 Z2268 112)⟩,⟨⟨(R u1 Z379 1),Z3183,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z3970,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1777,(R u112 Z2416 112)⟩,⟨⟨Z551,Z3437,Z551,Z551⟩,⟨Z1309,Z4038,Z1309,Z1309⟩,(R u70 Z1940 70),Z2594⟩,⟨⟨(R u71 Z729 71),Z3715,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1450,Z4108,Z1450,Z1450⟩,Z2145,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2926 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,(R Z3913 u96 96),Z973,Z973⟩,(R u1 Z1647 1),Z2313⟩,⟨⟨Z428,(R (R Z3263 u123 123) u125 125),Z428,Z428⟩,⟨(R u71 Z1148 71),Z3986,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1820,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨Z580,Z3514,Z580,Z580⟩,⟨Z1353,Z4056,Z1353,Z1353⟩,(R u71 Z1993 71),(R Z2646 u123 123)⟩,⟨⟨(R u1 Z802 1),Z3774,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R Z1478 u125 125),Z4126,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2177,Z2768⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z2955 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1019,(R Z3931 u120 120),Z1019,Z1019⟩,Z1696,(R u112 Z2356 112)⟩,⟨⟨Z471,Z3323,Z471,Z471⟩,⟨(R u57 Z1220 57),Z4005,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1840,(R u121 Z2519 121)⟩,⟨⟨(R Z632 u69 69),Z3577,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1381,(R Z4073 u120 120),Z1381,Z1381⟩,(R Z2060 u120 120),Z2662⟩,⟨⟨Z849,Z3806,Z849,Z849⟩,⟨Z1512,Z4150,Z1512,Z1512⟩,(R Z2220 u123 123),Z2806⟩⟩,⟨⟨⟨(R u71 Z309 71),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1054 u69 69),Z3949,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1741,Z2380⟩,⟨⟨Z507,Z3378,Z507,Z507⟩,⟨(R u121 Z1261 121),Z4021,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1884,Z2565⟩,⟨⟨(R u70 Z679 70),Z3627,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1404,(R Z4090 u96 96),Z1404,Z1404⟩,(R u121 Z2106 121),(R Z2694 u120 120)⟩,⟨⟨Z889,Z3860,Z889,Z889⟩,⟨Z1538,Z4166,Z1538,Z1538⟩,Z2252,Z2843⟩⟩⟩,⟨⟨⟨⟨Z35,Z2882,Z35,Z35⟩,⟨Z935,Z3901,Z935,Z935⟩,(R Z1584 u96 96),Z2280⟩,⟨⟨(R u65 Z399 65),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1110,Z3974,Z1110,Z1110⟩,Z1786,Z2424⟩,⟨⟨Z559,Z3469,Z559,Z559⟩,⟨(R Z1319 u122 122),Z4043,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1947 70),Z2619⟩,⟨⟨Z739,Z3721,Z739,Z739⟩,⟨Z1454,Z4112,Z1454,Z1454⟩,Z2152,Z2753⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z2942 121),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z977,Z3917,Z977,Z977⟩,(R u65 Z1670 65),(R Z2323 u125 125)⟩,⟨⟨Z437,(R u64 Z3269 64),Z437,Z437⟩,⟨(R u71 Z1155 71),Z3991,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1826,Z2488⟩,⟨⟨Z596,Z3521,Z596,Z596⟩,⟨Z1365,Z4060,Z1365,Z1365⟩,(R u71 Z2000 71),Z2650⟩,⟨⟨(R u1 Z811 1),Z3780,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1482,Z4130,Z1482,Z1482⟩,Z2193,Z2785⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z3002 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1031,Z3935,Z1031,Z1031⟩,Z1705,Z2360⟩,⟨⟨Z478,Z3331,Z478,Z478⟩,⟨(R u57 Z1229 57),Z4009,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1846,(R u121 Z2528 121)⟩,⟨⟨(R u6 Z650 6),Z3591,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1385,(R Z4077 u96 96),Z1385,Z1385⟩,(R u57 Z2072 57),Z2666⟩,⟨⟨Z860,Z3828,Z860,Z860⟩,⟨Z1517,(R Z4154 u120 120),Z1517,Z1517⟩,Z2225,Z2810⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z3104 u122 122) u128 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1063 6),(R Z3954 u96 96),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1745,Z2395⟩,⟨⟨Z519,Z3385,Z519,Z519⟩,⟨Z1290,Z4026,Z1290,Z1290⟩,Z1895,Z2570⟩,⟨⟨(R u7 Z695 7),Z3653,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1411,(R Z4095 u96 96),Z1411,Z1411⟩,Z2117,(R Z2699 u120 120)⟩,⟨⟨Z897,Z3866,Z897,Z897⟩,Z1545,(R u112 Z2256 112),Z2847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2855 u120 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z905,Z3876,Z905,Z905⟩,Z1558,(R u112 Z2261 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z3116 57),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1079,Z3960,Z1079,Z1079⟩,Z1752,(R u112 Z2409 112)⟩,⟨⟨Z526,Z3410,Z526,Z526⟩,⟨Z1295,Z4031,Z1295,Z1295⟩,(R u6 Z1914 6),Z2583⟩,⟨⟨(R u71 Z714 71),Z3690,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1422 u96 96),(R Z4100 u96 96),(R Z1422 u96 96),(R Z1422 u96 96)⟩,Z2137,Z2719⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2918 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z947,Z3906,Z947,Z947⟩,Z1595,Z2299⟩,⟨⟨(R u65 Z409 65),(R u64 Z3220 64),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1126 7),Z3979,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1797,(R u112 Z2463 112)⟩,⟨⟨Z569,Z3491,Z569,Z569⟩,⟨Z1345,Z4048,Z1345,Z1345⟩,(R u7 Z1965 7),Z2627⟩,⟨⟨(R u112 Z769 112),Z3737,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1460,Z4118,Z1460,Z1460⟩,(R Z2166 u122 122),Z2758⟩⟩,⟨⟨⟨Z164,(R u57 Z2948 57),Z164,Z164⟩,⟨Z998,Z3922,Z998,Z998⟩,(R u65 Z1681 65),Z2329⟩,⟨⟨Z457,(R u64 Z3279 64),Z457,Z457⟩,⟨Z1174,Z3996,Z1174,Z1174⟩,Z1831,(R u57 Z2499 57)⟩,⟨⟨Z616,Z3566,Z616,Z616⟩,⟨(R Z1374 u123 123),Z4065,(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z2011,Z2655⟩,⟨⟨(R u65 Z830 65),Z3787,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1488,(R Z4136 u120 120),Z1488,Z1488⟩,Z2198,Z2797⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z3013 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1039,Z3941,Z1039,Z1039⟩,Z1724,(R u112 Z2366 112)⟩,⟨⟨Z487,Z3341,Z487,Z487⟩,⟨(R u121 Z1249 121),Z4014,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1851,Z2541⟩,⟨⟨(R u70 Z667 70),Z3598,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1390,Z4083,Z1390,Z1390⟩,(R u57 Z2083 57),Z2681⟩,⟨⟨Z875,Z3837,Z875,Z875⟩,⟨(R Z1530 u96 96),Z4159,(R Z1530 u96 96),(R Z1530 u96 96)⟩,Z2233,Z2815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2862,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,Z3883,Z924,Z924⟩,Z1575,Z2265⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z3123 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1095 70),Z3967,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1768,(R u112 Z2413 112)⟩,⟨⟨Z537,Z3432,Z537,Z537⟩,⟨Z1301,(R Z4035 u96 96),Z1301,Z1301⟩,(R u6 Z1925 6),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z723 71),Z3710,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1427 u96 96),Z4104,(R Z1427 u96 96),(R Z1427 u96 96)⟩,Z2141,Z2727⟩⟩,⟨⟨⟨Z88,(R u57 Z2922 57),Z88,Z88⟩,⟨Z951,Z3910,Z951,Z951⟩,Z1608,Z2304⟩,⟨⟨Z421,(R (R (R Z3259 u123 123) u125 125) u128 128),Z421,Z421⟩,⟨(R u71 Z1142 71),Z3983,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1802,(R u112 Z2470 112)⟩,⟨⟨Z577,Z3509,Z577,Z577⟩,⟨Z1349,Z4052,Z1349,Z1349⟩,Z1979,(R Z2642 u123 123)⟩,⟨⟨Z792,Z3756,Z792,Z792⟩,⟨Z1468,Z4122,Z1468,Z1468⟩,Z2170,Z2764⟩⟩,⟨⟨⟨Z190,(R u57 Z2952 57),Z190,Z190⟩,⟨Z1003,Z3928,Z1003,Z1003⟩,Z1687,Z2346⟩,⟨⟨Z466,Z3319,Z466,Z466⟩,⟨(R (R Z1214 u96 96) u120 120),Z4002,(R (R Z1214 u96 96) u120 120),(R (R Z1214 u96 96) u120 120)⟩,Z1836,(R u57 Z2506 57)⟩,⟨⟨(R Z627 u69 69),Z3572,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1378,Z4070,Z1378,Z1378⟩,(R Z2035 u48 48),Z2659⟩,⟨⟨Z840,Z3801,Z840,Z840⟩,⟨Z1494,Z4147,Z1494,Z1494⟩,Z2214,(R Z2803 u120 120)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u64 Z3071 64),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1048,Z3946,Z1048,Z1048⟩,Z1731,(R u112 Z2371 112)⟩,⟨⟨Z503,Z3372,Z503,Z503⟩,⟨(R u121 Z1257 121),Z4018,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1869,Z2562⟩,⟨⟨(R u70 Z674 70),Z3616,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1394,Z4087,Z1394,Z1394⟩,(R u121 Z2100 121),Z2688⟩,⟨⟨Z882,Z3854,Z882,Z882⟩,⟨Z1535,(R Z4163 u120 120),Z1535,Z1535⟩,Z2243,Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u64 Z2873 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z929,Z3898,Z929,Z929⟩,(R Z1581 u96 96),Z2269⟩,⟨⟨(R u1 Z382 1),Z3204,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1102 70),(R Z3971 u120 120),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1778,(R u112 Z2418 112)⟩,⟨⟨Z552,Z3439,Z552,Z552⟩,⟨Z1312,Z4039,Z1312,Z1312⟩,(R u70 Z1941 70),Z2615⟩,⟨⟨(R u71 Z730 71),Z3716,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1451,(R Z4109 u120 120),Z1451,Z1451⟩,Z2147,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2927 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z974,(R Z3914 u96 96),Z974,Z974⟩,(R u1 Z1649 1),Z2315⟩,⟨⟨Z431,(R u64 Z3265 64),Z431,Z431⟩,⟨(R u71 Z1150 71),Z3988,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1823,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z584,Z3515,Z584,Z584⟩,⟨Z1354,Z4057,Z1354,Z1354⟩,(R u71 Z1994 71),Z2647⟩,⟨⟨(R u1 Z804 1),Z3775,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1479 u125 125),Z4127,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2185,Z2777⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u57 Z2956 57),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1022,(R Z3932 u120 120),Z1022,Z1022⟩,Z1698,(R u112 Z2357 112)⟩,⟨⟨Z472,Z3325,Z472,Z472⟩,⟨(R u57 Z1223 57),Z4006,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1841,(R u121 Z2522 121)⟩,⟨⟨Z633,Z3578,Z633,Z633⟩,⟨Z1382,Z4074,Z1382,Z1382⟩,Z2064,Z2663⟩,⟨⟨Z854,Z3817,Z854,Z854⟩,⟨Z1513,Z4151,Z1513,Z1513⟩,(R Z2221 u123 123),Z2807⟩⟩,⟨⟨⟨(R u71 Z310 71),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1056 u69 69),Z3950,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1742,Z2382⟩,⟨⟨Z510,Z3380,Z510,Z510⟩,⟨Z1263,Z4022,Z1263,Z1263⟩,Z1886,Z2566⟩,⟨⟨Z682,Z3644,Z682,Z682⟩,⟨Z1405,(R Z4091 u96 96),Z1405,Z1405⟩,(R u121 Z2107 121),(R Z2695 u120 120)⟩,⟨⟨Z892,Z3861,Z892,Z892⟩,⟨Z1539,Z4167,Z1539,Z1539⟩,Z2253,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2914 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z937,Z3902,Z937,Z937⟩,(R Z1585 u96 96),Z2285⟩,⟨⟨(R u65 Z402 65),(R (R Z3209 u122 122) u125 125),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1113 7),Z3975,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1789,Z2425⟩,⟨⟨Z561,Z3470,Z561,Z561⟩,⟨(R Z1320 u122 122),(R Z4044 u120 120),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1949 70),Z2621⟩,⟨⟨Z745,Z3722,Z745,Z745⟩,⟨Z1455,Z4113,Z1455,Z1455⟩,Z2154,Z2754⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z2943 121),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z979,Z3918,Z979,Z979⟩,(R u65 Z1673 65),(R Z2325 u125 125)⟩,⟨⟨Z440,(R u64 Z3271 64),Z440,Z440⟩,⟨(R u71 Z1156 71),Z3992,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1827,(R u57 Z2490 57)⟩,⟨⟨Z599,Z3524,Z599,Z599⟩,⟨(R Z1370 u123 123),Z4061,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u71 Z2002 71),Z2651⟩,⟨⟨(R u65 Z821 65),Z3782,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1483,Z4131,Z1483,Z1483⟩,Z2194,Z2786⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u57 Z3003 57),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1032,Z3936,Z1032,Z1032⟩,Z1707,Z2361⟩,⟨⟨Z480,Z3333,Z480,Z480⟩,⟨(R u57 Z1231 57),Z4010,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1847,(R u121 Z2529 121)⟩,⟨⟨(R u6 Z651 6),Z3593,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1386,Z4078,Z1386,Z1386⟩,(R u57 Z2076 57),Z2667⟩,⟨⟨Z863,Z3829,Z863,Z863⟩,⟨Z1525,Z4155,Z1525,Z1525⟩,Z2226,Z2811⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z3106 57),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1065 6),Z3956,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1746,Z2396⟩,⟨⟨Z521,Z3386,Z521,Z521⟩,⟨Z1291,Z4027,Z1291,Z1291⟩,(R Z1900 u69 69),Z2571⟩,⟨⟨(R u7 Z697 7),Z3656,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1415,(R Z4096 u96 96),Z1415,Z1415⟩,Z2126,Z2700⟩,⟨⟨Z898,Z3868,Z898,Z898⟩,Z1546,Z2257,Z2849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z2856 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,Z3880,Z907,Z907⟩,Z1571,(R u112 Z2262 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u57 Z3117 57),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1089 70),Z3962,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1754,(R u112 Z2410 112)⟩,⟨⟨Z527,Z3412,Z527,Z527⟩,⟨Z1296,Z4032,Z1296,Z1296⟩,(R u6 Z1918 6),Z2586⟩,⟨⟨(R u71 Z717 71),Z3696,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1423 u96 96),(R Z4101 u96 96),(R Z1423 u96 96),(R Z1423 u96 96)⟩,Z2138,Z2721⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2919 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z948,Z3907,Z948,Z948⟩,(R u64 Z1596 64),Z2301⟩,⟨⟨(R u65 Z411 65),Z3237,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1127 7),Z3980,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1798,(R u112 Z2465 112)⟩,⟨⟨Z570,Z3498,Z570,Z570⟩,⟨Z1346,Z4049,Z1346,Z1346⟩,(R u7 Z1976 7),Z2630⟩,⟨⟨(R u112 Z772 112),Z3738,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1462,(R Z4119 u120 120),Z1462,Z1462⟩,(R Z2167 u122 122),Z2759⟩⟩,⟨⟨⟨Z187,(R u57 Z2949 57),Z187,Z187⟩,⟨Z1000,Z3925,Z1000,Z1000⟩,(R u65 Z1682 65),Z2334⟩,⟨⟨Z459,(R u64 Z3282 64),Z459,Z459⟩,⟨Z1178,Z3997,Z1178,Z1178⟩,Z1832,(R u57 Z2502 57)⟩,⟨⟨Z618,Z3568,Z618,Z618⟩,⟨Z1375,Z4066,Z1375,Z1375⟩,Z2017,Z2656⟩,⟨⟨(R u65 Z832 65),Z3789,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1490,Z4137,Z1490,Z1490⟩,Z2207,(R Z2800 u120 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z3014 57),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1041,Z3942,Z1041,Z1041⟩,Z1725,(R u112 Z2367 112)⟩,⟨⟨Z490,Z3352,Z490,Z490⟩,⟨(R u121 Z1251 121),Z4015,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1852,Z2553⟩,⟨⟨(R u70 Z668 70),Z3610,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1391,Z4084,Z1391,Z1391⟩,(R u121 Z2093 121),Z2682⟩,⟨⟨Z876,Z3839,Z876,Z876⟩,⟨(R Z1531 u96 96),Z4160,(R Z1531 u96 96),(R Z1531 u96 96)⟩,Z2237,Z2817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z2867 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z925,Z3895,Z925,Z925⟩,Z1576,(R u112 Z2266 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z3124 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1097 70),Z3968,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1769,(R u112 Z2414 112)⟩,⟨⟨Z545,Z3433,Z545,Z545⟩,⟨Z1306,Z4036,Z1306,Z1306⟩,(R u70 Z1935 70),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z726 71),Z3712,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1428,Z4106,Z1428,Z1428⟩,Z2142,Z2729⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z2923 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z954,Z3911,Z954,Z954⟩,Z1640,Z2307⟩,⟨⟨Z424,(R (R (R Z3260 u123 123) u125 125) u128 128),Z424,Z424⟩,⟨(R u71 Z1144 71),Z3984,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1803,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z578,Z3510,Z578,Z578⟩,⟨Z1350,Z4053,Z1350,Z1350⟩,(R u71 Z1988 71),(R Z2644 u123 123)⟩,⟨⟨(R u1 Z795 1),Z3757,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1476 u125 125),Z4123,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2174,Z2765⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z2953 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1004,Z3929,Z1004,Z1004⟩,Z1693,Z2348⟩,⟨⟨Z468,Z3320,Z468,Z468⟩,⟨(R (R Z1215 u96 96) u120 120),Z4003,(R (R Z1215 u96 96) u120 120),(R (R Z1215 u96 96) u120 120)⟩,Z1837,Z2511⟩,⟨⟨(R Z628 u69 69),Z3574,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1379,Z4071,Z1379,Z1379⟩,(R u112 Z2042 112),Z2660⟩,⟨⟨Z845,Z3803,Z845,Z845⟩,⟨Z1496,Z4148,Z1496,Z1496⟩,(R Z2217 u123 123),Z2804⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3076,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1051 u69 69),Z3947,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1733,Z2372⟩,⟨⟨Z504,Z3373,Z504,Z504⟩,⟨(R u121 Z1258 121),(R Z4019 u96 96),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1880,Z2563⟩,⟨⟨(R u70 Z676 70),Z3619,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1395,Z4088,Z1395,Z1395⟩,(R u121 Z2102 121),Z2689⟩,⟨⟨Z884,Z3858,Z884,Z884⟩,⟨Z1536,(R Z4164 u120 120),Z1536,Z1536⟩,(R u112 Z2250 112),Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u64 Z2874 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z931,Z3899,Z931,Z931⟩,(R Z1582 u96 96),Z2276⟩,⟨⟨Z391,(R (R (R Z3205 u122 122) u125 125) u128 128),Z391,Z391⟩,⟨(R u70 Z1103 70),(R Z3972 u120 120),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1780,Z2420⟩,⟨⟨Z553,Z3462,Z553,Z553⟩,⟨(R Z1317 u122 122),Z4041,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1944 70),Z2616⟩,⟨⟨(R u71 Z732 71),Z3718,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1452,Z4110,Z1452,Z1452⟩,Z2148,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z2928 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z975,Z3915,Z975,Z975⟩,(R u1 Z1656 1),Z2317⟩,⟨⟨Z433,(R u64 Z3266 64),Z433,Z433⟩,⟨(R u71 Z1152 71),(R Z3989 u96 96),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1824,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z586,Z3517,Z586,Z586⟩,⟨Z1356,Z4058,Z1356,Z1356⟩,(R u71 Z1997 71),Z2648⟩,⟨⟨(R u1 Z806 1),Z3776,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R Z1480 u125 125),(R Z4128 u120 120),(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2190,Z2779⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u57 Z3000 57),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1025 u5 5),Z3933,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1701,(R u112 Z2358 112)⟩,⟨⟨Z473,Z3327,Z473,Z473⟩,⟨(R u57 Z1225 57),(R Z4007 u120 120),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1842,(R u121 Z2523 121)⟩,⟨⟨(R u6 Z635 6),Z3579,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1383,Z4075,Z1383,Z1383⟩,(R u57 Z2067 57),Z2664⟩,⟨⟨Z856,Z3823,Z856,Z856⟩,⟨Z1514,Z4152,Z1514,Z1514⟩,(R Z2222 u123 123),Z2808⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1057,Z3952,Z1057,Z1057⟩,Z1743,Z2393⟩,⟨⟨Z512,Z3382,Z512,Z512⟩,⟨Z1269,Z4023,Z1269,Z1269⟩,Z1889,Z2567⟩,⟨⟨Z686,Z3651,Z686,Z686⟩,⟨Z1409,(R Z4092 u96 96),Z1409,Z1409⟩,(R u121 Z2109 121),(R Z2696 u120 120)⟩,⟨⟨Z894,Z3862,Z894,Z894⟩,Z1540,(R u112 Z2254 112),Z2845⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z2915 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z939,Z3903,Z939,Z939⟩,Z1589,Z2287⟩,⟨⟨(R u65 Z403 65),(R (R Z3210 u122 122) u128 128),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1120 7),Z3976,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1794,Z2427⟩,⟨⟨Z564,Z3471,Z564,Z564⟩,⟨(R Z1321 u122 122),Z4045,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1950 70),Z2623⟩,⟨⟨Z751,Z3724,Z751,Z751⟩,⟨Z1456,Z4114,Z1456,Z1456⟩,Z2158,Z2755⟩⟩,⟨⟨⟨Z141,(R u121 Z2944 121),Z141,Z141⟩,⟨Z981,Z3919,Z981,Z981⟩,(R u65 Z1675 65),(R Z2326 u125 125)⟩,⟨⟨Z446,(R u64 Z3273 64),Z446,Z446⟩,⟨Z1158,Z3993,Z1158,Z1158⟩,Z1828,(R u57 Z2493 57)⟩,⟨⟨Z610,Z3531,Z610,Z610⟩,⟨(R Z1371 u123 123),Z4062,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u71 Z2003 71),Z2652⟩,⟨⟨(R u65 Z824 65),Z3783,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1484,Z4133,Z1484,Z1484⟩,Z2195,Z2787⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u57 Z3010 57),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1034,Z3937,Z1034,Z1034⟩,Z1710,Z2362⟩,⟨⟨Z481,Z3335,Z481,Z481⟩,⟨(R u57 Z1234 57),Z4011,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1848,(R u121 Z2531 121)⟩,⟨⟨(R u6 Z653 6),Z3594,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1387,Z4079,Z1387,Z1387⟩,(R u57 Z2078 57),Z2675⟩,⟨⟨Z866,Z3830,Z866,Z866⟩,⟨Z1526,Z4156,Z1526,Z1526⟩,Z2227,Z2812⟩⟩,⟨⟨⟨Z315,(R u57 Z3110 57),Z315,Z315⟩,⟨(R u6 Z1069 6),Z3957,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1748,Z2398⟩,⟨⟨Z522,Z3388,Z522,Z522⟩,⟨Z1292,(R Z4028 u120 120),Z1292,Z1292⟩,(R Z1901 u69 69),Z2573⟩,⟨⟨(R u7 Z703 7),Z3658,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1416,(R Z4097 u96 96),Z1416,Z1416⟩,Z2128,Z2706⟩,⟨⟨Z900,Z3873,Z900,Z900⟩,Z1547,Z2258,Z2850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z2857 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z913,Z3881,Z913,Z913⟩,Z1572,Z2263⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z3118 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1091 70),Z3965,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1760,(R u112 Z2411 112)⟩,⟨⟨Z529,Z3425,Z529,Z529⟩,⟨Z1297,Z4033,Z1297,Z1297⟩,(R u6 Z1923 6),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z720 71),Z3707,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1424 u96 96),Z4102,(R Z1424 u96 96),(R Z1424 u96 96)⟩,Z2139,Z2722⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2920 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z949,Z3908,Z949,Z949⟩,(R u64 Z1597 64),Z2302⟩,⟨⟨(R u65 Z412 65),Z3257,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1129 7),Z3981,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1799,(R u112 Z2466 112)⟩,⟨⟨Z574,Z3501,Z574,Z574⟩,⟨Z1347,(R Z4050 u96 96),Z1347,Z1347⟩,(R u7 Z1977 7),Z2639⟩,⟨⟨(R u112 Z778 112),Z3739,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1465,Z4120,Z1465,Z1465⟩,(R Z2168 u122 122),Z2760⟩⟩,⟨⟨⟨Z188,(R u57 Z2950 57),Z188,Z188⟩,⟨Z1001,Z3926,Z1001,Z1001⟩,(R u65 Z1684 65),Z2335⟩,⟨⟨Z460,Z3317,Z460,Z460⟩,⟨Z1181,Z3998,Z1181,Z1181⟩,Z1833,(R u57 Z2503 57)⟩,⟨⟨Z622,Z3569,Z622,Z622⟩,⟨Z1376,Z4067,Z1376,Z1376⟩,Z2023,Z2657⟩,⟨⟨(R u65 Z834 65),Z3791,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1492,Z4138,Z1492,Z1492⟩,Z2209,(R Z2801 u120 120)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z3015 57),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1043,Z3944,Z1043,Z1043⟩,Z1727,(R u112 Z2368 112)⟩,⟨⟨Z493,Z3353,Z493,Z493⟩,⟨(R u121 Z1252 121),Z4016,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1860,Z2554⟩,⟨⟨(R u70 Z670 70),Z3613,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1392,Z4085,Z1392,Z1392⟩,(R u121 Z2096 121),Z2683⟩,⟨⟨Z878,Z3840,Z878,Z878⟩,⟨(R Z1533 u96 96),Z4161,(R Z1533 u96 96),(R Z1533 u96 96)⟩,Z2238,Z2818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z2868 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,Z3896,Z926,Z926⟩,Z1578,(R u112 Z2267 112)⟩,⟨⟨Z368,Z3158,Z368,Z368⟩,⟨(R u70 Z1099 70),Z3969,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1775,(R u112 Z2415 112)⟩,⟨⟨Z550,Z3436,Z550,Z550⟩,⟨Z1307,Z4037,Z1307,Z1307⟩,(R u70 Z1938 70),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z727 71),Z3713,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1449,Z4107,Z1449,Z1449⟩,Z2143,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2925 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z963,Z3912,Z963,Z963⟩,(R u1 Z1644 1),Z2309⟩,⟨⟨Z425,(R (R Z3262 u123 123) u128 128),Z425,Z425⟩,⟨(R u71 Z1146 71),Z3985,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1817,(R u112 Z2483 112)⟩,⟨⟨Z579,Z3512,Z579,Z579⟩,⟨Z1351,Z4054,Z1351,Z1351⟩,(R u71 Z1991 71),(R Z2645 u123 123)⟩,⟨⟨(R u1 Z798 1),Z3763,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1477 u125 125),Z4125,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2175,Z2766⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u57 Z2954 57),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1013,Z3930,Z1013,Z1013⟩,Z1695,(R Z2353 u48 48)⟩,⟨⟨Z469,Z3321,Z469,Z469⟩,⟨Z1216,Z4004,Z1216,Z1216⟩,Z1839,(R u121 Z2516 121)⟩,⟨⟨(R Z630 u69 69),Z3575,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1380,Z4072,Z1380,Z1380⟩,(R u112 Z2048 112),Z2661⟩,⟨⟨Z847,Z3805,Z847,Z847⟩,⟨Z1505,(R Z4149 u120 120),Z1505,Z1505⟩,(R Z2219 u123 123),(R Z2805 u120 120)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3098,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1053 u69 69),Z3948,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1736,Z2374⟩,⟨⟨Z506,Z3375,Z506,Z506⟩,⟨(R u121 Z1260 121),Z4020,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1883,Z2564⟩,⟨⟨(R u70 Z677 70),Z3620,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1403,Z4089,Z1403,Z1403⟩,(R u121 Z2104 121),Z2693⟩,⟨⟨Z886,Z3859,Z886,Z886⟩,⟨Z1537,Z4165,Z1537,Z1537⟩,Z2251,Z2823⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2875,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z933,Z3900,Z933,Z933⟩,(R Z1583 u96 96),Z2278⟩,⟨⟨(R u65 Z396 65),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1105,Z3973,Z1105,Z1105⟩,Z1784,Z2422⟩,⟨⟨Z556,Z3467,Z556,Z556⟩,⟨(R Z1318 u122 122),Z4042,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1946 70),Z2618⟩,⟨⟨Z735,Z3719,Z735,Z735⟩,⟨Z1453,Z4111,Z1453,Z1453⟩,Z2150,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z2929 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,Z3916,Z976,Z976⟩,Z1661,Z2320⟩,⟨⟨Z434,(R u64 Z3268 64),Z434,Z434⟩,⟨(R u71 Z1153 71),(R Z3990 u96 96),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1825,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z590,Z3519,Z590,Z590⟩,⟨Z1360,(R Z4059 u120 120),Z1360,Z1360⟩,(R u71 Z1999 71),Z2649⟩,⟨⟨(R u1 Z809 1),Z3778,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1481,Z4129,Z1481,Z1481⟩,Z2191,Z2784⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u57 Z3001 57),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1027 u5 5),Z3934,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1704,(R u112 Z2359 112)⟩,⟨⟨Z474,Z3328,Z474,Z474⟩,⟨(R u57 Z1226 57),(R Z4008 u120 120),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1844,(R u121 Z2525 121)⟩,⟨⟨(R u6 Z644 6),Z3589,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1384,Z4076,Z1384,Z1384⟩,(R u57 Z2070 57),Z2665⟩,⟨⟨Z858,Z3827,Z858,Z858⟩,⟨Z1516,Z4153,Z1516,Z1516⟩,Z2223,Z2809⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z3102 u122 122) u123 123),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1060 6),(R Z3953 u96 96),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1744,Z2394⟩,⟨⟨Z516,Z3384,Z516,Z516⟩,⟨Z1289,Z4025,Z1289,Z1289⟩,Z1892,Z2568⟩,⟨⟨(R u7 Z691 7),Z3652,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1410,(R Z4093 u96 96),Z1410,Z1410⟩,Z2112,(R Z2698 u120 120)⟩,⟨⟨Z896,Z3863,Z896,Z896⟩,Z1541,(R u112 Z2255 112),Z2846⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2916 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z942,Z3904,Z942,Z942⟩,Z1590,Z2291⟩,⟨⟨(R u65 Z405 65),Z3211,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1122 7),Z3977,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1795,Z2434⟩,⟨⟨Z565,Z3488,Z565,Z565⟩,⟨Z1322,Z4046,Z1322,Z1322⟩,(R u70 Z1951 70),Z2624⟩,⟨⟨(R Z761 u48 48),Z3733,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨Z1457,Z4116,Z1457,Z1457⟩,Z2161,Z2756⟩⟩,⟨⟨⟨Z161,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z161,Z161⟩,⟨Z986,Z3920,Z986,Z986⟩,(R u65 Z1676 65),(R Z2327 u125 125)⟩,⟨⟨Z451,(R u64 Z3275 64),Z451,Z451⟩,⟨Z1163,Z3994,Z1163,Z1163⟩,Z1829,(R u57 Z2496 57)⟩,⟨⟨Z612,Z3563,Z612,Z612⟩,⟨(R Z1372 u123 123),Z4063,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u71 Z2004 71),Z2653⟩,⟨⟨(R u65 Z826 65),Z3784,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1485,Z4134,Z1485,Z1485⟩,Z2196,Z2788⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z3011 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1035,Z3938,Z1035,Z1035⟩,Z1721,Z2363⟩,⟨⟨Z484,Z3337,Z484,Z484⟩,⟨(R u57 Z1235 57),Z4012,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1849,(R u121 Z2532 121)⟩,⟨⟨(R u70 Z661 70),Z3595,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1388,Z4080,Z1388,Z1388⟩,(R u57 Z2080 57),Z2676⟩,⟨⟨Z868,Z3833,Z868,Z868⟩,⟨(R Z1528 u96 96),Z4157,(R Z1528 u96 96),(R Z1528 u96 96)⟩,Z2231,Z2813⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z3111 57),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1071 6),Z3958,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1749,Z2399⟩,⟨⟨Z524,Z3390,Z524,Z524⟩,⟨Z1293,Z4029,Z1293,Z1293⟩,(R Z1902 u69 69),Z2579⟩,⟨⟨(R u7 Z704 7),Z3688,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1417,(R (R Z4098 u96 96) u120 120),Z1417,Z1417⟩,Z2130,Z2707⟩,⟨⟨Z902,Z3874,Z902,Z902⟩,Z1549,Z2259,(R Z2853 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223214 ok2223214)
