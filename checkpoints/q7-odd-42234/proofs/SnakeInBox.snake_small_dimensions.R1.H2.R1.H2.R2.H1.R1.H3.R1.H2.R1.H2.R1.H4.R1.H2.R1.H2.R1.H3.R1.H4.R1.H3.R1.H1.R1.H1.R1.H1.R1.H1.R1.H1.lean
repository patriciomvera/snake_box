import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1095575 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3473751) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12684992683) (lf 8486430125394151096454) (lf 131407143297191)) (node (node (lf 1220629) (lf 16644087928) (lf 1220629) (lf 1220629)) (lf 846777897163456660) (lf 14966972619) (lf 1080994218402152652)) (node (node (lf 10805813403) (lf 139649252048936) (lf 10805813403) (lf 10805813403)) (lf 855787295844221098) (lf 48933972287513) (lf 1024085)) (node (node (lf 125906229469349) (lf 14630469716) (lf 125906229469349) (lf 125906229469349)) (lf 106115691421881) (lf 122610245099679) (lf 3162371))) (node (node (node (lf 73735) (lf 3457383) (lf 73735) (lf 73735)) (lf 11745452199) (lf 119310502125705) (lf 132506789404901)) (node (node (lf 47832446984211) (lf 15301927012) (lf 47832446984211) (lf 47832446984211)) (lf 35737953558581) (lf 123709085556937) (lf 140203907735787)) (node (node (lf 10805829787) (lf 105565330604086) (lf 10805829787) (lf 10805829787)) (lf 103916399665325) (lf 1558297154291458122) (lf 1153058409375531192)) (node (node (lf 100617059377319) (lf 14362312790) (lf 100617059377319) (lf 100617059377319)) (lf 7121298999747529801888) (lf 123710025212065) (lf 3211535))) (node (node (node (lf 9887797121271134814212) (lf 3449251) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 106114751766697) (lf 58829979607107) (lf 136905372803241)) (node (node (lf 13745439023113) (lf 1187964) (lf 13745439023113) (lf 13745439023113)) (lf 101717107974313) (lf 5704818709) (lf 9372026984762366017710)) (node (node (lf 87045020344130017658339344) (lf 117660227125306) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 69823216705567) (lf 1810525) (lf 1153061708313116862)) (node (node (lf 89464347826477860678582280) (lf 139653278580836) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 14161633475) (lf 15772459235) (lf 3359031))) (node (node (node (lf 663569) (lf 3539327) (lf 663569) (lf 663569)) (lf 12550824099) (lf 14027432133) (lf 1941613)) (node (node (lf 7969822190145161560200) (lf 139648178307096) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614182553) (lf 999917878962077846) (lf 132506789224625)) (node (node (lf 12013838499) (lf 131954281152576) (lf 12013838499) (lf 12013838499)) (lf 140200551866527) (lf 69825498701915) (lf 70926889525345)) (node (lf 102815948431523) (lf 56630687899719) (lf 128108474179749) (lf 3178821)))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 1646665) (lf 1071984270166769830)) (node (node (lf 99516071190675) (lf 10201653272) (lf 99516071190675) (lf 99516071190675)) (lf 1396146674501730326) (lf 16040845519) (lf 1957999)) (node (node (lf 10805813397) (lf 109963242962996) (lf 10805813397) (lf 10805813397)) (lf 855786745484361882) (lf 66526426767385) (lf 696373)) (node (node (lf 8412526037914533249156) (lf 15704342612) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691389105) (lf 140202699579551) (lf 3350935))) (node (node (node (lf 1122439) (lf 3391851) (lf 1122439) (lf 1122439)) (lf 16040452263) (lf 128107668906181) (lf 136905372803303)) (node (node (lf 100615985504407) (lf 16644104312) (lf 100615985504407) (lf 100615985504407)) (lf 35737953558553) (lf 8265082710607389065360) (lf 132507192058063)) (node (node (lf 12819095707) (lf 119858981978166) (lf 12819095707) (lf 12819095707)) (lf 864795044787683500) (lf 122610379350171) (lf 1720445434923434078)) (node (node (lf 127005338427555) (lf 139652607492186) (lf 127005338427555) (lf 127005338427555)) (lf 9445602264933327044768) (lf 123709890961617) (lf 3375385))) (node (node (node (lf 918828892453732484) (lf 3375485) (lf 918828892453732484) (lf 918828892453732484)) (lf 7084346957107568115856) (lf 129206375243971) (lf 8855486620552901755048)) (node (node (lf 84628054252200188107194376) (lf 102264782405656) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106115288719513) (lf 1540282755513507862) (lf 9372022478413690945710)) (node (node (lf 123708011454623) (lf 128655343566906) (lf 123708011454623) (lf 123708011454623)) (lf 106115691405487) (lf 53332555767885) (lf 70927023841393)) (node (node (lf 6789194545579406164104) (lf 15436054630) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 97926681115943859833552900) (lf 15504007363) (lf 3522871))) (node (node (node (lf 1712273) (lf 12214902838) (lf 1712273) (lf 1712273)) (lf 3557072917) (lf 15906480325) (lf 62129722712109)) (node (node (lf 87421711769747) (lf 105564391079976) (lf 87421711769747) (lf 87421711769747)) (lf 1531963) (lf 48934106603593) (lf 9445818464107209818288)) (node (node (lf 15235080355) (lf 13422461000) (lf 15235080355) (lf 15235080355)) (lf 9371810785588751548590) (lf 69825364451415) (lf 70926084087873)) (node (lf 129204361715875) (lf 98531217821735768159698950) (lf 1044961022799544484) (lf 3375433)))) (node (node (node (node (lf 1597587) (lf 3440993) (lf 1597587) (lf 1597587)) (lf 8707709976289488486564) (lf 99135754527527676485861384) (lf 57731273498665)) (node (node (lf 810733704834072708) (lf 12214919222) (lf 810733704834072708) (lf 810733704834072708)) (lf 101717107859607) (lf 62128917192783) (lf 69826572574823)) (node (node (lf 14832345237) (lf 125356405981236) (lf 14832345237) (lf 14832345237)) (lf 68723839311931) (lf 136903762043033) (lf 141303956185305)) (node (node (lf 56627600613411) (lf 17046683732) (lf 56627600613411) (lf 56627600613411)) (lf 141300197744817) (lf 106390194929471084095537232) (lf 3547567))) (node (node (node (lf 1122313) (lf 3441009) (lf 1122313) (lf 1122313)) (lf 62125695688745) (lf 8560262142083443769540) (lf 136904835915945)) (node (node (lf 118209782145171) (lf 10201735192) (lf 118209782145171) (lf 118209782145171)) (lf 35737953542169) (lf 8855446076609772716176) (lf 140203773485287)) (node (node (lf 14966841503) (lf 128655075131446) (lf 14966841503) (lf 14966841503)) (lf 864795044384964764) (lf 122610245066955) (lf 14093889002892771967038)) (node (node (lf 8486285992611741450374) (lf 131956428636256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5033746499) (lf 123709622460577) (lf 3277089))) (node (node (node (lf 1695879) (lf 3506557) (lf 1695879) (lf 1695879)) (lf 8855301943827363070096) (lf 129207314768067) (lf 131407546245323)) (node (node (lf 119307280490633) (lf 117657945423896) (lf 119307280490633) (lf 119307280490633)) (lf 106115288703145) (lf 122610110881991) (lf 111225898279995991999184944)) (node (node (lf 123708011454617) (lf 109964048269376) (lf 123708011454617) (lf 123708011454617)) (lf 106115691372703) (lf 68725987057693) (lf 70927023808609)) (node (node (lf 8560118009301034123400) (lf 15704490090) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 918844288368394372) (lf 8634112179769926238370) (lf 3350935))) (node (node (node (lf 12013707411) (lf 688133) (lf 12013707411) (lf 12013707411)) (lf 103916265447589) (lf 6376005711) (lf 68727060930605)) (node (node (lf 120409073885339) (lf 119858042454056) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559963) (lf 66526963769431) (lf 1859763)) (node (node (lf 1351717) (lf 125357748158536) (lf 1351717) (lf 1351717)) (lf 9371806279240076607646) (lf 123710025195727) (lf 141304358772929)) (node (lf 1053937981860438178) (lf 118211393167559) (lf 61029808136231) (lf 3342673)))) (node (node (node (node (lf 1122437) (lf 3539297) (lf 1122437) (lf 1122437)) (lf 11879702699) (lf 110514274869385) (lf 57731273269289)) (node (node (lf 47830433718291) (lf 688135) (lf 47830433718291) (lf 47830433718291)) (lf 828762948696850582) (lf 101553901350691461298487312) (lf 69826572574767)) (node (node (lf 2214846487) (lf 136351522422836) (lf 2214846487) (lf 2214846487)) (lf 95509714830349899516968988) (lf 1117015867454570696) (lf 140754200363224)) (node (node (lf 56628540203047) (lf 126458199326806) (lf 56628540203047) (lf 56628540203047)) (lf 141300197728441) (lf 106390194929469984315408416) (lf 3195149))) (node (node (node (lf 110512261243017) (lf 3277173) (lf 110512261243017) (lf 110512261243017)) (lf 106114751783085) (lf 8560262142083443769480) (lf 136904835899593)) (node (node (lf 7896026202252887867526) (lf 688145) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 35737953443865) (lf 14698569923) (lf 140203773485231)) (node (node (lf 53330676293663) (lf 139650191573046) (lf 53330676293663) (lf 53330676293663)) (lf 35738356211743) (lf 999920078253867162) (lf 140203773386943)) (node (node (lf 1384489) (lf 126459138850916) (lf 1384489) (lf 1384489)) (lf 15235326147) (lf 9445746397716005126304) (lf 3506473))) (node (node (node (lf 927837191354318982) (lf 3408255) (lf 927837191354318982) (lf 927837191354318982)) (lf 12148170899) (lf 14027432139) (lf 1071986469458690218)) (node (node (lf 7969714099905612644488) (lf 128653061865496) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614280873) (lf 122609976533143) (lf 111225898279994892218925104)) (node (node (lf 8265006124671624741008) (lf 123158187999296) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 105015911309487) (lf 123160135155868) (lf 70927023611969)) (node (node (lf 58827831894059) (lf 139654083887216) (lf 58827831894059) (lf 58827831894059)) (lf 1630279) (lf 128108474425509) (lf 3473729))) (node (node (node (lf 14161207443) (lf 15301910628) (lf 14161207443) (lf 14161207443)) (lf 846777897163571364) (lf 14027448519) (lf 130307900350669)) (node (node (lf 981886983952621714) (lf 128654135607336) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015911276699) (lf 66526426882073) (lf 991333)) (node (node (lf 99517413499043) (lf 136352864600136) (lf 99517413499043) (lf 99517413499043)) (lf 96718788228421268288241696) (lf 140202833862863) (lf 141303419248833)) (node (lf 3288703019) (lf 127007486173379) (lf 13208364209916567142438) (lf 3473749))))) (node (node (node (node (node (lf 1204357) (lf 3490135) (lf 1204357) (lf 1204357)) (lf 15906218155) (lf 8486466154191170060422) (lf 1071984270166999238)) (node (node (lf 29138736029715) (lf 1015813) (lf 29138736029715) (lf 29138736029715)) (lf 1499191) (lf 16040714443) (lf 1080994218402152620)) (node (node (lf 10537361557) (lf 100067638165556) (lf 10537361557) (lf 10537361557)) (lf 855787295844221082) (lf 66526963769417) (lf 1024053)) (node (node (lf 125906229502117) (lf 15033172052) (lf 125906229502117) (lf 125906229502117)) (lf 106115691421873) (lf 140202699612367) (lf 3195139))) (node (node (node (lf 188423) (lf 3506535) (lf 188423) (lf 188423)) (lf 12819226795) (lf 128106595147913) (lf 136904835916005)) (node (node (lf 47832447049751) (lf 15436144742) (lf 47832447049751) (lf 47832447049751)) (lf 31339772813353) (lf 132505178579145) (lf 132507192090831)) (node (node (lf 12819112095) (lf 109963377180726) (lf 12819112095) (lf 12819112095)) (lf 103916399665309) (lf 1558297154291458074) (lf 8389500989)) (node (node (lf 127005338443943) (lf 139652339056726) (lf 127005338443943) (lf 127005338443943)) (lf 9445602264933595545776) (lf 141302345490649) (lf 3260687))) (node (node (node (lf 1417373) (lf 3473785) (lf 1417373) (lf 1417373)) (lf 132503030833321) (lf 113813212455107) (lf 136904835670185)) (node (node (lf 84628054252200188107210772) (lf 92369177608216) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101717107974297) (lf 12544200349672429617172) (lf 8855513644349823500462)) (node (node (lf 88521357631641) (lf 123157785346106) (lf 88521357631641) (lf 88521357631641)) (lf 69823216672799) (lf 53332555817045) (lf 140203706269886)) (node (node (lf 89464347826477860678565896) (lf 128658296356966) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 15235375299) (lf 15369789635) (lf 3424567))) (node (node (node (lf 1187977) (lf 10201636888) (lf 1187977) (lf 1187977)) (lf 12550824083) (lf 14832771277) (lf 62129722712165)) (node (node (lf 1269787) (lf 98967321215016) (lf 1269787) (lf 1269787)) (lf 7084382990303170461848) (lf 999917328870719638) (lf 9445818464107210014928)) (node (node (lf 15235063971) (lf 136352327729216) (lf 15235063971) (lf 15235063971)) (lf 140200551833775) (lf 69825498701911) (lf 70926889525313)) (node (lf 129204227498147) (lf 56630687883331) (lf 130307497435301) (lf 3260741)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (lf 12684992677) (lf 99135754527527676485877828) (lf 1071983720075411622)) (node (node (lf 99516339626131) (lf 11275395112) (lf 99516339626131) (lf 99516339626131)) (lf 11437260579666835849238) (lf 8781650092566125297862) (lf 62129856929895)) (node (node (lf 12684894365) (lf 12080283700) (lf 12684894365) (lf 12684894365)) (lf 1548349) (lf 123709622509769) (lf 13724936103171109584948)) (node (node (lf 8412526040113757855876) (lf 16107044948) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691389089) (lf 8265145767599913156766) (lf 3449251))) (node (node (node (lf 1237127) (lf 3285391) (lf 1237127) (lf 1237127)) (lf 16040583343) (lf 119310502109321) (lf 132506789404873)) (node (node (lf 118208171548823) (lf 1015815) (lf 118208171548823) (lf 118208171548823)) (lf 31339772715033) (lf 8855378520966094717072) (lf 132507192058031)) (node (node (lf 14966579355) (lf 123157516910646) (lf 14966579355) (lf 14966579355)) (lf 864795044787683484) (lf 121510733439179) (lf 1720445434923434046)) (node (node (lf 127005875298467) (lf 125359358771296) (lf 127005875298467) (lf 127005875298467)) (lf 9445602263833815416992) (lf 141302345474265) (lf 3424537))) (node (node (node (lf 9961593105864873607174) (lf 3391869) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8855234388183685070992) (lf 129207314784459) (lf 9150666052579047833768)) (node (node (lf 119307280507029) (lf 105563317338136) (lf 119307280507029) (lf 119307280507029)) (lf 136902151184567) (lf 1540279456911376406) (lf 1974385)) (node (node (lf 106113677893785) (lf 131953878499386) (lf 106113677893785) (lf 106113677893785)) (lf 106115691405471) (lf 68725987057749) (lf 70927023841377)) (node (node (lf 8560118009301034123428) (lf 139653412798566) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125907571876035) (lf 15504007331) (lf 3391803))) (node (node (node (lf 1812127763) (lf 12483338298) (lf 1812127763) (lf 1812127763)) (lf 101716973740197) (lf 15906611405) (lf 68726792478821)) (node (node (lf 102815008792731) (lf 109962437656616) (lf 102815008792731) (lf 102815008792731)) (lf 1414164371881812010) (lf 66526426882133) (lf 9445818464106941382832)) (node (node (lf 12013887651) (lf 117661166649416) (lf 12013887651) (lf 12013887651)) (lf 9371810785588751548574) (lf 69825364418639) (lf 141304358969585)) (node (lf 129205167055019) (lf 113812943986883) (lf 1062975421309026468) (lf 3424585)))) (node (node (node (node (lf 1597603) (lf 3473761) (lf 1597603) (lf 1597603)) (lf 1433647) (lf 114912455614661) (lf 62129454243913)) (node (node (lf 810733705035423876) (lf 12483354682) (lf 810733705035423876) (lf 810733705035423876)) (lf 105015642742935) (lf 53331750395977) (lf 62129856897103)) (node (node (lf 14832607389) (lf 126455917625396) (lf 14832607389) (lf 14832607389)) (lf 33539064504365) (lf 136904298930377) (lf 141303956185273)) (node (node (lf 56628003282983) (lf 119861129461846) (lf 56628003282983) (lf 56628003282983)) (lf 141300197744801) (lf 106390194929471084095537184) (lf 3383707))) (node (node (node (lf 40134926082057) (lf 3457393) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446953) (lf 7969930299079227113608) (lf 136905372803301)) (node (node (lf 118209782210711) (lf 12080783412) (lf 118209782210711) (lf 118209782210711)) (lf 66524816023605) (lf 14698602707) (lf 131407411994831)) (node (node (lf 8191210140627843104918) (lf 131953610063926) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1564735) (lf 122610245066907) (lf 1720444884026638398)) (node (node (lf 8486322021408760414342) (lf 136354475212896) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 13356277955) (lf 9445746397716005191888) (lf 3375401))) (node (node (node (lf 1433759) (lf 3539325) (lf 1433759) (lf 1433759)) (lf 12282405043) (lf 981897982156300482) (lf 130307900137643)) (node (node (lf 119309428007061) (lf 119856968712216) (lf 119309428007061) (lf 119309428007061)) (lf 106115288703129) (lf 122610110881943) (lf 111225344864161882050265136)) (node (node (lf 7084274890716363292816) (lf 12885590080) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200686117047) (lf 123709890977997) (lf 70927023808577)) (node (node (lf 8560118009301034107016) (lf 139653681234026) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1026930679425286276) (lf 1876069) (lf 3375425))) (node (node (node (lf 14161191059) (lf 1089620) (lf 14161191059) (lf 14161191059)) (lf 103916265447573) (lf 5302214727) (lf 132507057873125)) (node (node (lf 120409073901723) (lf 123156577386536) (lf 120409073901723) (lf 120409073901723)) (lf 103916399648923) (lf 53332287348761) (lf 1728691)) (node (node (lf 29139809902627) (lf 126457259802696) (lf 29139809902627) (lf 29139809902627)) (lf 1581121) (lf 140202833862875) (lf 141303956250849)) (node (lf 1053944579064430763) (lf 127007486189767) (lf 1612349146718330950) (lf 3375445)))) (node (node (node (node (lf 1220741) (lf 3359079) (lf 1220741) (lf 1220741)) (lf 11879702695) (lf 119311039013063) (lf 62129454227497)) (node (node (lf 30238650343447) (lf 1106004) (lf 30238650343447) (lf 30238650343447)) (lf 855785096552431766) (lf 123709085573325) (lf 69826438324327)) (node (node (lf 4228128799) (lf 12080611380) (lf 4228128799) (lf 4228128799)) (lf 106115557187765) (lf 1008925627905540248) (lf 140754200363192)) (node (node (lf 96218610196643) (lf 128657222615126) (lf 96218610196643) (lf 96218610196643)) (lf 141300197728433) (lf 123710025212121) (lf 3293453))) (node (node (node (lf 6198790635083801870468) (lf 3375481) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 106114751783081) (lf 8560262142083443753096) (lf 136904835899561)) (node (node (lf 7896026205551489900678) (lf 1187924) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 66524816023593) (lf 14698569875) (lf 140203773452495)) (node (node (lf 53328528777241) (lf 105565599039546) (lf 53328528777241) (lf 53328528777241)) (lf 69823350956087) (lf 999920078253801626) (lf 140754603065566)) (node (node (lf 31339370061833) (lf 128658162139236) (lf 31339370061833) (lf 31339370061833)) (lf 13624729795) (lf 9445746397715736690848) (lf 3522857))) (node (node (node (lf 139273) (lf 3441023) (lf 139273) (lf 139273)) (lf 12550856883) (lf 13758980293) (lf 1071986469458493610)) (node (node (lf 7969822190145161576596) (lf 131951596797976) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614280857) (lf 999917878962176198) (lf 141303419363565)) (node (node (lf 8265006124671490523280) (lf 125357211287616) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 105015911309471) (lf 123160135041180) (lf 70926889590897)) (node (node (lf 58827831861283) (lf 16644014200) (lf 58827831861283) (lf 58827831861283)) (lf 56629748359235) (lf 125909316706469) (lf 3506497))) (node (node (node (lf 12013756563) (lf 15436128358) (lf 12013756563) (lf 12013756563)) (lf 846777897163571348) (lf 14966989007) (lf 130307900350637)) (node (node (lf 1286173) (lf 131952670539816) (lf 1286173) (lf 1286173)) (lf 105015911211163) (lf 53332287332425) (lf 991317)) (node (node (lf 125905692565667) (lf 13422788680) (lf 125905692565667) (lf 125905692565667)) (lf 96718788228421268288176160) (lf 140202833862815) (lf 1157564758855778496)) (node (lf 3288703013) (lf 127008023044291) (lf 1612349146650951718) (lf 3359063))))) (node (node (node (node (node (lf 1335429) (lf 3539287) (lf 1335429) (lf 1335429)) (lf 11879686309) (lf 8486466157489772093574) (lf 1071984270166999206)) (node (node (lf 46732801155093) (lf 1089660) (lf 46732801155093) (lf 46732801155093)) (lf 1396149973103861798) (lf 14966972615) (lf 1080994218401956012)) (node (node (lf 12684861595) (lf 102266661453876) (lf 12684861595) (lf 12684861595)) (lf 855787295844155546) (lf 53332287234073) (lf 827477)) (node (node (lf 6641602578041397330052) (lf 15301640276) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691421857) (lf 140202699612319) (lf 3219847))) (node (node (node (lf 319495) (lf 3539303) (lf 319495) (lf 319495)) (lf 16040452267) (lf 119311039013061) (lf 128108608659657)) (node (node (lf 84023517546408279781031942) (lf 15704580202) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 66524279136309) (lf 132506252353741) (lf 132507192090799)) (node (node (lf 14966595743) (lf 12214501430) (lf 14966595743) (lf 14966595743)) (lf 106115557138605) (lf 122610379350227) (lf 14020102025498287898684)) (node (node (lf 127005875314855) (lf 123159932829786) (lf 127005875314855) (lf 127005875314855)) (lf 9445602264933595545760) (lf 123710025179297) (lf 3326223))) (node (node (node (lf 1679517) (lf 3187075) (lf 1679517) (lf 1679517)) (lf 132504104607917) (lf 120410416455883) (lf 9150666052579048063176)) (node (node (lf 84628054252196339615170568) (lf 98966247473176) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136901614297269) (lf 1761367) (lf 9372026984762365821102)) (node (node (lf 123705863954589) (lf 125356808634426) (lf 123705863954589) (lf 123705863954589)) (lf 96114251527134608856825886) (lf 68725987057755) (lf 2105473)) (node (node (lf 92919941079177) (lf 131956831289446) (lf 92919941079177) (lf 92919941079177)) (lf 8338874188302428700867) (lf 15369789603) (lf 3473719))) (node (node (node (lf 1319057) (lf 11275378728) (lf 1319057) (lf 1319057)) (lf 6863008549520194945170) (lf 15906513101) (lf 68727060930667)) (node (node (lf 50031738724379) (lf 100066832859176) (lf 50031738724379) (lf 50031738724379)) (lf 9150449853405433594024) (lf 1777753) (lf 9445818464107210014896)) (node (node (lf 11476983971) (lf 12885917760) (lf 11476983971) (lf 11476983971)) (lf 140200551833759) (lf 69825498701903) (lf 70926889394241)) (node (lf 129205167038635) (lf 56630687948871) (lf 1062977070778040516) (lf 3342661)))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 1597575) (lf 1597575)) (lf 15906218149) (lf 99135754527523827993837576) (lf 1908841)) (node (node (lf 99516339658901) (lf 12080021511) (lf 99516339658901) (lf 99516339658901)) (lf 105015777091751) (lf 1712209) (lf 69826572574827)) (node (node (lf 14832378013) (lf 117659824472116) (lf 14832378013) (lf 14832378013)) (lf 35738222026805) (lf 136904298930391) (lf 2039929)) (node (node (lf 1368103) (lf 16643981396) (lf 1368103) (lf 1368103)) (lf 141300197744825) (lf 9371954918370892693662) (lf 3482023))) (node (node (node (lf 1368199) (lf 3375473) (lf 1368199) (lf 1368199)) (lf 8781505959783715651750) (lf 128106595131529) (lf 132506789404841)) (node (node (lf 118209782161559) (lf 1106044) (lf 118209782161559) (lf 118209782161559)) (lf 66524279136297) (lf 8855446076609906966672) (lf 140203907735759)) (node (node (lf 12819095703) (lf 125356540198966) (lf 12819095703) (lf 12819095703)) (lf 864795044787617948) (lf 121510733439131) (lf 1720445434923302974)) (node (node (lf 127005875364007) (lf 126458870415456) (lf 127005875364007) (lf 127005875364007)) (lf 1597507) (lf 123709890961569) (lf 3490073))) (node (node (node (lf 1302663) (lf 3416479) (lf 1302663) (lf 1302663)) (lf 8855301943827497320592) (lf 120410416439491) (lf 1630363545496281162)) (node (node (lf 101715631349911) (lf 109961363914776) (lf 101715631349911) (lf 101715631349911)) (lf 136901614297257) (lf 12617996333166656798742) (lf 62129454063665)) (node (node (lf 123705863938201) (lf 12483264570) (lf 123705863938201) (lf 123705863938201)) (lf 140200686117051) (lf 53332555767837) (lf 70927023841345)) (node (node (lf 8560081976655523119240) (lf 131957099724906) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125907840311491) (lf 15772442819) (lf 3309885))) (node (node (node (lf 10134659219) (lf 12885991488) (lf 10134659219) (lf 10134659219)) (lf 103915996995749) (lf 8707854109071898132676) (lf 68727060930661)) (node (node (lf 120407194837147) (lf 11274977320) (lf 120407194837147) (lf 120407194837147)) (lf 1414164371881811994) (lf 48934106603545) (lf 9445818463007429755056)) (node (node (lf 15235113123) (lf 119860189937736) (lf 15235113123) (lf 15235113123)) (lf 9371810785588751483038) (lf 69825364418591) (lf 141304358969569)) (node (lf 129205167022243) (lf 118210990497987) (lf 1062977070777794724) (lf 3457353)))) (node (node (node (node (lf 873787397950718084) (lf 3490145) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719399) (lf 119310502125765) (lf 62129454243881)) (node (node (lf 1237015) (lf 12886007872) (lf 1237015) (lf 1237015)) (lf 855785096552530086) (lf 62128917192781) (lf 62129856897071)) (node (node (lf 8117414157133615939732) (lf 128654940913716) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064504349) (lf 136904298930329) (lf 141303956054201)) (node (node (lf 56628540153895) (lf 123159664394326) (lf 56628540153895) (lf 56628540153895)) (lf 106115557171377) (lf 106390194929471084095471648) (lf 3178761))) (node (node (node (lf 79790579942186610048679940) (lf 3482023) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 91880723694654925561987088) (lf 8560226109437932765320) (lf 132506789388489)) (node (node (lf 6715326495144419672198) (lf 12215001142) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 31339638497305) (lf 14430134467) (lf 131407411994799)) (node (node (lf 1318945) (lf 136351656640566) (lf 1318945) (lf 1318945)) (lf 35738356244535) (lf 120410684874907) (lf 141304358887615)) (node (node (lf 8486322024707362447494) (lf 15033401440) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 13624713411) (lf 8302034753247350751392) (lf 3424553))) (node (node (node (lf 1695903) (lf 3359103) (lf 1695903) (lf 1695903)) (lf 12550840499) (lf 1053955576194228418) (lf 129207851638955)) (node (node (lf 101715631349897) (lf 123155503644696) (lf 101715631349897) (lf 101715631349897)) (lf 136902151184565) (lf 119311441649815) (lf 111225898279995991998988336)) (node (node (lf 8264866511433774596240) (lf 117660629778496) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200686117039) (lf 123709890977949) (lf 70927023743073)) (node (node (lf 1400875) (lf 136355548954736) (lf 1400875) (lf 1400875)) (lf 1026932878448541828) (lf 130307766132963) (lf 3408193))) (node (node (node (lf 10403111059) (lf 14362386518) (lf 10403111059) (lf 10403111059)) (lf 101716973625493) (lf 7449862223) (lf 132507057873101)) (node (node (lf 120409073868947) (lf 125355600674856) (lf 120409073868947) (lf 120409073868947)) (lf 103916399583387) (lf 66526426882121) (lf 15168323762)) (node (node (lf 99517145063587) (lf 128656283091016) (lf 99517145063587) (lf 99517145063587)) (lf 35738356162593) (lf 123710025195679) (lf 141303956250817)) (node (lf 1053944578930204834) (lf 127008023060679) (lf 1612349146718330918) (lf 3391829)))) (node (node (node (node (lf 1351813) (lf 3408231) (lf 1351813) (lf 1351813)) (lf 12819243183) (lf 114912455614601) (lf 66528037642281)) (node (node (lf 47830836387863) (lf 14362402902) (lf 47830836387863) (lf 47830836387863)) (lf 855784546461073558) (lf 123709085573321) (lf 69826438291535)) (node (node (lf 2080595991) (lf 139650057355316) (lf 2080595991) (lf 2080595991)) (lf 106115557187757) (lf 1117015867454455960) (lf 140754200232120)) (node (node (lf 100616656707747) (lf 131955757547606) (lf 100616656707747) (lf 100616656707747)) (lf 141300197728417) (lf 123710025212113) (lf 3326221))) (node (node (node (lf 7379382255801213173892) (lf 3408249) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 132503030849705) (lf 1663051) (lf 128108474212521)) (node (node (lf 7896026205551422750854) (lf 15033573472) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524816023577) (lf 981902380672499858) (lf 140203773452463)) (node (node (lf 53330676293661) (lf 109963645616186) (lf 53330676293661) (lf 53330676293661)) (lf 69823216705591) (lf 990912328639266970) (lf 140754603065534)) (node (node (lf 89464347826477860678582308) (lf 131956697071716) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 14161600707) (lf 9445746396616225063072) (lf 3178801))) (node (node (node (lf 270353) (lf 3473791) (lf 270353) (lf 270353)) (lf 12282388643) (lf 14832738507) (lf 1062978719843958954)) (node (node (lf 7969822186296669536392) (lf 136349643374616) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184553) (lf 999917878962176150) (lf 141303419363561)) (node (node (lf 11208532131) (lf 126456722931776) (lf 11208532131) (lf 11208532131)) (lf 140200551866551) (lf 1826911) (lf 70926889590881)) (node (node (lf 102816082665643) (lf 139654620758136) (lf 102816082665643) (lf 102816082665643)) (lf 47834058006599) (lf 130307766132933) (lf 3522881))) (node (node (node (lf 14161240211) (lf 15704563818) (lf 14161240211) (lf 14161240211)) (lf 828761849185206420) (lf 16040730831) (lf 132507057823949)) (node (node (lf 2214830107) (lf 136350717116456) (lf 2214830107) (lf 2214830107)) (lf 102816351084699) (lf 66526963769429) (lf 991285)) (node (node (lf 125906229436579) (lf 139651399532616) (lf 125906229436579) (lf 125906229436579)) (lf 96718788228421268019740704) (lf 122610245099727) (lf 1157564758318907584)) (node (lf 11879686315) (lf 127008023109831) (lf 131407277777063) (lf 3408215))))) (node (node (node (node (node (lf 1597573) (lf 3359067) (lf 1597573) (lf 1597573)) (lf 12685025453) (lf 8486466157489704943750) (lf 1044962122311188646)) (node (node (lf 86321931657363) (lf 17046741118) (lf 86321931657363) (lf 86321931657363)) (lf 1396149973103861782) (lf 16040714439) (lf 1080994217999302828)) (node (node (lf 14832345243) (lf 105565196386356) (lf 14832345243) (lf 14832345243)) (lf 846779546229620890) (lf 66526963769369) (lf 827445)) (node (node (lf 8412490009117514285188) (lf 15435874388) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 141300197744829) (lf 140202699579599) (lf 3326211))) (node (node (node (lf 581639) (lf 3359083) (lf 581639) (lf 581639)) (lf 12819226791) (lf 128107132035269) (lf 128108608659625)) (node (node (lf 100615582834835) (lf 16107233392) (lf 100615582834835) (lf 100615582834835)) (lf 35737953558569) (lf 132506252353737) (lf 140203907735783)) (node (node (lf 10671579287) (lf 117659958689846) (lf 10671579287) (lf 10671579287)) (lf 106115557138589) (lf 122610379350219) (lf 2089087)) (node (node (lf 100617059360931) (lf 14630748250) (lf 100617059360931) (lf 100617059360931)) (lf 9445602264933595480224) (lf 141302345490593) (lf 3162391))) (node (node (node (lf 1679533) (lf 3219847) (lf 1679533) (lf 1679533)) (lf 132504104607913) (lf 120410282221763) (lf 9150666052579048063144)) (node (node (lf 84628054252200188107210760) (lf 100065759117336) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115288719529) (lf 1540282755513507910) (lf 9372026984762097385646)) (node (node (lf 123705863954585) (lf 126456320278586) (lf 123705863954585) (lf 123705863954585)) (lf 106115691405495) (lf 68725718605909) (lf 70927023841401)) (node (node (lf 128105521160359) (lf 136354877866086) (lf 128105521160359) (lf 128105521160359)) (lf 1613893) (lf 15772475619) (lf 3506487))) (node (node (node (lf 1450129) (lf 12080685108) (lf 1450129) (lf 1450129)) (lf 1482805) (lf 14832738501) (lf 62129722712141)) (node (node (lf 50031738707987) (lf 102265856147496) (lf 50031738707987) (lf 50031738707987)) (lf 9150449853405299277976) (lf 53332287348821) (lf 8892402629997261095088)) (node (node (lf 12013854883) (lf 139650862661696) (lf 12013854883) (lf 12013854883)) (lf 7084410014100092207262) (lf 69825498701855) (lf 70926621089889)) (node (lf 102816082649251) (lf 98531217785703672605851654) (lf 1062977070778040484) (lf 3342663)))) (node (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (lf 15906349229) (lf 99135754527527676485877768) (lf 62129454243941)) (node (node (lf 702645114753925252) (lf 12080701492) (lf 702645114753925252) (lf 702645114753925252)) (lf 105015777091735) (lf 53331750412361) (lf 62129856929839)) (node (node (lf 12684861589) (lf 123157382692916) (lf 12684861589) (lf 12684861589)) (lf 35738222026797) (lf 136903762043081) (lf 13872528070709319761976)) (node (node (lf 30239321546787) (lf 1015892) (lf 30239321546787) (lf 30239321546787)) (lf 106115691323553) (lf 1843297) (lf 3514795))) (node (node (node (lf 1630343) (lf 3408241) (lf 1630343) (lf 1630343)) (lf 1450033) (lf 119311039013001) (lf 136904835915977)) (node (node (lf 100615985488019) (lf 17046757502) (lf 100615985488019) (lf 100615985488019)) (lf 35737953542185) (lf 8855446076609906933904) (lf 140203907735727)) (node (node (lf 14966579351) (lf 126456051843126) (lf 14966579351) (lf 14966579351)) (lf 851282596235411612) (lf 121510733373595) (lf 14093889002892771967038)) (node (node (lf 6715398561535624495238) (lf 128657893703776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 4765294659) (lf 141302345474209) (lf 3522841))) (node (node (node (lf 1433735) (lf 3441021) (lf 1433735) (lf 1433735)) (lf 8855301943827497287824) (lf 129207314800843) (lf 1630363545496281130)) (node (node (lf 119307817394325) (lf 10201235480) (lf 119307817394325) (lf 119307817394325)) (lf 136901614297241) (lf 119311441748119) (lf 111225898279995991999184976)) (node (node (lf 123708011454621) (lf 139650460008506) (lf 123708011454621) (lf 123708011454621)) (lf 106115691372719) (lf 68725987057741) (lf 70927023808625)) (node (node (lf 8560118005452542083208) (lf 136355146301546) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125907840344261) (lf 15772442787) (lf 3277119))) (node (node (node (lf 10403094675) (lf 13422862408) (lf 10403094675) (lf 10403094675)) (lf 99517816152213) (lf 1695823) (lf 68727060930637)) (node (node (lf 102814874558611) (lf 117659019165736) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559979) (lf 53332287348809) (lf 1859795)) (node (node (lf 8338730055520019054755) (lf 123158724870216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9371810785588483047582) (lf 123710025195735) (lf 141304358969537)) (node (lf 837765199746654370) (lf 127007083520195) (lf 1892455) (lf 3490121)))) (node (node (node (node (lf 73733) (lf 3514795) (lf 73733) (lf 73733)) (lf 4228259887) (lf 128106595147973) (lf 66527500755017)) (node (node (lf 30238247673875) (lf 13422878792) (lf 30238247673875) (lf 30238247673875)) (lf 855785096552530070) (lf 62128917192777) (lf 69826572574799)) (node (node (lf 2214846491) (lf 131953475846196) (lf 2214846491) (lf 2214846491)) (lf 68723839311925) (lf 136903761928345) (lf 136904835801273)) (node (node (lf 56628540137507) (lf 125358687682646) (lf 56628540137507) (lf 56628540137507)) (lf 106115557171361) (lf 106390194929471083827036192) (lf 3178765))) (node (node (node (lf 79791760533807327459983364) (lf 3539313) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 91882494649641645491191824) (lf 8560262138234951729288) (lf 132506789388457)) (node (node (lf 7895918115861830975622) (lf 13422362641) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 66524279119913) (lf 14430134419) (lf 140203773485263)) (node (node (lf 53328528793625) (lf 12214829110) (lf 53328528793625) (lf 53328528793625)) (lf 69823350956091) (lf 999920078253867210) (lf 141304358756543)) (node (node (lf 8486322024707295297670) (lf 139653010145376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14161584323) (lf 9445746397716005191840) (lf 3457321))) (node (node (node (lf 1695919) (lf 3383707) (lf 1695919) (lf 1695919)) (lf 12148170915) (lf 5436448837) (lf 1071986469458690250)) (node (node (lf 6789122479188201341064) (lf 126454038577176) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973658265) (lf 122609976631447) (lf 111225898279995991730552880)) (node (node (lf 8265006124671624773776) (lf 119859653066816) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200686117023) (lf 123160135155916) (lf 70927023743041)) (node (node (lf 58827831877675) (lf 16107143280) (lf 58827831877675) (lf 58827831877675)) (lf 1026932878649892996) (lf 128108474425541) (lf 3440961))) (node (node (node (lf 12013723795) (lf 15033475168) (lf 12013723795) (lf 12013723795)) (lf 103915996881045) (lf 14027448523) (lf 132507057873069)) (node (node (lf 837756402579759250) (lf 126455112319016) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015911276715) (lf 48934106505241) (lf 1024121)) (node (node (lf 125905424130211) (lf 131954818023496) (lf 125905424130211) (lf 125905424130211)) (lf 96718788228421268288241712) (lf 140202833862871) (lf 141303956119745)) (node (lf 1053944579064422562) (lf 118211393151171) (lf 1612345848116068390) (lf 3424597)))) (node (node (node (node (lf 1613957) (lf 3424615) (lf 1613957) (lf 1613957)) (lf 16040468655) (lf 128107668906183) (lf 62129453998121)) (node (node (lf 47832447000599) (lf 15033491552) (lf 47832447000599) (lf 47832447000599)) (lf 1515577) (lf 132506252353743) (lf 132507192090855)) (node (node (lf 4228112407) (lf 102266795671606) (lf 4228112407) (lf 4228112407)) (lf 106115557187741) (lf 1794139) (lf 136904768684216)) (node (node (lf 127004935774371) (lf 136353804124246) (lf 127004935774371) (lf 127004935774371)) (lf 106115288670369) (lf 141302345490653) (lf 3162383))) (node (node (node (lf 7379454313395251101828) (lf 3424633) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132504104607919) (lf 58829979623499) (lf 136905372803273)) (node (node (lf 1253401) (lf 1015825) (lf 1253401) (lf 1253401)) (lf 106115288719541) (lf 51132995510293) (lf 9372026984762366017742)) (node (node (lf 53330676293657) (lf 12482936890) (lf 53330676293657) (lf 53330676293657)) (lf 69823216705583) (lf 999919527894007962) (lf 140754602934462)) (node (node (lf 89464347826474012186542088) (lf 15301836900) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 15235342531) (lf 15504023779) (lf 3211569))) (node (node (node (lf 401425) (lf 3506559) (lf 401425) (lf 401425)) (lf 12282388627) (lf 15906480331) (lf 1071985919098699946)) (node (node (lf 7969822190145161576584) (lf 10201563160) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184537) (lf 972895731106496662) (lf 132507057856721)) (node (node (lf 11476967587) (lf 128655746220096) (lf 11476967587) (lf 11476967587)) (lf 140200551866543) (lf 53332690034775) (lf 70926889590849)) (node (node (lf 129204361732267) (lf 17046683772) (lf 129204361732267) (lf 129204361732267)) (lf 56630151028807) (lf 130307766132901) (lf 3547567))) (node (node (node (lf 7748434236364146507923) (lf 16107217008) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 846776247694688404) (lf 13893198023) (lf 132507057823917)) (node (node (lf 6241394717) (lf 11275305000) (lf 6241394717) (lf 6241394717)) (lf 7010609527555859234970) (lf 53332287332377) (lf 1024101)) (node (node (lf 125905692598437) (lf 14362001492) (lf 125905692598437) (lf 125905692598437)) (lf 96718788228420168508112928) (lf 140202699612375) (lf 1157561459784024256)) (node (lf 11611234469) (lf 7896134315035445444742) (lf 128108608413863) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p1095575 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x132257bc6cf10372bdc40d4b778c862ba25bac1810f492dce425882e94e70f3c2f247a186120c0408287a08f2b012c3cf87948d0719fc53946818d02011c3414b718dfe263a5b7c1a50529207e420881f0be9186e30d8ad096db278c3958b6b866e24821b5c1ab05390da61b5805306d12da657c89e2958f172c5634b67813e13dc2654b6596521caa5b1c5f9103e210442d872a96c30ffc23c84870dcd2d7e098836c96bb1dac38c4b5b892e1a2c30986650d9d2d6613e8279021e023a5abc35101520a5a5aac9490622257a506ca0d003e17a25a9c46509512d461538b4f866a0a125a6c64115912d2e382890a8f1b06543c685f294bb00b452e4b498d5e0d7c39e4b478a1e294a5a2c6330bd92d0e3848b418e0e261259fc5890e7d2cf64548058967714e429d83c108a91e7e422879e96730ed422a4b37937e1c144c74b3592221c244c24b3386ba0a7236cc2330db11fde42087f69663096c37a4b2f87b22a2a3d5c8410f552ca6594885c965b1dbc38e4b2b85c61c7a32ac6550a7d1fae42087ea8f931f7c3e44b29833217ca562c01100ea2b120e4c18103912c9e03d80f6964b16fc591c2530de92c8603a8302963f131c2f98b1d83322002570c4ef15c12c6e31186049633176437a4b17906a20ca58ac3e1092e102a589c2590de92c462df81810c4e17a2587c3370e552c3634883e116172a2c3944b09813e0aa4569833b15b20a1a583c00f002612f2582c28713f60a12581ca5f0b25205640b88149603004407a8ac495ff04fc569859315fb1fec4064afb832a0a2257cc6cf10ab215457bc85710592bd6363865695e7212c4074af1859e037a410c68b0be51e36410878d0f8a0a12577c511150d1e2e40f878b10b61ca2576c6230d8d2bae1fa862f0a1e10e2574c50f0e3d2b9e09f859295cb06542fa4ae389f62b8624b859095bf1d5c19d8a51151d2b7642d87c390821f0a56dc85b1183210440f48bb918222ea56cc803102e1f1a56bc00f00221742460c70111812b5611981c095a7027c2644ad184661b42567c68d0e512b3625d80f695231d645484acb859a0a62564c2d90e352b1e0d58606958b115429f47dd90c20de43c8c7910fb92b0e34d85f29583158c3944abf827e00cc15c80c8957b125c3b086d895771da424b86d895731a6c2fa4a3d813e0cd414347c18f82215c3d447998f32012a3cbc09f05110ce609c833906f91e0616c81d288831e5c02040e7896628f2072c1d703b6148c29080e501ce110421f878086570ed422d83d486530cac021832885230574148827c94e312945384ab780ee02d255ac46508c21792559c6ab0352181254fc73b0e7e0d5c50243fd87fa2a7a558c46707a12abe25a83fb155e180c27186ab0d5202cc02c4aaf80260fec30186070d5606ba556c46707a92aae35586ea955316fc2f44aa7890611dc3754aa586a61cfa551c3f30c0518ae31586049543087c37147ed906a1fb254fc6a90c052a762af859295370cf45334a9986761caa54bc2db0e352a560c6829895271a845014a918ac62a3e19d872c951b158c5338a8b943a131a544c8410ffd2a1e16d871c950b0b6c38f47fb90ae1fea541c23303851f3e3d1882b0f9d2a0624d846c94ff0f842f94a7d8b821bd23d2c255063609e23c4c04b0f121e9253dc81b10ae1fa252ac4b314a929e634e872894ef0b1438f4a7581ea0c22539c67d00911eee3c887ba8f6b21043da4a718cfa1bb2537c6910be529b6348860f0be929ae1f084c68fb30d1c3ec4a6984b60d741814a678ac61cb2532c6bb0e75298e1fa860294c31ca452fca2710192976113805894b718a438c4a59858a1c7252bc2d50e3929562b784dc8f5b205c3d64a538c7e1c62528c85b0f161f0c1424a4f87ea1382526c69b0bf5292e3e088570fa520fe41f88410fad29263218a2a948f150429c4a4586760a122bbc5770e7d290e12a8302945328a439647938f26215439647d984b60a5a3dbc7b706ee1e343ec4a4184a60b1414b4a3f8f1a1eda51ec57d089e14fa51dc63105ba1c6a425c84d109528e62df86230c0528de28687770e3128d6441870110e127f64fe885494670b5438d4a3184a60afc14b4a2f88a214fa50bc50d142d28b612982c105311fd642687f494570b6438f4a299076289e42b8854944b15fc2714a2385961c6a510c2cb0e39287e3c787b88fdf188c38c478f8f1e1fba23ac3e5098e11d42f94a1d8ffe210442d4a1b85aa1dd438d4a1984a60b1414c4a178ee61c6250ac3f50c5e143c30386ef09bd284e42b881a94231db428a871c941f17a42f384690cfe0122506c5e90bce11a41e84a05890e2812505c6bd090e0162504c1ed0cbd281e0cf86310c0d209e42b8826940b08ac02c4a038ed61cea500c45f0a7927fe0de881b13fb215c3d949fb814602840cb49f98f8a066641a8820832f065c0cc87838f0600024fbc3610b121d0a4fac0f50a7127ce04f828693e3065414249ef8b8e1bd24f6c5eb0bca18ec0c247a18cb2197c107845f00911e663d080410f0b1e143cc49eb8d1617d24f4c5cd08a219723c0c00100821e04422879693cf215c3e049e584aa0c6c18149e3867a1caa1f5c3eb108f11341e2478380961e0c42387a093c30ee41da865689fb069430344f18df6261a275c9e109d625fc278898289d713f4275899493c326344cf84e71365) (q (ReplayFast.packedGroup 6 0x2ae25efc9cd092e25d25eec6230c662f3c24b89c497b71a445308ae297b32f644c184e912dd2f6627384ef12d12f5e50e872897ab1e444304bd387c22c7a5e8c6330bcd0dde11982af06ed2f3e311863912e521be16f8720904f0cf41434799890e0ffa118c2310dad0d061a0833f0f311e8e167871c88e704d41d443e78c5e1c6215dc23310dd000600087e481cb1e8c41380e50c9d0ade167871a804f009c23983e7056700043f342ad855a0aec15988e2855b23a415b8906854b0a9415682b712050a9647182a511c92f365e68993134a15a44ca49938ac2158c4c94bcd936e268c2af89a883bf077c32d447b88f6121421c4bcb96c20efc26f4bc9866a0c441bb47a183da1e82248c49509221e625d3c225045205ba5c9c1a90c152dd602b848116d7197c43b81ee96c300bc01584de96b7236c46b8ab711992d5e09780ba96a71214203489394de224a557c337067a2482537c72d115a2daa4fdc8ad12662b3c49848af825603da449c93b151e247a335c893139a19ac4de48ad867a1cb2454c4970066103a453c4890d8e2296029858c9147173c450c2570de9227e028804d0b19227609780b68a132b641444503913a227c281850911a9227e4b78507119922764d988dd0a0a25e244dc12f0179225e2e4860280c7095c37a816304f100f6031803c912b225447282a91185225615c82a7118d224e332866d137522460588296911f019c10481fd0cb1222e132802b005a0a6a444c04501ed221e017802d0c15221632b88770d0d21d60af8874910309f413d820b030d21fe317871e90fb0cd4153837690f711441e248798c721c7a43bc6570406197a1bfc13f05720dfa43ac1ff030921be19a82a7032a0a14436ca4b06ed005e15381950382005c2798ad290d717244fd48698e962b02433c60f14dd005643f801490cb21d4449486390e6224242bc86d111d2136434888a908b2214444483990ee215a415c8811099205e4438844901321f441c480790de20aa401c867102d1f8e43188088fa321ec403405990f2200a01fc8650fc500a643587d080330064014403d803200fa01dc019007500d600c803c802f016c00b402180b600d200bc021002d00d60108034801b003402c400b80160162004c00900b1005645380149127227400a489191360052447c8950029222e4488014911322b400a4857913e0052426c8a90029211645780149073229400a482b912e005240bc88f002920264448014900f228c00a4803914200523f1c88b00291f464498014809f013c00a404d809a0052017c02f002900b60168014805300a400a405180a20052015c02b002901063e8804080031f44000404b9056012a3efc82b0fc51e9e42287a68f97213440447af909a1f2a3d1c857100d1e763ef87ae8f0f205c401470b90721c2a025c7a3009501063ce804080031e1c0004a098b9e28221a2c691068927ee0068aae8047008c4fd4197804a065a580c02f16c12b1625d8ac495d312ec5804a9f805e2a7a55bc76116b52ace2e08ba685230974148436b84ba0daa558c2e117250b261648b569417172c5594a07805e282a11bc05f046d050602e8140814b008c05243e9804e0fa21f3c02707cd00de2e58a06802f005c01b4035802e00d224cc06109312ab631c8ae8940b0b543d244b185a22dd2034c06916a5007e00f8ab0895f007c55644ad80562ada255c069095d101e017840687ff00bc1ff4403805e100a202c02f08091006017840087a7007c1e9403f805200fa254c0690961094603484a8849701a4256408f80d212aa00dc01b011d024600d809080cf019c125424980ce0922127c067049d054e033825080cb01940a9415980ca056201dc0290075056e032815a807b00a401e415580ca05521e8c02f140902d601580b4816f00ac05b40bb805602ea05cc02b017106d601681b4835f00b40d740bd805602f2126c01f07a1024e00d80928317019c126401d803a062a0abc06502ad06ce01681b2836f00b40db41b1805a06c21eac01f07a90f5e00f83d6830f00740c34189803a06220c2c01d03092df60328b7c9737006c5cd4b3988b62ce2195c01f06552f1e31d871e89f313e45694bc58b8219e42f34bc3827e0ac41bc4bc18226156c5dfc04706612ef622785369777113c32b4bb98dca11f43764bb784120eaa5dac44f0b8e1acc32b4bb395a6233a5d8c44f09152ebe0c683d90c0d2eb616e88409757289c5674829909a20a25d4c10107492e9e33c865708b617925d2c12b06052e8e33a867700911e7e3cf804a971b116c2f54b7b8dee263a1e4c40f08220ebc1e447858f0a26345c682d116f5202e0af83008f370104405879a972f1bcc1814af98a8a260241ac749092e2be45604833845e074a3dfc833106a204a3c2c98f172e0b745ba8694846b08d402087850f7d2e8628b8720973f06341444b9d8c861c6a5cdc06f020602425c6cb71171a26125ccc16702ca0c025c6cb75171a242a5cbc70312152e5642a86d0972700e428b80de9723027c4674b8f8d22261a5c6c703131d1f3e28b871e8d2b2dc44c243458d261a5402587cf06892e2e22f868497131a6c3944b8783da0c025c2c3ed09bd2c861318b2097070fb426d4b818afe1d0a5bfc4b30de92df6090810102a905260a480f302652dee37e890a96f3190438d48418c761c6a3ffc8410ffe) (ReplayFast.packedGroup 6 0xcec4f94d3188a214da27ec62709f934be13e806d16b134b61df84009a5703d418340d381a6024a27ac4f517a534a638188029a4f2a5c28d4d258e2a0742691ca8f027e2c0a690c3b907a9347e07a853c9a03184c6804d1d8e0e200a68dcb99035d10ee07080df00da02f2203c439080e10ea68cc679079a195c24383c49a2f247c4a78be11291345614c8cb3052d3096088801f0022006a43ec33510fa30941754d1383da1972685c27d04f2043c6854d1184aa09e4687c32106460122686c2570b8a09f413c85e70bd2043c2348d0b841e0122684c26104c62132683c2d905b600ea682c51b007610d2681c22b06e201543624d0189ee2f4a67fc5c50bd533f625d84b91099199e2358113009110fe333843f0c9933ee0d1860499f30d5c39f4cf78d7a0d5439e4cf58ede28ea45ac8b500160024006884c99e7170c2e2884c8ea71d7c4b2875313bd1d7e3a3875f12cd18b612c85c704ae221c12982550822117c1da83bb0c06182c0d78b110c5a1a1a678c6050c060fbc0d5802e99af01e444e48b19162002c00680090fc515261508284892b12542a48cd6827b04f42a6859299df1bcc14a8299025a02da676c429003d018613e807316b1000e001806098ab000c62a4c41800631025fcc00317f11e8600187a0809f000c027489f8006227a026c003009900ae001802a9117000c445405180060142016c00300592d860018b60805f000c01748878006221a5e5c00317951a0e00186829747000c5d14b5980062d62507c003141d27b600189ec8093000c0244ceb8226041c1824ce98d162f4a673c5690e51339622d845299c7081c0c54ce1820a03da66fc1ff03dd3376088801a99b7006c13f41c985a2072266cc5c70c15321e643805899af158c2c84cd580ca16e2669c2c70535334604f80c2999f144c38c4ccd8c821c82665c5c70d6a31fa664c6b10e79331e09380b6998b157c2634cc38802138a652cca50361330610d83a8994b08a46524a95812a2a5265fc569099132f609f80c2997715a43964cb98abe132265bc5370912195a65ac6b70b061d0a36ec7430dba1cfa659c227036132c61f08c508fab212c3ea4caf95b2132a656c85b013e1f0c1454cab89da2b4a629c6330e310de662983789953216c5484ca784661b5e24b86d6994b088432c4ca384560dba650c1eb06be0c2264fc1f1060d3276346872a9937157439d4c998c621c7a64bc71d0e3218ec1714c9593ce2032649c7750c7e1c82648c1af0c15323e11081f086870d0c04d8286991b09f41c0827e99171f241444c8985be2842643c70510c52b8610f80668ad7157c57043dd8ad60f72642c5730e7d320e2af8c56990306841a7829a98ff07ac32c4c7d905631ee37d886298f3143463bc77714ad31d63c787da98e7181c35581ae957b073c0e9821b031521ce58b8abc800f16e438885b4800b08cc43e40038006001400388450e0221ca638c703108931be1f0882098db13b45844c6b94d62bf45714c698c0a182c31783fe98cf188c2f44c65869a1dbc39f4c638e022112630c6b30821317e094836698bb1f1c3c38ad298b7056c03285a502461cfa62cc12502ad315e3b48ae098ab19ec33c804898a70c2c13f4c5189962c742fb4c4f87c2186401985f7189b29ec2074375832a027c1f0861900662d9c4008805147e1e743e481c1018e0dd41454c4b8c7e10ea578c3e109ee00cc5b38af1081d101e1d9840698930c0c1008308988f0c4415d4c458302179a621c12500c931060c0867b0cf209e413e810f009122f645e800b001220e25f7c5c717dd30fe1628294982b206c3684b6b85a61e92585c76f17d922de09380b48d2f1dd460a44118de22daa030c00b001a00aa02dc06100b6104445b43dd8d2e0f745854c3d8eee28825fec729159e1a444e146998eee144c5fe433f867e1a643954c238b7e308a61dc6290e3d307e15c8c1e87d314141f44c2784ba309a61cc2b9027e0df2459c337116530de1f0840a980305c46004c35842e0702608c51710f12ca62f385eb0c72093253ccc1113011a7634e83df165229e2248c06109212bc63fd87e894c718bc531487f8a2e21fa1bbc0ad0a222bc2186c30d06ed30ce19b872c8283050429b4c318ce6179243ac8750cb930be25d825f0de930b619b8bc3861a2f0a07fc4ef092e2b8407f85969857173c37a47b18c3e2fd20a0c12b0a79012e0a0804b0f6130a60d6860a984f069c14a4c258f5e1f521f4c033081e0fa42084c238c4a298a610c1990bf1307e19b8c1d862222ce09f8378900722cc004800d0016200a57cc54b15f1046e08f811b018d306e005803e98331fb42054c17801620aa2a7c8150b25124e2a78492982b18cc5114c13891e165a608c925119e25fc3c1c4b30a221e0a607c71d0c72146a606c56b151629e2052c563099101ae03580a4981716fc51c83fb14193026528872a980f05940f74c058a2e2ff2601c967066a24e2600c3c70bd50f9e28783e697ff1a444ae4bfd8c721c625f6c2df17d92fee287843a97f30034004802c97ef170433d85ea97eb00cc2084bf38b7e18842f34bf1813e237a5f7c69f0c052fb6288871c97d7125c282859087d30ebc1f44be9892e1a343674783815a13720c8c19303221e0a249c4930b212f9e2f485e5041a06125f2cab504a12f8e056829686ff08cc1bf4be1832a))) (q (q (ReplayFast.packedGroup 6 0x38f635887429c771bd412b8259005d38e6378827c9c6f16fc31386049bc716fc6f14e3591fe237c4eb88a9136938ce016829c9c63097402641a183420a72717c36306ca0032713ce270c9938b61fd802e9c57302c30344fd8b7e13f2709c0b11c251d6e3ad89d89c5308743744e27878e10f41e24e258012003440b4e23816212dc271435186a2297412982bf069e000c14c4e218dd61b8c10482489c3f11446de4dfd801a002400588649b37094c1608dfc907f19946cd461d864e0552283c5070c3a20fc6f64e1d83a2073c102818a9c37094c1608cbc9c33337400d8e15808a042470a4e17865a011408581131c2b023c2da4e138b961724015418796b2006c02181869c2308140334e0f88f20ffa706c17d04f9382e0d683630529382635d86bd0005381e01e80de907f20fc3874e059396240448e8b11138129861ae87428b2b29842ca4e0384b2095c40b4e018436019a27ac69b09e937fe046827a9bfb069414c4dfb864e0c940244df98a7214dc078844b009137de377865f10ee301a6fac4b909761f426f9c2cf059a00ea6f8c2c104a6342a621c5bd188616ca6f6c7691bd937be0bb85e88f171a6c3c58ab89bdb08cc61c4deb82ea09e23ccc6050f32181a0f4c1e90015162e2c587429bd3182c302862507fd379e35e873c9bcb0c7c18e80489bc7189455148bb8dde282432c820f08be1a1a0c7c2a7031e2912333c8bb0ccd341e45d8d069a1722ec6854d1191763442682c8bb1a09343645d8d0c98ab22ec62a4c41917631023d0c8bb0f41002e45d800a801322ec004400d91760032341c8bb0d052e8e45d8ba290d722ec4354a9f91762a7a503c8bb140d283e45d8a0e807722ec01d4035917600d21e8c8bb07a1012645d80489bc3269c65d89de9bbf22ec5fc8009001a002c01786089bbb157c5354ddb808a006a60bc8bb001a305a59ec8bb0b06161459e4dd99176060462285e908d2342a6ebc9d9067625826eac92b032a26b26e9c23303821ed43eb80049ba30cec1434b658d22184c5b245b78b6e16ec231808e9b9f12dc05a4dcd8ee62d1a687c8bb1a1d372e089832c9b93083c1068280983722ec0068c1a989f22ec14c8607189e18126e3c483096614fc2a885371b8b041c6c34dc39b861d6c3ae89b09b8726cc3b089d4974b04c45d2448f86760cf44b28a0512990f7e1ef848f081d37063788607112e352611481ae94db1a446a48a6c9b7f0cec3984dbd8cba195c11281ee9b7702e409940299176002c004800d005136e632b865b0b9e36de11181ee9b6b044413d47538ea6276a6d9c701121536c6411878709de158c5354ccd832a18642fb4b1d85ba1dd466644cd87c213dc6898b1d0999114e23f83bb08a536be058829c9b5b05dc5d34dab8d7a1d0a6c3c1271b0d36a631086049b4f18943024da581e20c1a6cac1311b29368e1b28363100536860a885ba9b3f1ab439d4d9d825a01fa6cdcb170da1153e09f854e9b33143c6a04d978a1a136a6cac5711005364e22883fe989722ec31f84a70a26324c2d982df05ba00ec6258439076612ba6c8c45d08a9363e15082af11c9363609683669b1714fc29b810701ed3626021855a9b0f01d407b4d8591761cfc627873a9b070aa419a805c800722ec00480029b03261c6bfc7091225269657c89830a8e269220ec419083a11b26becd7d0a7e14dc08384630ab535f623b8459049535ee195853f0a6e041c233855a997b068414a42b1810a0ac465e4d79859a0c240b281b09aef161c6afc6b70e7534ce35c873c8f8308ac36140c38542139c04f8085027e27cc3e080c29a3322ec005800d00122112680c437087211841ea4c4f825a0f42605c22917f322ec5fc419189ee0642221c5cd088522461548d328d83188c60546bf8eaa357a30bc25f1121156645d81030091155e35f80570d810dd62ab80450ab106461538374804b00940c844f58c2e13d2616c68b1a01110e2218d18983f13dc6274c1d8eb2307a459c759116501763b28c1c809701740254c0b9846302a002c76300090ec63ac8c2c804f0ec40134b7589122dd25e5c6ef1795344e3098c6e99b31a6c3954b938b962e4a640c5cf1a250b1e3588cd8823b0b1c640406b823a01aa603c221180d350623f8d4099bf057c66f48b780ea22da6bac8bb0016002400687d09ae722ec0058009001a215a551caa31ae1331e03a8cc69ae322ec004800d0016221a52ec8bb14b92fe60058bf89adf263c4ef80a5134135b61678c109ad7003c0be8b58952b1eac3da80c7152a06fa6b4c1af0c0d359e13086f49acb0edc1264d638ac215142c84d618a222a120e1c0330572070a6afc563159d357612d835d0529356e2778a6a9ab313346abca1d14cd355612980ad05860a626a9c25316b234bc0078d149aa318cc50d4be98c3e2fa26a7c1710bd1001618880049a9b0b5c13e478183021e020b3c167035d322e64588249a97188c38f4a2582be061a2a8c4b3144906760ce8294846b154411a462b8d4e18aa6a4cadb0e61304e2b28c129a8f094c61f4d4589662cc2052c4e7014918461538611032a17d441287c914891ffe3ff885a9a871d642b08a8e9a830eec2004d3f896e1bd2654ca89195134f636386589a770b3c38f4d39812a290269bc36f02ca0c2269ac4b90de9027604e856d099127d625d89f4950700cc15c8a829a67) (ReplayFast.packedGroup 6 0x17142f08e731cf6002c07981310a762ce422581ed049a196431286350d8d39ee13082271cf3079c0b74e7386be0d840054e718e92396a331c9d10cc6275a4ddc8f5137226ec4968cd91cc72b6c5f04dd580b6375459b86391cad0a96152870e8dfb1bf44c649998e5a1cac2fe869113313976384893e9ca708ac11186588ef31de43744dd580260f4c12685c50bc2011422d8dd51ca304c4094853a9bab003c0058a5d01ee088c29e86f302dd36061b283630015244e08180f683e7010c0f945ff8c662f743818913121a243c48e8917121236c448a43858bfe27741c289de976b344c40d8ab6922b244c48689151a26242202dc013166e17142f0805b088a24665948e568ebb23dc4a3895d061a244a37ec70113b50ab6384891885273754479428d8966136a02dcb370bc2171402d805700aa004c007828d06e20db412e86fd1cae2ca41658045008e03dc29d855d0afa15c4244865703e605bc0c68293008a18e431d803d0c66003c3068bdd1cbe3984156827901222ed406e84e50eb92ed63bf875c855b2f7472f82ad09ca39843aec75d0e021d7e4c4878b130d1d7673189a28ea737ec15f82788dfb09742f085c500ae004c5da8625035609340b7804703e50e163ae89b6865f1bdc4ee42ad865e0e1406f8d6a851b2cdc2f085c500b6015c02a8013001e0ccc30685830ea214dc07b86f3096601140218103020a0404594824d04fe10a42168417084e189431e86350b6a122c3b386890d6e07cc0b7818d036a0a4c146835301be1bf44ed89d7136a23fc4b288df055a141a37ec4eb1ca61bf442181990bea36023a8c5830a751be61c683890dd117fe2ff8e7113b517fe3a38751136913c63af875280b7016c00984f10c7e18cc1e944f180b6004c37c86350c42093422d8c811ce617fc2ae857d09e11bf6156870e89e339dc2788e5513b625ec4d084f513a117fe02d86f91ce6004c31a824d08b6320402286210c6e17842e2826100ae003c199860d1ca214ec2ff82fb05e21a240b78e6f036a0d1c0c68e770dfa066472e84f09cef277473ac6f713bd39ce31a85830d5a39442ff46fd90ba39cc4ed86fd123539ce3af872a9cd7370c7354e718e9626ca278c4f1138d39be02b805504f209fc00d8b6b05860dba6f5c2d91bd52f764bd8bdd13ad39b616c82789cd726fc383891a9cd3277c4d08563136926664d68563133117f64ec899d0ac626c20bac5cb0de9016e72b817500260f1c59b86390bc209342fe8045008e116c2be85711902016a72ecab90bf225d462bc3e1133530b64e5895d135a266447b89c311ae1afc44dcbd51bd9016e2ae86390c7600f431185c500ae003c3068c2d1136139438b82ef00b625ec5eec9df134227444da89c91b62344a02dc60d0c72188c1778e5d00b50bbe733899c80b718e431d803d0c461714130846f00ae003c199860d038e315c0b782ef04f202447338e630e5a216c42e885f0fd62a244608b17102a016c26484c7012a28d414c80d7168604d405180a117ba0f841f18197157225d25eec623135a2f742cb4e6793b227144e68e650d362c7a62bc63b0c4618e4199860d031a06d41a38e611cc61cb442d885f151220542638c5707c21e2c4ba4c578c4625744d68987179e152c62b4e63936e25f44c889cb0a9631aa730c9d9138a1e2c4e64c2d84c2003c00d8e6104fe30b472f8e62985b25ec4eb89a113a2272461688de9cc71dfc19981c71cc61cb442d885d10c22a2458b87910992131c7328e67068e2d0c04f88d516b72d6c46c4e679b020f844b7895111d637b44664e65938a0f844bb4e6392fa27644e989cb185a2382730c26105de05bc0da8347051a354c1984e5f9cba27643a589b09cbb1d2472e489b80ae015472f836f1136281416f809101b9397e1a3877d0f4539763b089b69cb727643a689609cb31c0c384898e9caf244472ac6f71ca71c044c645fd9ca217842e2817504c2004c12685ff08b6320429d855705f617f40b74e518b8a09845bf46f99b86276c37c89be82eb098402b801306ba160c0ba8b370b8a18e42f086230c7606d40b7824d05f6116c29d4b379b862cda727c7630ec225626e1c6ff0e0226123bfc77f1b86233c27989829b87139c27688d48eff26544bf84ff11a1071e380897e82eb05d42f085c50b060d7413080570efe29940e3863d036a05bc17d853b09061cea0e3c5e10b8a0984009824d0c96116c29d82fb05e205bc0e382790c892d0e4918933126224bc55b892a8eff17842e28583069a0d7413080570e6a1dfc37a84b30bfe10a421386250c7a0f3c2da81b502de0bbc0f08049021209fc322c6450e0624464ed86478df6263a322c91b0dee24622ffc5e10b8a0984009824d08b6118429d848b05f6100c2ff816e82eb160c0ba82f1065614ea0bac5831c9e29943238645084e10a42d9817512211d9e6e189d713b61d9c4da49119686244448c417582ea09841958d7b0a761bbc17d8279038e05ba727c58300261cd419583d507a6118420b848a92231be44884425884a11841264c7198e2200a726c6ff00b1392e12a86590cea2e8c6d2cd0f1b493926096812706110cbe0228047065d391e0708bc7007934c625c8d309c8b060416882809c8720a440e4e418dde16fc26f84dd090a34b2712c00b1c4938fe37486e3043207f431b82488ebf1d7c4b1874d13b9)) (q (ReplayFast.packedGroup 6 0xfc3e887491d1a0cbe56d8cd885e332cc12d86f509723a24422802b143234a2173c64706ba0d347458d73116a003468c8d751836202400a8e8d04661d8c345866518290a9602d8b370bc207241b68eb50666183417388dd068e267c197855d070a23f47518c7d097200341e6853d0ae20bec17880f105f213ac73780490422090437e8e7714520a924cfc4b3122215f44bcc00d126b002463e491193ea3a8c29b48dd85ce3ad446e836e86db015c111821d1d0a2ce4323853d009e0bc407883cd06d923f600484810c8d23762eb825b10861bd2323c4bb1a3d0cbe4fa8ea30a6e12e463e42e79d6a0d7c1738583167a00340048c7a85cf0d7c75a89f51d463a2c63a41c98c8e0b9c59b85e10bae016c3068d95039218cc311863b0c720cbc759855d1d6a0dc402b8b391d0a0ccc16a86f71bf60f340278259191a022431b856f1d751d1e3808e7a8c6f397c20b872d10b621744608b1709ea2d0c3808989130e2f8447644f593a224dc4e48be111fd105e75489de865f3ad41b88e851d490b4e27184db0a2222da0e4c64500b62cdc17386471b2a345c75a837100ae2ce474282270456178419782d3039210a421383cf082e37ec2c68e830ded0726742821d044e178432582d103921bdc01a8dfb079a013c12c80891919105e2f08429082e0f2c5b084df04b201b464642d38aba191c75a8d9506e2015c59c805b1d0a08ac1738b370bc20ccc30686350c6e3a0437b82d30df21234128856f0a3a23743a389d113be26844e484f512f523764bc89c711fa24d44cf8c1f11b91d1e3a38e748def0a04489853c865f15742eb83330c421894313860b0e9e0ecc6ea83ff09b22954488832f0e5a217458b86f7139e25e447e89d5136619945f44d179d6a0dc474285d71d4920ae4a38d1711cd0e161c285711c4a0034004882b1a313656173834f0c8e3ad459b85e100b6395c311863b0c7206c474d8e971d5a3afc2ff85711b2a3b063818d189d7f0b2c50c825304f2354c750838701961e8a756c34f0afa34641a88eac9d2f188c31d81b1059618e42f085d70a76244c7508ebf0bfe1ddc51085151d2e0a643798ea49d7f12cc7524eb18d8a35c274ec00918eb346437b8c168eb731d44c8474f8eb6277c4ed874f13ad3a6e22d83b5049939c626e8e9d051933a63a982bf08b63a84489853a8c8f0b9c59b805b06aa175c421864693bb26c44d689af12563a3447946479d6a3a942c1800d00121d9c68c436d84220122173ce9b0aba3ad4173836d044e0da459b85e10666191c31986230c72277475f8eb119d2396e72d8e710ec6259a75fca19058a3a8428180cb14b21d14674898f13be26844eb897b139213a45864ce98e022f5263ac97d09d2268a5eac99112d2262c4bf898707c22d925bdc9d312fa27644d18ce91395277611383690ade2f5450c8eb28c8f1914173805b0c8e2cda3bdc6fb16f5191e2eb8eb506da3a1459183688a3b277428e86468dd3022c03f451d8dee2772147c4f106d20ccc2b78d5504a21dec3748503053e0b041478965136a276c47f88df0a0e275a281c2531a5e0a62147c36906660f1c306828f0582140c214841709bd140e28e850309be0f6437b8c749d373ad4173836d00ae2ce402d8e850a6d27764ee89cf12f2267c4e38cd907c22b6c5614e359c6a25ea63ac96312f226cc47e89d511ba00cc6f68c75081913e64e9866513b10b9e75a8b370bc2175c02d82e70aba160c39c857f1672297474d860b09f218cc31c88430dea14f403d8913115e01140828b291c5e09941408ebd85b63aee73d8eb78e023ada75cc93b1282247c49e894711ce06444644eb7931225fc4928969130e233c266898a908712e441ec4bb107721143b3c70110c513e61738b370bae1ce475a858314ba15fc74d860b0ae6094459c87370aba016c75b86f50a7a01ec0718913115e041427c826506c61c3e68c86f7167913e62eb84eb0bc20ccc3068b2306ce087402786e907960a043b386fd0c960a7c16b870f1cf620f4421883b0f5e2c5c0cc87fb16863ae44a084f911913ae61768b55062225544a8895d1a26258275bc4b9097631f275ac05516723942759cead1d63263c757c70912353ab63818db29d571c0449f4ea98e022642173c05b05ce3aa425c84bb1d0a01341b34ea98a7214dc0948b391d4f015c1b342e7966e17842eb805b06ca3a9437984b9097600b400c802b1d460a6429d891301ee01140828101049a2ca413f84290c7a03641734ea58dea14e429b807b1d45307e0ca8c1e9d472ce41da80509d43094c13e4e9f8afa00340048b609d3b02c41fb802e9d37105c74c466b8cd630ca74cc3b307fd3a5e03a80b69d2b274434d89c89c9f393c4b0876513610946213846104a13a4e5b0889e992318c46484e9189f62652747c02b1a2920ae3a3882a9d1b06544f54e8b8b0614dc744c4b909760142444c00d001222241ea475b8eb627743a489d49d070e34741491380de244a743c9d712ca1da44da4e85897212ec0274e83871616f272fce5f13be275c3aa89b497ab014c02b8bd509a61632740c21d045637ec1c384610dd139fe0228047065939f64ef89d70eae259273dc97b13a227244d089d711be133449b475b8e8e1d6a266c09f0999375626883fe97ab0d3c147877d0e3919ae5ea8c1c8cc719ac33189be80b7016c0098dd5166e) (ReplayFast.packedGroup 6 0x1543634bdf889e15c429b440b938625d45ef8c570815397629c853d0b062ce272dc6f3053a2fe472d802c99db1d0c676853a86ff233c476837f12a530de491892b124e125c61b4ba9820a2ea261bc923186e24ba72dc6f3034e0a72726c98712fe260c6ad89689c631bcc5d38e8495f7261c4928afb11d938a672e89049b4336844924dd59ae22e4c4434db980da00aa6d0c33512a536562a589ac83d303dc0f484890a75363632b82250cb934a66948691126622b44a54d29928e22b44974d1f801234640058e4c991b32340274d1784be38c2676c4831671327e49d833b123d32362e781e90cb12b064b3895515822562095c537025614f263ec9a1139229ac4bd4c7b866a24da0f1c99b135e078c5334c17852e0a5401581a700052bb619e8924825704ac4894869929a0cf449b46fd929a27244e889370d36278a1c6c94d066e25920f1c949066e257a02dc05b08ce078c72b838d09720ed41dc896303be2cdc2f08b3110d22bb460b86fc983f307c348868d1385307e4e2869b1399305e5d88d0f1d652bb65768048911315c4245486989722224434418984aa06225d8c223043a0842576c1110c963aca4e3c35904b6327a4bcc53f020e156a4b1c3b9076a12e432e8e5313c20bec29f813112f122261af8583001921a629f877985f21bd23a7c1e50cb91ce61b781df8262077a0c4c26103111be62c186b717610a362bf828c8c9709544e346459ca6079431ac6590cba113c363459d825a000a17bc2550b390af60f08c7c855b3acc128c2550de9078e02d8467166e175c2f082511ca60ab459481e2855b004c0e48b75026200320f1c2ad04a22cdc2eb8e530bc2016c23386450a56007c32b865d0c4a18d43638e8905ee078c0248555057919161568251166e175c729842d06e20a3c759442d96463aca213c5270cae1224363438b90d2250215ec64504a61672156c251166e175c2f0805b08ce0af40e48b2905590da65258dec85e30a3c1b382e58ede295a15ec5270e72195a156c251166e17842eb805b08ce072415685550092007c6768427057a12ec295865d03c631f215ece531d662c8c147836715da37ec1c582790502096400d42ad80b6094415681c989720722156c251166e175c72985e100b6119c00f8ced085a18f431a8369057a12ec29586570d6e0b9415683570016192a172c3651b02192a15ece5308ce0bc415683570ab6041c29f844f1d390ab619982e506ce363409180df12c60af415642f186ca1bd4178825d04be192e63d8c1686d30da4379859d977a156a1b4c6f51146096463e428f8dea228c12c804c8393004422881c884a32cdc2f085d700b6119c60f852502620e341e5888904a20a3c2ce85710aaa167c2cd800d0092088c10e82111d6629646fd83688b3b188c098858d05ee2c8c2ff428f8a4a15bc147451d8a3a16744d8875712b116763aa875912c114764db89d90ed2259a278c9910e122472147c55b0222044c7598b2305020b541b4425191122cdc1c683cb183e016c2f08467191a0944199860d051e1d3c28e428f8666183414784f10c890a3e098836905ee0dc42c6822b043a16743bc42518c8a016c59b838d08ce307c2b7855b02260444098857d001a0874115825114ba323444483cb0a4a1784140828f05a21be43254c8d91122cdc1c683b300b6307c2f085d708ce323432281310a4a2c941b482f706e237ec2c68223043a0844659c55500913236098857d14ba0034115860a91132cdc1c683cb0766004c0088c1f0262016c292855d0bc2175c233857f0ae61cdc39c85830dea38bc52e800d04a2099430588890ab6044408982811d7a395a63ac25704b22d8260fc05b071a004425c83b50391305672d8e7c8ea7262460a899089e31d4c278851c982b33644c34bbd8222044c13f42f780aa0bda59ec2c11d41275648a8916936727444bd89a11392344c4eb49199bf639121c6cb370bc2175c48c805a855b0ab44c6438b87160e342dd475384a61d4a4b1c5070df626cc4ea876912c5141e4c589830ed2254a15ec6fb1316260c47688cf12a60af4283491988ce2462576c7711b4128a61408eb2939f0b0c75049798912003249acdfb04f522261158e288a6314c44da875912c914c63a6874b12b10bde02b837085e3097412f80508393072429f41df80aa04a459c853e8393041c09480f680b7072444485d71ca6077c02d89cf026223f41788639079631f2178c9cf0262077c0e488890bae394c17b805b1d3625e4244800d05e224d217bc8890bae077c0e489cf0e7225e432c853105ee29f24e7c1df0392016c69889f51075271e687827e91bb1c0c48b488983be072402d832b1ca2191c44488dd12f21ce4244800d07a6014463e899f8c7e18bc36349798cae196c37782fb0a79237611589e1009d222629b853b0dde0bec32e42f18c662bb20efc1c903be175c729805b05e204c45ba800d054a18e4098897886db12cc74f42f18392077c2eb8e5300b634c4173883b09762ef400442e78252013425d8538854b3a6c152824c83bf072402d832b1ca2077c1738e890a6e2dd42448d21008e36e2173c32b1112003429e83d50dde0a960238dbc83bf08ac0ef8db88393016c59b85e103920db475a85d70c1a0a9431986230c7618e474d864705ce0bc437ec36f09d728147594385909a211440b8809002a)))) (q (q (ReplayFast.packedGroup 6 0x10b413286f703eb0b6c75b41539d0e3bb42ae82bd076a0ee465b8e5700b63bdc02b805302a6163459b83b5097218342f083cb0c4618ec1e68eb303ea16f41628e9c8b7b105c72f89fb10b623044158aaf0c6d07d616a8dfb0ded054e59b8ef700ae0ee41da84b9002600441e583cd011e054c2de8c1482a7015c047863b0ade157430686230eb63a9442d88c1136616f42ae8ea510b623042ab853d115e010c0fa8153045a06340d98e6116461c0c48a45bd8a7a1ddc4578ba902021c5c2de4ef78aba3bcc77a85ff0817102c59b45ff8afa1604006440b802618ec31181b10796397c2058d470bfd3bd624486c49de715c42ba800c9de309446d94e87857a12e459b8edd179f095475949c39256152c492440b87720ecc0098c91082e3a9442d885f102a2cdc30688c113ba0f1c1e5896b081627145e789871b2a2b8a47cc25506360b5477848dd8772004c30683cb0c460f3459885570eb606cc0248ee5183e077442d885d045a230458b822f040e26cc180825511ba1b4433289c311f224c40ca8e869de30c0410c83a298af17841e68de518ae01225d4cba9115d3bbe29889df136e1d944b342f385e606241084eed9cae3bae3198b369dc31ca434d8ee08f2f24943cb88ce9dd3343c1804ee7863a315a772c72d1dc22b3c28c4c5783ba315a771c8110b253b864af8a8f126132de25c8141196e36340064b7b922e1c244c5475b8eb62dea76fc7610029266e4e189d312ea266c4d78c1f1b6229fa76ec5d70de93b5e3b58b489d87197417e86f4970f09845c34d3d809e34f2195c26106553a9660f87289cf324c419d895e9baf03cc1844ced84c61bd25cacacf0d1a2e52616c4850912182a5d3c2610b9639e40d4800a96d707840b74b158dea2ae6130875094f7272c4e284af185926ee4e5890112fa268c49c89670322238215ec2bd1d65210e58a8a7b13651d460278051009a3ac228ccdd7126512be4ae833b125d10a60e389a088033b0c4c5419b8de61bbc0cd432b83da0c2217ac92d12b60cec4dd42bd9572095402d82f508ce12bc00f8d0f0bc218e41808a4304fe03d415e855885eb100421483d305ea188c72b42f59572095402d832b080210a41e985d716fe191c12680450bc22dac67685190a3618cc31d87171d7a2f6476b827d0dea032c4218a410ea20bd45d3816e99db100421483d30bc22ae402d832b0c8e095472b87170a2a2d620cdc00b033639e2200c401166d336e2998308996303cc2ba853a88032ae402d832b0c8e095430685d70bc2395c31986230c7618e45948a05008a118475e8ea508023b3c3be8a590dea1d4620b8bd909662f7476a8ed30e020cec4a94401940a2f6412a84010dea25ac76b884305ea05bc0c68ba7148202543a889c9134232c44bd475192d61c040e38987196225a217ac2f503ce33b43a88cda974f06d40b28ba7061214cc3a14edb8e02261a76bc96b0c8e320432e8863100e1f4400a88451072219417a854b0a7615746354ea58c8e32147678ea5080632142ab8889140a30543238255082e3b5476b8ed30676123c76cc70112a53b5e52082c51c7e305a76ac417183e2f54395870110b623044d94ed3924a1c0449b4ed19d0a07c2743c95f12ea270c4cd893107c23a1a73cce790015336e2c2800a96d7095418d8b6b19b53b3e64080511d9b195c6c686c68657095422d832b1a1e17841808a430c9603d42ac81e503c23a8a765ce3f016d229602b88a49d9327244df89d711fe259449b8ec78d221842762c2c913bd30de6dc8d14957307a459b48ef9cfe09e2205c7eb118227742058ac3157223bc732899c91df23043f58c371d2206541f088ee94a3253c4e589d91202259c15d8938854725344e489d711fe246c49b8869032a1a444f182a314a13a1e19d8b6299d33a7c4ef4bfd91c6241c5a8890295eb257c49889c3057623e21cecd8d196e2bd2164c94f139627644808967188e24e20f4ce570c72188c31985e10bae3a1c02d8b29003e07a402380450c723a6c00f85e11d8e3acc31c8e9b1d6a18ec01e86230c6617842eb860d05aa3b1413e812b096612ec00d82c9073a1c4406783a900ce086410d816f1d090e7616a8a87073a10ec71f80de85df145463b42c985aa09f452082c9012a032c6748c770aba397c20b8bdd12d60bbc0e387ff17f93b1e0228e7f1d663b1675a8ebd04fe12ec0954ebf84a60b1475086f502c62202748c9751d1a23aa743cb3700b6395c31986390bae007c74d85e11652011475a86f50c7612ec75f8eb297b3393c743496b97b225ac748897e9d87275c2a589b09b2b36544e44ebf808e011475e8e7f0ede0b5452b873d04fa2d640678ae107513af613f827905b6006a75ac6f30a7a05045934c858eda3212756c6f318e93aa63488b0e96a306545a84401851a2e042438400962b27244d089d7136a2c544bd4ea5896615bc29b42c198660b043944e9f89ea2b6c37e4e9d84a63a5e5f18d529d072fe4001829a9d0319945b44cd38cca1b424fdc9fb19a6252273ec4bb1cb5300e601894e9cef25344a1854b127d39d64a3833712b938fe0978e3e9cdf0cec49d4e3f824e14ea669cacf12952b0671f865887172b04587894d0716250a65bc44f196d315e11c821097ff00ac0168cd285832ffc4b042a584a60b0413c41e99d36093415286570cba3634022800f03d2) (q (ReplayFast.packedGroup 6 0x3d0a0f7c5c100ae113c43b865f0cae07bc0b58679002612a437c8b7f08053d5e0be804c90ef113c43b4f458e7e08ac7a24f55824604b406f493585a224d21d0c35506ae3462120c24107413d4e1f089f996a227e46664f5186c20134786c4bb1e1928a62e08a289e9f117429f4f4d8a4e0a144924f4b930e149c3cb4f498b82394c7a1c65919be17aa08cc11900953d06005800d00b1107e2bf841f1e811b764fd86368b3b25944da893713423d0c46f441f89663cdc20f8d9f0dba1abc2ce4f47928e2504535893c9e8312cc2bf8f371b3e1b743578f4114a13d161b28d189e8315fc09681291e8214fa7a1c13f19a13d0620f8aae9e7f15cc2aa814f0b713cf61af87a1009d3cee0f28f388cab1bbc07a86551a553ce632c86f106113cde2bf873a8e830d5c2c2874090f712e443d4f3586c239cc006800910c5336642d87c311211f763ee8cd89e6707946954f319bf60e82797c1ed02dd3aa64eb89651d52253263ac109021609ea5c1cb8318e919d633a8d9c96d709845b54cc38a7e04446614f2d84c20c1a795c22306052b3629b8acd0a753ca63e4828a9e4f003445e43a79bca0d241d34ad795ae33b2792c64710c5067612e819c9e47241461989069e4337947834f1f80a2115270fc0130b9a387a78ec5cd08a221da6cec44b190133861318ce11b3a002278dcda50896197278cc5cd08a228a45d481e89e2f03c429f4da584aa36940244f158dde14ac3a74f13857222ca788c4b301ea098c67080e7061216040f580088f43173c13087a09e1f32045c3844b1bc93c361318ce09e1709546878f069e13002460d4f0786060c040788f0690f7173443d4f0783ca0122512c44b08d907fe0ff8a2482430484080c10100c93c1605883ed005d20fe5878233107e2172781cdf11cfe0a92780c94b13c624ca77fc0550aea2cea77ec5c108a236246988efb8a7e041c62a4c3784a617ac13e85c30b8a30da77cc5df0cf2342a77bc5df0cf231546fd8635811a0a020d3cca50932069c31a441f89c6107c26e4c359bea2c4c3e847f199fa2c4c42644578f121fc422b449982ca32920c9c1931869115e206840f08ae1262778c25309662c8c2e185c50bb230dc71c405b8bba016a28cc72d0e52146434884ae9dd3307c3954e9d9d3a25ea75bc4550c8d3a764b4854b12dd367e2c18d9e9d0f0be4226853e9cc30d6c1ac800a9a57098c6954e238972362622883c50cae121c7664d21990207b40b7844f0cb208a4363463784aa03d431b89f49a1312e429c853701e2111c0244ce181ea27d462483030a7e2b840898cc388ba156a1f5c3eb00a132de18e8b9916d532ce379830898ff33ac2ad4c5784b634225d4c6a518fd2b862a98cb2955f35042714a51801a000c6614a29889e1a8c32b47bd9c4620aa11bc79f0f7a08da510c44d001927ee0238d8892f323cc4d78be1125520ae0fa84e28c6f14fc22e8d0f0653290c183822303e1093e105833083ef12cc29f80f503c2077401783f703d107d62e185c50055054e0a9846700b6080472b41e989720034079853e80b72cdc72b882b03d20ed425c81f502a6119c02d81f7190a25e20fbc15308ce07d42f0882b03d212e41da83b30796395c31b89fb0c76004c00885d700b6183429f81071b0e03dc024855b00aa014c0908ecd036207dc12787770b6e1c5c1d282070751093e60a824f04220c2c1948a1914a23a7c76a8701155e24fa4fdcd9709b6156c38b8111022628a248acaaf18052376379852d189122be02786c2914f260c24b8968905717842eb81f502a6119c72b863916523a6c00884b90a7e041c759875f9a1e095475e452791da065449243d78c9609540ff8ee887ab00bc01584e083eb054c2338e5703ea0806311862f07ad07d60a984671cae18dc0fa805b0402321429383d70c860f522d0c709120d149e100805b02a607d472b8c8508ce18dc31d83d48a4b1c2448743d58ab62f64021810d02261bda100c15308ce395c31b81f500b6397c2928d2107ae0f5432182008a4b395c0fa815308ce18dc72f805b0bae178431d8b290403004c3a285270b3615542b885a11de630540248ecd0aae08020face5703ea10b631c8b3683eb07d42be857f0ade395c45781530a4e14942ae846707ae175c2f086231dba3b3421645bd91da261c49281950ebd167e47d89c512660654730442d8c76188c306855b0222044c2168eb316460a0416a85bc885b105c306825b1d4a216c46084f50e063bc2205c9b5092e25ea132cde5060907d659b815308ce016c72b840b190a156c08981110b0a160c45785270a4a15741e3860d0bae178431186391dba2ca40088013001a36345e7842d12d6210c13281f50501102e59b88af1cae054c293855d08ce016c2eb86230c72167c45388a50cae102c126459f9cae18e431d86230bae22bc0a985270a4a1574233805b0c1a166c2aa85710aea167c2d0824d00923b3400680130eb6155c752885b118226cc46e82011d66296476a87011b4220aa100c23914420e9c0d982010459237631d8c5711b922be72b815308ce18de319863f07ad0af649e88eb12e6248c5a8895082a70af425c83b50a6e3bb415e83b5077232dc72b805b1d0e054c31b8b368def1dbc1d38ae10e7918de2c284b91cba00446708c85076a15fc2ae83b900260f1c30685e10796188c76e896b1086) (ReplayFast.packedGroup 6 0x6f449b8f61032a2d9c3b782d50e82295c46f873f0e76145419983a1090626d414284970be606ec3698661115e1bbc2ec853f122638e2457c4830bd605f44578e8b0a7e1bd441fc107164d06f61628253154a34540be8cff11de342a0a6c63b11fe18e44bd805b0c1a3dfc2e0896504661d9c49b819516a20a9c3e28b17147e06f40e08171006617ac46f866118aa2aec0a647678c760b1441f41ef8592395c59b863900b63bb44cd81ef11361d9c642876d0e761f04361847d09063a9c7b18f3f05aa31dc6fd8049159a1be40c185ad176e17aa44dce571ece1c446e347679cae18e47768948880b262444d896883df266c1648e57166e18ec31c805b0b8207bc52a8c850eda1cec35c86b7080a21ec3b383671df60a3c2f584bb1ead1d9e642833306e632243b88f87001600246fe8c1b1162201c3b0c3e1032a3ca20f7cb370b82266c1648e570c7207bc2598f671c3e1bd42888e3b051e12b42a841ef93360b2472b8b370c72016c7768f7d03de1ae435b840510f61d9c3a28e4f0ec21cfc1ab88bc8ecf0b247768b371336395c02d863b0ece273638089ba83df395c39d871303dd0bc6479892b188e25620f7c5c11cae18e402d873b0e8607bc3888f49080a3be443d86f304b2095c02782f093773de449f47678ede2a7c39f873b10f60d5c1aa86b7001600243b3499b8592395c59b863b0c723bb416282531de220fc4a4876d14221cec6a98d6b115e2c624a4cf7d14f226ec380889b93062ed44bf483f84a6016c2e08ef9164630dc25d84b90a3f05f474742c99cae2cdc31d8eed0c1a0b244cd851f13be20fc74f8e5f18f2305241fc51f13be3bb44eb86911cae2cdc31d88ff0c7225ec4c7899b00b6183416282530f063dac46f8d6b0bb2060c01985011a2a02c4422883f1cbe26d424b85f307b231344b2838d11363aa228fc99b09660b2472b8b370c7618e4776860d0a3e208620b8c1f1b6231e46cb8c1507b227344a4866510420664460885d10622db47ae494995ea25226d8ce5f183e273453c8eab0cca307c3808925114e2da253cc701131127364e688fb1266398c780451f9cae266c59b863b0c723bb416282530f063dac6b581831a2a02c441f851f082d20fe3c18253058a12cc63c850d1ce2385c70c827a8a3f395c59b8639137618347768e57166e18e431d82c9058a266c60f8f7d1cbe094c3c18d6b1a2a02c40158f6b0306176414184c500b6147c3808983127e26244768a79114e20fc019850512a617cc1ec8c4d84a60b1425984db078a1c44226844706a201246fd8c75074917ce62685f293370b2472b8b370c7618e4776860d1336275c4c789a112f6277c4e889b317ba13a41f088230f0e132c04a8db1126e3d845b382ef11bd36c616282530bfa34543a28f751ad5266e1648e57166e18e4776860d1336105c7be87491c45266e4cd8416987f025468a499b937617e47be874904a61c0476a893f131225fc19983370bfa0f8461f8953012a063463b84e518a120d66b58d148bf3105c2fc899b106a26ee3808968906b199460f8701130620d44bf45fd943229040c68333065e27aa2fcc96b133a17f473342c99cae2cdc31d863900b63bb430681a7067a0b2425489d7134225ec47f89df126e315434883e1032a21a42fc8f291b62237c0a6c14d13690cf62e084b31ece3bf414786f50a2238ec25684e28593395c7768b37034e18ec31c805b095219ec62a82c915c234c40a6833d1376380c16a8ef8867b395c31c805b095231540a681a70c760cf43a48f849f0f24843f88e4785aa2bc612b8d6a867b252c4ce88fb12ee399449988db032a0cf4794414d85b61454046814d1c8d0b2659b8eed1cae016c25485df18aa19e40d3863b0c72183472f8f8513b2268c4be8901136e24e4164849705aa37ec5788281011a23827c2ce57034e18e4711c70115da2f52254c5c10bd6388c0c1817d1b7a113c2548e851626013a254c6c709513e0e4608a7f12fd069e2e0863b00b60b141298b231df212ec25c85eb034e05f47c0c02b14313dae1628f6a9b03094c1628d81148230fc60b815d0152354a7bfc76f0e7e1cec35b83a09efb1c044c54f7b93061d844c54f4180123d027bcc98b11da24946238952954b1dbc5524f778ac619aa794cb67013e0aac79488049eeb14543d144f789d213dc4674f7382a2145406f843b025a0e927b8c15d00592a361f08a8c9edf094c1a88c169ecf12cc7b384dc9edb0b1445182531d7e1bd468a85cd1b71078e0f1869b07153dae3c18d529ed3254c49f8969124a27e44764aed95da24fa52ac50d096629547b3c4db1a8237124bac9750d3625f27b2c9890d3626427b1c055008a154c2228acc9ec325344bd88ff12ca3d4c49b4f5f92a625a44928f5311d9371e39d8dc70e7d1d0636187409b8f371c3e04dc58a6e371429f4b7386222b445b987249ebb251c4a589490d163d6e4a588e715a224ea2d0c5a112a526be4e2896112662d4447d48d9935e04fc46c4b3d83022cf2457c4bb09723a244574ea780aa3a9a7acc0550022113407b853e96ab082c082804895eb2d5457a4f43890e120c1e280508d87015402986c28ee31dc467c4efb98aa19442aa8efa97771adc5dd4efb81da14ea6e3c4871b8d2b1603a8ac50a7e117429c4e1f9a6227ec5bfc4511a623bec70f46f98de2176413c44a98b82))) (q (q (ReplayFast.packedGroup 6 0xa47598b051a1b1ddc5194cef88be17925d9c98712fe2644467892515da25a4476852707c23ca2582c14d166e3acc01482d518da07bc5828e5f176627244c789b51342275c4ef8e690baa139c3948b0d10b625ec5448d6f012a343449b8a2304a633bc5204d0d931e26d42738ad31822237a5d9c14d166e00a47598b050e0228c616a81ef1cbe31b44c3898312fe26444c585630d221ca442d8a8916fe25a45d98ed31446094c6b6877f099202545188cef9a2a333e1c3818105492ece608897f0efe2eca636c17d1a192dfe34886131f052c160a680291287286c759439188ce17920f7c76f0e3501d61c881d080532cdc0a68029128625344e489a112ca3acc0f789df00ea175460a8b0f10b61f0c5aa8b05126d2d5651e8b5111be23fc28a8a2a80eb25944d089c90ee601d45db81f312f600d449b88df10ea064447f41e38a2a078a4a1c029029a3acc4a18b05858a094c5db884315ea1c7c5a585ab0a71250e59b80291d6607bc4a18c150e02105c71189871376291e2898a48928705343b98075176e07cc01a88751d7225065db803510ea1c044c38f5f12fd21d60c082d91a1a074c0e7823d036d07ce28a82db0e4107be0a68c850eda1cec5db822b03de07cc1b348438a2a34ea080c5b9020214ea0f7c14d0eda1c642898c850e7608ac0f783670b823bec2f285e71d3636d23c0c5c10ce617942f38e9b10e9078e170872080eb1dcc6674029966e00a44a689c9131e26d44d0896509ce01d477789df1cd20e346198a8d10b625ec3e18a89098e0f8c1f2878103c624da3c0c029136a01d44e489a113be3bbc4c784e7071a2a344bd8eb3166e0b141298d6d15ea1ab65a58b5483c722fc455888318da2c1446f829f182101d675980291392268459b814d03c62f6435687811ec20b14129851f0dde17042e185c519de211403a8d148f0327244eb897b0c2626d424b898f1342139c59b814d03020b644a089d11366210c34588c1078e20c42f686610d9d1ab65ec89d7136a263c4d084e712ca25346b589370d5a00c619a813f013e0aa451e87c70f861eb43eb80c71bda0df401888ff045e1e024a0c5c116fd1ab662688de83c7280c3b586af0d5a3d140f98d1880533b6c014896b148e3bbc0f18e19127e250c73b8941129e24f44a5856318d5078e7598a47005225ac59b814d1c0638644a18941129e158c0f18a1d1e8d38660148a470e02385e777896b130625fc4a9899112d20cdc5464e038b8219cc2f285e71d36060c0be8dbc8a3f094c5918dd9097612e428f8a0c948f1c045234d2796ba1dac6934a4780522cdc0a68eb3148e2edc3b5898b080a170459184bb0972218c549c17d1419291e4c189530eca24fc0a6805d148e0b6c54985c113762dfe0c08dd9188a2834379867b16fd372e6c68db599be1972523c93f00ba25fc4b483e1080a262c7b4876b05c21c6a014c14d00523acc3808a4696ab2d5429c4a47948e145c5424a479dde26444bf8983127e254c19b8a6710be20542b1877f00ba233c162825315ea04fc5a58a470b2500a60148eaa989b0b6c608402980522cdc0a68c4d1d6635ae1628253182235ac5a58af519de36c62e08b229afb35f43778ab5049611f46d1cea70e85313659b80290e022322593c2c9029a04a46778b4b0de2096459380450086041c3428c4d0a6d33be29c853f13f611742ad8dcb0d0a044413d86f104b2313675185e48253015436187430252077c29c853f13f6117434284550b861792623c12302b123264c5886d00ba0b84608405d9b4224944a988cf05520172061c5c11c3e0a3a014cb37029a280c5ae876b0d5e1ab428b873f0666311c49f8943128224ec01488c906ca07cc48f80c31209311e3b5873f14061ab40a68c47176e1c0c6d14c478ed61cfc199814d0e360a7c380805c83e71dac39f814d0e36280c35686af15262d340da8c470dde1bcc25d84b9009a05f450781f302dd311e09481df0a7214fc22e84550b861bd413585e880bb260c4bf8953124a233c02e8c1d949628f260dc4b30a1a13746cb876d1b0921be3bb851510dd2ede162871a947b0aa451e4bb5813e065462845b1848e07440e9815d036e08a411386eb0b620ea25b2c9bb130d2d5629f89fb08ba372c6da855a954b254c6d08aa512492abe259850f14a204a40968aaf0a7d2aee55d893e969701bc13d827d1cfe2d5258cc20b0091078e77781e295eb094c25d84b919de3dc45ac406f80de040c00d4acd85c21c7a55dc98f1322368447688cf12a63d345258c1c954b0aa402e4a79931e2644476897f119e3ddc4a94a5788d6118c376499b9736035a4a4ce6918f9244e0588d1491df25ac4778913121a1c244bf4913961a0f842b18b65066e2562477c9690e1224223acc99113061d644a947078e0e2d2a45ec9ab136e23cc4958ec712b122be31d82c503762c8a0a6c14d11433b6c4e4489b866634e2436c9530ec63de22a4c86d0a9105360a68eb28f831ddc28a815105be16dc02a843a80b3002402c47418fee130a369c4b30a7214dc6a082d28bab275c34889de847311ac343422d847208b2164c5c5114107be39f873b1d4e1f020decc1f0d16274a0ddc5d90baa30da0a6ce571dda183459b805b0c7218ec16481ef129a275c4c7897b11fe053444d89d1134226cc34584e907c2208c41288c10f0e1f2441884cb012a) (ReplayFast.packedGroup 6 0x18cc4ad899711ea24b47a98970825f00a42c18585024a1dac5a6855d1ab61dfc38089a112ca23fc49b88df18ba2d42092c12500062fe450c412586c6370206dcf611341021e72c890b0a3e254c4c880290aba1d64619885b131e021c3be898b0d2a2dfc4b48639176e2aec02e40878eb2260c0148b71130a18cc2a885c11c0619cc51485e50bce31142c683cf079605f40c18a79025e0494026804905b6145c04380da8aa318cc4c787591306207c162871f1c2e304453c8551030210ac7818b44903f263c4a989910aba1d64619885b0f8601744928b5111da2ac470b451f8a3e263a30dc2290e79183e307861b10362b9228fc0290b0a160c6d6855d1c321bfc4c2881f0b82147c4c5897f10da387c31d818112d625a44538e4d0bd20f843098801078e306240fc98b12a60c443b28983080a262457a88c90d160d8c70d8d4711da0dfc0c68615103e1f5a28fc2c51b621d9c28f8c110bad387e4c5805d10da145c5244e1992fe1dac6e08b4d06c601746ad8f5e9c2b0b7432187209c1b169c21d4deb8d22184c53f4ddd8a26129c58e803b080d374e712874d1ae5266611e899880d31bac03486e49b8f1c044a64d3386aa34ca649c2df0a2e324a6d6c009001a36b26e0c76b0d5e1cf2558c5170072190c23d858d025e04945584db58012003400588069b5f0b844204dad8016218a6d3c68b1311356e31f851716b92bd66b688c8892312442cb49998c821b923b2c9530eca260a298c72713310e2e298838a958319cc56045d789662bd215fc00f057d06ee2eb81ba9573098c55c436d8b020db224ac7550929338630a8e8c837b1b2c0de4c6b84be36ba5b9c6b10eda1cec2b985c70af21cf40988a5d0c1635c4111865f1ca6117c22940179ab6005a592c76316e52a363938ee4915f03d4670438b8e4e0e2a2a4cb25115d0a86150854889df13bc546466b8e9619aa560c5c1158130361538dd2922713ec63543e587ca303215fc25f122506ee2df81ba846f0afc7b7405f80be08da55cc6f115710ca612a8328996f098465b4d1f801a347a45dc1ed117536660888e1497d31d545f44c4b8eea312a24ac4e70929363e2ba8efa91f30d2447c43eb9d120faa1ebc04707ad0b9e09882e69afb12e473e42b189fe0ac26b5c0131b81358e3a58d629a7713a45354ce98d723cf23b8c57b0ee106f62f781bc8f7b1bbc3de482b8dde20aa47ec8fd13e907260e48d3099cb095c6f54cd78b7e369a60dc5c51b592ff62778ddc922b0ba448a4b918ade306a5c5c6ef1c612e0e12b8e0c89af135c66b4b65876a3392333c20f0ccd2d8e2b18b88945319cc51443b192de254448483b111992c9e37784b914192aee16d8b7f182225a2557c7091219295626e8d9909c525de38488c4905f25fc4a988cf147a2492410c50f09ba3c1426d475d9c5224545b6885b10c21f0c3c8875d0dfa1c245fe46fd92a6242c6c78f4c829b144438f41038e0a2702061cb9112fd00a60a68b37005212cc0618d970a1a306c51b83d90e321c7c26e87450ee60a7c04a8eb3058a0b6408185c114aa2e0c37a41039d8a307c0818b6d10b61f0c4138ed28207251c49d894b123e239c19d81950c2a2d8a061c0c302060f1616a8eb2867b260c3a589908207030c01484b3166e053475982c51a0e0cf438a84dd09b6040c3be8d7d1ece37145fd8b8307e229f459c410381860cf438a87451d66341c1628029166e05343b58103078a25344b289df0dfa2b7459343c581860cf43b58eb305b20b6c16283c4820712cc70f810289ab2aec4c1433d81863acc16c82c50052053438c850f09aa2f64410833d105e272447d8ce8905f3acc26a8bd901860b64162870116c90cf606182c5005212cc19e8b3690431cec6e3873f1aee1ae455744d580522cdc0a687190a1e030c75982d9058a380c0b08eef09aa2724356c97b19d2186447f44d5829a3acc06182c500521c640b082d905b60f1614f8edb073725dc3808aba82c31cec39f8d9f0d5e2aba081c4b309ba170433986f50bce01dc0b083d4818700a42598b37029a1c7c556871b0a2200d43a28eb318da030c3568775105e105c41089c913ae25ec4e886131a76094c1cd85fd1ed6244c26a802b030607d408185e517160f1269dcd3b19d1208676d882f104225de3808982905f00a459b814d0e361ab43ba80c31d662ab42598db1067b387c369801f067920860618029166e053438d86ad0eea3acc636871f0a222ab401a84e50966105c60f882104a60e6c68a88fb1226135401581f51efa1c0441741039d360f346fd804904f6040c088853a905f233c4b4898911da229c3328ab7106220bc3f588291c4e2fd21cdc181054a0e6c0e948218e361dd438f8511155a00d469d882111f725dc30c861311f525de4bb861511d534ee636818103a6073c11d81b6906725a44c58989124a125c3098e808d5b030c7598029166e053438d87450e3e1444556803509661df47018833129a25944ef8e95161e216c3e18b2704a61ab2593c9c910ea2c1649b8b5111fd20ce0a68b3700522ab475980c30e361df470187450e3e144401a87dd8e02154649f89871306254c467899113123d941888337161e04fc3ee886105721e44476837b095b060441940c39d6600a459b814d0e3e144438d84b30ede1dac59385c11b62030c70f86f5095a38ec2a84029829a)) (q (ReplayFast.packedGroup 6 0xb1412a89bf166230bc68a84b9005504960d38eef1d661df4092853112c629ec27c82931306254c4c5898911da263c2b186650c2a08cc5ca44f992ce277c4ec89d31272240427c81bd10371854670881b15a10a4e3be853112c623244ac892b06762254149496385b22522464c563151a216c544853111912526607871a9193158c3bf8ed311922b4c4dd88ca8a631df416d894917ba1c044c38405131504965db860d0c7204920d3ceef0e1a005c75982550b82069c2988633145202843398ba90bce05f40c18a791e16343c024896306de2e9402684bb011622ba53cc3cf08960f34233864710ae20e44268817100e1f4419d84ee8a633acc386801704aa265c41e4293936e0a4c46a8cad0a6128c6380896493570b6c4d544438b8219e42258d8d1d9a0e7421384430a7e03d476749bf8c760b646ec49bb89ce158c57f870111bd26ae12a8d0f1a2209ec0c1808d0091252631c8ba09193139c3be8d950a9625942ea8e691192216c5448cab1292237c31c82db174120f653e85f91079265e2e0825502fa07b4690867b0cf236920d3c5c1058a36c461785f90bae069c319867318da311474741a78efa069c54b47398e7217b236bc6130dad25064b58d6d0efd245e5fc800d000622d462b8b32921f31240f8490d84b60a52484c9371ada25ea477c5631b7d23264ef8e691b7d22a61f088a89143029c0fa40a18c66028244ec98f0cc219944c485c10d262eec30e881f1b59153676b876b1b3e18746d685850e7d04ee2a6813b0b25222e12d8aca90db1a2c24b8d130c262bda349c69304c603d4650481f81e60cac3e7405986be39cc1b0800d00b11f3e02985850d2a3d423cac35f06c235ca3acc5170c862b3234ac45103d11a4e35c81eb19d21734228865e8c3b0d7c79a461b93f608e214bc25b052e35e414e45f98b9a34d22a8c63f0f9d0e8602980f30a7214fc22e8bc113f6156c1838111115e0d5422a801303e10d5622881ed00990ce628986390e410b0616a8777187a094c1a882950b4a330474140db81b6021a12fc2a71489036e7598b371142097c01485730aba036c60a82c110b62a244608339058a071c1aa851f1a760e8228fc70112f511d674d8ecc86ab25fc4c58deb12d10ce606d80290aba097c2b98c150582216c3e1833906aa0e821f1c63b18890d5660a82c110b62a243e18d3b0e023b4c4b2897b0c722d5219cc98f105e26ec28a829b8c7628aa06dc0290ae21dcc31981f3176e0a6c4a0803510ea036a14dc7730a26129c3908d07080d097e0148573082d071e2898878832f1bfc4ad412f830231b40cb4017802e04bc4ed419783a6073c10d81b6825f005c72a40a18b8230c200bc0a1002d028e44d872c81432284759808705360a4472f80290aba028405189b513be275c2ea872910b62a244608d6f012a290450c8333031a29b42fa89bf0c2a097c66788fe81471c0434a812f1461028614d82911cbe00a42ae81c71342263c4da8883117e277c4eb85d5126e21a4273872909de0f9442d897b151223046b78ad3098e028c05088df07c6065c55885f50c2a23fa0e3c1c705360a4459b87011cbe260c4c8898b124a28c454d863910b62dfc4b4429b805215742c1858505220ce416a81ef05ca0a6c1aa83a18e0226821aac60d09ca1dbc59b88410c721c041d0893711fe31f44bd873d032a20041f0868918410ce63b782d506a6351c30d8e8285371dbc17282d51b5a263c4c583550e7a1ae410f840507520e8c28b861c8523354459b425f976e04be3068639034e04962fc8bdc802f005c45040a58e02272200bc017010f371c49f40178052157472c8087024a005c452851d16be04bc052890d134625544ce8d4718661a440c6885b118217d4306877d176d02960148017114a2d7c092851d0aba0ce4052825f1a8e29040d8800f05222274065877d14b1097e48e890f120e238c19b8f2311de39ac4308d6d0f2237b446240a5824a005c01488a516be0ce428e855d059a02946a38a41031a025412f89b712b20cdc6198a6d10b626ac5448bc709ca132212fc0950a3a157427384c91512216c16081c58e02277a052c8a516be0b340ce855d123a243c48383371e4613bc273885b10be242454488151562190c05284c7118a02541ec813f05360a5c2cb818d0de2097c2468a6d11162cd41e58435038a17a219cc51d122e25844d889d914820cdc533809510b62a24052412f9cb2021c0928017005215743be8eb3025e147c16d8517085a1c8209cc2d9173900c65698ad91479005e01485850b0604942ae80170e0226844da891b1a32275c27382c506c6309c70d8d4714823a1447f818d012a18542648801033227ac4e880219b623db200bcbd90e0226844da88bf1156259448d8d1913ae24dc2738213002e23fc0188c7d12f620044028a8907c2125c30987ed0f92204458f840f0b2e28f4349802102721e52018c9b51342139c4eb86431492145c59b803111bd005e30a823316a20a9c3e287c70f8628fc0cc87870fae11d400b83390f2904960148125114a2d7c7778eb30aa2290404a8701134226d44ef838d1aae35ba2a8ceef0aba04bc28f8ab10e02277c4b2893711fe29bc56e8b508a3f24547778701134226d44ef84ef12f504be3bf87011342277c4b289371612237a092c0290b0a160c75981250e0a04bc3b58b4d1a4e) (ReplayFast.packedGroup 6 0x191c2be84d308aa01fc0228092929314744048839002a205c42b87d100a2013c02687e3100e294409f84970aba24262cb8a5f171122f607a84b307ca02c41ac807f0606043c04942b19206248449582b1118d18de31b84af0c6e2e2473c489d95c63a444b9486d92ba23a44af881b832a1e2a3ffc4b309b613741dd8783916e14fa0e2c01709663acc12a88a314fa1bd42fc8c871e2203d424080e70b021e0c0048ca303d634ac68783210896071432d478386b20d6c68f420b84160072386c4b309b6350429b46f784c602c41ac835b17f20a622acc20f06610f9612d8783015a0b3c5f1857d1cc234521d6c02b005a0a62052c51109661e0c0568d450afa34b426f402387520e8c0858154802f10a459b80a51d6635440528eb305aa1c3400b8255063609ec50281830962008c3b782e5069a1bdc06789488047029475982d50e1a005c12a831b04f628140c1817d0962397c2ac832900de008c4c38983131626244768405132218546b685630a4e1e2a011c0a50e1a005c75984b1140a05f40c182d504aa0c6c13d8559065203d403787011cbe27244c789b51106277c73488bf13ae274447f884509ce2c341f287ff0c2a0eb448480230f15156618d825508863c1c024855906960d24088881b107b34643808dac9037113c744853c8fff1ffc5c446a59d82200a221c6a508851d9e0788c548887170433c844b08863a24766474785be3042352c6791b390c7e2e0834704b60b2c2fc8c2f0fb20a540158b991e1e0c7c62a40a5814a10a2351c1811cd919d63b58b4c89f313e44e5427784ee0c1a32ac9ad117a26c217ac9b9137a270447a861505e918de60f87308a9b1c1402c442584aa173c0f684251c961a8c00580f3060e19d4687448181ea1bbc32a81cb0a7d11967778728884f0d6c0578a40884b1a940f58e4a814b029459b439d9d92277a0e5c44b1a1d071634382391401049625c8451073a36246c684271af502ee61785f9005a3e02052c70d002e3acc12a8125014a18cc2a68ed70ed6349c6cf80bb038a170c2e281cf0012072a0e7c5851ea1072e2e285c318c5071612a86f5119212e40d385db009211540be800b177a03c42c2853a834f19f453940bb8ed618cc5ae85f901421a842128ac0814b049438680171d662f640d381c5014a1bbc2e185c50176072c31c863b080a128c2408bd90946171437782551c7209e404483210c6e15743a340bb838a1c3400b8eb3024a069c5ec81810176261c4a9898b1312249444e88ed0d16206a0e5c5c50b861bbc38680171d662f640e781cb08ca120616d8273008e27ec32389f509021152232c5c50b861bbc386801704aa38e413c8d110e3e0224190851b0c6e0f3c5a985ed08ca34120e5c0f504aa39b416c8841064218dc2c185850e6e002418482190442072a0e7c5c50b86006401684a305b2073a05dc0a50b8a1bbc0e2870d002e3acc09281a717b2060425180bb1261128e2e285c319e600544048845007e215c25187d08177139c0c1870d002e095407a8637065215742c2827700fe025405d84c9189a20040cc8701136502960e2870d002e3acc09281a717b209544df86f50976147c0be85d70c72016c67f8661014a1012298c0450a6102965ec8931014a1c044eb897b10da27422ebc5e70bd211a43af853180861a1228fc4bb097200544048cfd108a00fc61a885709471a2c332881a838b1c3400b8eb3024a069c12a82c506ba357452081c50b8617140fa8db901ea0f5c6478308838b3acc3868017024a0d745208095058a35740c68941034e2f6412a89bf166230bc14984b90bae3dc46c08c6d1ada160c306805b14c230dc3448661038a128c202c987131610144c741c5935a07144ac44a3814a07144b0895f10da25420e2c5f5104623043c38831099639941f08ad111d5069e12a85c10d2626fc0d381b5038a0b9e2e0825502fa3cba0e2c2551079069e2e082c50ece31b414941258e1a005c75982551dde069c09286330a6207143bf84a30a3e1bbc2e185c5139e03d41398c490cfe060c4fd832105ce2ec447e49cf8b8a170c67988170fc6211441c88570ac6218c4ddc54b15fd09ce12a863701ea2d5c194827300fd147e12a88c90a3e004c0be8a0f008a2ef419180f11b4a290c0f3836f00aa1154728451f9192147c2ed48c98086060c50745db9a1e012407883288947071475981a7024a18cc386801718da258c023851f0dde170c38f851b11920f3c25181811a0a2d4c31b802e8a3f19f42f285db0a3d258e12a8d0f1a2209ec0c1806f0651176e33e85da838b3acc0d381250a6218cc386801705b626ac636867d038a261c4c18953132226244928a9110b6230428f85ed03023134293896907c2293228fc45b079a119c79241c5838a049438680171d6618cc16d81a70a623bbc12a871f189a13944b1851f12631c044da451f8ac624c405285630a3e257c474869b12a1147e19d84ef0a3d24c6498892f11ca248c34dc69b0c322f4a4b1c633030221d40688d4c8bb7179422d83cd08ce191c63145318c661c3400b8255058a31b438f82930dde170c298851b119206040c185db0076345466381f5065218dc6878b53094610d2464cd11114319f41e78b448a6318cc1628c6d0526170c37782550a6206044508d148a6326ac33e8633058a31b44e78b450112119c44f89108527))))) (q (q (q (ReplayFast.packedGroup 6 0x105c01082b1095e005c0498eb304ee12cc12a86f51dde0cbc26a81630aba0ec442d885f118220540cb847507c9058e00b84b315ae09dc12a86f50da60af44fd83c30ba2058c0b68b591b4a1c5438b846b08c61bb4371821f04910f0e1e183bf05a50f961f2897089ab0cbc2e185c50b3e15741d8885b10be230440a84d512ba24844a888e90c3221b226ac4d508eb184428e8987131223b423a89248c2326b4479861912f11476187854b0a3a164c09f88d911ae11d4463459f8b8a170c00b86dd005e20aa26ac80709aa157436e432f9392259447f897b1d2a274449b861915ca0cec19742b1802e00841588b368397072c32d451d91ca348c46144d592de3a7449188cd061e348a257c0171d66008428882db1dd61c7a1f2c97312ea23ac308892284ef12cc12a86f507ca0b1415f8d5302c60eb42e18ebf03fe01bc13b44918b86171443144758c322f8221cc0b3000510de5b080b517090b4e25982d30a7d024e0498b3688470984615429d859a26f41b682cd137a0a72049c0170126143c5248eb287633b84257872c86d312cc26d84dd0ffe0fc445b430f85e225a427f88cc85e313ec28288ce857b12cc26d84dd1a821e0a158c4b30b8202843398e9b17523b0c29f853d0bfe007a151c9311305024e01080170126190428c803510ea3aca09ec54b12c9040e49b80b18e06240a049c4b304b60b346a289bd0b8617141d680f50162185c03f835b0dee23f42be8cc28043024c010813d02060a8c32a82b1129e300c4e5896713b224e448088e106d22d42158c13d00420a8c08180930052157428e873110b621843e1879108460c3c1d842a3827a0084049851d1d8a04f40108017012600a42ae851d0e62216c3e184230546143c31c8490855f10e421b846104950a8e01080930a3a00a42ae873110b61f0c09e82bd138a040c42e8b17054621843c883b10d220abc14f82b10922016c26a82f10cc212a423a42b1812604f4081851d00521574010873110c21e441d882af053e1a4442d87c3057a271400b885d162e0a8c2be84b309a213541788661056211d63808e9e8563271445185c108ea0ac2178cf5b0d9e125c17889b489231df438c43b1935a257473a88f71bda235a157c103002e024c010813d0a3a00a42ae873110b61f0c42e8b1705462bc44e284b30d220abc02d877d0e3a134415889cd1d3d0ac62e0887b09521bd43f8866104b23d6c01f8b5110ad0abe3be871a854714745bd82af1afe1a443ae410385460ac42788991189a040a158c2a3002e144409e8021012600a42ae851d0e62216c3e182b11cd60b6c38f83b1084726bc4a543b18e6221843c8885b0f8612cc211830f8d220c3c24887050761124657689850a4e29b2211c95d1cea23dc4978947054e08cc413837d012a04d426f842301bd0ec64ad892d16a223d2187c93b11ce2514308891e85630a8c3be8c04854704f401080930a3a3b1400b851105461df454342a38042024c09e851d00521574398885b0f860af442f881516f60ec41578ae30a960a8a157c98715da1bf209ec021012600a42ae851d002e12cc157850f0c8629242cf8b7b09e21cc442d88610f561f0c4608791076204f459a82b1053e1c7a09ec0930042005c157850f1492167c27880290b0215f42ae8aad053e04f2158c30f1afe219c1ec84df012a0ac414388271cdd04f61d8851d0e6221843c8885f102a216c5bd813d061f2bb44a988cf12162f0c49f413d827a13fc4bb413d8f8628d4384888d120a241c4628803120620d409e813f04260d0c18784908e6334a43984835920a22cc462473194de327c398459f8c861466170814c855f00841578035166e0de60428eb2855f1df46d78b36837b254c46782a91249021631d82d9025d008600b877d0042143c5004021837a024c014855d002e28a428884d300422cdc0428253058a20d2010c017037a12cc0108eb2837b1df45268b36810b271428e8379139626444b389b713b22404470897d123a06f4019813f09fe021465388370f3a0abc06443798b420de41d8c52513050de628e8b7b06f2261c4c488cf114e25a409f850512110de660f89c50a3a3a9442e8861162e1e441bc83b10e12329c4714379927a329c47341c5945a297452040938a3a005c25981c506f21394288850f082e2cdc049895f1d66095416486f509461b742ae851910b6217442f88c1162e20544e284f5168621b44ee8417138a13d45a1859f16b6227409f89871312229c48449c591f6271447b861f12e522762cf84f50a96227236ec01709661b74369495f966e1df442082d91d6525260f883048127096c00b83790a1e1444272877d038a12cc6a285c30b8a252407a80b100fe293468a82c512be04440494a4d859a21021bcc379166d22de45b86378a7e364429c4379945207143be851d002e12cc38c871d0c1a18e431d829f082e29342ae863710b6217443088c1162e1e4427a89dd168621b419d8eb304aa0b2454386f516b6170c2ec8e41027e36e41bc4a4d802e1c6402d86390966136c26e870d1a8227ec29f80f101ea22dc02481f5150e11ac37a826113d928a63be8a0194b23aca4e9c5ff0ba1273e037830291170cec4dc429d8afa16042698bf9111505a65e581690539270621b83b91a010db62be858100160db24dec25b06b232f24dcc32f1585257e07a84b313ea) (q (ReplayFast.packedGroup 6 0x2cda048cc1f153101d600b8023182a024403a8145024a03cc78680b9026616b465885391dfe3a6c22386f308be0134184815f19fd05160738129009a12ec1318a7c8253265c759411d81ce03cc786832b0099039e02980550d2901d600b80230122305403a80e7023a04961998ed4823b008c0798f0d094602e40998145023a1bcc25c830918920134570804902be32c422f8b8c823b14e437a85af04aa325a073c0f300aa18ec38c80d30b5e154c5708ae902fe02e459381330a7e077c22a85c30bd1034e0798cb10a723bfc74d86ef19dd01d602a80530d8e03cc2218075028a048c62a8f3b0091024602a8017182a14540a38075016a00f40698f55025a0b6c06c8d99012227d42a98ae881a7005c28a80b500aa051c2db80f31e1a04cc25180d30de631245708e3f0b6a116477f40d38a2a02d401e85390a7e1bd40b685551d3609540488be70e26038205ac2e1178d01d602a80530d8e03cc2e08443011e16d42aa8ae118aa07943228f38804703cc029825b06b60a5c1848c491e1a0c0c0548ae11a123b2c026835502ca3bfc6a38021808a0cc200bc017096600842bf80290046143c14684dd07e20fb46c2876b00ea000c1af8f0d078605b459b4023802e00842bf802918ca008c3b5841f02c21c6203ac05513ee0d8440f86c280c701541d04023966e005c010857f005212cc0b68bd900461b4c4fd806300ea034c05a87cf14a1034e00b80210afe00a45ec86d313f601d41ea81f1030a128c2cf8bc11a5502d62598a7d196a0be407340758afe0d7c3498f0d07aa128c0c24063802e00842bf8029004612cc0b6863b0a320af401a806300ea015c0db8e1d0e2a3cdc241848705a501d62bf84b314a20d7c5c0873f1816087c692406382da01543e78128804712cc0b6857f06ba2cc478687bd0b8600ba010cb370042005c05a8b370042008c6a88eb280472cdc0318023002e00a42ae80211cbe105c03a83e505ba2f1c2888035010a034c60f89871306263c419893e81a73abc3848db280eb008400b8063005216042be84b3059601d415f8eb3046e170c591407585962f1c5d6863b0a22134c01a811d1d062fe403a4023802e00840118b37016b0f145564023966e018c0108017004606740e286330f01008e00b84b30b821bd4011802100c600a42c0857d016a3acc16a88a304b2034c02d84a918aa177c1938281022204ac228804f06e20a72069c0170042018c01484b30b821bd475980d304b2228c16a857d0e3e1344092804f08a221ec76683cd0bc637ec1408c25025504962c0857d1079034e16a814d00b63bdc25440b58042005c16e8bc70a22024e01a83788047008400b8063005216042be84b30596024c05a8775033a2fb47b686a5047e0d3c01140b59a3e0d3c30b8c27190e17e42e68451024a186c75a804500861a1a049c017096636c47594063802e02d42c0857d00c6024c0108b370a1e12cc556816d0e8e18e421b871904c603d4004839902d102d600b80630a1e0db4049802107620da2031c0210126091c1b680b50aba0f943ba80170966034c1d3825506360b5447c86f500c6274a1d3ce6b01a7005c0108093048e0db405a855d07ca1dd45f685810afa12cc0b686331aa21c6c38c84d300fe0fdc2ff85c3069208fc5f38be50dd60f3411283a716fa099203fc26301ea002403f8169021e034a1fbc817100e00fc40488450fa2213441c874b0c32206a1f2ce5f138a105c752885b10ba217c4608b17102a277427a8b43113a16f205ac02107ca024c1b68b37002e1dd45f686d3096618cc38d80b507120d2c1a48a5714a2156c5538f1687cb005c04986d313f60db4123802109662cdc0b683d5030a170c1e180f51e1a14fc1a4845d03e237946954185896605b437a8255030a179c02d89ec87ab11ac34243c3805e00ac27143b18e8e2cda1cdc50f0966136c26e83f107da108c25983d51b723c441a488ae86db2cdc00b84b3179e29f214ec6c7001a223c74987110745091e0108eb309622cda0cec2dd0eea2de205ac017096605b44fd8f0d02c602d452a84e30a7e00bc07883c30766156c0cbc46b0bc9058e02a805301e601340f481f108ba0992049c017012609dc7594093802e008416587d901660d1c30b890d09660a744de819d17f22ffc22683f70a7e14dc078855b08c6119c235848b10f6155c3ba82470c821bb2010c0930052157401080171d66065c0b18b370c6607146b0836d135a25744e588f711ae251c33589c886db3bbc1b6829f0736277c1648add11250db601d86331dde2ab43ee86ac859325345828964838b12cc31985c10ce6380c37a85e70a1e09ac43c4163832e008475980170c8228ac0b182d90a1e00d40978b36832f00847598017012600a42c0857d032e2cdc12982c50c6631b438f84d31a29065e3208a2b09a607120b1c6410a31024e01081630c7e005c28784b30e3e024c75982550dea065c59b42b184aa3af40788168832f0b6c12a850f0966170416485c306d23a4c2be858101ea00240b48d0f04e222820b6c5c51acd05a679583068127005c0b1850f004218fc38f80930966096c6a282c51be60ac40cb89c115ae0fc41f6802f1cc205b418081691782136429b8d7b08aa11645fd419784b6143c25985c30b8a2d840cb88208563096c00b850f0966108c2fc88211d26065e45e836c82c7) (ReplayFast.packedGroup 6 0x3c3406f807f00ea154c2aa8ae1024a02ea06fc49f0c661dcc0f180750aaa2b843418243177101d62dc812100ca14e40858b968057005c00180230056008403a807f01be04a40a385530aaa2b845748124828f1dcc4fa8147056205f40c18148829b27d40f381dd0293342402741479a1e0c8c2528cd4825335cc6fe8db51aea22d445881911e11037e03f80d38c661dcc05dc2e30e3501fe31987730a2a1c6203ac017005618cc3b981e3006a20f411e8a7100ea15540788b3a80eb08f43198683009226640bf8c0b039900ae3b980a10ce63a6c78c801f049a12942d985150201008e31980170ee6015402987190046034c36485550b521a0c37140238142039c08e8e9b003e3942010c0030c66005c3b98f75149a2edc38c871b0f021394011855d0ae215d42cd802b06b201d40a68021164201fa03ac4d71af9008612d8b31029a170c07a80210c8d00ae03a8e248047005c0018773149a3dd431980230056015c24f8e21090604042a9855515c21a0c3768205168a283c1dc824c8057005c00180230c661dcc38c84e5149a2edc3c08f750d96163c05a833306b239840068009101238946ba8db51e1218646fe83e10056374c4dc40b59e1a053405b8d7c80eb0034004800b1bfa36d46ba8f090d362022015c9a1139222fc455897b13a23a5468c88ff11be0f84109861900662b0c2f98b1f104611c42b6878f08ad000e00b80030052036c2b885751d660b0459b801701b63acc16a8777005215d42b8855d017600d45788085005639ec3808bb2805717040158075016a087472983ab029e315205ac5c1074a0e8c0a7821f0432315432c407586e21b1c44783a2805717046fd8325089619e46de4003966e005c0018777005615c42ba8075016a02ec06f88f91d65037e2ba85710aba3bcc004800b1bfa36d46ba88b5116200542668808817721bc16f81510a2a10ec31d803c816b005c0018777088637947598255140a0b5425888f90306384413d804902120eaa053c77705be3dca03ac777187a0d1c16585a50752243410d8e8280072cdc00b80030056154c29485750ae23acc0b082551a1e05a40044003966e005c01585750aba000c03a8ebb08863acc12a89971e1629f4742836e80eb000c00b8c15005615d42b88075014e037c05a80bb0c8e2edc74d854881bf12e425d84d71afa0ccc7308184816b096c37a85c302da02d2053c0170056029c00185a301760b145788d530e3e176414940bb802e00ac03a855d182a029c4e2875b1d4a216c46089b30e06275205ac19d0299008622a8c490041029e1668a4d0b462f1a03ac5c100e9000e00b802b0aea145405a803d00063acc54382db1c19000e28a85750ae21e8c16785a701be029c0fa800316620d646138e8480eb005c01585750ae2096c5988c2f0bf214cc05d402b80562cda01fc1450bca117c024402b828e005c03a8777175a00f40158553007e0d1c3e08eb305aa2bc44b1403f802e00ac57085550aa63c34094402b802e01d43bb8bad138a00f40a389f500560ccc1a5834706921f0401f81c51c8e3aca01fc9f502da14dc5108384805727d400b80750eee2eb44e281470aae00ac0a4816d0a6e06cc21e85c319e6202442280150fa2205c01f868b0cca2f84721864c8293005c4fa803d0f8202e40a489c50de607140db806f1d660b545c141c5897237d467e8863100e219401f87e307c213a45da41b393ea05b437a85390a6e24440d9825501e603c417e81c500923c7c1168a20838b011c22f89ec805727d412d82cb029a00ac48687d9097201340b28e48828f2cdc00b8075038a077c2278443063e1ddc5d6803d0f82051c3798f2106660d2c1a48dfd116a36d46ba8f090ec222c20efcd3113ea170476787670a75071622185c10aaa2b8462a81e50c8a1d3c297826482c3005c2a9855515c204a6759812583061d7a047cae11bf101d659b8c150252049400b807515c204a460a8f0d11ba05b40a681610b860ab203ac129182a049404784b908061bcc4fa81290aae01d400b8c15005605840db80f10a6a071418081e103ce0124005849b1111071625c86ef038a0cc41278559008e2ca20e2c6f30dde26fc20b8c15065e3b6460a8ed306763b520dbc53b18920c2474d81e702be002c67f84450d0900ae25c84030de627d400b81b701e214d401581c51112126c024824d03c205ec180820f19fd07163798c171cb60b3c663402b89723a2401541b78de627d400b853b18920c2476881e702be05940058297164e243423b80b7019a001a047c9f5025230540b6808f166205342e1819d866606164048807002a1f44432881707c2184c4dc408f825205b4488853901e214dc4fa8075002e305405e81610b8611342238d090dea023c0a282550c76001c5cd803d00ca145406e87130b6505864048807002a1f444328857102e21341f08613111505360b6825b1662170c0fa8e328253005c2e081290aaa2b8462a8f150e9e0794322816d089e14bc2288f391e1a013c36341298b82005c4fa8d31028e04a4078853518aa3b3a094c017028e1bcc2218d31049a27d42e080750a76113c05d814d06de04a4742414d8b820cac7858c490612194c4f640bb8de605347308359017631c20a6c32b005700ac72d41479a6227d42e08bdf0a7237e40b68a7d05fa19ec69e41458bd208342f2407580ea))) (q (q (ReplayFast.packedGroup 6 0xa820f1c05700aa12e4510853683c327d43598d310f4201420efcf0d023a332c006800b005e066a05ac0b5166d077600681968397181c30182290d89071631881a30c0d06ce00b8ab90ea20f4c37a816d0d8a00ac0a68b8b01e214d4180846d163106763d086b50015066e7158dd4832f0ffc6ea86b5107906463808d18830b005c4fa814882ff1b1464841798c0a06a40b28dd71bbd05b63058dd502ca375a06dc4f101b62aba0a7c97f1306264449280db8ac6036a0a4c5cb0b92321a06dca8b11dd034e3038c0b0c05007e31883ff006e007a05ac0170b7e188c05a84b31a8a05b437a8263078638b4303860305a635ac0d1848308a21b1205ac0170c4616fc3be8f0d0e3602d402a8057020204a406d83f3180a034c55180370356057435985d705c5036e00b86230e361fbc28d812505b636bc15b8bc11a3502d600b86230efa1c6c78685bf01b630140a480b505c6095437a84b902a23c2c0a783cf032d054631185bf0bae05f43a8414f9e160f3c33c8ab5144902d678686230b7e02d46788053023a1b120a4c77d002e3c3406d86230b7e04e40a489fb1782053c1ea85e70bca05dc1e58750829f3c3408e8b87107a013c1f783cb10f5052678680170c4616fc0a4802901e620f40bf81a302da14dc30383bb009d0526786811d1a6220f40a7804e81b7005c311871b0fde16fc28d82db1b5e0adc06a801309722f9c37a83cd01b503562df83ff01aa2832094c48308fe180a092c9f50a6e12e47b88b2682031814243860681b7093474c8d6a81ab3dc430340298a762cec22d8cee803f0ffc0168606802f000c00b8573005232141b0876d0e760f443448c65003e144c38c871d0c72190c31f80db093a1adc2d985bb0d0215540a9806501aa10ca06dc36106be39cc3ca8917001a3d040048d751a323c2400a866d0ec6183a05dc7051e81007e59b8017000615cc0148c850eda036c00f8d9f0175036e00180170ae600a4642836106ba0d7c632876d0e762e4402d8035010a04a4241847d020203342a9855515c212ec092405b85b6284200fc017000615cc0148c8506c231943b6873b00b6145405d86b7090611f40808ae1019a1bcc25c8e890a5a007c0bd81e119fe051c18340cd8a7e03d417c81490de902ee1b0835f10061c2430e405b8ae632141ae835f18ca1db439d87190c76016c0da80bb08fa16cc57080cd0dde3a240bd8b6a819b120c0b6853f01ea05247a140bb86c20d7c19988031ce61e5448b800d001235d468c8f09002a0c5c11981950ec60a82052c7730c82078a001c017000615bc2868029014a1ddc5f68c3d057a0e6c1b440a5802e000c2b780290966143426e8d97014a305475982550dea0efc05d83f1149209dc066839d0366095437a88a30902321a066c6f514fa2b1425140bb802e15bc01482550966365c286870d1a82154c2aa8ae10a7e343c07a8ebd02f200ba052c56f0966143426e8d970ee6373438c871d0e1a3504319864115c214fc0fb80a5057a03342dd849f0dbe1b8469682f30de902962b784b31b2e37346a0853f0ee614346a280a51a5a048424f85ba8007005c00180bb01b63acc3bb82d506722cda05dc017000602ec0a88c930c7e37742b886991895054600b80bb0eee000c2898e151d660954502831b05aa23e47088339075609ec0ff815100de0c1a05dc0170006144c05d877314a502ee75981850336067405d8191182a02440d9c6ff05e90646759819b033a02ec0c28003002e071429881911a1e1a1409282031a55064600b80031d6606140cd819d017606cc0488c150c720ccc28984a1079e10c41ec8190838b305431c8255038a1bbc2e284a3189a071c07a82730642060c0b487388367305427c4191983e3ba442d88c10e02261c29385fa8177005c0d981910396343c34380431e6602ea0e5c553089632c43238ca306de28241118c870b9a197a0c8c1b304aa06442e785cd190e03d424085710aea347c6518223039605a20d9c5c10886064433d8ae11b4a07ac3298cb106dd0646729864503223c6c1b78ae109760d54658419d966e066c0c28eb3000630540ce81b2838b179c2f2817d03060f3c2ed41b78c2a2b420d9c63904aa005c62681c70366003c25d80f5189209ca0d9c25509461bd428f817d0bad024660a89c913be275c4b288ff126e27440488adb19c106762218f0a83373acc00b80030a260b1443c8b368323394c322836f15c215d46fc41859d66005c523800282ff014c02b8e8502ee066a0b0c955124232ac465414f84c2306c3d041498b86171402841478a621562069c3eb07960142053c26314e900863488c088007005c001802101b60a447594021802e000c3b980211d660954502831b05aa09ec0a383471aa2029c01a806f060e07fc32080d2814f21bc05386410079051e18d89e5074a054403740df8ee6091457085b9073e1c6a069c77305ba16c458e402180422cda05dc20d0ebd024e68e8f4080ff09240fe8207060101d65708d08805705346598538804712942d48efe8043005c00187730c66008401185710aea00ac03a812901a601fc651821d044629c4372867f1b4901fe03f80f100de1a0c1eb8049094a2a84538407f84aa290c1848d0f043229c203ac01700fe000a015c003002e00843b9863303c6024a011c021000618cc00b8773004600ac02b849f06de) (ReplayFast.packedGroup 6 0x14da00fc01d002e02c4314877300ea023c007801304c2282c00580f30c6e12cc38d87190a261454011801f07fe181c5638165060e0c241c0812305c616e42a98d0e811f005c0a480b080eb1dcc314869f17de036c04780750966040a06dc1e50cee1962058c01d002e02c40158013006e12cc06d87771476042c311862f07fe04740058ba711f2082c073411d84c2004c007805306961b140b6410b8396040e38c851307fd039e130815d02be039c30540db802e018c01582610162005c06d8103174e014c07986c5060e0594302410384c205740af860501cf061418040db806e005c259802b002602c40e583ff166e00742898013001e005c0a881470bce17940bd824f08262b8408585b48163005c0318017003a00ac01b80db166e005c05881c5024612cc009800f01aa363c2898c810bce1794295815d0b6a104c30340db83da098405881c501e60c1c09184b3002628243018605117614ac1ff815d1552144c20985b4816304740ce4037820600ae00b8063006e005a00ec017003a1bbc2e585c7024a03d44fa802b0a7e27ec02b844501b500ae07a80b113e9007600b802b0c5200740a7800f0026098450580e700aa1aa41fe81011546180c0cf81ab02ba0594707803d06de02f450287750dd60e3c1c483830e420c1c4cd851a81cf05fc00b802b0c52053c1308013003a07141a580f301ce12cc75981cd07fe2cdc0d3802902fa0bda0e6c2610c52181c0ae8165060e0c8c5078b3682b7056c4c7419797822cec0c4c045177d05fe0a7802b084a3aca0adc9b509ce26820a7c01700560526314803783660ab2015c0170056015c01b86ef0b92172c2e3805101ea27d429f845d022727ec06dc55b03e2044c69540378056005c01b80db00c6005c080815d09d504ce16f887e80ff113c03f410384c205d400b40db806e00ac02b8055003a005c1b781ab00c6040203fc6b3141100de00e802b1d1201fc37a8e8700a100ae00b80370dde171c0a4802b01ea02c67a78ae8806f005c01b80638c462cda01bc01d00c609840098017038a0d2c3be80e709661c6401b8185039618141ff841502ba2aa459b4037802e0714079834b00a63984130833303da0c1c67180371ca2199c32e403786161df400b871b053e1c6427284b31cbe112c687813311761a2401b83d90b42053c757852501b602c201bce5f0c0e00dc0c6815b1cbe1cac42d87c3050a040a099c71b0e32004c00780d5180a0b8c01b819f02ee10840e640e784a20e82031c01d002e018c1a58349038a039c7584063802e018c0738133097212ec3a84133803a1de400b8251003a018c07381850a7e14e422e89fb178211544e383bb026605fa073c0e7097212ec259804d0311039e00b862f0c4600740cb80f301ea0bec0738d310c3627a20cbc0170c5e188c00e853f0a721174228861b0ab6394c08888af009a039e1e1819680c7007400b81c501ce072c03181b3897212ec016406381e6005c12880630a7e0eec55c40e781e6039c02684bb036507160698a5d07a218120d9c01704a214e429f8bc108ba11442ad802d0222098c0b488ae830b08ac362415b93b2259c48e893903ea2402099c2270c1501fe25d8cec803b005c00e86291e1a01fc25981f707fa07f40ad818480ff007478680170c520494099805500ae1aa40808aa30c060fe423c805104c2067c0b28b99061203c403f87750dd60e5438d407f8c5201fc5808683166d058e73489b51342259449b8ca9098d04ce78680170c5204cc3ba815b04c2282c00580f30606288c38d82df072e36ea0adc7751e1a005c31481b3005a12e40e289fb02c6034c00683ef047e1aac03441339e1a005c314818500260984505817900161a7c0798c4906060c240af81650c0e0ffc099804502262cea099c3311a8e077416d80b98172056c09941dd8aa22d620c2cf0d002e18a40d9802d097207140c283bb03d214fc35580f10c0a156c10d846b08c61b9a016c02d005e181a0e2c5370a7203cc06983bb005d06ce786811d03be1a7c5d18d71110e03c47428a2e830b27ec00b86290c0e180c01686ab181612e40f880f304a202d65e08304803b3c340a4801d09660ab200ec0171e1a052400e80b5030a2cda0cdc3f9108d061602b89fb0c4604040c283d50bce17940ae846703e231fa0c2c6b30f4228e41fc88868293005c092c5bf029102d60928017016a3c3400e89fb07aa2cdc31185e70bca072c1d98467157200bc6f2880a824b007400b80b51e1a0474092861b03be332c31781dc824b188c0ef867918aa3c840788ceb0de6194c29f401d816a005c4fa802b003a07840f18751024a2cda0a6c10117323794236847d08f2180a092c1e313ea005c311810102523dc45cc81250bd20f3c6f2402b802e16fc0c2401d816a27d400b814d0de612e40cd8751038a1a040d9862f039605e430086c5043e2e2c112802b060214d418d8de5063a107400e82dd03a106ce0cd81c50d02053425c89f509560ffc0d941c5802e053425c89f503360544759419b829a27d400b811d033a062625c80171d0a00bc44382050335053605a89f5002e14dc29c80f304263ac458a814d1a120eec18e81cb038a0c0431181890d023b9a109c53901e602d44fa80171a6237e418e8b87005a00bc443804f0c0e08164cf819683fb09840ba41f78b92172c1e141f58466)) (q (ReplayFast.packedGroup 6 0x5c0a6814919921dbc6e085c70d721a4c2bf855d13ae26844b2894d126e23fc19a82a70466054401583d9098e20143e48791050a0a1c186837d031a025448d81350c0a02d416d87111c0d00ae00b85c70d7216142c18a391726034c7358e8500562c4c43d8dd4830f01dc72b80170b8e1ae40c381ad0322181448586231681061e72b801700ee0524664876f12a637044c5814d11da08cc349893f131e0c442e386b90b0615fc492807b10fa075432f8dc31d66114451c8c4d07fd05362e386310199052600b85c70d7216142c1857f044e088c0e282c70cbe18bc6c9407780ee395c00b876f19ed01de2c180770d5e395c00b8dc10ed618a4113821d01b3296c304806908362aaa03dc189127d01de72b8b37002e1af42c1857f0c4616fc51c814d0c0a06b40d181a917ce3a1474c8419082a1bd40a483cf1a9601dc03d807105c6397406c810d0ab5053600b86bd001e16142c1857f0c4616fc0c38a39029a3a6425c80590bca051437a853107aa3ad20c8c2c504a6382a0c4c05d131d061e2df8cd70c4a06a40698e8507de38ea0c2c8a7131505fe4bf898b12d231bc4c3417b80a6015c71e85c7038905e60228043110a1a1c2288c8c82eb18f46f7416d86c6068207bc045088e013407b4167827e0aa466841638b7e1bd20b0c21919bd057e01e80d682af0b5c6ec403f8b7e04a459c85e50a6200fa06dc5c901b505464da8937134223fc4a688df046628f45258c38829f371422a8637008a361a0a6c5830b0a02e2092c6bb1b45040e4eb810312c1042e3538a02820f160c2c2800c8207236c49989b1133a252c60e8d8281eb160c53240f395ee29fa078c4f30c2a22a2073c3e1032a0aac04f8c8b19990056314801481bf1dbc2c28cf8819b1ad467d40b987fe034a058c1a5059a313c5b740a79da620bc3808965134228f446f405982520eec069402b802e00ac0a94051830e2202027c16112a500de33085e50cc5006629f8537020e3d62007c01700fe003c02a858506c203cc6328e3d190a3c3400c80130b9609840ba8303061212cc0cb81650646351c05c80b507fe018c303401981e60d842c2805300aa073c06f84b904aa14e40cb89fb1291003e03f8017001e18a43b58ed71b3e00563538dde801f01fc00b801900b20054141825b06ba013c01b801101ea003c1818583122e382c34982c50161013e1ae85cb06d606ac7048d5d0c0a1c4c39e403780fe006400a835d04b60a0c00b803700a2160c48b8e0b0e26379a01bc019002a0a0c03f801701ce160c48b86bd009e06b42e48604803301fc00b876f069a31946f385831079005600b806300fe03342c1801700320054004835f014e007c01b40b585b621fa00cc5cb04c2002c73986bd02f1005603f80cd0b06005c00a85bf005a06cc0698251001a281c1d9860503462f9a00ac05900fe03342bf8015017a160c00b8d1f0d7a0d7c742804f112e1cf42e483bb0c0a00dc12881a3007a02d400c8102816b02d429e401981e22e6c0858c590249005603f80cd0b0615fc2ae8059002e05240068f271ae600543b4801882931af402783ef112d00666fe800d122e3c9c6d68d731a32139c4dd802d005e006445885171381033602c807f002e052400780630199044e63a815680a3005c3118059001e01fc0a481130b92218c028819082270164007801700fe052468f80171d1201446bd819a801f005c03f8149001e12ec07a89f5001214fc2278445022505261af8daa819b005c07385cb00fe002c35d810102521d0c551815d166e2c9c066414793060dfc4c541258e2a035a085c0f11736055c06c41038a362caa073c07f002e039c2e485bf10c6013c02880ba81cf00b406d81c51b56003206dc6bb07f2180a02cc07f002e1db42b98c8514ca187402c86230a99016603f8c85002e15cc3b68a6506be3464739800d001200b42df86ff00b102c60c48bc11d6d01fe00b801f002e008c03f8629128501fe00e807f026203cc01189e51d6501fe011801d002e040c15684b9097612cc058889f00fe1632058c533096612e437980170ae21ddc05880e71476188c7428093140a0c6c0ff8306816315c40e280d3033a15c406d80b08207005c031801d002e040c75881c5006e0ab43798cda8047007400b80230c52040c085801304c2282c005858101e604c45d2830902ca181c1ff8eb31a1e069c59b412182b6058a08ec4c7124d042e00b81490045040e24284890c0500ae23482008047008c00e8017055a1bcc25c84b30a6600ac073805302620c2419581650d8a31a2073c00b03ce0c240e2822b0c5e0ffc5c940df921e0c2206dc6b503d6197c0538451005d02c62ba8ef3001200b2047c21f0436181201bc221044a1812011c01d002e015c61684850912180c31880230dea2cc40b3402380ae01543798e890a6606ac69b401d802e007400fc5bf166d007600e8017003e008c31487730d52127c09486eb0dc6082457085b90b6614ec28a80df0241008e00b801d003e008c0158037011e018c3bb82610026005c080871b0e3205740b28513164e0f4c34080db07020e24108830715c203c4058804881b704040ae8129196e2b840a640b1888a2a02047c01700c600ac009800f002e007400f802300ae015408081ab02ba0dbc5cc8b3702a2051c2f340758f2e25fa011c07f089e1acc43b8e8915c2) (ReplayFast.packedGroup 6 0x9c40478009035e3884074862b0d1201440548095025a2c8420b8ed30716216c3e18827010d014677784bb06520142047c08f1555034e2df8c7302f5024e0ce85bf0c5200b412c89bf1192286c3b986f500e601e40498683009217941e7846101a605ac35486ab07fe35a2069c25914ee0b1428d827b02be109c19640938ee618a42df802d04b21bd425d8125033a1dac5e6807900e61d144df8a1b008a024c0bd86070546034c34486ab0db606bc2f282c5084e29044a0824d04f60ccc626830b082e1cbc42f8861102a1e442c981210e02254c09f88ce8243237c47f89651e262532049c7730c5216fc01682590dea12ec1ba819d0ed601f403c80730e8a26fc50d83d90126067c300815f02b21dfc08a8323024209f4162805082bf0b6c05a811302bd04861ba85bf02b21dfc08a82711a96146c55181ad00a301ec09089df12ce26dc49c89a300a22382090c7010241024e1ec87730c5216fc01682590dea12ec092819d0ed62f3403e807900e61d144df805500a60ffc626877f02ea06bc53b82c51482105413d833301260c2c33084170e5a216c42c8a891096131c39289a082eb1dcc626877f024a0dd43b58bcd0e8a16fc3148a1b0c0a286436d8bf30bca10540ba8c3b04e2045409a8ed30b2620444068a89144e013c5478416833f181408086ab0011034e0bd86a901a5067631485bf005a12dc589419b86221c92098c32305fd02a612c80e90dd100362df86290bca1aac3548c4511920ecc1e583cd001a181c01e8049035e29dc162825318ea02a40cd886b016604c452040a9815206720a1c0a90286067604680d683370f2c28d4191969a1b6c62241758e321dcc53b892b0e3e0b6c46a899516ba26dc16a895906760a7c3a286890e56216c3e189f282d71814373808f035d059e5b68c9f0e55054604f84f31971053e1bb839317c505163f487fb17f904f60c1804882531bcc25a8f7104f104964d289a7136a150c4c7410b95a221545b641038252115207bc3ef079610d207ac98f1342269c2a18a9c81bf37ec120804881b7068c11d81d081b3152c4c840938b7e18942f24057854e06544ff8ae480a3163c26289a9179a151457f404d92ce163c262800f132226a45e685431dde2bfa014c3d916cd007e005865f02d610446db805700a6162a00ac9530ec6262a005c00b1cae00542b9876d0e76005c07a801f00523d14380814e8017395c00a85730eda005c07a801f16e6003c06f8a9f009a002400580d30de633d4644809305aa0142014c0151cae32142b9876d002e007c0078c5f01ea2dcc0858063166e1fbc2df803f0052144c29f855315c212e4126814481ab189c622404d802a15cc006800b01ed00ae6d6877112a5007e35e873a802b007c3a28e57002e03d401580150b0a037c0858bd8802b0024006800b1e4e005476f8d1880571d1467b8de70d7a089c10e8bd90c52036200fc02b003e395c00b800f01aa38f435885c703922cdc51c80db02ce01342598e3b1d65036e00b83f301b5013672b801701aa1ac4015873b0ede064472b8b37002e03543588a39001e00ac71e81c9024a0ffc026873b0ede042c7598c4d020601ec380815081db1c0403d404d9cae005c06a86b1166e003c0158e3d0392007c39d876f06ce171c3118605033e01340d98b131d6503560158e57002e042c0078b370c4616fc01f80d509661bd429b853f01da20fa06ace57002e2cdc311802b021616fc00f80d5027a30bc67886bb033603b41b281b30356351c759413d81aa395c00b8b370b7e188c007802b0216007c092819b01be03b437981b302ea06840ce8953027a25620cec19d1d661c04626807a8343395c00b802b02162cdc31180d5003e04940cd80ed0b7e06cc0d086610bce05f475941a18056395c00b801f166e0354092819b01be064472b80170056042c59b862301aa007c092819b01da1bcc2df81b302ea003c0bb8701033b275c0a880b51d6505de4c7893f124a262c4768311000a1f5439241758b7e067c0bb81750bce05bc23482030d09066e2df86231546281c06940d5966e00ac72b80170216035406dc0170b7e188c06d8101024a28346178f7081ab395c00b8b370b7e188c00f80b901da12e425d80d481db395c00b8b370c4600fc2df802b0a6e14fc4fd83d501da0e440244125801e005c07a876f024902e600680b8832f18c45644151929a31ec0a841919462254a07bc0090c6e362c00480f708a9061e4bf893f124a030c657882e82f716fc310860282f30f1c26141679c7a1ac42e383651ae1056e1b28e2f00120eb20a7ca650e7e0d946d641498d1e08c205dc1a51c6d00be0b388ce803f00ac72b8017001e36ac35e822314061cec01784b3003e171c0bd8e530cbe188c388861b08be1a1c26e85390086361a00fce57005600bc259801700a61af40078dab044e02ec39d8057029e1374388801f038900be02b8e57002e1af40158dab044e014c00780bb005e2cda083c5bf1b5102ee00885c90c1601de25c83bb1b1500be2df8de88057160c2c2802b1b5a041c004800b005e01dc00b80bb01a7188c2df80d280ef00ac2c285830e1d00ae2bf80771cae061c0a4802b0e02056a0a4c017029233246e085c70d721a4c2c285830afe06b461486050c4618bc38983ff185e382c2288f1d02f2363411c8eb48057061c38080771cae)))) (q (q (q (ReplayFast.packedGroup 6 0x19e431183e30bca179c1e7845b079a05f441d8ab31b9636340d086b3107a1e64213815682c31b8c372849f16ca058432d41a98dde1964241865c834f12dc25a883a834b20143e48801162e08cc3688689173e2c6a0d1c18d15a905be2e2816f036a188c6a585e705b61562086c2330c3e1b64330810c831f063c4c1419f8abe067a0d0c2631a7d067e4b48981130625fc4b58c8315fa29aa083c769092e041a0cec991130626040c28d62825b0b14636818100a6094c68a8a77016e133c591405384a60b1468a8053025a06c46a340cb98da094c75081911a2a032c69741918b7e2aa42f384691a1505ae288871715e2188c1298d531a2a1784267854882ab31d40aa415f83da3cb2030c6f300c1038e2e386b101c60b1a0a6c19d0b8e0b44318819119ca01640af814d04a2095425887a504f608340398ddb0d0d057e2e3845f08a605aa0a6c14d0cf22cda0a6c19d0322339402c863114661d143bb876f029a0b440af814104f2310410686868283020409286310e3e13940a6866104a60964208826f1076006c34480430d0e2c441e583c7006a074c117814109861fcc3fc8a27162e105c780870108161b520a0c4e5131626044c78991030a260c6b187bf0da901663188a330ede05342e3807f03662c4c37a883b00b211440a0846b19ba057a0c8c327032106760bd819198aa2cda0c7c1850b2105ee0228043064e0234722868682eb38b43018f43039501662e3883d00b231820b5c6510c05057e1688dc9123224d4343869f0c5901465e48a4b00a105763b78a2282b30b0c5f1415782ba06ba071cc070cbd00b616b80390c7a06040ab8c6d025e2aa412c83cb005902ee05d80e3034a13f41e8812d05320fec68b41458b12161c41e41438ee21db4699883d0af2357a09ac61f147e1fb456a8baf081904c616a87770e41048e6d3898a824311ec157411d8bbe18d2089c76f1a6635dc41e8357167d04360e18c0117e9041e09f85050b31040e34581b6820332fc2b48bd681e315a458640a78abe2bfa049c56915bd023e77789b5024a01da043ceef010d01ee2858a4e809f17bc73b808f0fd61eac26280931dde188c759802f1ac21df41f381971d3a0c3c0278401092e263c05388df11fe12fc3d8404f861e152c438889912a6262c02781bd119e1f6c09f818511da2054609861f00f503b61298dd881d70b6c129837717c6048c08940b18c62094c6cd8e13016103a62df8a391a92181a071c4fd07f6069431385bf020202ec635802d04ba0dac60d843880cb101c02a847b0b6616ec086806481b32ab46838bfa81a70b345e340bd828a03c205cc2330c26125c019813f0b32204440987b50fd62c5c56a840f0be21b5a054c9df0ac2269a043c8df12ca021c49b40a791be23fc4da8965157e25ea049c9c3126d021e4ef8e69010d023e06c89de810f3364547407b806604fc3d587c30fd6031c0c7840f17ea0fa404b83af056501de46f8965126e263c4ef89a7027e13fc2b08b031a85013e2a58aa5119d01362b484c6805f002459b4023924a25fc4c880c3130232fc50e800c803b0c444c740119806245464f400d8e561ccc2b48092801318a42df8009002605f45f9801102f61b6c38c800d0a262832006c01102f61a9c314800918da0b142df801302fa2fcc36d801d0e32139433986890cfa040c50782db053e095c5de89bf14360a8c777800d00460204037804d005e157429d8992805f119442d87ab1512013c3808925005e25fa026ceef126e123c734859d0f261ea2011c27f0c960c2c03d816710c21e443808120803b2d1c506401187b200743b98010803b16fc314800902fa17a40098719082a2832008c00902fa2fcc33e862918da0b6c16285bf141e095c505801314361d143b586db020e059436085bf0bd20f1c5068de3001a0a8c3bf80110046192c0758125179a020409883330e5a216c42f87f70f562a2440a84c3023a013c017816a802301ec04380a70f86216c3808e69112500363bf89df136e24e44d188e1009a03b2004c5bf0c520024008815f0ee6007453b82c504a602c40068a39020e33c41fd83b307f206b428d803d0bca02e40a18682801b057c3b980090db6003200ec009017a0fec00480bd07662c440af85bf0c52179436d8107035e014c0c6868315521dac1ec81750ee6174c50d82670bde01dc61d829f05b609c413a88a502b2034c00e80a901da24dc04789a081a725ac1ba8417022a038c07440bd8b7e18a40bd819101a501de0af87730c5200240ba851b0e2a25ac3b58745002216fc50d8b110bca034c01e86830cfa1b6c04689ab020e06bc02988a5017a035c09a8077024a2f341518593101a289c449841682eb0f2c1f78b1101a505ae468899515ce25520afc5bf001218a45648bb701a60ef438d83b3155209ac37a40e9885203a449488f112ae25b4469833b1e5103a62b484c70ffa201454487cb0f92216c29180e902be24942a3893682bf0cec547828b0e9a2fc2074c9650a8e254a054c97d1c0a24e44d188e118063ca2049c9a10e9a2552047c97b11be23fc1c68f2880a3245414240098b7e18a40168259137e06740498bb70e32034c02885130011014670783ff011e06bc08040098c5216fc0168259137e024c5db80d307b21c6c14f871909ca2a5c0ce88c91436146c0d38049082a0fcc20d80a11552) (ReplayFast.packedGroup 6 0x60c02481811306170401e804f0c46352c074871b09ca0f6471683bb12fe146c05e877d0d62007a05ec1ef0296264406b8aed0ac602546ac404f966e3acc00d8181007a0234137825904d6094c12a804f131e3dec4768007030601240b88017130e0dd4092852702ee254c0618981131625a430f89251306263c467830f055600cc07b81bf022606c43dc408d800e3acc59b801b030601240be818100ce233c05e86390c46023205eceb3000e2cdc00d81830092019c467804f02fa060405e893f009609ec04580f3011a352c28d81a713dd0236476898b12d2260c59b85c1002e261c046898081e72cdc759817d1076060401d88cf11da260c2e0800701e62ab400b8987025a2604077c527124a0aac07b40bd966e3acc00d8181000e060c02480670076233c4c588ed02fa260c2e0800f13020dd4077883b017a03cc4c3812d0a4e249415580f701f3069c12840f7924a233c4bf807515b20542079c0f707de092c23e8a38817b233c4c18b370b823acc05e86f5096a0ef428d8a7701d102f64b4800f130223b459b85c11d66261c05e8251096a25fa02ec0f3166d013e0038eb3166e006c0c1804902fa17044c786610e46013c2f280b900ba003c1ba80ef107603ce1db8a7c81df019c04580ef04f6290c08a82d5188d01760c180490b8205f42f280b900ce3dec4c5818111da24fc079824d1076022c13d82c505aa24944a9805d0576261c1fa80e881e717041da8dca8173095412c8dbd076a20ea027c8b9131e262c3378871000e3acc59b801b0306012407d867100821f943918f7b030223b40be81711306170437f860d0c72188c0c2803d002e261c1ba80b904aa094c135825904de24fc49285270576013c4a980c38296045406b812701f102e64c089691316260c03388cf011b02f44bf8071834e1bd2033c2db1bfd013e4b48871119e0c3c1558033037e287c1e4401b93062cdc2e0898f000e011c4c58f7b0036013c3308723127e179c2f58b290c1a18e43118153076e25a44c389811dba3acc59b85c107c623b412989e1124a149c34482bb0bea254c41181990f0e21745fe89e312fe044c4c840478b8219cc5e8401b966e17044c78eb3000e262c7bd804f127e012c00d828104f201c41298257107624940238017130e04940338c4d011a25a40c2804918aa184c5fb83e30bce27840bb87110d12254c1728b691321019e4c3892513162cdc2e08eb3119e018447681770a4e0aac4a9876f13221a445768c0880c318ec0978bc70bd210ac01a40479d662cdc4c5804f127e012c13c8257050201c441d82530de6263c7bd85c1000e188c2f38aa90cf631541d983b5008e023407480e302560502027c983166e3acc003800f140a26ac68882550c9604944a988cf00de0a7c16282d9060605a40af892511da0ccc0d78ded0fae1f6c3e18815050e27c408380950186261c021ca1512d1006e4c78f7b13162cdc759800700960a0413c871b00e2095c021860d0c72188c41d804918aa006c4b48185130e2fdc57789e112fe1a24079404b858a0b54025404380862cdc759804f05aa2eb41408109074a0eac10e8066809f3acc12982e9131e3dec4c18b3712a6012c420871b02ee188c00b8af88097263c4a98311124a0ba47bd898b13060b6416d88ed02ee051c02e82bb15f21f5c4c3800b009d011e759854102222ef4140825305aa0b640bb8952808b01fc49f402b80260f046de4007966e19e42e08007079e18e42f24007966e3acc2e0867907c623b44c78157002e26044c38047008a22644b4861900562f142f5863308b60f344c58007130604940c28f7b00c2264434885610e521a742ca885b10b2217442f88c10f962c5c40a85f50a46329c36b8beb042a03f408b804a80c3261c2e083e311da005c32e8d8d0cae126435b883d051e1bcc03082db04f209f4039883b097a0b9c089832c80c325a4467830f00c20a7c16a80b912a5001e59b81571d66170433c83e300562f14319898b0bd6118423383cd08b625a402281a11322016c3b681431b1a195c6218c5b0d6e001c2bd883c8343261c4768619131e3acc00b89810d221d2403e897f18f214344a98ead00ae1cac42d88c10bea063429382c51aaa354a02bceb306660cec76982c51d2d00ae59b8eb302fa25a42e0867907c623b40ab80171302261c02b8633131600ac34486911322329432b84491076096437a81a700f225fc50c83e1124a039c66688cf1046016c06ec78717fa260a03eca7f15b6339a015cb3700ae18cc4c58eb302fa055c4c385c10cf20f8c47689690c3200f44c780171302329401584491076096437a81a700f201cc4bf8a1914fe249441180e70f0e233c5fe82db01ba14544c1402b82fa05c44c385c107c623b430c80171302372c6c6865704a2069c4bf8a7f104620940cc87870f7621745fe8983005626443a48ce680571adc015805b1506233a02bcb371d6605f40b88157130e170433c83e311da25a430c80171302179422d83cd107609645598dcb03421bd4652807d0d120c6c4bf80791432254c0d5892500ae264411986a1131506c640a819c83570f842b48b1f09ca2a1427b407d9d662cdc0be86790b8217941e6883b04b2116c0ab898707c623b430c8ab31b96068437a8ca50d1225fc03e807900e628641f0830304f62494199829f0f19055e2e38eb3166e)) (q (ReplayFast.packedGroup 6 0x48c00a898300221e140ae893f1d66263c0928991030219942b082a501ca0c2c4248724802b13943a285130eda14344b4899101e225fa008c953130600344c5800701a613945268745059a18ec4c38017000a2624759898f024a060459e80ed0cca0a94248830b011201b439288cf0a062904427885110a604fc0c68333118220543c889eb0b321b341bd400d800e034c2728a4d0e8a0b3431d80171302261c00289890ed61dd43b98eb3024a26444a98983167a03b42b084911712022442f854f119d001e75989250c760b64097800705b2060431d812f124a005c5bb803912fe018437886a30616263c01c88cf03020b6431d8981178e2b240e3842b0e8a260c09285ed02a219843fe884b0e49001e31d80351ac225fc4b480171302261c0028989131e001c052867513060cf44c88bfd143a2d8a003cd6112fe25a400b8981130e00144c4898b02461014689805b10de06644c8895310ba0cec0064005800e3acc59b85c10036343c6fd89530022001416c83e3137e060431d8df1178e2b24333820f0ce6315437985e9141a262c0828e9b076614f44c08015130e018428a8511130604940cf897e802b139449f8da101c628e43be86890a1a14540114005802225a40038eb30036343c49f8dfb166e1704476801f0c46002401080051da60b145db819102e200540058b230d62180c30284531bed00564c58953131e26443be80b91086233a002ceb3000e006c6fd898f166e007c0048015131623b44a98d0f127e170415380050fae1f4c3e18a27169e063458d86890d622c3c4c840218c46094c1368257155228341d980e8803f23b47598007003637ec4a98d0f127e0c2c59b898f130e007c129826d124a011c4c580150575007e4c388ed166e170400f86f500223acc003801b1bf6254c687893f06162cdc4c78d65034e02840be8cff1316005468582bb058a3b4a00fc01112d223b44c38619002e26047598007003637ec4a98d0f127e2cdc2e0897f07c227e476982c5003e2c8c5838d1500a601e441d80b7076e016c0508983024a067c4c5401f92fe005c4c08987002225a47598007003637ec4a98d0f127e2cdc4c789910e9a0cdc03e84ef17aa1a244c18673014218cc3b98161008d00460038eb3166e170400d8dfb1a1e24fc00f88ed0c72254c185898f189a233c008898300422ab438d897f0efe00ac004876b002e26445e6866a8057233c4a98983027e263c3b281470efa1f6c00588151302049454e4021800e3acc00d8d0f127e2cdc2e08271008e179c330804a80233acc003801b1bf6254c59b85c11a1e24fc00f88ed189a233c15c8639131e144c02e8a770e32264400889250e8a1dcc4c58233000a0084027401f85b20f8c0c08df1005a2ddc0e3818880372cdc759801b0056007c289829b11da006c59b802b003e18e4289805d00a224fc00789811d6604c44a98a77124a264419d898f0e9a06f446785c10e3209443b9898b0042261c033818d05ce2c6c0d3868912fe3364395406786763024049868914c625fa010c9250a4e008202ec76d0e31014600d802b003e144c7598b370c7204c44a9898f062229dc1748925037a17044c8874d0e321dcc4c582bb04660014027c98700a21f4c0c68a2716361a240b3402b80362cdc4c78eb3000e016c16d89ab127e00ac033813d04f100ae28a82db1a96261c129871d05de2f1c49285270e8a1dcc4a988ed131608cc1538050803f25a400d8b370b823acc4678035003e262c015825504a624fc027862300ba0b641f18181029a03340e9867b031501765b98991166e188c759825704b220ec12a893f04a617044768d6b011a0ecc6a7404f924a262c4b48b37131e3acc4c3808511f6149c476803301ce30344bf8c7912a500ae7598b370d4623b400d801f1316233c4b485c1131e00ac00782511302013c4c8874900ba05c40be81a712fe13dc07889870c4602f42b484f70c3e3acc5418b090f663b4c51382c5197609ec19989ce80bb006c00f898b131e25a4015804f13221d247598b370b82094413c827f140a0b14037807312a624940af883b0676069c02e8c6717a9013e7598b370b82094435188ed119e006c5b98143130e254c027827904fe0b14037892502be039c0d3897e809f233c47682b9130e187c59b8eb302e205f454181a70f6625fc4f387fb07c213dc7a584cb058a30fa015ceb3166e1a8c476801b003e262c2e0898f127e013c4c8800b16e61db40a186f5130e254c00a831105763b4c1628bb714b2354c13d85df0a1a060c039802b0979013e00d801f131625a47598b370d4623b430f88cf000e02340b8808b009d02364c78749166e3acc0468623017202f6686895281731d2430f82b904660c4419b87b71505023630f8017130e2604348807d12fe31e44a98a8313fa2c3a027c98f0e923acc59b86a311da170413c85eb0bd20b1416a86610c46254c5c7810a803f2cdc7598007014218cc3b98047049a1c6c1db826b14f9006e59b85c11d66001c00d818302fa007c33980a10172013c045c05d0499013e7598007166e006c0c180490b8205f400f8673014202e40338009002e26044c3818113060f2c41d808b04f60a7c162852701ee069c53e401f80362cdc759808d04d6096400f8639189a03ca00fcb371d66006c0be808d04b220ec137826b04a609544c78f7b000e) (ReplayFast.packedGroup 6 0x8c0068991001626040038953131a000400289891ac202d44bf8969131e04943328c8315e6066a011c00100c62632010c031124900461628502801f187c653400d801a217458b885b0f86001c4a98757131a00144c4868d0d960004759898f166e19942df8623001e25fc008801b119e224449282c501da071c47689690c3e2b4200dc2db0a2a352a008c97f0e4e254c3be8a97176e233c4488924801f26340008b370c4600144c4898f0cca3acc006885d162e1c9c00386cb001e143428789830efa25a45f48ac911d9003e759898d00022cdc3118d61000a26244c78665001a217458b885b0f86001c4a987570d1a28ac53b88ed124a06f4568833b050e291430f8095031a010a006c00712a61d5c4c6800513121a340008b0f159e1cac49f833b001e24944c085690ac225fc4c1850d1d662cdc3118a76800f26340008005131200344c8801112fe2cdc311801b0d7e260c3bb8006803726340008b370c4600444bf86cb001a26441b980051312217c40a8021026621bc4b58983131e158c0ce801b0089008675988cf10b220a442d8a89131a000459b8623002225fc0028989001a264434685ef10e20b545198d4b0eee13944c789830a3619942b184090c9e19342638ad309923b4c04a80990fb2009c0ed893e80232cdc262898d000a262400689910d1a0dcc00085ef117222643118a3713061d54759898f05aa35843328aad119e00d41878969114e004403f893f0036159c2b28021106220b43f58a2713c60cfc769878901761f9c476861f07d100863aa868d17d21b5425688ec8037229c4b4866513061d5434686cb10e222e4567885910ba217c4148b17102a193c5f486d5031e124c0ec81f9046900464c889830eaa1b2c4c0819d0ac22eac406400d966e00044c6876f0c46001e5198eb28003263400b89871302001c00d80211306000400889910046143c28b800d085a0572011c76f05ca1c6431c8e6a802300844c18987000e23b4008898b0c2a005c4c0800513121d542b0878b0a4e0b2c0118aad166d008e00289870022048c4c4800711da262c01089830eaa185400b89810ac21e2c293818d12fe2cdc7598941143202540804001931a006c01089830022005c4c0800512d200044c5898713121d143b7898f13222adc2b0882d144e3a92000c98d130e005c4c080070022262c0028123003600844c188a7000223b430a89890e361c74324802313d605fc293816b1d65008e4c68011000e261c00b898113160014091801b0042260c45380010e3619242e9871d09ca25a44768615131221c445c8899103a208c41288c10f5e20a43d6878f0f0e1eec3e48831087e2ff455b897f17da233c0198bf50be60f7c1e483af0fc21f943ef87a70e160ad4011802d00720314063808304d204dc01281be80730a0c43888b9012a01ac3ec893f05da0c541898040805b064c08d8788804723b44c388b91132249457d89f10136064c3cf400192d223b430a8005131221c444c829f05be0b5416588cf061e1c1c48589250a4e00cc2f98ce107b62074411882510521e3c3dd87c9087e06fc14483c902e6025c0004021930e001c4768011131618540028123002e260401089910eee3acc4c78b3705aa31e43a4833912fe01f44b440218eee261c00388ed0022262c30a8005131232244678eb3166e0b5463b8c7906721394011897f12d2208c07383e10f0e3b4c26583531a71006e4c680111316001c4768987000a26244a98021124a149c67082a7104a23043e4883100360a144c88333005a1db42bb807500b63aca016c98b12a608cc4c3861502462624283802c8043263400388ed0022262c4a98233130e18540028123002e262401080390a0e3acc4c78125058a19946698b25106224fc4608d5d031a27aa01cc011131600e4023c763131d00e63b68987000e23b4008898b0c2a00144c48039020620c44608023140100e6008898b000a2624332898e8043001c47680111316254c11989870c2a0014091898913221d5c0108831005b334c4c740218022262c4a989910eae001c4768233130e18540028989118227ac0c680208047144c286817e8043261c00388ed0022262c30a800502462624759898f1a8e334c199882d144e1d4a008c007002e26044c38005131200443a2876b0eea1dcc7598b3713223d944a98983024a18cc2b08b8910b6217c3e18815003629dc162825309ca31b42c98d15027e025446781011ac225fa00dc8ed124a149c12f4011800e261c0028011003624942938eb3131e2cdc319872116ba0a7c16a89911eca254c19d874d1811006e52c8c531cd5004600a801b0a1a260c28888cf000e23b44c3801112d218642728017000a262449282ab00422f8457289910d123acc4c78b37024a35444a98765027e008c3e389f106661cf2011c8151936164a010c00711da006c28888cf124a0aac4c38527002225a4019850d1306186427286cb1132208c412878f0f761f241ef81c1037e27c4144821703f60ccc08f805f066a291449f89911dae007e0a2873e803700444b4800711da005c4c0898712fe0f8400a892501ce333446788230a2a037200aceb3166e18cc5db4011800e005c4c089870a26145c287863f130600345db8eb2801b233c07788ec800f2cdc00b8981130e00144c488711172226431d8007149a034c3a2800d1316))) (q (q (ReplayFast.packedGroup 6 0x3412980cb1b62060c4e8868d00561cac1998a410c2e0a540598175107638040aa83cd1e6100ae365885b10ba1fac58b8bf50d9e0f1c01b400d8372069c00640218bde005c016400f80021c044bd80090c1a188c31d89c911fe003c46f8021002a00ac16a8c790ede2cb44da816b092e3b4c0ca802f19c2044c4e8402f855600cc2808823104a1eb43c787bb0f922fd40e08285098208bc1998473019100ae00087010c7623fc31189c90c1a259400887b31426183400087010c46272431d88ff12ca00443d989e711be0ae401582c504a606ec57880708057000438088ff00123b4c1648ce1032a2b94142825513a21a241998a7d0f42069a008c0010e02237c15c803300122a0c56a8171031a06540088ed2802b000438088df11fe005c4e480090d96105c2ea802d18f2259460a802b0bea2b940c68ed31a8e0b146a9833302e20054395402b80121b2c00087011392005c0168c79182a105c0cc885d00560954754402d882e002436580010e0226d40928e5f006100ae0cc885d104a1eec00087011392002436585d5082e23fc4b28c1515061cac0b8805680430004380897b001e237c31d88ff0c4627244d080e71da60b1412981bb15e20082007c0010e02188c00b89a70c7623fc4e4860d12f60024365800f134213a41f0802b10022a240cc881114fe17dc66685d5031a3b4c02d8d47136a04941a98c8312c900ae0008701002e269c0268cc5082e016c4da400f8c7600f4311801700021c044e4860d12f6002457787450056003c0168ed3005e31e458589b5024a105c018c0a917b500be2e0830b15de1d1428882db0c7623fc31189c912ca0aec4a68255064629f477c81a702fa07b4173816f04521962016c51115de0b6c31d862304a60ddc0568d55029e056477c8d1502ca03ac7aa8a5d0b4e06a426e400f95de0b6c0008701139200244e8800f04a6053c01780eb0eda105a007c0010e02272400489d10d162bbc3a288ff0d963b4c0168ce1063623044b280911062016c00789b480570b6c37c802b04aa09e40be80f8805f2bbc3a280ad0bf900ae16d86f915de1d1431d86230c1a00ac01682bf1aaa04a4591402d80021c044e888ff139200247698e9f19c2105c4128b0b0f920b22015c2db0df214440008701001200ac016811d18a900b657787450a220b6c31d803d0c46005c4e4897b0bd6060c0be8dcb034e350437a8b2309b63ab4137855d0892038402485a7029626d409282c9192a2b8a015c6f90bba178474d82790de6095c7568d8d0766137c26d80ab16ea20f2014c1811579009609082af09b6138402a8dce8047143c31c8aeb07ea308c23e82ae801b16fc006401380261714549402180a6345405b80790de9007e3448a38803b1304062401593fa2a0a004c0010e0200244eb400d962638b40744009966e000438086fb13b63acc0048633001a00543b98dcd0672129c28981f305aa341c032401580021c0475986fb13b618cc50d80151da6000438089b5001a3acc37d89db0012005c4d389c912ca00743b58d5b0cea2d1c46f889511fe26840ca809f0a12054200ec0010e0200540068eb30df6276c0048017189a023a00ac0010e0226d40068eb30df6276c0048017134e18cc34b8a77176e35b44b284e50a1e1d143b588df134239a420b813f01ea20444068a89144e028c65f400d80021c0475986fb13b600244e480170c6625ec00687450ee61dd43b589b5024a105c27d80a9002a094c00e89bf03020a9459e85c10102043c4e8868317122d1442d83c70e8100761628c6d04a629dc4b289c911fe186406581711a2a025400e89a10a22237c09f803305722a54771401d87c213bc6288333071a06344864015882e000438089651d661bec4ed8ed300ee0cec6b084ef13410036000870112f63acc37d89db0012272400b8633002a3b4c54b88df006a021447f80330c32039c15589a1142e3544047800d0f8a0b244f88b490666007a006c195147e06640e08ae5045e1a240348587140500063bd8000800f19a40eb864e800b11043cd83410f3e1f340ec831905d500064c68001000a262c0178eb2800b001c4a980471d662cdc4c68001004600344c8801d0eda2b24476805b119e017428989690066187c38d829f176e1434272800712a616fc002893f030e20bc1ec87c50c0e28fc0d14005800216fc4c6801d004600344c8805d0a1a25fc02d88cf0eda2edc492809f159223b428989690c3e1c6c14f800b000e254c002898904a2263c5838665034a00a4074401d804600344c8800b1302001c4a98001131a00144c48983003a24fc12a898f166e049433285bf137e23b411980211ac202d44bf89691906187c43988128043263400e893f166e095400085bf137e00344c88163001604944c180231302001c4a986cb119e00ec012897f0efe00842af8aff176e2492012c5bf034e12d4549850f18460fd435d82ae8043233c005812504aa260c4c0895312fe1dfc2af8aff0056249418582c514d201bc13d401d9306008c00689910016260400389530d9600044c6800513120094467813f003a25a44c78b37024a19940cd804b10a22ab440a897f0efe2a7200ec9531306233c0058981004200743ed8815004f0494083401d919e254c01380b1003a0dfa013caa5131d00864c182f10812233c4bf851b0abe29dc01040259306) (ReplayFast.packedGroup 5 0x24365800f001a00442df8013032e0b640c08c9901aa2c4450684690766225c00a801b003200bc3be80d10d62372434240198b7e26fc12a80d5162211a416c80ed193207bc0a6891902f6340c06780de802b065c01a851b0eee00ba009c0110b7e0004380800d1342003c009897b00121b2c00a801d001601fc0d9802111be0064162825314ee36c428d85ab0b4600fc3bb8b4b0a750086000870112f6002400a8745001a2684274801d0016105c1ee807f129a003c00885bf002606cc47f88ab0d9602fc00d89b50efa39a41b9802113a236c476980e9165e22b2010c4970c3e13a435f885b10ba217c5448b17102a13240a4859701fe046200ec0150e8a0044000870112f600344d084e9001e004c00489a7003a006c4da81250abe15ac408880d1512289c2638cb907b202540748a3914820ccc39a8de0803b000438089a7002a1d144bd800911fe187c008800d134213a4007801311be00641628a770196146c0b8876d0eee105c4b28a830f66289c3fd8de1113632fa00cc0010e0223fc01980090c3e13a476980e9013e0aac1ec84cb100220143f6879d003a103200ac0010e0223fc00885bf12f600344d084e9001e004c0048bb70e362a5c5198ed301d20a7c46f896507b2027c5b380331002201409a879d003900460008701001a2684007897b139200445db8ed3152e237c01a80e7010a23fa008c0010e02005c4d389c909d200243a280f1082e1db44da81250abe244a006c00f00021c044bd80090d96358401a801912ca003400888ff05b2060409781d30052081c15240118012000438089c90c26005c6b088df0372004400a87b9005a205401389b4801b00640008701001e358401a801300121b2c01788ff0056002c01082c5001900be2df82d9030203540e98209005100ae2df80010e0200644b2897b001e358446f850100121b2c015802d136a2f640928497020e204440987b50fd62c5c086402d8a1a0172015c0010e0200644b2800f1ac2237c4bd80090c3e06e42df8013034e1b2c20b8c1500420b1476980e9011e0cec1fd850d1d5a28340b88a830f66289c64e8a7d13a1008638f871b0a1a1df200cc0010e0225ec0078d6111be140400486cb05aa31e40f789b51cbe105c01089c9003204940548beb102220343f58a270e521a2451c86c107b2060471a861f11fd0066000870112f631e400782d503de00844e480090d96006447f861f0055006616a81ef00fe16fc6b080350026069c0c080d51622036c02c8a0d0d823a6c77a80190d8900ae00782d503de0004380897b18f200844e485bf001226d424b84170d96397c38f8d6111be140400981a70372)) (q (ReplayFast.packedGroup 4 0x3d42af881110322a243c884c9113637b2003c0090d962f640008701136a259446f89a109da3b4c043800b134e0494053400380021c044b284ed001a18e400486cb0a2629dc02e8ed3082e305404f833b11222c243e387c30ad21e1c42d89a709961cac00183d9003d0016000870111be003416a8af1000a1ddc19c4005801a18e416a81ef00021c044d080090d9626d472f8e69001a18e416a81ef082e0dcc00084ed0e02003c47f88ab117e220c004870900223b4c129801310b6216442f8a890f5e20a440a84c70992027409d849507b2025468a8a410fb228e41a8894d0d1211bc35989d1000e0012009c00d0c720024000870114ce1afc394833313a21a243488d47148217044e481ad19e202bc5514011800213b438088ab117e002404f8ad30556201454487c910b6209c1a189f305121ca41a2818d0d12335c4e4400f801a18e400480010e020b640c081390eb22f1c0e38aad15e21d1446f84e5136a268400781ef0962105c734801109922a2442d8a670d7e21a44e885c101d9004604a809f1da60a941c38a40801f000438089a1136a13943ac88df02721d1416c80090d9625943be813f001603d44d381251022203c2af8a890f962bfc2638cb90a423b4c1ec8095087a094c1528a4102da338c39a873702b6074c217848a801b) (ReplayFast.packedGroup 3 0x72b8b371d66003462680010e02003c47f800d0c7200240018aad0a1e0a7c16a82c50e3225947698745000a00b420b833b000e02546e887c310b61cac344869118462722003c33b0012000438080070f86216c396872b0aba1a4403d89c8800f0cec52289f1031a28544e44005801a18e4001850f0e321d1455682c51da6000438082d512ca0a7c007803b11be23fc00486cb136a008c01284ff027e272400b83d90c2a065409285f7103a208c41287f5102a1eec3e4859915aa0a2424680c102f20362001c0010e02237c00788ff001a18e400486cb134213b40028965000626d45ec813f000e2edc3be800b134e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  intro h58 h106 h123 h125 h126
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1095575 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3721,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1091 70),Z1795,Z2639⟩,⟨⟨Z421,Z3934,Z421,Z421⟩,(R Z1321 u122 122),(R u71 Z1999 71),(R Z2800 u126 126)⟩,⟨⟨(R u70 Z661 70),Z4047,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1476 u125 125),Z2238,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z886,(R Z4114 u106 106),Z886,Z886⟩,Z1614,Z2421,Z3317⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3789,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1148 71),Z1834,Z2674⟩,⟨⟨Z490,Z3966,Z490,Z490⟩,Z1376,Z2048,Z2834⟩,⟨⟨(R u71 Z714 71),Z4064,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1512,(R (R Z2297 u41 41) u61 61),(R Z3104 u122 122)⟩,⟨⟨Z929,(R Z4130 u126 126),Z929,Z929⟩,Z1634,Z2465,Z3384⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3861,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1200,Z1869,Z2691⟩,⟨⟨Z529,(R Z4012 u126 126),Z529,Z529⟩,Z1403,(R u58 Z2137 58),Z2854⟩,⟨⟨Z760,Z4080,Z760,Z760⟩,Z1550,Z2329,(R Z3262 u123 123)⟩,⟨⟨Z976,Z4152,Z976,Z976⟩,(R u65 Z1684 65),(R u121 Z2519 121),Z3572⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3886,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1260 121),(R u70 Z1944 70),Z2753⟩,⟨⟨Z579,Z4031,Z579,Z579⟩,Z1421,(R Z2221 u123 123),Z2904⟩,⟨⟨(R u65 Z826 65),Z4098,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1576,Z2385,Z3278⟩,⟨Z1035,Z1754,Z2583,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1099 70),Z1799,(R Z2645 u123 123)⟩,⟨⟨Z450,Z3944,Z450,Z450⟩,(R (R Z1346 u25 25) u59 59),(R u71 Z2004 71),Z2806⟩,⟨⟨(R u70 Z670 70),Z4051,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1480 u125 125),Z2243,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z895,(R Z4118 u106 106),Z895,Z895⟩,Z1618,Z2427,Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3803,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1155 71),Z1839,Z2678⟩,⟨⟨Z506,Z3974,Z506,Z506⟩,Z1381,Z2059,Z2838⟩,⟨⟨(R u71 Z726 71),Z4068,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1529 u126 126),Z2306,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z937,Z4139,Z937,Z937⟩,Z1638,Z2472,Z3432⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3873,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1210,Z1884,Z2696⟩,⟨⟨Z553,Z4018,Z553,Z553⟩,Z1407,(R (R Z2193 u41 41) u59 59),Z2858⟩,⟨⟨Z775,Z4085,Z775,Z775⟩,Z1562,Z2340,Z3266⟩,⟨⟨Z998,(R Z4156 u126 126),Z998,Z998⟩,Z1718,(R u121 Z2528 121),Z3579⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3910,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u58 Z1289 58),(R u70 Z1950 70),Z2757⟩,⟨⟨Z607,Z4035,Z607,Z607⟩,Z1428,Z2225,Z2909⟩,⟨⟨(R u65 Z834 65),(R Z4102 u106 106),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1582,Z2394,Z3284⟩,⟨Z1043,Z1772,(R Z2591 u122 122),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3760,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1105,Z1825,Z2651⟩,⟨⟨(R Z472 u106 106),Z3950,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1356,Z2019,Z2811⟩,⟨⟨(R u70 Z677 70),Z4056,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1485,Z2259,Z3095⟩,⟨⟨Z902,(R Z4122 u106 106),Z902,Z902⟩,Z1622,Z2456,Z3339⟩⟩,⟨⟨⟨Z141,Z3828,Z141,Z141⟩,Z1170,Z1846,Z2682⟩,⟨⟨Z516,Z3980,Z516,Z516⟩,Z1387,Z2063,Z2843⟩,⟨⟨(R u71 Z732 71),Z4072,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1533 u126 126),Z2313,(R Z3236 u59 59)⟩,⟨⟨Z947,Z4143,Z947,Z947⟩,(R u1 Z1653 1),Z2479,Z3472⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3878,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1215,Z1895,Z2729⟩,⟨⟨Z568,Z4022,Z568,Z568⟩,Z1412,Z2201,Z2881⟩,⟨⟨Z784,Z4090,Z784,Z784⟩,Z1566,Z2345,Z3270⟩,⟨⟨Z1002,(R Z4160 u126 126),Z1002,Z1002⟩,(R Z1741 u106 106),Z2537,Z3613⟩⟩,⟨⟨⟨(R u65 Z402 65),(R Z3917 u106 106),(R u65 Z402 65),(R u65 Z402 65)⟩,Z1306,(R u7 Z1967 7),Z2768⟩,⟨⟨Z616,Z4039,Z616,Z616⟩,Z1457,Z2229,(R u121 Z2943 121)⟩,⟨⟨Z845,Z4106,Z845,Z845⟩,Z1586,Z2410,Z3300⟩,⟨(R Z1053 u69 69),Z1777,Z2613,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3764,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1139 71),Z1829,Z2657⟩,⟨⟨Z478,(R Z3957 u106 106),Z478,Z478⟩,(R Z1372 u123 123),Z2035,Z2815⟩,⟨⟨(R u7 Z691 7),Z4060,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1507,(R Z2270 u106 106),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z916,Z4126,Z916,Z916⟩,Z1626,Z2461,Z3373⟩⟩,⟨⟨⟨Z187,Z3847,Z187,Z187⟩,Z1191,Z1850,Z2687⟩,⟨⟨Z524,(R Z3993 u106 106),Z524,Z524⟩,Z1392,(R u121 Z2107 121),Z2847⟩,⟨⟨Z749,Z4076,Z749,Z749⟩,Z1540,(R Z2325 u125 125),Z3257⟩,⟨⟨Z951,Z4147,Z951,Z951⟩,(R u65 Z1676 65),Z2485,Z3514⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3882,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 Z1252 121),(R u70 Z1935 70),(R Z2748 u125 125)⟩,⟨⟨Z575,Z4027,Z575,Z575⟩,Z1416,Z2214,Z2885⟩,⟨⟨Z790,Z4094,Z790,Z790⟩,Z1571,(R (R Z2378 u106 106) u126 126),Z3274⟩,⟨⟨Z1019,Z4164,Z1019,Z1019⟩,Z1746,Z2571,Z3617⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3926,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1317 u122 122),(R u71 Z1991 71),Z2785⟩,⟨⟨(R Z632 u69 69),Z4043,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1466,Z2233,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z876,Z4110,Z876,Z876⟩,Z1610,Z2416,Z3310⟩,⟨(R u6 Z1060 6),Z1784,(R Z2619 u59 59),Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1093 70),Z1796,(R Z2641 u123 123)⟩,⟨⟨Z424,(R Z3935 u126 126),Z424,Z424⟩,Z1322,(R u71 Z2000 71),(R Z2801 u126 126)⟩,⟨⟨(R u70 Z664 70),Z4048,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1477 u125 125),Z2240,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z889,(R Z4115 u106 106),Z889,Z889⟩,Z1615,Z2422,Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3791,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1150 71),Z1835,Z2675⟩,⟨⟨Z493,Z3968,Z493,Z493⟩,Z1377,Z2049,Z2835⟩,⟨⟨(R u71 Z720 71),Z4065,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1513,(R (R Z2299 u41 41) u61 61),(R u58 Z3176 58)⟩,⟨⟨Z931,Z4131,Z931,Z931⟩,Z1635,Z2467,Z3386⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3862,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1202,Z1879,Z2693⟩,⟨⟨Z550,Z4015,Z550,Z550⟩,Z1404,(R Z2139 u41 41),Z2855⟩,⟨⟨Z766,Z4082,Z766,Z766⟩,Z1553,Z2330,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z977,Z4153,Z977,Z977⟩,(R u65 Z1685 65),(R u121 Z2522 121),Z3575⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3904,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1261 121),(R u70 Z1946 70),Z2754⟩,⟨⟨Z580,Z4032,Z580,Z580⟩,Z1422,(R Z2222 u123 123),Z2906⟩,⟨⟨(R u65 Z828 65),Z4099,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1578,Z2388,Z3279⟩,⟨Z1037,Z1760,Z2586,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1100 70),Z1820,(R Z2646 u123 123)⟩,⟨⟨Z453,Z3946,Z453,Z453⟩,(R Z1347 u59 59),Z2005,Z2807⟩,⟨⟨(R u70 Z673 70),(R Z4052 u106 106),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1481,Z2254,(R u58 Z2972 58)⟩,⟨⟨Z897,(R Z4119 u106 106),Z897,Z897⟩,Z1619,Z2430,Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3823,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1156 71),Z1840,Z2679⟩,⟨⟨Z507,(R Z3975 u126 126),Z507,Z507⟩,Z1383,Z2060,Z2839⟩,⟨⟨(R u71 Z727 71),Z4069,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1530 u126 126),Z2307,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z939,Z4140,Z939,Z939⟩,Z1639,Z2473,Z3434⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3874,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1212,Z1886,Z2698⟩,⟨⟨Z557,Z4019,Z557,Z557⟩,Z1408,(R (R Z2194 u41 41) u59 59),Z2859⟩,⟨⟨Z777,Z4086,Z777,Z777⟩,Z1563,Z2341,Z3267⟩,⟨⟨Z999,Z4157,Z999,Z999⟩,Z1722,(R u121 Z2529 121),Z3591⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3912,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1297,(R u70 Z1951 70),Z2758⟩,⟨⟨Z609,Z4036,Z609,Z609⟩,(R (R Z1450 u25 25) u61 61),Z2226,Z2910⟩,⟨⟨(R u65 Z835 65),Z4103,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1583,Z2399,Z3295⟩,⟨Z1045,Z1773,(R Z2592 u122 122),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3761,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1110,Z1826,Z2653⟩,⟨⟨(R Z473 u106 106),Z3952,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1365,Z2022,Z2812⟩,⟨⟨(R u70 Z679 70),Z4057,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1486,Z2266,Z3096⟩,⟨⟨Z905,Z4123,Z905,Z905⟩,Z1623,Z2458,Z3341⟩⟩,⟨⟨⟨Z161,Z3829,Z161,Z161⟩,Z1181,Z1847,Z2684⟩,⟨⟨Z519,Z3984,Z519,Z519⟩,Z1388,(R u121 Z2102 121),Z2844⟩,⟨⟨Z735,Z4073,Z735,Z735⟩,Z1534,Z2315,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z948,Z4144,Z948,Z948⟩,(R u65 Z1670 65),Z2482,Z3508⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3879,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1246 121),(R Z1900 u69 69),Z2736⟩,⟨⟨Z569,Z4023,Z569,Z569⟩,Z1413,Z2203,Z2882⟩,⟨⟨Z786,(R Z4091 u106 106),Z786,Z786⟩,Z1567,Z2357,Z3271⟩,⟨⟨Z1003,Z4161,Z1003,Z1003⟩,(R Z1743 u106 106),Z2541,Z3614⟩⟩,⟨⟨⟨(R u65 Z403 65),(R Z3918 u106 106),(R u65 Z403 65),(R u65 Z403 65)⟩,Z1307,(R u7 Z1971 7),Z2780⟩,⟨⟨Z622,Z4040,Z622,Z622⟩,Z1460,Z2230,(R u121 Z2944 121)⟩,⟨⟨Z847,Z4107,Z847,Z847⟩,Z1587,Z2411,Z3307⟩,⟨(R Z1054 u69 69),Z1778,(R (R Z2615 u49 49) u59 59),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3784,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1142 71),Z1830,Z2660⟩,⟨⟨Z480,(R Z3958 u106 106),Z480,Z480⟩,(R Z1373 u123 123),Z2039,Z2817⟩,⟨⟨(R u7 Z694 7),(R Z4061 u126 126),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1508,(R Z2271 u106 106),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z925,Z4127,Z925,Z925⟩,Z1628,Z2462,Z3378⟩⟩,⟨⟨⟨Z188,Z3858,Z188,Z188⟩,Z1194,Z1851,Z2688⟩,⟨⟨Z525,(R Z3994 u106 106),Z525,Z525⟩,Z1393,(R u121 Z2109 121),Z2849⟩,⟨⟨Z752,Z4077,Z752,Z752⟩,Z1541,(R Z2326 u125 125),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z968,Z4148,Z968,Z968⟩,(R u65 Z1679 65),Z2486,Z3515⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3883,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 Z1255 121),(R u70 Z1938 70),(R Z2750 u125 125)⟩,⟨⟨Z576,Z4028,Z576,Z576⟩,Z1417,(R Z2217 u123 123),Z2887⟩,⟨⟨Z791,Z4095,Z791,Z791⟩,Z1572,(R (R Z2381 u106 106) u126 126),Z3275⟩,⟨⟨Z1022,(R Z4165 u126 126),Z1022,Z1022⟩,Z1749,Z2577,Z3618⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3928,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1318 u122 122),(R u71 Z1993 71),Z2786⟩,⟨⟨Z633,Z4044,Z633,Z633⟩,Z1468,Z2234,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z878,(R Z4111 u126 126),Z878,Z878⟩,Z1611,Z2418,(R Z3313 u126 126)⟩,⟨(R u6 Z1069 6),Z1786,(R (R Z2620 u49 49) u59 59),Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3724,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1095 70),Z1797,(R Z2642 u123 123)⟩,⟨⟨Z437,(R Z3936 u126 126),Z437,Z437⟩,(R (R Z1344 u25 25) u59 59),(R u71 Z2002 71),(R Z2803 u126 126)⟩,⟨⟨(R u70 Z667 70),Z4049,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1478 u125 125),Z2241,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z892,(R Z4116 u106 106),Z892,Z892⟩,Z1616,Z2424,Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3792,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1152 71),Z1836,Z2676⟩,⟨⟨Z500,Z3970,Z500,Z500⟩,Z1379,Z2051,Z2836⟩,⟨⟨(R u71 Z721 71),(R Z4066 u106 106),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1518,Z2303,(R Z3182 u61 61)⟩,⟨⟨Z933,Z4132,Z933,Z933⟩,Z1636,Z2468,Z3390⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3866,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1204,Z1880,Z2694⟩,⟨⟨Z551,Z4016,Z551,Z551⟩,Z1405,Z2170,Z2856⟩,⟨⟨Z769,Z4083,Z769,Z769⟩,Z1558,Z2332,Z3264⟩,⟨⟨Z980,Z4154,Z980,Z980⟩,Z1687,(R u121 Z2523 121),Z3577⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3906,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1263,(R u70 Z1947 70),Z2755⟩,⟨⟨Z590,Z4033,Z590,Z590⟩,Z1423,Z2223,Z2907⟩,⟨⟨(R u65 Z830 65),(R Z4100 u126 126),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1579,Z2390,Z3280⟩,⟨Z1039,Z1763,(R Z2588 u122 122),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1102 70),Z1823,Z2647⟩,⟨⟨Z459,Z3947,Z459,Z459⟩,Z1353,Z2011,Z2808⟩,⟨⟨(R u70 Z674 70),Z4053,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1482,Z2255,Z3052⟩,⟨⟨Z898,(R Z4120 u106 106),Z898,Z898⟩,Z1620,Z2433,Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3826,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1158,Z1841,Z2680⟩,⟨⟨Z510,(R Z3976 u126 126),Z510,Z510⟩,Z1384,Z2061,Z2840⟩,⟨⟨(R u71 Z729 71),Z4070,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1531 u126 126),Z2309,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z942,Z4141,Z942,Z942⟩,Z1640,Z2474,Z3437⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3875,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1213,Z1889,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z559,Z4020,Z559,Z559⟩,Z1410,(R Z2195 u59 59),Z2878⟩,⟨⟨Z778,(R Z4088 u126 126),Z778,Z778⟩,Z1564,Z2342,Z3268⟩,⟨⟨Z1000,Z4158,Z1000,Z1000⟩,Z1725,(R u121 Z2531 121),Z3603⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3914,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1300,Z1952,Z2764⟩,⟨⟨Z610,(R Z4037 u106 106),Z610,Z610⟩,(R (R Z1451 u25 25) u61 61),Z2227,Z2911⟩,⟨⟨(R u65 Z837 65),Z4104,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1584,Z2401,Z3296⟩,⟨Z1048,Z1774,(R Z2593 u122 122),Z3656⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3762,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1116 7),Z1827,Z2654⟩,⟨⟨Z474,Z3954,Z474,Z474⟩,(R Z1370 u123 123),Z2025,Z2813⟩,⟨⟨Z682,Z4058,Z682,Z682⟩,Z1487,Z2268,Z3097⟩,⟨⟨Z907,Z4124,Z907,Z907⟩,Z1624,Z2459,Z3351⟩⟩,⟨⟨⟨Z162,Z3830,Z162,Z162⟩,Z1184,Z1848,Z2685⟩,⟨⟨Z521,Z3986,Z521,Z521⟩,Z1389,(R u121 Z2104 121),Z2845⟩,⟨⟨Z739,Z4074,Z739,Z739⟩,Z1535,Z2320,Z3246⟩,⟨⟨Z949,(R Z4145 u126 126),Z949,Z949⟩,(R u65 Z1673 65),Z2483,Z3510⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3880,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1249 121),(R Z1901 u69 69),Z2745⟩,⟨⟨Z570,Z4024,Z570,Z570⟩,Z1414,Z2205,Z2883⟩,⟨⟨Z787,Z4092,Z787,Z787⟩,Z1569,Z2359,Z3272⟩,⟨⟨Z1004,Z4162,Z1004,Z1004⟩,(R Z1744 u106 106),Z2568,Z3615⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3920,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1309,(R u7 Z1978 7),Z2782⟩,⟨⟨Z625,Z4041,Z625,Z625⟩,Z1462,Z2231,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z873,Z4108,Z873,Z873⟩,Z1595,Z2412,Z3308⟩,⟨(R Z1055 u69 69),Z1780,(R (R Z2616 u49 49) u59 59),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3786,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1144 71),Z1832,Z2665⟩,⟨⟨Z481,Z3960,Z481,Z481⟩,(R Z1374 u123 123),Z2042,Z2823⟩,⟨⟨(R u7 Z697 7),Z4062,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1509,(R Z2275 u106 106),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z926,Z4128,Z926,Z926⟩,Z1629,Z2463,Z3380⟩⟩,⟨⟨⟨Z189,Z3859,Z189,Z189⟩,Z1196,Z1852,Z2689⟩,⟨⟨Z526,Z4000,Z526,Z526⟩,Z1394,(R Z2112 u106 106),Z2850⟩,⟨⟨Z755,Z4078,Z755,Z755⟩,Z1547,(R Z2327 u125 125),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z973,Z4149,Z973,Z973⟩,(R u65 Z1681 65),Z2487,Z3545⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3884,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u121 Z1257 121),(R u70 Z1940 70),(R Z2751 u125 125)⟩,⟨⟨Z577,Z4029,Z577,Z577⟩,Z1419,(R Z2219 u123 123),Z2890⟩,⟨⟨(R u65 Z821 65),Z4096,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1573,Z2382,Z3276⟩,⟨⟨Z1032,Z4166,Z1032,Z1032⟩,Z1751,Z2579,Z3619⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3930,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1319 u122 122),(R u71 Z1994 71),Z2791⟩,⟨⟨(R u6 Z635 6),Z4045,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1471,Z2235,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z880,Z4112,Z880,Z880⟩,Z1612,Z2419,(R Z3314 u126 126)⟩,⟨(R u70 Z1086 70),Z1789,Z2627,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1097 70),Z1798,(R Z2644 u123 123)⟩,⟨⟨Z448,Z3938,Z448,Z448⟩,(R (R Z1345 u25 25) u59 59),(R u71 Z2003 71),(R Z2805 u126 126)⟩,⟨⟨(R u70 Z668 70),Z4050,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1479 u125 125),Z2242,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z894,(R Z4117 u106 106),Z894,Z894⟩,Z1617,Z2425,Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3801,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1153 71),Z1837,Z2677⟩,⟨⟨Z503,Z3972,Z503,Z503⟩,Z1380,Z2054,Z2837⟩,⟨⟨(R u71 Z723 71),Z4067,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1519,Z2304,Z3211⟩,⟨⟨Z935,(R Z4138 u126 126),Z935,Z935⟩,Z1637,Z2471,Z3422⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3868,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1207,Z1883,Z2695⟩,⟨⟨Z552,Z4017,Z552,Z552⟩,Z1406,(R (R Z2191 u41 41) u59 59),Z2857⟩,⟨⟨Z772,Z4084,Z772,Z772⟩,Z1561,Z2335,Z3265⟩,⟨⟨Z986,Z4155,Z986,Z986⟩,Z1693,(R u121 Z2525 121),Z3578⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3908,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1269,(R u70 Z1949 70),Z2756⟩,⟨⟨Z599,Z4034,Z599,Z599⟩,Z1427,Z2224,Z2908⟩,⟨⟨(R u65 Z832 65),Z4101,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1581,Z2392,Z3281⟩,⟨Z1041,Z1769,(R Z2589 u122 122),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1103 70),Z1824,Z2648⟩,⟨⟨(R Z469 u106 106),Z3948,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1354,Z2016,Z2810⟩,⟨⟨(R u70 Z676 70),Z4055,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1483,Z2257,(R Z3077 u59 59)⟩,⟨⟨Z900,(R (R Z4121 u106 106) u126 126),Z900,Z900⟩,Z1621,Z2435,Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3827,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1163,Z1843,Z2681⟩,⟨⟨Z512,Z3978,Z512,Z512⟩,Z1386,Z2062,Z2841⟩,⟨⟨(R u71 Z730 71),Z4071,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1532 u126 126),Z2311,(R Z3235 u61 61)⟩,⟨⟨Z945,Z4142,Z945,Z945⟩,(R u1 Z1644 1),Z2477,Z3439⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3876,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1214,Z1892,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z566,(R Z4021 u106 106),Z566,Z566⟩,Z1411,Z2200,Z2880⟩,⟨⟨Z781,Z4089,Z781,Z781⟩,Z1565,Z2343,Z3269⟩,⟨⟨Z1001,Z4159,Z1001,Z1001⟩,Z1731,(R u121 Z2532 121),Z3610⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3916,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1303,Z1958,Z2767⟩,⟨⟨Z612,Z4038,Z612,Z612⟩,Z1456,Z2228,(R u121 Z2942 121)⟩,⟨⟨Z840,Z4105,Z840,Z840⟩,Z1585,Z2409,Z3297⟩,⟨(R Z1051 u69 69),Z1775,Z2594,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3763,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1118 7),Z1828,Z2655⟩,⟨⟨Z477,Z3956,Z477,Z477⟩,(R Z1371 u123 123),Z2028,Z2814⟩,⟨⟨(R u7 Z688 7),Z4059,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1494,Z2269,Z3098⟩,⟨⟨Z913,Z4125,Z913,Z913⟩,Z1625,Z2460,Z3372⟩⟩,⟨⟨⟨Z163,Z3832,Z163,Z163⟩,Z1187,Z1849,Z2686⟩,⟨⟨Z522,Z3991,Z522,Z522⟩,Z1390,(R u121 Z2106 121),Z2846⟩,⟨⟨Z746,(R Z4075 u126 126),Z746,Z746⟩,Z1538,(R Z2323 u125 125),Z3247⟩,⟨⟨Z950,Z4146,Z950,Z950⟩,(R u65 Z1675 65),Z2484,Z3512⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3881,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1251 121),(R u6 Z1918 6),(R Z2747 u125 125)⟩,⟨⟨Z574,Z4026,Z574,Z574⟩,Z1415,Z2209,Z2884⟩,⟨⟨Z789,Z4093,Z789,Z789⟩,Z1570,(R (R Z2376 u106 106) u126 126),Z3273⟩,⟨⟨Z1013,(R Z4163 u126 126),Z1013,Z1013⟩,(R Z1745 u106 106),Z2570,Z3616⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3924,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1312,(R u71 Z1988 71),Z2783⟩,⟨⟨(R Z627 u69 69),Z4042,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1465,Z2232,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z875,Z4109,Z875,Z875⟩,Z1609,Z2414,Z3309⟩,⟨(R Z1056 u69 69),Z1783,(R (R Z2618 u49 49) u59 59),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3787,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1146 71),Z1833,Z2666⟩,⟨⟨Z484,Z3964,Z484,Z484⟩,Z1375,Z2045,Z2833⟩,⟨⟨(R u7 Z703 7),Z4063,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1510,Z2276,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z928,Z4129,Z928,Z928⟩,Z1630,Z2464,Z3382⟩⟩,⟨⟨⟨Z190,Z3860,Z190,Z190⟩,Z1198,Z1860,Z2690⟩,⟨⟨Z527,(R Z4011 u126 126),Z527,Z527⟩,Z1402,Z2135,Z2853⟩,⟨⟨Z758,(R Z4079 u106 106),Z758,Z758⟩,Z1549,(R Z2328 u125 125),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z975,(R Z4151 u126 126),Z975,Z975⟩,(R u65 Z1682 65),(R u121 Z2516 121),Z3546⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3885,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 Z1258 121),(R u70 Z1941 70),(R Z2752 u125 125)⟩,⟨⟨Z578,(R Z4030 u126 126),Z578,Z578⟩,Z1420,(R Z2220 u123 123),Z2897⟩,⟨⟨(R u65 Z824 65),Z4097,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1575,Z2383,Z3277⟩,⟨⟨Z1034,(R Z4167 u126 126),Z1034,Z1034⟩,Z1752,Z2580,Z3620⟩⟩,⟨⟨⟨Z417,Z3932,Z417,Z417⟩,(R Z1320 u122 122),(R u71 Z1997 71),Z2792⟩,⟨⟨(R u6 Z648 6),(R Z4046 u126 126),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1475,Z2236,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z884,(R Z4113 u106 106),Z884,Z884⟩,Z1613,Z2420,(R Z3316 u126 126)⟩,⟨(R u70 Z1089 70),Z1794,Z2630,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1095575 ok1095575)
