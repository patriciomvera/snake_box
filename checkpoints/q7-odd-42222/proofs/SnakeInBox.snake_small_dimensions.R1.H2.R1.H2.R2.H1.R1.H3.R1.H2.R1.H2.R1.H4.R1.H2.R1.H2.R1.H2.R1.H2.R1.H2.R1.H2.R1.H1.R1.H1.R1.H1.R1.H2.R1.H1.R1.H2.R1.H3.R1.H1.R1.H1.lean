import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506547) (lf 155653) (lf 155653)) (lf 53330676293661) (lf 4362592287) (lf 7315742763)) (node (node (lf 110512261177481) (lf 10201194520) (lf 110512261177481) (lf 110512261177481)) (lf 99517413499013) (lf 12101424440460528091144) (lf 8389615707)) (node (node (lf 1220629) (lf 15302295604) (lf 1220629) (lf 1220629)) (lf 130303739125925) (lf 1008921229322190992) (lf 3522841)) (node (node (lf 1269787) (lf 16912449615) (lf 1269787) (lf 1269787)) (lf 417827) (lf 53332690034775) (lf 3211591))) (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (lf 123705863938201) (lf 1441187619047604256) (lf 130307497500845)) (node (node (lf 918828891648401540) (lf 10469629980) (lf 918828891648401540) (lf 918828891648401540)) (lf 127005338443943) (lf 876623) (lf 2089198)) (node (node (lf 86321931657363) (lf 138550948364346) (lf 86321931657363) (lf 86321931657363)) (lf 7449468971) (lf 52232641372183) (lf 3227941)) (node (node (lf 1279039888305635348) (lf 16644866168) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 101716973625493) (lf 1013430876934635680) (lf 3211601))) (node (node (node (lf 13221601413) (lf 12483354682) (lf 13221601413) (lf 13221601413)) (lf 6644129827) (lf 680003) (lf 7315529777)) (node (node (lf 1187857) (lf 11274936360) (lf 1187857) (lf 1187857)) (lf 6789194545579406164104) (lf 7315496973) (lf 3416479)) (node (node (lf 84023517438318590189256710) (lf 1695811) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 26941189365801) (lf 136903762043081) (lf 3522861)) (node (lf 990878240020267148) (lf 136901614280873) (lf 1044961022799544484) (lf 3277151))) (node (node (node (lf 40133852209157) (lf 15436144742) (lf 40133852209157) (lf 40133852209157)) (lf 29139809902597) (lf 1026932878448541828) (lf 1728691)) (node (node (lf 14027071633) (lf 117659287601196) (lf 14027071633) (lf 14027071633)) (lf 102816082665643) (lf 1712335) (lf 3244303)) (node (node (lf 1261025489527668744) (lf 13893173320) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 91880723694654925561987088) (lf 14832853203) (lf 3440955)) (node (lf 10671579287) (lf 11585104749883086422042) (lf 1071984270166769830) (lf 3195245)))) (node (node (node (node (lf 548899) (lf 3408249) (lf 548899) (lf 548899)) (lf 53330676293649) (lf 106115691405487) (lf 109412288176133265261609002)) (node (node (lf 7379454317793297612932) (lf 15302066200) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 6641602578041397330052) (lf 119310502125765) (lf 13946297033705294348346)) (node (node (lf 1946329107) (lf 17047126068) (lf 1946329107) (lf 1946329107)) (lf 130303739076749) (lf 679955) (lf 3326235)) (node (node (lf 10404369013426501148690) (lf 123159664394326) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12148170915) (lf 12913148743045081579550) (lf 3375433))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (lf 106113677861009) (lf 1441187619047604256) (lf 138554371571884)) (node (node (lf 385055) (lf 15302098972) (lf 385055) (lf 385055)) (lf 1384489) (lf 1695949) (lf 17114710206)) (node (node (lf 99516339658901) (lf 109964048269376) (lf 99516339658901) (lf 99516339658901)) (lf 11879702699) (lf 1540282755446259734) (lf 3309863)) (node (node (lf 88521223397517) (lf 138553901154406) (lf 88521223397517) (lf 88521223397517)) (lf 99517749035156) (lf 13060772241828601151522) (lf 3424597))) (node (node (node (lf 7231862348606289805445) (lf 1105987) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12013838499) (lf 1728707) (lf 1657385143260282928)) (node (node (lf 3288473609) (lf 15302197288) (lf 3288473609) (lf 3288473609)) (lf 8560118009301034123400) (lf 14832738501) (lf 3547567)) (node (node (lf 118208171532435) (lf 14362894422) (lf 118208171532435) (lf 118208171532435)) (lf 3288719401) (lf 123709622395033) (lf 3424565)) (node (lf 2214846487) (lf 136902151184537) (lf 61029808365639) (lf 3408225))) (node (node (node (lf 40134926016521) (lf 16912539772) (lf 40134926016521) (lf 40134926016521)) (lf 95119098552483) (lf 98531217785703672605851654) (lf 3080313)) (node (node (lf 1543675923) (lf 136350985551916) (lf 1543675923) (lf 1543675923)) (lf 102266259734699) (lf 5436448841) (lf 3358995)) (node (node (lf 88520954912905) (lf 136352864600136) (lf 88520954912905) (lf 88520954912905)) (lf 106114751766697) (lf 139103322218715) (lf 3350935)) (node (lf 1318945) (lf 102816351084699) (lf 128108608659625) (lf 3309935)))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 1335429) (lf 1335429)) (lf 88521357631641) (lf 140200686117023) (lf 68726792478765)) (node (node (lf 9887797121270329483268) (lf 92369446043676) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 56627600613411) (lf 128107668971721) (lf 25502392442)) (node (node (lf 1946361877) (lf 109963645616186) (lf 1946361877) (lf 1946361877)) (lf 1062944631225090188) (lf 14698569875) (lf 3178785)) (node (node (lf 102814874558611) (lf 138552827412566) (lf 102814874558611) (lf 102814874558611)) (lf 837768498751226002) (lf 1585320401457250336) (lf 3490121))) (node (node (node (lf 4630683653) (lf 10470088732) (lf 4630683653) (lf 4630683653)) (lf 8264866511433774596240) (lf 869299194036617376) (lf 7449927727)) (node (node (lf 1187975) (lf 17046929436) (lf 1187975) (lf 1187975)) (lf 10920688686960707141640) (lf 1794243) (lf 3227907)) (node (node (lf 810731505810817156) (lf 123158187999296) (lf 810731505810817156) (lf 810731505810817156)) (lf 11745452199) (lf 118761685926086) (lf 3457321)) (node (node (lf 121506572230797) (lf 17047715964) (lf 121506572230797) (lf 121506572230797)) (lf 170428463464486) (lf 1035953273856082082) (lf 3359063))) (node (node (node (lf 319495) (lf 1105999) (lf 319495) (lf 319495)) (lf 15235113123) (lf 4899512325) (lf 1007699)) (node (node (lf 5436219409) (lf 98967589650476) (lf 5436219409) (lf 5436219409)) (lf 58827026571307) (lf 14832738445) (lf 3227913)) (node (node (lf 1253401) (lf 1867971) (lf 1253401) (lf 1253401)) (lf 3288703017) (lf 1008925627905540248) (lf 3359031)) (node (lf 4228112411) (lf 1116998273120764056) (lf 1612349146651181094) (lf 3514795))) (node (node (node (lf 79791760605864921497911300) (lf 92369177608216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 125905692565667) (lf 8486430125394151096454) (lf 136904835801273)) (node (node (lf 10403094675) (lf 105565196386356) (lf 10403094675) (lf 10403094675)) (lf 11068262641749675245580) (lf 5436416017) (lf 3227927)) (node (node (lf 119309428007061) (lf 14362992726) (lf 119309428007061) (lf 119309428007061)) (lf 797232803100295312) (lf 123709890863261) (lf 3473729)) (node (lf 35736342749209) (lf 104466155389082) (lf 136904835899593) (lf 3441009)))) (node (node (node (node (lf 1335443) (lf 3277179) (lf 1335443) (lf 1335443)) (lf 123705863954585) (lf 1144019871287591070) (lf 68726792233005)) (node (node (lf 112710479126669) (lf 105563585773596) (lf 112710479126669) (lf 112710479126669)) (lf 6912598055) (lf 8560262138234951729288) (lf 2072812)) (node (node (lf 1946329093) (lf 123157785346106) (lf 1946329093) (lf 1946329093)) (lf 4228259887) (lf 186922480205844) (lf 3326241)) (node (node (lf 120409073868947) (lf 136354475212896) (lf 120409073868947) (lf 120409073868947)) (lf 1387137825643986964) (lf 123709823844560) (lf 3244363))) (node (node (node (lf 11074084997) (lf 11543830572) (lf 11074084997) (lf 11074084997)) (lf 2885984291) (lf 106115221553312) (lf 131407076245678)) (node (node (lf 1433735) (lf 105564391079976) (lf 1433735) (lf 1433735)) (lf 1333091880732491784) (lf 7315529805) (lf 3293443)) (node (node (lf 2080579607) (lf 138551351017536) (lf 2080579607) (lf 2080579607)) (lf 16040452263) (lf 118211594469526) (lf 3260715)) (node (lf 720662262378037388) (lf 106115288703145) (lf 130307766132901) (lf 3490135))) (node (node (node (lf 1368199) (lf 15033171975) (lf 1368199) (lf 1368199)) (lf 29139809902627) (lf 125907840311429) (lf 679987)) (node (node (lf 10805715081) (lf 13087637548) (lf 10805715081) (lf 10805715081)) (lf 10994520702001000833058) (lf 663631) (lf 3195149)) (node (node (lf 18143619751945) (lf 16913031292) (lf 18143619751945) (lf 18143619751945)) (lf 35737416572945) (lf 1794139) (lf 3506487)) (node (lf 6375858207) (lf 11584834533905444192282) (lf 131407277777095) (lf 3408231))) (node (node (node (lf 110511187370117) (lf 105563317338136) (lf 110511187370117) (lf 110511187370117)) (lf 125905692598437) (lf 40136939708425) (lf 136904768684216)) (node (node (lf 12013723795) (lf 12080242740) (lf 12013723795) (lf 12013723795)) (lf 97318390292645) (lf 123709085556881) (lf 3408153)) (node (node (lf 7969822190145161576596) (lf 15435874383) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959857203) (lf 1008927827197264028) (lf 3178821)) (node (lf 35736342732825) (lf 4362592315) (lf 1117020816129425608) (lf 3539313))))) (node (node (node (node (node (lf 286725) (lf 3539315) (lf 286725) (lf 286725)) (lf 35736342700049) (lf 4228341807) (lf 7449960547)) (node (node (lf 110512261243017) (lf 13892780056) (lf 110512261243017) (lf 110512261243017)) (lf 125906229502117) (lf 1477220814650114056) (lf 8389615675)) (node (node (lf 15944596496403) (lf 126455917625396) (lf 15944596496403) (lf 15944596496403)) (lf 130303739125901) (lf 1728595) (lf 3195163)) (node (node (lf 32437673631771) (lf 16913129596) (lf 32437673631771) (lf 32437673631771)) (lf 417811) (lf 53332690001951) (lf 3227975))) (node (node (node (lf 872488965) (lf 3473789) (lf 872488965) (lf 872488965)) (lf 106113677893777) (lf 175926223028272) (lf 139104127393965)) (node (node (lf 918828892453707908) (lf 13892812828) (lf 918828892453707908) (lf 918828892453707908)) (lf 783718705347707014) (lf 876611) (lf 17114710206)) (node (node (lf 99516071190675) (lf 17047175226) (lf 99516071190675) (lf 99516071190675)) (lf 4228243495) (lf 1540282755446358086) (lf 3309861)) (node (node (lf 1279039888305635340) (lf 16913301628) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 101167217918116) (lf 1859683) (lf 3342673))) (node (node (node (lf 11074183301) (lf 12885426183) (lf 11074183301) (lf 11074183301)) (lf 87650737709102135901454371) (lf 811075) (lf 202317522370640)) (node (node (lf 2214731789) (lf 13892911144) (lf 2214731789) (lf 2214731789)) (lf 8560118009301034123428) (lf 14832771277) (lf 3449251)) (node (node (lf 87421443301523) (lf 1597519) (lf 87421443301523) (lf 87421443301523)) (lf 35737416622125) (lf 119311441666201) (lf 3178801)) (node (lf 990879889489035404) (lf 136901614280857) (lf 1062975421309026468) (lf 3318163))) (node (node (node (lf 40134925950981) (lf 16643981319) (lf 40134925950981) (lf 40134925950981)) (lf 29140078338053) (lf 1630279) (lf 15168323762)) (node (node (lf 14027202705) (lf 123156845821996) (lf 14027202705) (lf 14027202705)) (lf 102815948431523) (lf 1695943) (lf 3260687)) (node (node (lf 88520954929301) (lf 117661166649416) (lf 88520954929301) (lf 88520954929301)) (lf 97318524526761) (lf 14832853147) (lf 3522875)) (node (lf 12819095707) (lf 105015911276715) (lf 1071983720075411622) (lf 3211631)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424633) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 87045020344130017658339344) (lf 106115691405471) (lf 1941613)) (node (node (lf 24740957888517) (lf 136349643374616) (lf 24740957888517) (lf 24740957888517)) (lf 8412490009117514285188) (lf 128107132035271) (lf 2072701)) (node (node (lf 3556941843) (lf 105565599039546) (lf 3556941843) (lf 3556941843)) (lf 792728653582860428) (lf 6107619411) (lf 3391773)) (node (node (lf 87421711769747) (lf 15302574166) (lf 87421711769747) (lf 87421711769747)) (lf 12148170899) (lf 1843297) (lf 3408201))) (node (node (node (lf 1409392645) (lf 10200743943) (lf 1409392645) (lf 1409392645)) (lf 123705863905425) (lf 175926222913568) (lf 1957999)) (node (node (lf 647199) (lf 126454307012636) (lf 647199) (lf 647199)) (lf 26940786663461) (lf 1679555) (lf 3162371)) (node (node (lf 99516071190661) (lf 12885549120) (lf 99516071190661) (lf 99516071190661)) (lf 11879702695) (lf 119311441748167) (lf 3375401)) (node (node (lf 121506840682651) (lf 17047535718) (lf 121506840682651) (lf 121506840682651)) (lf 101167217803412) (lf 15504023779) (lf 3473749))) (node (node (node (lf 1105927) (lf 1597575) (lf 1105927) (lf 1105927)) (lf 15235063971) (lf 1859779) (lf 202317522141232)) (node (node (lf 5435957257) (lf 136350717116456) (lf 5435957257) (lf 5435957257)) (lf 8560118009301034107016) (lf 15906480325) (lf 3383707)) (node (node (lf 711652314142883974) (lf 15033172035) (lf 711652314142883974) (lf 711652314142883974)) (lf 4362477615) (lf 136904298930329) (lf 3473717)) (node (lf 4228128799) (lf 136901614182553) (lf 56631493189671) (lf 3440993))) (node (node (node (lf 40134926082057) (lf 2080775) (lf 40134926082057) (lf 40134926082057)) (lf 99517145063587) (lf 98531217821735768159698950) (lf 3080313)) (node (node (lf 1812127763) (lf 138550008840236) (lf 1812127763) (lf 1812127763)) (lf 102266259726498) (lf 6510223437) (lf 3227925)) (node (node (lf 101715631349909) (lf 138551887888456) (lf 101715631349909) (lf 101715631349909)) (lf 97318390276241) (lf 123709890977949) (lf 3375425)) (node (lf 18144022470681) (lf 855786745484361882) (lf 136904835915977) (lf 3342703)))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 1597573) (lf 1597573)) (lf 106113677910173) (lf 140200551866543) (lf 8389501005)) (node (node (lf 86321394720901) (lf 94568469331996) (lf 86321394720901) (lf 86321394720901)) (lf 3154452519) (lf 8560262142083443769540) (lf 208915598884972)) (node (node (lf 1677893637) (lf 12482895930) (lf 1677893637) (lf 1677893637)) (lf 1062946280693858444) (lf 981902380672499858) (lf 3211553)) (node (node (lf 120407060603027) (lf 17047404630) (lf 120407060603027) (lf 120407060603027)) (lf 1482805) (lf 193520556818464) (lf 3539273))) (node (node (node (lf 4630814725) (lf 11274616839) (lf 4630814725) (lf 4630814725)) (lf 8265006124671624773776) (lf 106115624272048) (lf 13503516619794991923246)) (node (node (lf 1302673) (lf 94569274638376) (lf 1302673) (lf 1302673)) (lf 1333091880732508196) (lf 119860593524930) (lf 3252619)) (node (node (lf 810733704834072708) (lf 15302393920) (lf 810733704834072708) (lf 810733704834072708)) (lf 12819226795) (lf 118761685926038) (lf 3506473)) (node (lf 121506840682645) (lf 170428463464470) (lf 130307766132963) (lf 3408215))) (node (node (node (lf 581639) (lf 1695879) (lf 581639) (lf 581639)) (lf 8338730055520019054755) (lf 11953832472922519257092) (lf 1007667)) (node (node (lf 10805715085) (lf 102266124582956) (lf 10805715085) (lf 10805715085)) (lf 32438613270563) (lf 15906480269) (lf 3293449)) (node (node (lf 18143619768341) (lf 16643981379) (lf 18143619768341) (lf 18143619768341)) (lf 35737416605713) (lf 1117015867454570648) (lf 3408183)) (node (lf 6375596059) (lf 1116994424494424216) (lf 1612345298024710182) (lf 3539297))) (node (node (node (lf 84122371432581) (lf 94568200896536) (lf 84122371432581) (lf 84122371432581)) (lf 125906229436579) (lf 8486466157489704943750) (lf 16712007896)) (node (node (lf 12013707411) (lf 12080144436) (lf 12013707411) (lf 12013707411)) (lf 11068532859376786292772) (lf 6510223377) (lf 3277079)) (node (node (lf 119309428072601) (lf 15033172047) (lf 119309428072601) (lf 119309428072601)) (lf 864788446912512144) (lf 139103322218653) (lf 3506497)) (node (lf 53328528793625) (lf 102816283967642) (lf 136904835899561) (lf 3457393)))) (node (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (lf 123708011454623) (lf 1144019321196232862) (lf 13429788191944845393964)) (node (node (lf 95118293049477) (lf 10469531676) (lf 95118293049477) (lf 95118293049477)) (lf 88859811084653856798556166) (lf 8560262142083443753096) (lf 2072796)) (node (node (lf 3557007381) (lf 15302344762) (lf 3557007381) (lf 3557007381)) (lf 7449485359) (lf 186922480205844) (lf 3359011)) (node (node (lf 981871590655615122) (lf 138553498501216) (lf 981871590655615122) (lf 981871590655615122)) (lf 1387137825643986964) (lf 123709823844512) (lf 3260747))) (node (node (node (lf 13221568645) (lf 12080021511) (lf 13221568645) (lf 13221568645)) (lf 3422855203) (lf 1597507) (lf 139654017433774)) (node (node (lf 1433759) (lf 11274838056) (lf 1433759) (lf 1433759)) (lf 97318121824393) (lf 5436448781) (lf 3326211)) (node (node (lf 5838675991) (lf 17047224384) (lf 5838675991) (lf 5838675991)) (lf 16040583343) (lf 123709622509769) (lf 3309867)) (node (lf 8117288054694580748428) (lf 106115288703129) (lf 1062977070778040516) (lf 3539287))) (node (node (node (lf 1630343) (lf 15033491552) (lf 1630343) (lf 1630343)) (lf 29140078338083) (lf 1026932878649893058) (lf 1666398938913718322)) (node (node (lf 11879456905) (lf 109962706092076) (lf 11879456905) (lf 11879456905)) (lf 10994736874783114616866) (lf 647239) (lf 3326221)) (node (node (lf 1261025489527685140) (lf 2080835) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 4362477609) (lf 6376087635) (lf 3522871)) (node (lf 10805829787) (lf 11585104751532957909034) (lf 1071984270166999238) (lf 3457383))) (node (node (node (lf 110512261111941) (lf 10201096216) (lf 110512261111941) (lf 110512261111941)) (lf 99517145063557) (lf 44535120453641) (lf 136904768684216)) (node (node (lf 14161207443) (lf 13893009460) (lf 14161207443) (lf 14161207443)) (lf 97318390292621) (lf 123709085524113) (lf 3424537)) (node (node (lf 7969822186296669536392) (lf 15436734566) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3557187619) (lf 1135030266232520860) (lf 3195205)) (node (lf 53328528777241) (lf 35738356244527) (lf 1049465172316979368) (lf 3359091))))) (node (node (node (node (node (lf 286727) (lf 3252619) (lf 286727) (lf 286727)) (lf 53328528744465) (lf 4228341791) (lf 8255299691)) (node (node (lf 7379382255801213173892) (lf 117657945423896) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 125905692565637) (lf 1477224663142154248) (lf 8255266875)) (node (node (lf 1677893651) (lf 136351522422836) (lf 1677893651) (lf 1677893651)) (lf 130304007577765) (lf 712787) (lf 3244315)) (node (node (lf 32437539397651) (lf 2080847) (lf 32437539397651) (lf 32437539397651)) (lf 3959840803) (lf 105784551419033653416149022) (lf 3260743))) (node (node (node (lf 1409359877) (lf 3506557) (lf 1409359877) (lf 1409359877)) (lf 123705863938193) (lf 175926223028256) (lf 138554371768524)) (node (node (lf 385041) (lf 117658213859356) (lf 385041) (lf 385041)) (lf 1035923583082487942) (lf 876635) (lf 2089150)) (node (node (lf 99516339626131) (lf 12885450816) (lf 99516339626131) (lf 99516339626131)) (lf 7449468967) (lf 1540282755446358038) (lf 3211559)) (node (node (lf 1279039888305586188) (lf 2080996) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 101167217918100) (lf 7181492323) (lf 3375445))) (node (node (node (lf 13221666949) (lf 12886007872) (lf 13221666949) (lf 13221666949)) (lf 11208532131) (lf 1614019) (lf 202317522370608)) (node (node (lf 5435957261) (lf 117659019165736) (lf 5435957261) (lf 5435957261)) (lf 8560081976655523119240) (lf 15906513101) (lf 3482023)) (node (node (lf 118207768879251) (lf 1695939) (lf 118207768879251) (lf 118207768879251)) (lf 3288719405) (lf 136903762043033) (lf 3375413)) (node (lf 1302559) (lf 106115288604825) (lf 1062977070777794724) (lf 3342687))) (node (node (node (lf 22541666230281) (lf 16644104312) (lf 22541666230281) (lf 22541666230281)) (lf 10773096719422698307588) (lf 56630687899719) (lf 2039929)) (node (node (lf 7674638256168252833928) (lf 15302230060) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816082649251) (lf 1958095) (lf 3293455)) (node (node (lf 119307817394327) (lf 123158724870216) (lf 119307817394327) (lf 119307817394327)) (lf 106114751783085) (lf 14698569883) (lf 3211583)) (node (lf 12819095703) (lf 105015911276699) (lf 136904835916005) (lf 3244399)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (lf 87046200935750735069642768) (lf 140200686117051) (lf 8389501035)) (node (node (lf 42334217805837) (lf 138548666662936) (lf 42334217805837) (lf 42334217805837)) (lf 1368103) (lf 128107668906183) (lf 208915598884972)) (node (node (lf 15944596496389) (lf 12482797626) (lf 15944596496389) (lf 15944596496389)) (lf 1062946280693907620) (lf 14698602707) (lf 3490077)) (node (node (lf 102815008792731) (lf 126458199326806) (lf 102815008792731) (lf 102815008792731)) (lf 12550824099) (lf 53332689952801) (lf 3424585))) (node (node (node (lf 2483134469) (lf 10201653272) (lf 2483134469) (lf 2483134469)) (lf 123708011454617) (lf 106115691389105) (lf 7449960551)) (node (node (lf 647215) (lf 136349911810076) (lf 647215) (lf 647215)) (lf 22542605918217) (lf 1794253) (lf 3187075)) (node (node (lf 99516339626117) (lf 13893107776) (lf 99516339626117) (lf 99516339626117)) (lf 12819243183) (lf 119311441748119) (lf 3408169)) (node (node (lf 86322065875085) (lf 138555109113976) (lf 86322065875085) (lf 86322065875085)) (lf 4228276263) (lf 15369789603) (lf 3490133))) (node (node (node (lf 73735) (lf 13422362631) (lf 73735) (lf 73735)) (lf 11476983971) (lf 1613893) (lf 202317387923504)) (node (node (lf 3288604689) (lf 138549740404776) (lf 3288604689) (lf 3288604689)) (lf 1400875) (lf 13758931085) (lf 3178761)) (node (node (lf 963853893275631750) (lf 15033983072) (lf 963853893275631750) (lf 963853893275631750)) (lf 35737416605737) (lf 136903761928345) (lf 3506485)) (node (lf 6375612447) (lf 864792845361676440) (lf 61029808136231) (lf 3473761))) (node (node (node (lf 79790579942186610048679940) (lf 2080903) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 125905424130211) (lf 127008023060679) (lf 3080313)) (node (node (lf 82814444134824463330082835) (lf 17047060524) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1417261) (lf 6510223433) (lf 3277077)) (node (node (lf 119307817394325) (lf 17047289928) (lf 119307817394325) (lf 119307817394325)) (lf 106114751766673) (lf 139103053766813) (lf 3408193)) (node (lf 35736342749213) (lf 104466155454634) (lf 136904835915945) (lf 3375473)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (lf 123705863954589) (lf 140200551866527) (lf 8389500973)) (node (node (lf 95117487743109) (lf 98966515908636) (lf 95117487743109) (lf 95117487743109)) (lf 6912548903) (lf 7969930299079227113608) (lf 25502392428)) (node (node (lf 3556974613) (lf 13893058618) (lf 3556974613) (lf 3556974613)) (lf 3288719403) (lf 22817685572) (lf 3244321)) (node (node (lf 120409073885339) (lf 15302656096) (lf 120409073885339) (lf 120409073885339)) (lf 169328347856932) (lf 1585320401457250336) (lf 3162443))) (node (node (node (lf 78582687194285503361908741) (lf 11275395112) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1335331) (lf 106115624272032) (lf 140203773452463)) (node (node (lf 1433745) (lf 98967321215016) (lf 1433745) (lf 1433745)) (lf 1333088032240467976) (lf 1679437) (lf 3260675)) (node (node (lf 1237015) (lf 126456722931776) (lf 1237015) (lf 1237015)) (lf 16040452267) (lf 972895731106496662) (lf 3522857)) (node (lf 121506840682637) (lf 170427658059798) (lf 130307497681093) (lf 3424599))) (node (node (node (lf 1122439) (lf 14362001415) (lf 1122439) (lf 1122439)) (lf 1351717) (lf 125907840344261) (lf 811091)) (node (node (lf 11879456909) (lf 105564659515436) (lf 11879456909) (lf 11879456909)) (lf 58826892337187) (lf 8707854109071898083468) (lf 3326217)) (node (node (lf 13745439023113) (lf 16644595832) (lf 13745439023113) (lf 13745439023113)) (lf 4362477613) (lf 1117012018962432152) (lf 3424567)) (node (lf 4228112407) (lf 1116998273120665752) (lf 1612349146650951718) (lf 3342691))) (node (node (node (lf 92918464454789) (lf 98966247473176) (lf 92918464454789) (lf 92918464454789)) (lf 99517413531813) (lf 1646665) (lf 16712007864)) (node (node (lf 14161191059) (lf 13087703092) (lf 14161191059) (lf 14161191059)) (lf 11068532859376786292748) (lf 101553310987325458780586000) (lf 3326231)) (node (node (lf 6789122479188201341064) (lf 1867855) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1466419) (lf 139103053652125) (lf 3522881)) (node (lf 53330676293663) (lf 855786745484361882) (lf 128108474212521) (lf 3482023)))) (node (node (node (node (lf 1597603) (lf 3391869) (lf 1597603) (lf 1597603)) (lf 88521223381137) (lf 1581121) (lf 139104127590605)) (node (node (lf 112710479093893) (lf 13087506460) (lf 112710479093893) (lf 112710479093893)) (lf 96218610196643) (lf 647245) (lf 16980476124)) (node (node (lf 3556941829) (lf 126456320278586) (lf 3556941829) (lf 3556941829)) (lf 3154468903) (lf 22817570836) (lf 3178789)) (node (node (lf 981886983952621714) (lf 17047486560) (lf 981886983952621714) (lf 981886983952621714)) (lf 169328347742228) (lf 123709823778976) (lf 3293515))) (node (node (node (lf 10000375941) (lf 12080701492) (lf 10000375941) (lf 10000375941)) (lf 6644080675) (lf 565315) (lf 7449976881)) (node (node (lf 1695903) (lf 13087604776) (lf 1695903) (lf 1695903)) (lf 101716168335497) (lf 7315497029) (lf 3350935)) (node (node (lf 5838659603) (lf 13422362691) (lf 5838659603) (lf 5838659603)) (lf 8781505959783715651750) (lf 136904298930391) (lf 3391789)) (node (lf 990879889489084564) (lf 136902151184565) (lf 1062977070778040484) (lf 3211615))) (node (node (node (lf 1122313) (lf 1867783) (lf 1122313) (lf 1122313)) (lf 29140078370853) (lf 918844288368394372) (lf 1859795)) (node (node (lf 14026940553) (lf 11543371820) (lf 14026940553) (lf 14026940553)) (lf 10994736881380318601250) (lf 778319) (lf 3162383)) (node (node (lf 1261021641035644936) (lf 2080963) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 3288670225) (lf 6376087579) (lf 3359035)) (node (lf 10805829783) (lf 11585104751532957909018) (lf 1071984270166999206) (lf 3359083))) (node (node (node (lf 92919001391241) (lf 13087473688) (lf 92919001391241) (lf 92919001391241)) (lf 125906229469349) (lf 44535120437257) (lf 136904768684216)) (node (node (lf 14161240211) (lf 117659824472116) (lf 14161240211) (lf 14161240211)) (lf 130304007577771) (lf 1008921229322191048) (lf 3473689)) (node (node (lf 7969822190145161576584) (lf 16643981391) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3557187603) (lf 1135028616763637916) (lf 3227973)) (node (lf 35736342732817) (lf 35738356244511) (lf 1117020816129196200) (lf 3391859))))) (node (node (node (node (node (lf 286739) (lf 3375481) (lf 286739) (lf 286739)) (lf 53330676293657) (lf 11732417495893935505438) (lf 7449960491)) (node (node (lf 7379454313395251101828) (lf 123155503644696) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 125906229436549) (lf 1477224663142137864) (lf 8255135803)) (node (node (lf 29139004465171) (lf 138550545711156) (lf 29139004465171) (lf 29139004465171)) (lf 130304007577741) (lf 745555) (lf 3277083)) (node (node (lf 10404368998033204142098) (lf 2080975) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12550840499) (lf 12913153249393756454942) (lf 3342663))) (node (node (node (lf 2483101701) (lf 3539325) (lf 2483101701) (lf 2483101701)) (lf 123708011454621) (lf 1441187619047604256) (lf 130307430383788)) (node (node (lf 647185) (lf 123155772080156) (lf 647185) (lf 647185)) (lf 1035923583015338118) (lf 12175328519692063703106) (lf 17114710206)) (node (node (lf 86321931657349) (lf 13087801408) (lf 86321931657349) (lf 86321931657349)) (lf 7449600047) (lf 1540278906820018198) (lf 3227943)) (node (node (lf 88521223397525) (lf 136354877866086) (lf 88521223397525) (lf 88521223397525)) (lf 828761849185206420) (lf 6913024035) (lf 3391829))) (node (node (node (lf 13221798021) (lf 1597447) (lf 13221798021) (lf 13221798021)) (lf 11476967587) (lf 1630403) (lf 1657385143260282928)) (node (node (lf 2214731785) (lf 123156577386536) (lf 2214731785) (lf 2214731785)) (lf 8560118005452542083208) (lf 14027432077) (lf 3514795)) (node (node (lf 118208171548823) (lf 14362001475) (lf 118208171548823) (lf 118208171548823)) (lf 35737416622121) (lf 136904298930377) (lf 3391797)) (node (lf 2214846491) (lf 136902151184553) (lf 1892455) (lf 3375457))) (node (node (node (lf 40133852274697) (lf 16912449543) (lf 40133852274697) (lf 40133852274697)) (lf 10773132750418740527108) (lf 98530627489893313900199942) (lf 3080313)) (node (node (lf 1204243) (lf 126455380754476) (lf 1204243) (lf 1204243)) (lf 95669055742114) (lf 1712209) (lf 3326223)) (node (node (lf 119307280507017) (lf 15302459464) (lf 119307280507017) (lf 119307280507017)) (lf 106114751783081) (lf 120960977617050) (lf 3277119)) (node (lf 855771900802187414) (lf 105015911211163) (lf 128108608659657) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 1204357) (lf 1204357)) (lf 87046201075363972919820304) (lf 140200686117039) (lf 7315742765)) (node (node (lf 9887797112474236461060) (lf 17046896664) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 2751782947) (lf 119311039013061) (lf 208915598884972)) (node (node (lf 29139004497941) (lf 13087752250) (lf 29139004497941) (lf 29139004497941)) (lf 1062946280693907596) (lf 14430134419) (lf 3522845)) (node (node (lf 120407194837147) (lf 136353804124246) (lf 120407194837147) (lf 120407194837147)) (lf 12550824083) (lf 193520556818512) (lf 3457353))) (node (node (node (lf 2483200005) (lf 10469212167) (lf 2483200005) (lf 2483200005)) (lf 123708011454609) (lf 106115691389089) (lf 7449960495)) (node (node (lf 9961593105864873607174) (lf 138548935098396) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 26940786647049) (lf 1794255) (lf 3195139)) (node (node (lf 702645114753925252) (lf 117660629778496) (lf 702645114753925252) (lf 702645114753925252)) (lf 16040468655) (lf 119311441649815) (lf 3424553)) (node (node (lf 121506572230805) (lf 17047683192) (lf 121506572230805) (lf 121506572230805)) (lf 4228177943) (lf 15504007331) (lf 3539285))) (node (node (node (lf 188423) (lf 13422878792) (lf 188423) (lf 188423)) (lf 12013854883) (lf 5167980613) (lf 1007715)) (node (node (lf 5436088337) (lf 17047027752) (lf 5436088337) (lf 5436088337)) (lf 32438747504683) (lf 15906611405) (lf 3211529)) (node (node (lf 963857191810515078) (lf 1867843) (lf 963857191810515078) (lf 963857191810515078)) (lf 26941055115281) (lf 1117015867454570696) (lf 3522869)) (node (lf 2080595991) (lf 1116998273120764072) (lf 1612349146651181126) (lf 3490145))) (node (node (node (lf 79791760533807327459983364) (lf 85772107743256) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 99517413499043) (lf 7896134315035445444742) (lf 3080313)) (node (node (lf 10134659219) (lf 102266661453876) (lf 10134659219) (lf 10134659219)) (lf 59926672416811) (lf 53331750363153) (lf 3211543)) (node (node (lf 101715094446217) (lf 14362001487) (lf 101715094446217) (lf 101715094446217)) (lf 106114751733905) (lf 139103322218701) (lf 3440961)) (node (lf 53328528793629) (lf 104466155454618) (lf 128108608430249) (lf 3408241)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (lf 106113677910169) (lf 864796144299262110) (lf 7315497005)) (node (node (lf 95118293082253) (lf 102265050841116) (lf 95118293082253) (lf 95118293082253)) (lf 6912532515) (lf 8560226109437932765320) (lf 16980476124)) (node (node (lf 29139004465157) (lf 117660227125306) (lf 29139004465157) (lf 29139004465157)) (lf 3288719399) (lf 22817685524) (lf 3277089)) (node (node (lf 102815008776339) (lf 126458870415456) (lf 102815008776339) (lf 102815008776339)) (lf 169328347856916) (lf 193520556703776) (lf 3195211))) (node (node (node (lf 10000343173) (lf 11543085063) (lf 10000343173) (lf 10000343173)) (lf 2617548835) (lf 106115624206496) (lf 139654017630414)) (node (node (lf 1302663) (lf 102265856147496) (lf 1302663) (lf 1302663)) (lf 1333091880732508168) (lf 5436448837) (lf 3285391)) (node (node (lf 1677910035) (lf 136352327729216) (lf 1677910035) (lf 1677910035)) (lf 12819226791) (lf 118761685827734) (lf 3244331)) (node (lf 121506572181645) (lf 170428463366166) (lf 130307766132933) (lf 3473751))) (node (node (node (lf 1237127) (lf 14362402902) (lf 1237127) (lf 1237127)) (lf 24741763391523) (lf 125907571875973) (lf 811059)) (node (node (lf 14026940557) (lf 11543273516) (lf 14026940557) (lf 14026940557)) (lf 58827831877675) (lf 1695823) (lf 3178765)) (node (node (lf 18143619768329) (lf 16912449603) (lf 18143619768329) (lf 18143619768329)) (lf 3288702993) (lf 1117015867454455960) (lf 3473719)) (node (lf 6375596055) (lf 1531963) (lf 131407277777123) (lf 3359079))) (node (node (node (lf 92919001325701) (lf 102264782405656) (lf 92919001325701) (lf 92919001325701)) (lf 95119098552453) (lf 44535120453701) (lf 16711876792)) (node (node (lf 10403111059) (lf 109963242962996) (lf 10403111059) (lf 10403111059)) (lf 11068532859376786243596) (lf 123709085556937) (lf 3375385)) (node (node (lf 7969714099905612644488) (lf 1867983) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 434227) (lf 1135030266232520908) (lf 3547567)) (node (lf 18143888220177) (lf 1564735) (lf 136904835670185) (lf 3506545)))) (node (node (node (node (lf 873787397950718084) (lf 3416479) (lf 873787397950718084) (lf 873787397950718084)) (lf 106113677893785) (lf 35738356162593) (lf 139104127590573)) (node (node (lf 112711552966797) (lf 109961632350236) (lf 112711552966797) (lf 112711552966797)) (lf 127004935774371) (lf 745551) (lf 16980476124)) (node (node (lf 83417800140907063963435012) (lf 136351925076026) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228243499) (lf 1761367) (lf 3195173)) (node (node (lf 1286173) (lf 15436906598) (lf 1286173) (lf 1286173)) (lf 101716973740181) (lf 123709555343520) (lf 3342667))) (node (node (node (lf 11074117765) (lf 12482723847) (lf 11074117765) (lf 11074117765)) (lf 2886000675) (lf 581699) (lf 7449747505)) (node (node (lf 927837191354318982) (lf 109962437656616) (lf 927837191354318982) (lf 927837191354318982)) (lf 128105521225897) (lf 5167947789) (lf 3391749)) (node (node (lf 5838725143) (lf 13423370312) (lf 5838725143) (lf 5838725143)) (lf 1450033) (lf 123709622509721) (lf 3457325)) (node (lf 990879889489084556) (lf 101716973658265) (lf 8707908163813707907236) (lf 3244383))) (node (node (node (lf 22541666164741) (lf 1867911) (lf 22541666164741) (lf 22541666164741)) (lf 24741763391493) (lf 1026930679425286276) (lf 1859763)) (node (node (lf 11879587985) (lf 13892943916) (lf 11879587985) (lf 11879587985)) (lf 96218878664867) (lf 909391) (lf 3211535)) (node (node (lf 1261025489527685128) (lf 13422420040) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 4362477585) (lf 6107586587) (lf 3391803)) (node (lf 12819112095) (lf 11585104751532957843482) (lf 1044962122311188646) (lf 3178861))) (node (node (node (lf 110511187435657) (lf 109961363914776) (lf 110511187435657) (lf 110511187435657)) (lf 125905424130181) (lf 1477224663142154308) (lf 8389615723)) (node (node (lf 7748434236364146507923) (lf 123157382692916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 95119232770189) (lf 941365585509941392) (lf 3490073)) (node (node (lf 7969822190145161560200) (lf 16644694136) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 483379) (lf 1135030266232406172) (lf 3342661)) (node (lf 53328528777233) (lf 4362592303) (lf 7449976939) (lf 3424627))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfe44d9c3550845 0x26de2c08592936b 0xeca4dcc4eb0b2d 0x160c20085250cb2) (w 0x18c42e849bb827e 0x4ec29349bd8532 0x270612382e6937f 0x2fa4e1c227086d)) (q (w 0xc3a4e2c225042a 0x20543a149c787ce 0x207c3a347438dba 0xeca4e5c8091393) (w 0x207c40449cd8ea2 0x1a3c4e7c669103a 0x274e341868e93a3 0x1e624eac6c30e91))) (q (q (w 0x2c25386b1100a 0x2cc05a841693af 0x15a42b784b293b3 0x277640f87a693b7) (w 0x1dd24efc1350765 0xddc1cb49e18d92 0x2796286853893c7 0x1ac24f3c3790729)) (q (w 0x27a600586b38d66 0x2bc35788170dbd 0x6140c189eb8016 0x27b60d281a10116) (w 0x202c4f7c80d0edd 0x27ce336842513e3 0x27d600780190515 0x1dac4fbc8290ea1)))) (q (q (q (w 0x27ee41487d693f3 0x198a4fec3c10ce9 0xee421949ff8a22 0x280e4fb88069403) (w 0x1db4502c81f1039 0x1094504c691140f 0x283650384249417 0xbaa507c2071415)) (q (w 0x2846189830f048e 0x1eb2509c379072d 0x27544104a158d8e 0x28662a28962942f) (w 0x204a50dc1010749 0x1d3c50ec66d0d92 0x28860a180fe943f 0x2fa511c25d0729))) (q (q (w 0x1b9a512c415012e 0x1e1c373c0af0d7a 0x28a604b8312944f 0x28ae2e886570769) (w 0x1c436e88150d99 0x1fec32d4a2d815e 0x28c650a874c945f 0x1fec519c8291035)) (q (w 0x1be23fdc65b0d22 0x28de3a38a35903e 0x1b243a74a3982ba 0x15c42b584b29477) (w 0x28fe14a85d0947b 0x1d52520c60b0d31 0x3dc0a54755901a 0x27ec4034a4383c2))))) (q (q (q (q (w 0x16ac2f485dc948b 0x29263eb85d0948f 0x164a525c80d1015 0x17cc2de4a4d8402) (w 0x1d6e364875a949f 0x10aa528ca050fdd 0x207c3e44a538eda 0x1f443e74a55903a)) (q (w 0x10aa52bc7730f9f 0x179433a4a59940e 0x29761fb86a494b7 0xeca52fc5ad0cc5) (w 0x205c3cb4a6193f2 0x2bc2538a638dbe 0x299e318862d14cb 0x29a63a888290ded))) (q (q (w 0xe241d1824b0cc5 0x29ae4fb872a8497 0x19ca536c5f30cf9 0x9f41634a6f8bca) (w 0x263a538c5f5077e 0x232a539c54d0a86 0x5f253ac3c3077e 0x1ce253bc549045a)) (q (w 0x265239cc7070fce 0x19f253cc933045a 0x210400f4a7b8be2 0xf1449b4a7d921e) (w 0x153433e4a7f8796 0x2a0e2fb867c9503 0x2a161df83c511e1 0x1a7a543c27511c9)))) (q (q (q (w 0x27744044a898c3e 0xf141b482c09517 0x2a3e4e4876c951b 0x2a4613c85f50589) (w 0x19b2549c61f0d31 0xee41604a959012 0x19b254bc36904ea 0x48c1d24a999516)) (q (w 0x2a0254ec38b1537 0x207c39e4a9f8bee 0x1c0e40b87028e7b 0x10a43baca1d0ee9) (w 0x2a8620a83ee943b 0x1b0636087c90b2d 0x146253dc54d14f5 0x1b0c3e54aa38a0a))) (q (q (w 0x2a7a553c597154b 0x10343524aa9877e 0x2ab61c483a29557 0xe8a557c40d07dd) (w 0x2a6428e4ab184d6 0x2ad61b380be9567 0x1c3a39fc7f50e7d 0x1b143a5470f8d92)) (q (w 0xcb40ef80be956f 0x2aee3e888249573 0xec255ec40b017d 0x1d341ce4abf86ee) (w 0x1262560c7ad0d8e 0x2b0e00f8445088e 0x24ea562c3770731 0x9d41654ac7882a)))))) (q (q (q (q (q (w 0x19443484ac986d2 0x1a0c3484acb8a36 0x2b3e3ba842a959b 0x1082568c46d0a69) (w 0x1b144074ad387f2 0x2b5e54c851895ab 0x26723c2c7e70f09 0x132434b4ad98d4a)) (q (w 0x170256ec4cb15b7 0x207c3854adf8b56 0x2b8613783a28e17 0xa0c571c61f0b79) (w 0x2b9e13783a895cb 0x2ba633489cb1589 0x2fa575c5ab0b75 0xe3400f4aed8666))) (q (q (w 0xfbc578c38f15df 0x2bd6518839a95e7 0xb2a57bc2e30619 0x2fa57cc2c9048a) (w 0x10d457dc40f0822 0x2fc17083f095fb 0x2c062b9869a95ff 0x2bba581c3cb153d)) (q (w 0x104c1f883ed0322 0xd8c05f4aef85c2 0xfcc0ef8aec960b 0x76e0ed8aed87de) (w 0x2af2583c3670865 0x1af43cf4abd8812 0x8840bb46bd894e 0x2c2e17183f29613)))) (q (q (q (w 0x2fa586c2690581 0x105405f4b0f831a 0x10344c34b118826 0x2c560c681e69627) (w 0x86610c81df15b1 0xf72386c6c70e19 0x129a56cc37f07f2 0xb8c1f54b178f2e)) (q (w 0x2c662d685bc87d7 0x1a7a58dc46d0a71 0xee45644b1d8c16 0x2c3e1708b0e9593) (w 0x1a4258fc3c90ced 0xb8c1f64b218ca6 0x2c262a48b089647 0x2b2a586c3691619))) (q (q (w 0x1b0c36388210f5a 0x1ea2361c7490e9a 0x1ea641086c7901a 0x2b2e10f82211261) (w 0x2c9624180cb08fd 0x170a593c5050a49 0x2082594c4450896 0x17bc2374b2b901a)) (q (w 0x13cc3264b2d88e6 0x1ab43ca84a6965f 0x1e5440a87788d5b 0x129c08e879588a6) (w 0x1a0433f85170a2a 0x1e9c40e868d0ca2 0x37c19780be9663 0x2cd64fb881a9667))))) (q (q (q (q (w 0x14c2519ca330eb9 0x9c400f4b378a1a 0x9fc1634b39850a 0x1d9a59ec5f31677) (w 0x99a3b3c6e30fce 0xe8a11dc3770476 0x2d061dd8b3f870e 0x2d0e07885630335)) (q (w 0x1ec25a2c4cf0965 0x4541ce47b19052 0x2d264e58394968f 0xa5415a4b4b8cde) (w 0x2d3e4fc8422969b 0xed25a8c2950565 0x108a5a9c04f00a2 0x1a0c1fc868f140e))) (q (q (w 0x2d5e2f482c296ab 0x2d6633389cb072d 0x18545aa4b5b86ee 0xa541d84b5d86aa) (w 0x11b42f385de96bf 0x13b42424b618b56 0x132c01d845c96c7 0x9fc16385bd0b82)) (q (w 0x2d9e1bc8a2296cb 0x1bea5b4c54514dd 0x115c2e04b6b93de 0x2dbe4ed869696db) (w 0x20445b8c7d10dfd 0x2dd6337815b16e7 0x1ac3378b7302b9 0xcc412682ea96ef)))) (q (q (q (w 0x2dee04f831296f3 0x1ade25386b70f35 0x70a3cdc25f0571 0x2df610f869d09a6) (w 0x16f25bfc1150a31 0x1ac0b04b818bd2 0x2e162f886729707 0x2e0a5c3c44d0a39)) (q (w 0x151433b4b8983f6 0x10aa5c6c3c91717 0xd6c2154b8f86aa 0x2e4e103815a9723) (w 0x58451aca350f4d 0x2e5e3cc84a6972b 0x1cba5ccc4ed0b2d 0xada4f7c42913de))) (q (q (w 0xfe414a8b5f14d6 0x295c2cb4b9b86fe 0x2e7e0888b88973b 0xea25d0c4cd0b85) (w 0xee41d14ba38506 0x20343974ba584fa 0x2e9e1fb84348e5f 0x14143368a8b0a2d)) (q (w 0x2eae1de86749753 0x19b25d6c201159d 0x188c5bd4a039406 0x1b163628730975f) (w 0x2ec61ad8b5196a2 0x2b563378ad50e61 0x19ca5d9c09f0621 0x1d545af4bb58bd6))))))) (q (q (q (q (q (q (w 0x4ec4e647558ede 0xd545d646cb8d96 0x1b7e36f80ae939b 0x1c025dbc355159d) (w 0x203437d46c98d92 0x2eee55d86fe9773 0x20345dec7cb1731 0x7ec2cb46fb8df6)) (q (w 0xd843a180ae977f 0xdb41b280be86c3 0x2f0623285d28e87 0xeca5e1c5f30b81) (w 0x29443264bc58276 0x26925e3c68f14a3 0x14f433b4bc98be6 0x1a4c3d485169797))) (q (q (w 0x1cc655b8730979b 0x145a55bc1350a71 0x2f461cc8bcf8cb2 0x170a3a3c7470f4e) (w 0x121a5e9c44d0c16 0xa5415b4bd589da 0x4e409b89ea97af 0x2f6e1bb839497b3)) (q (w 0x2f125eec6510a2d 0xdfc2108bdf93f2 0x169c4eb4be187f2 0x18b44eb4be38b4a) (w 0x174c2e7829717cb 0x12625f3c45117c6 0x48400f4be98106 0x9541604beb824e)))) (q (q (q (w 0x2fb60b0839900ba 0x202a5f7c11502c1 0x2a9e276866f154e 0x1a425f8c35b159d) (w 0x3fa5f9c5170f52 0x2b344914bf58a1e 0x2fe6277848497ef 0x1bfc3e8874d072d)) (q (w 0x261c4ed869a8dff 0xddc1da49db92ba 0x1bfe37f816097f7 0x2ff60af8b6b0855) (w 0x1bfa5ffc3870751 0x1e7c2534c01822a 0x300e1dc83aa8f3f 0x1e9c08d8bcf16b1))) (q (q (w 0x30163358809103e 0x145a531ca63015d 0x30261cb8c079462 0x36401b81690109) (w 0x5a61b48432810b 0x19d2360c6c11039 0xf041d5481d8bda 0x1a642b08b449817)) (q (w 0x1ed25a2c4490d36 0x1ec43c447b5954a 0x2a96232847f0a46 0x1452606c5af0cc5) (w 0x20143684a8b9516 0x303e09b815c8da3 0x193427684b71661 0x304e20a86a49823))))) (q (q (q (q (w 0x3056405880d0fe1 0x57260bc0830591 0x46c1054c198276 0x20143be4c1b822a) (w 0x2054355800a8efb 0x25c10e81c2983b 0x142c2c08522983f 0x308e17182529843)) (q (w 0x9a4612c2e30615 0x30a609a8532984f 0x1a42615c9cf1641 0x2d623a4c7491656) (w 0x210405f4b2b9856 0x15c02d8538985b 0x30c632c8b58985f 0xe5a619c9cf0d21))) (q (q (w 0x1ec59d47498e92 0x15fc256857a9677 0x15fe4e78acc8af7 0x2d2a61aca1f17b5) (w 0x18d42ee4c379856 0x13b43264c398542 0x12ac25885769877 0x30fe2828526987b)) (q (w 0x1854620c9cf0d29 0x311632885149887 0x20843d38c478d22 0x202c404880d103e) (w 0x1eb455d86949893 0x2aee30a86948f5b 0x2d6a625c07d01c9 0x1ec44034c4d8202)))) (q (q (q (w 0x314657d86a4989f 0x2ad2629c4fb0b3d 0x97461a4ab586de 0x22f451e889098ab) (w 0x31661bb8a2298af 0x2d7a62dc25d1191 0x14c262ec6a707ee 0x8b42bd4c5f8ac2)) (q (w 0x141428b4c61843e 0x146e080851a98c7 0x16ac2df4c65889a 0x9e456f45bf84f2) (w 0x319e30585c495bf 0x14ca634c60b1881 0x150c00f8c6b828a 0x14141f9892f05c6))) (q (q (w 0x113422b851515e2 0x211449382790b8a 0x14542bb85030ac6 0x9e42e2844d0992) (w 0x31be328868c98db 0x113443c81150a39 0x24cc13c85c518da 0x31a462188d50d16)) (q (w 0x242c404881f0f4e 0x202c4068821159a 0x28f444c4c6d8cd2 0x1ddc3a789e298e3) (w 0x2d6c08d8c7098e7 0x24b44938c6d18e3 0x31b42fa893298db 0xe6439882b298db)))))) (q (q (q (q (q (w 0x114c3b4877e98eb 0x1dfe00584bd0d76 0x42c08e82591892 0x210c23a8c3718ef) (w 0x30de3358b5b124a 0x2bbc5788aa1017d 0x7a40dc809b012e 0x24ec2b184b70b2e)) (q (w 0x12d432885770a2a 0x242c61b8b310d1a 0x20843e587a7159a 0x202c404880d103e) (w 0x11d434589310cd6 0x24b44958925124e 0x40462188d5108a 0x28f45ad811b1132))) (q (q (w 0x46c44c892d124e 0x2a2c3354aa196b6 0xddc5a44a8b8a0a 0x2d26236853095df) (w 0x2a866368aa11171 0x2ea261bc1350769 0xf1421c4c6d822a 0x31ee0cf857c98f3)) (q (w 0x225a524c8291491 0x10da487c90f147a 0xfdc21b4c7d881a 0x1186222846098ff) (w 0x39426880970af9 0x21b455e89229903 0x321604b81b89907 0x321e25484af0aed)))) (q (q (q (w 0x2bc2644c56307dd 0x158c64481b90136 0x6e4587830e9917 0x15ec645857709a2) (w 0x2d7a646cc87187a 0x133c2bb4c8f86ee 0x15ec6458c8d1923 0x2bc41f54c8d987a)) (q (w 0x4840d78127003e 0xfae61e857b191a 0x1a32649c40d11d9 0x95432883130c16) (w 0x4040db87470a2e 0x1e9c405880d1042 0x2bfa0dbc809103e 0x321c64681ab0426))) (q (q (w 0x171448d4aff8af6 0x1944226868d0c16 0x2ba428b851d04aa 0x6dc57f8877022a) (w 0x207c41087a7159a 0x19ac4058809101a 0xc4a64ac68b0af6 0xf4c2184c978c16)) (q (w 0x19aa64cc2230102 0x1a2c2bd8c9b836e 0x130c2bb85630372 0x1fc04b8c9d81ca) (w 0x1a2c2bd8c6106da 0x20845668c82993f 0x2bec334880b101a 0x32863458c871907))))) (q (q (q (q (w 0x2104651c40d10d9 0x202c4068821159a 0x328664f8ca10cd6 0x3296279835d0c95) (w 0x2472280c4c30a01 0x31dc34a4ca796c2 0x31de405880d1042 0x2ba371c7e70dc5)) (q (w 0xd743b3c4070ece 0x318421b4ca98692 0x2a843458ca11957 0xbec5f581b8995b) (w 0x2fae0c683f105c6 0x19ac5d48c771695 0x6bc0f34c7786ee 0x245c2a1814702ee))) (q (q (w 0x22dc486883f18ee 0x15ec23a80bf17d6 0x2b343458c87187a 0x19ac405880d1042) (w 0x2e1e0808b86995f 0x215c2a18177092a 0x212402d883518ee 0x1e9c65780570096)) (q (w 0x11d43358809103e 0x32be3458c870a02 0xa3414a8ca7122d 0x20fc15b8c771236) (w 0x2fac56688b7121a 0x1ddc05f88210e6a 0x204c02e8055101a 0x11d43358caf1016)))) (q (q (q (w 0x1a2c6438c3d0af6 0x2fac05f4ca7867e 0xda41b28ca6995f 0x31846508c9f195a) (w 0x2bca64fc68b1542 0x239a579c1af024e 0x239e146829516c2 0x324c650c68b1955)) (q (w 0x20344108acd11a6 0x329e621866b1016 0xed409a8af302ed 0x2384472854311ce) (w 0x1fc1b788b318ee 0x20dc6308c3d08ea 0x1a2c2bd883911ae 0x208456688d31926))) (q (q (w 0x20a43a8880b101a 0x1fe1bb866b100e 0x5da579c3c50869 0xed415b813500ba) (w 0x23942a188e7035e 0x31dc19488e107e2 0x1fc57988b306e2 0x234c6498ca7067e)) (q (w 0x1d444108735159a 0x204c414880d0eee 0xddc33588071016 0x318464f883711ae) (w 0x15ec6218aa108ea 0x271c508407f8d16 0x6e42b18577099e 0x88c1b680971936)))))))) (q (q (q (q (q (q (q (w 0x2bce345857b016a 0x210463bcafb1245 0x328c55e4c93959a 0x1a2c6438af31926) (w 0x19ac405880d1042 0x25c64c8c9c993f 0x19941c9822306da 0x217a64cc68b0af6)) (q (w 0x327602a80591522 0x325464685f51235 0x10c464d83d3193a 0x1a2c2bd86650726) (w 0x202c4068821159a 0x323664f8c990cd6 0xddc5a9877f1821 0x20a43a88809103e))) (q (q (w 0x202c40687f1100e 0xcc12c85090cd6 0x4543a385170a3a 0x212442d882d106a) (w 0x202440f87a710a2 0xf4c21a477f8cd6 0xe4c6468c1186d2 0x2cc2646cc9f0cca)) (q (w 0x1d1c2758255192e 0x243448981150b2e 0x1a2c57f88771232 0x2b343e58809103e) (w 0x19ac405880d1042 0xabc3a34c95993e 0x20d408a8bef0efe 0x11d464a882d193a)))) (q (q (q (w 0x1ddc3808809103e 0x327c64c866b1026 0x32340d981b503d2 0x2fa0d9c68b0af6) (w 0xcfc1b483650efe 0x326464682130366 0x321c2bd8475193e 0x1e5425341b38d16)) (q (w 0xcc346860d0c26 0x145c28e86510a0e 0x203440f88210f4e 0x454405880915d2) (w 0x235c46e88730cd6 0x2a8423a807f0366 0x3184629407f9886 0x4d40bc41b38a92))) (q (q (w 0x1e56270859e8eff 0x12a625484af0af9 0x12be20689871579 0x14da2bec68b0366) (w 0x245463b4c5388da 0x205c38f4c8d959a 0x15f44e78c8c8e3f 0x12ca2bec68b0366)) (q (w 0x15f4646c84b10a6 0x320a2bec5710ad6 0x5da641c68b0952 0x15c00680550266) (w 0x6cc2be8c83002a 0x15243458c610726 0x212c4298a3c8267 0x15f608d8b588367))))) (q (q (q (q (w 0x4cc6504c959162 0x15c02a8a768267 0x2084566890e94ef 0x325e334880b101a) (w 0x10b453b8795157a 0x32662a4868b18c2 0x2fc64ec95d17d5 0x32ae4258a3c994f)) (q (w 0x329a656c1470a6d 0x1a2c6308cab0d4a 0xd941b6819f1932 0x2d844bd4c998266) (w 0x4d41da828d052a 0x325a653c4e30a6e 0x15243ca819f1932 0x320a3cac68b18c2))) (q (q (w 0x1d2253bc42d14ee 0xddc64a47498236 0x1e5453b86a51907 0x28f2099c13306da) (w 0x224a3cac8df11b2 0x4cc3ca8a77980a 0x13ec0408c808267 0x1e5455e89c28f2b)) (q (w 0x124a64ac56b044e 0x25c429d89770bea 0x145c28e8505089a 0x19ac404881f0f4e) (w 0x13842718883022a 0x20344108bf68927 0x2bec5fbc66b1016 0x32662fa85c4992f)))) (q (q (q (w 0x124c64a8c971385 0x89c2b5868b0f2a 0x25dc3a88ca68927 0x19a44b888071052) (w 0xddc44188c318da 0x2d4059841a8f2b 0x270e1e984388837 0x89c33283930926)) (q (w 0x4c09844938366 0xbec51e81b90036 0x2fc55e818d07e2 0x31b61b68365044e) (w 0x45429d8ba912e1 0x10d23cac8830f2a 0x89c1c98c6d192e 0x32ac1b4879506da))) (q (q (w 0x124c1b483d30f2a 0x22a2249c6650726 0x1134346860b1932 0x145c28e82550ca2) (w 0x45441087a70e8e 0x2024437880d103e 0x1e563358c051016 0x1aec30686130d79)) (q (w 0x1424283800b0d1a 0x145c13082590ca2 0x45441087a70e8e 0x2284448880d103e) (w 0x2024437882f1136 0x19ac60287951016 0x1af2249c4930d7b 0x124c46c88df147a)))))) (q (q (q (q (q (w 0x310c550807f0266 0x4ce13c85c480ff 0x2bc400f8a21017d 0x26c17082e30ac2) (w 0xc342bb80970362 0x321c61e8b7b0626 0x104c51244938af6 0x158c645893b0372)) (q (w 0x321c61e84cf0aee 0x1af6345857b108a 0x1af4249825515dd 0x2b344858845036e) (w 0x19ac405880d1042 0x2faa249c68b0af6 0xd8c1b580bf158e 0x205438846bd908a))) (q (q (w 0x2bc10587958dba 0xdcc14980c11443 0x210c1fb832d0762 0x24ea512c8b91256) (w 0x18ac35e8a250d4e 0x734249833f0c96 0x13b4553858f03d2 0x67c6438c3d02a2)) (q (w 0x1d441bb868b0af6 0x1fc43e588071052 0x20344108acd1216 0x124e498866b1016) (w 0x7c05f814901fd 0x26c17082e315e2 0xc4c18680970362 0x15ec6438c3d036e)))) (q (q (q (w 0x26f453141498d16 0x24d40f98205094e 0x210c2f48aa70c1a 0x2f620dbc92b124a) (w 0x2fbc15b82050526 0x22e40358b7704b2 0x17140a4833f036e 0x1144346892f0c16)) (q (w 0x1414283844d089e 0x95428186510caa 0x2ba428b851d1266 0x242c2498879022a) (w 0x1cd438087a7159a 0x1ddc40f87d71042 0x204c4048829101a 0x24c433588071016))) (q (q (w 0x249449588451252 0x2af20a4c07f1086 0x6de3458c8715e6 0x133c00f82e3061d) (w 0x130c0c88c8100e6 0x322c04b85770372 0x318461e81b707d6 0xfae345857b1936)) (q (w 0x1a2c6308ca3086d 0x7a1f5c14907d6 0x309c2678b7b04ee 0x6e41e985770322) (w 0x88c04b84311916 0x19941c981b715fe 0x1a2c2bd8c9b187a 0x1af629b88568927))))) (q (q (q (q (w 0x454512c5170a0a 0x124c02b805b105a 0x52433283eb0aae 0x19ac404881f0f4e) (w 0x6dc65743eb80fe 0xd942bd8c87187a 0x6de3458c6106da 0x21b2249c5ab0bc5)) (q (w 0x21845af83f70d52 0x217c325862b0926 0x213c41a837709da 0x6dc02c805b10b6) (w 0x1fc440388290ea2 0xcfc335880b101a 0x84c21a41b786d2 0x298e1b68365017e))) (q (q (w 0x20b408a8ba90d79 0xf4c531805700b6 0xda40db8557193e 0x15ec332839307d6) (w 0x1fc0a4868b190e 0x321c5798c76836f 0x6dc42081490d16 0x202c4068821159a)) (q (w 0x11dc29143eb8cd6 0x1e5405746bd8b1e 0x31841f584368f2b 0x10da531c68b0292) (w 0xc4c04b81b51926 0x954328868d0c16 0x21dc08a87470a2e 0x15ec0a48c8714c6)))) (q (q (q (w 0x202440f87a70d16 0x202c4068821159a 0x248a0a4c1b70cd6 0x20344108acd0d4e) (w 0x18ac1f5866b1016 0x1fc448c84ed0c96 0x208456681b71222 0x1fc335880b101a)) (q (w 0x23b20a4c149067e 0x103465041b59886 0x208456688d311aa 0x310c335880b101a) (w 0xfae31586a8836f 0x298e276857b8c96 0x6d40db833f081a 0x2b3446987f111b6))) (q (q (w 0x19ac405880d1042 0x6d662188d511c6 0x20e42f484710a61 0x14d42318b62836f) (w 0x22cc0358b77026a 0x238430585c5036e 0x1944282844d0d1a 0x145c28e82550a06)) (q (w 0x155c439811515d2 0x20843d38791036a 0x203440f87d111ca 0x19ac40588091022) (w 0x321c0a488e311b6 0x310c332868b187a 0x24b4638414980fe 0x28f20dac149124e))))))) (q (q (q (q (q (q (w 0x318463e898712ba 0x2af464e41b78d16 0xd943458c61017e 0x2aac0db898706da) (w 0x142428389d6836f 0x1d1c28b826104b2 0x2aac4584aa18f4e 0x20c20dbcc05036e)) (q (w 0x6dc4258853147a 0x245448741b7980a 0x30140da8149036e 0x202c4068821159a) (w 0x24fc51e41b58cd6 0x46c59541b792c2 0x25443058b289097 0x145c12a86510d1a))) (q (q (w 0x28f443e811515d2 0x1e9c405880d1042 0x214e3358809103e 0x11e42f48be712f5) (w 0x135c5bb815d1186 0x2adc4bb844f1282 0x25c44bb860b0b8a 0x1424283844d0d1a)) (q (w 0x95428186510a0a 0x4543a385170a3a 0x2d4c42984e31106 0x1f5c41087010f4e) (w 0x20343bb881f0ea2 0x202c40988091052 0x6dc1bb866b100e 0xec40e48406836f)))) (q (q (q (w 0x11e414b8bef02ba 0x1d944de8be70016 0x201440b88ab0d62 0x315c3cc87970bd2) (w 0xddc3068aa1094e 0x226c417868b0952 0x142432a80331142 0x171422785170a0e)) (q (w 0x147422688a90c16 0x4543a382550f4e 0x1e9c28b86510d1a 0x1d443eb88210e02) (w 0x20343bb881f022a 0x2024437889f1052 0x3014403880b1026 0x5240db857f0cd6))) (q (q (w 0x1a9a03fc1b500fe 0x93c33141b5881a 0x236451e8148836f 0x29dc621807f11be) (w 0x2ba203fcc4300fe 0x4545ac4149822a 0x135e041817e8953 0xc3a358c9151859)) (q (w 0xe5a3a3c4cf09a2 0x2c4449d4797979e 0x65404f84b28f33 0xc2a3ebc1bd0386) (w 0x1e62429c1bf07ce 0x1e62455c853012e 0x954562490f843a 0x307c42981011283))))) (q (q (q (q (w 0x1d3c3cc8961812e 0x1fc33588130eee 0x24b44878845125a 0x15fc4854799908a) (w 0x1c123ccc799121f 0x1ace0c3800b0d66 0xbec04d8af107e5 0x25de0ef81e3037e)) (q (w 0x25ee49986210965 0x2ba412a8a3d8622 0x6fc080819507ce 0x2fc04b80df183e) (w 0x2114496892712ee 0x1e6403f890f065a 0x29de22685148f33 0x4840a1851101fd))) (q (q (w 0x2fc00f84b3031a 0x26c17082e315e2 0x2a86189830d16f6 0x2a823ebc1010fad) (w 0x3092550c313012e 0x49c562801f04aa 0x25c60f81010242 0x6fc587830a958f)) (q (w 0x2bce57883ec95df 0x2a84577809b0606 0x1fc50f8ac69543 0xe62563c845124e) (w 0x204c3bb874f0fae 0x2b1c55082550cd2 0x2114496892700fe 0x2bc459147d786ee)))) (q (q (q (w 0x2a860908127003e 0x6441858b391265 0x2fc17083f10352 0x249c3eb821d0422) (w 0x284a3ebc845125a 0x1da43ea4ac7943e 0x16a600585a90d76 0x70a3eac7d7121d)) (q (w 0x2114493807f1542 0xbec04d8af28faf 0x2ce430583109543 0x2a9c27589331662) (w 0xfc43e581910b2e 0x2024194880d103e 0x84433580bf1016 0x1f5c0f48acb01be))) (q (q (w 0x1f54550892b124a 0x1f56493892d108a 0x243a3ebc829145d 0x22aa3ccc7990faa) (w 0x1ddc3a78ac504aa 0x24b403f866b1026 0x1f5643c8115108a 0xa341568bed1171)) (q (w 0x1d3c1d88bef158a 0x20a43bb87510e02 0x4541bb88071026 0x21e43ea81e90cd6) (w 0x10c51e470187ee 0x6541f381910262 0x25c06f81c3037e 0x1c041968977017e)))))) (q (q (q (q (q (w 0x24b4493807f0726 0x6441f74701908a 0x26c00f8af10ea3 0x1f56186831305c6) (w 0x182c455cc6f0a2d 0x1e9c56282550faa 0x1ddc40f88210e9e 0x202c4098809101a)) (q (w 0x45442289270cd6 0x249c4bd47d590f2 0x13524bbc195125a 0xb8405f84b301c6) (w 0x10c02289770622 0x6340ca81910262 0x249c1c981c3037e 0x25ea4bbc845125a))) (q (q (w 0x249c17e83f1032a 0x326449942fd925a 0x1474276844d1252 0x27141b989310b2e) (w 0x95417e831105c2 0x1f2c3a787a7158a 0x20244068777103e 0x454335880b1026)) (q (w 0x249c49688451542 0x2a844bb80df03d2 0x249c03f87010faa 0xf444878879108a) (w 0xbf633283930f32 0xbf617e8c051131 0x99435588150e39 0x64409843d18016)))) (q (q (q (w 0x214c0e181bf0086 0x16b412946ab812e 0xaee15d81748e03 0x25823ccc0df1571) (w 0x19a440987770e9e 0x20a43ae47d5957a 0x307c0808b2a8ebb 0x1d8e3bb87629017)) (q (w 0x604413885387ba 0x214c4094961959a 0x4040de866b0302 0x1f544058c7690a7) (w 0x1a0c4298ac68fab 0x1fc1fb87d506f2 0x5bc07247d585fa 0xbf43ea84369017))) (q (q (w 0x214e03e8b0c8fab 0x24524bbcb13086d 0xbf43ea89770afe 0x1aae3558abc8fab) (w 0xb024bbc60b13a1 0xbac185407580ea 0xe4c355843692f7 0x1aae3ea82fd00fe)) (q (w 0x4c4008827712f5 0x25c0df81c301e2 0xe4c5fb8afb081e 0x1abe357800a945f) (w 0xbf403f8a2f086d 0xe4c4e186ab0faa 0x1aae3ea82fd0cca 0x6440de80ef0a71))))) (q (q (q (q (w 0xc4c171809b003e 0x27444b8860b061a 0x145c28186510a0a 0x207c3d384e3128a) (w 0x2b1412a866b1012 0x204c48a87770e9e 0x220c08a866b0afe 0x1aae3ea807f0d56)) (q (w 0xdf41bd826113d1 0x1aac63e8c828e9f 0x1b8c05742fd85fa 0x1e9e2368be88dc7) (w 0x1496282813b0a49 0x225a3eac46d0bb5 0x1a42425c84b0afe 0xbf4425488397ba))) (q (q (w 0x15c52142fd8d56 0x6be0d78b428d57 0xb9a042c0550109 0x154044484b866a) (w 0x53602b814c8113 0x11ba238c44708e1 0x111c239446f888e 0x16c622585b088e7)) (q (w 0x18da31dc4e50c75 0x111422f463789ca 0x116e222845a88bf 0xa9a289c4490a25) (w 0x16415142a780b2 0x18e627286388547 0x52a152c0590549 0x15c0a7414b80ae)))) (q (q (q (w 0x13f627084fc829f 0x21a27fc4e109fd 0x111422e408780aa 0x25161c48ae088bb) (w 0x14024b8c4e51665 0x13c0a044e189c2 0x13d626c84f48283 0x11a2233c05308cd)) (q (w 0x14c235446980a6 0x1b6026806c88d7 0x1c2037c04d00dd 0x13742c34071809a) (w 0x161626e85848a03 0x18ca2c3c4dd0b11 0x10f4229458989be 0xa6e028829a88a7))) (q (q (w 0x2b9a319c08314e1 0x111c59649c38712 0x16fe2f485be945f 0x2df251ec3c91501) (w 0x112c5b74a438aea 0x214e1e2885294e3 0x76a516c04d1459 0x110c5f140bd817a)) (q (w 0x2a860098b6483b7 0x32a255cc04f17b1 0x12c46454ae186b6 0x2bbe2278be695cf) (w 0x2a35dc6bb0015 0x1ae400546b58d6a 0xd635f80348017 0x2ba35cc6e1015d))))))))) (q (q (q (q (q (q (q (q (w 0x1b9405746bf8dba 0x3b637480ec815f 0x129a121c71b0485 0x1f7430444a78f3a) (w 0x1b763fe865a8c13 0x196a370c7ff0cb5 0x200432d46e59006 0x1a2640c86888cb7)) (q (w 0x90a076c82901d9 0x20a430442439052 0x1ba63fa878e8c13 0x1fca38dc7f50fb5) (w 0x1f443c8478f8fea 0x1e763e887b88f23 0xd23afc81f0ebd 0x207c36e4035903e))) (q (q (w 0x1e36406878c8dbb 0x1d02370c80d0dc1 0x1ddc39a47418eee 0x1afe40a86be8e6b) (w 0x1dea36cc8170db1 0x205c3f04777902e 0x1abe40b86ae8ef7 0x1e0a3dcc817162d)) (q (w 0x20143754783900a 0x1bc640286f08dd7 0x1c9a390c8050e41 0x1f9c35a4727900a) (w 0x1b4e3e186d28d6b 0x2ba005c7c30015 0x1f0c25340af8f86 0x1b563b486d4894f)))) (q (q (q (w 0x1bd236dc7690db5 0x1da438446f58ed2 0x1c663b487188e13 0x7a35dc7690d75) (w 0x111400f444b8896 0x12ae255801e888b 0x7a224c449003d 0x111c00f443b8876)) (q (w 0x12c6258801e888f 0x7a3b4c847003d 0x24fc00f47c39286 0x1f6e46c801e8fa3) (w 0x7a3eec8bd003d 0x254400f47e192ba 0x1fce44e801e8fcf 0x7a3fac949003d))) (q (q (w 0x249c00f47fd91ea 0x20064aa801e8fff 0x7a401c87d003d 0x253400f480592b2) (w 0x6e00d84b2803f 0x12ca009c0130965 0x10fc233401d803a 0x11a621f846888cf)) (q (w 0x119a235c43f08d5 0x136c234446789b6 0x11ae26d846a88d3 0x11ba238c4e308e1) (w 0x138c239446f89c6 0x10ee424843a88e7 0x1da2223c05b088d 0x21443e144b38096))))) (q (q (q (q (w 0x138e2718a2e8ed3 0x1f6a3e1c84f0fa1 0x20d43ee47d19072 0x1f7643687e08fb7) (w 0x1fca3f0c85f0fcd 0x215c3fa47e79062 0x1fd641e87fc8fe7 0x20023fec8450ffd)) (q (w 0x20b440147ff90ca 0x200e43488049003 0x2f200fc85b003d 0x6c3fe40bd816e) (w 0x24b4009892d05c6 0x20360cc84b0900b 0x12c4406838f07e5 0x205e1bb83b2902b))) (q (q (w 0x158c40a838d07e5 0x2fc0c683f0902b 0xd941b68819957a 0x20a640683ee903f) (w 0x20c61bd837d13d1 0x211e1c7838d0961 0x1d4a43ec1990acd 0x205c1cb889d9392)) (q (w 0xf1421848bd86ee 0x1b9c3e248d986d2 0x5dc15e817891eb 0xaf614683b5026a) (w 0x249e1a5860d14c9 0x3de0f080f7029d 0x24fe46088bb13d5 0xec24a1c3bd0749)))) (q (q (q (w 0xdc24a4c37f0526 0x8045cc494d8166 0x2556265845c92a3 0x16ac4acc5c10b7a) (w 0xd54326495d8bca 0x136c513846a945f 0xa3c12b82b4944f 0xa4c1a082b695e3)) (q (w 0x1cbc3f84af39572 0xd443264aff8c9a 0x2c3e1de893a961b 0x1472589c3bd0ced) (w 0xa3c55c4b1788a2 0x7400d87fe9653 0x25262018948965b 0x2ca2598ca5d1789))) (q (q (w 0x97c01a4b298526 0x464045845100c6 0x2cce0358b62806b 0x2ce600e801b0fcd) (w 0x2d0e00e801b14f9 0x2e7a5b2c46d0929 0x108a37dc1fb0df6 0xf3433b4b6f869a)) (q (w 0x6c00e87d096fb 0x2f661038b98979f 0x181c005873b05b5 0x2f9e231853697c7) (w 0xe925f4c4eb14c9 0x7c5f5c38b024a 0x309609681c297db 0x200a616c6e90df9)))))) (q (q (q (q (q (w 0xd6c2144c3d8712 0x15043394c57840e 0x108a636c5eb18c3 0x1ce416d4c6f86b6) (w 0x4541cb4739830e 0x4b409287fe98e3 0x70c184869e98ef 0x320609a85368613)) (q (w 0x582641c06913d5 0x1cd43c94c87985a 0x6c00987fc9917 0x4c3fa4c93803a) (w 0x145a64ac01d0036 0x4c5e74c978a12 0x326629e859a979f 0x3b6284813701d9))) (q (q (w 0x90e16985a70485 0x58264dc06b0571 0x2cb264ec065040a 0xdb457e4b2d8026) (w 0x4c5a14c9f8872 0x32862a08b849687 0x2d8c0f98293144d 0x32740358b83056a)) (q (w 0x1d2c5b887910d8a 0x2d3408a83990e9a 0xe643a586c500d6 0x14146034ca3822a) (w 0x1ae43c18468994f 0x1d4c4ee85169953 0x118c23f4cab8a0a 0x32c63158644995f)))) (q (q (q (w 0xcbc31c4cb38c16 0x18ee19c863a996b 0x11b42d58b610bb6 0x176c31d85de996f) (w 0x1dcc3e78bd88c77 0x32e61438b6c97b3 0x32ee2d585e50b79 0x145a07dc0fb0cc5)) (q (w 0x1f3c3fb4cbd8222 0x81c5ec84288fef 0x7e44534cbf86b6 0x18ac3504cc1840e) (w 0x23ec64a4cc38c8a 0x109264ac61d11f7 0x1340ae4cc5951e 0x4c59c4cc7809e))) (q (q (w 0x24b64968c929673 0xe52649c3f707d5 0x2cc1b94cc9951e 0x179c2dd4ccb8176) (w 0x141c28b4ccd88aa 0x334609a815a999f 0x19f2669c0f10261 0x31c266ac5f10a82)) (q (w 0x151c5c24cd786f2 0x81c5ec842a99b3 0x6c3ed4bd986b6 0x171266dc013003a) (w 0xa041d54cdd8506 0x230e4618cda99bf 0x336e22084430fad 0x108a670c795041d))))) (q (q (q (q (w 0x1092671c34707f6 0xaca672c1f107fa 0x179c65b4ce7867e 0x110421e8518996f) (w 0x1f04631858499d3 0xae22c2cccf0dc6 0xada675c05f0066 0xc943254ced8526)) (q (w 0x136426e859499df 0x1124225866299e3 0x33d6525866e99e7 0x114a67bc35b1439) (w 0xfe42114cf98efa 0x278467ec35b19f7 0x136426f864a99ff 0x340e3f585889a03))) (q (q (w 0x3416027804d02bd 0x2e5a683c5a70ba5 0x1abc4f486df0c5e 0x49409688008c5f) (w 0xacc01382b69a13 0x9bc5bd801c9a17 0x343e10084249a1b 0x165a688c2550565)) (q (w 0x80c0b04d1383fe 0x7545ba4d1580ca 0x34660968a7c9a2f 0xd6c46a4d1b824a) (w 0xfdc3514d1d86a2 0x330e3c78cc29a3f 0x2612690c33f086d 0x582691c3f70d4a)))) (q (q (q (w 0x1092692c06503ee 0x6c4014d27840e 0x34a64c1801d0026 0x34ae28481050a2d) (w 0xae2696c4050765 0x8dc15b4d2f84aa 0x26c0244d318572 0x34d62d685c29a67)) (q (w 0x1ae269bc5ad0895 0x4e46964d398406 0x1c7638e82669a77 0x34f61d88b290765) (w 0x34fe12b828f0565 0x27a43cdc05f0f35 0x14343314d419a7e 0x253c42e8a649a87))) (q (q (w 0x235c5324d4592ea 0x29926a3c8dd106e 0x1a42663ccc719d2 0x16f26a4c809140a) (w 0x190a6a5c5ab0bce 0x114a6a6c4d909be 0x10f428a4d4f99d6 0x55415a4d518882)) (q (w 0x13742c74d53876a 0x33c3264d5589b2 0x184c3464d5786ba 0x494096801e9ab3) (w 0x73c1ee4d5b914e 0x33b61a48cec9abb 0x357e0f9813902bd 0xd646b0c2030855))))))) (q (q (q (q (q (q (w 0x21ac4ad8a649ac7 0x359e28385149acb 0x1aba6b4c37f16bd 0xe8a6b5c6df04b2) (w 0xe2468c4d6d8506 0x34661d183ab0716 0x2e5a6b7c3af056d 0x28145664d718c1a)) (q (w 0x173c4bc4d739012 0x137c26d85a30b56 0x1c7660e871c92f3 0x19542e94d758572) (w 0x34ee1bf8d3a9aef 0x274a6bcc33f18fd 0x35ee3378809140a 0x192a6bec1c902b9))) (q (q (w 0x71c1ee4d7f8b12 0x360e14185c29b03 0xaca6c2c2670569 0x5726c3c3250636) (w 0x36042124d8980be 0x75c2c94d8187fa 0x142428c4d8b8392 0x363e50286949b1b)) (q (w 0x2caa6c8c36d1451 0x11b44c44d93822a 0x1b1c28a4d9592ca 0x1b1c28e4d979042) (w 0xe2c3314d999042 0x100c35c4d9b8a22 0x17ac4814d9d880a 0xdb421c4d9f91ee)))) (q (q (q (w 0x121c3c688209b43 0x299a6d1c4ed0d1a 0x193432284f309d6 0x36962768bbe94cf) (w 0x1ee4301c6030fad 0x289c36f85050b02 0x163c6ab81f30692 0x2e645b1864d0c86)) (q (w 0x20943c6878f0f9e 0x113c40d88211046 0x1ac2768da30d1a 0x368e10285969aaf) (w 0xe243ff4da789e6 0x29546d24da98716 0x1ba43d54a55959a 0x36ae6cc868c9b4b))) (q (q (w 0x355a6d6c1250751 0x355e2e38cbb0c16 0x36be4498beb0fa1 0xa0c6d8c2870fa1) (w 0xe941d5838b0712 0x32ec4aa85c09b67 0x18d41518011048a 0x25562d585df0bb6)) (q (w 0x10d26dac79d0eb1 0x36de29c814b03ca 0x365e2838d970d21 0x36e608881f91705) (w 0x61c6ddc7090f3d 0x36f61ed83dd0c02 0x19ca6dfc3dd01d6 0xce41514dc18a7a))))) (q (q (q (q (w 0x370e2ef85db0673 0x335c6e2ca171599 0x1a3c50b83949b8f 0x372e1c583a49b93) (w 0x19326e6ca7d1a36 0x1ea46314dcf8f1e 0xef464f4dd18d22 0x170c0228a7c9ba7)) (q (w 0xeac32f838b0712 0x37561de8d6d0506 0x1e7a52cca590d29 0x375e346867f0d02) (w 0x37661c083830d5d 0x376e02f810d02c1 0x1d5a6eec0f9029d 0x2d7c2ea8ddf8e36))) (q (q (w 0x7740a54de1852a 0x23326f2cdb71bc7 0x17c42f9896b0df6 0x56a6f3c99b1346) (w 0x2f92614cb711852 0x2f962e985cf0522 0x1b7a6f4c3bd1795 0x6940e880910db2)) (q (w 0xddc63a4deb8342 0x37a66f489069bdb 0x2f926f7c06b1831 0x4446f74be583b6) (w 0x26444d185f112d6 0x37ce09d8c3e9be3 0x11946f886f70f62 0x26a46f38de91322)))) (q (q (q (w 0x268c2f8896b0bca 0x24e41ad8bd69bd3 0x1ac2f289a91bd2 0x1ccc4d185f112d6) (w 0x37c60358bd69bd3 0x27746fac11118c5 0x9846b54df78df2 0x2d3409c81371ad7)) (q (w 0xd2414a8377076a 0x255c4338df106ba 0x14da6f8c06b1302 0x37c46f44df98a7a) (w 0x17944d487590e66 0x37a64d185f112d6 0x4d46318df91321 0x2854035811102ba))) (q (q (w 0x25ac2388de916e2 0x21a44d185e50be2 0x9d459f4de79bce 0x1a940f2814a9bd3) (w 0x14c429b850f1be3 0x17cc4d14dfb8a7a 0x379e6f38dfd919a 0xb9a6ffc4110d49)) (q (w 0x36d42924e01849a 0xe3c3a84db5978a 0x2c8e1c68b228ea3 0x119a700c3311c01) (w 0x37a2701c6af0f02 0x1e3c3b84e058782 0x38261038c009c0f 0x502705ca31072d)))))) (q (q (q (q (q (w 0x1ad40ea8e0d8de6 0x1092707c3b50762 0x384e2008e1183ea 0x300a015c02b0121) (w 0x16ac2ef4e1584fa 0x386648a8b429c2f 0x193270dc35b1935 0x29f23fbc5970fee)) (q (w 0x19d270ec27b04d6 0x38861e08e1f8be6 0x56a711c4c90b89 0x26f455c4e2583f6) (w 0x24646e089169c4f 0x204c3648b889c53 0x13b410087f69c57 0x381e70386448fef))) (q (q (w 0x7e428b8a3502b5 0x38be2a386729c5b 0x24542b785691685 0x2d443a54e318d36) (w 0x326a5a8c25d18b2 0x45445e4e338e62 0x1a8419d86389c6b 0x38e64918e378d4a)) (q (w 0x326a71dca150eb1 0x17946e04e3d86a2 0x32ec30f88d29c7f 0x1eca720c25504ba) (w 0xf1c33a4e4393ba 0x23ba723c8b71c8b 0x29a40ae4e499756 0xd7455c4e4b876a)))) (q (q (q (w 0x2d3418c825904c2 0x1d643998b5f056e 0xa541bb890d1226 0x35e415b4e4d80d6) (w 0x27dc3628b5f1af3 0x7a463887450e96 0x392c7268b7102c2 0x2eac4778377022a)) (q (w 0xf1c45b806b052a 0x244433a83c910ee 0x393e4ee8c629c9b 0xddc09d8cab0769) (w 0x2eac4778115052a 0x391c7268a3d10ee 0x32ae7268c61122e 0x329c1cc8e411235))) (q (q (w 0x2eac4778377022a 0xf1c45b83c910ee 0x391e655891d0cea 0x244448d8e411945) (w 0x22dc72389170a82 0x19d41e483c710ee 0xddc655891d0ce6 0x246441f8bab11de)) (q (w 0x179448d4cab9c62 0x98418c8ab89c83 0x32745a682b704b2 0x27dc5b886c516be) (w 0x392c3a2874d0e96 0xe5c1bb829500d6 0x24741bb890d1226 0x38c448c8cab1c82))))) (q (q (q (q (w 0x39362f8891a9c8f 0x4546558e471222 0x15b42ba8b429c8f 0x225a48ac69b122a) (w 0x150448889150df6 0x391c47783bd0cee 0x346a5a1ce311232 0x17cc48d4d1b84e6)) (q (w 0x32ac5a188b71c8f 0x1a8420786389687 0x394e4918e518d4a 0x2d0e5a18b8d10ed) (w 0x394a2fdc5c70bf5 0x394e48d83c914b6 0x4440fd8df71705 0x17c448a8911112e))) (q (q (w 0x32ac71889191236 0x394c43b8b43122e 0xf1c2a886769cab 0x32ac72a88b70bee) (w 0x2d0e5a18e311ca6 0x10aa655c2070851 0x245444b4e5393c2 0xd6c71889190fee)) (q (w 0x1a643058b431216 0x395e267869a9cab 0x19ca72cc6990c4e 0x28d45c94e5b8a9a) (w 0x21dc09d8111197a 0x318448b85051cb6 0x244448a88971c9a 0x242c71889191caa)))) (q (q (q (w 0x2a3c1cb49159686 0x2e4e100811b0856 0x2e1272ac4ed0c95 0x27244f14e5b8a9a) (w 0x38e272fc76d1cbb 0x329c6384e39903a 0x23bc730c377022a 0x31844fe8877122e)) (q (w 0x245445b85f71606 0x1d343e785969cc7 0x23bc103837718e2 0x22dc1e583c110ee) (w 0x13b45a1890b122a 0x38c448c8e631222 0x245648a88b71c72 0x34f25a1c04708b9))) (q (q (w 0x43c5c44e318cb2 0x2fa62798be89713 0x1e2271cc1290749 0x398e23f85cf13f6) (w 0x23a732c5050a45 0x16ea35fc6bf0dae 0x15042384b439686 0x97415c4e6788e6)) (q (w 0x16362c6864a9cd3 0x1652729ce530fa5 0x187422e4e6b89da 0x39b62d685c10b7a) (w 0x2b6e22e861d15b5 0x22da737c2550751 0x3a4227803117ca 0x246c28b85150be6)))))))) (q (q (q (q (q (q (q (w 0x27ec4ee8c3f1842 0x244c3c4878b0f62 0x2444232883f121a 0x179448e4be58a0a) (w 0x39c615b891b052a 0x179448b84710a6d 0x57448d81350276 0x454420873316e2)) (q (w 0x2ae2739c06b08ea 0x2d34725826104b2 0x39d60358377052a 0x39d473bce411239) (w 0x39cc738835d0692 0x19cc486891300d6 0x2e1448d4e73822a 0x23bc73989111ceb))) (q (q (w 0xf241de88b710ee 0x1a32739c677078e 0xf0c5404e798ca6 0x1ed63da85229503) (w 0x2a0a73dc4650909 0x36942434a838a82 0x39f628185169b4b 0x18544698dd51235)) (q (w 0x375648a89210c16 0x39fe13b809b12f5 0x3a0601b8043058d 0x3a0e2128b6b02bd) (w 0x3a1628281150a2d 0x1d3e1ce874f072d 0x2994743c67f0d1d 0x3a1a744c34b124e)))) (q (q (q (w 0x18c43254e878c1a 0x31c43288c069d17 0x301e08a8b210d22 0x208451d86c70f2d) (w 0x4543cbcc07104e 0x29465288694980f 0x2bbc23f4e8d86a2 0x149c610813d09da)) (q (w 0x1eac3d889fb0dd2 0x20fc48689130f4a 0x2bbe282891908ca 0x3a3e2c1858114c9) (w 0x3a3c3dac7b50b1d 0x13b45b1863100d2 0x174c2ea85a508ca 0x243448986e90e36))) (q (q (w 0x24642328295107e 0x1740f481749d1f 0x2f942768b630b2e 0x1f3429381350cea) (w 0x14542278e8f0f6e 0x119457785170202 0x152c48c850508ea 0x113c0ed4aef8cee)) (q (w 0x174c28a813d08a2 0x27ec36385271842 0x119440d88210f62 0x8242154be58a0a) (w 0x179433e4e8f86b2 0x4412289588cfb 0x17942d585df1b86 0x2bbc48e891b1d23))))) (q (q (q (q (w 0x11d4420851f08de 0x2e2c48b4aef8552 0x8245324aef95de 0x108c2158e1307fe) (w 0x2bbe57788769d27 0xa5474ac35b0565 0x2ec65d8874a9d2f 0xddc1e4890b072a)) (q (w 0x248a74cc3c311de 0x2da42f2846f12aa 0x145274dc4751082 0x174c22687d913ba) (w 0x1a44305864f0b8a 0x11942828be50d2a 0x15142a589171232 0x2454490883f1226))) (q (q (w 0x3a6412a82950ce6 0x246c1548e9b123a 0x11943c884848fb3 0x39c40a084f10e66) (w 0x1abc02e86f30dbe 0x40407481770d6a 0x98441f890d1226 0x3a6c48e8e9904b2)) (q (w 0x10041ff86710552 0xd6c21581e90846 0xf0c477891b0fb2 0x21dc57783c91216) (w 0x14dc48b4be5826a 0x1a435c89e9027a 0xe5c3a586c5056e 0x2434489813517ca)))) (q (q (q (w 0x11d44208471107e 0x3a6412c8261052a 0x3a6c48e83770ce2 0x108c20083ff0552) (w 0x23bc48d87d906b6 0x2bbc1e4890b0786 0x298c10647d990ee 0x1ae438b89e9020e)) (q (w 0xe5c15b80690dc6 0x1d5c4e486c50f1e 0x10043ec83b50ea6 0x108c21583f707fe) (w 0xa5441f890d1226 0xd6c74c825904c2 0x3a6c48e83771246 0x242c1e188ef1236))) (q (q (w 0x2bbc43b82a90792 0x10040748c828fb3 0xed41cb82b707fe 0x27dc4e4872f16be) (w 0x1f643b5876d0ede 0x3a64130825906b6 0x246c74d891d052a 0xaa441f890d1226)) (q (w 0x23bc1bb83c91216 0x1f6643b8aef0786 0x2bbe1d882ab0729 0x387a5f2c6810d21) (w 0x39c648d8c838796 0x3a662d585ad054d 0x22da74dc3cb0ce9 0x1f6643b87d91ce2)))))) (q (q (q (q (q (w 0x1f64488854d1ce9 0x2bbc21147d990ee 0xddc4f08a3b0eb6 0x39c61fb842295df) (w 0x1dbc2e8862b0d4e 0x1cac4fd89230e5e 0x3934488806b056e 0x3a763ec835b052a)) (q (w 0x18ac72a8df91231 0x4d409d89170d4e 0x195c5af83b507ee 0x27dc3f889231d3a) (w 0x1ac15b872b0e5e 0xd6c726891108e2 0xa542e387d91082 0x1cd46b7815e9bf3))) (q (q (w 0x37e473b4d6f8d92 0x41408986ae9bf3 0x1b7c74ec15d1c9b 0xadc6988203075e) (w 0xffc36487351ade 0x118c4aa4e9f8802 0x1abc675891b0906 0x57437e86c5192e)) (q (w 0xa3c1d7891d1c9a 0x248c23a82a9052a 0x1ac74f87af0f26 0x244c486883f0fb2) (w 0x2c5e0898b1699d7 0x370448c4ea18fb2 0x4ec1038e289d47 0x1f64035815d1706)))) (q (q (q (w 0x245c5cc8ea29c53 0xed43ec813b02a6 0x2dc47508dd91c52 0xadc395873313ee) (w 0x1f4c3d78df919d6 0x20fc3ec806b1d3e 0x15ea675c913121a 0x1fe467586df09e2)) (q (w 0xffc20089231d3e 0x20fc486891307ee 0xeda675c7d900d6 0x246a535c2b714d6) (w 0x29ac14a891d12aa 0x14f448b846f0276 0x11d415488410ce6 0x246449187d900d6))) (q (q (w 0x1f646fc8ceb197e 0x4ec2328c3e9083 0x33ae32c852692ab 0x246a420c35b1081) (w 0xa5448e85df0b56 0x4ec6fc83b7051a 0x315c48c4e298fb2 0x38a44fb876b1c5e)) (q (w 0x21044888df90fb2 0x38a6103859298af 0x315c74fcc61122d 0x315e42089111bf2) (w 0x27746148c63122d 0x81c655876d0ee6 0x1db44ee8e7d0fb2 0x2f5a614c7d91956))))) (q (q (q (q (w 0x11b424d891d00ba 0x26fc28a8917089a 0x139c61481131c62 0x1cbc3e78da70b2e) (w 0x1dcc4fb87b113ba 0x32ac3b5876d0ede 0x1f644868913040e 0x118c42089111bf2)) (q (w 0x245a614c35b18ae 0x1dac2a087b11be6 0x38bc48c8cab1852 0x24446fc87d906b6) (w 0x30a662b84631082 0x393402f8b950a2d 0x2e5632c83811bb2 0x1ee46a7855b0a29))) (q (q (w 0xd6c2758dd70c1a 0x277436f86e70eee 0x1d5c3628753140a 0x1d643e785971c52) (w 0x1d643e78da7040e 0x248441f890d1226 0x246420083ff122a 0x21044888c291c5e)) (q (w 0x1f4a2adc7d91bf2 0xd640328da71ade 0x30a47178919040e 0x1f646fc88411222) (w 0x210474f891098af 0x390c6314cab9bf2 0xa3c2348e4d187e 0x32ac09d83b5052a)))) (q (q (q (w 0x81c36f8b950ab6 0x21044888e2f1232 0x1e1c48687d91bf2 0x10041ff8c570dce) (w 0x156e41f89131852 0x21061c4838b14f9 0x1c6c1da86570ba5 0x1ede3dd87b70eb6)) (q (w 0x19541da8ddf0ba5 0x11943db85270cb2 0x375447747b78276 0x281428b868d022a) (w 0x195432787d913ba 0x2ae25cac9151242 0x121c6d383190066 0xed45af82b7056a))) (q (q (w 0x1d4c396878b0f92 0x14f448c84ed172a 0x156c485890d1226 0xa543db891700d6) (w 0x2e562d386570fb2 0x30a62ad8e731215 0xe8a5cac911172a 0x23bc1de83a51a36)) (q (w 0x373262bc37506ee 0xef468c8273050e 0x1b2464e8e269957 0x34663e387d313f6) (w 0x27ec1a487ed1d15 0x34646d38e271572 0x45412c82611c96 0x315c65588ef1946))))))) (q (q (q (q (q (q (w 0x13b437d891b112e 0x2e54614853d1232 0x242c41f890d1226 0x1edc48b806b0ab6) (w 0x2e563ec82951222 0x38ec1da4c299cea 0x315e09d83771d0a 0x32f444b8cab1235)) (q (w 0x23bc282875313ba 0x2e542a0891718ae 0x242c3ec82951852 0x286c28b4cab8ab6) (w 0x1a9c3158a2a9437 0x286c3d289fb1246 0xed41db837507ee 0x315c47783bd1956))) (q (q (w 0x150448b85050276 0x1f6414a8b951852 0x246a5cac55b1216 0x30a65ca891d14b6) (w 0x242c1bb88ef077a 0x2e5473b4cab8ab6 0x19446d28b7e9a33 0x16ac2e08d57089a)) (q (w 0x13b4651891b04aa 0x248441f890d1226 0x32ac5ca891d122a 0x242c61483bd11de) (w 0x3a8c3ec806b0ab6 0x2e5448e8e41122e 0x30a463689109853 0x247648b8b95123a)))) (q (q (q (w 0x1b245cac2ad02b9 0x315c65387af0732 0x454282813b0a2e 0x24763ec891d1956) (w 0x27aa294c7b10a51 0x3922614c293051e 0x34642ad890b123a 0x24763de85008ab7)) (q (w 0x72c0af4c578f72 0x184c4934cab8272 0x391c4fe492786be 0x31c22adc55b116e) (w 0x4ec1bb81151472 0x34660f484389473 0x346e50289dd1105 0x23bc48a8c071241))) (q (q (w 0x11c22adc7d90ab6 0x37ec33985ed0bee 0x81c21547d98a7a 0x19fc308868e922b) (w 0x355e68d876c9a9f 0x33141cb4d6f884a 0xb02662c15502ae 0xe24042840f054e)) (q (w 0x9d41d18c0b0866 0x17dc40e83691ba6 0x1b0434a4dcd8cea 0x375652285d48d83) (w 0x2d7c14a86570ba1 0x32c06385949baf 0x31e610f8c789bbf 0x37e606480cb0c99))))) (q (q (q (q (w 0x1f52598c3771661 0x389e2d58b610672 0x5d271dc213017d 0x88c71d4e418286) (w 0x41e08383969c77 0x1ae2721c3ff0d71 0x165c2c980d103b2 0x7740bd4e478632)) (q (w 0xd7c2154e4982fe 0x1a8a73ac1fd1ce7 0x2b541594e77881e 0x1af62c086bc9d17) (w 0x3a7e1bb811b072d 0x2e541da4ea19476 0x3a8e08d8ba8972b 0x33ca752c4e50d41))) (q (q (w 0x6c0098c8d0722 0x1ede14a87b69d4f 0x3aa628880f10acd 0x52a753c01d1d4d) (w 0x1fcc29c85310a7e 0x6c00e8449088e 0x15c4f24eab991a 0x3ab625887f3088e)) (q (w 0x2a6e1c583bb1535 0x2e82556c2731559 0xcdc12944d389a6 0x19446194ba18666) (w 0x19ac40489dd0a2e 0x25fc30e8b2c9d5f 0x228e4518b389d63 0x177a59cc38707dd)))) (q (q (q (w 0x16ac13f826d088e 0x285441088829d67 0x1a42441c74d13aa 0x1a141ee4eb5966a) (w 0x1b8c3838a65030e 0x8e418a89ea9d6f 0x3ae6104841f07b6 0x18265f4863f0c11)) (q (w 0x3aee2fb80830595 0x3af61f9833305cd 0x3afe218833d1c75 0x302a230c4cb08c1) (w 0x4944544ec184f6 0x1eb428b4ec38fc2 0x18ac32447ad8222 0x3b060968ec09d8b))) (q (q (w 0x1fcc558c3891561 0x1f72763cbeb1d82 0xb2a764c26b04f6 0x182c3244ecb84fe) (w 0x3b3e12d89e89d9b 0x39ea6bbcd770a4d 0x7ec3604e7b80ba 0x27745028c469da3)) (q (w 0x1b0610086c0988f 0x1a82769c0930371 0x16c2388ed58bb2 0x3b462768ed09daf) (w 0x2f3276cc6390d41 0x38ea76dc5050222 0x3b7621c8433081e 0x149c32dc79d0cb5)))))) (q (q (q (q (q (w 0x22a40968ec29dbf 0x3b86022845c9d87 0x165a771c1910381 0xa9a277c4ef0412) (w 0xb2c2e0832b0b56 0x4401b8e81008a 0x10d41b38e3a9d03 0x19842984ee58866)) (q (w 0x36966d285149dcf 0x18ea237c05b08dd 0x28ec3e94ee98b56 0x3bb62f48e169dd7) (w 0x14ca59dc5f51675 0x1d2246c539091a 0x334324407584ee 0x3af44144eef819e))) (q (q (w 0x6641c78019001e 0x10244e083f28333 0x13540d5819a9053 0xbe418083ef01ca) (w 0x25400780470072 0x2ac476087dc808f 0x18224e0c3c117d6 0x6c3ee46098c82)) (q (w 0x11fa320c987003a 0x4ec7124ebd89da 0x4ac13d83a69de3 0xb2c19582a69de7) (w 0xe5259ec077167a 0x1d6c37247318e62 0x4c3204ef5978a 0x82435c4641930e)))) (q (q (q (w 0x3bde211842b07f6 0x6f404d81910fb9 0x156c48f4ef98386 0x11c602d8470923f) (w 0x138a239c05b08e5 0x16c73344e380b6 0x21061c388409ccf 0x2f3a4bfc97f1659)) (q (w 0x4a468448df91be 0x2f605980bc965b 0x289a43ec50f10f9 0x16ac6664a2780a6) (w 0x33361c58dac979f 0x1d2684c3cb1d75 0xe0c076407586d6 0x90e1c2824281db))) (q (q (w 0x389a1c2c6811b2d 0x17a47594d978bce 0x2a8659d8aa09b5b 0x359249fc833127d) (w 0x4473f4b3b930a 0x389e0088e6c9acb 0x30a2718c4411c61 0x13645f44c2980a2)) (q (w 0x37361dc8dcc97d3 0x391a22fcadb08bd 0x3a946284adb99e2 0x142e28586bc98a3) (w 0x18ba35ec3771945 0x3404533462f89be 0x161626e858494cf 0x3a22304c4d90c11))))) (q (q (q (q (w 0x16c2f04ca386be 0x540cc45e180b2 0x3b608280ec8333 0x18e2716c1111c59) (w 0x19742dd4e47816a 0x39fe0ca85669cdb 0x46c744c5051811 0x27be4f782b69d4b)) (q (w 0xe342d782691845 0x2ac476088029847 0x1e541064eb397d6 0x3aee29f859a8f2b) (w 0x3bee130825913d1 0xfba635c50f18d5 0xb841854efd832a 0x3c064ee8bd09dff))) (q (q (w 0x3c0e4ee8a051155 0x814782c06502bd 0x3c2613983a89e0f 0xfc2785c195037d) (w 0x10341f64f0d8812 0x19bc78188089e1f 0x6544238b0a9e23 0x45e08b88309617)) (q (w 0xe5a789c3870749 0x3c564e48a051642 0x342a78bc06917f1 0x137c36f86af06b6) (w 0x3c6e72b86989e33 0x11ba78ec3c11039 0x106278fc5450a9a 0x7220cc32d103e)))) (q (q (q (w 0x188c00e4f218c42 0x44585801c9e47 0x27c00e4f25802e 0x3c9e00b80111616) (w 0x2bfa794c3771789 0x231a57fcc9b09da 0xd6c45a4f2b86b6 0x209c51d8bda9e5b)) (q (w 0x3c841884f2f8d2a 0x27846374f3184e2 0x108a799c6691026 0xdac5824f358eea) (w 0x308a582c017184e 0x2bbc4094c23853e 0x1e8427a4f378cd6 0x16bc12947a18d5e))) (q (q (w 0x3cee08a888a9e73 0x3cf66a8810b0d5d 0x23225b2c54116c9 0x22244b38995197e) (w 0x2c2c2ba801c9e7f 0x3d0634e80170022 0x445858f311345 0x3c9c1718f41002e)) (q (w 0x3d0e1fb8b229e83 0x26fa7a2c6570761 0x118c6f94f4788c6 0x133c0df4f499322) (w 0x3d0479189a29e97 0x2c2c1718f271e62 0x4c2791c011002e 0x28dc0ad4f418792)))))))))) (q (q (w 0x10e44058abc946f 0x3c3c4d2480b886e 0x5c0088b0b1e62 0x3d361c682e31e4e) (w 0x108c3b589f70761 0xc2c129833f051a 0x3cc461188c89e9f 0x4458582e31e4e)) (q (w 0x3cc44994f51802e 0x4458582e31e4e 0x31ba7a9cf4d002e 0xe544ea876f1e86) (w 0x3d467a88f5306ee 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14942159955973048942596),(9,119860593524869),(13,119860593524883),(14,119860593524899),(15,1008895386771816544),(21,9887797121270665052173),(26,15384913344988327419909),(35,2431064375634437656085536154981390103377748101),(54,9740061028098951421956),(55,9740205143287027277828),(56,9740205152083120300036),(58,6789181034780523896965),(63,995364245246312501),(66,109961968525449),(67,900812294115631236),(68,900812294652502148),(87,14942214005766452543494),(94,102816283893919),(118,227050896171027),(123,14362566807),(125,124256760553619),(131,1387137825643929619),(139,119988322805688494993874950),(153,8707908163811694452905),(160,10256777031044749778962),(164,66524010545177),(165,86871620378770),(166,117657945956498),(167,117658348609682),(180,869299194036592809),(204,120409074008211),(215,121506639339669),(217,123709890470023),(218,140203706032315),(219,124258908168355),(237,255045572327589054522597621764),(268,88521357598816),(285,1315079131691786244),(289,124825391170226766032961571),(293,115461070430371),(333,10847144907794660253730),(337,95668787273890),(338,126455515512999),(339,126455515504802),(349,455615435660289574526656888980),(350,767588112586946646435689562162),(382,435807185773713844141019365429),(388,76472675437231183485968532),(412,131402915176610),(432,1582186420220897410657437207363590),(450,8389353540),(488,163421384845592134983488684036),(501,17114316911),(524,42207167515499050028812074520858042502),(525,139650796044433),(541,89070240825411),(546,887298196832829572),(547,109412279795844),(548,950348591616016516),(549,1022406185653944452),(553,1459208065542299652),(557,125358017413317),(558,112163609419908),(559,139101644300420),(560,130307430326404),(563,179226167279687),(564,179227241021511),(565,179227241136199),(567,14362935495),(568,15436677319),(569,15436792007),(582,1049456924771819670),(585,1071983720276738214),(595,14942340130748496445506),(596,66524010659865),(597,923326993851793540),(599,869299743993495686),(600,986377388634980484),(601,89070240825351),(617,1031448573240443021),(619,65289410679062857581273236),(624,123160135082128),(625,128107467563177),(631,1585320400047841297),(634,12396644407632368042000),(638,123159329734856),(639,114912656949392),(640,1576312652513886238),(645,106398090135932982180520005),(649,119861130453138),(653,186926976614468),(658,188022797295641),(660,1860038328989564950),(685,16711630906),(701,1657464863356223536),(702,66524010659869),(703,8389599291),(706,841828244438817894113287995398),(707,1576312102422495262),(708,1648378493627318318),(710,13577299087541930426401),(724,262474119589653374185372696580),(728,126459139874978),(735,8707903660212067082409),(752,130857454854279),(765,1049464070926041191),(769,15237560105068705497138),(772,4605269957576641661647759859619637851299495942),(791,18444864046566870888793636277804122116),(793,8449514108801221181593),(795,17047609574),(796,16040902830),(797,1144041864204927174),(800,17047437516),(813,1544801748974714930),(830,1121523316177961144),(836,14757953772948514619450),(853,10403119255),(854,14352044320389790793794),(855,14499438098204019703812),(856,837765198806908986),(857,1825580282690812405835944039596036),(858,14794586003383372529668),(859,14794766178158820032578),(860,14610172612439680614406),(861,15089733908562725355524),(862,240186362219948835941935947782),(863,1582216129874555527191914881269764),(864,4612172460518827106333),(865,169882935656468),(866,3481897),(867,3449173),(868,3547417),(869,1860034479020982297),(872,3252489),(873,3318025),(874,3350793),(876,3219725),(877,3350797),(878,1878068121400131634),(879,14462598659850004201478),(880,1896082519909613618),(881,14794640053176776130566),(882,1945622115810689074),(883,15089787958356128956422),(884,3481929),(885,3252501),(888,3252503),(890,3350807),(893,436889298781052953),(895,1955580069388444925960),(896,8449410519962276364451),(897,3219739),(900,3350811),(901,3416349),(902,3514653),(903,3547421),(908,3350817),(909,3481959),(910,163423802844805316831514509316),(911,3219749),(912,3252517),(915,3252519),(919,3449129),(920,163281033904164),(922,3547433),(924,17614096474918247351157474233877225490),(926,3416365),(927,3481901),(928,3547437),(929,7600927850414807957638),(931,995408229403304106),(932,563017027187785757),(935,119997251088368065889599494),(936,104466155282579),(938,1445712109395918889),(941,3547447),(942,3383611),(943,3416379),(945,3547451),(947,193137991266184144307630505990),(948,89070240825423),(954,2629753),(955,3219781),(957,3219821),(958,3252549),(959,7969822190145161560087),(961,3252551),(962,3285319),(966,3449161),(967,3481969),(968,3514697),(970,1947304454500553425822304321011718),(971,68723033710612),(972,927846538478362758),(973,10920688689159931633669),(974,3514711),(975,15053020595190753755202),(976,15952379012785535331404239574199746564),(979,574474001664461016664517189785),(980,3121493),(982,563009332552376345),(984,3383639),(986,3579091736498885230662),(987,463918595274252313),(988,14499618272979467206722),(993,900808995714924616),(999,3514721),(1000,774708206148550700),(1002,8781695141208057897161),(1003,1860053722890649650),(1004,77078208492409442245214342),(1005,756693807639068712),(1006,139648849559684),(1008,125355198398596),(1011,729668911339962396),(1017,963859390498111574),(1018,810737003167514676),(1019,3984933609221654970397),(1021,563017030207946802),(1022,864780198695960640),(1023,1116981777828708472),(1024,729666712316706840),(1025,1134996176338190460),(1026,65893984305373307922112576),(1029,34564106544687543879804660734814683270),(1030,8080516166485946712196),(1034,8154447271713762754692),(1035,170428463489046),(1036,510089633756239082487679156358),(1038,136904701313193),(1039,510089633756252594936701231238),(1044,58337718294913013125521562),(1048,14647012061241271173124),(1056,99517815881786),(1059,986391134744920196),(1061,131403183644834),(1065,58337054131054968615149713),(1086,990912328974688403),(1089,20737662996),(1102,2548021),(1105,119860458913820),(1109,1711554783767003156),(1118,34088417411092),(1121,119860459012136),(1132,7121298991500185829529),(1135,119860459044908),(1139,69218936178207301413707815),(1146,12949965645805820968966),(1149,119860459110452),(1159,864793391426117696),(1162,1441205211434975257),(1166,1765463836863447070),(1167,12483231802),(1171,2535571098588731946571302363709446),(1174,119860459208768),(1183,415961757322706005379592093700),(1184,169335864074260),(1185,1121502422235496596),(1186,101167217877155),(1188,170428262113321),(1190,797232803100295327),(1192,1585320400047841309),(1194,1540287703248609305),(1196,8560320698774136848516),(1198,9187519006128783786116),(1200,5719053679877752840242),(1208,1076457628526428294),(1211,130300517499001),(1212,196827951161423),(1213,56221544649715656311455884),(1215,136354073247864),(1241,175926223028269),(1242,175926223003693),(1243,1585320401255981088),(1244,193520556679200),(1245,12618969115633971109919),(1246,196819494387759),(1247,1540278906820018201),(1248,1144051206697853085),(1249,99517413482644),(1250,8301962670360853979270),(1251,71333670855769177309012108),(1252,3416373),(1253,3088693),(1254,544988885588221981),(1255,3121273),(1256,68727665008748),(1257,208915598770235),(1258,3449141),(1259,2150158270771006118228631549427716),(1260,105565935583377),(1261,17047724257),(1262,3416405),(1263,170434436251698),(1264,3547457),(1265,20669964308),(1266,120410953269398),(1267,169328750534692),(1268,14647012050793696116740),(1269,1582191371073917402547305542893572),(1270,3166811997257155560194929251853385194191060998),(1271,19647332181198188725927944),(1272,3088705),(1273,66524816064544),(1274,1026915284316102803),(1275,3383607),(1276,2629943),(1277,3383655),(1278,136904768397481),(1279,124259512238227),(1280,869299193835290793),(1281,2547833),(1282,3416445),(1283,3121473),(1284,21542969466),(1285,563017027993190432),(1286,209461327675424),(1287,4612235510912603635737),(1288,8707700969090300878988),(1289,169328750534676),(1290,3514709),(1291,3121461),(1292,9187455939787927240776),(1293,1531325040523886674),(1294,544971293200875552),(1295,2531449),(1296,1582186419313723367543556622385158),(1297,1387137825644060713),(1298,12544758856503725711380),(1299,3763523139640452431888),(1300,8707655931444088512657),(1301,13209264933140575862806),(1302,193140408490553001469529890820),(1303,1657384041869484077),(1304,2793781),(1305,3121467),(1306,2793753),(1307,1391629878721429524),(1308,47832312782856),(1309,3547445),(1310,1121523864054538393),(1311,1612349146651181097),(1312,2072685),(1313,9334975845334053494932),(1314,3088743),(1315,1071983720276500646),(1316,1860047126156558374),(1317,3449209),(1318,1585320401457127453),(1319,9187541524128665510052),(1320,68726725148720),(1321,228702781046816),(1322,4612122907727376916505),(1323,2892097),(1324,563009331411681312),(1325,136904701681848),(1326,2089023),(1327,125908175700131),(1328,176475777417238),(1329,13577952160615324262448),(1330,2150158270771006118235229424582662),(1331,7464194160325719286939221154316294),(1332,2547993),(1333,2287612460464636870664),(1334,1121522215793655977),(1335,136904701681880),(1336,1139540463332368590),(1337,977391630326628438),(1338,833265447134494760),(1339,22818627666),(1340,1026909235994951744),(1341,1121522214787023001),(1342,837758600931737658),(1343,833258850064728128),(1344,1121523864054440089),(1345,1121514518205628585),(1346,833258850064269364),(1347,1026920232185536556),(1348,139103590645933),(1349,8120885316),(1350,58337054131054968682258568),(1351,2629941),(1352,69218419556783805007446152),(1353,16980418733),(1354,3407993),(1355,7121258459103539544200),(1356,2793593),(1357,106115020038291),(1358,101167217713299),(1359,1121506820483260569),(1360,70126147164348933305843845),(1361,186922815750164),(1362,31133308234820811571667012),(1363,66526963638304),(1364,1121506820281933977),(1365,17114341563),(1366,125906430894243),(1367,1148524020402372762),(1368,101167217844387),(1369,8120729620),(1370,7600927850414539522182),(1371,118211594469399),(1372,193138595101796555179694358532),(1373,25502392365),(1374,7600927858112328761478),(1375,170428463489062),(1376,187470289600532),(1377,574469467638996418572978274436),(1378,169328347742228),(1379,66524413337620),(1380,8560158544446727987336),(1381,725165861937872960),(1382,25502392379),(1383,66524815949856),(1384,8523368657784919367830),(1385,1441187618846277664),(1386,2433145),(1387,66525956964372),(1388,1414197357566189594),(1389,119696643086559981580058630),(1390,16980222149),(1391,8560329707622390669481),(1392,23576378033474275484352518),(1393,9335097462319832473764),(1394,9335097462319832539309),(1395,4482954797575102453441908524089478),(1396,66524010545172),(1397,1062977070912282820),(1398,62266579594166224563601542),(1399,1950094376940511273),(1400,1333090231465041928),(1401,402907283746100504507686421772908233818116),(1402,1535756613347213332),(1403,8707705472689861066915),(1404,8560118009301034098824),(1405,9408767325230800699526),(1406,77076621928286872113643654),(1407,32644576126734451198951449),(1408,16980385949),(1409,136902687924377),(1410,62266579571652625077354636),(1411,869299194036609193),(1412,68009493651589786521206920),(1413,66195588485396870957416580),(1414,1657384041869320233),(1415,1144051206966386752),(1416,9408767324131020636294),(1417,136903694753973),(1418,7010605009111549714582),(1419,186921875873797),(1420,1062977070777532579),(1421,1040449725517078678),(1422,16980344941),(1423,136903694753945),(1424,25502392371),(1425,104466155413667),(1426,1477220814650114065),(1427,188022797295638),(1428,193138594917351632440735694852),(1429,68727597342740),(1430,815240603533221912),(1431,1657384043010195473),(1432,1396256078056300569),(1433,12101501001654193168409),(1434,3121463),(1435,120411020517574),(1436,104466155479194),(1437,76770700660638330011238416),(1438,41376927457355189595280232120340127877),(1439,102816686710948),(1440,869297544567750809),(1441,71335183677961895713243301),(1442,16980271310),(1443,169328347742233),(1444,1040450275608510665),(1445,66524010659876),(1446,1333122117302255624),(1447,170978420703280),(1448,463899901898891305),(1449,20804157447),(1450,563009331411771440),(1451,69823915520289693616095396),(1452,66524010659860),(1453,8120606740),(1454,68723839295533),(1455,1396172513494843433),(1456,1040457422434017446),(1457,1477234008990990344),(1458,75264155635161002522738824),(1459,1387141124380270633),(1460,1121523316177952921),(1461,2629913),(1462,8560320698774203957381),(1463,1441187619047579689),(1464,3514649),(1465,3088665),(1466,544953148775776276),(1467,4464440851152175808532),(1468,12483649703),(1469,8707786537483153735837),(1470,9187451431792065970328),(1471,1531268957846544409),(1472,8707903660214080315556),(1473,10330505466592283009044),(1474,136904567357641),(1475,22818627733),(1476,84628386370166254490329113),(1477,136903627571353),(1478,136903627645081),(1479,175926222888992),(1480,175926222856224),(1481,3578961113415846068253),(1482,767607451009167869778006818836),(1483,14610298737421724516418),(1484,193520556646432),(1485,3800322045598761295880),(1486,176478126473248),(1487,10330613570576129957913),(1488,8338788606713825362083),(1489,1031423832416952468),(1490,1031430429688086697),(1491,106115221422143),(1492,8120885268),(1493,136904768495797),(1494,544988885588246557),(1495,9334975835989278490781),(1496,1391668914068725796),(1497,8707786535833684967581),(1498,136904701575369),(1499,66524815925280),(1500,3449113),(1501,3121433),(1502,230903951990816),(1503,1585320400517308441),(1504,13208332681419566948390),(1505,9187509997279993208996),(1506,1396163717401821209),(1507,563017030879019056),(1508,139654688743593),(1509,136904298913976),(1510,563017030879035412),(1511,1062976521022054601),(1512,1531393201653710868),(1513,1031448570488528965),(1514,1477234008990973960),(1515,1333122117772058632),(1516,436889300391763993),(1517,20669964324),(1518,22818021396),(1519,1445703313302896665),(1520,3210026235240055570457),(1521,2251510887994791519974630409420804),(1522,25502392411),(1523,118761685434439),(1524,262472608100405034160608231430),(1525,101167217746067),(1526,67706635115478962431623264),(1527,1261037034869563400),(1528,66524815892512),(1529,68727664689172),(1530,7932901677101242024083),(1531,139650460000377),(1532,12101501001654192971784),(1533,170427859386390),(1534,2398292919958219440136),(1535,102816485245076),(1536,238718270189019144),(1537,869294245227561108),(1538,8120606749),(1539,8389042201),(1540,45083533918228),(1541,1121495824360308884),(1542,127007687327907),(1543,1261021640901419016),(1544,614076597166918515468591693976),(1545,17114292383),(1546,3088753),(1547,70125113957525223174881433),(1548,1261055726097432584),(1549,87045020434203659607384080),(1550,14351864145614343290884),(1551,8117346601489669456017),(1552,1540284404982276166),(1553,1040434329870999715),(1554,8117382631936224231557),(1555,6899875012220888047756),(1556,193138594917351635189179219972),(1557,8389599283),(1558,2695449),(1559,14430126215),(1560,66526023950356),(1561,8389607545),(1562,8120606756),(1563,170434436153382),(1564,9408884439714182324393),(1565,1657384043010400304),(1566,9297974263098257735804),(1567,188022327394326),(1568,8389599340),(1569,8389599277),(1570,22818021444),(1571,27985420356),(1572,25301065796),(1573,62870636635070971071570060),(1574,10000212021),(1575,3088727),(1576,140200685731974),(1577,1040450275608436886),(1578,66524010618921),(1579,262472306053458110236139733022),(1580,169328347815977),(1581,1026913077574344741),(1582,11438129874453697806377),(1583,995415928669397190),(1584,136904768676041),(1585,22817726484),(1586,186930198388818),(1587,1044961020786016365),(1588,15905824889),(1589,118761685459091),(1590,136904701567177),(1591,175926223028265),(1592,169328347856921),(1593,29058572308),(1594,16020112000496532172603412),(1595,9150400301163470823544),(1596,869291496448434329),(1597,1135028616763637789),(1598,1148524020402356384),(1599,106114684551231),(1600,118761685827607),(1601,136904566972569),(1602,6383294111765882896529),(1603,1481701871268823048),(1604,995415926924337330),(1605,2695465),(1606,14631403655),(1607,1396172513494868009),(1608,1135037413259452634),(1609,17113669695),(1610,9335119980317432512564),(1611,22817177619),(1612,1121520017039089824),(1613,10920801280799883427865),(1614,10330613552982870097937),(1615,77076621928286872986189958),(1616,136904567349449),(1617,63140865323836744350787136037151031302),(1618,1657385142521765905),(1619,20737351700),(1620,252563344724350988826827685894),(1621,1261042532360593416),(1622,972895730300870809),(1623,1477290084553793604),(1624,202326179414064),(1625,202326180470832),(1626,16040902833),(1627,1144041314314805449),(1628,8560320698774204096645),(1629,1121526065091354788),(1630,186922479886361),(1631,3578997148810740047897),(1632,1008892082800304153),(1633,233663334547504),(1634,19647332203721133792616457),(1635,462830544142487053136747127508755028279312),(1636,176475173437476),(1637,105564995911839),(1638,99516809453715),(1639,22817759252),(1640,1261090910939324436),(1641,810733155279609988),(1642,1121522215726686392),(1643,169328750534681),(1644,136904567431369),(1645,227057338966066),(1646,8707908163811694518445),(1647,828761848849531013),(1648,1947304459941199242945950717706246),(1649,1441187618846269481),(1650,1441187618846138393),(1651,1333162799232499748),(1652,22817562644),(1653,1540278906014556182),(1654,162730875363336),(1655,1657368646559064103),(1656,193520556695584),(1657,801729803912790148),(1658,3448953),(1659,544971293200818208),(1660,1787970838340345860),(1661,175926223003696),(1662,175926223003689),(1663,238048629973033),(1664,24696709168),(1665,1837529677976879150),(1666,153933775577095),(1667,1612345296145399843),(1668,9187383869000824160409),(1669,1333091880732508165),(1670,584373592600742293711931859101),(1671,1441205211435089949),(1672,1333156202632519718),(1673,1585320400517308433),(1674,10330469437794794242065),(1675,4464395810208502456340),(1676,106115221553185),(1677,27985420308),(1678,105564659392553),(1679,17114710079),(1680,106115624075313),(1681,647231),(1682,10330361344806667583505),(1683,1441205211435089945),(1684,138553096503420),(1685,22817218579),(1686,1396148323433570326),(1687,1333156202632519688),(1688,1333091880732483592),(1689,59243748473242993550229637),(1690,1062975419295498403),(1691,1031449119036588164),(1692,980472087565787576298069237766),(1693,170428261982233),(1694,6287740115727709995855576563843076),(1695,1333091881000968227),(1696,8052849493102017217186781439606790),(1697,124259512541362),(1698,68912682833143240375648272),(1699,425883413369146834369548369936),(1700,25301065850),(1701,1062976521022021796),(1702,24696946767),(1703,208915598762029),(1704,2785347),(1705,767612286712446328845199679509),(1706,23623114831),(1707,21542969364),(1708,208915598884941),(1709,8264956585624875040796),(1710,94905178124557991190716439),(1711,1261061224058265608),(1712,1441187618107891729),(1713,1441187617638129681),(1714,56221544649715656646959237),(1715,22817759300),(1716,1396172513494917161),(1717,12961311729172319095035640455412973574),(1718,1031425481885761709),(1719,562985691710226452),(1720,119688268318808558325563458),(1721,25301065787),(1722,402905289620160521229942052066356835172356),(1723,108211478892374323542409238),(1724,89467631815305588562509832),(1725,68727597793339),(1726,10330325317109160247304),(1727,111234678898645480428142638),(1728,96725650673923516201844767),(1729,8707894651363544965293),(1730,6004316215381496260706070905815044),(1731,1333126515751460900),(1732,10330361342607443001349),(1733,193520556302359),(1734,186921540288531),(1735,27985420396),(1736,8707732492637753811089),(1737,68727597342745),(1738,8523404677778193956936),(1739,8523427204579470934178),(1740,25569034260),(1741,124259512262803),(1742,14610172621787475607558),(1743,9187527986383426224180),(1744,869295894763405457),(1745,1585320400517275665),(1746,369339154808995848),(1747,193520556253201),(1748,1116992225403764856),(1749,563017030878920724),(1750,8523427179288354660498),(1751,55617266198335830102474780),(1752,69217681669002059599462444),(1753,1031425481885515820),(1754,423386197889794073),(1755,532377692804023235321168855186),(1756,10330505479787026554905),(1757,10441334576763365851202),(1758,28683330126454147512456834814838538996538088325138),(1759,28683330126454147512456834814838538996538088325143),(1760,136904768757975),(1761,8560329705973257404578),(1762,20737663035),(1763,68723436593177),(1764,4612235516959112183844),(1765,101167217672339),(1766,631424683268742803478510116998),(1767,233653469315120),(1768,68727664730132),(1769,631424683268742803478510043270),(1770,1697917539570991142),(1771,13209264933140576059433),(1772,1769950940862922756),(1773,10330361346456203501573),(1774,117659757953175),(1775,1585320401456734217),(1776,4058747605464788647977),(1777,88520887820434),(1778,532377692804023235320631976082),(1779,9298280537558255640601),(1780,842274297536159913),(1781,3166811998918771684564186394409444109461798916),(1782,1955571067137865056276),(1783,10330568534579856220180),(1784,140197934325906),(1785,188022327394329),(1786,186922815430681),(1787,154487222411289),(1788,202317387407369),(1789,9408960997608574730392),(1790,1135044010932404264),(1791,17114341535),(1792,11544125607),(1793,212947450041573385342862540804),(1794,1121499123700572329),(1795,176478999117872),(1796,3578961113415845879816),(1797,187470289715220),(1798,14757782585029880373266),(1799,51509329287314602279200047385446236164),(1800,1441205211435089951),(1801,175928370536479),(1802,1031430429688012948),(1803,1044962122512515238),(1804,119860459159610),(1805,10920801290145732263961),(1806,6863004039872313966650),(1807,136904567095465),(1808,136904567070889),(1809,8707908163813372436644),(1810,10330613546385800347668),(1811,9335097462318087569571),(1812,1585320401457127449),(1813,113944837495814414101848084),(1814,369330905518645270),(1815,136904768757961),(1816,767547912445664095210085416964),(1817,11400416626716331769881),(1818,34088417435670),(1819,2089190),(1820,828761849185149081),(1821,7600927848764735201414),(1822,10920801279150615986201),(1823,1121523316178034903),(1824,55616491376532992417751176),(1825,119686534126692399394717702),(1826,136904768495785),(1827,16040902801),(1828,7969822189595405746312),(1829,1844845557902167146504),(1830,14499438098204489588742),(1831,27985109012),(1832,17114644673),(1833,194068164771872),(1834,1657385142522028080),(1835,16980484301),(1836,16980410540),(1837,136904567234713),(1838,27984830484),(1839,21542379540),(1840,5838905369),(1841,33249260510078235318992964),(1842,188022797295686),(1843,136904634474695),(1844,10920711208807604494344),(1845,1585320401457192992),(1846,1062977070777917636),(1847,99517748903973),(1848,175934678769712),(1849,175926222782481),(1850,175926222757905),(1851,140203706032303),(1852,208915598770227),(1853,12101681162133103575113),(1854,22818742292),(1855,990912328639144093),(1856,70126146975189502283391109),(1857,2398355970353002627080),(1858,186922815627289),(1859,25502392427),(1860,47832312987668),(1861,544961945942671396),(1862,563009332418289705),(1863,1441205211434917905),(1864,9187519006128784064680),(1865,53171270007002193323556708665327484934),(1866,1333101226581344292),(1867,1333122118912909348),(1868,125909316518055),(1869,136904768299161),(1870,973105498120805273975304290310),(1871,20669964317),(1872,29058572317),(1873,66526292385821),(1874,47832312987677),(1875,981897982156161204),(1876,120960977117331),(1877,68010121061592712470364246),(1878,986377388634964054),(1879,8389599252),(1880,9335169524312118607992),(1881,76171513943032193944363132),(1882,20871880826),(1883,234970917046957106232311787439121556788302328103043078),(1884,1924905699427054138844654218362020541764606029068599607300),(1885,1013430876867133593),(1886,1477234008990990404),(1887,39548711528881885392778620303127584902),(1888,1121495824360251525),(1889,1026920231715643420),(1890,1657456061760274480),(1891,75263528306236062394720342),(1892,1144013822497169554),(1893,70126146975193350909526149),(1894,1657454962382864432),(1895,982944340424173133789904551940),(1896,4612172460518357049369),(1897,5903665253400882323589),(1898,140203370799303),(1899,140203370545351),(1900,17114644654),(1901,4612235516961393713177),(1902,77076621928286873187491974),(1903,36875853451942889156657174),(1904,112163609419925),(1905,8117409651884117090444),(1906,62266801009150949997125766),(1907,118761685827763),(1908,1144041864204951750),(1909,2892085),(1910,1040457421292904614),(1911,1657385143259897873),(1912,10330613578271906013204),(1913,6789217068525546578053),(1914,36875853451942888619786265),(1915,8032626513990533241755717719015430),(1916,628940037776913479627451900052),(1917,119988322805682997972582406),(1918,986392784549593245),(1919,6899875013320668119180),(1920,1878170372961239060),(1921,229256563884052),(1922,10330361346455935041553),(1923,10330613552982870114321),(1924,1031423832416870548),(1925,8117553783565672751244),(1926,869297544165146778),(1927,1148524020402372778),(1928,68727597793300),(1929,102816686710932),(1930,229256563433492),(1931,12101501001654193168401),(1932,3300661385720894557377733858723345749516615686),(1933,2072781),(1934,136904701288617),(1935,136903761911961),(1936,8744788135113588580515),(1937,7600900826617349382268),(1938,7600977395508267212957),(1939,7600900826617349382285),(1940,1396163717401845785),(1941,1008898681950707761),(1942,810740296265924657),(1943,68726724927524),(1944,69219046881190300020400268),(1945,66524816064553),(1946,66524816064560),(1947,544971293200916521),(1948,8523197496257114570915),(1949,1116976278525091861),(1950,118789505801816912267624452),(1951,68917036760191179489288254),(1952,75262753547488015122841732),(1953,102815948365887),(1954,170430946590758),(1955,1540340479806816281),(1956,12618707971184530522137),(1957,8744680016833405993100),(1958,7600927855912366137501),(1959,37554301578211962398209428804841488434),(1960,571990564729417336329534349348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24cc1bb8f431e9d 0x3cc41c68f5104aa 0x4458582e31e4e 0x3d0e7a685af002e) (w 0x144c64c8b651e7d 0x9bc7a741af835e 0xb8c1f683f70b5e 0x4a40d74b65871a)) (q (w 0x2c2c00c8bff181a 0x9bc61180170022 0xb8c1f683f707e6 0x27444d041af871a) (w 0x182c5b28653035e 0x9bc008831108c2 0x37c06d80e305c6 0x94c1958ccb06e6))) (q (q (w 0xe34480826f0616 0x2c2c1718f271e62 0x16bc79180170022 0x6be7a18f4d1846) (w 0x24ca230c9f7076d 0x2d9612a830b103e 0xa541bb87311d29 0x24cc480899f0e63)) (q (w 0x2c2c1718f271e62 0x323a606c0170022 0xfdc64ccc6f13f2 0x2d944cf890107da) (w 0x3c9c798838d181a 0x5c0088b0b05c6 0xcb476c8418933f 0x9bc1858ccb07da)))) (q (q (q (w 0xb8c793838d133e 0x232220cc2a9002e 0x1064464499f984e 0x4458582e31e62) (w 0x3d2a5b2c0171e4e 0x9a45828311031a 0x2c8c4cf879916ca 0xb8c7938f310832)) (q (w 0x3c9400b80111616 0x70c0b7813084d3 0xcf440c8e3b01ca 0x1d1c00880191d7e) (w 0x914792830f098a 0x5c40f830b04de 0x4c20b7c2e31e4e 0x2af411181c31016))) (q (q (w 0x1314137863702de 0x3c3c187830b0e8e 0xe3400c8269103e 0x5c00882e31e4e) (w 0x45444441319e4a 0x9a60ea815a82df 0x3c9c79881af1265 0x5c0088b0b05c6)) (q (w 0x2ac2098c1311e9a 0x9b452741af8782 0x17042658628867b 0x16b413685f30b7a) (w 0x10664d189830262 0x261a31bcf1b0c81 0x72272c4e50d42 0x139478d869b0ada))))) (q (q (q (q (w 0xcf220cc4191017 0xee4558433d8b5a 0xe0c09b83b49033 0x261e1de83a29307) (w 0x1ee41a183530dbd 0x293e1a98a64933f 0x300a55ec0e90769 0xa541db4b0584ea)) (q (w 0x2d9610486e69617 0x343a606c28317fd 0x9741ce4c2787f2 0x93612682a29d7f) (w 0x1a32151c1290755 0xeaa3d4c5150f52 0x3bec5cb4f258256 0x3cc60b883a29e4f))) (q (q (w 0xe722c2ce4d0b09 0x87c2184117822e 0x13cc366806e9e7f 0x193415c8c1d09da) (w 0x20a41f74f439a7e 0x3d2e30a868e9053 0x1a527a6cc290769 0x9644eb4f4f8c26)) (q (w 0x3d4e04d81c09ea3 0x148a7aac23713d5 0x6b41884f5788ca 0x3d6609d8e34835b) (w 0x3c927adc36905f9 0x87c46c4f5d84f6 0x344e2798d129ebf 0x192a739c2091ce5)))) (q (q (q (w 0x119475e4f618196 0x262c30f88e09d7b 0x25a45b089a09ec7 0x10aa4d3c9a7131e) (w 0x134c22e4cc99992 0x143473f4f658082 0x23227b4c56b1ecf 0x2d5a7b5c5ed0bca)) (q (w 0x15b43204b579b5a 0x15a44514f6d9e36 0xa1422c85c49edf 0x10c0e14f718c42) (w 0x3dce04f830b0e8e 0x6e40e185630339 0x3dde7b6869a9eeb 0x19027bcc56d11bd))) (q (q (w 0x27127bdc56f0ad2 0x139405f49c589ca 0x2bf62728afc817f 0x29c2576c4e515d9) (w 0x13945a24a7189ca 0x2bee2728afa968b 0x1e62588c4e51621 0x139400e479989ca)) (q (w 0x207e272881e803b 0x6a3a1c4e50e85 0x1394009401b89ca 0x34362728d0c8027) (w 0x327a6e9c4e51ba5 0x139471d4c9f89ca 0x37362728dcc9c77 0x3aaa753c4e51d4d)))))) (q (q (q (q (q (w 0x13947724eab89ca 0x3c8e2728f229dcb 0x3c8276ec4e51db9 0x139455a4f2189ca) (w 0x4c62728130956b 0x185465d827911c5 0x297421244e58c16 0x3dfe3c786489efb)) (q (w 0x24527c0c31d14c9 0x11342434f8386aa 0x3e1e2b688c29f0b 0x3e264ce85731161) (w 0x3e2e4b685f7119d 0x1f0a723ce47017d 0x3a1c5cb4f8d803a 0x15b44bf4f8f9df6))) (q (q (w 0x3e4e4568f918aea 0x163a7cac4bd0d19 0x187434b4f978f9e 0x4c00e801e9f33) (w 0x11ac23f4f9b8036 0x3e7e28786629f3b 0x2f9a7d0c56d0d35 0x138c2ee4be7826a)) (q (w 0x42c77d44e38bc6 0x123624684709f47 0x39527d2c1210ff9 0x7d475c4fa786b6) (w 0x3ea62f58e2e9d73 0x3eae7768f1f0cf9 0x3b127d6c61f0b85 0x18d42714ec589ce)))) (q (q (q (w 0x145c3638bbc89c7 0x390a5dec2010236 0x179470b4e439df6 0x3e1e7c388909c2f) (w 0x3a9a755c0131d55 0x3a9a7d7c5690ade 0x2b9c73f4fb19e36 0x6c00e87e09f67)) (q (w 0x87405f4fb58026 0xffc1a584229f6f 0x51c03e80be9f73 0x26ca0bcc17902fe) (w 0x6c4004fbb94ba 0x3efe22a85c09f7b 0x25fa7e0c3f9123d 0x9e45714fc38c42))) (q (q (w 0x9fc13687fe95c7 0x34ce0938d329f8b 0x1a5a7e3c78b08fd 0x3e4434d4f939f26) (w 0x8a410b80be9f23 0x3f2e26485769f93 0x117404f84c90385 0x185c04682f69f9b)) (q (w 0x3f3e30a8a50811b 0x4a7e8cc931ca9 0x63405f4fd38aea 0x3f561f683ef05c2) (w 0x3f5e2b685751259 0x747de4fd99132 0x2640e14fdb8026 0x1142e04fdd8aea))))) (q (q (q (q (w 0x120c592806c9fbf 0x2c960c880fe80db 0x1ffa6aecd5d1b7d 0x116a6dfc26b04f6) (w 0x3f860e180490aea 0x200a7f1c4590091 0x3ba27f2c121024e 0x4ac3ff4ee98bca)) (q (w 0x3cf436f4fe78246 0x3fae1a68e8a9fd3 0xe527f6c34d1759 0x30fc42a4117822e) (w 0x32a27f7c04f00a6 0x1bc1584ca989b6 0x45e77d81169fe3 0x3fce0f681fd0d71))) (q (q (w 0x1fd27fac0e91df5 0x46c6314ff7824e 0x3fee1a6842a9ff3 0x1ff27fec281003d) (w 0x1ff27ffc1230256 0x6e2800c273050e 0x6f2801cf7503c6 0x321405f50058ada)) (q (w 0x1e52642c0150322 0x15b47e95007818e 0x402610881b89fa7 0x46c75286531ba1) (w 0x40362b68f9aa017 0x2c9c627cc4f0cd5 0x3ede1088fb6a01f 0x404603e821d02e9)))) (q (q (q (w 0x5d4809c211017d 0x405603b81272022 0x1ff280bc7cf1021 0x7a80cc26b04f6) (w 0x4044809501b8242 0x406e093901aa027 0x4076135827b003d 0x2ef280fcc490ccd)) (q (w 0xd6435c4bbd8a0a 0x45c1be8106a043 0x45e0c69008820f 0x40261ac8209159d) (w 0x1e52811c5650a25 0x1540bd50258186 0x409e374880e82f7 0x34ce22b82851a65))) (q (q (w 0x2b6a6b5cce31ad5 0x143c5924adb93d2 0x3fae14a8fea964b 0x1f6a800d0010751) (w 0x3f2a814c28704e6 0x70c0dc80490ac6 0x26c7f04fcb8136 0xecc09e8c289fc3)) (q (w 0xe1c331502b8762 0x40be2dc8698a05b 0x1e52818c287003d 0x91419c5033819e) (w 0x4012122c5df0bb6 0x1bb408f4339832a 0x51459250058d6a 0x49c7d24b25871e))))))) (q (q (q (q (q (q (w 0x13c02883b69f4b 0x30341418f30a06b 0x7d45b24f31870e 0x145c2848efa96cb) (w 0x2b925e8c11b17a2 0x2c92572c5e70b56 0x1e46994b258242 0x3d4e0938f529a67)) (q (w 0x1ba81bc2810751 0xa1c3ff50399a16 0x397c212503b84e6 0x2bda81ec11b1cbf) (w 0x2f9c5154af784de 0x30225f3c2950baa 0xf0c789503f8a12 0x3f4c54450418252))) (q (q (w 0x41162378e90a087 0xe92540c5eb1501 0x412609490478786 0x27fa825c3871c71) (w 0xf0c33b49ff871e 0x337e0958cdea09b 0x325a827c1e30335 0x14240a04c978216)) (q (w 0xa143fe50518a0a 0x415622b85c4a0a7 0xfca82bc3831851 0x1a42827c3ed209e) (w 0x2c845af50599036 0xbfc40a8576a0b7 0xbfe0dc81bd013e 0xe527fecffd0755)))) (q (q (q (w 0x3bfa82ec83104b6 0xd0c4f5505f86c6 0x108c08e825b06a6 0x1d143b589e317b6) (w 0x116c1b18bae93d7 0x363222dc1732026 0x116c7f04baf8216 0x1dc04d8049001a)) (q (w 0xefc71c445b84ee 0x2e6452b84269b1b 0xe941c58dbe9c73 0x404e5588fe70756) (w 0x2ac454e8f5d0ff9 0x418606885969ebb 0x40fa831c2090852 0x28c428e503f8216))) (q (q (w 0x1dc13b8fe09463 0x384c08589ea9fc3 0x27ae3a2876b13c6 0x3d4a832c2370535) (w 0x116a7a9c1950ada 0x117c2e2445b824e 0x28be2768a2e88bf 0x49c7f0816508b5)) (q (w 0x145c08083aa88b7 0x419e1bb87489fc3 0x2cf2834c5e90b81 0x3ba459ec5f30796) (w 0x1534008845b04ee 0x9e422f445b9e3e 0x7a22fc5f30c3e 0x48c1d3506b953a))))) (q (q (q (q (w 0x40741d5506d8716 0x41c60088b3ca0df 0x4082839c78108d1 0x278451d842b020e) (w 0x1a76311869ca043 0x3d4c32090758aea 0xc5c7aa4f538fba 0x108c2128abf019a)) (q (w 0x8241a98ace9eab 0x41de12d86af0dbe 0x41dc4768f231ea5 0xffc1fc89230ea2) (w 0x4740858f5507ee 0x28ec5ac8e1317b6 0x201c40989f713c2 0x21ac602866b1162))) (q (q (w 0xddc345898512b6 0x3d4e4d7893b133a 0x30fa83cc0691851 0x323c4d55073a0e6) (w 0x1dac4d289f7208a 0x26aa83dc8cf18de 0x269446790451d2e 0x288c12e874b0d8a)) (q (w 0x269283ec8cf06ee 0x23b479187dd2086 0xfe4491875120fa 0x1534345907b07ee) (w 0x15144c98ea51162 0x39ec4d5507b86ee 0x26942f98ee9058e 0x1e341468bdb04aa)))) (q (q (q (w 0x1db43b78abf1392 0x21ac4f589b313ee 0x25b4276898512b6 0x3ba413f8b3c93d7) (w 0x10643a887dd134a 0x27ac1fb83f91246 0x22c42a68f1f0d16 0xddc2a289931d4a)) (q (w 0x269220cd07b0796 0x1064476845b08be 0x264c75288b120f6 0x24ec1bb85450a9a) (w 0x3a5c53789aa8833 0x233c476825d1276 0x288c3a586c5134a 0x116e467837711da))) (q (q (w 0x116c22fca931349 0x42c7058bae88b7 0xf2c53689a493d7 0x3d4c4ce841908b6) (w 0x160c294876a8833 0x1f7222dce13027e 0x2cf609185298256 0x68c0d084b50055)) (q (w 0x2ce464481810af2 0x1b7c49186d9070e 0xd1c1fb83f90d36 0x8047fd8acf084a) (w 0x40247098f771162 0x19ac40989e10e1e 0x1064484898510d6 0x233c49d89af133a)))))) (q (q (q (q (q (w 0x3b2479287dc8057 0x68e1df8ab1153a 0xae20c89090056 0x4ac36cc2870755) (w 0x382e55687dd175f 0xf0c73dca9d134a 0xae20c89090056 0xffc20f90610dbd)) (q (w 0x12f47aa87b91d26 0x1a5408e867f0d02 0x2f6c6198c471c26 0x21ac1bb903f1cba) (w 0x201c4fb898512b6 0x28144098a3b13c2 0x19ac40887cf1012 0x2cea20cc93b1362))) (q (q (w 0x1a0425e8e93068e 0x402470986950cfe 0x68c4678c33188e 0x27844c2895b10d6) (w 0x19ac4048a051026 0xac4d884191212 0x3a4a20cc93b133a 0x3a47aa4f538c32)) (q (w 0x3d4a7aac02f102e 0x1a4434a8d4f0d02 0xd344ea876f1042 0x3a4a7a9c3771446) (w 0x1a546a78619133e 0xffc7f4499f9c26 0x2f6c2778f5504b6 0x27dc51d86c70f9e)))) (q (q (q (w 0x206c4138821104a 0x267a277ce13023a 0x13be27786910d02 0x1134633c25518cd) (w 0x28146238bdb0d2a 0x3024277876d1392 0x15344c9896d0a0a 0xf2c2f98a6d0a8a)) (q (w 0x256c4358f53119e 0x3a4a277c377130a 0x2bba493ce13124e 0xfdc5734e439c86) (w 0x2f6c77c8f550aee 0x1ebc2cb8a3b03d2 0x311c28a87530f92 0x249c25a84bd0972))) (q (q (w 0x40408d88b10262 0x194433f86811812 0x2b3434886951246 0x21b44c2895b10d6) (w 0x26c470988ed06ee 0x3a3c7214927933a 0x320c4674e439c26 0x209c51d8bdb1c86)) (q (w 0x26144ad886b124e 0x26942778377207e 0xac4d88419135e 0x233a277c99d1276) (w 0x2e5c2e28efb1792 0x95433f86810c16 0x1a4434a844d097a 0x27245028c4717b6))))) (q (q (q (q (w 0x40fc4c2895b10d6 0x1db4277492786ee 0x10644d789a5124e 0x34da277c02b1362) (w 0x17c42e285bd08ae 0x2a7429483a4924f 0x10ac476833f15ee 0x26144ad886b133e)) (q (w 0xe1c34a860b0d02 0x14a634886831246 0x14a43b689dd1435 0x1a0c49183870ca2) (w 0x410445882010d22 0xf0c34886831246 0xfe459f89228a53 0xa0c15188b11a1e))) (q (q (w 0x286e1008b8e933f 0x2d7449190411162 0x27841e1899f11da 0x242429489a5104e) (w 0x26c420c89af09de 0xae4ce893b0056 0x21ea20cc3cb14d9 0x13be220843d16fe)) (q (w 0x40fa294c8310729 0x2724780483186fa 0x15d42b68fbc933f 0x1a2c7918a892086) (w 0x15d42b68fda95ef 0x2e3e644857896ff 0x2e3a687c56d1e15 0x61a5c7c69b1e36)))) (q (q (q (w 0x58269bc5070a12 0x353c5274e4380be 0x3c0636a87a2949f 0x2cb2785c6231259) (w 0x15b47b34f239562 0x295e52b84249ea7 0x9d47b3c38b0fa1 0xf0460583a504f6)) (q (w 0x2e742144fbd835e 0x1f6a5cec35f09e6 0x22cc0988125025a 0x15d47cc4fe99122) (w 0xf047608bec9f33 0x4b44014bed835e 0x40fe38586f8a013 0x390a821c13118ed))) (q (q (w 0x150433b4e438226 0x23a482188aca0f7 0x31de63b88aca087 0x22ba83ec04108b9) (w 0xcc28e5009a012 0xc0e18183f0a0ff 0x1b7a58cc2731631 0x95459f50818406)) (q (w 0xa0413787daa107 0x9ec3e850859166 0x4216842827504d6 0x157e2af85090311) (w 0x1f9a814c27d2051 0x232a843c89104f6 0x10c2244dbf9b7e 0x40b459f8f1301ea)))))))) (q (q (q (q (q (q (q (w 0x3d5e2828f56a113 0x422e21f84430b9d 0x42364a28fe70749 0x1ffa847c26b1005) (w 0xfca848c28104de 0x4847fb50938aca 0x4256067820c9fef 0x6a5ddcbbb02b5)) (q (w 0xada84bc56b0ae2 0x3e8c5ed509980d6 0x425c0de4fa393c6 0x6443fa509b8322) (w 0x4c40e181bd0136 0x427e4e281bea13b 0xa6a850cfe917fd 0x32cc2ee50a3847e))) (q (q (w 0x4948044cb39976 0x7c469c5009915e 0x424e84986629a73 0x1a42852c1cd0f29) (w 0x2eee0fc81111776 0x425c771809f0035 0x22cc8508fe9210a 0x144473f4ee39122)) (q (w 0x428477190850ad6 0x6440df45119122 0x38fe71f90449cff 0x3e327b7cf6f0d35) (w 0x237a7c6c01b0026 0xbb431350a78c3a 0x42ae1bb8c70a153 0x21d2840c1f12101)))) (q (q (q (w 0x23ea856c3cb0782 0x29c457150af8c42 0x1348034a718c3e 0x412c6f48892a00f) (w 0x80c56750b1877e 0x20dc46b8d471946 0x19ac4048a051d0e 0x42d609a8c3ea167)) (q (w 0x42de101835f0851 0x42e609581231005 0x42ee0fc811102b5 0x191285ecdd90765) (w 0x7f421550bf8c16 0x192c25c84f483fb 0xd6c15b50c18c8a 0x13602680511066))) (q (q (w 0x430e085837d072d 0x2b8a862c07d0581 0x3c8c7894ae38b56 0x936198824c9e47) (w 0x3fda151c3bb0545 0x15b454443318252 0x2b7e2f48ade9fef 0x32a2779c3bf1de5)) (q (w 0x16ac8344ca980a6 0x1e9e2a187a6a0d3 0x3e1a7d5c3cb1f55 0x3480a4f87899e) (w 0x404e1df9012a02b 0x27aa7aec3bf1eb9 0xf0475949eb86fa 0x3a0613f8e809d67))))) (q (q (q (q (w 0x40ca77cc1311df1 0x2cc023503389b2 0x2f466a88bd0808f 0x1e9a863c3871ad9) (w 0x9fc83847a78bde 0x2e761048b9ca0e3 0x11a79ec11d1e79 0xd0c5274047895a)) (q (w 0x41de1319076949f 0x109421180cd2149 0x2b8e2f48ae2a14b 0x232c44590131209) (w 0x4326819864ca027 0xeaa865c3871b19 0x42141d54e1d9c3a 0x4a41df838b219b))) (q (q (w 0x80471c4d8d9b1a 0x3f7e7ef89589c73 0x433e009801d19e5 0x4202811c0fd2045) (w 0x9d45ff50d19c9a 0x16c2869c8e92086 0x426c84850d584a2 0x423e13d908ea1af)) (q (w 0x41a86cc54b0055 0x18c83c4a8f951e 0x33ae6758bc4a0f3 0x397e0fc810f1cbd) (w 0x33ae4fb87b119d5 0xadc12a828d1965 0x16ac2f2806b1c36 0x4ec6754cb386b6)))) (q (q (q (w 0x386e04f909e99d7 0x1e7a84fc50717e5 0xbd286dc6190c22 0x41435d50dd8c0e) (w 0x159a86fcb831c86 0x19ca870c5390d56 0x17341db50e38bda 0x439628287ac8b9b)) (q (w 0x2c6481d90550ffd 0xa6414b8ab8a0ab 0x146214bc3b10766 0x344004c319862) (w 0x421c59f50e7802a 0x4a470e5087912e 0x2a7455890872196 0x41744f44e1d877e))) (q (q (w 0x474131839ca0bb 0x16f2874d05d2197 0x133483e4b439686 0x43ae04d8310a0fb) (w 0x2d1a03dc07b0091 0x42744684b4784ba 0x42cc5d1894ea13b 0x19ac4048a051946)) (q (w 0x28145f281011e9e 0x1b24682866b1012 0xe1c567866b1026 0x3f5445650b38802) (w 0xe1c7de886511d2 0x1d4484290a09fab 0x39bc15850a19122 0x12f435b42b1875e)))))) (q (q (q (q (q (w 0x1a546238d510cfe 0x28145f289dd0d22 0xe1c1588bfc875f 0x1dbc397835900ca) (w 0x3047ea90a11ac6 0xac61fb90b30202 0x2cea5fecfbd21a5 0x2f941fb8e870d4a)) (q (w 0x3f56352886a9cdf 0xac67a782b11cdd 0x1b242158d0515c1 0xf5c158882713c2) (w 0x42cc0808bfd2142 0x328a158c40107ee 0x33a4737cbe51e9e 0x1b244ee8a051a0a))) (q (q (w 0x2b3c33588131012 0x2dac6b14d058562 0x345c6824d159a2a 0x3b044494d058562) (w 0x38141e081af1b5e 0x331a5fecbfd2086 0x2ee45f28e871e9e 0x1db43b789dd140a)) (q (w 0x428468a835b0856 0xac41fb8d0517fa 0x38b2158c3ff0802 0x37aa5ddcbbb0ca2) (w 0x69406480230982 0x1ebc364870f02c2 0x444348869517ba 0x37aa260cbbb009e)))) (q (q (q (w 0x14740648023097e 0x1c3c3638161034a 0x130441388210d92 0x12fe5dd804f0222) (w 0x44425f8d570855 0x60459c44bf8562 0x1306088870b0342 0x1db425f83190855)) (q (w 0xac61fb82b10982 0x2fb446344bf86aa 0x186630c86948983 0x254c45d87d9128d) (w 0x1a944ad4bbb9092 0x12fc30a8a5897db 0xc9c32242b18562 0xbd401682f2897f))) (q (q (w 0x209c076874113d2 0x29425fec6951036 0x1d0417a86bf0976 0x1afe0018615104e) (w 0x2f946a78f4f0f71 0x6041668bfd0d7e 0xe1c5f683ef07da 0x34e48408fd50c2a)) (q (w 0x7e410181f11faa 0xac420f83f707fe 0xbcc016808e8d7f 0x944331402d85ea) (w 0x1a8c1f685131096 0x3092047cefd0ea2 0x19043ee8571013e 0x22c45918efd0ea2))))) (q (q (q (q (w 0xe1c352899d11da 0x7e410386bf07ee 0x2992128c2b103d2 0xea2158c94710aa) (w 0x4b481b46bf850e 0x2ff66278e6497db 0x145a128cd2304a1 0x313e1698c259c9a)) (q (w 0x3582682c2511f81 0x3a1c7a78a651946 0x27845028be51a2b 0x25ba68bc8131012) (w 0x345a691c4db1cca 0x19bc4ad898510d6 0x297449183fb07fa 0x23a2128c2511a0a))) (q (q (w 0x28d46314d059f86 0x230445d8d16946b 0x345e4098735009a 0x1ec429290ab11f9) (w 0x34e64138a3b1036 0x454855813b146d 0xac64b782b09aaf 0x9a26b0cbe513ad)) (q (w 0x208468a42698396 0x358e5f28d158ede 0x3452691c4dd1a45 0x20845f2886312fa) (w 0x21544b78d149bd7 0x358a68ac82117ca 0x42ac4ea8d639042 0x261443583ff0802)))) (q (q (q (w 0x2974128890912b6 0x33c480b866a84a3 0x38b64be8973040e 0x146432886550c11) (w 0x16547358a2d0052 0x333c0b08ce90b0e 0x1c228cc6e30f82 0x161c16c8e6b0006)) (q (w 0x1b440b08ccf0a32 0x1cec37187c10d72 0x15c44cd4003815e 0x6c86742d9915e) (w 0x40fc0d04519991a 0x182610381112176 0x18e239dcf1b12fd 0x3c6c28c4ce9866a))) (q (q (w 0x39ae27985969ccb 0x2ea27e0c3f91231 0xd6c0014fc38222 0x1d144fb8b308007) (w 0x17dc6304b31a156 0x136c26e8bfc9fab 0x2b7430e8aeaa02f 0x9444ed89b095bb)) (q (w 0x65431b503794ba 0x18de1c38b39171e 0x3e0c48a8e730005 0x1dbc103898510d6) (w 0x27545b88a150f9e 0xffc85587450e9a 0x242408a899d0802 0xfe449190370c6e))))))) (q (q (q (q (q (q (w 0x29741fb82511362 0x18de58088b08007 0x2e3e0fc81110341 0x248a7bdcf7b1339) (w 0x3ddc4d84f8387f2 0x29744588251206f 0x355e6ab8908a07f 0x2ce40c0813b0c11)) (q (w 0x3e0c81f800307ee 0x276c4ce418194ba 0x29744d881810c13 0xc52e8d5704a2) (w 0x293a001d03f03f2 0xea20c0c61917ca 0xe1c474904321ae 0x363c3b64251915a))) (q (q (w 0x9441aa86150846 0x276e4568865138a 0x1f0471481390b0d 0x27dc1d787cf0766) (w 0x1a043b5876d0ee6 0x81c50784250ca6 0xc4ed8999149f 0x276e20989ad12fa)) (q (w 0x351c13a8b7b1d55 0x3ee4743835b1a2e 0x7c47b483551e9e 0x108c19f84250406) (w 0x2f94001881313c2 0x6fa59cc809140a 0x25c3f989c7212e 0x604470813117da)))) (q (q (q (w 0x25bc4a388571622 0x281420a83871672 0x201c4fb90351012 0xcfc21281f103d2) (w 0xc40989e10846 0x356c4e382fe9673 0x4c45f680971452 0x216c0c08b1111c6)) (q (w 0xe1c59c8e2d1296 0x27dc81a8809140a 0x81c0f881e9100e 0x2784211833f084a) (w 0xc4ed866b1026 0x3b8c13a8a2885ff 0x3da41aa835b11d6 0x21a44c8899b1622))) (q (q (w 0xcfc212820705fe 0x19ac40989e10846 0x39ba17fc00313b6 0xbfc457889b1142) (w 0x40d4212842303e2 0x20244fb89e1140a 0xc33588071026 0x4e47c042ff93b6)) (q (w 0x28a60018a4e90b7 0x39ba17fc2ff0d49 0x2814212842303e2 0x19ac409880913c2) (w 0x247c486883f1226 0x276a41fc0031242 0x16724edc60b1882 0x3da428c84c5099e))))) (q (q (q (q (w 0x81c4f94a4f938a 0x26b44c88a4f1336 0xc4ed8869115e 0x1a9417f8413070e) (w 0xc50542ff907e 0x4945fa483f8d06 0xc3404d90911b52 0x34dc62788e9061e)) (q (w 0xb3418a86df0e06 0x1d7436383dd07b6 0x25f4341881b1042 0xcfc456886312a6) (w 0x254c4be80031cde 0x282421149db90c6 0x3ce2527c6831413 0x33346d487ff053e))) (q (q (w 0xd6c46582751aca 0x34dc62788e90c72 0xb3418a86df0e06 0x1d7436383dd07b6) (w 0x182c347881b1042 0x80c527833f13b6 0x1a0c1eb8003107e 0x218c4a9897d06fe)) (q (w 0x78c0f288ad0d42 0x1a8419d8417038a 0x78e1eb841d131e 0x8fc30082ef0e71) (w 0x2f943478137062e 0xec41ee83db0846 0x27845028d3b0766 0x204c40489f70eba)))) (q (q (q (w 0x78c11fc66b100e 0x1a941bf86830006 0x34dc28b41e385fe 0x42043818bdd07ba) (w 0x10942118153062e 0x27741d983b11a76 0x20244fb875d13c2 0xc33588071026)) (q (w 0x219c4c089ad06fe 0x39ba0f1c2ff03c6 0x1dac40d842319ca 0xdfc11f42ef8006) (w 0x94211fc6830006 0x108c0f481f10302 0x1ecc4f08a05084a 0x254c4be80030f76))) (q (q (w 0x427c28042ff90c6 0x42043738e4d0f8a 0x108c1c081f1062e 0x27845e283b7084a) (w 0xc40d882713ee 0x25f47a583158276 0x3042c5886312a6 0x108c0f881808c03)) (q (w 0x27dc502876b084a 0x18043298bc50ea6 0x104c58889c504a2 0xc17f85250d4a) (w 0x218c4a9897d10ca 0x194c5ef4251915a 0xc1038a0f084a 0xc544f090b685ff)))))) (q (q (q (q (q (w 0xc5617f8003104e 0xbfc4cc8251123d 0xdfc75a8bc484a3 0x78c00182510d06) (w 0x140418b88f484a3 0x33ac29283b709b6 0x1ec47f789f70276 0x7c410182070a3e)) (q (w 0x2814212842317ca 0x201c409880913c2 0x78c00182510cd6 0x140461287bc84a3) (w 0x9062ae81d30482 0x80c10385852101 0x108c1c0831703e2 0x27745e283b7084a))) (q (q (w 0x204c40489f713c2 0xc335900f100e 0x26044ab89ad0276 0x78e0f1825110ce) (w 0x1a3a128cb5d123d 0xd5479a4585941a 0x1ce63ba8b6e8c03 0x1a8402d85d91c8d)) (q (w 0x37046fd84150826 0xf0476347bd8d4a 0x564242483f918a 0x1e3469b8bf3117e) (w 0x208438184e70916 0x7a473790810b3e 0x10942118ce51f72 0x1d741ee84630a7a)))) (q (q (q (w 0xc460883305de 0xeca245c68306fe 0x2f947a7868f1aba 0x1d74245876d140a) (w 0x23041bf82ef13ee 0x247c1e086831066 0x1ef46e08bcb1bf6 0x199400181511776)) (q (w 0x33c4514448b83c6 0x81c21287730f9e 0xc24584c10e07 0x1f8241fc1e3107e) (w 0x6bc76085f317d6 0x2f1247ac3c113fa 0x1db44fb8a051cf2 0xd5430a84230ed6))) (q (q (w 0xc47a851113b7 0xdfc36582ee8a23 0x23d441988bb1182 0x19940018511123e) (w 0xbbc17f84c085df 0xf747f7824085df 0x1d7c4ee879d07b6 0x3bd43a987590886)) (q (w 0x4ec1bf83b31b6a 0x20fa120c5050a3e 0x229a177c1e305de 0x229424584c19452) (w 0x902245c2ef1142 0x381448f82418d06 0x122c17f89db1126 0x78c44886650006))))) (q (q (q (q (w 0x295c5cc42ef85de 0x1d4420989c48917 0x2fb43f981252136 0x14461c388570262) (w 0x1b2e66c8e3f08e1 0x1a0c001835b1411 0x19940a887bd123e 0xeca3f9c1e305de)) (q (w 0xb432983b110b6 0x2c4430a80c10d1e 0xe1c288808f11c2 0x1b5c42b88550ab6) (w 0x251c4b78e870d5a 0x263466c8e3e805b 0xb41bf8b5f1316 0x1cf45028f4f17ca))) (q (q (w 0x108c3b5876d13ee 0x78c00187f306b6 0x1c0a016c2ef0552 0x28a44c4408f8006) (w 0xe044eb451192de 0x2f9468586d78706 0x1cbc5af8e871e9e 0x1db43b789f7140a)) (q (w 0x265c21182950ed6 0x252c4b988591e56 0x32cc4ca47038552 0x1cf463689648e7b) (w 0x1dbc3b8872f0f1e 0x23c79587030846 0xb428882a90006 0x22a2016c2ef03c6)))) (q (q (q (w 0x13041548dfb0d96 0x54401688a1114a 0x31ba016c2ef03c6 0x1c0e4fb84c18ed6) (w 0x27dc5028b211789 0xc637876b0eda 0x268a016c02d05de 0x25ac3db89a91c7e)) (q (w 0x33644d142ef919a 0x5443de899105de 0x1b2c4d142ef9d66 0x4342365c1511bf6) (w 0x29ac698815d0526 0x1cf61ad800300d6 0x26a45cd815918c5 0x1cf44b58547176a))) (q (q (w 0x1d644ee86c516e2 0x2f845e287530eae 0xdfc36589910276 0x23341ad82ef1242) (w 0x260443380031d66 0x3acc466415992ae 0xbbe01681e3115e 0x4e431880651e31)) (q (w 0x375c4f783830702 0xc14a8b5f1616 0x3c1c82b46cb86b6 0x4ec5e289bb076e) (w 0x1cf463089908e7b 0x390c36589a90bd6 0x1ec44fd8bb90e5e 0x25ac3b5876f13ee))))))))) (q (q (q (q (q (q (q (q (w 0x81c1778cbf084a 0x78c00181591336 0x22bc4ab898110ce 0x18414b402d805a) (w 0x1d1437f89f700ce 0x27546f5415986ee 0x24144a990ab1f72 0x23e44798e6e83c7)) (q (w 0x28ec50290352156 0x201c409880913ee 0x108c0f180030cd6 0x42ac48242978006) (w 0x4e43b781e285df 0x24141778e3513aa 0x7c414b41e38006 0x19ac40989e1084a))) (q (q (w 0x23f20f1c00303c6 0x42ac47b890312aa 0x1db44e4876b0f62 0x23e17f808e852f) (w 0x1ecc0f88a051cdd 0x23f44aa84250846 0x20ec47988f71206 0xbbe14b800311f2)) (q (w 0x25bc4a38fb91ac5 0x3d64027813913aa 0xa5c1778e352156 0x11c40a88dfb0006) (w 0x23c60388fe85df 0xf3237fc2ef05ff 0x151c33986770bee 0x323c7ea88c68f7b)))) (q (q (q (w 0x3d643a2851113ee 0x23c47f89972156 0x10740a886ff0f7a 0x1f641e6408f8006) (w 0x33bc36f45119796 0x42f41db847b1cde 0x27dc6758a050f1e 0x1db43b8806700c2)) (q (w 0xc2128e830ed6 0x1a0418a46ff8276 0x39bc3e28d390a02 0xc7dc84230dce) (w 0x3d3c5f28c56862b 0x1ec450285251d0e 0x80c18a876b0eda 0x2f9436b42038dfe))) (q (q (w 0x28145e28e871e9e 0x1dac3b6806113ee 0x80c0f884251d06 0x23dc28888fd0276) (w 0x20f447c883b11e6 0x162c001841d02a2 0x14f487183cc80c3 0x3ee468a42039796)) (q (w 0x4e44ea876f128e 0x18471a90ab1eb2 0x10740a882030006 0x23c17f87bd00c3) (w 0xb420e815103c6 0x14445ac89ac811f 0x5441bb8f591322 0x4544348003083a))))) (q (q (q (q (w 0x331470441e3920e 0x266c00183771c6a 0xb4047890703c6 0x2c0478d8f6e805b) (w 0x3c7471b408f805a 0x2454661877083c7 0x78c461835b1f36 0x3c6c2b6860b1f22)) (q (w 0x78e016869b0d32 0x78a17fc1df082d 0x81c7cd41e3811e 0x204c4f08315884a) (w 0x1a6c78d856d0cde 0x23c0f1802d0006 0x2294721873c83c7 0x38dc78e8c6d1122))) (q (q (w 0x226c0018b99113e 0x1f3c4538cc11142 0x1dcc4fb87b11772 0x22b4212876b0ede) (w 0x78c0018cc113e6 0x1434870408f811e 0x15047ea8b7c83c7 0x15d42b688fa882f)) (q (w 0x23c44a802d0d36 0x14063378904811f 0x22b436bca1f2155 0x1f667ac89888dff) (w 0xc72e876d0629 0x15b42ba8b01022a 0x16c6fd43158d36 0x1dbc69388a70a22)))) (q (q (q (w 0x42ac7ac89d5114a 0x10740a883150dfe 0x23c1c9802d0006 0x23e3358998805b) (w 0xc562108b6b1b71 0x1a6a288c00313e5 0x36ec0c446ff8ad2 0x2e3c7a78139026e)) (q (w 0x27dc3858a050766 0x194c33f86810d06 0x1094505876b0eda 0xc4be8953135a) (w 0x1fce0fc851103f2 0xb43f986ff0e75 0xb40fc800313e6 0x4ec51a90ba8dff))) (q (q (w 0x1fce088898f0e77 0x1442246c48d0a71 0x140c29c483f83f2 0x161c67c87be90b7) (w 0x26e4011855d11eb 0x5845cc85931b16 0x6840d2851d2176 0x1c2c4ee8bb90f9e)) (q (w 0x10943b6876f0ee6 0x7e400187f30a3e 0xb437f89990222 0x1bfe01681f90a22) (w 0xc4fe8d6f1bcd 0x23323f9c11103f2 0x4446b749039ade 0x2456001802d03f2)))))) (q (q (q (q (q (w 0x38bc1ad831512d5 0x1fcc48189151bce 0xb408881f90006 0x18417747f38dfe) (w 0x54420e86ff0f7a 0x37047ac899080c3 0x1fcc0308de7120e 0x18637f802d0006)) (q (w 0x258c4c681591d3d 0x4444b7894711fa 0xc7ac890082b3 0xc561ad831485df) (w 0x1fce6fd8ed51b81 0x262c39dc1110e75 0x3c747d48e3f0fe6 0x1bfc01681511c6e))) (q (q (w 0x29c41aa88d08fe7 0x3d6417784210be6 0x5640fc8003052e 0x1082481c00303f2) (w 0xc14b8f591e5a 0x11c46fd81591206 0x18401681f90006 0x107437f87f30f7a)) (q (w 0x397c47e406182a2 0xa3423041598006 0xbbc85d8eed0dee 0xbba14bc0030276) (w 0x11bc0ac82971c7e 0x1fcc3de80610406 0x1bfc016841d02a2 0x7e4001831480c3)))) (q (q (q (w 0x80e3ec88fe82b3 0xa5e4b28159118d 0xa5a177c73b1311 0x1bfc0168c6d1e3a) (w 0x1bfa14bce3700c2 0x122a18ace371e3a 0x38c2210c1f90006 0x27745dc8cbd1c86)) (q (w 0x1dac3b6876f13ee 0x257c230cb9d084a 0x7e40018421117e 0xb414b831518da) (w 0x23fa14bce370dfe 0x23da18ac0031cbe 0x1dcc72e87cf1732 0x105c18a84250eda))) (q (q (w 0xc20e8151052e 0x1bfc016811103f2 0x1184462429780c2 0x7e4001873b12de) (w 0x1bfc01682ef1e3a 0xbbe03082971c6e 0x39745dc8ef111f9 0x80c212876d0ede)) (q (w 0x7e4001829705de 0xb6030802d0222 0x1442030ca450cd9 0xc5c2114203840e) (w 0xbbe2e38638852f 0x437a18acc071211 0x1e7c20bc2932102 0x2f9415b8d310f72))))) (q (q (q (q (w 0x2ee43978f4f1d0e 0x31bc3b6876f140a 0x5644588b011362 0x2614435800300d6) (w 0x566016835b12b6 0x5644b68cd91349 0xf04467802d135e 0x56601689af1796)) (q (w 0x1ac6988417056d 0xd6c4ad898510d6 0x37045e483cc882f 0x26bc20e81511796) (w 0x26920acc159005a 0x108601689af1c42 0x33ac20b8b0b08d1 0x1e044fb80030276))) (q (q (w 0x3d3c74387b90f3e 0x28145dc872f17ca 0x31bc3b5876d0ede 0x264c4ad89850006) (w 0xb421088cf02b2 0x2c0439d88b0882f 0x5644c984171362 0x3d644844417805a)) (q (w 0xc0ac8993082e 0x1ddc2294159805a 0x147401180710d9e 0x6940b08b9d1732) (w 0x1db44ee870b0222 0x1f3c4dc876f1772 0x81c00184250ee6 0x270485589088047)))) (q (q (q (w 0x26bc15480231162 0xc212876d1392 0xb40ac899d040e 0x2d2432e863a8047) (w 0x264c2f5846d0a82 0x21ac365873d1356 0x27dc4d7895b130a 0x1cbc3b589fb0f62)) (q (w 0x10943b78bb91c86 0x2f644b682070006 0x5644ce8023119e 0x33343ee4023805a) (w 0x23b413a813117da 0x278450284230302 0x204c40481f1070e 0x8fc33585111246))) (q (q (w 0x256c4c2886b0006 0xb4011883f1162 0x1c46c9890880e3 0x233a038c02d0046) (w 0xc01180711e66 0x7e431b4003805a 0x8c1018511133a 0xe01680031362)) (q (w 0x386a011c60b1e05 0x425c3a8801b0826 0x11e461f402d8322 0x70406981bc80e3) (w 0xfcc20982e682b3 0x215a0c0c1910ea2 0xafc58c41f18a72 0x80e544899483f3))))))) (q (q (q (q (q (q (w 0x403211fc12d1b5d 0x25c05f42758aea 0x4943ee42bf9422 0x6c3ee4417825a) (w 0x11863418f4a8843 0x2e5a23cc23707a1 0x285c509448b97ca 0x28dc4f14511959a)) (q (w 0x52c0ee81b88c6f 0x1a0c48f46398d56 0x1aae0f48f7c8c77 0x1b2e1ff83430845) (w 0x110621f84410a4d 0x205a37fc15915d9 0x1a0c48d470b83ae 0x9cc224472f8d22))) (q (q (w 0xfe46b4473b850e 0x138e15084e28e7b 0x24da0bdc05702f5 0x12b431347bd8cd2) (w 0x1fce310801a8fb3 0x223a41fc5450831 0x44477849038006 0x263652d8932922b)) (q (w 0x350c2e1861d219d 0x26a652d8e36932f 0x323a099c5f30265 0x80421549c187ee) (w 0x38ec1708f0c938b 0x2bec049900293b7 0x328a049c00f081a 0x2f94211842503da)))) (q (q (q (w 0x27f660a866693df 0x191432686312065 0xd7c1a587949413 0x28360e590069417) (w 0x171c35284131db1 0xfb467486a2941f 0x28a62e38e369423 0x27dc5028b210761)) (q (w 0x24a251ac76b0eda 0x165c299854109da 0x444668892f0a06 0x1ef40fd87c90df2) (w 0x346c65e8df51012 0x185404847bd8222 0x1b6c38481890002 0x31425d867f0f3e))) (q (q (w 0x2f9434a869103a6 0x20840d081a5159a 0x1ef43d786c70e1e 0x346c3e485970b26) (w 0x7ec088892b124a 0xf0c4c68e368123 0xd2453240c59276 0x311c7e3418986ba)) (q (w 0x2fac55687fc834b 0x1b6e07883ee8977 0x2452048c0911131 0x34ec7a647099bee) (w 0x3a743c047bd86fe 0x764654846900ca 0x2f1414782950526 0x204c36489f7076a))))) (q (q (q (q (w 0x201c3d885270a4a 0x242a4c6c13b0a0a 0x14ac2374a3793ce 0x291634187d68a57) (w 0x12ee6d9812d0975 0x24b2527c25d0565 0xd7415b4a578c42 0xab6156906494d7)) (q (w 0x29c63378c150c99 0x3bc6f14b1986aa 0x328c0fe416382c6 0x3a1c5f28f4f14ca) (w 0x7f420089ee83fb 0x53259ccfb91e9e 0x4045ac414d81de 0xec40ea81409693))) (q (q (w 0x8a42574b6b876a 0x14d25bec4390866 0x174a0a2c50f028a 0xd743714b8f852a) (w 0x1ca41564b9d8692 0x31c51680af08ca 0x9a41918b95004e 0x30fc1cc815d02b6)) (q (w 0x28ec3648f29076a 0x1e943d789f70f62 0x9e09d811506ee 0x9a66a786190915) (w 0x1ff2156c5ab1701 0x4c400d880521d6 0xca619482ea900b 0x24e41d48387121d)))) (q (q (q (w 0x242c2bf8938945b 0x204c51d8cd69703 0x20c2f782c69773 0x26c0c887fc9777) (w 0x2f2609881c3037a 0x2f2237fc1910dfd 0x27425e5c1311f4a 0x2f6630a83950ca6)) (q (w 0x28ec51b8bcb11aa 0x24e403f86691026 0x358251bc58b1596 0x28ec5028bdfa186) (w 0x204c40486130c1a 0x242c341866913a2 0x98412c88d51796 0x21e45658a3704ba))) (q (q (w 0x162c421892b124a 0x2f6251bc93900fe 0xddc4c64bcb84ba 0x2f664218925125e) (w 0x295c01690530b89 0x4c44228bd91ed2 0x284c48584751276 0x45433488131476)) (q (w 0x24ec4e086a4805b 0x27dc01685e7126a 0x28ec5e588d5100e 0x24e449986691026) (w 0x21f400d402d946e 0x115c55187fd125e 0x4c4016844d08aa 0x277403f8bcb11aa)))))) (q (q (q (q (q (w 0x28ec509890b1012 0x24e449986691026 0x39fa016ca37022a 0x11422e87fd099a) (w 0x6a266cbc90262 0x6440df809f1d52 0xb8427c837290fb 0x2014188831309aa)) (q (w 0xa140df819514ae 0x133443e87fd0136 0x2352266c1311792 0x2e0c0f484cd168e) (w 0x284c485802d1252 0x19a44098a3b0d92 0xaa403f8a37022a 0x2f2a016c9331272))) (q (q (w 0x133633588131476 0x2f6a43ec93911aa 0x307c588493584aa 0x1ff408088790ea2) (w 0x954142899f0292 0x1bfa4e0c131108a 0x116426a46ff871e 0x7040ca8a57100a)) (q (w 0x139c37f87fd0136 0x21145e481e90b2e 0x12f46b844d58262 0x333c455851d1df6) (w 0x270426a810115d2 0x24ec5c0807f192e 0x20444ee8a050f9e 0x24ac492866b1012)))) (q (q (q (w 0xb449889331086 0x3aba016c87d1272 0x34415c44d58202 0x34610280650b2e) (w 0x28b237fc2a907a9 0x12ec14186ff0252 0xb447882ed0cca 0x185446a402d9266)) (q (w 0x24e46208939005a 0x72c1919006805b 0x278421182b30572 0x3c8469a44bb8e6a) (w 0x20165788af28dff 0x6fa43ec3c71c3d 0x28cc34749c193b6 0x384c7aa468f87ba))) (q (q (w 0x201c4fb83f9145b 0x26aa519c81313c2 0x17c433a49ab9c6e 0x2bce1c38ba4946f) (w 0x4e401484b711e9 0x333c2c98bbf08fa 0x1f3c0b0815b0a3a 0x202440886c913ba)) (q (w 0x11f6088866b1026 0xeac1d1865f1fbd 0x4e40f5815a91eb 0x2d1e0fb8f0482b7) (w 0x3c3a076c18501d9 0xe40724185870e 0x2f261a8879a9703 0x26d2586c6151619))))) (q (q (q (q (w 0xfdc1d949f193e2 0x204c4f08b389797 0xea259cc809140a 0x3a3c6b54bd98256) (w 0xf861bc83e097c3 0x276c17081a9061d 0x1dc7654bed9c76 0x30561e28b7c97eb)) (q (w 0x3a3260fc18d07dd 0x1a0484f4c258c2a 0x10d41b684ae989f 0x69c4ed4c578872) (w 0x32a6193864a834f 0x32ce04183c50595 0xe7265ed05d04d1 0xe7608e8c310066))) (q (q (w 0x2ba4309860d1e4d 0x277464b8ccf1e06 0x2712618c66b1012 0x9e47d64cbf86b6) (w 0x330e13b905e9983 0x278a662ce531731 0x1f245cc4ccd9106 0x13cc1ae864c99a3)) (q (w 0x3396063848499b3 0x3d3c4e48107172d 0x209c3b68be51d0e 0x10aa675caef18de) (w 0x19a440989e10976 0x28ec5028cbc99df 0x204c404811d0216 0x32f2678c66b16b2)))) (q (q (q (w 0xdbc2574cbda186 0x34561e28b7d086a 0x19aa68bc01d05d5 0x15b46464d279026) (w 0x21440258b389a63 0x2fc43fe4d379092 0xefc41a8015001a 0x5c1c9833102f6)) (q (w 0x2dc05881e90466 0x5dc0808a249a73 0x19ac40489dd1a72 0x34e602d805500ae) (w 0x15c40489dd1449 0x5ec080866b00b6 0x278a0bdcd390776 0x2a9c4274a258202))) (q (q (w 0x215c545844d092a 0x7a42cb84e70a6e 0x7c02d805500ae 0x3433588110f9e) (w 0x5da24ac017002a 0x204c51d8495144a 0x15c0bd883d0cd6 0x7cc5ba417b80aa)) (q (w 0x15c29b44958272 0x1a943ee4b7580b6 0x5c1fb800d002a 0xc55588449a73) (w 0x2f141bf87dd0d62 0x215c05c80b70162 0x34e400b800d002a 0x19ac40389f716ea)))))))) (q (q (q (q (q (q (q (w 0x5ee00b817b21ce 0x154a5bac5751a61 0x154e0bd86650a3e 0x201c4fb8d390765) (w 0x54c5ad4bc58cd6 0x34e600b90e7178a 0x217a6a3c5f510bd 0xee46a382c704fa)) (q (w 0x217a6a3c05500b2 0x145a6abc86116c2 0x1e1c23385d30caa 0xa5415b83190dce) (w 0x355c428804b16be 0x16423a8d47106a 0x1cd440389fb13ee 0x19ac40489dd1026))) (q (q (w 0x7cc102855310ae 0x5400f8207108a 0x2f140ab8153001a 0x34e441e801721ce) (w 0x54e0bd86650aae 0x354a0f9c06b1699 0x2aac43642079852 0x14e43308e64978b)) (q (w 0x3402b80151d5a 0x34e642b805b002e 0x34469e81d9040d 0xe9412a83b9106a) (w 0x145c08081130752 0x34ac29c86610a06 0x212442880570b26 0x1cd440389f700b6)))) (q (q (q (w 0x215c40887cf13ba 0xc42281530aa6 0x439c33588131012 0x5c0068015003e) (w 0x15c73e853881a3 0x20244ee885700b6 0x34441e866b022a 0x3462a9801721ce)) (q (w 0x194c69c8c3310d1 0x3952068c0d10aa6 0x65464641138c56 0x54e0e181bd013e) (w 0x217c103cf991919 0x20d45b386b10672 0x15402b8175078a 0x87c05c80b70162))) (q (q (w 0x5400b87e701a2 0x19ac4098a3b001a 0x40463145539072 0x20244ee85531a8f) (w 0x3fdc10345538cd6 0x16402a8a8c840f 0x3a2c06482b4951b 0x1f9c103885e8193)) (q (w 0x154c0068015002e 0xcc41dd8174840f 0x15400b8057107a 0x28940ba4553843e) (w 0x28ec10f805500ae 0x3442a9866b1026 0x170c2d585fc944b 0x354e7e6861f0b8a))))) (q (q (q (q (w 0xa54315849310c1 0x9741a88e8b1caa 0x16c02c8d531072 0x292c3f8821f0cca) (w 0xf1441a885f02e2 0x154c335801f144a 0x213c00b8015001a 0x124e068817b0a86)) (q (w 0x217c2498a930511 0x81c42b8a25078a 0x1f9c06885530726 0x81e0068015002e) (w 0x41d4646856d0611 0x28469881c28613 0x2c4184828b1f32 0x20f2184c017001a))) (q (q (w 0x95418483bf17b6 0x5d433588131476 0xc26068805500ae 0x12c5638a3313cd) (w 0x204c51d884910a2 0x5400687fd0cd6 0xce46464493802e 0x70c04f84930d62)) (q (w 0x2e405b80b116ea 0x5c0068015003e 0x15c0ba83bf107a 0x41da249c0d100aa) (w 0xe547098f5507fe 0x124c41c8b592186 0x12c1df883d06ee 0x201c4fb884910a2)))) (q (q (q (w 0x19ac4098a3b13c2 0x3400a801f0ffa 0x15402b8175002e 0x42fc186449381a2) (w 0xdcc175862b06b6 0x1ce443087d10bc6 0xe1c42083f916be 0xf3c1d4865f06ea)) (q (w 0x5d41848493106a 0x16c02c805500ae 0x27dc06880b90162 0x19ac407878f100e) (w 0x5c00680150ffa 0xc0c0e043098cca 0x32342b681950d3e 0xfdc1fc86b120ea))) (q (q (w 0x2c441a8cf70607 0x543fe80b9016e 0xc240f48017001a 0x2dc05883028927) (w 0x3400a87fd0172 0x9e442f4303802e 0xc0c214833f0582 0x278402c80550926)) (q (w 0x543fe866b1026 0x5cc0f48017001a 0xc0e0bd80d10612 0xddc86190770729) (w 0x10043588f13107a 0x20e421283f907fe 0xc240f481730606 0x2c442488510096)))))) (q (q (q (q (q (w 0x3440bd80b9016e 0x204c51d89e10fce 0x5400f87fd0cd6 0x5ce1038017001a) (w 0x5cc08089e30661 0x34433588131476 0x3400a80170fce 0x2d64516839482e7)) (q (w 0x2124428804b06ee 0x28ec4f0880713ee 0x343fe866b1026 0x4012103c017002a) (w 0xe0c28b85150062 0x212402586590702 0x47c1d786ec8607 0x21a40a8885101d2))) (q (q (w 0x21a2184c8691a36 0x407c43443319a36 0xc419843af82e6 0xc0c1d983af0612) (w 0x5cc0688151040e 0x20244ee880713ee 0x3400a801f0cd6 0x107c8304207802e)) (q (w 0x19fc25e8e9314ca 0x407c6198be50d2a 0x1f3c10383ff0802 0x202440889e1140a) (w 0x12c3fe866b1026 0x5cc434884910a2 0x5c0068015003e 0x2a3477d8834840f)))) (q (q (q (w 0x12f412a87d1172e 0x1a541ca8cbd0cfe 0xe746198c4917ca 0xddc42488510096) (w 0x325c50288131476 0x21a4335880913ba 0x1f9c103855302e6 0x5c00a800d01a2)) (q (w 0x277442d851482e7 0x19ac545880910ae 0x7c2103c05b00ae 0x16c02b85030a0a) (w 0x1f445d1885e83e3 0x5d41df88351ff6 0x2c4119805500ae 0x204c4f080b7033e))) (q (q (w 0x804602883d0202 0x277406881f10a2e 0x5cc3fe866b1012 0x5c00a800d003e) (w 0x20f44f08c271082 0x1ff43358c051026 0x54006801f02e6 0xa3c5b541f1802e)) (q (w 0x12c35b89d70de6 0x21b2119c84910a2 0x2d0414182e7030a 0x7c406880b910be) (w 0x2e9c1ed4303802e 0xa0c119883905ae 0x113c228885f2052 0x215c2848543109e))))) (q (q (q (q (w 0x333c631851717ba 0xe941d1810102da 0x5ec1818a7d06fe 0x1d744fb820702a2) (w 0x3441dd89dd100e 0x54335880903e2 0x125a119c017001a 0xeac34c84e10b72)) (q (w 0x318c2a781010d36 0x2c402d80550a3e 0x81c226817b0cca 0x7c406883bb13ba) (w 0x20245028acd10d2 0x2104617885710be 0x19ac00682330cc2 0x34474f883c81a3))) (q (q (w 0x5cc33588131476 0xeec6a3817481a3 0x344116805500ae 0x3420b9cfc3105a) (w 0x27740b987e70366 0x3400a866b1012 0x337442f417b802e 0x5430586150fa2)) (q (w 0x17320f8c017001a 0x178435389ab07ee 0x123c0f886430c56 0x1f742cd859d09ce) (w 0x27dc00b800d002a 0x16742aa84910276 0x5ec58088690b36 0x154c873813b0a4e)))) (q (q (q (w 0x1e3c0b987e7044e 0x202440787b113ba 0x3400a866b100e 0xe4c0688665002e) (w 0x2c220b9c5050a3e 0x15400b8057165a 0x2ce43f3417b905a 0x5c006801502f6)) (q (w 0xc42488510096 0x7c669b866a82f7 0x198a103c4c709fd 0x21846b985ab1082) (w 0x2562119c00d0cd6 0x17f412a8b8f0b46 0x8cc2e38e9708ca 0x204c39a880713f6))) (q (q (w 0x1994335817b109e 0x8840ba83bf106a 0x2cb402a805701a2 0x1ff4001882d0fce) (w 0x217c00b8015001a 0x540b987fd03e2 0x6f20bdc017001a 0x5ec28990230ad6)) (q (w 0x7c43f38b2d0442 0xc416851f01a2 0x5400681730ffa 0x15a46464173802e) (w 0x21a4068869b1e36 0x34e4434417382e6 0x20245028173159a 0x2f14358417b8cd6))))))) (q (q (q (w 0x2e405b80b102f6 0x14fc29b40b1908a 0x215c0588003105a 0x34402d805702e6) (w 0x2c4626883c8163 0x1f445498868816f 0x20d45b38d7310be 0x42ac4168175078a)) (q (w 0x204c51d805500ae 0x29f4058883d0cd6 0x89c00b8015001a 0x109202ac0b701a2) (w 0x3d5440b80578392 0x12c1fc89e71426 0x201c4fb884910a2 0x19ac4098a3b13c2))) (w 0x5453e80b1107a 0x5bc017001a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,532505),(5,14942159955973048942596),(9,14631403653),(13,14631403667),(14,14631403683),(15,1008895386771816544),(17,229264080216084),(19,12581071314322005893126),(21,139653010686105),(22,9298023790597852626985),(26,15384913344988327419909),(35,34564086254850300066267488124841107589),(38,162738995732487),(42,869296993201086585),(43,1441187619047464983),(48,2941049),(54,812168457568843949980946464772),(55,9740205143287027277828),(56,12617964799721719644169),(58,6789181034780523896965),(61,60755754320510517085569157),(63,995364245246312501),(66,109961968525449),(67,900812294115631236),(68,900812294652502148),(70,11068393247788337758237),(71,206724830855264),(72,7084252354572324438041),(73,631407757753717244475256914053),(87,14942214005766452543494),(88,12147810425),(91,102263642071105),(94,102816283893919),(95,95668115996806),(98,1121501872479477824),(100,10921017449733505187857),(104,15033491577),(118,1860019083643396115),(123,14362566807),(125,124256760553619),(131,119997251088368065889673222),(137,1657456061022019632),(139,6899798442230055862412),(152,102815948365981),(153,9187541524126652276905),(160,10256777031044749778962),(162,972895730300821651),(164,66524010545177),(165,86871620378770),(166,117657945956501),(167,117658348609682),(169,66497819940298878983766151),(172,990878240020267153),(173,1261024940040331284),(177,10805764245),(180,869299194036592809),(183,125354526547989),(188,4381532844222661455497714086346886),(192,77075920884451479804682387),(194,1148524020402397354),(196,2150158270771006118236879430336518),(204,120409074008211),(209,139650124816537),(210,562993938785943620),(211,58337570657900681810321542),(214,71333006696414731956347029),(215,136901345747107),(217,123709890470023),(218,140203706032315),(219,124258908168355),(237,255045572327589054522597621764),(241,990912328974778520),(249,10920936402532599889945),(252,71335072799314329027813539),(254,63144820480365258807557029473636556806),(257,1139533865792413792),(259,114912388055181),(268,88521357598816),(285,1315079131691786244),(287,455616644696767133950415306780),(288,4612118411824532512793),(289,124825391170226766032961571),(290,8560329705973257404581),(293,115461070430371),(294,11476992167),(296,837738258221244461),(308,14611532742961077436461),(314,1139533865859391584),(331,1441187619047596071),(333,10847144907794660253730),(337,869294244891959449),(338,126455515512999),(339,126455515504802),(342,1062976521021759652),(344,529870376669163829950157144080),(349,455615435660289574526656888980),(350,767588112586946646435689562162),(351,584363920087349205408295395462),(364,9298154421375527026716),(375,16040444007),(382,435807185773713844141019365429),(383,864796144299262113),(394,139650057347097),(404,102266461053090),(412,9335038892430503157908),(414,1121526064956645539),(432,1582186420220897410657437207363590),(450,8389353540),(462,1531393206217252869),(488,163421384845592134983488684036),(496,11585104749883287748634),(501,17114316911),(523,1144013822027341973),(524,1121522215793533081),(525,139650796044433),(528,1144034165811069060),(541,89070240825411),(544,188022327369750),(546,887298196832829572),(547,109412279795844),(548,950348591616016516),(549,1022406185653944452),(553,1459208065542299652),(557,436896997308899359),(558,112163609419908),(559,17047724205),(560,208915598368813),(563,179226167279687),(564,179227241021511),(565,179227241136199),(567,14362935495),(568,15436677319),(569,15436792007),(572,163421384845601143832010866692),(574,4464548962282714144793),(581,119697676230352540327837762),(582,1049465171444646038),(586,544988883306356756),(595,14942340130748496445506),(596,66524010659865),(597,923326993851793540),(599,869299743993495686),(600,986377388634980484),(601,89070240825351),(605,71946412576318815125439415136412729368),(607,1657384040728494127),(608,226503757905961),(614,563016477431930921),(617,1031448573240443021),(618,10000244857),(619,65289410679062857581273236),(625,9408879933364970578089),(626,616563963479819806727230824544),(631,186927177818165),(634,12396644407632368042000),(638,123159329734856),(639,114912656949392),(640,206724830494772),(645,106398090135932982180520005),(648,68723436593172),(652,14631403698),(653,186926976614468),(658,188022797295641),(660,119997251088368065553940484),(661,119311173222599),(685,16711630906),(687,1270060728543592475),(701,1657464863356223536),(702,66524010659869),(703,8389599291),(706,4612235516959917588512),(707,1576312102422495262),(708,1648378493627318318),(710,13577299087541930426401),(724,262474119589653374185372696580),(728,126459139874978),(735,8707903660212067082409),(765,1049464070926041191),(768,66524816064557),(769,15237560105068705497138),(772,17047724128),(780,208915598516269),(791,18444864046566870888793636277804122116),(793,8449514108801221181593),(795,238708374114582548),(796,5792962269311220727948),(797,102262970998904),(800,17047437516),(813,1544801748974714930),(830,1121523316177961144),(836,14757953772948514619450),(839,37783433354933995416469530),(846,139102986543277),(853,175938974523457),(854,14352044320389790793794),(855,14499438098204019703812),(857,1825580282690812405835944039596036),(858,14794586003383372529668),(859,14794766178158820032578),(860,14610172612439680614406),(861,15089733908562725355524),(862,240186362219948835941935947782),(863,1031423832416747653),(864,4612172460518827106333),(865,169882935656468),(866,3481897),(867,3449173),(868,3547417),(869,175926222905389),(872,3252489),(873,3318025),(874,3350793),(875,8120606745),(876,1031425481885515909),(877,855786745484189843),(878,1878068121400131634),(879,14462598659850004201478),(880,1896082519909613618),(881,14794640053176776130566),(882,1945622115810689074),(883,15089787958356128956422),(884,3481929),(885,3252501),(888,3252503),(890,3350807),(893,436889298781052953),(895,8449590678241492107427),(896,8449410519962276364451),(897,170978420703273),(900,53332152655897),(901,1396168115448356895),(902,3514653),(903,3547421),(908,3350817),(909,3481959),(910,163423802844805316831514509316),(911,3219749),(912,3252517),(915,3252519),(919,208922511622269),(920,463906499304169508),(922,3547433),(925,8449559144797226287238),(926,1396172513696243753),(927,3481901),(928,3547437),(929,869292046472691846),(931,995408229403304106),(932,563017027187785757),(935,119997251088368065889599494),(936,104466155282579),(938,1445712109395918889),(941,3547447),(942,3383611),(943,3416379),(945,3547451),(947,193137991266184144307630505990),(948,89070240825423),(954,2629753),(955,3219781),(957,3219821),(958,3252549),(959,7969822190145161560087),(961,3252551),(962,3285319),(966,3449161),(967,3481969),(968,3514697),(970,1947304454500553425822304321011718),(971,68723033710612),(972,105015240040582),(973,10920688689159931633669),(974,3514711),(975,15053020595190753755202),(976,15952379012785535331404239574199746564),(979,8523364146487770816665),(980,563017030879035460),(982,563009332552376345),(984,3383639),(986,3579091736498885230662),(987,463918595274252313),(988,14499618272979467206722),(990,51509167028040493259570719669178466308),(993,900808995714924616),(999,3514721),(1000,774708206148550700),(1002,8781695141208057897161),(1003,1860053722890649650),(1004,130307430506668),(1005,756693807639068712),(1006,139648849559684),(1008,125355198398596),(1011,729668911339962396),(1017,1067479020399337619),(1018,810737003167514676),(1019,3984933609221654970397),(1021,563017030207946802),(1022,864780198695960640),(1023,1116981777828708472),(1024,729666712316706840),(1025,1134996176338190460),(1026,49183018035412659241620406661197922308),(1029,16979878045),(1030,8080516166485946712196),(1034,8154447271713762754692),(1035,170428463489046),(1036,106115020169379),(1038,136904701313193),(1039,58337570675921678262050950),(1044,7121285483450284155034),(1048,434195),(1055,1121522215726424217),(1056,99517815881786),(1059,986391134744920196),(1061,131403183644834),(1065,58337054131054968615149713),(1086,136904567169193),(1089,20737662996),(1102,2548021),(1105,119860458913820),(1109,1711554783767003156),(1118,34088417411092),(1121,119860459012136),(1132,7121298991500185829529),(1135,119860459044908),(1139,69218936178207301413707815),(1146,8560320684479412084900),(1149,119860459110452),(1153,17046896705),(1159,864793391426117696),(1162,1261061227816394777),(1166,1765463836863447070),(1167,12483231802),(1171,75264340165648283627307142),(1174,119860459208768),(1178,20670881845),(1183,415961757322706005379592093700),(1184,169335864074260),(1185,1121502422235496596),(1186,101167217877155),(1188,170428262113321),(1190,797232803100295327),(1192,1585320400047841309),(1194,1540287703248609305),(1196,8560320698774136848516),(1198,9187519006128783786116),(1200,5719053679877752840242),(1208,1076457628526428294),(1211,130300517499001),(1212,196827951161423),(1213,56221544649715656311455884),(1215,136354073247864),(1217,170426852646931),(1219,1121502422235496612),(1222,933433086414381757138613772294),(1227,5132016674574107112406196358889606),(1231,229251731456020),(1235,9150332724075624579144),(1236,140204444524728),(1237,1884262),(1241,175926223028269),(1242,175926223003693),(1243,1585320401255981088),(1244,193520556679200),(1245,12618969115633971109919),(1246,196819494387759),(1247,1540278906820018201),(1248,544751954856225219438200324230),(1249,99517413482644),(1250,1441205211434975261),(1251,71333670855769177309012108),(1252,3416373),(1253,3088693),(1254,544988885588221981),(1255,3121273),(1256,68727665008748),(1257,208915598770235),(1258,3449141),(1259,2150158270771006118228631549427716),(1260,105565935583377),(1261,58337570657900681810362502),(1262,3416405),(1263,170434436251698),(1264,3547457),(1265,20669964308),(1266,120410953269398),(1267,169328750534692),(1268,14647012050793696116740),(1269,4563836947),(1270,3166811997257155560194929251853385194191060998),(1271,63144820480365259176496424994962907142),(1272,207262304395309),(1273,66524816064544),(1274,1026915284316102803),(1275,3383607),(1276,2629943),(1277,3383655),(1278,3022969),(1279,124259512311955),(1280,869299193835290793),(1281,2547833),(1282,3416445),(1283,3121473),(1284,61146678561387988617476065163821121542),(1285,1947304460243541378314050268758022),(1286,237708063920772435063622270985),(1287,17114292327),(1288,1148544361568886962),(1289,169328750534676),(1290,3514709),(1291,3121461),(1292,9187455939787927240776),(1293,1441205211434950685),(1294,544971293200875552),(1295,2531449),(1296,1582186419313723367543556622385158),(1297,1387137825644060713),(1299,3763523139640452431888),(1300,2089063),(1301,13209264933140575862806),(1303,13577290080341199429677),(1304,20737196052),(1306,176480005373990),(1307,136904567234744),(1308,47832312782856),(1309,3547445),(1310,1121523864054538393),(1311,1612349146651181097),(1312,2072685),(1313,9334975845334053494932),(1314,15237573608719084118066),(1315,1071983720276500646),(1316,1860047126156558374),(1318,1585320401457127453),(1319,10920711208807604494374),(1320,68726725148720),(1321,228702781046816),(1322,4612122907727376916505),(1323,8744788135112649056320),(1324,563009331411681312),(1325,136904701681848),(1326,2089023),(1327,125908175700131),(1328,176475777417238),(1329,13577952160615324262448),(1330,2150158270771006118235229424582662),(1331,7464194160325719286939221154316294),(1332,2547993),(1333,1333088032240312328),(1334,1121522215793655977),(1335,136904701681880),(1336,66527701893168),(1337,977391630326628438),(1338,833265447134494760),(1339,22818627666),(1340,1026909235994951744),(1341,1121522214787023001),(1343,833258850064728128),(1344,1121523314298626201),(1345,1121514518205628585),(1346,833258850064269364),(1347,1026920232185536556),(1348,139103590645933),(1349,8120885316),(1351,119997730703713982338015238),(1352,69218419556783805007446152),(1353,16980418733),(1354,3407993),(1355,7121258459103539544200),(1356,2793593),(1357,106115020038291),(1358,101167217713299),(1359,1121506820483260569),(1360,70126147164348933305843845),(1361,186922815750164),(1362,31133308234820811571667012),(1363,66526963638304),(1364,1121506820281933977),(1365,17114341563),(1366,125906430894243),(1367,1148524020402372762),(1368,101167217844387),(1369,8120729620),(1370,869292046204256390),(1371,118211594469399),(1372,193138595101796555179694358532),(1373,25502392365),(1374,1396143374825857043),(1375,170428463489062),(1376,187470289600532),(1377,574469467638996418572978274436),(1378,169328347742228),(1379,66524413337620),(1380,8560158544446727987336),(1381,725165861937872960),(1382,25502392379),(1383,66524815949856),(1384,8523368657784919367830),(1385,1441187618846277664),(1386,2433145),(1387,66525956964372),(1388,1414197357566189594),(1389,58487999371694980195061819436156633092),(1390,1139538264577581261),(1391,1040457421158719657),(1392,23576378033474275484352518),(1393,1139537714687090857),(1394,9335092958718527447213),(1395,4482954797575102453441908524089478),(1396,66524010545172),(1397,1062977070912282820),(1398,6899884012822066233478),(1399,1950094376940511273),(1400,1333090231465041928),(1401,1031430430090764457),(1402,1535756613347213332),(1403,76473007541679302886227992),(1404,8560118009301034098824),(1405,1148524020670529670),(1406,9408708773485762183302),(1407,32644576126734451198951449),(1408,16980385949),(1409,136902687924377),(1410,869294245496037524),(1411,869299194036609193),(1413,1396172513494769686),(1414,1657393387718156329),(1415,1144051206966386752),(1416,1148522920890466438),(1417,136903694753973),(1418,7010605009111549714582),(1419,186921875873797),(1420,544994933908971565),(1421,1040449725517078678),(1422,16980344941),(1423,136903694753945),(1424,25502392371),(1425,104466155413667),(1426,968376734759198867),(1427,188022797295638),(1428,193138594917351632440735694852),(1429,68727597342740),(1431,1657384043010195473),(1432,140193571446809),(1433,12101501001654193168409),(1434,3121463),(1435,120411020517574),(1436,113945870536014286284890118),(1437,76770700660638330011238416),(1438,1144013822027309205),(1439,102816686710948),(1440,869297544567750809),(1441,8707908163813707972808),(1442,2072787),(1443,10330361344806667599889),(1444,81921736876082),(1445,66524010659876),(1446,1333122117302255624),(1447,170978420703280),(1448,463899901898891305),(1449,20804157447),(1450,563009331411771440),(1451,69823915520289693616095378),(1452,66524010659860),(1453,8120606740),(1454,68723839295533),(1455,1396172513494843433),(1456,1040457422434017446),(1457,1477234008990990344),(1458,123616244075262640916799494),(1459,1387141124380270633),(1460,1121523316177952921),(1461,93702007797175801845317650),(1462,8560320698774203957381),(1463,1441187619047579689),(1464,3514649),(1465,3088665),(1467,4464440851152175808532),(1468,12483649703),(1469,8707786537483153735837),(1470,7121285486749087375494),(1471,1139532212296941592),(1472,62870636617056572025176197),(1473,10330505466592283009044),(1474,136904567357641),(1475,22818627733),(1476,84628386370166254490329113),(1477,136903627571353),(1478,136903627645081),(1480,175926222856224),(1481,3578961113415846068253),(1482,767607451009167869778006818836),(1483,14610298737421724516418),(1484,193520556646432),(1485,3800322045598761295880),(1486,14794640054826781884422),(1487,10330613570576129957913),(1488,8338788606713825362083),(1489,1031423832416952468),(1490,1031430429688086697),(1492,8120885268),(1493,136904768495797),(1494,544988885588246557),(1495,1031425481885556869),(1496,1391668914068725796),(1497,8707786535833684967581),(1498,136904701575369),(1499,66524815925280),(1500,207261901692953),(1501,69822882502617717389164697),(1502,3579060203603771170845),(1503,1585320400517308441),(1504,13208332681419566948390),(1505,9187509997279993208996),(1507,563017030879019056),(1508,1333090231464960005),(1509,170437120507926),(1510,563017030879035412),(1511,1062976521022054601),(1512,119998432769859893124636678),(1513,1031448570488528965),(1514,1477234008990973960),(1515,1333122117772058632),(1516,815249400096039045),(1517,20669964324),(1518,22818021396),(1519,517280375533227851047081188330981004722180),(1520,3568251274284576785656348202509811981467402246),(1521,2251510887994791519974630409420804),(1522,25502392411),(1523,108210298809730735453036585),(1524,262472608100405034160608231430),(1525,101167217746067),(1526,584366036113370907830417334406),(1527,1261037034869563400),(1528,66524815892512),(1529,68727664689172),(1530,70126146975193350909665413),(1531,139650460000377),(1532,12101501001654192971784),(1533,170427859386390),(1534,66526762426438),(1535,102816485245076),(1536,238718270189019144),(1537,869294245227561108),(1538,8120606749),(1539,8389042201),(1540,45083533918228),(1541,1121495824360308884),(1542,1031427131153162388),(1543,1261021640901419016),(1544,614076597166918515468591693976),(1545,17114292383),(1546,7121285482350571102342),(1547,70125113957525223174881433),(1548,1261055726097432584),(1549,87045020434203659607384080),(1550,14351864145614343290884),(1551,855786745484271773),(1552,1540284404982276166),(1553,1040434329870999715),(1554,68724845813801),(1555,1441205211435065373),(1556,193138594917351635189179219972),(1557,8389599283),(1558,2695449),(1560,309521582705377753471222185990),(1561,8389607545),(1562,8120606756),(1563,170434436153382),(1564,9408884439714182324393),(1565,1657384043010400304),(1566,9297974263098257735804),(1567,188022327394326),(1568,8389599340),(1569,8389599277),(1570,22818021444),(1571,27985420356),(1572,25301065796),(1573,62870636635070971071570060),(1574,10000212021),(1575,8389353492),(1576,140200685731974),(1577,1040450275608436886),(1578,66524010618921),(1579,7121285486748886106246),(1580,169328347815977),(1581,1026913077574344741),(1582,11438129874453697806377),(1583,995415928669397190),(1584,136904768676041),(1585,22817726484),(1586,186930198388818),(1587,1044961020785565733),(1588,15905824889),(1589,118761685459091),(1590,136904701567177),(1591,175926223028265),(1592,169328347856921),(1593,29058572308),(1594,16020112000496532172603412),(1595,9150400301162933714972),(1596,869291496448434329),(1597,1135028616763637789),(1598,1148524020402356384),(1599,106114684551231),(1600,118761685827607),(1601,136904566972569),(1602,463042169349179571497212215443),(1603,1481701871268823048),(1604,995415926924337330),(1605,2695465),(1607,1396172513494868009),(1608,1135037413259452634),(1609,17113669695),(1610,9335119980317432512564),(1611,22817447955),(1612,463906499908247593),(1613,10920801280799883427865),(1614,10330613552982870097937),(1615,9408708773486634729606),(1616,136904567349449),(1617,63140865323836744350787136037151031302),(1618,1657385142521765905),(1619,20737351700),(1620,1657368647565705263),(1621,1261042532360593416),(1622,972895730300870809),(1623,1477290084553793604),(1624,202326179414064),(1625,70125113998057619821199513),(1626,16040902833),(1627,1144041314314805449),(1628,8560320698774204096645),(1629,1121526065091354788),(1630,7708078258233644407648669233364996),(1631,1441205211434917917),(1632,9335083949869669654697),(1633,6899870508621260488837),(1634,436889300391821344),(1635,462830544142487053136747127508755028279312),(1636,2398315447853504561184),(1637,105564995911839),(1638,8389042196),(1639,22817759252),(1640,228704928735264),(1641,810733155279609988),(1642,1121522215726686392),(1643,169328750534681),(1644,1657384043010138129),(1645,227057338966066),(1647,828761848849571973),(1648,1947304459941199242945950717706246),(1649,1441187618846269481),(1650,12101424440460527804433),(1651,1333162799232499748),(1652,16040902827),(1653,2535494339052261701939571005300742),(1654,162730875363336),(1655,2454409270105846689720573704241176),(1656,309521582705377753471826370566),(1657,801729803912790148),(1658,3448953),(1660,1787970838340345860),(1661,175926223003696),(1662,175926223003689),(1663,238048629973033),(1664,24696709168),(1665,1837529677976879150),(1666,9150652539580336504876),(1667,1612345296145399843),(1668,9187383869000824160409),(1669,1333091880732508165),(1670,71334666952927559860641949),(1671,9335038892430503157900),(1672,1333156202632519718),(1673,193520556285969),(1674,7121285478501676425350),(1675,981896881436475563),(1676,106115221553185),(1677,27985420308),(1678,105564659392553),(1679,17114710079),(1680,106115624075313),(1681,22952984655),(1682,10330361344806667583505),(1683,3539065),(1684,138553096503420),(1685,22817218579),(1686,1396148323433570326),(1687,1333156202632519688),(1689,8449514104402369257605),(1690,1062975419295498403),(1693,170428261982233),(1694,6287740115727709995855576563843076),(1695,1333091881000968227),(1696,8052849493102017217186781439606790),(1697,124259512541362),(1698,68912682833143240375648272),(1699,22818234455),(1700,25301065850),(1701,1062976521022021796),(1702,24696946767),(1703,208915598762029),(1704,2785347),(1706,23623114831),(1708,208915598884941),(1709,8264956585624875040796),(1710,3501383072076922303766703468608220092350824471),(1711,1261061224058265608),(1715,22817759300),(1716,1396172513494917161),(1718,1031425481885761709),(1721,25301065787),(1722,402905289620160521229942052066356835172356),(1723,108211478892374323542409238),(1724,89467631815305588562509832),(1725,68727597793339),(1726,10330325317109160247304),(1727,111234678898645480428142638),(1728,96725650673923516201844767),(1729,8707894651363544965293),(1730,6004316215381496260706070905815044),(1731,1333126515751460900),(1732,10330361342607443001349),(1733,193520556302359),(1734,6678482549341814095912),(1736,8707732492637753811089),(1738,8523404677778193956936),(1739,8523427204579470934178),(1740,25569034260),(1741,124259512262803),(1742,14610172621787475607558),(1743,9187527986383426224180),(1744,869295894763405457),(1745,1585320400517275665),(1746,369339154808995848),(1747,193520556253201),(1748,1116992225403764856),(1749,563017030878920724),(1750,8523427179288354660498),(1752,69217681669002059599462444),(1753,1031425481885515820),(1755,532377692804023235321168855186),(1758,28683330126454147512456834814838538996538088325138),(1759,9150400302811999830056),(1761,8560329705973257404578),(1762,20737663035),(1763,68723436593177),(1764,4612235516959112183844),(1765,101167217672339),(1766,77078208348275562740260998),(1767,233653469315120),(1768,68727664730132),(1769,77078208348275562740187270),(1770,1697917539570991142),(1771,13209264933140576059433),(1772,1769950940862922756),(1773,10330361346456203501573),(1774,117659757953175),(1775,1585320401456734217),(1776,4058747605464788647977),(1778,532377692804023235320631976082),(1779,9298280537558255640601),(1780,842274297536159913),(1782,1955571067137865056276),(1783,10330568534579856220180),(1784,140197934325906),(1785,188022327394329),(1786,186922815430681),(1788,202317387407369),(1790,1135044010932404264),(1791,17114341535),(1792,11544125607),(1793,212947450041573385342862540804),(1795,176478999117872),(1797,9371977414926337777810),(1798,14757782585029880373266),(1799,51509329287314602279200047385446236164),(1800,1441205211435089951),(1801,175928370536479),(1802,1031430429688012948),(1803,1121523316177813670),(1804,119860459159610),(1806,6678482547136415465500),(1807,136904567095465),(1808,136904567070889),(1809,8707908163813372436644),(1810,10330613546385800347668),(1811,9335097462318087569571),(1813,113944837495814414101848084),(1816,767547912445664095210085416964),(1817,11400416626716331769881),(1818,34088417435670),(1820,3578997148810740105245),(1821,869290396399935622),(1822,10920801279150615986201),(1823,9187519006130461802664),(1824,55616491376532992417751176),(1826,136904768495785),(1828,7969822189595405746312),(1829,1844845557902167146504),(1830,14499438098204489588742),(1831,27985109012),(1832,17114644673),(1834,1657385142522028080),(1835,16980484301),(1836,16980410540),(1837,136904567234713),(1838,27984830484),(1840,5838905369),(1841,33249260510078235318992964),(1843,136904634474695),(1844,10920711208807604494344),(1845,193520556310545),(1846,1062977070777917636),(1848,175934678769712),(1849,175928370536465),(1850,175926222757905),(1851,140203706032303),(1853,139650326241433),(1856,8560320675682312167557),(1858,186922815627289),(1859,25502392427),(1860,47832312987668),(1861,544961945942671396),(1863,1441205211434917905),(1864,9187519006128784064680),(1865,53171270007002193323556708665327484934),(1866,1333101226581344292),(1868,125909316518055),(1869,136904768299161),(1871,20669964317),(1872,29058572317),(1873,66526292385821),(1874,47832312987677),(1875,119860459159732),(1879,8389599252),(1880,9335169524312118607992),(1883,234970917046957106232311787439121556788302328103043078),(1884,234973840262091569683185329389895085664624758602383364),(1885,1013430876867133593),(1886,12101528036447238037572),(1887,1387137825308483604),(1889,1026920231715643420),(1890,1657456068538499120),(1892,1144013822497169554),(1894,1657454962382864432),(1895,982944340424173133789904551940),(1896,4612172460518357049369),(1897,5903665253400882323589),(1899,140203370545351),(1901,4612235516961393713177),(1902,9408708773486836031622),(1903,36875853451942889156657174),(1904,112163609419925),(1906,7121298997547499757702),(1907,118761685827763),(1908,1144051210053787846),(1909,2892085),(1910,1040457421292904614),(1911,1657385143259897873),(1912,10330613578271906013204),(1913,815249400431583365),(1915,8032626513990533241755717719015430),(1916,76774906955189633609343124),(1917,119988322805682997972582406),(1918,986392784549593245),(1919,6899875013320668119180),(1920,2760969),(1921,229256563884052),(1923,10330613552982870114321),(1924,1031423832416870548),(1925,9335119974268373672000),(1928,68727597793300),(1929,102816686710932),(1930,229256563433492),(1931,12101501001654193168401),(1933,2072781),(1934,136904701288617),(1935,136903761911961),(1936,1067479020399337635),(1937,6899911045415953473560),(1938,828761848245592197),(1940,1396163717401845785),(1941,1008898681950707761),(1942,810740296265924657),(1943,68726724927524),(1944,8449586169694599356569),(1945,66524816064553),(1946,66524816064560),(1947,544971293200916521),(1949,1116976278525091861),(1950,14500672094948353548294),(1951,7121298997547969519769),(1952,75262753547488015122841732),(1953,33617838315918250388961896446625560789032332476420),(1954,170430946590758),(1955,1540340479806816281),(1956,12618707971184530522137),(1957,208915598884909),(1959,25502392397),(1960,144294678971646624732074235431289633161220),(1961,1139531116677914781),(1962,435612938825829275540542687014408761286662),(1963,1540287703718486089),(1965,3914933431841384573769681948114997),(1966,864790645600100416),(1967,7121298991500185804953),(1968,1657385139233234953),(1969,1139541012214628396),(1970,8449626709239144939661),(1971,6678527593585029709868),(1973,136904835915816),(1974,139654957080733),(1976,1044961021390069893),(1977,61963942288379895728021637),(1978,56220954281838906400981132),(1979,17047724189),(1980,9335047908976412041260),(1981,139654957080672),(1983,1914090322020401200),(1986,1477288985042165768),(1987,9335119975916029411356),(1988,1144053408404865052),(1989,1144051210186719272),(1990,119860459274312),(1991,517249968732870609721648164368748143329286),(1993,1139547061005254684),(1994,1711436586065436741),(1995,235851754487888),(1996,139103590523037),(1997,123159933714528),(1998,99143944944950097314652228),(1999,124259243802771),(2000,16980336797),(2001,14648101939498054918150),(2003,13577299087540454170665),(2005,9187519006126703427737),(2007,1139534415615443124),(2008,139102852169908),(2009,4442367695447091975749065837281414),(2010,15302607052),(2011,783714856385847430),(2012,21475369007),(2013,175938973737005),(2014,1121495824360177708),(2015,8560320698774472695972),(2016,1008908577555357759),(2017,66526292189209),(2018,9150616477794412150904),(2020,869290396399902854),(2021,5111721869549913748249012645986437),(2022,60453559777107207301267588),(2023,68724845838381),(2024,13577952109486422876208),(2025,139103053258885),(2026,136903627710633),(2027,1139532214645792832),(2028,1139532214645030940),(2029,119860458881048),(2030,9334975827192111595665),(2032,1531325040523771986),(2033,69218567076679453313663109),(2034,9297888682611179692156),(2035,9150400301163202388088),(2036,56523960545025250742829084),(2037,4464575972336478789668),(2038,4464548950738714566685),(2039,22952984583),(2040,49186790578455125618167089063125975044),(2041,119686534126683053747314694),(2042,982944340424155119391730737158),(2043,1139536614504374429),(2044,186922815627293),(2045,1441187617906696224),(2046,554652754866053202585612075104),(2047,7084364964907732607040),(2048,69218087537911223741988928),(2052,9297974253752610160668),(2053,68725315641373),(2054,9335061429123290472544),(2056,55616823408919120069165201),(2057,1116958681775538200),(2058,55617007930405251917725829),(2059,8120885327),(2060,7084364968756828586048),(2061,8264871014483444801632),(2062,8264956589474239889504),(2064,589382020818824303714407374620712511971334),(2065,14363025563),(2066,1947304454500553425822304320987142),(2067,3088713),(2068,1031423831544315944),(2069,51509349599439603462513838925725958148),(2070,124258908332213),(2071,139103859155109),(2072,69219268129524795267235936),(2073,237708969987889299084955287558),(2074,20804255751),(2075,17046937724),(2076,6004246896784072951436411433779209),(2077,9150616484391481917560),(2078,292768064196575261),(2080,1121499123700441241),(2081,74960300713624030427840540),(2082,9187519006129723605160),(2083,1121495824964198548),(2084,1121495824964231321),(2085,842274297536028825),(2086,136903694655641),(2087,8043622687135627444370),(2088,1252046328155013143),(2090,614089594669226564500239564920),(2092,27649876090),(2093,14020921680630133538857),(2094,983017480915911197966488092676),(2095,6899870508621260685452),(2097,12987949033102959427601),(2099,68727664451613),(2100,1040457421158686884),(2101,67706635115478962163187808),(2102,828761848245592211),(2103,67706635115482810118455392),(2104,9187514502527075950725),(2105,14463787640941781254166),(2106,139101979648157),(2107,1349327127030779783071730587415475434436050950),(2108,193140711459882176623574925321),(2109,136903627710648),(2110,13423386765),(2111,186919459913733),(2113,102816686710821),(2114,815242252061605928),(2115,455616644327805224825039159324),(2116,8338770595614253400198),(2117,196819964190787),(2118,74960190033175534646796408),(2119,9297974257601974780028),(2121,1017933924859789482),(2122,87046201151925166585118744),(2124,10920801280799883444249),(2126,544750141209182833666945351724),(2129,10847144907794861588519),(2130,53171067177950769392573696896862978054),(2131,9335119980317432447020),(2132,130307430383661),(2133,20669964313),(2134,1121498023382646808),(2135,8744788135111843749940),(2136,6899897528018926927900),(2138,188026622500934),(2140,9297974253752878801020),(2142,118788399055734678080241668),(2144,111233572112012157292773392),(2145,20669964307),(2146,55617081717386495296479377),(2147,1031427131354554541),(2148,61146678544042320883858389470298701830),(2149,169328347815941),(2150,6789217052031327764520),(2154,126459139874987),(2156,1144051209113960601),(2157,123315045777652445849600045),(2158,90673532134729138473115660),(2162,563009332887920665),(2164,119997251088368066158018566)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x211402a8e9f0fcd 0x5c0068015016e 0x20f433588131476 0x13c432540558162) (w 0x21145558054816f 0x304421b40b990da 0x5c60287e682e7 0x2c441e800d002a)) (q (w 0x278435587dc82f7 0x5433580b91026 0x21a205cc017001a 0x2124428804b197a) (w 0x2e40a98b011072 0x2d641ca8101005e 0x281402a817b0366 0x19ac40988091476))) (q (q (w 0x344058883d06ee 0x15608d8c088097 0xe1c55740b186ee 0x3451487dc8173) (w 0x19da006c017002a 0x16470b4015878e 0x5e025886500b6 0x17f2025ca5b1355)) (q (w 0x171c23840598b8e 0x3462e385f880b7 0x26aa0a9c5c708e5 0x171c2d8417b8b56) (w 0x7c62eb89aa8367 0x26aa119c5db1355 0x17744d543038bbe 0xcc62f189aa8613)))) (q (q (q (w 0xa92153c5c7054d 0x179c4d542a58b8e 0x11c62f589aa875f 0x26aa239c5ef1355) (w 0x17a44d5448f8bda 0x124e2f289aa8923 0x26aa24bc5d91355 0x18d44d544c78b5e)) (q (w 0x11b623689aa89c3 0x26aa14fc29f1355 0x29bc4d542a18542 0x154e56889aa8a27) (w 0x26aa2d5cb611355 0x16fc4d545af96d2 0x16fe61c89aa8b63 0x26aa2e6cc6d1355))) (q (q (w 0x32ec4d545d7996e 0x176e6a589aa8bb3 0x26aa2eecbcf1355 0x370c4d545df9b2a) (w 0x178e33e89aa8bc3 0x26aa2f2c81d1355 0x2bac4d545e79b2e 0x17ae3ea89aa8bd3)) (q (w 0x39422f6c5c71ccd 0x25744d545ef8b8e 0x17f66d689aa8bf3 0x26aa31aceed1355) (w 0x308c4d5467d9e3a 0x1ac658d89aa8d57 0x26aa39ccb571355 0x3dac4d547d598a6))))) (q (q (q (q (w 0x1e9e3d389aa903b 0x26aa416cadf1355 0x13944d548359f56 0x20e652389aa89cb) (w 0x26aa41ece911355 0x2b944d548459dd2 0x213e82289aa9093 0x41c2122c2451355)) (q (w 0x41a44d548518b8e 0x216e57189aa90af 0x26aa430cbb51355 0x171c246486595ba) (w 0x21a65dd89aa891b 0x26aa436c5c71421 0x38fc4d542ad855a 0x284654089aa92bb))) (q (q (w 0x33a2271c4e31355 0x171c86a4a258b8e 0x171e2e38cb4945b 0x3442f80171355) (w 0x2e0c53483b0801b 0x10e421981e907ee 0x217e3418bcc802f 0x38924d5c0031001)) (q (w 0x11c05f4a33821e 0xc4c4e382e107d2 0x6340d587431ee6 0x3426184cf0136) (w 0x1ac402815c808f 0x6ae39a86c91a4a 0x17021f4c4671a0d 0x2fa402c17b0926)))) (q (q (q (w 0x3425740bf801a 0x271e0068afc895f 0x25c2523c00d15d9 0x345734971801a) (w 0x296e0068afa9497 0x1e62534c00d1621 0x3417e4799801a 0x12ae00684aa85fb)) (q (w 0x205240fc00d103d 0x342244815801a 0x29be0068ac28893 0x112a258c00d0961) (w 0x34222444b801a 0x1d0e0068742888b 0x2032423c00d108d 0x34679480d801a))) (q (q (w 0x2a060068dd294fb 0x38ea546c00d193d 0x346e64aaf801a 0x2b460068c509587) (w 0x3b7256ec00d1dc9 0x3455a4adf801a 0x5e60068178956b 0x3eca571c00d1f91)) (q (w 0x344934ae5801a 0x2b9e0069088924f 0x3d6a15fc00d057d 0x340494aeb801a) (w 0x2bb60068b7c8127 0x3eda4cbc00d132d 0x344ed4afb801a 0x1cee006873a93b7)))))) (q (q (q (q (q (w 0x2fb24e0c00d1381 0x3460a4afd801a 0x2c460068c569613 0x34520d3c00d034d) (w 0xe1c4c3400d801a 0xb8c098904e9637 0xef47a04b2d8032 0x312a5abc0110032)) (q (w 0x85c3a14b6186de 0x35da576cb1115da 0x2fe2588c7b113f6 0xe246ad4b6980ce) (w 0x2dd61de83ab130e 0x28ec81081071fe5 0x7f45478b9696fb 0x209c7438be51e9e))) (q (q (w 0x33ac20083ff16fa 0x2df61e385e4951f 0x26744438b311311 0x2e3e65089949663) (w 0x1b145c78e3d12c9 0x231c12e8ac50e96 0x21f44ca4b8f822a 0x26525dac931174f)) (q (w 0x2e3c5ddc8e31526 0x266c4438b31176a 0x26542f7804a9663 0x24c44ce8b310792) (w 0x91471385e09663 0x124c78f854d0796 0x2e3e0bd85130096 0x2ec612e8bb118b1)))) (q (q (q (w 0xc4438c83118e 0x2ed60018887171e 0x26525e2c54d10c1 0x2cc6598899b176a) (w 0x2eea5dacc831329 0x3e6a598c99b1662 0x2f3e45390751fee 0x2f3a02bc0571ea9)) (q (w 0x19a44098a3b1d3e 0x3e648064bcf9332 0x282430588a70d3e 0x26cc0e58003180a) (w 0x1e3c40989e10856 0x21641aa8669101e 0x28264cc8bcf11c6 0x2784215825d0975))) (q (q (w 0x63406080be979f 0x3f047dc83ef0f2a 0x2f3c46384910b7e 0x5ec42c8973033e) (w 0xd5421581cb07ee 0x229a5e7c9e11366 0x26740018bcf1d3e 0x42543264bcf9476)) (q (w 0xab460e860b0e22 0x47408d825504b6 0x288c5ac8395118e 0x430c0e58bcf06ea) (w 0x28ec3c789b30856 0x19a4409880f13c2 0xd5400188591296 0x293e1a88a4e8e23))))) (q (q (q (q (w 0x2b2c52183391f35 0x2b14080811b114e 0x279c48c4a43883a 0x221c6938a3b1486) (w 0x290e59889991336 0x266c521825d1775 0x2f3e50f839a9487 0x266463c8c05114d)) (q (w 0x2ad46ff899c97db 0x221c52188c717da 0x2cc44cc86d71662 0x2fb625783ee9487) (w 0x52c0f281dd086d 0x238c504871083bb 0x266c4ca89991526 0x79652189311662))) (q (q (w 0x5840ae81f71571 0xeac1c5901c82c3 0x79447f83b9074a 0x1c4652e899c83ef) (w 0x14c43d889551311 0x25942ab805b100e 0x3a0424885f50cda 0x2e94330838b025e)) (q (w 0x67c3328887132a 0xee440c81f71ab6 0x41aa4aac1e511fe 0x28260f288ff0256) (w 0xee440c81f712aa 0x10a20fbc1e511fe 0x221a4aac34b07fe 0x7dc4988a438006)))) (q (q (q (w 0x2a74504906e83ef 0x79447f83bf1562 0x2fe63ba89b49663 0x266a0fbcb3103ed) (w 0x2462598c2ed1cb2 0x2d148164c1197f2 0x23fc0bd8bf91232 0x2d164cd899503ca)) (q (w 0x9541d481011751 0x231c5a289891fd6 0x79447f838703ee 0x4042268ad6982b) (w 0x143c39d83a9132e 0x266c1c3902d0a06 0x1afa4cbc1e511fe 0x9547f546bf8256))) (q (q (w 0x1afc00f81230752 0xe1c60a89970b5a 0x221c4ca81e511fe 0x7dc4638b450006) (w 0x5ec33149979822 0x27dc3b589b4968b 0x80a608c37f16be 0x24641718b2d102a)) (q (w 0x48c00f838919f6 0x79447f8f2b0256 0xc44381f71336 0x512101c99711c6) (w 0xa045ec414588da 0x7dc7958cfa97b3 0x23fc6068994982b 0x80c4cb88e303ca))))))) (q (q (q (q (q (q (w 0x80e3ba8c151232 0x3ff24cbc69b1335 0x282436c4c159412 0xeec54d8aad003e) (w 0x3962504c1e511fe 0x28245984c2385da 0x3052598c2031262 0x2a6c59888e3128a)) (q (w 0x23fc10189310776 0x1c44718420383ca 0x9d44cd47118a2e 0x2eec4cd4275932e) (w 0x34943cd8710932f 0x27dc364873513ba 0x19ac40388131012 0xd4413a88a70222))) (q (q (w 0x25cc1018887132e 0x189a0fbc1f7118e 0x3c6c00f85b90502 0xeac1c4838b0d32) (w 0x26641de899b1286 0x80e0f288ff03ee 0xef433a848d0095 0x4bc07780f5132a)) (q (w 0x19d410182750086 0x79447f83bd0aa2 0x1232101c1f71332 0x265402585ed1bca) (w 0x80c4c386610716 0x23fc1de85510cea 0x80e0fb899903ca 0xef41018a371329)))) (q (q (q (w 0x79447f81f71332 0x7dc4cc83bd0cee 0x26520f2c1e511fe 0x2e3a0f2c1e51412) (w 0x26644ce899b1452 0x24c4521899503ee 0xe2c00f41e583ca 0xef470f41f78712)) (q (w 0x231c4ca80031262 0x91c17c884a8407 0x10340c284330d46 0x1a0c48f82479636) (w 0x91a13ac3bd0cca 0x18346634247877a 0x333c3498d25089e 0x28145b889490a3a))) (q (q (w 0x1cb439989f713ba 0xcfc09c82b70e56 0xdfc08880171c96 0x2fac818401780d6) (w 0x259400b88a716ea 0x91c13a85f10ab6 0x2ab414a899d0cea 0x24c41de81e512e6)) (q (w 0x12c4ca82030006 0xc49883bd132a 0x178c78f883c802f 0x9d614389948407) (w 0x9d400f8aad1329 0x5c44383c3153a 0xeac09581f684eb 0x221c1e182750746))))) (q (q (q (q (w 0x6344e04017802e 0x7de40f874305f6 0x23a13ac87d1331 0x26544fb880710fa) (w 0x1d4c4e48a23118e 0x24c2313c37711c6 0x1dac47186271366 0x320c443462793ee)) (q (w 0x24c2388c9990006 0x231c388879b90fa 0x1c464cc8a23132a 0xd447948c9b0bbd) (w 0xc0c33a83c9110e 0x9745af849302f6 0x26641468275118e 0x2afc388874b0d8a))) (q (q (w 0x189c498899506ee 0x27543b789b311c6 0x9d61bb88e30e22 0x9d22efc3c5182d) (w 0x281465e4627986a 0x19a440988091476 0x216413a862704c6 0x79447189731296)) (q (w 0x178c78f884484eb 0x189e2d6844a8bc7 0x24c41e48b510095 0x2a3c8128ffa8e23) (w 0xc7c4ca87110802 0x1cfc3b782f305ee 0x31641a8874b13aa 0x21645da88c704ba)))) (q (q (q (w 0x185413a89731296 0x9d60a881e511c6 0x21645ed82631979 0x79447189731296) (w 0x2664131c9cf143e 0xc3cd427584ea 0xc7e443825d118e 0xe544ea88211575)) (q (w 0x26540f28377063e 0x238c13a82631332 0x9d64e78f4a84c7 0x1d42047c017011d) (w 0xdfc522431f87ee 0x1e6e2fa8b6c8e23 0x21a213ac68304e9 0x310c4714845853e))) (q (q (w 0x98c47f80171332 0x11b4298426383ca 0xadc03286b891c7 0x9e44ca49439a82) (w 0x24624cdc263132f 0x202450281e5159a 0x282a4e7c9990cd6 0x2d543478585038e)) (q (w 0x1d8c6de45858d06 0x27ac1c286e5027e 0x119422685a31dbe 0x184c27281330b7a) (w 0x1d2428285850c16 0x20fc2f989651312 0x252c42c899514f6 0x266c341826312e6)))))) (q (q (q (q (q (w 0x79400188870796 0x273c00b88ff06f2 0x417a272cfc11232 0x1d4400f90150136) (w 0x98c098901114d2 0x278402b83b28dcb 0x2d64403881313ee 0x15e1bb8669186a)) (q (w 0x98c1df90c71329 0x1d8e2728003110e 0x26c7e5905f15f5 0x1a540f2499b80ee) (w 0x114c5e085b0939f 0x8dc5b58a8b089a 0x474327839513ae 0x98c78a86911642))) (q (q (w 0x2654378877d0006 0x3a1c5f28f4f172e 0x23fc8618973140a 0x21644a581e50ec6) (w 0x28ec50289cf0c16 0x204c40489f713f6 0x3f324f5c669100e 0x1b940b381651f96)) (q (w 0x262480588a72036 0x29b453d833d0266 0x182c4ca8279107e 0x79427282630d16) (w 0xac4f589990796 0x23fc20e8003110e 0x11942fc433d8ec6 0x5943d88fcb187e)))) (q (q (q (w 0x1b9440d813502ce 0x7943458279139e 0x98c098901b0796 0x13944ca8a6d08ea) (w 0xac4f589990796 0xcf420e8003110e 0x7c13b899a8057 0x25940158989164a)) (q (w 0x1a2c098901b1606 0x221c272826303ca 0xae4f589990006 0x229c34a8ea1104d) (w 0x23fc0f2833d0056 0x291c0de402b8ec6 0x25840dc415982b2 0x26720b2c3790d06))) (q (q (w 0x59419ec09714b6 0x5960f283f704c6 0xac498836918f1 0xcf418544e584c6) (w 0x284c0808164867b 0x23fc1ed876113aa 0xccc55784390772 0x7943418369059a)) (q (w 0xac498826306fe 0xda419e416587ee 0x594015893104c6 0x23fa0b2c263132e) (w 0xf1c1dc89990952 0x24c41bf816515ba 0x59627288870056 0x7941318aeb1261))))) (q (q (q (q (w 0x6a4661801e867b 0x4c455789db0322 0x356c58244e584c6 0xf1c21c46e584c6) (w 0x1b9447f833d1332 0x59448c813109ca 0xac4988369033e 0x43c5ad416584c6)) (q (w 0x2c240b288a7110e 0xac498826306d2 0x10cc206899c82cb 0x5944cc83c7067b) (w 0xac498826306d2 0x23fc1dc833c82cb 0x24c4131836902ca 0xda450041658056))) (q (q (w 0x5942bf8918867b 0x2e9c4cc416583ca 0xae015893102ca 0x596305844d0265) (w 0xd8e1b58363017d 0x23e0f28d73011d 0x7940478dc711fd 0x2b2c1e489c689cb)) (q (w 0x2d52372c8a71262 0xfe43b5875d1aba 0x1d861bc868319fa 0x2b2c37283c91b41) (w 0x1b9645382631262 0x33f41fc876114c1 0x231c4b9894b06f2 0x139444386e50056)))) (q (q (q (w 0x23fc1bc86830e92 0x209a3b0c1e5011e 0xac4638be519fe 0x1d2427288870dca) (w 0x23c47f83790d06 0x40cc5e3476383ca 0x1d744f08d8119c6 0x3d3c52c881b104e)) (q (w 0x1b943b187610c26 0xac463874910b2 0x1a0c04788ff06f2 0x3cac272888703ca) (w 0x221c2bf89990dca 0x1a0c015874909ca 0x23c47f837903ca 0xbe440f408f933a))) (q (q (w 0x2abc3a18efe85f3 0x2aac4ce44e58426 0x337a372c08f1232 0x2ce433547618776) (w 0x7944b9894b10b2 0x3d423b1c6e51262 0x3a1c5f28cef023a 0x281478a90c31e9e)) (q (w 0x204c40488ff1476 0x252c42c866b181a 0x231c79581e512e6 0x229c098901b0056) (w 0x98c04789190ec6 0x1b944988003110e 0x4742944763932a 0x3e3a294c74f1df6)))))))) (q (q (q (q (q (q (q (w 0x430c5ed8be51e9e 0x2eca40fc9c9140a 0x292c7cd82e11922 0xa1408b81c3017e) (w 0x30400f89950136 0x10040f487950ea2 0x31bc2158fb907ee 0x4c480d881f0eda)) (q (w 0x5c47f8a8f114e 0x3cac44387631332 0x246437289310006 0x25cc4a58859011e) (w 0x231c13181e50d16 0x182c2ec40178056 0xae2318302803f 0x23e0bd84930489))) (q (q (w 0x198a0f2c6c91de1 0x137c2e7426386ea 0xbc13245cf89b6 0x2612372c9e3072a) (w 0x19542e747639452 0x1e243d889fb0a46 0x136c26c806b090a 0x14143da45cf89ba)) (q (w 0x15142a5896f002e 0x1ed626e84db09b2 0x22041e380031255 0x1d8c24786750796) (w 0x221e7bf874a90b3 0x1d8c3da851312e9 0x151e2a38016914f 0xe64364875b1729)))) (q (q (q (w 0x348c09d8ca70f76 0xddc42c88c112de 0x17344538881022a 0x136c59948c78ec6) (w 0x257c4ba895d002e 0x231c46088a71102 0x42aa463c76310b2 0x220446387931476)) (q (w 0x409c33648a7914e 0x23fe0358485118f 0x246645388c712f9 0x137c26c8ecd0b85) (w 0x1d8c12a82af02f6 0x24ac1ad8d00855f 0xabc4f389131556 0x28ec3c78975130a))) (q (q (w 0x11fc409880f089a 0x136448c84850cda 0xabe453897d09b6 0x13643338f971021) (w 0x2466453897d09ba 0x25d2498c9fd1a99 0x136423f844d0b62 0x9e4156494b89b6)) (q (w 0xd544a588dc92bb 0x1e3c6a68d010c16 0x19a4408880f0f22 0x25f415788c10ec6) (w 0x2aac489494b914e 0x229c498897c9227 0x284c48989849263 0x45433588131476))))) (q (q (q (q (w 0x229c4be894b1256 0x2bac30a88dc9227 0x2304453897d1262 0x244c440822d055e) (w 0x252c4958919002e 0x25867d78eba9263 0x25846918c730f75 0xe4c58088a10236)) (q (w 0x244c440822d001a 0x24c44c082af1182 0x252c4958919002e 0x22862368302855f) (w 0x7400d80130ed1 0x244e30e85dc8ed3 0x5a48cc4cf1c45 0x14f400b4227844e))) (q (q (w 0x152e2a580168a7b 0x5a2b9c573002d 0x88400b4225844a 0x13de27b80168443) (w 0x5a2b7c56f002d 0x13ec00b45718ae2 0x13e627c801689f7 0x5a2a4c549002d)) (q (w 0x14fc00b453b8a76 0x8b611680168a7f 0x5a2b4c569002d 0x86c00b456b8ad6) (w 0x85610a80168437 0x5a117c22f002d 0x168400b422b8456 0x16662cc80168b43)))) (q (q (q (w 0x5a2cdc59b002d 0x167c00b459d8b3a 0x13f62c584fc802f 0x15da2a8c58b0aa1) (w 0x162c2bc45778b16 0x8c62c582308af3 0x153a2abc58b0aad 0x8a45b0454f8b16)) (q (w 0x5162a181448453 0x38722c5c2a91b19 0x1074575459f8552 0x1a3e341868e9263) (w 0x11f225fc319097d 0x15a43b4447d83f6 0x35324a5c69b0ade 0x1f343c786990c16))) (q (q (w 0x252c26e84d90b1e 0x252e2388baa89bb 0x34624b0c0031101 0x25844954965867e) (w 0x25862a586769257 0xef44b7c53d0ced 0x261619d82ee92e7 0x3862cd80e10b31)) (q (w 0x190a2ccc9fd0c85 0x1e3c4bc847f17a6 0x204440789fb0f22 0x136c26c8667100e) (w 0x1ed4826497989be 0x229c47c85cf1102 0xef41e1892a8b9f 0x19d43dac8a711f2)))))) (q (q (q (q (q (w 0x229c2f88974914f 0x24ae0258d44914f 0x19dc2e7853d0561 0x127405680ab014e) (w 0x257c3da84a1093e 0x2ac053892b114e 0x128424f849d015a 0x173e42c88c10f6a)) (q (w 0x12145c5806b1101 0x1f2c3d8878d1a46 0x23042e78d550f8e 0x1ed426d84d910b2) (w 0x25f22e7c8a712be 0x41b23dac5cf12f2 0x405c4be485984fa 0x11543b448818b9e))) (q (q (w 0x182c2988e6d0a1a 0x1e3c6aa86430a76 0x19bc408880f0f9e 0x11b41d784df09b2) (w 0x173c4be88810562 0x2b4055849d093e 0x1ed2053c4a1014e 0x257c15788f904fa)) (q (w 0x182c6c140ab814e 0x2c346a6844d11ba 0x203c3c8878f08fe 0x136c26c866f1022) (w 0xabc47c84dd1302 0x2ac46085cf12fa 0x29e0bd80a712be 0x25d2055c53b0a61)))) (q (q (q (w 0x5a053c763014e 0x2a1a056c4fb045e 0xc46a42af84fa 0x130223fc8730563) (w 0xfe416683db0eba 0x223224ec68306fe 0xb7c05f449f9016 0x6bc619888a85bf)) (q (w 0xec2250c6830006 0x2d7c2638253051a 0x1274381837f07f2 0x21c41c4826f07f2) (w 0x200409888770942 0x4a4001812d024a 0x4b40018801093e 0x1276094847f024a))) (q (q (w 0x494096880b0ff9 0x3432250c49d093f 0x7e65568f2103f2 0x1f5c29385cb0769) (w 0x1ec44fb85050276 0x1364226882c89b3 0x7e46a1892f1546 0xdfc403880913ba)) (q (w 0x1a0c49985ad0cd6 0xe2408084a11272 0x6bc49b81311216 0x11fc092812d0ffa) (w 0x7e6094849d10f2 0x6fc66580df05bd 0x67400e84d31766 0x4c41378d0d1996))))) (q (q (q (q (w 0xe246a1819d8b5a 0xb449b42df8b5a 0xb7c264845d124e 0x9bc24f89331a6a) (w 0x22e4092812d0ffa 0x132400e42df8c16 0x9bc4998d35033a 0x182c092812d0ffa)) (q (w 0x249c56b8936833b 0x1ff469a844d08ba 0x14140ce84ad1266 0x40430582df125e) (w 0x49409687fd04de 0xb7e2b28662833b 0x24cc7fb885f1271 0x4c448581010a0a))) (q (q (w 0x674092812d0ffa 0x1ff41c48d42893f 0x12864978125025a 0x28b42b386250359) (w 0x9bc25085ad098e 0x12b4092812d0ffa 0x1a6c497856b0a1a 0x17c42e041ad8ad6)) (q (w 0x114449989290b5a 0x252464e86df0d5e 0x11343a986f91a76 0x2f342848dab1e06) (w 0x24e40168683126e 0x210c08081ad1016 0x8d4492812910f2 0x1ff4098890b04de)))) (q (q (q (w 0x67445c8125025a 0x24ca0d6c0a7093e 0x1a0c6d5844d0dfe 0x6740d6880b1272) (w 0x4c4485826f0202 0x7e4092812d0ffa 0x676094847f093a 0x19aa0d6c097095d)) (q (w 0x3afa0fcc1111c56 0x12761a8825d1c66 0x21ba05dc0bb1299 0x127e33789cb18e2) (w 0x1cb464d44a18236 0x454719839a89a7 0x3c00c828889b3 0xa2608a8bce801f))) (q (q (w 0x2ae226dc0a713d9 0x29c0ed44dd814e 0x137e0538ae083b7 0x2e5a293c0a70d71) (w 0x29c5944565814e 0x2be05380ae8b97 0x1b8a2e7c0a70dbd 0x29c3734625814e)) (q (w 0x1b7e053879e8d73 0x1ada371c0a70f71 0x29c35646b7814e 0x129e05384a68d5b) (w 0x2992373c0a7198d 0x29c69e46ff814e 0x1d8e0538ce08e07 0x1d9a3b4c0a71b39))))))) (q (q (q (q (q (q (w 0x29c7494767814e 0x1ed60538c288f3f 0x3ada3dcc0a71945 0x29c75c480b814e) (w 0x22060538ef690bf 0x1e521b0c0a706c1 0x29c7f94795814e 0x23060538a20914f)) (q (w 0x40aa46ec0a716c9 0x29c83b48f9814e 0x24ae05390a4924f 0x275a4a6c0a720f1) (w 0x29c86d495f814e 0x25e605389ee92eb 0x28320fec0a703f9 0x29c3de497d814e))) (q (q (w 0x62605381888f7b 0x282a134c0a704d1 0x29c5ce4981814e 0x9e05380269313) (w 0x2f824cac0a717bd 0x29c6774997814e 0x266e0538c309333 0x12ea0d5c0a70355)) (q (w 0x29c59c44bb814e 0x5860538160933b 0x250a4e3c0a719e1 0x29c2c24943814e) (w 0x15e05380568b0b 0x122a40fc0a7103d 0x2b0428e40a7814e 0x16ec2de844d04aa)))) (q (q (q (w 0x272e2b7892c8917 0x16be5e285af109d 0x273e44c8fd70d35 0x329c49749d78236) (w 0xde474449eb9faa 0x1f041a2862493db 0x164431585870c8e 0x1e3c03381390d42)) (q (w 0x300431b893b0f9e 0x7ec276874d0e96 0x19cc29e83772156 0x210c24e88b90be6) (w 0x187449685590c16 0x1a6430f88d513ae 0xd1665089290a3e 0x16bc2a2805b166d))) (q (q (w 0x1566650866514fe 0x24b42ac834510f1 0x1c21a2c6990c3a 0x4ec3a28aa30f62) (w 0x210c85580271472 0x15664f590aa80e3 0x3afc3a68a151ff1 0x1c449485591172)) (q (w 0x1a6430f88d513ae 0x23c44e78345125e 0x347412e8dec80e3 0x29fc2d788b9052a) (w 0x19944eb807110f2 0x23c434c861f11aa 0xd16315823280e3 0x2e122acc9e90a4d))))) (q (q (q (q (w 0x152c82646378a8e 0x27ae50f89e693af 0x1f024f7c77d0ac9 0x322c59947858f0a) (w 0x23b2500cc9b13fb 0x2b3455d8923218e 0x134e78184d29413 0x280224ec10f0939)) (q (w 0x2b12505c25d06a2 0x6540ac4a0d994e 0x151c29e846e82b3 0x28862a5867a943f) (w 0x1372516c227086d 0x2bc412f8341069e 0xa5403581f32132 0x18cc5508958946f))) (q (q (w 0x28e60bd827d0922 0x19aa521ca690d49 0x8bc05f4a45933a 0x15a434d4a478436) (w 0x298617786a09497 0x2a04207879912f5 0x25ee27686c08f33 0x8bc3a18a5b0865)) (q (w 0x1d546374a658436 0x170a3aac37f07f2 0x29fe0bd85db1eca 0x176a1fec3fd1c21) (w 0x37c1184a878506 0x10d410d8ab481bf 0x2ad210dc3b90866 0xe1c2198435017a)))) (q (q (q (w 0x151c33d40bd8772 0x118c198467b8bee 0x15bc34b4a8f851a 0x166c26180169543) (w 0x25d64ba86949573 0x20f2565c3f91821 0x29c250fca1f0a8e 0x2fa538c35109da)) (q (w 0xfe402b4225844a 0x2b8629e853095bb 0x2bae02585af0799 0x279a0f1cc5f03c5) (w 0x108a580c73d113a 0x3a3c293834707fe 0x4843ee43479c26 0x430c8744b1b824e))) (q (q (w 0x21661df88589653 0x24ea536c54b14d9 0x27ca598c8b1148a 0x105c1d54b3787f2) (w 0xee45f58ab11d92 0xdbc0c68bec9673 0x15a43204b51956a 0x21f454a89ae96c3)) (q (w 0x68c44780031276 0x318c23e8568952b 0x44434d8f1b0c82 0x2d9450489b096cb) (w 0x2a544ee8a05134a 0x22c41dc887d135e 0xc49d89a51672 0x25b20d1c1a3111e)))))) (q (q (q (q (q (w 0x21ac4ce4a0994aa 0x1fc4d84a9592b6 0x2ce25b2cd0f1673 0x24245b286410aea) (w 0x24ec0dc89c1082e 0x3dcc3204b398262 0xf9c0c881950fba 0x2abc20587431672)) (q (w 0x24ec25780970812 0x19453544098262 0x124c0bd830880cb 0x337c4a287dc8817) (w 0x117c4d84a6b953a 0x233c7c58e4488bf 0x264c65089a49673 0x2b143a68a1518c6))) (q (q (w 0xef4484811504ba 0x19d42f889a496cb 0x2ce422f88ed16ca 0x1d443ee445f88ea) (w 0x4c4189809b1673 0x64402387dc96cb 0x2bf421b4b758262 0x2dd43204afd85f2)) (q (w 0x2d144d24b75832a 0x264c29985390bda 0x2b143a289f71e52 0x48407a80ef111e) (w 0x105c02189090fba 0xc3c0dc83e30202 0x102425789af012e 0x95417c8afd07ee)))) (q (q (q (w 0x2dd44ed8131083a 0x2c6c603888e85f3 0x6e41f1c4171212 0x12bc5b283f105f6) (w 0x26c409882f91b22 0xbe65ba89db1eda 0x3db44d8813107c5 0x2b940d681b887c7)) (q (w 0x133c320856107c6 0x6b65ba89db05f2 0x13943ee82851349 0x3be44ed81a90322) (w 0x2fa17cc1ad0262 0xc4c17084c501ca 0x1f740218f73006e 0x27c0df8191031a))) (q (q (w 0x211c5f640438262 0x6544e080970136 0xbe40d380430c82 0x170a021c1ad03ee) (w 0x1474226817b0046 0x65c05f402393ba 0x1ed20cbc38f17da 0x172c081815f03d6)) (q (w 0x1f72081c28f02c2 0x2ab45f584170db2 0x13743c183e882c3 0x69e09d81390a4e) (w 0x28f20d6c38b1f3d 0x1adc3e042f988e2 0xd661ac8bd687c7 0x1bfa1f4c0cf0b1d))))) (q (q (q (q (w 0x3c8c43b4409859e 0x16f2262c59f10de 0xfa42c944e582f6 0x172e13f879a87d3) (w 0x12c2079c0f30db5 0xf40df45ed853e 0xd9c57146b7837a 0x1b661dd8f3e86cf)) (q (w 0x2a2c40884771f2d 0x226223bc66b17fa 0x3bec293402d805a 0x135e2a484d68db7) (w 0x18544548c0d1125 0x1f0609a8bfa8f37 0x270645087d5051a 0x276e263829f1141))) (q (q (w 0x104c20a821d1909 0x28f6090875114d2 0x166a572c9850d49 0xd0c2934afd8442) (w 0x13ec00b434386a6 0x2ca41344b658456 0x202451d8b29940a 0x86405f4b759026)) (q (w 0x3fe445742198456 0x3abc7f28991120e 0x15240be4b958202 0x28644b44b978106) (w 0x320c4d24a1994e6 0x2f042d383d094e7 0x1f4115817c973b 0xf6432983de8457)))) (q (q (q (w 0x195c32783dc87b3 0x2476371891c87bf 0x6a5d3c5690b39 0x46c57a4bb38c3a) (w 0x15bc4bf4af59ff2 0x17d41654bb58ad2 0x23a464188e49777 0xd1c7fa874e978b)) (q (w 0x27dc4f08a3b17f6 0x1d3e7d387ed0ff2 0x2f1e2898a5d1931 0x30842e9813d03b5) (w 0x2c463d889fb1622 0x234464c8a5d11d9 0xf241e188d515d6 0x23a44398bc51166))) (q (q (w 0x2bae47488e50cea 0x11442278b1120b1 0x23b20d2c465034a 0x239457584931452) (w 0x15cc57e4aeb91d2 0x15a42b788de95fb 0x1a6c78d8f7891bf 0x27543b78cbe978b)) (q (w 0x28a45084bcd9d3e 0x3bec3da8ff0979f 0x1b446668831023a 0xac61588aea97a7) (w 0x147c23a87b7109d 0x19cc4744bdf8552 0x4546408e4a97c3 0x2f7c02d829511c2))))))))) (q (q (q (q (q (q (q (q (w 0x11d403588e50926 0xddc1e388b315d6 0x2f8415883bd11a2 0x17c44724c0191d2) (w 0x23a45f08c0111b6 0x236c5ef88e497c3 0x2f8429e854711c2 0xac457583c71166)) (q (w 0x21f44724be191d2 0x22ca158c8e90562 0x239402582b10f6e 0x14f42a388e111b6) (w 0x19dc5f088e915d6 0x429a158cbe111d2 0x2f8634c869b0ada 0x19484c83190db5))) (q (q (w 0x27dc3628c8f169a 0x1bdc37e8139026e 0xa540358b891c96 0x20dc2f8849311b6) (w 0x43c15888e911ae 0x137209bc37715d6 0xc6412c826100ca 0x323c5a68e4b2132)) (q (w 0x2d360358377052a 0x118c22682450b81 0x5ec2768b63090e 0x27dc36286e9169a) (w 0x1ac5c486f70dfa 0x43c15888d711b6 0x4de459813715d6 0x3284470802718c5)))) (q (q (q (w 0x224c41b810f026e 0x43e57588e917c2 0xef402585ef11d9 0x21f4474810f11a2) (w 0x54423f8e5911d2 0xc575410f95d6 0x23ac60388d0826f 0x36ca37bcaeb021e)) (q (w 0x147437ec8e50202 0x13b4243878b13ba 0xef4575806b0562 0x4dc46a88e90dee) (w 0x23541de86fc8f17 0x1bf647486f7026e 0xa442e8863d056d 0x333c30681db12be))) (q (q (w 0x1cd44ee8f031a56 0x1f1c3e987c913f6 0x23ac57588d7106e 0x8fc449410f821e) (w 0x36cc556810f177e 0x2bac03582b109da 0x12c22784510dfa 0x1bdc1de878b11ca)) (q (w 0x43e09b88d511d2 0x2354087887d1165 0x43e47288e9026e 0x23942f8867511d1) (w 0x8fe08788db11d2 0x20dc148c0271d09 0x8fc1de88d115d6 0x4de09b88d511d2))))) (q (q (q (q (w 0x4dc4708ca111c9 0x43e474810f11b6 0x276a09bc54916c9 0x9cc6d8423f88e6) (w 0x41c74385648563 0x121a31ecf4f17ca 0x2b1a37bc4bd0972 0x2d6c46846fd8236)) (q (w 0x1f1e56688d28f17 0x11fa3e9c57f021d 0x1f4c46981511556 0x18451f47d391da) (w 0x1f1e5a087c691d3 0x2674858857f11a5 0x20dc15787c711aa 0x2024502810f11ae))) (q (q (w 0x1f4c439866b0f16 0x11444af478b821e 0x2dac473828f11b6 0x147447086590a12) (w 0x1bc441b8c630a2e 0x277466788d70aca 0x19a4403880913ee 0x184c472878b1166)) (q (w 0x1e2e08787d30c1a 0x173c5b5813f0769 0xaae377835d0556 0x1e2e087878b1e21) (w 0x38523e3c33f056d 0x1f4e472878b0202 0x23b41c581810e5d 0x36cc1d5908504d6)))) (q (q (q (w 0xefc15481011126 0x26744048a0508fe 0x20dc3e988d50cd6 0x6063c5810f11ae) (w 0x19ac46b88371339 0xc7c1d8472f821e 0x1bb435a8381051e 0x23845458031023e)) (q (w 0xea415880e7164a 0x40446b8837070e 0xc7e449810f0726 0x239418f8d7311a5) (w 0x201c4fb800308fe 0x604459866b0e5e 0xc7e3c588d5021e 0x1bb64708463156d))) (q (q (w 0x196428285d3076a 0x359c28a81db0a06 0x27ec4fb8295106e 0x19b440489dd100e) (w 0x76e08781811166 0x197c330848d0b81 0x238415a82550752 0x40409a813b02aa)) (q (w 0x30ac1da4155852a 0x36cc1dd887302aa 0x1e2c08081db089a 0x201c4fb8295063e) (w 0x22cc33688130e6a 0x76e472810f0302 0x194c32c8f950a29 0x19b44048a0513ba)))))) (q (q (q (q (q (w 0x21ca0edc1db021e 0x4046d981550776 0x1bb42e94155889a 0x145428186550a0a) (w 0x1e2c0ed83b502aa 0x27ec4fb8295063e 0x27744098735100e 0x604459866d1012)) (q (w 0x2af20aac8e5021e 0xbc15a41db8706 0x76c0aa8025804a 0x201c40989f70e6a) (w 0x22cc3c582950cda 0x15920aac10f0302 0x43a0c0c67f0d02 0x3f439d46599866))) (q (q (w 0xe1c05c86630752 0x5ec34188ed11a6 0x23940aa81010cb2 0x202207ec78b063e) (w 0x20dc0aac669103e 0x43a18fc10f11ae 0x1bc45b546598cd6 0x30cc11b8181173a)) (q (w 0x235c41b83d11e9e 0x42c08e811506ee 0x201c4fd89f70f16 0x23443358809140a) (w 0x114a376c10f01fa 0x3d3c743872f93de 0x235c3768c4917ca 0x2024502878b023a)))) (q (q (q (w 0x43c07e88d10cd6 0x204c51d8377072a 0x43c07e88d10cd6 0x2c5405f46ed8552) (w 0x23547dc86ff0182 0x1d443e89015078a 0x1b7457d868311a6 0x75409a90510b7e)) (q (w 0x2fec248817b07ee 0x8f437888e5157e 0x257c2b28235046e 0x20dc5f28f4f1d0e) (w 0x42c08e837711ae 0x46c449811510e6 0xddc3768395140a 0x201c4fb88090f16))) (q (q (w 0x19ac4098a3b13c2 0x16fe08780fd11a2 0x23442df831f1165 0x190a07ec8ed01fa) (w 0x182c2db85b5068a 0xd1639d83a8863f 0x170a2dac3891ecd 0x149a2dbc17b0c52)) (q (w 0x43408145bf8e4e 0x34ec4a483b50ec6 0x57440389f706fe 0x40e40986c902be) (w 0x5d409a8a03102d 0xce4093884682bb 0x1bb646f869a8dbb 0x27a408f823713d5))))) (q (q (q (q (w 0x145428b803101d2 0x149c37586f120a2 0x47e00190631b16 0x23442c5835b1165) (w 0xe7486183d08b17 0x162c5778395046e 0xfe41bf88d7106e 0x28ec20e847f021e)) (q (w 0x20244fb89dd0762 0xdfc33588071026 0x309c4498cfb07f2 0x2eea2c5c10f0dda) (w 0x23aa375c3bf0106 0x1dd4087858b0afe 0x107c02b458b821e 0x1dd681c82b68e4f))) (q (q (w 0xeca3c5c2091cd5 0x20de6c587d38802 0x26f414c83ff1e89 0x2b12459c9fb13ee) (w 0x325c3578f3d20fe 0x13cc534857a91af 0x28721afc0c106be 0x180a2bdc1f50802)) (q (w 0xfdc1f846038c0a 0x236e1468e01157e 0x28ec74f8fa11125 0x239485386591026) (w 0x318c47048df8d32 0x1f4408085ad1a86 0xe1c35f82b10752 0x429c0cc88df11a2)))) (q (q (q (w 0x196440489dd11ca 0x234c20e847f0d32 0x3f4475447f8b16 0x30ca23fc47f0b17) (w 0x7ec55346598d02 0xe8c09585b48fa3 0x11fc46a83bb0756 0x1524116817e8b6b)) (q (w 0x16d415888e491a7 0x11fc46a88731536 0x11f40f288128563 0x224c0f2c1110cd6) (w 0xac4376810f178a 0x2b452d42b18b16 0x15f444940ad8d4a 0x23441bb88e517c2))) (q (q (w 0x2b2087c10f0562 0x43c47540ad8a76 0xa842ef40fd81fa 0x361b3800c821f) (w 0xf841ed81d10d65 0xde425282d70d0a 0xac61ab8b2e83a3 0x8921b3c6ef16d5)) (q (w 0x2dd43354225842a 0x11fe2b489ca87c3 0x1454284850712bd 0x162e67d89208afb) (w 0x16d60fa82090b9d 0x1a164f4813f0a4d 0x10d421c84111569 0x1bb62f788b08d67))))))) (q (q (q (q (q (q (w 0x21ce1dd822d0869 0x224e36f82350d75 0x1acc571840f160d 0x20452d48d1878a) (w 0x2c140b48ac9010a 0x11142e040858d66 0x385432f838b1d02 0x1ace40c827d174a)) (q (w 0x21635980851cb1 0x2d62359caa712c5 0x1e0c29344a18942 0x1a545038c6e91ab) (w 0x238607b81b891bf 0xfb2472c20114b1 0x1a8448448e78826 0xc856867891d7))) (q (q (w 0x22cc3b545f78bee 0x2b9447548ed9f72 0xa4c51a48eb9212 0x21824decfb907fe) (w 0x416a475c8f711d6 0x1dac3b689f7140a 0x5600a88b49397 0x14da4edc00310e9)) (q (w 0x23f4570850f03ba 0x11d443a805b0f6e 0xc47841dd91d6 0x5ec249823293d7) (w 0x1cac4fb8c5c8467 0x23bc1bf82952132 0xada50ec9eb036a 0x8cc146846313fa)))) (q (q (q (w 0x44c0358a1d0816 0x10346b488ee8227 0x27ac4fec6a507ee 0x287608987ed13ee) (w 0x2874047c08f1009 0x2ccc2438463089a 0x13b408987f10f1a 0x44e480806b0552)) (q (w 0x44c45a887d1201 0x17bc4f5411393d6 0xecc1bf88ee943b 0x23a51ac3f7081a) (w 0x1bec45a408f90fa 0x2ade48089eb10fa 0x28fc51585a709b9 0x2af614a89f713f6))) (q (q (w 0x1fb40f98c670c85 0x11342288abd0e56 0x1e2432a8a488fdb 0xa543f684871b4a) (w 0x22d403584ed11e6 0x22401b80928cab 0x25c31084fd01ca 0x31f452d8411057e)) (q (w 0x19542708aaf086e 0xd7423a81510c56 0x2b7c33880fd0692 0x240443e88b506a2) (w 0x2adc44a8113067e 0x6f2044c6a113d6 0x198c44a8561155e 0x74127870905be))))) (q (q (q (q (w 0x1784270845516ae 0x5ec119808f0606 0x27ac480887d0096 0x1a92049cd9f11ee) (w 0x1d6c09d89eb146a 0x24c23189bf0f76 0x150447e8505143a 0x1452044c08911ee)) (q (w 0x2f7c45a40938a0a 0x23dc4f5890110fa 0x22429e88fd0a8e 0x27ac3db80148113) (w 0x240200ac08911d6 0x5604480150a26 0x77424b81e311f5 0x19cc33b83c7116a))) (q (q (w 0x38426186a102a2 0x224117801701c6 0x5447e86a514b6 0x11d476b411393d6) (w 0x77604488eb0ce6 0x42bc37d8b7b1129 0x95419f835101fa 0xa5403581f3056e)) (q (w 0x1cac4fb89fc8467 0x22d428988fb0466 0x7740f18677078e 0x23ac00a88fd0226) (w 0x24040a889eb0112 0x18ac68f8f44802b 0x27dc4fd85d50ba6 0x44e64185ae8113)))) (q (q (q (w 0x5443a8a291202 0x18341f18586802b 0x1f346ac868d0b1e 0x5448441dd9046) (w 0xb2c01d85f883c7 0xf1c1b4882d04f2 0x14f4339403b8be6 0x93e53486a88467)) (q (w 0x11ac24280c70b2d 0x13b437186ff0f02 0x1bfc3158eee857f 0x2f941fb84010d52) (w 0x108c2158d4f1e9e 0x2784502878f0d96 0x18544098809101e 0x78c28043e386aa))) (q (q (w 0x140661d90c8890b 0x18541aa899d0856 0x2784365880f0f1e 0xf8c48446559026) (w 0x23c424288f31076 0x19c6001903287c7 0x19123e6c0cf19c9 0x15cc45147ed8c2a)) (q (w 0x15bc16c45739a52 0x12c42bb42d98ae6 0x31443c45738956 0x27ae001887091d7) (w 0xfe43aa801f11bd 0x27f657c82a6803f 0x3a9250ec27901f9 0xc4424a3586f2)))))) (q (q (q (q (q (w 0x292623a86651432 0x25d6348868112e9 0x222252dca3b18b1 0x37144f34ab78006) (w 0x2b9630a8f2e9593 0x3f9c575d03b0755 0x2bbe1dd8aad153a 0x74009801b088d)) (q (w 0x9c613880fc960b 0x3f2543ca8701f9 0x15242cd4b079fee 0x2c9630a8dc8962b) (w 0xb6250fca1f0a25 0x39348394b2f8ad6 0x15a47da4b4d8276 0x17d413c8cb296af))) (q (q (w 0x12f4018872e84f3 0x1a546238d1b0cfe 0x1cbe5028be51866 0xc6e326831b0c85) (w 0x1d7455f831d07b1 0x1a6a201c40313ee 0x2c40f14b6596fe 0x31942e24b7b9c42)) (q (w 0x21fc1418c0d0be2 0x2e640f1891f0ca2 0x19945c98acd0d22 0x2c843b987cf13ba) (w 0x2aec07e86950c16 0x804215876d140a 0x2eee43c835b16ff 0x10043b6882103f9)))) (q (q (q (w 0x40f41ff8f1513aa 0x21ec2fb811b1d3e 0x2dea2fbc2011056 0x17dc2a088850a0a) (w 0x17dc5dd88708bef 0x59462345f790f2 0x1f24360816581fa 0x2dfc4a884ed06aa)) (q (w 0x17dc43f8bbb10e2 0x2a2407e45f790f2 0x2dee4a280fc9513 0x2dfe14383af16d9) (w 0x170c141c28301f9 0x3f6a5ddc60b0c2a 0x3efa5dfc5690ade 0x2efc34d4bc584fa))) (q (q (w 0x75e0eb891c977f 0xfdc2ce8ec50d4d 0xd545db89b303d2 0x203c3c7881313c2) (w 0xd2c2934be18cd6 0xff673983fd1102 0x3f22ccc4ed0b31 0x196c29148819526)) (q (w 0x1a6c78d85788a47 0x8c4350841a8cb7 0x366c0ef81b303e2 0xc1440084330872) (w 0x3e8434c8bbf0502 0x6ce1de89450cea 0x6cc54680d30f31 0x196c72c86a5128a))))) (q (q (q (q (w 0xef45df8ad116ca 0x124a0d9c88f048e 0x19d444781b30bde 0x166443f41b3877a) (w 0xe2c1c4880116fe 0x1a845a2817b0c56 0x2efc34c860b0bde 0x1a6c78d8fdb0ac2)) (q (w 0x22240d9888b111e 0x7c61a880fc8367 0x201c4fd89f717cd 0xe2478443058cda) (w 0x23a43278c328b33 0x25160d98799911a 0x21da546c1db1c1d 0x1cd439e8e952106))) (q (q (w 0xa54403881313ee 0x251443c83d50cd6 0x22024a2c2a90cca 0x304c06f4ad196ce) (w 0x2efc21a843316ca 0xaa41e98879111e 0xddc5af83f70cca 0x28ec4448ad110ee)) (q (w 0x251443a86691026 0x2bdc65f886e81bf 0x21dc06f8a2301fa 0x278451d888915a2) (w 0x21d41bb86691026 0x1e645018bbf128a 0x18f6502863c81bf 0x1e6684c8d0b1c05)))) (q (q (q (w 0x7a43368b731bb5 0x137451684371152 0x253c19f834906ba 0xed47a283f70b4e) (w 0x1e624a2c2950cae 0xed409d894515aa 0x21744a782951306 0x251650185a70cae)) (q (w 0x25146f08a5d1349 0x23a649988e90cae 0x422c0328d0b1579 0x204c4fd88b30e6a) (w 0x19ac1ad8295100e 0xcc24348e991d2 0x17c23382b509da 0xd242938abd0f06))) (q (q (w 0x4ec09c85a70f32 0x28fc2ea8065009e 0x1e444c18a2b2116 0x20444fb89fb0e6a) (w 0x23a433788071026 0x2352474c0df052a 0x1e6423381390692 0x175451585a700a6)) (q (w 0x27ec4c1908b147e 0x1e6614a806513ee 0x95455e802112b1 0x7cc2d180590692) (w 0x1e6451f84752132 0xaa4332880713f6 0xa5456a806511d2 0x280c515405981be)))))))) (q (q (q (q (q (q (q (w 0x1e6614a813b00c2 0x201c4fd908b00b1 0x16633580df0f32 0x2b8c10b89711ced) (w 0x37e1dd84350866 0x1a6c78d8c891f69 0xfe448d8217870e 0xfdc02c80df1266)) (q (w 0x201c4fb89fb1bae 0x1b3a06fc9a50cd6 0x12e43ba861b0ef6 0xadc322864b0196) (w 0x41c45444b99caa 0xd7421b8527043e 0x12e41fb833f0632 0x2b5402c8151149e))) (q (q (w 0x203c3c788131476 0x28ac0ea804f2116 0x375c14a8a3f0b4a 0x37c480868b13ee) (w 0x1b3e335880713f6 0x24cc511835b0971 0x1a2c06f89010d9e 0x28ec56a805902a2)) (q (w 0xa54407878f1026 0x27ec51f85a50cae 0x352206fc66b100e 0x37c4d18a3f0c9e) (w 0x37e335880713f6 0xa8c36c825519cd 0x187c0f886448d9f 0x1b6634c81f18c16)))) (q (q (q (w 0x37c407878f120e 0x2cf41d5477b8cd6 0x1b645d788028f33 0x1dec1dd8a9b155a) (w 0x37c407878f00b2 0x1b6449c477b8cd6 0x203c3c78c330ef6 0x201c4fd8a3f0c9e)) (q (w 0xaaa06fc0df0cd6 0xe5451184b90632 0x1abc34889e303b6 0x37c4f181db004a) (w 0x28ec56a805902a2 0x1e3c4048a051026 0x13c6eb908b101e 0x195c14a89f71456))) (q (q (w 0x28fc2d285a70c9e 0x37e335880713f6 0x5d4218805d0f8d 0x1e1c36a87748973) (w 0x3954325846709e6 0x16961308ae889e7 0x13ca348c0cb0b2d 0x1a441ac44f3869a)) (q (w 0x423d8d8486b3 0x1e1c2cb8b6b08ce 0x2bc35c86f30e46 0x2be14a83590c4a) (w 0xacc685871f04cd 0xa54057841f0b6a 0x76c4f440af87fe 0x1c9c685834716b2))))) (q (q (q (q (w 0x2dac0748b5a8d23 0x1a441ac86250de6 0xffc0ea804f052a 0xd6427980ae86b3) (w 0x278456a805902a2 0x1e3c40887cf1026 0x13c2ea908b101e 0x195c14a8a2b03aa)) (q (w 0x375c06f8a3f0b4e 0x19ac40389f713f6 0x27a46ef8526815f 0x14841ad8d0b056e) (w 0x37c1ff80af027a 0x375c02781d50b4e 0x28ac8458a3f0baa 0x20444fb89fb0f9e))) (q (q (w 0xa5456a866b100e 0x37e3688526815f 0x18650180611bad 0xd662328dd50ccd) (w 0xe544f182611519 0x37c3ba44f386ee 0x192c15b80cb08f6 0x37e02983ff06b6)) (q (w 0x27a401280291545 0x1cd41ae84df0ed2 0x19a440489dd1026 0x184c06587a08053) (w 0xa4322864b1a16 0x203c3c788130e6a 0xcc55140298cd2 0x32e4f48033804a)))) (q (q (q (w 0xadc1ae84df0ed2 0xd6409e8029056a 0x20244ee80af125e 0x14c51f85a72116) (w 0x280c51581d501be 0x1e3c40389fb0baa 0x19a44098735101e 0xa5402c815100c2)) (q (w 0x277409e80ca8053 0x28fc2d3908b1012 0x7541ae8527056a 0xd240308a031456) (w 0x14c4098735056e 0x19a440389fb0baa 0x278c13340cb852a 0x32c5b5800101d2))) (q (q (w 0xd2429386f30e42 0xadc1a8835d1312 0x169c32b8a3b056a 0x28ac0ea8053147e) (w 0x201c4fd85d51406 0x18433488130e6a 0x602c829502a2 0x1dd2065c35d1ec1)) (q (w 0x184c23d84f51e02 0x37e06586450c96 0x37c19f822d18fd 0x54405788130e6a) (w 0x203c3c785d500b2 0xa54334880713f6 0x6014800100c2 0xa64c88f630d31)))))) (q (q (q (q (q (w 0x8b419f8c7f00c1 0x24ca030c059015e 0x3f403089391526 0x186000835b06a2) (w 0x11ec3ba8f012181 0x1e3c2ea80cb0c96 0x19ac403880f13f6 0x1640a8829500c2)) (q (w 0x1aba030cad5015e 0x14c09e82ab0066 0x175451586570b4e 0x27ec4ee908b147e) (w 0x1640a888071012 0xa41a482b51406 0xa5403082b706a2 0x6334800115aa))) (q (q (w 0x1a6434d85691e15 0x5f4077817e8053 0x429f83048067 0xe52000c059015e) (w 0x14e1bb84f304b2 0x1b7a030c3f91275 0x2be28390510dea 0x2d7c1fb83eb0001)) (q (w 0x37e1bf880713ee 0x15fc35386091361 0x2d7c1fb80010c56 0x3a61bf880713ee) (w 0x174a077cd0b034d 0xada133c43f0886 0x31e46080c7019a 0x99c31f84ed01dd)))) (q (q (q (w 0xada066c29500ca 0xa540f481571a42 0x3bc066859681df 0x406f888f00c2) (w 0x20443e788130e6a 0xfdc5a983b51292 0x3a41bf89f716be 0x33614a880713f6)) (q (w 0x1f5c2ca868717d1 0x3be31685c90a42 0x308458881891a15 0xed44a487b101de) (w 0x27dc5af840516a6 0xa544fd826706fe 0x26e405780530c5a 0x1b3c06389090c5a))) (q (q (w 0x1cd451d8001033e 0x1cf440887cf1026 0xfdc5a983b51292 0x27ec13380e9080a) (w 0x2d7c03080cd02a2 0xa5440389f706fe 0x3a2c1218ada815f 0x12e41d581e904aa)) (q (w 0x1cd4080802503b6 0x2d4c40887cf1026 0xed409a8b5f07ee 0x99c074837f13ee) (w 0xeec14a880713f6 0x161c1f44025819a 0x1bcc37886250f7e 0x2ea4667851720a2))))) (q (q (q (q (w 0xeec53580fd004a 0x20244ee86fd1212 0xed44a488110f9e 0x544074840516a6) (w 0xdfc5af8061019a 0x201c4fb80af1162 0x200a012c0df052a 0x2bb407e40af9536)) (q (w 0x33618580fc818f 0x2afa06fc1d90e15 0x342074c325064e 0x34616082c30106) (w 0x3f2006c00d1611 0x130c27f40ef85c2 0x152c0abc0170b36 0x9f41c383a683b7))) (q (q (w 0x99e49880fc8487 0x76448e42ab938e 0x14fc2cd42c39256 0x1a0c83342e1845a) (w 0xc2e1dc8f12860b 0x1e0460c805f0d5d 0xe041c18469169a 0x1ec409d898d187e)) (q (w 0xc9640986c9100e 0x149a082c105181d 0xd3c1a089e91956 0x4264578825f1616) (w 0xa5403581f3146e 0x14940ec840683e7 0x195c1bf85d308ce 0xc9c3b287810006)))) (q (q (q (w 0x13741a789428683 0xc9c1a083b50272 0xa544c1825f0d5e 0x4ec233434f84ae) (w 0xd3c7a283b70ba6 0x97c12b86af0f02 0xd0212bc2951306 0x69c58583b51bb2)) (q (w 0xad40648d8700be 0x1ec400081f304ae 0x204c39a86c913f6 0x19ac40389f71306) (w 0x36243574001852a 0xed41c083411c9a 0x1f3202fc2951306 0x1ac60c8b8308d6))) (q (q (w 0x20443c888130d92 0x15b40ac40c98cda 0x2b605685d682b3 0x3f20d3c36d01f9) (w 0xa1407e41f386d6 0xa0614080fc850b 0x3f2137c26f01f9 0x187c07e427784ee)) (q (w 0xc4e18980fc8683 0x3f2186c30d01f9 0x188407e434f8c46 0x27e04f80fc86b3) (w 0x3f2187c30f01f9 0xbb417443118622 0xb9e17682e685d3 0x2821b5c2ed06e1))))))) (q (q (q (w 0xbb414540a185da 0xda61b480fc8517 0x3f2171c2e301f9 0xc0407e409b8136) (w 0xdb617686288603 0x3f2051c2ed0145 0xbec07e436586ca 0xc1e18380fc85f7)) (q (w 0x3f204ac09501f9 0x2a5c07e4097812e 0xe0654880fc86e3 0x3f21c1c9c301f9) (w 0xbb442543eb90a6 0xbf617e80fc880b 0x3f2203c74701f9 0x236407e44678e86))) (q (q (w 0x12e61768d1c88f7 0x3f226ecd6d01f9 0x2a0407e44df9bd2 0x13d61768e0089e7) (w 0x3f2290cac301f9 0xbb40cc416982d2 0x165617688288333 0x3f203ac07501f9)) (q (w 0x3be407e45a79646 0x174e79080fc8b93 0x3f22eacf7101f9 0x303407e45d79746) (w 0x4c609880fc8c13 0x30fcf3101f9 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,36573806369884033872240646),(1,532505),(5,14942159955973048942596),(6,106115422822553),(7,810742502202318995),(9,14631403653),(10,140204444123188),(11,118761215754336),(13,14631403667),(14,14631403683),(15,75264081618455487828156457),(17,15385615971956776812564),(18,1697923586884853801),(19,1535775305246121990),(20,1139516270451621952),(21,1044959369504800839),(22,9298023770802817933340),(25,7969822190145161552008),(26,15384913344988327419909),(29,75264081780622465057497190),(33,1144020420774961309),(35,547231461933678811951114969221),(37,136904567095398),(38,162738995732487),(41,6288309574190557956318565465522182),(42,45083533918237),(43,4464409339151407030278),(44,684613671196614697),(45,13423403111),(47,32704912984704561744783320906515814322268516040710),(48,139650862145595),(50,1333088032240377873),(54,812168457568843949980946464772),(55,9740205143287027277828),(56,76473745600603882857594944),(58,6789163018731337588780),(61,60755754320510517085569157),(63,995364245246312501),(66,77078356097875135692185769),(67,900812294115631236),(68,1860126840749342758),(70,11068393247788337758237),(71,9187509981886830616678),(72,7084252354572324438041),(73,22817726532),(74,79724056453164),(75,86321394720812),(77,86321126219820),(79,112710479093804),(80,918813498284212269),(81,918820095353978925),(83,14611532742962956566594),(85,968389382096076896),(86,8449577170192730734688),(87,76169447894174693158060156),(88,5503361053),(91,1657385140911210513),(92,1148524020402397338),(93,97318323159199),(94,869299194237984937),(95,11678236816),(98,1121501872479477824),(99,869297544768987180),(100,807173479383575858117976686609),(101,1657385138763472905),(102,792727003912568876),(104,5030602137980610115930767616057447),(111,170430678081567),(112,120960775757920),(116,170431751823407),(118,1860019083643396115),(119,102816082649132),(121,104466155217043),(123,14362566807),(125,124256760553619),(126,1409068),(129,513161761391522129892451115279446395912198),(130,153933305765896),(131,119997251088368065889673222),(135,574464933872088024874136838246),(137,136904566841446),(139,6899798442230055862412),(143,263428731564401873766070409333077412315464628483317766),(152,102815277228076),(153,9187541524126652276905),(155,110511187435616),(160,10256777031044749778962),(162,968384431072108646),(164,66524010545177),(165,86871620378770),(166,117657945956501),(167,117658348609682),(169,14362927207),(170,4612230990269740556294),(171,972887481413402720),(172,9335038892431711117460),(173,1261024940040331284),(174,455610297135174820404750958645),(176,1144040211783000221),(177,10805764245),(178,126039704204791030609715244),(180,869299194036559916),(183,125354526547989),(185,74960522115102357576745112),(188,534855083523274103454310801556),(189,15369789542),(192,1783494180170465346),(194,1148524020402397354),(196,262470491963644311155090112518),(203,869297544097849488),(204,120409073803309),(206,864790644794761260),(209,17047134377),(210,2535603288959463351064635644362758),(211,106114751537196),(213,8782464117575845374360839639957508),(214,124259243827347),(215,136901345747107),(217,1139516820744765464),(218,140203706032315),(219,124258908168355),(232,427412432615927460145371988204940930629636),(235,32040076422541273087885335),(237,9187379356604029861984),(238,8600051193833946176790099640467486),(241,16711581748),(242,66526963277849),(248,13577943179263451447337),(249,97318121644076),(251,8117436689976502100125),(252,4464548955136492544025),(254,7708107968794144530410048858595334),(257,75264081780617516919496806),(259,114912388055181),(266,88521357631584),(267,1139536062802518197),(268,95668317397088),(269,869299193835233376),(272,88521223381088),(274,95668317429856),(275,106113677893728),(276,7674714822310257369228),(277,65288783422201560281784416),(278,106113677860960),(279,106113677795424),(280,5940563246247708852321),(281,136904768675936),(285,1315079131691786244),(287,968384432145981542),(288,4612118411824532512793),(289,8449451060056510767252),(290,8560307172579944472678),(291,1148554807130677429),(293,115461070430371),(294,11476992167),(295,140203705983120),(296,837738258221244461),(299,32704912984707220200774890738261540871596589391878),(305,15168323635),(307,58336906516547439484641324),(308,1783634368037142573),(311,99516876611628),(312,125905155678252),(314,68727597391917),(315,92919806599212),(316,69218419633346648208646297),(320,99516876365868),(321,125906229436460),(322,125905155432492),(324,544964695325704217),(325,8412471993069535789101),(328,47832312782854),(331,1441187619047596071),(333,10847144907794660253730),(335,92919941062758),(336,96218610196582),(337,869294244891959449),(338,95668787273831),(339,95668720124007),(341,3914923525599695865930172131065862),(342,1062975417483559014),(343,99517145063468),(344,1657384043010170897),(349,455615435660289574526656888980),(350,767588112586946646435689562162),(351,32156693487789096421717031119398053039961886932998),(353,3568263527441137181737739875197353055163187206),(364,995415372738592796),(367,124259512238235),(368,990910128474759264),(369,102815814148140),(371,95668988559405),(372,102266259726381),(375,16040444007),(380,1121506821087109222),(381,97318255829036),(382,53198639584163748913782828),(383,864796144299262113),(384,130303604858924),(385,1044959371652808806),(386,68723436593181),(387,130304007315500),(388,1071984269830963302),(389,869297544567791764),(390,1062946280492531756),(391,1062946280492335148),(392,1062942981554798636),(393,1062946280089681964),(394,139650057347097),(397,202317387923503),(399,111229920192670001940709456),(402,933437620439634664603162714118),(404,102266461053090),(408,1071980969417031782),(412,9335038892430503157908),(414,869299193835266217),(416,139104127590444),(417,14610114067294798987270),(418,8449559144798098718866),(419,14611262511589399797766),(423,139104127393836),(428,130307497500716),(431,13577952158966056755217),(432,158471136067117589551607054342),(433,97318390276254),(434,106114751782956),(435,118486167690896417338097682),(436,106114751733804),(437,797232802831663149),(438,138554371571757),(440,7121258456904314716204),(448,69218419556781605782618156),(449,99516742271020),(450,8389353540),(462,1531393206217252869),(471,128108474212454),(488,163421384845592134983488684036),(492,1414164371814563866),(495,1414184712981143578),(496,4612230990269740589062),(497,864790092890669101),(500,193520556818449),(501,58336906543589930118029356),(510,14611262511589399945222),(513,1860019085254189082),(514,131403116462125),(515,995408229403279404),(516,17614096549201299390633528289851998214),(517,1121527164468248678),(523,1144013822027341973),(524,1121522215793533081),(525,139650796044433),(528,1144034165811069060),(541,89070240825411),(544,188022327369750),(546,108312768168068),(547,109412279795844),(548,116009349562500),(549,124805442584708),(553,1459208065542299652),(557,436896997308899359),(558,112163609419908),(559,9372067496265539092505),(560,208915598368813),(563,106114751643692),(564,179227241021511),(565,179227241136199),(566,118210990497894),(567,14362935495),(568,136904835670118),(569,128106594902118),(571,544988887534723145),(572,163421384845601143832010866692),(573,7121298989300558536748),(574,544988886997377049),(575,1139532214645293120),(578,25234407476),(581,8707908163813706735636),(582,1049456924771401831),(583,136904835407974),(584,128108473950310),(585,136904835899494),(586,544988883306356756),(587,131407277514854),(590,2693463350283608498201),(591,5756068764664751079452),(592,702645112874115122),(595,1824016129241743426),(596,66524010659865),(597,112710814679172),(599,106115691405456),(600,120407396073604),(601,89070240825351),(604,105556404969513),(605,8782521062515531727418118790938648),(607,202317387784239),(608,226503757905961),(610,6789217063570294145048),(611,15235047526),(614,563016477431930921),(617,309517653511915493798610935828),(618,10000244857),(619,60755311598650549368684640),(620,22064851788045168050208793),(621,386571736149927390751077813841637348081670),(622,1031425481885761580),(623,842274297536127020),(624,140203772993638),(625,9408857408767146664038),(626,1062977070777532518),(631,186927177818165),(633,9408960980014106673196),(634,11476983853),(635,114912724066400),(636,114912723607648),(637,114912455172192),(638,114912656949345),(639,114912656949392),(640,61146678487097079076730896824938987526),(645,106398090135932982180520005),(648,68723436593172),(649,136904567357542),(652,14631403698),(653,186926976614468),(656,9408960980014106746924),(657,36875853483470836132790322),(658,188022797295641),(659,1783450743219552262),(660,119997251088368065889583110),(661,119311173222599),(669,119311441666144),(670,136903762042976),(671,119311441272928),(675,136903761928288),(676,119310501748832),(677,136903761535072),(679,1117012018962432097),(680,977398780306587745),(681,7969961829224621981798),(683,1117012018022514785),(684,163421989087109479419942584324),(685,16711630906),(687,1270060728543592475),(690,1783483732595408962),(692,139103053766752),(693,121510732996704),(695,139103053652064),(696,121509793472608),(697,9298154397737503719521),(699,1135028616763637857),(700,995415378107793505),(701,544988885588246559),(702,841831266052489754869212692484),(703,8389599291),(706,20771378172080639769551527132409298950),(707,1576312102422495262),(708,1648378493627318318),(709,11807051216543113814064),(710,13577299087541930426401),(714,7121285483449814302765),(716,125906229420180),(717,120960775880800),(718,120960239009888),(719,815244451554738204),(720,990910679237263456),(722,544964694721593349),(723,104466155331628),(724,262474119589653374185372696580),(725,1031442525658071142),(727,1121522212572176486),(728,8707894634869326946406),(730,14462684238689358585862),(731,76170776163349484648300646),(735,1328587180855132166),(739,16040468583),(740,76774906955182486582362156),(741,1031448572972048517),(742,136903627710566),(743,1765436344710070278),(745,1067479020399255596),(746,1044961021389742124),(747,1031423832416747564),(748,1121526064956604518),(749,1062975419631042662),(750,1062975419899781222),(751,70125113998057619821215897),(752,8560307172579944448102),(753,9372067511658098139238),(754,136901547073638),(755,8449577170191053504614),(756,1062977070777794662),(757,8781695138458540515430),(758,8080435104440829116518),(759,17114341479),(763,616563357651526654593830461464),(764,9187509982984194261094),(765,1049464070926041191),(766,8449369985366539518054),(768,66524816064557),(769,1860047676180676658),(772,1031427131152957484),(780,208915598516269),(783,8449586169694599192620),(786,1805968741356404742),(787,125909316288644),(791,18444864046566870888793636277804122116),(793,8449514108801221181593),(794,1031433177661751398),(795,136904567234656),(796,5792962269311220727948),(797,102262970998904),(798,1032535084664100760854926172166),(800,17047437516),(810,7646777927651832565840267419254790),(812,8389599323),(813,139102851924065),(824,237708970688924122330475757574),(829,1121506820483260512),(830,136901345747046),(834,1764733057506782404837633412874244),(836,14757953772948514619450),(839,4612172441275964211226),(846,139102986543277),(853,842268249416818790),(854,1751958535203815490),(855,14499438098204019703812),(856,968389382095683686),(857,7896107250000125935648),(858,14794586003383372529668),(859,990879889489084549),(860,1841997538375368710),(861,15089733908562725355524),(862,240186362219948835941935947782),(863,1031423832416788613),(864,4612172460518827106333),(865,169882935656468),(866,3481897),(867,3449173),(868,3547417),(869,175926222905389),(872,3252489),(873,3318025),(875,8120606745),(877,1338770269389334223521617679613958),(878,76472638606801127431446681),(879,1837526928123854914),(880,1896082519909613618),(881,1769972933713297474),(882,93098061247583763824967714),(883,56497869158018439029684734008383143952),(884,3481929),(885,69218419579303452411723929),(886,106113341906972),(888,3252503),(890,3350807),(891,1477240606329217032),(893,436889298781052953),(895,262470491963644309505084358662),(896,8449410519962276364451),(897,767542773920580879481858818052),(900,53332152655897),(902,3514653),(903,3547421),(904,1860055372158091323),(908,3350817),(909,3481959),(910,163423802844805316831514509316),(912,3252517),(919,1878069772210995266),(920,463906499304169508),(922,3547433),(924,69217792367483099657945190),(925,1031440325292630162),(926,1396172513696243753),(927,3481901),(928,3547437),(932,563017027187785757),(935,18278852516533342874463074383915425798),(936,104466155282579),(938,56629211389993),(941,3547447),(942,3383611),(943,3416379),(944,869294245495906437),(945,237703832053155936910962720774),(947,19345137664821423367127046),(954,732940295017587030204640067600),(955,3219781),(958,3252549),(959,7969822190145161560087),(961,3252551),(962,2875719),(965,193520556580881),(966,3449161),(967,3481969),(968,3514697),(970,237698391407338813264566026246),(971,68723033710612),(972,9371774751292697886873),(973,56523960490981510894952476),(974,3514711),(975,6490633545776634918179284158119942),(979,7933005282983690838118),(980,563017030879035460),(982,563009332552376345),(984,3383639),(986,19948788832312304915841028),(987,463918595274252313),(988,7707625161601091249870353375412230),(990,6287710403050372086551845613469700),(992,170434436177958),(993,900808995714924616),(999,3514721),(1000,544988886124961817),(1001,1396151621968453654),(1002,972895730502123622),(1003,1860053722890649650),(1004,130307430506668),(1005,756693807639068712),(1006,139648849559684),(1008,125355198398596),(1011,729668911339962396),(1014,1657393389731446829),(1017,1067479020399337619),(1018,810737003167514676),(1019,3984933609221654970397),(1021,563017030207946802),(1022,864780198695960640),(1023,1116981777828708472),(1024,729666712316706840),(1025,1134996176338190460),(1026,1121522214451314790),(1029,28682973269609710580374689862505882422717125361670),(1030,986391133604241540),(1034,995415926722871428),(1035,170428463489046),(1036,106115020169379),(1038,136904834859048),(1039,15385147543714628182022),(1046,1031432078418583654),(1048,434195),(1050,9187509965941898420326),(1051,12987903997106685624351),(1052,1071982616738316390),(1054,9187509982986476257382),(1055,1121522215726424217),(1056,99517815881786),(1058,60755311598652749063069798),(1059,120409074065540),(1060,9335083936124767674470),(1063,9187509990683191869542),(1064,9187509965941025841255),(1067,1031432078150107238),(1068,1031423831812808851),(1069,1139536611417333862),(1071,28683330110116605952551014175987435084999932559364),(1072,136903694819430),(1074,1139538264443166822),(1076,60755311598653848641806438),(1078,1148522371134931047),(1081,869299193835102304),(1086,136904567169193),(1088,16980418604),(1089,20737662996),(1091,1391672765245423664),(1097,403600492662010000414735384580),(1102,2548021),(1104,8560307181928007909478),(1105,119860458913820),(1107,14610114065644726231046),(1109,1711554783767003156),(1113,227056063881263),(1118,34088417411092),(1120,158470228893074475671022075910),(1121,119860459012136),(1123,2695289),(1128,140200685936793),(1129,60755643707594021924831328),(1131,118789506950252411580858374),(1133,11437823593399448715317),(1134,15089873537195483340806),(1135,563009331411796009),(1136,7895927125809864802444),(1137,972895731106521190),(1138,4612172460517820334109),(1139,1148520721263485098),(1141,1121501872478748696),(1142,6912745519),(1146,8560320684479412084900),(1148,6287762398648417132700525083623428),(1149,119860459110452),(1151,4464472393944773500953),(1153,17046896705),(1159,864793391426117696),(1161,1139536613565079654),(1162,1261061227816394777),(1164,1044961022464073892),(1167,12483231802),(1171,164712783817983090487314029104781238353926),(1174,119860459208768),(1178,20670881845),(1183,415961757322706005379592093700),(1184,169335864074260),(1188,170428262113321),(1189,1121506821087338598),(1190,22065331362853739311546377),(1192,1585320400047841309),(1194,175926222905376),(1196,8560320698774136848516),(1198,1062975417752035430),(1199,262470491963644302907209203716),(1200,136901546942560),(1202,106115220512801),(1207,136903627571296),(1208,131403519107230),(1209,1121514517668733024),(1210,1837677563565588525),(1211,130300517499001),(1212,7708107968794513469805570184945670),(1213,4612172460518357344285),(1214,29016544167688114276597769),(1215,136354073247864),(1216,237704134395291305010513772550),(1218,16040583271),(1219,1121502422235496612),(1222,933433086414381757138613772294),(1226,63144577091458477837188633433221414916),(1227,435577547887050109217807182445045920972806),(1228,299610506125025702532541022232),(1229,37783396272289714637275142),(1230,13909408017818669260806),(1231,229251731456020),(1235,9150332724075624579144),(1236,140204444524728),(1237,729666712316706881),(1241,175926223028269),(1242,175926223003693),(1243,1585320401255981088),(1244,193520556679200),(1245,12618969115633971109919),(1246,68723839197225),(1247,1540278906820018201),(1248,767592950393374635976809037877),(1250,1441205211434975261),(1251,37783396272289715241459718),(1252,3416373),(1253,1445724206775386153),(1254,544988885588221981),(1255,139101106339868),(1256,68727665008748),(1257,208915598770235),(1258,3449141),(1259,136901345615968),(1260,105565935583377),(1261,98966247579700),(1262,3416405),(1263,170434436251698),(1264,3547457),(1265,20669964308),(1266,120410953269398),(1267,169328750534692),(1268,14647012050793696116740),(1269,92369177813032),(1270,47832715665428),(1271,1463728159052103746),(1272,207262304395309),(1273,66524816064544),(1274,1026915284316102803),(1275,3383607),(1276,2629943),(1277,3383655),(1278,574459795310156353696095600743),(1279,124259512311955),(1280,29319144665567884027920409),(1282,3416445),(1283,3121473),(1284,76774168806161720109408281),(1285,29319144665570633075466265),(1286,47832312872980),(1287,17114292327),(1288,1121506820281802854),(1289,169328750534676),(1290,3514709),(1291,3121461),(1292,977365239832690760),(1293,1441205211434950685),(1294,125905424130092),(1295,1121522212571758688),(1296,1121523862913359968),(1297,1387137825644060713),(1298,16040419431),(1299,3763523139640452431888),(1300,2089063),(1301,13209264933140575862806),(1303,13577290080341199429677),(1304,20737196052),(1305,10330613559580208341014),(1306,47832715665437),(1308,69217792390001097794855014),(1309,3547445),(1310,9408681745840482754707),(1311,1612349146651181097),(1312,2072685),(1313,17114292368),(1314,4612230990270545764358),(1315,106114550341728),(1316,9187455947487729860673),(1317,16980336736),(1318,1585320401457127453),(1319,1333094629780037670),(1320,68726725148720),(1321,228702781046816),(1322,4612122907727376916505),(1323,8744788135112649056320),(1324,563009331411681312),(1325,238047824551977),(1326,2089023),(1327,125908175700131),(1328,17114185831),(1329,13577952160615324262448),(1330,9408708773486634737760),(1331,7464194160325719286939221154316294),(1332,140200551866512),(1333,1144015472569983129),(1334,9187509974188436955232),(1335,70125667436400930001584260),(1336,4464598507928680767529),(1337,139654688219289),(1338,833265447134494760),(1339,22818627666),(1340,1026909235994951744),(1341,1121522214787023001),(1342,97867407704196),(1343,1062975417147826278),(1345,1121514518205628585),(1346,833258850064269364),(1347,8707894637618642337836),(1348,139103590645804),(1349,8120885316),(1351,1071980962973802535),(1354,1697996705884545053),(1356,2793593),(1357,106115020038291),(1358,101167217713299),(1359,1121506820483260569),(1360,139104060285024),(1361,186922815750164),(1362,31133308234820811571667012),(1363,66526963638304),(1364,1121506820281933977),(1365,17114341563),(1366,125906430894243),(1367,106114550341789),(1368,101167217844387),(1369,8120729620),(1370,106114751733918),(1371,15302066241),(1372,118761014427744),(1373,25502392365),(1375,170428463489062),(1376,187470289600532),(1378,169328347742228),(1379,66524413337620),(1380,68723436593188),(1381,463906499706855465),(1382,25502392379),(1383,66524815949856),(1385,1441187618846277664),(1387,66525956964372),(1388,1414197357566189594),(1390,4464409339151205703686),(1391,1148524020201029789),(1392,1121514518809722976),(1393,106114550341785),(1394,68723033874468),(1395,1017916332472443042),(1397,74961850253654614978216056),(1399,9150616490989625483384),(1401,1031430430090764457),(1402,391842307995107357),(1404,8560118009301034098824),(1405,95668317429913),(1406,1139529463517880416),(1407,32644576126734451198951449),(1408,3800322045599096840228),(1409,136902687924377),(1410,14631403719),(1411,1139536614504243244),(1414,1657393387718156329),(1415,1144051206966386752),(1417,136903694753973),(1418,990902429678772320),(1419,186921875873797),(1420,544994933908971565),(1421,1144003376331301013),(1422,16980344941),(1423,136903694753945),(1424,25502392371),(1426,4612235486722341052452),(1427,188022797295638),(1428,126041880452160737409081350),(1429,68727597342740),(1430,981887535050760355),(1431,995381837633945628),(1432,76773873797883526528909318),(1433,12101501001654193168409),(1434,3121463),(1435,66524816039968),(1436,9371801776188862734468),(1437,76770700660638330011238416),(1439,102816686710948),(1440,869297544567750809),(1441,8707908163813707972808),(1442,125908175700070),(1443,10330361344806667599889),(1444,81921736876082),(1445,66524010659876),(1447,170978420703280),(1448,7121285483450619732125),(1449,20804157447),(1450,563009331411771440),(1451,1139536064883032160),(1452,66524010659860),(1453,8120606740),(1454,68723839295533),(1456,1144053408405749856),(1457,1477234008990990344),(1458,139098758250520),(1460,12101501001654193037329),(1461,93702007797175801845317650),(1462,8560320698774203957381),(1463,1441187619047579689),(1464,3514649),(1466,13909408017817864085510),(1467,4464440851152175808532),(1468,12483649703),(1469,101167217795116),(1470,136902151053414),(1471,8449626709787826757734),(1472,62870636617056572025176197),(1473,10330505466592283009044),(1474,136904567357641),(1475,22818627733),(1476,84628386370166254490329113),(1477,136903627571353),(1478,136903627645081),(1479,1139547610291576934),(1480,175926222856224),(1481,3578961113415846068253),(1482,841875396936711509120736469113),(1483,60755311598650549368701024),(1484,193520556646432),(1485,3800322045598761295880),(1486,3991973601328988202465252016508808760349736964),(1487,10330613570576129957913),(1488,8338788606713825362083),(1490,1031430429688086697),(1491,1139531116207931488),(1492,8120885268),(1493,136904768495797),(1494,544988885588246557),(1496,463906499304202281),(1497,1139541013222342803),(1498,1139547059998621792),(1499,66524815925280),(1500,207261901692953),(1501,8449626707039047622765),(1502,3579060203603771170845),(1503,139098422247448),(1504,13208332681419566948390),(1505,9187509997279993208996),(1506,70126147164360480325542057),(1507,77078208510424383530377257),(1508,1333090231464960005),(1509,170437120507926),(1510,436884901539946525),(1511,1148554807667499161),(1512,119998432769859893124636678),(1513,4427100837001411015790459370900593769846013958),(1514,1477234008990973960),(1515,1333122117772058632),(1516,815249400700018821),(1517,20669964324),(1518,22818021396),(1519,9187509920855679639577),(1520,77077138112819977072943149),(1521,2251510887994791519974630409420804),(1522,25502392411),(1525,101167217746067),(1526,869297544366342288),(1527,1261037034869563400),(1528,66524815892512),(1529,68727664689172),(1530,70126146975193350909665413),(1531,139650460000377),(1532,66524816039981),(1533,170427859386390),(1534,66526762426438),(1535,102816485245076),(1537,869294245227561108),(1538,8120606749),(1539,8389042201),(1540,45083533918228),(1541,1121495824360308884),(1548,1261055726097432584),(1549,87045020434203659607384080),(1550,14351864145614343290884),(1551,855786745484271773),(1553,16980410413),(1554,68724845813801),(1555,1441205211435065373),(1558,2695449),(1561,8389607545),(1562,8120606756),(1563,170434436153382),(1565,1657384043010400304),(1566,9297974263098257735804),(1567,188022327394326),(1568,8389599340),(1569,8389599277),(1570,22818021444),(1571,27985420356),(1572,25301065796),(1573,62870636635070971071570060),(1574,10000212021),(1575,8389353492),(1578,66524010618921),(1580,169328347815977),(1581,1026913077574344741),(1583,995415928669397190),(1584,136904768676041),(1585,22817726484),(1588,15905824889),(1589,118761685459091),(1591,175926223028265),(1592,169328347856921),(1594,16020112000496532172603412),(1595,9150400301162933714972),(1597,1135028616763637789),(1601,136904566972569),(1603,1481701871268823048),(1607,1396172513494868009),(1609,17113669695),(1610,9335119980317432512564),(1611,22817447955),(1612,463906499908247593),(1613,10920801280799883427865),(1614,10330613552982870097937),(1616,136904567349449),(1618,1657385142521765905),(1619,20737351700),(1620,1657368647565705263),(1622,972895730300870809),(1623,1477290084553793604),(1624,202326179414064),(1628,8560320698774204096645),(1631,1441205211434917917),(1632,9335083949869669654697),(1634,436889300391821344),(1636,2398315447853504561184),(1638,8389042196),(1639,22817759252),(1640,228704928735264),(1641,810733155279609988),(1642,1121522215726686392),(1643,169328750534681),(1644,1657384043010138129),(1645,227057338966066),(1647,828761848849571973),(1654,162730875363336),(1658,3448953),(1660,1787970838340345860),(1661,175926223003696),(1665,1837529677976879150),(1666,9150652539580336504876),(1668,9187383869000824160409),(1671,9335038892430503157900),(1672,1333156202632519718),(1673,193520556285969),(1675,981896881436475563),(1677,27985420308),(1680,106115624075313),(1682,10330361344806667583505),(1684,138553096503420),(1686,1396148323433570326),(1687,1333156202632519688),(1689,8449514104402369257605),(1693,170428261982233),(1695,1333091881000968227),(1696,8052849493102017217186781439606790),(1699,22818234455),(1704,2785347),(1708,208915598884941),(1711,1261061224058265608),(1715,22817759300),(1721,25301065787),(1722,402905289620160521229942052066356835172356),(1724,89467631815305588562509832),(1725,68727597793339),(1726,10330325317109160247304),(1727,111234678898645480428142638),(1728,96725650673923516201844767),(1731,1333126515751460900),(1733,193520556302359),(1740,25569034260),(1741,124259512262803),(1745,1585320400517275665),(1746,369339154808995848),(1747,193520556253201),(1748,1116992225403764856),(1749,563017030878920724),(1753,1031425481885515820),(1755,532377692804023235321168855186),(1759,9150400302811999830056),(1763,68723436593177),(1765,101167217672339),(1767,233653469315120),(1768,68727664730132),(1772,1769950940862922756),(1773,10330361346456203501573),(1774,117659757953175),(1779,9298280537558255640601),(1783,10330568534579856220180),(1784,140197934325906),(1785,188022327394329),(1786,186922815430681),(1788,202317387407369),(1790,1135044010932404264),(1795,176478999117872),(1797,9371977414926337777810),(1798,14757782585029880373266),(1801,175928370536479),(1802,1031430429688012948),(1804,119860459159610),(1818,34088417435670),(1820,3578997148810740105245),(1822,10920801279150615986201),(1824,55616491376532992417751176),(1828,7969822189595405746312),(1831,27985109012),(1834,1657385142522028080),(1835,16980484301),(1837,136904567234713),(1838,27984830484),(1840,5838905369),(1841,33249260510078235318992964),(1844,10920711208807604494344),(1848,175934678769712),(1849,175928370536465),(1850,175926222757905),(1853,139650326241433),(1856,8560320675682312167557),(1859,25502392427),(1861,544961945942671396),(1863,1441205211434917905),(1868,125909316518055),(1869,136904768299161),(1871,20669964317),(1872,29058572317),(1873,66526292385821),(1874,47832312987677),(1875,119860459159732),(1879,8389599252),(1880,9335169524312118607992),(1886,12101528036447238037572),(1887,1387137825308483604),(1889,1026920231715643420),(1895,982944340424173133789904551940),(1896,4612172460518357049369),(1897,5903665253400882323589),(1901,4612235516961393713177),(1903,36875853451942889156657174),(1904,112163609419925),(1907,118761685827763),(1909,2892085),(1911,1657385143259897873),(1913,815249400431583365),(1917,119988322805682997972582406),(1918,986392784549593245),(1921,229256563884052),(1923,10330613552982870114321),(1928,68727597793300),(1929,102816686710932),(1930,229256563433492),(1931,12101501001654193168401),(1933,2072781),(1938,828761848245592197),(1942,810740296265924657),(1945,66524816064553),(1946,66524816064560),(1947,544971293200916521),(1949,1116976278525091861),(1950,14500672094948353548294),(1953,33617838315918250388961896446625560789032332476420),(1955,1540340479806816281),(1956,12618707971184530522137),(1959,25502392397),(1961,1139531116677914781),(1963,1540287703718486089),(1966,864790645600100416),(1967,7121298991500185804953),(1974,139654957080733),(1978,56220954281838906400981132),(1979,17047724189),(1981,139654957080672),(1986,1477288985042165768),(1987,9335119975916029411356),(1988,1144053408404865052),(1990,119860459274312),(1993,1139547061005254684),(1996,139103590523037),(1998,99143944944950097314652228),(2000,16980336797),(2001,14648101939498054918150),(2003,13577299087540454170665),(2008,139102852169908),(2010,15302607052),(2012,21475369007),(2013,175938973737005),(2014,1121495824360177708),(2017,66526292189209),(2018,9150616477794412150904),(2023,68724845838381),(2024,13577952109486422876208),(2025,139103053258885),(2028,1139532214645030940),(2029,119860458881048),(2030,9334975827192111595665),(2032,1531325040523771986),(2033,69218567076679453313663109),(2034,9297888682611179692156),(2035,9150400301163202388088),(2036,56523960545025250742829084),(2038,4464548950738714566685),(2039,22952984583),(2044,186922815627293),(2045,1441187617906696224),(2047,7084364964907732607040),(2048,69218087537911223741988928),(2052,9297974253752610160668),(2057,1116958681775538200),(2058,55617007930405251917725829),(2060,7084364968756828586048),(2065,14363025563),(2068,1031423831544315944),(2070,124258908332213),(2071,139103859155109),(2073,237708969987889299084955287558),(2074,20804255751),(2075,17046937724),(2077,9150616484391481917560),(2078,292768064196575261),(2080,1121499123700441241),(2081,74960300713624030427840540),(2083,1121495824964198548),(2084,1121495824964231321),(2085,842274297536028825),(2086,136903694655641),(2087,8043622687135627444370),(2088,1252046328155013143),(2090,614089594669226564500239564920),(2092,27649876090),(2094,983017480915911197966488092676),(2109,136903627710648),(2110,13423386765),(2115,455616644327805224825039159324),(2118,74960190033175534646796408),(2119,9297974257601974780028),(2121,1017933924859789482),(2126,544750141209182833666945351724),(2129,10847144907794861588519),(2132,130307430383661),(2135,8744788135111843749940),(2138,188026622500934),(2140,9297974253752878801020),(2142,118788399055734678080241668),(2144,111233572112012157292773392),(2145,20669964307),(2146,55617081717386495296479377),(2147,1031427131354554541),(2149,169328347815941),(2150,6789217052031327764520),(2156,1144051209113960601),(2158,90673532134729138473115660),(2162,563009332887920665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f2310cd3301f9 0x431c07e4623a11a 0x18fe42d80fc8c53 0x3f232bc7f301f9) (w 0xbb44fa469194ae 0x4ce09980fc8d9f 0x3f2023c04701f9 0x5cc07e46d59982)) (q (w 0x1b6642480fc82e7 0x3f2355c6ab01f9 0x20b407e45b18b62 0x1bf64ae80fc8de7) (w 0x3f2007c2ed001d 0xd8c07e433d867a 0x1c2e59680fc86c7 0x3f238fc76101f9))) (q (q (w 0x2f6407e472799be 0x7de0fb80fc8e87 0x3f205dc2ed0175 0x1a7407e474794d6) (w 0x1d8651e80fc8d3b 0x3f2021c04301f9 0xbb42db476594ca 0x1da617688da8b6f)) (q (w 0x3f2176c2ed0fb1 0xec07e477ba15e 0x9e613c80fc8077 0x3f2014c02901f9) (w 0x14b46db40fd9ebe 0x5360a681630a5e 0x1a642bc89a905d9 0x16f2296c69b1e36)))) (q (q (q (w 0xb8c827452f8ba6 0x175c02d8ee68ba7 0x240c58747818a26 0x152c48147a18786) (w 0x2f7c4d247c78cee 0x25cc2a58993111e 0x24ec467896d0cee 0x1f1e3d087c70346)) (q (w 0x1e843e385470ced 0x22346f390088f43 0xef43b284f28f8f 0x2adc49947658f42) (w 0xccc19680cc8f9b 0xcbc19a80cc865b 0x1792196c32d0d46 0xbac06683730b8e))) (q (q (w 0x2dec35286a113b2 0x4bc01e832d070e 0x152c3b2819d0716 0x1e841d183ab0cee) (w 0x2efc0018028807b 0xcb614187cc8053 0x1d9433b854b007a 0xfdc4e58c6e807b)) (q (w 0x1d5448f838710da 0x1e8433288890a26 0xf04438876510f2 0xcce01e83c3111a) (w 0x21b404483f70981 0xa543aa891f070e 0x1e843328a1f08ca 0xf04438876510f2))))) (q (q (q (q (w 0x1f3401e83c310fe 0xccc29e8547110a 0x22601e83c30eca 0xf041e18a1f0f99) (w 0x37c2199c765007a 0x16c570853701ea 0xf41e18b850f02 0xf0c3e6853d0f42)) (q (w 0x3d601e87650666 0x24a42a38b850f99 0xccc07a892f0f6e 0x1d9404480031172) (w 0xa401e83c30782 0xa63b2803d0786 0xf600d80131355 0x2db2044c0911271))) (q (q (w 0x279449740918be2 0x170c02d87b70d22 0x77207ac929100a 0x1e2437489f71a76) (w 0x369424385070a0a 0x26c31c80f5089a 0x24943418a551132 0x244494806b09da)) (q (w 0x3d4440893881eb 0x247c06283c11172 0x1ff432f866517fe 0x23ac1c183a90716) (w 0x3141d587cd0052 0x10a207ac0c5065a 0x2a7486641dd9c0e 0xcb67de88710786)))) (q (q (q (w 0xcce14182af1191 0xcd644685f710dd 0xcb607a80030659 0x3d4001801f1119) (w 0x19945ff891f065a 0x7e3e682831102 0x29ec48f87550405 0xaa433280f50c12)) (q (w 0x3d600f83c3065a 0xe0c54e87270fc1 0x7c1e180f5065b 0xe941c587e0803f) (w 0xef41d582811b66 0x1f8200fc01f0706 0xe941c583831b66 0x200a07ac3ab0502))) (q (q (w 0xdce00f812316f6 0x1f244b189511149 0x259a1d1cd1b1ba2 0x41342a68d1b19a2) (w 0x10a610080031112 0x29ec30f863b0745 0xcd41e18b8b209a 0x7c0ce81010852)) (q (w 0x1a2c01486650006 0x2cfc31d8bf28747 0x1f9c452826f0a0a 0xf0c09581231716) (w 0xc00f810110de 0x7c0ce83a30cca 0x21c41ad81dc84df 0x18ac19d82ef0cfa)))))) (q (q (q (q (q (w 0x182c35286a114ba 0x21bc44686990402 0xc00f819d1206 0x15e20eec26f0052) (w 0x2dec78d869b0962 0x48c09583c30052 0xf0c0958373003e 0x7c0ce826f03ba)) (q (w 0x774440893283bb 0x6740ee88eb0112 0x2792044c01f0052 0x68a0cec6a1092e) (w 0x262a0eec0890a42 0x41ec2f88ec30e12 0x1374330848c84df 0x9bc2a881630bf6))) (q (q (w 0x2dec33a81dd09e6 0x2241de8677003e 0x268a0eec02902a2 0x3b0c0cf8a550cb6) (w 0x774249819d12ce 0x247c0b1826f0aa2 0xa433284f3048e 0x19dc0a88b7b003e)) (q (w 0x58e04483bd0cea 0x17c43e38a09123d 0x269445888810c52 0x199433a8163082e) (w 0xef45bd801f0052 0x1f820b1c1510112 0x137414088890246 0xef45bd801f130e)))) (q (q (q (w 0x1f720cec1630112 0x2dec095816d09e6 0x67433b801f0716 0x15420b6c089077a) (w 0x5342f8804b091a 0x19dc33a816d1112 0xa40ce86610716 0x58c04483bd003e)) (q (w 0xec408f83b2803f 0x2261a085c28053 0x25dc2e141638506 0x336c3d28d5082db) (w 0x14240848516833b 0xdfc6c58d2c8213 0x9be23f869a83bb 0x222201ec01d0079))) (q (q (w 0xb22140c98b1cc2 0xa4443842ef93fa 0x3f6a19dc833118a 0x21fa1b9c9190ad6) (w 0xc44643a38006 0x28ec4cb89e68853 0x1444413810b13c2 0x3bec1a3447f959a)) (q (w 0x109408e885e8983 0xfe45ed8ccd0846 0x206c3ae868306f2 0x325c4138a3b13c2) (w 0x137656688210d8e 0x13ce1bc86830ff5 0x1b2c284c8dd12e9 0x4fc3e945219ff6))))) (q (q (q (q (w 0x17de08a89ec8b8f 0x25b22fdc56905b1 0xfba30fc8cf0f6e 0x10c49146299796) (w 0x1a4604f81c28c73 0x22640018e9b10dd 0x3f3a374c5f310fa 0x1ba4454470986aa)) (q (w 0x1d9600188988dd3 0x1e0650f8a0b1101 0x1ba41c985ef0799 0xef43b243cd9162) (w 0x22c443783cd002a 0x22940138aa2802b 0x20f40478ca1089a 0x4540018899105e))) (q (q (w 0x371c2ad408f8dd2 0x227c3c08aab115e 0xc44c86e91122 0x329c4a043cd88c6) (w 0x328424488a5100a 0x78c08a808f079a 0x144c0018899077a 0x22a400a88b110de)) (q (w 0x1a2c2fd869a802b 0x152c5e388a8811f 0xf0c0f186e91122 0x541e488991162) (w 0x3264649874e879b 0x227c2d782950e62 0x226c41788a91cb6 0xf0c0f186e91122)))) (q (q (q (w 0x541e488991162 0x2ec44404015879a 0x3a3c5e98346879b 0x1d4c39687c9106e) (w 0xddc1ad881f0eda 0x17be27687088b5f 0x28a400a804b1151 0xee459f40159162)) (q (w 0xcde19b82a68dd3 0x1e6a384c40d0869 0x1a0c68d88970202 0x22b43358c331012) (w 0x2f045b5474f802a 0x27ec4af86f1046e 0x2d2c397818113ee 0x2024329864f0d02))) (q (q (w 0x184c306811d100e 0x2cac418866b1866 0x226c417874f112a 0x22b437688990006) (w 0x3bec4cc464f802a 0x193c620468186b6 0x2d2a327c015115a 0x22ba3a7c25906f6)) (q (w 0x2f823b2c64f0bf6 0x22043b286970c16 0x226432788af1162 0x22a400a88ad0dda) (w 0x13161df84c48ecb 0x2f6c49388811151 0x226c26288952186 0x193c457800310de))))))) (q (q (q (q (q (q (w 0x384c476882f1476 0x19bc40989e10eca 0x5445686ed1132 0x3ccc7e887748c9f) (w 0x22c4001829506b6 0x1b44407878f0e6a 0x23b44178e730a4e 0x204c4f087651c26)) (q (w 0x22b437688990cde 0xdfc0144781802a 0x1e04448864f07f2 0x27dc44d882f11da) (w 0x277440989e1100e 0x19bc40887cf1012 0x226400a88ad0eca 0x290c45840298dda))) (q (q (w 0x193c05a8a608c9f 0x3ee408f464f9162 0x27743e783b10766 0x202440889f713c2) (w 0xdfc33588071026 0x1a941fb88a30ad2 0x226c417869b1e36 0x22c444b8015115a)) (q (w 0x22541dc80848ddb 0x234445484a10922 0x5445680291122 0x7c4454408586fe) (w 0x214335880f0f1e 0x5445686a10c56 0x128634585fa810b 0x226445880850d31)))) (q (q (q (w 0xf6a042c8970dda 0x100c18e81870d0e 0xfe41d8829b0152 0x2a63ae89f706f2) (w 0x137c84380f10b29 0xc2c37483b91032 0x3c644883d7070e 0xddc00a849f1159)) (q (w 0x21444c80f1112a 0x22440428899001a 0xd2c2c68954801b 0x304315824e81e3) (w 0x100421585271dde 0x182c4d983551f72 0x95412d82ad13d2 0xe5486190cb1162))) (q (q (w 0x22541bb88a90c7e 0x34001886f098a 0xa444d882f1122 0x28ec4f0808507ae) (w 0x19bc407878f1026 0x2262006c015115a 0x158445141879556 0x2254816869b1e36)) (q (w 0x204c51d808518b2 0x3400a88ad0cde 0x22a4440802902f6 0x289c59988c0801b) (w 0x93e6c587b4810b 0xc2e095807702fd 0x1bfc21580cf0c95 0x8dc55f84010f72))))) (q (q (q (q (w 0x2f6c7dc86e50b12 0x27dc5ba802906ee 0x203c3c789e1100e 0x159425387e90e42) (w 0x28145f28e871e9e 0x204c51d882f1012 0x54456889b0cde 0x23721a5c00d115e)) (q (w 0x3bec34082b30646 0xd2c637835b1722 0x3d3c74385650dbe 0x1cd450290c317ca) (w 0x204c40489e11476 0x22b444d882f0cde 0x54400688af002a 0x3a1c29485648647))) (q (q (w 0xd2e8618be51e9e 0xf5e2bf8aab112d 0xc8c44c800d115e 0x2742191c015115a) (w 0x61a201c67f0c1a 0x28ec50988970006 0x21bc08a866f1026 0x22c400a88ad0646)) (q (w 0x8fc0a28a6e830f 0x22ba0a2c4730106 0x54456800d1886 0x541eb88ac8647) (w 0x22ba1ebc00d115e 0x22b4337800d1ae6 0x424c2e9400d802a 0x1afc09187e705c6)))) (q (q (q (w 0xe1c014817b0c12 0x225c4548187112a 0x2264001886f001a 0x3619188b107ae) (w 0xdb200ac36904f1 0x39cc37f40298996 0x9e61c48a5e830f 0xc32191c6b90f89)) (q (w 0x11345ea430d8c16 0x1e44657831e87af 0x1134407878f1022 0xc5c18c8abe863f) (w 0x269218cc0e90c8a 0x25cc768896d19aa 0x7c30a8df51326 0x29ec61d896c893f))) (q (q (w 0x2aec411878f134a 0x68c46783510c2a 0x16e43cc44c5803e 0x1a6432d82ed155a) (w 0x7c26289b10cea 0x5d2176c19f077a 0xe40dc8f7503c2 0x4124124828b007e)) (q (w 0x87c09482a302c2 0xbb40068beb2082 0xef400f81a313ae 0x340b089a483c3) (w 0x14e2151c9af077a 0x16cc2b081ad029a 0x3c6c34c85790aa2 0x12c02d86770d36)))))) (q (q (q (q (q (w 0x5361de86750be2 0x5344d886151da1 0x7c33a85f112da 0x26940cf83bd02a2) (w 0x127a0a6c2a3135e 0x7c55d88210d8e 0x40bc1d541ad877a 0xef40d689b10cea)) (q (w 0x26bc151814d134a 0x6b6481893a829b 0x187a0a6c151029a 0x19dc02589930a8e) (w 0x68c49d83bd12e6 0x5440a689a51206 0x804662414d935e 0x2b2c2ad904b0c9e))) (q (q (w 0x29ec4b685e313ae 0x233c1e1801f06a2 0x223c0f080c50346 0x5364d289af029a) (w 0x2d840f0c56f0d39 0xbb6113800c8547 0x1d1a24fcbf70299 0x7942b444c58776)) (q (w 0x3c6c7b68641001a 0x137e447814d0d36 0x382a192c3251325 0x14a64d283bb1536) (w 0x39ec26f458d89be 0x26941518a888b2b 0x22c12f82f08547 0x173c1f686af059a)))) (q (q (q (w 0x39d47dc83f70802 0x21ac7c4810916de 0x168212fc35b12b6 0x9cc1d4816b02e2) (w 0x190427381990fba 0x1a7c58e861d1632 0x1afc1518d3f04be 0xd6c67d8923070e)) (q (w 0x1d044f08595134a 0x20244ee88130e6a 0x163449d88cf0cd6 0x5ae0a684df0346) (w 0x341008ffb1101 0x27844d2869b1eda 0x24ec467866b1026 0x5ac0a681a30b1a))) (q (q (w 0x148426a860882d7 0x256c4358d731246 0x281440989e1134a 0x5ac4d8866f1012) (w 0x6660d188cf029a 0x25b403583d702d9 0x1a0c01287dd16fe 0x223c491865f0716)) (q (w 0x131430483830bae 0x20443c889a50506 0x5340d188cf0cde 0x66449d816b1362) (w 0x26c4621814c804b 0x53426a802502d6 0x18e2012c16b1362 0x256c435857f0002))))) (q (q (q (q (w 0x5ac4d881a3119e 0x2b41924001829a 0x26944ad886b08ea 0x68c46780250cde) (w 0x32410740ad829a 0x1aec35a87870e2e 0x2e0c0828139162e 0x2b44b6806b16ee)) (q (w 0x21ac20b82350002 0x277440986c912b6 0x34012866f1012 0x5340d188cf111e) (w 0x2ffc24f40c9883a 0xa0a09cc16b1362 0x25b409c82551c7a 0x1cd44d28001015a))) (q (q (w 0x233c0a6866f1026 0x34064888f0346 0x26c40218bf68003 0x2b2064c14d02d6) (w 0x326c159896d052a 0xd444918bff04aa 0x408080c908c2 0x28144098735035a)) (q (w 0x26c4006866f1012 0x68c467888f02d6 0x95425d4001829a 0x18245ff8ffb069a) (w 0x27844d28d731246 0x5ac4d8866f1026 0x40948151004a 0x5340d188cf001a)))) (q (q (q (w 0x24ec1dd8160804b 0x26940068001004a 0x269455d82828003 0x26c43378809140a) (w 0x1b9a012c14d02d6 0x356430680590c62 0x3c0c6928023199e 0x94088815b17ba)) (q (w 0x1b244d28529111e 0x202450289dd1026 0x233c0b589b10cde 0x8e000814d0346) (w 0x24ec0a68a950cdd 0x40b589b10046 0xd4412e808c8003 0x9608d8cce8047))) (q (q (w 0x25b202cc9c90c79 0x4484845f093a 0x2b62768c24811b 0x3261a886151875) (w 0x4e62b8856b0c81 0x5361bc86831649 0x1f3c7dc85b51731 0x204437189e10e5e)) (q (w 0x183432c88131012 0x56e620866b0c26 0x384c7438f4f1675 0x27845028e731f72) (w 0x19ac32c88131012 0x1854063892282c3 0x24ec1e28695159a 0x19ac4048a0502c2)))))))) (q (q (q (q (q (q (q (w 0x5ae709852682c3 0x5b60008e9f1211 0x1da45f68b512189 0x95449181950dba) (w 0x201c4fb8ac5158e 0x242433588131476 0x190410f83c50002 0x5844d889a51f32)) (q (w 0x57403b80a08333 0x2ad421883f70836 0x6f40e18339031e 0x3db432081990202) (w 0x87c1e280011212 0x5844d889a51f32 0x5844d889a51102 0x384c7dc89268143))) (q (q (w 0x24ec1ca90c30333 0x5b400688810142 0x26c41bb895b10d6 0x204c51d89e102c2) (w 0x448489a50cd6 0xddc0cc83948143 0x19ac4098a3b13c2 0x5b60508f7a82c3)) (q (w 0x1a6a0a2c5430289 0x4c4006416d82da 0x8841168b308333 0x26c4050895b10d6) (w 0x50c3ee41a382da 0xe04098817706c6 0x2dd408082bd0c42 0x2d644fb8923001a)))) (q (q (q (w 0x19a4403857f133a 0x24241bb895b10d6 0x68c0b689b10002 0x83e22b87a6835b) (w 0x234a0d6c1ad12d9 0x6b449d83c51692 0x2424050837712da 0x42c1e841ad8002)) (q (w 0x2fec20082370caa 0x4d4017893b0766 0x5fc0bb8395078a 0x204c08089f71476) (w 0x6b43348b59100e 0x5441bb895b10d6 0x5b44d880011212 0x35fa0d6c2a90346))) (q (q (w 0x2e743f48acf019e 0x8dc25387b90dfe 0x3a1c5f28f4f1f72 0x30d449d83d10b8e) (w 0x27ec4f08a050f1e 0x2dd408e810b13ee 0x204c404880f0556 0x2d644b68993100e)) (q (w 0x21ac2a4853f0cd6 0x2424050837712b6 0x68c0b689b10002 0xfdc59c40a18552) (w 0x2b7402b82351246 0x42c49d800d07a2 0x21ac1558b750236 0xe5401782a912b6))))) (q (q (q (q (w 0x2d6433488131476 0x1dc000890906ee 0x26c40d180a1035a 0xd2a050c9a502da) (w 0x2024502895b10d6 0x233c33588131476 0x33e00089090142 0x24240508c55119d)) (q (w 0x22044d840a18002 0x2864d280a1019e 0x1f9429385891949 0x45ad8908819f) (w 0x28408a888e82db 0x2860b680011212 0x5b61028df917dd 0x26ba0d1c53b1381))) (q (q (w 0xc49d80a110fa 0x97e0008314835b 0x26bc4d8808d1101 0x6b446787970142) (w 0x44848115134a 0x40da046c0031276 0x236046800d04be 0x264c7bb8ea50019)) (q (w 0x24241bb83c91716 0x6b605089af0002 0xd6c5c98f770019 0xddc33b83cb119e) (w 0x2844d780011212 0x26c40d6893b21b2 0x23444780a1135e 0x28453989ae835b)))) (q (q (q (w 0x27dc51d805284bf 0x2b340d2881b104e 0x80c49182950d06 0x256c43583c90086) (w 0x233c61289a508ea 0x333408d800d04be 0x4484808d111e 0x6b405089af09da)) (q (w 0x1db426087308087 0x10c49d881f0226 0x2694418825f119e 0x234447895b10d6) (w 0x26bc0d680011212 0x396c4d740438142 0x10c4b689a50142 0x7f2021c08d111e))) (q (q (w 0x1722029ce9f142e 0x248c0988b1b0272 0x108c32680610c2a 0x107443589812066) (w 0x1fbc447800d0442 0x108209cc76d1f72 0x5fc2b8856b00ee 0xf2c0988b1b0b92)) (q (w 0xd5403088cf1246 0x152c215842506b6 0x88420e80a1135e 0x10040e4881680c3) (w 0x1db43a980610272 0x340008909111e 0xf2c53689a480c3 0x256c435881f119e)))))) (q (q (q (q (q (w 0x2844d780011212 0x7b4200903c8273 0x1db40308fb900a6 0x223c4ad886b0272) (w 0x44848043011a 0x18458f893a80c3 0x2844d780430a96 0x44a030c08d111e)) (q (w 0x44848139879a 0xf2c46783c91276 0x2844d7854b0cee 0x10c03089b1134a) (w 0x25e2000c08d111e 0x3ee47a781fd0802 0x10aa021c76f1042 0x2d5c34d4061914e))) (q (q (w 0x206c1a5408d83c2 0x3fe44c840a18e8a 0x69608d89dd1a36 0x31a0d6c2210019) (w 0x185451740c78792 0x2c4a0f0c8cb003e 0x275c43841fd8a9a 0x286a12fc8cb0006)) (q (w 0x22e2151c81313c2 0x1a6446642f193d6 0xbc218ac60b0c2a 0x157420442f1877a) (w 0x1a3c1ed860303a6 0x13c4274837f0a4a 0x10d4322864d07ee 0x3456f8227067e)))) (q (q (q (w 0x21c445f85051db6 0x25cc2a58547118a 0x1a0c58988331176 0x1e3c40d87b10eba) (w 0x91c48f89d31046 0x7c18a86650002 0xe2c81488c883a7 0x30ea113c3ab074a)) (q (w 0x41ec45f8b9912ca 0x89c0808dd1118a 0x20943c787cf03a6 0x7c18a89d31046) (w 0x4123891f0d06 0x15a446141d38cca 0x14b47d088c2844f 0x3c6c34d8227048f))) (q (q (w 0x7c00081d3119a 0x7c78d824683a7 0x22e4332800104be 0x2f3c45f422783a6) (w 0x1a54411878f03c2 0x44388227119a 0x74c45c800304be 0x74e00f83150cca)) (q (w 0x74e0e983c305e1 0x7860e9841d07a9 0x23340e98c431195 0x1f6c0238690844f) (w 0x1d445578fe91186 0x10341c3819f1dfa 0x61407782e30172 0x2e66fa847c808f))))) (q (q (q (q (w 0x21c402381e50019 0x22da023c1d31196 0x20245028047159a 0x232c0f088b90cd6) (w 0x4466822703a6 0x24dc01688b8808f 0x7861f18906830b 0x294a113c21d1485)) (q (w 0x253c4d1835b103e 0x89c000424790ba 0x97e04e8fe2844f 0x9de1b182770199) (w 0xcbc178c6a30001 0xc963528000862b 0x1a9453483e51da5 0x89e09382270002))) (q (q (w 0x197c2dd84591685 0x3ee4861893e865f 0x209c12d89e11476 0x1a54572820903ea) (w 0xd54466861514b2 0x241c73488cc8413 0x72c47690328673 0x1e3c5a989b30c96)) (q (w 0x203c56789f713c2 0x19a41aa88071026 0xe060cf8b2e8697 0xf36478807f1271) (w 0x1ff40b0d0c302c1 0x204c51d800111a2 0x1fd4259843b0cd6 0xe34113838f070e)))) (q (q (q (w 0x111436a87e087af 0x1ff420680fc87c7 0x197c1f1880302b6 0xe3411384b30876) (w 0x3f600083d7071e 0x1fc4e381f705f9 0x348465841f7883a 0x1e3c000840d0d46)) (q (w 0x200c520866b101e 0x10ec259821f03ee 0xe3c1ba83870fea 0x1f820fbc38d044e) (w 0x22622282550112 0x474085857b0f69 0x200c04483991d16 0x10ec32f815b06be))) (q (q (w 0x203c3c7835b0966 0x19a44098a3b1446 0xe1c3fa81f70ffa 0xe3c07e87db06ea) (w 0x226000838d044e 0x42a207ec8810fc1 0x1a6407e8bb10226 0xe1c3fa84ab1006)) (q (w 0xe341c780890ffe 0x298c2d740fd844e 0x1db43f78c6f07ee 0x12cc21d8151103e) (w 0x1fd407e835b0002 0xe341c78227070e 0x87c1e4870881fb 0x320c3f0415b8002))))))) (q (q (q (q (q (q (w 0x56c3fe80fd0fb6 0xe3411380890ffe 0xb6434d4089871e 0x3f6258819f1006) (w 0x10ac50f897d17ad 0x1cb43f08fb918de 0xd6c07e881f0eda 0x25843fe83cb0fb6)) (q (w 0x1fd40cf815102b6 0x224259843b070e 0x56e1c7838d044e 0x19a4404881f01f9) (w 0xe1c3fa84b30876 0x89c044815b0ffe 0x1f0a0fbc38d071e 0x1bcc2e08f570bea))) (q (q (w 0x1bd411b87e116d6 0x95436f82c3132a 0x2f6c5f28f4f1d0e 0x278451d8a051f72) (w 0x47408589f70f62 0x201c40988090ffa 0x19ac4e382ab16b2 0xdd432f819f02a2)) (q (w 0x884259843b088a 0x56c3ff83870fea 0xe3c0fb87db0112 0xe3407e838d044e) (w 0x2260448227071e 0x3f6492884307c1 0x209a0adc1e31209 0x7de30a869514b6)))) (q (q (q (w 0xb72110c9c91651 0xbd412d860716ba 0x29477780c305ee 0x1db421587ef0c2a) (w 0x1cdc3a083550442 0x21ec41590c320ba 0x2aec4138a3b2196 0x89c25f8526844f)) (q (w 0x10ac0e587ef0c2a 0xd54110876d0846 0x21ec41590c320ba 0x2aec4138a3b2196) (w 0xe8c49441cb911a 0xaae00188b8844f 0x5e610c853f02f1 0x24e2129c29f04a5))) (q (q (w 0x297400042d98852 0xbd6270800085bb 0x2de406643318662 0x321afc37106d2) (w 0x15b400643718702 0x17045c383a68703 0xf5e08d8e5c8747 0x1c61c980710ce9)) (q (w 0x1ffa0dec1bd0019 0x2a6c81d43e38e02 0x40ec1f143e59682 0x184447243e39b52) (w 0x1de43be86ad0686 0x4642c184b708a6 0x145c5268597136e 0x209436387cf0a2a))))) (q (q (q (q (w 0x14141008abb1042 0x14141bf86e08233 0x10260e1800c8687 0x105e31187271b51) (w 0x169c1f18ba10549 0x3f9c09185ad05c6 0xefc1c38bff0e86 0x26b2152c283082e)) (q (w 0xf8e1ed86831102 0xa9420dc755123d 0x105c1dd893714ea 0x1dac3ae83e2854b) (w 0xa0c18882cd18de 0x29d449b83f906fe 0xa0c53f84170776 0xb8c7f342cd854a))) (q (q (w 0xf8e1418bff0622 0x29fc1f182cd123d 0xfca166c283054a 0xb7c7f383e385c6) (w 0x2d5448f838717fe 0x182c1a08d05135a 0xa940bd835b059a 0x105c1dd893714ea)) (q (w 0xca418942a58506 0xa9615289a0859b 0xca617188150d35 0x300a20bcb55126d) (w 0x2084290442184f6 0x10c33844298ede 0x108c3658401161a 0x33d43b787f11ff6)))) (q (q (q (w 0x268c1a6885d129e 0x10c467a84288863 0x308c42e894f1346 0x10c62b78b568853) (w 0x117e42e894f02a9 0x20dac1b50001 0x2344000449f9556 0x12ee33589a0894f)) (q (w 0x299a25fc7cd1552 0x76400f8a110c2a 0xd6c5f884271342 0x3a7c48084bf1192) (w 0x1f243f78809149a 0x346c62788830eda 0x8043e6885d129e 0xc467c41d99266))) (q (q (w 0x3a1c7a780a7084f 0x4162053ca05188e 0xde466d44bf8d06 0xcdc24744c18d06) (w 0x2160c2cb0582 0x3bc47343378d42 0x405457d88e0898b 0x137e30584e489ab)) (q (w 0x19221f1c2df07c5 0x10c21586cb2066 0x13a630a876f0fe2 0x2d4c1d883170b69) (w 0x12f421284230dc6 0x19fc4fb89e1087a 0x201c4098c490ca6 0x19ac61986591882)))))) (q (q (q (q (q (w 0x107c65485b4862f 0x203c3c78aa709da 0xc5c371872f16a6 0x3124590867f097a) (w 0x27dc61986591882 0x27746a88a05100e 0x427218bc66b1012 0x42628afb1fa6)) (q (w 0xc43a8089024e 0xc5c7e98906883f 0xfb420286a6884b 0x10940e1821d14d2) (w 0x241c20f80890022 0xc43a8127062e 0x27447d441f8002 0x241c0938159083e))) (q (q (w 0xc43a8089062e 0x5646a388fc813b 0x20244ee88fb1ea6 0x22418b8907090a) (w 0x2fc04c800310ea 0x1d4417287f48133 0x2d40008a6907da 0xb9600188750112)) (q (w 0xfbc20fca690001 0xb9404c80b3031a 0x27400188750112 0x2fc5348c1e8133) (w 0x107c77e88fa813b 0xc43a8089016a 0x343c47d40b39f32 0x24047cc80b315f6)))) (q (q (q (w 0x241c00188750132 0xa8c2424099862e 0x241c04c8881001a 0x121204cc901062e) (w 0x2ce04c88ef13e2 0x204c4f08f2d19f5 0xa8e04c88ef090a 0x201c459863f1201)) (q (w 0x20ec479811f090a 0x20443e7880913ba 0xdfc1d883b3184e 0x204c4f0880713ee) (w 0x23bc15183f9090a 0x2cc18b89070132 0x2ce1fc83b08133 0x230a08fc9e9046e))) (q (q (w 0x354408f42a39f32 0x430c1ce8b5307fa 0x201c4fb837913ce 0x27744098a3b13c2) (w 0xa8a172c66b1012 0x3ed2151cb070c7e 0x27457d8efd1fba 0xa8c48d816f0112)) (q (w 0x18142e886a909c2 0x14142c087d70d12 0x1894706810113f6 0x340018e731f72) (w 0x1417289e1180a 0x96412d8397000e 0xfdc5fd80df047a 0x28ec1ca82370762))))) (q (q (q (q (w 0x201c4fb837b1026 0x1e2c19140058cd6 0x1e28385050b0e 0x173a04ec0e901e1) (w 0x278404e878b11ae 0x20244ee88131476 0x203c3c788110f9e 0x19ac40389f701be)) (q (w 0x141bb8b531aa2 0x20244ee880713ee 0x26400083170cd6 0xf9c13b83ce800b) (w 0x26c03981b902ba 0xfdc534841515f6 0x1a942628fe51006 0x22433281310ec2))) (q (q (w 0x24840008fbb013b 0x10741728005111a 0x301400683170006 0x264335881313c2) (w 0x204c51d8160800b 0x3c64ab88670cd6 0x47a04ec09d0001 0x279c1fe90c3073a)) (q (w 0x3404e892106f2 0x278440389f7180a 0x20244ee88131476 0x219c001888d0cd6) (w 0x26420e80f112ae 0x30d404c409d862e 0x20244ee8d5081e3 0xffc14b411f8cd6)))) (q (q (q (w 0x278411b88d70b6a 0x204c51d880913ba 0x12dc22941618cd6 0x1bc45b584771516) (w 0xffc2da85270eee 0x2d4c1ce8161157e 0x201c4fb800306ee 0x163c1f488131476)) (q (w 0x7d440489dd192e 0x19ac40887cf0b26 0x3c404c8005023e 0x13c0288bfa800b) (w 0x22ec641894e809f 0xc43d89c918b2 0x2643b68fba8133 0xe52078c00112a6))) (q (q (w 0x47e86590c31d9e 0x26ca0b0ce730a4d 0x2d940e5429785ba 0x247c0608a428547) (w 0xa8a172c0050002 0xf2c62d42a38006 0x268a18bc675171e 0x207418b8209106a)) (q (w 0x264218bc00502b6 0x56c10489a3107e 0x56428c4209800a 0x149c2e382091e36) (w 0xa8c04483170532 0x278c080891f05ca 0x88416e8abf051a 0x47c74f800d072a))))))))) (q (q (q (q (q (q (q (q (w 0x432c62c837701e2 0x56c14b876d1392 0x2c0c4b34159800a 0x396c45f420998b6) (w 0x140ad82091906 0x26dc40542099732 0x29243c589bb1372 0x1f3443f8b851942)) (q (w 0xa642da8b990412 0xb7455f81590152 0x96c38286af0e4a 0x31648618395023e) (w 0x27243e78e9f2196 0x1db43b9875d0f62 0xc20e82970ed6 0x140ad80f106ee))) (q (q (w 0x232c6df8c028153 0x566262800081e3 0xd6401e4209817e 0xa6631582f0852f) (w 0x3162151c2250019 0x277a172c0a9113a 0x318c462853714ba 0x1d143a689f7142a)) (q (w 0xddc006811b1d3e 0x4e402d854b15fa 0x45c78e5b1906 0x3a7c7758950862f) (w 0x100408f81608647 0x27dc5a789c90ed6 0x22041aa80a90ea6 0x22ec1c9837711da)))) (q (q (q (w 0xc5c5c78c831066 0x3ee40b541398272 0x1dac0b0c11f1ce6 0x2a43a989f71392) (w 0x21ec5df83771102 0xc1c981391056 0x3a1c3dc879e8273 0x5ae7098be51e9e)) (q (w 0x2004226809b00f5 0x147c3a885150aa2 0x2fec5b583f720a2 0x19cc26e8877157e) (w 0x21c411a82370be6 0x47412a8efb04ca 0x430c4f18bdb0202 0x1bc41bb81cb066a))) (q (q (w 0x384c73985270e42 0x1b1c40d89f71f72 0x4e4446816b1042 0xc415887b083a) (w 0x20ac0b588271476 0xc09c888d10f6 0x1a540b2887080f7 0x1ec3b68a05103e)) (q (w 0x22340e5887b1056 0x75a03dc0030272 0x168c2918edf070a 0x4cc2de8465089a) (w 0x182c309860d055a 0x20ac34183f90b0a 0x287431b887f10f6 0x221428280550396))))) (q (q (q (q (w 0xddc09c888d0466 0x4ce001807b0be6 0xa5c11281950d6d 0xab40bd84e30bf2) (w 0xdcc09988771452 0x141450e8055001a 0x8cc44283770396 0x1ec31b81390be6)) (q (w 0x25f202ac0030002 0x10ac15b840100a6 0x1db439682951932 0x20ac050881f1166) (w 0x287c001835b10f6 0x1544f58139111a 0x2f8a029c00300f6 0x199420d40558642))) (q (q (w 0x4ce08e851080f7 0xb6c39b872104ca 0x1d7425f41658472 0x1834564816507b6) (w 0xfe43a488ed0b0a 0x1a0c03d883316ba 0xddc332891f0006 0xf6402a8a3e80f7)) (q (w 0x1c5410681c707be 0x430c74f8ad31df6 0x27243af871b0ed6 0x1d4c3ab89f700d2) (w 0x1cf45cd826104b2 0xd6c5d88b0107f2 0x219c4ab896b119a 0x199448f800300f6)))) (q (q (q (w 0x25841e5854b0a26 0x15609c80530c6e 0x14c2a58a0f0a25 0x2b3202ac00100aa) (w 0x1a61bb80b3166a 0xe5434a825509bd 0x176203dc9c9140a 0x18ac322860b126a)) (q (w 0x1cf455f828d0816 0x1dc44fb89c90f1e 0xd6c637876b0eda 0x11426a416587f2) (w 0x5ec27185f90082 0x2a7c50e883f0de6 0x27840c340418796 0x12d43c985810c5a))) (q (q (w 0x117475e8aa51cc6 0x61e23284ed089a 0x50c0b383630595 0x171432b819301fe) (w 0x16b42258fe5030e 0x116c2d1865d0cbe 0x214423288ed12b2 0x26444b585050082)) (q (w 0x20fc20c8a1d153e 0x255c4668dfd0796 0x154029800110ce 0x13041e840ff8272) (w 0x8dc40d811d0216 0x2b342888ac900a2 0x1460b280ff00d2 0x8f41fd800709e5)))))) (q (q (q (q (q (w 0x47442f83d10846 0xde42888ac908fe 0x206c260875d0d06 0x13b42c7882713c2) (w 0x7d441086c7192e 0x2b3441287cf1732 0x1a650e8bc2800f 0x1463328051123d)) (q (w 0xfe405489f91365 0x4e402a88670726 0x2d740288665123e 0x1460288665123e) (w 0x3fe1c988330151 0xddc1c98b530151 0x1dac7f781608153 0x27dc4e480990f3a))) (q (q (w 0xddc05487530eb2 0x2660298055107e 0x4c4020885114f9 0x22400080990ec2) (w 0x15da020c05300a2 0x2fc0ca807304be 0x49c08b81b90386 0x29f457d82850136)) (q (w 0x2243b08131098a 0x7dc43382e480e7 0x8843a940898726 0x22ec46680ff1066) (w 0x402080730112 0x14409c805500a6 0x13b430a896a8083 0x2332028c64b0c8a)))) (q (q (q (w 0x1040068139179a 0x46c78a407380aa 0x340398cbf0eda 0x3a7a044c0550082) (w 0x20cc45d804313aa 0x10400680730112 0x2e64666896a80e7 0x2a7c08d81a50f92)) (q (w 0x80403983cb107e 0x14c02a8041001a 0x10f402140418272 0x46c74f89d50d86) (w 0x2cc5ae847880a7 0x30c284879480ab 0x26cc17b8cc90802 0x1cfc1bb800306aa))) (q (q (w 0x1dbc7dc88210e96 0x2b62039cbdb13aa 0x1d7402a83b301d6 0x1a0c1fc837713ee) (w 0x8843b64055897e 0x377407d40899366 0xf2c4b04099829e 0x23342bf88b681d7)) (q (w 0x17d45e240fb9196 0x45e06b820681ff 0x428a098c01f0549 0x7c8214139863a) (w 0x58613e86ea829f 0x1c2a0b2c17b16fd 0xefc1854167871a 0x6961df8a38830f))))) (q (q (q (q (w 0x287a0e1c6610689 0x9c429741c78cfa 0x2ce1bf80b283af 0x42f20fac4430b51) (w 0x15044714207a06a 0x8966a8857c841b 0x1d8a0e8c4a303a1 0x10340004085810a)) (q (w 0x97e20780008473 0x2130c4110001 0x104c0004297882a 0x6460c8800c8003) (w 0x320c9c1930019 0x62c00641a98352 0x6360c6800c8317 0x320c7c18f0019))) (q (q (w 0x65400641b18362 0xa962ba800c832b 0x3204fc09f0019 0x49400641298252) (w 0x486090800c824b 0x3210fc21f0019 0x88c006421d843a 0x4b6096800c8447)) (q (w 0x32093c1270019 0x25c006409b8136 0x84e109800c812f 0x32108c2110019) (w 0x15c400642db8ad6 0x85610a800c85cb 0x320e0c1c10019 0x6fc00641bb8376)))) (q (q (q (w 0x360dc800c837f 0x28a0cdc19f0335 0x67c09740a3833e 0x6e60cf8578825f) (w 0xcda0cfc19f0461 0xc2e32182318c56 0x2fa18bc1170811 0x3862cd80e1042a)) (q (w 0x118c2368df3125d 0xe941c59018842b 0xcdc4c28324863b 0xacc12b86448643) (w 0x1ec44fd87350f1e 0x1e943d787ab13ee 0x17c5154257852a 0x1ec44fd8b71076e))) (q (q (w 0xa54395873313ee 0xe2c04887fc80bf 0x2461d485990cbe 0x18a218ec3c10639) (w 0x1a3448586530322 0x24e219ac615159a 0xe2c00f8335139e 0x2454475892f0276)) (q (w 0x1ecc364875b140a 0x24bc28289bf0f76 0xc8450089290bce 0x7c45c84b911d6) (w 0x91423181c70032 0x7c367849302f6 0xc7618e82550642 0xcd618e90011265))))))) (q (q (q (q (q (q (w 0xe243fe82871265 0x9ba18ec31d066a 0x18ac323836d09da 0x1fc415b828d0816) (w 0x120c3c9878d0e6a 0x1134265806b08c6 0x2014494883d0c16 0x24cc0488493065e)) (q (w 0xe2c1c484b90ffa 0xc7460583a91172 0x24619088eb003e 0x6409789cf06d9) (w 0x31443084890bc2 0x11740bd8493003e 0x139440280450996 0x24cc04883210926))) (q (q (w 0x24ca062c3210cfa 0xc8406283a10096 0x301c49c40918122 0x13ec04b80e4818b) (w 0x49c0bf40818102 0xfdc178407980f2 0x408c1f7426f8c56 0xcbe0898932863b)) (q (w 0x24447880710189 0xcbc43c89330926 0x24618e866280e3 0x2e0a038c32100e1) (w 0x190a062c06b1afa 0x6541f9431d8532 0xfd2197c2e302ce 0x28742de419b8336)))) (q (q (q (w 0x24da19ac60b0c2a 0xb21a2c07116b6 0x2494421893900b2 0x1c449b86691012) (w 0x9745448932805b 0x1c461a893686e7 0x13b40498f9c86f7 0x176c2e18929089a)) (q (w 0x974499834102f6 0x1e443c3837b04aa 0x202440886bb13ba 0x210c335802d0e9e) (w 0x4740388937124a 0xdea016c3450216 0x55449c84a106e6 0x210c1a2811b005a))) (q (q (w 0xb60388937124a 0xbee0df82fb07e1 0x10e21a2c097037d 0x56a1b9c3c5043e) (w 0xdee4c7891f146a 0xc220dbc4c7036d 0x14ca1c2c4f5080a 0xe86582846f0ac2)) (q (w 0x2fa1eccc7b0251 0x10e212fc26104be 0x1f412f43df85da 0xfa6214893287cf) (w 0x2b8a016c02d1171 0xbd441c410f821e 0x6441f743f58542 0x143c35843fb871e))))) (q (q (q (q (w 0xff42e5880287fb 0x2fec09a813b1322 0x27dc14f828d02f6 0xff6446866b100e) (w 0xee4804827d0755 0x200a1fec3fd120e 0x200a202c85902ca 0x1036093840b8242)) (q (w 0x2ad42fe81211c81 0x2b8c2ef8ff910d2 0x202449c89dd078a 0x241c335800507ea) (w 0x22844c880830c66 0x27dc15e43f582f6 0x19ac5ac88070202 0x83c0a2440f86ee))) (q (q (w 0x143c2e58448841f 0x241c57989208823 0x27dc1da8bfb06fe 0x4d43358413900e) (w 0x1044146855305b2 0x1056107817b053e 0x14ec16c81e507f9 0x268c107888d082a)) (q (w 0x104c16c43fd853e 0x104e446813b0cd6 0x10340ba4415851a 0x201c4fb8bfb026a) (w 0x19ac75183c515c6 0x101400289071272 0xa3420a80830a92 0x5f2206c29f0542)))) (q (q (q (w 0x3a8c49c821f078a 0x103a0bec907000a 0x2fec09a817d0432 0x241c336880713ee) (w 0xa841468083080a 0x2644209840d053e 0x23344b5828d07fa 0xac61f417d9346)) (q (w 0x4ec33688070f62 0x17d44508991111a 0xae0bd88cd12d6 0x5da1fac5f507e9) (w 0x4041fec463216a 0x3a7c4f181ad0c6a 0x1ec451d83f50a92 0x241c33688071026))) (q (q (w 0x264401580830c66 0x17d40bd817d1142 0xae466896b1346 0x54c24c844d1515) (w 0x152404185f50a3e 0x54e4d188cd013a 0xbc41b1862b0695 0x4040bb82c5028e)) (q (w 0x278c1fb81ad04aa 0x15c74f8377186a 0x2742a481531322 0x255c4338633120e) (w 0x28ec04181510bea 0x268c46686691026 0x6b408082bc82a7 0x152474f837713c6)))))) (q (q (q (q (q (w 0x2764668393013a 0x8640c38aad1005 0xcac42c83bf0a92 0x2eb4094417d82c2) (w 0xe9c1c482a68433 0xcfc195817d0432 0x241c1df816104fa 0x27dc51d8153013a)) (q (w 0x233433488071026 0x16f204ec9391346 0xcac74c80ff06da 0x17d40b0827d0c66) (w 0x50c4014015802a 0xb1c55a826d04fe 0x4d41da828d0592 0x87c4fb8c4d02ea))) (q (q (w 0xddc3348c05100e 0x2741e28015120e 0x23344d185f50106 0x26c0938408813b) (w 0x58617a82f082a7 0x133c2618b810625 0xdb42724219812a 0x1ac4638bd484ff)) (q (w 0xe3c1c687f4854f 0xb1e2bf815a858b 0x2482164c57f1345 0xe2c61e432b87f2) (w 0x145c383855e8697 0x1c3c4ee86250342 0x202420083ff06a6 0x27cc59b8acf1026)))) (q (q (q (w 0x40409482010cd6 0x393c404435390ce 0xfd629f8cac874f 0xbc42868a250335) (w 0x264429f83f50a62 0x2564248805b074e 0x33ec490842307ee 0x189c1aa881313c2)) (q (w 0x66c0be86328337 0x19a4095834b0202 0x4a4091908f06a6 0x130c1ec417d9346) (w 0x16c2cd801718be 0x268c31389590922 0x8b4091908f0256 0x16e29f817d1272))) (q (q (w 0x8a405184d10b41 0x34414e80bf09f6 0x8fc0a38015156a 0x8b41df8665172e) (w 0x200c094805b0a7e 0x24e4091908f0256 0x183c321401582fa 0x11440f7895f0c5e)) (q (w 0x16e55384ed089e 0x16c4b5809d047d 0x1e3c66781091a26 0x203c4c889dd0f9e) (w 0x19b45d488091022 0x8d44ab88671566 0x2ea44c8405b8552 0x4a4080805b002a))))) (q (q (q (q (w 0x56091812b1006 0x16e32f8cb90695 0xfba04ec097017d 0xe047da40a3831a) (w 0x1f32068c69b1e36 0x1a644d1417d8252 0x3ed440683f28337 0x1d0c0cd834f0602)) (q (w 0x33ec48d838717fe 0xe0c334881313c2 0x23241ad801f1342 0x2adc4d1832d077e) (w 0x246c19481668337 0x19a440989e119f6 0x2dec1df88c906b6 0x1f3409581230fc2))) (q (q (w 0x268420e89a30336 0x2914197419b803e 0xe1c0cd894f10ba 0xfba114c01f1342) (w 0x26744f081911ce2 0xccc1ad86691026 0x8a43f0812317fe 0x66c4a7885d0e86)) (q (w 0x8a600f89a1070e 0x1f32051c2970145 0x246a114c41d0452 0x7c4d082290592) (w 0x1e7a0cdc19b0d16 0x312433f84bd06b6 0x204c4f08c331882 0x8a64048a0517ca)))) (q (q (q (w 0xe2c3f0827b0755 0xc44483bf0712 0x268a14ec41d02fa 0x13b45868c3b1482) (w 0x28443b889670f1e 0xf0c4b08acb0846 0x23241f4834d1342 0x222448d83f9053a)) (q (w 0x66c20e8003070e 0x10740be9046853b 0xfa40cd4301853a 0x232418089a1083a) (w 0xa740be83a48603 0x5f620e8301077e 0x9ae13d826b0fc1 0x5f620e817d0f99))) (q (q (w 0x66a13dc3e91191 0x2a74135429d97f2 0x246c13d83bf167e 0x10743e6819b053a) (w 0x209c4f089c484f7 0xa761aa89a31576 0xfdc1fc8217123d 0x41342a689671c72)) (q (w 0x5f41e18961053a 0x66c13d89a106aa 0x42a20bec41d0f9a 0x308c00f419b9e36) (w 0x4ec02f82b2842f 0x1504238898b052a 0x253c42e8aff12ce 0x1414541898a80bf)))))))) (q (q (q (q (q (w 0x9ee76887ad12ce 0x9ec4b990e51315 0xef41c583a5024a 0x7c10b89a30c2a) (w 0x5f449984a71112 0xdc1608432853b 0xa7413587e11806 0x5f449983bd035e)) (q (w 0x86c1b7825e806f 0xde0be8933006e 0x1f84210827b0259 0x129c0d7829d1112) (w 0x18540be8933077a 0xdc00f82171346 0x6be056801e806f 0x17c12b82551fc1))) (q (q (w 0x41ec444898b0a0a 0x6bc4b381fd08e2 0x253c42e86770cea 0x23241a88615077a) (w 0x85c4d1801f006e 0x246a02fc17d1266 0x6be1fb82390482 0x10d405d897105e1)) (q (w 0x25cc4c581af0866 0x7c01b89611112 0xef402f82171346 0x97a01bc17d1266) (w 0x88c05f405f834e 0x6be2bf891a8177 0x26c3f041fd8472 0xd741478d74842f)))) (q (q (q (w 0xb947da406580ca 0x7f4192421b85b6 0x5f449980371342 0x95e01b84ba83fb) (w 0x77474580210f69 0xe2448d82550516 0x253c1d28f130756 0x9ae46480371342)) (q (w 0x145c3f085030495 0xd4413581010256 0xeec54d84a71192 0x201c4fb817d1266) (w 0x20443e78d130212 0x92c05c88888497 0x2e612b80371342 0x92e0fe8c231345))) (q (q (w 0xdc4d08a990171 0x1c7c5bd87e08173 0x5f449983bb1536 0x5f40f2888882fb) (w 0xde01b89a10172 0xdc0fe80d11345 0x92c0fe89a3011a 0x2e624f891e806f)) (q (w 0x25c0bec25f0649 0x37bc4c641fd8812 0x45440986c906ee 0x95e2b482e08497) (w 0x262a135c3511e85 0x26845c680d11d4a 0x9ee01b890106ee 0x46c1c0821f03f9))))) (q (q (q (q (w 0xddc13d8b590202 0x1a641a78fb51202 0x123463041fd806e 0xdc48082810b9a) (w 0x28cc5c4813512ce 0x3442b08e5d0df2 0x5bc4d0869b011a 0x222434c834f1f6a)) (q (w 0x232401b890103fa 0x24040fe816f16b6 0x253415c41fd806e 0xbe409e813f12ce) (w 0xfdc6478abf102e 0x87c4fb86c5086a 0x316457a87450e96 0x240462d894f06ee))) (q (q (w 0xdc5c6898b0792 0x23240fe89a106a2 0xdc62a8900827f 0x232409f827b83fa) (w 0x259c14a85cc827f 0xa0408a84d918ea 0x24041bb88c91112 0xdc4808c5b006e)) (q (w 0x7f44d08351027e 0x4fe464827b1192 0x4d424641fd894e 0x240445e828105de) (w 0x158405a80d9006e 0x34434d816f033e 0x3ed41fb81df011a 0xda41a781690872)))) (q (q (q (w 0x179434c80371202 0x7f409f89a1078e 0x9da046c6990336 0x23205ac01105d6) (w 0xdc480811516b6 0x1a6a046c1fd1112 0x2f34480413f8862 0x2ef44c54169806e)) (q (w 0xf2c5818b8b12ce 0xc44481691192 0x23449980371202 0x5a61188e54811b) (w 0x3444d0808d027d 0xdc480811b16b6 0x40cc6e7408d81a2 0x2b3c1ff8401101e))) (w 0x34600180570cd6 0x1db209fc49f1265 0xcdcc6f103e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12819325103),(1,532505),(2,98964167467073),(3,309514328965988124658791448582),(5,14942159955973048942596),(6,720660612707876892),(7,810740302977589293),(9,14631403653),(10,623976489928857850098068955181),(11,118761215754336),(13,14631403667),(14,14631403683),(15,16711589932),(17,11068393250537116868637),(18,186923084062749),(19,1535775305246121990),(20,138554371514413),(21,9297717526030707130408),(22,864783494277496885),(25,7969822190145161552008),(26,15384913344988327419909),(27,1867957),(29,75264081780622464788512812),(30,119860458881089),(32,136904566120501),(33,15495828008157690699782),(35,76169152746272812272721960),(37,136904567095398),(38,162738995732487),(39,20804182023),(40,111230473464339438810562605),(41,562985691106222086),(42,2535464628188865996440887877484548),(43,4464409339151407030278),(44,126035128678110234067312646),(45,76170886956406666973044860),(47,106115691323436),(48,119695462350815829554339846),(50,402905289620150616802343036444683261755396),(52,9187509997279993208876),(54,812168457568843949980946464772),(55,9740205143287027277828),(56,16711680064),(57,2535568615454618784219269924356102),(58,6789163018731337588780),(60,65289410679057909309022236),(61,126039077015468333685186610),(63,995364245246312501),(64,497705094764506066768378560540),(66,3657461062055407667164092247446930244805722118),(67,900812294115631236),(68,37781367125942955567063046),(70,2072804),(71,16979329052),(72,1017931176282120370),(73,22817726532),(74,79724056453164),(75,79724055724060),(76,124259176530071),(77,77524495597596),(78,783713206043770908),(79,112709404557340),(80,15200680102977532665862),(81,102816283877404),(83,1878069768922611733),(84,11438102775337813712941),(85,968389382096076896),(86,563003284634574889),(87,76169447894174693158060156),(88,5503361053),(89,170428664864806),(90,56221470840213115388338220),(91,1657385140911210513),(92,12952993850),(93,869290396399943708),(94,869299194237984937),(95,11678236816),(98,10330505466592215900180),(99,1121502422637944876),(100,13577366641534864564265),(101,1657385138763472905),(102,792727003912568876),(103,8032745358955273320218602517020678),(104,2454438986106992697168941528875014),(111,170430678081567),(112,990910676955037724),(116,170431751823407),(117,136900540309600),(118,1860019083643396115),(119,102816082649132),(120,74960522074552366932099112),(121,104466155217043),(122,101167217672236),(123,14362566807),(125,1135043458022834216),(126,7084112740782638014509),(127,8449626711988192583849),(129,513161761391522129892451115279446395912198),(130,153933305765896),(131,119997251088368065889673222),(132,22817251347),(135,574464933872088021575065084006),(137,136904566841446),(139,14027391117),(140,2535541387120873371804848120635398),(143,119997251088368066493784070),(144,84122639949852),(146,99515802738716),(147,84122639835164),(148,99516071190556),(150,99515802624028),(151,684629066775560221),(152,99516070953004),(153,68723436593157),(155,110511187435616),(156,1324114368425951271),(159,15302352960),(160,10256777031044749778962),(162,7933005268139209949286),(164,66524010545177),(165,86871620378770),(166,562982392571469860),(167,6899897517021596057628),(169,8117288052494147354652),(170,4612230990269740556294),(171,972887481413402720),(172,102816284008492),(173,12080578612),(174,455610297135174820404750958645),(176,12752117862),(177,9335083949869669720108),(178,1031434827734229094),(179,119859318120492),(180,202316649668656),(181,114859759342600229875097606),(182,111231506067669251048808465),(183,125354526547989),(185,74960522115102356704264236),(188,64986551989824697419333728),(189,15369789542),(190,1581200),(192,1783494180170465346),(194,9298276011421592977436),(195,7969808684294551576709),(196,262470491963644311155090112518),(197,87421577486364),(198,102815008776220),(199,120407194820636),(200,102814740275228),(201,120406926319644),(202,120409073868828),(203,869297544097849488),(204,102815276302364),(205,37781367125942955567030278),(206,8187830322),(209,767592950393370124673956446261),(210,8449424030211402571878),(211,106114751537196),(212,88521089064988),(213,8782464117575845374360839639957508),(214,88520954478620),(215,125356808839289),(216,121506437898268),(217,1139516820744765464),(218,15973490875),(219,115459929432166),(220,995415378107310109),(221,8117288053044910587932),(222,990879889287708700),(223,990879889287643164),(224,990876590350106652),(225,1031440325292490898),(227,1121522213444173920),(229,9297843596030659371032),(232,52174369198478483303354660162113683460),(233,136901345738792),(235,8560320698775344799788),(236,68916188173911348639670292),(237,9187379356604029861984),(238,1585437499646763039),(240,1135012671293653037),(241,16711581748),(242,66526963277849),(248,13577943179263451447337),(249,97318121644076),(250,32040297801453765893603332),(251,68723033874473),(252,4464548955136492544025),(257,75264081780617516919496806),(259,14500536994108237070340),(260,842270997457535020),(262,1121514518809747558),(263,8449577170191120539750),(264,88521357598748),(265,106113677910044),(266,103370574064490311485751321),(267,8412444961025001095196),(268,66800715491499987897983020),(269,125359157411868),(270,88520954880028),(271,106113677860892),(272,15385147543714628214790),(273,106113677795356),(274,102762605719298063632220164),(275,109964048924744),(276,933444573017588635725461790726),(277,65288783422201560281784416),(278,106113677860960),(279,106113677795424),(280,111),(281,136904768675936),(284,12953575611),(285,1315079131691786244),(287,968384432145981542),(288,4612118411824532512793),(289,8449451060056510767252),(290,8560307172579944472678),(291,9298185869602339495968),(293,113944468529414340394295302),(294,11476992167),(295,7139648360801798185311219507920900),(296,837738258221244461),(297,68310876614821645363994726),(299,9335038907825880506464),(303,12953575568),(304,12953575583),(305,15168323635),(307,58336906516547439484641324),(308,1783634368037142573),(309,4103740028798614549432918407871033618838110212),(311,909375),(312,125905155678252),(314,68727597391917),(315,6272654180269088088108),(316,125908175724707),(319,76170886956408315099004973),(321,125906229436460),(322,125905155432492),(324,544964695325704217),(328,47832312782854),(331,12819325087),(332,1556591),(333,10847144907794660253730),(335,92919941062758),(336,96218610196582),(337,95668316930076),(338,139103053651996),(339,4464548955138304581657),(341,105564390883353),(342,1062975417483559014),(343,99517145063468),(344,1657384043010170897),(349,455615435660289574526656888980),(350,767588112586946646435689562162),(351,32156693487789096421717031119398053039961886932998),(353,3568263527441137181737739875197353055163187206),(354,842272098378350644),(355,98964435591220),(356,138553766912059),(358,71333486316264248367480876),(364,138551351246972),(365,121510732496924),(366,63),(367,124259512238235),(369,102815814148140),(370,121509792972828),(371,95668988559405),(372,102266259726381),(374,106113677393948),(376,1949886),(378,16040452198),(380,1121506821087109222),(381,544751048161878524514095431708),(382,53198639584163748913782828),(383,864796144299262113),(385,1044959371652808806),(386,68723436593181),(387,130304007315500),(388,1071984269830963302),(389,24696946768),(390,792727003912314924),(391,1062946280492335148),(392,1062942981554798636),(393,1062946280089681964),(394,12752134319),(395,8117508754716224552988),(396,1657495094422839343),(397,202317387923503),(398,202322891079760),(399,113950003286802361452462153),(400,103),(401,436889300391862301),(402,190),(405,1135009369000779839),(408,1017922379182293094),(410,8560320698772056154221),(411,238),(412,732936672225165383824067371016),(413,963862689435000872),(414,869299193835233324),(416,139104127590444),(417,1896082519909654587),(418,8117288053044708474908),(419,14611262511589399797766),(428,130307497500716),(431,477901076893251419556918919212),(432,158471136067117589551607054342),(433,97318121750572),(434,106114751782956),(435,118486167690896417338097682),(436,106114751733804),(437,797232802831663149),(438,138554371571757),(440,121504357154844),(441,869291496448401436),(445,9150548933146856849437),(448,139103053766684),(449,99516742271020),(450,8560307157736134328365),(462,1531393206217252869),(464,8154433770262743277718),(465,841869352861222935865515720868),(471,128108474212454),(486,9298154414232459747392),(488,163421384845592134983488684036),(491,27984830493),(495,869295894964207644),(496,4612230990269740589062),(497,8338914712451395379244),(498,74961850294190312374083704),(499,869299742785609865),(501,58336906543589930118029356),(509,104466155200540),(510,846816276207984099405788676183),(513,8389599339),(515,995408229403279404),(516,990879888884989980),(517,76168304069934185364553756),(519,65288230010875998232322101),(520,69219342069648768820912290),(523,74960484928847244666822704),(531,1787970838340345877),(541,89070240825411),(544,188022327369750),(546,108312768168068),(547,109412279795844),(548,116009349562500),(553,1459208065542299652),(558,112163609419908),(559,1026889442637815849),(560,208915598368813),(563,106114751643692),(564,179227241021511),(565,179227241136199),(566,118210990497894),(567,14362935495),(569,128106594902118),(573,7121298989300558536748),(574,544988886997377049),(575,2535541380773754532879218289917958),(581,8707908163813706735636),(583,136904835407974),(584,128108473950310),(585,136904835899494),(586,544988883306356756),(587,131407277514854),(590,2693463350283608498201),(591,1581243),(595,12953395353),(596,66524010659865),(597,112710814679172),(599,106115691405456),(600,120407396073604),(601,89070240825351),(604,105556404969513),(614,563016477431930921),(617,309517653511915493798610935828),(619,60755311598650549368684640),(621,386571736149927390751077813841637348081670),(628,571695147845913518767884318686152512176134),(631,186927177818165),(633,563003834994483253),(635,114912724066400),(636,114912723607648),(637,114912455172192),(638,114912656949345),(639,114912656949392),(640,61146678487097079076730896824938987526),(645,106398090135932982180520005),(648,68723436593172),(652,14631403698),(653,186926976614468),(659,1783450743219552262),(661,119311173222599),(670,136903762042976),(671,119311441272928),(676,119310501748832),(677,136903761535072),(679,1117012018962432097),(680,977398780306587745),(683,1117012018022514785),(684,163421989087109479419942584324),(685,16711630906),(690,1783483732595408962),(692,139103053766752),(697,9298154397737503719521),(699,1135028616763637857),(703,8389599291),(707,1576312102422495262),(708,1648378493627318318),(709,11807051216543113814064),(716,125906229420180),(717,120960775880800),(718,120960239009888),(719,815244451554738204),(720,990910679237263456),(722,544964694721593349),(723,104466155331628),(725,1031442525658071142),(728,8707894634869057962028),(731,76170776163349484110921773),(735,1328587180855132166),(739,1396163717603147807),(741,1031448572972048517),(742,136903627710566),(743,1765436344710070278),(746,1044961021389742124),(747,1031423832416747564),(748,1121526064956604518),(749,1062975419631042662),(750,1062975419899781222),(752,8560307172579944448102),(755,8449577170191053504614),(756,1062977070777794662),(757,8781695138458540515430),(758,8080435104440829116518),(759,563003284634738733),(763,47832715665433),(768,66524816064557),(769,1860047676180676658),(772,1031427131152957484),(780,208915598516269),(794,1031433177661751398),(797,102262970998904),(799,1139536611148349484),(812,8389599323),(829,1121506820483260512),(834,1764733057506782404837633412874244),(853,842266049990410284),(854,1751958535203815490),(855,14499438098204019703812),(856,968389382095683686),(857,7896107250000125935648),(860,1841997538375368710),(861,15089733908562725355524),(862,240186362219948835941935947782),(863,1031423832416788613),(864,4612172460518827106333),(867,3449173),(868,3547417),(869,175926222905389),(872,3252489),(873,3318025),(875,8120606745),(876,9335083936124767092780),(877,1338770269389334223521617679613958),(879,1837526928123854914),(881,1769972933713297474),(888,3252503),(889,1031432078149599276),(891,1477240606329217032),(893,436889298781052953),(894,1062975417483051052),(895,262470491963644309505084358662),(897,767542773920580879481858818052),(902,3514653),(903,3547421),(904,1860055372158091323),(908,3350817),(910,163423802844805316831514509316),(911,869294244153565228),(912,3252517),(922,3547433),(924,69217792367483099657945190),(925,1031440325292630162),(927,3481901),(928,3547437),(929,815249399357677612),(942,3383611),(947,19345137664821423367127046),(954,732940295017587030204640067600),(957,8744788135111842758700),(959,7969822190145161560087),(961,3252551),(962,2875719),(966,3449161),(967,3481969),(968,3514697),(979,7933005282983690838118),(980,563017030879035460),(984,3383639),(986,19948788832312304915841028),(988,7707625161601091249870353375412230),(990,6287710403050372086551845613469700),(992,170434436177958),(999,3514721),(1000,544988886124961817),(1002,972895730502123622),(1008,125355198398596),(1014,1657393389731446829),(1018,810737003167514676),(1019,3984933609221654970397),(1022,864780198695960640),(1023,1116981777828708472),(1024,729666712316706840),(1025,1134996176338190460),(1026,1121522214451314790),(1035,170428463489046),(1036,106115020169379),(1039,15385147543714628182022),(1048,434195),(1052,1071982616738316390),(1054,9187509982986476257382),(1056,99517815881786),(1058,60755311598652749063069798),(1059,120409074065540),(1063,9187509990683191869542),(1067,1031432078150107238),(1068,1031423831812808851),(1074,1139538264443166822),(1076,60755311598653848641806438),(1081,869299193835102304),(1086,136904567169193),(1088,16980418604),(1091,1391672765245423664),(1097,403600492662010000414735384580),(1107,14610114065644726231046),(1109,1711554783767003156),(1121,119860459012136),(1131,118789506950252411580858374),(1134,15089873537195483340806),(1135,563009331411796009),(1138,4612172460517820334109),(1146,8560320684479412084900),(1148,6287762398648417132700525083623428),(1149,119860459110452),(1151,4464472393944773500953),(1159,864793391426117696),(1161,1139536613565079654),(1162,1261061227816394777),(1164,1044961022464073892),(1167,12483231802),(1174,119860459208768),(1188,170428262113321),(1189,1121506821087338598),(1190,22065331362853739311546377),(1196,8560320698774136848516),(1207,136903627571296),(1213,4612172460518357344285),(1214,29016544167688114276597769),(1215,136354073247864),(1226,63144577091458477837188633433221414916),(1229,37783396272289714637275142),(1230,13909408017818669260806),(1231,229251731456020),(1235,9150332724075624579144),(1237,729666712316706881),(1241,175926223028269),(1242,175926223003693),(1246,68723839197225),(1250,1441205211434975261),(1251,37783396272289715241459718),(1252,3416373),(1254,544988885588221981),(1256,68727665008748),(1258,3449141),(1260,105565935583377),(1261,98966247579700),(1262,3416405),(1264,3547457),(1265,20669964308),(1268,14647012050793696116740),(1271,1463728159052103746),(1275,3383607),(1279,124259512311955),(1282,3416445),(1283,3121473),(1286,47832312872980),(1288,1121506820281802854),(1290,3514709),(1292,977365239832690760),(1293,1441205211434950685),(1294,125905424130092),(1295,1121522212571758688),(1296,1121523862913359968),(1299,3763523139640452431888),(1304,20737196052),(1305,10330613559580208341014),(1309,3547445),(1314,4612230990270545764358),(1315,106114550341728),(1317,16980336736),(1319,1333094629780037670),(1320,68726725148720),(1335,70125667436400930001584260),(1336,4464598507928680767529),(1339,22818627666),(1340,1026909235994951744),(1342,97867407704196),(1343,1062975417147826278),(1346,833258850064269364),(1347,8707894637618642337836),(1348,139103590645804),(1349,8120885316),(1351,1071980962973802535),(1357,106115020038291),(1358,101167217713299),(1360,139104060285024),(1361,186922815750164),(1363,66526963638304),(1366,125906430894243),(1368,101167217844387),(1370,106114751733918),(1372,118761014427744),(1373,25502392365),(1375,170428463489062),(1376,187470289600532),(1378,169328347742228),(1379,66524413337620),(1380,68723436593188),(1382,25502392379),(1383,66524815949856),(1387,66525956964372),(1393,106114550341785),(1394,68723033874468),(1395,1017916332472443042),(1397,74961850253654614978216056),(1399,9150616490989625483384),(1404,8560118009301034098824),(1410,14631403719),(1414,1657393387718156329),(1418,990902429678772320),(1419,186921875873797),(1422,16980344941),(1427,188022797295638),(1433,12101501001654193168409),(1441,8707908163813707972808),(1442,125908175700070),(1443,10330361344806667599889),(1445,66524010659876),(1449,20804157447),(1452,66524010659860),(1453,8120606740),(1454,68723839295533),(1457,1477234008990990344),(1460,12101501001654193037329),(1461,93702007797175801845317650),(1463,1441187619047579689),(1466,13909408017817864085510),(1469,101167217795116),(1470,136902151053414),(1473,10330505466592283009044),(1475,22818627733),(1479,1139547610291576934),(1480,175926222856224),(1481,3578961113415846068253),(1482,841875396936711509120736469113),(1487,10330613570576129957913),(1490,1031430429688086697),(1491,1139531116207931488),(1492,8120885268),(1493,136904768495797),(1497,1139541013222342803),(1498,1139547059998621792),(1499,66524815925280),(1500,207261901692953),(1501,8449626707039047622765),(1503,139098422247448),(1508,1333090231464960005),(1512,119998432769859893124636678),(1517,20669964324),(1522,25502392411),(1530,70126146975193350909665413),(1532,66524816039981),(1533,170427859386390),(1534,66526762426438),(1535,102816485245076),(1538,8120606749),(1539,8389042201),(1540,45083533918228),(1548,1261055726097432584),(1549,87045020434203659607384080),(1550,14351864145614343290884),(1555,1441205211435065373),(1558,2695449),(1562,8120606756),(1563,170434436153382),(1565,1657384043010400304),(1567,188022327394326),(1568,8389599340),(1569,8389599277),(1570,22818021444),(1571,27985420356),(1572,25301065796),(1573,62870636635070971071570060),(1578,66524010618921),(1580,169328347815977),(1581,1026913077574344741),(1585,22817726484),(1588,15905824889),(1589,118761685459091),(1592,169328347856921),(1594,16020112000496532172603412),(1595,9150400301162933714972),(1597,1135028616763637789),(1603,1481701871268823048),(1607,1396172513494868009),(1610,9335119980317432512564),(1611,22817447955),(1614,10330613552982870097937),(1619,20737351700),(1624,202326179414064),(1634,436889300391821344),(1638,8389042196),(1639,22817759252),(1641,810733155279609988),(1643,169328750534681),(1644,1657384043010138129),(1654,162730875363336),(1661,175926223003696),(1665,1837529677976879150),(1666,9150652539580336504876),(1668,9187383869000824160409),(1672,1333156202632519718),(1673,193520556285969),(1675,981896881436475563),(1677,27985420308),(1682,10330361344806667583505),(1684,138553096503420),(1687,1333156202632519688),(1693,170428261982233),(1695,1333091881000968227),(1696,8052849493102017217186781439606790),(1699,22818234455),(1704,2785347),(1708,208915598884941),(1711,1261061224058265608),(1715,22817759300),(1721,25301065787),(1724,89467631815305588562509832),(1725,68727597793339),(1728,96725650673923516201844767),(1731,1333126515751460900),(1733,193520556302359),(1740,25569034260),(1741,124259512262803),(1745,1585320400517275665),(1746,369339154808995848),(1747,193520556253201),(1748,1116992225403764856),(1749,563017030878920724),(1765,101167217672339),(1768,68727664730132),(1772,1769950940862922756),(1773,10330361346456203501573),(1801,175928370536479),(1802,1031430429688012948),(1804,119860459159610),(1818,34088417435670),(1820,3578997148810740105245),(1828,7969822189595405746312),(1834,1657385142522028080),(1835,16980484301),(1838,27984830484),(1840,5838905369),(1849,175928370536465),(1850,175926222757905),(1856,8560320675682312167557),(1859,25502392427),(1871,20669964317),(1872,29058572317),(1874,47832312987677),(1875,119860459159732),(1879,8389599252),(1880,9335169524312118607992),(1887,1387137825308483604),(1904,112163609419925),(1911,1657385143259897873),(1913,815249400431583365),(1917,119988322805682997972582406),(1921,229256563884052),(1923,10330613552982870114321),(1928,68727597793300),(1931,12101501001654193168401),(1933,2072781),(1938,828761848245592197),(1946,66524816064560),(1947,544971293200916521),(1949,1116976278525091861),(1950,14500672094948353548294),(1955,1540340479806816281),(1956,12618707971184530522137),(1959,25502392397),(1966,864790645600100416),(1986,1477288985042165768),(1987,9335119975916029411356),(1990,119860459274312),(1993,1139547061005254684),(2001,14648101939498054918150),(2003,13577299087540454170665),(2008,139102852169908),(2012,21475369007),(2017,66526292189209),(2018,9150616477794412150904),(2028,1139532214645030940),(2038,4464548950738714566685),(2039,22952984583),(2044,186922815627293),(2045,1441187617906696224),(2047,7084364964907732607040),(2057,1116958681775538200),(2070,124258908332213),(2073,237708969987889299084955287558),(2077,9150616484391481917560),(2090,614089594669226564500239564920),(2110,13423386765),(2140,9297974253752878801020),(2144,111233572112012157292773392),(2145,20669964307),(2149,169328347815941),(2158,90673532134729138473115660)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478455 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfdc0cd80eb1191 0x2344d1894f10ba 0xdc48080031112 0x3ae4d0813f064a) (w 0x166c29b82e50741 0x27dc29e8c8f0faa 0x38d43a2898b026a 0x22244648cd70bee)) (q (w 0x119c21c83c9078e 0xbb401b890104c2 0x4fe48d832507ee 0x66c564813300a9) (w 0x253c42e805587f2 0xdc480808d1346 0x246c09f89330267 0x2322075c9a101d6))) (q (q (w 0x8e421b836908be 0x2344d180371202 0xbb4075813f9266 0x234164419f9266) (w 0x67e075819f1236 0x3ac4a7885d00ad 0x3ae1fb80371202 0x6f42048191042d)) (q (w 0x3cc09387e083bf 0x3cc10d81de81e7 0x246a079c1ad0b4e 0x222407580f30266) (w 0xbea075c19f0006 0x17c21a40f3831a 0x17e10f83c90872 0x17c099cc071111)))) (q (q (q (w 0x2344d180371202 0x3bc12a830c80bf 0x119c05f81491e22 0x88c109888902de) (w 0xdc480813f043e 0x268c499805f1342 0x2344d181af011a 0x17e499805f1342)) (q (w 0x31435e81050db5 0xb8c2b940c580d6 0x6442bb84070432 0x25c204800d032a) (w 0x209c51d8fa2827f 0x207c3b6834702d6 0x253c42e83cb1192 0xc444808d1346))) (q (q (w 0x4fa0a4c0371202 0x66c05f88c903e6 0x21741fb82970002 0x3ac04689a3129e) (w 0x67e02f80371202 0x5fc0ba854501ed 0x25c09f800d01b6 0x2fc077840681b7)) (q (w 0x6be0ca818d0aee 0x134404d88470aed 0x2fa0f9c00d07de 0x63406d81af062a) (w 0x2340cf81df03e6 0x17c0a480031112 0x1f8206dc19901d6 0x66406d81270242))))) (q (q (q (q (w 0x36e02f80031112 0x3604041847f1191 0x15343ae89e102fe 0x259c40d88270202) (w 0x1a0c0038acd0a22 0x52406d891b06f2 0x2344d1894f10ba 0x17c001888901d6)) (q (w 0x232206dc0371202 0x1f840d48277048e 0x5640cc83f1071e 0x7a4046800101de) (w 0x36c10e8211017e 0x240402f80031112 0x342446440ef806e 0x3604215847f067e))) (q (q (w 0x209c12a875d13c2 0x2b3456489671036 0x3ac4a7885d000e 0x7a402f80031112) (w 0xdc480837901b6 0x268c077891b0d06 0x144d04007811a 0x17c01b80eb000e)) (q (w 0x129c62d8ae4800f 0x240404689a3000e 0x140202fc933006e 0x1b2c4b380db8802) (w 0xf2c26b80890856 0x88462d876d0fde 0x217430a835500e6 0x2344d18007129e)))) (q (q (q (w 0x6b40a880371202 0x3ac1f089a081d7 0x268c003894f10ba 0x17c01b8901011a) (w 0x26843a980a881d7 0x253c42e89c70442 0x24041bb808d1346 0x18ac27440a9806e)) (q (w 0x26cc1fb840105e2 0x268c4a7885d06aa 0x278c4ea876f011a 0x17c05480eb0202) (w 0x54401b8901000e 0x2a611c83ec80bf 0x28540b786151155 0x31c44ea88210e9a))) (q (q (w 0x2344d1800706ee 0x17c44480371202 0x41c7dc8060800f 0x10c02c89d50eda) (w 0x268c4a7885d06b6 0x1c01b8901011a 0x246a021c9331192 0xdc48080c7060a)) (q (w 0x4cc003808d1346 0x268c01b89010086 0x32c40da405f811a 0x18541a8814d1236) (w 0x1643f7805f18b6 0x2344d1894f10ba 0x240402188c9000e 0x117c4d04043806e)))))) (q (q (q (q (q (w 0x268c01b89010086 0x14a021c8c9011a 0x268c01b890110ba 0x8aa02cc007011a) (w 0x119461f81db026a 0x152c51087b1091e 0x318c44487a514f2 0x259c4b7898b0522)) (q (w 0x24cc1e3867b0236 0xdc480885d00b2 0x240202cc043000e 0x2d6c00380370236) (w 0xdc48080591342 0x1efc0f7858680b3 0xc8c003405f8b1e 0x259c01b890100b2))) (q (q (w 0x46c0ec40619266 0x2344d1800700c2 0x1e01b890100b2 0x240409984a70085) (w 0x1c04689a3006e 0x56404e8408800f 0xb9447d40378146 0x6443fa404385b6)) (q (w 0x1c449b40598332 0x2365df888c80c3 0x31e1ad82dd1e69 0x312a075c26f0c89) (w 0xd8c05f809709f6 0x3be0d680a302b2 0x1802083c0a30411 0x222a099c32507ee)))) (q (q (q (w 0x21c20a4c01f0262 0x5c4070414d85f2 0x23ba070c0970812 0xbb421b41599af6) (w 0x4e40c185be82df 0x4e61ed83dd059e 0x1a6a0b7c36902dd 0x334c2044183976a)) (q (w 0x3014030419f868a 0x8740834061830a 0x3f6434f4037806e 0x3e1c34d41a98c16) (w 0x26c3ff41d98d32 0x87410880be83b7 0x362c2c18b2683bf 0x70404d884683fb))) (q (q (w 0x1ffa01bc195006e 0x6f20e0c1270242 0x1ac20c7c211031e 0x70401b42098a1a) (w 0x13b418e40378332 0xfcc00082e68423 0x85e1aa8b928003 0x232a049c44d0125)) (q (w 0x81c2e741d383a6 0x88c12f42078ece 0x2f210cc4330872 0x84c21a40bd8472) (w 0xf24465421b84be 0x2ad4087421d878a 0x2f24381410f9c92 0x2ee10980ba8447))))) (q (q (q (q (w 0x18ac3f6833f086e 0x6d611c81b502c2 0x20c239810f02fd 0xe0415288fa821f) (w 0x86c23342138d36 0xdca10cc219034e 0x304127421b86d2 0xfdc12f8abf102e)) (q (w 0x102a123c3250457 0xa340ae83eb00ea 0xfdc12f8abf00fa 0x87c48383c508f6) (w 0x34c06c835e80eb 0xcf421c823904be 0x1f615783690772 0x1c7c1dd8b7b015d))) (q (q (w 0x21c41e3888a815f 0x76c00640d3843a 0x119c1b2818d032e 0x26c02c40d9834e) (w 0x169a02cc409037a 0xee4023415d8472 0x65e1b282ea808f 0x4047ff8ccf1125)) (q (w 0x1ea20d3c843124a 0x53446541db8a0a 0x31dc6e580f0829b 0x3c646583b91562) (w 0x87616882d50ab1 0x150c0a28045021d 0x2da2022ca850f4e 0x19e0338205190e)))) (q (q (q (w 0x1672087c13d0d09 0x764466413d89fe 0x27c0ca897e828b 0x119a0ecc409037a) (w 0x7040ec40f381e6 0xe047d842058332 0x42c1cc424f8d36 0x11447b426f86fa)) (q (w 0xc4a022c8b511fa 0x18c24142778c16 0xa0624f88ee84f7 0x81a145cda3144d) (w 0x40c0af810d03d6 0x27dc09d8c19168e 0x1ac40986c9100e 0x18ac54782b68207))) (q (q (w 0x25ac028806b1666 0x436003835102f6 0x57e0038a9d15d5 0x1a075c0eb16dd) (w 0x9f400341eb88aa 0xa3e2e2800684fb 0x1a14ac5c3000d 0x16ec00342978b7a)) (q (w 0xabe1ac8006853b 0x1a159c459000d 0x9cc00342c188ae 0xa1e143800684e7) (w 0x1a136c26d000d 0x170400342c98b72 0xb465d28006859f 0x1a16acc95000d))))))) (q (q (q (q (q (q (w 0x3a0400342e19c2a 0xb9e758800685c7 0x1a177caad000d 0x1ce400342f98baa) (w 0xc06304800685f7 0x1a182c959000d 0x4154003430da076 0xc765a18006862b)) (q (w 0x1a191c73b000d 0x201400343298bba 0xcbe42b8006865b 0x1a199c493000d) (w 0x1764003433d909e 0xd1e2d58006867f 0x1a1a5c5e7000d 0x18d4003434f875e))) (q (q (w 0xd662ed800686a7 0x1a1aec865000d 0x17a4003435f91ea 0x5ee0bd800686cb) (w 0x1a156c2ad000d 0x1244003436f9072 0xde641e800686e7 0x1a101c203000d)) (q (w 0x244c003404b8096 0xe9e43e800686fb 0x1a1d7c919000d 0x2fd400343c78d7e) (w 0xf2e2e580068793 0x1a1eccb8f000d 0x2a1c00341a5834a 0xf76440800687b7)))) (q (q (q (w 0x1a1f4c48b000d 0x29fc00343eb90b2 0xfbe5a2800687db 0x1a1f9c5b7000d) (w 0x3f1400341c38386 0x10165d9800687eb 0x1a203c77b000d 0x59400341138226)) (q (w 0x71e0e3800682cb 0x1a205ca1f000d 0x2a24003440d8de6 0x10565dd80068827) (w 0x1a138c271000d 0x90c00341d783ae 0x3fe07f80068487 0x1a20cc6fd000d))) (q (q (w 0x2bbc003441b8b62 0x10866828006883f 0x1a211c63f000d 0xd0400342838506) (w 0x109636c80068683 0x1a0f8c1f1000d 0x175c003403b8076 0x10c650e80068853)) (q (w 0x1a142c285000d 0x9e4003416382c6 0x10d62cc800684f3 0x1a18fc31f000d) (w 0x1ec00340418082 0xe8e1d1800680f7 0x1a034c069000d 0x9fc00343e587ca))))) (q (q (q (q (w 0x83e107800684ff 0x1a208c411000d 0xcd4003405b80b6 0xcd60c981ba800f) (w 0xc7e156831f059d 0x222c21cc003126d 0x1c402081e28887 0xc7a225c01f0083)) (q (w 0x13b418fc37302f6 0x30d412a831e88ab 0x115e72b8518863f 0x34a222cc17b0bc1) (w 0x3154466445b855e 0x1196150836e88bf 0x5ec18181b708b1 0x11c622b869e8607))) (q (q (w 0xd3c236824506b1 0x41f4189447382f6 0xc44008819688ef 0x12b483e845d0626) (w 0xbea008c17b052a 0x65e1b983c90bda 0x10c41b484770835 0x1176226828e85f7)) (q (w 0x5d223bc27d0559 0x1dc2a78ab5028e 0x61c0b2812b0792 0xa7c1678ae3088a) (w 0x6941f5827d0542 0x1114197412b82f6 0xb8413e838b05c6 0xdcc1dc82d11032)))) (q (q (q (w 0xeec1438f24828f 0xa861c783ee830f 0x27441048653186d 0xa3420c860b080e) (w 0x19ac40389f7068e 0xb4463482fa85a3 0x2ec13342d1920e 0xbd401580bb87ae)) (q (w 0xaa40bd84750bd6 0x2a9c43f42e186e6 0x3c0c0f4821f022a 0x12541b0426784ce) (w 0x4540b683190c9a 0x1d4015888d09da 0xf5c154841d04ce 0x13c17082fb0c16))) (q (q (w 0x27dc364878f05a2 0x201c4098809101e 0x2aec015416d8cd6 0x842133c2a908ea) (w 0x2b3447782390c2a 0x359a108c90711ee 0xe542b2825508ba 0xddc30b860f023e)) (q (w 0x47c29342d192ae 0xa341d883b503aa 0xac4321862b06de 0xb420eac3770632) (w 0xac27681d50c16 0x8440278abb12ae 0x2774502878f04ce 0x202440789f71476)))))) (q (q (q (q (q (w 0xaa433588071026 0x109a0b6c16d06e6 0x18646238d1b08ea 0x241c479821104d2) (w 0x113420641d5940a 0x1192108c8fd1516 0xa44446426785ea 0x2ec4c88ff900ea)) (q (w 0x27744fb82670422 0x201c3d88fef1012 0x75440440758cd6 0x2ee335880f0f1e) (w 0x20244ee8d5116e9 0x846154802a83ab 0x223410f8b950579 0xa3414f83b50276))) (q (q (w 0x11d4237854f06a6 0x30140ea89910422 0x3fbc03a80bb06ee 0x20244fb87b113ba) (w 0x1d60b6866b100e 0x10c423d83e70595 0x57447740bb86d2 0xec20aec34b0afe)) (q (w 0x1c4c72a8dd9064e 0x21410582930692 0x18e5b18f1700c6 0x1c6406780a50415) (w 0x18c23587870f06 0x184c32c82be810b 0x18ac72a86430692 0x15fc477823905e2)))) (q (q (q (w 0x13b4201858f039a 0x147c0ae88f7154e 0x1f3c3c8883b11e6 0x19ac407878f1022) (w 0x11d4053415d916a 0x2ea4335880911e6 0xc9c11d88f8814f 0x39542c480a51b0e)) (q (w 0x15940c487e30e42 0x23dc285844f0dc6 0x2a2c0fe8031014e 0x57420188fd1752) (w 0x1ec44fb883b11e6 0x1f3c4098735100e 0x19ac407878f1022 0x281455d8907116a))) (q (q (w 0x29e483866b1012 0xa2a05fc18f017d 0x1ac5998d5f19da 0x3cc17e415d89da) (w 0xcec0c4c21f02db 0x22dc11c81990696 0xd9a0eac41d00fe 0xd1c11a828d11ae)) (q (w 0x13c1bb851f0696 0xa14167420b992e 0x11341fd88010477 0x21dc44281991516) (w 0x63c70c426982f6 0x102423380f3013e 0x82c134821f05fa 0x40408e81150456))))) (q (q (q (q (w 0x1fc1a781d51336 0x1f3c4098a3b083a 0x271c4ee8c971022 0xddc40389f7009e) (w 0x20241eb8a05159a 0x7a40b6418f8cd6 0x22dc45f8239154e 0x2120b6c41d00fe)) (q (w 0x13b4553858f039a 0x21fc0c4891083ab 0x21da0c4c41d00fe 0x3dc04d808702ee) (w 0x10242a780d501e6 0x7a428f82fd037a 0x8ac0c48aa703aa 0x266c080811d022a))) (q (q (w 0x271c0c7840302da 0x13c64b8d51159a 0xf5c3c887cf0f1e 0x203c4fb89dd140a) (w 0x19ac40388091022 0x29c1bb841d00fe 0x7ac147408780ea 0x4d4104845b003a)) (q (w 0xd1c138828d17f6 0x34a206ac34f0696 0x97c17882f5017e 0x87c204809f012e) (w 0x15dc17c8802813f 0x6640f985630322 0x3ce1578328817f 0x27600681e70139)))) (q (q (q (w 0xbe4255818b08cd 0x6c422d8577061e 0x4d4175809d0ac6 0x27622c8463187e) (w 0xa3c2e7860b19b1 0x27411a827111ae 0x24844a482f105ea 0x404115809f017e)) (q (w 0x318c0fe844d0062 0xd3c10f8c971516 0x27744098a3b0f62 0x1e3c40887cf1012) (w 0x2644125888d101e 0x19ac40389f701aa 0x3fe44ab8867119a 0x201c4fb80d51322))) (q (q (w 0x276335880913ba 0x1b3431580cb00dd 0xa3408e8c1d0612 0x2b1414483391a7e) (w 0x9741a88a4f04de 0x28ec39a878f013a 0xd3c3358813101e 0x29c1bb817b08ea)) (q (w 0x1be466895710ce 0x129423587850b0d 0x18e0ae808500c6 0x91a042c13f035d) (w 0x37c0318c63023a 0x107464b8aa70b1e 0x201c4fb895710ce 0x277440987350d92)))))))) (q (q (q (q (q (q (q (w 0x20443e787911012 0x13b4334880f0f1e 0x9402f8aa680c7 0x13b40318ff917a2) (w 0x27744098a3b10ce 0x19a440887cf1012 0x21c466806f12d6 0x23ea012c075014e)) (q (w 0x11f202fc69b0702 0x50c2584063922a 0x5d416a826d0132 0x1134080829d065e) (w 0x1140418a8b18c6 0x5ec23a83cb041e 0xf141b982a9083a 0x13b4305830a808b))) (q (q (w 0x2b8c02288f7063a 0xd7402f806310ea 0x1b240bd837304ce 0x1e3c40489dd1026) (w 0x7c2022c66b101e 0x5ec2f584730c56 0x3444167405f869e 0x7f422680310f6a)) (q (w 0x17c47e8a8b18c6 0x1ec4479817b069e 0x27744098735100e 0x1e3c40887cf1012) (w 0x1be45a866b101e 0x344c037816911ed 0x11445a83510212 0x203c4ee87cf0f1e)))) (q (q (q (w 0xf7433588091022 0x93a022c0250426 0x1d6602806f893e 0xe04582801d08b1) (w 0x21e1be834f0d36 0x9601280750089 0x31144e84045828e 0x198c2818ad680eb)) (q (w 0x1d402d84290202 0xf6c167860b089a 0x27741a7817b0506 0x60202dc66b1012) (w 0x2c341358d4109d6 0xeec02380e706a2 0xea41d2832304aa 0x4040188b530cc6))) (q (q (w 0x354403a88410ca6 0x1854566868d1156 0x204c39a880713ee 0x1e3c4048a0513ba) (w 0xb3a04cc66b101e 0x5ec14b80298052 0x4ec446409d869e 0x118c4c88c3f1536)) (q (w 0x9cc122834b1006 0x1ec402d8099013a 0xd3c0b2866b100e 0x182c03a409f82f6) (w 0x1d61678297089a 0x4422282b30025 0xa0c0bd860b082a 0x10a421a838b1882))))) (q (q (q (q (w 0x4675781010602 0xc478387bd040d 0x4ec0828d5f19da 0x57403582a71832) (w 0x2bc466896b111a 0x1f3c008886712ae 0x27dc36487350f22 0x199c40388131022)) (q (w 0x3244884011883a 0xeac1c383bb008e 0x1184143812d0752 0x1e3c4048a050132) (w 0x200a018c66b101e 0xbbc023c3ab050e 0x22341dd8a9b0252 0x1e3c01888cd021a))) (q (q (w 0x204440787350f22 0x27c008866b1026 0x46022802502f6 0xbbc018c4470489) (w 0xd3c0bd809d1536 0x18c44683bb02ca 0x1b24502805b1576 0x16e33588131012)) (q (w 0xc0407a83bb10ed 0x15fc75781010222 0x2bc0f2888c80c7 0x5041db406380c6) (w 0x1b7c11283270a16 0x185c30785270dde 0x27a435786bb0f6a 0x34fc08480510c9a)))) (q (q (q (w 0x277401a87cf0f1e 0x7fc4fb87b10e6a 0x2024408880f03de 0x13b455388071026) (w 0x25ac33681f906a2 0x310c4338957119a 0x114008805b00c6 0x29c47c64011804a)) (q (w 0x11604383811186 0x14d40fd8fc30d65 0x52c0d985570742 0x12c41308165030e) (w 0x366c2b08279064a 0x3c6c30580450372 0xf740a386990d36 0x460bd80250022))) (q (q (w 0x9640489dd00e9 0x271c33583730862 0x24940bd893900c2 0x1447883771086) (w 0xfdc1fd40458022 0xa3414f8abf0ffa 0x85456383531216 0x64c0de405b822a)) (q (w 0x9b47ec892d0ffa 0x2a2c080844d065e 0x77c107892f18c6 0xf2c1be805b10f2) (w 0x27dc3d889dd02f6 0x23c433588071012 0x19b202dc267000a 0x16c49484ed063e)))))) (q (q (q (q (q (w 0x23c4016800511e2 0x23c40228c05000a 0x19aa002c011000a 0x960bd82d9004a) (w 0xa7c222816506bd 0xb3c1df81a507d6 0x1161b9817b04fa 0x441b9827d004a)) (q (w 0x21ec0b54025800a 0x3ea02dc00305b2 0x16c0948301018e 0x1344048a0513c2) (w 0x1433788130e6a 0x1860128011030a 0x22dc490890d0451 0x404840638cd6))) (q (q (w 0x10d40e1850f0322 0x16c000c1290cc6 0x26d4026884100c6 0x1cd44f0817b02ca) (w 0x19ac4048a051026 0xd54118805080b7 0x19ac407878f00b6 0x940088185000a)) (q (w 0x404180405180c2 0x24e42bf8eaf1216 0x267406388cc80b7 0x27746a8805b009a) (w 0x19ac40988090e6a 0x440288025000a 0x23347f68938809b 0x94008804d1886)))) (q (q (q (w 0xa7c1a9402580a2 0x366c0b282150ffa 0x3d74496892910f2 0x140c28d404d82f6) (w 0x21dc1c3902d0752 0x13400189b50b3e 0x1ec44f089dd08aa 0x19ac40388131012)) (q (w 0x113423b8e570846 0x5ec13e8373059e 0xe0c18082cc809b 0xfb42648ee10622) (w 0xa0c0b184250826 0x1162028c17b0682 0xf5443c82ef042a 0x366c496405b869e))) (q (q (w 0x4a421a8459088e 0xd3c1be816500b6 0x6a4326405b82f6 0x12e402d892909da) (w 0x203c3d8878f00a2 0x13445c866b100e 0x16e0088005004a 0xf5443b82ef15cd)) (q (w 0x101453b836480c3 0xfbc28181c31b36 0x5ec1a781651082 0x366c202869880c7) (w 0x5ec1c383c714fa 0xe0470c4075886a 0x244461d8b1d054a 0x184094806300ea))))) (q (q (q (q (w 0x27743c78355136a 0x204c404880f13c2 0x5ec02d80030cd6 0x94002804d00a2) (w 0x366c00d404d8022 0xdf40b28459088e 0x16e21a817b069e 0x5944948c271221)) (q (w 0xfbc816838b088a 0x277428a850304f2 0x204c404845513c2 0xcbc226817b0cd6) (w 0x351c497406184fa 0x27743c7805b00be 0x22e43358809101e 0x1d4485405b80c2))) (q (q (w 0x185c3078949034e 0x4244f4864d0a4e 0x277401a878f1a7e 0x7bc0ff89f70e6a) (w 0x204c404880f10f2 0x13b43e88aa7100e 0x16c49484b90cda 0x14449288431172)) (q (w 0x13402889cd00c2 0x1601280050022 0x3cec008c5110171 0x2b8c05d402582b6) (w 0xdcc0028025078a 0x1f040ba402584ce 0x1364348083051a 0xd5c06190dd0b11)))) (q (q (q (w 0x73460d80a51dde 0x25a427685970b1e 0x40438a87e5009a 0x1d0457189e3023e) (w 0x1fbc069888b1476 0x209c12a87530f92 0x2b9430a8221180e 0x10744a988631576)) (q (w 0x13613383770552 0x9202dc11b1999 0x96002815b009a 0x1922026c3af0aed) (w 0x944d6405f8532 0x4446cc4025800a 0x1134341888b0d26 0xb3c48f812b0c16))) (q (q (w 0xee413e847701e2 0xaa41b98025017a 0x9600289ad02f6 0x14030cc071115) (w 0x7ca031c00502b6 0x70406c81d9010a 0x1d610f82390332 0x33c293860d19b1)) (q (w 0x1fbc77d894903ba 0x207c41889f70f92 0x1d448f8ac90142 0x16c4d6895310c6) (w 0x9403188cb02b6 0x56c0fb8005135a 0x1401288cb135a 0x1d60a7830080c7))))))) (q (q (q (q (q (q (w 0x4bc6d581990c75 0xea46cd81010ffe 0x36a43058421089a 0xd3c0b283db059e) (w 0x14141813102f6 0x25246d385ce810b 0x7144fb87cb0dc6 0x119c3c4878d0a0e)) (q (w 0x113418984871b4a 0x182c306841507da 0xa0c0bd868d1ab2 0x26634184ed00d6) (w 0x1c74145823d0685 0x1ed420a82b50636 0x121c58b8da7089a 0x1f3c6af81051666))) (q (q (w 0x1cd43c686c70f1e 0x208441188250d92 0x247c3418099104e 0x1ac37d84ed00ea) (w 0x5ec0a4808512d2 0x14465895310c6 0x9341a340758726 0x5ec11c80a90122)) (q (w 0x11cc1398028810b 0xa61a7817b0696 0xeec1228f471115 0x374408083a50752) (w 0x1a0c230881b0f62 0xd3c0bd8085123e 0x263c28281651b52 0x18c4d680750052)))) (q (q (q (w 0x25a2042c005004a 0x1d40428099815a 0x26b401288cb00c6 0x211c0834025800a) (w 0x158c006809b012e 0xf42006c1d9009a 0x247c2798ac9047a 0x77c080811d001a)) (q (w 0x14147528ccd1062 0x99c1078431131e 0x26b44a988630552 0x56c1bb80031116) (w 0xb740cd404d869e 0x24dc4d6895310c6 0x13400280251196 0x140ad8025126e))) (q (q (w 0x173c3638f3c809b 0x2b94739882104b6 0x33343658e131576 0x218c031c2210eda) (w 0x26b4026895302b6 0x1360028025126e 0xf444fb82370165 0x247c5668ac91036)) (q (w 0x99c21881df001a 0x254c43182a906e6 0x36001888b135a 0x23743068d031f4d) (w 0xd6c6628a510fde 0x232c27689bd103e 0x20c44a98863001a 0x333408e811b0202))))) (q (q (q (q (w 0x9449b804d12d2 0x18c002815b135a 0x24dc4a9886302b6 0x3600289ad004a) (w 0x263a000c17b0001 0x239430584730232 0x26b44a988630002 0x222c02288cb069a)) (q (w 0x9449b80030292 0x140b28da908ea 0x281c5b7404d801a 0x262031c3f9159a) (w 0x232c031891f009a 0x222c0068149008a 0x26b401289370006 0x132418e400d800a))) (q (q (w 0x1ffa012c17b06ca 0xf2c11f84110542 0x9434f404582f6 0x13628683ee804b) (w 0x9542268a310735 0x18e1b982ad06ca 0x1d600680051f25 0xb9c042c3810d35)) (q (w 0x1d6002800d00ea 0x263c04cc5050161 0x1403a815b008a 0x9545608ff8808b) (w 0x46c2398359131e 0x140ad804500ea 0xd2c28681b6813f 0xb9c752898f134e)))) (q (q (q (w 0x3403a8045013e 0x11d4002815b06ee 0x27543b789b2808b 0x2cc18c829a813f) (w 0x1dac3b889f70f1e 0x2c30587291366 0x432c12a825b06b2 0xfe404f8bdb2186)) (q (w 0xaa4211806f126e 0x56c006895310c6 0x2e0028045123e 0xd3c236850d0605) (w 0x340058086813f 0x8fc07c87fe8017 0x5ec1e58209009a 0x3403182e706f6))) (q (q (w 0x114005811b06ee 0x72026c00502b6 0x1341bd834b013e 0x341be80450016) (w 0x49c0dd400b800a 0xcbc18281df20fa 0x27fc03783f50886 0x941738381032a)) (q (w 0x2c002800d02f6 0x92022c26706e6 0x961b9800d0016 0x7443f280e90b11) (w 0x432c08f864904b6 0x27243c78bdb2186 0x1db43b889f70eba 0xfe41aa89b30ed6)))))) (q (q (q (q (q (w 0x94305806f126e 0x254c4318045123e 0x25a40ad84ed06ee 0x3421180050016) (w 0x147475087ae804b 0x27fc1fa832f089a 0x46c03182e702f6 0x340ad8377004a)) (q (w 0x30409c4045800a 0x1d741fb825f157e 0x1d1419286510ea6 0x218c74f8c091cba) (w 0x247c0ad811b06ee 0x1401284230552 0x24da022c045001a 0x108c0128045042e))) (q (q (w 0x14006815b06ee 0x37c0f78590804b 0x1cb43e482b9129a 0x31d44cf88310ea6) (w 0x46c1ee825d06a2 0x13b401288cb00ea 0x56c1bb800b12d2 0x2e006800512a6)) (q (w 0xaa40a384392025 0x960058393000a 0x13b40d587f90c8d 0x18ac010816512d2) (w 0x366c13c83370ffe 0x182c17385610222 0xd4434c869b1116 0x254c0bd83dd083e)))) (q (q (q (w 0x1362b081b8808b 0xc340e18b87059d 0x1db44ee84711b36 0x24dc1a6817b138a) (w 0x94465804500a2 0x36a41f7804d069e 0xdf4005800502ca 0x25a2026c075001a)) (q (w 0x8041a6804d198a 0x232c022893700a2 0x340058075004a 0x9b44224005800a) (w 0x20c019807914de 0xbb41b983c50a92 0x5bc040825e8017 0x20ac4e3400d86d2))) (q (q (w 0xddc012c4a910f6 0x127c006861502b2 0xa8c23a800b0422 0xb12005c00504ce) (w 0x35cc47780ef0796 0x241c00188750cd6 0x360bd88f103c2 0x5ec23684110155)) (q (w 0x2a2c3bc84528067 0xe747a78e870d5a 0x13bc36b888517ca 0x202451d89dd140a) (w 0xb6423a866b1026 0xce0cc8033001a 0xcc25481cb10f1 0x29ba019c00d06ee))))) (q (q (q (q (w 0x664077838f0796 0x17a022c0830a92 0x10ac1fb84012066 0x1db43f780890d96) (w 0x310c015404d8442 0xaa40bd8033008a 0x21da019c47506e6 0x21e443d882b00aa)) (q (w 0x1161bb82d90952 0x21544a38055122d 0x4043d883fc80a3 0x103c5ac880706a6) (w 0xddc48780510cd6 0x1524041820f0056 0x2c0068033008a 0x1423a82670546))) (q (q (w 0xc1c20d400b8552 0xd8c0c681bf20fa 0xb6c0cf400d85fa 0x25c06680b51a2e) (w 0xbec130825f055e 0xa8c1b4843102e6 0xce002849f04ce 0x11648382750501)) (q (w 0x2344908bb90cd9 0xcc0228377004a 0x96002849f0016 0xfdc09a82bb0865) (w 0xd4c14683b1076a 0xe5c080817908de 0x201c40989f71476 0x86c02283770cda)))) (q (q (q (w 0xa8c0058025078a 0x23c2012c00504ce 0xddc03d403393b6 0x361e6800c808b) (w 0xdcc33680451011 0x116012803305b2 0x27441b1809704ed 0xdd432980a3020e)) (q (w 0x113403640518862 0x26c09380770092 0x11ac63587f50042 0x544154851f0a7e) (w 0x8636887830862 0x171c3dc80b70dfd 0x1624028802111fa 0x3a1c2b286e30fc6))) (q (q (w 0x23cc7a78be51f72 0x278440389f71076 0x1e444048a051026 0x1aac407878f1022) (w 0x23dc33582c711de 0x8647881e1120e 0x8dc2348bfd16d5 0x15944ca87830de2)) (q (w 0x2f9474382c3005e 0x2f6c86189e31e9e 0x278451d8a051f72 0x201c409880913ee) (w 0x24f4017c66b06ee 0x1260a88929109a 0x1ee437f8589016d 0x15c37184010fc6))))))))) (q (q (q (q (q (q (q (w 0x1b4c391405f9d0e 0x2421e826500da 0x3ee402f4009887e 0x5ec0a9830480c7) (w 0x2f94004806280db 0x1e443c78b531e9e 0x4744fb89e1140a 0x2024408880f1696)) (q (w 0x265ac88071026 0xaa4024866d00a2 0x99c151800d02a2 0x1c4e8400d8042) (w 0x152003c90b0d06 0x1264268911127a 0x1c02480090cd9 0xaa40bd800d06ee))) (q (q (w 0x1e010815106e6 0x10c4003837100d9 0x1e13382a306e6 0x1854426893d0099) (w 0x36c4d9400986aa 0x27843c78b530d96 0x201c409880f13ee 0xddc004866d176e)) (q (w 0x2607e83550c2a 0x1e448198f85051d 0xffc200897d0c16 0x15c068881104aa) (w 0xd543368bb7186a 0x219c4ab893912d6 0x54401080070012 0xdcc0058025008a)))) (q (q (q (w 0x114413d4007800a 0x2e08e85a48013 0x1674006c171062d 0xf4c0218b150b36) (w 0x8600282ed0432 0x203c477878f0369 0x8430a86691af6 0x54c09087f48043)) (q (w 0x23bc021819900b2 0x78401981ad0afe 0x1c00289070042 0x96176859a8043) (w 0x32019c07f06e1 0xcc012859d0a92 0xbb420e821907a6 0x20cc1f0400d800a))) (q (q (w 0xce22f84cd1176 0x360108007001a 0x22e445d8833005d 0x552017c4750556) (w 0x10e40489dd09de 0x251c080877f0881 0x1ec4404881f16b2 0x15241bb8669100e)) (q (w 0x5ec0d18043035a 0x19a440389f7069e 0x19a440389f7009e 0x182c1ac402f805e) (w 0xd6c61a80d104aa 0x219c4ab8939119a 0x2f9402f402f805e 0x22ec45f8fb91e9e))))) (q (q (q (q (w 0x40cc24040439172 0x10fc21e893d12fa 0x207c5c88fb90802 0x10c01680031e6e) (w 0x28143c8878f009e 0x204440789f713c2 0x19a440388131012 0x1f7c2ff861a805b)) (q (w 0x1e3c60e864b0dee 0x42c4be90330f22 0x203c12c83ff0802 0x2c56780d11022) (w 0x19a461a805716b2 0x23341bb800306b6 0x219c4ab893912d6 0xf3c019802f005a))) (q (q (w 0x140038021001a 0x2e2bf8280800f 0x241c0058a4511e1 0x2e00388f31076) (w 0x1e0058c05000d 0xb3c265827f00f9 0x11dc1b9817b04fa 0x11146cd8b048017)) (q (w 0xa0c167816508b2 0xf6c157834f02f6 0xb6c1a2817c801b 0x341c481d705be) (w 0x861a782ed02f6 0x3400c812f0705 0x113420a400d82ca 0x5ec3368c411892)))) (q (q (q (w 0xe1c0004019800e 0x11241f181668003 0x2ffc33187430246 0xd7a016c283070e) (w 0xac16c8475077e 0xa0c15483730016 0x289c22880648057 0x23fc28f8105090e)) (q (w 0x25ac273855500d6 0xdc4010859d004a 0x255c433839305da 0x1e4440987350d92) (w 0x27dc4a48d3b1022 0x2bc046866b100e 0xac466849f1242 0x8600c8005000e))) (q (q (w 0x2438187b51af1 0x1ac08181e9144e 0x3b4692896b1706 0x2524010800d0222) (w 0x1b2439a87911a76 0x201c409881113ee 0x234490866b06fe 0x219c20e80af093e)) (q (w 0x1c01588cd12ae 0x2482004c019000a 0x204c4f08cfb005a 0x24e416c835b0cd6) (w 0x5ec01588cd0012 0x162a004c019000e 0x54409824313c2 0xb643368355077e)))))) (q (q (q (q (q (w 0x912006c00b1272 0xd3c04e80291e92 0x19ac40387b102f6 0x118c198836a802b) (w 0x13c412f88ff086e 0x248469d87b50182 0x41415b828d093e 0xbb400a896b00d6)) (q (w 0x27dc1a8895702f6 0x1cd45e486c9100e 0x34466866b1026 0x6ac00a896a8043) (w 0x1cd45e480210222 0x23344ab866b1026 0x42e40234015801a 0x861dd8a9b05de))) (q (q (w 0x3740bf8ee107e5 0x14fc0ab8ab9002e 0x54010888c802f 0xeb43018588802b) (w 0x27a2010c7752182 0x1fac01080350212 0x229c35c86d10f46 0x2dbc73a8fb903da)) (q (w 0x198c28180011ff6 0x26d469f8921070e 0x278439a89dd0f1e 0x201c4098809101e) (w 0x24e416c80030cd6 0x344668351002a 0x6443389570012 0x1e002817b000e)))) (q (q (q (w 0xd7424f8a4b1d4d 0x1cd4111400986e6 0x19ac403881313ee 0x13ec5d38ea6801b) (w 0x127c192825f045e 0x56002800706fa 0x43c47e82571d4d 0xfdc12f83b30182)) (q (w 0xdfc41d88f3064a 0x23bc00488b51292 0x8672b8aa08033 0xd40468d3f0031) (w 0x202400689f70e6a 0x19b41bf88071026 0x22d447b88ef06a2 0x23c1ee868b11e6))) (q (q (w 0x97c06083f70012 0x23c6028021064a 0x140038015093e 0x108c09988f08013) (w 0x23c2006c08f180a 0x23c60288b5018e 0x140038009001a 0x3608881aa8013)) (q (w 0x4043da81c909b5 0xeac1d983b10182 0x21cc1dd83f704be 0x34fc084800d011a) (w 0x1cd44ee80351292 0x204c40489f70e1e 0xb247c6866d100e 0x116470c8375069e))))) (q (q (q (q (w 0x10ec1a8849f08ae 0x6c00e88c30966 0x1a640108b050026 0x51c1ee808f1496) (w 0x15a422b400d8d16 0x94a00ac3870d36 0x6613e817b0712 0x4f200ecd9b0809)) (q (w 0x15a419289d905fe 0x7422281650026 0x99c00a82e90032 0x9f423b832f1cae) (w 0x24006817b0846 0x1a62009c005000e 0x1e3c0f84015802a 0xcdc334862b101e))) (q (q (w 0x22e449685690d2e 0x2fe470c40198042 0x8400a80191496 0x24006801307ba) (w 0x25fa003c005000e 0x4a40af400985ca 0x13e44bf400d8776 0x14003832504be)) (q (w 0x1840ad40138b3a 0xb6c2cd4015800e 0x1c00480248033 0x1411685490032) (w 0x70419a4019802a 0xdcc1e28af9032e 0x97c06e80e3000e 0x8b416d859d064a)))) (q (q (q (w 0x38410c401d800a 0x221c62c4021845a 0x232c010861506a2 0x97c2738117003a) (w 0xc942ce862b05ea 0x8b40ad82db066e 0x1c00c8005002a 0x4e00280128033)) (q (w 0x6400a8005045a 0x1400380190012 0x6609b817c802b 0x56c00a811b0021) (w 0xb7a008c007135a 0x6fc20483df073e 0x167412f80d701c6 0x5617682db064a))) (q (q (w 0x1400a82ed0025 0x5ec00a800902f6 0x2600380050022 0x9fc04a84670199) (w 0x9e424b82eb088e 0x9044c7850d0a72 0x98412f891f0296 0xc3417a83f70472)) (q (w 0x12b46cd8337064a 0x4444589ad02f6 0x58200ac007000a 0x761178a4704be) (w 0xca2010c0050026 0x540108c7b099e 0xd4426940218012 0x105414a82550506))))))) (q (q (q (q (q (q (w 0x4c63d84cf0992 0x540108969003a 0x5ec44580090222 0x4400588cb135a) (w 0x76a004c007000a 0x5c14a898f089a 0x366c00c836d061a 0x8b41dd817b095a)) (q (w 0x1a0c00281310c2a 0x4400483e5123e 0x1c4200ac007135a 0x22c16982d703ea) (w 0x263c17b82f30a0a 0xa5429f82550212 0x31ec26784c91572 0x1d0436380150026))) (q (q (w 0x1a4c40d88271042 0x247c30a83510d06 0xf94098822d001a 0x4400588cb0012) (w 0x26b4002886302f6 0x9541ac4009800e 0x41c30a836d00e6 0x247c0ca85670cc2)) (q (w 0x254c431815b00aa 0x168427d84ad135a 0x222c2a481ad05b6 0x1c00489370006) (w 0xdb418a400b800a 0x3625681491b36 0x340ad80530015 0x26b4431817b069e)))) (q (q (q (w 0x1c00489370006 0x10ac2e385008017 0x1db43a987ef0d96 0xdc30a83550442) (w 0x6542b3850d131e 0x56c1bb8055123e 0x222c4d6895310c6 0x25a400489370006)) (q (w 0x1416d80070016 0x420b891e8017 0x52430a83550003 0xc44589ad0016) (w 0x2e0038009126e 0x36431805302b5 0x1e3c008c0eb1195 0x209c411847713c2))) (q (q (w 0x18541aa8abb06da 0x12b4005800d0292 0x26b400489370006 0xd54026400b800e) (w 0x25fc17282050c2a 0x218c0ad8055123e 0x6b400589ad12a6 0x2449b80031116)) (q (w 0x222a009c005000e 0xd544d686150002 0x24dc00180130292 0x25fa000c0070012) (w 0xc12005c0070016 0x5ec1b9827d1de6 0xb3c02e8d2e8027 0x7ac27b88cb0936))))) (q (q (q (q (w 0x5ec1a7854901fe 0x209c39a83551116 0xc00681491576 0x1400489370002) (w 0x2e0058007135a 0x222c1c380130021 0x209c4f083550c2a 0x52455d88230f1e)) (q (w 0x24dc0008003001a 0x1c00589ad0012 0x4006814904a2 0x26b400489370006) (w 0x140038183000e 0xe160823a8003 0x1782002c19914f9 0x27fc00d400780d2))) (q (q (w 0x1a002c17b000a 0xe3c1c68445088e 0x4199817b000a 0x1b1c049832c800b) (w 0x301c4108255110a 0x1e0008acd1592 0xe6422682550659 0x4540138ca71546)) (q (w 0x1c433888d1322 0xc002855b06ee 0xccc0f1817b01e6 0x532001c0010b9a) (w 0x78c3328c0703ee 0x2832002c0010082 0x23344c8811504ba 0x17340018005111a)))) (q (q (q (w 0x40208b7d03c6 0x1d4c3e482468007 0x45408e807b01a6 0x1a0c288819d0216) (w 0xddc2ad86750cca 0x160008333093e 0x27dc36489490189 0x2ccc03387890f26)) (q (w 0x22344b58145022a 0x78c002886712ae 0x127c2ad84630a3e 0xc2a88b7d06f2) (w 0x402083330ce6 0x1e08980008007 0x1c0018b7d0815 0xe92001c0010082))) (q (q (w 0x2004c38b024a 0x21041d1400b9296 0x5ec1e0827d16ba 0x208436381650666) (w 0x400f86150d2a 0x247c4208090801b 0xa446f8b5d07ee 0xb6430a800d03a6)) (q (w 0x5ec0b2800b00e2 0x4001801f0cca 0x9f414380308017 0xef4177835f0012) (w 0x26000833302f6 0x1c416c85ef044d 0xc00f800b0012 0x71c00081130002)))))) (q (q (q (q (q (w 0x832001c0010006 0x398460489910a06 0x46c02d888d06ee 0x40f18003000e) (w 0x8cc00281e28013 0x4199803b067a 0x2ccc6168b9e800b 0x14446896b119a)) (q (w 0xde419e84630466 0x400183330076 0x78a002c009000e 0x2332005c001199a) (w 0x22344b5849d16fa 0x14001811b0016 0x40f180070012 0x114c10e89ee800b))) (q (q (w 0xccc5d58004800f 0x286c03840058002 0x112c55d882713c2 0x10450882d90006) (w 0x102004c001000a 0x25ea005c001038e 0x3616c82270c2a 0x354442681191431)) (q (w 0x208436086c709da 0x112c3328abb0c2a 0xe1c009401180e2 0x25ac71c82030656) (w 0x341e186790022 0x112c1aa800b0012 0xc00280710082 0x2212001c0010666)))) (q (q (q (w 0x398446240058132 0x1a004c3bd03c6 0x333c01182f3039e 0x1cfc0d084ef0a3a) (w 0x1d343a5870d142a 0xd4475f8c9d1bb6 0x7ec519800904ba 0x1d4c37c804f000a)) (q (w 0xfa472e88310c16 0x11d404385cd0236 0xe9c20583d902f6 0x12c1de81e307ba) (w 0x1600083330006 0xe9c1bc80851609 0x4199835d000a 0x10b407240078006))) (q (q (w 0x158c1f884af085e 0xe1401f80390d36 0x3c12484470722 0x285428e844d065a) (w 0x1c08d83970e9a 0x14ac58283ef04c6 0x78c002837909fa 0x19cc20583dd06ba)) (q (w 0x5ec1d3804b077a 0x1600080030666 0xf413c85610d35 0xd741ec80710082) (w 0xc0008333000a 0x182c3fb8084800f 0xa1c0b2833f044e 0xf46cd80071356))))) (q (w 0x112c005835d06aa 0xf6400280710082 0x5ec00083330006 0x642) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h42 h44 h46 h50 h52 h56 h58 h59 h63 h64 h94 h111 h117 h120 h122 h123 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3840,(R u1 Z5 1),(R u1 Z5 1)⟩,Z774,(R u27 Z1559 27),(R u37 Z2710 37)⟩,⟨⟨Z186,Z3949,Z186,Z186⟩,Z907,(R Z1841 u52 52),(R u57 Z3111 57)⟩,⟨⟨Z440,(R Z4028 u50 50),Z440,Z440⟩,Z1109,(R Z2061 u120 120),Z3439⟩,⟨⟨Z599,Z4128,Z599,Z599⟩,(R u57 (R u27 Z1250 27) 57),Z2383,Z3644⟩⟩,⟨⟨⟨Z35,Z3876,Z35,Z35⟩,Z797,(R (R Z1627 u28 28) u30 30),Z2798⟩,⟨⟨(R Z296 u69 69),Z3969,(R Z296 u69 69),(R Z296 u69 69)⟩,Z950,(R u37 Z1880 37),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z467,Z4063,Z467,Z467⟩,(R u7 Z1145 7),Z2188,Z3491⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4155 u50 50),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1328,(R Z2487 u128 128),Z3690⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3908,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u1 Z830 1),(R u37 (R u1 Z1677 1) 37),(R u56 Z2875 56)⟩,⟨⟨Z334,Z3988,Z334,Z334⟩,Z1017,(R u37 Z1915 37),Z3331⟩,⟨⟨Z515,Z4082,Z515,Z515⟩,Z1183,Z2257,Z3534⟩,⟨(R Z703 u94 94),Z1435,(R Z2591 u122 122),Z3754⟩⟩,⟨⟨⟨Z156,Z3930,Z156,Z156⟩,Z878,(R Z1763 u106 106),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z369 71),Z4009,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1051,(R u101 (R u71 Z1988 71) 101),Z3385⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4104,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1203,(R u101 Z2307 101),Z3593⟩,⟨(R u71 Z742 71),(R Z1472 u30 30),(R Z2645 u123 123),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R u1 Z17 1),(R u1 Z17 1)⟩,Z778,Z1581,Z2722⟩,⟨⟨Z191,(R Z3954 u50 50),Z191,Z191⟩,Z911,Z1846,(R Z3129 u63 63)⟩,⟨⟨(R u42 Z447 42),(R Z4033 u63 63),(R u42 Z447 42),(R u42 Z447 42)⟩,Z1121,(R u57 (R u42 Z2074 42) 57),Z3449⟩,⟨⟨(R Z625 u5 5),Z4140,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u121 Z1270 121),(R Z2408 u63 63),Z3652⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,Z801,(R (R Z1631 u28 28) u64 64),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R u7 Z314 7),(R Z3974 u50 50),(R u7 Z314 7),(R u7 Z314 7)⟩,Z970,(R u101 Z1889 101),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z478,Z4067,Z478,Z478⟩,(R u71 Z1158 71),(R (R Z2195 u44 44) u59 59),Z3505⟩,⟨⟨Z680,Z4160,Z680,Z680⟩,(R (R Z1339 u94 94) u122 122),(R Z2511 u50 50),Z3710⟩⟩,⟨⟨⟨Z87,Z3913,Z87,Z87⟩,(R u65 Z845 65),(R u101 (R u65 Z1703 65) 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u7 Z340 7),(R Z3993 u50 50),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1021,(R u101 Z1936 101),Z3339⟩,⟨⟨Z532,Z4088,Z532,Z532⟩,(R u56 Z1189 56),Z2267,Z3566⟩,⟨(R u7 Z710 7),Z1439,Z2606,Z3759⟩⟩,⟨⟨⟨Z160,Z3936,Z160,Z160⟩,Z891,Z1788,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z389 1),Z4014,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1073 u69 69) u117 117),(R u56 Z2023 56),Z3401⟩,⟨⟨Z583,Z4111,Z583,Z583⟩,Z1219,Z2358,Z3613⟩,⟨Z758,Z1490,Z2677,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R u65 Z22 65),(R u65 Z22 65)⟩,Z785,Z1589,Z2762⟩,⟨⟨(R Z270 u5 5),Z3960,(R Z270 u5 5),(R Z270 u5 5)⟩,Z921,Z1861,(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64)⟩,⟨⟨(R u42 Z453 42),Z4053,(R u42 Z453 42),(R u42 Z453 42)⟩,(R Z1127 u94 94),(R u121 Z2109 121),Z3469⟩,⟨⟨Z631,Z4145,Z631,Z631⟩,(R Z1282 u91 91),(R (R Z2457 u44 44) u46 46),Z3658⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3898,(R u1 Z44 1),(R u1 Z44 1)⟩,Z806,(R Z1653 u94 94),(R u56 Z2813 56)⟩,⟨⟨(R u71 Z319 71),(R Z3979 u63 63),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z991 u28 28),(R u101 Z1898 101),Z3321⟩,⟨⟨(R Z490 u106 106),Z4072,(R Z490 u106 106),(R Z490 u106 106)⟩,(R u71 Z1167 71),(R (R Z2217 u111 111) u123 123),Z3512⟩,⟨⟨Z687,(R Z4167 u63 63),Z687,Z687⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z2537 u117 117),Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3919,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u65 Z856 65),(R u42 Z1727 42),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z344 7),Z3999,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1027,(R u101 Z1940 101),Z3353⟩,⟨⟨Z546,(R Z4092 u50 50),Z546,Z546⟩,(R u56 Z1195 56),(R Z2271 u106 106),Z3572⟩,⟨(R u7 Z719 7),(R Z1443 u91 91),(R (R Z2616 u52 52) u59 59),Z3763⟩⟩,⟨⟨⟨Z164,Z3940,Z164,Z164⟩,Z897,Z1814,Z3098⟩,⟨⟨(R u65 Z418 65),Z4019,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1097 u30 30),(R u56 Z2030 56),Z3425⟩,⟨⟨Z588,Z4117,Z588,Z588⟩,(R Z1231 u120 120),Z2370,Z3617⟩,⟨Z764,(R (R Z1497 u94 94) u125 125),Z2687,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3870,(R u65 Z31 65),(R u65 Z31 65)⟩,Z791,(R Z1604 u91 91),Z2773⟩,⟨⟨Z288,Z3965,Z288,Z288⟩,(R u27 Z935 27),Z1868,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨(R u42 Z458 42),Z4058,(R u42 Z458 42),(R u42 Z458 42)⟩,(R u7 Z1137 7),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3475⟩,⟨⟨Z644,Z4150,Z644,Z644⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2482 u111 111) u128 128),Z3665⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3902,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u1 Z817 1),(R (R Z1658 u94 94) u128 128),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u71 Z328 71),Z3984,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z996 u28 28) u52 52),(R u37 Z1908 37),Z3325⟩,⟨⟨(R u27 Z499 27),Z4077,(R u27 Z499 27),(R u27 Z499 27)⟩,(R u71 Z1174 71),(R (R Z2222 u111 111) u123 123),Z3522⟩,⟨(R Z699 u94 94),Z1431,Z2580,Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3925,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z866,Z1757,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z365 71),Z4004,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1044 u5 5),(R u37 (R u7 Z1962 7) 37),Z3373⟩,⟨⟨Z557,Z4100,Z557,Z557⟩,Z1199,Z2276,Z3578⟩,⟨(R u7 Z725 7),(R Z1468 u30 30),Z2626,Z3786⟩⟩,⟨⟨⟨Z182,Z3945,Z182,Z182⟩,Z903,Z1822,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u65 Z427 65),Z4023,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1103,Z2052,Z3433⟩,⟨⟨Z595,Z4122,Z595,Z595⟩,(R u57 Z1242 57),(R Z2377 u106 106),Z3632⟩,⟨Z770,(R u27 Z1554 27),(R Z2694 u120 120),Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3841,(R u1 Z6 1),(R u1 Z6 1)⟩,Z775,(R u27 Z1564 27),(R u37 Z2712 37)⟩,⟨⟨Z187,Z3950,Z187,Z187⟩,Z908,(R (R Z1842 u44 44) u52 52),(R u57 Z3112 57)⟩,⟨⟨Z441,Z4029,Z441,Z441⟩,Z1112,Z2064,Z3443⟩,⟨⟨Z602,Z4129,Z602,Z602⟩,(R u57 (R u27 Z1251 27) 57),Z2389,Z3645⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R u1 Z36 1),(R u1 Z36 1)⟩,Z798,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2799⟩,⟨⟨(R Z298 u69 69),Z3970,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z964 u91 91),(R u37 Z1883 37),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z469,(R Z4064 u63 63),Z469,Z469⟩,(R u7 Z1146 7),(R (R Z2191 u44 44) u59 59),Z3495⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4156 u50 50),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R (R Z1336 u94 94) u122 122),Z2488,Z3696⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3909,(R u65 Z69 65),(R u65 Z69 65)⟩,Z833,(R u37 (R u1 Z1678 1) 37),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z336 7),Z3989,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1018,(R u101 Z1933 101),Z3333⟩,⟨⟨Z520,Z4083,Z520,Z520⟩,Z1184,Z2258,Z3545⟩,⟨(R Z704 u94 94),Z1436,(R Z2592 u122 122),Z3756⟩⟩,⟨⟨⟨Z157,Z3933,Z157,Z157⟩,Z881,Z1765,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z370 71),Z4010,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1054,(R u101 (R u71 Z1997 71) 101),Z3386⟩,⟨⟨Z573,Z4106,Z573,Z573⟩,Z1209,(R u101 Z2311 101),Z3596⟩,⟨(R u71 Z745 71),Z1484,(R Z2646 u123 123),Z3820⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3860,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z779,Z1582,Z2753⟩,⟨⟨Z264,Z3957,Z264,Z264⟩,Z913,Z1850,Z3158⟩,⟨⟨(R u42 Z450 42),Z4050,(R u42 Z450 42),(R u42 Z450 42)⟩,(R Z1123 u94 94),(R u57 Z2076 57),Z3452⟩,⟨⟨Z626,(R Z4141 u50 50),Z626,Z626⟩,(R u121 Z1271 121),Z2435,Z3653⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3895,(R u1 Z40 1),(R u1 Z40 1)⟩,Z802,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2806⟩,⟨⟨(R u7 Z315 7),Z3975,(R u7 Z315 7),(R u7 Z315 7)⟩,Z971,(R u101 Z1890 101),Z3317⟩,⟨⟨Z480,Z4068,Z480,Z480⟩,(R u71 Z1161 71),Z2198,Z3508⟩,⟨⟨Z682,(R Z4161 u63 63),Z682,Z682⟩,(R (R Z1340 u94 94) u122 122),(R u121 Z2516 121),Z3712⟩⟩,⟨⟨⟨Z88,Z3914,Z88,Z88⟩,(R u65 Z847 65),(R u101 (R u65 Z1704 65) 101),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z341 7),Z3996,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1022,(R u101 Z1937 101),Z3341⟩,⟨⟨(R Z540 u91 91),Z4089,(R Z540 u91 91),(R Z540 u91 91)⟩,(R u56 Z1191 56),Z2268,Z3568⟩,⟨(R u7 Z713 7),Z1440,Z2610,Z3760⟩⟩,⟨⟨⟨Z161,(R Z3937 u63 63),Z161,Z161⟩,Z892,Z1791,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z398 1),Z4015,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1075 u69 69) u117 117),(R u56 Z2025 56),Z3415⟩,⟨⟨Z584,Z4112,Z584,Z584⟩,Z1220,Z2359,Z3614⟩,⟨Z759,(R Z1494 u94 94),Z2681,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R u65 Z23 65),(R u65 Z23 65)⟩,Z787,Z1594,(R u56 Z2767 56)⟩,⟨⟨Z284,Z3961,Z284,Z284⟩,(R u27 Z922 27),Z1865,(R (R (R Z3183 u30 30) u46 46) u58 58)⟩,⟨⟨(R u42 Z455 42),Z4054,(R u42 Z455 42),(R u42 Z455 42)⟩,(R Z1128 u94 94),(R Z2112 u106 106),Z3470⟩,⟨⟨Z632,(R Z4146 u63 63),Z632,Z632⟩,Z1288,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3660⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3899,(R u1 Z45 1),(R u1 Z45 1)⟩,Z808,(R (R Z1654 u94 94) u128 128),(R Z2832 u63 63)⟩,⟨⟨(R u71 Z320 71),Z3980,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z992 u28 28) u52 52),(R (R u101 (R Z1904 u69 69) 101) u117 117),Z3322⟩,⟨⟨(R Z491 u106 106),(R Z4073 u50 50),(R Z491 u106 106),(R Z491 u106 106)⟩,(R u71 Z1169 71),(R (R Z2219 u111 111) u123 123),Z3514⟩,⟨Z691,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2568,Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3920,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z859,(R Z1735 u50 50),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z362 71),Z4001,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1028,(R u101 Z1941 101),Z3357⟩,⟨⟨Z547,Z4097,Z547,Z547⟩,Z1196,(R Z2272 u106 106),Z3574⟩,⟨(R u7 Z720 7),(R Z1444 u91 91),(R (R Z2618 u52 52) u59 59),Z3764⟩⟩,⟨⟨⟨Z178,Z3941,Z178,Z178⟩,Z899,Z1817,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z421 65),Z4020,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1098 u30 30),(R u56 Z2031 56),Z3427⟩,⟨⟨Z591,Z4118,Z591,Z591⟩,(R Z1233 u120 120),Z2371,Z3618⟩,⟨Z765,(R (R Z1498 u94 94) u125 125),Z2688,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,Z794,(R Z1605 u91 91),(R Z2778 u50 50)⟩,⟨⟨Z290,Z3966,Z290,Z290⟩,Z940,Z1870,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨(R u42 Z459 42),(R Z4059 u50 50),(R u42 Z459 42),(R u42 Z459 42)⟩,(R u7 Z1139 7),(R (R (R u42 Z2142 42) u46 46) u58 58),Z3477⟩,⟨⟨(R Z647 u69 69),Z4151,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1313 u30 30) u58 58),(R (R Z2484 u111 111) u128 128),Z3666⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3903,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u1 Z819 1),Z1659,(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R u71 Z330 71),Z3985,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1002,(R u37 Z1909 37),Z3327⟩,⟨⟨(R u27 Z503 27),(R Z4078 u63 63),(R u27 Z503 27),(R u27 Z503 27)⟩,(R u71 Z1175 71),Z2254,Z3524⟩,⟨Z700,Z1432,(R Z2588 u122 122),Z3724⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3926,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z869,(R Z1759 u106 106),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z366 71),Z4005,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1971 7) 37),Z3380⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4101 u63 63),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u56 Z1200 56),(R u37 Z2287 37),Z3579⟩,⟨(R u71 Z733 71),(R Z1469 u30 30),(R Z2641 u123 123),Z3789⟩⟩,⟨⟨⟨Z183,Z3946,Z183,Z183⟩,Z904,Z1825,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u65 Z428 65),Z4024,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1105,Z2055,Z3434⟩,⟨⟨Z596,Z4123,Z596,Z596⟩,(R u57 Z1244 57),(R Z2378 u106 106),Z3633⟩,⟨Z771,Z1555,(R Z2696 u120 120),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3854,(R u1 Z10 1),(R u1 Z10 1)⟩,Z776,(R u27 Z1565 27),(R u37 Z2714 37)⟩,⟨⟨Z189,Z3952,Z189,Z189⟩,Z909,(R (R Z1843 u44 44) u52 52),(R u57 Z3123 57)⟩,⟨⟨(R u42 Z444 42),Z4031,(R u42 Z444 42),(R u42 Z444 42)⟩,Z1115,(R u57 (R u42 Z2067 42) 57),Z3445⟩,⟨⟨Z605,(R Z4130 u63 63),Z605,Z605⟩,(R u57 Z1253 57),Z2404,Z3647⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R u1 Z37 1),(R u1 Z37 1)⟩,Z799,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨(R u7 Z305 7),Z3972,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z968 u91 91),(R u37 Z1885 37),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z472,Z4065,Z472,Z472⟩,(R u7 Z1148 7),(R (R Z2193 u44 44) u59 59),Z3500⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4157 u50 50) u63 63),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R (R Z1337 u94 94) u122 122),(R u57 Z2499 57),Z3707⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3910,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z840 65),(R u101 (R u65 Z1692 65) 101),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z338 7),Z3991,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1019,(R u101 Z1934 101),Z3335⟩,⟨⟨Z523,Z4084,Z523,Z523⟩,(R u56 Z1186 56),Z2259,Z3563⟩,⟨Z705,Z1437,(R Z2593 u122 122),Z3757⟩⟩,⟨⟨⟨Z158,Z3934,Z158,Z158⟩,(R Z887 u50 50),Z1773,Z3052⟩,⟨⟨Z386,(R Z4011 u50 50),Z386,Z386⟩,Z1060,(R u101 (R u71 Z2000 71) 101),Z3388⟩,⟨⟨Z579,Z4107,Z579,Z579⟩,Z1210,(R u101 Z2320 101),Z3608⟩,⟨(R u71 Z748 71),Z1485,Z2675,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,Z780,Z1583,(R u56 Z2755 56)⟩,⟨⟨Z267,Z3958,Z267,Z267⟩,Z917,Z1852,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z451,Z4051,Z451,Z451⟩,(R Z1124 u94 94),(R u121 Z2102 121),Z3456⟩,⟨⟨Z628,Z4142,Z628,Z628⟩,(R u121 Z1279 121),Z2444,Z3654⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3896,(R u1 Z41 1),(R u1 Z41 1)⟩,Z803,Z1637,(R u56 Z2807 56)⟩,⟨⟨(R u7 Z316 7),Z3977,(R u7 Z316 7),(R u7 Z316 7)⟩,Z973,(R u101 Z1891 101),Z3318⟩,⟨⟨Z483,Z4069,Z483,Z483⟩,(R u71 Z1163 71),Z2200,Z3509⟩,⟨⟨Z683,Z4165,Z683,Z683⟩,(R u27 Z1352 27),(R u121 Z2523 121),Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3915,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u65 Z849 65),Z1712,(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z342 7),Z3997,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1023,(R u101 Z1938 101),Z3351⟩,⟨⟨(R Z543 u91 91),Z4090,(R Z543 u91 91),(R Z543 u91 91)⟩,Z1193,Z2269,Z3569⟩,⟨(R u7 Z714 7),(R Z1441 u91 91),Z2613,Z3761⟩⟩,⟨⟨⟨Z162,(R Z3938 u63 63),Z162,Z162⟩,Z894,Z1799,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z410,(R Z4016 u63 63),Z410,Z410⟩,Z1076,(R u56 Z2028 56),Z3417⟩,⟨⟨Z585,(R Z4113 u63 63),Z585,Z585⟩,Z1222,Z2365,Z3615⟩,⟨Z761,(R (R Z1495 u94 94) u125 125),Z2682,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,Z788,Z1595,(R u56 Z2768 56)⟩,⟨⟨Z285,Z3962,Z285,Z285⟩,(R u27 Z926 27),Z1866,(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64)⟩,⟨⟨(R u42 Z456 42),Z4055,(R u42 Z456 42),(R u42 Z456 42)⟩,(R u7 Z1132 7),(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3471⟩,⟨⟨Z635,(R Z4147 u50 50),Z635,Z635⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2460 u44 44) u64 64),Z3661⟩⟩,⟨⟨⟨Z61,Z3900,Z61,Z61⟩,Z811,(R (R Z1655 u94 94) u128 128),Z2850⟩,⟨⟨(R u71 Z321 71),Z3981,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z994 u28 28) u52 52),Z1905,Z3323⟩,⟨⟨Z493,Z4074,Z493,Z493⟩,(R u71 Z1171 71),(R Z2220 u123 123),Z3515⟩,⟨Z693,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2573,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3923,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z864,Z1750,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z363 71),Z4002,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1030,Z1957,Z3359⟩,⟨⟨Z548,Z4098,Z548,Z548⟩,(R u56 Z1197 56),(R Z2273 u106 106),Z3575⟩,⟨(R u7 Z722 7),(R Z1445 u91 91),(R (R Z2619 u52 52) u59 59),Z3774⟩⟩,⟨⟨⟨Z179,Z3942,Z179,Z179⟩,Z901,Z1818,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z422 65),Z4021,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1100 u30 30),Z2033,Z3430⟩,⟨⟨Z593,(R Z4120 u50 50),Z593,Z593⟩,Z1235,Z2375,Z3619⟩,⟨Z768,(R Z1499 u125 125),Z2689,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3874,(R u65 Z33 65),(R u65 Z33 65)⟩,Z795,Z1606,Z2796⟩,⟨⟨Z291,Z3967,Z291,Z291⟩,Z944,(R u37 Z1873 37),(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨⟨(R u42 Z460 42),Z4060,(R u42 Z460 42),(R u42 Z460 42)⟩,(R u7 Z1141 7),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3488⟩,⟨⟨(R Z651 u69 69),(R Z4152 u63 63),(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2485 u111 111) u128 128),Z3668⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3904,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u1 Z821 1),(R u37 (R u1 Z1666 1) 37),(R u56 Z2863 56)⟩,⟨⟨(R u71 Z331 71),Z3986,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1004,(R u37 Z1911 37),Z3328⟩,⟨⟨(R u27 Z509 27),Z4079,(R u27 Z509 27),(R u27 Z509 27)⟩,Z1177,Z2255,Z3528⟩,⟨(R Z701 u94 94),Z1433,(R Z2589 u122 122),Z3752⟩⟩,⟨⟨⟨Z141,(R Z3927 u50 50),Z141,Z141⟩,Z875,(R Z1760 u106 106),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z367 71),Z4006,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1049 u5 5),(R u37 (R u7 Z1973 7) 37),Z3382⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4102 u63 63),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u56 Z1201 56),(R u37 Z2291 37),Z3589⟩,⟨(R u71 Z736 71),(R Z1470 u30 30),(R Z2642 u123 123),Z3801⟩⟩,⟨⟨⟨Z184,Z3947,Z184,Z184⟩,Z905,Z1831,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R u65 Z431 65),Z4026,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1106,(R Z2058 u120 120),Z3436⟩,⟨⟨Z597,Z4126,Z597,Z597⟩,(R u57 Z1245 57),(R Z2380 u106 106),Z3635⟩,⟨Z772,Z1556,(R Z2698 u120 120),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R u1 Z15 1),(R u1 Z15 1)⟩,Z777,(R Z1577 u63 63),(R u37 Z2716 37)⟩,⟨⟨Z190,Z3953,Z190,Z190⟩,Z910,(R (R Z1844 u44 44) u52 52),(R u57 Z3124 57)⟩,⟨⟨Z446,Z4032,Z446,Z446⟩,Z1118,(R u57 (R u42 Z2070 42) 57),Z3446⟩,⟨⟨(R Z621 u5 5),(R Z4131 u63 63),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u121 Z1268 121),(R Z2406 u63 63),Z3651⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,(R u1 Z38 1),(R u1 Z38 1)⟩,Z800,(R (R Z1630 u30 30) u64 64),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨(R u7 Z306 7),Z3973,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z969 u91 91),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨Z477,Z4066,Z477,Z477⟩,(R u7 Z1149 7),(R (R Z2194 u44 44) u59 59),Z3501⟩,⟨⟨Z679,Z4159,Z679,Z679⟩,(R Z1338 u122 122),(R u57 Z2503 57),Z3708⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3912,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u65 Z843 65),(R u101 (R u65 Z1698 65) 101),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨(R u7 Z339 7),Z3992,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1020,(R u101 Z1935 101),Z3337⟩,⟨⟨Z526,Z4087,Z526,Z526⟩,Z1187,Z2266,Z3564⟩,⟨(R u7 Z707 7),Z1438,Z2594,Z3758⟩⟩,⟨⟨⟨Z159,Z3935,Z159,Z159⟩,(R Z889 u50 50),Z1787,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z387,Z4012,Z387,Z387⟩,(R (R Z1072 u69 69) u117 117),Z2011,Z3390⟩,⟨⟨Z581,(R Z4108 u50 50),Z581,Z581⟩,Z1213,(R (R Z2325 u111 111) u125 125),Z3610⟩,⟨(R Z754 u111 111),Z1487,Z2676,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R u65 Z21 65),(R u65 Z21 65)⟩,Z782,Z1588,(R u56 Z2757 56)⟩,⟨⟨(R Z269 u5 5),(R Z3959 u63 63),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u27 Z919 27),Z1855,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z452,Z4052,Z452,Z452⟩,(R Z1126 u94 94),(R u121 Z2106 121),Z3458⟩,⟨⟨Z629,Z4144,Z629,Z629⟩,(R u121 Z1280 121),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3656⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3897,(R u1 Z43 1),(R u1 Z43 1)⟩,Z804,Z1638,(R u56 Z2810 56)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3978,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z982,(R u101 Z1895 101),Z3319⟩,⟨⟨(R Z488 u106 106),Z4071,(R Z488 u106 106),(R Z488 u106 106)⟩,(R u71 Z1165 71),Z2205,Z3510⟩,⟨⟨Z685,(R Z4166 u63 63),Z685,Z685⟩,(R u27 Z1358 27),(R u121 Z2529 121),Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3916,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u65 Z851 65),(R u42 Z1723 42),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z343 7),(R Z3998 u63 63),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1025,(R u101 Z1939 101),Z3352⟩,⟨⟨(R Z545 u91 91),(R Z4091 u50 50),(R Z545 u91 91),(R Z545 u91 91)⟩,Z1194,(R Z2270 u106 106),Z3570⟩,⟨(R u7 Z716 7),(R Z1442 u91 91),(R (R Z2615 u52 52) u59 59),Z3762⟩⟩,⟨⟨⟨Z163,Z3939,Z163,Z163⟩,Z895,Z1813,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z415 65),Z4018,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1080,Z2029,Z3424⟩,⟨⟨Z586,Z4116,Z586,Z586⟩,Z1225,Z2369,Z3616⟩,⟨Z762,(R (R Z1496 u94 94) u125 125),Z2683,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,Z790,(R Z1600 u91 91),(R u56 Z2769 56)⟩,⟨⟨Z287,Z3964,Z287,Z287⟩,(R u27 Z932 27),Z1867,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z457,Z4057,Z457,Z457⟩,(R u7 Z1135 7),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3472⟩,⟨⟨Z637,Z4148,Z637,Z637⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3663⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3901,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u1 Z814 1),(R (R Z1656 u94 94) u128 128),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨(R u71 Z327 71),Z3983,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z995 u28 28) u52 52),(R u37 Z1906 37),Z3324⟩,⟨⟨(R u27 Z496 27),Z4076,(R u27 Z496 27),(R u27 Z496 27)⟩,(R u71 Z1172 71),(R (R Z2221 u111 111) u123 123),Z3521⟩,⟨Z696,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2579,Z3721⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3924,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z865,Z1754,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z364 71),Z4003,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1032,Z1958,Z3372⟩,⟨⟨Z551,Z4099,Z551,Z551⟩,(R u56 Z1198 56),(R Z2275 u106 106),Z3577⟩,⟨(R u7 Z723 7),Z1447,Z2621,Z3784⟩⟩,⟨⟨⟨Z181,Z3944,Z181,Z181⟩,Z902,Z1819,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z424 65),Z4022,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1102 u30 30),Z2048,Z3432⟩,⟨⟨Z594,(R Z4121 u50 50),Z594,Z594⟩,(R u57 (R u27 Z1239 27) 57),(R Z2376 u106 106),Z3620⟩,⟨Z769,Z1553,Z2693,Z3831⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3875,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z796,Z1614,Z2797⟩,⟨⟨Z293,Z3968,Z293,Z293⟩,Z947,(R u37 Z1879 37),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨Z461,Z4062,Z461,Z461⟩,(R u7 Z1143 7),Z2170,Z3489⟩,⟨⟨Z652,(R Z4153 u50 50),Z652,Z652⟩,Z1317,(R (R Z2486 u111 111) u128 128),Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3907,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u1 Z823 1),(R u37 (R u1 Z1672 1) 37),(R u56 Z2869 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3987,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1014,(R u37 Z1912 37),Z3330⟩,⟨⟨(R u27 Z512 27),Z4080,(R u27 Z512 27),(R u27 Z512 27)⟩,Z1182,Z2256,Z3531⟩,⟨(R Z702 u94 94),Z1434,Z2590,Z3753⟩⟩,⟨⟨⟨Z155,(R Z3928 u50 50),Z155,Z155⟩,Z876,(R Z1762 u106 106),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z368 71),Z4007,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1050,(R u37 (R u7 Z1974 7) 37),Z3384⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4103,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u56 Z1202 56),(R u37 Z2294 37),Z3591⟩,⟨(R u71 Z739 71),(R Z1471 u30 30),(R Z2644 u123 123),Z3810⟩⟩,⟨⟨⟨Z185,Z3948,Z185,Z185⟩,Z906,(R (R Z1839 u44 44) u52 52),(R u57 Z3110 57)⟩,⟨⟨Z436,Z4027,Z436,Z436⟩,Z1108,(R Z2060 u120 120),Z3437⟩,⟨⟨Z598,Z4127,Z598,Z598⟩,(R u57 (R u27 Z1248 27) 57),(R Z2381 u106 106),Z3641⟩,⟨Z773,(R u27 Z1558 27),(R u37 Z2703 37),Z3837⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
