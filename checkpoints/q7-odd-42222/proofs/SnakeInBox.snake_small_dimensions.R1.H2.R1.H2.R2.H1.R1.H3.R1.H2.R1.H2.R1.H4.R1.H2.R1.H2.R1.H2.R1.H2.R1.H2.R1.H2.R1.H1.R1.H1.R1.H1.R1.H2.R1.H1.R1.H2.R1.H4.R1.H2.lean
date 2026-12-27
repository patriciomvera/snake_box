import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 136350985551916) (lf 286725) (lf 286725)) (lf 56628003282983) (lf 186922480205844) (lf 3162383)) (node (node (lf 385041) (lf 138552827412566) (lf 385041) (lf 385041)) (lf 3288719401) (lf 53332690001951) (lf 3350935)) (node (lf 87421443301523) (lf 35738356244511) (lf 128108608430249) (lf 3441003)) (node (lf 53328528793625) (lf 119311039013061) (lf 1859763) (lf 16643981319))) (node (node (node (lf 2483101701) (lf 12885450816) (lf 2483101701) (lf 2483101701)) (lf 1333088032240467976) (lf 118761685827734) (lf 3522841)) (node (node (lf 5435957257) (lf 17047715964) (lf 5435957257) (lf 5435957257)) (lf 106114751733905) (lf 123709555343520) (lf 3424585)) (node (lf 7969714099905612644488) (lf 175926223028256) (lf 8389501035) (lf 3391859)) (node (lf 106113677910169) (lf 1679437) (lf 16712007864) (lf 123155503644696))) (node (node (node (lf 1122439) (lf 14362894422) (lf 1122439) (lf 1122439)) (lf 32438613270563) (lf 6241869851) (lf 3211559)) (node (lf 12013723795) (lf 170432221659174) (lf 1603340847750594628) (lf 3539285)) (node (lf 120407060603027) (lf 6778593349) (lf 139104127590605) (lf 3391869)) (node (lf 6644129827) (lf 647239) (lf 1711436586065690716) (lf 123155772080156))) (node (node (node (lf 110511187370117) (lf 136352864600136) (lf 110511187370117) (lf 110511187370117)) (lf 7449485359) (lf 6510321693) (lf 3391797)) (node (lf 1946329093) (lf 1414197357163397146) (lf 13208400242012121219142) (lf 3473761)) (node (lf 2080595991) (lf 98531217821735768159698950) (lf 7449747505) (lf 12483354682)) (node (lf 55528088969221) (lf 123709085524113) (lf 3293443) (lf 125355600674856)))) (node (node (node (node (lf 1204357) (lf 12482797626) (lf 1204357) (lf 1204357)) (lf 6912598055) (lf 65427317907527) (lf 3293455)) (node (node (lf 647215) (lf 136354475212896) (lf 647215) (lf 647215)) (lf 3288703017) (lf 53332690051153) (lf 3473729)) (node (lf 963857191810515078) (lf 4228341791) (lf 136904835670185) (lf 3244399)) (node (lf 53328528777241) (lf 8560262138234951729288) (lf 991351) (lf 2080775))) (node (node (node (lf 4630683653) (lf 13893107776) (lf 4630683653) (lf 4630683653)) (lf 97318121824393) (lf 123709622509721) (lf 3326235)) (node (lf 14026940557) (lf 102266595197074) (lf 7181475939) (lf 3162443)) (node (lf 7969822190145161560200) (lf 12953575585) (lf 68726792478765) (lf 3252619)) (node (lf 123705863938201) (lf 7315497029) (lf 8389615723) (lf 138548666662936))) (node (node (node (lf 1122313) (lf 15302418532) (lf 1122313) (lf 1122313)) (lf 10994520702001000833058) (lf 8255135771) (lf 3408169)) (node (lf 15944596496403) (lf 1396180759831953430) (lf 1603340847750348836) (lf 3473751)) (node (lf 51129237069845) (lf 6778560517) (lf 130307430383788) (lf 3506557)) (node (lf 11476983971) (lf 1695943) (lf 2089198) (lf 138548935098396))) (node (node (node (lf 110512261177481) (lf 15033172047) (lf 110512261177481) (lf 110512261177481)) (lf 4228243495) (lf 6241755165) (lf 3522869)) (node (lf 86321931657349) (lf 12550774941) (lf 131407277777095) (lf 3342691)) (node (lf 6375596055) (lf 8486466157489704943750) (lf 1657385143260282928) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 712787) (lf 3449251) (lf 17047027752)))) (node (node (node (node (lf 1335431) (lf 13893058618) (lf 1335431) (lf 1335431)) (lf 783718705347707014) (lf 12618104422856248672278) (lf 3211543)) (node (node (lf 1433745) (lf 136354743648356) (lf 1433745) (lf 1433745)) (lf 35737416572945) (lf 12986944728738600452128) (lf 3178821)) (node (lf 18143619768329) (lf 140200686117023) (lf 7315742819) (lf 3375473)) (node (lf 35736342700049) (lf 745551) (lf 2039929) (lf 94568200896536))) (node (node (node (lf 11074183301) (lf 126456722931776) (lf 11074183301) (lf 11074183301)) (lf 8560118009301034123428) (lf 136904298930377) (lf 3244321)) (node (lf 14027202705) (lf 20669825044) (lf 106993846205060452603936802) (lf 3293515)) (node (lf 50031738724379) (lf 680003) (lf 8389501005) (lf 3449251)) (node (lf 123705863905425) (lf 14027432133) (lf 8255135803) (lf 102265050841116))) (node (node (node (lf 40133852274697) (lf 16913031292) (lf 40133852274697) (lf 40133852274697)) (lf 11068532859376786292772) (lf 6510321755) (lf 3522857)) (node (lf 1946329107) (lf 136901614182553) (lf 1062977070778040484) (lf 3211615)) (node (lf 10478164980977407000588) (lf 125907571875973) (lf 7449960495) (lf 10201653272)) (node (lf 55528088969251) (lf 6510223437) (lf 17114710206) (lf 105564391079976))) (node (node (node (lf 24740957921293) (lf 16912449615) (lf 24740957921293) (lf 24740957921293)) (lf 11745452199) (lf 123709890977949) (lf 3473719)) (node (lf 47830433718291) (lf 16980123821) (lf 1044962122311188646) (lf 3457381)) (node (lf 12819095707) (lf 44535120437257) (lf 1007735) (lf 1695879)) (node (lf 125905424130181) (lf 14698602707) (lf 3178761) (lf 13087637548)))) (node (node (node (node (lf 873787397950718084) (lf 126456320278586) (lf 873787397950718084) (lf 873787397950718084)) (lf 22542605918217) (lf 119311441748167) (lf 3408153)) (node (node (lf 1140957193) (lf 138553901154406) (lf 1140957193) (lf 1140957193)) (lf 97318524526761) (lf 1585320401323032608) (lf 3227975)) (node (lf 1261025489527668744) (lf 1581121) (lf 7181459499) (lf 3482023)) (node (lf 87045020344130017658339344) (lf 876635) (lf 25233924214) (lf 13087473688))) (node (node (node (lf 73735) (lf 13422362691) (lf 73735) (lf 73735)) (lf 8560118009301034107016) (lf 1117015867454570696) (lf 3178789)) (node (lf 1812127763) (lf 7986470951) (lf 1876069) (lf 3391829)) (node (lf 10404369013426501148690) (lf 1728707) (lf 68726792429613) (lf 3187075)) (node (lf 2617548835) (lf 14832738501) (lf 1711436586065690716) (lf 109961632350236))) (node (node (node (lf 79791760533807327459983364) (lf 117661166649416) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8707655931444491223180) (lf 6241869853) (lf 3440941)) (node (lf 1946361877) (lf 34638576050203) (lf 1062977070777794724) (lf 3342687)) (node (lf 2214846491) (lf 1630279) (lf 131407076245678) (lf 11275395112)) (node (lf 24741763391493) (lf 6510223377) (lf 3227907) (lf 11274936360))) (node (node (node (lf 9887797112474236461060) (lf 123159664394326) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1450033) (lf 139103322218653) (lf 3391803)) (node (lf 47830836371475) (lf 138550948757660) (lf 128108608659657) (lf 3408231)) (node (lf 18144022470681) (lf 1477224663142154248) (lf 1007699) (lf 15033491552)) (node (lf 1368103) (lf 5570600981) (lf 3326217) (lf 117659287601196))))) (node (node (node (node (node (lf 548899) (lf 138550008840236) (lf 548899) (lf 548899)) (lf 6912548903) (lf 1531274456344330260) (lf 3211535)) (node (node (lf 647185) (lf 17047404630) (lf 647185) (lf 647185)) (lf 4362477615) (lf 12913153249393756454942) (lf 3375425)) (node (lf 118207768879251) (lf 4362592303) (lf 136904835899593) (lf 3178861)) (node (lf 53330676293663) (lf 128107668971721) (lf 15168323762) (lf 16644104312))) (node (node (node (lf 4630585349) (lf 13087801408) (lf 4630585349) (lf 4630585349)) (lf 1333091880732508168) (lf 118211594469526) (lf 3195163)) (node (lf 3288604689) (lf 864788446912544936) (lf 1013430876934635680) (lf 3457353)) (node (lf 7969822190145161576596) (lf 1441187619047604256) (lf 7315742765) (lf 3473779)) (node (lf 123705863954585) (lf 5436448837) (lf 16711876792) (lf 125354526933016))) (node (node (node (lf 1237127) (lf 15033172035) (lf 1237127) (lf 1237127)) (lf 58826892337187) (lf 6376087635) (lf 3227943)) (node (lf 12013756563) (lf 170432221659158) (lf 1603340847750594596) (lf 3359063)) (node (lf 120409073885339) (lf 4899512325) (lf 139104127590573) (lf 3416479)) (node (lf 10699552938607316860963) (lf 778319) (lf 208915598770268) (lf 125354795368476))) (node (node (node (lf 110512261111941) (lf 138551887888456) (lf 110512261111941) (lf 110512261111941)) (lf 3154468903) (lf 68725987057741) (lf 3424565)) (node (lf 237589) (lf 12953542829) (lf 13208400242012121219110) (lf 3490145)) (node (lf 4228112411) (lf 127008023060679) (lf 7315529777) (lf 12885426183)) (node (lf 3020201989) (lf 941365585509941392) (lf 3326211) (lf 126455112319016)))) (node (node (node (node (lf 1335429) (lf 13087752250) (lf 1335429) (lf 1335429)) (lf 88859811084653856798556166) (lf 52232641372183) (lf 3326223)) (node (node (lf 9961593105864873607174) (lf 138553498501216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416605713) (lf 53332690051105) (lf 3506497)) (node (lf 1253401) (lf 11732417495893935505438) (lf 1049465172316979368) (lf 3285391)) (node (lf 35736342732817) (lf 8560262142083443769480) (lf 7986798679) (lf 2080903))) (node (node (node (lf 4630814725) (lf 117660629778496) (lf 4630814725) (lf 4630814725)) (lf 101716168335497) (lf 136903762043081) (lf 3490077)) (node (lf 11879456905) (lf 20669825044) (lf 6778806307) (lf 3195211)) (node (lf 1269787) (lf 869299194036617376) (lf 8389501029) (lf 3375481)) (node (lf 123705863938193) (lf 5167947789) (lf 8389615707) (lf 17046896664))) (node (node (node (lf 22541666164741) (lf 16643981379) (lf 22541666164741) (lf 22541666164741)) (lf 10994736874783114616866) (lf 104576584825608357357961242) (lf 3424553)) (node (lf 1677893651) (lf 106115288604825) (lf 130307497681093) (lf 3490135)) (node (lf 51129237069837) (lf 97926681079912863791333380) (lf 138554371571884) (lf 3539325)) (node (lf 12013854883) (lf 1958095) (lf 17114710206) (lf 17046929436))) (node (node (node (lf 110512261243017) (lf 15301640271) (lf 110512261243017) (lf 110512261243017)) (lf 7449468967) (lf 8389369885) (lf 3359031)) (node (lf 85771907383428) (lf 16980074669) (lf 131407143297191) (lf 3375461)) (node (lf 6375858207) (lf 1646665) (lf 1657385143260282928) (lf 13422362631)) (node (lf 125905424130211) (lf 745555) (lf 3482023) (lf 102266124582956)))) (node (node (node (node (lf 1335443) (lf 117660227125306) (lf 1335443) (lf 1335443)) (lf 1035923583015338118) (lf 12618104419007622332438) (lf 3227927)) (node (node (lf 1433735) (lf 138553766936676) (lf 1433735) (lf 1433735)) (lf 4362477609) (lf 1585320401457348640) (lf 3195205)) (node (lf 1261025489527685140) (lf 140200551866543) (lf 7315742763) (lf 3408241)) (node (lf 53328528744465) (lf 876623) (lf 25233924214) (lf 102264782405656))) (node (node (node (lf 13221666949) (lf 136352327729216) (lf 13221666949) (lf 13221666949)) (lf 8560081976655523119240) (lf 123709622395033) (lf 3277089)) (node (lf 7674638256168252833928) (lf 20669825044) (lf 15504023779) (lf 3342667)) (node (lf 50031738740763) (lf 811075) (lf 8389500973) (lf 3473785)) (node (lf 123708011454617) (lf 14832771277) (lf 13946297033705294348346) (lf 105563585773596))) (node (node (node (lf 40134926016521) (lf 2080835) (lf 40134926016521) (lf 40134926016521)) (lf 11068532859376786292748) (lf 68725987057755) (lf 3195179)) (node (lf 172051) (lf 105565532782744) (lf 8707908163813707907236) (lf 3244383)) (node (lf 10478164982626875768844) (lf 125907840311429) (lf 7449927727) (lf 10469212167)) (node (lf 3020202019) (lf 6510223433) (lf 3162371) (lf 11274838056))) (node (node (node (lf 42334217707533) (lf 16913129596) (lf 42334217707533) (lf 42334217707533)) (lf 16040452263) (lf 139103053766813) (lf 3506487)) (node (lf 2080579607) (lf 16980123805) (lf 1071984270166769830) (lf 3506533)) (node (lf 12819095703) (lf 1477224663142154308) (lf 974947) (lf 14362001415)) (node (lf 125905692565637) (lf 14430134419) (lf 3211529) (lf 109962706092076)))) (node (node (node (node (lf 1089541) (lf 136351925076026) (lf 1089541) (lf 1089541)) (lf 26940786663433) (lf 118761685926086) (lf 3424537)) (node (node (lf 2214731789) (lf 17047535718) (lf 2214731789) (lf 2214731789)) (lf 106114751783081) (lf 123709823844560) (lf 3342663)) (node (lf 101715631349911) (lf 35738356162593) (lf 109412288176133265261609002) (lf 3506545)) (node (lf 87046200935750735069642768) (lf 12175328519692063703106) (lf 3080313) (lf 109961363914776))) (node (node (node (lf 188423) (lf 13423370312) (lf 188423) (lf 188423)) (lf 1400875) (lf 1008925627905540248) (lf 3195173)) (node (lf 10109185061857406386195) (lf 7986470935) (lf 59930162520133) (lf 3424597)) (node (lf 87421711769747) (lf 1859779) (lf 59930162339885) (lf 3219847)) (node (lf 2885984291) (lf 15906480325) (lf 208915598884972) (lf 10469629980))) (node (node (node (lf 79791760605864921497911300) (lf 123158724870216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288719403) (lf 68725718605853) (lf 3457325)) (node (lf 1677893637) (lf 1414164371814563866) (lf 1892455) (lf 3375457)) (node (lf 2214846487) (lf 56630687899719) (lf 139654017433774) (lf 11543085063)) (node (lf 55528357437477) (lf 101553310987325458780586000) (lf 3252619) (lf 13892911144))) (node (node (node (lf 9887797121270329483268) (lf 125358687682646) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35737416622125) (lf 139103053652125) (lf 3440955)) (node (lf 5838659603) (lf 1564735) (lf 128108608659625) (lf 3457383)) (node (lf 35736342749213) (lf 1477224663142137864) (lf 811091) (lf 15301640199)) (node (lf 2751782947) (lf 6241689621) (lf 3178765) (lf 123156845821996))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17047060524) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3154436131) (lf 186923151294484) (lf 3244303)) (node (node (lf 385055) (lf 125359358771296) (lf 385055) (lf 385055)) (lf 35737416605737) (lf 12913148743045081579550) (lf 3408193)) (node (lf 118208171548823) (lf 4362592287) (lf 136904835899561) (lf 3195245)) (node (lf 18143888220177) (lf 7969930299079227113608) (lf 8121147495) (lf 16912449543))) (node (node (node (lf 4630618117) (lf 109964048269376) (lf 4630618117) (lf 4630618117)) (lf 1333091880732491784) (lf 123709622509769) (lf 3244315)) (node (lf 5436088337) (lf 864788446778294416) (lf 1859683) (lf 3490121)) (node (lf 7969822186296669536392) (lf 175926222913568) (lf 68726792478821) (lf 3506547)) (node (lf 123708011454623) (lf 7315529805) (lf 136904768684216) (lf 126454038577176))) (node (node (node (lf 1368199) (lf 15033983072) (lf 1368199) (lf 1368199)) (lf 58827831877675) (lf 8255168603) (lf 3309863)) (node (lf 7748434236364146507923) (lf 170432221462550) (lf 1603336999258325028) (lf 3408215)) (node (lf 1286173) (lf 55530236715013) (lf 130307497500845) (lf 3441021)) (node (lf 11208532131) (lf 909391) (lf 16980484317) (lf 126454307012636))) (node (node (node (lf 92919001391241) (lf 17047289928) (lf 92919001391241) (lf 92919001391241)) (lf 4228243499) (lf 68725987057693) (lf 3473717)) (node (lf 172037) (lf 12953542813) (lf 13208400238163494748198) (lf 3514795)) (node (lf 6375596059) (lf 7896134315035445444742) (lf 202317522370640) (lf 12886007872)) (node (lf 6778363941) (lf 1008921229322190992) (lf 3350935) (lf 136350717116456)))) (node (node (node (node (lf 1597573) (lf 109963645616186) (lf 1597573) (lf 1597573)) (lf 127004935774371) (lf 65427317907479) (lf 3358995)) (node (node (lf 1187975) (lf 17047486560) (lf 1187975) (lf 1187975)) (lf 4362477613) (lf 53332555735073) (lf 3522881)) (node (lf 18143619768341) (lf 140200686117051) (lf 1117020816129196200) (lf 3309935)) (node (lf 53328528777233) (lf 8560262142083443753096) (lf 974951) (lf 85772107743256))) (node (node (node (lf 10000343173) (lf 123158187999296) (lf 10000343173) (lf 10000343173)) (lf 128104984289417) (lf 119311441666201) (lf 3522845)) (node (lf 14026940553) (lf 2523172) (lf 7181492323) (lf 3244363)) (node (lf 32437673631771) (lf 565315) (lf 7315693645) (lf 3408249)) (node (lf 123708011454621) (lf 7315628109) (lf 8389615675) (lf 92369446043676))) (node (node (node (lf 40134925950981) (lf 16644595832) (lf 40134925950981) (lf 40134925950981)) (lf 10994736881380318601250) (lf 120960977617050) (lf 3457321)) (node (lf 1677893651) (lf 136902151184553) (lf 130307766132933) (lf 3539287)) (node (lf 51129505521677) (lf 125907840344261) (lf 1957999) (lf 3383707)) (node (lf 1351717) (lf 1712209) (lf 2089150) (lf 94569274638376))) (node (node (node (lf 7379382255801213173892) (lf 16643981391) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449600047) (lf 68725718491165) (lf 3408183)) (node (lf 1237015) (lf 16980074653) (lf 1071984270166999238) (lf 3391845)) (node (lf 12819112095) (lf 40136939708425) (lf 202317522141232) (lf 13422878792)) (node (lf 95119098552453) (lf 679955) (lf 3514795) (lf 105564659515436)))) (node (node (node (node (lf 1597587) (lf 123157785346106) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 12618104422856248573974) (lf 3277079)) (node (node (lf 927837191354318982) (lf 17047519332) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288670225) (lf 12986944728738600452128) (lf 3227973)) (node (lf 1261021641035644936) (lf 140200551866527) (lf 7449960547) (lf 3441009)) (node (lf 53330676293657) (lf 745539) (lf 25233924214) (lf 105563317338136))) (node (node (node (lf 13221798021) (lf 138551351017536) (lf 13221798021) (lf 13221798021)) (lf 8560118005452542083208) (lf 136904298930329) (lf 3326241)) (node (lf 1543675923) (lf 20669825044) (lf 15369789603) (lf 3342673)) (node (lf 10404368998033204142098) (lf 1614019) (lf 7315497005) (lf 3506553)) (node (lf 123708011454609) (lf 15906513101) (lf 2072701) (lf 10469531676))) (node (node (node (lf 40134926082057) (lf 2080963) (lf 40134926082057) (lf 40134926082057)) (lf 11068532859376786243596) (lf 53332555816989) (lf 3244331)) (node (lf 15944596496389) (lf 136352328261800) (lf 1044961022799544484) (lf 3277151)) (node (lf 14832345237) (lf 918844288368394372) (lf 13503516619794991923246) (lf 10470088732)) (node (lf 6778298403) (lf 53331750363153) (lf 3187075) (lf 13087604776))) (node (node (node (lf 24740957888517) (lf 2080847) (lf 24740957888517) (lf 24740957888517)) (lf 16040583343) (lf 139103322218701) (lf 3522871)) (node (lf 47830836387863) (lf 16979959965) (lf 1071983720075411622) (lf 3539301)) (node (lf 855771900802187414) (lf 12101424440460528091144) (lf 974931) (lf 14362402902)) (node (lf 774711505958748292) (lf 14698569875) (lf 3227913) (lf 11543371820)))) (node (node (node (node (lf 872488965) (lf 138550948364346) (lf 872488965) (lf 872488965)) (lf 26940786647049) (lf 118761685926038) (lf 3473689)) (node (node (lf 2214731785) (lf 138555109113976) (lf 2214731785) (lf 2214731785)) (lf 106114751766697) (lf 123709823844512) (lf 3375433)) (node (lf 119307280507017) (lf 1441187619047604256) (lf 1941613) (lf 3539313)) (node (lf 87046201075363972919820304) (lf 1794243) (lf 136904835801273) (lf 10201194520))) (node (node (node (lf 319495) (lf 1597519) (lf 319495) (lf 319495)) (lf 32438747504683) (lf 1794139) (lf 3227941)) (node (lf 10134659219) (lf 7986274327) (lf 59930162520101) (lf 3473749)) (node (lf 102815008792731) (lf 1613893) (lf 68726792233005) (lf 3342715)) (node (lf 6644080675) (lf 15906611405) (lf 208915598884956) (lf 13892812828))) (node (node (node (lf 92918464454789) (lf 125357748158536) (lf 92918464454789) (lf 92918464454789)) (lf 3288719399) (lf 6510321741) (lf 3522861)) (node (lf 1677893637) (lf 1414197357364863018) (lf 65428391780423) (lf 3408225)) (node (lf 4228128799) (lf 98530627489893313900199942) (lf 7449976913) (lf 11543830572)) (node (lf 2751766533) (lf 123709085556937) (lf 3260675) (lf 117659019165736))) (node (node (node (lf 918828892453707908) (lf 126458199326806) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719405) (lf 1135028616763637916) (lf 3522875)) (node (lf 5838725143) (lf 4362592315) (lf 136904835915977) (lf 3539303)) (node (lf 53328528793629) (lf 119310502125765) (lf 1666398940256026706) (lf 15301927012)) (node (lf 56627600613411) (lf 186923151409220) (lf 3195149) (lf 125355869110316))))) (node (node (node (node (node (lf 1106053) (lf 105565599039546) (lf 1106053) (lf 1106053)) (lf 6912532515) (lf 1761367) (lf 3260687)) (node (node (lf 647199) (lf 126458870415456) (lf 647199) (lf 647199)) (lf 26941055115281) (lf 1843297) (lf 3440961)) (node (lf 711652314142883974) (lf 4228341807) (lf 128108474212521) (lf 3211631)) (node (lf 35736342732825) (lf 8560226109437932765320) (lf 8121147479) (lf 16912539772))) (node (node (node (lf 2483200005) (lf 12885549120) (lf 2483200005) (lf 2483200005)) (lf 101716168335525) (lf 136904298930391) (lf 3277083)) (node (lf 5436219409) (lf 12550824083) (lf 6913040483) (lf 3539273)) (node (lf 7969822190145161576584) (lf 12953575609) (lf 59930565189677) (lf 3539315)) (node (lf 106113677893785) (lf 6241755205) (lf 136904768684216) (lf 136349643374616))) (node (node (node (lf 1630343) (lf 15301640259) (lf 1630343) (lf 1630343)) (lf 58827831894059) (lf 6376087579) (lf 3375401)) (node (lf 1220629) (lf 1396180759831953430) (lf 13134568224772871192612) (lf 3424599)) (node (lf 18143888236557) (lf 6778626117) (lf 139104127393965) (lf 3473789)) (node (lf 12013838499) (lf 1712335) (lf 16980476124) (lf 136349911810076))) (node (node (node (lf 110511187435657) (lf 14362001487) (lf 110511187435657) (lf 110511187435657)) (lf 7449468971) (lf 8389369933) (lf 3506485)) (node (lf 86321931657363) (lf 16980123835) (lf 13208400242012120989734) (lf 3539297)) (node (lf 4228112407) (lf 8486430125394151096454) (lf 202317522370608) (lf 1105987)) (node (lf 6778298373) (lf 1728595) (lf 3416479) (lf 138549740404776)))) (node (node (node (node (lf 1204359) (lf 12482895930) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 12618104422856248672326) (lf 3490067)) (node (node (lf 1302673) (lf 126459138850916) (lf 1302673) (lf 1302673)) (lf 3288702993) (lf 1585320401457348688) (lf 3547567)) (node (lf 13745439023113) (lf 140200686117039) (lf 7449976939) (lf 3342703)) (node (lf 53330676293661) (lf 647245) (lf 974935) (lf 92369177608216))) (node (node (node (lf 13221568645) (lf 125357211287616) (lf 13221568645) (lf 13221568645)) (lf 6789194545579406164104) (lf 136903762043033) (lf 3178785)) (node (lf 14027071633) (lf 2523156) (lf 6913024035) (lf 3260747)) (node (lf 32437539397651) (lf 581699) (lf 7315693613) (lf 3424633)) (node (lf 106113677861009) (lf 6241755149) (lf 8255266875) (lf 94568469331996))) (node (node (node (lf 22541666230281) (lf 16912449603) (lf 22541666230281) (lf 22541666230281)) (lf 1417261) (lf 1810525) (lf 3506473)) (node (lf 1946329107) (lf 136902151184537) (lf 1062977070778040516) (lf 3359067)) (node (lf 10478164982626875818004) (lf 112713432342661) (lf 7449960551) (lf 10200743943)) (node (lf 2751766563) (lf 5436448841) (lf 17114710206) (lf 102265856147496))) (node (node (node (lf 1155085) (lf 16644694136) (lf 1155085) (lf 1155085)) (lf 11879702695) (lf 139103322218715) (lf 3424567)) (node (lf 1677910035) (lf 12953428125) (lf 1071984270166999206) (lf 3424613)) (node (lf 10671579287) (lf 44535120453641) (lf 202317387923504) (lf 1105999)) (node (lf 125905692598437) (lf 6107619411) (lf 3547567) (lf 11543273516)))) (node (node (node (node (lf 1597603) (lf 125356808634426) (lf 1597603) (lf 1597603)) (lf 26940786663461) (lf 103367511432038389123694614) (lf 3375385)) (node (node (lf 1187857) (lf 136354877866086) (lf 1187857) (lf 1187857)) (lf 4362477585) (lf 1585320401457250336) (lf 3211591)) (node (lf 1261025489527685128) (lf 864796144299262110) (lf 7449960491) (lf 3457393)) (node (lf 53330676293649) (lf 876611) (lf 25233924214) (lf 10201096216))) (node (node (node (lf 1105927) (lf 17047224384) (lf 1105927) (lf 1105927)) (lf 8560118009301034123400) (lf 136903761928345) (lf 3457315)) (node (lf 1812111379) (lf 4228177943) (lf 15504007331) (lf 3375445)) (node (lf 10404369013426501156891) (lf 1630403) (lf 68726792429645) (lf 3539321)) (node (lf 1335331) (lf 14027432077) (lf 68727732019293) (lf 13087506460))) (node (node (node (lf 79790579942186610048679940) (lf 13422420040) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906250925) (lf 8389369947) (lf 3309867)) (node (lf 1946361877) (lf 136352328261784) (lf 1062975421309026468) (lf 3318163)) (node (lf 8117288054694580748428) (lf 1026932878448541828) (lf 140203773452463) (lf 11274616839)) (node (lf 3020234789) (lf 5436416017) (lf 3195139) (lf 109962437656616))) (node (node (node (lf 42334217805837) (lf 2080975) (lf 42334217805837) (lf 42334217805837)) (lf 8781505959783715651750) (lf 123709890863261) (lf 3359035)) (node (lf 5838675991) (lf 105565599924380) (lf 136904835916005) (lf 3359079)) (node (lf 1318945) (lf 1477220814650114056) (lf 1007715) (lf 15033171975)) (node (lf 1026915284114751620) (lf 6241804309) (lf 3293449) (lf 13892943916)))) (node (node (node (node (lf 1409359877) (lf 17047175226) (lf 1409359877) (lf 1409359877)) (lf 1333091880732508196) (lf 972895731106496662) (lf 3490073)) (node (node (lf 3288473609) (lf 17047683192) (lf 3288473609) (lf 3288473609)) (lf 97318390276241) (lf 123709823778976) (lf 3408201)) (node (lf 6789122479188201341064) (lf 175926223028272) (lf 7315742821) (lf 3359091)) (node (lf 123705863954589) (lf 119860593524930) (lf 16712007896) (lf 117657945423896))) (node (node (node (lf 581639) (lf 14362001475) (lf 581639) (lf 581639)) (lf 58827026571307) (lf 6376104027) (lf 3309861)) (node (lf 10403111059) (lf 170428463366166) (lf 59930162274341) (lf 3490133)) (node (lf 120407194837147) (lf 5167980613) (lf 110016824868412175078228012) (lf 3375485)) (node (lf 2886000675) (lf 663631) (lf 1711436586065690716) (lf 117658213859356))) (node (node (node (lf 92919001325701) (lf 126457259802696) (lf 92919001325701) (lf 92919001325701)) (lf 4228259887) (lf 8389402717) (lf 3375413)) (node (lf 204821) (lf 1414197357364863002) (lf 61029808136231) (lf 3440993)) (node (lf 6375612447) (lf 98531217785703672605851654) (lf 7449976881) (lf 12482723847)) (node (lf 6778331173) (lf 123709085556881) (lf 3285391) (lf 123156577386536))) (node (node (node (lf 253969) (lf 136353804124246) (lf 253969) (lf 253969)) (lf 35737416622121) (lf 53332690034775) (lf 3277119)) (node (lf 84023517438318590189256710) (lf 35738356244527) (lf 136904835915945) (lf 3359083)) (node (lf 35736342749209) (lf 128107132035271) (lf 1859795) (lf 15436144742)) (node (lf 3154452519) (lf 186923151409172) (lf 3326221) (lf 126455380754476))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbf4451c28d063d 0x229e40d8801114b 0x3f4454c3050585 0x8242a984e29157) (w 0x22be1a083fc915b 0x1982458c80d102e 0x22d639688b38e86 0x22de3a087430e59)) (q (w 0x22ee2dd88b98b2a 0x198a45ec5ad0b75 0x1ca435648bf8bd2 0x2306002839b0bb2) (w 0x230e0478091062d 0xb0a462c7430d71 0x17bc34648c781da 0x232e1f884229193))) (q (q (w 0x1994466c7190de1 0x1762468c4c3119f 0x234e00285db8bb6 0x22c2eb873b0c05) (w 0x4bc09688d5800a 0x54c0a7807511af 0x236e398868691b3 0x1d3433548dd8e5e)) (q (w 0x1bda470c68311bf 0x239637588e38e9a 0x1caa473c3f50b05 0x1d0c3a048e991be) (w 0x16f4476c68511d7 0x23b419048ef8642 0x23be0ca88ee91e3 0x109c1ff83e910b1)))) (q (q (q (w 0x23d62f686be91e7 0xabc47bc8bf0e89 0x216247dc5c111f3 0x77c15648fd885e) (w 0x16642f7873691ff 0x252481c6691203 0x84a482c1a5036a 0x79415641c98392)) (q (w 0x24260eb82ac920f 0x179604585e50c15 0x1634162460b8d36 0x180439c85f09217) (w 0x15f2486c08b00b6 0x6c404a490f8e3e 0x244e47a86669223 0x1c7c48ac74d0e7d))) (q (q (w 0x186248bc57d0b7a 0x45448cc6610e86 0x24762f786689237 0x113248fc20309c5) (w 0x1cc4337417182e2 0x5bc05f81068cdf 0x2486471872a817f 0x248e25984fb09dd)) (q (w 0xb7a492c7310e5d 0x17bc33a49278256 0x24a647587128ceb 0x1b72495c6850649) (w 0x24be3a0892d8e86 0x1a2c371c6e50dc5 0x24ce47683249263 0x173249ac4f70b41))))) (q (q (q (q (w 0x2384161493785f6 0x180c39d86aa9273 0x185a49dc08b0736 0x44c49ec66b0e9a) (w 0x25063a68710927f 0xb124a1c8df0c8d 0x169a49fc0ed127e 0x13dc2cf49458a0a)) (q (w 0x25262e48894928f 0x21fa4a5c5c90fd1 0x22124a6c437085a 0x169a4a7c82f0366) (w 0x1d8400c49518a06 0x1cc4377480b9016 0xb4416588328ddf 0x255621b85a692a7))) (q (q (w 0x8ba4abc8c50e59 0x194a4acc2cb053a 0x22cc34246538e76 0x179c396859892b7) (w 0x255c2cc495d8dda 0x24b649686b892bf 0x1cc432c49618932 0x2596284895492c7)) (q (w 0x188a4b1c9630cc5 0x11ac2e046238e76 0x1a36480868c92cf 0x2542480c46b0b85) (w 0xfa42004951886e 0x25ae2f486de92d3 0xec41ab496d8932 0x17321d8c38b0712)))) (q (q (q (w 0x1d0c376496f861a 0x13244b9c71312e3 0xa6c04a49758ade 0x196e38c865a8537) (w 0xe2a316c5ef0c59 0x19924bbc3c70792 0x1c6435e49798bd6 0x199c15a497b8de2)) (q (w 0x13124bec6bf0bda 0xe224bfc2b1119e 0x644c0c335066e 0x26162c285949307) (w 0xaca4c3c4a712fd 0x262637885eb0cca 0x262e0d98435024d 0x169a4c6c7190e8d))) (q (q (w 0x15e42de498f8862 0x16f24c9c4031323 0x1a3419249958b5a 0x239647284e48d1b) (w 0xc724cbc363083d 0x179c495499985fa 0x266e2f587329257 0xf924afc95f0801)) (q (w 0x25dc1c4838b069a 0x24ae495866092ef 0x1734446499d856a 0xeec1dc85c6933f) (w 0x268622785c68773 0x12cc26a49a38a3a 0x269e2a184d0934b 0x26a62ca88b50561)))))) (q (q (q (q (q (w 0x26a24d5c4b3099d 0x244c20049a98b12 0x1bde4a086f6935b 0x8e24a0c45f0931) (w 0x2524d7c237038a 0x165a4d8c30f0622 0xb444b249b38b12 0x26de2e6889e936b)) (q (w 0xbec4dcc5cd106d 0xc4c18a80949377 0x68c0b6899e937b 0x26fe2c4868c933f) (w 0xb7a315c5ed0c55 0x1aac1cd49c185fa 0x270e4b9856e8d57 0x108a4e2c5090b41))) (q (q (w 0xb3c2d149c786c6 0x1d1435f89929393 0x198c33385e90bda 0x1aee39886ba8bdb) (w 0x77c44846bf8e8a 0x272e46782ac9327 0x273e2bb89cd898a 0xdca4e8c0df055d)) (q (w 0x10424e9c3770142 0x15fc27849d587d2 0x1d124ebc363132e 0x23dc2dd49d98e62) (w 0xf642b749db8566 0x129c26149dd852e 0x1754354839a93bf 0x278646f873e8bab)))) (q (q (q (w 0x106a48ac9150ced 0xfc420d49e387e6 0x279e0f8823493cb 0x22dc2dd49e98a0a) (w 0x27ae29588ba916f 0x19fe303870b0cfd 0xad2361c74d0d85 0x1ce42fd49ed81be)) (q (w 0xf641cd80790d52 0x22d415646a987a2 0x16ea4f8c59b13df 0x8824f9c1951266) (w 0x238418f49f58406 0x27e6101821e93ef 0x27ee26185770b75 0x27f601d803d0589))) (q (q (w 0xbf42dd88ed063d 0x13ec11848ed8b5a 0x164c45a82ae93ff 0x1f32500c589116b) (w 0x7940ef87ff09fe 0x280e26084c9094e 0x2816146853311d9 0x281e2c682030581)) (q (w 0x13c2504c4fd13ad 0x282e259836309f2 0x2442506c3d306f1 0xbc1aa41a38346) (w 0x8d426884d50776 0xd6427a491183e2 0x283e2b683730a9a 0x130a508c42f128d))))) (q (q (q (q (w 0x1d1437885c10aee 0x198c33285e90bd6 0x284e1a884d48bd3 0x1cd450ac6e50c3d) (w 0xb0250bc59b0226 0x1aba50cc1ff060e 0x8922efc39b0bbe 0x37c20041d983b2)) (q (w 0x286e27d84d08d5f 0x168a50ec1cd0561 0x15408c4a1f886a 0x288e281859e9443) (w 0x168a512c1891441 0x28a61678a27885e 0x25a2515c3410809 0xa4c1924a2d8682))) (q (q (w 0x13142bd8400945f 0x129c29784c29463 0x28d62308a2a9467 0x6540894a3781c6) (w 0x28ee1a084c89473 0x1302245c48b0225 0x25c43244a3d894e 0x1ae43768a30947f)) (q (w 0x1ab6356839a8ddb 0x15d4262897b0801 0x179c39685990ae6 0xf4c24c45e78dda) (w 0x236e46d86a08ddb 0x80c50389430445 0x24c424c4a4185fa 0x289606c8a249263)))) (q (q (q (w 0xffa325c7310c95 0x161c1f4859912ae 0x291647485989487 0x27e42f5c5eb0c99) (w 0x168a524c293148f 0x266c3264a4b8862 0x167a526c59b1337 0x19bc5034a4f89fa)) (q (w 0x27bc2cc4a518d0e 0xaac48c811893df 0x2956459869e94a7 0x1882301c6030115) (w 0x1cc430d45ef8bde 0x295e29585ba8c43 0x1cc452cc6df0dd9 0x2634378461b8c36))) (q (q (w 0x26360c484988de3 0x1302378c6f10981 0xd6c2724a5b8a56 0x297e28284d494bb) (w 0xb0a530c52b1129 0x15ba531c0f70b1e 0x299e2dd8a659252 0x168a530c50514c1)) (q (w 0x1afc1ff4a69884e 0x19364bc864c94d7 0xac24bcc0ed0845 0xf4c1bd46618cc2) (w 0xd0451e4a6d80aa 0x29be1018222947b 0x2352538c1df0561 0x672539c0f301de))))))) (q (q (q (q (q (q (w 0x176431780050192 0x181430087290e72 0x15e41ff4a758116 0x29e64708a6294ef) (w 0x230253dc45f07fd 0x230253ec4ad095e 0x13841038a7f8a9e 0x2a061a18a7d09ca)) (q (w 0x1302541c06b0711 0xd042008a8592f6 0x14ac2e14a8787d2 0x166c4b6872e9513) (w 0x1afc2de496d87a6 0x22dc2cd4a8b94f6 0x166a546c52b116f 0x1d063a087430e5a))) (q (q (w 0xaba547c3d506f1 0x199c1574a9181ae 0x187e08c861f0dca 0x129c4fc8a3f0985) (w 0x2a4e5118894947f 0x187a54ac1df0449 0x1acc1cd4a9781be 0x2a6e23285bc9533)) (q (w 0xffa54ec0e31169 0x2a861578a9f9226 0x2a8e27288e30c8d 0x220a552c4ff0b41) (w 0x163444d4aa78b1e 0x1b1e4b586c69553 0xdcc20786c30d39 0xff2555c35b12d7)))) (q (q (q (w 0x1ac1c6495792ae 0x17d2556c4370a12 0x3bc08a45f58e52 0x1cbc3988714955f) (w 0x2ace2c385969563 0x126255ac06b046d 0x38c0cc4ab782ee 0x117c2e14ab981be)) (q (w 0x1a5639486949577 0x2af639c85d30009 0x2afe1f7847f081d 0x13422f3c3410bcd) (w 0x27642de4ac183e2 0xabc2b886638cc6 0x15d445a49d9916a 0x2b1645c85bc9587))) (q (q (w 0x2a82331c663055d 0x18c4f34ac78aea 0x279e45c899480c7 0x2b26107855709dd) (w 0x104a565c3d30add 0x15e41fe4acd87d2 0x1ae4568c5bd159f 0x1cb439887430e8a)) (q (w 0x14cc2e146b98e5e 0x2b562c489e695a7 0x1caa56bc8b90b85 0x26c42e64ad98d86) (w 0x2b761f084a095b7 0x1e3214dc2a10535 0x75c4f84adf81c6 0x7940eb87e095c3))))) (q (q (q (q (w 0x2b962f482ac95c7 0x2b9e2e782fb140d 0x134a574c3e907fd 0x2692269c1ef0966) (w 0x147426c49a583de 0x2bb6081841c95d7 0xfe62bd83f90989 0x2bbe3478669055d)) (q (w 0x87a578c52b15ad 0x165a579c2b10c9a 0xb124abc3e912ae 0x77c4f74af581da) (w 0xcd41ab4af78b12 0x2be60ef87fc86af 0x8ce0fc81cd0465 0x22a303c70b0c0d))) (q (q (w 0xa0414a830b0cfe 0x19fe07681228617 0x18ea57dc3630841 0x1dc41cf463b8e76) (w 0x41421047698ed2 0x198e07186628ee3 0x18ba57ec1ef09b1 0x664317c6010e72)) (q (w 0x18bc04541998116 0x2bfe2a685d08c5f 0x2c0e1e98b018ada 0x27621fcc3f907f9) (w 0xc342e74b0581c6 0x2c260e58582960f 0xac2585c0e31401 0x1cb42cb8575153e)))) (q (q (q (w 0x2802330c6610e86 0x77c3d14b0d81be 0x1ac0944b0f8f1e 0x2c4e2e6881e9623) (w 0x47a535ca6b0b79 0x10c003804101d6 0x176c3124b15801e 0x3942edc135000a)) (q (w 0xab40dd80b902c2 0xb0c16e82df055e 0x1a3c33586770cd2 0x16b439587370e9a) (w 0x178c34086e88cd7 0x29f429080050962 0x15f42dd82ad037a 0x1a3c38f87450cd2))) (q (q (w 0x34c1fb874d0e62 0x1cdc22b846701ca 0x22d4546872b0e5e 0x16b42c4859713ce) (w 0x201c3b18821104e 0x4d417044b185d2 0x19ac1cd83090a32 0x1d3433b845708ce)) (q (w 0x1a0435985ad0e56 0x176439486250bc6 0x39415681bd000a 0x1a3c33482af01a6) (w 0x1d3448745d98e6e 0x1cac1fb85d90cd3 0x16242cb88b513ce 0x2c2c3d945d98b5a)))))) (q (q (q (q (q (w 0x11ac58244b18962 0x1ace2358ad48cd7 0x7a42e987390c71 0x8a408f45d3800a) (w 0x18e63a686768453 0x16e233bc68f0cf9 0x12c233ec45f1172 0x175c00246e985de)) (q (w 0x12c617184b08baf 0x22a331c46b0cc5 0xd8c54146078c0e 0xfa407b84108e3f) (w 0x243e1b184ec8e5f 0x1ed43dd85d90f61 0x16f22ecc66b0ea6 0x129c271466b94ee))) (q (q (w 0x1ba425885d893cf 0x2fe02180be8963 0xd921b3c33706cd 0xcdc1b44365866e) (w 0x156e1e5855a86d3 0x842109c0450425 0xf2c2ac4211808a 0x72613881c88ab3)) (q (w 0x422083c043020d 0xf1c1f241098086 0xf1e1e383e284e3 0xd52036c04100d9) (w 0xec07f4335866a 0xd561df83da81ff 0xd7a1aec03f06b9 0xfc1b0435f807e)))) (q (q (q (w 0x15e01c805686c3 0x16a02cc03900b1 0xf0c241405b8072 0xf8e1e1848487b7) (w 0xd2a1f2c3c50aa9 0xf4105434b865a 0x120e167898a8417 0x134a242c42b1411)) (q (w 0x163445644d389f6 0x176616789548aab 0xec2374c0391219 0xccc53e43b19302) (w 0x23ce21888f2915b 0x2442486c58f1155 0xefc3544911801a 0x260601d8a728d53))) (q (q (w 0xc2a4c5c58b1555 0xcfc540430b8526 0x178e2f180049413 0x122eec5dd0009) (w 0x181404540058bc2 0x1806300808a8bc3 0x2ea045c6090115 0x183405d46058c1e)) (q (w 0x70e31b81c28177 0x112a1cdc6b10735 0x1bfc28d444b8d9e 0x146e380851a8c13) (w 0x15f2306c7210af9 0x1c942be460f8e4e 0x15f6391857c8c6f 0x2ea2d9c73d0b65))))) (q (q (q (q (w 0x1d3422540bb8e9a 0x18263a686088897 0x1bea351c7190d45 0x1c6438b46b18e32) (w 0x70e38c81c28d9f 0x1b2a352c6e50d49 0x1b9430246cb8dca 0x19e63a186788c0b)) (q (w 0x1a82306c7430c19 0x1a3c32e46a18e62 0x194634786508cbb 0x17f2300c7390c01) (w 0x1cec34945fd8e76 0x1a4e39d87048d1f 0x1aaa2ebc73b0bad 0x1ca434c46ab8e76))) (q (q (w 0x184e39486128d33 0x190a31ec7290c79 0x1c2c2ee46438e52 0x17de36b85f68bbb) (w 0x22a002c6d70009 0x1b5c1cd408b8dae 0x17e634085f88737 0x18a22ffc6810bfd)) (q (w 0x1a0431a46298d02 0x178e34085e28c6b 0x6219dc33b0031 0xcdc00c43398672) (w 0xe761ce8018866f 0x62340c83d0031 0x1fc400c46d79076 0x1bee3ea80188dcb)))) (q (q (q (w 0x6237fc8550031 0x1edc00c47019092 0x1c2e42080188e0b 0x6238bc8230031) (w 0x1e6400c4719909a 0x1c8e42880188e43 0xe7a00cc8450031 0x341cf4015802a)) (q (w 0x5e00b839e801b 0xd7a1aec32f06b9 0xcbc1b0435f865e 0xd761e0835c86c3) (w 0xd821afc3c106bd 0xf241b343618782 0xd961e4836486cf 0x7221b4c3c906d1))) (q (q (w 0x11c19b41c9808a 0xe7e3b78680866f 0x1b921e4c76d0dad 0x1d6437d46818eba) (w 0x1b963c586fe8daf 0x1c1237dc77d0e01 0x1dd438546ff8eaa 0x1c163b287168e03)) (q (w 0x1c82385c7830e31 0x1e1c39147178ea2 0x663bc80188e33 0x276a390c58f0e5d) (w 0x25dc1d847238b5a 0x1c9e2c68a088e4b 0x1ca63d681df0f85 0x116c23685a90d59)))))))) (q (q (q (q (q (q (q (w 0x1f82397c5c30b76 0x12a433447318a56 0x1cee459866c8e73 0x1b6239ec2c3055e) (w 0x8ac09147438bca 0x7e416280ed0242 0xa0c290893a8457 0x21a43bb88d48e9b)) (q (w 0x1f4c46a47559086 0x15c416e47798fb2 0x1e660ff823d0582 0xf343d1852f0add) (w 0x1bb23dbc4a3128e 0x11a454c47d5831e 0x11242bc85af07fe 0x260411e82db05ba))) (q (q (w 0x112607780d90bc6 0x13443f8c3bb0669 0x13dc259882389aa 0xefc19689809077) (w 0x3642308499080a 0x2106146856e907b 0xd82422c1db1465 0x1122424c3c10c16)) (q (w 0xefc01d883d060e 0x1184202832d0932 0xa242b7483d81b2 0x19cc3658412909b) (w 0x21561a1840490a3 0x26024bbc1db13bd 0xb043cc89db83f6 0x13c02588df0c72)))) (q (q (q (w 0x5c00a870a9413 0x29f622883e294e7 0x1e62540c499092e 0x24dc5314a83860e) (w 0x276e0ff89da951b 0x1002555c0551419 0xe244cb833d07ce 0x464089804901da)) (q (w 0x5437f4ad586c6 0x544054b05802e 0x10ac4314b17802e 0x276c1604b199102) (w 0x118430d8a249637 0xa1418f461b8312 0x2c7e16985a2963b 0x28841bd83fb0931))) (q (q (w 0x106a590c05507a6 0x5c3404b238afe 0x6545904b25802a 0x1432b824a964f) (w 0xd642104b298a2e 0x2cb61e8893a9657 0xc8a597c6a30c39 0xdea598c1950526)) (q (w 0x10ac2cf48db91b6 0x28ea59ac4fd1667 0xa4c18f4b378a5e 0x2cee45986851673) (w 0xbd43c680e3055e 0xbf459d4b3d85fa 0x2cf659e8b3b93a2 0x1a1459fc8b31211))))) (q (q (q (q (w 0x2cec3c88b41963a 0xc2a59ec2fd167a 0x1a141908325060a 0x27443d888b3030e) (w 0x2d0e407875f05ea 0xc7c589c2fb1625 0x274414288b30d0a 0x2cf43c98b430fd6)) (q (w 0x1ea459d881c967b 0x3b42104b3b967a 0xb7c2d88a98967b 0x954122814700ee) (w 0x196c32f863904a2 0x171c28e82890cca 0x1e5c0c6817d0bca 0x1e443cc879d0e9e))) (q (q (w 0x197c46f863905e2 0x2d0e02988d4831b 0x2d1607d81fb0686 0xb04200822502b6) (w 0x1e6c2c783e90e7a 0x1edc21384310f3e 0x1e743a787970512 0x23d40c687a103ae)) (q (w 0x1e6436785eb0cce 0x281c3d280e30c72 0x242432f88df0cca 0x636178879103ae) (w 0x2a6412085af05b9 0x1c403b85e511b2 0x53c0a9812d0262 0x199c315865f0c72)))) (q (q (q (w 0x89407e8b44968f 0xfa439e82c10802 0x10c43cf879b0b1e 0x1e5c14487b7084e) (w 0x1e840eb879d0e9e 0x38c0c68b4708c2 0x1e643d282f30f1a 0x1e743a78797140e)) (q (w 0x23d432f863911be 0x199436785eb0cce 0x63617887911212 0x14742a682890acd) (w 0xbec3d585c70b96 0x242433286cf031a 0x6363ca82f10f22 0x1a9a3dbcb2f0231))) (q (q (w 0x343824b458ca2 0xdea5a3c017002a 0x77c1a082b114aa 0x2d261f683fe94ab) (w 0x209441781df1475 0x20ac418842b126a 0x237c4668a63140e 0x168c4e8865f0cca)) (q (w 0x2d2e16985c70a3a 0x2b52592c00d1649 0x6243f9842b09fa 0x1ffc53187f9144a) (w 0x109c24e4ad5940e 0x1ebc56a87fb169b 0x89256aca630ff2 0xa240eb873d1412)))))) (q (q (q (q (q (w 0x15aa504c7b50f76 0x1aa43838b4f87ca 0x114422e80250d56 0x28242ba8ac70802) (w 0x23d406f87bb0f6a 0x281c36785eb0cce 0x197c46f86390f32 0xa24128824504aa)) (q (w 0x2744332865b03ae 0x62441e81128d53 0x1aa40388075107b 0x285432f863901be) (w 0x95433386e311ea 0x75c14482510482 0x1aa64e886650cb6 0x28263e08b4d0f7d))) (q (q (w 0x28843aa88f30939 0x51c0a5812d025e 0x20fc4338448828f 0x3cc3aa849d084e) (w 0x15c439e89fd01de 0x1c403a814705be 0x94412086a91412 0x37c28e828904aa)) (q (w 0x196c33388f5142a 0x1e640eb8a630cca 0x274432f88df0c72 0xa1c0388254828f) (w 0x23d40a38ad48297 0x197c33388df142a 0xbcc17880df13a2 0x235c16f41478b8e)))) (q (q (q (w 0x9044c082c30ae2 0x954128807100ea 0x199432d865f0c72 0x2d2a155c0d70556) (w 0x17344024147828e 0x1aa62e687ca8893 0x235e1f680ef0175 0x20fc433877311a9)) (q (w 0x44a479c49d084e 0xfa407b83ff029a 0x235c3aa88f31413 0x1aa40388075107a) (w 0x95412882d90482 0xc1c18482fb0512 0x952354c6390a3a 0x282416281150436))) (q (q (w 0x1aa210dc58f01ee 0xbc4179844903ae 0x23d4371865b1372 0x197c3338665142a) (w 0x171c17d80df13a2 0x51e59d818d028e 0x4620c6c0550449 0xac2224c04f0326)) (q (w 0x3453946a98e76 0x20f628e85c68eab 0x237c31c87990556 0x1f1c0eb89090cbe) (w 0x1e04425828905e6 0xbc440087a710da 0xbec4db42ab9066 0x51e59d81470556))))) (q (q (q (q (w 0x44c563804b1635 0x20540c48461152e 0x14743d8814b169a 0x298c40985c705e6) (w 0x197c46f880f1012 0x199432d8667142a 0x1fac0eb80df0562 0x3458b42ab85e2)) (q (w 0x1e4c58982aa8f33 0x2cec0a388071036 0xaae1a08a30828f 0x1354431833d14d9) (w 0x13dc4a384b30856 0x88c140898091e7 0x288a4dbc203022a 0x15443189b98856))) (q (q (w 0x213c4798899136e 0xffa4dbc44910e2 0x3dc245c7210916 0x224c4db888107d2) (w 0x7340e781dd03be 0x1a8c50a86cb0562 0x19cc45988c50bd6 0x26de06f866d0ce2)) (q (w 0x28340c081ff1091 0x112402a8a210442 0x199450a86a50bd6 0x282606f82b10cce) (w 0x112408a82611301 0x17bc38d85650ade 0x134435386a50a3a 0x7340e781dd11e6)))) (q (q (q (w 0x224c27b84b31412 0x218c02a83d314aa 0x281c4408899166a 0x21c4427878514c6) (w 0x282238dc9b701be 0x19942f5805513ea 0x882479c0df0562 0x1a8438a49b783f2)) (q (w 0x1c6e49b871a9413 0x1b0c50a88f50915 0x3dc1f4865f0cce 0x1c6e38d87a88917) (w 0x29562f0869906bd 0xc1c1018055009e 0xb1420981150612 0x237c3618a1514c6))) (q (q (w 0x3dc2c7865f0cce 0x22041f489d114db 0x228438d888b169a 0x1ea440e889d01be) (w 0x51e0a3878510e2 0x127a38dc35906e5 0x9d42e64a73879a 0x15342b34ad58b92)) (q (w 0x114422e8a989627 0x2c6e1a084c4962f 0xa2429783d312e9 0x2cee07288c092eb) (w 0x9cc2ad4b4b81a6 0x2c9a5a8c4ed09e2 0x1b8c34386a10c42 0x13dc2684b278d16))))))) (q (q (q (q (q (q (w 0x11841ff4b538966 0x25cc2b34b5581b2 0x654593832296af 0x15342e44b598526) (w 0x2d760ed84c296b7 0x28aa5afc8cd0985 0x1a7a5b0c619118a 0x2d845124b6392e2)) (q (w 0x26725b0c0d908c2 0x1ac4332499d83ae 0xd7415884e116cb 0x256c1904b678d32) (w 0x24ae49582ae96d3 0x1e25b5c5430b8d 0x2db635780250756 0x4525b7c64d0449))) (q (q (w 0x1aba5b8c03b0072 0x2be25b9c66711ea 0x345824af983ae 0x2dd641e84c2960b) (w 0x211a414c829168d 0x129c40c4b478986 0x17542fd4b7789fa 0x9541288079048a)) (q (w 0x2bfe17d8afe96f3 0x133a5bdc95b0559 0xffa5bec34d09f2 0x130a5bfc3eb08a2) (w 0x288a5c0c51f0952 0x2c9c1924b838862 0xaaa593c293032a 0x2e1e06f8b8583be)))) (q (q (q (w 0x1eb414682f50f99 0xfa40ca8b551256 0x10ac21887dd0fbe 0x37c157866711ea) (w 0xc8449b87e89713 0xabc4598685032a 0x15344a54b8b81be 0x10fc07888ad09c2)) (q (w 0x162c1ad840f0826 0xd0c3f089350fc6 0xffc200833f0682 0x1f7c21387dd07d2) (w 0x168c5c487d71716 0x238c36187570fb2 0xabc33388f50cbe 0x5436b494b81be))) (q (q (w 0x1ab25c4c00d002e 0x10ac3eb4b8b8a5a 0xf9c0768371083a 0x2a5c0898499080a) (w 0x1f7c0c4846116aa 0x1b8c54687dd169a 0x199c46f8a1511ea 0xbcc15787ad0cbe)) (q (w 0x1e3c3e880df0fd2 0x1f6e3ed8b88971b 0xc643c782d31295 0x51c3f387e5171a) (w 0x13241a386aa828f 0xccc334494b9702 0x18bc0ce4b898662 0xfac21f83fe971b))))) (q (q (q (q (w 0x9fc17f831e887f 0xcc41968400971f 0x116421f844a9723 0x1002225c3eb0262) (w 0x1aac5c9c3ff074e 0x12c0158224972b 0xefc1e18496972f 0x87c25f85669733)) (q (w 0x2e6e140826904da 0x2e7619c833b0b05 0xc7a5cfc9250b35 0x2e8e1498ba185fa) (w 0xf142b64ba59192 0x1c3c1f24ba7877e 0x2eae22884929753 0x234c30185510d59))) (q (q (w 0x8411145518bae 0x63c1904bad843e 0x13c0c88118975f 0x2ece0e884c29763) (w 0xbc44f681d70fd5 0xa2414987ec976b 0x2ee617d85ca976f 0x1cdc5ddc91d13a1)) (q (w 0x2efe212849c977b 0x61602781850231 0x51a143c2870449 0x2c3c1564bc1961a) (w 0x24243c84bc38972 0x2f0c3d185c70a86 0x2f042cd8737123a 0x6541904bc1828e)))) (q (q (q (w 0x3400a87189787 0x2302439c873002e 0x14b43554bc5819a 0xb0a4a5cb811296) (w 0x6e41114bc78612 0x7841124bc9844a 0xbf458e4bcb8096 0x2f0458687a8979b)) (q (w 0x3cc5e34147828e 0x76602581d89783 0x160a5e3c54f09c1 0x237418f4bcf87e2) (w 0x2dc45c8893a91bb 0x12cc27c84d097a3 0x2ece2558bb297a7 0x2f561df83c50ac9))) (q (q (w 0xff25ebcb970695 0x123a5ecc331065a 0x15ba5edc3bf0786 0x16e25eec295014a) (w 0xb7a5efc4670a62 0x6441924be182c2 0x24ea5f2c29117c7 0x24ea5f3c7771086)) (q (w 0x175a5f4c78910a6 0x2fb63018beb839e 0x24ea5f7c0550695 0x16ac233817f04da) (w 0x170c192831f0b52 0x88a5f8cbe50b76 0x12ac4694bf3856e 0x15ec2724bf58d5a)))))) (q (q (q (q (q (w 0x2fe625484c097ef 0xb7a5fdc15b0229 0x2ff6180832102b2 0x2ffe0ad81690925) (w 0x1002600c4a916b9 0x2fc42b34c0387da 0x14ac40b4bf18526 0x216c1b18878980b)) (q (w 0x2f9e4348be6980f 0xff2604c45f1589 0x1012605c7450d76 0x1782606c7450d76) (w 0x1272184c309060e 0x23ba1c1c49f0706 0x115c5e248ef88be 0x7842bd83fd0802))) (q (q (w 0x2f5401f832f079e 0x2ecc2648bf90982 0x1bbc367837706f6 0x1d143a386a10d76) (w 0x15429583410b76 0xdec3508744978b 0x303e22f83d30b72 0x304629580550682)) (q (w 0x11fc35585150cd1 0x212430183e90b1e 0x123c5ee81810502 0x2c84506856f0aca) (w 0x17bc35086cf0dc6 0x1d2c3a287470e92 0x303c2dc833f0e7e 0x145602a845f07a6)))) (q (q (q (w 0x2f761ec81931281 0xde2607c6a30d79 0xefc1e08ba71412 0x117c60685b89827) (w 0x2d4c28e8514981b 0xbbc3e0451589b6 0x1fc426a4c158ff6 0x84400581c516a6)) (q (w 0x12cc27884ed0aae 0x305e36586728fe3 0xd6c07b88510589 0x299a428c58d07d2) (w 0x263a60cc5330512 0x13dc3f8498f8a06 0x115c60585bc9837 0x18a454c4c0b87d6))) (q (q (w 0xb7416f8513026a 0x307616f80b90c53 0x307e260857b07f9 0x109c2cf4c218682) (w 0x84613982109847 0x2d72612c4f109da 0x23dc4ca4c278a72 0x24ea615c9d11853)) (q (w 0x30b62028b7f067e 0x16ec617c8f70559 0x30ce29581df1863 0x30d646687470b75) (w 0x75c33285eb13e9 0x15342704c379212 0x23ac54488169873 0xc9440686850a06))))) (q (q (q (q (w 0x65422f8293164e 0x30ee367856e9513 0x23243a3871317e1 0x130437a88cd12e2) (w 0x20345e283410aee 0x20243af852b0706 0xc0c3014bf1901e 0x115c29086ab060a)) (q (w 0x16ec5ef8be5063e 0x17ac47586890b7a 0x1d7c10182230c92 0x154149880f1012) (w 0x3d40fe855097bf 0xd0c19f83d701e2 0xde456684e509c2 0x1a9c36686fd06ee))) (q (q (w 0x29ba2a8c35b00aa 0x2d3440985510ca2 0x2f7c2b885770b56 0x13dc406881900aa) (w 0x1d7c5f888170a06 0x2054149880f1012 0x77c26145519512 0x23343a385c29513)) (q (w 0x2064253852b1512 0x2a26281881709fa 0x2a2422f83831029 0x13045b1837a8707) (w 0x14ac60883410aee 0xb1a544c3d300aa 0x57c616830b021a 0x137c26e82810a9e)))) (q (q (q (w 0x15945ee848f0932 0x1b3c37183790ade 0x1d2446f86a10d76 0x16e439f87450e8e) (w 0x15440788090ebe 0x1e4c40683d308be 0x186c17787b089bb 0x1b025efc5330fd6)) (q (w 0x37c53d8be59776 0x2f7c26e857917e3 0x2a2440b84f71032 0x2a1a26ec80d0f26) (w 0x14ac5e2857701be 0x2f7e1018850978b 0x2f1440b84f71032 0x137440a8b4d1026))) (q (q (w 0x15444038383101a 0x24cc2e143838f26 0x16a42d58a9889bb 0x14bc51f45518b72) (w 0x27525e2c1db0512 0x1ab424088d301f2 0x149c60049d59276 0x12c06a81189803)) (q (w 0x30b635886709823 0x30f61018a0709ce 0x2c665748a2b1631 0x220421586ed10c5) (w 0x1aec36f846101ee 0x1b042f781890226 0x25864b08a2a987f 0x118406c8c3f1631))))))))) (q (q (q (q (q (q (q (q (w 0x140c30d88629633 0x224a61fcb191126 0x30fc3f385051632 0x10844404b199116) (w 0x17bc08980ed01ee 0x218c1b38a2b0d82 0x30fe3c3850909fe 0x3dc079860b06b9)) (q (w 0x15542728113030a 0x1adc36088e30bde 0x10720c2c2030b1a 0x2ba41f38881127e) (w 0x1634101818516aa 0x218c27e8899094e 0x1e1461f87e716c2 0x6242308b1910e2))) (q (q (w 0x1f9a0c2c0d91116 0x140c28288630c36 0x61644581851126 0x139427081fd14fd) (w 0x182e0ef897e83fb 0x58c03d85fd0c05 0x2bca03dc14f02a6 0x2474538461b83be)) (q (w 0x157c468493f8dfa 0x138c0ef861b14e2 0x1634101893f927e 0xac253fc0d9094e) (w 0x182c2bd8b19935a 0x218c1a0860b83be 0x36453f889909fa 0x7f645681fc94ff)))) (q (q (q (w 0x2fb2537c05514dd 0x3cc0778b6183ba 0x163410182c513ea 0x1e1453782950502) (w 0x29be02a8871109e 0x29ba5f6c4270841 0x13dc44c86730c9e 0x29fc449850310c6)) (q (w 0xde42278a7294df 0x2202539c35b15d2 0x5dc0768a7317da 0x15406c8a21022a) (w 0x29bc50a86a511ea 0x140c44c886306ce 0x1e1c53f889309ee 0x22cc4e84a6f830a))) (q (q (w 0x29fe5ab84c094e7 0x1a8c270855d06e5 0x25a435b86bd11c6 0x129c2c5835b150e) (w 0x5cc0834b578682 0x106c21083f30b9a 0x2284620c427187f 0xd9c4498b571102)) (q (w 0x13fc28288631132 0x61453787e70a12 0x616085878701b2 0x1c82537c3110b99) (w 0x2c6260bca63182e 0xac258cc0210046 0xac3574c4383ce 0x186445988c50562))))) (q (q (q (q (w 0x311606d8b190232 0xd04515897b0991 0x175c34b835c988f 0x312e36786889893) (w 0xaba626c195152d 0x314653d8c4f9226 0x17740b3861501fd 0xc82629c2c50582)) (q (w 0x315e1828c558306 0x16fe2df89290ad5 0x1132494c4b309e1 0x30e42e44c598186) (w 0x207c34e8c3991c6 0xa4c0c64c5b86e6 0x317e28285a098bb 0x318650388e10645))) (q (q (w 0x2602631c1890225 0x308c4094c658aaa 0x24dc1614c67902a 0x2dce5b989ec98d3) (w 0x2dca635c3e91161 0x2dce17a87eb03ca 0x1b042f780f70225 0x1ec406c818712d2)) (q (w 0x2dce1a083e916e6 0x167a636c6690cbd 0x80c30d4c6f8862 0xbd43f5461b81c6) (w 0xa4c30d87b1178a 0xd9c620881e8c37 0x186c3e782d10a12 0x182a30dc76109b6)))) (q (q (q (w 0x11bc3cc460b81be 0x1e6640885c708ea 0x13f43e789771031 0x280c1a0880d0a12) (w 0x247448348118fd6 0x2044638c6f512ef 0x205c3cc851d0fd6 0x130c5bb880c98e7)) (q (w 0x186c4094b779476 0x1e4c406881916e6 0x186e168850909fe 0x77c15a88cf16ed) (w 0x38c30d87cf18eb 0x205c63982f50f62 0x186e3cc851d100e 0x75c4848a470cc9))) (q (q (w 0x1f3c639c28d148f 0x13dc28287eb1032 0x1e64403861b0a86 0x126c21a87928c37) (w 0xdcc1bb83cd021e 0x1bcc36186a50826 0xd0454384c10dd6 0xd6c2c583e9094e)) (q (w 0x1936326818c950f 0xa340eb8c7793da 0x31e450f879298f3 0x150c28287eb0f9e) (w 0x292c4068a87102e 0x29a4409851d100e 0x1e663cc85c50c36 0x10d41a0860b0f25)))))) (q (q (q (q (q (w 0x168c40688170f9e 0x206427e84f709fe 0xff230dc61b0f32 0x113c260879992f6) (w 0x129c1f48a870682 0x292e06f873c943f 0x17342e482750ab1 0x136c63dc81f150f)) (q (w 0x173417d8a4a98fb 0x13b427882730ab6 0x1d8421883650966 0x10d43c980f70b1e) (w 0x204c63e88190b3e 0x19ca2adc61b1846 0x2dcc40b4c7d91ea 0x308c40988070ab6))) (q (q (w 0x10c440684350f26 0x182a2adc61b0b3e 0x2dce40b861b8682 0x204263fc2890319) (w 0x86a408c7eb0a5e 0x308c4098ae91346 0x197c46f80df1022 0x196c33388f5142a)) (q (w 0x1e4c5da8665119a 0x75c17987b1059e 0xb343e782f10fd6 0x2e0c40b421b8ab6) (w 0x13dc611421b8436 0x3dc40c88131023 0x2e1c08a8c37102e 0x1fac10d880d00aa)))) (q (q (q (w 0x285447a88cd05e2 0x37c5da86670cca 0xb3c16687930f9e 0x1b2c333421b8ab6) (w 0x1e4c07b89d10826 0x162c1f485a7086a 0x203449a881906b6 0x86c5348813131e)) (q (w 0x2e1e1018af2931f 0x14143e7828903ae 0x1ec43f580e3131e 0x24d417982f11032) (w 0x168a4c7c21b0ab6 0x14bc3f54bb58436 0x205c2ad8c3785e2 0x182c3e7455b931e))) (q (q (w 0x156c50f881909fe 0x10c43c9880d0682 0x29a44098bb5086a 0x16844c788170436) (w 0x122c538421b8436 0x150c3f5455b81be 0x263e0e681d716a6 0x1682362c8c50d89)) (q (w 0x2ed63e78a1f859a 0x24f6162893d0229 0x73c0ee82951301 0x281c11189f504be) (w 0x202440786730c9e 0x1ec2640c0550406 0x28545128c8385e6 0x163406f893d1902))))) (q (q (q (q (w 0x154101821b102a 0xb3c3c982cd0f9e 0x2daa640c80d0b42 0x23143f58ae9089e) (w 0x29c433681d7102e 0x3dc24582c50562 0x37c101858d102a 0x32042ec87930436)) (q (w 0x32045998813176a 0x29c44c78816976b 0x205406f848b0562 0x29c440b4c818436) (w 0x186427888b30966 0x321649e811503f2 0x1f3c1678c810f25 0x2ed440c85a1059a))) (q (q (w 0x205c4c788f29903 0x204c215880d0c36 0xb343c987cf1902 0x20642cf85a1059e) (w 0x86c40a875f176a 0x8841a289da931f 0x17ac08a844906f6 0x199c3328a150d4a)) (q (w 0x29c40ef83d300aa 0x13dc27e8817101a 0x26025dac809101e 0x88c0e781dd04be) (w 0x17ac503844913ea 0x199c33288df142a 0x163402a893d0cbe 0x202440782af0406)))) (q (q (q (w 0x20544c78bb51032 0x129c49f4c818436 0x32044068503102e 0x2ed440c858d0406) (w 0x37c4c7821b102a 0xac44898a2a927f 0x1fac06f846103ca 0x2ed617982f10f62)) (q (w 0x3640c4846112c1 0x205c5da880c92c3 0x24fc3e785050a12 0x24fe4c7821b102a) (w 0x17342e4830f0ab1 0x1e4a640c81f176b 0x316a643c93f1452 0xd041e9858b06b6))) (q (q (w 0x13fc40b8819094e 0x263c10d88150a0a 0x204c4e48437101a 0x136c2854c5b990e) (w 0x31ac2308c829913 0x321c409821b102a 0x320e4e484370972 0x23340ef8c3716ed)) (q (w 0x1f3c4c78c830d7a 0x24d4640498f98b6 0x263e4c78817059e 0x24fe4c7893f0f25) (w 0x263e2a685c9103d 0xc9237bc6f709c1 0x14bc2b34b779192 0xbd42a687eb186f))))))) (q (q (q (q (q (q (w 0xbec40f87b10b96 0x1a1c192831f031e 0x23fc33288bf0d9e 0x201c149821b102a) (w 0x38c4954c5b927e 0xf4c2b6492b831e 0x320e21b8a229903 0x15346408c87901a)) (q (w 0xbec40f87930b96 0x1a1c192831f032a 0x242433288bf0d9e 0x24ac3d882f50fd6) (w 0x201c1498c5b102e 0x316e10d8815127e 0xc94645ca730d09 0x86c40a8195191b))) (q (q (w 0x1e4c647c93f100e 0x324662d87cf136a 0x15b2649c8b3055d 0xd6c27046f78dee) (w 0x205c40984a70b16 0x16842d18505085e 0x238c1688aa51032 0x1e4c4c7856d0e22)) (q (w 0xf4c62d87cf191e 0x86c40a8c91101a 0x31ee5528c7a931f 0x323e06f848b13a1) (w 0x26d459987931026 0x1f3c10d88150a12 0xbd43d84c9198b6 0x199c371849908c2)))) (q (q (q (w 0xb443c9819513a2 0xa343f58c5b0f9e 0xf4c49f8807131e 0x86c40a8c91101a) (w 0x86e62d87cf18f6 0x2d2a49fc0350669 0x277a4c7c45108ba 0xf645964b4b83be)) (q (w 0x2e2e28f8b8a965b 0x1a7262dc1ef16a5 0x31ee1b984e111c6 0xff2648c3e9081d) (w 0x150c62d492d925a 0x4a405e810898b7 0x17ee2fd8078992b 0x24fc2674c978c02))) (q (q (w 0xda42158366927f 0x326e0eb82249933 0x125a5bbcb770dcd 0x150419a4c9d87a6) (w 0x327e25a84d509a2 0xacc20184bf0b81 0x19a448e86b70e7e 0x7f43e74ca18c1e)) (q (w 0x141405a833f0052 0x2afc4588a7b07fa 0x1b0c47188c5159a 0x2024407869d0d3e) (w 0x20341ad858b0ebe 0x86c40e845f07d2 0x328e2bb85bc83fb 0x205c1c2833d0981))))) (q (q (q (q (w 0xdbc40685030862 0x32961ac8049079a 0x329e0768177024d 0x205c10184f71031) (w 0x1082654ca950446 0x3dc27b881306ce 0x29c408a881701da 0x192432788b3142a)) (q (w 0x1541b580df0ec2 0x7740e789809957 0x163410189f5127a 0x13dc5b94cad80aa) (w 0xa04656881916e7 0x1546558ca9052a 0x37c2cf8809101e 0x205c2958c749957))) (q (q (w 0x37c655880d1446 0xb3416787cf0f26 0x86c40e85a30b3e 0x1b1e363840e98eb) (w 0x1bda655c35b06f1 0xdea37bc35b0aa6 0xc411a4c0f981e 0x24bc2de402d805a)) (q (w 0x24be06f8a7a8063 0x117c5454cad87d2 0x16a42dd4a8b87d2 0xa0c3a6893b195f) (w 0x32be2908cae9963 0x87a659c5530ad9 0x273c61a4cb583be 0x32de0ef8c358992)))) (q (q (q (w 0x1994466852b0985 0x27442bc8a9e9973 0x2a7e47c80df0b7a 0x9ac4ea4cbb81be) (w 0x14dc29281e703aa 0x2afc4e984e109ca 0x162c1ad8a3d098a 0x16e24eac341094e)) (q (w 0x23343a284c10aee 0x117c45886bd0d76 0xd041b5852b0972 0x32f622f8cba9163) (w 0x2d2a532ca650b85 0x22cc1564cbf8a56 0x77c54a8cc18c92 0x175c06582ae9987))) (q (q (w 0x117c63540cb8c06 0x33161448a6498d7 0x331e1e9872706e5 0x1a8c2098abf01f6) (w 0x1adc35e86c311c6 0x163c3af8809101e 0x33261f4881506b6 0x332e240847f1275)) (q (w 0x332c363c6c7091d 0xf4c506855300a6 0x139427384ad06b6 0x202440786a30d62) (w 0xd6c101858f0ebe 0x5dc08f4553902a 0xf4c50689410092 0x104c07685a103fa)))))) (q (q (q (q (q (w 0xcfc2a986c90dc2 0x332453d80c707fa 0xdac2c7835b08be 0x20541f4821b103a) (w 0x25aa0fec5a3086a 0xcfc45645538682 0x13941fe80fb0686 0x238c35d8413157e)) (q (w 0x163c39f87450d86 0xc92364c3e906b6 0x169a370c291032e 0x71441145a789ee) (w 0x12cc2788c250016 0xfa4458496b89ee 0x86c40e8435102a 0x247447f48b1902e))) (q (q (w 0x168a666c6f51993 0x7f440c896b1162 0xdac3b0840706ca 0x14ac26441fd842a) (w 0x7f451388129163 0xc0c0cb893a83fb 0x333e18f832518ae 0x22c20fec1fd0f25)) (q (w 0x233410d881d0682 0x33460ef88ff0cca 0x80c669c293043d 0xab4524866499ab) (w 0x335e16788071493 0x13dc1b287f1103d 0x33661b587611422 0x1be466dc8c507f9)))) (q (q (q (w 0x15dc26c84e5067a 0x1b242e185bd0a3a 0x20541ad845f07d2 0x203c21784351026) (w 0x163410d881d0ebe 0x335c0e682030b3e 0x205c10a8cd91032 0x232466746c999a2)) (q (w 0x1c7422984630b52 0x1be62b78a6514ce 0x193c1ad86a506f1 0x180c65480ff07ae) (w 0x17742eb80490c2a 0x203c06380b50242 0x73c0ee875f1012 0x85466c881919ae))) (q (q (w 0xc7c18283030b3a 0x1b24149832502ee 0xb3c4038cd1102e 0x32a6076879303fa) (w 0x234c07d84211025 0x17ac11180530bc2 0x3b465482af0cca 0xd9c3af8809101e)) (q (w 0x774101836b0ec2 0x20642ce8cd7039e 0xc14181821519b2 0x205c3648293063e) (w 0x7f4167880719a2 0x2c0c0cd459d8f26 0x178431988d3019e 0xabc11180530c0e))))) (q (q (q (q (w 0x19c445985eb0d9e 0xc142ce82c50cda 0xc7c19282fb0606 0x16343af8809101e) (w 0x335c0e781dd0406 0x336440c881f0526 0xb3c4038cd1102e 0x16760fe8793042a)) (q (w 0xc0c18280b51685 0x281c16282af0446 0x1a1c46f88b30c96 0xa4c2ce86830d0a) (w 0x80c66b81dd039e 0x205c66c88190b1a 0x1d7c404880f19a2 0x7f41678807042a))) (q (q (w 0x85c15641fd8f26 0x114c356459d8582 0x1b262de85bb075a 0x114c581c5ab0b79) (w 0x32a61688c5e9687 0x10d44098c6b1029 0x31ae10d881d085e 0x31aa668c4ff0b49)) (q (w 0x31ae16885a31952 0x86c40e85051809 0x335e16885a0980b 0x275266cc4631961) (w 0x1b0c47186a3119a 0x206440b8813102a 0x10bc21a86b70d7a 0x168c6358aa50a0a)))) (q (q (q (w 0x1d7c404880f0b42 0xb441b5821b103a 0x170c2bd86f093ab 0x13045b1837298d7) (w 0x7f44ea87ce96c7 0x10bc2d241fd8f26 0x7f44da880c93ab 0x10dc4e44cdd8f26)) (q (w 0x1e4c0fe8c8699bf 0x19942bb8b5e990f 0x2d7e0ef88ff1866 0x86c40e8c87102e) (w 0x2072643ccdd0f9e 0x321e643821b0a56 0x321c66eca23102d 0x1e4c0fe880d086e))) (q (q (w 0x19d42ce831e83fb 0x20522cec8c9123a 0x13942b78ca513e6 0x233435886cf0446) (w 0x80c2c681fd0bd6 0x86c40e852b0526 0x27ce2818817094e 0x88c2728ca50add)) (q (w 0x17ac35886cf102a 0x19b4338819512e2 0x16340fe8a0718c2 0x207429582930406) (w 0x140c40b84a70436 0x13c1d1893a990f 0x13042b785a90b56 0x233436789f30446)))))))) (q (q (q (q (q (q (q (w 0x1d7c404880f0bd6 0x14ac149820303fa 0x205c253821b103a 0x321c18283030a06) (w 0x88c1ae8aa293e7 0x26042eb804f0d2e 0x80c2c680ef01ee 0xc0c4f98671058a)) (q (w 0x28fc0f081d1190e 0x140c40b852b094e 0x1d7c404880f06d6 0x16340fe821b103a) (w 0xc7a0e8c2930406 0x27ce2a685cf05f6 0x15346408bed1029 0x3b407b88130b9e))) (q (q (w 0x207c50382c505f6 0x191c32588df0e2a 0x20341b380550446 0x7f43b0829303a2) (w 0x746101858d09b6 0xa4c3258687063d 0x113c0bb83828c97 0x1540858c21022e)) (q (w 0x86c40e852b03fa 0x32606488d28707 0x15bc1eb89db0705 0x23144b886210d9e) (w 0x2ce434286870d12 0x203c32582231796 0x13f440680551012 0x13dc40b852b03fa)))) (q (q (q (w 0x2064149821b103a 0x2fcc08b438383a2 0xdea325c5ef0ca2 0x24ea4edc56f1412) (w 0x1bd46108bf908ae 0x452504c3410d82 0x2f2c15b85d7019a 0x17bc32882231792)) (q (w 0xf3c1eb86031412 0xc0c182834113b6 0x15429582930706 0x13f427b880d102e) (w 0x202440781d11032 0x7f410d881d0ebe 0x33406e85d683a3 0xadc30181150707))) (q (q (w 0x192c1118bc90322 0xc1418185ef0ca2 0x110423581369413 0x235e1f688d707fe) (w 0x205c1bb83590fe1 0x235c2eb81e1172e 0x185c30e85eb18ba 0xadc40c8383022a)) (q (w 0x86c40e820303f6 0x207c182836b042a 0x15450486c10d4e 0x203c404875f03fa) (w 0x308c40a48d78c46 0x3dc0ca8c66947f 0x7f402a81151442 0x204c5908a3e9547))))) (q (q (q (q (w 0x4360fe80f7021a 0xb140ca858f18cd 0x2854551810d022e 0x88c323864f11be) (w 0x1b9c35381d111ae 0x1d7c0fe80551412 0x2c02086c80f1012 0x1c74086860307ae)) (q (w 0xc0c182881f1412 0x1d7c404880f05f6 0xb1a086c1fd00aa 0x29fa163c2231286) (w 0x12942a683410a56 0x1fc427884f3102e 0xb1c0fc82031032 0x204c1b2858f01ee))) (q (q (w 0x20743b0859f084e 0x1541b582150436 0x2d6440a881f03fa 0x4360fe81d1021a) (w 0x163407b835b1599 0x436149810c858f 0x2052279ca6303f9 0x237c3418c6f1662)) (q (w 0x20340e881fd09e6 0x117c24944f3821a 0x2ccc4094647832a 0x20340e884f30c9f) (w 0x110c1fe44f3821a 0x14ac29086ab17ae 0x1a3c14983d10aa2 0x23ac46286030bca)))) (q (q (q (w 0x191c33885eb0cda 0x117c33986e30932 0x19cc3718bdd032a 0x20743af8809101e) (w 0x205418283030436 0x43440684f318de 0x1b9a3f8c1fd03a2 0xa440278bdd0c96)) (q (w 0x20540ca821b103a 0x43440684f318de 0xd2a325c1fd03a2 0x15441fe80dd0a56) (w 0xf8c1e8844316fe 0x23ac36f86470932 0x65430c8621118a 0x2032221c6d908be))) (q (q (w 0x15460e8810d0c9e 0xe0c56686c515d1 0xb1410181fb06be 0x1fc422f855101ee) (w 0x203463788150c06 0x20740fe81d1021a 0x179434d88090436 0x13cc18283030c96)) (q (w 0x25022a8c75f101e 0xe241e6833d125a 0x110c08b80490716 0x204c40c842b06c6) (w 0x15d42c7858d0576 0x180c2f2868f0aa2 0x2024407845f0c96 0xc0c10d881d0ebe)))))) (q (q (q (q (q (w 0x31bc40a8195060a 0x744086880d09e6 0x19d4162410d83fa 0x13920e8c58d0d9a) (w 0x104c2bd82c5185a 0x231449741d183a2 0x86c40e857b03fa 0x97c01589808887)) (q (w 0x88c110837b17ba 0x1a7c36e82c5140e 0xf4c221866d0c92 0x20244078427102a) (w 0x1542c6821b103a 0x7f410188511026 0x31d44034443895e 0x203422184f3821a))) (q (q (w 0x17bc2248c648887 0x154636d86e711c6 0x238c14087111965 0x15445ee8c651302) (w 0x37c0e781dd127a 0x109c40a83d311e6 0x2024407844309e6 0x163410d881d0ebe)) (q (w 0x2034428881300aa 0x3372221c1fd0406 0xb143368971197e 0x86c40e881301ee) (w 0x110c101858d03fa 0x29c44678cbe89e7 0x15444dc88168aa3 0x7f410d881d01be)))) (q (q (q (w 0x1352279c4f30886 0x31f41624551839a 0x204c310c0f7195a 0x13cc218842b102a) (w 0x20742c682030886 0x205a221c1fd0436 0x86c40e84f71512 0x13ce221881903fa)) (q (w 0xcf42bc8c0f0d5d 0x73425984d50a2a 0xf4c54488f3102e 0x20743af8809101e) (w 0x15422188190436 0x2dcc4098a3f03fa 0x1456221881903fa 0x206428a8b351019))) (q (q (w 0x203228ac8130886 0x20542cf861b0862 0x192e28a81fd0ab6 0x17bc327c2190229) (w 0x188424586c10562 0xfa407b858f14f6 0x154642462181be 0x20545c1880d06ca)) (q (w 0x37c32588170c42 0x206410d881d0ec2 0x3dc2c784070886 0x1052310c1fd0a2a) (w 0x7ec46a464b8d86 0x13cc406468f83fe 0x1884221881909fa 0x29d406a8b8c89e7))))) (q (q (q (q (w 0x45408b81ff03f6 0x19c430e80d5858a 0x1b6e1a0837a8d8b 0x202440786c50d46) (w 0x15407b858f0ebe 0x13f440681fd0a2a 0x206431084f7102e 0x1b1608684f30886)) (q (w 0x7f402a834113b5 0x205c29584fd101a 0x110c40c862109ee 0x298a36fc21b103a) (w 0x17bc33a811702ba 0x1a9c36d47f181ee 0x1b7c14a86c50fe2 0x20340fe851500aa))) (q (q (w 0x188427b881709fa 0x2032362c4431032 0x13dc40b84fd0682 0x1b6e22188190c42) (w 0x1b6c36fc1df0991 0x188427b88170a56 0x86c40e84431032 0x1b441ed46db8dea)) (q (w 0x19d43f880d491af 0x1b141eb86db0bde 0x4343af8809101e 0x203402a80f70b1e) (w 0x110c40c862109fa 0x35627981fd0a2a 0x1d32086c2cd0b49 0x13ce14b84438a62)))) (q (q (q (w 0x3dc06f891b13a1 0x29ea310c1fd0a2b 0x23ac462845f1322 0x86c65e881c8d8b) (w 0x28f440646db83fa 0x13fc60285091032 0x308c3a6c0d50f9e 0x7f44e88665119a)) (q (w 0x188440986db102a 0x205c282859e8fe3 0x1b6c40a84270fe2 0x3543e786211026) (w 0x14143a688168c43 0x13fc28483668db7 0x1d362138c410b3e 0x1abc0c8836d0dd1))) (q (q (w 0x285447a8acd0226 0xc1432f86670d86 0x292c4e88b190606 0x163c07b83e901be) (w 0x1d84407874d1026 0x3543e781fd0216 0x65419247618c42 0x20663b088148fe3)) (q (w 0x1ba248dc1fd0fe2 0xff4181830506e2 0x15c42bc82c30142 0x16f424c80dd021e) (w 0x20540ca845f0d8a 0x231447586e30ec2 0x1a0c342868b11be 0x86c40e880f1236))))))) (q (q (q (q (q (q (w 0xdc631080d503fa 0x110a3b0c0df03f9 0x110e2de85c30b56 0x246e2d485290b75) (w 0xc14221845319b1 0xc8436286848887 0x86c40e81fd032a 0x1b1447c84428d8b)) (q (w 0xdc4310809f0ec2 0x20243af821b103a 0x1f3a10dc819101e 0x23342d080d50db6) (w 0xb340fe89d10cca 0x86c40380d50f9e 0x2da415740d5903e 0x43e087811103fb))) (q (q (w 0x446050809d092d 0x12cc5058211121d 0xdc6080811e8437 0x234a221c1e513dd) (w 0x33c157462183aa 0x7540f385d70d8b 0x1d7e1a084008db7 0x138e130825d09c5)) (q (w 0x206a3b0c3030bc1 0x1782404c0d51206 0x126424980a702d6 0xa5c192449384be) (w 0xaba496c18b1033 0x206c2c480e31012 0xc3c2e5480981aa 0x266c2cc492f8aae)))) (q (q (q (w 0x266e07182b49323 0x276222dc45b1605 0x2b924edc46501ae 0x38c15749ef83ca) (w 0x2fd251fc91d1413 0x16242214a758952 0x29fe2bd84c08887 0x14942dd4a898802)) (q (w 0x29dc2dc4aa38b52 0x193e32782c494ef 0x1722572c0e31485 0xaa45ce4b018796) (w 0x5c00a800d0ed2 0x106c21481069607 0xce419b87010846 0x41e3b48015002e))) (q (q (w 0x231453d85791811 0x1d52590c5970e5a 0x2c12598c86f0a82 0xcdc27847bd8f7a) (w 0xcde25981f103d6 0x2ae11880ab0469 0x22fc47a87450cd5 0x117c2de4b058cce)) (q (w 0x1ab412385e096b3 0x4d42d782de848f 0x2da630386271276 0xb740dd825b11a9) (w 0x18225b9c1970636 0x8e22b0cb2d0ac2 0x1ac11c460980d2 0x117c1fe4b2d8a12))))) (q (q (q (q (w 0xbcc56f82b2973b 0x2f2e29589de9793 0x2f5e47a874514ed 0x4325eec54d0ad5) (w 0x8e25f9c5090862 0x14742b54bf583e2 0x2fde5fb841297f3 0x1fb20f6c1ed0471)) (q (w 0x1246554c0583de 0x23144758ad09843 0x30b661c86b695a3 0x307a61cc1e50565) (w 0x17043a286bb0dde 0x7944c489de98bb 0x15642e44c658a5e 0x31be36586f298cf))) (q (q (w 0xd041e98c0f1455 0x153c122851a981f 0x18de36586368a37 0xd0462e4c758826) (w 0xf540cb849898fb 0x321613d8b6887ab 0x152a643c0d91469 0x17411c425784ae)) (q (w 0x794519405d8542 0x2ac03682348a97 0x2ae023836480db 0x1b9a1b2c4b316a1) (w 0x13ec49446e7923a 0x18e28380629467 0x15aa150c2a10c11 0x32da304c0a50146)))) (q (q (q (w 0x158c2b04b518a56 0x5c00a86e48ac3 0x79c262456390ee 0x4240934345868a) (w 0x170a084c08f00ca 0xf4c1b94ca591ee 0x32ce07b8c62995b 0x273265bc2fd0e79)) (q (w 0x336c34f4cbf83be 0x8e4137821299b3 0x492109c05f13d2 0x10040768049018e) (w 0x1a9447a841306ee 0x131437586f30d86 0xd6c1f484a70682 0x238c3528cc684df))) (q (q (w 0x183a4f4c65f0cce 0xb12663ca630cea 0x2f1a354c0df0d52 0x178c34d8a9906ba) (w 0x158a5e3c3eb07da 0x17822b1c877001a 0xc7c19282ff032e 0x206e06a881a99b7)) (q (w 0xda21b3c04706cd 0x11c64c4369808e 0x1d5643787549933 0x21223fbc7f71649) (w 0x12cc5be4849807e 0x2c961688b2c90df 0x86a596c5ab1815 0x13ec19b421b89f2)))))) (q (q (q (q (q (w 0x18e0318910866f 0x51a3bcc7570ef1 0x21d45f44147842a 0x2df60058c9e9223) (w 0x2c62225c5b10895 0x163461e4b1981ca 0x1bde2c586f697d3 0x332a347c03d0d1d)) (q (w 0x162c1374c0b8786 0x124e5cc849284df 0x74256dcb0115b5 0xcb439341d18b1e) (w 0x15861df85608e4f 0xa92580c2971961 0x255a048c2a30122 0x76c4ba42a38b0e))) (q (q (w 0xb2c032811e854b 0x25d62bf84ce92af 0x2a820a1c1430899 0x327e0718c3d87d2) (w 0x2d942724cb188c2 0x129c2c6820314e2 0x1724274841a96cb 0x18be317819a9997)) (q (w 0x234a66ec4290939 0x24ea670c1dd039e 0x118c2e14ce388a6 0x2bb2673c53719cb) (w 0x2b44d84aed87e6 0x1702674c0410942 0x33ae2d682b311ee 0x101263ec53918f9)))) (q (q (q (w 0x117c6154ced88be 0xa961a082a499df 0xad2678c0df07fd 0x15c42dd4cf39232) (w 0xc7c4ad88fe99eb 0x10bc21b80aa99ef 0x33ee2a3801699f3 0x1f7a67ec29319ed)) (q (w 0x30bc2e14cff8526 0xe1427e83689a03 0x14ac44e438d871a 0x23744d94d039122) (w 0x26cc2ce873691bb 0x250c5034d058b12 0x37c3d3494393f2 0x342606985d69a0f))) (q (q (w 0x244c5384d0b97b2 0x343e2b982c09a1b 0x27ea48cc9190225 0x199445f88cd0e8a) (w 0x7841a488b09a23 0x334e6608cd29163 0x1e8a528ca511671 0x59c0894d1381be)) (q (w 0x345e22f84dc9a2b 0x21da638cc710a95 0x270a1e5c3cb0b92 0x25742a5487787a6) (w 0x272c5a5495d8b0a 0x3bc16249c383be 0xa140eb82509a33 0x9ec14586029a37))))) (w 0x2d41624d1d8d56 0xd6c4728a3c9a3f 0x8e5894e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048942596),(6,119860593524869),(10,119860593524883),(11,119860593524899),(12,1008895386771816544),(22,8560118005452541960325),(24,194072191909980),(43,9740061028098951421956),(44,9740205143287027277828),(45,9740205152083120300036),(46,70124818809616195195641989),(49,70126147164348933305843845),(54,574464631308560197744541761668),(61,25942680003083386629978382538154258800297690316804),(69,14942214005766452543494),(72,105564995944616),(85,14362935495),(93,15237379914348661735443),(95,10403119255),(100,982944339723124794798035222532),(101,51176860029090335024199122974626856964),(106,16711630906),(127,10256777031044749778962),(131,68010121061592712470364246),(132,534854781291796676850608128145),(134,1121523865061171369),(135,292768062317453321),(136,1585320401456734217),(161,990912328639144093),(163,8117405149934025408553),(165,90673421170501635002310673),(184,990912328639176863),(194,9298280537558255640601),(198,10920801280799883427865),(204,1582186419313723367543556622385158),(209,8301962670360853946502),(225,15680173838508895797283),(228,15436439719),(232,463918595072901142),(236,10920688689159931633669),(246,70124486732196270763475077),(254,35738288914452),(261,10847144907794660253730),(264,131402915176610),(265,41376927457355189595280232120340127877),(269,8523427204579470934178),(276,455615435660289574526656888980),(277,767588112586946646435689562230),(281,8560081976653508829221),(291,65798611401359282513404559324264660998),(299,138554371571889),(311,534845713204154164546376376356),(312,123159329734800),(323,10920675176161690656776),(333,7600927850414539522182),(336,70125113998062017867710609),(337,66526628208708),(338,454916893577682985),(341,13135613059884743163924),(355,1540287703248609305),(388,14610172621787475607558),(389,23576378033474275484352518),(410,112163609419908),(411,8523427179288354660498),(412,950348591616016516),(413,1022406185653944452),(418,1603336999258365957),(421,11953940561512800755716),(426,12396644407632368042000),(427,125358017388676),(430,179226167279687),(431,179227241021511),(432,179227241136199),(434,1144041864204951750),(435,15436677319),(436,15436792007),(440,55616491376532992417751176),(449,14499438098204489588742),(454,75263602228335191608819848),(461,14942340130748496445506),(462,986377388634980484),(463,89070240825423),(472,70126110225834137407783044),(476,16980222149),(483,114912656949392),(484,900808995714924616),(485,207),(490,12986944727637813633041),(493,1576312652513886238),(497,1576312102422495262),(498,1648378493627318318),(508,107606942186586263506944021),(543,186923352809492),(545,8120999981),(548,10330613552982870097937),(549,15238541878789134327828),(557,208915598630941),(577,9187491964736656031880),(578,9187518998432269516950),(581,1391665617010106388),(585,980554900165229981190756499462),(600,95116145401920),(617,8707903660212067082409),(622,4612172457769041264672),(625,13208400238163494576175),(633,2535571098588731946571302363709446),(650,5838675976),(653,1039906509222196338817910661165),(677,195719982784557),(680,1044961022799544357),(681,292184378116674758373177630790),(682,196819494387759),(684,16040902830),(685,454916894517174297),(688,4605269957576641661647759859619637851299495942),(689,17047437516),(702,1909593320134033490),(718,1950123514200047657),(723,1121523316177961144),(729,15053101678127867445306),(735,37783433363966485653487664),(745,2028404381750012634529708617285636),(746,14352044320389790793794),(747,14499438098204019703812),(748,1121523864054538393),(749,1825580282690812405835944039596036),(750,14794586003383372529668),(751,14794766178158820032578),(752,14610172612439680614406),(753,15089733908562725355524),(754,15089787958356128956422),(755,544991085148274708),(756,11400650846886330859556),(757,3481897),(758,1391681010508791828),(759,3547417),(762,3252489),(763,3318025),(764,3350793),(765,14315015690164528848900),(766,3219725),(767,3350797),(768,14351918195407746891782),(769,14462598659850004201478),(770,15827675724707367387155),(771,14794640053176776130566),(772,1657385143259897873),(773,55529900941337),(774,1878068122742440018),(775,1945622117152997458),(777,3252503),(781,55530236485657),(783,17593863929864),(784,119989614136312752498589700),(785,3219739),(788,3501383072076922303766703468608220091008647186),(789,3514653),(790,3547421),(791,1947304454500553425822304321011718),(794,3350817),(795,1544801750317023314),(796,3383611),(797,3219749),(798,3252517),(801,3252519),(803,12987070831177568362521),(805,15237542081323004903446),(806,11400416626716331769881),(807,767607453517925063802505838612),(808,3547433),(809,3219755),(813,3481901),(814,3547437),(816,66526627790868),(817,8389607453),(820,1860053724232958034),(821,1711554783766872084),(823,3449143),(826,3547447),(827,3547451),(828,3416379),(830,4612235524110300315745),(831,7969822190145161560087),(832,774708206148550700),(838,545000430460338208),(839,193138594917351635189179219972),(841,3219821),(842,3252549),(844,3252551),(848,3449161),(849,3481929),(850,3514697),(852,531445649166770198),(853,14499618272979467206722),(854,14610298737421724516418),(855,186922480205849),(856,3481959),(857,68727597391901),(860,207266331197508),(861,3449173),(863,3121493),(865,3383639),(866,20669767699),(867,292183169190877664491053121606),(868,980563363679120083354257047618),(869,3514711),(871,3481969),(875,756693807639068712),(877,118788325426386570230079494),(879,1603340847750348841),(880,1441205211434917905),(881,3514721),(882,139648849559684),(883,2892085),(884,193140408490553001469529890820),(886,1585320401322975264),(887,3449189),(888,1715930838434857028),(891,31133455808772301266485295),(892,2535568624824347401156394817552390),(893,1026909785281298532),(895,729668911339962396),(896,963859390498111574),(898,864780198695960640),(901,1116981777828708472),(907,729666712316706840),(908,1134996176338190460),(909,1477290084553793604),(911,574474001664461016664517189785),(912,188022797295641),(913,563009331008929812),(914,574471886044213639015920894084),(915,7261357680959099762315660636602374),(916,1026913084486492188),(919,119697676230353639839383581),(920,1026913082406707240),(924,15237560108916996350034),(925,2548021),(926,64875346968596),(928,3121273),(929,12949965645805820968966),(934,77078208492409442245214342),(938,136354073247864),(943,1531279404146696212),(944,119686534126692399394717702),(948,14631403655),(952,972895730300870809),(956,415961757322706005379592093700),(972,196269000245316),(987,1481701871268823048),(990,119860458913820),(1002,12986944727637813633053),(1005,119860459012136),(1016,1441205211434975257),(1019,119860459044908),(1028,12482723869),(1029,837758600931737658),(1032,1121523316178034903),(1036,175926222782481),(1037,12483231802),(1041,8560320698774136848516),(1044,119860459208768),(1053,9187519006128783786116),(1054,16980344941),(1056,1657384041869484077),(1058,1603338098971090985),(1060,3763523139640452431888),(1062,1657384041869320233),(1064,463918595274227737),(1066,1531274455739957253),(1079,1062976521022054601),(1081,138553096503420),(1083,1607844447109324848),(1105,175926223028269),(1106,175926223003693),(1107,11807033202147826008129),(1108,1396180760033222678),(1109,1396180761509896223),(1110,255045572327589054522597621764),(1111,1531279404817858633),(1112,1603350193598963717),(1113,3416373),(1114,8121139220),(1115,68727665008748),(1116,25569468534),(1117,563017031751745644),(1118,208915598770235),(1119,3449141),(1120,2150158270771006118228631549427716),(1121,105565935583377),(1122,3416405),(1123,170434436710462),(1124,3547457),(1125,120410953269398),(1126,3481957),(1127,2924853),(1128,1391671665264181284),(1129,14647012050793696116740),(1130,1582191371073917402547305542893572),(1131,1765463836863447070),(1132,25942680003081725013854013281011702741382419578886),(1133,1445699465750544392),(1134,66524816064560),(1135,3383607),(1136,2629943),(1137,3383655),(1138,35667296639277774712414246),(1139,124259512238227),(1140,3088695),(1141,3416445),(1142,563009331411771440),(1143,4612235510912603635737),(1144,209461327675424),(1145,29319624294420750732042246),(1146,3514709),(1147,3121461),(1148,3121172),(1149,563017030879117332),(1150,9187455939787927240776),(1151,20670357545),(1152,208915598770205),(1153,20737630326),(1154,8301962680807086891142),(1155,20670357549),(1156,20669898793),(1157,170431214829590),(1158,170430141308959),(1159,8781695141208057897161),(1160,76770700660638330011238416),(1161,2793781),(1162,3121467),(1163,4612235522459690565714),(1164,1391629878721429524),(1165,208915598762029),(1166,3547445),(1167,13208400242012121219113),(1168,3088743),(1169,1071983720276500646),(1170,3449209),(1171,1414215503333277755),(1172,1044962122512515238),(1173,53330676416541),(1174,175926222757905),(1175,140203236270255),(1176,1445708812874547232),(1177,209461327560736),(1178,136904701681848),(1179,2089023),(1180,176479535611926),(1181,2150158270771006118235229424582662),(1182,4353602751926666166280),(1183,71335183677961895713243301),(1184,1585335794821365792),(1185,463904849701183524),(1186,1121522215793655977),(1187,136904701681880),(1188,15973777508),(1189,118790096313830843238334500),(1190,977391630326628438),(1191,8412440461270913384512),(1192,1121522214787023001),(1193,833258850064728128),(1194,1121523864054464665),(1195,58336906516562834594365585),(1196,58337054131054968682258568),(1197,2629941),(1198,66527366520877),(1199,545000431601352724),(1200,3726679196038548660249),(1201,2531629),(1202,1121506820483260569),(1203,1711436586065690653),(1204,186922815750164),(1205,9187519006128784064680),(1206,544988887400390688),(1207,17114341563),(1208,3416421),(1209,3023205),(1210,1062977070777917636),(1211,29058965549),(1212,118211594469399),(1213,2924885),(1214,22884417556),(1215,454917442997878804),(1216,193138595101796555179694358532),(1217,574469467638996418572978274436),(1218,25233924199),(1219,463926291520061460),(1220,23958159380),(1221,31133308234820811571667012),(1222,12986944727638283100185),(1223,262472608211071987803178049542),(1224,19932323958),(1225,1117018059966849061),(1226,208915598639163),(1227,8523368657784919367830),(1228,1441187618846277664),(1229,20669825053),(1230,2398292927106118844436),(1231,88521357598816),(1232,16980475997),(1233,16979435613),(1234,8560329707622390669481),(1235,9335097462319832473764),(1236,8120467476),(1237,1062977070912282820),(1238,169880049975316),(1239,8560118009301034098824),(1240,9408767325230800699526),(1241,3080313),(1242,136902687924377),(1243,1333157301674344456),(1244,136904567349449),(1245,12885426239),(1246,9408767324131020636294),(1247,66524815949856),(1248,1414197357566189594),(1249,59380540940329),(1250,136902688047273),(1251,1040449725517078678),(1252,136903694753945),(1253,2924580),(1254,55531914428452),(1255,67626743660580),(1256,2523161),(1257,1477220814650114065),(1258,1121523864993988761),(1259,70126220906306276448059542),(1260,68727597662228),(1261,563016480384589849),(1262,1657384043010334737),(1263,1603340847884836900),(1264,3121463),(1265,118761685827731),(1266,120411020517574),(1267,13208400242012121243686),(1268,51343520665569123043289193515896160262),(1269,563017031751745637),(1270,20669825049),(1271,563009333827960877),(1272,991268),(1273,1441292075940716592),(1274,1333122117302255624),(1275,170978420703280),(1276,1333122117772058660),(1277,14021128846213328445476),(1278,20804714503),(1279,69823915520289693616095396),(1280,991252),(1281,107603585473683982331453508),(1282,68723839295533),(1283,170431215026217),(1284,2523165),(1285,1040457422434017446),(1286,1477234008990990344),(1287,7464738892633390684180597363474480),(1288,1121523316177952921),(1289,8560320698774203957381),(1290,3514649),(1291,544953148775776276),(1292,1396180759630700585),(1293,8707903660214080315556),(1294,20670881812),(1295,136904768495785),(1296,10330505466592283009044),(1297,136904567357641),(1298,10330613570576129957913),(1299,136903627571353),(1300,136903627645081),(1301,1531279404817784852),(1302,1531279404482240532),(1303,175926222856224),(1304,13135613059884407619604),(1305,1040457421292904614),(1306,12544240887016072650772),(1307,1531279405153329181),(1308,10330613566177009647636),(1309,1603340847750389796),(1310,1603340847884836937),(1311,3547165),(1312,3800322045598761295880),(1313,66526628208660),(1314,20871848054),(1315,56628070424617),(1316,56629211242532),(1317,64875346993174),(1318,2433145),(1319,136904701575369),(1320,56629211414569),(1321,162147180449267720),(1322,252563344724350988826827685894),(1323,208915598884965),(1324,1891565175984168992),(1325,1603350193599430724),(1326,108203214751035350118375462),(1327,9187509997279993208996),(1328,9372067513856114532461),(1329,170430141284377),(1330,563009333223882800),(1331,563017030879019056),(1332,136904298913976),(1333,563017029805293588),(1334,6267479993881059077077849547636742),(1335,17114341535),(1336,169331569008660),(1337,3416089),(1338,2048768509300306193827614299308036),(1339,14021056788619290443796),(1340,176477455237145),(1341,1531292599292936212),(1342,12913157752993585217566),(1343,1603340847750471748),(1344,106398385283835412284178462),(1345,11585951426612830773289),(1346,1535786853340037188),(1347,2089190),(1348,13135613063734913171476),(1349,563017030140878868),(1350,170441415778329),(1351,12101501001654192971784),(1352,20669767705),(1353,1144051209046925412),(1354,1333121018260430856),(1355,2147688456),(1356,15053020595190753755202),(1357,1711436586065600541),(1358,8121139229),(1359,68725650956308),(1360,6174687252),(1361,208915598762085),(1362,136904701313193),(1363,17047404663),(1364,17047535735),(1365,12101501001654193168409),(1366,9187415407943923081369),(1367,1261021640901419016),(1368,3088753),(1369,25233924183),(1370,70125113957525223174881433),(1371,1585355586030764112),(1372,10625612834976808738832),(1373,208915598770273),(1374,14351864145614343290884),(1375,12618104424505784590406),(1376,8707908163813707686021),(1377,8120852500),(1378,563017031751745628),(1379,7986708500),(1380,9408884439714182324393),(1381,1657384043010400304),(1382,1540295949585793046),(1383,186925231865924),(1384,229256563753028),(1385,208915598639149),(1386,2089135),(1387,563016481794523228),(1388,3088727),(1389,140200685731974),(1390,1013428676904353937),(1391,85772107710485),(1392,8120541225),(1393,125355600224293),(1394,66526628208669),(1395,1396256088190148649),(1396,186923151450132),(1397,1044961020786016365),(1398,118761685459091),(1399,3547156),(1400,563016481794465884),(1401,216195324652584980),(1402,170434436710438),(1403,8120999977),(1404,125355868626981),(1405,1040450275608436886),(1406,8707908163811694452905),(1407,17113669695),(1408,63140865323836744350787136037151031302),(1409,119860593524922),(1410,169882935853076),(1411,140203706032315),(1412,124258908168355),(1413,991261),(1414,991257),(1415,1026913084218056728),(1416,65289410679062857581273236),(1417,202326179414064),(1418,828750302836629639),(1419,15053020599040051101762),(1420,5503000581),(1421,1603336999258365988),(1422,1441187619047579689),(1423,1121515067357331608),(1424,563016481794433044),(1425,124809067028678),(1426,9187383869000824160409),(1427,436889300391763993),(1428,2251510887994791519974630409420804),(1429,118761685434439),(1430,8389353540),(1431,2695449),(1432,9335169524312118607992),(1433,136904768676041),(1434,136904701567177),(1435,1603336997580415012),(1436,175926223028265),(1437,2150158270771006118228631750852614),(1438,118761685827607),(1439,27984764969),(1440,35738289020969),(1441,208915598680155),(1442,2695465),(1443,13135108660576446341156),(1444,186923150901267),(1445,1603340847884836905),(1446,1121520017039089824),(1447,911234489611508778457467584558),(1448,68726255288361),(1449,1121526065091354788),(1450,1531277205123080217),(1451,463926292795432980),(1452,208915598884961),(1453,2089071),(1454,13134568224772871004201),(1455,68726725320745),(1456,1582191371074175688496132072275974),(1457,32644723813294625893433412),(1458,463926291654320148),(1459,8052408799748245018133468740354068),(1460,28682973272333631131873997489979497151350664462342),(1461,139103590645933),(1462,102768582491377552454713357),(1463,1391638675888308232),(1464,153933305774087),(1465,234973840262091569683185329389592411469847284502544388),(1466,13135221312139983339556),(1467,194068164771872),(1468,27404360062709763976092039114932252269254893764612),(1469,2629668),(1470,9335097462318087569571),(1471,186923487027220),(1472,195720251220004),(1473,136904567431369),(1474,13135613059884743204884),(1475,463897152649986068),(1476,227057339383875),(1477,14610312254268725903426),(1478,1947304459941199242945950717706246),(1479,1441187618846269481),(1480,22817562644),(1481,186922480279572),(1482,973123633484091252228661723156),(1483,10920783266401373855749),(1484,193520556695584),(1485,111232096331939019871346729),(1486,1531292599292936260),(1487,3448953),(1488,175926223003696),(1489,175926223003689),(1490,238048629973033),(1491,24696709168),(1492,1837529677976879150),(1493,1585320401457340448),(1494,1333091880732508165),(1495,1441205211435089949),(1496,10330469437794794242065),(1497,1603340847750127651),(1498,17114644673),(1499,105564659392553),(1500,17114710079),(1501,3547161),(1502,3088409),(1503,1013430876867469472),(1504,1396180759630569497),(1505,1441205211435089945),(1506,56631627194409),(1507,32702415019458286060440558443181070181536240812036),(1508,11364333866223881453592),(1509,1603350193733672996),(1510,1441187618846253097),(1511,124259512541362),(1512,462830544142487053136747127508755028279312),(1513,1062976521022021796),(1514,24696946767),(1515,15829197995813016141844),(1516,22817767491),(1517,193520556802127),(1518,1657456061760274480),(1519,463918595274252313),(1520,11585104751532957753367),(1521,1441187618107891729),(1522,2793497),(1523,554629177676250378731163729936),(1524,495452588557713449),(1525,118779396932022972971008004),(1526,1121520016703406230),(1527,802215371406632653983806726148),(1528,68725986967577),(1529,1121520015763841193),(1530,70126146975193350909526149),(1531,886468435639804847612737404950),(1532,1657454962382864432),(1533,10330325317109160247304),(1534,11807330404531679223839),(1535,1585320401322631191),(1536,1603340297994346537),(1537,186921540288531),(1538,8449473569807235809324),(1539,8523404677778193956936),(1540,563017031751745633),(1541,2150175607069896720337866078683142),(1542,4612235516962065121300),(1543,3726679202635618353160),(1544,10330361346456203501573),(1545,43435608637448),(1546,1008912425845882908),(1547,51682885484569),(1548,563017028999684137),(1549,77078208519438738671583400),(1550,3501383072076922303766703468608220091008647191),(1551,13135613063734913368132),(1552,12101681162133103575113),(1553,136904768757975),(1554,8560329705973257404578),(1555,13134644785966536302633),(1556,169882935853115),(1557,68725651234841),(1558,12581827941052992733254),(1559,3121188),(1560,68727664902180),(1561,68727664844841),(1562,563009333827764260),(1563,1657385142790258733),(1564,169331569041428),(1565,233653469315120),(1566,6174728212),(1567,1148536666665304216),(1568,9408960997608574730392),(1569,169331568836613),(1570,45082124427269),(1571,3984951634066061688852),(1572,212947450041573385342862540804),(1573,3023169),(1574,53330676228104),(1575,2793492),(1576,68725986967572),(1577,51509978373944356407347283210151182340),(1578,1441205211435089951),(1579,175928370536479),(1580,990912328639078547),(1581,9335174024613210726569),(1582,4612235516962333753412),(1583,136904567095465),(1584,3800322047248028737568),(1585,10330613546385800347668),(1586,56631627194388),(1587,17114644654),(1588,170441416032278),(1589,4612172462718655815748),(1590,1391679362986426450),(1591,2924887),(1592,6913040429),(1593,56629211275305),(1594,36876591371248183024336918),(1595,328789163828871193),(1596,328798509946183705),(1597,292187098531859823111512309828),(1598,4612235513113438920749),(1599,10920801279150615986201),(1600,1657385142522028080),(1601,136904567234713),(1602,1924881752448672614255596684069215775572035762137786875910),(1603,12544240887016072650777),(1604,1049464070926041191),(1605,2629657),(1606,35737349390361),(1607,6510272537),(1608,1540295950055694406),(1609,3416084),(1610,534854781291756143354450206856),(1611,1582216129874555527191914881269764),(1612,136904634474695),(1613,1333091881000968200),(1614,1585320401457192992),(1615,6174728221),(1616,309521886412729833754672644116),(1617,208915598696540),(1618,169882935984220),(1619,7969822186295729070103),(1620,136904566972569),(1621,12101528030949210136584),(1622,1477234008990990404),(1623,25502392427),(1624,6510272541),(1625,10330613578271906013204),(1626,1333121018260430886),(1627,531460494117224468),(1628,1391681011113017380),(1629,8389361689),(1630,8389402649),(1631,55531914428457),(1632,2433060),(1633,55528558764040),(1634,4612172457770047873065),(1635,36876591371248183024271385),(1636,29058965545),(1637,9408888943313138933970),(1638,23958691881),(1639,53171270007002193323556708665327484934),(1640,1121523315305283753),(1641,35736879677476),(1642,1333122118912909348),(1643,136904768299161),(1644,180875837456452),(1645,8032626513990533241755717719015430),(1646,1013430876867133593),(1647,136902688120985),(1648,14647012054643261980678),(1649,170158797699037393845380075860786378047494),(1650,1711436585126076493),(1651,1711436584656314445),(1652,631417430082818550571086381193),(1653,4612172457768638513172),(1654,1531292599292821524),(1655,68725986779161),(1656,186923151409177),(1657,18857885716),(1658,208915598860396),(1659,454899300653465641),(1660,136903761911961),(1661,9335119974269313196195),(1662,55529699786793),(1663,1008898681950707761),(1664,68726725247012),(1665,1135043460841013357),(1666,66524816064553),(1667,136349643374613),(1668,14499438098204221030404),(1669,118789505977457297735073796),(1670,187473510866964),(1671,170430946590758),(1672,1391681011582804004),(1673,125354526933013),(1674,10330460425648139870228),(1675,4612172460517820334112),(1676,1396180758221234195),(1677,11068532868722635128873),(1678,17614096554156082120668578286408024070),(1679,1396180758221201427)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1792690c1df0441 0xa144fc4d23832e 0x1642fa85e09a4b 0x34a617e8bae9a4f) (w 0x16e2695c1d70569 0xd0429583fd0d7e 0xa4c5bb8c9c8d7f 0x14cc2dd4d2d832a)) (q (w 0x14c423685c29a5f 0x34c629885c288db 0x2352699c53119c9 0xd6c2074d358372) (w 0x34e607b8a4a9a6f 0x206269dc5e30d35 0x2842b64819832e 0x34fe1ad8cac9a7b))) (q (q (w 0x25ce51e89730ac9 0x15426a0c3410d5d 0x36c5294551867a 0x150c3fc404b8096) (w 0x282c44840db90f6 0x350e44b887f10c2 0xc926a2c5711865 0x33041124d4796f6)) (q (w 0x222c21388809983 0x11bc3aa4d49913a 0x14bc5ae4d4b88ea 0x186c43d4d4d8ae6) (w 0x23d453d4d4f90b2 0xac4431885b0cce 0x77c2ba80df0c36 0x23441584d519126)))) (q (q (q (w 0x354e2b981df0a56 0x355627f84fd0fad 0x355e27f84f70fc1 0x1cc46a083411509) (w 0x15cc3eb87e70fc2 0x15d46784a858aea 0x356e1468c8c9ab3 0x12cc19b806300d9)) (q (w 0x1b646684c080c7 0x28e26aec9131a81 0xcdc4ff4d5f81be 0x35766ae89d093ff) (w 0x1efa6b0c58f1101 0x163c4154d638b1e 0x359e2c687c49acb 0x1afa6b4c58d1061))) (q (q (w 0x15d42b88d6b88be 0x35be2c787f89adb 0xab26b8c4730fed 0x11bc2b148d191a2) (w 0x14742e3856388ea 0x2561e580949ae7 0x68a482c3cb1209 0xf2c4d841a38796)) (q (w 0x26f61e589bc9363 0x5200bc3cb002d 0xf2c00640158796 0x2c0e1e58b02801b) (w 0x33ea083c3cb020d 0xf2c14d4cfb8796 0xf2e1e58ce88537 0xb4a54dc5711535))))) (q (q (q (q (w 0x2fc44464ce98216 0x23fa6bac8a10aea 0x13dc44a81df1972 0x15cc4508d751846) (w 0x163c441858d1136 0x32e63f48ce905e2 0x316c47a8d411129 0x32f44e888a10cce)) (q (w 0x2cd46118865111a 0x163c44d888309fe 0x32e62ba8cb90b1a 0xa140ca804b16f1) (w 0xbb428e88371036 0x113c3e585c705e6 0x2e4c5bf8b550892 0x23d432d80df1542))) (q (q (w 0x24243338665142a 0x16442ba87e903ae 0x32e4402887510a6 0x206c642831c8097) (w 0xbb415d80f301de 0x285434387cb1abe 0x118422880510c72 0x197c33388bf08ba)) (q (w 0x37c4e88aa1189a 0x226c4418b3510ca 0x20dc2c6858f032a 0x16442ba804b059a) (w 0x201443a88530f12 0x2fc4450404b9972 0x882025c5750096 0x219402a8115057a)))) (q (q (q (w 0x37c6a688951706 0x199450a85eb119a 0x20140eb89090cce 0x2fc6025888d1972) (w 0x226c44184ff1845 0x1fa2642c58d0b1e 0x12c4468c8517e2 0xa4c0ef8d468097)) (q (w 0x6541498c8c97e3 0x321465e87e6990b 0x32e636c83e2991b 0x14cc5a981ef0ff5) (w 0x30145a94ce98a3a 0xc82602c51d0a66 0x65445f8687126e 0x35de367856a9aeb))) (q (q (w 0x35e65718af90f99 0x21e26bdc58b1131 0x162c3ff4d7d8b1e 0x35ec44047ff8ff2) (w 0x36062c7887c9aff 0x360e43d858b111d 0x3616443858b10f1 0x361e3f1858b0fb9)) (q (w 0x21626c4c58f10f5 0x5c3804d8b8b1e 0x1a1c4f9856c9b1b 0x27ce33288bf0d9e) (w 0x21626c7c1410899 0x1f726c8c85f0b16 0xbc43f94d938b1e 0x218c412885d1a9a)))))) (q (q (q (q (q (w 0x365e17887fa9b2b 0x77c15688cf1b29 0x162c4184d9590ba 0x16346c048319056) (w 0x223e2c6888e9b33 0x2dd23f1c58d0fc5 0x199455088cd089e 0x218c06f89d103be)) (q (w 0x366e2ba857310ba 0x187c0c382f50f85 0x77c6bc88931a26 0xa4c6604d9d8216) (w 0x367e6cd80551b3a 0x150c4d0c9a11541 0x36862ba889901be 0x220406f80db1341))) (q (q (w 0x15d43ff8da10b16 0x2dac3fd40db8972 0x14742e38d7e8fff 0x15cc6c181df0986) (w 0x1a445f782229343 0x2f445cb85d504d2 0x37c2ba86af1722 0x364430d8d828d23)) (q (w 0x59c12f86e896d7 0x31141908819064a 0x15d40ca8c4d1472 0x1a1c3338a1501be) (w 0x226251cc9d1117e 0x35e411048998b1a 0x17ac08a82bd05e2 0x199c3328893142a)))) (q (q (q (w 0x15406f89d10c36 0x355a15ec3191b2a 0xa146604b979a82 0x147467a4bd183ae) (w 0x10ac2188d8497df 0xc7c6578690988b 0x23d42f586870e8a 0x35fe0c8817f142a)) (q (w 0x199445f846708ae 0x1fc26c2c61f0cce 0x5fc3484da1851a 0x1a46192831f195e) (w 0x17ac6a9829310d6 0x22fc3a286870cca 0x28545d888f51726 0x2a8422b89d10cce))) (q (q (w 0x216a6a9c57501be 0x17326d1c8850c36 0xb4c0258da5864e 0x10c46be404b8216) (w 0x16344434d7d8856 0x35841798d629b4f 0x362c30d8d889b53 0x35bc6d08d649b57)) (q (w 0x2ccc6b08d6305ea 0x13fc6c04d638a12 0x35be21d858d0b3e 0x15042c18c590029) (w 0x65415d83209b5b 0x9ec1458b689b5f 0x3bc176831d1036 0x1ee43f980f30576))))) (q (q (q (q (w 0x36bc6af42bb90ae 0x22fc3438667142a 0xfc46c74daf93a2 0x20a411383371b1f) (w 0x20bc259854109aa 0x1ecc41285c71a82 0x1abc19e8daf106a 0x2a842278d631ade)) (q (w 0x199c47a8b5501be 0x274445f86870aea 0x42c0258487059a 0x15044658b029b5f) (w 0x3b415d8d41111e 0x197c31c8d5f032a 0x28545b888bf0d0e 0x37c5bf8b931722))) (q (q (w 0x2d546b382f505da 0x15d44e8866711ea 0x326444c85c71ad2 0x35bc2c8859f1b5e) (w 0x37c550844f1ac6 0x15d433388f516aa 0xb344e888bf0d0e 0xaee085804b090e)) (q (w 0x350441288571471 0xaec28284ff111e 0x8542ba8b551ac6 0x199c47a804b059a) (w 0xaee4e888bf0d0e 0x232e2848d7d0b3d 0x12cc519822709a9 0x16346a08d811b12)))) (q (q (q (w 0x358e2ba80ab1b16 0x89c19b83f31b59 0x221c44284b309aa 0x216c2e3858d1a82) (w 0x358c2038c231a92 0x2a84357844f067a 0x37c2c885750b3e 0x232c4e8866711ea)) (q (w 0x217a6b7c04b0576 0x223c6a0885f8b1a 0x35bc6bec50509fe 0x12c2ba82bb1196) (w 0xaee4e8866711ea 0x22142598bef099d 0x216c2c68d41110e 0x1abc19e8d631846))) (q (q (w 0x29ec46588bf0e8a 0x274433388f50576 0x35f4025857501be 0x23d415d8a7b1196) (w 0x12c06f89d10cce 0x2cbc555404b8aea 0x1542068409022e 0xaee19e837a822f)) (q (w 0x2584204c2f50f95 0xf8c1418742881b 0x357c64e87f102d2 0x114450a86e30d0e) (w 0x2a840288667117e 0x37c2ba8c4d055e 0x35ac4324743832a 0x15d42b889c5112a))))))) (q (q (q (q (q (q (w 0x1f5c5f8885c9197 0x1546ce8d4692c3 0x1d5c3a14a7b8526 0x258453d87438fb2) (w 0x24d40ca8c8d0b6a 0x42c21d840709fe 0x168c24385a109fa 0x163443e49618096)) (q (w 0x361c6c88d2d022e 0x32143eb4117832a 0x21f4593874290fb 0x16842818117080e) (w 0x268208bc9610096 0x23d446683ff089e 0x77c15886670cca 0x361c6c180df197a))) (q (q (w 0x12c2d185750856 0x45c2858961022e 0x45e4b0804b0b42 0x356c450840d1009) (w 0x225443283d31196 0x45c2848c5f032a 0x274208bc04b0b42 0x355208bc1171aea)) (q (w 0x24d427e840d9b36 0x216a285c04b0b42 0x142c6228d9114d2 0x142e08b804b0b46) (w 0x23d46a08d9f0fc1 0x13fc49a89d10cce 0xdac02585a10aea 0x1ffa3a1c5b50a16)))) (q (q (q (w 0x2a8402a844f17a2 0x1ffe2ba87df01be 0x109c06d8c791b0d 0x1d0c2da850b0ffe) (w 0x36e02585a3022e 0x361a3ffcd411109 0x23d43ff842716d6 0x15d406d89d10cce)) (q (w 0x1d0c2da850b06d6 0x36e02585a3022e 0x1ffc2138d411b05 0x1ffe4e8866711ea) (w 0x142c3a180db18be 0x12c2d185750b6a 0x367c3f340db822e 0x13fc49a84fd1aa6))) (q (q (w 0x2a1402585a101b6 0x168427f893509fa 0x3642285c0db0096 0x1d0e622885b084e) (w 0x361243ecd7b1a91 0x37c65d89d100aa 0x232e43487df19fe 0x119c22b8c131afd)) (q (w 0x187c3338665117e 0x274455080550526 0x232c2138d8701be 0x1d0c2ba84b918be) (w 0x45c06d850b10fa 0x1ffc2c8804b0b46 0x15d408b850b0e86 0x365206dc04b0b46))))) (q (q (q (q (w 0x15c46aa885d1866 0x168427e893501b6 0x186c41741178096 0x199c47a8b97057a) (w 0x45c06d857513a2 0x168427e84ff126a 0x354208bc5b50096 0x2a1406f8aa108be)) (q (w 0x13fc49a84fd022e 0x121c02585a10aea 0x219428487e8822f 0x5dc1768146857b) (w 0x113c2308a970f66 0x209406f8ac700aa 0x42c3e888310856 0x45c06d804b0b46))) (q (q (w 0x118456340db8b6a 0x45c1798d6701be 0x45c42f40db81b6 0x36c02585a10a12) (w 0x23d46a0888e828f 0x317c0a389d10cce 0x45c025857501b6 0x37c22f8ac681b7)) (q (w 0x36e06d81171132 0x24d427e85b50819 0x23d46a0804b0b42 0x15d46c489d10cce) (w 0x224a08bc04b126a 0x36ac54241478c36 0x13fc49a84fd022e 0x1f7a08bc04b0b42)))) (q (q (q (w 0x45c534840d9b46 0x168427f893509fa 0x366408bc0db0096 0x142c5348da68a17) (w 0x12e02580db022e 0x1ff206dc57114ad 0x162444f41178c36 0x225a30fc04b0a17)) (q (w 0x5c1e447438b1a 0x20c63a085bc8fff 0x217e6708caf0d59 0x16f423184531601) (w 0x11ec239875488c7 0x206a44cc7c710fb 0x5343e38b7905da 0x75c12a831d004a))) (q (q (w 0x10f42e6880105f6 0x147459885430526 0x171c5d886af1726 0x21b42ba8ac7089e) (w 0x23d450a80df1096 0x1a1c332865b0cce 0x1f9402589d1117e 0x53630f804b1066)) (q (w 0x33c4227857316e9 0x23342ba866711ea 0x224406f82b10cca 0x12c3f2814d1326) (w 0x12e41498690829b 0x17ac563845708ce 0x22fc3a286870cca 0x23d406f8a151762)))))) (q (q (q (q (q (w 0x1f9443689d10cce 0x12c419814d113a 0x1a446a288908d23 0x12c0a6889d0fca) (w 0x1a4668882ac829b 0x21fa0a6cb0d0299 0xbcc3e348cb8b1e 0x2686563846112c3)) (q (w 0x29ee4d08c511139 0x37c0258a858aea 0x16240258889029a 0x2c9e2a085c6958f) (w 0x5400680170031 0x2dd62358aa096d7 0x2e5e00680151b19 0x30fa593c475164d))) (q (q (w 0xfc42264bb186c6 0x2f4624f83df0eaa 0x4ac5e8844f1541 0x21fc32f863905be) (w 0x206c482858f055e 0xbec186830f1362 0x37c2ba85710b9a 0x2b1c30f804b0f06)) (q (w 0x351a0a6c589029a 0x2b1e0f2861f851a 0xc62b880310dd9 0x20025f7c8cf098d) (w 0x147429984d103de 0x26946ad880097e3 0x199c47a86af067a 0x12c2ba819513a2)))) (q (q (q (w 0x20ca609c14d09f6 0x37c2ba8c1314f6 0x350451c4a7b8096 0x15d44e8866711ea) (w 0x2244436814d042a 0x2caa51cc04b14f6 0x28e44194a7b81da 0x2224542804b1112)) (q (w 0x12c3a1804b01be 0x2c8c2784a398b12 0x2a16212850106c6 0x147429984d31001) (w 0xfc44bc4b2399ea 0x2c9c49b8755057e 0x22745f88cf492f3 0x12cc2e484eb12f2))) (q (q (w 0x12c2c7887f09f6 0x1d1432f88df1472 0x5340fc89d1117e 0x2cae2128bb092f3) (w 0x42c2ba8d4110c2 0x12c2c7887f0a16 0x11340618bce9763 0x2c9c3aa806307e2)) (q (w 0x113c19e8b23113a 0x25e45428d590d5e 0x2ec444884fb0966 0x199c45f88f50e8a) (w 0x15d42c789d110fe 0x42c16b8a39029a 0x1d0c2c4804b0a16 0x2f42031c5890096))))) (q (q (q (q (w 0xc344d8881b124e 0x356422785cd05f6 0x197c333863911ea 0x12cc564890513a2) (w 0x232c3c1857109f6 0x28e444f8063029a 0x357444840638096 0x232c595886100c6)) (q (w 0x12c44f810b0aea 0x162402587431472 0x18e0698ce08097 0x30e0ef83411399) (w 0x15cc3f4889510ca 0xd0437880da829b 0x142e2b98b1a85af 0x1bc627f850906cd))) (q (q (w 0x351a482c52b05ad 0x10bc2cf4927831e 0x12c3d58aa712f3 0x2a1617a88049473) (w 0x249c45087cb054a 0x21940ef82931a8a 0x223427b84fd112a 0x2a9a152c7e91472)) (q (w 0x2aa441b82a51846 0x77c666850a854b 0x13f444a8865124f 0x2aa43f482a509ee) (w 0x22be2ba88ae854b 0x10bc15282d119a1 0x2aa4553804b0f56 0x15441fe42a5913e)))) (q (q (q (w 0x1d1448e86bb055a 0xa4c64045518e96 0x2aa60c18b729473 0x2c8e14983d313e5) (w 0xd045b9c5731399 0x9c0698bea9763 0x2ce25e8c2af055a 0x169a5f5ca3915fe)) (q (w 0x13025f8ca3319f2 0x23341fe8c139346 0x15cc333866511ea 0xf345ee4c3f8aea) (w 0x5745cd8d2697bb 0x12c6a38b39013a 0x1a1c33286cf0bd6 0x33045b982ad117e))) (q (q (w 0x9464b4b9b8526 0x234c1234c458756 0xb740978131025a 0x2962123c57105be) (w 0x11841ff8a598d76 0x1e8a628c18f01c6 0x12c49a8b0f1762 0x1e7c2d1842b0f36)) (q (w 0xb4c2c6858f0f4a 0x33843b04bb18096 0x31e65278d988ec3 0x251c642c9271b11) (w 0x13dc4944c8d9b32 0x31e46468d8a9253 0x306c6424c799b26 0x31e421b8cf91b16)))))))) (q (q (q (q (q (q (q (w 0x306e5d88d991b26 0x334a4bcc4fd12f1 0x25e460d4c7983be 0x2e6a4bcc2a51762) (w 0x8c14981df174e 0x31e4149803d1982 0x1994367836b16e6 0x26e444781df055a)) (q (w 0x1f8c1528c1b1ad2 0x15c45ac47e392f2 0x21240c18322911f 0xdcc15c81ff00a6) (w 0x19443528cb5152a 0x142c37a86f31192 0xf4c0ef82930682 0x25e61758d789093))) (q (q (w 0x2d665088b23055a 0x217467b82b918f1 0x143864b9b8526 0x2dc289826707ca) (w 0xb7c16e8a390ade 0x1a0c34486390d9e 0x1dec42382fd063e 0x3540ef81dd039e)) (q (w 0xf4c5ac82af055a 0x136c2b88b9b1646 0x41a289c2931422 0x46c66e8475001a) (w 0x17344f28421062a 0x101c4a4888509d2 0xc561a087f2820f 0x19944668d4d05d6)))) (q (q (q (w 0x41c0ef8b73055a 0x10840828316820f 0x25242ab84e90b9a 0x11bc23a8b029293) (w 0x14c12387c09647 0x216c17e81fb05ea 0x171c59188690ff6 0x130c6a6851d0a5a)) (q (w 0x197c3328639119a 0x33041968023007a 0x77c5b98c79055a 0x144c08380d51292) (w 0x28442d185730526 0x2ec460d842f0b3e 0xa3417587cc820f 0x332a123c2ad13e6))) (q (q (w 0x91a289c59f07e2 0xa344f9424792f2 0x25266bc87cd055a 0x6ec2f18cb90929) (w 0x2dc098812d0292 0xb7415782ad068a 0x22cc4b886e305be 0x1a0c342868b0c72)) (q (w 0xbd43d6818f175e 0x91c06a82fd1292 0x1f4c2b9857107a6 0x2d3205bc7e10eae) (w 0x1f6c21084750236 0x2dc3ef85c909d2 0x168c20381070fae 0x10bc289859f1422))))) (q (q (q (q (w 0x338a05bcc1b1762 0x16f465783030a62 0x1a1c3a2831f0b76 0x351c45f8183032e) (w 0xc7a083c571055a 0x17ac343821f0572 0xa4c1568665117e 0x5400b86fa8237)) (q (w 0x24cc54d4247801a 0x23ac44742b9831e 0x35417e8b390d0a 0x224c15c872905d2) (w 0xa4c08d81df1af2 0x2dc5d88c1b1422 0x1f0a15cc2a50fc6 0x113c5a681a90cc6))) (q (q (w 0x2ce434288eb0b7a 0x77c4428893126e 0x15c450882b90236 0x1f8c05b8c1b1762) (w 0x315c23142b9854a 0x41c45f86870e8a 0xb5a083c571055a 0x1f5c4a387e10e62)) (q (w 0x10bc2b982b90fce 0x1f8c05b8bb11836 0x249c41740b7854a 0x306c3e888251422) (w 0x1f8c15280b71762 0x275205bc2a5150e 0x163c3cf42b985a2 0x13fc0258cd705af)))) (q (q (q (w 0xaba231cb35068b 0xc7a24ac575135a 0x252289c3030506 0x48c094810500ca) (w 0x1f8e49b88a28fb7 0xaa2493c8bf0d0e 0xfc45e784730286 0x20ec2a08009001a)) (q (w 0xab40e68b5316fa 0xa34495878d124e 0x118c61187a10966 0x12c62d879109fe) (w 0xa9405b83451422 0x223c22f8550924f 0x308c3d089270f52 0x12c2ba84b31422))) (q (q (w 0x154605b834509fe 0x2dcc0f282f50f21 0x5438b49278096 0x38c493878c9267) (w 0x12c3cd8341092a 0x125448287a8892b 0x12c2b987a30f36 0xd142a882b908c6)) (q (w 0x359215cc0b709fe 0xae43ca895313aa 0xae605b804b09fe 0x289a1a2c58d0f49) (w 0xae46cc834505a2 0x2f4a05bc04b016e 0x72c0e28bcf1662 0x72e259821b1416)))))) (q (q (q (q (q (w 0x20cc49582f50f8d 0x46c0eb8801016e 0x46e05b88330526 0x1d5215cc2fd1035) (w 0x7bc4d344638a8a 0x7c40f5870a892b 0x1e961a08b628aa3 0xd641b1886107a6)) (q (w 0x151c3aa83f10836 0x1ea482c5730a3a 0x100c19083ab004a 0x18ac47a868702a6) (w 0xa0c1578667117e 0x24ac0718461052e 0x3112012c575031e 0x1a1c12a84c70a26))) (q (q (w 0x199445f865b119a 0xab40c18197031e 0x7942978ac7051a 0x1a7c1b944c78ae6) (w 0xf5453e8110924f 0x17e4369805700fe 0xd8458c869b0d32 0x1a7c36e837306f6)) (q (w 0x1f1a03fc04b0aea 0x21b412782f5004a 0x44605b88330f02 0xd443aa8d8f1305) (w 0x1ac38f887d0772 0x282c0e584f9041a 0x5bc18b41cb8f06 0x11342e68143083a)))) (q (q (q (w 0xcd20a1c3f108e6 0x171c4d58ac108f6 0x13ec56481431662 0x1f1c0e5811b0fca) (w 0x444400828d1256 0x12c3d382a50966 0x163c43f858d112e 0x171a08dc0b71066)) (q (w 0x200448280251132 0x21b408d8891098e 0x163444b88330f02 0x9605b858f10fe) (w 0x3b40f481b9057d 0xfc449b841d1672 0x12e4152824f08c6 0xabc013873f11be))) (q (q (w 0x18ec4258107123a 0x21b462b88190c06 0x1d2c46485130f02 0x163c43f845f0b7a) (w 0x20cc012889d0ae2 0x1f8c400411b816e 0x299c28783e48287 0x1f941e982931472)) (q (w 0x13445e984fb10c2 0x179438781430236 0x1b3c40c851318ae 0x16f43a587471192) (w 0xa942b884b308be 0x41c0e6858d112e 0x21b44258025113a 0x46e05b88330f02))))) (q (q (q (q (w 0x315c1578d090c05 0x232448e88190a26 0x36c0f381d50e96 0x2274083811b1122) (w 0x1e04436884b004a 0x3372012c0b71066 0x17242ab81a31a96 0x1724152411b8f06)) (q (w 0x11c433187c68287 0x128466e83b30eaa 0x15c40a185570346 0x222408d889d0f06) (w 0x225c2c7887f004a 0xa9402587a70b1a 0x312c4534025816e 0x171c28e82ed0ad6))) (q (q (w 0x1f1c2e4854d10fa 0x444400828d1256 0x10a444483d3054a 0x21fc012842d10c2) (w 0x20cc02587a70b1e 0x13ec3f24111816e 0x180c19e8bd109aa 0x247435d851307fa)) (q (w 0x7340c181971192 0x41c018874b0e8a 0x44444e845f111e 0x212c43685750966) (w 0x21842c688970f02 0x10a44448833085a 0x1e9c2c7887f004a 0x22ba018c0b70096)))) (q (q (q (w 0x227446289711826 0xd046b6884900fe 0x15cc1e980311122 0x10b443088330b1a) (w 0x21fc01284291112 0x2dc02587a70b1e 0xc616787aa804b 0x169427f84fd0299)) (q (w 0xc60258031126a 0x2a9c018842f0f55 0x369449a40318096 0x12c16b40318062) (w 0xd0461f8bc880ff 0x1e8c59a879b0096 0xc41668b0f00fe 0x35143d440b78096))) (q (q (w 0x1e8c166878f016e 0x2f2205bc04b0062 0x2e743d041078096 0x41c3d4857514d2) (w 0x1bd4379891d11ea 0x2c3c3cd850b0682 0x2dc2d084ff09fa 0xc402587a300fe)) (q (w 0x10040718da880ff 0x77c28586f311ea 0x36246c58d930682 0x16d42d08aa509fa) (w 0x1fc16780310aea 0x41e16785a0816f 0x36c6b0411180fe 0x142c3778745016e))))))) (q (q (q (q (q (q (w 0x364c0ef84fd1b16 0xc46c4811109fe 0xc603f82cf144e 0x272403fc04b068a) (w 0x1fc2178d98816f 0xc601280b70062 0x1fe0d781a10129 0x12405bc0c7023d)) (q (w 0x4462b88c1881b7 0x50e2a682790b7d 0x243c03382730129 0x19e25984f91416) (w 0x28345e8869706c1 0x53601887811096 0x12cc27d8ac90fb5 0x1f1c177880082df))) (q (q (w 0x5bc3f286630222 0x414033886107a6 0x1e0c2b881290246 0x94018804b0f4e) (w 0x153428e86088223 0x234c49184d90612 0x6dc10681eb05be 0x4ec09e870b1036)) (q (w 0x26c404a81750256 0x13ec02f8ac900ca 0x15c4024814d0fca 0x1e04425886d004a) (w 0x136c02587a70f06 0xcf405b80310966 0x1b8c3e383fd1282 0x247435086bb0d9e)))) (q (q (q (w 0x39407180d30c72 0x1d2c3a287470e92 0x15c42de8a6b0e7e 0x12c01887a70aea) (w 0x2de1e9840708be 0x952091c031113d 0x9203bc53500ee 0x21fc08d88891342)) (q (w 0x12c3d381230b1e 0x38c4b0411b8062 0x46e01880250236 0xe22091c5cd0245) (w 0x4ee27c8363069a 0x19c09d89e50ea9 0x48a033c78306c6 0x232a09ec025064e))) (q (q (w 0x2dc444414d8062 0x46c44e81270796 0xc440338861027a 0x227c0a680250246) (w 0x19e018804b0f4e 0x117c08880c714d5 0x227409e85750ae2 0xc444f814d0236)) (q (w 0x136428e88fa816f 0x27940f9803309d2 0x55423e80eb05f2 0x4a42e483df018e) (w 0x12741e584a1089e 0x19c08180b71112 0x4f402587a70ae2 0xc343c189b1029a))))) (q (q (q (q (w 0x2274012889f0246 0x16fa019c0310236 0x2da4314825b04ce 0x123c19f815f088e) (w 0xb7416f83fd1282 0x1d2431c86bb0dc6 0x38c069873f0e8a 0x117c1e98a6b0b7a)) (q (w 0x253421488611112 0x26c440d80970066 0x15c409182fb061a 0x212c43680250aea) (w 0x12c3d387830f02 0xc444f811b113a 0xa82019c14d080e 0x31c1598501039a))) (q (q (w 0x35b43ed891d10c2 0x35142dd87e50e96 0x1e9c0a6813d0ae2 0xcc448852b0096) (w 0x48c3c189b1061e 0x46c44e8025113e 0xb43f240678062 0x264c27584e901d6)) (q (w 0x1d5467589e508e2 0x4a42e483df018e 0x12741e584a1089e 0x206c033888915da) (w 0x14ac091830d1362 0x12c3d38783004a 0x4f444f811b113a 0xc40198891029a)))) (q (q (q (w 0x21846b68888805b 0x2244016894d0852 0x1e9c0a684070066 0xc408d889d0096) (w 0xb4497807e805b 0x1e9c3c18025113e 0xc43a1804b0062 0xb622f8994804b)) (q (w 0xc62b8845f1061 0x20a2019caff1901 0x24ca025c47308f6 0x1f22033c00d002e) (w 0x1fea05bc80305de 0x274c02b411183ca 0x1624012411b86ee 0x48e5f08c1c804b))) (q (q (w 0x1c6209ec2851339 0xd920a6c0e701d2 0xfe4515415589ee 0x5be1a08971118a) (w 0xaac25484ab131d 0x23140ef84c502de 0x180a0bac34112e2 0x2b343b941b79a16)) (q (w 0x29520e5c03b007e 0x338415641f38782 0x5ec0c585e084b7 0x2ee09b80ba84e7) (w 0x2ba209bc0b519c1 0xc92150c46101c6 0xfc20a42a5850a 0xd6c3dc42bf8076)))))) (q (q (q (q (q (w 0xd1604e862e85af 0xab21b2c46115c9 0x1e64262437798da 0x165a1e5c4a70682) (w 0x1b8c39a43f995b2 0x118452c8a36882b 0x11f61f48c5088c7 0x309a263c2910bc1)) (q (w 0x1b1412d44e9894e 0x142e2bb88d089d7 0x49229ac09b0c5d 0x63c23145738082) (w 0x16fe351873288c7 0x1a3231dcb8f16c1 0xd2402c46c5851a 0xc543fe470f8bea))) (q (q (w 0x1d0e1a484c4862b 0x1b635e857700d9 0x20c600a800d0791 0x842424c0a50c5d) (w 0x71627884ed038a 0xd7a108c3ad0991 0x60c691487d9a76 0x225e5d68058911f)) (q (w 0xe220f0c1e10e85 0x7f201ac3b1006a 0x80c4f3438981c6 0x139c53d890a8e87) (w 0xfb455048998406 0x22be055896a914f 0x2d22465c2a711cd 0xfb407f48d181a6)))) (q (q (q (w 0x33641b948e787d2 0x1cfc2de49058682 0x24ce0e982ac921f 0x14bc1468877166d) (w 0x23524a4c1e510ef 0x3940e9828b04f6 0x1a0c15782ad063e 0x34c60148d58cbe)) (q (w 0x25e60728c4292c3 0x229a053c0a70931 0x244c20248a781a6 0x263e072834912f2) (w 0x3941a489ad12f1 0x315c06988d49327 0x235632f8683055e 0x21024cec1b90415))) (q (q (w 0xab2420c52f07a6 0x135236dc6030db6 0xb4410949a189f6 0x5ec36d42138a0a) (w 0xc7c19085130146 0x2e0058212934f 0x247419284eb098d 0x97469a42139192)) (q (w 0xc7c19082c10146 0x65c14589be8147 0xa2e0e985d70c06 0x131e17e82ed103d) (w 0xab407280d30146 0x232448e88b518ae 0x1f2c395873711be 0x214c3c48a9d0b2e))))) (q (q (q (q (w 0x227c41b888d10ea 0x26b6029868e916b 0x237c4578a071135 0x2ce467b8683112a) (w 0x10dc26387e90526 0x10bc4418cb10f96 0x8d4610889a937f 0x79444a850502aa)) (q (w 0x1a840fc82ad039a 0x1a1434382c11166 0x1e2446a88a311be 0x21941e9887510a6) (w 0x1f2c21b8cf9098e 0xb4421788831962 0x32c43e58a85137e 0x55641b842f1106))) (q (q (w 0x20dc66a89471135 0x131e3f4880503ae 0x300468d86570499 0x144c0fd808b05fa) (w 0x2064451852f18ae 0xa1443a8789196a 0x1994466865b0bd6 0x7ee48488bf0d0e)) (q (w 0x17ac0fd84c71129 0x223440289090cca 0x24aa0fdc7e9106e 0xbd43e584c78526) (w 0x20dc44687e903f6 0x15c46d8c5683f7 0x234c2eb85f30bc2 0x34c627896080af)))) (q (q (q (w 0xa0c14b805691ab 0x24ac204405787a6 0x79c46a81d500ae 0x129c6388805139a) (w 0x225415e889b0682 0xb444a285a519a2 0x42c0aa81fb042a 0x223443a88530f12)) (q (w 0x33da02bc8b5106e 0x192c341415585fa 0x7ee62b80fd0902 0xc0c18d80a70c05) (w 0xea405186ab199e 0x170c07285a90b56 0xab46048ad118ae 0x214c3c488a71926))) (q (q (w 0x1cac46f845f10ea 0x23ac39b891d1192 0x165c39a86e30e5a 0x192e41b88a10813) (w 0x192a45ac27f1221 0x333a325c88d00ae 0x2d405148db8a7a 0x3292051c0270586)) (q (w 0x236a488c9070a72 0x16f42e1891b0b56 0xa1445f86870e8a 0x333a46dc45f1212) (w 0x170c48d853d1a3a 0x6da4dfcc5708be 0xf5405181d30606 0x247435d86e3055a))))))))) (q (q (q (q (q (q (q (q (w 0x1d2c3a2874911be 0x6de62b80e50e7e 0x6dc2de85ab137d 0x73457541b788be) (w 0x2b4415685c3067a 0x6dc34288b311d6 0x220c43283e91542 0x14144a2842f086e)) (q (w 0x1e2446d87e905a2 0x6de22f887510a6 0x1f2a1eac7610b39 0x15e455080e305d2) (w 0x117c4ca85bd103e 0x1d8644688a1100a 0xf5662b86e107a9 0xab41ea8ca90fd1))) (q (q (w 0x1e243b0874b123a 0x117c453887510a6 0x192c44f8895036e 0x223441b80571142) (w 0x338453087e8836f 0x16ac28e86ad09b2 0xcf41d481cd0b52 0x2b4415685bd0b86)) (q (w 0x214c3c488b311d6 0x6da1eac8a710ea 0x227c44a83d50d0a 0x2284446845f0c96) (w 0xa4445a41b780ae 0xf3455b81288523 0x1fa41688aad00d6 0x1b8c43284370522)))) (q (q (q (w 0x273c333833d0682 0x31c2f181d5055a 0x14dc5508a99199e 0x16f42e185790b56) (w 0x21d442987891546 0x315c22f898f114e 0x65c24983248523 0x28c46983030bc2)) (q (w 0x1b8c15682af03aa 0x1d2c3a488df123a 0x1e2462b82910e7e 0x263c453887510a6) (w 0x12fc2e1429188be 0x22cc4758ad1055a 0x20dc0db82910d0a 0x223422f864b113e))) (q (q (w 0x251202bc0571142 0xe9c10841b785a2 0xcb435787968423 0x22cc15842918662) (w 0x11741e8849887ab 0x17e62fc86b48927 0x325a325c333168d 0x24c4191401d803a)) (q (w 0x168a191c29707b2 0x6f430646b58856 0x22d60c886028ec3 0x34da46dc4570b79) (w 0xccc270493187d2 0x10cc56e49bf865e 0x2756052819a93a7 0x49a4f3c0650251))))) (q (q (q (q (w 0x29fc20149f3820a 0x28ae02a82229417 0x18e15780630559 0x295619683330981) (w 0x22ba52cc1bf0415 0x33ec41848119022 0x343ff48318fe6 0x14745a547ff802a)) (q (w 0x1526127854894c3 0x269e464891d134d 0x350245ac17f1169 0x28b2535c41f07ce) (w 0x16e2489c2af1226 0xd122dcc4670a6e 0x3b456643458072 0x29f60c5832494f7))) (q (q (w 0x159c2b683a506a9 0x2a1606982ae94ff 0x100a54dc44f0805 0x12cc24a4aa78af6) (w 0x2ab601282c0892b 0x255a55bc0250585 0x13ec4d24957835e 0x7ce01f81f2934b)) (q (w 0x2682498c58b1261 0x6c44e949a18966 0x292e0128a4a93a7 0x32da354c0250d51) (w 0x163c69c4ac1804a 0x1c7e216871e958f 0x1cf256cc2d117e1 0x16bc28d473d804a)))) (q (q (q (w 0x29d61998a748a37 0x212200ec0990039 0x942ce4849877e 0xdde01283768b3b) (w 0x331a0fdc58f03f5 0x946504add8b1e 0x2bae0128b6695cb 0x1c7a2bac575178d)) (q (w 0x16343a1471f8a02 0x146e291851a8e87 0x2a291c58b11c9 0xe400e400b83e2) (w 0xc8e0cb8322803b 0x2262472c0e51a15 0xfa42ba48998b1a 0xa2e0f1828a8aeb))) (q (q (w 0x2bb617682eb0f5d 0x282a24ac4fb0929 0x15ba505c3470a5a 0x9402b4b0f9092) (w 0x256c2754b19886a 0x23fc39d8a06968f 0x26b602689ac9693 0x244a5a6cb7b1145)) (q (w 0x35c0fe4b5981c6 0x35c39e41fd830e 0x138625684e096c3 0x14a629e85291531) (w 0x14a25b3c51704a5 0x2fc2264b7388a6 0x294e06b8a52817f 0x1f163df8bdf0f89)))))) (q (q (q (q (q (w 0x2d325bdc4ff0b3d 0x76c6924b4d83ca 0x2b0e56184009737 0x2e7600780070e2d) (w 0xad2499c93311a5 0x24cc5d7c0e503c6 0x24fe49f84d09763 0x236a5e3ca750989)) (q (w 0x119c69848db8b56 0x16a41d485de9793 0x16f42e18ad117b2 0x2f3e47588db118a) (w 0x24ec23385370b85 0x170a5e8c8db1546 0x9b42b3453d8a7a 0x14f6233853c97c3))) (q (q (w 0x2fc641f87731275 0xfe62c383f91921 0x2f8e49d8b0117c5 0x219a601ccaf1792) (w 0x1c82609c3c11922 0x1f7260cc65f0d86 0x3dc48c4c1b9a9e 0x308606f8c1d93a2)) (q (w 0x2f8a5f8c86717e1 0x23025f1c5ab0b52 0x57468a4c2791b6 0x1a1c3a28c02987f) (w 0x304a621c8db1807 0x21b46014c458786 0x300e3a288db0f02 0x22fc621c7451885)))) (q (q (q (w 0x1e24181830513a2 0x312e49b885310ea 0x6545cc84150b2d 0x3146230814e882b) (w 0x10042bc857b0ac1 0x125c64e86e90046 0x2dfc08c8b9107c6 0x16a24bc6070daa)) (q (w 0xf8c1248c9d0002 0x17d408c8b7f092e 0x195c30386d50bc2 0x11dc44540018116) (w 0x76c10f42498f92 0x15861f583fe892f 0x126262dc3e716a9 0xbf440a4c6d87b2))) (q (q (w 0x3642308a4298f3 0x614980009487 0x274432f88df1519 0x32362848b32990b) (w 0x325e1e083c307f1 0x32861dc85411355 0x1f2c06c8a01113d 0x207c62588a105da)) (q (w 0x28f2652c93705fa 0x226c15e88951ae6 0xb4c5bd82150a0a 0x32946118a69084e) (w 0x42c4e88665119a 0x24dc18c8c4b1142 0x1fc440c8000994b 0x65443a87891b42))))) (q (q (q (q (w 0x285447a86e30d0e 0x274432f8667117e 0x37c44683050606 0x24dc17e8883194a) (w 0x158e2b1888c8003 0xbb449b82fd103d 0x24dc3e58c4b1142 0x61c61080008fe3)) (q (w 0x3cc1f140018fe2 0x1b8c16186d50c8e 0x1a1434588df179e 0xc842b885ab0d06) (w 0x40ca845f11de 0x65453c8320830f 0xe0c5ca45718002 0x14640e083db0da2))) (q (q (w 0x16ea0b2c44702ca 0xa3446e41c191e2 0x1b8c5cc81868707 0xf6e0ca83210d16) (w 0xb7416f81cb02c9 0xccc33c88c50d96 0x2b7433686730786 0x101c07b82c3182e)) (q (w 0xf6a0b2c5ad07d2 0x61c43c43db8002 0x163c0b2418790ce 0x144c45f8c0282cb) (w 0x2c34223c84b13a2 0x3cc34384468a33 0x44e88a4b117e 0xc840bf8518888f)))) (q (q (q (w 0x111c4d987371192 0x15c41ed417f8002 0x111e2898c4287b7 0x3cc45f8867107e) (w 0x292c4e88ac70076 0x310428cc0011916 0x111a2b8c3670216 0x29cc07988bf0d0a)) (q (w 0x21a43bb8a4b13a2 0x15c4223c3db1086 0x142416945718002 0x191e218859f0b46) (w 0x237c5038c8d0fbd 0x2744563865f030e 0x15c432383db110e 0x61e00083190216))) (q (q (w 0xf6e534874d05a5 0x29a42138b7b05a5 0x146618c810b0a32 0x61c28c8001088d) (w 0x280444e417f82fe 0x42c563888107b6 0x37c3c380010632 0x292c0878c4c830f)) (q (w 0x61c445810f8002 0x5b418b417f82fe 0xc840ca8b6a830f 0x230c1da83c6888f) (w 0x323458f4519893e 0x2efc28c45718856 0x2b1c43f45198b9a 0x1fc613a83168e9b))))))) (q (q (q (q (q (q (w 0x173428c816d0b92 0x221e58687c68a33 0x21ec46ec1e51475 0x23be56387f910b2) (w 0xf1c18b816d093d 0x17342e488c304ea 0x1d3432388ef164e 0x22cc466872d0b2e)) (q (w 0x147428c89d10cca 0x11e417682f50b8e 0x9400083190216 0x20046d088888a33) (w 0x22cc343872d0b2e 0x9417a89d1117e 0x216c46e88848c8f 0x4fc3f848ef8ff6))) (q (q (w 0x17241f8844d0b9a 0x15c4477854116d6 0x171c28e82f505da 0x4fc5638878827f) (w 0x22fc46686871786 0xc6408589d10cca 0x4fe28c86470002 0x46498685088d)) (q (w 0x11cc23d851901be 0x11c620413f827e 0x1a1c5e187c107b6 0x274456388bf0f7e) (w 0xc64085813f110e 0x222209fc17f0002 0xbd43fd417f8b2e 0x111e500888887b7)))) (q (q (q (w 0x4fe09f800103f9 0x7f63f985471061 0x1662239c52b09b9 0x136c2ac45199242) (w 0xaf453588948ae3 0xb4c10a85050de2 0x3b447a8a691846 0x42c4e88a4b0cce)) (q (w 0x227c21380010632 0x2b1c4414647827e 0x609f80010c8e 0x4fc000810f1119) (w 0x5bc36e4001961a 0x4fe1b68acc821f 0x117422883fb178d 0xfee0f3862082df))) (q (q (w 0x74c15681e30195 0x6ec12640cb855a 0x2f8c1d7825304aa 0x246c29985c30b76) (w 0x18862d68d2e875f 0xf1a323c1b90ba5 0x23e44ca47f19186 0x221e48c82ae9063)) (q (w 0x194c0658963075d 0xc9445a83050322 0x32e50285131146 0x646181827b063d) (w 0x9ee19783310825 0x2ada198c58714b9 0xbf450343af82d2 0x1fb40ed87d08ca7))))) (q (q (q (q (w 0x16b445d48b5905e 0x15ce021857291e3 0x1bb247cc53913f5 0x43e0c78461021e) (w 0x57404e846b0339 0x308456385151542 0x125a48cc3e901be 0x3f40f944978512)) (q (w 0x28b20f9c411081e 0x142c45d492192f6 0x151400a497b804a 0x25ee295897a94bb) (w 0x1eaa535c42f036d 0x3646594a798002 0xd043cc8b3695bb 0x2bf62828afc8f33))) (q (q (w 0x2c02593c18f0649 0x116c18f832102f6 0x13862a784e096d7 0x18ba558cab10b25) (w 0xd125cac2970506 0xc4c6334bbf82ba 0x2a1a5e1c4db0b9a 0x237c1604bc789b6)) (q (w 0x23ac3354bcf8d06 0xa0449d466b918a 0x2b444934be3852a 0xd4c12b8238924f) (w 0x27d41b684c484af 0x17ac0ef84a716ca 0xd4e5388665119a 0x29c206ec0dd10a9)))) (q (q (q (w 0x2aa42ac5891206 0x16b433444198832 0xacc4b08b3a9807 0x119c22b84a90956) (w 0x3174334891d11ea 0x28ec37586f50de6 0xfa429580250682 0x87c07e830a92c3)) (q (w 0x1bf433a8651058a 0xc2e1018be909ce 0x87a0e8c35b03a1 0x1fb45db8b3b83ae) (w 0x308e2a28828982f 0x14c621c2950445 0x338437e85e10ca2 0xd6c07e80fb09ce))) (q (q (w 0x2672625c203004a 0xeac26442198432 0x2d821d5c53b04aa 0x2e54190453b81ee) (w 0x18e446489a717fa 0x23b452b873f0e96 0x2c0453e499d8b5a 0x32bc22d846d1276)) (q (w 0x2d7e2958b5e94fb 0xb14160816701fd 0x2d862328ad281ff 0x40e1f98103083d) (w 0x313614082950c0d 0xa24159896304a9 0x7c402e496383ae 0xd6c322821880bb)))))) (q (q (q (q (q (w 0x8404e86e90116 0x44c61f82690c9e 0xb1456682b1022a 0x1b0c48e85ef14c6) (w 0x9435b86c111be 0x1ab2045c0f701be 0x86648d853d11b6 0x8d229ec4b31435)) (q (w 0x309a50dc06b0a02 0x24744758c27950a 0x1cdc39685310a42 0x201c2d685951176) (w 0x7740e787ed05d2 0x209c41089f103ae 0x317641a80250ec6 0x19a2645c91d1211))) (q (q (w 0x73415645118a22 0x294e0c48a52994b 0x104420780f110f9 0x574134834481e3) (w 0x232418f821f044a 0x2dcc2dd43458ca2 0xb3462f44118b7a 0x309c1fb851090fb)) (q (w 0x16f41d6872b004a 0x2474157872d11d6 0x24542dd45118e6e 0x28c157491585be) (w 0x232448e8bfd055a 0x1cac39b88df0c72 0x32d662b80a296e7 0x263244dca871135)))) (q (q (q (w 0x248459b498d88c2 0x3cc0bc81129243 0x76614481d882f3 0x2fd231dc6e10c75) (w 0x14cc6624a8780be 0x32de136856c97eb 0x32e603582cb0471 0xad2660c9330431)) (q (w 0x2b0e0728ac30056 0x18ea593c293164d 0x2ce454282ad0602 0x1bb2662c8c9123a) (w 0x2c141574b7796ee 0x332e5ad8a38998f 0x11b445984eb0d59 0x1d2c342845b195e))) (q (q (w 0xc922cec59d1672 0x165439b88c9068a 0x14e42f48908868b 0x24744758cc099a3) (w 0x1cdc39680e501a6 0x1442669c5971402 0x16b415685bb039e 0x1cb44758737123a)) (q (w 0x33065428cc08a23 0x1df266ac1e51241 0x2d6c63d4ce38c36 0x247406382ae99d7) (w 0x9c41c24cf18e6e 0x285a67bc35704e3 0x15920c0c0f30302 0x1544fa4cfb8a56))))) (q (q (q (q (w 0x2ef65de85969a13 0x342e0088b0d1739 0x3c00882f30dfd 0x1044ac4d11800e) (w 0xc0c1454959808a 0x2a141568c570146 0xdc17a875d1402 0x1cac46f87670ede)) (q (w 0x165c39b891d1192 0x1c00780190e0a 0x3c37f85890022 0x34466888011000e) (w 0xdc5008cb50559 0x1cac46f87670ede 0x165c39b891d1192 0x4400780070e0a))) (q (q (w 0x117c35c4cb58b12 0x32d400c4d158b2e 0x32d60088007001e 0x1c0078d150031) (w 0x29a68ac5890022 0xea4667893b0636 0x302446d85c30b52 0x32d418183051a2a)) (q (w 0x1cd446488eb0dc6 0x1c142cb87370e5a 0x16243b3876f006e 0x64688878708be) (w 0x29e0088007001e 0x1ab44ac8ce10eb1 0x16a41d481cd0d02 0x236c2e182ad1982)))) (q (q (q (w 0xdc5618c090d72 0x1cdc48e87670ede 0x1cb446288d111d6 0x1e1c22f85890b2e) (w 0x342c05380191a22 0x29e008800f000e 0x29a4acca3f0e6d 0xedc1e340a79616)) (q (w 0x16246788596876f 0x1a0417887869813 0xb2c3ac89090a22 0x27445618751023e) (w 0x1d9c3b780370086 0x231439b891d0082 0x202c2c485970e5a 0x6b4008800f000e))) (q (q (w 0xc82053cc09014e 0x28c55b851182b6 0xbf415682af0147 0x237c3b3876f006e) (w 0x1cdc48e88c90e56 0x3c40585890b2e 0x1bfa604c011000e 0x30243b280a71412)) (q (w 0x24740088007001e 0x29e2c485970e6e 0x1582604c3d70ad9 0x2c2c37f4cb588ae) (w 0x33c6003800f0022 0x1dbc01b8cc10f0d 0xba4176875d0ece 0x33c450082ad004e)))))))) (q (q (q (q (q (q (w 0x1cb448e88eb014e 0x29e2c485970e6e 0x1da623784750ed1 0x2fb2678c0e31541) (w 0x29c3c180470086 0x156419385ca97db 0xbbc3404d0b8b46 0x28ac51282890dfe)) (q (w 0x19c433985eb142a 0x80c0088007001e 0x25ac44d855915ce 0x1c0078c410032) (w 0x85404980470022 0x42c05387830f16 0x22bc3bf4ae786d6 0x1e0c573877517be))) (q (q (w 0x2b9e1b58215014e 0x338a620c8df18d1 0x12146854ae795ce 0x24c02280430856) (w 0x62242c0a70f06 0x44003800f0ab6 0x2b9c3b684850eea 0xcf43054c698f16)) (q (w 0x31a421883dd071a 0x29c3c18041090a 0x1216573876d0f16 0x12143be886f18cd) (w 0x1e2c0498ae70eda 0x24c49a8c66890b 0x2b9e0538783059e 0xfa422f85ad0d7d)))) (q (q (q (w 0xbcc1948b1498d3 0xc344058c690f0e 0x3c00c82cf0b9a 0x120c3ba8011000e) (w 0x29c3c180430082 0x15cc0d380ea9017 0x1c021800f024e 0x29c3c182cf0082)) (q (w 0x10bc405876c98d3 0x2b9c3be8c69086e 0x1e0c3c584850ea2 0x283c3bf4485814e) (w 0x1294253869f0e26 0x1dbc01b8cbf02ea 0x1c1414980450ece 0xf4c008800f000e))) (q (q (w 0x10d400c880b8682 0x3c00380a70f06 0x2f1c3724a0f8022 0x342e008800f000e) (w 0x1c00785c90dc9 0x25ac688c5590022 0x24c0238a0f0efa 0x1db405382150f06)) (q (w 0x1b945dc8a50941f 0x1c1444d80930ab2 0x440078007090a 0x640ef810e8ab3) (w 0x11ec3b4877d0dfe 0x1c143c185c7128e 0x1c00780a7090a 0xd045a84bb98022))))) (q (q (q (q (w 0x1e0c023896b0efa 0x1e1c3b68215014e 0x283c3b685591772 0x1c140008751090a) (w 0x440078007090a 0x1c9427e8d108ab3 0x24c04680470082 0x1c140008751086e)) (q (w 0x1e0c008800f000e 0x129c65f4725814e 0xe3427e833d1136 0x2e0c1ee877d0762) (w 0x1d4421b872517da 0x121438285590002 0x1040088007001e 0x12160538783008e))) (q (q (w 0x49c2b981a901d5 0x10c000875105a2 0x1c05387830082 0x37c5ab4559801e) (w 0x13fc282889b0efa 0x2fcc0868b9d0eda 0x10c2ac87650906 0x4405387830082)) (q (w 0x28b462f877c821b 0x1e0a2b9c0df0116 0x1c9663380a7154a 0x1e0c16680930f16) (w 0x283e2428759014e 0x440038c5f03ed 0xb3411b829d046a 0x11402080a70f06)))) (q (q (q (w 0x29c66b878283ef 0x8d427f8c66846b 0x1c1437280010ea2 0x3c2428759141e) (w 0x1e0c0498011000e 0x319c3724237814e 0xb440498724890b 0x1c963c580a70f06)) (q (w 0x24243be85450d01 0x15bc38e891d1016 0x8dc28e83d30526 0x44003800f0e0a) (w 0x10421b83848a8b 0xeec0538783008e 0x1512405c237076a 0x1d64405876d18d2))) (q (q (w 0x1c00780190e4a 0xff2507c7510022 0xd0422f86bf00da 0x23d451b86fe80db) (w 0x76c59b86f305e6 0x1b43c385470eba 0x14740088007001e 0x202c3b683e9046e)) (q (w 0x1df4573878a96af 0x283c217877516ae 0x1d64405876d0a8a 0x29c3c187510e4a) (w 0x44003800f0032 0x2f7c4b5877e8a8b 0x29c3c18047042a 0x32f43c3472586d6)))))) (q (q (q (q (q (w 0x642a282370a82 0x1d460088007001e 0x1b42bc80df1819 0x1dfe3be83410a3a) (w 0x1d7448388cf11b9 0x1df43bf87870a8e 0x6411b851d0ea2 0x15140088007001e)) (q (w 0x11c02289288a8b 0x1212022c0a70f06 0x15143b6838709fa 0x1040088007001e) (w 0x29c3c18093008e 0x24e11b83b50776 0x11c02084310709 0xed41dd80a70f06))) (q (q (w 0x126a1c2c093046e 0x24c11b83b5077a 0x29c5348782846f 0xe1c0868774870f) (w 0x1c94671410d859a 0x1e0c1668759070f 0xef60008765014e 0x1dd41c283870ed9)) (q (w 0x1e0c21a8b9d084e 0x12160088093014e 0xef424285730eb1 0x10d42138b9d0eea) (w 0x1dbc01b8011046e 0x1db404980a70f06 0x24d444d4093870a 0xe1626d850c846f)))) (q (q (q (w 0xda21b3c4db06cd 0x12cc44d436989b6 0x12ce276889a890b 0x226a276c4f11135) (w 0x13d444d44ef89de 0x72626d81c889e3 0x226a27ac4f91135 0x140444d44f989fa)) (q (w 0x13fe27f889a89fb 0x226a27dc4fb1135 0x12dc44d44f789ee 0x14062ab889a896f) (w 0x226a1b1c3631135 0x83c44d420d841a 0x14364a3889a841f 0x226a2a2c9971135))) (q (q (w 0x284444d454793ae 0x134e269889a8aaf 0x226a2b9cac91135 0x2d4c44d4725966a) (w 0x1d665e9889a8ea3 0x226a3aec86f1135 0x309444d4765980e 0x169e2d3889a8edb)) (q (w 0x226a3bacaa51135 0x26ac44d421b8436 0x1e1e26d8c988eff 0x226a3c5c4db1769) (w 0x24bc44d480b9076 0xcde19b889a9077 0x226a437ca331135 0x27fc44d48cf938e))))) (q (q (q (q (w 0x24be57d889a9253 0x226a49acd571135 0x1c7c44d49479aaa 0x265e4d2889a8e3f) (w 0x226a4d2cad91135 0x301444d49ab99d2 0x275e595889a938f 0x226a491c9231135)) (q (w 0x25ac44d413b8276 0x22be457889a92d7 0x2a0e2c1c51135 0x268444d400b89b6) (w 0x125624a889a9343 0x226a4ffca4f1135 0x136c3e24a0f96f6 0x1f16650889a89b7))) (q (q (w 0x226a508ca1b1135 0x204444d453d8a7a 0x116022889a9023 0x1df2053c0a70f05) (w 0x11cc38c4045808a 0x1284227876902ee 0x24c04683c70936 0x1c382829306d6)) (q (w 0xc2a239c011001e 0xc0c2e5854d1896 0x1dbc01b82fb05fa 0x1c00786e50ece) (w 0xc2e1ad858f0022 0x11ce2398d0b0089 0x288c68584f90761 0x11c02084730792)))) (q (q (q (w 0x4400786d7014e 0x80c27c4473800e 0x3dc0ef83b10d52 0x2fb45c187010df6) (w 0x120c38b86d7008e 0x29c021804108e6 0x1da6008800f000e 0x1da41e4861b0df5)) (q (w 0x11cc24187170dae 0x1c05380430082 0x1c023bec011001e 0x1df44088bdf0842) (w 0x1b5c02387690792 0x10423984830e2e 0x3c00380a70086 0x43405344738022))) (w 0x1564382410d88e6 0x1c0078473021a 0x10d8022 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,532505),(2,14942159955973048942596),(5,9187509965941025841255),(6,14631403653),(10,14631403667),(11,14631403683),(12,1008895386771816544),(14,23576857594766550171230217),(18,119),(22,208915598680123),(24,68727597883489),(25,13577952109486422876208),(26,70126110225834137408020616),(34,9060532324),(37,1139532214645792832),(43,1144037463540572278),(44,9740205143287027277828),(45,9740205152083120300036),(46,70126147015730145602445445),(49,1788098381286285318),(51,119860458881048),(54,4612172462718991351881),(59,11068393247788337758237),(61,25942680003083386629978382538154258800297690316804),(63,869290396399902854),(69,1535775306923843590),(72,105564995944616),(73,1679495),(74,95668115996806),(81,53175407670551192694078921996996091910),(83,2031751),(85,14362935495),(91,1135013217291304988),(93,68627115144758503900346577925527732243),(95,990912328638857367),(97,55531914469417),(100,982944339723124794798035222532),(101,63144820480365258807557030574154784774),(106,16711630906),(109,6789122479188200300553),(110,1531274455739998213),(120,3813588059175486948344135645567639285800157188),(127,93702007941310781130473490),(129,972895730300821651),(131,136904768495769),(132,534854781291796676850608128145),(134,15101264007),(135,3726679192189721149469),(136,1008900881309761573),(139,8412489956882590801945),(141,812168457568843949980946464772),(145,427414925790639929659021419507839366561815),(155,119988322751637602481381382),(157,69218973134763996094726246),(158,292758717542432788),(159,103367511400505494277898249),(161,72239848432393217249083472),(163,9298185902039274692633),(165,90673421170501635002310673),(166,9297888682611179692156),(170,454899300452139049),(178,4612118411824532512793),(183,59152694575987203187456262944952729604),(184,990912328639176863),(186,1032472521719972089859722780678),(188,1261024940040331284),(191,1693489814366503008),(192,544988883306356756),(194,9298280537558255640601),(195,864796144299262113),(198,10920801280799883427865),(200,175926222905389),(204,1582186419313723367543556622385158),(209,1013405584475758726),(219,1121522215793533081),(224,4612235516959917588512),(225,15680173838508895797283),(226,8560307172579944472678),(228,11476983911),(229,188030850613255),(232,463918595274227734),(236,1333090231464960005),(240,1603336999258103813),(246,70124486732196270763475077),(249,6936876269129219414651989874032656),(251,127556302217351),(253,436896997308899359),(254,9335119974268909715500),(261,10847144907794660253730),(262,92919941062758),(263,96218610196582),(264,1603336998922854436),(265,71946047463235388378735678994247819270),(268,14611532742961077436461),(269,8449577170191053504614),(276,455615435660289574526656888980),(277,767588112586946646435689562230),(281,8560081976653508829221),(282,127554691473543),(283,136904567095398),(291,125358956970084),(292,9298154421375527026716),(299,41875489372774311942795703263570231429),(301,14648101939497249423366),(311,534845713204154164546376376356),(312,554662427121286467593645981832),(313,119686534126683053747314694),(317,1540295949585768470),(323,10920675176161690656776),(325,164712784061374485237990103796585576153094),(328,22818259011),(333,869292046204256390),(336,186923486994461),(337,66526628208708),(338,1441187617906696224),(341,13135613059884743163924),(348,102262634979391),(349,1477288985042165768),(350,1144051210186719272),(351,1540295950055694343),(355,1540287703248609305),(363,7379400247656378327068),(388,14610172621787475607558),(389,334274943656970018260628348951),(394,1026930677746540588),(401,436899745752399889),(408,108203325431499792375685158),(410,112163609419908),(411,8449369985366539518054),(412,950348591616016516),(413,1022406185653944452),(418,20106966998288147469348530518690594840),(421,11953940561512800755716),(425,463926291855646740),(426,12396644407632368042000),(427,125358017388676),(430,179226167279687),(431,179227241021511),(432,179227241136199),(433,118210990497894),(434,66526963752989),(435,13423403111),(436,14362927207),(440,55616491376532992417751176),(443,67076786634788),(449,66524816064557),(450,1117020814115668071),(451,608033783350108185),(452,35738288914461),(454,75263602228335191608819848),(461,14942340130748496445506),(462,986377388634980484),(463,89070240825423),(469,107605466447052119063502884),(471,170430678155295),(472,70126110225834137407783044),(475,114912388055181),(476,16980222149),(478,833240153937485849),(483,114912656949392),(484,900808995714924616),(485,3800484193329570455588),(490,27984691220),(493,1139533861563924524),(497,1576312102422495262),(498,1648378493627318318),(508,66526762426438),(509,14647169694374115295238),(516,9371509005926246654017),(518,8412724213890524381209),(520,1010273924621969205002758537261),(522,4464643543925357289497),(524,119311173222599),(543,186923352809492),(545,8120999981),(547,136354475016212),(548,10330613552982870097937),(549,15238541878789134327828),(557,208915598630941),(561,454916893577846813),(566,208915598516253),(574,436896997510225949),(578,15369789542),(581,1391665617010106388),(585,193520556679200),(586,1139536611417333862),(587,1333121018059104294),(600,95116145401920),(601,1071984269831225446),(603,15235047526),(611,53330676359197),(617,8707894634869326946406),(621,64683287197444554772152345),(622,4612172457769041264672),(624,1612353544966168646),(625,13208400238163494576175),(628,13134644787066249257001),(629,14648101939497249513478),(630,1044959371652808806),(631,1071984269830963302),(632,1071980969417031782),(633,2535571098588731946571302363709446),(634,128108474212454),(635,136904835899494),(636,136904835670118),(637,128108473950310),(638,128106594902118),(639,136904835407974),(640,140203772993638),(645,67627213692964),(646,136904567357542),(648,1441187619047464983),(649,21475369007),(650,5838675976),(652,24093073526),(653,15495746963707577983021),(657,3984960646214058582054),(660,123315045777652445849600045),(666,1947304454500553425822304320987142),(669,47832916795417),(670,1062975417483559014),(674,7969961829224621981798),(675,70125667499472766603804774),(676,130307430383661),(677,195719982784557),(680,9150616477794412150904),(681,292184378116674758373177630790),(682,196819494387759),(683,1121522215726293094),(685,454916894517174297),(688,186923151482900),(689,139654957080672),(696,16040444007),(697,9408884436961980653670),(698,487301465229111273252658860910589163651076),(702,1909593320134033490),(718,309508586310090539786739884038),(723,1121522215793655910),(729,15053101678127867445306),(732,1711436586065633357),(735,3088713),(745,2028404381750012634529708617285636),(746,14352044320389790793794),(747,14499438098204019703812),(748,1121523864054538393),(749,1825580282690812405835944039596036),(750,14794586003383372529668),(751,14794766178158820032578),(752,14610172612439680614406),(753,15089733908562725355524),(754,15089787958356128956422),(755,544991085148274708),(756,11400650846886330859556),(757,3481897),(758,1391681010508791828),(759,3547417),(762,3252489),(763,3318025),(764,2760969),(765,14315015690164528848900),(766,3219725),(767,3350797),(768,14351918195407746891782),(769,14462598659850004201478),(770,15827675724707367387155),(771,14794640053176776130566),(772,1657385143259897873),(773,55529900941337),(774,1878068122742440018),(775,1945622117152997458),(777,3252503),(781,55530236485657),(783,35737148096544),(784,208915598368813),(785,3219739),(788,3501383072076922303766703468608220091008647186),(789,3514653),(790,3547421),(791,1947304454500553425822304321011718),(794,3350817),(795,1544801750317023314),(796,3383611),(797,435577548130441502155315888643791011332102),(798,3252517),(801,3252519),(803,2028404381750012643538557139468292),(805,1603406818917769252),(806,11400416626716331769881),(807,767607453517925063802505838612),(808,3547433),(809,1396172513696243753),(813,3481901),(814,3547437),(816,66526627790868),(817,8389607453),(820,1860053724232958034),(821,229256563752980),(823,3449143),(826,3547447),(827,3547451),(828,3416379),(830,4612235524110300315745),(831,7969822190145161560087),(832,774708206148550700),(838,545000430460338208),(839,193138594917351635189179219972),(840,68726725320740),(841,3219821),(842,3252549),(844,3252551),(848,3449161),(849,3481929),(850,3514697),(852,20893137051670),(853,14499618272979467206722),(854,14610298737421724516418),(855,186922480205849),(856,3481959),(857,68727597391901),(858,136903627710648),(860,207266331197508),(861,3449173),(863,4612235513113438994505),(865,3383639),(866,545000430460313632),(867,292183169190877664491053121606),(868,980563363679120083354257047618),(869,3514711),(871,3481969),(875,756693807639068712),(877,6247232245389138797276359066517510),(879,1603340847750348841),(880,1441205211434917905),(881,3514721),(882,139648849559684),(883,2892085),(884,193140408490553001469529890820),(886,1585320401322975264),(887,3449189),(888,136904835653801),(891,31133455808772301266485295),(892,2535568624824347401156394817552390),(893,1026909785281298532),(895,729668911339962396),(896,963859390498111574),(898,864780198695960640),(901,1116981777828708472),(903,119989614163351942851592201),(907,729666712316706840),(908,1134996176338190460),(909,1477290084553793604),(911,7933005282983690838118),(912,188022797295641),(913,563009331008929812),(914,136903627710566),(915,7261357680959099762315660636602374),(916,1026913084486492188),(919,119697676230353639839383581),(920,1026913082406707240),(924,15237560108916996350034),(925,2548021),(926,4160929812),(928,3121273),(929,1612349146651205673),(934,1117010363385626649),(936,1121526064956604518),(938,136354073247864),(940,1062975419631042662),(942,1062975419899781222),(943,1531279404146696212),(944,15385134061504994517027),(946,8265037617429262024776),(950,8560307172579944448102),(952,972895730300870809),(954,136901547073638),(956,415961757322706005379592093700),(959,1062977070777794662),(963,136903761911911),(965,17114341479),(972,3726656679139923566628),(978,3984951637365066637382),(987,1481701871268823048),(990,119860458913820),(994,1139538264443166822),(1002,12986944727637813633053),(1005,4381532844222661455497714086346886),(1009,175938973737005),(1016,7711657867098625401018),(1019,119860459044908),(1023,119860459274312),(1028,12482723869),(1029,9187509982984194261094),(1032,9187509996730505822310),(1036,175928370536465),(1037,12483231802),(1041,8560320698774136848516),(1044,119860459208768),(1048,68725651234836),(1053,140200685985894),(1054,16980344941),(1056,13577258555143807836205),(1058,1603338098971090985),(1060,237708969987889299084955287558),(1062,1657384041869320233),(1064,463918595274227737),(1066,66527231811604),(1071,63140865323836744350787122842206093318),(1079,1031433177661751398),(1081,138553096503420),(1083,3726679192189721223204),(1086,136904567169193),(1091,17593863946260),(1095,123616244075262640916799494),(1099,6004246896784072951436411433779209),(1100,108210298809730735453036585),(1105,175926223028269),(1106,175926223003693),(1107,753683),(1108,1396180760033222678),(1109,1396180761509896223),(1110,255045572327589054522597621764),(1111,9187509990683191869542),(1112,1603350193598963717),(1113,3416373),(1114,8412580083309285474341),(1115,68727665008748),(1116,25569468534),(1117,563017031751745644),(1118,208915598770235),(1119,3449141),(1120,2150158270771006118228631549427716),(1121,105565935583377),(1122,3416405),(1123,170434436710462),(1124,3547457),(1125,124259512311955),(1126,3481957),(1127,968389382095683686),(1128,22817767443),(1129,14647012050793696116740),(1130,557075),(1131,1765463836863447070),(1132,25942680003081725013854013281011702741382419578886),(1133,25502392411),(1134,1603340847750389805),(1135,3383607),(1136,2629943),(1137,3383655),(1138,14500672116388830289926),(1139,1252046328155013143),(1140,3088695),(1141,3416445),(1142,563009331411771440),(1143,107602810669915887341764704),(1144,563016481794523195),(1145,29319624294420750732042246),(1146,3514709),(1147,3121461),(1148,14021128846212858224676),(1149,563017030879117332),(1150,9187455939787927240776),(1151,20670357545),(1152,208915598770205),(1153,20737630326),(1154,3726656679140393558086),(1155,20670357549),(1156,20669898793),(1157,170431214829590),(1158,170430141308959),(1159,226507784929372),(1160,68726255484973),(1161,55531176271892),(1162,4612235516959716237338),(1163,4612235522459690565714),(1164,10625887589192520171545),(1165,208915598762029),(1166,3547445),(1167,13208400242012121219113),(1168,3726634156192105267220),(1169,1071982616738316390),(1170,3449209),(1171,4612100393578470621252),(1172,69217792367483099657945190),(1173,53330676416541),(1174,175926222757905),(1175,972895730502123622),(1176,1540287703718486089),(1177,119997251088363666299469828),(1178,1121524407165812776),(1179,2089023),(1180,176479535611926),(1181,2150158270771006118235229424582662),(1182,4353602751926666166280),(1183,8707908163813707972808),(1184,1585335794821365792),(1185,463904849701183524),(1186,1121522215793655977),(1187,1121524407165583400),(1188,454916893577846829),(1189,118790096313830843238334500),(1190,977391630326628438),(1191,8412440461270913384512),(1192,1121522214787023001),(1193,833258850064728128),(1194,1121523864054464665),(1195,7121204404911619604625),(1196,3088413),(1197,2629941),(1198,66527366520877),(1199,545000431601352724),(1200,2535603288354631465839601459167238),(1201,486413501519265804),(1202,1121506820483260569),(1203,1711436586065690653),(1204,186922815750164),(1205,9187509982986476257382),(1206,544988887400390688),(1207,17114341563),(1208,3416421),(1209,4058770141607484850249),(1210,1062977070777917636),(1211,29058965549),(1212,20670357509),(1213,68727597735972),(1214,22884417556),(1215,454917442997878804),(1216,193138595101796555179694358532),(1217,574469467638996418572978274436),(1218,25233924199),(1219,463926291520061460),(1220,23958159380),(1221,31133308234820811571667012),(1222,1585320400517308441),(1223,6778748933),(1224,19932323958),(1225,6778667013),(1226,208915598639163),(1227,1031432078418583654),(1228,1441187618846277664),(1229,20669825053),(1230,170159130087173406128821756413714068865030),(1231,88521357598816),(1232,1031432078150107238),(1233,16979435613),(1234,9187509965941898420326),(1235,1072086602276073936261688303622),(1236,8120467476),(1237,616563358832194836505712967776),(1238,193140711459882176623574925321),(1239,8560118009301034098824),(1240,1148524020670529670),(1241,3080313),(1242,136902687924377),(1243,1333157301674344456),(1244,136904567349449),(1245,12885426239),(1246,1148522920890466438),(1247,1612353545167495235),(1248,1414197357566189594),(1249,59380540940329),(1250,136902688047273),(1251,616563357651603215788301664320),(1252,136903694753945),(1253,2924580),(1254,55531914428452),(1255,67626743660580),(1256,2523161),(1257,123708548259985),(1258,87046201151925166585118744),(1259,9408852905719019798630),(1260,68727597662228),(1261,563016480384589849),(1262,1657384043010334737),(1263,1603340847884836900),(1264,3121463),(1265,118761685827731),(1266,120411020517574),(1267,65288783422205408773832849),(1268,51343520665569123043289193515896160262),(1269,563017031751745637),(1270,20669825049),(1271,563009333827960877),(1272,991268),(1273,65289927187891973579284616),(1274,1333122117302255624),(1275,170978420703280),(1276,1333122117772058660),(1277,14021128846213328445476),(1278,20804714503),(1279,136903694819430),(1280,991252),(1281,107603585473683982331453508),(1282,68723839295533),(1283,170431215026217),(1284,2523165),(1285,13135613059886018568212),(1286,1477234008990990344),(1287,136903694557286),(1288,60755311598653848641806438),(1289,8560320698774203957381),(1290,3514649),(1291,544953148775776276),(1292,1396180759630700585),(1294,20670881812),(1295,136904768495785),(1296,10330505466592283009044),(1297,136904567357641),(1298,10330613570576129957913),(1299,136903627571353),(1300,136903627645081),(1301,10920801280799883444249),(1302,1531279404482240532),(1303,175926222856224),(1304,13135613059884407619604),(1306,12544240887016072650772),(1307,1531279405153329181),(1308,13577299087540454170665),(1309,1603340847750389796),(1310,1603340847884836937),(1311,3547165),(1312,3800322045598761295880),(1313,544988887064485913),(1314,20871848054),(1315,56628070424617),(1316,56629211242532),(1317,4160954390),(1318,2433145),(1320,56629211414569),(1321,436868957010599944),(1322,195720318328899),(1323,208915598884965),(1324,10847144907794861588519),(1325,1603350193599430724),(1326,1067479020399337619),(1327,9187509997279993208996),(1328,1603411766384828457),(1329,170430141284377),(1330,563009333223882800),(1331,563017030879019056),(1333,1121522215726424217),(1334,6267479993881059077077849547636742),(1335,17114341535),(1336,169331569008660),(1337,3416089),(1338,250093812170447533423001124868),(1339,14021056788619290443796),(1340,17046896705),(1341,1540314093608165446),(1342,63144820480365258807557029473636556806),(1343,111233572112012157292773392),(1344,106398385283835412284178462),(1345,11585951426612830773289),(1346,2523155),(1347,70126146975193350909665413),(1348,13135613063734913171476),(1349,563017030140878868),(1350,170441415778329),(1351,12101501001654192971784),(1352,20669767705),(1353,1144051209046925412),(1354,1333121018260430856),(1355,2147688456),(1356,15053020595190753755202),(1357,1531345374844321812),(1358,8121139229),(1359,68725650956308),(1360,6174687252),(1361,208915598762085),(1363,1531278305306116116),(1364,28683330110118599814841959154002979915752036941828),(1365,12101501001654193168409),(1366,20804255782),(1367,1261021640901419016),(1368,24764162166),(1369,25233924183),(1370,70125113957525223174881433),(1371,20804255766),(1372,10625612834976808738832),(1373,208915598770273),(1374,14351864145614343290884),(1375,12618104424505784590406),(1376,35738087505940),(1377,186937647243269),(1378,563017031751745628),(1379,5838979097),(1381,1657384043010400304),(1382,1540295949585793046),(1383,186925231865924),(1384,229256563753028),(1385,208915598639149),(1386,2089135),(1387,563016481794523228),(1389,140200685731974),(1390,1261061227816394777),(1391,85772107710485),(1392,8120541225),(1393,125355600224293),(1394,37783433323428591449030676),(1396,186923151450132),(1397,982957640453102019803691122708),(1398,139100770631708),(1399,3547156),(1400,563016481794465884),(1401,216195324652584980),(1402,170434436710438),(1403,8120999977),(1404,125355868626981),(1406,9187541524126652276905),(1407,17113669695),(1408,63140865323836744350787136037151031302),(1409,14631403706),(1410,169882935853076),(1411,140203706032315),(1412,124258908168355),(1413,991261),(1414,991257),(1415,61146678544042320883858389470298701830),(1416,65289410679062857581273236),(1417,202326179414064),(1418,828750302836629639),(1419,15053020599040051101762),(1420,1144051209113960601),(1421,1603336999258365988),(1422,1441187619047579689),(1423,1121515067357331608),(1424,563016481794433044),(1425,139103322218682),(1426,9187383869000824160409),(1427,1441205211434917917),(1428,2251510887994791519974630409420804),(1430,8389353540),(1431,2695449),(1432,9335169524312118607992),(1433,136904768676041),(1435,1603336997580415012),(1436,175926223028265),(1437,1333091881000968230),(1438,118761685827607),(1439,27984764969),(1440,35738289020969),(1441,208915598680155),(1442,2695465),(1443,14648160486292405329926),(1444,56631627333673),(1445,1603340847884836905),(1446,55529699786797),(1447,911234489611508778457467584558),(1448,68726255288361),(1450,1531277205123080217),(1452,55531176271901),(1453,2089071),(1454,13134568224772871004201),(1455,8389435433),(1456,1711436584387452957),(1457,32644723813294625893433412),(1458,463926291654320148),(1459,90673532134729138473115660),(1460,28682973272333631131873997489979497151350664462342),(1461,63144820480365259176496424994962907142),(1462,102768582491377552454713357),(1463,1391638675888308232),(1464,153933305774087),(1465,7646770513612455050595562160611334),(1466,68724979900436),(1467,3579082721601907982368),(1468,27404360062709763976092039114932252269254893764612),(1470,9335097462318087569571),(1471,186923487027220),(1472,195720251220004),(1473,136904567431369),(1474,13135613059884743204884),(1475,463897152649986068),(1476,227057339383875),(1477,14610312254268725903426),(1478,1947304459941199242945950717706246),(1479,1441187618846269481),(1480,22817562644),(1481,186922480279572),(1482,1947304460243541378314050268758022),(1483,119861130395734),(1484,193520556695584),(1485,10920936417927373365289),(1487,3448953),(1488,175926223003696),(1489,175926223003689),(1490,238048629973033),(1491,24696709168),(1492,1837529677976879150),(1493,1585320401457340448),(1494,1333091880732508165),(1495,20669898757),(1496,14648101939497517858822),(1497,1603340847750127651),(1499,105564659392553),(1501,3547161),(1502,8121139225),(1503,237708063920772435063622270985),(1504,1396180759630569497),(1505,17114292327),(1506,56631627194409),(1507,2089063),(1508,25502392397),(1509,1603350193733672996),(1510,1441187618846253097),(1511,176479535611942),(1512,7707625164925711040776431808413702),(1514,24696946767),(1515,15829197995813016141844),(1516,22817767491),(1517,193520556802127),(1518,1657456068538499120),(1520,1657384040728494127),(1521,2150158270771006118236879430336518),(1522,2793497),(1523,554629177676250378731163729936),(1524,495452588557713449),(1525,111232982469224294378905641),(1527,11400574281844173340708),(1528,529870376669163829950157144080),(1530,563000536325267497),(1531,886468435639804847612737404950),(1532,1657454962382864432),(1533,10330325317109160247304),(1534,11807330404531679223839),(1535,1585320401322631191),(1536,1603340297994346537),(1537,15237573619715274326075),(1540,1657385140911210513),(1541,2150175607069896720337866078683142),(1543,3726679202635618353160),(1544,10330361346456203501573),(1545,1540348728224497743),(1546,1008912425845882908),(1547,10921337277326804983846),(1548,169880855437337),(1549,8412679177894250594329),(1550,47830903496724),(1551,13135613063734913368132),(1552,5838733337),(1553,8744788135112649056320),(1555,63144577091458477911020652871158906884),(1556,169882935853115),(1557,68725651234841),(1558,12581827941052992733254),(1559,3121188),(1560,68727664902180),(1561,68727664844841),(1562,563009333827764260),(1563,1657385142790258733),(1564,169331569041428),(1565,233653469315120),(1566,6174728212),(1567,1261042532360593428),(1568,227066264862742),(1569,1333088032240312328),(1570,188030850613327),(1571,3984951634066061688852),(1572,212947450041573385342862540804),(1574,14794640054826781884422),(1575,2793492),(1576,10478187500625012670484),(1577,51509978373944356407347283210151182340),(1578,1441205211435089951),(1579,175928370536479),(1580,990912328639078547),(1581,1531339878292496409),(1582,9298023790597852626985),(1583,136904567095465),(1584,3800322047248028737568),(1585,10330613546385800347668),(1586,56631627194388),(1589,4612172462718655815748),(1590,1585320401322639377),(1591,2924887),(1592,6913040429),(1593,56629211275305),(1594,36876591371248183024336918),(1595,328789163828871193),(1596,1008908577555357759),(1597,292187098531859823111512309828),(1598,4612235513113438920749),(1599,10920801279150615986201),(1600,1657385142522028080),(1601,136904567234713),(1602,17113473049),(1603,12544240887016072650777),(1604,1049464070926041191),(1605,29058506793),(1606,136903627710633),(1607,6510272537),(1608,1540295950055694406),(1609,3416084),(1610,534854781291756143354450206856),(1611,8120885327),(1613,1333091881000968200),(1614,1585320401457192992),(1615,6174728221),(1617,208915598696540),(1618,2523301),(1619,7969822186295729070103),(1620,136904566972569),(1621,12101528030949210136584),(1622,1477234008990990404),(1623,25502392427),(1624,6510272541),(1625,10330613578271906013204),(1626,186925366075412),(1627,1657368647565705263),(1628,70125113998057619821199513),(1629,8389361689),(1630,8389402649),(1632,940927521757036670855013253124),(1633,55528558764040),(1634,1072085393350254321632312369158),(1635,8389361684),(1636,29058965545),(1637,13577952109486422892585),(1638,23958691881),(1639,53171270007002193323556708665327484934),(1640,4612140932570307436580),(1641,37783396506490640833814534),(1642,454911396019544084),(1643,136904768299161),(1644,180875837456452),(1645,8032626513990533241755717719015430),(1646,1013430876867133593),(1647,136902688120985),(1648,14647012054643261980678),(1650,1711436585126076493),(1651,1711436584656314445),(1653,631385087147693247692221759556),(1654,1531292599292821524),(1655,68725986779161),(1656,6174687261),(1657,18857885716),(1658,208915598860396),(1659,4624944052059702143127563449467012),(1660,136903761911961),(1661,1657393389731881040),(1662,55529699786793),(1663,1008898681950707761),(1664,68726725247012),(1665,1135043460841013357),(1666,66524816064553),(1667,136349643374613),(1668,10920936402532599889945),(1670,187473510866964),(1671,170430946590758),(1673,125354526933013),(1675,4612172460517820334112),(1676,1396180758221234195),(1679,1396180758221201427),(1680,1333121017790644232),(1683,1582206226354241226135316910358532),(1684,1441205211435065373),(1685,169327810912276),(1687,208915598884909),(1689,208915598680141),(1691,103367511472574634396368969),(1694,1657385139233234953),(1695,12101528036447238037572),(1696,1531279404146696217),(1697,74959525675627517491986504),(1699,35737349423136),(1720,9335047908976412041260),(1723,1914090322020401200),(1724,125355869667365),(1739,1139533863979843628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c6a08c5f0df5 0xef41f4876f006e 0x10c41e484270e02 0x1c08684350e2e) (w 0xef60538011001e 0x1c5c1de83870dad 0x10c421a87010792 0x1c007810d084e)) (q (w 0x9c2086c0a70022 0x24c04680470082 0x323c00c4271821a 0x440078007021a) (w 0x29c2158270870f 0xef430d83c8877b 0x1c04986fb06ae 0x1bfa1dec011001e))) (q (q (w 0x1a041778a970312 0xf2402a88f303ae 0xe1c38083bd1372 0x29c01b80010e0a) (w 0x3c36b810d0032 0x1c621c3c0070022 0x2a8458a845f05e6 0x47c063810d0032)) (q (w 0x49c217870107d2 0x1c05380410086 0x1c021dec011001e 0x3ac6588125085e) (w 0x10c1de81a70dfe 0x43400c80a70082 0x1c5c0088007001e 0x440078007070e)))) (q (q (q (w 0x9c4281835681d7 0x24c003843712aa 0x34345164125814e 0x7441858a5084e3) (w 0xbd434041d18406 0x43c43b87190dfe 0x1141a081df16a2 0x43400c86d703a2)) (q (w 0x1c140088007001e 0x43e008800f000e 0x3ac0878a270e01 0x1c5c05381250792) (w 0x440078007070e 0x10c217842081d7 0x112021c0a7008e 0x1dbc01b817503a2))) (q (q (w 0x4408680190ece 0x332a01bc007001e 0x3c08680190e26 0x1c0401b8011000e) (w 0x15c38286d70086 0x3ac1678025021a 0x441c38717014e 0x33da01bc00f000e)) (q (w 0xdc1e484371446 0x1c00783870e2e 0x23402380410022 0xde08680a70126) (w 0x1c5a020c2fd18c1 0x10e38282350002 0x3c05384ff03ee 0x11601b8011000e))))) (q (q (q (q (w 0x44003800f0085 0x10e01b81f7006e 0xdc05382d10b45 0xd0467586e4808f) (w 0x11c217870106b6 0x141437d84a70b1a 0x14241e483d3008a 0x6401b80a70086)) (q (w 0x44003800f021a 0x1bec4b98044808f 0x641e483d30a0a 0x29c0218509021a) (w 0x3c3728b5b006e 0x1a0200cc011000e 0x14ac297871905e2 0x1c1428286fb0032))) (q (q (w 0xdc02387170002 0x10c008800f000e 0x31ac0364007814e 0x3e22f83410a56) (w 0xacc33388bf17ad 0x318a008c46b01c6 0x13dc26a401981ae 0x274c4d84037890a)) (q (w 0x24ca021c0070b9a 0xabc39781e3019e 0x1cb448e88eb055a 0x11ac61e40458e6e) (w 0x117c56b404781c6 0x1b6003809480af 0x26c2046c0070345 0x1c4de4093800e)))) (q (q (q (w 0x29e0038338812b 0xe72075c0071305 0x1c19d410d800e 0x4960038ada821f) (w 0x1f6a0d1c0070535 0x1c03f41d1800e 0x348402785e4800f 0x238c2f5869b09c6)) (q (w 0x3cc32f866506ba 0xac45b28af301ee 0x129c01280df0d52 0x27c693407f8406) (w 0x59c4fc8d2104be 0x80c01282c5140e 0x1b0c4718bf6813f 0x8d60288a8e83ef))) (q (q (w 0x162c5668c6f1479 0x27b43d0429b86b6 0x10ac54688788617 0x2db219cc88d0b4a) (w 0x11ac54c804f0bfe 0x15ec54a83ab08ae 0xa2466889631802 0xce416687df0986)) (q (w 0x237c47a85eb0cb6 0x20b432f86670cca 0x37c00084f90616 0x12e4421886911de) (w 0x152c0f2824f0a56 0x13ac139430b8f42 0x1ab2109c91d0426 0x116c2368a7d168e)))))) (q (q (q (q (q (w 0xc0c109874b195e 0x1dd2109c59d060a 0x2f143ef4339859a 0xcee21b89b513fe) (w 0x79419d879910b5 0xb3c513887907d2 0xbc4088897e8677 0x103419c84a70682)) (q (w 0x37c442882d06d6 0xd5e03f87248223 0x22343d08c8510f1 0x26e41ab8884870f) (w 0xd5e3bb886906d6 0x17ac1ab8c7f10b5 0x1f7c0eb82b10cca 0x44442d435781be))) (q (q (w 0x446416887d191a 0x365a1cec7250819 0x1e841c3811106ae 0x2622088c88b105a) (w 0x14743e08a0301c6 0xcec22785c705e6 0x216c2d0834103ca 0x1fec16785a3086e)) (q (w 0x22143c582368677 0x44416782f10676 0x446445882d111a 0xb440e28b7d0ed9) (w 0x8dc27b8cf9086e 0x1f7a19dc4850a1a 0x43d08ca918e6 0xd5e00087a10676)))) (q (q (q (w 0x216c1c3c43713fd 0x43d08b9b166e 0x79433288cd0bd6 0x31c43ba43bd920e) (w 0x22141de87df05a2 0x43d0888b06ae 0x30b451643578222 0x221443c84a706b6)) (q (w 0x32a4513877510b6 0x27a1dec2d1136a 0x129c0f084c50682 0xf260ef877710d2) (w 0x14742bd8a9b0b8d 0x216c1a084c9098a 0x17ac46683c9070e 0x199c33288df11ea))) (q (q (w 0x1e840ef899b0cbe 0x281a1e4c0e30002 0xabc32f88df18f2 0xf2444282eb0676) (w 0x1f0407183bd0fbe 0x1e841ab87fb07b6 0x940888001111a 0xbb463c41119116)) (q (w 0x1f021abc8c91146 0xd5e48e83571412 0x1cda1dec9d50add 0xd5e012859506ae) (w 0x22221e4c2891675 0x365a1edc11113e2 0xf6e44583db03ae 0x27c2206c349013d))))) (q (q (q (q (w 0x24c032822f039a 0x9417d82c103f2 0x261441d44738596 0x2234239832b000e) (w 0x197c45988df0e5a 0xb2c17987c11412 0x29bc44644739112 0xf6c3ef84730346)) (q (w 0x2c34088888b0f42 0x1fea1edc1111112 0x222c44482f506ae 0x1f041ed882d0222) (w 0x446088844701c6 0xd5e180817b0641 0x40a1edc4850b05 0x76c59b410386c6))) (q (q (w 0x11ce2358c7c888f 0x17c52f82570a79 0x25aa12bc00b0a0a 0xaca241c5a719f2) (w 0x21f444444e38bd2 0x9443e817e8a97 0x241c44288df0e56 0x19b445989090fbe)) (q (w 0x228c416417f8ff6 0x237c34187fb02fe 0x465487a082ff 0x21f441645599112) (w 0x22143ef85590b3b 0x156644489071212 0xa24531818d0ec9 0x13b42d082cf0f42)))) (q (q (q (w 0x75c50384f7090a 0x22240fc854b0fbe 0x2ab42ac86650bd6 0x298c1ce88788a97) (w 0xe7408387a0873b 0x280c1a0885a820f 0x14e4444810709f2 0x233408887df09d2)) (q (w 0x152c44285590cca 0x20b2083c7fb02fe 0x41c4ef88890672 0x152c442853903ca) (w 0x19944668111105a 0x228c3fd817f0ab2 0x1fec2ac88bf0d0e 0x5fe1658ab4820f))) (q (q (w 0x33021cec9f1020d 0x1cdc396891d11d6 0x41c1ce81e31366 0x1fec43488430eee) (w 0x16b440a41078222 0x216c3e082e512c2 0x10bc21b801110f2 0x44443488430eee)) (q (w 0x14cc41684ff0b4a 0xfdc2e0439d8222 0x20542d6857d09d3 0x30e407187c105ca) (w 0x1bbc466891d0e8a 0xe742538bcb0dea 0x444299882d004a 0x20b443e888503ca))))))) (q (q (q (q (q (q (w 0x2f421cec2d10ff6 0x1d1412a83250136 0x199445f865b0d0e 0x32a444281e5120e) (w 0xe7414683050606 0x41c43488430eee 0xe7608887fb0a66 0x14cc0eb89fb1109)) (q (w 0x8da2a5c1110ff6 0x156641682cf148e 0xc1410985350549 0x954132854b0ab2) (w 0x2334343874504a2 0xa2433288bf0cb6 0xe743ef81d71212 0x41c43488430eee))) (q (q (w 0x42c08887fb0a66 0xab40f18cc0854b 0x1fec43488430eee 0x943a089030222) (w 0xa96152888903c7 0x1f7c1cec0010b39 0x2e3229ac7a103ae 0x1c84610816b0136)) (q (w 0x1ddc4dc88790022 0x32c3d0811110d2 0x94412a885b04ca 0xe743ef8289031a) (w 0x17ac32d86870e8a 0x197c33288bf0d86 0x210c3bb8535055a 0x1e84088853310d2)))) (q (q (q (w 0x1994466830a8197 0x22240658885120e 0x4443fd82a503c6 0x38c5ba40cb820e) (w 0x78e0128cd2820f 0x99629c81e50d21 0x34ba152c5ad13d5 0x6bc4f3430b9172)) (q (w 0xe762838a12835f 0x2842185c5ad0615 0xd8c20d4535841a 0x1cb447589008a97) (w 0x11ac53b45598b2a 0x167652b81108afb 0x16722d3c04710f1 0x221415688bf0e8a))) (q (q (w 0x16b406581cd03de 0xfea2cec111102a 0x17fe15782ad019e 0x16244d98c7916e5) (w 0x21a442187771112 0x1a0608888150b5a 0x2e52354c52b1339 0x23b448a81c102b2)) (q (w 0x19dc31441c18b5a 0x2354596860f01fa 0xd6c19e84a518ea 0x14c44d58afd09a2) (w 0x198c1f481c10a3a 0x29ac282885b10f2 0x1ddc354888512a2 0x16b406588691086))))) (q (q (q (q (w 0x43d082d10b3a 0x20543408111004a 0x2324051459d98f2 0x2804395873711be) (w 0x28e012859513e2 0x18a629583fb0d21 0x240433bc2e90f81 0x7a2340c0cb0222)) (q (w 0xab407283f70ec2 0x44412785b7055e 0x134a354c0cb004a 0xa8c19e834b0662) (w 0xab446081b901fe 0x324c2de80e50aee 0x1a5401280010196 0x1ab431488850c26))) (q (q (w 0x23ac65788db1792 0x210c0888a8510d2 0x1a0428e86a90eee 0x2f24356863d0c52) (w 0x23ac5428caf11b6 0x1cb446f88e3123a 0x1ddc2ca872b0e6e 0x167410a88691086)) (q (w 0x19da340c0250222 0x22145358879008e 0x4442ce80cb0a56 0x43d086811112) (w 0x167417480ca808f 0x1a0651f874a8b3b 0x11c2ce87c11202 0xbbc41640478222)))) (q (q (q (w 0x32a2cec0cb008e 0x11c41686a985c6 0x1b5c35988148daf 0x1ace088859d0f82) (w 0x14242d2842b0b4d 0xb342ce87c10222 0x1acc4448047105a 0xd0462784048b4f)) (q (w 0x1f04088846b01c6 0x222443e88850b3a 0x216c023882d0d66 0x15ec52d40478b4e) (w 0x296a2cec3410806 0x169e35e8577119a 0xa6614f829900d9 0x2732061c4a70185))) (q (q (w 0x77c25380c3081a 0x19942f5865f11be 0x3bc67040c391fe 0x26e442d818d022a) (w 0x2f9c5f18879009e 0x18d450c8bc11232 0x26cc3568a991112 0x17ac3a2872d195e)) (q (w 0x22fc45988df142a 0x115c32f86670cca 0x30ac4e880df08ce 0x21a442187770002) (w 0x1f7c6198885004a 0xa7e08885ad008e 0x32c1278c151059 0x18e409188ec881b)))))) (q (q (q (q (q (w 0x16b45d182fd0d06 0x945d182fd1272 0x11c3ef88691086 0x4442d68663081a) (w 0x236c5d2874a8c6b 0x198c20680470fbe 0x299a359c1110b5a 0x23245fe8b8f1092)) (q (w 0x137439f874b0c72 0x18d42988bc908ce 0x198c3bb840d0d66 0x4442d680470fbe) (w 0x198c2068cff053e 0xa7e08885ad008e 0x103614f86a91029 0xab446d8bc910bd))) (q (q (w 0x137645988eb150a 0x103441682130ced 0x210c3bb829f102a 0x1f7c065811110d2) (w 0xd642764047808e 0x121427b81c48197 0x6560ca8b988223 0xabc156802703d1)) (q (w 0xa7e5e388748427 0x11c22f83e90d8d 0xefc217843510ce 0x209a206c3c30782) (w 0xb443ce82cd0002 0x18d614f84ff0b42 0x219c43583e90aa5 0xf041df842f0676)))) (q (q (q (w 0x154e1c388570786 0xdca33bccc90d4d 0x21ac1e083bf0682 0x1992354c29f0a1a) (w 0x19dc35446b39aee 0x215c2a9850d10d6 0x1f6414f8025070e 0x2d7c3ec45538c6a)) (q (w 0x143443546778c6a 0x154c438840d0cee 0x11a206c29f004a 0x19d432744318862) (w 0x122c36682b10bde 0x944338c4501ee 0x1e7406f86350fb2 0x29c44354553881a))) (q (q (w 0x11c3668b83123a 0x1c9443385531922 0xf0c1e0802501be 0x1e7431a87d9053e) (w 0xf045554553881a 0x186c4358811008e 0x1f64206879d10ae 0x154e14f86350aa6)) (q (w 0x1e742a98bbb0d4d 0x16fc2cc440d881a 0x94206886d0aa7 0xefc5fc84d68b7f) (w 0x73410e8485078a 0x2f6a26bc2ad053e 0x135c435463588be 0xcf448e86cf0682))))) (q (q (q (q (w 0x16641b987370e66 0xefc01285bf06f2 0xde6206886d0782 0x21c226bc55306e5) (w 0x113c28e852b0b8e 0x1b8c367848f0aca 0x942c987350e66 0x21b41e183c5077e)) (q (w 0x2ac45ea4553881a 0x13ec3bf851d0b7f 0xa7c012855310d6 0xde43ec840d10da) (w 0x154c19e84d68aa7 0x21b41e083bf004a 0x134c43544d7881a 0xefc1b9833d0682))) (q (q (w 0x147414687f50782 0x1a943678bd5174e 0x942ca87350e66 0x21b41bc87d9053e) (w 0x942df4379881a 0x21b2269c40d10da 0x1fd22a9c40d161a 0x21b426984b10a66)) (q (w 0x3372269c379081a 0x2bbc36645bf9646 0x1eec07185bf188a 0x6cc173802505e6) (w 0x134c43885530f3a 0xde441384d7008e 0x10e021887486f3 0x1cac36189d71825)))) (q (q (q (w 0xf0c01280430b2e 0x21d4206886d053e 0x2c0a021c37910ae 0xec41a789d3012a) (w 0xd8c38f85cd13ca 0x10cc43a829f09fa 0x209c000879d00d6 0x219a1a7c37910ae)) (q (w 0xf04021834f07f2 0x10e206886d0786 0x219a1a7c36309d9 0x1fd21d8c0ed0a8e) (w 0x1cdc48e890705e2 0x21b4012859510d6 0xbac3fa44d3881a 0x21ac39b891d120e))) (q (q (w 0x103443680250b2a 0x2acc0fc83b089af 0x237c4928aad156e 0x215c14f86830d0e) (w 0xec6206886d06f2 0x247455682330559 0x165c395873711be 0xbf41d88ba104f2)) (q (w 0x1e7403584d7101e 0x942698827082a 0x215c27e840d10da 0x10c023829f06f2) (w 0xec62168c448467 0x2e640c482f30f75 0xec43ce8195104e 0x215c119872b0d86)))))))) (q (q (q (q (q (q (q (w 0x10c023802506f2 0x21b2021c7350dc6 0x10e021840d1366 0x32440cacbbb0d99) (w 0x10cc212879d10ce 0x215c1e183c1004a 0x341cf423386f2 0x1eea006c017002a)) (q (w 0x127423c80159616 0x15cc000879d011a 0x12141bc885709fa 0xa7c119840d10da) (w 0x2c0a046c8750086 0x10b409d89e505da 0xfe43dd886706c6 0x10c1e183c11616))) (q (q (w 0x10543ce806b053e 0x21b4413808d008e 0xde442b8025081a 0x2362a0875c8087) (w 0x103443682f30029 0x15b2021c043002b 0x165439986cf0526 0x1f641e283bf004a)) (q (w 0x6b402340438086 0x6b621380468277 0x11a119c435008d 0x6ac023439f88f2) (w 0x6a60d480468357 0x11a1d8c3dd008d 0x11dc02343c188ea 0xf761f080468787)))) (q (q (q (w 0x11a1efc3df008d 0x109402343e18866 0x1056214804687f3 0x11a0d9c1b3008d) (w 0x11c4023442588de 0x6960d28046884f 0x11a0cfc19f008d 0x6c402341b5836a)) (q (w 0x10a625180468363 0x11a219c49b008d 0x127c0234435893a 0x11e250804688df) (w 0x10e221dc4870875 0x10b40814439890e 0x6be16581ae8207 0x34da238c52f11b9))) (q (q (w 0xde40ba44758b16 0x11de2d68c3282eb 0x2f8223cc3190961 0x163c0f9448784be) (w 0x126e206886c83e7 0x126a24ecb9f0e29 0x5600a88270086 0x168a021c37910ad)) (q (w 0x6b42d143798466 0x127e13a85708937 0x2be21a80af0865 0x21c41e283bf19f5) (w 0x325c4364433802a 0xd3400644a1881a 0x147420d897507e2 0x1b3c31a856507f2))))) (q (q (q (q (w 0x166c39a87330dc6 0x5443883c5077e 0x12845f8836309ea 0xe3c1c8840d10da) (w 0xe4c0418089010e 0x1274219400d8086 0x1034436800d10d6 0x6d4023400d853e)) (q (w 0x43f6401587ba 0x34aa041c7910087 0x21e14481d70c9a 0x7d2044c9d10f19) (w 0x2362004c0090026 0x343744013801a 0xa7e006898083eb 0x22b21a6c00d0e4d))) (q (q (w 0x34397438f801a 0xe4e00684f28723 0x1ab21dfc00d0bc1 0x3453643c5801a) (w 0x10ce0068600881b 0x181a24ec00d0c05 0x342f244a1801a 0x12c60068a988947)) (q (w 0x177a269c00d0d55 0x342ea44d7801a 0xe6e006839a89e7 0x252a2a3c00d16f1) (w 0x3449d4553801a 0x16fe0068b8c8ae7 0x1ea184c00d0611 0x34091407b801a)))) (q (q (q (w 0x17560068cce8247 0x1b222efc00d0d1d 0x3437c45e1801a 0x18060068b008bcb) (w 0x2c5a301c00d16d1 0x345544607801a 0x193600689e88c6b 0x15d2327c00d19b5)) (q (w 0x343174575801a 0x9ce00682728c5f 0x223a0ccc00d0331 0x3453a4677801a) (w 0x76006801c8d1f 0x1b6a145c00d0515 0x344d646a9801a 0x1ab600689a68d57))) (q (q (w 0x14a2364c00d1181 0x340b74529801a 0x1b360068b6a82df 0x2efa36bc00d14f9) (w 0x345f146db801a 0x1ba60068b8a8dcb 0x2e5210cc00d0431 0x3462646f9801a)) (q (w 0x22e006808a8df7 0x18ea37fc00d184d 0x341a2463b801a 0x1160068044868b) (w 0x1042380c00d1989 0x3403f4411801a 0x27e006809e80ff 0x7020f1c00d03c5)))))) (q (q (q (q (q (w 0x3405141c1801a 0x30e00680c28147 0x1eca006c00d09b9 0x1934025836d14a6) (w 0xcf426c877f039a 0x6b420288a70ac2 0x20ac64688250b3e 0x274433388f515d2)) (q (w 0x1d8c06f85c7089e 0xb443ca85051042 0x7344be840489bb 0x133c2688561867a) (w 0x20945128794899f 0x20ac215842f035a 0x199c47a83ff07d2 0x38c6498619055e))) (q (q (w 0x13743e8804b0f66 0x2bd2326c5c7089e 0xffc1f3841f0406 0x20a220fcae91056) (w 0xd9c20f47178782 0x237c47a859f0a06 0x94157865f0cce 0x171c22784dd0fa2)) (q (w 0x305a20fc64d0a1a 0x242410186650bd6 0x38c3d982f50fda 0x1f44326850d083e) (w 0x155c457441f89ba 0xc2450384dd870e 0x91446986c900e6 0x196c12882550482)))) (q (q (q (w 0x75c32f866511be 0x3543e88909176e 0x1ecc3ca82ed12a6 0x34c07180e501be) (w 0x147441087630b22 0x20a421e85430fda 0x305a039c41f0a82 0x85416984dd0406)) (q (w 0x155e15786650bd6 0x308421881770869 0x1936646882b0916 0xc1c2dfc09d0b7d) (w 0x122c5318c210a2a 0xabc32f88df1782 0x2df41544727804a 0x50424283370b06))) (q (q (w 0x7e4211844d0f0e 0x26ec39e8aad01da 0x1c9c41583f10b3e 0x141416887950c9a) (w 0x197c46f85570fa2 0x12c17680d5055e 0x20a42a187630f66 0x12e039841f0a82)) (q (w 0x15a436a827d0941 0x1724248854d07c6 0x1b8c367805101e6 0x199454b8887106e) (w 0x6241e984610cce 0x14142cf81ad13a2 0x14743b180870fa2 0x1cc2a08829087a))))) (q (q (q (q (w 0x101c20f85430fda 0x2792211c9b9104a 0x137421784a186ce 0x155e4dc859112a6) (w 0x20a42ab84230f29 0x4fa211c41f0a82 0x3dc32f89690d86 0x1d8c4e8808b0a2a)) (q (w 0x1094326413f804a 0x10c228ac9d10916 0x199c51188f50542 0x209428a87d11a56) (w 0x1cc2a08829027e 0x20ac20f85430fda 0x2bca025c04b0846 0x1f441018bb703ae))) (q (q (w 0x12c3ca895309ba 0x150c3f6859100e6 0x1534259404b883e 0x4fe46983be80e7) (w 0xf1220fc4311445 0x2d1455544238d2a 0x35c043418d831a 0x75c144818c810f)) (q (w 0x145624582b0831b 0x155e21881ad0155 0xc042a3813305bd 0x8c11e801d0132) (w 0x94412a86df0756 0x17ac32d88cd152a 0x23fc32f86650c72 0x1692011c1df0a16)))) (q (q (q (w 0x16b447d41338466 0x15a604a85cc8a8f 0x6960d281b500d9 0x31522c1c2fd14a1) (w 0x4c436443018602 0x68c195412f825e 0x142421885a48c9b 0x1cbe1e085c68dab)) (q (w 0x25aa294c52919c9 0x1b23a0c5570862 0xbf405141ab8356 0x106e0d6841a8ebb) (w 0x1d8611b84dd05a5 0x1d96329873b0559 0xefc13f8303063d 0x2ec23b3cc570dc2))) (q (q (w 0x8cc4a24769950a 0x2ba407680da8edf 0x1a8435d8acd1956 0xd6c39f87450d86) (w 0x23144b88c1e81b7 0x156601285588d43 0x13c62147778a56 0x1e0e01282c48efb)) (q (w 0x13be27b848509dd 0xaf63f482bd143d 0x140c27c8c711129 0x10c465988828f0f) (w 0x28543c3859f1666 0x35c0eb82b50cce 0xbcc17887cb100a 0xad61b582bd1142))))))) (q (q (q (q (q (q (w 0x30722f4c5e911fd 0xd1c36447878312 0xd2455381e08f33 0xd6c48240e181c2) (w 0xa0c37b479d87d2 0x176627c85d88def 0x44e08985bf0229 0xe722dfc48509a1)) (q (w 0x83408641f183e2 0x1e8662e87b2873b 0x2c423ddcce1077d 0x234c13947c187c2) (w 0x267c56a806c8fb3 0x1b23edc435015e 0x3b43c1416d82da 0x24bc3fac1f90fbf))) (q (q (w 0x8341a747fb869e 0x6a421a480f896e 0x20561f083c69023 0x11a413c3dd0851) (w 0x61a416c1b107ba 0x93c17b483b84ea 0x23ac3b482189087 0x1cdc396891d0433)) (q (w 0x6c44cf806c90af 0x205c31087fc90b7 0x38c49046219126 0x220415087c890bf) (w 0x219e0638b21029a 0x49a434c46b0cd5 0x2182435c06b07c2 0x2252436c94d11fa)))) (q (q (q (w 0x129c58d48719952 0x17e02f81ec90eb 0x6c603281b1024d 0x26120f6c57705bd) (w 0x4b42b948798e56 0x134c46b48858262 0x10fe5c9843f110f 0x113c21a488989c2)) (q (w 0xa84071897c9117 0x23d44668a88911b 0xbe2447c6670cca 0x1d5244dc32b0276) (w 0xc52456c4250782 0x10c44ff48b9870e 0x235e18a8b551183 0x247446cc8ff0ff9))) (q (q (w 0x1ff428e8b4b0dea 0xe1c18a86de91bb 0x199446688ed8106 0x14743d782f311fe) (w 0x23be46e87fd1002 0x20043fe851d11d9 0x22e450185a091db 0x1b7a45cc7fd059e)) (q (w 0x235a47dc665119a 0x23d43fe84c30af6 0x23ec33288cd0cce 0x233447688b90f22) (w 0x237447788d90cca 0x1ff4400851d15f2 0xce416880829173 0x2d8a46bc8010eea))))) (q (q (q (q (w 0x200c48288d99346 0x3c1ad83e907a6 0x289c2d187f90466 0x1fcc253831505a2) (w 0x1dd465487fd136a 0x2dda46ec80105a2 0x1bde1e986f70cee 0x1e0c3b38137055d)) (q (w 0x1c7446f88c9123a 0x294209bca390e22 0xe3a388c50d126e 0x7dc55f84e501f6) (w 0x7de2c786c311c6 0x200c46e8b5f0f99 0x24dc40244e58f22 0xb3c3f6876114a2))) (q (q (w 0x20043c888dd0f9a 0x200427287fd0b42 0x36c65186f68ec3 0xcfc29081770962) (w 0x11fc4938a6516ee 0x117c1f4835b0d8e 0x7dc48746c787a6 0x117c4938343067e)) (q (w 0x2f1c40241f786b6 0x13943fe876109ee 0xe7c408433f9002 0x22cc50487af0687) (w 0xcec49b8a070cda 0xcfc40288dd0f9a 0x13963c888010466 0x171c21283c10fed)))) (q (q (q (w 0x23743e684e51172 0x171a272c791067e 0x23743e6844f1172 0xcea37bc33f0f22) (w 0x332436047618f16 0x1ff437b831507fa 0x337c46e87cd0ec2 0x28a43fc83e9100a)) (q (w 0xc563c88801067e 0x1fac2b787010e39 0x11842e38aed0a3a 0x1c063f7875b089e) (w 0x1ebc23dc47b1ae1 0x2edc4fb476199e2 0x171c45c833b0ca6 0x2bb43f582fd0ec2))) (q (q (w 0x1fb419f83e919e2 0x200446e87cd062a 0x12843fb47618f22 0x22e419d85411372) (w 0x10bc19f88dd0f9a 0xcfa217c7911002 0x131c3d7447b88f6 0x1f3421785c708f6)) (q (w 0xc543f684e511ba 0x1d843fc833f0f22 0x1042468700885f 0x2bb419d87eb176e) (w 0x200419f84610dee 0x1f3418a87ed09ca 0x106217879111ba 0x186c02040438086)))))) (q (q (q (q (q (w 0x2cf449e43158ffa 0x350219fc7f901be 0xdac03f442f8116 0x1f340ef80410eb6) (w 0x11ee4008043059a 0x12e423d83150fe5 0x200402182cd0f9a 0x214402a833e862b)) (q (w 0x1ff428187f306ce 0xb343e68203062a 0x1634020859f0b46 0xb1a021c0431002) (w 0x1fe40208195832a 0x10c21887f3035a 0x143408b40439002 0x1fcc46b87cd0082))) (q (q (w 0xb1e40080431182 0x10446081170fe5 0x200402188d70f9a 0x2304163855712d6) (w 0x10e400804311ae 0x1df4515825f0f75 0x237c2f58a0713ea 0x185c30e80f301de)) (q (w 0x80c02a8a25127a 0x1d6c28184f70fe6 0x9402188010fde 0xa7a08bc04101ae) (w 0x97c0e781dd0efa 0x281c4fa893d1456 0xb1e02a80250406 0xd6419e81c509a9)))) (q (q (q (w 0x12141e98a0d06f6 0x237c2f586a3058e 0x15451286170c3a 0x35c02187ef0fe6) (w 0x45e3e681170082 0x1fe4163c08b15d1 0x35c08b89b908c2 0xbcc3d780430eb6)) (q (w 0x200443e80411002 0x35c3c38042822f 0x2f9464343158082 0x1fe435a87f3067f) (w 0x10c02082cd062a 0xc5608b87fd1002 0x1d0c4fc855f1695 0x2b743f987f90e4a))) (q (q (w 0x28542f588cd144a 0x197c333866511c6 0xc543e68d7914e2 0x1ff4400804301ae) (w 0x1eba08bc041022e 0x303a08bc11705e6 0x20a18ac46101b2 0x20e020810b022e)) (q (w 0x10a08bc2030f05 0x1040418803197a 0x10e1f0882c8083 0x1aa2041c4fd101d) (w 0x32bc1e2447b85fe 0x116e236845b09d6 0x12361d483a506f5 0x1464250c589123d))))) (q (q (q (q (w 0x3f416244e58b12 0xa5410b849d01fe 0x2804020455f8c22 0x7c01382208c23) (w 0x16a42d583c4803f 0x1654006872c8c2f 0x16243f7875b0c3b 0x2c3c34646b58082)) (q (w 0xb943f686010a26 0x59c2d685b70fd6 0x6f455687830c1a 0xab465786c90372) (w 0x232448e88eb0d9e 0x1cdc396873311be 0x1fbc3ad85970e56 0x39406f80410b12))) (q (q (w 0xfdc07187af01a6 0x115c22f84670c22 0x1bde4d980408c1b 0xd2c07f833109f5) (w 0x6e434a861309b2 0x14ac36483c50ffa 0x16a45e4833d0a3a 0x1ae42e188db0aee)) (q (w 0x23ac15681cd158a 0x1cb446f88e3123a 0x183437b872b0e6e 0x1fbc3ad86b50f9a) (w 0x34c07280410b12 0xd2a306c61101be 0x32bc37f46118846 0xfdc33446959792)))) (q (q (q (w 0x132c03985648d6b 0x1072039c51d099a 0x190c1df40bf817e 0x1fbc3ad80a2883b) (w 0x1aa2265c2fd0082 0x1ab44968513060a 0x2bb2266c91d1192 0x225c11146439412)) (q (w 0x1c060cb8c6c8d53 0x343a3adcbff1151 0x237c2aa82090606 0x302c0f9476191c6) (w 0x1cdc48e864283e7 0x132e26587eb0dee 0x132e265860d1005 0x1bde2d584531589))) (q (q (w 0x25b23c3c8e91365 0x2c2c3d747918312 0x132c3f6804105e6 0xf8a020c60d1006) (w 0x6243c88c9d08aa 0x2dfc36444558da6 0x18360f284c88997 0xb8416e81630bb5)) (q (w 0x58e1cc82450b5e 0x165a0cfc19f0355 0x109438b41ab90ae 0xfb41f586c885c3) (w 0xff22edc3fd0733 0x65c24e471788a2 0x111423a47918306 0xfbe36183ef0cd2))))))))) (q (q (q (q (q (q (q (q (w 0x15d2222c0d71871 0x11d62538341068e 0x129c1a088d90f39 0xbc4020479d86b6) (w 0x1f2a3e6c52f0f5f 0x1fb619c87eb8f16 0x227a3f7c9c50f71 0xefa3f9ca79070e)) (q (w 0x1d8434147f78d32 0xbac02047f98a26 0x2502400c52f0ffb 0x2f3a401c6e302ee) (w 0x2016289830303fe 0xd041fe85a70d7d 0xb8c02045a787d2 0x21f4088803685c7))) (q (q (w 0x242c257829e8223 0x163446f88e3123e 0x32a426e458d8406 0x8e4017880a8d7f) (w 0xb3414e899703de 0x6b42cf402f8a0a 0x25604a85d0901f 0x146a2e8cacb161d)) (q (w 0xe7c3de451b895a 0xf0412447bd90e6 0x43c742498f7a 0x7be0f780408f7b) (w 0x204656e80d719e5 0x13e42a287f509d9 0x1e7a2a2c42b06c6 0x164443687f58002)))) (q (q (q (w 0x14a42ea482d86d6 0x104648d84110b56 0xab2294c0010f45 0x14cc68048519852) (w 0x22a61f08434912f 0x143245cc5331861 0x109c12447418e82 0x91e212824691af)) (q (w 0x16a41d480290c21 0x2b142e18ad10cd6 0x1592014c8eb11b6 0x2ab2130c56f04c2) (w 0xb6a102c307040a 0x237c31c8aad04c6 0xaf441b4611860e 0x224c28287e6857b))) (q (q (w 0x2ab40fc886e8cd7 0x172449b83130ae2 0x237c49585570b9a 0x14142cf8a090cbe) (w 0xb9c3ca828d05a6 0x1e342d082eb0082 0x1a143a286d691b3 0xc0c64988bf060a)) (q (w 0x1e5c0718a090712 0x23763ca818f0e9e 0x23a621283c100cd 0x80c1e48b3f0c91) (w 0x1994466847091db 0x23ee3d188ef920e 0x23b4460850d0f36 0xbc402082cd0f1e))))) (q (q (q (q (w 0x217c3c648fd8b46 0x10c43cd82f303ca 0x1ebc47e81ad0f3e 0x243e0b48886920b) (w 0xd6c498851b0826 0x1b0c1f48797046e 0x1d04476878e8a37 0x1e8c1788041059a)) (q (w 0xf3c28d48ed920a 0x1af435d86a306e6 0x104c07d834d0802 0xfa43a786c311c6) (w 0xd3611b835b004a 0x10f41a6865f055d 0x10c43cd854100ce 0xbc402081ad0f3e))) (q (q (w 0x23f4179878d01c6 0x24143d182e70f26 0x23a42e3434d91da 0x1e3a1a6c34d079f) (w 0x236427b850518e6 0xd343ca87ab05ee 0x33543d142f7849e 0xbde0a280e305ee)) (q (w 0x9d40cf87f108dd 0x1e8c2a085cd0b92 0xe7c17685c711de 0x1eac1b582f70f1a) (w 0x15c428642f7869a 0x17342e488fb04ea 0x1eac17b879f035a 0x14245e2878e85ef)))) (q (q (q (w 0x2304511859f0f46 0xbde17b879b0862 0xbdc0208543079d 0xe7c56f8aa0869b) (w 0x223c157439f889e 0x147417a878d01c6 0xbdc020839f0b8e 0xfa4218879b0682)) (q (w 0xd343d181ad0f3e 0x2bc13a816c85ef 0x23a42e685c9086a 0x173a0b6c7ab05ee) (w 0x5dc17d846f17ba 0x232414686c51146 0x165c39986cf0e6e 0xd5c23d42f7804a))) (q (q (w 0x1e343c9892d0d5a 0x150c17a82eb0f46 0x232448e82f70082 0x171c28e85970e6e) (w 0x943a7879711d2 0x1e543d5816d0f4e 0x5b44d987a685d7 0xbac179878d12b2)) (q (w 0x193c14183be82db 0x2132175c8190602 0xa2461b43018a5e 0xd5e1788794869b) (w 0x8a1cfc637081d 0x14643a140238a5e 0x237c44c43cf8b12 0x16242cc872b11c6)))))) (q (q (q (q (q (w 0x103e68f8c528803 0x242432983570081 0x1e4c173879486af 0x261439b891d06ae) (w 0xbd4593878c86af 0x24741ab89090082 0x5b44c287371192 0xd5c46f887886af)) (q (w 0x16f423386fe86af 0x7c6578577095e 0x247432888eb0942 0x1cac39b872d11c6) (w 0x80c2c485951402 0xd5c3d4874f0f2e 0x104e475845a86af 0x116e39b872d123a))) (q (q (w 0x11ee5158bad1891 0xeb43bd88db0dc9 0x3cc2de88b708f6 0x12bc256877b01ee) (w 0x1d0c48584e70aee 0x23ac68c89bf0942 0x1cb446f88e30ca2 0x16242ca872b0e6e)) (q (w 0x1eba1d6c3570406 0x264423d45198512 0x346416280f70a32 0x1dec42382030b12) (w 0x14662c48a45095e 0x14645f489371129 0xf3c449882f09ca 0x1df45d6858c879f)))) (q (q (q (w 0x238c3b08651137e 0xa4c101872b0e6e 0xeb42c483cf1366 0xa043fb43ad86ae) (w 0xfc23d835d01e6 0x1284273890b095e 0x237c4718d19137e 0xf3e101877d0b12)) (q (w 0x7342c6801b1045 0x342425283850502 0xf3c250836b1456 0x8542c8872b11c6) (w 0x80c526877d075a 0x2914485401b86ae 0xe16101858901ee 0x1cac47189bf0035))) (q (q (w 0x165c1ab83850b12 0x1a4c2f9401b8b12 0x2841d286a90a7e 0x320411185670ada) (w 0xd5c12f855e86af 0x347c15689090b12 0x175c2f08589055e 0xab468f801f19c2)) (q (w 0x293400d810b055e 0x1cb44758737123a 0x16244df87330d9e 0x242c01d8a070e86) (w 0x12bc2bb820311be 0x1cac47184a1095a 0x7744d443579366 0xeb63c38a06870b))))) (q (q (q (q (w 0x1944538801f013d 0x77c37e891d0cea 0x103a1e7c2030e86 0x103e15682af03ba) (w 0xae00f802b12d1 0x1cb446280fb11a6 0x88425084af137e 0x242c0b38295077e)) (q (w 0x88c14083ad0f0e 0x139c01f87370ca2 0x80c2ca872b11c6 0x2d4157447b8b12) (w 0x1bec30a847b01fe 0x59c01f891d0446 0x238c27387871216 0x165439b86510e56))) (q (q (w 0x80c08583ad0b12 0xdb44af447b8036 0xa5469e436d8b12 0xd542fc86a8852b) (w 0x159c2b6853106de 0x7c1584355852a 0x17c410e891d00b2 0x19441aa82810866)) (q (w 0x6c08583570e6e 0x1b3c14a84e7007e 0x238c48581670e66 0x80c2c485950e56) (w 0xdb200fc3ad0f0e 0x7c1ad80ff016a 0x11ec1aa86fb0c2a 0x242c2bd803f02ce)))) (q (q (q (w 0x194436784a109ce 0x1cac39b873311c6 0x16242ca8787075a 0xd5c00d810b0406) (w 0x2204178882a803f 0x8744f840b58082 0x1aa42fc8a7e82cf 0x139c14a856d06de)) (q (w 0x1cac39988e30d9e 0x80c2c481671366 0x29341ab801b0216 0x157c01585d682cf) (w 0x242c257803f01f6 0x23144df84a109ce 0x1624395872d11c6 0x8843c3801b0216))) (q (q (w 0xa2414980b50502 0x293410181670446 0x7e2c48595003e 0xae09380bd0251) (w 0xd5c00f84150801 0x73c156401b8036 0xd9c210401f881e 0x2f617e8836816b)) (q (w 0x2ab20b3c16b075d 0xe620b5c26b04da 0x259c33485250a6e 0x7540f380250b5a) (w 0x87635d87450d6e 0x87610e84bd12cd 0x11c21a83b3078d 0x87415942218466))))))) (q (q (q (q (q (q (w 0x1b0435d891d0e8a 0x8762d6846b080a 0x78c135c4790081 0xa5640a846e8503) (w 0x1652178c5ad0cc5 0x3345574045808a 0x13e0278286819b 0x102143c2e90081)) (q (w 0x150c02042e985de 0xbe612782f885df 0x10212cc2590081 0xbd4020429d853a) (w 0x1f6127807c85eb 0x102048c24f0121 0x93c45a4355892a 0xdb652e804086af))) (q (q (w 0x1021b7cc230081 0x93c004439995fa 0xa6614c80408013 0x226a1d6c24f0c41) (w 0x17c020424f849e 0xbe017804080bf 0x20ba020c3631055 0x12ac2ed43af8a52)) (q (w 0x28c4262852d02de 0x1f5a0b7cb810992 0xd2423a43b3801e 0x141412b88228803) (w 0x23743c6425792a2 0x1adc5ec440f8f52 0x3441ff44339712 0x323c3d140d187da)))) (q (q (q (w 0x77c03f43ed90f6 0x1fe06f8b65007e 0x10ba10ec0e30439 0x12241e543ff87d2) (w 0xfa4498823306e6 0x1b0c1a0835b04de 0x21d437986a50dd6 0xf2e00087a884df)) (q (w 0x232448e863b0559 0xb4418874b01a6 0x33843b3442f88be 0xc84072863488eb) (w 0xbf41568cc7063e 0x232439f86390b5a 0x1aec468874b123a 0x11e622f802d0e8a))) (q (q (w 0x942d6845f122d 0x104633b841088f7 0x7fc54a809d0939 0x197c46f8aad063a) (w 0x22fc34386650bd6 0xffc440409d91fe 0x1c9a18ec7a90f0a 0x247461c449581be)) (q (w 0x2fbc61c44a18d82 0x7942508d410af6 0x128629c834101be 0x1012124c4250491) (w 0x12b606f846b17ca 0x2742257c2e3103d 0x1a3c2e944bd9832 0x335c3c644e5837a))))) (q (q (q (q (w 0x141443e87b30002 0x41bc878c89cf 0x1efa28cc7ed0f66 0x3c3e48a270f3a) (w 0x43c687ef07a6 0x1f0c3f687b30a32 0xfec1df44e789ce 0x139e27387748a33)) (q (w 0xb343c680010f65 0x1eba273c4e705a2 0xb4a28dc741031a 0xb4e3e584e70f16) (w 0x1efc294c08b12d1 0x25ac08889b9067a 0x37c00087b30ea6 0x33bc06a411189ce))) (q (q (w 0x1ee428d896f0f92 0x43d984e70f5a 0x122c50e451b86b2 0x26e41be87bf006e) (w 0x1d0406f81110a36 0x1f2c3c684e70a1a 0x30fc21f411185a6 0x1c845c083e90ab6)) (q (w 0x23d446687bf14c6 0x1c9446f86c3142a 0x1ee432f86670cca 0x37c394861b14e2) (w 0x1f0c169878d0f6a 0x44627387ad0222 0x139c3d68b5f0f91 0xdf6459890685a7)))) (q (q (q (w 0x1f6a28dc27510b5 0x4443e582330b8a 0x14dc12485c68a6f 0x1c443e145378b6a) (w 0x1eb4119853705a6 0xb3c3d987cb09ce 0x2bfc09b45378222 0x13741018a4914a2)) (q (w 0xb4c3e18c830f72 0x139c3d687b50ea6 0x44416787b30f96 0x27dc32941378a6e) (w 0x31cc3fe80d505fa 0x139c3d6829309ba 0x44416787b3026e 0xb3c52487b28a87))) (q (q (w 0x150c27387290f5a 0x55406a455b8222 0x2b2c0ba871282ab 0xe1c3dc81551002) (w 0x4dc2a187c30ab6 0xa4c3da87530a6e 0xb3c3d984e70f5a 0x4de11b81118222)) (q (w 0x1eb43dc81ad09b5 0x168c2818cbd09ce 0x1e3409b81110b42 0x1ecc14986c682ab) (w 0x4dc01287b50ea6 0x25443dc84e70f5a 0x44451387bf06f2 0x80c0fb44db82aa)))))) (q (q (q (q (q (w 0x136c17180d50b5a 0x289c3df845f17ea 0x139c3d681370ea6 0x25443dc837907a6) (w 0x1f0a09bc11102aa 0x4de2da813705a6 0x13e43dc88ef0f5d 0x44411b87c30b42)) (q (w 0x1eca09bc1370f92 0x1a14389813717d6 0x186c3c6823302ea 0x1f0c27c87b90f96) (w 0x1d4c11b85a10b46 0x44427387ad0f6a 0x1ad2088c7cb178e 0x2b0c54282af071e))) (q (q (w 0x1cb448e88c50b0a 0x1d4c4d9872b0e6e 0x115c23381110f8e 0xcc407f41378b6e) (w 0x238c36486130372 0x27c4014861711be 0x1cac39685770b56 0x14ac298852101ca)) (q (w 0x27644538597158a 0x16143da8753026e 0x1f1c3f587b30002 0x33841a241378222) (w 0x16a444341558526 0x16ec46d816908ce 0x23ac4988acd0b86 0x164c395872d0d86)))) (q (q (q (w 0x16143da87b905ae 0x5a608887c7026e 0xe2c1e686010add 0xda41f0806b0a0e) (w 0x3fc07e840702d2 0x15c000878d0f06 0x1b3c39588df0b0a 0x1f0c30988db0e66)) (q (w 0x3940f481b90f5a 0xfec31e8ce1055e 0x2a142e184670c2e 0xab43a987b510ae) (w 0x4dc39688eb0b76 0x1ecc2cd8737123a 0x4de08887c70fd6 0x1f1c3d68b5b0035))) (q (q (w 0x2ab200dc7cb0222 0x1ff410387b105fa 0x237c3da87530ba6 0x4443e3859b0e56) (w 0x1f220bac4b902d3 0xbda11bc1370492 0x5d411b85c70a3a 0x85409b87c90f96)) (q (w 0x3941568a850036 0x166c39b891d055e 0x4443e387eb0f66 0x1d7432187b08037) (w 0x4dc3e487b50ea6 0x1ecc2cd8737123a 0x241c08887c70fd6 0x1cdc48e801b0f86))))) (q (q (q (q (w 0x6e08887c70b36 0x2b0c14583fb02d1 0x1ed410a8a85055a 0x231448e81370f92) (w 0x1d4c40c83bf0e5a 0x232400d8c570ff2 0x1fac3d9859b0e6e 0x1aa209bc1110f8e)) (q (w 0x80c1498d050066 0x1b3c32887cb0002 0x20641df85f50e66 0x6c62b87f90ea6) (w 0x1ecc2cd87371192 0x6e08887c70fd6 0x6e00d81370f59 0x922019c47f1755))) (q (q (w 0x1e6426241378b6a 0x1caa0b4c5770b62 0x4443e3859b1882 0x8de2d7873882eb) (w 0x98c09a85b105b9 0xb0410580850c22 0x18e446f802505fa 0x3b44ab8124810b)) (q (w 0x1f2c3d680c702ea 0x24744848089055e 0x1f1c3d7859b0e6e 0x1eca044c0250222) (w 0x1ed43a980890eba 0x2263d881110f8e 0x49604482e70f65 0x247404489070ff9)))) (q (q (q (w 0x4443e3859b0e6e 0x25c2a68094826b 0xc1419283bf0c12 0x1474451828d0a26) (w 0x7340e9853d11a6 0xab45428baf0f96 0x49409a87c306aa 0x6c3da87530f5a)) (q (w 0x1cdc48e88c90112 0x1f1c2cd87330d9e 0x2b843e340958222 0x2243fe80950222) (w 0x2565ff85de8113 0x15cc19280a50ad9 0x6e455683050c02 0xab4289821307ca))) (q (q (w 0x1cac46f88570036 0x18f439986cf1192 0xf14314839b0e1a 0x23ac46d8caf1792) (w 0x247454287530e5a 0x1f1c3da859b0e6e 0x6e04487c90222 0x55410f82690ced)) (q (w 0x2ce41498a2f19c2 0x32bc1e284b10036 0x23ac54288db1792 0x1cb4464891d0ca2) (w 0x1ed43a9859b0e6e 0x2243e481110f8e 0xf1200dc10b004a 0x236c5e48caf04b6)))))))) (q (q (q (q (q (q (w 0x1d4c14040a5950a 0x1f1c04487c90f6a 0x6e00d87b30222 0x1f1c00d8b0d0f19) (w 0x40c075401b8222 0x22627e806b0106 0x66c04083e50c11 0xe6c0ae86330e1a)) (q (w 0xc7c192805709ae 0x33d446d8bc9195e 0x15ca081c533051a 0x128c36c41119032) (w 0x1a9438d8072824b 0xcf439986cf0e6a 0x97412f8aac826b 0x207a0aac16b0ace))) (q (q (w 0x4ec00d4175850e 0x926143801a8427 0x166a12dc2f50035 0x75c03b425f88b6) (w 0x63c09e40778512 0x9a64598412827b 0xb4e23580e309c5 0xb5e15a808710c9)) (q (w 0x228217bc5ad1171 0x16d415a433185e6 0xda60128408856b 0x170c4ca8533095d) (w 0x23ac1b4883708be 0xda601285970e5a 0xbcc1c5ca090035 0xf1662b83be871f)))) (q (q (q (w 0x181c1ae84e10415 0xc143ad890d155a 0x175c1df869b0c82 0x75401283fb0bc6) (w 0x10261b4833086bb 0xa2e62b85130515 0x102441b82ad150a 0x1e24504801b05ea)) (q (w 0x23241b488a110a6 0x942cb8737123a 0x232414582ac86d3 0x942cb8737123a) (w 0xda61b485628517 0x171a044c42d0111 0xbb400d436986d2 0xbcc45288368813))) (q (q (w 0x24741c582ed103e 0x942cb87371192 0x9221b4c36905de 0x207c48e84cd120e) (w 0xe2e4d9875d0e6e 0x9441b8903071d 0x225442987890716 0xd4438f436986d2)) (q (w 0x6c3ae817486a3 0xa0442b80e3106e 0x942ca88530f12 0xa061b488a11402) (w 0x16a1b4c4250869 0x11542f98a8107b2 0x7541fd85d70da6 0x2b740c087350dc6))))) (q (q (q (q (w 0x464010801901de 0x247415885ef0312 0x1fea077c9b30e6e 0x28f419c418187f2) (w 0xa0444f82bd0f9a 0x15f215ec7e9106e 0x2e14432438b8a56 0xe2c45082b5057a)) (q (w 0x20dc06f8281113e 0x23343a288f50002 0xabc3338665117e 0x21f444f42b581be) (w 0xaf600088370502 0x227c45082d70f5d 0x11ac54f42d78502 0x225415e87e905ae))) (q (q (w 0x441b80df056a 0x26e40d680b4856b 0x45c07680f71106 0x237c140889f0e82) (w 0x10c421a40b58fd2 0xaac2718865089e 0x2d444a852b03be 0xa0444f80df0fd2)) (q (w 0x6c00088370276 0x199c47a865f056a 0x2d64e88665119a 0x21942958341111d) (w 0xb3443e86d5112a 0x20dc06f89d1016a 0xcc40008281113e 0xad400d8001106e)))) (q (q (q (w 0x2d465e8330816b 0x441b82b50036 0xbcc658801a816b 0x227c1678a271106) (w 0x137444a41178502 0xa0444f894918e6 0x1fcc432413b8fd2 0x6c17a8c730276)) (q (w 0xb443f482931256 0x2c64140889f0b46 0x227c4508117106e 0x45e05a87ab0502) (w 0xa0444f800f10e1 0x237c48e801e8277 0x7dc00fc73f0e96 0x207c10185ad005a))) (q (q (w 0x1e2416782e30906 0x22541b5802510a6 0x4ec3f48bf5001e 0x227c1e980b50f56) (w 0x7de08b845f0502 0x1afc34284751491 0x1fa40fb8837001a 0x3c44a88a70276)) (q (w 0x2d43d588530f12 0xa0444f811708be 0xa04641889e8277 0x2d7c4da87e883ef) (w 0x4ec43281f7112a 0x1eac140889f022e 0x30c3f44117816a 0x227c3c489b51182)))))) (q (q (q (q (w 0x45c05a87ab0502 0x23dc36b413b90ca 0x4ec54941f79412 0x227c08b823310ca) (w 0x4ee05a87ab0502 0x15bc05e853302e9 0x1e2437c8849063e 0x144c389801b0632)) (q (w 0x2f40ba42ab8d0a 0xc641928321051a 0xc140ad8ab6817b 0x1a1433680bd0556) (w 0x1dbc44a40bd8036 0x39436482d103aa 0x2f2446d8caf0fd2 0x3415782ad150a))) (q (q (w 0x214c3c488b311d6 0xe220bac281113e 0x144c0fb817b060a 0x1e240ba8685017a) (w 0x45c05a87ab10a6 0x5d6174801a817b 0x272441b42ab9412 0x227c08b8233017a)) (q (w 0x2f605a87ab0502 0x207c00d812f1381 0x134296880105ea 0x233454a8a3b088e) (w 0x12ac25486390bd6 0x27344e7865f0cca 0x1e241a081df11fe 0x194a026c29310a6)))) (q (q (q (w 0x6c40f8a090e76 0x1afc63982f50ffa 0xb443f482cf106e 0xa0444f82330b46) (w 0xad40268894856b 0xb3c16888370fd2 0x4ec05e88a10b46 0x2d43d581170466)) (q (w 0x1b32026c281113e 0x144c23686d7060a 0xc9205ac6870e8a 0xac08440bd84e6) (w 0x1cfc052410980ca 0xa8444040a58cbe 0x45e07188c510d2 0x195a09dc1a90035))) (q (q (w 0x23d43af42818736 0xacc4bf86670af6 0x162c06d42b58682 0xaf63de87d081b7) (w 0x1f4216bc3b50a91 0xecc3f042e98f42 0xba441943318fce 0x1f9c5e587e085d3)) (q (w 0xe3e2b4804c8717 0x1321d9c5cb0099 0x2a143bc44138b9a 0x74c464891d0a26) (w 0x225c0cb81830e96 0x14cc22f8d170b86 0xcbc28d0fce 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,532505),(2,14942159955973048942596),(3,106114550341785),(4,92370050900013),(5,9187509965941025841255),(6,1878069768519753734),(7,68726255525961),(8,68726724788253),(9,3166831053069703132748883200831401373210902534),(10,972888033383817312),(11,14631403683),(12,1261061223924047894),(13,1277980),(14,2804112281281264459785),(15,943345976420275641829774524422),(17,250083837610012925262561615900),(18,119),(20,1032479776160513652003076374594),(21,7969822190145161552008),(22,208915598680123),(23,75264081780622464788512812),(24,68727597883489),(25,1585320401255981088),(26,70126110225834137408020616),(27,1121522214451314790),(32,7416487439517048553536),(33,110511187435616),(34,309521584181306437699429965830),(35,118761215754336),(37,9335174023511216169024),(38,254),(39,10920675176161690722321),(43,563016481794523233),(44,9740205143287027277828),(45,9740205152083120300036),(46,70126147015730145602445445),(47,70124486732194070666453036),(49,1788098381286285318),(51,119860458881048),(54,11678236816),(57,111229920192670001940709456),(59,1351122222429052957),(61,3166831054731319257118140343387460288481640452),(62,918820095353978925),(63,463926291788537881),(65,968384432145981542),(66,68627359009048767693460792018683002898),(67,328787514561372185),(68,7933005268139209949286),(69,187472571211782),(70,1139536613565079654),(72,105564995911725),(73,140200686117008),(74,58487999436068768637140912573773905924),(78,970575518575039384057744179206),(79,51513588684954347095717431979842519044),(81,544971843158130694),(82,1855551770382901254),(83,116009349562500),(85,14362935495),(87,120960775757920),(90,15495828008157690699782),(91,1135013217291304988),(93,68627115144758503900346577925527732243),(94,119695462350815829554339846),(95,8117553799512282775704),(97,463926289708023814),(100,982944339723124794798035222532),(101,1044959369504800839),(102,153933305765896),(104,186923150974995),(106,16711630906),(109,7728053669288421403658132721893449),(110,1531274455739998213),(112,107606942186586261694947333),(117,70125667436400930001584260),(119,2454421655248674044145563867447302),(120,3813588059175486948344135645567639285800157188),(127,93702007941310781130473490),(129,517290348698313165346608335559787607719960),(131,8389279773),(132,65289890294408774029615249),(134,120407396073604),(135,124805442584708),(136,53171270007002193249724695823184543750),(137,46524927122264234894378948426043916294),(139,1878139597440688157),(141,812168457568843949980946464772),(145,52174673558427725714622748633178800151),(146,1580788759987879942),(151,2150123604822501335320604474130436),(153,1121523862913359968),(154,113950003286802361452462153),(155,139103052759068),(157,88520954478620),(158,3578961109017195421716),(159,163421989087109479419942584324),(161,72239848432393217249083472),(163,9298185902039274692633),(165,90673421170501635002310673),(166,9297888682611179692156),(170,202330944143407),(177,52174369215811457242079405954463481860),(178,4612118411824532512793),(179,20804526111),(180,484582529526037066877856950360686603583492),(181,20804657199),(182,139098422247448),(183,59157542081787204807990477927345078276),(184,990912328639176863),(186,12952371228),(188,1261024940040331284),(191,70125113998057619821215897),(192,93700311327315689047113824),(194,9298280537558255640601),(195,864796144299262113),(198,3578997151558378266649),(200,175926222905389),(202,56630687899673),(203,76168525178615305418899460),(204,158470228893074475671022075910),(207,95668317429856),(209,106114751733918),(210,106114550341728),(212,88521223381088),(213,4612231018857915326470),(214,136903762042976),(215,7969862727489610219665),(216,65288783422201560281784416),(217,106113677860960),(218,106113677795424),(219,1121522215793533081),(224,2535568624521562471869081425477638),(225,15680173838508895797283),(226,8560307172579944472678),(228,11476983911),(229,188030850613255),(232,534855083523274103454310801556),(236,1333090231464960005),(240,1603336999258103813),(241,563016478304346118),(246,1414184712981143578),(247,125905424130092),(248,1031448572972048517),(249,3813571725621935590526700506198746183715913734),(250,21762362033678585266511876),(251,792319406509769310093369909254),(253,436896997308899359),(254,9335119974268909715500),(258,170428262113315),(261,10847144907794660253730),(262,92919941062758),(263,96218610196582),(264,1603336998922854436),(265,106113677393948),(268,15385971734882902450182),(269,8449577170191053504614),(270,37782658411541113543565318),(272,9187379356604029861984),(276,455615435660289574526656888980),(277,767588112586946646435689562230),(281,136903761535072),(282,12101501001654193037329),(283,15237542088470770106427),(291,9335079443521799487584),(292,12549718044),(295,623980117481228583114040410157),(299,623997043881729369656456937625),(300,8707655929794820931628),(301,16978903068),(303,4612230990268935151622),(304,202317387923503),(306,8389435437),(308,15385147543713822777350),(309,106111261679660),(311,616549755796989262689718575140),(312,454911396019511316),(313,14610114065644726231046),(317,1540295949585768470),(320,1346634568740470850),(323,12550643756),(325,36573585008966144742277126),(328,22818259011),(330,66498926884554889736880224),(332,97318121750572),(333,3984960646214058582038),(334,106114751733804),(335,19948973277232295430979588),(336,186923486994461),(337,66526628208708),(338,563016481794465851),(341,20671111212),(346,55530236444692),(348,102262634979391),(349,1477288985042165768),(350,105564391800872),(351,1540295950055694343),(355,414378996151779334),(361,563009333827502109),(363,130307430424621),(368,1139532214645293120),(369,12953542700),(372,9298276011421592977436),(373,14611262511589399945222),(375,139104127590444),(376,8389091357),(378,16979828780),(379,68723436527652),(380,138550948626477),(384,1657380193578623017),(388,1783460091014545414),(389,563016481794121773),(394,3726679192187305140232),(398,9298122867041077338185),(401,436899745752399889),(408,9298185943827092348968),(410,112163609419908),(411,8449369985366539518054),(412,136902151053414),(413,1139547610291576934),(415,454916893577551897),(417,1139529463517880416),(418,2454463744907741434718500551884824),(421,11953940561512800755716),(422,1657385142790234153),(423,8560307181928007909478),(424,69218936178205659461886054),(425,463926291855646740),(426,1139536611148349484),(427,8412580081103282741285),(430,2194797040508759712776975876525743414869382242382513225732),(431,179227241021511),(432,179227241136199),(433,118210990497894),(434,66526963752989),(435,13423403111),(436,1139531116744802400),(438,1067479020399124524),(439,8744788135112648163372),(440,55616491376532992417751176),(443,67076786634788),(444,136901546942560),(446,27985223725),(449,66524816064557),(450,66523205107717),(451,136902687793254),(452,35738288914461),(453,107603696131628227092611108),(454,75263602228335191608819848),(455,1532048),(456,14611532742963090702365),(457,309517956370640773950334025734),(460,9187541524126652244012),(461,1824016129241743426),(462,8080435104440829116518),(463,36876591371252031650676806),(469,107605466447052119063502884),(470,14020660528482165227565),(471,125357211713636),(472,114912724066400),(473,1949886),(475,114912388055181),(476,16980222149),(478,7464639820250982215698996388921368),(479,1783450743219552262),(480,139103053652064),(481,121509793472608),(482,119695462494940363478925318),(483,114912656949392),(484,162730741145638),(485,138548666662977),(487,33249260523584634006732806),(490,27984691220),(493,125908175700070),(494,114912455172192),(495,114912723607648),(496,119310501748832),(497,1576312102422495262),(498,1648378493627318318),(502,1026938372986011745),(503,124825944770736501539135561),(508,119311441666144),(509,14647169694374115295238),(511,454911396019380230),(512,886396201694803493125003427846),(516,16980074524),(518,765073241440473391080256208902),(519,9298023790050177458200),(520,517282369375199241873000038914473261801478),(521,190),(522,119311441272928),(524,119311173222599),(525,1121514518809722976),(526,1328587180855132166),(527,136904567234656),(529,1463728159052103746),(530,139103053766752),(531,121510732996704),(532,990910679237263456),(535,309514328707733707626052304902),(536,136903761928288),(537,67078128894019),(538,120960775880800),(540,1117012018962432097),(541,977398780306587745),(543,841831266790481123805774462996),(545,8120999981),(546,1387164213587451929),(547,1603336997580415017),(548,10330613552982870097937),(549,15238541878789134327828),(561,454916893577846813),(567,120960239009888),(568,195719848337453),(569,4612235513112163622941),(571,68726255214633),(572,4612122903879489118214),(573,563003836001304635),(574,436896997510225949),(578,15369789542),(579,202317387784239),(581,1391665617010106388),(582,1477240606329217032),(585,193520556679200),(586,3210021731639085965318),(587,1333121018059104294),(589,136903627571296),(590,1765436344710070278),(591,16040583271),(592,563005483657830425),(598,68724040376345),(601,1071984269831225446),(603,15235047526),(606,6308945945),(611,53330676359197),(613,56494339996460251322536540868616175620),(614,15975335267683082149894),(615,8707908163813707055124),(617,1769972933713297474),(619,1806001730732261442),(626,16451022052889497448417853603343024132),(628,14020088513050138271765),(629,14648101939497249513478),(630,1044959371652808806),(631,1121527164468248678),(632,1071980969417031782),(633,1751958535203815490),(634,128108474212454),(635,136904835899494),(637,128108473950310),(638,128106594902118),(639,136904835407974),(640,140203772993638),(645,67627213692964),(646,136904567357542),(648,1441187619047464983),(649,21475369007),(650,436896995026870292),(652,250083836908937561372379709446),(653,1076465325107781728),(657,3984960646214058582054),(660,391850552654462982),(666,60755311598652749063069798),(669,47832916795417),(670,1062975417483559014),(674,93700938516614195776659558),(675,563009333223710740),(676,130307430383661),(677,972895731106521190),(680,9150616477794412150904),(681,14500744178934429007908),(682,196819494387759),(683,136903761911904),(684,68727597793309),(688,108312969052180),(692,17114292368),(697,262470491963644309505084358662),(698,59485042142225497149419964613219368964),(705,56629211389993),(718,107606942294677603977076756),(723,563005484933242953),(729,15053101678127867445306),(732,1711436586065633357),(735,1062977070777532518),(744,61146678487097079076730896824938987526),(745,2028404381750012634529708617285636),(746,6490633545776634918179284158119942),(747,14499438098204019703812),(748,1121506821087109222),(750,14794586003383372529668),(753,15089733908562725355524),(754,309517654397503338270586961926),(755,544991085148274708),(756,4612172462718655471652),(757,3481897),(758,1391681010508791828),(759,3547417),(763,3318025),(765,14315015690164528848900),(766,3219725),(767,14648101958740380721158),(768,7707625161601091249870353375412230),(769,3501339510450404123580894610960663816532262918),(770,15827675724707367387155),(771,1837526928593756226),(772,1657385143259897873),(773,55529900941337),(774,1603340847750348845),(775,1945622117152997458),(777,3252503),(779,1783494180170465346),(781,55530236485657),(782,4612231018857915293702),(783,35737148096544),(785,3219739),(789,3514653),(790,3547421),(791,237698391407338813264566026246),(794,3501383070082593500067262435707182653921869828),(796,3383611),(798,3252517),(803,2028404381750012643538557139468292),(805,1603406818917769252),(806,7121298997547499782302),(808,3547433),(809,1396172513696243753),(813,3481901),(814,3547437),(816,66526627790868),(817,8389607453),(820,1860053724232958034),(821,9298280537558256222248),(823,3449143),(826,3547447),(827,15089873537195483340806),(828,3416379),(830,4612235524110300315745),(831,7969822190145161560087),(832,3121181),(838,545000430460338208),(840,68726725320740),(842,114859316620725416267661316),(844,3252551),(848,1878060425020145732),(850,3514697),(853,22065331362853739311546377),(854,130869946512859811186712582),(855,186922480205849),(856,3481959),(857,1391672765245423664),(860,207266331197508),(861,3449173),(863,136904566841446),(865,3383639),(866,545000430460313632),(868,262470491963644302907209203716),(869,3514711),(871,3481969),(874,1121506820483260512),(877,29016544167688114276597769),(879,1603340847750348841),(880,1441205211434917905),(881,3514721),(883,2892085),(884,1783485382601162818),(886,1585320401322975264),(887,3449189),(888,136904835653801),(891,563016481794433115),(892,237704134395291305010513772550),(895,7708078258234677470359939329343492),(896,1585320401322909713),(898,864780198695960640),(901,1116981777828708472),(903,119989614163351942851592201),(907,1531277205727494212),(908,1134996176338190460),(911,7933005282983690838118),(913,563009331008929812),(914,136903627710566),(919,139104060285024),(920,1026913082406707240),(925,2548021),(926,4160929812),(928,1121522212571758688),(934,1117010363385626649),(936,1121526064956604518),(938,136354073247864),(940,1062975419631042662),(942,544971843158106118),(944,227056063881263),(946,463906499706822692),(947,14611262511589399797766),(948,1788098381286318086),(950,8560307172579944448102),(952,972895730300870809),(954,136901547073638),(955,68727597735965),(959,1062977070777794662),(961,20804059158),(968,14462684238689358585862),(978,3984951637365066637382),(983,16980123692),(987,1481701871268823048),(989,163421989345395428246471966726),(990,92369177813032),(992,60755311598650549368684640),(994,1139538264443166822),(1002,12986944727637813633053),(1004,1338799979950018800216235059494916),(1007,20804984870),(1009,175938973737005),(1018,117657945423937),(1020,6912745519),(1022,16980074540),(1023,119860459274312),(1024,139100771164261),(1025,1932132759217381456),(1026,64875548500009),(1028,12482723869),(1029,9187509982984194261094),(1031,136904768675936),(1032,436896995026903065),(1036,175928370536465),(1037,12483231802),(1041,8560320698774136848516),(1043,8117540280463371935840),(1044,119860459208768),(1046,9187455947487729860673),(1048,68725651234836),(1053,1076465876877131937),(1054,16980344941),(1056,13577258555143807836205),(1057,105565599793197),(1058,1603338098971090985),(1060,237708969987889299084955287558),(1064,68725651234852),(1066,66527231811604),(1067,1697925783424966662),(1069,95668317397088),(1071,3726634156192105267229),(1075,6896643251704876559395822062452833),(1077,60755311598650549368701024),(1078,977365239832690760),(1079,1031433177661751398),(1081,138553096503420),(1082,1603338098971320356),(1083,3726679192189721223204),(1086,136904567169193),(1090,2150123604822501389363800002658310),(1091,32040076422541273087885342),(1092,487340844014184116500865669463520653328404),(1093,118757994004573),(1094,53332152713245),(1095,1391671665263935508),(1099,68725651120164),(1105,175926223028269),(1106,175926223003693),(1107,753683),(1108,990902429678772320),(1109,1396180761509896223),(1110,1139547059998621792),(1111,9187509990683191869542),(1112,1603350193598963717),(1113,3416373),(1116,68727664386084),(1117,563017031751745644),(1118,208915598770235),(1119,3449141),(1120,136902687375456),(1121,105565935583377),(1122,3416405),(1123,170434436710462),(1124,3547457),(1125,124259512311955),(1126,3481957),(1127,968389382095683686),(1128,22817767443),(1129,14647012050793696116740),(1130,557075),(1131,995381837633945628),(1133,25502392411),(1135,3383607),(1136,2629943),(1137,3383655),(1138,14500672116388830289926),(1139,1252046328155013143),(1141,3416445),(1143,6778593325),(1144,563016481794523195),(1145,29319624294420750732042246),(1146,3514709),(1148,14021128846212858224676),(1151,20670357545),(1152,208915598770205),(1153,20737630326),(1155,20670357549),(1156,20669898793),(1158,170430141308959),(1159,32040076422541273087885335),(1160,68726255484973),(1161,55531176271892),(1166,3547445),(1167,13208400242012121219113),(1169,1071982616738316390),(1172,69217792367483099657945190),(1173,53330676416541),(1175,972895730502123622),(1176,1540287703718486089),(1177,119997251088363666299469828),(1178,1121524407165812776),(1179,2089023),(1183,8707908163813707972808),(1184,1585335794821365792),(1185,463904849701183524),(1187,1121524407165583400),(1191,8412440461270913384512),(1193,833258850064728128),(1197,2629941),(1198,66527366520877),(1201,486413501519265804),(1202,1121506820483260569),(1203,1711436586065690653),(1204,186922815750164),(1205,9187509982986476257382),(1206,544988887400390688),(1207,17114341563),(1208,3416421),(1209,4058770141607484850249),(1211,29058965549),(1212,20670357509),(1213,68727597735972),(1214,22884417556),(1215,454917442997878804),(1219,463926291520061460),(1221,31133308234820811571667012),(1222,1585320400517308441),(1223,6778748933),(1225,6778667013),(1228,1441187618846277664),(1229,20669825053),(1231,88521357598816),(1232,1031432078150107238),(1234,9187509965941898420326),(1239,8560118009301034098824),(1241,3080313),(1242,136902687924377),(1243,1333157301674344456),(1244,136904567349449),(1248,1414197357566189594),(1249,59380540940329),(1251,616563357651603215788301664320),(1253,2924580),(1254,55531914428452),(1256,2523161),(1261,563016480384589849),(1262,1657384043010334737),(1264,3121463),(1265,118761685827731),(1269,563017031751745637),(1270,20669825049),(1271,563009333827960877),(1272,991268),(1273,65289927187891973579284616),(1275,170978420703280),(1278,20804714503),(1280,991252),(1282,68723839295533),(1284,2523165),(1285,13135613059886018568212),(1287,136903694557286),(1288,60755311598653848641806438),(1290,3514649),(1291,544953148775776276),(1292,1396180759630700585),(1294,20670881812),(1296,10330505466592283009044),(1297,136904567357641),(1298,10330613570576129957913),(1299,136903627571353),(1300,136903627645081),(1302,1531279404482240532),(1303,175926222856224),(1306,12544240887016072650772),(1307,1531279405153329181),(1308,13577299087540454170665),(1309,1603340847750389796),(1310,1603340847884836937),(1311,3547165),(1312,3800322045598761295880),(1313,544988887064485913),(1316,56629211242532),(1317,4160954390),(1320,56629211414569),(1322,195720318328899),(1324,10847144907794861588519),(1328,1603411766384828457),(1329,170430141284377),(1333,1121522215726424217),(1336,169331569008660),(1337,3416089),(1339,14021056788619290443796),(1341,1540314093608165446),(1345,11585951426612830773289),(1346,2523155),(1347,70126146975193350909665413),(1349,563017030140878868),(1352,20669767705),(1354,1333121018260430856),(1355,2147688456),(1358,8121139229),(1360,6174687252),(1361,208915598762085),(1365,12101501001654193168409),(1366,20804255782),(1369,25233924183),(1371,20804255766),(1372,10625612834976808738832),(1373,208915598770273),(1374,14351864145614343290884),(1376,35738087505940),(1377,186937647243269),(1378,563017031751745628),(1379,5838979097),(1381,1657384043010400304),(1382,1540295949585793046),(1383,186925231865924),(1385,208915598639149),(1387,563016481794523228),(1392,8120541225),(1393,125355600224293),(1394,37783433323428591449030676),(1396,186923151450132),(1397,982957640453102019803691122708),(1400,563016481794465884),(1401,216195324652584980),(1403,8120999977),(1409,14631403706),(1410,169882935853076),(1411,140203706032315),(1412,124258908168355),(1413,991261),(1414,991257),(1417,202326179414064),(1422,1441187619047579689),(1423,1121515067357331608),(1426,9187383869000824160409),(1428,2251510887994791519974630409420804),(1430,8389353540),(1431,2695449),(1432,9335169524312118607992),(1433,136904768676041),(1435,1603336997580415012),(1436,175926223028265),(1440,35738289020969),(1441,208915598680155),(1444,56631627333673),(1445,1603340847884836905),(1446,55529699786797),(1447,911234489611508778457467584558),(1450,1531277205123080217),(1452,55531176271901),(1454,13134568224772871004201),(1455,8389435433),(1456,1711436584387452957),(1458,463926291654320148),(1459,90673532134729138473115660),(1463,1391638675888308232),(1464,153933305774087),(1467,3579082721601907982368),(1470,9335097462318087569571),(1471,186923487027220),(1472,195720251220004),(1475,463897152649986068),(1476,227057339383875),(1480,22817562644),(1483,119861130395734),(1492,1837529677976879150),(1495,20669898757),(1497,1603340847750127651),(1502,8121139225),(1504,1396180759630569497),(1505,17114292327),(1506,56631627194409),(1508,25502392397),(1510,1441187618846253097),(1516,22817767491),(1533,10330325317109160247304),(1534,11807330404531679223839),(1536,1603340297994346537),(1537,15237573619715274326075),(1540,1657385140911210513),(1541,2150175607069896720337866078683142),(1543,3726679202635618353160),(1544,10330361346456203501573),(1549,8412679177894250594329),(1559,3121188),(1562,563009333827764260),(1564,169331569041428),(1565,233653469315120),(1567,1261042532360593428),(1571,3984951634066061688852),(1576,10478187500625012670484),(1579,175928370536479),(1580,990912328639078547),(1581,1531339878292496409),(1583,136904567095465),(1586,56631627194388),(1592,6913040429),(1593,56629211275305),(1594,36876591371248183024336918),(1595,328789163828871193),(1597,292187098531859823111512309828),(1601,136904567234713),(1604,1049464070926041191),(1605,29058506793),(1607,6510272537),(1609,3416084),(1610,534854781291756143354450206856),(1613,1333091881000968200),(1615,6174728221),(1618,2523301),(1619,7969822186295729070103),(1620,136904566972569),(1622,1477234008990990404),(1623,25502392427),(1624,6510272541),(1626,186925366075412),(1627,1657368647565705263),(1628,70125113998057619821199513),(1629,8389361689),(1630,8389402649),(1633,55528558764040),(1635,8389361684),(1638,23958691881),(1644,180875837456452),(1647,136902688120985),(1648,14647012054643261980678),(1651,1711436584656314445),(1654,1531292599292821524),(1660,136903761911961),(1662,55529699786793),(1665,1135043460841013357),(1666,66524816064553),(1667,136349643374613),(1673,125354526933013),(1679,1396180758221201427),(1684,1441205211435065373),(1685,169327810912276),(1689,208915598680141),(1695,12101528036447238037572),(1696,1531279404146696217),(1697,74959525675627517491986504),(1699,35737349423136),(1723,1914090322020401200)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x235a216cc9b0fcd 0x2a141454455828a 0x20843b181aa8517 0x322c3a5445b804a) (w 0x11b6299845f0b86 0xef210cc8b30431 0x240426b845f0c66 0x32bc2e18bc911b6)) (q (w 0xc940ae87130a66 0x1e5c10c8685063e 0x9321dec28d0e9e 0x94c0e98517140a) (w 0x204304809b04aa 0x1a1419287130a66 0x195432e828d0432 0x1e5c3a78a851266))) (q (q (w 0xef43a5891d175e 0x93424383be849b 0xc940ae87130a66 0xa3410c8685063e) (w 0x1e5c3a78a851266 0xef43a5891d175e 0xf045cb415d8f52 0x129c3d2424d884a)) (q (w 0xef600087d084a7 0xb7416f823d1109 0x112e06c844a88eb 0x120e25485270985) (w 0x742243c9031521 0xa020e8c85b082a 0xb7416f824b0262 0x212c26682488263)))) (q (q (q (w 0x22fc2ff42818f02 0xa1c00d80b50722 0x1e0442582810e96 0x20cc2da84b91a06) (w 0x704356874a8503 0x9521c8c2fd117a 0xe9c32d85730136 0xc0c6a385ab0b52)) (q (w 0x22e461a8665060a 0xab45a6828d1222 0xe4440d828103ca 0x12e44198d030002) (w 0xa062da87811096 0x20d21d3c2cd0c99 0x24dc02643cb8796 0x12a6280804c8947))) (q (q (w 0x22e222ac4550035 0x12c2d044ab83ae 0x175413f85728097 0x12be2c1881a84ff) (w 0xa7a03cc5fd00f1 0xb740388241047a 0x8a120c57902a6 0xf0412340238526)) (q (w 0x75c48e82aa848f 0x16242cc89f10e6e 0x136e583804c8963 0xcaa26ec96f0099) (w 0x12640bb85cf0286 0xb9447888168287 0x1dec42380448933 0x6a022c533004a))))) (q (q (q (q (w 0x14cc01280450932 0x25c11e8198808b 0x50c17d809305ba 0x205c17c85ad028a) (w 0x2504247815f12de 0x1cfc3a486390dc6 0x217422f83d30b86 0x114448804d136a)) (q (w 0x42c3bd83190a66 0x2822022c5b50596 0xe4a049c465160a 0x16f445e86f908a6) (w 0x1a0c39f8321063e 0x9ec41f41438b5a 0x942d68b888727 0xe8c1d284c888a7))) (q (q (w 0xe962e4804c8747 0x1cf207cc0f90ae5 0x16fa24cc0ed018e 0x21242b544e18a3a) (w 0x1c5405a83250322 0x1f62271c5330d0e 0x9c0e98303019e 0xb0412e8790804f)) (q (w 0xc8418f84d313fa 0x237c464832d0752 0x1cac39b86b90b52 0x165c56286f700ae) (w 0x32dc3c840cf88be 0x1b3c4b683d30636 0xa44fe845f0e66 0x33c26982ad097e)))) (q (q (q (w 0x15c35c85a90752 0x1cac46f8ac50dee 0x23145ec8737123a 0x9422f85970e5a) (w 0x33e17e82c08053 0xea6469831b8372 0x49225fcb0b04b5 0xfa41fb83e30e02)) (q (w 0x2474145412587d6 0x942cb828b8e6e 0xea21fbc84f0f0a 0xab41758a851586) (w 0x2c2c00d8287103a 0x2474464872b11be 0x165c39688c50e6e 0xfdc4278785004a))) (q (q (w 0xea625f82eb8052 0xee01d803d0f05 0x165c39588df0516 0x19dc2d9428b804a) (w 0x2e243628513114a 0xec1458395072e 0x1cdc46f88c90752 0xa401285970e56)) (q (w 0x1f4c65488468053 0x1e5c4598909120e 0x1a143f1428b8002 0xe56026884b0516) (w 0x228a1d4c819077d 0xbb40ae43f78946 0x206c04b856889cf 0x139a27cc029009a)))))) (q (q (q (q (q (w 0xb4457144e78002 0x224a280c5a10676 0x24d42808197134a 0x224c53588808a03) (w 0xefc45582ed032e 0x13e427385010412 0x2ab40fc80251036 0x6c15682190946)) (q (w 0x241c1ca87691412 0x1a144598baf1212 0x21720cbc02907ee 0x1f5a176cae3136a) (w 0x1bb41768ca91906 0x124c019860285db 0x26e44168701121a 0xbb41d7879b1446))) (q (q (w 0x181c10487910dda 0x2ab40cb8163010a 0x175c2f186410946 0xab43b481d30c4a) (w 0x2ebc4848907150a 0x18e445986e31412 0xfdc34186850d16 0xa41ca80010632)) (q (w 0x68c0d089f28067 0x1ac43689531972 0x54a042c40706d6 0x53a0a9c0d90312) (w 0x9fa0a7c1510136 0xd820cbcce71686 0x250c3f241a18816 0x5b401487a684ff)))) (q (q (q (w 0x15341d942ed8002 0x2a8c62b819686c3 0x67e0cf801a832f 0xe56019873b1211) (w 0x24241d7c0e304b5 0x194c40d43f7855e 0x237c19d8c730ffa 0xfde2c883f70cbe)) (q (w 0xd6c45583e91111 0x24dc463440b9262 0x23d420587dd0842 0x199c46f86c311c6) (w 0x6c0718a090cbe 0xd9c01282330686 0x32a41fb87d30fae 0xd0e026833b1906))) (q (q (w 0x118450486e70fa9 0xc143b483a886cf 0x237c4fb88b30d06 0xbd414680330cda) (w 0x1f5c3fc83670036 0x320c65487570fa6 0xd0e1fb83430676 0x6c504895b1a51)) (q (w 0xbd63fe82f51036 0x20641d4c5130789 0x1a0c1fbc769078b 0xcc33688df1166) (w 0x1d3c3cb816d05ea 0xbd600085910686 0x34cc65786010ba9 0x1e4a1a1cc5711b6))))) (q (q (q (q (w 0x103c23c840b850e 0xc6417a87a902ba 0x103e000874f0f2e 0xe7c63a8b2d121d) (w 0x13441ad833d094a 0x14c4290853d0732 0x16b417e81c10a3a 0x1e6c3cb874f004a)) (q (w 0x41c0ae81ef083e 0x1ea4407879f07d2 0x4207850505ea 0xfa4083801b0816) (w 0x1414407879f02ba 0x420782f50f52 0xc140fb86da820f 0x80c52883250446))) (q (q (w 0x343b086850c92 0xa4c3cb874f014a 0xbd43d487410002 0x420781070f7a) (w 0x7de1338b28820f 0x20c2111c591095d 0xe6c0f4845701ca 0x92c32a86570c7a)) (q (w 0x222c42841bb8376 0x50c28882c28497 0x19ec31c866f0d06 0x6a412581bb05ba) (w 0x70400d85310a42 0x281417e86630ff2 0x16b411187d30eae 0x206c1198001004a)))) (q (q (q (w 0x7dc48f41a98b22 0x66c0ac81ed05b6 0x28244cc8ce10c62 0x19e43588683150a) (w 0x19c446f80531166 0x29040ee81cf0cda 0x31cc3b282fd0ca6 0x213c43187e70526)) (q (w 0x401281a90f0a 0x8cc28685911036 0x41c20f837905a2 0x14320acc4b905ea) (w 0x56408382331786 0x9400f4159809a 0x33c4f0802c803f 0x734270419b804a))) (q (q (w 0x22cc47582ad0b86 0x147465287508353 0x7e4277854d0ace 0x22cc3678653155a) (w 0x1a0c342868911be 0x6ee17e82931672 0xb440f7848504ad 0x153c464811083bb)) (q (w 0x31ec1d086a708fe 0xcf419a8d3f1316 0x4461ad83d3004a 0x40408e82990471) (w 0x13641b68141018a 0x12d4087814d0222 0x7ec252857f0b02 0x2c1ad87f91046))))))) (q (q (q (q (q (q (w 0x220443183e903ba 0x29ac0db81ef12ca 0x213c3f3866b05a2 0x56408384b90f0a) (w 0x114c2e9400b85ea 0x6e439f80e501a6 0xb44188851007a 0x6ec005845f0336)) (q (w 0x11ea005c1590972 0xc7c0de82ff024a 0x10bc07286350ba6 0x18e42d6883110a2) (w 0x1d2c464873f08a6 0x1aec46883d3091e 0x1b8c37681830e8a 0x31622f802d0e92))) (q (q (w 0x2e2c8800b1035 0xbf401988e11145 0x206c17a81590f0a 0x206c502800b0b22) (w 0xca005c00b0b22 0x27f401941018eae 0x72c1fb4033804a 0x22cc14586cb0d06)) (q (w 0xcc336867311be 0x41c0ac8a6b004a 0xe52087c00b050e 0x19b2088c46d0f0a) (w 0x1f9c08087570432 0x43c14381110fa6 0x2e00582f502b2 0x6c17a84c70fcd)))) (q (q (q (w 0x6a080c1590016 0x43e0ac800b098e 0x1f4c05a88bf1411 0x6c080810f0eae) (w 0x331c43141018016 0x38c08b86dd0dda 0xb44535896508c2 0x2c00d818f0202)) (q (w 0x2e17a810702b2 0x22fc2f6832d0169 0x40623580e31412 0x41e0678a050c8d) (w 0xb0c22085310245 0x16b442889c1117a 0x18e446f802505fa 0xab445f87450cbe))) (q (q (w 0x26c208862e821f 0x228c12a8d47060a 0x199432d8001051a 0x22fc34385130e8a) (w 0x2e44e04111855a 0x237c31c81070586 0x2e62d682fd004a 0x56c33d866f0585)) (q (w 0x1a0c0a1832117fa 0x9417e85ad0172 0x86434240b98002 0xb3c1bc41079146) (w 0x4761688378822f 0x171c3fe83c11605 0x2a605483b6824b 0x296205bc7af016d))))) (q (q (q (q (w 0xfac38b414384c6 0x1fe30d807e829b 0x30a0a9c46102a5 0x10ac2a540c38002) (w 0x66e2c583ee82b3 0x13920dcc0010929 0x2dc408941bb8666 0x7765c8843e8227)) (q (w 0x15d20b1c39702c5 0xafc07841ed8af6 0x27e0ef809e81e3 0x1320fbc02510cd) (w 0xc3c02641fb861a 0x92e188804c8447 0x6a026c3130099 0x39c00d41418282))) (q (q (w 0x95e179801a81cf 0x6a133c2e50035 0x3a400d41a7834e 0xa1e213801a81d3) (w 0x6a145c3c30035 0x51403e401b82ae 0x55e0a282f880fb 0xe920a2c1451085)) (q (w 0x20d214cc5650a9a 0x127c20942bf997a 0x6b405f42db874a 0x25a422783e71056) (w 0x23d42028ced0d5e 0x37c08582af0cce 0xcf41dd8829106a 0x141402585bf006e)))) (q (q (q (w 0x2ac15f880e817f 0x317c05f822710de 0x66205fc5050096 0x123c13e828f0902) (w 0x1b3c371856b1282 0x4455d87470e92 0x117c3b181cd03de 0x35dc35e4011906a)) (q (w 0xcf454383fd04f2 0x153400880371016 0x33e441584b307d2 0x6dc535845f07a6) (w 0x2fc3ca811d12a6 0x271c2428591104a 0x46282804b106a 0x37c3b185291055))) (q (q (w 0xcf400889b50f2a 0x20c4f18704817f 0xdc05f83630856 0x2fe242801103e2) (w 0x22fc3a28abb1181 0x1e5405f81cd13da 0x20d44e38011136a 0x107a008c5050096)) (q (w 0x27b445f87451576 0x14cc0e689b50f2a 0x7bc282804b106a 0x1d1455d81ac817f) (w 0x27b40ca88bf1056 0x12c41a80110b3e 0x200c06d41998a0a 0xf4c55d882b0e92)))))) (q (q (q (q (q (w 0x4744a98a6b08be 0x1e5206dc0110b22 0x2fc41280db0332 0x141402588350a66) (w 0x209205fc1ef039a 0x36e41a89b501b6 0x136419e8cd91959 0x20941ad80db0a3a)) (q (w 0x141441a845f136a 0x20ac1f480bf0022 0x1414025811d14d6 0xafc282804a817f) (w 0x20aa06dc0bf0f2a 0x107c4078825032a 0x2fc3ca80110a0a 0x128c531401181b6))) (q (q (w 0x36e218859e817f 0x36a059c3dd0165 0x323c41540db8a12 0x14244da8b330f2a) (w 0xb6c3ba40db81b6 0x8241eb85188333 0x148c12980fb01fa 0x3f6137835b0536)) (q (w 0xac20dbc33f04b5 0x82629781e5111e 0x6644a981b70f29 0x20bc00788350b22) (w 0x6de06d88250022 0x6dc0d68a3d141d 0x1d8c1ff882b0412 0x37c06d88250682)))) (q (q (q (w 0x6642c889530f2a 0x106a113c011105e 0x35041f3880f0de2 0x6dc11386f311ea) (w 0x20ac1a080df0412 0x6644a9879507fe 0x1d8c008882f0b22 0x1ba2113c0db104a)) (q (w 0x199c1fd88f50896 0x274446a897f0cbe 0x283c403825b094e 0x89c29588351002) (w 0x20ac41081b7035a 0x37c104876307fe 0x6642c889530f2a 0x20bc06d88250682))) (q (q (w 0x30fc08940118022 0x98206dc29f156e 0x11245748c0b0912 0x285447a86cf01e2) (w 0x197c33386650d86 0xd241a3882b0562 0x2ecc46087250af6 0x2d2c26184c91702)) (q (w 0x9441087631396 0x186c41280df03be 0x96a078c0110fa2 0x1c9441581139962) (w 0x263412d4199904a 0x6640898aeb0aba 0x2dfc30586e90976 0x23d4297861b1042))))) (q (q (q (q (w 0x20d415886670dc6 0x77c06f80f10a56 0x2c7a078c0110fa2 0x186c41280f10862) (w 0x3c600887d10216 0x18603080e90251 0x44e2a682fb0765 0x1d8c43a83cf1692)) (q (w 0x3c400887d103be 0x66600887d1199a 0x6de0088b5f0fa1 0x77c22383af0569) (w 0x20d41c38825199a 0x3c43ca8199036e 0x20ba078c0110fa2 0x13b20ccc0f10d7e))) (q (q (w 0x20942ab8055136e 0x1f4465e841f0a1a 0x12c41a84850022 0x17ac078882f09ee) (w 0x6643ca82ad0cca 0x6de1f483fc8333 0x85c2a28acb1049 0x6dc415801f07e2)) (q (w 0x2aec65e87450d76 0xdbc28e848508be 0xdc19e81d70b7e 0x29446f8199039a) (w 0x20843b1800d0e26 0x12c41a80110fa2 0x7e078882f09ee 0x11ac07a86310339)))) (q (q (q (w 0x45408c83d719c2 0x1cc46a8cbb01be 0x2ac3ca882b00aa 0x107c35f880f104a) (w 0x3430c8713003e 0x443e888210ec6 0x13dc2df804b106a 0x6640e68037067a)) (q (w 0x4616d80f1105e 0x7e02a8bfb1441 0x1342025c25d0ad9 0x1ce28e853303de) (w 0x1b7a052c1df0bd1 0x20ca078c1df1396 0x96a07ac0111402 0x27c4419411583ae))) (q (q (w 0x187208ac1150022 0x45441a4119804a 0x1d8c07a80e30232 0x3d600888331042) (w 0x794071897d1469 0x666658887e822b 0x1b20cec4b71611 0x872104c24b0446)) (q (w 0x3d43e842178682 0x87645f82ac81eb 0x89e10784a91245 0x1c6212ec3f3119d) (w 0x3dc440825d03e2 0x7e4242878301da 0x26cc39588df041a 0x39c38c425d8f52)))))))) (q (q (q (q (q (q (q (w 0x39c1b8426181d2 0xa8450881a3066e 0x2314165800702fe 0xa4113872d106a) (w 0xd3c440806b1366 0x237c115417f890a 0x2acc500872b018e 0xd4404442278b12)) (q (w 0xfcc0f880a684fb 0x1cac46f82c4814f 0x9f412e429b8b2e 0x162414d425d9126) (w 0x7e414dc7a901ee 0x3b4130811e857f 0x1c39588df0f06 0x20d42cb83650596))) (q (q (w 0xafc03583e10052 0x1624106820f03f2 0x69c165812684c3 0xafe0148365106a) (w 0x3b415f885b044d 0x166439588df0f06 0x162410781f900d6 0x974440829b04c2)) (q (w 0x9763f3886303f2 0x1cac36180cb1599 0x161c3d480f70b32 0x218c283834f1102) (w 0x5fa065c4850fce 0x29ec090417f8a0e 0x21bc063826186b2 0xf8450482af0276)))) (q (q (q (w 0x1cdc361891d02fe 0x32c03585990e56 0x9741a788810b0e 0x218c4498507090a) (w 0xbf440e40cb8fce 0xc24064801282ff 0x10543b84013860e 0x97618588168193)) (q (w 0x4c16c81d30385 0x1c42bd8241056e 0x54c5aa8c5100ea 0x23d43d181890032) (w 0x28a431c8a150c56 0x21ec32f86670cca 0x211c3bd8cb11412 0x137440d401381c6))) (q (q (w 0x90610484128387 0xde4571888d04ad 0x2244514887b059e 0x2b843d7429b8f5e) (w 0xa6e3f0829b057f 0x31dc42e8b871181 0x2b8c3f087a31a26 0x1ebc44882890536)) (q (w 0x80c39242d98fc2 0x37c63b8af310ba 0x2b8c3f087a307da 0x1ebc44882890536) (w 0x1f8415f82d90fc2 0x4e23080128407 0xb9c40b87af04ae 0xa6e1018891023a))))) (q (q (q (q (w 0x21ea15fc0df058d 0x1b5424d885d032a 0x80c44882cd0eea 0x205a0cac29b0f46) (w 0x224412b82e70026 0x95c58581950f5e 0xbf43fe881a8027 0x65645f86871672)) (q (w 0x26640bb82470869 0x22fc34387fd102e 0x8cc3f082931412 0x96c00087a3023a) (w 0x80e4488013105e 0x289c42e847d10f5 0x131c3f082d1136a 0x4c41780010f46))) (q (q (w 0x280412d88910406 0x1d72101c25b01c6 0x9da14dc8470ef6 0x10a442d804d0952) (w 0x152412883b50476 0x7e412385c70a3a 0x19942f5865b0792 0x8cc14689091492)) (q (w 0x47457180910fc2 0x43d188910406 0x18ba026c013105e 0x2664029815b028a) (w 0xbf45418ab7044a 0x18e42f5868710ba 0x22fc460881711be 0x2924026865f0cca)))) (q (q (q (w 0x4743f08ae31212 0x43d1877b1122 0x4c4178203051a 0x1ccc4248c3a809b) (w 0x26cc3468303060a 0x14e00080250146 0x4dc048c13b1151 0x280401389f0828b)) (q (w 0x1dec012868d0146 0x134101828d108e 0x9e2048013105e 0x4c417829b0099) (w 0x24aa013c027102e 0x9c101804d851a 0xca0adc013105e 0xbf418f868311be))) (q (q (w 0xa340ad8409102e 0x20bc01388910406 0xd842b6415b8026 0x9c014815a8407) (w 0x20ba009c013105e 0x34342402789ba 0x4743f0415b9672 0x211c3bd82fb02b6)) (q (w 0x43d180131126 0x9e44880270826 0x197c22b86390245 0x3941578ac11062) (w 0x43c0e080b90a62 0xbf400085ad02b6 0x224c423877b0173 0x5d4417810f8026)))))) (q (q (q (q (q (w 0x20ba013c027102e 0x9ac449412382ea 0x9e013882f0026 0x9c124810f102d) (w 0x23cc06687ba804f 0x18a00fc055003e 0x1d9c1a1874b123a 0xb443f0800d0d0a)) (q (w 0x4c44988470ef6 0x1f8202ac0010f46 0x4a45fe806b085e 0x31c21b86391192) (w 0x20c442e873f0e96 0x205c2d680c5005a 0x1dec22f80550492 0x9c0098893108e))) (q (q (w 0x15609180010f46 0x10bc13c8b250fc1 0x18e44648bfd064a 0x217439f874b039a) (w 0x117c062802d10a2 0x1e8c01388470ef6 0x1540bb81230002 0x224c12488170b5a)) (q (w 0xa444840558026 0x9e091802700aa 0x2b8c484828916dd 0x82412740558fc2) (w 0x99c02a81af045a 0x8cc09981290092 0xb3c0d380270026 0x2b8c44b4055905e)))) (q (q (q (w 0x9c02a845f008a 0x11641780131126 0x114448826704b9 0x4c4498027004a) (w 0x99c1d64045905e 0xabc45f8745105e 0x1560098027018e 0x112031c45f15a5)) (q (w 0xc142e8404580aa 0xc940c8885d00ab 0x1c4c16887c1020e 0x44410c8ae30d0a) (w 0x211c3bd8533051a 0x42c0098893004e 0x6ac44840c58276 0x94423877b018a))) (q (q (w 0x1140098893004e 0x22443368032818b 0x211c3bd81e30432 0x138a019c0131126) (w 0xbec18283b30a9a 0x211c3bd828d1146 0x22fc34380131126 0xcc06280c7055e)) (q (w 0xce0858027008a 0x6e443d81ad0869 0x29dc2278267102e 0x20bc109877b0a66) (w 0x199c47a8d130002 0x9c4e888bf0e8a 0x9e3d180131126 0x1cb401385971121))))) (q (q (q (q (w 0x1e8c01289d11166 0x224c01987a3197a 0x144c05e40278026 0x9a445f868509d6) (w 0x211c3bd8293016a 0x1f8401380131126 0xbc440b4033905e 0x9c009889305c6)) (q (w 0x2d62358cba808b 0x136a022c0450065 0xa2417b88171626 0x1c4c0228ae30a66) (w 0x224c423877b04d2 0xcc3f080270026 0x5600a82408067 0x4c449877b0201))) (q (q (w 0x3b40d84045804e 0x13fc1ad8acd0442 0x253c11981330d86 0xafc57487a30d6e) (w 0x38c42e849b10f6 0x20bc16686d508d6 0x224c012877b008a 0xce01980270026)) (q (w 0x9a022c4a910b5 0xcc4488a0101c6 0x2f616686d48067 0x9c049c0e30125) (w 0x4e01980131126 0xe44013c2490f9d 0x2d7c29587d30eae 0x1a42019c10b0026)))) (q (q (q (w 0x44c30440c58a56 0xefc14b8325063e 0x2324367890d0a26 0x1cfc3a5874711be) (w 0x14ac54283fb0d2a 0x2ea066c1e703aa 0x1b2431380d301f6 0x236c5e48caf09ae)) (q (w 0x22fc46f8745121a 0x7540f380cd0cbe 0x4205dc3e9018a 0x222c4f740338066) (w 0x4c29c82330276 0x2d7c3f240338066 0x25ea019c0130066 0x4a062c01303be))) (q (q (w 0x23ac37f40cd96be 0x1cb423385a9123a 0x165456b88bb0e6e 0x944bd81d503ce) (w 0x33439887570fa6 0x20ca019c0330026 0x96c431410f8022 0x48e22a84348227)) (q (w 0x4ec12d889d0466 0x96c3f341298066 0x8c204881a8357 0x1bd42388a5510c6) (w 0x10d2011c52f12ee 0xf840d7c4550276 0xcc09480130046 0xb5c2e34023821e))))))) (q (q (q (q (q (q (w 0x1f9409b82330852 0x4ec09480230fce 0x96c41a40238066 0x77c14983448253) (w 0x8c094810b004a 0xcc0d580130066 0x8e00980230886 0x4c019cb5f0795)) (q (w 0x4a4000816c8253 0x314094c023021e 0xca062c25b106a 0x1ea2019c00102da) (w 0xcc06241c182da 0x4a422180130046 0x8c15e40c58026 0x1d8c12f4023818a))) (q (q (w 0x104a062c10f1042 0x4a61d284350a36 0x38c2f3882507c2 0x20d417081df021e) (w 0x35c42a422d818a 0x31441a822d02da 0x2845a740c5821e 0x17cc38380590102)) (q (w 0x4c062802280b3 0x21840718270818b 0x20f451d422d90fe 0x30c4608859049a) (w 0x77c440887f0ee6 0x7f60fe81248477 0xe94209883b0869 0x218c0fe84250ffa)))) (q (q (q (w 0x154c17d809c83fb 0x2434439843d0826 0x906149803b03be 0x5a40a780f90c09) (w 0x20241bb812f0b62 0x2d2c10382011002 0xec412088c1094e 0x100c19e832d071a)) (q (w 0x18ac07180e11416 0xec1f4866711ea 0x23345c0865f11be 0xa4c10f8a950092) (w 0x77c4cd86650bd6 0xd7c15b841681f3 0x243434b809d110e 0x9442785530186))) (q (q (w 0x2e04149803b07d2 0x29842e3409d83be 0x1164234809d1182 0x1b0c46f80f9089e) (w 0x38c51688cd0cbe 0xa4c10f866711ea 0x77c4cd86650bd6 0x2b046538998813b)) (q (w 0x227416a87fd1012 0xa4c54a8049013a 0x28b40fe88bf0d0e 0x23d407188cd0476) (w 0x266c33285eb0cce 0x314011801303be 0x52c38783be813b 0x14bc48681ff01e2))))) (q (q (q (q (w 0x196c32f88df0002 0x199c47a80e3145a 0xa1454a8039043e 0x77c4cd86650bd6) (w 0x1994466823b013a 0x8c00981df1336 0xf841164039818a 0x8c00980390466)) (q (w 0x2760ef899a8073 0xe4061c0251206 0xe6009802316be 0x15ec201844f0251) (w 0x10541a084c501f3 0x77c33388f501c6 0x27604e8665119a 0x4a41e084250ffd))) (q (q (w 0x27620a809d10c6 0xdfc497859f04fd 0x1b402381050192 0x104c17d827510b6) (w 0x4c0ef8415074a 0x4c04e82930086 0x33406180c50046 0xe600980230072)) (q (w 0x216c03688ad104d 0x4a2023c3e10952 0xe4019406d915a 0x1d2a019c0c50026) (w 0x1f4c3988901099a 0x130201cc0130eae 0x199c47a834101f2 0x2761578665119a)))) (q (q (q (w 0x1ff440482fd0711 0x14741b481248187 0x8cc2cf8947013a 0x15cc2348a0a818b) (w 0x239c30782370b62 0x129c2aa82730c26 0x5dc0c5817b018a 0x1ff44048ac10186)) (q (w 0x247447188f5119a 0xabc32f86670cca 0x8c07180390fce 0x4c01287570fa6) (w 0xcc3e880010f1e 0x31626687368073 0x1f4c01180250b2a 0xe43f287d10eae))) (q (q (w 0x251a01cc0130066 0x38c2cf8c71013a 0x1e3c29787e50466 0xcc0118443077a) (w 0x201a011c0390026 0x1cb447588bd0492 0x43c29580250b2a 0x1ddc08740338026)) (q (w 0x43a019c0330026 0x2a7408740398b12 0x20d412d809d804a 0x7e468f40338066) (w 0x33622180128193 0x21aa07cc033021e 0x79442f410582e6 0xcc22d810e824b)))))) (q (q (q (q (q (w 0x47443f4129906a 0x20e460180ba829f 0x170c2d3873f0ed6 0x222c1f4852b004a) (w 0x26d42d284ff094e 0x53c14082d10466 0x1a7408d414f8276 0x175c36485f30336)) (q (w 0x264c0ea851f0a5a 0x9bc25380fd11aa 0x44c27f834106b6 0xb4411989b50b4a) (w 0x213c440889d07d2 0x410a814f0f0a 0x53e16881328227 0x170a0b4c2811139))) (q (q (w 0x5ce235852b0d02 0x5cc440891310c5 0x5a44da811301c6 0x2f241fd86168227) (w 0xec54282ad13d6 0x1cdc48e872b11be 0x1cb44b88a5511d6 0x16240b9c52b0b2a)) (q (w 0x1a34424820282f7 0xc1436783bf052e 0x34c1fd82fb0606 0x28044f880a30e66) (w 0x213c3c280011566 0x1e140628ab28317 0x5ec440818b109e 0x2ea062c1130b12)))) (q (q (q (w 0x70429583910202 0x2ee000874f0f2e 0x44e00081730381 0x2ee06280bb0fe9) (w 0x10d42c4844f15e1 0x14ac20a85590276 0x31605d811d02d2 0x26cc39b84cd035d)) (q (w 0x3144278785082a 0x3e405d811d02d2 0x19a062c0130046 0xe3c05782870516) (w 0x1e5c1c881011036 0x14ac3d381ad0e9e 0x44a033c0010382 0x8c05d80670b12))) (q (q (w 0x19e06280f90026 0x5a40a78c7109fd 0xf8464a886a8177 0x2ec01140c580d6) (w 0x57403380cd0026 0x19e07c800100ce 0x11c4cf88ad0869 0xb6c1f0811d074a)) (q (w 0x38c43f891310c2 0x40b6825b023a 0x1b620a806c8177 0x40b6811d0176) (w 0x8c07c8067097e 0x5140b640bb8026 0x6fc07d813e8227 0xbec16082c304c6))))) (q (q (q (q (w 0x44c03a80710826 0x94412a847110c2 0x237c32d88cd121a 0x794483865f0cca) (w 0xa34009852f0002 0x3ee2c787811096 0xe94023899f0209 0x21fa023c11d0826)) (q (w 0x5b408e80bb01f6 0x8c03380f90002 0x40b6811d00da 0x8e011806701f2) (w 0x8c20982fb0705 0x5d4011c0f90176 0x1b644580a480cf 0x3c200ac3f90029))) (q (q (w 0x1e3c3cd80bb8682 0x1b629c806c81f3 0x322403688ef128d 0x3e416782330266) (w 0x4c29c80230426 0x1d142748c3880db 0x1bd43778669123a 0x206c26185ad0dd6)) (q (w 0x8c2ec8267094e 0x4c29c81e5004a 0x154c600805881f3 0x330c1a48715119a) (w 0x3c410e866508ae 0x24240528289178a 0xdac07c878f0f2e 0x4c0f2853900da)))) (q (q (q (w 0x1764477886280db 0x1b43f381c1178a 0x1b603380230026 0x13cc02785fb12c5) (w 0x128422b83490fae 0x120c30685eb01be 0x233429c89ef0422 0x192c0f289070cca)) (q (w 0x7944838665119a 0x36a07cc0130a72 0x7645d9804f03fe 0x237c29c81e5092e) (w 0x17ac3338a150cbe 0x37c4838665119a 0x120c0b381dc809f 0x1c9405f87dc81b7))) (q (q (w 0x8c18c804f0716 0x2334325865f11be 0x14e40f289070cca 0x19c07c801300ce) (w 0x10c4091404f80da 0x13c3f3814710c6 0x13e011821300da 0x1b600980bb10c1)) (q (w 0x330c22b855300b1 0xa2445880a50906 0x233429c89c303ca 0x212c48486650d9e) (w 0x37c06d40a586d6 0x21fc1f480a5097a 0x23d4466806d002a 0x197c333866511be))))))))) (q (q (q (q (q (q (q (q (w 0x1f9444e89090a72 0x8c00981e5009e 0x14ac169404f80ce 0x296009806d83be) (w 0x11ac07185470385 0x2ee01180a50e62 0x218c51489131101 0x27a05fc0230026)) (q (w 0xdac2ec84a703c2 0x1e1401187a9017e 0x23342f5865f11be 0x13c0718a710cca) (w 0x103205fc0130fce 0x206c392888107d2 0x1fc30d84dd10c6 0x8c0098a71017e))) (q (q (w 0x13c07187850fce 0x1e3a05dc04f0176 0x2943f240bf8bb2 0x13e02780bb113a) (w 0x4a052c2fb14c5 0x13c03380bb8eee 0x36c57b87e681b7 0x13a06dc04f0026)) (q (w 0x11d2027c0db019a 0x196416e8077048a 0x76c10e850b0cf6 0x5240ba40db8a5e) (w 0x23ac15782df0b82 0x3e62d688b30cf2 0x212c3c0821710c1 0x3ee06281090466)))) (q (q (q (w 0x5d2082c2cb0211 0x2f442c8341095a 0x19b4531410990fe 0x206c17d852b01f2) (w 0xbec0b240f983f6 0x1e6a089c1fb1036 0x31c427f814f11de 0x1e6a091c0bd02ea)) (q (w 0x3ec071879f1226 0x92c24d80bd0246 0x206c1668209036a 0x128442c412383f6) (w 0x126c05e81750226 0x422099c123059a 0x48c166849b01f2 0x44c239885881f3))) (q (q (w 0x2f4091813301f2 0x206c2d682cd0936 0x8cc08240f983f6 0x3e42094105836a) (w 0x1aec377859c81f3 0x340c22785c10e8a 0x10540e880af018e 0x7ec40d85ad0446)) (q (w 0x82402188610596 0x4c011804f01f2 0x8c4778174815f 0x2bc07d801310c2) (w 0x3e43d382cb0086 0x6d4027824b0026 0x8c0fd881b0412 0x16e413186028087))))) (q (q (q (q (w 0x1d1416082dd196a 0x3cc336863911ea 0x235432f8667117e 0xd044e88a4b14e6) (w 0x16b43c0884b1a0e 0x5443080250216 0x14940984015812e 0x259c2dc81bf04c6)) (q (w 0x18e43a282c105ba 0x2a4432f88bf11be 0x16b44258157004a 0x3e400a80af9036) (w 0x1cec48340159036 0x1072079c17514c6 0xb7c11e8143025a 0x2bc07940fb85ba))) (q (q (w 0x824021801510fe 0x8c07c82fb03f6 0x56209804f0026 0x10e2c482a51011) (w 0x19e009826500cd 0x7ec00a80430025 0x5620980670046 0x82408283ff0f51)) (q (w 0x220405e88630f0a 0x10e44e82cd0936 0xa7419581b30639 0x19e05e8863059a) (w 0x23c11081b90f51 0x84c13383a71036 0x126c44080bd0f0a 0x19c092889d059a)))) (q (q (q (w 0x126c44080bd10c6 0x10e021889d059a 0x19e20983270045 0x23e0218443016d) (w 0x7040628b5910c5 0x2be0da88810a76 0x10540e884990361 0x2dc24387a8816f)) (q (w 0x88c17d8589015e 0x23c10480430496 0x8c027801500ce 0x218200ac4130026) (w 0x1d32021c7e5010e 0x1e0406d404f8886 0x4c40487e51096 0x10c45638c1a811f))) (q (q (w 0x126c08b85a302da 0x8c17d8067002a 0xb9c12b87af011e 0x82404b82fb002a) (w 0x110c3d7408f8046 0x54011808f015f 0x2182047c4130026 0x19944668471008e)) (q (w 0x47407182b318ca 0x5b412b87af03ca 0x8c033808f015e 0x10d2023c0150026) (w 0x23bc456886107f2 0x1ebc6328775009e 0x110c17d825701b2 0x11c00984130f5e)))))) (q (q (q (q (q (w 0x8c00a8067011e 0x541948412802b 0x5541ae40158046 0x238c36786e30d22) (w 0x1cfc3a3874911be 0x2aec191898f114e 0x1f9c398836b08be 0x33f43e987570662)) (q (w 0x4400a84a30026 0x11e04e82e88047 0x1a1c3a286e1032d 0x212c3c088ff117e) (w 0x11c175889d0fca 0x8e00980150046 0x8a018c03100ad 0x104278404f84b6))) (q (q (w 0x7fc1ec854d03e6 0x125c180834d03f2 0x1cac36188210ec6 0x1ccc36787370ca2) (w 0x166439689711802 0x15ec412810f0b12 0x2cdc5ae83a3094a 0x25c43678301108a)) (q (w 0x16242cc872d0e66 0x13c1ab852f021e 0x1982020c0150026 0x13e0ef80e308c2) (w 0x104009810f002a 0xa40ca88fe8083 0x5402080230026 0x2a541be864880af)))) (q (q (q (w 0x60c1e8826d003a 0xc94180834d04aa 0x1a1c38a8659163a 0x76c142852f043a) (w 0x1040098057002a 0x54071813c80cf 0x106020805700ce 0x96c02bc18f0185)) (q (w 0x1043e880150046 0x19e63883868047 0x79403388770fad 0x5400987e50046) (w 0x8e020878f0fa2 0x1043e880290029 0x8e02083bd0046 0xea2020c3d30531))) (q (q (w 0x2a1401d806787f6 0x232439f88df0d22 0x1bbc52a874b123a 0x1d1c36789dd0e8a) (w 0x4a400a852b1576 0x19c156408f8026 0x1b3c02040679032 0x14ac01840418e66)) (q (w 0xfec06482308063 0x19d415782ad039a 0x68204ec025123a 0x2adc1b9848f0d32) (w 0x19b434f86dd0752 0xd0435083230d0a 0x2741e240af87a6 0x840dd409d9192))))) (q (q (q (q (w 0x1bd41bd8a3b0982 0x114422e809d0d4e 0x854124817f015e 0x23541e9884f0f0a) (w 0x11740dd40218682 0x8744bc814d0982 0x247446289710d42 0x15bc38e87130e2a)) (q (w 0xf4c46a802104f2 0x863c282150682 0x5ba04ec9b51139 0x1ba41fd82b501ca) (w 0xd0436086f5029a 0x232448e8066815f 0xd0401088d5015e 0x1e1427f809d10c6))) (q (q (w 0x8644e82d1109e 0x1bac26f88df01fd 0x28f412980fd12e6 0x23241e24067804a) (w 0x177430a8067015e 0x27340f381d507f6 0x129c1a083d311aa 0x19c04e886280cf)) (q (w 0xb4442787850042 0x261a010c89d0f52 0x1ec0e680890692 0x14243158b2500be) (w 0x9e414182971416 0x1bd443186671102 0x32c449583890d82 0x133423180e31412)))) (q (q (q (w 0x1e14010818f08c2 0x22743d482d1109e 0x23c0098023002a 0xbac09440218252) (w 0x4a400080150042 0x17e06b80ee8043 0x1c2a033c2d10ee9 0x233a03dc0e901ce)) (q (w 0x96c010408987e2 0xcc00a802100ae 0x22744da87a88043 0x192c420811110c6) (w 0x237c46686cf0076 0x14bc483865f0cca 0x4c0f2810f0002 0xce0108023002a))) (q (q (w 0x8202bc1f90591 0xae2019c033019a 0x840098b4d0812 0x82019c10f0066) (w 0xce00980330886 0x4c0f2818f0c3d 0x23e0198021002a 0x124204ec33d036d)) (q (w 0x1b4402d83e30142 0x2574087405b8be6 0x1c7c150882a8143 0x1cb446286a1067a) (w 0xe408784610b26 0x316a057c0a10a5e 0x1cb407688cf118a 0x290c2cd8a171056))))))) (q (q (q (q (q (q (w 0x28406c8189021e 0x5400980af0f2a 0x23c01980210046 0xe402085988047) (w 0x8c412810f0a5e 0x540098021011e 0x8e07680568043 0x82019ccdf0fc9)) (q (w 0x31c4009403984ae 0x36406884ca8083 0xb3c3f2405788c2 0xd4042408f8596) (w 0x21b403584fd06c6 0x454446886110fe 0x1040108319002a 0x2ab201ac01303ca))) (q (q (w 0x197c33d88df01f6 0x794156850b043a 0x1040338034810b 0xcc08a87d6806b) (w 0xe400a8013006a 0xb9c40d40338042 0x175c1028138806b 0x1c402d81f50c46)) (q (w 0x229c4c7817916fe 0x4540a98c51152e 0x204406b818908c2 0x285432f88df03ca) (w 0x199c37188f50c56 0x25c042405b888a 0x10401082fb0412 0x1e0420980130a5e)))) (q (q (q (w 0xd601080350072 0x1d5c3e9805b0025 0x10419c878f002a 0xcc01c80350042) (w 0x23343a288f88067 0x22741568665117e 0xce4019801303ca 0xcc201ac0410042)) (q (w 0x16e01080150bb2 0x1f9c26e82f71035 0x4c0f28021006a 0x1e402c40338066) (w 0x95454a8c010132 0xd1c1a485eb119a 0x3c433287150cb2 0x79448388ef043a))) (q (q (w 0x10408582890a5e 0x7201ac0330026 0xeac216823d1782 0x17ac466825504a2) (w 0x197c332865911be 0x943d48907043a 0xa24297821503ca 0xcc01c803508ee)) (q (w 0x7601081c30026 0x19640a584a301b5 0xd629781e5043a 0x202201cc2e70041) (w 0x212c00e8039006a 0x16601980130f02 0x5423289110025 0x16600e8059113a))))) (q (q (q (q (w 0x17ac24b803d0069 0x23fc32f86651712 0x14bc28580391012 0xcc00981e5004a) (w 0x311c4314035803a 0x14bc036846101c6 0x10401080150bb2 0x15a01cc01303ca)) (q (w 0x23d44668bb31802 0x111403a86670cca 0x213c3d4807704aa 0x8745b086590f0a) (w 0xa2429781e5185e 0x7402c80350072 0x33400a80130066 0xce0108175003b))) (q (q (w 0x25201ac7251101 0x8245568ab7012e 0x8201cc41305f6 0x27a01ec01d0f5e) (w 0x23d42f588cd01c2 0x199c332803f11be 0x29c41a98b650cbe 0x1bc0a8403f81c6)) (q (w 0x14b428f8259025e 0x13fc0e48a3d0a3a 0x18b44668239045e 0x1240e681e703aa) (w 0x303c15a86c10d7a 0xa744da8863146e 0x1184071884f0f0a 0xfc2ec4041859e)))) (q (q (q (w 0x199c47a8a3710c6 0x1043f381df0566 0x38c44e82e31036 0xfe585810b08c2) (w 0x12448e8a1d0471 0x218c51b83150d82 0x1e1415f88810856 0x22740c2846101c6)) (q (w 0xa7416685a50f52 0x1063d4889d030a 0x1e1403f82bf0069 0x51c43187e70f52) (w 0x4c44e80410fce 0x1ea4230801d0042 0x1e1402f4035802a 0x13c00a8013109e))) (q (q (w 0xf401f87a9006a 0x8400a80130066 0x13f465c4035803a 0x82c0b5804a807b) (w 0x1e3c16687a6807f 0x8c0934041811e 0xbec1048065045e 0x7b457240238656)) (q (w 0x26d401e8781094e 0x4bc0f68236807b 0x21843b585a5128e 0x5dc6288a0b007a) (w 0x79c01284650046 0x16b4545886d03aa 0x1cfc22988e311be 0x1bbc35d874b0c5a)))))) (q (q (q (q (q (w 0x7340078abb0e8a 0xa74071852b0e46 0x2b9420084c08047 0x1f943ab805b094e) (w 0x238c22986ef0046 0x1c8c39f874503aa 0x842d6852b1576 0x119400985b5003a)) (q (w 0x8e0718035002a 0x8c01ec2e31035 0x1e7a011c01d0042 0x14242d28cb10856) (w 0x1e3c3d3800f0f36 0xd400a80130046 0x3e01980210082 0xcc00780bb0069))) (q (q (w 0x8423b81c2801f 0x3e0078013006a 0xd400780310029 0x151c01e400f8026) (w 0x35c4ed84650a56 0x8400a80130066 0x3e0078035003a 0x1f92009c0a510fd)) (q (w 0x90c09f4015817e 0x1edc11a401d847e 0x3a010c0510326 0x136400740238972) (w 0xce268800e8063 0xd2a01ac541001d 0x8c29f403d8046 0x12e01181e88093)))) (q (q (q (w 0x3a027c1eb001d 0x2df4007405189aa 0x166598800e80af 0x350a02dc929001d) (w 0x24fc007405f8046 0x17602e800e80cb 0x3a01bc037001d 0x13dc00740679342)) (q (w 0x1be457800e80db 0x3a038c21b001d 0x21bc007407589ea 0x1fe3ac800e80f3) (w 0x3a042c7c5001d 0x1214007408f8efe 0x26629e800e812b 0x3a04fc923001d))) (q (q (w 0x25ac00740a189f6 0x236046800e814b 0x3a057c87d001d 0x7c400740b7950e) (w 0x2f619d800e8177 0x174a05fc4cf001d 0xf6c00740c38046 0x3262a8800e818b)) (q (w 0x3a066c6bf001d 0xd5400740d18e82 0x366177800e81af 0x3a017c02f001d) (w 0x4d400740db83de 0x2e005800e81c3 0x2e2073c1a9001d 0x8c06540b98046))))) (q (q (q (q (w 0x32e13e800e8047 0x3a053c0a7001d 0x50400d400f80e6 0x26407080508037) (w 0x1e9c000883280e7 0x2e005801081c3 0x734050809500e5 0x2543b6401193e2)) (q (w 0x3a657087e680e7 0x1ca04fc20f013d 0x1ce04a84ed033a 0x1d41b181c500fd) (w 0xe7402d40ef812a 0x31202dc0a1016e 0xfc07f40b7854e 0x141e986150c8a))) (q (q (w 0x18c42780230bba 0x2a145d782ad03a6 0x1b3c155803b13a2 0x1ccc46f891d11d6) (w 0x165c39587370e5a 0xfe10a8589080e 0x5d204fc4a9013d 0x231413588810542)) (q (w 0x215a078c5970e5a 0x1cb4462845f17b2 0x3e610a802281e7 0x1ea40d381f70455) (w 0x7e410682c501ee 0xdac055843900f2 0x2c2c079888101f2 0x1b0c46281cb01e2)))) (q (q (q (w 0x165c395872d11be 0xaaa01fc03f0b12 0x231401d8bd903c6 0x1cdc39688df123a) (w 0x162422f85970e56 0x3c425887e681e3 0x2c2c12b403f807e 0x19f201fc03f01e3)) (q (w 0xcf428e845f159e 0x1cb446280510066 0x78c2cb80a101b6 0x162404a8835008e) (w 0xfc01487631042 0xcf430382a28067 0x19c2f181631056 0x1e540e681d30196))) (q (q (w 0x2a1456182ad100e 0x2474462840913a2 0x1cac39b872d0c72 0xa43b188211366) (w 0x442cc404781ae 0x1624023882507a6 0x2c2c01480f50052 0x70a008c03f0066)) (q (w 0x1f7c08f40299062 0xce508806b03f2 0xa3c04d8b6707c9 0x57c55c80810c12) (w 0x21841e98941091e 0x31c31887090066 0x197400382af0ed2 0x1c4c02087a7123a)))))))) (q (q (q (q (q (w 0x1d2c0e6866d0dba 0x225c2998219197a 0x117c425878100c6 0x1e04f82150632) (w 0xce0ba80e3198d 0x1e008845f000e 0x227201fc3610ad5 0x225a003c011000e)) (q (w 0x117c019404783ae 0x117c0238011113a 0x4400387e5113a 0x21440de80c2800f) (w 0x394124881b08f6 0xfa46588cc7114e 0x1e0410a80cb10fe 0x1e9c44e845f1096))) (q (q (w 0x128c0ad40338002 0x20cc44e884b0f02 0xcc00880070fca 0xce00880071066) (w 0x74c24e86bb11c9 0x18c44b88190e8a 0x117c663819118ae 0x1e04028c2190d0a)) (q (w 0x20cc44e80331096 0xc6a019c011000e 0x214439f80c311be 0x854124881b005a) (w 0x227422f884b0f02 0x2ea451c4063804a 0x179438986770a42 0x2014006829316ee)))) (q (q (q (w 0x1f94012845f07a6 0x229c425878100c6 0x218466380e501c6 0x1c419845f0066) (w 0x1e040288011113a 0x227400388331096 0x2dc38540078022 0x25405d8083014e)) (q (w 0x1461f880c48067 0x28404c8561011d 0x206204800680c7 0x11840198c9f10fd) (w 0xa82019c0110102 0x1fc43f81cd12fa 0xcc04080e301de 0xfc40ce40998022))) (q (q (w 0x32c443f805f00e2 0x204019809900b2 0xce1b58011000e 0x17e45f86871145) (w 0x1b3c06781550415 0x228c341868911be 0x1fc002851d0c8a 0x2a145d781cd03a6)) (q (w 0x20cc17e805f055a 0x1e0410a80d704ae 0x206c01280071096 0x17a002c0110066) (w 0x96c156883305fa 0x1c03f81cd04ae 0x17e00880331036 0x1d41b183f100e5))))) (q (q (q (w 0x95c5e6883280e7 0x36448488bf0d0e 0x1c00287e500be 0x1600880331036) (w 0x14404180c10e15 0x66404a80bb0112 0x1184003806300b2 0xce008800501c6)) (q (w 0x6640388073002d 0x1c04680050066 0xee403240058022 0x1c0028095011e) (w 0x5ac1f240178142 0x15ac0e981630e12 0xab45428baf0ed2 0x237c31c88b30d9e))) (q (q (w 0x228c34186850d12 0x95c41982fd051a 0x20440d80170a3a 0x21841e9884b0f02) (w 0x1c06b8011000a 0x101451f86c0802f 0x232c0648067067a 0x38c0318059012a)) (q (w 0x44003801708c2 0x2ab404b80fa8067 0x19b431c82fb0412 0x324c32f84130af2) (w 0x11843c08a091542 0x35c10a881b01c6 0xcc0038011002e 0x67)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,532505),(2,136352931561569),(3,138555108933729),(4,92370050900013),(5,2040000),(6,1878069768519753734),(7,1044959369706315885),(8,136347562852449),(9,11438098336068072833049),(10,60755643635518282857250840),(11,1116985623166328860),(12,1261061223924047894),(13,66499000473366203498332188),(14,2170381249277916431331445308440580),(15,381132369585367956292691149721277799989254),(16,3578997151557035917329),(17,9297717526030707130408),(18,119),(19,756636626188566556),(20,869263455613059092),(21,7969822190145161552008),(22,208915598680123),(23,9187379374747045117996),(24,129757942939812),(25,1116998821802197089),(26,16980484301),(27,136902352339046),(28,7140175761643994804123479595696132),(29,2539527),(30,1459208065542299652),(31,1657429123725393968),(32,869296440961466392),(33,74960780270407203768475673),(34,1076448831896076384),(35,68725651120169),(36,13429788191944845393964),(37,10773096719422698307588),(38,53330676391965),(39,11342749859),(41,299614134046263756978294849542),(42,500913590166341366896403417463975120666630),(43,1139538262496673955),(44,1139547061073166456),(45,66195477818446525848764518),(46,8560158546095726796933),(48,65289410679057909309022236),(51,107763482263654),(54,16712015974),(55,1121513968382574694),(57,986406529384382566),(58,15638012006),(59,1351122222429052957),(60,108862993907814),(61,9150314727822211350556),(62,918811848412078109),(63,129755862302822),(66,139103791849574),(67,328787514561372185),(68,986406529384235110),(69,187472571211782),(72,990902429208543260),(73,8389402653),(74,1859686),(78,186930197921879),(79,11745435750),(80,15637749862),(81,544971843158130694),(82,1121506271666962534),(84,14027391117),(85,14362935495),(87,16711688361),(89,60755016410204726159802464),(90,8388845593),(92,37782473935092627437486086),(93,124258304204933),(94,139104932274278),(95,1062977070575616020),(98,14094319718),(101,968384432145899622),(102,16711360614),(104,136900472782944),(106,16711630906),(107,139099563147308),(108,16980484140),(110,1531274455739998213),(112,136352327991416),(115,1878128596351762524),(116,1134999473396588589),(117,70125667436400930001584260),(120,16980123769),(122,12886278208),(124,9297920189664481558600),(128,68723839049734),(129,517290348698313165346608335559787607719960),(131,4611983291741083377670),(134,120407396073604),(140,563016478304313350),(141,812168457568843949980946464772),(155,139103052759068),(157,88520954478620),(172,1121514518809747558),(174,1134990673343520792),(178,4612118411824532512793),(179,20804526111),(184,990912328639176863),(186,12952371228),(192,93700311327315689047113824),(195,864796144299262113),(198,3578997151558378266649),(200,175926222905389),(207,95668316930076),(209,106114751733918),(210,106114550341728),(213,756672910072283164),(217,106113677860960),(221,2008181402939800806741027747577860),(224,83571205996568),(232,64986551989824697419333728),(241,563016478304346118),(253,12953575611),(260,12953575568),(265,106113677393948),(268,1878069768519786502),(275,65288230010875998232322135),(276,455615435660289574526656888980),(292,12549718044),(293,12953575583),(295,623980117481228583114040410157),(299,16980123676),(301,16978903068),(304,6937118934695805742332220835545175),(317,1540295949585768470),(323,121510732496924),(325,121509792972828),(328,22818259011),(330,66498926884554889736880224),(335,19948973277232295430979588),(349,1477288985042165768),(365,103),(374,139104865157185),(412,136902151053414),(435,53331213426717),(450,66523205107717),(457,1540348728224276502),(466,238),(483,114912656949392),(485,138551351246972),(490,27984691220),(495,114912723607648),(496,119310501748832),(498,1648378493627318318),(516,16980074524),(521,190),(524,119311173222599),(529,1463728159052103746),(530,139103053766752),(537,67078128894019),(538,120960775880800),(541,977398780306587745),(548,10330613552982870097937),(557,864759856052568109),(567,120960239009888),(581,1391665617010106388),(582,1477240606329217032),(596,16040452198),(597,68727664386089),(617,1769972933713297474),(622,1581243),(649,21475369007),(650,436896995026870292),(666,60755311598652749063069798),(675,563009333223710740),(697,262470491963644309505084358662),(759,3547417),(763,3318025),(768,7707625161601091249870353375412230),(789,3514653),(796,3383611),(813,3481901),(831,7969822190145161560087),(838,545000430460338208),(850,3514697),(853,22065331362853739311546377),(857,1391672765245423664),(861,3449173),(865,3383639),(866,545000430460313632),(871,3481969),(877,29016544167688114276597769),(914,136903627710566),(919,139104060285024),(938,136354073247864),(942,544971843158106118),(983,16980123692),(1031,136904768675936),(1037,12483231802),(1048,68725651234836),(1060,237708969987889299084955287558),(1064,68725651234852),(1069,95668317397088),(1105,175926223028269),(1107,753683),(1117,563017031751745644),(1120,136902687375456),(1121,105565935583377),(1122,3416405),(1124,3547457),(1133,25502392411),(1135,3383607),(1141,3416445),(1146,3514709),(1156,20669898793),(1166,3547445),(1204,186922815750164),(1239,8560118009301034098824),(1256,2523161),(1272,991268),(1278,20804714503),(1280,991252),(1284,2523165),(1292,1396180759630700585),(1298,10330613570576129957913),(1303,175926222856224),(1317,4160954390),(1358,8121139229),(1360,6174687252),(1365,12101501001654193168409),(1366,20804255782),(1369,25233924183),(1374,14351864145614343290884),(1378,563017031751745628),(1392,8120541225),(1401,216195324652584980),(1409,14631403706),(1413,991261),(1414,991257),(1431,2695449),(1440,35738289020969),(1471,186923487027220),(1502,8121139225),(1508,25502392397),(1537,15237573619715274326075),(1540,1657385140911210513),(1544,10330361346456203501573),(1576,10478187500625012670484),(1580,990912328639078547),(1607,6510272537),(1609,3416084),(1623,25502392427),(1624,6510272541),(1630,8389402649),(1635,8389361684),(1666,66524816064553),(1667,136349643374613),(1685,169327810912276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478455 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x5c019804d1065 0x5e008800701ae 0x20cc17e8b4104b5 0x1c204881b04ae) (w 0xce00880170fca 0x1aac0b3817d0921 0x19b432486dd044a 0xa2457983d5114e)) (q (w 0xd9c41987af03ae 0x1f94019846101c6 0x1443083d3002e 0x1600380111096) (w 0x184075804f0a69 0xb2c1f0806b0056 0x78a003c2130142 0x4658687970e9e))) (q (q (w 0xdac00380f902ea 0x5743ca4007800a 0xae1248017961a 0x48408180ed0725) (w 0x1b0c46488eb0d9e 0x1cdc3968733018e 0x42c2cb8a010e56 0xc14424803e8067)) (q (w 0x41c0c8832505f6 0xfe10c86850e26 0x162422d819f0065 0x1ac06582490046) (w 0xdac10a802b07c2 0x2e43c9402b813e 0x2c343ca87970e9e 0xab2028c3cb009b)))) (q (q (q (w 0x34c601891d0376 0x1cdc22b846701ca 0x2acc5628a010e56 0x201c41585ad07d2) (w 0x2e4409405f8ec6 0x982030c773107e 0x1cac03c80c70d86 0x18455982271402)) (q (w 0x116a02fc21500be 0x32c011805f0066 0xac02883e100d6 0xdac04f819f000e) (w 0x1e10a8589000a 0x5d40088bbd0381 0x93a008c0050b12 0xb1417d80ed0452))) (q (q (w 0x2ac03c81f90582 0x247415780c703a2 0x1664395873711be 0x137400882cb02ea) (w 0x27c0cf80070b12 0x9240264011800a 0x4400280170796 0x15cc1f28c08802f)) (q (w 0x134c18287070c02 0x18fa011ccaf0146 0xcb4025811b0bee 0x8a001c32f0006) (w 0x2f2446d80030a26 0x23ac35286cf13fa 0x27c407288df1192 0x1cdc39687350e66))))) (q (q (q (q (w 0x22ea001ca010e56 0x3e40385ad001e 0x1dac40688390171 0xac00185988057) (w 0x162404a8249001e 0xe08580a1042a 0x20d43ae82491039 0xe0018785109e)) (q (w 0x14cc3b58839007d 0x154451400f851a 0x232436789fd0322 0x1cac39b873311be) (w 0x14cc00785990d8a 0xc2007c45b051a 0x147435288490576 0x73418183050db6))) (q (q (w 0x27c405180530e6a 0x218c14685990d8a 0x3c3c2884f106a 0x4400b810b0006) (w 0x162400280a1000e 0x1e07283848007 0x78a007c2130869 0x3a457087d30eae)) (q (w 0x5e00181750023 0x1f4c3ab80b9004d 0xa4408c40278fa2 0x9ea015c72d118a) (w 0x280441f80c70cfe 0x1cac361872d001a 0xac09d83e10b2a 0x237c03a80950302)))) (q (q (q (w 0x237c01d85950e56 0x162401385950e56 0x73428e807e804f 0x1f9c14989f100a6) (w 0x9c3c2884f106a 0x2f2446d8022804f 0x1f443e987d70a26 0x1b6c42483748047)) (q (w 0xc14197832d1072 0x34140068a2f0a26 0xec01180f50002 0x232447586a50d9e) (w 0x1cb439a873311be 0x16242ca872b0e6e 0x1c0c2878048801b 0x1b3c55e856d091a))) (q (q (w 0x34c36d88490d4a 0x1ccc0e78303060a 0x1c34680530e6a 0x16544f880a31402) (w 0x218c3f380010526 0x343c2884f106a 0xb540088589004e 0x2c2c0028003002e)) (q (w 0x1e02780568007 0x2ec03e80690165 0xfd462c80c4801b 0x1094193805d021a) (w 0x68c00680071606 0x1374209824b0412 0x28404f8085034a 0x1e12b87af012a)))))) (q (q (q (q (q (w 0xa006c0350e5d 0x2a74204401181e2 0x13c03340178b12 0xf1c05d8381021a) (w 0x5c4237843507ea 0x230c0c38b03084a 0x27c00b8413062e 0xbb2011c00d012a)) (q (w 0x2c2c09b80f50122 0x1400180110046 0xbb409d846e804f 0x2c2c002813701ea) (w 0x104c4618027078e 0x340088023002e 0xe92001c0050006 0x462128435008a))) (q (q (w 0x37200bc28b0ea9 0x4ac14f844d089e 0xb7c4308263037e 0x23d40448aad05ba) (w 0x3b41f888df0c72 0x292c43f865f0cce 0x25c2d6816513a2 0xbec0fd82091036)) (q (w 0xc002884b0826 0x8241ef87548047 0x11bc00280030826 0x14cc2a3844f004f) (w 0x84c26e881b02ea 0x1e9c0118d07000a 0xc3d380b50006 0xae14384348047)))) (q (q (q (w 0xac0018017001d 0x8c00281b307c2 0x16c03d801a801f 0xc05082cb135e) (w 0x104c10480ad0162 0x140d9828708de 0xa2435989088037 0x1f940ba85330057)) (q (w 0x15341e680a90036 0x6cc14383a508de 0xc00780050046 0x6cc0028026801f) (w 0x5c0078023000a 0x3e0028003001e 0x3c071846b0051 0x402007c003113a))) (q (q (w 0xa3401f40178f02 0x2e440d82490a66 0x444e884b0f02 0x14001800f1066) (w 0x22740078833002e 0x4ec14a40018006 0xbb402c88c30022 0x10242e388330826)) (q (w 0x34001813704ae 0x104a007c0050002 0x1d5446f80730026 0x1c50480430cbe) (w 0x343d380e10f5e 0xc00780050002 0x1c01587e48023 0x171c06c851d0006))))) (q (q (q (q (w 0x216c23783cd0a9a 0x109400883a50952 0x2822003c0050002 0x1c419828d0d66) (w 0x12a442d846f079a 0xe9428e80d90a9a 0x1400084250b8e 0x1d540088003001e)) (q (w 0x14000800d0006 0xe22f88308003 0x1e7c35d809d006d 0x214465e8745039a) (w 0x16000845f005a 0xac419e81cd006d 0x37c045848b12d2 0x143c287a91102))) (q (q (w 0x4392824901aa 0x32f40238014800b 0x4005859108be 0x37c0eb8514800f) (w 0x1c3d487e71102 0x2c19c8725000a 0x1b7401c40058002 0x39407380410cda)) (q (w 0xc21980d301be 0x942c8845f0b5a 0x1b426e80d50b42 0x286400f40038002) (w 0x1a7435388df0bde 0x6ac06f8aab0042 0x1e1442787a910c6 0xd6420380250006)))) (q (q (q (w 0xce405284dd01aa 0x1b42cf80050876 0x102003c0010016 0x164465e85ad0956) (w 0x6343f3400d8016 0x1c00687a910c6 0x2941ac84dd01aa 0x1b42d08339000a)) (q (w 0x2002c0010016 0xce40684007819a 0x2c0038005001b 0x24c46040058002) (w 0xf9c0ac400f8002 0x1ea46478aa11102 0x38c4608461001e 0x3e0008005000e))) (q (q (w 0xbc0378003101d 0x2892001c00100da 0x218c3f38aab165e 0xd6440780030f52) (w 0x1b401780a500de 0x3c0038001000a 0x21c19c87e68007 0x118466387a910c6)) (q (w 0x3c001800501c6 0x40068001000e 0xf400e84228007 0x4001800a800b) (w 0x1e658879e8007 0x12006cc8f0fb9 0x2dfc03b825102c2 0x196c6288291080a))))))) (q (q (q (w 0x199c332862b11ea 0xa2469584491822 0x62400c800d03ae 0x19b430c803b000e) (w 0x2fc64988a70a3a 0x95c39280e308c2 0x34405e809506d6 0x1b400187af015e)) (q (w 0x95c00140058002 0x71c17382a8800f 0x101419e80370012 0x1184157866711ea) (w 0x1064062800701c6 0x3443d78005014a 0xc03680af0b3e 0xb6c000800b0002))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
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
  intro h26 h27 h28 h30 h42 h44 h52 h56 h58 h63 h64 h94 h111 h117 h120 h122 h123 h125 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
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
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4014,(R u1 Z6 1),(R u1 Z6 1)⟩,Z924,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3382⟩,⟨⟨(R u7 Z305 7),Z4145,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u56 Z1189 56),Z2389,Z3613⟩,⟨Z520,Z1556,Z2683,Z3805⟩,⟨Z765,Z1855,(R u121 Z2943 121),Z3933⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4065,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z994 u28 28) u52 52),(R (R Z2221 u111 111) u123 123),Z3439⟩,⟨⟨(R u7 Z341 7),(R Z4167 u63 63),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1225,(R (R Z2486 u111 111) u128 128),Z3654⟩,⟨Z594,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u56 Z2755 56),Z3835⟩,⟨Z790,Z1905,(R (R (R Z3100 u122 122) u123 123) u128 128),Z3953⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4088,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1028,(R u37 Z2285 37),Z3500⟩,⟨(R u65 Z427 65),(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R Z2562 u52 52) u58 58),Z3715⟩,⟨Z632,(R u42 Z1726 42),Z2796,Z3874⟩,⟨(R u1 Z830 1),(R u37 (R u7 Z1971 7) 37),(R (R Z3183 u30 30) u58 58),Z3973⟩⟩,⟨⟨⟨Z182,Z4111,Z182,Z182⟩,(R u7 Z1139 7),(R u42 Z2342 42),Z3564⟩,⟨(R u42 Z458 42),(R (R Z1472 u25 25) u30 30),(R Z2615 u52 52),Z3761⟩,⟨(R u7 Z716 7),Z1791,(R u56 Z2869 56),Z3908⟩,⟨Z880,Z2055,Z3325,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4051,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z935 27),Z2187,Z3388⟩,⟨⟨(R u7 Z316 7),Z4150,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u56 Z1195 56),Z2437,Z3617⟩,⟨(R Z545 u91 91),(R u27 Z1565 27),Z2693,Z3821⟩,⟨Z771,Z1868,(R u57 (R u27 Z3003 27) 57),(R Z3937 u63 63)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4069,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1002,Z2256,Z3449⟩,⟨(R u71 Z364 71),(R (R Z1282 u90 90) u91 91),(R u57 Z2493 57),Z3661⟩,⟨Z598,(R u94 Z1635 94),Z2762,Z3854⟩,⟨Z797,(R u37 Z1911 37),(R u57 Z3110 57),Z3958⟩⟩,⟨⟨⟨Z141,Z4092,Z141,Z141⟩,(R Z1044 u5 5),(R u37 Z2296 37),Z3509⟩,⟨Z441,(R u27 (R Z1367 u25 25) 27),(R (R Z2567 u52 52) u58 58),Z3721⟩,⟨Z659,(R u42 Z1732 42),(R (R Z2802 u117 117) u120 120),Z3878⟩,⟨(R u65 Z849 65),(R u101 (R u71 Z1997 71) 101),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),Z3978⟩⟩,⟨⟨⟨Z186,Z4118,Z186,Z186⟩,(R u7 Z1146 7),(R u42 Z2347 42),Z3570⟩,⟨Z477,(R u94 Z1534 94),Z2626,Z3774⟩,⟨(R u7 Z723 7),Z1817,(R u56 (R Z2882 u52 52) 56),Z3914⟩,⟨Z887,(R u57 (R u42 Z2067 42) 57),Z3333,(R Z3998 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4055,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z964 u91 91),(R Z2193 u44 44),Z3424⟩,⟨⟨(R u71 Z321 71),Z4155,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1199,(R Z2457 u44 44),Z3632⟩,⟨Z551,Z1589,(R u37 Z2706 37),Z3826⟩,⟨Z775,(R u37 Z1879 37),Z3052,Z3941⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4074,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1018,Z2266,Z3471⟩,⟨(R u71 Z370 71),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z2511,Z3668⟩,⟨Z609,(R u37 (R u1 Z1677 1) 37),(R u56 Z2767 56),Z3861⟩,⟨Z802,(R u101 Z1932 101),(R u57 Z3124 57),Z3964⟩⟩,⟨⟨⟨Z159,Z4100,Z159,Z159⟩,(R Z1098 u30 30),(R u42 Z2330 42),Z3515⟩,⟨(R u42 Z447 42),Z1440,(R Z2589 u122 122),Z3752⟩,⟨(R Z677 u30 30),Z1754,(R u56 Z2810 56),Z3896⟩,⟨Z868,(R u56 Z2025 56),(R (R (R Z3263 u111 111) u123 123) u125 125),Z3984⟩⟩,⟨⟨⟨Z261,Z4128,Z261,Z261⟩,(R u71 Z1167 71),Z2359,Z3577⟩,⟨Z497,(R u94 Z1541 94),(R Z2644 u123 123),Z3780⟩,⟨(R u71 Z745 71),Z1831,(R u57 Z2919 57),Z3920⟩,⟨Z906,(R u121 Z2102 121),Z3351,Z4004⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4060,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z973,Z2198,Z3433⟩,⟨⟨(R u7 Z335 7),Z4160,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1209,(R (R Z2461 u44 44) u64 64),Z3645⟩,⟨(R (R Z572 u28 28) u44 44),Z1606,(R u37 Z2719 37),Z3830⟩,⟨Z779,(R u37 Z1885 37),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4079,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1022,(R Z2270 u106 106),Z3488⟩,⟨(R u1 Z398 1),(R u27 Z1359 27),Z2541,Z3708⟩,⟨(R Z625 u5 5),(R u101 (R u65 Z1703 65) 101),Z2771,Z3866⟩,⟨(R u1 Z814 1),(R u101 Z1936 101),(R (R Z3179 u58 58) u64 64),Z3968⟩⟩,⟨⟨⟨Z163,Z4106,Z163,Z163⟩,Z1125,(R u42 Z2336 42),Z3530⟩,⟨(R u42 Z453 42),Z1461,(R Z2593 u122 122),Z3757⟩,⟨(R u7 Z707 7),Z1765,(R (R Z2855 u117 117) u120 120),Z3900⟩,⟨Z876,(R u56 Z2031 56),Z3321,Z3988⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4140,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1182,Z2371,Z3591⟩,⟨Z506,(R u94 (R Z1551 u90 90) 94),Z2676,Z3786⟩,⟨Z759,(R (R Z1843 u44 44) u52 52),(R u57 Z2924 57),Z3926⟩,⟨Z917,(R u42 Z2126 42),Z3359,Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4015,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u27 Z926 27),(R (R u42 Z2142 42) u58 58),Z3384⟩,⟨⟨(R u7 Z306 7),(R Z4146 u63 63),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u56 Z1191 56),(R Z2406 u63 63),Z3614⟩,⟨Z523,(R u27 Z1558 27),Z2687,Z3810⟩,⟨Z768,Z1861,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3934⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4066,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z995 u28 28) u52 52),(R (R Z2222 u111 111) u123 123),Z3443⟩,⟨(R u7 Z342 7),(R Z1230 u120 120),(R Z2487 u128 128),Z3656⟩,⟨Z595,(R (R Z1631 u28 28) u64 64),(R u56 Z2757 56),Z3839⟩,⟨Z791,(R u37 Z1906 37),(R (R (R Z3101 u122 122) u123 123) u128 128),Z3954⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4089,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1030,(R u37 Z2287 37),Z3501⟩,⟨(R u65 Z430 65),(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R Z2563 u52 52) u58 58),Z3716⟩,⟨Z635,(R u42 Z1727 42),Z2797,Z3875⟩,⟨(R Z833 u25 25),(R u37 (R u7 Z1973 7) 37),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3974⟩⟩,⟨⟨⟨Z183,Z4112,Z183,Z183⟩,(R u7 Z1141 7),Z2343,Z3566⟩,⟨(R u42 (R u26 Z459 26) 42),(R u94 Z1528 94),(R Z2616 u52 52),Z3762⟩,⟨(R u7 Z719 7),Z1799,(R u56 Z2875 56),Z3909⟩,⟨(R u26 Z881 26),(R Z2060 u120 120),Z3327,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4052,(R u65 Z22 65),(R u65 Z22 65)⟩,Z940,Z2188,Z3390⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4151,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1196,Z2439,Z3618⟩,⟨Z546,(R Z1577 u63 63),(R Z2696 u120 120),Z3823⟩,⟨Z772,Z1869,(R u57 Z3013 57),(R Z3938 u63 63)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4071,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1004,Z2257,Z3456⟩,⟨(R u71 Z366 71),(R (R (R u26 (R Z1309 u25 25) 26) u28 28) u30 30),(R u57 Z2497 57),Z3663⟩,⟨Z599,(R Z1657 u128 128),(R u56 Z2764 56),Z3858⟩,⟨Z799,(R u37 Z1912 37),(R u57 Z3111 57),(R Z3959 u63 63)⟩⟩,⟨⟨⟨Z155,Z4097,Z155,Z155⟩,(R Z1046 u5 5),Z2299,Z3510⟩,⟨(R u26 Z443 26),Z1437,Z2573,Z3722⟩,⟨Z661,Z1735,(R (R Z2803 u117 117) u120 120),Z3879⟩,⟨(R u65 Z851 65),(R u101 (R u71 Z2000 71) 101),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z3979 u63 63)⟩⟩,⟨⟨⟨Z187,Z4120,Z187,Z187⟩,(R u7 Z1148 7),(R u42 Z2348 42),Z3572⟩,⟨(R (R Z491 u90 90) u106 106),(R u94 Z1535 94),Z2639,Z3775⟩,⟨(R u7 Z725 7),Z1818,(R (R u56 Z2883 56) u64 64),Z3915⟩,⟨Z894,(R u57 (R u42 Z2070 42) 57),Z3335,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4057,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z969 u91 91),(R Z2194 u44 44),Z3425⟩,⟨⟨(R u71 Z328 71),Z4156,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u56 Z1200 56),(R (R Z2458 u44 44) u64 64),Z3633⟩,⟨(R (R Z569 u28 28) u44 44),Z1594,(R u37 Z2710 37),Z3827⟩,⟨Z776,(R u37 Z1880 37),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),Z3944⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4076,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1019,Z2267,Z3472⟩,⟨Z386,(R (R (R u26 (R Z1313 u25 25) 26) u30 30) u58 58),(R u121 Z2516 121),Z3670⟩,⟨Z615,(R u37 (R u1 Z1678 1) 37),(R u56 Z2768 56),Z3862⟩,⟨Z803,(R u101 Z1933 101),(R Z3129 u63 63),Z3965⟩⟩,⟨⟨⟨Z160,(R Z4101 u63 63),Z160,Z160⟩,(R Z1100 u30 30),Z2332,Z3519⟩,⟨(R u42 (R u26 Z450 26) 42),(R (R Z1441 u90 90) u91 91),Z2590,Z3753⟩,⟨(R Z678 u30 30),Z1757,(R u56 Z2813 56),Z3897⟩,⟨(R u26 Z869 26),(R u56 Z2028 56),Z3317,Z3985⟩⟩,⟨⟨⟨Z263,Z4129,Z263,Z263⟩,(R u71 Z1174 71),Z2365,Z3578⟩,⟨(R u27 Z499 27),(R u94 Z1542 94),(R Z2645 u123 123),Z3782⟩,⟨(R u71 Z748 71),(R (R Z1839 u44 44) u52 52),(R u57 Z2920 57),Z3923⟩,⟨Z909,(R u121 Z2106 121),Z3352,Z4005⟩⟩⟩,⟨⟨⟨⟨Z35,Z4062,Z35,Z35⟩,Z976,(R (R Z2217 u111 111) u123 123),Z3434⟩,⟨⟨(R u7 Z336 7),(R Z4161 u63 63),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1213,(R (R Z2482 u111 111) u128 128),Z3651⟩,⟨Z578,Z1614,Z2722,Z3831⟩,⟨Z780,(R u37 (R Z1888 u5 5) 37),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3948⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4080,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1023,(R Z2271 u106 106),Z3489⟩,⟨(R Z410 u25 25),(R u27 Z1360 27),Z2547,Z3710⟩,⟨Z626,(R u101 (R u65 Z1704 65) 101),Z2772,Z3868⟩,⟨(R u1 Z817 1),(R u101 Z1937 101),(R (R (R Z3180 u30 30) u58 58) u64 64),Z3969⟩⟩,⟨⟨⟨Z164,Z4107,Z164,Z164⟩,(R u7 Z1132 7),Z2339,Z3531⟩,⟨(R u26 Z454 26),(R (R Z1468 u25 25) u30 30),Z2594,Z3758⟩,⟨(R u7 Z710 7),Z1773,(R (R Z2856 u117 117) u120 120),Z3901⟩,⟨Z877,Z2033,Z3322,Z3989⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4141,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1184,Z2375,Z3593⟩,⟨(R u27 Z509 27),Z1553,Z2677,Z3789⟩,⟨Z761,(R (R Z1844 u44 44) u52 52),(R u57 Z2926 57),Z3927⟩,⟨(R u27 Z919 27),(R u42 Z2135 42),Z3372,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4016 u63 63),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u27 Z928 27),(R (R (R u42 Z2143 42) u44 44) u58 58),Z3385⟩,⟨⟨(R u7 Z314 7),Z4147,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1193,(R Z2408 u63 63),Z3615⟩,⟨Z526,(R u27 Z1559 27),Z2688,Z3811⟩,⟨Z769,Z1866,(R u57 Z3001 57),Z3935⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4067,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z996 u28 28) u52 52),Z2254,Z3445⟩,⟨(R u7 Z343 7),(R Z1234 u120 120),Z2488,Z3658⟩,⟨Z596,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2758,Z3840⟩,⟨Z794,(R u37 Z1908 37),(R (R Z3103 u123 123) u128 128),Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4090,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1032,(R u37 Z2290 37),Z3505⟩,⟨Z436,(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R Z2565 u52 52) u58 58),Z3718⟩,⟨Z652,Z1728,Z2798,Z3876⟩,⟨(R u65 Z840 65),(R u37 (R u7 Z1974 7) 37),(R u94 Z3204 94),Z3975⟩⟩,⟨⟨⟨Z184,(R Z4113 u63 63),Z184,Z184⟩,(R u7 Z1143 7),Z2345,Z3568⟩,⟨(R u42 (R u26 Z460 26) 42),(R u94 Z1529 94),(R Z2618 u52 52),Z3763⟩,⟨(R u7 Z720 7),Z1813,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3910⟩,⟨(R u26 Z882 26),(R Z2061 u120 120),Z3328,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4053,(R u65 Z23 65),(R u65 Z23 65)⟩,Z947,Z2189,Z3401⟩,⟨⟨(R u71 Z319 71),(R Z4152 u63 63),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u56 Z1197 56),Z2450,Z3619⟩,⟨Z547,Z1583,(R Z2698 u120 120),Z3824⟩,⟨Z773,Z1870,(R u57 (R u27 Z3014 27) 57),Z3939⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4072,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1015,Z2258,Z3458⟩,⟨(R u71 Z367 71),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R u57 Z2499 57),Z3665⟩,⟨Z602,(R u37 (R u1 Z1666 1) 37),(R u56 Z2765 56),Z3859⟩,⟨Z800,(R u37 Z1913 37),(R u57 Z3112 57),Z3960⟩⟩,⟨⟨⟨Z157,Z4098,Z157,Z157⟩,(R Z1049 u5 5),(R (R Z2325 u111 111) u125 125),Z3512⟩,⟨(R u42 Z444 42),Z1438,Z2579,Z3724⟩,⟨Z667,Z1750,Z2806,Z3881⟩,⟨Z864,Z2011,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),Z3980⟩⟩,⟨⟨⟨Z189,Z4126,Z189,Z189⟩,(R u7 Z1149 7),Z2349,Z3574⟩,⟨Z493,(R u94 Z1536 94),(R Z2641 u123 123),Z3776⟩,⟨(R u71 Z739 71),Z1822,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3916⟩,⟨Z902,(R u57 (R u42 Z2074 42) 57),Z3337,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4058,(R u65 Z32 65),(R u65 Z32 65)⟩,Z970,(R Z2195 u44 44),Z3427⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4157 u63 63),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u56 Z1201 56),(R Z2459 u64 64),Z3635⟩,⟨(R (R Z570 u28 28) u44 44),Z1595,(R u37 Z2712 37),Z3828⟩,⟨Z777,(R u37 Z1882 37),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z3945⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4077,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1020,Z2268,Z3475⟩,⟨(R u1 Z389 1),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u121 Z2523 121),Z3696⟩,⟨(R Z621 u5 5),(R u101 (R u65 Z1692 65) 101),(R u56 Z2769 56),Z3863⟩,⟨Z804,(R u101 Z1934 101),Z3158,Z3966⟩⟩,⟨⟨⟨Z161,(R Z4102 u63 63),Z161,Z161⟩,(R Z1102 u30 30),Z2333,Z3521⟩,⟨Z451,(R (R Z1442 u90 90) u91 91),(R Z2591 u122 122),Z3754⟩,⟨(R u94 Z697 94),(R Z1760 u106 106),(R Z2832 u63 63),Z3898⟩,⟨(R u26 Z873 26),Z2029,Z3318,Z3986⟩⟩,⟨⟨⟨Z264,(R Z4130 u63 63),Z264,Z264⟩,(R u71 Z1175 71),Z2369,Z3579⟩,⟨Z500,(R u94 Z1546 94),(R Z2646 u123 123),Z3783⟩,⟨(R Z754 u111 111),(R Z1841 u52 52),(R u57 Z2921 57),Z3924⟩,⟨(R Z911 u90 90),(R u121 Z2109 121),Z3353,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4063,(R u1 Z36 1),(R u1 Z36 1)⟩,Z982,(R (R Z2219 u111 111) u123 123),Z3436⟩,⟨⟨(R u7 Z339 7),Z4165,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1219,(R (R Z2484 u111 111) u128 128),Z3652⟩,⟨Z581,(R (R Z1627 u28 28) u30 30),Z2753,Z3832⟩,⟨Z782,(R u101 Z1898 101),Z3098,Z3949⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4083,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1025,Z2276,Z3491⟩,⟨(R u65 Z415 65),(R u27 Z1361 27),Z2548,Z3712⟩,⟨Z628,Z1712,Z2773,Z3872⟩,⟨(R u1 Z821 1),(R u101 Z1939 101),(R (R (R Z3181 u30 30) u58 58) u64 64),Z3970⟩⟩,⟨⟨⟨Z179,Z4108,Z179,Z179⟩,(R u7 Z1135 7),(R u42 Z2340 42),Z3534⟩,⟨(R u42 Z455 42),(R (R Z1469 u25 25) u30 30),Z2611,Z3759⟩,⟨(R u7 Z713 7),Z1787,(R u56 Z2862 56),Z3902⟩,⟨(R u26 Z878 26),Z2048,Z3323,Z3991⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4142,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u56 Z1186 56),(R Z2380 u106 106),Z3596⟩,⟨(R u27 Z512 27),(R u27 Z1554 27),Z2681,Z3792⟩,⟨Z762,Z1846,(R (R u57 (R Z2929 u25 25) 57) u58 58),Z3928⟩,⟨Z921,(R (R (R u42 Z2138 42) u44 44) u58 58),Z3373,Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4050,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z932 27),Z2170,Z3386⟩,⟨⟨(R u7 Z315 7),Z4148,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1194,Z2435,Z3616⟩,⟨(R Z540 u91 91),(R u27 Z1564 27),Z2689,Z3820⟩,⟨Z770,Z1867,(R u57 Z3002 57),Z3936⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4068,(R u1 Z43 1),(R u1 Z43 1)⟩,Z998,Z2255,Z3446⟩,⟨(R u7 Z344 7),(R u121 Z1280 121),(R u57 Z2490 57),Z3660⟩,⟨Z597,(R u94 Z1633 94),Z2760,Z3841⟩,⟨Z796,(R u37 Z1910 37),(R (R Z3104 u122 122) u128 128),Z3957⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4091,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1038,(R u37 Z2291 37),Z3508⟩,⟨Z440,(R (R u27 Z1366 27) u28 28),(R Z2566 u58 58),Z3719⟩,⟨Z654,(R u42 Z1729 42),Z2799,Z3877⟩,⟨(R u65 Z845 65),(R u101 (R u71 Z1988 71) 101),(R (R (R Z3205 u122 122) u125 125) u128 128),Z3977⟩⟩,⟨⟨⟨Z185,Z4116,Z185,Z185⟩,(R u7 Z1145 7),(R u42 Z2346 42),Z3569⟩,⟨Z467,(R u94 Z1530 94),(R Z2619 u52 52),Z3764⟩,⟨(R u7 Z722 7),Z1814,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3913⟩,⟨(R u26 Z884 26),Z2064,Z3331,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4054,(R u65 Z25 65),(R u65 Z25 65)⟩,Z950,(R Z2191 u44 44),Z3408⟩,⟨⟨(R u71 Z320 71),Z4153,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u56 Z1198 56),(R (R Z2456 u44 44) u64 64),Z3620⟩,⟨Z548,Z1588,(R u37 Z2703 37),Z3825⟩,⟨Z774,(R u37 Z1873 37),(R u57 (R u27 Z3015 27) 57),Z3940⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4073,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1017,Z2259,Z3469⟩,⟨(R u71 Z369 71),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R u57 Z2503 57),Z3666⟩,⟨Z605,(R u37 (R u1 Z1672 1) 37),(R u56 Z2766 56),Z3860⟩,⟨Z801,(R u37 Z1914 37),(R u57 Z3123 57),Z3961⟩⟩,⟨⟨⟨Z158,Z4099,Z158,Z158⟩,Z1076,Z2329,Z3514⟩,⟨(R u26 Z446 26),Z1439,(R Z2588 u122 122),Z3733⟩,⟨(R Z675 u30 30),Z1751,(R u56 Z2807 56),Z3895⟩,⟨(R u26 Z866 26),(R u56 Z2023 56),(R (R (R Z3262 u111 111) u123 123) u128 128),Z3983⟩⟩,⟨⟨⟨Z247,Z4127,Z247,Z247⟩,(R u71 Z1161 71),Z2358,Z3575⟩,⟨(R u27 Z496 27),(R u94 Z1540 94),(R Z2642 u123 123),Z3778⟩,⟨(R u71 Z742 71),Z1825,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3919⟩,⟨Z903,(R u57 Z2076 57),Z3339,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4059,(R u65 Z33 65),(R u65 Z33 65)⟩,Z971,Z2196,Z3432⟩,⟨⟨Z334,Z4159,Z334,Z334⟩,(R u56 Z1202 56),(R (R Z2460 u44 44) u64 64),Z3644⟩,⟨(R (R Z571 u28 28) u44 44),(R Z1600 u91 91),(R u37 Z2716 37),Z3829⟩,⟨Z778,(R u37 Z1883 37),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3946⟩⟩,⟨⟨⟨Z88,(R Z4078 u63 63),Z88,Z88⟩,Z1021,Z2269,Z3483⟩,⟨(R u1 Z392 1),(R u27 Z1358 27),(R u121 Z2529 121),Z3707⟩,⟨(R Z623 u5 5),(R u101 (R u65 Z1698 65) 101),Z2770,Z3864⟩,⟨Z811,(R u101 Z1935 101),Z3166,Z3967⟩⟩,⟨⟨⟨Z162,Z4103,Z162,Z162⟩,(R u94 Z1117 94),(R u42 Z2335 42),Z3524⟩,⟨(R u26 Z452 26),(R (R Z1443 u90 90) u91 91),(R Z2592 u122 122),Z3756⟩,⟨Z700,(R Z1763 u106 106),Z2850,Z3899⟩,⟨(R u26 Z875 26),(R u56 Z2030 56),Z3319,Z3987⟩⟩,⟨⟨⟨Z267,(R Z4131 u63 63),Z267,Z267⟩,Z1177,Z2370,Z3589⟩,⟨(R u27 Z503 27),(R u94 (R Z1547 u90 90) 94),Z2675,Z3784⟩,⟨Z758,(R (R Z1842 u44 44) u52 52),(R u57 Z2923 57),Z3925⟩,⟨(R Z915 u90 90),(R u42 Z2124 42),Z3357,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4064 u63 63),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z992 u28 28) u52 52),(R Z2220 u123 123),Z3437⟩,⟨⟨(R u7 Z340 7),(R Z4166 u63 63),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1220,(R (R Z2485 u111 111) u128 128),Z3653⟩,⟨Z593,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u56 Z2754 56),Z3833⟩,⟨Z788,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R (R Z3099 u122 122) u123 123) u128 128),Z3952⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4087,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1027,(R u37 Z2278 37),Z3495⟩,⟨(R u65 Z424 65),(R (R u27 (R Z1362 u25 25) 27) u28 28),Z2560,Z3713⟩,⟨Z629,(R u42 Z1723 42),Z2778,Z3873⟩,⟨(R u1 Z823 1),(R u37 (R u7 Z1962 7) 37),(R (R Z3182 u30 30) u64 64),Z3972⟩⟩,⟨⟨⟨Z181,Z4109,Z181,Z181⟩,(R u7 Z1137 7),(R u42 Z2341 42),Z3563⟩,⟨(R u42 (R u26 Z456 26) 42),(R (R Z1470 u25 25) u30 30),Z2613,Z3760⟩,⟨(R u7 Z714 7),Z1788,(R u56 Z2863 56),Z3907⟩,⟨(R u26 Z879 26),Z2052,Z3324,Z3992⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4144,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1187,Z2383,Z3610⟩,⟨Z515,Z1555,Z2682,Z3801⟩,⟨Z764,Z1850,(R u121 Z2942 121),Z3930⟩,⟨(R u27 Z922 27),(R (R (R u42 Z2140 42) u44 44) u58 58),Z3380,Z4012⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
