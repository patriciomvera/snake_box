import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 94569274638376) (lf 155653) (lf 155653)) (lf 127005875298467) (lf 1712209) (lf 16980598971)) (node (node (lf 1302673) (lf 139650862661696) (lf 1302673) (lf 1302673)) (lf 35737416622121) (lf 14967070875) (lf 3408153)) (node (lf 1253401) (lf 103916399599773) (lf 1876069) (lf 3490125)) (node (lf 35736342749213) (lf 125908377247941) (lf 139104127639725) (lf 10469212167))) (node (node (node (lf 4630585349) (lf 102266124582956) (lf 4630585349) (lf 4630585349)) (lf 58827831877675) (lf 14430134419) (lf 139105067049149)) (node (node (lf 14026940553) (lf 17047249022) (lf 14026940553) (lf 14026940553)) (lf 483379) (lf 139103053766869) (lf 3309863)) (node (lf 1269787) (lf 69823216705583) (lf 61029808136231) (lf 3211615)) (node (lf 123705863938193) (lf 5973352457) (lf 140203773485231) (lf 1695879))) (node (node (node (lf 188423) (lf 1597622) (lf 188423) (lf 188423)) (lf 97318390292621) (lf 117112082825364) (lf 140204511707326)) (node (node (lf 1220629) (lf 15034122324) (lf 1220629) (lf 1220629)) (lf 12819292311) (lf 12913288357382577569822) (lf 3424565)) (node (lf 10478164982626875768844) (lf 140200551833775) (lf 15436906664) (lf 3539303)) (node (lf 15235080355) (lf 1925339) (lf 974931) (lf 92369177608216))) (node (node (node (lf 756683911430455428) (lf 117660227125306) (lf 756683911430455428) (lf 756683911430455428)) (lf 7449485359) (lf 5973401625) (lf 3514795)) (node (node (lf 117108525703317) (lf 139653278580836) (lf 117108525703317) (lf 117108525703317)) (lf 11585104749883086422042) (lf 123709957996704) (lf 3547567)) (node (lf 4228112411) (lf 565315) (lf 8389501035) (lf 3187075)) (node (lf 125905424130211) (lf 14832738501) (lf 8523800663) (lf 92369446043676)))) (node (node (node (node (lf 1335429) (lf 11274838056) (lf 1335429) (lf 1335429)) (lf 1384489) (lf 123709085556881) (lf 16846250171)) (node (node (lf 1433735) (lf 14228676692) (lf 1433735) (lf 1433735)) (lf 3288703017) (lf 68725718605909) (lf 3522841)) (node (lf 48930482233365) (lf 139101174472877) (lf 13134568224772871192612) (lf 3473749)) (node (lf 35736342732817) (lf 1026937276964839618) (lf 139104127393965) (lf 11543085063))) (node (node (node (lf 4630683653) (lf 11543371820) (lf 4630683653) (lf 4630683653)) (lf 102816082665643) (lf 51132995510293) (lf 139104999932092)) (node (node (lf 7674638256168252833928) (lf 14362992726) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282388643) (lf 123709890928797) (lf 3457321)) (node (lf 10404224882845128286226) (lf 106115691405495) (lf 13208400242012120989734) (lf 3514795)) (node (lf 7084274890716363292816) (lf 1477229061658427400) (lf 1144045712696787118) (lf 14362402902))) (node (node (node (lf 1237127) (lf 14362787926) (lf 1237127) (lf 1237127)) (lf 130304812884133) (lf 103367511432038939215151174) (lf 3162371)) (node (node (lf 1946361877) (lf 139652204838996) (lf 1946361877) (lf 1946361877)) (lf 12953510041) (lf 123710025162911) (lf 3359035)) (node (lf 121508719763613) (lf 9371810785588483047582) (lf 7181459499) (lf 3285391)) (node (lf 55528088969251) (lf 6241787981) (lf 1007667) (lf 105563317338136))) (node (node (node (lf 9887797121270329483268) (lf 138550948364346) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449600047) (lf 6241869907) (lf 3326221)) (node (lf 954846693886673028) (lf 105015911211163) (lf 7181475939) (lf 3375433)) (node (lf 6375858207) (lf 1614019) (lf 7315693645) (lf 3416479)) (node (lf 125905692565637) (lf 14832738445) (lf 8523849851) (lf 105563585773596)))) (node (node (node (node (lf 1335443) (lf 116559507521576) (lf 1335443) (lf 1335443)) (lf 1333091880732508168) (lf 6107603027) (lf 68727732019293)) (node (node (lf 1187857) (lf 1835203) (lf 1187857) (lf 1187857)) (lf 3288670225) (lf 51132995575837) (lf 3391773)) (node (lf 10330573011789929414664) (lf 1135012671898730652) (lf 15369789605) (lf 3408215)) (node (lf 106113677910173) (lf 6912925767) (lf 1957999) (lf 12482723847))) (node (node (node (lf 10000375941) (lf 15033794604) (lf 10000375941) (lf 10000375941)) (lf 129205167022243) (lf 12544200348022960848916) (lf 69826438225983)) (node (node (lf 82814444134824463330082835) (lf 15302516836) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 837769598262853778) (lf 139103053717709) (lf 3244331)) (node (lf 102814874558611) (lf 140200686117047) (lf 16040911015) (lf 3424613)) (node (lf 6644080675) (lf 1695949) (lf 7449747505) (lf 15301927012))) (node (node (node (lf 1677795333) (lf 16912924796) (lf 1677795333) (lf 1677795333)) (lf 8707655931444491223180) (lf 103367511432038389123694614) (lf 3252619)) (node (node (lf 5704458261) (lf 138552827412566) (lf 5704458261) (lf 5704458261)) (lf 1499289) (lf 8265145767599913156766) (lf 3309887)) (node (lf 8117414157133615939724) (lf 175926223028272) (lf 15906726059) (lf 3457393)) (node (lf 55528357437477) (lf 5167947789) (lf 13651140118577370775602) (lf 13892780056))) (node (node (node (lf 112710479126669) (lf 12885549120) (lf 112710479126669) (lf 112710479126669)) (lf 11745452199) (lf 6376087579) (lf 3260687)) (node (lf 47830836371475) (lf 9224227824150620029098) (lf 106993846205060452603936802) (lf 3490121)) (node (lf 14966595743) (lf 1613893) (lf 7315497005) (lf 3539325)) (node (lf 1026915284316102788) (lf 663631) (lf 8523833451) (lf 13892812828)))) (node (node (node (node (lf 1089541) (lf 126455112319016) (lf 1089541) (lf 1089541)) (lf 1450153) (lf 14430150867) (lf 1711436586065690716)) (node (node (lf 5435957257) (lf 15436636262) (lf 5435957257) (lf 5435957257)) (lf 97318390276241) (lf 12839492372788972978204) (lf 3277089)) (node (lf 10805780631) (lf 35738356244511) (lf 1062975421309026468) (lf 3359067)) (node (lf 88521223381137) (lf 5436399625) (lf 8523735143) (lf 1105987))) (node (node (node (lf 13221798021) (lf 139649520484396) (lf 13221798021) (lf 13221798021)) (lf 11068262641749675245580) (lf 117112149942421) (lf 14093884496544365527102)) (node (node (lf 14161191059) (lf 16913129596) (lf 14161191059) (lf 14161191059)) (lf 169328146415636) (lf 1826911) (lf 3457325)) (node (lf 1286173) (lf 105015911309471) (lf 1071983720075411622) (lf 3359079)) (node (lf 12013838499) (lf 1794255) (lf 202317522141232) (lf 16912539772))) (node (node (node (lf 2751602697) (lf 13087752250) (lf 2751602697) (lf 2751602697)) (lf 1433647) (lf 122060220711062) (lf 3350935)) (node (node (lf 83418980732527781374738436) (lf 16913268860) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 105565331456152) (lf 123709958095056) (lf 3440961)) (node (lf 2214846491) (lf 12953575613) (lf 16846250155) (lf 3424627)) (node (lf 6778363941) (lf 14027432133) (lf 1859795) (lf 125354526933016))) (node (node (node (lf 112711552966797) (lf 15033958464) (lf 112711552966797) (lf 112711552966797)) (lf 16040452263) (lf 16846135515) (lf 3178773)) (node (lf 118209782210711) (lf 9224227823600260169882) (lf 15772475619) (lf 3244363)) (node (lf 12819095703) (lf 5704818693) (lf 68726792233005) (lf 3441023)) (node (lf 10846892702916925472774) (lf 1712335) (lf 8255135803) (lf 125354795368476))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12215189544) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6715398561535624495238) (lf 663629) (lf 17114816747)) (node (node (lf 1433745) (lf 1695811) (lf 1433745) (lf 1433745)) (lf 3288719401) (lf 14698569883) (lf 3424537)) (node (lf 18143619768341) (lf 139100906021037) (lf 1603340847750594628) (lf 3375445)) (node (lf 35736342749209) (lf 117111747289221) (lf 139104127590605) (lf 10470088732))) (node (node (node (lf 1409392645) (lf 105564659515436) (lf 1409392645) (lf 1409392645)) (lf 10994520702001000833058) (lf 8043744303020015894674) (lf 139104127525053)) (node (node (lf 11879587985) (lf 14227767375) (lf 11879587985) (lf 11879587985)) (lf 417827) (lf 139103053766813) (lf 3375401)) (node (lf 32437539397651) (lf 69823216705567) (lf 13208400242012121219142) (lf 3244383)) (node (lf 123708011454621) (lf 1477229061658427460) (lf 140203773452463) (lf 14227767303))) (node (node (node (lf 319495) (lf 1491023) (lf 319495) (lf 319495)) (lf 103915460059301) (lf 120960574849172) (lf 140204511576254)) (node (node (lf 1677893651) (lf 125358553464916) (lf 1677893651) (lf 1677893651)) (lf 12282290327) (lf 123710025195735) (lf 3473717)) (node (lf 121506572230805) (lf 140200551833759) (lf 1925227) (lf 3359083)) (node (lf 8338730055520019054755) (lf 1053962173398220994) (lf 974899) (lf 94568200896536))) (node (node (node (lf 24740957921293) (lf 15033909306) (lf 24740957921293) (lf 24740957921293)) (lf 4228243499) (lf 5973385241) (lf 3547567)) (node (node (lf 117108257235077) (lf 138553901154406) (lf 117108257235077) (lf 117108257235077)) (lf 105016045559987) (lf 123709823778976) (lf 3195205)) (node (lf 6375596059) (lf 581699) (lf 68726792478821) (lf 3219847)) (node (lf 125905692565667) (lf 15906480325) (lf 7986798679) (lf 94568469331996)))) (node (node (node (node (lf 1597573) (lf 13087604776) (lf 1597573) (lf 1597573)) (lf 26940786663461) (lf 114912791199888) (lf 16846119099)) (node (node (lf 1695903) (lf 14362001475) (lf 1695903) (lf 1695903)) (lf 4362477613) (lf 51133398294557) (lf 3195163)) (node (lf 48929945329673) (lf 139101174472861) (lf 1603340847750348836) (lf 3490133)) (node (lf 35736342700049) (lf 954875284410613892) (lf 1135037413930598572) (lf 11543830572))) (node (node (node (lf 4630814725) (lf 13892943916) (lf 4630814725) (lf 4630814725)) (lf 102815948431523) (lf 12544200349672429731908) (lf 1139548160517701820)) (node (node (lf 1204243) (lf 1835087) (lf 1204243) (lf 1204243)) (lf 12282388627) (lf 139103322218701) (lf 3506473)) (node (lf 10404368998033204142098) (lf 106115691405487) (lf 16040911075) (lf 3228003)) (node (lf 1335331) (lf 1477229061658411016) (lf 1144045712428351662) (lf 1835015))) (node (node (node (lf 1368199) (lf 1835190) (lf 1368199) (lf 1368199)) (lf 130303739076749) (lf 103367511432038939215151126) (lf 3187075)) (node (node (lf 46731190542357) (lf 15034138710) (lf 46731190542357) (lf 46731190542357)) (lf 1581239) (lf 140202833862815) (lf 3440955)) (node (lf 6936696433977169445004) (lf 1581121) (lf 109412288176133265261609002) (lf 3375473)) (node (lf 3020202019) (lf 7315529805) (lf 811091) (lf 10201096216))) (node (node (node (lf 86321394720901) (lf 139650460008506) (lf 86321394720901) (lf 86321394720901)) (lf 11879702699) (lf 8255152219) (lf 3162383)) (node (lf 1237015) (lf 138001528610971) (lf 6778806307) (lf 3408201)) (node (lf 10805829787) (lf 1630403) (lf 7315693613) (lf 3441021)) (node (lf 774711505958748292) (lf 15906480269) (lf 8389615723) (lf 10469531676)))) (node (node (node (node (lf 1597587) (lf 117659019165736) (lf 1597587) (lf 1597587)) (lf 1333091880732491784) (lf 5704933395) (lf 1711436586065690716)) (node (node (lf 1140957193) (lf 15301640259) (lf 1140957193) (lf 1140957193)) (lf 4362477585) (lf 68725718556701) (lf 3490077)) (node (lf 10330573015638421454856) (lf 1135012671898615964) (lf 15906676933) (lf 3424599)) (node (lf 123705863954589) (lf 963883583311200390) (lf 7449960551) (lf 12483354682))) (node (node (node (lf 13221601413) (lf 125355869110316) (lf 13221601413) (lf 13221601413)) (lf 1053937981860438178) (lf 12544200349672429617172) (lf 14093884496544902529118)) (node (node (lf 10134659219) (lf 15435874383) (lf 10134659219) (lf 10134659219)) (lf 20669939748) (lf 121510330736797) (lf 3309867)) (node (lf 120409073885339) (lf 140200686117039) (lf 15503777959) (lf 3457381)) (node (lf 6644129827) (lf 1679555) (lf 202317522370640) (lf 15435874311))) (node (node (node (lf 2751537157) (lf 17047142526) (lf 2751537157) (lf 2751537157)) (lf 8707709976289488486540) (lf 122060220809414) (lf 3285391)) (node (node (lf 1946329093) (lf 139652339056726) (lf 1946329093) (lf 1946329093)) (lf 1581225) (lf 9371954918371161129118) (lf 3350935)) (node (lf 8117414155484147122316) (lf 175926223028256) (lf 16040943843) (lf 3482023)) (node (lf 2751766533) (lf 7315628109) (lf 2056419) (lf 116558433779736))) (node (node (node (lf 95118293049477) (lf 13893107776) (lf 95118293049477) (lf 95118293049477)) (lf 12819226795) (lf 104576584825608357357961242) (lf 3293455)) (node (lf 10256777031044682629126) (lf 9224227824150620029082) (lf 15504023779) (lf 3539273)) (node (lf 10671579287) (lf 5704884293) (lf 68726792429645) (lf 3359103)) (node (lf 1368103) (lf 647239) (lf 8523833435) (lf 116558702215196)))) (node (node (node (node (lf 872488965) (lf 138549740404776) (lf 872488965) (lf 872488965)) (lf 1400875) (lf 14698586323) (lf 1711436586065690716)) (node (node (lf 5436088337) (lf 16912449603) (lf 5436088337) (lf 5436088337)) (lf 106114751766673) (lf 123709890978005) (lf 3178789)) (node (lf 10805780629) (lf 69823350956091) (lf 1892455) (lf 3195229)) (node (lf 106113677893785) (lf 5973352517) (lf 7449927727) (lf 1597575))) (node (node (node (lf 7231862348606289805445) (lf 12483739706) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11068532859376786292772) (lf 121510330671253) (lf 14093884494345342271550)) (node (node (lf 10403111059) (lf 17046683727) (lf 10403111059) (lf 10403111059)) (lf 20669825044) (lf 69825364451415) (lf 3522861)) (node (lf 10477894764999764770828) (lf 140200551866551) (lf 1892581) (lf 3408231)) (node (lf 15235063971) (lf 1925327) (lf 202317387923504) (lf 17046683655))) (node (node (node (lf 2751668233) (lf 12482895930) (lf 2751668233) (lf 2751668233)) (lf 3288719403) (lf 999917328870719638) (lf 3416479)) (node (node (lf 117108257235091) (lf 17047486590) (lf 117108257235091) (lf 117108257235091)) (lf 1531963) (lf 1013431976714698912) (lf 3473729)) (node (lf 2214846487) (lf 12953575601) (lf 9224444023324234498218) (lf 3228023)) (node (lf 6778298373) (lf 14832771277) (lf 1728691) (lf 126454038577176))) (node (node (node (lf 647215) (lf 125357211287616) (lf 647215) (lf 647215)) (lf 16040583343) (lf 14832853147) (lf 3211543)) (node (lf 6715326495144419672198) (lf 106115557187757) (lf 15504007331) (lf 3260747)) (node (lf 14966579351) (lf 6778560517) (lf 110016824868412175078228012) (lf 3539327)) (node (lf 10847144907794593103878) (lf 1695943) (lf 17114833147) (lf 126454307012636))))) (node (node (node (node (node (lf 1106053) (lf 102265856147496) (lf 1106053) (lf 1106053)) (lf 8486285992611741450374) (lf 5436448785) (lf 17114816731)) (node (node (lf 1695889) (lf 1695939) (lf 1695889) (lf 1695889)) (lf 4362477615) (lf 9224371956933029675162) (lf 3473689)) (node (lf 18143619768329) (lf 139100906021021) (lf 1603340847750594596) (lf 3391829)) (node (lf 18143888220177) (lf 125907840311429) (lf 139104127590573) (lf 11274616839))) (node (node (node (lf 2483134469) (lf 11543273516) (lf 2483134469) (lf 2483134469)) (lf 10994736874783114616866) (lf 1744981) (lf 139105000063196)) (node (node (lf 14027071633) (lf 14228774996) (lf 14027071633) (lf 14027071633)) (lf 417811) (lf 123709890928845) (lf 3408169)) (node (lf 50031738740763) (lf 11732417495893935505438) (lf 13208400242012121219110) (lf 3318163)) (node (lf 123705863905425) (lf 1477224662940811272) (lf 1144045712696983758) (lf 14228185172))) (node (node (node (lf 581639) (lf 1695926) (lf 581639) (lf 581639)) (lf 130304007577765) (lf 1761367) (lf 140203706269886)) (node (node (lf 1946329107) (lf 126458065109076) (lf 1946329107) (lf 1946329107)) (lf 105015642841239) (lf 140202833862875) (lf 3506485)) (node (lf 103914654638229) (lf 7084410014100092207262) (lf 7449976939) (lf 3391851)) (node (lf 1351717) (lf 1679437) (lf 1007715) (lf 12215058456))) (node (node (node (lf 42334217805837) (lf 125356808634426) (lf 42334217805837) (lf 42334217805837)) (lf 7449468971) (lf 1794139) (lf 3178765)) (node (node (lf 117108525670533) (lf 139653412798566) (lf 117108525670533) (lf 117108525670533)) (lf 103916399648923) (lf 1859683) (lf 3227973)) (node (lf 4228112407) (lf 680003) (lf 68726792478765) (lf 3375485)) (node (lf 95119098552453) (lf 13758931085) (lf 1684415537855905878) (lf 12215091228)))) (node (node (node (node (lf 1204359) (lf 11274936360) (lf 1204359) (lf 1204359)) (lf 1333091880732508196) (lf 1728595) (lf 9372081034554964132026)) (node (node (lf 1695919) (lf 14362894422) (lf 1695919) (lf 1695919)) (lf 35737416572945) (lf 68725718605853) (lf 3244315)) (node (lf 10330320810210796666888) (lf 139100905906333) (lf 15906676963) (lf 3539285)) (node (lf 10625473221738958618640) (lf 1026932878448541828) (lf 1067481769849749676) (lf 1490951))) (node (node (node (lf 9463472261) (lf 116559775957036) (lf 9463472261) (lf 9463472261)) (lf 129204227498147) (lf 12544200349672429731860) (lf 139104060407996)) (node (node (lf 1543675923) (lf 1835215) (lf 1543675923) (lf 1543675923)) (lf 12550824099) (lf 123709890863261) (lf 3522857)) (node (lf 10404369013426501148690) (lf 106115691405471) (lf 15504007367) (lf 3375461)) (node (lf 2617548835) (lf 745549) (lf 7449976913) (lf 1835143))) (node (node (node (lf 1630343) (lf 15302312036) (lf 1630343) (lf 1630343)) (lf 6936768500368374268044) (lf 103367511405016791359471638) (lf 3195139)) (node (node (lf 1677893637) (lf 125358687682646) (lf 1677893637) (lf 1677893637)) (lf 12282306713) (lf 140202699612375) (lf 3522875)) (node (lf 8117288054694580748428) (lf 35738356162593) (lf 16040960235) (lf 3408241)) (node (lf 6778298403) (lf 6241755205) (lf 811059) (lf 13087473688))) (node (node (node (lf 95117487743109) (lf 12885450816) (lf 95117487743109) (lf 95117487743109)) (lf 11879702695) (lf 6241869851) (lf 3211535)) (node (lf 47830433718291) (lf 138001260044443) (lf 7181492323) (lf 3424585)) (node (lf 10805829783) (lf 1728707) (lf 8389501005) (lf 3473789)) (node (lf 1026915284316102818) (lf 8707854109071898083468) (lf 8389615707) (lf 13087506460)))) (node (node (node (node (lf 1597603) (lf 15033761832) (lf 1597603) (lf 1597603)) (lf 1384615) (lf 6107619411) (lf 208915598884972)) (node (node (lf 2214731789) (lf 15302418532) (lf 2214731789) (lf 2214731789)) (lf 97318524526761) (lf 68725718491165) (lf 3522845)) (node (lf 10330573015638421438472) (lf 1564735) (lf 15906676901) (lf 3473751)) (node (lf 123705863954585) (lf 1035941177349128326) (lf 8523735147) (lf 12885426183))) (node (node (node (lf 11074183301) (lf 126455380754476) (lf 11074183301) (lf 11074183301)) (lf 1053944579064422562) (lf 121510330785989) (lf 14093884496544902529086)) (node (node (lf 10403094675) (lf 15436734566) (lf 10403094675) (lf 10403094675)) (lf 20669939732) (lf 139103053717661) (lf 3391789)) (node (lf 981871590655615122) (lf 140200686117023) (lf 131407143526567) (lf 3506533)) (node (lf 11208532131) (lf 1794253) (lf 202317522370608) (lf 15436144742))) (node (node (node (lf 22541666230281) (lf 105565599039546) (lf 22541666230281) (lf 22541666230281)) (lf 8707709974640019669132) (lf 122060220809366) (lf 3293443)) (node (node (lf 5704491029) (lf 15302656100) (lf 5704491029) (lf 5704491029)) (lf 1581209) (lf 9371950412022486253726) (lf 3375425)) (node (lf 8117414157133615890572) (lf 1441187619047604256) (lf 16040943787) (lf 3539313)) (node (lf 6778331173) (lf 6241755149) (lf 2056403) (lf 117657945423896))) (node (node (node (lf 112710479093893) (lf 116561118134336) (lf 112710479093893) (lf 112710479093893)) (lf 16040452267) (lf 14967087323) (lf 3326223)) (node (lf 118208171548823) (lf 9224227824150619963546) (lf 15772459235) (lf 3162443)) (node (lf 12819095707) (lf 6778626117) (lf 68726792429613) (lf 3383707)) (node (lf 56627600613411) (lf 778319) (lf 8523833403) (lf 117658213859356)))) (node (node (node (node (lf 1409359877) (lf 139649252048936) (lf 1409359877) (lf 1409359877)) (lf 32438747504683) (lf 14295916691) (lf 208915598770268)) (node (node (lf 14026940557) (lf 16913031292) (lf 14026940557) (lf 14026940557)) (lf 864788446912512144) (lf 139103322218715) (lf 3211559)) (node (lf 10268876937) (lf 69823350956079) (lf 61029808365607) (lf 3244381)) (node (lf 123705863938201) (lf 5436383241) (lf 8523735087) (lf 1695751))) (node (node (node (lf 1105927) (lf 12886392896) (lf 1105927) (lf 1105927)) (lf 11068532859376786292748) (lf 120960574963908) (lf 140204578693311)) (node (node (lf 12013723795) (lf 17047347326) (lf 12013723795) (lf 12013723795)) (lf 12282388631) (lf 69825364418591) (lf 3375413)) (node (lf 10478164982626875818004) (lf 140200551866543) (lf 1892521) (lf 3424615)) (node (lf 11476983971) (lf 1794243) (lf 1007735) (lf 17046757502))) (node (node (node (lf 84122371432581) (lf 13893058618) (lf 84122371432581) (lf 84122371432581)) (lf 3288719399) (lf 5973401685) (lf 3449251)) (node (node (lf 117108525670547) (lf 126459138850916) (lf 117108525670547) (lf 117108525670547)) (lf 11585104751532957909034) (lf 123709958095008) (lf 3506497)) (node (lf 4228128799) (lf 12953559201) (lf 1941613) (lf 3252619)) (node (lf 88255274378863047984037892) (lf 15906513101) (lf 137454121795762) (lf 138548666662936))) (node (node (node (lf 9961593105864873607174) (lf 126456722931776) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8781505959783715651750) (lf 14967070931) (lf 3277079)) (node (lf 7895918115861830975622) (lf 106115557187741) (lf 15772442787) (lf 3342667)) (node (lf 14966841503) (lf 55531042086981) (lf 139104127639781) (lf 10200743943)) (node (lf 127004935774371) (lf 1827023) (lf 16980599019) (lf 138548935098396))))) (node (node (node (node (node (lf 1204357) (lf 105564391079976) (lf 1204357) (lf 1204357)) (lf 8486322024707362447494) (lf 663569) (lf 17114816699)) (node (node (lf 1302663) (lf 14227767363) (lf 1302663) (lf 1302663)) (lf 35737416605737) (lf 1810525) (lf 3490073)) (node (lf 18143619751945) (lf 106115557073053) (lf 1603336999258325028) (lf 3424597)) (node (lf 35736342732825) (lf 125908377182341) (lf 130307497500845) (lf 11275395112))) (node (node (node (lf 2483200005) (lf 13087637548) (lf 2483200005) (lf 2483200005)) (lf 96218878664867) (lf 48933972369477) (lf 139105000063164)) (node (node (lf 14027202705) (lf 14362001487) (lf 14027202705) (lf 14027202705)) (lf 12550856883) (lf 139103322218709) (lf 3424553)) (node (lf 50031738707987) (lf 11732696719070832476190) (lf 13208400238163494748198) (lf 3342687)) (node (lf 123708011454609) (lf 1477229060987322376) (lf 1076488969238724782) (lf 14362001415))) (node (node (node (lf 1122439) (lf 14228570196) (lf 1122439) (lf 1122439)) (lf 103915460010125) (lf 65426780905495) (lf 1148555359906676926)) (node (node (lf 5704425491) (lf 138552693194836) (lf 5704425491) (lf 5704425491)) (lf 855784546461073558) (lf 140202833862871) (lf 3522869)) (node (lf 121506840682637) (lf 9371810785588751483038) (lf 7315742763) (lf 3195245)) (node (lf 2751766563) (lf 5436448837) (lf 1007699) (lf 102264782405656))) (node (node (node (lf 9887797112474236461060) (lf 126456320278586) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 4228243495) (lf 6376104027) (lf 3244301)) (node (node (lf 702645114753925252) (lf 139654889193596) (lf 702645114753925252) (lf 702645114753925252)) (lf 105015911276699) (lf 6913040483) (lf 3342661)) (node (lf 6375596055) (lf 811075) (lf 8389501029) (lf 3391869)) (node (lf 125905692598437) (lf 15906611405) (lf 2056315) (lf 102265050841116)))) (node (node (node (node (lf 1335431) (lf 13892911144) (lf 1335431) (lf 1335431)) (lf 1333088032240467976) (lf 5839167571) (lf 2072701)) (node (node (lf 927837191354318982) (lf 1835075) (lf 927837191354318982) (lf 927837191354318982)) (lf 4362477609) (lf 68725718556749) (lf 3277083)) (node (lf 10330573015638421454868) (lf 864795044787617948) (lf 15369789637) (lf 3359063)) (node (lf 10625612834976808796176) (lf 1026937276495052932) (lf 1135037413527748780) (lf 1491079))) (node (node (node (lf 13221568645) (lf 117659287601196) (lf 13221568645) (lf 13221568645)) (lf 129205167038635) (lf 12544182333624451366932) (lf 2089087)) (node (node (lf 1812111379) (lf 15301640271) (lf 1812111379) (lf 1812111379)) (lf 12550824083) (lf 139103322218653) (lf 3195179)) (node (lf 102815008792731) (lf 140200686117051) (lf 16040911047) (lf 3391845)) (node (lf 2885984291) (lf 12175328519692063703106) (lf 7449976881) (lf 15301640199))) (node (node (node (lf 22541666164741) (lf 15436529766) (lf 22541666164741) (lf 22541666164741)) (lf 8707709976289488486564) (lf 103367511432038939215052822) (lf 3227907)) (node (node (lf 46730922074117) (lf 126458199326806) (lf 46730922074117) (lf 46730922074117)) (lf 1499305) (lf 140202699579551) (lf 3277119)) (node (lf 8117414157133615939732) (lf 1441187619047604256) (lf 15906726115) (lf 3441009)) (node (lf 3020234789) (lf 7315497029) (lf 679987) (lf 10201194520))) (node (node (node (lf 95118293082253) (lf 13087801408) (lf 95118293082253) (lf 95118293082253)) (lf 12819243183) (lf 6376087635) (lf 3244303)) (node (lf 47830836387863) (lf 7010609527555859234970) (lf 6913024035) (lf 3457353)) (node (lf 12819112095) (lf 1859779) (lf 8389500973) (lf 3506557)) (node (lf 1026913085091496068) (lf 1695823) (lf 8389615675) (lf 10469629980)))) (node (node (node (node (lf 873787397950718084) (lf 125355600674856) (lf 873787397950718084) (lf 873787397950718084)) (lf 1384613) (lf 5839151123) (lf 208915598884956)) (node (node (lf 2214731785) (lf 15435874371) (lf 2214731785) (lf 2214731785)) (lf 106114751783085) (lf 12839352759550854397980) (lf 3178785)) (node (lf 10268893333) (lf 35738356244527) (lf 15369543845) (lf 3539287)) (node (lf 123708011454623) (lf 4765294601) (lf 7449960495) (lf 12886007872))) (node (node (node (lf 13221666949) (lf 138550008840236) (lf 13221666949) (lf 13221666949)) (lf 1417261) (lf 121510330785941) (lf 14093884496544902398014)) (node (node (lf 12013707411) (lf 16912449615) (lf 12013707411) (lf 12013707411)) (lf 169328146415636) (lf 139103053652125) (lf 3440941)) (node (lf 981886983952621714) (lf 105015911309487) (lf 127008828350631) (lf 3539301)) (node (lf 11476967587) (lf 1925325) (lf 1657385143260282928) (lf 16912449543))) (node (node (node (lf 1677860873) (lf 12482797626) (lf 1677860873) (lf 1677860873)) (lf 8707709976289488437388) (lf 118211594469526) (lf 3326211)) (node (node (lf 5704425477) (lf 15436873830) (lf 5704425477) (lf 5704425477)) (lf 1384601) (lf 123710025212065) (lf 3408193)) (node (lf 1302559) (lf 175926222913568) (lf 15772442795) (lf 3359091)) (node (lf 3020201989) (lf 100344827939109294114897932) (lf 2056371) (lf 15033630744))) (node (node (node (lf 112711552835717) (lf 117660629778496) (lf 112711552835717) (lf 112711552835717)) (lf 12819226791) (lf 14832853203) (lf 3358995)) (node (lf 118209782145171) (lf 9224218816401005428890) (lf 15369789603) (lf 3195211)) (node (lf 14966579355) (lf 6778691653) (lf 59930162339885) (lf 3408255)) (node (lf 56628003282983) (lf 909391) (lf 8255266875) (lf 15033663516)))) (node (node (node (node (lf 2483101701) (lf 12215222316) (lf 2483101701) (lf 2483101701)) (lf 32438613270563) (lf 14698602707) (lf 139105067180221)) (node (node (lf 11879456905) (lf 17046683715) (lf 11879456905) (lf 11879456905)) (lf 1466419) (lf 123709890977949) (lf 3227943)) (node (lf 720660063086346376) (lf 69823350956063) (lf 65428391780391) (lf 3277149)) (node (lf 106113677893777) (lf 5973254153) (lf 140203773485287) (lf 1105999))) (node (node (node (lf 73735) (lf 1491011) (lf 73735) (lf 73735)) (lf 11068532859376786243596) (lf 120960574963860) (lf 140204511707358)) (node (node (lf 14161240211) (lf 117661971955796) (lf 14161240211) (lf 14161240211)) (lf 12819292327) (lf 12913148743045081579550) (lf 3391797)) (node (lf 10478164980977407000588) (lf 140200551866527) (lf 1876137) (lf 3457383)) (node (lf 12013854883) (lf 1925315) (lf 974947) (lf 85772107743256))) (node (node (node (lf 92918464454789) (lf 116560715481146) (lf 92918464454789) (lf 92918464454789)) (lf 4228259887) (lf 48934106603545) (lf 3482023)) (node (node (lf 86321931657349) (lf 138553766936676) (lf 86321931657349) (lf 86321931657349)) (lf 11585104751532957909018) (lf 1013431976714698912) (lf 3522881)) (node (lf 6375612447) (lf 869299194305052832) (lf 7315742821) (lf 3449251)) (node (lf 95119098552483) (lf 14027432077) (lf 8523800679) (lf 139648178307096))) (node (node (node (lf 1187975) (lf 138551351017536) (lf 1187975) (lf 1187975)) (lf 1450033) (lf 16846151899) (lf 3375385)) (node (lf 7896026205551422750854) (lf 139101174472891) (lf 8634112179769926238370) (lf 3457357)) (node (lf 1318945) (lf 97926681115943859833552900) (lf 130307900350637) (lf 10201653272)) (node (lf 100617059360931) (lf 1958095) (lf 16980599003) (lf 139648446742556))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x171c21647058e0a0e9c3b486ea93db0ddc4f64a238b9e10b24b9c70f0d5325cc3544a21936a10b250fc615143b250c2dd4a1385360a5c047499b8ace140a4bec6130e6725f439949698ace1852341c75f0d0523fe2fd88db04d623242ea894b0bf6228445e826b119228744b488db142617f447f899b0f7a18042ff85d70baa10f4505838307b2051407384d9016605c426a8457072a0d7429e853313160b641a382c6943b17ec2fe88a1117a266c13588c911fe1754344c3e30879198e33186888cdb19b403e4a1b9422141250cc9270229285e1c88a1589ce148a509c5fb13e1284648282b8941f0dc41d34a0b8baa282a506c5d50879282e27183d9087928260bb8136940f01e412a465f8cbe1aa2502c3dd07b618b2501c90b04251a9e3af86a69403084c1aa890b92161a9a37cc6f9075d27fe0c38352868f020c1a349fd851e016c10981150d521d4c34249f792da1a924f6c4e70a0509ae2fd88a1117a266c135855d0b0616244f688e110721b0c0ec88fb8cbe1ccc475c3770a1519860f9820c84d717ec2fe860110d6228445e826b11c20a8433080d50ffe23ac316830d1072076415986c30cbe1ccc47d470b86ee141c2e5842e8cc317ec300886b04d6238415082b50d8a198438586c30cbe1ccc4fb89fb903a27e6167885293ef0ddc0ea85070b9610bc23189f691f720e41bb856b13b51afe1bb89668cb714fc40e426b8bf6180443582a104d60acc35f865b0d4a22f445085fd13f6220446d88fb13de20e429f881d051227e24fdc5fb0c0221ac150826b05661afc32d86a50a7e207414789f98426016c4fbc7df13e30b44429426b8bf6180443582a1114222f44cd85d3038a146429f83e507b20f8440e81cf107227bc440828f04d60ad435f865b0dae27c41ab49f588c627ce02d811493e305fc27188da84d7030406a80d10ffe1f7c186825504ae05541358199053927be184862c93db18042fd886b0542228445e899b0b061624470891d107127ae068842e93d3162431649e78702146237dc71f0ca70ebc32986fa93cb01e412b46878e521a1a4f1c5d309ea23ec31249e192161a0a32ec6c10d86197432f876b0e66186c2e2850493bf0c0c117825493bb0a8448f49db8a06142c27381d903aa20d429e88008ecf24441a8472f8e5e1d9c4ecc5050b8a18524acc5c90b8625624ebc4a708851c3e06882ba83e31dd438741ed83da00240f849d588f604d24e9c07d064e1b3e33887490d9d19e6051808e81b3000c06c86490ec219e24e8c3810879130e261841f08a5273e48b89c88deb106c21e464b8c961bd41d749cd85420aca4e5c7630c9927262f48614938f0a8415c89170c2927163af876a8b5315342d4827b04ea0bc24e1c1770902134a4e0c40f089526fe1d38099074518ee0688463056a173c21746398c7616f431c49bd8b86172431b49bb8b8a17244dcc507136f2414159497f92fe0ae42e485cf0c2e10c44dac76b0e0f1d7c383497f8d821b1432e86610ed61c2c4bf49b38b92185a4d5c9ab011e26c6097833905e526ae11489aa935f10442448430935b157411f46f78dee0eba4d5c33705e11a4e330869293530cf419f808e934f07cc0e149a5898e190a4d1c22b05ed0cb620c843e86570cac19649a1852a023a4cfc3050c5126762ec843e933717f42ff83c2933312d4185862892a724fc3b2473992a61ce24cbc925085d265628389938e66197c36182ba8d231da4348499186ae263e4b082ba928f1afc32d8946931b121c312498b89b2138c0b881a893130f8c1f08624930f17ec2c28624930b17ec31249838c0e0be24c0c5ef0c2d25fe21885c70c2d25c611f89710c2925f63a9876c92f70adc4828506865b0cb404749798e661d4c38449778e9a16ea4bac26f02de023a4b9c65f0d851a56331869492e31db435cc7530d7125be3a6896d8ed21cba4b5c41b087d25a6313862d0bfa23fa4b3c40f085d1a2e3b1868a8d6b1da435a49658d821d7c35b49638b0a189a4b0c8ef0dad1abe3b186ae9113222400b495f8f4a229404747318ebe1cc242cc8590f26005a4aec8d511c22334263895b8bf618fa4acc92d06a1255e2c1851907c218b24aac1770269254e3ba874a92a301f41d7866d0ec61bda4a7c4a9087d253625a86289297129c21f494992220d5a4a3c6d706ad251620c84569287243c3a64941927e1d2a496c6350ee724b43b9473d8ebe1cf249fc7750ee524f639e875f0ef124ee30085dc92731ce429249378b3216d249ac18706ad24ce25c86328dbf1b7c31986630ef51c4e3bc875f0e2524c620d85dc925f1574313492d8eea1b52495c2b50d8f198c36349298832114a493c6bf0ed21a02492c9150d89248e24986168eaf1d5c2e8467580de095a32cc07d0cb219d2490c06f011d247e0e782b2923b0764159491b8542186c48cc2b5122f23cc3b549158cc21c2a489c2a1056906de12b8253036e08d2488c6d7121f1da43b3490d8eea1ce2485c75f0db12426001807d0c9a1d8c33646518006193e328864e920f1414482c6c312071d4c39949018cc61b7a47fc4a109620f0a198c33106760c3a47ec7690e0923ee24e84ab078523e60408083068923de00183af0c9e1d7437c48f5894e1892479c65d0d8123c62f7861491df1da435f48ed8342064c04743bf877e005a475c4a3096e0f0a474c28b06a1) (q (ReplayFast.packedGroup 6 0x2b560f8867e95a725bc2da4ad181f2134c2294acf919a07444174acd8bea2b0a565c3710a0d2abe3e38aaf0f891c4e319871308912abe55782cb0f912b261bb8506955f0a3c5578a69139a1b0c47786ff0dae0d4418a831b0fbe09ac31286410aba2b22557c28f054214ec3ed8ac70fbe09ac312855d0b0a1f0c55789dd062a1b1c3208755159316442da4ac78bea0c6c3b9c3510ee62b0a562c4b90802137a561c5df0b3218d2560c6ed0e9d2afe2738526957b075429d88de957723bc4ee4a9380162a4a55cc05b04252ade41789a510612ad6452830914d72a74535471980161c62559c0130e512ac600a801300161d123afc6290bfe18b42c4858110e62a7400a875e952b217454a4aaf8f862a64556c6d711de247a555c0d105692aa64778aa78dae2a961478350954715ac4754a95953a2a52550c4df11592a7e00186b304492a76314862d0bfa17fc2c4800a9537157427184010b751c6600980150e312a661438350952f00540098750952b18a431685fd0bfe1624549c01500262162546c01500261caa535c6290c5a17f42ff85890ae700542b949e186f210ca4e3c2890b7526ae353874e9307157428248a193c2045244ec1d1042522664068809121122560b980bb01fd2246180806f049922362ea843e9113223c45587ab12112216142856112a119d6180867490df196439348418b3e13e42ad4827845629f400a480b855e29ac00944858c1612123f6c4f50bb91f36153833b13051e9615782ad07791e8615182a50ca11e6e097833905dd1e2e153833b0f07181c178429785f60a5c14d87748eff159c40b47758656023c09782ee8ed3187430a848d092a17ac37c4763855a0bda3b0c5d508811a6e3f081d50ff115ce009875883bb1924328869b0df215cc0ee475f80261d123aec30113551d6e2f789c6802f1eb400b47538f721d4a3a8c77f0ea11d1e3c787468e8b1e5c3a247598f4a22223a1c7a90e851cfe3da873e8e571e0c39547298f621ca2392c7bd0e491c6e3c3871a8e331e2c38c43c38f420f0a1b5c04d06d50e4e1fd8392872b0fec1ca46d38f421b4a1e1c79b0785005600a83c28017002c1e1401380260f0a00bc891002d1d4e44e80168ea31f3400b47479082005a3a2c86f002d1d0e44680168e7f226400b472b8fda005a394c895002d1c9645080168e37202c00b4719904e005a369c885002d0ef61de801686d70dac00b436d86da005a1d9c3b3002d0da61b4801686df0dbc00b46578da6195a334c6d30cd101f6392807c80071c9400145e58eba1792278c75d09e11a7e3ae869e8def1d8c37b464d8ec61932380c7630e8d1b8e3b1871a8dc31d8c371466b8ec219aa356c6e10d591aee37086ba8ba31d7c2e846ed8ebe1bb2339c7690ce519be394866e8de31ca437843d78ea60f5a37fc7530ea11bbe3a9873e8cef1d4c377454b8eea152a239c77508e502c63ba80b08bcb1d6c2f245d18eb217422a5c7430a9519ce3a2854a89e31cac27844738e3211ca1ebc6ff07ad19be38083d6816319dc058407d8ce601f2335c66b00f91956337807c8007195400146578cae000a523c5e3148d26ae15389aa944f0d9c51345a987fe16a2505c4a51415278e1b789e293bf16044ef41fb808607ea0fcc04303f113c61b384f0897f0fd425f44c187ea13021bfc36106fd03ce02080f287170cec546406186d20e2a023c04700c1102e1fc840a81fb012407e40ff809203fa07dc04901f5081e0258206840b012c10245a787fe169a101c04b0405134e1fe84d288470db4211438986d20e221c6c36907190e3e1b4838e8b4b0ffc2d245ab87fe16aa27fc36f09fd13561fe84d489a30ff4268439386d60e4a1cac36b0729294e13a8a5293870ff44e14a918b32139c2924a8f898e13724e5c5450c650bd617a807c8cf7000c4e5867a94c3124c5304a8d8c0e191a338c2a50546074c32843258c6a16d414186330b6a05a41488671064919363268002849f08b41274a8b9206142a366c6e10d991b263ba86c892eb028c4ba4a8982320b1a543c4f703852a162e685049507173415b47578eea1d5a540c12b05c129fe11582f094fb18241784a7b845a070a53cc12b0c9f000c327868c94ef1dac30b4a758972114a23cc47908ea190a511ca2305690fa61f383e904a529ce30b8917057529c6024804b058d28865108616938b21744e24a6f854e0c045354a6d854e29ae304822f05e129a63e081d50fb1299e304854d0c81299625e84bb12a11a5e03e866b0ec21a5a531c59f0c81298606a86c08e9316442dc46cf8bd2185a338c6cf00f90bd63a4867085df0bd42eb82ee94bf0754419447b88f211ec17949398eea24e252ec40f085911de23b847508a5296e0ec81cf102d29661a08343011d295e207844c94ab170c2e08a428d831b0415a49c58f26023a360c6c1138a185a529c555046529460ef822b0499293e11581c2949b17a431b4a4b80de06640aa46498ec2192400146e58eba1b92524c4fb0bb9291e1c883a3089207c43744a45921a1a8a521c2b5148324942164a3f92020d4a37ec0c914610ebe37e83ae947b10642204a3b856a249c0864a3983aa084a51bc1f3058d28d60898a3393c20d5a397c7690e5d28c608a8a2f924e0ad2516c5c90b9a186c515c7330a0928a6207845d06ee10bc4bc8502944f13b427788f6944b) (ReplayFast.packedGroup 6 0x2e8e157813105e508ce0de82328dbb1b74514c81b0e070b3c42845ad86ee139c23185e3072228a44b387030e12243433b85230b5a0e8a5d0c6d50db21b6c48686830dfe148c08a83990b712e7e47788fd0c752e765bc86830db224d236ec6dd0d0e2de45ce4ac5890e2b1236ec6dd126a2e7643f899785962142325c1d50c9617342e58997056d2e6e28d85408c9707543254b99887a10fc5cbc03707192e5624d84c509b92e4e3b083e111192e4620a841711ed08c611881c2971f0aa41558368971b03bc07689089717131c4944b878bda0eba4a4c9490c392d0638686c7155526d62d086408b2f217c42d88570f22218c5b188650a76219c4da85c90b7a17142f485ed155621ac3638a8f0b2e21824dac863051e216c42b8791136a21ac5c389010d5a1b1c5b0835115722d045554b878bbe16645c34b8993922dde4a185b4936b118c068886310b6215c3c8862f151e218420785e307222ddc2b685611712122430b89b514b92e26207846301a21bdc1d7872117121c5c52b844901de13025c4c05b0d5a198c55c8b4d0222074c076865696ef2ddc50f4b638ace075438786c311de23cc37f86d70ed62d8a2cbc39108c6016c37987170e820e9c1d48a570a4e148c1bc8373080e03b407781f50b2d2e1e3aa877b0b722b143194b858b22148a5c1c9030eda18525c0c615128616ca5bfc56703aa2df630a891705652dee58f891713012de6065818713e910ae20884890856185a5bbc61508021d9426f8b7583e22dce25c844896e315bc1448a1e92cf117c4b34b6f87e20fcc59d8ac107511c16231836306ca0d8438289ea926b0a3c49a4a5d88be2972215c76b0e0e10aa5b1c28f16c616d25b3cb6116cd2db618c835302b20b7a5b5c15b02212da6170816105b92a062e7841315012d9e5b2895103060c7c1a94b6585020c741a84b6396c2185430e835706a217ac2f6848f030609a44a84b61851a2d7e0c583568df71bec24b44eb891e15b430941c989d607225aecae7166625425adc8af11261ebc4a84b598b0a20025abc18b15e52d5653585ff0b062c8a5a9c28b10012d460c58654969f13dc28c4b4d842606b41084b01960208425a5c8b9002a002c009875296930c6c5524573914a15ca54bc5ff0bfa1f440058a96968f17f42ff8ab08ebf1d7c4114b4585120a3c4114b438f421be20e4c1c90a092d0615182a503a62d0251bc315146d2d063288ae8952f1f442fe85ff152d2cfe595842d167b2cdc59a45978c9a194433685970df12cee1f883f70b712ce61b6836f0bb92cde21683cd085d2cd6329871f09312cce1b28361085d2cc60c1831906a52cbe140831706a12cb62c2862a82cf060c0b3810e96571044233842c8cf7103c209867b01e5057e0ae815f0c6d063e34b818e96530fdc1fa8632964f0d941b3875695c317d4190859d0c691c2e3858ae110352c8e4078b2295c32b844014b2581a22bea570c80510222b843e04b2380160054009871a95c30344165880712261b0c37f86c5122a1af449f88090f0a2034231881509ba12e4591881d04d6131c3128813081e2b84217828b06ee20042c288169647118c068891311de1b5c36289150d7a24fc36482a10bea0c6c57d83510c6e18e416f818303160a142e08a550b2a11b4336842f06e61bda590c31b15991c2e385885110d21f7445b889b0f6e231c06882cb10fe0a3c4898af30d8a1b0c477818303161a1c32f86d711b20d4418a831b062e239c336805b08c62ae41088111038e074c0f980eb0c9a0b1c07685d7134a234258fc2a115552bde147891306362bda58ec69f03f52c6e25c8b198b32177c3194b17816a03a2274c55f09d2141258ac37107d92c4e4a085b494d717f42be862a8e171c2c42f87d3054229ac43a8ab5105a2c460e7828915c60aca535c85f14d61f4a587c961056515ce0058572961b0c6c4ff4b0b862a2aee2c8864094d70a3c535882d039e2abe55c8abb0d4929ae4528a6b061a1fcc39ac0c9030e2bca325c5070e6e1cd43638915056e173c4f54221847e08ec03382210c96199254dc13702991c2e5578a9b0e162c2c1448b0896172bf40e78b0990462c1e165881e960b2ae435288ef05752c0e5718aaa960307cc57fc0eb058d2bf63878ae38d86197c55c4ab190e62ac2385c0d115c62bf4184885510f60a840ea8aab0d8a1b0c48a89030e152bf6316875f0c5216042c485ff05962b5a571c0d10a76161431289ef0baa23fc3ca88710f2e215443e83950542016c2318aab0d8a1b1c3438ae3022221dc07584568e17118c38549278e1e249c4fa4afb92260c6c5784af792c20d42546c00b1519297e0e78a5e95cf010401f811095370a3c0688a9b00b62bec57b87e7030e28ce51989f495370a3c06889130d8623bc37f86d706a20c5418d826b0c4a15742da85910c822a6c57348fb91f61b0a57dc821039e1c3c57cc6a904252bde1868a9495eb073c55c4af3928e244a578c96106a52b46568845695df016c51c4aed8a461bbc3614aeb839e2642574c31d063e1952573c91311de1b5c1a8831b11b52b96273850495c716641c885e3081e1bcc38b874107520e9c224844d0a46100c1bc84bb01da289a570c4e309ba100425c85bb0aba18942f388ff0636178431b4adf83a2141256ec54d0b4d2b6e05980fc95b3061c3fb4ad7908a005400580130e8d))) (q (ReplayFast.packedGroup 6 0x215416887c70a9e21a43c8885710b60a3c1ab805b08c21b5c36c8bf91406228447786830d4e1bb443281c70226084429d80ef10ce2fc40fb840718292bfe31782cb10aa165c42f82d10f8e153c434885d0f261e4442b885b059e201457f828f062a2964160835100b6024436b86d917f223bc34186a710ca084c5a682110a76074c433839503ee251460a8c1310c203bc2308112983303240c38a1994320aea60bc0c1090e10fa5fec2bb056603343d04aff8c5e0b2c42a859710be153c434879110b60b3c16888050f8e0a3c431805b17f2219429d886717fa1d5457f86a70db224d41a8835716c21f9c0c184a913a6138c2008c0a95ff165c42f88630a9e21a416788050596215414782d10f8e016c5fc88650a76219c317879110ae216c5d88b4d0422074c0f981f718260d5c36b86d911de1a0c57f80c9182e1f9c26584a909b92bfe15a810d053e2bfa60bc59710be218c16887c7018203243f384a9129e2a3c2ed841d01fa0b1a60ac66d0caa19343d080c30569304e0c581830cda19544e9864d0f420d440618bc097fb24043568c1297f3159c0ea8a390d4a23bc4b68bcb950a0aca33bc67717e1287650e861c948315bc30e468581a21a143b8876b0d8e1c1c511468581a226cc30b8aab0b8e29022cbc2d10f8e03442a78869059621541678805084a1e4442b885b00b625cc0e381d30d0a27d45e5817f0e1a1c1c2cb86c70ed6121c5fc4685851e1a043428683121e197c36c8bfd182708445b0835706a2099c0c189d29797016c231854f10d210943c8885713ea04440bf81830b2e19ec243842c94eb24fc43385df0a9e21a42f485990c662f2c53a49bb83aa142c4dd8b82982307541064c0f81820aea577c28f15dd1c4e20a84bb0bc216641c88712981b0c7418f89509817166c2dc4c078ac2301a604c285110a2544603c5eb0c293016149828501de274a601c59d0b2a2542306c3b5076e13ec30685dc9803159c50f4bff856a19c415d4bfd8bd22fee4e4861709d615842448b6692e725cc5d84bf993662aaa5fbc567178d254e2b3895313912fd602c840717e22b042dc4bf38b320c740fb8ac3127a14a25f8c391075128562ef859914292fbe0ea850a942f17842cc8a1697db2ba41088b4d16392fae15d815f8d86197c5d841098eca1dc449f89010d8e2d845b28bed03a6071c08482b50b861e8432a8ae902be0d4a084c0c3021219445f54bed85760acc06681090f422fae574835297d317a44b44be786e2140a5f2c59917112f8e1548201058d2f8622b845302f602cc07d4bd995861714291466b8cd6199403345f18be22f625efc40f08912f7602c8a3897b7106421e4bd98be625425ebc77b12020d425eac44917a7172c2914bd189f217725e7c4a1087d2f2e3c983949793098c4e9492781a2249a5e3c1d515c928be517810e8e731ce42dc4bc3897218fa5e0c96105692efe2b585b4977b17fc2508628952b2a54410454f8a9e218a5ddc5bb17961d5239cc7390a452ed6207842d175b112447e87108a9f153c165883a95fb0a2455c4a9386ee2f1a545c961155523ee13d85a690b30a2c0e78afc8a9f2eec42a854f176a2eb42c285130a7e188c410880510b21bd442f48598516073c42c86c30cbe2ae45df4859839e2a4a2a7cbbb0aba2154432854f10be2164545830d0fce03545de880503aa23ec15d4bbd8a7a2f0c4334a8b8a9e217c4328bbb0aba208454587370d8e0764549c70f177d216642c854f10be21945dd855d10aa217454a8629104217fc2fe8a9307ba138c145817f06ae1b5c4b68a8b86ee276a42cc54f10be21945dd855d10ba12ac257849d0fce2a4c2c0882106ee216439b89da90b31b1c42c880505ae1f1c06881d90575216636381d10cc3035415d454f97822efc2538bbb0cc2153c314466190ba17542ff85fd087a0f8c549454f900a21940ea84a71776157442e8bbd0a9e16242c0830d15261f9c20d80c9087a0aec1b88a8b0d85153e43281d5094e2eec2ae885510420c3c1438bc90b1a15442a78bcf13ae10f406080dd01ca176c15d88590d86070c32f8660979f0dc45e6c50b0e6e2f2e3568ab89793129c1f183dd13ae05142714bbd849207b25ddc85d17762ef45e4885f094e18942ea85ff0bfa223421e8a9307060f941ec8a0b023605144c580e7061e020c0518011046a094410b81ee97932eec4328855177a2f0c433853d100a0ddc5df8bc788c6192e068864a97872f0c2738bbf03aa034415d86c311e6240c36c85050ad6208418689350fcd2f163ab86bc978720145e0c2cf10752ef642e86270c5a17fc2fe84ab15252eee5dd885f177a14fc4024bbb90ba278c25386250baa2eec28b843c977b2ef45dfc7c705a220ea5dec855020210941048bb510ba278c3078463177a1f9c257830d104203440e789fd02fe1c2a5dec4630196061c5bc89fd0d02071447788fd0a320dc431d444b88962b540874bbb90ba17fc2fe8bad13ce2a4a5dccad508992ede2fd85dc976b21745da85ff0bfa2eb454984ab0c592ed63148627093a2eb25d9c4a70c512ec61478ab8970b2e1431f4baf83c607a41df4bad90ba15f42c18a929407280c1ab49438bb610fa30cc619128616da5d5c83b0bde21425d4c6ff0db52e9e1a98961163d2e9613b82790c812286066899106ae007c450423384e208ca53fc2ad14fd) (q (ReplayFast.packedGroup 6 0xc04125822b197a09540f181c50b52003c4ba892102ea09bc047829904fe0c5465d8b9315820cec1a886d90d4e200c55c87c495830c545604cbd8b52003c115827f062a32ec5c980090f4a0c04448884b0f162b063d5888f1156236c46c88d51582232a65dc41902852486115800f00121e9418081510ec612cc00a48918afe24822d4c24b055a08ac180889104a6093428a81b5037615042d483490676212a2d4c5d502850d262ee85a9069132e61c98538869314e420c8392849708ac00780090f4a0c04156807900de005419589a909fa1d8c30481750eba0d2413b827b0496156a448c22b001e00243d28301055a077c528889100f2005427e876304ee05d40474c5f80b62fe25c9c00f00121e941808601096a18ac4c9c5890b020052490c58700290bae13782970691050e115800f00121e9418082ad1326050c0f184f704ee0bac1c080150afe1d8c12a817512410bae27b81e3087a1464259857f0029050e4c9822b001e00243d2830118be0bac21e84b302861d8c00a42eb84560c04156800f00120e341f183e107ca281c12981bb12ea054417585dc932708ac00780090f4a0c0453f882705de18045c984b300f204bc06080e1087a0dc41f18381140e094c0e281df04fe284c5e6899310361f7446f8bb10d4a23bc4b68a82932732e440b89930f2132e65f58c790fb12f363e4887f10f6201c2b38bcc985330a415a4cb78192061c4c84cb58bf632ce31383e70c5132c62c2830e934723bc48789b30569034e06987a08f4b0c04099860b0f4a268a657c0d1085932b634e81fa8f070cbc3c14cab8b322b4a654c4af04d618a2653c40d085932960eb87a099471f145498846994304cc0a84c9f843e194264ec6ad04251d8e3048762993708a41264a7d8c1604cc17945518aa229f233ec2f501e719f40794c9983a6071c32846978d2e063264bc58708120fb264ac5951665324e2eb85db0c7e14bc2294c91855a13ec0ef8a4e97eb10644948be102f6317c00380fa890b04cc2424b3f91fe12843124b3396662cfa540c29117e9252e2088a808cf70d9433d458f8832252a118c4fd0461162e2c583b70b1d0c96594832498130a4c6044b3f87ea2cfa540c5c7150131ae1b08c6a98070fdc6014b8d80822e32532c3f514c92f4e2f18bd286df17641b747138be61c4a5c8c365172119ee020867a991f0824385477585fa1dd244cc7851131209e156882698170a0c605442b8bda10aa127c57f049d08c615682309083180c420471990561c6261bc609186d0e560268394849f078c1274c8d860205540a7807302621c9263dc8bd001631ea645c1bd0409322635482b2990f08bc17b4c858b02189a641c5c70c29320648b861c98ff126c252801498fb0dec0ed8506945f11845174c7b917a0054009872498f3159c4dd4c77861a16043164c7587222f4e0f8890d17a611325aac62d16aa18a2639c5fd0afa189a55acab5105908d611a825086df10f421f803701660dba638c30b096e18b2637c1d90ad62b92636c92915a20ed423a832d172e10f222dc42101ee116a635c37506f623da634c60706761902633c4230bb92f0e2278591178528462b581d914222b92632c6dd118d052e0ec82b880d701ac0a54c638b7a1852630c441087e0dc424385030e66187262fc441087e0f841c64c5d82e61f3262dc5671706311a62cc5530bb9315e2aa82f898ab15bc4e44173817605ca629c5e90ace2192628c5671711313e43b828b105d313643a828b1059312e2b38c1d188d312615482ab0e89311e2b38ae4988b0ffc1fe863e98871664462417382e603f2028c0cd00a20452620c4c50c0a190a61fc731150a0ae2578caf1057530f623186849877001c00881ee9873035406487d2872701341c94a8d91de243c15985c90c351fc63f88a8c958317a42f08567158216542ce861518021d942018407127e299431b46798832129c5cc416b82d619e261bc6010c162d2a13bc27304ee070a61ac3c3002600541b6836b184a1d0a158c015056130ce009800b01cd30c640f81cf10050ac6009800b07860ac459c4c2f83aa0a9406182b68ac717ac2b18614985b172c2814857891a215a615c1d90aea0acc614c5c90c292a0e21e843f06e203045418506984f129c4cac43f087a03041b88994984b131c2294c23839a076c3d0864d018b031415a4c2185661734283419f839a19420c8c19f0322023a60fc02106fd15962f585650c29307639989c898370a4c60a4885852615b444247218e42130260bc17b01f5304e3638bf3921e2e1615a8c170c2d2c4e263845308b2175421080fb02f2190a57fc419125225145f0817b087e134e23a84d295832c4c31a4a758912254250ec5bb15820eaa432cac30b322c4a430c0e10885217e48786a490b724fc56148578bda185a402c56d0c39153e2a7883a8f270a3c10647918ace142a36fc4b91709165e1448a1c8a9f153c16788048a9f153c43482cb10aa1e4c43585e90b2e217c16887c70f22215c42d828f00b62fe4432853b10ce16645c4856d0ac21b7c430841914ea1a8c35e86d504262d345b2835116c2074c18f8c148dbf177c2cc828f08c20e443898bf517e62d9c53286de8f27165c42f8aff10c20b3c40282cb10aa0b443e3854f10d21e4c1478863098e016c4948bf9072a14ec4324aff95fe05fc16788050596) (ReplayFast.packedGroup 6 0x8ac44a809f109a159c4dd42458b5230742b388dc83371394180800f00121e94115824b112a005441384fd0c120c540cd82530ab609fc14b826f0b2209dc12285ab0f1620f455286db0dfe16d42b3884c848b066c1158301001e00243d280150ec604bc12282ea84ef08ac180800f00121e9400a8763025e092c14c84fd104e139444a827683370c04125822b001e00243d280150ec604bc14c8827062a139444a82ad0e5e0b3440b8807052e1e0c0cd824d103a20640e2872c859b0c04125822b001e00243d2872f112a0b3442dc301038a093414b81d510f50b36397855d0602003c00487a5104e0c54272822b0496225416681fd10fa136c3c5883c859b003c00487a50aba0c04125822b104e0c54272809f112a0ab43c1819b06520b32396cc470bd2216c39642cd909a0b34572850b06ee2312166c72d109e24fc16688528e5f003c00487a5002a0c04125822b0ec604bc14c882709fa2254272872f04ef07f4103c8171032081c0e28c470e6e1b1c62d85c90565081e18a822b055a09340e1827704fe081c3c581428e5f139400780090f4a00542ae8301049608ac3b1812f0532209c18a84fd112a0ab40fe872f038609dc103878b183a32f62d48ca383aa237260ec34b09b63072397c301049608ac00780090f4a22540fe84e5069615744138315038a307426d878b0e5e213260ec72f11b92b0612681c304da0a72420c6ad042107f61228301001e00243d2822b049622540fe884113b307544264841848a0c0400780090f4a08ac1258895109a0c04115800f00121e941258895013e139412281fd108215744ddccbf137625fc15d8429108d25fe36188f312061dac4ec4841849608ac180884104a907f60fe8803048b0c04115800f12fe0ab427d82010386091404f80090f4a092c44a81c50f16066c0fe84e515822104461887b12e60b443ec492d8bd224b45524ac18efe2b024bfc97f02fe08ac125830104a6157400780090f4a0ab427d8201038607f404f8895038a1e2c0cd84e505a22b0460e88751496230a60ec1fd060208ac3c582ad09f608040e181c504a615745608cbd124e1f62560c8171022207460e88ea92ff07f404f8ca305a225fc560881101a21f02560c24b0602003c00487a504560fa4413831504a6121c2ae8ac092ff07f4180800f00121e94115824b112a094c65183e9055a13ec10081c3013e13944138315090e15740e2897f15830ab411584fb0402070c0e283010336139400780090f4a092c44a8cc110f60a3c560497f902e20441bb897e99470c04004824b013e0044164c15505a203a20cdc09f049608ac00780090f4a0c0400882970336328c19482c9104e03a41f48154994707f4401822b04960c0400780090f4a225404f82d51946213265dc2d50f89066e180800f00121e9411581fd0496225404f81a3033632ea660c24b013e13940e28841048a32f42ae8301149620f265ec55d06020b2c1688a4b198221d2525c22b0e5e0c5453f85e70c2a2dfc3b585cd0e62292a420c09f0602003c00487a50456092c2728253052e32f411581c5112a094c2b3827f03be183c16888410e5e0c5453f85e70c2a2dfc5e6c76b0b9a1cc4282484190ea0ddc5e642eb8456092c1808253001e00243d28015104e21041754cbd813e32f4272497d890e25f265ec84706ee31e2272c3010456003c00487a5197a264c12584e514a2027c4638895199132466558bc689cb0024180800f0f4a08ac1258895197a264c2ae82ad048a139440d8299025e0bbc17b8975186e24de1f3815089cb09fc46f830104560ab40ea84e5041a32440f9873103861d3c27d88e3199624dc47344e583aa1a944b68bc70a0a238c27281c304022142664c8df1992206a665c78b10a132f665e8301049608ac12a81df1036003c00487a5112a237c04f88c719932a4c663c7dd198b0b444284cc3895a2362660ca930f9132f618086010c4d32ee46a881511822a4c3eb4c91841a14140f984e503852c7658e8ae88e5f2a9439786d68497003c00487a5060201e4125882683fb07f46484b9384fe26862cc8c508533003c52882991341292e129824d0aba071428244db89b616a444048658c02253226dc5e9158621943bb828f12da311c43d4349902e206c40e8c4b1031050e40b881d18a6206204fc22b06020ab400781430bb2175417882f7049605d404f81df14a20a6413b808e813f0c0400780090f4a08ac156809f02861754178824b112a17642548cbb09b60d242a0489583c6224412a44db89520cf419d88ed02aa038419782d886930ab411582f105ee05d400784d5069225d413784db014e023a1a4c22b055a094c12681b5069116a655286d50dae24fc4b68bf711c20b362f48ac2813f32ec5c982ad0456003c00487a5060216a407081430bb2175417882f7062a092c0ba82cd013e094c126855d112207140da82d1112a26a41978a4b090e21e465e8cbf051e206a65fc61d0ee21b1c1598a2d109932f64288ac186a22a3436b48958692150204fc17512ea09bc047809f023e0b0444a42cd849608ac180800f14a20b3414c89a905d516a6180800f00121e942d4882714fe0ab465d822b05de05cc03c85e717262b0442549e783c6161c4f34ac197c60b1c1678815036a095444888d911aa235c0ea8c5a92430a3c40a45a98456003c2d4829710f2)))) (q (q (ReplayFast.packedGroup 6 0x162455945ab8b86057c15b453383aa016c14785a4871f1784147853b119a075402d85a487130dc42f085bf071214ec29988cc87130d2c104810105b20e3c1c4857b9526132629d88d48713109429d838907b22624271860102fe2c942a7438f86e204042df838f099214ec27d88c30a670a3c02d81d5147227dc28344fb8b1e19e401b83e31312282c07381450c5913264608419065a030401b8017055213ec2ee860115ee218a1c7c34b0c5e04041a388c1065a136c06e87f6868f108407b845708aa0aac00384c90a7614cc296838f071a0b1c2ee858f07b2180406e83471315139624385c10b8615ec2d584db0ffa12a427288c68b57121c25384af0bbe016c326828f0b55193646280d108c629522d5c53b0b4a16a610484db0d3516962e18c89042515ee24385c10b86236426d87f7096a2304272c0d108c6290a26dc5c301922f0449a445b8b860acc15a81d507fd10ae467832d11890ffe0608143065a23321fec5c307f72c3c1ab43f98b7a170c5bf43ef919a161441743e98c0218aa1f3c4b5094212c43f843bb91a20cb446343b98af616d21d8c31b06a50e861bb89ea871727b44b785b2869325b463742eb85fe189a166c69f15d10b261498b5e852f0a2c2b78b8884fb0e44224423988da221200ec845003a0b3c40742018402070a103c56d092a18720c6c56f0c29034e06982ba829301cc06f8154828f17a45bf40bb982207240fd408d99321be2045c4870d9d02160de8202803b211400e82cb10e50076441879d07de0ff41ff8845003a22f4322838b188a0c5442e85e70bf60a8445c804f954a1b5436b86c911de243c16f82dd139a0ad430a8617180e06bc0e980af0ada11b447b401d803a013c1478599010a20ac2ef892d11720ec456383510a9e1b5c61b896d028d02164ac8aad06a1013e00e8599108a0a3c1dc83bb07620c6c2a78085117230dc16887d1009e16d42ae862706060c1441587f1039e32da027c845062a0c6c2a78209003a146c04288b901760b443e8821b076230dc18f831d051e1e741f787550e9a1aec356896d0116016402781471056073c11c808d196e19aa0a3c3030c4e15742c28bc7116102362b881de81170a3c51c82131162073c415830312c50216422801d0bbe166414788830f3a0fbc5c4856d0ac202142dc8755053224045b38296810b101c147801d04fa16645c4856f1056314445885610ada15742f4831f063a177c4228085041202341a5829d11061e741fd83ef01160fe41fe8951031a18cc53288ad1152116c16884e109b2081c0d48149028e095a0c6c79d07de0bd434c828f11061dec3bb89010d8e1ab4487835704262d3442b81d3182a063213ec599171215842b685e9063e0c742ef88830f3a0fbc1fc83fd04fa254414c85b905922c643bd87771202243c1ab861702fe121c55042c991061e741fd83fd14ca22a41ce83a1125210ac45242998bd21d2c3a6893f121e18cc233861684fb025c04c835704ef2ea42dc401d851e220c3ce83ef116a14ec45882770bd231e42b38bf916fe287c00e80210f4202645744277916a14ec45881d5108a0a3c1dc83bb076222e413b831b0a9e30dc13e87f1196e0a5e16887d084fb0c140b588ac84ef22d429d88b1003b075414788830f3a0d4436b86d911de1a9c15982bb1472304415182a512b20074326859d1959094e338870e8497073c15d4245895e0c14316420783d2078c36941fd921e185205dc2a70c020ee4046808b05e20be418281350176004410282c683bf0a1c0e7823a833707545e38905139906460ea89b7178d05ae2578628822f0a2c08b411d98de07644db41178ad62b4c63740a983fa1394180822b03be1e2c007824b03361e6c1db85a50152045c13f811d062a29fc2f382ef00121e9444a8299078a027c15682db040e09140b5848705a206440ae86170ee21db436386ad0dfe0aec109820d1676041c0a1803f012e099c4e98c4b0fb5091611583010012092c0ef878b0f360a640cd8117013e0edc2d280a9023a0c5453f85d3055a00440e2825515820f9c05182c8840f207440b8b93103105ae307834904fe0b3418a800f040e05ac0aa80c113220aec0ae86c311e6197c3b58213041a185430b8c07012e099c2b38b5b0912230a0b5c16b04da2a22103c009002203a40c8817f02a906460c882cc836b32ac572419193220d5c36b890f0c2a159c0a1c8c301a21f6208bc301001e08ac125819b03be1e6c08e8315076e1e2c2d280a905321394307809f00121e9444a82ad049a0fa40e281b506920b1c13e811702aa23b443c822b049a0714129855d1496235208bc0090022045c074411d8602092c11581df0f360a643c5819b076e139400780090f4a22542d280a90c1e0c040a18349023a1574129827f048a21ec43e8c531101050e18081c5049a050c65e885a823b183c1a48c1d023902a619480a8823b136c43e40a984560c04125800f052e09340da819b04a60f741f4809f0012004413e8775032202a40aa811d01d1077e0cd84e50602003c00487a50456092c44a827705d6081c4ba85a903be0a6412a812f126d16a613b8802840f08ac528824d0376081a175c277060208ac12582ef025e0a64401414384fe050a13bc301001e00243d2822b049622544ec8276859b21ec43e88810ace324213bc4e50602003c12580090f4a) (q (ReplayFast.packedGroup 6 0x304221894f07020e1c20e840b0e7e01bc0538015045a094245ec6c311e61bfc36c85b916160d4245cc5bd0b860ff41ab81c5039e1b5c36c88a511de243c35382b5170a185c06085d90bb6106c20e848708860dc41c083871172178c3a1805b002a08b44d3821091730d5c36c86ed119e016c51a8447074d22d640c85e3102522c646b85e3119522b62e181d5119a118402d8a309153260c47a48a5905e178c41a43bb815204041dd8895859e14f4448c3951096213c589872b8bc621221ddc34b015204042e182d911220ad415980c101921cac40d88d90ffa075425488df0a760eec2f188e28e570714395886510e61a6a448c0a90d8623cc32f86ff0db2224444a881b15de237a44ac5fb114a061c44a855d11520a3c145880110e61f82454c5fb06a22c2c2da48a58bf60d5c1a98921051e0a2c18a88f5100231042c085891645224647986d90152224440d88d9051e136c1ab87fd0a7605fc25488e3151e178c468489191e61b6436186ff0bf622441ab8351062a19042c885b50aba225631288f5096a2b62448c921051e0a2c5ac88f4910710645fa845690e717ec186894c90cb296c52f88008e5717ec3c184b507ce15f442e84f50fda146415482ab070e1caa42ec5d9086a14623c1c4430d83144c3124559982e114a054c08b13f2207404580a91072170c58840a9811627e405442c3861a12d4315845b087a16241c640a9811602a416588528153022c40e810105b21e0c47f88e70152217447286c10116239447f88e70b860b0c470856703210b0e04588e50bc6234c2ea85d70ba622041ca887300b6130c22b828f0ffe03dc16185a50952071422d843d0e4a0e0400a81c38ab2070a3c1c08b02020b6440e878311ce21943ff88738116136c4404865811602a442e88e50bc6234c43286c19192170c55588f30ed61b64361865f0d8a245434380d10116220445d85bd00b6118c4fa86c116c20a3c60384eb0306122410881f716b921963de84a908322f6c22d8b8f0bba143c47081d508552176045853b07f22382054c08b11b5007600e80a890b700744c94845803a2242415c01d18fd027e00e809e904f0074619480f803a30d2158c01d0561002e00e800a80270074009480b803a2a723e8c01d1425005600e80148f4b007452c479d803a26a23cdc01d13c51d7600e875c86570074195408f803a023a3c5c01d11d91e0e0458881103a1e0c18687ff0116136c40e47838b7e170c31389630aba23840ea8775920e0aca3b1c0e50706110a23dc01d08f6004c00583c316711cbe00e8a6d1016002c59c472d896a0f9c11787e28dfb0c14432445b887a00dc21f4347887a10fc4c48b968117022c2ef834708b51b4e145894715550d1e04585df068e1b4a360c5c108c632ba1a3c08b068e0b3c40884630b82170c29d881716820e822d5c2cf10290d1e2de85c3068e121c2d586fd094e12a442886c10fc91bf642585ab8bbe022c3698347090e022c2de85c3059e16ac25384a910361f84360c0c90d810d1e2ef808b068e116e427853d10050d1e2ef808b0da61bf4080862f0116178422d832d01821cb428083470b8614f43974347859610641a3472f9036159c4e782b48e5b022c27d46fd8bbe022c2d586d3859e20622d5c08b0a7a205227dc53d0a76205a22dc813059e2122215c4190b7e170c196843d01820dc44bd408b8dfa10ac369845b0b7e16f404584fb1099022e21586d308b6178404582cb0b551bf62f086d308b60fe446645ab8b7e16f443b887b09f707542d58567018214144be832c88b7177c2f0808b08561bf4369862f0202016c27d845b05962144253884a88b718bc2f085df0dfa13ec2df845b08320b2c42688511096075461344fb907a21dc43f88790832129c1a3c43d068e13ea22dc5e10b7e234446681d508b616943618289120620bc282855d13dd1bf642782cb10f91b4e369808b0bbe14ec43e46d38596177c2bdc53b109d10ae2ef842b0af61a66165884e8ce3073c41a457b885615ec326c2cb108d15ee29d857a8b5716fc2e181d50ace286a2bdca9308561396165884c890b2a4c46f442b8116177c43e88750a760ffe549887a871f107c2424389917e2a4c46641098b7e15ac56f408b803a0e242f085df0b861394212857b119e213c46b83950832130c4a2804901ee022c084838f08562f6c15a803707020da44798b8f09ee005436c85dd0c120ffa084c5df0af6235c3d988971166139402d83890b7a170c24384a90c2e1fec08485a9830e1bf2045c5e10bbe233c20c85bf0b86328c46e82b311e626543b5808a8af70e2429d857b07f223522bdc4e50bc204042e1857b11e6116c15984a90b5115ee02d83890bc2177c08086d90ed62d945b086cf090e116c361865f07f222bc3d7828f17da2a92299c8f3090e29da272c4e50af622bc3d788930a66230a2bdc53b0bbe22cc44b87b3118a14ce1c485bd0b862aac47986d90ed62fea272c3f9071317842ef84e50712238c55e85ab0777030406883ba871313942f085df07120e3c29988dd0b56136c0e787fb106a0c342c2862c8a67177c2f08389071e16fc2e181d5056e1b0c47989030db214142ae86250c020ffe5a4854e871f0304068842a87130e241c78bdb07fe15ec46043ff803a1784080853b0a660ffc26d87f90b56297c1868c77153a05ac31685ff1326) (ReplayFast.packedGroup 6 0x1314426820303aa304400881bf14921a94211896d115105f62fd8ba50a62080c4dd863f037e29240be847d09a126ee2fd864090c312d44304993812e08421ddc2cf0116264c1dd89bb13c70e542d449bb8a76269c16889ba934f131c4ad852f0b510eee02883bb05a2278a1ddc08b13260b441dd853b13750eee16880510a761f6453480510b7e170c2fd82b30d86240c4d3850507761f4a4f6c7ed125d278e3ea85e30fb526e62df85c31371273e5bb8614937701443e089bb0fb9022e04580510f8a0b5c4f1884b139e200c2e1853b109a07541fc88510856211c4db89a693c7214c2ef884e939f214c2f0884881170b3c04549a98a7a0e524d3c5bf1591022e4e780510b7e170c16887c10fbe269c3ee85e10faa14ec3ec8a690566022c4d449cf932601442df85c305a21f7c4d385e10faa14ec3ec8a6908560acc4d4c9a90fa526ee1fc87d893531b0c4818ac8934f1f7c2ef87da85871064161499380a2263616887d686d7126c1b549878b3e13e429c49838c061fb24bec9050a1125d6258893687470f341d1496f86760a9c163482b860a0bca1b5c4a51056002c009836b1251251e4978bda8857129c21548bd895622f23a1c00b002600543a149378026002c00a8016925f0e1c1c083c3002600541b4492b80260054005873e91db12c445ec583130922e627b85dc8ec712cc3b148b592fe0aca458c5fb098e1064253858f08aa116c31484dd0166051407348ad88020ea244ac607054e1772448c1c50a311cae024804d08ad1ca62de89688dcf237c54988c68ceb20744708a931191179647f894c8b83230425787f28b67236c25787fe89f718a42c084a30ae50ffe2c08b228153059408940518b82170c05482cf00a22aac36289150a7e0e8442643ef8bca1952028c0a9059e014442341438d8a24541d040a98286200c0a180a900a2211c549884c815302a4080853b1121050e02882cb028621d440383ff015214ec1ca84fb0b5209820a1c051015217042e1814310222aac362891507de205c1d0c46307410fbe29d8395116a16a440a414380a202a40a183ef072a16f42e1828f0b662aac36286c311e61a1c48a865f0dfe1b643b58b3b16c20d441ab8617180e13ac0ae848908c603445ae82670caf016c10845b3918a23042f188bf0b53131c22984590baa0b044d243ef828615041ca805101520a3c02d85a5039e0fbc2d48463118e23042fd85b28b53016c02880a90b82170c2d4865701a2290c518848702fe2a3c46c89871061195e463882d0fe617ec31ec30d12c516a62e185a887df14042e085c3114a195c2f188bf11a2034423185fb07de18f232bc5c10b862314471890701a217ec2c2863d931a290a2d9c4c7134a055e16084588287014405481010b8216f42e1853b051e055c5bf814311860ad4231805b0d8623cc5218a310cbe1b643b5848f0912062c0c1821106a2301c1338b5a82af0a3c02d85a503aa055c23188c282af04042e085c303aa219446f8143118617ec5188a43030e121c3fc830d0c5101460288157059e0b4c41e415782ae014427d841901520e5422984c700a20982299c4b1156113ee27d82cb0a3f1cac42744fb90ee178c43e44db8c06282c5914447894e0d1a0abc53b00a202a408085bd0b86055c02d84db16fe075422344db89ca21ea223c1570b7e170c15985a50d860a24481844705b22144426881f0bf61414184892e888f16fc165826110f621fc28285fb0777157447a426190f20b2c4254157900e049e16588028217121c221408b8b7a170c0ea82b30a6610aa028c0a902022254045854101160eec0548051083222c436b810b07f20a3c26d87f906ae05fc46a84a9151d042e2df85c309f61dfc6318c610ee20304495405181160d2c08082d9077602a42df85bd0b8601440bf818b030e060c085880d10121e1427d877f102a1f8463184a90ee21dac3b684e30d8e1cc437f8401056631f42d98a1f039a098460a410b820216f42e183f9051e23543fc805b09522e542d284dd09c6071443284cb0802287c2ae810b0182039406e8adb056a1ca445e863d17c5042e254894f088610741ec840b00de029c33a8a9a80a3022c1dd8425015216fc2e1810b09f6204c3bf846118c61dc43b589010d8e198c398835706a60ad415980510a060a4c14283150182032406181cd0d360dc444c8c6108861d840ab841b09521344321410b8b7a0fe414787af112623341ab83fd00b6118436b86d903a6071c4568a35121e1bb406184470c2a195c1d3856d0dce0dfa045c3bb015214ec1ca810b0832251422980eb098e22c436b86a50e9a205404585c10b860a3c3d5888f1156235c02d85a503a6071c1ab835116c208440c1826713a6147c60a88890b7216d435e80c301620f2c2b0812712a122c62de85c311de2fca085c8b5051e136c458810b02fe23b45ca85d50c06282c3f880150786002c00984a906d210f2085c5bd0b860ff41ab88b9038a073c36b86d9114a23bc48786a7056a2e1430b80c1021617642ed841b083a121c221821107020e1c0f989070bc61d0c53d8014920f118446748ed9162136c147817f0316060c47685e311161e9c45387f500b612a42d284e303a6071c20088bd182a07dc60589ab042123b64588b9509b60a3c2de85c30ff6016c25485a509c607140e78401114a287c2ae88bd056a))) (q (q (ReplayFast.packedGroup 6 0x22ac5b1892d11aa1664090c53b11ad00664608adf0fae048400c412b8822104c095412182420c0c18688630636192a090c0d1106204842a7830515b21cbc245c81507d30b3c4254121963e0c6c47986d911d1018e59b846d0931006656f87d700320c5418d884b0a9e0a9c30082f305e2048410d8063083e1fdc56c84630f56223c45583e90dae2d641ab43e981a21a444778a2302762aac38784870916124401285c90b9a0a8c152862b0ca215743394063862a212c18d854f0c020a9c1798121063a0c7c068883105160fa43fb8ad9196e1b4c1ab81cb03ae0a9436b88890d22018c09d43e990620a2c231831b0a9e180418a884b054e0bcc099883105e2086c06887ab111e22ac4de86d706ae062c57489df0d8a1b0c48a86b907d224dc25b82cf0c5620542ae81de87d3180417885510aae0fa42ee8487194d277e5558ca50e1d26f606888ef14461c3c24381d90c5623542be8583126d006656f87d701a21eac44788ab0c9600644318b1f174e17d415086bd0d8a062c0c186c9127e245416f8acd15c218dc23888d70cb22b0429d872711aa12fc1be89668c972b641a9884b0daa1b5c49f88ef15561c3c2e48ac311ae0b3c40a81d50991006623181390c02183c3258831168226f436b8777003126f609c80d10f56223c30788ef11fa288c555870f0b9e0a8c15281c513d62cdc4ef802b08ca194438e84988c97034414588e90daa1b5c49f88ef11fa2aac2e789bd192a256200cc84b0fee18045a0801d01a21eb43d5888f0c1e1d74048806f16b605fc0c18b67126e2af44ef8543077e07140f4801903ca235440a864b06fa17cc5bb86c5122a2ccc59585c7167d2dde15b8c2f0b920a8c31a859d1111277e300801d0f5a24dc55e89df00e60efa5b3c4a319412d6e1aa8b59859e2482339c6f90b2a19ca20fc601168200741538a6f105604cc20f4b41896e16243154b3f980618d2559c2a515652c4664c8b0f8f420aca1b2c36506c2221c4f587ca8d1b1a34096428d92021b1c1ab80c505192c2e0c08ae495ef1664486893f17b11b362fa8b21158e1dec149828512021b1c3668353056a2db406a869695d7106c5e74ae58cda195461180d29567031c559463987ee0fd431c414f860a053a14ac29519352aa655480c495bf0b4442547338ace184c3998bee89a70cb41ca892908ae05ec269409f813e0c042ed85d5083610741b682f10ec608bc0054ad38daa0d42396c3030c02176c20d841d02ea1cb4117862b0b121fc20bac2f102ea0bda023c3e30b1900be017804695930ab449d4a898b322a22560cc030be218d22f9c6390c6e17cc601417582ea04d255ec2af0262321c00940bb8ad631bc05d4ab38826290a4bac4a112e900ce019838c829f04cc0a74aad81361a5a550c58508552a761bb883295370c6c41d4a99922621ac00e824b10712a26486893f0a4a171458c4a778b2232e208bc599022d1e0e446878280c3002c03047758b9217143ba4a45948a14a2531c8cd14b307544ae4a5593461dda299c4a10a65120e241842294a31dc44c7c9010d8e27da454c1cf131e2a622e1c4250b8622a421f49f7942603164fb82a50189284e5b289f906a6284c1ab4a4b92262152454c3e70fe50a361468654837b0a9c0de43b191520ec2394c4930e5110ae300842a944723bc47e8a22901f203c5904a4984e2322a51ac0970d2d06f60de8a34947b0104022844e837b0b1c0de82f0829f128c0a74a35858e0bc4138820494370a1c1ab45e5861a179206cc0ad01b1284e1468ae893f306040c4865493ef326406949d986062cb24dcc041008a295c3d340d381a60aca4b1c96d184125765a488a992c22732407c77b12022d22397c28715d51ca606a85e914c2173c51045c38bfa2f422dfc4b10211169624e8ad68a3f0c244b141098016005408441998c06181400a405d81be01740cc811e883f0f0c39743fd8ffe18f441c43ef8c06298a032c57100ca08fa1ddc6071745022e1c381e90a31014604582d500a10eae271840107550146028827785961f120becb830a09046647385e111a1022e1dd805101160b5c3e2410980261d42045c3bb01160b640be8109107a200c1ca828f1096131c22984590baa0464321863f09c20c542c8840104ee2a92084c3bb107a022c1dd810902fa16fc2e183ef103614ec40b877f0e521dc43b586c70e620ad428180c106e20ddc51e881087df0eec28d853b13b20eec147808b02fa111431785c305661694361803f00b2197c10685c3056623cc36c86c30dfe0ff459d835102ba099c1f7410982fa0b6420f8109102a131c4ad859f0a5e2c8c22c84ab02322a3a20fc5fb099a107c649863f0a562eda215c3030c4d042616c817d0a7616fc2e181090856075415986c3120614142ae8985109617ec263895b093a12ac2cf82b0885717ec222862f12ba23542d1852f098e269422c80f581ea0d12084c5fb0b7e170c28f81d513720acc36189030a0a04242ae8627060620c41bb842b1059147e222862f12ba23542cf852f098e130c22c8119151e12ac005880e87f320c42c0893682fb05f4401851f0726261c1fc851f0c5e16fc2e185fb0a7621340ea89b905660ddc3618847120614142ae88f5130a2cfc4ba417d9006147c41e828f02fa0fe642883f90a7621320bec1f31006147c2df85fb02fa14ec5d2853112b6) (ReplayFast.packedGroup 6 0x25cc5ce81cf10ca1a6c257899f061a2a54385817f16490d8640787fa859312ac4f442998b122b5a122c67d011a0a6429d824505a219f4421878d107e213c2cc86cd0a9e02543f280d51542207c45481cf063e0c74147867d131e03543aa877b132216d42dc817f031215c420085f112661382122c67d0a761f143ed828f0f9e1f2c3be85990d9a153c15382450aba160c2be85b502121d5424e898f133e1efa122c601051e1f3c3e5877d084a1e6c12286250bba1efc243840d1872263c3868755085a10c41cd85b885330a6416888430f1a20fc42681d506ee02644ae87370a9e2fbc551855d0856207a14cc77d0f961f3c3ec8a6912ba153c14c8737131e02543df429986ee2fbc551855d08561f0a04cc28f12021ab44c78bdd17b10256257899e811b0264046881b012a14ec242425383062d42079caa512c21c3a04accc7011b026404a808d01e614ec40688090f0a17a43bf881713921d943b8893f12021b1c31a835315561c3c2ce818303160a8c0ed8c1481e714ec18f831d0efe205c4e4877112021b1c555870f05460a940ed82c9113102362f4828f128202542f4809901a203cc4968aa50b2a1b5c477890f13462aac38784eb09120a940ea853b04a61ebc04640f38a3603cc29d82530f5e19ca111c36106ce140a079c567051e17a430a877112022d843b587310d5a0c740e4805b0422010c58e40958bd20254406828f128102563258099012a03cc14783510dae243c4e485670a7604a6168884c81e70a3c1a886d7121e27242b3853b0fb1025604a877d05a21e3204ac099012a14ec426856703aa31e42148cbe812b0c7c18e828f0bd2026416887cb179e03cc247856d09d625243b78697013602541b9866e81e70b443e5851b0772035c06380f30912088c477890f180e2c4437c40f381e62f3c18f831b051e17a430b87650ee2243c48086ad04460a641ab84110c62025c2398b4d0c9e04a21dcc7cb0bd2146c1dc8489044623bc49181d30575088e079831d051e1b5c352822305320d5c2ca80970dee2d3465643b98c2e1dc436382bb0a7629a2129c36118f2224a111c6d70d4a264c1ab40f3979e17a45ec86d7121e185c60384891819026604c881b0f6e226c45b88e3051e21441688ac70fba153c1538599051e03cc1a88959151503ce0688599051e0c5418e831f00aa2ba411186c30dfe16d42dc83cb0be203ca111c253155501560c58b6100aa1b6434186a716020432079c28f0b32034418e831f160a071c0e981d5039e2ba4336870119321e8460a84130d7a1b0c3ab86ff09da0ee204cc5e901321e14404880d1032166432580d101e62b0c3bd877712021b1c48789a306a20d4c58f84eb09120a140c1822281e716642f4831b063a0c7c079829315d219643938405110a088c4e4848f0eca1a1449f845f097e2c62111c885052619b4357828b18121bdc3b2877109da152c363822305462aaa202c0d1091226bc53940f3863e0c7406885990bd203cc1d6848f0ada1a144d1861908be1ddc202886f163103ce18f831d09320344562818b06ae1b5c36c890f1246268c3418c070002228400f84890ca6117c079810c958b0c7c18e84990b3217a457489af181a15845c449af81a2122430b87710ed61b1c3838aab135e26f601587a08c971f04245c2d1100502662f48ac505a202643d988b3112e1f6c0688673091624b4552870f0b2a1b5c0e9890f09d6192a339c28f063a0c7c4de4099958a0b442f4828f128219cc04c49419652250459d4673851e1664522867306c22ea45cf873a948b011401f8043148a0842339c5e90ee60c7c18e828f0b3219cc5c44be5880e303204cc28f0b322e242b685610bd21dcc3be87cb0f9e0a6436b86db121e1bfc30b85b90912303437c809b01322f945014abd957a18240094ac5909e0a3c2cc878d108620fc4968b89063a0c7c33988430f1a20fc5e787e50b320a3c2f4867d0f8a067414c86d50dae1b6c49f890f0dfe2c64562861685330a3c5c4856d0ac22f3c1ab8bd90136025c2dc87550e9a0a6435686f904262f960e98c99018e248a1bcc4630d0a123c0688b9f06f2248e4878c070c9519ce24c81d3038e19ca488c91112451b36150831b0d992f661478b65154a0d5c18f869697a30a3c62a81cf193a1dc2166c2cd03f110a64bf842905752f3e2f4898f0ee2248a3b9c28f0ee52f06616843097530d8c1b38522974f103c22e827c972f122430b4b938722166438985b90b6a148c1e5840709da2542562cac50b712e0e05a82f896ef15bc5f241b583a215ac0da4b67885a0e7c2184b5b831619b233ec34b084a0062020c0410cf92d6621080f708a92cf610d823a95c312dc570486f90de12fa512cb3d14492d0e47e8a24967f006c3354a958c52180454a438f89460e3a599c58915612b862c1862a8033006443c499f8c02267a560c6a5157129d602481bc80330064460448b8bd21af4479893f0db21dac31a835316ca2d844e486cf030619b41e9854509121bda00cc01909160c7c18e849111b2212c16787ab111e22ac40a8921137b12640e381d30ce627243b889010d8e2d8460a467381a215b42b0864b0dae2d8460a895111e612243b586ce8c9723bc4d182b509122d0a24cc5e901a21c3c4c888f303161dac36784eb180e29d2248cadf0fad122e00c8adf0fae236424587ab111e)) (q (ReplayFast.packedGroup 6 0x12ec01f884d04470b3c40b403f8976264c04c8223109616540ec81db039a12f401f8813048a0e6225ec5e9062a0c7c18e8a9b108620fc3c6878f103e27dc3f285671456272448b8ae4844712ec38180990b2a076c0e68a51007d01160e681db03b2061c06483530dae23bc48782b51392158c42b82a503b900fe23085e900a2159c51589c90eca1dc43b5893f12021b1c37687310c7218d431b8351044616742d884bd182a011401f83a894a307340ed8a35013128be18e8b8d15d21e845174a35863a0c7c2f480510ace27243b287710ed624fc36387311652088c5158c15059e1e12515c293080e3002381c2cf102516562b389c9179a22d225dc9931266233446a809908c222bc44987af0bd201442128a2b02921c0c55285950daa1b5c49f890f0c6e272430b84bb0ada1bea515c09900b61ec445788930f5e082418a831b063e0c742a78a2b03a621944fb87f9030e032408a8a3114271a0c3d086d9142528ae02d87b1115e30643fc89f712b220ca512ca030426094c35288ef17f927de04f89f6942f061c0648af0942b0a1c50149f7803a27a6254894f13cf10f422d80dd06d1183620c872b0952253c5ed845b01ba0da41c68b8f003a18324ecc41918d926c623088ca935f119c20a84489327014404688c71186264c40882450a7a23124c9c051011a24cc461497580660e341f18250870b18044ec41498bd201444c787710ef6272430b88570c6a0f4c2a28aa90df102ee1c283b28133026416b80bb01320524168857a92e314ec4714149813225c405d8adf02920b443bcc8030b320a3c407854f1542180461888f50aba160c2be85b515ae1d5457586c7181d052604c8cc50132122c04c897101760b4402888430bd22b7c2cc828f0ee6291414b883f12ea0c5454d881f0e9626843f2819d02911d2e2ea86090c161cf6497843c8bbf16642f4890d0e7a1d2c3bc85b50b722c642b0856d080e299205dc0bb025202621ffc4a711ea0d1c2ae85d9083229dc2da40bb81320b5c04c89710bbe0b4405d8802873b129c57589d7111a26241ff88f48177075456f895d0a9e0a3c421883f0f1a214425386010dfa18a43f28303131e207c39b8755073a02ea2efc0990252026449982d10bbd25d63c6883f108617a424384a90c2e29443f2497181320144046893d85a2211a499c1d5127921be35f86d48d1310642c789a917c1026604c87c5059e1f0204cc34b041224cc3ee82d90fae014404687d3094e026429d87db101e1f1c15386010c4a14342c1857d1262042204cc051011a1f4c253868904121f3c3e5877d0fb229a404c895d0e6e1d543e386fd06061efc3e1886f017702ec35489f6926708241a582d90fae264c29d893292b30a3c2f4856f039e2dc45e88971080619f2499c051011a1f4c4ac87db0bd208243e787cb0efa1dcc2cc880f062a0a5c3e387c313421efc00e8975126610fa4d0c28f171215842b6898f0eaa1dc42dc885717c9264e10487d914d224f24bac3010baa29d404f49598bd21f3c3e5877d090e12a430b8a510f7d24f62f48b7f0ace173451589c8926703740728750925b18742dd848708021362437c28f07391a26314862d0baa1a2454b45df909a200c1228472873b15ac0e886d70db21b6c4b686a70dfe142c109839d0b7509162ef824480870114021852690570144046479b8606061c49a8b5306ad120e0bf8c8e817f02fc24147678016005459c437d86fa15a45e0414f8182053a393c30506061f8a0dac28903691c0e028892c8cfb00fc33e47018bf626620a4c30102911b4e1f88aac8d9b177c54446bf8bbe2bda33ec093167d19ce2f18c748cdf0074646441f860a107a327c30d168118ee2f18ba68c630a9c4d8461986022af22f8c60110550f9627b89e686df01241b742eb894e25d2138c60105d500ce1f28032810b09c40424149974629fc0a48746818f031c2d2c2a5056904d609a8c568ae30a4c0c4c18906ad034e363869501a60ad409d80250f41140e145876718a913ae2e38a24871700fc51a408d811a14fc1c584eb10990e2e1c5808d090b0b3c239c53d109d0e6629e88ce822f045c40f842b060616042c485a50c510e2e33e848508e613ac1bb8b9f0eee1a0439d8b210a9e025406884630fca166408b8a15030e207c08a842b073215741c544eb859e023225fc0950fe912160468485059e2132242c4850e06023224cc18316b51216239856713921dc43b586c70e0e0ddc31d4473811a0b5c1e5c2cf0f890e6e48086c706a20d4c149828516150dce22e86be859b0ddc21842458b32159c2f489c9189626845c0876505260a141f8890d127e2a4431a8043035a0b32046c245011a183c33e84250c9604041b9854f164a05fc0c3839a86e7091433e808d06e6192c068809515421f84400818705161b4c1ab85cd0a76118c40c859917410dce122867d011a0dcc1e588f30db2040430784250852153c5928b0d02fe0e6e1cd87e08853025416487e110022194202c28b196d0f2e58f870f0a9e0b2443243b9958624f450b4373848a192a164c601060610ac16485810c5212745914367901e237205dc287039e08340218b3b16ca284c34f80ba848b091433e808d06c3016c23180d10202183c21283670a760dcc2a782a1146205fc0c38361073712bc3854373812a2a845ce88590fc50d9e080860f084a) (ReplayFast.packedGroup 6 0xb3c423404382320c7418a831f0c5e06d402180f8836b10643958601096a0b0c0da40f98c021064223839901f10dbe3008419088e0b6415389d9127614b41ca40f98c021064223880310020a9c4ec830314fe24ec17983950a6e270c1638b5901f227541b74399851e016c56c8a030673075446a404388321cac3008237008612d40dac305066e18ac5ed8ac909fa011a021c41914b60a2c65b87e10ff21e043f587ef0fca016c0da8bb1054e010c3fd86a50b86094c47780c117fd0c7e1a580510032023404a88c310221fcc0ea80448593230c0ea834b102222fc00c805b08c2025460c87f282330c6c18a81190c02040418f82c902d70c140b5823310950b261cc846105920ce42024233883e08ca164c8150592200219cc05b0671101630087e30fee1cb42234339983207543d78893115e0ce21ccc82f11960c0c2538a94863f014404688bf08c20c7a08cc60102322134401884903b2016c2308c190fca212c182816a8233040418a823700a2023408c8461063e08cc1cc88d5102a016c56c804284670a9c30084b5060a17c431582f102e6154411982c6873318bc028808d0232118418f8601094e025447a834708360e643fc87e100b6010c0bf84dd09c613541ee808108150e6652d8404863f02341a588110f46228c443805b0672006404a87f2823308dc45f8813159e0a1c65b86fd0fe9034e30487ec817712242088a208087074450a403f8086236401f853f00860264080834b10360b64021882b118e00fc04c80d30a9e0a9c05d83cf0832130c08c84a5169630dc3f641198e960a5a05dc62f023202ec46840d3901e25c205dc0bb12e20a3c1c886bf15a502ee230828f00b61edc44d88b7063e0c7429d88e30b322a0457480bb17622d340e98c99171a030c339867f022102ee35186a7121a1d3c5c94043807e14fc02180bb007e026406983990a9d03de07b83cf8a760e5207bc4190e5625144948ad101ee11d423f8bdb08b60da45c788b881a704041a582d90c5e034c29d822388321cac153839509a625144948ad1016611d43058bdb08b6177427b836881a714ec40a89b1084a034c1114399902a14ec18d82238bd21dcc46b40d3902a034c02888ab0f56223c46588d70732016c1c886f30e2e1d043b883a713921b3c1e789af0df615140b1c4ed0a45034e455888f0f56205402d8338808700fc29f80bb007e0264021854f0a76034a0a4c18701922bea069c2a1063601442f480d30272052440c88970f662a944ae86d50dae071c0e986c9127e23bc16f8a4d1226058c23880c314f10526150831b0bd22c840a4877b0eee10646094043817600fc1a5809902020b6429d8395054e0264021850301a612a43a5829702921ed441a801d06021d744f4806f034210740aa80e506d905262f48773158620343c2880910261dec3bb84611202243c389835306a227240c1888481a7034c40c88b3112e1ecc0a487fa81a717a43b98ac30fc21dec0c38a3e80870e5415382db01320c7c18e8043027212a43a58223052e034c40c88b312b220d214bc41909861fb44a34223862a088c1808a7481a70c7418f80510b320a5c40088250f1220a4417828f0732177c23087551725010e18a83950086206445988970f661fec14780c9126a015436b8ae911de0312021c31d00a210942f4859901a61b5436b890d127e23bc4878ba916522c644e486cf180e15b423386f90df61a7c06482b50b9a0a8c2928043018a07e2069c31d063e17a425d880d0f0a20243f0818701920d5c1498ae90cda1a2c0698813125212e458c8777121e268c42b84951811034e06481870b321184389888513921d943b8867301a603b409644bb8b3201442f4828f126a2d84522894117121fac2b68561073230343b8877b0d9e119c58c40bb869602ec0288018817700fc04c80bb0a9e014404684bb0a7e204225dc31b097502ee29f8051011a204425d80bb108d12ee028808d0bd21dcc29d88c4873324043638b6115d20d9e5fe8c9901862ffa19cc18701923064518811503a6284a05dc31d062a0a9c028808d1022016c44388a30f460d2c1478a2517a2071441683390fe629bc00e830114fa15cc2c384ad00f2281c29d89e50452292414e80a701460b1c03f83ed02aa02cc05d433980a2023444388a30f4614ec62189a0808b0a3c49a890b157100fe01f8a29007e237c4c9804511b10cde4f3843e808b075404c804511a210641478bb1196e1a943fe88ef12da12a454140458132016c0ea846118321ff4254804506720cdc428433983aa25742a7433789521ee44fb801d06020ce419b89e90f16023c20e806f0ea60916072815484470c5418d89f70a9d01160ea8837050e227435288ef12da0aec15980c10b9a2b2c221403f808a2134111804511aa264c01f8045109a22bc44987af08321cac317824502921fe44f4894f018222a4419860d003a0d9c2a742458132213445788930f5e106439585e900a2040418a831b0a9e091452f89f70ff2263c3b8877b1392185c42b83d3090e0cb422d80e701562d6464c84b913961be2122c31d00b622bc44987af051e2892022c993007e02640808045110624cc4d48802808b24cc2d58595132600fc12289330bd2014404c862f12a618dc25c8929072a0b3c3c2880910ca18343f086390089091649980990b2a07340ed8a34807f))))) (q (q (q (ReplayFast.packedGroup 6 0x117c25e800307ea0c7a03dc76b052e1e9c453838480e30fd41cc405584d20c54212810100aa1114207845f1882190c32084b909960c9c001807b04b2099c12f83170a9e0a9c538808f06c60fbc1678101084a103c22f832700a2034425e83b102fe1a142498487088a0de438886a5138203ac082896f0a6a084459187e100e2101444a4363884a120c2d3432780a20d8c5d683648007014406884bd081e117c0b2844500320c7c1cc87170e221b1c47e80c70e1e2aac58f896705460c9c01580030da112f622f844513722b54573431f8d0a12241dc831e82cb05a40b244bb86f21c4431d431f8032274c1c288f3163d0156134831500320c7c4d287a7114e0b3c409828f00aa099c1bc805b0d4a0842241c5550aa602fe3e680bf1129015645387a7051e118c1d88183051e0344134801900aa11fe58f8b7b11e612241c24055862a153c4e982a700a911c64d186d688530a5c1c2c6d90ed60e1220fc76b1811101605f8423017205321f3c4c7184a1914297839484d309a418b8319163e23cc3b580d10f1a20fc4218981052e123c6038c0916ae2542134c84b0a9e181c1f385ed0b8e16f42e48315108620fc3c680d11556269432186bd0d8a1b0c4798849097207c434389150dfe1dac22f8a5d063a05943088405181209a2202c5bd080a0fd44d28398880b0404212836501a217b42f583b916b90f9e2a78607062a0064421883f0f1a014406889a50c86190442484b90b22103c22f86850176123c1dc816513a6098c1f386f907fe25a442683790e2218ec2bd43ff81a21dc43b586c70e0e2aac11a896687cf301c2b087650ee2152c36385cd15550ec6342848f01a20ec20b2c15d02ca112a1dcc685091e03440c58293076322841ab89230dad0dd660380d10d0a02ec247837487130e24409439987e62f7c4534385980e0c741bac95118122d7a1b7c48112a90d562478354847b08f411d802500cd0d86529864084d309a42da431f911e0c7c44f43558af2187218fc9a511150c762478804852f17b45cb4235937a1c3a119c5ff0025088e3048c8683970a845e28912836b007440f414f8292035c0eb82ba829319443d081cb0565050e00680050ea104b62e685088243121c52a411983aa0aea08bc835003a186439f40f7825a04ea046c9611435010e1498ae4807f103c0a18b1e803300fc04c81010c5e0064046804301ee0b3c4d48afe81ef0b3c3444043803214fc00c83e90032010c01f82cf0a7a03dc2a785f5109221341dc884e81ef0b3c29e8601109a045c427408d8232006601f8121011a006441588110292205200cc08d024200fc04c81010c5e0d2c00c814901ee0b620a4c4a717b60ce43604019811a00fc04c8019063a153a046c121013200fc0218149102a04041a58051011a2044119822282930264090803f0292053c2a7828f00b60c6c46a414f829e06d41cc414f905623020a4c121007e0264080834b029e153c0a482238832163c33c84a7068e116c21e83b714160f8c01983d90c5a0514073898b061e004461d8083014608d20a4c3610291053e080862f06960dbc18f4121808600fc04c8223029e153c09088130bc202344088815094e14ec19c881911ea2b1c2c28b5282430a5c4078120852f0c74253853b067223d42ae8585052d0ce62ea85fd0bfe1cf218ec051011a14ec40788c4829f053c40988150bc202344088601012a2ecc3f0853b10320e44437879a829f006418e8601067205fc56c84b5060a2b841c28a6b106224dc0a788a886730a3c02d89b10c0228041aa81c5039e1b6434181150192212c15388310b0a0e1442e87ed07cd0c7630088f5154214ec2ae8297851e0d4436c86db0d4e1bfc5d885b50b3219c2111c043007e026411182970a9d0c6e0ea8af9059307544e641498c1e0404461814903aa170424183b0852f0a5c40a805b051e2d2436c86a71472235214bc051011a17d414b8811094e0b240bf84dd097218dc3bd89010d8e23a4489880101820e72164cafb076203041ce8864852f014402d82c914c6118425385f5051e0a5c0bf84dd09722f5c31b42c980a2023452c88c2852f129c1aa86d50db224fc3418637022a12e406084dd09b2275c1ec80a50815088e11182330c020a5c40a8051051e016c1cc84b50c56157416481830316232c46a87ab111e075451c86a30d4a1a9c49f896d0e9e2fbc27485b506ea167453285f28593016c147833914010a5e1828399102908ce2a086010852016c14783510db21b6c35386ff042207cc1ff422380a202341648810808700fc04c831b0a9e010c29f8099007e0c6c2a78043020218bc1a5823300320b6420c8601054e24ec27983950446129c14b401980a20062119c099007e0c6c2a782331096026401f831b0a9e08cc0218051003214ec3bc884e84670c5402180510032180408082a704660b0c29d8815051e26c402d8b6f051e2b6446587ab111e1fdc46b80c9196e166454088a1038e28ba161c4a711ea160c2be850d0f0624c44134019811a0d2c4088019012a2a843f9882d00af061c064872e8087180402180570232106422383e882d70a2c0ec8cb680af0c5402181190c0204040b5804302320c741f48601094e18a4167830310921f9440f8461030e0a2c1ab88a10db21a0c0648cb7022a043c0ec81cb00ae224c4578b8d11990466028808d01f3) (q (ReplayFast.packedGroup 6 0x202402d870482f706843d2416787fe094a0b2c8670f6a1d7441a409181220d2c080810f8a7a0b62048c84b072a000400c8101162620fc3c68843109e2124068846306f212ec34286d70d02059c244848f06a2130460483ff0e4501560bf840f0bc60e4431d844d075212e4081840114ba121c26f40038542290a000c0190002000c473826b00aa0b3c40e80910c4a043c42c8838821f0064000800311ce10942c286748123000400c800311ce121c2d984630032000402a82cf103a0344511868116f1015600c88530003000422f840f088a006418a805504d6034400184250202043c0bf8091017e153c150825f148502fe32189bb054e02fc1ba817302f60c0c3e680fd0022294a087c4250002117c00c831500aa09ac32184b9081e03440288445089603ac04880bf0a9e2c7c15086bd0d8a28c40f8891508920e5c4b340bf8c8626ec153896f06ea0b3c0e08303040a294c29a80be81230004068805108be006418a805504d6190c4258c4101222b5c45e8479109a207c0ec870f0d8a03a648a8372812312e44dd83ef0a9a213c1cc862480030c5402a8003084a04041c780e90a9e0c5c18c810f02fe061c1a6800111961fd425781648003062c0c38b1f0d861ae436289150d0e1af436489bb003209ac32189a5099a133c3d588ab15b2101424c830d0d162adc21184630f5a22ac3d582a101a2000449b854d0122189408884871566290c219894b0042087c4444001878a10a425b8111130a01042ae80010cd608fa087c0e90a9e0c6418b838f062a01542a78b1f0d86240c3628687137600641358643069610bc4658c410996118c3d488a701a2043c048874306c620bc23cc4ab0b1226121b1c23706c61d0c2a686270c4a12bc187442f88c6006413589bb134a190c26684050f5a22ac267854f163e1b0c35c86c50d261a1c068810f022a024449b842f156e0c342c487f70c4a121c559814101260102217c8ab069608dc211828b08520c3a048c54d0b421894047848701222acc020442982720f1425b867d135a2612202ccb50c4e153449b40e980320c5402a826b084a03441c780e9080a0a9c1ba8303156e0a2c4c88423839e16aa202c2a71376269424189a518820b3c17688bd07110e3e02a8019062a09ac42489a5109503a60c3838f15b2232c0748305196a189c5338936871f269425f4363917a233411ec1d9154501560688003084a040402a8607006e2c7c42886c50d0e245411e88d114ba121c1b1817f02c90d8e00180d1059e27d440d423d80aa000c2ea831507ce236208cc4c708a9015608c829f01a2000c18a842502022aac42886c5054e245402a817f047a297412fc48702cb0b3c385411981a210a418a8003080a01442078165088a214400c88b70f6e01540c586430c8212e412f886913a60964167881b071e270438b86c70232237c29d8362871f000c06888510852015400c8315069a0b3c40d840500a2103c0b287b7116e062c12f89d304ce03ac082838f0d86197c108438f800603444288429062a0b3c40d8445084a046446f853b0409097e18a800300aa190c25c88d9030e1ff4214840f10a210143dc80d100a2109408082db163e0a8435e8a4303e2121c4e080eb071d015618a8003080a214406880190852103c211805102ca22dc3db88d90c8612e4265844b01d60154167825f1466206a214c315000608f2211c0d100062bcc14782cf1035101622f823c8773169c3204399890e0e445da42058c860814163438f858e0b3c5d2878b0e150dd6320862908f232cc313854d05d90c9e2aa82750b4d0bb61e182ec840b2e9410281c1802207042ee847d08450c7e0e0801118cd0bb6009876684d3330c3fe423d91a2269446c40e9899a0e3a01bc5fb0c0e21a2001c01900061eec45d889f080a118c001801910d608f401b86090c1631ec068889f11761eec34282cf090e124c40e87ff16c60c7c1cc88e1107205fc2c3801d060201e40a882ed0262281c0f48724806f118c00c800311b60c5443580d1113e1ef445d87bb084a040411e82a70d0a121c24987ff059e20745b1831f0732238441c817f14de0c043ae866f00de29f45d180e9006e325c63d423d8032214c001c003047a181c06888ab111e1eac4318913062e0c641dc423d800608f4207845f00a20344455888f0f56059413485ef062e2c7c47986d90ed60dd2134c00304d208f422f87ab0f5a22ac222831510c60a9c34284930fee0b3c40a831f106229bc3ae8301010229f449b84d1064e191a11ec0031156223c3d5823d080b0c5c18c847e877323cc1d8c76b085108f6231823c87330a3c1ab8991070b1b5c0e9890f063a248a18fc56f01a20064397831f0306062c5e4423d847a000c46583150c8619042668327126d08f6001868509261fdc24784890f56223c45583b904d2153c18a854314de1be41d786f7156e277c334828b0ade1b0c1d886b90932098c11e432780061a1424987f704d2153c3d5888f0f5a22ac1db832710621d7404185a70b562d8c264432780061eac44788ab077209a400c828b0ade0ec40c189d304c616ac18fc1cf03be2594387407b8d0a121c06888ef11fa243c55585c90b9e1854217855d1629015618a854f13a60a9c4b7809114e22e94047400381a2014418a80550baa179c303854f062e0c6458f82a10d7a23cc59383e700f6) (ReplayFast.packedGroup 6 0x79403c806302f607f43f088011026061c100881b0bf60324087881710ca0aec47986d9051615ac1a78815062a129c3218347097210340cf410f8bf60d2c08788ed094e1284591857d0c4e0cc418789bb0c86155426881770f9908060fe880100c61f840c3828b0ade0d5c36b88ef121e032461441fd859e01e20bdc1e500f20404167817b103622c440a417b80c601e40f282cf0fc2061c40084190ade05ec1f3881483cb000403c81cb859e20420cfc2bb0d86240c35e81f100a2118450c8449072e142a0b5c981122e244a0b3c0a5035101e61a5810100f20b62095c34b02020b6203cc12b103e05ac03c412b80c61f92074c53f1352220a031c00100c6059c2fd80e90a9e0b3c4088787100212d415086250aba043c40b81ed10ca0acc36186b912060a2c637823b1032205410d812b088e037407285d90bb608041b6410f8bf61894000881111da15f4591841b021d059e0b38063059e20020bdc31506760d4c2a786d70bde07f20b3c06302f6206c0cf8865033e205c2ba8785101220341458166833f15bc40a828b00022044254853b10320e5402885a9102611841c881c106ae067c0bf860509b5070636a86d70db607c448786ff0c2a24b42e38b72833f0a2c1a88357062a05fc32084e30b2210044e785c50e71059e4bf816682f70b3c031416783b215d46158bfd0ee2240435d835706a208ec131825281e71e84079414992920d5c36b86db121e1bfc30a8c070b6e17b41e486fa80c7018c40f412b93ae0dc44ed40638002018c42388030dfa153c29f884d03b22734361890318de11ca087c5130879041647c840a81e70ad4061814880c70d2c080806305b22144000817f108e207c42584a90ade0a2c271853f0802213450f81d90ee9032e000884680c70d2c08082d9103e0a2c1ab853d0a7e1b5c42783491099017e0ed819e8077211428c403780be079401d4001806e0064031881d0002239c00c826b006e2074212867512e62e740e783fc8003034401b8019113e22ec3dd8001154a0e140794063859e00dc00c8852807f2d3410881f7171900de01f803700c60b3c01f884a80c72e7440a403f88c600fa026c47106a500fe00c8037084a0404082810f059e0134222806304d602fc2a7853b007d01360878105059e1094026853b134e0e22026c0370196061c000804d0db9043e082803700321094080812b088a043c0b3817b04d602fc01f854e82f7043c031803682cf043c095840f088a041401b80cb02720064212834b0202018c13580bf0a9e2e74001848716aa32c44c240638196061c0008b9d00c500fe01f8b790d0223bc58f403f807e205a095c105021e00dc1ca85a9173a204a087c2cf020b0d2c080810f02020d2c01b839516260b640658849109e16b403cc53f1099018e40d804d89260d4c0268b430dad01364888352806f01343fb804d00f2006401b826b0c1e03a42a7806310620c3432786270c52128c1fc406380022c7c47986d90f5622ac44786c5122a1af436480d10516018a074c30500e30cec1538374809b01e40688019006e09ac212810100e2013424384ab093a1fc407487f5017e103c22f80030fcd03a601b84c712b6167c4f1404d81a200641358425069604043148985009a1fd405f87e7061e2c7c2c286c501d21fe205fc33b017d01362d489a5098e2a3c02680958f4a029426c407180f203440288019006e09ac3078001084a04046548095061a153c58f82a10d7a1b1436481f1122a05ec082840f08be297459b836500e1041658f88f30db21b1448a86bd0d92034401b860f00020d2c3d388a7111620bc6278063869e060c0c584630542041416e82df043a0bd4347871f0256018c521407180e2059a0bdc4af0b522694547804d02f5059e082875705ba0b7c2a4846d166904162fb85f909d501e601b87e510960064135834b195212bc04a830d130a02442ae807915561b1436189151206041445e8167098a31044ad88f904f6102c1a2816f09bd0416068810512ce0ddc4264105905e04144664167917a15f4158410583b223aa03cc9a5098e01e40b7895b04f60d12048c2a1107501e64d284c709be23e41ee840a80ab05bc1a2403780f21ff446c885108c60b3c40d84250dce14ec00082cf10360a3c02d8091069e062c0c18973039e20dc0e981c7113622dc3db88e313c6234401b86bd0d8a07c4378891500a900de58f8c150a9e00dc12c833b14de0ee2048c0d10dae1b6447786830d4e2c7c08882110a9e03ac0f9896e80f301e444788ab0f5602441bc86d681231eac455888f00020d4c1a88183050a0ec412988f30e0e2aac2e7823508c627aa03dc5ef039501e60488105059e059c36b88ef15562c7c14f854f0c0e0cec3218c4114e226941f7864109960bb42d1808f081223bc38784250a76219434d838900f2117c03d416780020d4c0c1817f06a20b3c068805108c61a142438489091e2a3c12f84bd154a0a14406880902cd041604884250202041436b88ef163e153c303833b134a190424182cf0b4e081413a8c5c820b0244000835106a60b3c068805108c607041ca86850b52121c244848f043e097c25e8aa5101a0de4082425f954a204a10fc183112e22cc3d988cf050a059e0b38c08820b0e44207817f0e221bac31d844d0972041445684de840b10945558b1f053e153c30382048383))) (q (q (ReplayFast.packedGroup 6 0x3a415d413b91fe2edc21b8624821b129c31285fd0bfe046c5058ab0820717a42b3896912fe30fc3b540f78182039c15d830d11e621fc3b58be881e70c8416e82650c6902e601a80c1038a040c079887f05761b0c479865f0ed603dc40381370a2e14440868745017202dc21e85dd090e179c30b410d806a00440864137806a071407080dd0f921d1455c81e3168903de06081c5057623cc3b5803503ce078441187450ade02e405b875b0c2a21542f380d302761772079c10301e603da095c6290c4e32cc250857d1561040e01a81c510f6085c0f681ef1876150428d8103021b039c083c2d1107903e631680f90c51040e0d58237100e03043ca887101c200743e4885500b60a8415b86bd0d861b2432f89031572083c2748291050607ec34e86a10d5e01f4112810310fe17bc5b44103896a253431680f98bfe216a07bcbb310f103ce2fe85ff156212c42c1862c81d3159c4bf40cb876a0f042c640af8c0218a2054c97906e502562538a0d11e9001e03d813713da001c1c6407b883a106c09b407982ba02a203bc36f05f101c607981d717f901a6263841908aa2a3c26c816d02cd013630383610f990096000810100c6006c01288110256205431785e50f0e17ec253847911ea0e742c08827098a310404a8b94804b0b3c01240438bf60c0c03840258036018c0128031109617ec23c88f50b0a1604223841b056100c62fd8303085618a42c082ea804b000407c401f861a193c27d86268037018c11b8031101a20243c2881b0036153c00f87e1030e01a200fc031102a032c2548043004a00c440b801b0a9e0a8440d801f102617bc3c28809101a018c11b807902fe060c0c584e308021dfc05780f7116a287c06680c305ba073412d8898804b006c2a78319062e0c540188043102e032c09c82a1103617bc3c28809101a00042b38969004a22d43b885d503b607343638641182a16440c582930291010e06584a90062014400f88130036153c40d87851012203403182370a7620642308391008601e40bf818309c6137405784010972040c083804d089d010e018881b0196007c409853b10320e4423085010952014400d854f0bde1e14404880d00020c5c18c804302fe062c1a6849909c6137432c86e1080212e450f856d0ac20ebc20a8a470892307c026c6770e29010e00d854f06320c5c18a80311036032c00f8813095201443c28809101a1e1c031823700f60304066894f111a110c20e813d070e0da448086c70356306c1ab401f8062206c00d854f0bde1e14404880d0196106400f881712d21dc448086c7166200943f0818713fe0d5c18b8042804b17bc4b487710d8e244c060894f1029007e0658031102a0f3c5c5401b8062206c3c28809101a032c03182370c5e0b6c0268077102603a440b877f02a61f840c380c9003e1dc44b48c070c3a215c2e48495056a0ebc36288f30cd21a1c34986d906a60d5c012801b0219054e19d82a7003a0c0453783bb14fa1c6c3b18b2281d300c403b8813009a0cec303881b0f0a2024406862f00c608dc080805101d21f8400f813d8a76190c32088190972164423083910279007e0c38901003e0d4a09ec7170e822f52074c33b0c0e0c0431883bb01fa14ec0de4077809a0cec3038031134a2052036c2a7003a0c045378337096611ea026c12b00630b3c018854f01d214f429f809100a220fc3c6884310a221345d58849109e159c45a8a2b12d20e4427381db039a1d943b8890d0eae240429184171662166c4844037829a282426e4031827a032c0318031109614f410a853f042e08643c7883f0f1a210c3f28851109a213c2b384e718c21074026874700ee0c543ce839b00da00dc39b8be680ef00143038c4102a6190c320806d00ee132c00585a1011d01362ed85d9149d00c6425813d0196018c080803101ce00440264031819614fc10c82170a7a04f4074805100c600c40a98315107e1e3442187e5109a21244278187142e0e6c230839106a607343a08771157e21442b3876903821a7c14281f882a7001c3038c410c8619041b78153001608bc2a6825082a70edc25285a708b608a42ed82f8809b14fc10c82170202030430380e7083a0abc2ee813b0aa6155c3208975062a10f424387e5030e0134428413d8196018c425853f0602007430384a90a7a085c10c813d088600cc14a825702a6093456e82e90c8104f607280dd0e8d03a6065810101d101a603c80c900d104ee29e853f09fd043e1578b828197043c065407b80f601e2087c00103950096064806901da03bc0878357196e1b5c34888ef13460ad424a82a30049007e06480691202007c6028356821f0a1414989d280d3244c18c816b15e623cc24a848d083d006e142829313a6058409d801b00d1007e06489010d8e198c34a835705760ad4086828505260a8c152801f13a619240b08665027a04ec24a806881ef02bc06682a10bde014436586c911e61b543b289cd06a218541428885182a10540d885d0815f0a842f7891302d61af447986c90db21dac16f83510472185203dc317063201ea012c65311ee1a3c01280f680f70a842f78051122605ac57986bd11e60a4c364876b00fa301c30a86b3110a1054236807b05c206cc1124079854217bc1a986d50dae1b24477890f05ba0b7c48989cd130218540d78547015e11b406681dc80c7) (ReplayFast.packedGroup 6 0x236c01888310dfa1fdc56f87d710f2015c031428d8d8e0a3406289f8852718542f7854f0c3a11ac2f385c9180e23043d5888f11561f5c0128209051e0b6419d8293106201b43fb8769126a25841b3406d813e01b2149c88f1156073c48f8cb70d861bec35c83d5047d05d6008822b003a05d210ac2370b150016002821480db00140364285800a0cda04fc005013d09e60028b8e84eb00145d7426b800a1f42132c00506d9097e00287a4848b00143ce4235800a0caa047c005011d06d641d81b50fc9086600280010eb204041b683b306d20ef41df844103ae039c25480168403156422b41fd8a360c9a086c51b0219058628d81608357146c56e418d8a36229208bc3ef022d050e4c38116826f2f8c08b40898a62045a043c5a3022d01fe2cf811680d314ec08b404b8a36169a024c539022d00f62958116801f13e408b400d8a360e52003c3df081500163c782cb001e001400687450032001c0078005001a1d140c6878f05a20b3c0a18787002e01fc04480870002257c0078005001a1c942fd88f500b60a3c18d87b10a7622f42be81370785006e3638b1e800f001c3cb82cb0f1d001e0078005001a0064392807f0112021c0d581430002257c3dc818d0bde1e3c0258799007a012400d82a103fa1dc430a861707a601a400386d50dae1b24477891306ce2e14064871d0bb6125c163846d062a0b7a003c18d0bde003c0a181fd0ee2185430b83d300020a84028878f0f321e7c01e8b3116c22cbc32a866d06ce1abc37186bd0d9224d45bf8c07092e1ec4234846d0a76001c3ab821f09de08920fec7990f3e00f448086c716622d84597821883570b443c7418d8f1e0224043807f0096003c0028049001a2714153896f0f7a0b1c19480190e8902d605a81e681530764054416786de1f32003c2d1000d00ee42b8c07040e23bc01d41658c0e1904321816514a60bc417782af06dd059600882ad06de0bca09bc3c1026d045e00382d1109d01a62f7818c8077031437c40078fb6001c40c81fd05a621f201bc5cb1335001e34c803702ce238c3ed88d710fa00044628007090e12a411a87fa800f082446b87db10fa000446282d9006e059c471800702fe00ec0d0828f048a1cbc57988dd10ce1d2c0b2403b800e05fc46b87db10fa0004462801911ca1fec03480370fb624d436c8683120e27ca003c7db10fa000446288d70032082416c88e5006e138c200803b000e1fec1478187126a2bcc36d88670dfe1d24634403b91ae282c100400790fa006447288d70fb6000446284dd0996138c5ca820905b200dc0b388e30f6a091446e819f04ca07140e78835000e00ec21e4007906a1ed41ec892f171e102c08b87ed000e01bc21c814c806f1f6c06888c50182235c06487fb095210fc20e841b0bb6267444684430f6a06ac0e281cf194620d42898381033e24bc39f8117045a29ec2ad82790f16138c01b806f081506ae3ed80d1118a030446b80c90ff612a421f844306e2106c19682090f6a1a6443e801911ca0a3c55c89070a82016c35581ab0de21e2c1d541678fb6235c34c887d000207f400c88c504122394253898504be099406081670a8109965f587da84bf073c65185851069096e516897f0571096648e81d90ad62a1204bc0970751095e1848c84849307640be42458ace140440c8ca302f902ee2f680ba848715bc2cb42398c020bfc314423590fa07f44d186d71269087e15082e080bb03fc02e421986ce195210bc56f138d02a60548aa2842b106c21c803a840b01cc12242018c0a180c49541fd8032009447241fb908a2d3a01dc5d9083a00ec1b641f98d5a24041a8820d04260574133838a83df030c2d241ed8aca0d5414b86f883cf120450441e58bf618a20f0c60318b219020eec4c7134a2f6c301836a8313301c42b820712a230240c441db8c0626d20bbc1771045075e1e180150016004c1b4836d087907362bb823f07a2142a0e5c05b0635070615982bb0542032442a83050fd105f645a87750b9a05f20dec59b03ee14a20ddc05905220842095c879094e0ce4312812b0b0615f428986230dea2ac20dcc5870afe2ac20d8c1cf041906ae287892f0a26180c2d0864104e6156a0cfc0e5070e110a0bdcaa1104505de2c08b32819f033c4f04103839e040a0b3c4a70f05058e148828312a1058630382f1064e19020a9c15d071504de09b88fb1881052625085be827b164c0b1413b8542247209bc4c512b504363e68a4912dd040e02d8a1881ef208c5a28af481d3006446480010fbd02e606880c910ea12d43f44095842e201c05c803501820714074887b01ee220408187c905761b0c32f8ab9026e2d140738243049202d443c851705b202543e68310820703dc44080e910f602e401a80db01c21d1427b81e30372145409d831281ef03a443d80b9006a03dc08180db01c21d140f18312820703dc43f85e901d221ec10b880700a203040e2879510e221b43e482bb0d7a1b0c479893f0cbe1dac55c813713921b3c603829105061fa42b685af091a254431a81690c6503de074887b042e201c01a80c1038a03dc15d86c30cbe04dc07380b710f20b0c253833881ef03a443d8adf0a2a0432074c217017200d406081c50a0207b461d824901d203dc56f810d020621fa074c0b9042e14040f68249006a07bc0dd81b9110204ec06081c510fe)) (q (ReplayFast.packedGroup 6 0x71403480cf03760d4a067c6010a9e0a8424380d1056e1b143618687122a197c02d846313ea0444107842d019e056c0fa867a873323fc00c839b0732201a1cdc8ff0c02153c03081c5024e0e6c00c8b0887372774361865f07360a2455c8276873700641a8439991fe0064300854f054201840e28b45160604661a887c88077046401d42b982320ae2031c11900c507e608c81f883db04640f641638232058a0a9c11902a500fe08c803e872b046447b438f82321262129c11904a50e2e08c838a871b046433e438982321a5a1c2c11918d50e0608c8c1486f304645c8437582322e320c7c119031d0db608c895086d7046437d4221823208821b4c1190ded0d9608c86f886c7046432a43618232289a1aec11913a507ae03085ff0bfa160c009800b002a23fc14e857310561d142c282d303d5018647f85ff0bfa180400c854f054214fc1ae80610b0616145588b230e32073c1448b0306a70b5454b4061853a0d4c2ff85fd0ba6146431683e100c10d761a9829d0bfe17f42e989570ae50d4e29f88ff00320a741a98149829221d21a9c5d30c3e1464310853f11fe00642ff85fd06a62c8c40383d906ab0d7417c43538ba6187c28c83710c4218042a788ff003217fc2fe835306a20d543e487e9173e0c3435280f686ab0c2c18487bf0fc62e7c0e7828915810d4e1a880d505420ad4362868706a60c24165881f00ae1f121a9c0d515621f241ec89f502fe0be21a8c2d105aa20f21a6c7e501aa211a19cc0191561039e09c80e6853b060419c4149829204042ff85fd0ae620442c18c710fe630e402b882d037627ba0a4c14905aa1f4a0a4c5fd05aa052419c426d94f608b4136825500de0a721a4c7c30002208a1a2c26108a50cde23a847d0879029618d80a5062d0cae130863e86530604314404187e60102079c5f501e509f62f1827c809b0cec02643278302170200bc4e1002d0c8626f80168637137400b431789b2005a17cc4e3002d06960d28016834f069c00b41938326005a0cac195002d065e0cb801685eb127c00b42eb893a005a170c49b002d0b0e20480168583135c00b42938996005a146c4c5002d098626380168467129400b41dd895a005a0ddc4ab002d06ce2548016833b067400b41a18342005a0d1c4af002d0606253801682fb068c00b411983661f3c0dd880d030221c400088a300b6006445d82d907e60fc40be86f307520e942308371114e005c0ee8419058204620bec17d03661f3c0c0887103762034356806915de22ba0ddc48502fb06cc00b81810f9e014443880010032228c45d80250376229c230817c837700345c541b385a2210a0c4c9a5002d05f61fa83f307e2016c1d486e903e2243422485cb02f90606165884282fb0fcc1fb8522813f007404f828481b301f447340ad8496201a004c0110012039a03ec567009f07540be403188c22fc200bc26107d2205400b88ab111e1eac490884b0586218c0c08139009e0c5c18c80ad06ae00c43b886c7031100c600b83e9102a0b0c4318181051a1d343528711124202b41ab87ab111e22ac0278319062e17bc1508b7f11aa014409c8031084a0a4c11b8c070c2e1854243856d0df611b4234846701b21af43648757043e06cc11286b10d6613c403e809b037614742dc40d98062014421283e9102a223c3d58913139a030401381c7065a01a411988cb07222d8406c8450851b005c161886307d2248405683570f56223c4558815109606040278319062e04e447781899226273401381c704662d844c640ad8586218c3d5888f1156005c1f488150302013c18b85ef05422dfc46a8051027200c42128293046e1b5436b86c903e223bc4878913139a301c30b86150182009c0e384870ada0cb403486fb119611b423484670722087c22880ad153d013e15085ef009d060600b82c310c60fa440a88ab111e1eac3fb803b80761b5c5978181051a1dc40c442c390960fa440a80171156223c3d5801911b60b0c3fb803b0dae24d44c642c38676181c018806d052500ee487803a85732d84129865906ce23cc3b5861d0c2e15b45c340d797fe326406b8b0e806f0ddc01b8430854b0ddc219892512250a8e153833b02c10a4e56f88311096005c2b787d708460b3c165881510f200640008bb111b6217c1494295841200920c0c31903020d4a119c7ab111e22ac60a869682db03ec0bc816d06bd06c62be898481f30a240d8406392020d5c0e781f8802f005c018c26111820004248401791b200c400c887905460bac00b883101f20b543eb82d3102a08cc2ff89370b0631c403187f68467016c0e789990fee03241448af9049503e646a801910f20a9400c887905460bac00b88310472153c16a82950fad005e18480f9101627bc31480170b1208ca14ac05b052a04ea151c01910f217f412b883113321fdc16a80630fad0a56361865f0571018e00c80c9052a21e2018c8d911b623fc56f87d70062153c03182c310f20a8c01242c38612095c17581e4854721cc3fb80c915b20a8c46a806900b60a8400682c285bb10644a282bd13050b0e51d8a3101d625144d842a3841224840e5406391b6236456f80310a9e1f5c41882a310f2018c0e78287155d0ae61448a38854b0b4c40a42a38fae1c043fb80c9052b0b4c40a8057839e0a24571824a8063236c37e803100ae0cbc17f816480af) (ReplayFast.packedGroup 6 0x1efc61c8aa10f8e1f7c3e989130d8a2454312853f090e01a416c800d01561f54130807782ae0622026c2770f92006447f87df01521f4c0c08067009a23b40d8851304920422026c2770f92006447f80a90fa6019c0c08329046e1f7c3ec80cb00ee12141a38419083a0e4c16c8117021226241ee844305f20c5c0a2836f061e00240264077879609dc3e4801901521f4c47f80670aba06043e081d109ce1f2400c88ff0fbe0b640cd811d132a153c14f841d0dfa0cec634864303fa01da054c23704ee1f2400c88ff0fbe02a43ea8261031218fc0c687d9017e153c19d87c4831b09ec13b87c900321f7c1a180690a7e06ac16c818d066102a613b87c900321f7c47f80a90f7e068c4cf86250f8e02fc3ec81b10b06042414686430c7e09ec0258068817f08f4482813a815311142128139187202fc05487d8817f08dc13b87c9003223fc3ef8343061e02fc3e24343848e31cc19b4339884e1d5a19bc2eb0376042215fc46706d508965968078835f06bc112405584c20152140c5fd0a9a189a04dc2f5013509a62b78b7c83c7078c03c425f85122dda08ac0250f8103be20d81b910b9026e04d81bb04d1026e5a581a30fe1025e04d8096807f178c1c881f1121a1b7c31d40278722118402d80ef14060d5c36c86830d4e1bb408a8b4d17e2009c203803e82270cec03640ef8bc6044c33f81f117862f4a01fc0ed0ca203bc1b18281007d050e14682e1014a097c3214117822e0afc0a142fb85f601e2163cadb058d0c662ae856b085601e2184c30900f109f61c8827d089e1054077836c85db019c2fe85ff067223fa0cbc0410c79064e0c9819685bf06cc17c42dd883a106407f42b9834618a214cc07f0c8d011e194862d0baa17f4023843c84a717ac2f68364848f01043144221855222e2062c20710ae03146038364841f2d841c0418d8346261202fc05f06c901e65838079031a208c1238221100201f441b418d80f214044118019048e04041a4882d0442200447f8329041e019a03cc24702020d24416883300d201e4011883680f3208c00c824702020d244168839044220044198069001a06944178391031a2d14412878900f20af4129861d12921d943b88183121a24040de82b884a70af41c8825308c2016c14c8403079a287215ec5eb0b26273a14cc46107220a64641829c80f31e244128247104608844008019107204041a4882d106601a45a2800d034a0634417839104a611842b6856100f226bc14e836506d6105c64c8cb684a71c5c38a89010d8e1bbc1ab8367037a094a14ec461072226bc226827d06d203bc39042998eca1dc40f886c7135e0d9c1b240798ac215b412382211002016c00c8839104a1e24417818d0722118440f82990eca1dc448689010cc606f4552835700f20ae214cc9810c2e153c2e285ed18d20d942c88aed06cd097625085ff08360d1a124c4a10de9091e3e182d1103d088600c82951071083e41986230aba209452f824904421af436286c303e21a1c32f8903048e0b543e180c905320dc40e48a9d00b60dec4168ab9041e2f6c12e8291105e0dd4230811085331b0c4818bee848f297c41980510aba091c5f7850506e22a742e5882d17b6110c417811b168a28e41cb839f16e60c6a124ca5f1066157439387e310420c2c16486c30cbe240c1238bef06e22a74430882c848f208c5d887c28443207c52f82bb01920b443e1421d833a06cc18d41c389fa070c2ee41f586d21c820f6c2a11421069620c8344832b06940ca808e83d71074132414f921e053c0f64055831218fc0528055063507a631f864300ab097c122827b00a905be0b7808e839b15742b385190ff1069e2ba8248834323bc4b1402b83662322014c02b00520aea0a7c0c7029d065e0d0808e82f70bac0dd857282b70d0c149864282930bac3144125832e069c04740938bde246a010c1d50eea0b2415086bd0d861b2432f86b9120628e411d823f17de0734010821d071a024c18c8221024a0b7a02bc0c900ad02e62c082988047008c2ae804100cf0604312402380c202e400080190292056c46487a3110e20b401281cf0806101c55c86a50d6a23bc0ef823f0576008c06480c3064e1fcc033899f0cce327c2a7415b8032056c200804103020c5c31285830afa144c19b8c7a82b71004476818103620c5c14681d68293018408080410292082416c815b02f61d543a786c70d5a1bb40f488ed001a07ac02d8031105e24a44a284cd05ba0af417641eb839e0aec0c080c10f0507a605c800115ea20b20bdc0b90b75056e0a480b9003220e40e78bba82930064012865a81730064147828b004a20e2030c061025621d2030c11900c2161441180b900ae033e29f88068173034408c40618082189403080b90231018609580690082189424388750a7e201c03086c5122a0034055887708ee06ec55884f5019e10b42318118819f103422b85dd057a20f2055c40f08ba10b2030c24b02f6292a020c53f11fe006414e814911fe00641cc80cf100e01840f488ff0032078c3a280ab0c02153c15085fd0bfe0ce40f581c500d2145c0fa862d048e0c341f687e9080203541a88a4b0f921b14361805b08c62c0c49386870de2197c088820f04ba0a440ad803100820ea20fac5fd0bfe06ec19c40cf873207ac2ff85fd13de033c0dd8b22819f0e640f589ef00c2)))) (q (q (ReplayFast.packedGroup 6 0x6040eb40e983aa0ddc61040df863602940f4409b83421a9203ac8ef029d01ae2438a410ee2240447484870c0e29043b686ff062a19042c8856f051616d202ec3050571002e15782ad00160a9c3a3402d8272026a005c0df033a03a403582af054e175c02e807501d2190c06f8189051a0a4c07f808f023e076c016800b03ba053203ac05d01d2037c0ce806b05ca04bc099808f03b6002c03a81dd02a901762eb80e901be067403582af054e020402e406b848a0b8c173806a80bb03a40c4805c811b023448f41ab8ebe06ec1758b4702ee189a0c1c3770e65052e0ce8042818f1af43b280c681d30b540118019020d036603e8806816b038402140a18086027e0f582848073144c124401d836600740fd80a1050a07ac0728073040a110c0c98039046d01c6114804280db06cc0214023804627ea015c0b50641008e429889f0f7603a410789f10fbe0004147802b039e01b4470802311ce15bc04f85c90c2a1dc448086c70d7623a450d8b6103be060c1318070813f15bc15982690d8623cc2f685eb0d721dac11f861d07aa0daa011c7df000223241a5802280db083c42980e913e21f7c015828f00022324021889f01b215ac25a8021133e21aa015c0011192010c01588e1068e0362015c0011192010c028889f0f760894473802b013e01b40a581ad035e0cb436a86d703f6234c0f8890f10d6301c4e688f103a6071c2b6806906f20a72036c043013e227c00088c9044a239c015828f0d8623cc036865f0ed6175c2ea85e7180e18542b68bb100b60dac142843d038a0844232892f03e606aa0d7c001119200ac1a582090296067c4a1843f088626744b5841d03d624bc1a1827504da093a0d6c0011192052c015828f113e1eec0d6406d813e1eec44f800111920894473828f0d7a1b0c47986c90cbe1b643b58b61154a0d5c603831502ba01b443585ef11e22cbc2b6838f06da1abc236821f035e2ec204fc00111920894473802b04a623cc36c876b154a260418a809f10d5094e00088c9044a239c12c856d00560a3c44f87bb06ce052c12986170ee224040d6c1ad06ae21ac0bf833684b300ac00088c9044a239c147889f0f7618744a4877102fe240436381ad02960cdc435402b800200aa112c2dd008212d41124227921e031a0ffc1ff044e2a1a107c28310a503a642982590506083c470834b11ce0b4401180e8841f0a3c0ea8cb7041d008e020806705a201a414d80230fbd096612c885285070b2c440425b8926035412d4259913e1eec165888101521b5c49a820e815323bc054420f85a21f7a032c289039e01920cbc197008505f60be8042839b0b242a741cb84d60d7a0d6c9cd03a6071c5978b31041d06560d6839481af26bc1b583c9074501c61c4807106c5031e0638297063a301c06b8364831f0a0c0c7404380860b443f2418b84f60652021c7bf0fca0b2c3f4837b06d2062c3fc869b06fa0da43f0828f03962ec43f386a5008623bc4b6825883171efc3f282cb0fd200043f9837b06d21f843f587810a0201a400681a50fea0e440e680c3851e014402d838108c200040c5818306c61b941bf8bb1169a074c64c83750186105c5dc811086ff1a9435588ef0de22fc41d383c700520dfa1c0c1bd03ee21043a041cd86d21f8402d80010fe60a3c3f5878106ae009c50186d70ba6179c2fd86030c0a071448787fd125e073430a437d86d21f8403e87fc86f71ffc00c87e905961f921b4c2d705a61efc3f4829500321ffa062c1e30189052e06080e501ba2a64392412d8aea0ddc06881d9025a0e842e785cb12fa052a096c1d90aea1c3438486c7120604b40a543538676181c0364273809a1f72009c015002509be27e822d0ab5095e2c181bb1309004e009800b04321d4211bc27304de05120b7c5fd04ad01e60b7807881df03bc03c4113822601e2023c237008d032e11b80ca832f065c03c4023846e008a05cc0b900f1022e0458078813f027c03c426d84da01e20bac17500f101b6036807886a308dc6264005800a01e212bc25700f10816102807882cb08dc0b241b9837201e207bc23701ed06ae0d580788087010c03c401f803e01e2111c22300f10d265508078868f179403c401d803a01e21a1c84500f1093e1278078866f19bc03c433187ca01e213ac27500f10c4e11b8b4484d709ac03c430f94da01e2186c9ef00f101be0378078844f089c03c4241848201e2117c22f00f108b61168078860f160403c43038afe01e2180c2370b1901ce0398078845708ac03c42dd861a01e20dbc1b700f1095612a807884a3094403c42cd8b0e01e2152c58900f10a6e2c28078849b0c0c03c423d853601e2114c30700f107ee180807883cb08dc18941d184f6012a0d5c4fd14f5066e130831a831b005c18d83db081505be020851e82af08a403c4145849a01e2050c14500f100be0d980e105f2110c08f80a1005d05160d9809e82130a4c16e843e818b07ec03c40a9921e031202fc289177d013613b87c900321f7c47f804d00f2017c31285810b12042414686430c7e0c6c052827b02dd017e0a287c7054202a43ec877d0f96121c0d18181066e1efc3e985431872244c36286c3122a240c1be82a5059a172c21384130822017c4bd4145809a01e413b87c900321f7c181842b03ca160419b40a984ee1f2400c804d00f223fc2c28067032e) (q (ReplayFast.packedGroup 6 0x1b2436b86a50dd61d345b68b2f06ae0e2c36982110b72148428e83a506720ea2010c0c30366067c04f80c5066206640f18221055210e40ad807b03fe023c0c9806f02990076004809900460d2c29f8115051e004c3ee801d0ade01a416c82a318d207942c881390b6a009c3aa401d801202640118607069614fc034802100ee023400e82d901360a9c19d8c6913da190c0fe841d02cd00860048099004600843e2403391de089a009c00900260132012c31511d1004e16b848b0012026401182d1004a004c021402584ae17ec0d1819d0362267c18d828d0561004e004809905a2009436186b90cbe1b1448a86bd0046004c034800d003e17ec1a580d500660a6c1a48625090e02ac424826103120cac22c827b01e900ce06a878d121a07c4147800d0012026401180510696073c07c8065042620fc0fb805900a600cc424863b08ba0e4401f8b2b027a295c0788360806701541a28487081a2d9a012c013003e002404c80230bf600940488349049601741a64025856a247c06a81968027002404c80230bf6019c01c80fe80130d2c0808001003e00640118025041200242fd8067006623b42be80c3002500ce00480190046018c01281cf02be0d2c08080190046009410480090002007c16c85fb00ce018c0658181049603040bd84431312040c00940098012022400c8023004a0824000801f02020d2c06182d901fa02940098b9b07c20e0c1ec82f9062e05c41308033013e064c1a0813680670404000801f0032008c004834b004a082416c80fd0112030c0528b9b00260e0c13c83e107b20c5c17c817104c200f40bf83e30066010c0d480c90106028c3978311036d00f6303833b18d204dc01e81eb0bb902961a581010032008c01282090002007c16c8089014a121c21a81b3008603240b5854f06760a9c0f040a58032008c1a58101004a082416c860302b6053c04780a504c2040e5cd8393022d03f61a581010032008c01282090012000400f82d9018602240348387125e09e43018179029e27b40ad808f083a10d413280a501fa040c021836f0192061c086872f0a9e0c4439a827f049d040e000801f01120064011834b0202009410480c3125e180c16c838704f227b421a815b029e023c052841d04ca10e428b819305f2100404e814d03ce044c11881cf042e07cc4d587928187181403b40898206030c0448001003e0324085816a82070224000801f01bf010c0d984428187153c0448019004600941048001003e040404dc0230c0e0d2c221844101be0b640d982330bb6107419d815b18d204d4009408d8c0e0b641a9833b18d2190c0fe810f02cd022600c8001003e03040118025041204041a582d9011a073c04d89130a9e181c634833b0226190c02189350dae268c243815b031210f456d841d12de0dbc08680888137000400f828f0d8623cc37f86d9154a24d41ab8315008605fc0d982df087a10042ea8abb0b7102361a581010032008c01282090002007c16c828f01820aec65b89910d8623cc021817f0cbe1b6407281b3013e066c18d820d154a0aa414981f3062a0b1a004c0190046009410481010696002446f81d505b2023404d80c117d5026e00c8023004a07541478001003e04042218761088206cc0ad85db083a106402180fd0192061c15d86c311e6197c36c8c11146e0d3a046c0190046009400488df03aa0dc404d8bb080130064000801f00460094104834b0012016c1c3837100460404028806901be0b64287800d125e09e40d28603029e1774468815b081a10d42308391011e0e9c0528b750dd10026000801f11361edc06180090366110402184190192023446840098186000400f84370032008c012820902020d2c0d9823305c2010c00482d91696015c27a808b13060aac10c40c38002007c21e81c70182000400f8bdb11a2226c3db808d8a020064011802508c20234034839101850236000801f0836176400c8023004a040408189fd011a22420e3c0010886007a0b9c28d0045050e2ec84390a31018e000801f020217ec031408d859a0c0c0094063809a006401180250412018c1a5807782860b62031c06300260a94258862480c70c1c033404b83f6010a013c28700c5007e00f80690032008c4238027001a0d1413085d500ed009e00c8023003e24f43e98025108e00842a782a100b60a3c28088870f4622fc23083910186009c2e986030c0a15cc1ab83fb011a1b640e282cd0dda283c28c4027910e22fc49e87d30032008c012801f0a021e8c1c880c3051e009a010c607067631a40c481fd09061f340258173174a25ba00fc01f0042230c63787370d5a211c0ec82d10032008c3e98bb10049008600f88c30ad60d2c1a880190046221c0e3893d0fa6009402b804300420c9c4cf854e838f230c463807d090a2042078c0f106d9007e00f8045927a1f4a00fc8c30032008c0808295022a075403e88c70bf6007c0228042835f098401141ad88360b8421f415582aa010a045c303011506860e78268810b02142ad402d805a010a07fc0670b0615f407f4179883209840d284550c06260c00681790531065611989d082f305e416280bd01f503364878c0703de185c4d1861d136617142f680cd0ada0acc0ca852682f70304064806d0659053e1a081da826f004407e813681bf0b84146860501bd047e0c0817a81ff) (ReplayFast.packedGroup 6 0x2540608005005e21fc4368439107a312411081c301a6014c0f9885512261af436682bf02d500a601d887b002213d41db8033002602540148371070e10e421d80610372026406d8745045a046c17c80070816029c1284099807621ec29f8807001a03043e480e700b602dc0598099072211841d386f301a61b1c52540998066004c4a2887680c300ec43d810700c21f22014c03b10f6146429f81b9100e015c08c40118066004c04a803b10f62ac449780110372050c0ca4011805200cc00980110132038c3e44099807621ec030c057019d004601d887b0066004c00881eb032900460148011020e039a014c033002600ec43d80b5013a030c04d87c90e8a0cc429f880701320182002c0f9080602bc01486f1000a1dc43638107100e00cc00987c900b60ad4018817b10ed001601486f1000a0f544038403005e21fc2b689c90c3617bc42a883d05a203f43e480ad10ed00a600283d5005e21fc2b6876f0c3900162018029005e21fc2b6800507ae1db430e40058176100c002802f10fe15b41e2803b10f600cc0098487092a110c21f888d12d6250c1c381eb156206e400f826f10aa16442f78b80817700bc43f856d01f2201c0e7831301760f5441e823f05a21adc3e486a7004d02ee201802f048621fa002c83d05a2001406080f9100e073c3e482bb01331b0c32f8026800b0304057891901f202bc01d887b001a201c0198013012a00bc43f856d0c3a081c04c80c3000902be41e82a110aa1724201802f10fe15b45c085910b32011c02c80868133100c060802f10fe15b40198013092a02d43e4805b056a1b1447986f10ed600c44e480f510ed017e20e805e805300a408c4093816a037a014c3d1079a00bc43f856d075a21b43ca80990192024c0148771040d00a606486c70d2a07bc01482b5027e05043d081590d1902661e6802f10fe15b46408098815b016c018409986e200ec43d8033002601b4030c0330026110c21e80c1012a030c29f80ad0009017e13a80ee807700bc43f80f901b1007e025822b003e026417b402f8066004c017812b10f6017c07c8806805f01a40198013090a201c41e82d10f9200ec057802e8077015c05d80ab007500be0198013107a0b443e4806910f6121440381d500a201840c0806705da06ac2ea85e7005e10f435e86c306e20f6449f865f12060c5c55c8bef097216bc31940618066004c0958033002603e441e82d10f92201c47f80610176019c057c25d02ed0186019801311fe0ca202fc1d509ce018402f88ef12da073418c850480c301845e387370d8e00cc00980ab01d61d7c0308bc70e6e1b1c0758033002602ac09d80af10a903ae07880a502762152030c033002602ac2ae856b01e218b202fc0330026017c2c8859911fe021c41e805910aa0a840c8855d00cd017e35281d5107a0b443e48ab900be15a42af855d0eee018418c805109ce21b43ca8855039a0a842fa8acd0d7a1d5c58c832308de058a030c033002623fc033405f8066004c41e82d10f9203243a6805f0eee07540288795178e1cdc36381cd139a093415b85c9064a016454a830f0a6500ce07f887b00c200ca05dc1cf004e1aa401740978b22021a019c83d01f2201c43f886d0f2a00cc16887c908c603e4403805b01a221fc081800d00a221b43ca873b0e221a0437589f50222042c075810d091e122404b887708b202ec0d74097872218ec09e81bd012e29940fa410d85a21f24231868510fd042e231805b16d627d205dc4630e5203442f4859900a2031c01980bb0d0a24fc34086a50e9a123c319863513ea05a40848291031d042632b80390b7207dc203836c8117022c111410381fe01a443d400f801e01fc0118049035e0e4a07fc11901f22a4c40340fd835e0164023808881f30b3c41e40f78046074404440f5835e114a01ec39103e2243409e803c8087054402140f185ba010a072c1a3008503860ee804281bb0bd4021406f80de010a039c0730085030e0728042815712d402140a5860a010a051c2fd0085027e1858042813b0374021409b8966010a04cc133008502360978042811704c402140238c7e008a044c6430045021e320802281070a4c011407f80fe008a03bc33d004501d619f802280d70cd401140658666008a031c08700450176197802280b30cec01140558c0a008a029c6030045011e3038022807f28f413e403d8bc60a7201dc247008d00e62b082bc805f00240e04027801203da012c1bf063d008655a8012803f0ab40ba401d89ea022a003c09d000d004e00f8874801700e4010801d00d20b4400988510012026401182d10c0e1e3416d82d7004a20fc017804303f6009c005801f02c200cc18a8aa6805f0a3c00480990046014405486d70e762a942b88357062a05740c4835d10920e440de40258012026401182d1069620fc3c6802f0086079405481650dae009201cc01d05ae122a017c56f0516002404c802305ae0b440ce806b004e0be400f840100ea25da010c01d05ae0b44401801d05a220fc00480990046007416882d7002601a401080270086153c428878d0075009e0ce821d01c206cc084802e8043007c42888030a9e02442f7800900a20a3c530883f0f1a009a00ec06900120264011834b0a7e04543e580130fba1df400e854f0076010c15085ef03420a3c02887c50042007c013c0c70066))) (q (q (ReplayFast.packedGroup 6 0x2642a78091028e026400d87c0803b01c400e826a805302640148033008b00a402c8272805b00040168099005201f4165800f00772144184818110a20c345de80b8805b0064002400f8156000400c8005059621440148001003200140078057009500a6000801900560012007c001003200140be80e5013e00a411c86290bfa0c0450283eb001d00ae165802585a6200a011c2d30f81004e157808a801f03940aa802b0085000600082d3001d00460138b1702a9003e00082cb002223fc007808902e60094008800111fe003c009804d010e008c000801105fe026404f854f11fe021c0b98083007600b403182b1011e06ec1618354807703240f640238c5206ec01186270a9a0ac2012c011000223fc00783090c52022404182c10395008e140827119660c02007c0990002004402e803b11fe0d6419480650122189c65980cb06021534011811d001e0094101403b86b2017447f814902de32cc158401180220b4c000403782fa01c41af402d80a601fc043401180020b2c4288001006e0b2c0088803013200b42ba804e805b0004165802d019202640ea82bb0d7a1e3436189030ace1e4428284e917ee19740e483710b9a172c0428487091a153c5ed8385109203b409180b0806f004401b88c71036026454980130fb900de0008099024e1934019c1d50ace096a017c04700e900563b587070e6200da008c0990076076402280010596085440188510aea00441448033053e024435b8047167a0232008c17d00da0c6c0b981af01060be41658575002206441b88443087a0e4c06185d90baa07ac0248015058600bc0478063010d011601d8099008a018440d812d10210186022803b01320184463828918bd0186022805995260262022c03b0002026466380450c960a242ba81d900661adc11d821b06ee02fc008854f053e011c046404b85aa09ca01dc03b000205f4038806d00120c6c17c808304d601ec03b403b81320004016864d05962a4c401401b8ace01f4478881100361dc2016c00105aa09da009c2d50001002602380a680030014000801300120f2a009c2d70003000440380090c95000604c8005000201f40254001800a0264000809305a20a3c0ea885111fe019c2ae80330db21d3c55280950b6900060028099002600b4000807d04e500b60098059012600b404c82d100c21b0c48181d50d8a245406a83770a0e172c218848700762142049c07d0131016602c801280c307543304059805a02640ea86610d8a245406a837305a2212201dc8ff035e008c18d818b011100b6016803b100e00243e0404b801209ca01dc02d000a00ec004804c8077001404c800900fa1f72016c097029600b401d881b11fe039416882f90c52189405283dd0602153408280868077001404b80990096004c03680b5012622341b88cc500ce00ec2ae854f05420042025c0ad013100b604b802d103623fc057402d812e001404c81d5029600b408080b2805b07544e6802d0096153a007c053001d00b60ea82bb139a0acc060854f053e0154030808f00de0554072802d00b22142056c28f03aa0404056873701d202ce14786c311e6197c36c8213041a2a941ab826702a502be07280f10c5102b648081f906ad02ae0d38098812f0b4404c807d1005025618a8096810b011c17d8085012a029a051c4931879023602e80a305e1016602c830e803b023400e407b80da009c161807b1731029e02e809b81120d7c041826a8133139443d800902521f6200fc2ad003d02560318124810b01740434077805e0d7a03ac05d011100a6072802880c3011c03a806080ab011c03b805480c3012c04682f280bf06bc044404980fe014c042804880ab055c178403b81560294314403391e61cc45e54023835e008a017c06b00ca023a014c09f0c59009e0378042803b010c12082ee802307544db8bee800b001401d887a800b01a4017887f00a200cc009886d0f2a001400880270a8600742f38609111a1d840298855090e0dc4367800d05421d943b586c9127e1bb40798b19097220f449488770722299416889bf08c21f22013c0110066004c01384430882106c1198ab0804f004401d887b0066004c0d6892e803b001401d887b005e21fc019801310da1e5408387c901f2201c00e8055001a009c43b802910790156008803b10f600bc43f80330026110c22084871482017a014c4610722016c2a1805106e20e1c13c80290fda1ba437986eb081a07c448686c70152112415f80cc804f041c008803b10f600cc009841908ae11043f680bd070e015200ec027003901566248200804f1dc435686c7020e03e43e48807007621ec0198013038a0acc14f87ed083a009c13a401d8ed61bb43b886ad020e03e43e48807007621ec27a83c10066004c02d80270372007428c8371107a31243f6841910ee00a61c88461074d004608380f9100e004423283c101820014017887f10da1e543e480290d7a1b0c479893f0cbe1bfc3b58c07007201540b980f6807317a42cc8b19158605a40b181088053014415d82b517fe17341b28c070072164c3b2820b1271004601980130052030c04e8745016a1f2401d887b002213d404a8005005e21fc028886d00da018428c853f018a10f45ed855d100e009c206887704be073c35186a5007a2a32030c03b10f600cc0098029018602743a280110a86) (ReplayFast.packedGroup 4 0xc35e848f0079004600c800f001a06bc07a818d08b2108411e816c801f0b54007801104e600a401140118596003c00889970036015c0124011801e00a4015400f84ee003c00a801d18ca005400780a30c99003e16587c5003a265c00c802b0bd20b2c0be80150f1a20fc423800f0a9e2dec0638487127e2c6c18d400f859601c416d8011036a038406e8ad7001e004c1178747004201cc12a4015859632ec00c800705a60b2c006803b003203242cc80511006016c00a878d107e2124054839108c21cec35286eb0e9a1ddc09e871317e2100c01c40158bd20144494841909722f8431981210659001e0be807100da0c6c17c800702aa010c04e80c303ce028400a801e8053097c00c401b8036039404f8628804f0494002c04700ba0bec04d400180020012005c1cf15f900060058000804309d4000401d80f2000200dc041000100660348000802b1d2c000400f860600060078001005a006400280150036231c010816f023d006e00a802d00020064002809305a6204200ac0010032001416a8001005a00640228005001e00a4169801b0022121c00a8099000217a40c14015800217a404c877f0f82034400a8612802305f4038801d06b608d40378027002205541748035028900760be801d006d006e000802d0032001416982cb008a)) (q (ReplayFast.packedGroup 3 0x28c435e86c5030a07c448686f1037a04f40188403007e12e4004400580060324007800505f6009c0bf8055053e28c2004c019001e000c00382d310062124230805b019200bc2a78091122628c4362817f0de2005c2008030800f006416a800f001a06bc07a84590baa108402f806b01f5000e16980030036001c16a82cb10a200642b780511006073c41f88490f8a0e44230800b0d461a9435581f1121a23bc54686f1027a1c3c06b4007803205f4007800d05aa06bc07a82cb031a1164210808101f5000e00e82cb10a2001c00782d5059601c40be8011001202442a787c500320144423883f1092118c068840f1556) (ReplayFast.packedGroup 1 0x20b2c16a87c50032000c00382d3100621241c880510192015c02d8461107e00142a780911226))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h27 h28 h30 h36 h48 h56 h58 h64 h90 h100 h108 h122 h123 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u116 := (R (R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u52 := (R u116 Z2647 116)
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3980,(R u1 Z5 1),(R u1 Z5 1)⟩,Z958,Z2011,(R u121 Z3138 121)⟩,⟨⟨(R u71 Z320 71),Z4078,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1187,(R u101 Z2317 101),Z3433⟩,⟨Z546,Z1534,Z2541,Z3677⟩,⟨Z761,Z1755,Z2788,Z3897⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4001,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1032,(R u121 Z2106 121),Z3194⟩,⟨⟨(R u71 Z367 71),Z4102,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 (R u26 Z1242 26) 57),Z2361,Z3505⟩,⟨Z599,Z1568,Z2613,Z3752⟩,⟨Z799,(R u36 Z1836 36),Z2847,Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4037 u27 27),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1105,(R (R Z2167 u108 108) u122 122),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z440,(R Z4133 u48 48),Z440,Z440⟩,(R u92 Z1373 92),(R Z2406 u48 48),Z3566⟩,⟨(R Z678 u30 30),Z1597,(R (R u116 (R Z2696 u100 100) 116) u120 120),Z3792⟩,⟨(R u65 Z853 65),(R u101 Z1901 101),(R u57 Z2921 57),Z3940⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4057,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u7 Z1139 7),(R u36 Z2232 36),Z3337⟩,⟨⟨Z479,Z4157,Z479,Z479⟩,(R Z1472 u30 30),(R (R Z2486 u108 108) u128 128),Z3620⟩,⟨(R u7 Z719 7),(R u37 (R u1 Z1666 1) 37),(R u56 Z2755 56),Z3866⟩,⟨Z894,(R u101 Z1936 101),(R u57 Z3011 57),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3985,(R u65 Z22 65),(R u65 Z22 65)⟩,Z970,Z2052,(R u121 Z3149 121)⟩,⟨⟨(R u71 Z328 71),Z4086,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u56 Z1195 56),Z2335,Z3439⟩,⟨Z559,Z1541,(R Z2566 u58 58),Z3712⟩,⟨Z772,(R Z1759 u100 100),Z2799,Z3901⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4006,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1051,Z2135,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z386,Z4117,Z386,Z386⟩,(R u121 Z1276 121),Z2368,Z3512⟩,⟨(R Z620 u5 5),Z1580,(R Z2619 u52 52),Z3763⟩,⟨Z805,(R (R u36 Z1843 36) u52 52),(R Z2856 u120 120),Z3924⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4042 u27 27),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1120,Z2191,Z3317⟩,⟨⟨(R u26 Z452 26),Z4139,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u92 Z1426 92),Z2415,Z3589⟩,⟨Z694,Z1604,(R u37 Z2719 37),Z3823⟩,⟨Z868,(R u37 Z1907 37),(R u57 Z2925 57),Z3945⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4063,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1149 7),(R u37 Z2281 37),Z3380⟩,⟨(R Z490 u90 90),Z1487,(R u57 Z2493 57),Z3652⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1692 65) 101),(R u56 Z2765 56),Z3875⟩,⟨Z909,(R u101 Z1940 101),(R u57 Z3106 57),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3990,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z995 u28 28) u52 52),(R u57 Z2070 57),Z3166⟩,⟨⟨Z334,(R Z4090 u48 48),Z334,Z334⟩,(R u56 Z1201 56),Z2347,Z3452⟩,⟨(R Z570 u28 28),(R Z1549 u90 90),(R u116 Z2571 116),Z3718⟩,⟨Z787,(R u36 Z1773 36),Z2806,Z3907⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4010 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1067,(R Z2142 u58 58),Z3231⟩,⟨⟨Z410,Z4121,Z410,Z410⟩,(R Z1282 u90 90),Z2372,Z3521⟩,⟨Z631,Z1586,(R u116 Z2627 116),Z3778⟩,⟨(R u1 Z821 1),(R u101 Z1889 101),(R u56 Z2869 56),Z3928⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4048 u27 27),(R u36 Z156 36),(R u36 Z156 36)⟩,Z1125,Z2196,Z3322⟩,⟨⟨(R u26 Z456 26),Z4145,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u124 (R u92 Z1430 92) 124),Z2430,Z3611⟩,⟨Z702,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u101 Z2736 101),Z3829⟩,⟨Z877,(R u37 Z1912 37),(R (R u57 Z2929 57) u58 58),Z3950⟩⟩,⟨⟨⟨Z288,Z4068,Z288,Z288⟩,(R u71 Z1167 71),(R u37 Z2291 37),Z3386⟩,⟨Z506,Z1495,Z2511,Z3658⟩,⟨(R u71 Z740 71),Z1712,(R u56 Z2769 56),Z3879⟩,⟨(R Z916 u90 90),(R u37 (R u7 Z1962 7) 37),(R u57 Z3116 57),Z3970⟩⟩⟩,⟨⟨⟨⟨Z35,Z3994,Z35,Z35⟩,(R u116 (R u92 Z1014 92) 116),(R u121 Z2093 121),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u7 Z341 7),Z4094,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1220,(R Z2353 u48 48),Z3472⟩,⟨(R u92 Z578 92),Z1556,(R Z2592 u122 122),Z3733⟩,⟨Z795,(R u36 Z1825 36),(R u56 Z2811 56),Z3913⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4016,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1097 u30 30),Z2152,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z422 65),Z4129,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R (R u26 Z1313 26) u30 30) u58 58),Z2382,Z3531⟩,⟨Z652,Z1591,(R Z2646 u123 123),Z3784⟩,⟨(R u65 Z845 65),(R u101 Z1895 101),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3936⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4052,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1129,(R (R Z2221 u108 108) u123 123),Z3328⟩,⟨⟨Z462,(R Z4151 u48 48),Z462,Z462⟩,(R u92 (R Z1441 u90 90) 92),(R (R Z2482 u108 108) u128 128),Z3616⟩,⟨(R u7 Z707 7),(R u92 Z1633 92),(R u101 Z2746 101),Z3837⟩,⟨(R u26 Z882 26),(R u101 Z1932 101),(R u121 Z2942 121),Z3954⟩⟩,⟨⟨⟨Z293,(R Z4072 u48 48),Z293,Z293⟩,(R u71 Z1174 71),(R u101 Z2310 101),Z3412⟩,⟨Z538,Z1499,(R u121 Z2525 121),Z3665⟩,⟨(R u71 Z748 71),(R u36 Z1727 36),Z2773,Z3883⟩,⟨(R Z938 u27 27),(R u101 (R u71 Z1988 71) 101),(R u57 Z3124 57),Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3982 u27 27),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z964,(R u56 (R u36 Z2023 36) 56),(R u121 Z3142 121)⟩,⟨⟨(R u71 Z321 71),Z4082,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u56 Z1189 56),(R u101 Z2320 101),Z3434⟩,⟨Z547,Z1535,(R (R Z2562 u52 52) u58 58),Z3707⟩,⟨Z764,Z1756,Z2796,Z3898⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4002,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1044 u5 5),Z2112,Z3204⟩,⟨⟨(R u71 Z368 71),Z4114,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 (R u26 Z1244 26) 57),Z2365,Z3508⟩,⟨Z605,Z1569,(R Z2615 u52 52),Z3753⟩,⟨Z800,(R (R u36 Z1839 36) u52 52),Z2850,Z3921⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4039 u27 27),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1107,(R (R Z2169 u108 108) u122 122),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u26 Z443 26),Z4134,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u92 Z1375 92),Z2409,Z3568⟩,⟨Z685,Z1598,Z2700,Z3801⟩,⟨Z859,(R u101 (R Z1904 u69 69) 101),(R u57 Z2922 57),Z3941⟩⟩,⟨⟨⟨Z261,(R Z4058 u48 48),Z261,Z261⟩,(R u7 Z1143 7),(R u36 Z2238 36),Z3339⟩,⟨⟨Z481,Z4160,Z481,Z481⟩,Z1474,(R (R Z2487 u108 108) u128 128),Z3633⟩,⟨(R u7 Z720 7),(R u37 (R u1 Z1672 1) 37),Z2758,Z3868⟩,⟨Z897,(R u101 Z1937 101),(R u57 Z3013 57),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3986,(R u65 Z23 65),(R u65 Z23 65)⟩,Z971,(R (R Z2060 u100 100) u120 120),(R u121 Z3150 121)⟩,⟨⟨(R u71 Z331 71),Z4087,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u56 Z1197 56),Z2336,Z3443⟩,⟨Z561,Z1542,(R (R Z2567 u52 52) u58 58),Z3713⟩,⟨Z775,(R Z1760 u100 100),(R Z2801 u120 120),Z3902⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4007,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1054,(R Z2138 u58 58),(R Z3209 u122 122)⟩,⟨⟨Z387,(R Z4118 u48 48),Z387,Z387⟩,(R u121 Z1277 121),Z2369,Z3514⟩,⟨(R Z621 u5 5),Z1581,(R u116 Z2621 116),Z3769⟩,⟨Z811,(R (R u36 Z1844 36) u52 52),(R Z2857 u120 120),(R Z3925 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4043 u27 27) u48 48),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1121,Z2193,Z3318⟩,⟨⟨Z453,(R Z4140 u48 48),Z453,Z453⟩,(R u124 (R u92 Z1427 92) 124),Z2418,Z3593⟩,⟨Z699,Z1606,Z2722,Z3826⟩,⟨(R u26 Z869 26),(R u37 Z1908 37),(R u57 Z2926 57),Z3946⟩⟩,⟨⟨⟨Z284,Z4064,Z284,Z284⟩,(R u71 Z1158 71),(R u37 Z2284 37),Z3382⟩,⟨Z493,Z1489,(R u57 Z2497 57),Z3653⟩,⟨(R u71 Z733 71),(R u101 (R u65 Z1698 65) 101),(R u56 Z2766 56),Z3876⟩,⟨(R Z911 u90 90),(R u101 Z1941 101),(R u57 Z3110 57),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3991,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z996 u28 28) u52 52),(R u57 Z2074 57),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u7 Z335 7),Z4091,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u56 Z1202 56),Z2348,Z3456⟩,⟨(R Z571 u28 28),(R Z1552 u90 90),(R u116 Z2579 116),Z3719⟩,⟨Z788,(R Z1813 u100 100),(R u56 Z2807 56),Z3908⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4011,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1072 u69 69),(R Z2143 u58 58),(R Z3232 u64 64)⟩,⟨⟨(R u65 Z415 65),Z4122,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2373,Z3524⟩,⟨Z635,Z1588,(R u116 Z2630 116),Z3780⟩,⟨(R u1 Z830 1),(R u101 Z1890 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3929⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4049 u27 27),(R u36 Z157 36),(R u36 Z157 36)⟩,Z1126,(R (R Z2217 u108 108) u123 123),Z3324⟩,⟨⟨(R u26 Z457 26),Z4146,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u124 (R u92 Z1438 92) 124),Z2432,Z3613⟩,⟨Z703,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u101 Z2738 101),Z3830⟩,⟨(R u26 Z878 26),(R u37 Z1913 37),(R u121 Z2939 121),Z3951⟩⟩,⟨⟨⟨Z290,Z4069,Z290,Z290⟩,(R u71 Z1169 71),Z2299,Z3388⟩,⟨(R Z519 u27 27),Z1496,(R u121 Z2516 121),Z3660⟩,⟨(R u71 Z742 71),(R u36 Z1723 36),Z2770,Z3880⟩,⟨Z917,(R u37 (R u7 Z1971 7) 37),(R u57 Z3117 57),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3997,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1023,(R u121 Z2096 121),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u7 Z343 7),Z4099,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1222,Z2356,Z3488⟩,⟨(R u92 Z584 92),Z1557,Z2594,Z3743⟩,⟨Z796,(R u36 Z1829 36),(R u56 Z2813 56),Z3914⟩⟩,⟨⟨⟨Z87,(R Z4034 u27 27),Z87,Z87⟩,(R Z1098 u30 30),Z2161,(R Z3236 u64 64)⟩,⟨⟨(R u65 Z424 65),Z4130,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2394,Z3534⟩,⟨(R Z673 u30 30),Z1592,(R u124 (R u116 Z2675 116) 124),Z3786⟩,⟨(R u65 Z847 65),(R u101 Z1896 101),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3937⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4054,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u7 Z1132 7),(R Z2222 u123 123),Z3331⟩,⟨⟨Z470,(R Z4152 u48 48),Z470,Z470⟩,Z1447,(R Z2483 u108 108),Z3617⟩,⟨(R u7 Z710 7),(R u92 Z1637 92),Z2748,Z3853⟩,⟨(R u26 Z884 26),(R u101 Z1933 101),(R u121 Z2944 121),Z3955⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4073,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1175 71),(R u101 Z2311 101),Z3424⟩,⟨Z540,Z1528,(R u121 Z2529 121),Z3666⟩,⟨(R u71 Z749 71),(R u36 Z1728 36),Z2778,Z3886⟩,⟨(R Z943 u27 27),(R u101 (R u71 Z1997 71) 101),(R u121 Z3132 121),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3983,(R u65 Z19 65),(R u65 Z19 65)⟩,Z966,(R u56 Z2027 56),(R u121 Z3143 121)⟩,⟨⟨(R u71 Z322 71),Z4084,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u56 Z1191 56),Z2325,Z3436⟩,⟨Z551,Z1536,(R (R Z2563 u52 52) u58 58),Z3708⟩,⟨Z769,Z1757,Z2797,Z3899⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4003,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1046 u5 5),Z2117,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u71 Z369 71),Z4115,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 (R u26 Z1245 26) 57),Z2366,Z3509⟩,⟨Z615,(R Z1574 u27 27),(R Z2616 u52 52),Z3756⟩,⟨Z802,(R (R u36 Z1841 36) u52 52),(R Z2853 u120 120),Z3922⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4040 u27 27),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1115,Z2170,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u26 Z446 26),Z4135,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1379,Z2411,Z3569⟩,⟨Z690,Z1600,(R u37 Z2703 37),Z3803⟩,⟨Z864,Z1905,(R u57 Z2923 57),(R Z3943 u27 27)⟩⟩,⟨⟨⟨Z267,Z4059,Z267,Z267⟩,(R u7 Z1145 7),Z2276,Z3372⟩,⟨⟨Z484,Z4161,Z484,Z484⟩,Z1479,Z2488,Z3635⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1677 1) 37),Z2762,Z3873⟩,⟨Z902,(R u101 Z1938 101),(R (R Z3024 u27 27) u60 60),(R Z3963 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3988,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z992 u28 28) u52 52),Z2064,Z3155⟩,⟨⟨(R u71 Z332 71),Z4088,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1199,Z2339,Z3445⟩,⟨(R Z567 u28 28),Z1546,(R u116 Z2568 116),Z3715⟩,⟨(R Z780 u48 48),(R Z1761 u100 100),(R Z2802 u120 120),(R Z3905 u27 27)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4008,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1056,(R Z2140 u58 58),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u1 Z389 1),(R Z4119 u48 48),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z1279 121),Z2370,Z3515⟩,⟨(R Z625 u5 5),Z1582,(R u116 Z2623 116),Z3775⟩,⟨(R u1 Z814 1),(R u37 Z1875 37),(R u56 Z2862 56),(R Z3926 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4044 u27 27),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1123,Z2194,Z3319⟩,⟨⟨(R u26 Z454 26),Z4141,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u92 Z1428 92),Z2420,Z3596⟩,⟨Z700,Z1614,(R u101 Z2729 101),Z3827⟩,⟨(R u26 Z873 26),(R u37 Z1910 37),(R u57 Z2927 57),Z3947⟩⟩,⟨⟨⟨Z285,Z4065,Z285,Z285⟩,(R u71 Z1161 71),(R u37 Z2285 37),Z3384⟩,⟨Z497,Z1493,(R u57 Z2499 57),Z3654⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1703 65) 101),(R u56 Z2767 56),Z3877⟩,⟨(R Z912 u90 90),Z1957,(R u57 Z3111 57),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3992 u48 48),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u116 (R u92 Z1005 92) 116),(R u57 Z2076 57),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z336 7),Z4092,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1209,Z2349,Z3458⟩,⟨(R Z572 u28 28),Z1553,(R u116 Z2580 116),Z3721⟩,⟨Z791,(R Z1814 u100 100),(R u56 Z2808 56),Z3909⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4012,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1075 u69 69),Z2148,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z418 65),Z4123,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2374,Z3528⟩,⟨(R Z647 u69 69),Z1589,Z2633,Z3782⟩,⟨(R u65 Z840 65),(R u101 Z1891 101),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3930⟩⟩,⟨⟨⟨Z158,Z4050,Z158,Z158⟩,Z1127,(R (R Z2219 u108 108) u123 123),Z3325⟩,⟨⟨(R u26 Z459 26),(R Z4147 u48 48),(R u26 Z459 26),(R u26 Z459 26)⟩,(R u124 (R u92 Z1439 92) 124),Z2434,Z3614⟩,⟨Z704,(R (R Z1631 u28 28) u64 64),(R u101 Z2742 101),Z3832⟩,⟨(R u26 Z879 26),(R u37 Z1914 37),(R u121 Z2940 121),Z3952⟩⟩,⟨⟨⟨Z291,Z4070,Z291,Z291⟩,(R u71 Z1171 71),(R u101 Z2304 101),Z3390⟩,⟨Z526,Z1497,(R u121 Z2519 121),Z3661⟩,⟨(R u71 Z745 71),(R u36 Z1724 36),Z2771,Z3881⟩,⟨Z921,(R u37 (R u7 Z1973 7) 37),(R u57 Z3118 57),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3998,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1025,(R u121 Z2100 121),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z364 71),Z4100,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1233 u120 120),Z2358,Z3500⟩,⟨(R u92 Z586 92),Z1562,Z2607,Z3745⟩,⟨Z797,(R u36 Z1831 36),(R u56 Z2815 56),Z3918⟩⟩,⟨⟨⟨Z88,(R Z4035 u27 27),Z88,Z88⟩,(R Z1100 u30 30),(R (R Z2164 u108 108) u122 122),Z3253⟩,⟨⟨(R u65 Z427 65),Z4131,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u92 Z1370 92),Z2401,Z3563⟩,⟨(R Z675 u30 30),Z1594,(R u124 (R u116 Z2682 116) 124),Z3787⟩,⟨(R u65 Z849 65),(R u101 Z1898 101),(R u57 Z2919 57),Z3938⟩⟩,⟨⟨⟨Z178,Z4055,Z178,Z178⟩,(R u7 Z1135 7),(R u36 Z2225 36),Z3333⟩,⟨⟨Z473,Z4153,Z473,Z473⟩,(R Z1469 u30 30),(R (R Z2484 u108 108) u128 128),Z3618⟩,⟨(R u7 Z713 7),(R u92 Z1644 92),Z2753,Z3854⟩,⟨Z887,(R u101 Z1934 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3958⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4074,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1177,(R u101 Z2313 101),Z3427⟩,⟨Z541,Z1529,(R u121 Z2532 121),Z3670⟩,⟨(R u71 Z751 71),Z1729,Z2784,Z3895⟩,⟨Z947,(R u101 (R u71 Z1999 71) 101),(R u121 Z3136 121),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3984,(R u65 Z21 65),(R u65 Z21 65)⟩,Z968,(R u56 (R u36 Z2030 36) 56),(R u121 Z3144 121)⟩,⟨⟨(R u71 Z327 71),Z4085,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1193,Z2329,Z3437⟩,⟨Z557,Z1540,(R (R Z2565 u52 52) u58 58),Z3710⟩,⟨Z770,Z1758,Z2798,Z3900⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4004,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1050,Z2119,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u71 Z370 71),Z4116,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1274 121),Z2367,Z3510⟩,⟨Z618,(R Z1579 u27 27),(R Z2618 u52 52),Z3757⟩,⟨Z804,(R (R u36 Z1842 36) u52 52),(R Z2855 u120 120),Z3923⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4041 u27 27),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1119,Z2190,(R Z3263 u123 123)⟩,⟨⟨(R u26 Z450 26),Z4138,(R u26 Z450 26),(R u26 Z450 26)⟩,(R Z1393 u123 123),Z2414,Z3570⟩,⟨Z693,Z1603,(R u37 Z2710 37),Z3811⟩,⟨(R u26 Z866 26),(R u37 Z1906 37),(R u57 Z2924 57),Z3944⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4060,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1146 7),(R u37 Z2278 37),Z3375⟩,⟨⟨(R Z487 u90 90),Z4167,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1485,(R u57 Z2490 57),Z3641⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1678 1) 37),(R u56 Z2764 56),Z3874⟩,⟨Z903,(R u101 Z1939 101),Z3105,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3989,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z994 u28 28) u52 52),(R u57 Z2067 57),Z3158⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4089 u48 48),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u56 Z1200 56),Z2346,Z3446⟩,⟨(R Z569 u28 28),(R Z1547 u90 90),(R u116 Z2570 116),Z3716⟩,⟨(R Z782 u48 48),(R Z1762 u100 100),(R Z2805 u120 120),(R Z3906 u27 27)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4009,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1058,(R Z2141 u58 58),Z3211⟩,⟨⟨(R u1 Z392 1),Z4120,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u121 Z1280 121),Z2371,Z3519⟩,⟨Z628,Z1583,(R u116 Z2626 116),Z3776⟩,⟨(R u1 Z817 1),(R u37 (R Z1888 u5 5) 37),(R u56 Z2863 56),Z3927⟩⟩,⟨⟨⟨Z155,(R Z4045 u27 27),Z155,Z155⟩,Z1124,Z2195,Z3321⟩,⟨⟨Z455,Z4142,Z455,Z455⟩,(R u124 (R u92 Z1429 92) 124),Z2427,Z3610⟩,⟨Z701,(R (R Z1627 u28 28) u30 30),(R u101 Z2732 101),Z3828⟩,⟨(R u26 Z875 26),(R u37 Z1911 37),(R u57 Z2928 57),Z3949⟩⟩,⟨⟨⟨Z287,Z4066,Z287,Z287⟩,(R u71 Z1163 71),(R u37 Z2287 37),Z3385⟩,⟨Z500,Z1494,(R u57 Z2503 57),Z3656⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1704 65) 101),(R u56 Z2768 56),Z3878⟩,⟨(R Z914 u90 90),Z1958,(R u57 Z3112 57),Z3969⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3993,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u116 (R u92 Z1011 92) 116),(R u57 Z2080 57),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z339 7),Z4093,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1210,(R Z2351 u48 48),Z3469⟩,⟨(R u92 Z575 92),Z1555,(R u116 Z2583 116),Z3724⟩,⟨Z794,(R u36 Z1822 36),(R u56 Z2810 56),Z3910⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4015,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1076,Z2150,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z421 65),Z4128,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2375,Z3530⟩,⟨(R Z651 u69 69),Z1590,Z2636,Z3783⟩,⟨(R u65 Z843 65),(R u101 Z1892 101),(R (R u56 Z2883 56) u64 64),Z3935⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4051,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1128,(R (R Z2220 u108 108) u123 123),Z3327⟩,⟨⟨(R u26 Z460 26),(R Z4148 u48 48),(R u26 Z460 26),(R u26 Z460 26)⟩,(R u124 (R u92 Z1440 92) 124),Z2465,Z3615⟩,⟨Z705,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u101 Z2745 101),Z3833⟩,⟨(R u26 Z881 26),Z1931,(R u121 Z2941 121),(R Z3953 u48 48)⟩⟩,⟨⟨⟨Z292,Z4071,Z292,Z292⟩,(R u71 Z1172 71),(R u101 Z2307 101),Z3401⟩,⟨Z535,Z1498,(R u121 Z2523 121),Z3663⟩,⟨(R u71 Z746 71),(R u36 Z1726 36),Z2772,Z3882⟩,⟨Z924,(R u37 (R u7 Z1974 7) 37),(R u57 Z3123 57),(R Z3973 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4000 u27 27),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1028,(R u121 Z2102 121),Z3193⟩,⟨⟨(R u71 Z366 71),Z4101,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1235,Z2359,Z3501⟩,⟨(R Z594 u108 108),Z1563,Z2612,Z3746⟩,⟨Z798,(R u36 Z1833 36),Z2843,Z3919⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4036 u27 27),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1102 u30 30),(R (R Z2166 u108 108) u122 122),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u65 Z431 65),Z4132,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u92 Z1372 92),(R Z2404 u48 48),Z3564⟩,⟨(R Z677 u30 30),Z1595,(R u124 (R u116 Z2688 116) 124),Z3789⟩,⟨(R u65 Z851 65),(R u101 Z1899 101),(R u57 Z2920 57),Z3939⟩⟩,⟨⟨⟨Z179,Z4056,Z179,Z179⟩,(R u7 Z1137 7),Z2227,Z3335⟩,⟨⟨Z477,Z4156,Z477,Z477⟩,(R Z1470 u30 30),(R Z2485 u128 128),Z3619⟩,⟨(R u7 Z714 7),(R Z1656 u128 128),(R u56 Z2754 56),Z3861⟩,⟨Z891,(R u101 Z1935 101),(R u57 Z3010 57),Z3959⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4077,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1182,(R u101 Z2316 101),Z3432⟩,⟨Z545,Z1530,Z2537,Z3675⟩,⟨Z758,Z1737,Z2786,Z3896⟩,⟨Z954,(R u101 (R u71 Z2000 71) 101),(R u121 Z3137 121),Z3979⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
