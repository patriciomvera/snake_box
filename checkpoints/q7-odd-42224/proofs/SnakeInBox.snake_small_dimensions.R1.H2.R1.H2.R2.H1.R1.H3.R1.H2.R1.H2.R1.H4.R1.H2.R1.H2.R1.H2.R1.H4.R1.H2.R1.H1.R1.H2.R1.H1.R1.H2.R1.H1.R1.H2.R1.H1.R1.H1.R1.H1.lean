import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2313460 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178861) (lf 155653) (lf 155653)) (lf 10773348923200854310916) (lf 8486466157489704943750) (lf 9076870067985174806694)) (node (node (lf 1216014783430770704) (lf 17046929534) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 7449485359) (lf 8855378520966094717072) (lf 140203773452463)) (node (node (lf 47830433718291) (lf 117660629778496) (lf 47830433718291) (lf 47830433718291)) (lf 34088551858214) (lf 1794139) (lf 17114816731)) (node (node (lf 4228128799) (lf 16108011622) (lf 4228128799) (lf 4228128799)) (lf 11732696719070564040734) (lf 140202699579551) (lf 3195149))) (node (node (node (lf 2483101701) (lf 1523847) (lf 2483101701) (lf 2483101701)) (lf 1324114369164197927) (lf 1486246157188972620) (lf 8255299691)) (node (node (lf 5436088337) (lf 139649520484396) (lf 5436088337) (lf 5436088337)) (lf 35737416622125) (lf 51132995624981) (lf 9445818464107209818288)) (node (node (lf 118209782145171) (lf 16913031292) (lf 118209782145171) (lf 118209782145171)) (lf 106115288719541) (lf 68725718605909) (lf 69827243663455)) (node (lf 1318945) (lf 9371810785588751483038) (lf 141302345490641) (lf 3195163))) (node (node (node (lf 1237127) (lf 98966247473176) (lf 1237127) (lf 1237127)) (lf 1450149) (lf 7315497029) (lf 68726792429613)) (node (node (lf 7748434236364146507923) (lf 12483739702) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8855301943827497320592) (lf 9003002017000365523092) (lf 2023603)) (node (node (lf 88520954929289) (lf 15301640271) (lf 88520954929289) (lf 88520954929289)) (lf 12953542829) (lf 123709890928797) (lf 9445881521099197104318)) (node (lf 106113677893785) (lf 1728707) (lf 6778806307) (lf 3309873))) (node (node (node (lf 13490135177) (lf 11544002604) (lf 13490135177) (lf 13490135177)) (lf 1053944579064422562) (lf 1712335) (lf 9298240007368016167084)) (node (node (lf 117108525670547) (lf 13423296584) (lf 117108525670547) (lf 117108525670547)) (lf 6863008549520194945170) (lf 9076798001593970114710) (lf 17114783959)) (node (node (lf 120407194820755) (lf 139652204838996) (lf 120407194820755) (lf 120407194820755)) (lf 16980025517) (lf 69825498701911) (lf 1157563658807279808)) (node (lf 3615787041520735256611) (lf 125908377247941) (lf 15906676963) (lf 3260747)))) (node (node (node (node (lf 1106053) (lf 3244399) (lf 1106053) (lf 1106053)) (lf 125906229436579) (lf 44535120437257) (lf 1974503)) (node (node (lf 1302663) (lf 105564659515436) (lf 1302663) (lf 1302663)) (lf 7449600047) (lf 6107603027) (lf 9372022478413690945710)) (node (node (lf 47832446984211) (lf 16107700288) (lf 47832446984211) (lf 47832446984211)) (lf 105015642841255) (lf 6376087635) (lf 2072701)) (node (node (lf 6375858207) (lf 17047617662) (lf 6375858207) (lf 6375858207)) (lf 106115691372703) (lf 1843297) (lf 3244303))) (node (node (node (lf 4630683653) (lf 1105999) (lf 4630683653) (lf 4630683653)) (lf 15503581351) (lf 1925325) (lf 15906726115)) (node (node (lf 11879587985) (lf 13087703092) (lf 11879587985) (lf 11879587985)) (lf 11879702701) (lf 50583239802900) (lf 811091)) (node (node (lf 7896026205551422750854) (lf 117661166649416) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115288719513) (lf 68725718556749) (lf 69827176546398)) (node (lf 35736342700049) (lf 4362584096) (lf 123709890896033) (lf 3178789))) (node (node (node (lf 40133852209157) (lf 13087473688) (lf 40133852209157) (lf 40133852209157)) (lf 1342130966160039970) (lf 14832771277) (lf 132507057873125)) (node (node (lf 46732801122323) (lf 12214460470) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 47834326425623) (lf 1859795)) (node (node (lf 6789122479188201341064) (lf 1966159) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550840477) (lf 139103053717709) (lf 141304359002337)) (node (lf 106113677861009) (lf 55530505183301) (lf 15369789603) (lf 3277119))) (node (node (node (lf 112709673787525) (lf 12886179904) (lf 112709673787525) (lf 112709673787525)) (lf 59926672416805) (lf 1712209) (lf 1957999)) (node (node (lf 117108525703317) (lf 14362820694) (lf 117108525703317) (lf 117108525703317)) (lf 3557179412) (lf 123709622509769) (lf 16577650871)) (node (node (lf 981886983952621714) (lf 16107880534) (lf 981886983952621714) (lf 981886983952621714)) (lf 1135012671697354924) (lf 52232909938719) (lf 3227907)) (node (lf 11476983971) (lf 7822338331541218279556) (lf 15369543845) (lf 3211601)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (lf 15369412773) (lf 43985364615176) (lf 1876169)) (node (node (lf 927837191354318982) (lf 13892943916) (lf 927837191354318982) (lf 927837191354318982)) (lf 11745452199) (lf 6107586579) (lf 17248952559)) (node (node (lf 10256777044239291965458) (lf 1597519) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 135802505322647) (lf 16846151899) (lf 8389607516)) (node (lf 14966595743) (lf 105015911309487) (lf 53332622934048) (lf 3178773))) (node (node (node (lf 10000375941) (lf 15033491552) (lf 10000375941) (lf 10000375941)) (lf 11879637157) (lf 1925315) (lf 16040943787)) (node (node (lf 1543675923) (lf 116560312827956) (lf 1543675923) (lf 1543675923)) (lf 132504104607919) (lf 134704738771141) (lf 2023669)) (node (node (lf 17593863946260) (lf 16107765832) (lf 17593863946260) (lf 17593863946260)) (lf 12416622745) (lf 123709890978005) (lf 141304358756543)) (node (lf 10625612834976808763408) (lf 12953575601) (lf 8302034753247350751392) (lf 3227943))) (node (node (node (lf 84122371432581) (lf 116558433779736) (lf 84122371432581) (lf 84122371432581)) (lf 102816082649251) (lf 15906611405) (lf 139104127639725)) (node (node (lf 46732801122309) (lf 123157516910646) (lf 46732801122309) (lf 46732801122309)) (lf 12550840499) (lf 51682885550102) (lf 16980549861)) (node (node (lf 7969822190145161576584) (lf 17046683727) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16980074653) (lf 9298167940976811344028) (lf 141304358772929)) (node (lf 7084274890716363292816) (lf 55531042086981) (lf 8634112179769926238370) (lf 3227973))) (node (node (node (lf 95118293049477) (lf 1695900) (lf 95118293049477) (lf 95118293049477)) (lf 486415151055273996) (lf 12396576851988690042896) (lf 13503584176538449985582)) (node (node (lf 99516339626117) (lf 1966266) (lf 99516339626117) (lf 99516339626117)) (lf 12416622757) (lf 123709622493337) (lf 8389615707)) (node (node (lf 10805813389) (lf 126458870415456) (lf 10805813389) (lf 10805813389)) (lf 35738356211759) (lf 105785658223678075989245982) (lf 3293443)) (node (lf 1351717) (lf 1630279) (lf 61029808136231) (lf 3178845)))) (node (node (node (node (lf 1597603) (lf 1278087) (lf 1597603) (lf 1597603)) (lf 56628540137507) (lf 14564335817) (lf 7449976939)) (node (node (lf 2214731785) (lf 125355869110316) (lf 2214731785) (lf 2214731785)) (lf 16040452263) (lf 14295916691) (lf 17248952557)) (node (node (lf 100615985504407) (lf 15033983072) (lf 100615985504407) (lf 100615985504407)) (lf 9076653869361651925142) (lf 9224371956933029675162) (lf 17249050845)) (node (lf 12819095703) (lf 140200551866527) (lf 123710025212113) (lf 3211543))) (node (node (node (lf 13221666949) (lf 16912539772) (lf 13221666949) (lf 13221666949)) (lf 1450151) (lf 5436448837) (lf 68726792478821)) (node (node (lf 5570224147) (lf 126455917625396) (lf 5570224147) (lf 5570224147)) (lf 12953460881) (lf 9003002018649834406084) (lf 2007219)) (node (node (lf 88520954929301) (lf 14228774996) (lf 88520954929301) (lf 88520954929301)) (lf 12819325083) (lf 121510733455517) (lf 140203773386943)) (node (lf 106113677910169) (lf 17248559281) (lf 9445746396616225063072) (lf 3195179))) (node (node (node (lf 110511187370117) (lf 126454038577176) (lf 110511187370117) (lf 110511187370117)) (lf 837765199746654370) (lf 663631) (lf 139104396091565)) (node (node (lf 86321931657363) (lf 138550679928886) (lf 86321931657363) (lf 86321931657363)) (lf 12282388643) (lf 8191327264458147414166) (lf 16443547829)) (node (node (lf 102815008792731) (lf 125358553464916) (lf 102815008792731) (lf 102815008792731)) (lf 12953428125) (lf 1826911) (lf 141303419248833)) (node (lf 6644080675) (lf 11953940565911115702276) (lf 59380406698052) (lf 3342663))) (node (node (node (lf 918828892453707908) (lf 15302099044) (lf 918828892453707908) (lf 918828892453707908)) (lf 8707655931444491223180) (lf 132506252353737) (lf 140203907735783)) (node (node (lf 6641530511650192507012) (lf 109964048269376) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 34638307680295) (lf 1008925627905638552) (lf 16980599019)) (node (node (lf 14832345237) (lf 126459138850916) (lf 14832345237) (lf 14832345237)) (lf 69823350956063) (lf 140202833862871) (lf 3211529)) (node (lf 29140078338053) (lf 1468229559387799623) (lf 60480052314150) (lf 3211615))))) (node (node (node (node (node (lf 286725) (lf 3309933) (lf 286725) (lf 286725)) (lf 11611185315) (lf 1646665) (lf 16175128805)) (node (node (lf 1187975) (lf 98967589650476) (lf 1187975) (lf 1187975)) (lf 4228243499) (lf 8855446076609906966672) (lf 9372026984762366017742)) (node (node (lf 30238650343447) (lf 123158187999296) (lf 30238650343447) (lf 30238650343447)) (lf 34088551858198) (lf 6376104027) (lf 17114816699)) (node (node (lf 6375612447) (lf 138553901154406) (lf 6375612447) (lf 6375612447)) (lf 106115691405495) (lf 8265145767599913156766) (lf 3244301))) (node (node (node (lf 4630585349) (lf 12886007872) (lf 4630585349) (lf 4630585349)) (lf 11745419427) (lf 1695949) (lf 7449960491)) (node (node (lf 5436219409) (lf 100067638165556) (lf 5436219409) (lf 5436219409)) (lf 35737416605713) (lf 46734814781461) (lf 1007715)) (node (node (lf 118209782210711) (lf 17047249022) (lf 118209782210711) (lf 118209782210711)) (lf 12416639157) (lf 53332555767885) (lf 69827243663423)) (node (lf 35736342749209) (lf 1581121) (lf 123709890961617) (lf 3178785))) (node (node (node (lf 1368199) (lf 100065759117336) (lf 1368199) (lf 1368199)) (lf 1351817) (lf 7315628109) (lf 59930162339885)) (node (node (lf 1220629) (lf 105565330604086) (lf 1220629) (lf 1220629)) (lf 1466419) (lf 9003002018649834291348) (lf 2056419)) (node (node (lf 101715631349911) (lf 15302516836) (lf 101715631349911) (lf 101715631349911)) (lf 12953542813) (lf 139103322218701) (lf 9445881518900173848766)) (node (lf 123705863938201) (lf 1859779) (lf 7181492323) (lf 3326257))) (node (node (node (lf 1207006482650996740) (lf 12080873524) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1417261) (lf 1695943) (lf 9298240007368015970476)) (node (node (lf 117110136283283) (lf 1523791) (lf 117110136283283) (lf 117110136283283)) (lf 1482805) (lf 123709622509781) (lf 17114783927)) (node (node (lf 120409073901723) (lf 123159664394326) (lf 120409073901723) (lf 120409073901723)) (lf 16980025501) (lf 53332690001951) (lf 3162371)) (node (lf 11476967587) (lf 117111747289221) (lf 130307497681093) (lf 3293515)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (lf 12148121765) (lf 43985364631620) (lf 1892553)) (node (node (lf 1433735) (lf 13087637548) (lf 1433735) (lf 1433735)) (lf 11879702699) (lf 5704933395) (lf 16175194349)) (node (node (lf 47832447049751) (lf 138551351017536) (lf 47832447049751) (lf 47832447049751)) (lf 100617327796375) (lf 8255168603) (lf 68727732019293)) (node (node (lf 10805829787) (lf 139654889193596) (lf 10805829787) (lf 10805829787)) (lf 140200686117047) (lf 53332690051153) (lf 3260687))) (node (node (node (lf 4630814725) (lf 1695879) (lf 4630814725) (lf 4630814725)) (lf 15503646887) (lf 1794255) (lf 15906726059)) (node (node (lf 14027071633) (lf 109963242962996) (lf 14027071633) (lf 14027071633)) (lf 132503030849709) (lf 46734747664404) (lf 811059)) (node (node (lf 1253401) (lf 123158724870216) (lf 1253401) (lf 1253401)) (lf 12416639129) (lf 12839366271999406669900) (lf 69827176546366)) (node (lf 53328528744465) (lf 35738289045536) (lf 141302345474209) (lf 3227941))) (node (node (node (lf 40133852274697) (lf 109961363914776) (lf 40133852274697) (lf 40133852274697)) (lf 96218878664867) (lf 14832738501) (lf 139104396091627)) (node (node (lf 29138736029701) (lf 13893025846) (lf 29138736029701) (lf 29138736029701)) (lf 3691405347) (lf 51682885648454) (lf 1859763)) (node (node (lf 7969714099905612644488) (lf 1966287) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16980074677) (lf 121510330736797) (lf 141304359002305)) (node (lf 123705863905425) (lf 55531042054213) (lf 15772475619) (lf 3326271))) (node (node (node (lf 95118293082253) (lf 1597596) (lf 95118293082253) (lf 95118293082253)) (lf 216197523944275980) (lf 53331750395977) (lf 69826438324327)) (node (node (lf 99516071190661) (lf 15033909344) (lf 99516071190661) (lf 99516071190661)) (lf 29140413874196) (lf 123709622509721) (lf 2056315)) (node (node (lf 10805813403) (lf 138552827412566) (lf 10805813403) (lf 10805813403)) (lf 1135012671697289372) (lf 69825364418591) (lf 3252619)) (node (lf 15235080355) (lf 8412634141899923931268) (lf 9003074083391570215076) (lf 3342673)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (lf 15369281669) (lf 114912455614661) (lf 1974473)) (node (node (lf 1187857) (lf 116559775957036) (lf 1187857) (lf 1187857)) (lf 12819226795) (lf 12470404365078758055954) (lf 16175194321)) (node (node (lf 87421443301523) (lf 1695939) (lf 87421443301523) (lf 87421443301523)) (lf 135801968320663) (lf 14967070875) (lf 68727664902236)) (node (lf 10671579287) (lf 105015911309471) (lf 53332622835744) (lf 3227925))) (node (node (node (lf 11074117765) (lf 15301927012) (lf 11074117765) (lf 11074117765)) (lf 11208532105) (lf 1925339) (lf 15772442795)) (node (node (lf 3422724115) (lf 117659824472116) (lf 3422724115) (lf 3422724115)) (lf 11879686289) (lf 119311307415701) (lf 2056437)) (node (node (lf 13745371906056) (lf 138551887888456) (lf 13745371906056) (lf 13745371906056)) (lf 12953526425) (lf 139103322218715) (lf 140204578824415)) (node (lf 10625756950164884619280) (lf 12953575585) (lf 9445746397716005191840) (lf 3260711))) (node (node (node (lf 9731907717) (lf 117657945423896) (lf 9731907717) (lf 9731907717)) (lf 129204361715875) (lf 14832738445) (lf 139104396091621)) (node (node (lf 10182836929063844724740) (lf 125356540198966) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 12148170915) (lf 122610110881991) (lf 16980549845)) (node (node (lf 7969822190145161560200) (lf 17047347326) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12953493677) (lf 9298167940976811278492) (lf 141304224686305)) (node (lf 8265006124671624773776) (lf 55531042021381) (lf 1876069) (lf 3342661))) (node (node (node (lf 112710479093893) (lf 14228357204) (lf 112710479093893) (lf 112710479093893)) (lf 11879686315) (lf 12396644407632502292496) (lf 132507192090855)) (node (node (lf 117108525670533) (lf 16912957564) (lf 117108525670533) (lf 117108525670533)) (lf 12416622741) (lf 119311307448473) (lf 8523833451)) (node (node (lf 14832378013) (lf 16107962464) (lf 14832378013) (lf 14832378013)) (lf 35738356211743) (lf 123710025195735) (lf 3326211)) (node (lf 29140078338083) (lf 56630687899719) (lf 60480052543558) (lf 3195229)))) (node (node (node (node (lf 873787397950718084) (lf 11543830572) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628540203047) (lf 7969930299079227113608) (lf 7315742819)) (node (node (lf 3288473609) (lf 126455380754476) (lf 3288473609) (lf 3288473609)) (lf 16040583343) (lf 14698602707) (lf 16175177937)) (node (node (lf 118208171548823) (lf 15302418532) (lf 118208171548823) (lf 118208171548823)) (lf 9076626847213796245654) (lf 1810525) (lf 16980484317)) (node (lf 14966579351) (lf 140200551833775) (lf 141302345490653) (lf 3227927))) (node (node (node (lf 13221798021) (lf 17046757502) (lf 13221798021) (lf 13221798021)) (lf 12416508041) (lf 6241787981) (lf 59930565189677)) (node (node (lf 3025491222364862709779) (lf 16107601972) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 16174817457) (lf 8117540287063797563540) (lf 2056439)) (node (node (lf 84122774184073) (lf 14362001487) (lf 84122774184073) (lf 84122774184073)) (lf 12550824091) (lf 139103053766813) (lf 9445881521099734106334)) (node (lf 123705863954585) (lf 9445602264933327044768) (lf 1859683) (lf 3178801))) (node (node (node (lf 10268844169) (lf 16107372568) (lf 10268844169) (lf 10268844169)) (lf 1053937981860438178) (lf 647239) (lf 132507057627309)) (node (node (lf 99516071190675) (lf 139650191573046) (lf 99516071190675) (lf 99516071190675)) (lf 12282388627) (lf 9076798002144061571222) (lf 16443416757)) (node (node (lf 102814874558611) (lf 126458065109076) (lf 102814874558611) (lf 102814874558611)) (lf 16980123821) (lf 53332690034775) (lf 1157564759124345056)) (node (lf 2886000675) (lf 117111747322053) (lf 59380406698020) (lf 3162443))) (node (node (node (lf 253969) (lf 15436316774) (lf 253969) (lf 253969)) (lf 1433647) (lf 123709085524113) (lf 140203907735727)) (node (node (lf 7822230220957683957892) (lf 12885549120) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 34638307680279) (lf 977398781112287384) (lf 16980599003)) (node (node (lf 14832345229) (lf 16107995236) (lf 14832345229) (lf 14832345229)) (lf 69823216672815) (lf 123710025162911) (lf 3227913)) (node (lf 55528894341157) (lf 127008023060679) (lf 495452590436827174) (lf 3277151))))) (node (node (node (node (node (lf 286739) (lf 3162479) (lf 286739) (lf 286739)) (lf 12148056227) (lf 44535120453701) (lf 1892581)) (node (node (lf 1302673) (lf 100067101294636) (lf 1302673) (lf 1302673)) (lf 4228243495) (lf 1728595) (lf 8855513644349823500462)) (node (node (lf 47830836387863) (lf 125357211287616) (lf 47830836387863) (lf 47830836387863)) (lf 30239925518358) (lf 6241869907) (lf 16846250171)) (node (node (lf 4228112407) (lf 139653412798566) (lf 4228112407) (lf 4228112407)) (lf 140200686117051) (lf 9371954918371161129118) (lf 3162383))) (node (node (node (lf 2483134469) (lf 1597575) (lf 2483134469) (lf 2483134469)) (lf 12282290339) (lf 1679555) (lf 4501501009324950700074)) (node (node (lf 2951695242168969035784) (lf 12483723316) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1369121227842879504) (lf 51132995510293) (lf 1007699)) (node (node (lf 6715326495144419672198) (lf 13893173320) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107974297) (lf 68725987057749) (lf 69827243532351)) (node (lf 53328528793625) (lf 35738356162593) (lf 123709890961569) (lf 3244321))) (node (node (node (lf 1630343) (lf 12483493912) (lf 1630343) (lf 1630343)) (lf 1515697) (lf 7315496973) (lf 68726792233005)) (node (node (lf 29138736029715) (lf 13087719478) (lf 29138736029715) (lf 29138736029715)) (lf 3691421747) (lf 1761367) (lf 2056403)) (node (node (lf 119307817394327) (lf 15435874383) (lf 119307817394327) (lf 119307817394327)) (lf 16980123835) (lf 123709890863261) (lf 9408965512754617893054)) (node (lf 123705863938193) (lf 1613893) (lf 6913024035) (lf 3211583))) (node (node (node (lf 86321394720901) (lf 12215091254) (lf 86321394720901) (lf 86321394720901)) (lf 26941055131685) (lf 1827023) (lf 9298226494919463764140)) (node (node (lf 86321931657349) (lf 1695930) (lf 86321931657349) (lf 86321931657349)) (lf 29140480991253) (lf 119311441764553) (lf 16577781975)) (node (node (lf 981871590655615122) (lf 125358687682646) (lf 981871590655615122) (lf 981871590655615122)) (lf 16979959965) (lf 69825498701855) (lf 3187075)) (node (lf 12013838499) (lf 125908377182341) (lf 125909316706469) (lf 3342667)))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 1335429) (lf 1335429)) (lf 11611185285) (lf 40136872591368) (lf 16175112393)) (node (node (lf 1433759) (lf 109962706092076) (lf 1433759) (lf 1433759)) (lf 12819243183) (lf 6107619411) (lf 141303419363565)) (node (node (lf 10256632915856673923090) (lf 139650862661696) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 105015642742935) (lf 14967087323) (lf 68727664902236)) (node (lf 10805829783) (lf 140200686117039) (lf 53332690051105) (lf 3293455))) (node (node (node (lf 10000343173) (lf 14228185172) (lf 10000343173) (lf 10000343173)) (lf 127005875298467) (lf 1925327) (lf 16040943843)) (node (node (lf 7674638256168252833928) (lf 12080242740) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460911) (lf 50583239688212) (lf 679987)) (node (node (lf 18143619768341) (lf 125357748158536) (lf 18143619768341) (lf 18143619768341)) (lf 12953526453) (lf 12839492374438441861196) (lf 69827176415294)) (node (lf 53330676293657) (lf 35738289045536) (lf 123709622460577) (lf 3309861))) (node (node (node (lf 1188963496839159812) (lf 10201194520) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 102815948431523) (lf 15906480325) (lf 132507057873069)) (node (node (lf 46730922074117) (lf 116560447045686) (lf 46730922074117) (lf 46730922074117)) (lf 3691405331) (lf 51682885648406) (lf 1728691)) (node (node (lf 7969822190145161576596) (lf 16912449615) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12550774941) (lf 139103053717661) (lf 141304358904033)) (node (lf 123708011454617) (lf 46734143692805) (lf 15504007331) (lf 3350935))) (node (node (node (lf 112710479126669) (lf 13423050824) (lf 112710479126669) (lf 112710479126669)) (lf 486415151055323172) (lf 53331750395921) (lf 69826438291503)) (node (node (lf 117108257235077) (lf 15302344804) (lf 117108257235077) (lf 117108257235077)) (lf 29140413874196) (lf 119311441666201) (lf 8523849851)) (node (node (lf 14832345243) (lf 139652339056726) (lf 14832345243) (lf 14832345243)) (lf 1135009372759752860) (lf 105784551419033653416149022) (lf 3260675)) (node (lf 15235113123) (lf 8412670170696942895236) (lf 1892455) (lf 3195219)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (lf 1368103) (lf 14027399365) (lf 131956832239816)) (node (node (lf 2214731789) (lf 117659287601196) (lf 2214731789) (lf 2214731789)) (lf 16040452267) (lf 14430150867) (lf 16175194289)) (node (node (lf 100615582834835) (lf 14228676692) (lf 100615582834835) (lf 100615582834835)) (lf 7010591510958326464662) (lf 14698569883) (lf 8389492828)) (node (lf 12819095707) (lf 140200551866551) (lf 53332488618016) (lf 3277077))) (node (node (node (lf 13221601413) (lf 15436144742) (lf 13221601413) (lf 13221601413)) (lf 1368229) (lf 1053962173398220994) (lf 9224444023324234498218)) (node (node (lf 5570207763) (lf 123157382692916) (lf 5570207763) (lf 5570207763)) (lf 16174686381) (lf 134704738771093) (lf 2007267)) (node (node (lf 17593863946248) (lf 139651399532616) (lf 17593863946248) (lf 17593863946248)) (lf 12819325107) (lf 123709890977949) (lf 140204310388959)) (node (lf 88521357631641) (lf 17248559295) (lf 9445746397716005126304) (lf 3309863))) (node (node (node (lf 110510650499205) (lf 123155503644696) (lf 110510650499205) (lf 110510650499205)) (lf 129205167055019) (lf 8707854109071898083468) (lf 132507057823949)) (node (node (lf 10182981044251920580612) (lf 126456051843126) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 12148170899) (lf 122610110881943) (lf 16980549813)) (node (node (lf 155037179559963) (lf 117661971955796) (lf 155037179559963) (lf 155037179559963)) (lf 12953493661) (lf 9298154428528259072156) (lf 141304224686273)) (node (lf 1335331) (lf 11953868503918762827780) (lf 59930162520101) (lf 3211591))) (node (node (node (lf 112711552966797) (lf 14362574934) (lf 112711552966797) (lf 112711552966797)) (lf 11611185293) (lf 123709085556937) (lf 140203907735787)) (node (node (lf 117110136348821) (lf 17047175294) (lf 117110136348821) (lf 117110136348821)) (lf 9002839869819446395028) (lf 123709622395033) (lf 8523833435)) (node (node (lf 10537312397) (lf 138553498501216) (lf 10537312397) (lf 10537312397)) (lf 69823350956087) (lf 140202833862875) (lf 3350935)) (node (lf 55528357404707) (lf 1468220762757857351) (lf 60480052543526) (lf 3244381)))) (node (node (node (node (lf 1089541) (lf 12080701492) (lf 1089541) (lf 1089541)) (lf 1324087980348203042) (lf 745549) (lf 7315742763)) (node (node (lf 5435957257) (lf 16107536428) (lf 5435957257) (lf 5435957257)) (lf 8781505959783715651750) (lf 14430134419) (lf 17248952529)) (node (node (lf 118209782161559) (lf 15436636262) (lf 118209782161559) (lf 118209782161559)) (lf 9076653869361651826838) (lf 53332555817045) (lf 9445872513900345131228)) (node (lf 14966841503) (lf 140200551833759) (lf 123710025212065) (lf 3277079))) (node (node (node (lf 7231862348606289805445) (lf 10470227992) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1515687) (lf 7315529805) (lf 68726792478765)) (node (node (lf 10134659219) (lf 138550545711156) (lf 10134659219) (lf 10134659219)) (lf 16174686353) (lf 9003002018649834406036) (lf 2023651)) (node (node (lf 101715094462613) (lf 15033172047) (lf 101715094462613) (lf 101715094462613)) (lf 9224227823600260169882) (lf 123709890928845) (lf 9445881521099734106302)) (node (lf 123708011454623) (lf 1614019) (lf 6913040483) (lf 3244337))) (node (node (node (lf 110511187435657) (lf 138548666662936) (lf 110511187435657) (lf 110511187435657)) (lf 1053944579064430763) (lf 778319) (lf 139104127590605)) (node (node (lf 117108257235091) (lf 12886425664) (lf 117108257235091) (lf 117108257235091)) (lf 12550824099) (lf 9076770979996205891734) (lf 1135041811574325428)) (node (node (lf 120409073885339) (lf 16107864148) (lf 120409073885339) (lf 120409073885339)) (lf 16980123805) (lf 69825498701915) (lf 1157564759124345024)) (node (lf 3422871587) (lf 125908377215173) (lf 55531914428452) (lf 3195211))) (node (node (node (lf 385055) (lf 1966236) (lf 385055) (lf 385055)) (lf 3288719399) (lf 132505178546321) (lf 140203773485287)) (node (node (lf 1237015) (lf 13893107776) (lf 1237015) (lf 1237015)) (lf 30239992635415) (lf 1008925627905540248) (lf 16980598971)) (node (node (lf 8117288054694580748428) (lf 138553766936676) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 69823216672799) (lf 140202833862815) (lf 3326217)) (node (lf 55528357404677) (lf 7896134315035445444742) (lf 16040911047) (lf 3318163))))) (node (node (node (node (node (lf 141839281831940) (lf 3211631) (lf 141839281831940) (lf 141839281831940)) (lf 15369281699) (lf 40136939708425) (lf 16175128777)) (node (node (lf 1433745) (lf 12483657772) (lf 1433745) (lf 1433745)) (lf 7449468967) (lf 5839167571) (lf 9372026984762365821102)) (node (node (lf 47832447000599) (lf 126456722931776) (lf 47832447000599) (lf 47832447000599)) (lf 34088551759894) (lf 8255152219) (lf 16846119099)) (node (node (lf 6375596055) (lf 16913399932) (lf 6375596055) (lf 6375596055)) (lf 106115691372719) (lf 9371950412022486253726) (lf 3211535))) (node (node (node (lf 2483200005) (lf 13422878792) (lf 2483200005) (lf 2483200005)) (lf 12282355879) (lf 1794253) (lf 16040960235)) (node (node (lf 10805715081) (lf 105565196386356) (lf 10805715081) (lf 10805715081)) (lf 11215908654132681342992) (lf 50583239802948) (lf 1007667)) (node (node (lf 7895918115861830975622) (lf 116561655005256) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12953526455) (lf 68725987057741) (lf 69826438225983)) (node (lf 53330676293663) (lf 4362584112) (lf 141302345474257) (lf 3277089))) (node (node (node (lf 1122313) (lf 105563317338136) (lf 1122313) (lf 1122313)) (lf 828759099600830600) (lf 14027432133) (lf 13429720636300764741676)) (node (node (lf 46730922074131) (lf 109963377180726) (lf 46730922074131) (lf 46730922074131)) (lf 3557187619) (lf 52232641470487) (lf 2056371)) (node (node (lf 119307280507017) (lf 15436734566) (lf 119307280507017) (lf 119307280507017)) (lf 12550840493) (lf 139103322218653) (lf 141304359002353)) (node (lf 123708011454621) (lf 46734412161093) (lf 15772459235) (lf 3244351))) (node (node (node (lf 95117487743109) (lf 1523868) (lf 95117487743109) (lf 95117487743109)) (lf 59926672416811) (lf 1958095) (lf 9298240007367613317292)) (node (node (lf 99516339658901) (lf 14228602964) (lf 99516339658901) (lf 99516339658901)) (lf 3557179428) (lf 119311441764505) (lf 16577781943)) (node (node (lf 981886983952629915) (lf 126458199326806) (lf 981886983952629915) (lf 981886983952629915)) (lf 864793395117523100) (lf 69825364451415) (lf 3195139)) (node (lf 15235063971) (lf 8412670172896167502018) (lf 16443613413) (lf 3178833)))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 1597573) (lf 1597573)) (lf 12148056197) (lf 43985364631560) (lf 1974501)) (node (node (lf 1695919) (lf 11543371820) (lf 1695919) (lf 1695919)) (lf 16040468655) (lf 5839151123) (lf 132507192107217)) (node (node (lf 10256777031044749778962) (lf 13423370312) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 135802505322663) (lf 14967070931) (lf 8389607532)) (node (lf 12819112095) (lf 140200686117023) (lf 53332622934096) (lf 3326223))) (node (node (node (lf 13221568645) (lf 14362402902) (lf 13221568645) (lf 13221568645)) (lf 8486322024707295297670) (lf 1794243) (lf 16846282987)) (node (node (lf 1204243) (lf 13893009460) (lf 1204243) (lf 1204243)) (lf 16174686383) (lf 121510599237829) (lf 67076786634802)) (node (node (lf 18143619751945) (lf 126457259802696) (lf 18143619751945) (lf 18143619751945)) (lf 106115288703129) (lf 12839492372788973043788) (lf 69826371108926)) (node (lf 53330676293649) (lf 4362469408) (lf 9445746397716005191888) (lf 3211559))) (node (node (node (lf 1188989885118226436) (lf 13892780056) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 129205167038635) (lf 13758931085) (lf 139104127639781)) (node (node (lf 46732801155093) (lf 117659958689846) (lf 46732801155093) (lf 46732801155093)) (lf 12282405043) (lf 47834259308566) (lf 9224480056518695862450)) (node (node (lf 7969822186296669536392) (lf 16913129596) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16980074669) (lf 139103053652125) (lf 141304358904001)) (node (lf 123708011454609) (lf 55530236715013) (lf 15772442787) (lf 3178821))) (node (node (node (lf 112711552868493) (lf 1278031) (lf 112711552868493) (lf 112711552868493)) (lf 486415151055323148) (lf 53331750363153) (lf 13503516619794991923246)) (node (node (lf 117110136316053) (lf 15436562534) (lf 117110136316053) (lf 117110136316053)) (lf 3557064724) (lf 123709622493385) (lf 8389615723)) (node (node (lf 10805813397) (lf 125359358771296) (lf 10805813397) (lf 10805813397)) (lf 1564735) (lf 105785658228184424664121374) (lf 3285391)) (node (lf 8338730055520019054755) (lf 8412670172895966150788) (lf 61029808365639) (lf 3293523)))) (node (node (node (node (lf 1597587) (lf 10201653272) (lf 1597587) (lf 1597587)) (lf 30239724199971) (lf 14564270277) (lf 1925227)) (node (node (lf 5435957261) (lf 123156845821996) (lf 5435957261) (lf 5435957261)) (lf 12819226791) (lf 14698586323) (lf 141303419363537)) (node (node (lf 118207768879251) (lf 14362894422) (lf 118207768879251) (lf 118207768879251)) (lf 9076653869361651925158) (lf 16846119067) (lf 17249050861)) (node (lf 14966579355) (lf 140200551866543) (lf 123710025212121) (lf 3326229))) (node (node (node (lf 11074183301) (lf 1966215) (lf 11074183301) (lf 11074183301)) (lf 11879637129) (lf 1679437) (lf 1941613)) (node (node (lf 3422740499) (lf 125356405981236) (lf 3422740499) (lf 3422740499)) (lf 132503030833297) (lf 121510330671253) (lf 2007251)) (node (node (lf 17593863929864) (lf 14227767375) (lf 17593863929864) (lf 17593863929864)) (lf 12819325099) (lf 139103053766869) (lf 140204310388927)) (node (lf 123705863954589) (lf 141300197744817) (lf 9445746397715736690848) (lf 3326247))) (node (node (node (lf 10268778629) (lf 125354526933016) (lf 10268778629) (lf 10268778629)) (lf 129205167022243) (lf 1695823) (lf 139104396091597)) (node (node (lf 10182981059645083369476) (lf 16107618358) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 12550856883) (lf 9076798002144061571270) (lf 16443547861)) (node (node (lf 87421711769747) (lf 123159530176596) (lf 87421711769747) (lf 87421711769747)) (lf 16980123829) (lf 9298167940976408625308) (lf 141304224555201)) (node (lf 2617548835) (lf 11953940561512800755716) (lf 59930162274341) (lf 3227975))) (node (node (node (lf 918820095555379332) (lf 15033663584) (lf 918820095555379332) (lf 918820095555379332)) (lf 15906218149) (lf 132506252353741) (lf 132507192090799)) (node (node (lf 117110136283269) (lf 13087801408) (lf 117110136283269) (lf 117110136283269)) (lf 1499191) (lf 1008925627905638600) (lf 17114833147)) (node (node (lf 121506572181645) (lf 139653010145376) (lf 121506572181645) (lf 121506572181645)) (lf 69823350956079) (lf 123710025195679) (lf 3178761)) (node (lf 55528894275619) (lf 1468229558850879559) (lf 56631426072614) (lf 3277149)))) (node (node (node (node (lf 1409359877) (lf 12214919222) (lf 1409359877) (lf 1409359877)) (lf 1324114368627269666) (lf 876635) (lf 7449960547)) (node (node (lf 3288604689) (lf 138550008840236) (lf 3288604689) (lf 3288604689)) (lf 1450033) (lf 1744981) (lf 17248952497)) (node (node (lf 100615985488019) (lf 1966275) (lf 100615985488019) (lf 100615985488019)) (lf 9076653868811560468630) (lf 68725987057755) (lf 2089087)) (node (lf 8191210140627843104918) (lf 7084410014100092207262) (lf 123710025179345) (lf 3326231))) (node (node (node (lf 1122439) (lf 94568200896536) (lf 1122439) (lf 1122439)) (lf 1368201) (lf 6241755205) (lf 68726792429645)) (node (node (lf 10403111059) (lf 139650057355316) (lf 10403111059) (lf 10403111059)) (lf 132504104607889) (lf 9002984002601856041108) (lf 2023635)) (node (node (lf 119307280507029) (lf 15034081376) (lf 119307280507029) (lf 119307280507029)) (lf 12953542837) (lf 139103322218709) (lf 9445881521099733975230)) (node (lf 88521223381137) (lf 1630403) (lf 7181475939) (lf 3260721))) (node (node (node (lf 13490069641) (lf 139648178307096) (lf 13490069641) (lf 13490069641)) (lf 1053944578930204834) (lf 909391) (lf 139104127393965)) (node (node (lf 99516339626131) (lf 1597626) (lf 99516339626131) (lf 99516339626131)) (lf 12550824083) (lf 9076798002144061472918) (lf 17114783975)) (node (node (lf 102815008776339) (lf 138552693194836) (lf 102815008776339) (lf 102815008776339)) (lf 12148121757) (lf 53332690034719) (lf 1157564759124213952)) (node (lf 3422904355) (lf 117111478853765) (lf 59380406452260) (lf 3244363))) (node (node (node (lf 647215) (lf 16912711804) (lf 647215) (lf 647215)) (lf 4228259887) (lf 132506252353681) (lf 140203773485231)) (node (node (lf 30238247673875) (lf 116561118134336) (lf 30238247673875) (lf 30238247673875)) (lf 34638307581975) (lf 1008925627771322520) (lf 17114816747)) (node (node (lf 2214846487) (lf 139653278580836) (lf 2214846487) (lf 2214846487)) (lf 11732696719620923834398) (lf 140202699612375) (lf 3178765)) (node (lf 55528894275589) (lf 8486430125394151096454) (lf 15503777959) (lf 3342687))))))
set_option maxRecDepth 524288 in
private def p2313460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f40cf4b2b926225a44c08b29890e2c9e1f984ce8cfb1d0433e8a23923e10d22aac74106da15543818a230d092c962db84650afa024458fc041007e054258bc70905c6073419983bb070a0db40bd8b2312962c6a3a1c5571612098c38482e30e9a2c5c15d8b1f0e86073419983bb070a0db42a2817b16462c6c233842d0d42183c3324b2380b602b23a1c843058a183c17381fb10ad1d063a186bb0e812c8630984fa963f0aec3a6870905c6118423f85a908ee166458d8849102e266c51887410cea10d429a883c96370ccc1dd8385071a0e3c1b6809102f22c6a58bcb1711852c7630988f88aab10a42aa4b17858a26ec30789048aaf2c5c30785569637010401f81488aaf2c5c28d8b0916362c7442b81fb0aad2c763a7851b0e12127c2a881c10e2a1904476833305760e141dd4b1b920a2c663208714962f2424384849f0aa22c561a188f096271c4435284a69623121c267455794b60b9a2a8c557084e1542587c60f12dd2c3637687109613033c5844b0b81fa136a584c51b15a52c1e4108090960b2414581c60f12112c0652d82e895ff18c412d4afd891a156c2654afb8dda1cb257cc8130ec6001a3e8c8110fa12bde13e830095eb05440a980bd02512bce07e84ce8ef720443bd4af18d761ac432b871c94070c9c5014aef89ba137c24d858480ef114c03b4ad395a60ba23f2c7e508412bb6162830495d71afc25c4ae98a9a12f2573c49509ca12f2572c5370a31281618d8319052e2812571c315063208cc35882f495c31b6c17a86cd097d130e0678136897712ec35b84c295bf1aec18b4add879612aa56dc5c30b8a268a56cc52509512b5e35284a895ab0b141734ab787962ada569c6ad09512b4611289d6959f041c1814acd87e617da3c3c78701012b2e2de85f2959311c404087e710261e12563c28b04b92b161158316958708d418d4ac1890e12a255fc75513112af6090831a957706540b347df8fbe108255cc60913112ade2de85d8956b047426e4ab38b1a04c2558c1ad02612a5605f8a94955f177435484aa955b0f2c4fd44ad879612b2555c11d06312aa61b78316954f1bdc37e88f4954b047419583189547033c2554aa193120b9c0fd8a9f8c1e25fa54ec6f70c1e26220a0c141048d2a6e52389349533089418b47e18fee1dbe210876f0fc12a5e14881e904c12a560c981689527047418d4a918dda28f2547c5db151b1a8c3874a838a6e2a0a545c0cf05dd29ce0e482b914e52a260408381150f1e2c40587c8950b064405480908f23001c06a876310261e42541c49709812a060d083a894ff0dd41d34a7d892e12e2157c2af012129ee07684be94f31b0c39e4a258dee289253bc61310d929d615f82b1012129ce19983ba8fb702a414780908ecb1d943ed842094e316f42ed4a6f902a1d9a536c4010c160ff2535c6ed0e1d29a630c861f0bb1299e0cb85130b09299624384cc94c7103404e840a94c3033c52fc2e90d5a12aa52ec6a70e59296e353871094b31ba418c4a5782b627b252ac7dd0841294e371831894a30e5c1cc8090949f184c4b94a4d8e92292e2bc86e10e7d272e16c89ca94931b1426d4a478c262622522c0e9148715343698495097929060e1814a947f1bf4381898a8eeb1e7c21087750fc928f62b0872c8c3b0e5418c4271844e0e4418a424984d609c430e824894771b2425e4a39946621b251bc547038628d623c84f50b7128ce309887c94630e341c78090945f089c0484a2d89ea070c0a84a2b8dc60e7418c4a29889a112c38e4a278dee1c72512c6790e79288e36f873e9443209c50fc613106d2876381833c94371bb4320870e9433089400d4a178d4a1c4250aca0911f1284e11282d9063528461128246941f0b141754a03844e280c1c38a0d8d820c72505c22505b20c52504c6131211281e1468a05831e0242501c38706292806309889c93ff0ab404849fd892e12f24fdc487095527e637084da8f4320543d049f789e603740a747b9902a1ee24fac20b113127ce1988333114d245648a801a93e316f42ee49ef905a24e404849ed893203024cbc90f104e265a4f5c8df1042006a4f4c61312b9279e45589e58c2622ea4f1c4f5039a05424f0c8b70c1a22ea4efc0ef09e6053a4eec9d112591ece40587b293b7065c0b249d9810210843c388150fb9275e18b831b0332049a4eac5410979274e24a84dc93a3183c49849cf832602fc09249cd8ac216424e5c2db003527262a285350869271e24a84d6938b037424c84bc935b27044d649c38102013c3c288130eed2706470834910d926e62fa86ab060926d62de89b48f1f02043ba878e935b26b44dc88e0937f22341ac886c937b07c417349b9918e22ac307892d058a26e24ddc1fb05cd26e617381fb111a0d34436422f83d208ba4dbc3c5095526b637189ad0e7d26d632085da936706b41d449b184220bd24d7c47f0b6926b61ca88e0935722341b2886c9353001c0408767102a1e1a3b5c2c511c20e544634769800e1dac3b449a7858a0ba24d2c085010e0e7a4d1c00708421da440887de93430cc417a4555886615523b9c0070eea1dca4cfc09f133b0204152878510261eea4cdc6ff0e0210d24ccc1c5036e02424cbc205041e006a4cac8e111da239c1e584a6886310c400d4993820e133a4c8c10b0ac60dcc4c7c4cd0d5a0c0a4c6c3dd0971) (ReplayFast.packedGroup 6 0x244e162830292230b14180490f802e206247bc3bd0981231657c87690f521f7c31f8200803720dc00d48a9906223da445c8391189212640b884890d7207c454482d9046222a415c81d10d520664168914902b20bc40a4813906a204a408c8191021202e419880a900b20ec40247fd90361ff23f9c8270fe5209637d8ae488c7118c5364435905610d23e6c8290f990efe02283be845f010c117440188c610021fec46307f90ffe23183fe8fdf20ac3f743f988b60fe21fbc45b07ed0fd622d83f4886b209421a4019803210d2007c00f0869005e00b84348037247c00d48f79232006a462c92100352126424801a9153231400d488b91ee006a435c8a90035205648b801a9027247400d481190d6006a405c91b00352016491801a8ffb222c00d47f3921e006a3f7c91300351f36488801a885f10bc00d43bf877e006a1e0c3c100351096212801a877b0ef400d43c38786006a3e5c7cd0f951f0e3e687c28f6f1f343db479f8f9a1e7a3cbc7cd0f2d1df63e6877c89271ff424944218ffa1082040c7fd0101001e3fe80068edb202c3b647b190221ec23d5c8110f551e6e408879a8f2720443c947d790221f5a3c4c8150f111fb640a8a548ecf20543b347e3902a1fca3c0c8150f011e1640987848f1b204c40244938fde124a3c4c7ed092510863f1842081031e3404047858f0a02023b8c7890101001e3b880068edb1db40034a2f865628ba15fc45f057d237e47288de95cb125c5724a6d877e29b2138c2d704e119c622f867088e31164238466f88be19ba2b8c45d0ae115b622e856c8adf11742b7447388b211ca57fc395168d1f6e23387da950b11945424a838da62a0a1f4c3bd07d1120e2308482824f01040934129808204a2092c041024908be148822e8d0b119c342458588ca16121f3c3bd07cd0fae1de83ea87db0ef41f6468388ce1a0a343c4670d0d17461e185d08b0f11942c3458388ca160a200c3bf08010ff61df83fc8d13119c34443ff877e0ffa14ac29515fd299e2328a66939f01044e74b5387161d3c1dd4b518b7a17d25a7cad70e212d362bc85b29697121c08384cc9693183c43c478b8f160202537c00714de1e625a3c6e30e061d125a2c6bd0d6217aa3b3c767000d2d0e0298246968315643a24a078c1e23b2054c0a9140d272e06782e88fbb1aac2ed47bf8dda1c323d3c12106311d8e00382010ec6204c3d442b78af211e427485ae85570adc1558090857f108433787dd102a201a0cfc7bf10161e9a0bcc19f057e28640bc88889337016c591815308a600c403c417990c205e444e874f153e22820bcc179107e033c28d8b0082f32d0424f870913360ca41dd81791116206c4488709093e266c19482b9055a024408c814900ae08dc4e5831496830e0c4434b3f8dd2048c18c4b258082010c41d86e3063d18be317873f044e1b1c18b4b078cf61a824e4c11d09b126564728b068aa301840a944818cea1cf215fc19f143221842a8819f1432224444589c9164a206c444851b093e22743ac8b3f161a228433a899509021d0451882bf08fe1a824cac6370c92265259fc19f14320d0c4444b3d80b605224cac7130d4a265259dc8791673183c43e4b37819e2c0250cca19166b0d041ac8866966715ac2b389d8943321a41a688dc8947128c2534551833e146c2a8888514322cc644c8b2f8c1e2272596cb2d01012cae2c78405099515462a888c3165624220d8c08103622cb63c288130f452cae28d860f14322412592c19f1412184c44e835910f9137e08d857b09b3136435f84de950f0dfc54380808f17202c3c54b1f85fe133a2a8c709093e0d642a84b1b91d623d42b088e8962f033c41e43ef877a0fba46fc8df1392219a02fc05f01592c2633a864d0d412926370857909d2292439f43fb87f6135a57ac487094d286616287151626175c17344a38d52128c2ee484f822e136a0cfc19f109e286454fc51b16192866309851b143224d2517c319062e04645174a1996260f2c54f49ff823a05324f1c227062d266e0e081cd0aa103ee01b80fa909f067c28d8b0d131116a607e84cc8aaf0e241c3809089031d442cc857d14ea1a820cfc5571612098c38482e3033e1b8c24085a91092211c40b884f07160c9c4f1873f0e06266c2a2836c93c716742be83bb0e870ae44ff45a9865616a40e6838b14e60eec15d82ad0c5e16642cb8b248c5f1b8c3a0873f08ce1b1c317831704561a122d4c82311fa0cac13189090b5216740e589e28b5323dc47e88230e860cac371851b0b52168c2cb89e3057a2c8c229899b0e7e1cec33a84350a6a01e4018803302920c3412349e38dc619f43a0873f0cf61b1c048811906311d0e19586e300b6015c4e5867d06320c5c08a8a188cfb0e6c1ce80908b53054c0a880c3023a2b0448044818e9a12022aac11d02a1067e2ab8743033e12063a88908833f1d0c2ab8b09093e067c42d89090b32168c2d482630e120b8c33e82630e120b8c4848333163e0ccc240808500b62bd2240c3330892118458d848114620ab4030815302f2155233ec5a30b520ccc33e805b14e6054c1c2817906d919f619984490b52118458d8481055a01844f18041023602420cfc7431612216c3a1855704c624240e68333162e0ae41568b2509ea165c27588371296098c24f870905c628c404885550a8a14d40b6867d1656)) (q (ReplayFast.packedGroup 6 0x338637786390e1d337e0fd87dc99bb12ac35485d897c70b144dd45bf8b7e2f8a18ec33305720ab42ab809102320c7266dc11513ed336608e86e909ce274a66bc1fb0c82335617386a70e1d334e57c87cf07a9334607689ea999f026c5444ccd865604640a84ccb82a606340a74cc981860bba663c27f0b2a164405181890ee133161e58a5e99870a0413e85f4998323bc30488f0944b1d1c36f8a24997f0b9c35585dc997b07dc3b44cbb83f60a922a7c8e50a76153c5af4cb9834204c263ecc7d0e1d32de2bc874d0e7532d633c86df0e76067439e4cb3813a02642c94cb197ce132a657c6a10e8211fc2be8090995b184c4704cab87962982654c1f318e9329e0eb82e699430dc41b9878f0f0a1eec650851f0a4e1f94652c2a519471bbc31e870e99431e143dd87110e2a1bbc37889d90c8a0a9264fc1ad075d285e2928a1715b132761f984d099371fe42b74c7b85d231ec3884c9985a60b544f54c97835a3256292859099271ab42674c91820e2ca24eac0f513a9323e21c89d8991b1afc25f4c8b8a3e1bc43884c898e221c3c2218c878a3e1f7a642c3a7075e30bc1b881af13b1320e0d783ae8337066c0944c818342052263fc5630ab62762600c559180131f635185d898f7030c28d84bc98f30bbc1738c778196247a63ac7870ee21d9c48f80c505d11f763ee82e698e731942ec4c718156106a637c37706f22762636c2150bf131ae058810c98d3047455a84d90d9a1cc418c4c678a361c42632c6a30e19318e2b0856315112b860778ae098c30b64373822d063d29e636f86790e9a29e43004c5f89ba135c0cd80bd02492bbe26c84dd15de1b340ce8b3e8eff1e143bf806298ab1bcc62a4c5d890e132a62dca5d060131661e7891e98af125425c4c558dea2762629c047081d314635485f2989f172c3674c4d8a6e12f2625c5bd11d931261ef8a7a988f041c5678c458d5a1332621c3f30be531061eb87730fa530fe334873a987b189c39e4c3b8322161a568c2d306462b4261cc20f040a27aa61bc20f08613006600873a986b1b3425e4c3389e612fa618c33d06860592617c373185b069c1d44291818606840a941e9852207a2175c1ff05d507a60f4825a855f0af41574c2b858a0dd41814c298fae1f7a613c1d70be930960c68124984712e4610c4bd183f00e41f54917922e112c5ab4c1d8d4e1caa60dc2cf064a0c6a60cc48d091e268a60bc25703dd305616c82db0779304e3ef85690ee1304608281011351303e16582cd0ecd30362bc89c689031c143a683950dc61202605c6b50d9212fa604c35510cd301e33f873c980b1bb4601c3750e59300633485f297ff15843944bfd8bb21aa42534bfb8a421c4230fc61f0d5d2fe629284870ac22b64266812d0b212fde1b7874097eb14943884bf3891612aa5f8c2cd0d5d2fbe0bf81870b21037e07880df10312fb614082be97d716fc2ec4be98cd617ca5f3c6a90bed2f9633a86ff0e752f8e3ef85c10ed12f662bc8bd89007191c210880297c312242534bdf92f625bc3a6897e8fc31f842954a538716294a5eec35506a621825edc2d510d526de06189b697b313a42d94bd78dc61cfa5eac1a90ee12f4e2e485ea87d318341f4444584da09ac222806297a3068c1d44bcf8db225f203ac07508a92f364a78019001e005c44549398ab21cb2487c939121d2f2e36886530e392dbe5e28b6e97932da432b8908978f11dc2da465f8cb2197c5114bc58ca61974511c94b14452dbe4bd89430cae00640078b6e978711e42da4bc190fa194c43c4bbf8df21bec5b54bbd81fa0c625ddc37d06f61e1a5dcc91f0fbd2ede0c28130976b2e742548ba997562ea25d9c35706c621a25d8c7490e8e25ca5d7c36106c621825d6c3c107861b3a22cc45908ba164a5d5c4a9087e12aa5d4c76f0fee14b22b6cb9d0f0a1e2c3f887fb0ada121c4fd84a9087e14b25d3c02b0ece1eba3abc7570eaa25ca5d2cb9d0ad92e8e55f890d0e8e242255fc74b157d2e863fc856c973f068c0c38130973b122428184a8973715840884b9994de04425cbc18103061cb25cac45f08ba1ca2487c00f121d2e4e2ac84cc9723085407e831e96d323f45b44b5d801e2d725c7c56502212e361bb83790ee12e2e23887650fcd2dae4578b6a971303f40994b878c4e1a125c2c1ad10ed2e0e4658019001e005c4354b8186c621ea5bfca3d119d2df61e285dc851f0a3c3424b7b8a3a148c3f24b798ee22dde3eb83f696eb16f42fb4b5f801e2d7a5b9c55d0aca27625b8c891113a195c5b0c00f16c12dbe00b880a96db122c2544b6b8032005c007882a96d3006400b800f10592d9e361873a96cb0204406866e96c70b4c4454b61802e00643fe4b5f8032005c4f54b5d8032005c408490f8032243a5adc5590e7d2d660c980bf02512d5e35986c509792d5623f874d0b7108ee10a830501fa052c11d814c968f1bb457d83a9074e1c440c185030ada027c572c78f0ffd29b63e689a894771ad451d424d85ae0934101822503de1af418d831702320e44048805b0566091a52ac0dd022a044c0a4827100b6024250ec7070a311b9626c84db0dca0ffa4c6c6d70b8e1b3a491c2d7072a2872490c6d71319247e16382c90ed12476228844d0981246e02980ac92331b5c2f5411385be1264089815f0181245e35986c5097d245635c86cd0981) (ReplayFast.packedGroup 6 0x23c6944aef811e2bba657c08f195d0abe04782ae801f023c0074017811e005a52ac08f14a90936047824c8033023c00c4557811e155a054c08f015119f6047867c94a3023c5284a31811e28c2517c08f145d0aae04782aa940b023c5024a75811e29d2048c08f01212666047899899db07dc4624ab1819e2ac260fc4b9007212f2514c4b9097a28a460f45cb8a221b3a127c5cb0e0a093a490c4e51241320e29a8c6189360572555c3dd09752a962c8843b0b2526a64af887f0a9614e45e649538a9a14dc2a48870929f03f44a5c2d70635251e1e58aa292871ba416b8aa4927f085407e831491fb031406587729197101c2f948af81321042448c3f309951d7e0eb89a888cf1584532446589320f02230c51b128d115e2818710885b03f4268442b822a0c6a211c6e91555023e047894f085610b421188e506a221c211ec31f047a0c621accb8d04bb0a8c641408f811e22bc6c088911296335c6bb40f1869a2392047c3590ebe24fc04788cb08ae23f44a986ed06ea29fc396872b14d62c341d486190502110c2818b97013e2762047c75f06b2252c49f87090746183c4a1808f12a6286c448842b085a108c1af8870811f0c8c1678c611296023c216846108ca119c3a686e315fe1a846768241056a08e436186b304ba0c6c17a81ef017a03c41b54947834216d247ecc611296118423284670e9a1a843a0829f06de0e9a3afc3590ebe23f2492c1af0f1d17a626084bd0bd200ec20b83ea91fb252c30786090c26250c4a3892511fa232c2de845719c230bc6c4851f0a4e32143f287ed19861fe4403878f0ce206bc05185f30b260fcc2b84d89985e33842de84570e2a1c44690863f0de227646618c849aff14941e58b1291fb10ac21684231afe1c3c438864106be22423afc58906b21c241d18c6112961184233871f0ebe1a8430782b51b12250a1accc611296118423388fd0c1e0aec4a186a10e9e1d544a9894f085610b42118a1b11220d644384d8994362242264c4c90bed361e69987909b0b139c4e34d838796177a630cc611b0310ac216842311ca0d344384d7f885610b4232842308ce1bb44728aff12a535f605883049af70a8c6504d7985462762630c94b18c235de307894298c3224431b842d0846174c3328d77115e07ec5388c609aef10ac216842306c621c26bac2c506ea0c026b9c7ed05420a8c3c34ced8dc633b23f7c1fb14e103c607887ee98c318244a347a59a26349c048422d8f4a06ca09ec6e7045a318409e83169ae303243b34a6f81a203245378c6a9adf152c22a4d6d858a2b3a5bfcb7f11a135ae06784a89ad3031c5b64d67890a12a26b2c6c7196d358e1f289149ac3335c6a94d5f87fe13826aec1f9123d356e32486750d4133761e58cdc9ab307ec1774bdb85a62f6a6abc72d05121ca26aac0811019354e30788d287d317ac22583e8909f12744274d51826a04dc05881109a9f18fc6a6c5270e29352e3768ce114d61c4431f851f13b131de17782e718ee346a6a4cd13062e07bc14983a08cab19543248bcc965b2cb40d94ce58dfe1cf250ec91719c919ce32d864d1799093e127864d0ce618d2315c7050c560cf20aec15d1439351e55386d30a6e1c7259ec333167929560088a5495a3004c568424d802609325b8c5cf16e1351638186ff0e022392333c5251619198633084290ccd15b622e856c976b11745da4cc788b2331a657c74d195d318e22e8c6298ff117463f4c1388ba304a599c45d166529561958a5496e711745b94cf38db633ca568c01515a134ae4a489d89a4721bc4ec424d86560932502cd01140933fe3788bfa96870acc5a14cf18d8234aa65bc74f19e1305e3718cfe978b1b8465b4ab58dd22ad25b8c2dd182d2d863288b70941b1ba4506465f8dd2348a06fc0f501bd1946328865e8c9f193c5e24b5f91222d82472c8e516bd044e06e811299cb1c146724c9985a23262231c04508c51006022840087ff01141ff4d438d761af4149829b0c69350631b8ab69a7f16f41e585dc9a7b030c0a74d3b81d634e610782f49a6f332c0944d358a6214f400c4d33879e07fc2ee4d31804e0352618c525166d064e19e81931861314662884ce9a5f0e0c16b8316968708345a14d2d81e603844154d2b8d9a0c2c27049d79a02275a1fec04507f934a62ab8b3f0121349e16b822707220c5a692c6cd09ad348e24e812109c1348623781af0b29347e23785929a3b16f45664d1b99c2322268cca1b10b9345e1e483cf134534562b08a3d0d4a132a689c31b03320c5a688c19d09c1343e37687289a1b1c0c1ca873c9a1714d428c4d098932341c36682f49a0f081410783c09a0b146c38a4d03897e12f422583ea9a030104021831a99ff089c1cd831695330b6454c46c98d92130267ecbe7099d33ee115831a99d707cc3b440bf817e33aa2fdc5bd0dda27643b886390cd618943d885fb03b6087267cc3770cda1caa67bc36310c933d616c82db105933ce25e84b901c60ef2678c38d19df19ec39e4bbb97761e1c2b2872c99db119c232873a99d7064c09340498196012409b4ce98aea1c0439f4b5d85b208b418d402d829a00b40a84abd85b20efa506c2db157921c64388b5c862b283418a4ce7890a1a9449c851899cb1bf43838bcc99c70a4c14b81ee824b10d400b801907820efc40a85790dc2138426b84eb0249))) (q (q (ReplayFast.packedGroup 6 0xd4443d4cb186b2398473284f710ce218c195827108e239ac06180ed1cda0dbc50583150fe6205410a83f3196139b652e82e888e30bdc0958011015e295408981a1012211640498593154a0ea41bc837710ea1e3c5c687eb0f3611c40868c9c9cd70b5c369832b05ee04ac734836f06f20ddc50583190d7e204400e80570292068422c85910b262a9428d84c1078a0f8c43a8e6b03a606440c58825075e003c05186170f161e3c3f2879d091a38ac2664e6b81261e143bb87e7009a397c2384e698656392c1958271007e015c02d80910726282c3f98e631029399627388729cc305541ff83590656391427b86d301d2153472c83511cc20b6c4f681571cc9399e4708e6311d1398619580e91cb239840a481b51ccb36ec47088e906de398e1f98d149cc30cac023803f00ae23dc50986bf09820f1447088e91cbf0fcc20648f7878223da72cc05b037e0522722c32b0dd2139c5098e151a220b5c473435986b239142768e1f1cb6158472c80fd14c9396e333896a9cb3393472c8061065609c472d8e571cbb05246fbc1b51bed396e505836f0c262bec4c34e598cce20e272bc6671c3139560728d109c1f0b6c7074e4f88ce259a1fac3f50bf10d6672284ed02aa0bdc0958e4f10ea218c43384870ac221bc266834f06b1394e1a888ee9ca3184c4b44e4f9c8a0d447264dbb9b2e36ec18a4e4d8c2623c2722c1551c8a393c24f81551c8a0cac72680c309ee0474374831906de0ffc49c84a910c60ba41d4858d14b924e624286a512721382726c1551c8a3934727c2d710cd3936195849f09ee04743748319063608941b7815507fe383c722881100ae392e54081489c8b127c27b811d07fe0cac7228e4781b2039472382d91c930b5c4f54e478dd2340418c831b044a0f0421789eb09c20e4c2c24e45893e13dc08e83ff1a220b6c16c82d713d60cac70dc00900ae05240d081bf036a02441138dff0629344608e86e90656340418c831b1c36383c11282970292015c02d83c11a220242721c58d075139066ab85910b1e2e5c05081b09c7f1fb43cc8e2a9c7b2ffc2f786ae9c7721ec71cc3f310d90d6643d835910c138865328359985a38ac3ce879b06b2388271bc2a3075d3886616872f075219b40d7878a9bc700fc6f14c378cae2daa0aac6e702aa0b3c1928d010456306c18b811d022a04fc3048e371bae0a6c3438e21040a30da710c6e70456306c09f811d064a0b3c7104e378d6a173469c83c29c6b0f0c14d8dd69c67036c075882c9b8725ac233895e9b0f23cc4438a1b11d9253e480856104561b9c71786a5099a253c46e41559b8637446c38155157138c6072882a9b0f182445d41558c160cac095815509ee127c3028d8711d2158447688e11c5e1a9c35186a505d20b9c69984cd03ee02c43c84e2f8ac208ac3738a3d0e520dbc33483170d96375a6c3c6e70456182c302832b02560b5c4a58317028e0dbc1d3829f048e07c417382ef0d4e1aac16382c9147a24a46c3896482ab0cac11586e7023a2834702831b095a0dbc16183a905d2068406181490c12015c00d40bb82aa02ea716c51f0a4e186415f4c2d86f230b2715cc6b021a02dc1744c298ac231725bcc45b16f110e62b08a3d1a2a2bd42c786f30dea0fdc21c8c289c530b240864e278c323872712c28515112d760748e14895b1b9c5ae44a38796128c2564e23834e1642710c2f50c161b6c27b4e1f8cce21fa70ecd57057e1ca270dc1451c21386606c80e51115385e06c80e51029385606c80e51031384e24b815c94af0b5c08a8a569c2306fc5024e0f893a04840608a670cbd383636d82f5041e340a6a4c32304560b3c2e682051a91382e07180f71759056e0ad80c09c13182442d4e07881a298c0264dfd801e00646fe4a7b8dae29ea702c32b1c0929ee1f28a7a9c0b08ac18a4e0380b60542700c1c9037202426ffc36f075129162738a449bfb005c4244dfb829a054c08d805b012137e624e83c09bef06fc0484df5801e005c00c880a9be7046c1cf4125801e04926f8c535179937be3408dd69bdb1c046d84b3f812219f459f4deb9a0219f45174de9810e074a4c6c98d1b61379e1b786691bcb15643a0405180a2054a6f0c05d1bc1378e02e80909bc306fc0a94ddf80ae00b40a780a9006e091a6eec23f02a12fb630c8bec9bb703644164dd98dee1d2439d4dd788c6180269ac5311a6937561ca8a4a9ba725c46e8c60912e5373e30488d69b9b183c4bc4dcb8dfe26326e4c0470819371e30489689b8b241c6e1c609121136ce2a48db29b8310fc2054dbf872a0b5c18f4dbd893e254c4d44dbb844e024255ec2db157934d629e84e31a6a003c00b83bf138d36e624d85189b6f13a42db4db5801e005c00c88149b67005c0078019115136c61f283e1086a36be00b8019077936b633c8bc48c3b0b5c30e43fb89d20fea6d5c7490e9a261a6d4c0bd01f1369e07e81349b4b0f7c25d4da18e0636826d1c0190fe5368616b86ce979324243258bc89b3f1d1c5e54d9d8cfa1cfc39e85811b3719ec0484d99933216ca6cbc04100860c526cac9570a8e21ca6c9c1850269364606181309b1f09fc63a4d8d842a0dbc18a4d8b86de292a6c4c6ff179936060d681349aef0ef425c49218ffe15c23d2c4951241023e04787a48e87023c3a14d35811e34d218ec08f0639049604781249a53) (ReplayFast.packedGroup 6 0xd444744d15865605541ff8aef1d2e21d468a88669d2f0cac0aa83ff15de0cac1a888e90ac223bc74588e09a2b0cac16b85611ce603f418c836f1c763452744ce8910e93a56195811d00b22bbc50980e5077d3a4e02080430112022c6cb894b07413a4608a80d9029d38862b088e3110e38844734e8f925a3a362b08e8b87e632c2744c8731c7630a2658c42d19612bbe08e8aee9d0f0c9416786e7023a029c57784ad1d0b036c07583be9657256c3338982957b121c5958af480b31ba408e8aef014e053c1ff80591579029e374811d029e05340538a049d0715842664e81858e383e2208cd2948f1bb42b08b0d0a4e147c67c8d0f185a19ac4ec81af075e26f6051859286b31b3455e8ab482ab0d641958155130a243470789bd117e0b3c523896d12ee254449a84f707e61b6c07782f503e2082c10888a112fe16f457e8d1d0be617745388287079218ec3f68e7d900e19c24dec359121a0554707896d1cfa05644c2896109e624d41f9832b01fa04640a384cf0d5a1aa42fb8215137a20ec12382af1311056644089611076056447a4e7f891e02c42674e7d86b224340aa8e0f093e291c27b4e478406091c15482b30121383e27683ff023a0cac4408e4706561ba408e8a131076383c72c880500ae32940a4808d034237fc6dd4e5587e624c26f4c18f1bd20e823e0c227048d0d6619583591caa0b3c3e0811d022a04fc55d82f50db6293c27b47c186b2055472a8a4f0f812aee102820f11511f06167897106560ffc49587c112c613dc1f986db01de0bd40f882050416083c1088897115225bc4f68b7513e2286c10a83c512ea0c541b1834b15062aea3e0c7c110ed39e607588a89cab0d64481815512e20cac45a8e5501fa047408a8119028e258c73c84f312ae121c532856b10ee1c9647582d7120620c449e832b05ee04ac39288a9044a093444b8e7b06de0ddc54c86bd1cfa091c0f7829f055e09441d782c101262cb273ec20712de335c1a889749cf70ea41d3809f05422cb2392c01d1cf60ddc39387250c2225bc2de86af0bea0b1c1648e6e9cf724f41d483a7013e1844596896f0b7a330a73cc963116a20c449583f3099e1ab435485f712e6085415789bd048d395672a8a4f1cf139ae0728e6a94af396452b4e7989ee39a443b4c6d86de1c9c63683149cdf1d9c3d7821c9cd320c40ac88ea9cab0cac37484ed14260ffc73488eb05ae21dc72a8e6b81b222a2734c32b0dd2284c70788a900ae05240d088eb1bfe250a6c6c205041e20b258dc2110db20bd21acc359163603f408e8115027e36342798e6710ea119c4394e67859e0cac1b18e2d08ce0d244734e61840a083c40c4e2d9bb60bd436c834906be361a6edc205041e20526c6c2cf065613dc36d82f5040a082c10782111bb6204258dc3591c5a36347308561163639961a488749cc72c344b54e6180c213cc73088670656039c1b18e59029223cc0da8afb06de36ea730c3490696397670f88729c5b0d646c682cf0656055427b86db01de0bd410582111bb62e0473c8e2c9703226c4bc8a1b170138b61ac8d8d09ee1b6c167832b01de0bd41088e2d1cce0dbc18a88e911c223b4722c2151a3938b61ac8d8d065613dc36d82cf01de0bd41a58e2d06de08d418a4e2d95f624cc731896a9bb70d8c1a48d869b1b0b3c19581550dd213b45098d0106320ffc3e08d8d0ab2138432f86b71a0e0f0407582f49b1b0dbc6c64b819702260a6c6cd111a630d2c4334d1195f621fa3e0c2cf01ce34421acc32b02aa0d6441187c10ab2158448086e9023a13b450983ff09c2197c36683c11caa21a23e0c35902aa241c3e080fd023a240469888ff09e6327447c4d3194ca24023e0c3590f8221a2658c4cb0d4a1aa43968d8d0bed1f061ac88230f8223fc0ac88dc8f830d6424f87c1141213da652c05701ca397252bc1b501211f060aa84ed07fe2374434832b0dd20b5c680827112860e4c0488a131cb239546ed4159865603a472c827114ae05641c9809086b30d640aa812b1962398472280fd023a39c468f856112d6259c376870f161a110c2c68875075e33e43e082a316e70d3444a47c18aca11740408b730f82329268fcd1f117222ac64e88b29a3f347c4c186ed161a343c5358d571c59347e68f84cd09a21ab4352848f08b60fcc39489330cd6322417382e90f2634c268fc93b12d624a43768b0d1a1e33e461685270a3e19ac4ec81af1a3d3916658835902aa0ffc72284f708e21584735896b01d22c342c683a911d20dbc52b815888e30bdc09587751cca39cc43d832b04e20bdc095886308e230b443a8e2b0f3639a406182e90d4e1ab45ff8b95099619ac1f98c89126539a61958e6906de282c40880570292068422c8593075e028c5c647759cde23bc45288f3185a29ac58686ed1a1e38ac221851f172a19ac3ba4e65865603a472c827114ae05641b7839301222bec41c415985ae0cac72c8a0b1b2e0c546dd8319036a056435d8149067a0d3402b843103d139167228e6499630d640aa8cb101fa04747308e7106a239cc73cc56110e939de45b8e758c1e22ea739c8751c761342738cb1b1cdf23bc4708c9d11d132c61ac8cb11cc313cc4f44cb186b232c47308e6b8ac2399443a4e61996215640aa83ff06b239841a88b1a9cc30cac37484e709c2284c3668e151a2132c60aa8cb111de)) (q (ReplayFast.packedGroup 6 0x164167832b02aa1dd406d8115140a05323bac15506560a4403083ff15de011c02c8abb0eea20c64b889571256258c4b783f3079610323bac06100b6015c01f8ae9059e0cac3ba8813044a023c47747758ac20cac74587f3106221b43ba8a1295d3015c1958815142603f409d8e6710e92aee167832b04221b6417a813b047e306a148c059059e0cac0aa894f0e4a0a443738e930c1225cc19582cf0dce08ac7438c1b01fa0c5c4a78e2f1bb6091c0548153149f039c43a472581de1b6c0a782f51a7601041028d07077a12fa148c29100b2184c4b9895d0cce23c41a58986852305541958059129e0b3c14886b10e4a2aec17a80e710ed1c96374872512d22604497c32b149d20c6073886c8e4b0cac39285610c1e2ba44bc895b106224ba574c32b15932aa42b088e106923ab2554c56106563a2a392c6e90e490a461ff8155065601644a78aef052225c44ab892b12c60fcc58880fd029e284c73c429182aa0cac1ff8aef1d26016414887251302293e7468930929f036c08a814e85230cac307829112f2259c4ad892f0ac220c61e58a6513f603f469e42918c1e0cac1488725106221b41958a4f01b62aa408c8d1d055e253a554ce451835293e1958ccb029e0abc08a8d1d129f085412381f11a7e3982418c32b01ce3a440a7877581fa399a392c875059e0cac07383631d2238b2148ce8f12c908b606e80ed0035016602c8dd100b222d4116897512060554392895710ee2c3428d8971065611c4074896309760f143ba83f31b920a42392c6ed12e2240c67c893d0656055443b847112c6121c4a7856b10621c9449548318ad60bdc09583f305222c4402380fd1c56103c636879d075202843c5422d80b208b443b42919d160fcc41880fd099e3144356872705d20a441d4483198da2a040a8422d80b20554238896312e2240c418893d065604ac11686d306ca03a47348ae9112e03f436684850d7e1334267856b07e639ec495836f1bc228ba116c15508e201644b18971116a255c243894f0ad608b4392c061149e04641958e910e4908b60aa8059120622d44ab894f0ad6121c19582f7025624ac1f984cf01fa31b45278047081e0ea471580a10f3608b2527c8310656053c0a88e6b037e06d45058091072223aa4a7c32b1d161dd6527892a80b30cac0aa8059129d11c63748e2080b33454195815500b21b9c7498e1108e221d46e3886288e311c4373832b01d23a2407e8e2f04561b9c4b58b0d1552146c2c68a3b1a1e19a46eb4471865637a423880fd1c5d11c611586e706563814256831b1bbe0b6c40c86671115016668a815500b21dd472e8e1f025621d42b08ac900c211c407e8d1e959321d42b088631a220ddc1bc8e5d06562cac07e81191ce6133426884030d5a116c17480c302a606840e98593154a024c5644b2b8656053c0a880c301da03740d082e91a220b0c1b785911b2e0c64505851b0d621afc6bb47759a2a01640aa8d870d621afc3ba80e9097a12fc28d8539165600fc02b80611a0636c46e180fd022a0c4c73883bd040e2dc26e1c4710ac2398a595c6bf0d6203a425e832b02e6054a3bacd1500b20cac0aa82f7025637a42b08b2b007e016c03087751c9e03f41388091036a0e4c0a68a0b1c292cae68a80591bd2395c07e85611b862caa727cde90ac2347c7278e8b1cb5395e19581551d41361e68a8059065605547498e571d1203f408c8d8700b601840488d271ce1361e7448119022a03f4074832b02a606fc04882271a4e39c43088d871c8e0aa4123820d13d53a26074832b029e053472c8057140a1ae43668c15097d395e6f4856106562cac7458e5b00c2395c07e8dc39b86134422d8a469caf0cac5098e569cb724cc33389269caf053c70ace571c2937a672d895480b30cac0aa86e9023a01645778e2114260ffc0308e5d13ef27dc07683be9a2b0cac0aa8d15129f208c6f48e11129d37a64838de91d12240274ac0ed10593a2619585611d162852729c6d315d137a6483832b02aa1ba45778e2107fe0cac374811d02aa01840a88de9042a2bbc1f8861116ea2412717c561099a1a947174aa991d20ea416b8aa89b8f15840aa832b0dce3a4c708822b1c5e1a9c35282e9099a030c07e8de9029934560aa8d1506561b9c7498e1104561b9c1958dc70ac238bc35284cd01fa3814509831b1296377c16d89ea9c2308ac373832b023a2bbc5068e051426377c1df4d159a2a1b4436986b10d720cac0aa8e1110f2394c74480611d3d394e43d85bd023a2bbc18d83f1042a17da708cd150d6205547108e970ac21b4c1958e5300c23a6435886b91c220542729c5611ca60cac7524e218656016406c8e949a2b388468a887b0ac20cac65883f3147134567108eab1a293ab671d8cb09d571ba443a4e219a2a1afc0aa8ae91c423a8e1a888a49c43394c17b812b1d460d441b28e209d53030c5604ea38dd239447518e529d4f00fc0a74ea386563a8c2b08ea599620fcc1a888e09d471ba474b4ae981d22ba2750c14f02de054274dca6509a20fcc4934d159a2a3a6c5194e9f90ea1584439886714ca0b5c07e8151063206846ff4de9929637a418a4e9b9a2a01841958e9302aa3a4474a8e9b01d2378466580911a4e393274ec3c50bbd3a6e19580611d223a5c2b0835111ce299407e8a13029e03944f54e9981fa184c532895c9d2f) (ReplayFast.packedGroup 6 0x272c558837507a6008a5c7c059171d2c5e02c8be710e62c5c5694be797ce0d444734be780b22b4c0678b8f86a221125c0c91f05cd008e35682c705922a8c011876715f21e643e783d70812101c2c98c29171d0f4e35682c70592251c55183d30ece1de43cc804f00f62e6c65949778dea15743964117985e35cc6424059822e0164483c8bf0ebf22041a488f480b3045c486805911b625dc3af898b120e149c28f8881058a25441748c2f15aa085c1b88a7f16ff23d4577c34d1141241e4bb895115aa1c4438a88f50dde1bc448388a1069a220253fcc2f194635e46424217804e244c0588216920f09a43228c848ebf045c392c813110109760f9876704ba1e1a10bc3a70752244404f827d0ebd045e08b82171206016446889750dda0dd449e812b0e5629fc1d4809f05022e5c5964217822e085c39288b4842f016408b88d112060dd449e812b1226085c6ba48af85aa036c17a472586c621da10bc3a7075209f404f817f1659045e08b82170bff23741eec34910d1085e10b8117114e0164461872512161bb416288fb025631b44838aef0ac221a4720851b0a4e147c46e84bb0bfe0f74482834d161517fe4858a9106fa1bb42b08d5717fe23e42ff88ae95df241c162890115de2372585c9bb11112bbe48586ed10d22e0436b890519ae24be1a68888920f242c27384f3120223e42b0892f152122be48388fb078a18144828a6908da27644578592948f1b4c24b8c4c925f17fc6e24725822e361a2ffc3f309a2132c17f8be6822f085c02c8d1f0e4a045c2ff8b0b1bd117fe46c86ed10ca0d240ad8b7e88971b6c684411786621b6c07784e7092a12fc25e8117089605cc2a9850d1a4a383436082d105a62a6c26d836b077e046c62481d307fe17fc5a147259a3e085c02c892f0e4a291a497c0591a3e24bc45e8b0b114524be10b80591a3e24bc70a8aee96cb184c4c34aef91b2125443280e911822bbc4698cd7069a2212497c4e7125e291e5b288a2925f139c392c49f025624bc46488d9119e1bb45868561148e149c28f8bff1c4e29aa232c0ef08ca1c9424c8b6c9c430d8c4334e0d866211943924d25802234925b6c2f50422383208bc33101de054c0a6803f00ae119408b8b6c9a3f347c6e483631a3e3a8a610cc2118ad385624f812b125d347e0958217093e347c497c2c505d235d46158ad5016224ba6e7cdcf11a92fbe66f8884842f016410b8bef119a23fc585895e97df085c02c8bef0cce242a5f7cbef0cce384645e8de990fe316e1a488f297df199c46c8e5d17de0d3462d4d11853e0e9a62dc66711e52fbe1ba8667129a344444f4217842e2eee473835110e5085e10b8d8696570d4446e4ae983ae087a10bc2170b170d8c6984217842e10e67518862842f347c09582170a460dd41d481a7035e16346018d751b661cbc1438c54842f10e416282e901a2085a21cc3750ac210e462d45658aca388a21cc3751b6615845958439132230a439781af07e60a1c2c5421786ea36cc6ba8c2b15d22fbc0878bbb0f3a085c3c581af075a378605185949bb72ecc4534dd186c621d221cc3750ac210e4614872f14ba17c41804dc99a62218a5f9c0c917e52eee3b9876d0ece1e74087807d00f62fbc5dd86f316f5371e74b88749b8721e41a888ec9b67117c22e872e9b0f23741a88868937b26f446e4d778c1e18144c04d7190c235261a888869a7b226c304889c9a4b0cc406d849d022e053c03086e49a3f016468a4cf799ee228a68ac86506a22302688cc2d074e0ea415082a30ee21e1c68885230b1a31543964d1195a603446b88c7b923e07cc1734c6d8186269a635c0dd1d292e0624a8c7b12152db616983bc96cb22f445986ed0ac2300a595c56106ea300c35386a50de61bd4180899109961cbc2c982870be211b633782bf101e11b43c74b0b8dda0dd45868e4318052bbe36b8a9f09792ba60648b6c9593192c4874abb8c962d824dec52513792ae636082c30d9a2c2c1814a9b8d82349252bc5371b6524960d38924949f00d41f549bd86a2242a0acc2df02b126163b6879501a5253e04f89bc887330a451e845b07ee1bcc37a84390faa148c3f6458b98061cbc379845f16c911c635787230be9056e1ba88c082b312740ad41559a0600ec25f405980b2220402c81550b162ae414888bf093e2614238896d153604ac1f9815901fa133c35686a9091e0ba417385f7125f009c0eb879090630b1c16487908b1701642c589608eeb34fc4bf458b8b16016455c458b80b225dc440832b107625440aa82f702562614238896d090e1dd40238061126a0fcc2658b11081e158c07e858b08de12a40618c6b029a1e7452b827b0f151dd602c815512ee2204238896d06561dd4292898b10270d4447a4775890e2bd425480c3078a053c0a980fd0342133c2ca83f1080a11a420d893485230b3c1958465129e1c9202cc059059e0cac0aa8291007e015c02d84650eea1b9c743822b145e306c689808f022a02446a48e3488cb018402b803f01de1b6c17a82050422119468147758522016c02c82cf065605543ba86bf1026036c08a80c1029a062c0b581d290271ba4358806100ae011c497883106560b3c5278ac912b6204c10282f51702039c1b08e1e949f376c52782f4925f1ba43588061059e0cac108860f05ea039c4b98969125e21ea3bac29100b6)))) (q (q (q (ReplayFast.packedGroup 6 0x1e761f9879d1d153b3e294880297f72fec59b85291d9b0ea41d381a31c193b2e2b08c469d9319ac3954ec78932006a762ce231d87218c1a688829d830de41bb899c939f13844e7851897db29ac58684430a062fb275fc51f1d6d3af60678a61079a1ea275dca6b161a328c75cc4430fc13ade322863d0fc93ad63c287e708e5324e0838c929d673acc25e4c9399262b3a759c4b9183e03841de4eb181ee038c00d49d593aa21f2757c48d09993ab6281848d099501d623b865b00e93aae22783eb089a09e26d2c0ed1b493a963a98bca9d472dc46d84ea187ca03b425d4e6180760ef272bc1f313451e7639385f28e430fcc390879c9c9f0b644154e2996b205f2028c0ed00a133260f88cc89897018402b8d02963703dc07188488ebb0b3c43d80e7163639822fdc2cf1a3e1c7c1d18e2b0bf621fc6e880e703861d744b5893307e638a40a48047081a0f2c58d897c8bf738ac2fc8ea30c1e0e8c68f85f91d421c7c6e886131a3e16245ca8cf91cae17ec7278e4307e6391c3938c4b0be53a8e71583a31a3e17e4750860f07461c7c68f8cf9172a37443098e57069217ee43a85fb1c853a8638f86ed1ba225ac309893307e61c8272ec20f1cb93a7e69f89329d3318fc2ec4e9792d6047442e4e958dce08ac18f4cfb86462b12319c3230dce33ea0f6c63303da174252cc32314b1307660e8ace9d2313a41ff4e8f801e00645d6415982420562744cde308353a1e36886d5116d39a60bf8b970d4e0c0a4ffc0c309d627fa731c351069e2182723c3a9074e027c734425d83f20972232c6db08c9023e16b808e9bd71b8c6f54ad78dda2b5a236c45f08d931366808c4c96db1b6c5b64a298da628a26e8c3251ba1119619884649bbf00246ef4d9d8dc63672705c6db1c15023e680808e98d31ba46344ca580123292718c0131c8d37ae1958dea823f0b6c08f4c4989e6312269dc3311a7536863718da0827b0b6409e4b3d83922cf226fc4eb09bd36fe0738e3094af14fc52b4a4f8dc636fa30ec6e30c3919ce32c86728cab194c32a444f889e293a5edc2cf17b532c602d8246985703245d3c2c905d12e3e020812301212a8e60783028bf317e44c3493f98560ea44d38e6315a91d7627a8cb08bf325245d388bb14d62c3429485f9019e0ba435682c705920bbc55185d700561ea43b145f99292267c376887d1a3e216c0e18ba711762c3429085290a3629ac4a4871f07461d741b7837506f22e3c47888d712d20b5c1958ac5130238fc39485590b6613d44988e2f127e17e271fc7270c3238fc5324b8f86de0dd4478894311ad267e376872b1a3e16244cf83a7168f0a045a3499f961a148429486ed15f61cac1d383a90ad60a045c7899e974f23c41a4887c8957121c17482ef0d560b1c16485f5043a2e9c2554e8581fa2c4273cc3af035231ba738c6e7062d32c60308cb09a1334244204ad78de61bd43528ad6975314a45d44a938dd22a4a314c6290ba135760d18d5c9cd70b144e54da3802e003c6d14e6983062cb25eac1a317a9399e015891e9cc705fc10b4e2981fa0474594896a823f047c0ab80c09963070c07381528f67016c0a9479d8b7a0fcc24382f70d5e38a45ba8cf9058e1e743d9821c8e431a8c3908cb09c53121c17b8cb10d5e2c442b58e289c6303647184e6192f221ec50d835f11353976102888a9ba30b3c27586e9023a029c6e88a131d092d965b289329cb71af431a4e458c1e25a26e8c2cf09d61ba408e80a7156a3a4c50980eb01b60f02057c2cf05ee37442438e8b07e6133c07e8e45015e1a8c390c7210be502be2b5856707e6121c2678db31a3e16243958cf90cd602ba722c6b10daa306c722897c815f0fcc2438d3b015e0bd40618bb4815f07c41028d3f101602bc72d810c9ba337444b54e5b8f321e743f6878b078e298a72bc92d10da286c1af888c9c9f259450d835f112917ee43c887507962adc1f985670ad618fc53185fa9c87121c4484e099c122162720c613109538d630788569c5f3a2c1f9872718a117e674583f30e4e17e2716c20f102138ae4228e27869220f2562c6e71589388e1a3834910c1347e68f83a30e3e127c0118d799af222d270ac34911d538361508b8e9af323ac1a488769aeb2e141d44d738db225ba6aec1a90f0d347e38f83a3093e008c3338d1f087222f268fc6671a3d349619188d89a3f347c71088f29a3f0d2c47983491c3d344e1a4887e9a1320fc1a3884498c318e43864ba98c7e1c3256bcba915ad313668982af048d2f9e140899c97730d444314b9b8c2622aa29dc53b18c126f642083631079240e14285f48047008c48188ff173626f44344b9b80b2211c0678ad2971f328c6bc4ab1996604d23d4cca316020ba42908bb887a7272c6ae8a8a804701641e9802310a2255c49b895f035a0ebc43988e7185a26cc5358ab104d20d34449402387a601640118855127a25d406782e9166e1ab416382c90a4214a41778aa314d600ac2eb891f15f21f7c3d48ca30401008e5c780cf0046148c5694b8f8cce217258bc6ad058e0b244a387670ef2013a1e9c05907a6215449e8957019e23ac17482ef0d5a2a8c015891f06a22e141d483af026e026c5c643d3962e0f4c5dd4ab186ea06b417382ef18f20b1c16480cb171a1d9c04d894f0f322e6c09a43d380b2148c0118b8f1079008e0d684c31366) (ReplayFast.packedGroup 6 0xf44589456d8e9a292a1e9c56d10b20f4c479456d957621641e98a3706ee23cc58685210a5229dc4fd88a5019e272c52f856d172e2f5253bc3791946383473c49fb90b2219c1af888690b30f4c51b8d1f0b1227ec1d383a9013e068c53b8b95117a2bdc06782a115ae21625cac9fb15770ea40d183a7013e0f4c51b86ed161a29ac39585210a520a0430c89d894ef0f4c68989fb0752068c1d3809f0dda2c34535872b0a4214a4140861914ed27ee1bc8377157627ec57bc3d3146e22f40678a8b1396297c163802b172e31d45ea83af0136130a4fdc37706f20f4c51b8b0d0a4214a44fd8ca315ee06a44ec4af7961a14a429083d3146e38341d749fb94d62c3429485210dda2aec1bb837907a628dc68f858915ee06a45ca89d917aa1e2c30d86190ff61ca45d2848713f61abc7628b979cce2a2a5cac0cf1d852bde1e98a370ada033c7624abb87a6344c711837706f22c3465185210a522aec0d48a769577328c1d782a314ef0d246914a37972a1bb44a64a358b7e17722b6c3af026e026c76043d387a615b4503c8f110ce22941b28a8b110e07ec503456d9c420f4e3848d1f0b120d2c1e98db3074e0ea404f81a31cc60a845dc80cf0ad90f4e1a7834b07a6398c5dc8a8b03f6183c71743d386ee252445d889d07a628b65c68bd51c6d15b656b856d0e59216639588590e5927fe11181ee933f07c45384859973e2f9a426c1f113e117e62fc80af0c1e1f5643e835111e117e60d985f88f471bec2998ea48ebb183c42d45fb833e137e06881f905dd12ae42d81b38c1e02ba0cfcc7b0ed102be0578873033e06cc1b28892836702bc439819f06c622c44ac89370956137c2c48e40833f02bc4af86ed0956137c2c4875d015e257c50d8958815f12ac26f8589015e067c46988790bf625f41b287a31131067e0d984ab09be16243ea8db3074e0ea404f819f1cd21a9c57b8b2c8fab06cc25584df0b121e8e6d983a91cd239ea2fdc5890bf5067e04f872b172e0a040cf45fb8dda36cc57d872b0faa0e9a0d9c4ab015e17ec26f88d710ca1e8c51b88c7036633da3d1c8d91192267a390c52117c117ee42185fb107a0d9441f836317c621022fdc85d109a267a0aec51b02b902be25584df0b1217ec42c80af12820cac43c81c306ca226473d83a9030605fc5cb8a6515ae27fc4b240af90b217ec25584df0e4202bc0d98a2d0f4626aa516c3a71b6616240fd82a105ce391c52e41b387962fcc2c481b2815f02bc4318a3706ca22ac44183a71c7e182445c40af8e121c7c1d1832506c63744304887b015e29da3ddc0fd0c651e8e23c84f50ea60e9c1d4829f034228d42db85330ab21cbc3348abb0d411c8625584df0bf6216438485891daa22ec39089811856182c49883cb03670e9c1d48cbf013e07dc0ff81fb15f21e8c3dd81b300fa0a92390c4df10fa070c1958db30b121c8427a8061145a054c07e811d018625a42438a6515ae3b245da47218bda0cac26f871f074624c41ff872112d21ba4275811d156a3a4c509802d1bf13b561b1887c90b317ec25584df0b12213442b8859108220f41b2883f1c8307ec73d83a905ce1a9c5cb485990b60d8441f83a70c1221647208e3f956e09a469f45fb895617ec4a0899f12f917ee25584df0b1217ec76a88f28fab0a0472345fb9c7e12ac26f85890bf63b5443f83a7053e070c41c82e30bf21f541c88393012211fc591806b113e184c76c47d586560b5c2fc89430c262b144b587d512653b563768a1b0ebb1cac1d383a90502027c5cb819f854a067c0d945fb895617ec45e88ad133d17ee71f82f7064a17ec2fc8ed5064a1d7276bc61312653b5630489829c7f217442684ab133d34260088009109112ae2558d091775387630988c69a1312ac26f8d090b16387447688f1114a219c1b28a37110e3b5c4704e1d89563874717c35110f13876255858b1c3a184c7174a378ea628da717c35110f938765dc8e1d03f6398a70eccbf07960d444364d0989562ea64228ba186a220f23aec6090eb912ae25584df8e3e0e8c02c8d1f10a112ae25589e90c2617e2255c37906ea12ac496897d12b223b443c84df116e0d3444c8c2b161a148453588d305ae250442b836f1d6e1e7c086832b12862b144b28e2f12f1137e2fc88d310ae0c942fd860912f112ae68483751daa12ac0ad8885069a2192255c36f09562144473892705ae0cac4a18ac512aa256c2de879c8957342476a837706f20dbc76e84ab11c6238447988a507961bb45868bf319fe1c3c294863913b238740498a6311d20fc408e832b09be36ea255c36f05ae12ac49988bd0656250c562896b0fab1c844c144ab86de0ddc1bc83750dda33845358b0d172a2ea42908ec318562e8424384ab1c3a1fb43ea879907ee04342674e1d890e0f2c55680d10b7e1abc17285dc8957121c6158b950b7a1abc16387e51c7e1dcc06884aa97431bb45ca85891dbe2e543f68ba11c393b7e76f894312513b7e2de8d3f1a6633b276ecd091daa3b6e422883f069a20f276aced51db3286c49988bd1daf0f2c68cc1fb197d34261ba8d191a12056c1a388849a13346468488e7068e224a684c2cf05c60dd41b78d09064a17ec7118cfb11dd34661ba8ed51a32286c46c4d1986ea0dbc1678d19143633ec4c14ed59436257a769ce6511d13b461678325084534662fd83251a31)) (q (ReplayFast.packedGroup 6 0x1ea2410c3d3154e121c371873f0ab2133407e823d019e0b0c17447a38dc60b5c11e41e18f5a1ea406788d111ae07843588a3715de14cc3d18a2711a618dc32c8bee83c31eb41b788d7144a235440f88c9090e07841e98aa70e7a33a45ca86691042024c36888d30b7a38942fa44c39cd6130c22d845d18b929261e987ad154e0dbc5248a4d1b8d29261b787ad07a629240d681a903461ea4067893d05d21aac1628a8905120a142fa8971144a25ca524ca4912761ea473584c2949329245cf87a908b2130a524ca4905ee0dbc1e987ad154e293449e87a90987033c1e984c294930dbc1e987ad154e29343d48e6b11a11eb60038069174a1eb43d480cf000e121c0f082f706de0f4c1748ad30d5623cc52f8bab172e1f1c3fa838105120a1413f83af035a14b42818a6501fa29242fa89828f5b0bdc003894d0f52033c1e987ad12ea06b4261c3af04fe276c66784c28f5b001c4b5836f0f592e9600388d9173f39ac3d44b418cd22d022e8c5d10d9d2c9604d89c295df235c5c1864b144e146c5604a378a862bc2410c8d70cea20845c147cf886a1f3a036c9870dc620e4262849f172a36ac04281c508fe1cf46748675179a15140364951946e1cfa410c6570a86289a3e7c0171d1d1f2643f854512e91eb66d58a4a8f53001c3d488f31c4222923d4c0070f522ee445e47a9800e0d2c68940698dee1c0c479400787a6001c034807f917e23d41e980cf12a22c0429488811516297c01587a915dd001e003807f07af30c449e80cf160214a447588771516297c01587a9069a225a0aec6790e8901fe0348007116a22b40ae82f70f91001e41080cf02ba0bdc1e982e916021a9c16382c90a522a2c4ed8a5f0e1e00ac2eb8767000e2be43e287ad0f9e0e041eb807f1d7a080257bc45d15ed292616b8e9483c306240f049db83022eda410c06902ba0dbc410886311761c0437f8b6b0d8e2074371874d191e2f9c459855914ca03f411e482180d222ec034881d02ba1b8c1b7874d172a33a4525873f0e7a021423f88b30ab219e433a8c5d14ca22e45b5818507e622ac41083af03422e944314821812609fc30681228e6733fc4d1415d80d2057427c837106e639ac4568b9f11690576034836f02ba228c46480cf05d22c0435382c70592146c290852910ca2a2c52f870f03e200ac1e285d70c6e1ea44d188d311ae221430b8b450e9a01d46748b8282bb1624034836f07a60dcc7358cff103a22b4452870311761d3452588b3020e29942ac856f10c61cfc3a087fb17ce1afc33a885902ba2daa27cc8a3186223420f0c1850999048e45683d1116d01b603689db16a901a61e981e111ea01a427c81e10dd62fd4475406983c2208447884f906de01a43a686c707a62c9437f87010dd6127c0958323182e1c44387851b0c6e048c399847708f221c427d8d988e671d3459085ae824715f439982af195d01a636383d3164a1d342bc87410cf619e45248b8f08fe048409186ff0e021bac35d832315320abc034887118ce2f82034c47f0e9a15e43a08679149203f435986c7191e1094716806905ea246c0618cb8992b351464788669043078447884f903c20dbc3a688c11a8a219c64788e9169615644108be6991f1d342bc874117ce19e40208a4897cf11dc2a28be18e8216d433d8998976b26642a289ae949315e435d86c51492357a27cc1e107a613e447a4ba580da017a57bc45b18ba24ea27cc4f90dc60784384836f07462e944758af7192d1f260d68c9f04fe1f240c48c948f9314941e987c8974b13e41b781e1176a2e9413f86e3059e0f4c59288f10e9a2e54525873f0e7a33a4042847f11d2156433c867518ba23bc47283af10ce0fcc03681a100be23825dac1e106de06140c48a6511d2292c3a688f0974b078447184f90dc60b3c1b783d3164a0bdc544809311e22e563a6873f0e7a15f46cd44f9972a0784384836f0746230447581ad0a4a165464b855909f21b845d287610e7d13e6234849f025613e44748487020e2bd44c98135078a10141f88047083623825d2c55906de1b8439f86910e892e7e0d685250b2a327c67f87111626028c3778c8e972b2e540f0836f118223a44788867169615643a6873f0e821b7c33d867511de237c64888e1178606dc0e28994972b0dbc525874d03c223c257bc55904db1cfc136874493b713ec02fc2af00bd07860f0836f13b624f40d6845893b70f4c4a8845b08ba317449d870314961d344a448cb8a26276a136c6910ec1078671183d3172a07840d681a307a609b467f8ca300c6232c1a4888110ca1fb43fc856f14ca03f4191861c84db07840d6836f07a615b2031c52904410096137826d004a018a56bc2950e7929de3718a9883d318c40f448cb87a60dcc5a5856f0fda1fe2133c56f0ff21fec3f6852910b10886322871483c329dc1d78e2307a60a8c56b8cff19462bdc38887150d461914320826904ce2a245898185026a04c46b484210fbe007c0f087b5101a1f441eb82210ce2232a57bcb9506de2a240c2818914ca2bda5cac7030692220257bc5250adb0d24769888110fa15b443b4ad786e62aee67f8abb16261c542208e0c957714a470647c9870221643e44a7784fe0eba1e8ccff19c20f444ec4a378ab22d2a4fdc3af013604da0f0ccff14b607844d1485999fe1c4438a8b130dde11043b743d18a52) (ReplayFast.packedGroup 6 0x3872036c8df15de25cc46f8069024a1d9445d89870da225ec35986b10af229346ec829b128e0fec036494793961ab44a3876a80db01b407e8041033202440498a6091bf28dc57788df00d21d944ba86d112de2a2c0fd889706ca21da540c09114a233ba51bc8df024a2c2246fc765024a01a435986b1000e15e43a68dad178a1cfc036867b033203f402080910126237c4898a3714c3033c4e58a8b026607fc58b4a378af21acc358874d0e7e2f94524839511e61b4451b4a4991b21b4446948df917a218c4cc8547135d1d960928069000e127c38486dd0ba61d9445d80cf13960e9c67482c70592068c0d48a4915162fec52f4765824a01d446f83d680db1adc358806c824b01a436a8765130e01a436a8765024a1acc3588007173e20e43a68579178a2b4c5f2867b08fe21fc0e28bb51be216d23b2c76514c22bbc4b94a6180d21d9436c84c50af225ec495898107f625241fc893092572524230476580d21b642628a6115de24f44b7846112e20fe4303892a87f32bbc00383cb19fe2c4c29483a919c206a43ef87650fae1f9c1fc847308151186003846094c3049446fc0690d6e1acc35885791b5a01b403486b30e9a292c1ca8bc50cf61ac42bc8be5171e33a40d088df135d28de5e2867b0af21d3443c88331332367451b89af0a6a37d2092c12500d21b544c38125098a001c03483a90352068c1d38a490d6621f444e834d172d0fee35b86b107f5049603486d515de1b6409289750c122982092c0690d66001c35886b70daa1b646d6812494c32bbc5db8007127a25bc230c5bd17b20e9a092c3a30e9a15e45e28a4b0cf6118443f8ba5107204945da8a5088c311845408a6088c319ec2bc874d098a0ffc2708041033202443d6847f10f221b41e583a908c22c4a5b9c8d116e622d25dbcaef12e12e563488afe95a71b8c33e8b9480db01b427048ad8c120ffa036ce9109b501a60038069115a2edc03680cf00d22b4c28d8a8b144e219c73181fb17812ede034835100da0b8c5034b739ada258a27cc4f911ad2cde16288c096132bbc45a49cf893615fc4e7406d80da10e403448ad93662ec2327c64f16de192c4bd4123831e0e7a036c58b00d3001c633812310fe2e7c456898702561d3403488f3072a01b45db896a915b22f473588d88247319c09183d795de0f5c45a41239612319c003812311760f3606789cb074e1a9c16382c90752068c0d48a8b14be1c3c524802b0bae1d8a091c609079a100c09188bb019e22b2091c3cd1576048a15bc74d056d2aee0678403115b2cdc29489cb0d4e0b1c1648a8b14be1c3c01585d71881183600380cf127621d458085210a5223a47668b728247001c45688b907520e9c0d181a915762f0c3068cc3024529863a684790af236da1e6c3cd117624c400383a90352068c1d380cf1396331416382c914c22a2c5248bfb80561d8a1e6cc8f093e04ac1e684c509f61d343718007166e0ea428d81a10b6616e42ac857508ee272c62e82c30d4e116c71d8bfb1a8a32543e783f30902238264ac8ef069a226a1e6c007192a259c49d892913960e9c35582c7075229840d181a919860f3463a4c95800e0ea40d185790e9a001c1d48b370342146c4d78d13105219f46ce87031929344e00383a9035206841d385790e9a0ffc3718b370a36148429489af0b6a3b3423b899d04f62e3c27086cd0d8a126c5e28d0b8cea1f3a647c007115a22e41d483a717df068c55d8bc317b3330c6474bc399fe1a8c2de85c30e223b3c3874b0998ce01d246ac7fb0add13e66b6896880eb13e45f7807511a913e657784f880eb344c00384790e9a0ea41d381a103460a7c5ec88a31192033c59b8a5f1576146c1e28885178601d4584857517052f6600383a90352068c0d08cff074e1d342c483d31cd62b9445288b3024a15145ec44f9916a39ac27c4bef91ae39ac45d48d58b12001c1e9874d17de342c46a860307520e9c67f81a303522b9445188c71956234a5f7cbef1a27218c735886491ab001c24f812b09f6342c67481a111aa344c4558d6d118d344e24383f318ba156464985b31146146c6b548d5917235b446a4d0b9166320e73588ce97df1d34262857919d2068451b8bef024b15e4262874d0e06320c5258bc507320492674c0070751333e049804e995f35044b24c97872a0c5a647c00707520e9c0d181a915762672633cde903c30b8c00381e106be0d2400383a9074e068c4718abb110d078643783a90346219c0f08ec498632bbc4754bef8e9a15e45cb80071a8a2a0451b4be1859e2f825f3c323062d2f861918d00978f1bac3884bb9978613ec2d94ae5820e324c5a5830708b615bc13e8ae4974b2edc2bc86e110721cec14d8675073e26640ca8a37174a2f325dbc6e1149633a46478d88974b126c6854b9f936625d25cbc007074623a457788eb07520684478874d178a2e5c525829b032a26944ca4b978dc215e439d88670cea28dc46f8db911c92bbe00389b2949333fc0318ca3054234aa51bc545178d1eb64cc89af0a6a2ed4092c67502491ea6468874d11ad078655d83a6800f0f4c00381e10a5b1c944c544c38cae21c20f0c7ad0f52033c171800706de292424384c3035a07841748ad314be2eac5cb87f50a5a140c53280fd0f46281a0f0c4c3035a1ea40678a490f5a0ba416288d10e920782261ca490986))) (q (q (ReplayFast.packedGroup 6 0x1a94378856f0999115e1fc83fb86e20a841d343f999460fe2002c71f000a232446783af05460a841d48a89030a062426686a50e1e19046a9400585c6001c1fd88e911c6041c1d782a305420ea4098813506e6007c3b887871386303c3c987b1060a035c002848f164e087a1fdc3491c6e0ea41b883731946162438f83f987f2191443a8d23020e1bc4246845709990fe638786a50de221d443781070f16235426642b7817e0adc0d083fb0a8221f215bc8f10a5a0ea205fc5790dc207845f28d35056e22b2034c71f000e0e8c49b889312be01a424088cd017e255c3b083d307f222c21e9c1ad075e0a8c15089b319462a240d6818913b62a942c883d30196031428f8e5687f306b400388e706460b3c37183950c3a33ec18b80fd12b6085430989270c1e25641fc81350b7a2dd420385d8817f001c05f4481800e224c49b860d03d3255c05fc74d12b901a6003895f00d222c40038607112501a6003806903d21b8c09582cf06462f8456880bf0902255a05fc6e3000e04ac4d9836f063202fc47386e30e062b5c4914069800e257c44980691162181e4ae8cd70c1e2562034c1e90dc6001c167832317c2305c59f808500d2239a240c48112b907a6003895f112624dc46687a30c1a22c44ab82c503d2255417480cb079a35b4651837117aa19420f4c00703d22572296c7031b1507a6003860711cd01a616786e30e060e5439f873d08c20c5c2bf81e900d112061678323182e1b8c00383a3025614b456888e70c3a02fc240825b124514b61678323182e1b8c2bc8b3f17ca1e9c1b581c5176a14b44d747a78e0637523d1c00711ce001c3a4c34910e519460038955020e257449b871f075e0ea4098813505460a841b78373003e1e1c3c78b25181e203c20183050ce20ff410a8a7912b60fcc628460d835a0ebc1518ca11365181e2628703000e15e45258bc5072e0e644f780830f5a21ca2d4c6c70e8914b629a890e88c30b6c3d343fb89c62d321fcc95f0c8225621ebc7df0de232221e6c91f07990f4e1738c790d4e1f7c28f871087a31bdc6cf43cd85d203140cf42678c821fba0b2cad503e605920f0c4e31819059656a81f918e904960ff8cbc819b21ec304887c80ff148c28e84a5146901d63288b610c962272029c053041a00f2003c3d3000e14b4036c00707a6078403f406992460d240b2400795de01b44b9806d00ea001c1ca88f0800f01a403a80cd024a01b400387490d661ac439f88f10ab2121c2d487a2800f001c1e68986847b227443e834d11e101b60668aef05c601d4034849f047a174c36e806d04ce25c45128395186101b60348075019a08f413383d1073a0e6c1ca899505c6127c2e986dd00da04ac47788670a8e071430343d180d20334171849f047a174c36e8747024a208403a426780d20334171849f047a174c36e8747024a121c03a85bd07f60e54503423d84ce2bbc034823d12de1b444ba423d80ea01a411e86d107a20e5447643d180ea1d340928821019908f61338075047a0e54479423d80d21acc03a874d024a121c35886b90e7e15642d4823c84cf049406680cf05c601d403680690d66127c095870907ae2c0455d86dd19d21d3428d84fb034216cc3018b550ab22b4c62e883507e6209a092c06d12d201b4034812512d61b444b280cd15de258c41786b300ea2b4c04980cf13962a2c0ff88e9162e0e545c487a2824b0334036860c819b01a403680cd024a0f444a38aef07a624ac67481a315ee33fc67083f9025a099c53243f9890e2eac55687df0fda1f5c3fc83f70ade31721e8c8bb0db225ea092caef00ea01b403486b10d6a04941e888b5127a1b544ba846112e219e41158dd687a30494066848700ea01b403486b30d62127c095874d07a20fe446f86790e7a0e6c3dd881d117a218c56985471332181e5aa860709f51eee3a686b10d6619e439d86b90f762e4a46fc9830daa22e21fcc74d024a0334243807500d216f41fd839507f21b5445243f980ea01a43a684870b7a0fec1ca806d11e60f46577848707a604ac67481a103462bdc67f8ce107a2299462e812d17562ab42308b770fbd0496577806911be04946b983d6824b01b4066806911be2bdc67481a303422bbc03a86b307a6127c095874d07a229940968ac10a3604941fc86030c0e20cc27d84f996aa2b4a1fcc9790db222e2092c069024a237a1e8ccff093e15642b78bb90ff6146c42c4125800e0e9c0368af717de33a2066c06d00d222cc3b286d912ca25a4036893b08c20fe203ac06d00d2001c1e880cd09f201b403483d100ea001c06689511ada2924067812492a301a403683d1190603321e8caef000e2dcc4b1893d11a21b5436c810712ea25bc67481a303520f44183827d074d0336036806900ea03344a3c9870daa22ea066c765090e1acc35880cd0daa228c0838947117219e45c98dd8928f32445cd40cd8e9a121c46c810712a2251c0668967130619e45c9873a92cf041c41c894d000e0c1c5518c9104361de44798d5d14a2333c09a4947820e1d3424f812b16961564560851b19722ee246fce87179e22f23b2c8b30daa25aa03ac06d15de01a400383d319d201d40d181a90db22bdc1d38cff0eca2b9446984611b9d1d96036896508c225a41fcc96707f2181c49443fb8d661ac439f873d0ab219a435886b9099a2e442fa4125955a) (ReplayFast.packedGroup 6 0x363223ec4cd0996042c5bc445d9946322221ec2251c6110b6371873d0d8e10b418f4417835a16440c484590b2a1c54388843d0dde2762178c3cb155e0324068807f09450b4e3208a8e80bf03d436d805f058312f43668464846334dc0a7415780823a9a02fc6db01ea055c17a88af05a6245402f83e5077a08a6307883680bf03d436d815705ea24541e282d3115e139c278805f089e08a41188417034205141aa834911ba03d436d82f519320d7c1aa8349194a017c07a83630db60bd436386c1075e144414f836f11d6091c22c821505321d142ac894f09a6316c22e826919422212118c03f00ae23da114c0f50db6055c17a8915089e139c07a86db05ea0b4c36086cb06be22bc1aa805f045208c401f80430106091c6eb8695058108c647b8df71c523292114c2291bdd055e27384f10db60d2402f80f504620f1401d8211089e0fac213836306aa081417886df08fa18243b0883702ae0234340858316ce375a0abc8f71bee05f45ac81571cb2024223ec043046608a46fb841782fa2d640a442f183e2134a118c0f50db6130424c8c3880bf03d436d82cf0dc6017c1918d010462112c26042318dc60b3c1918d0101ea1b6c17a805f046208242f28e6109320bc2118c0f5059e1b6c19182f50dc6340402f823107b6112c2f4423181ea0b3c36d832305ea00ec1a4805f089e0fac2138447082e08c222ec70f0d4623a44708acd11dd0bc62608dcb1bda1b3a0b6cce11946226202fc3230dc60b3c02f80f51a02112a02fc54b0a72146c37182cf0db6017c6e587cf178e36f205fc2cf064634e202fc6db059e1b8c28d834906be017c22e84e51b79017e2a686db01ea146c1a4835f00be12fc27283c512fa260c05f89f080bf153436d80f5059e1b8c28d85390a960d241af84af09ca2f3437f86cf0b9e14b417a8e5d02da15043718355059e03d436d811f13da017c09082f108f914b617b8d24817f0b3c17b81f1017d13964438b1911d911f629c85410a59017e1ce82cf01ea1b6c00884990cfa130425f805f08fa04840b689ec88fb0b3c2a080f502da27b408a84fc80bf03d436d84990982152c29c80170dc60b3c37f86cf0c5a15042a684bf00220d5420b84e50b061cec3b0847d02f6017a296c7450e7e15342a58d0b0ec114461d488dc89a723bc240c9f111d9117637f8c4e882f03d437182cf0db60c8c60b8be105ea05ac0b98df71332112c1078205097a130447b89ed0242105c27e42f18b06144421985d084631b8c167817d152a0bc418c831b1a0219f411882330159115e376872b074e26cc5a343f9830e244a17cc1cb1c0201620c0c1811b25057607e8d90817f349417a4005800a02fc44288c90e3e15bc45183d30f5102fe00280bf02ba1c7c17c860c82bb02fc002871f08ba16243a6852c817f01a424a86e1000a0e8c05f888f05f21d8444b81ad075e26cc22b836f194203f4443894f0e0615644fc84e109ca057217cc74d11390ade21f85d8817f01a400282b707f20adc05f89b31c2a35d205fc2b705f20adc05f415d8dc2134c0ae83fe817f120405f8703098a1c7c1b7856c886f117c6aa8670856f1d342718495086e0fec32882b71292059445d42b78db62752002c005056e227c46c89751bd206b44a688bd058a0ebc17482a1018a194412e8ad4856f001415b888511a21c7c46483d30ade228a15bc0050e3e0adc306c45d111e225444b8107035a115a22ec65107f610dc306845c8ca30dcc5e8460d835a120622c860c88bb258c083845c886f06a471b42b7800a0adc370843707f30fe41fd89b3075222d449e83cd17a90fe61fd837307f206a40d688b5127a05921fcc3af05460fe422c8ca087f322d449e83f8856f001415b889d0f16120432881ad11d51e2e4d989728ca312041a48b8489030ebc4a48d7b12e50ade00280690dc20adc21bc897111e26cc64f836f1942221c4a7870316b50ade15b82f9835a38545c242b787f61b6c24a86e1075e0ea4151836f06e602fc38182d10e7a1cfc36786690cf219d42bf85bb0f9e10dc15b8481026a04c400f89b90be60be410c845b0f0e38343b386f1016a1aba240c6db0dc21c0c24a82d10d9e16ec1b7873d0cd20bfc2fa42b792e2251430640bf91d6238c306400580d200144a6889f11b2120445e82c5017e25ac15b81a303520ba40658d6d15aa0dc465440bf817e261a240c0051bd10ade4b58107129a0ebc09a81310752261c15182a1003e0dbc1b987710f0e2c946078403060a0ff410a8a7913060fcc10c84cf091e1da2002c069056e0014240888f110a220c44a82c5020e0ba40658d6d060a2b541b8837303ae31d40d484568903162438f848111ae14b629681a303521e2c4b444818902358445143cd879a07e463c44818b121c7c24081a3035219443c5c10707f61172328c93b11660fec0b244818b121c7c3288107075e0a8c15083a906e61176240845b08ba1342328c93b11660fe61d782a305420ea41b98164800b01a415b8005113a162438f865111ae06a40d185890e3e23c41fd834907f1194646b852d87f60ebc1d482a306e625242968968800b0014303c8610692221a22bc135075e0ea404d837106e62672002c005034606a422b856f91820d2443244578b121c7c22b83fb069223a4471852d820e12063c5878f0ff61204388870f1d6e123428184cc8903)) (q (ReplayFast.packedGroup 6 0x299c219899502062bec4e5883882071aec36080230116004c1b783750205055e04480830116008c4ca84330d761b0400986a519ce300c1b7810390460cf41a0825a8133146c011808b0112020c414801300120044083810302ae04cc098881113de02642c684cd131e1214356848f060a0a143b88229097a037c40e8a0f0042075c536422980461b6c36b881d1066049450741579696041c559406d807e0104036814b018626e2036c013002200240ab88191152011401f8041034201b42c885950ab211a426c882f15ea0f1420d8827079608a2036c06d103a004c008800902ae2064454851b0a46149428e88111072070402c89b9094a09b41e8883684db004c0088009103203440648829106628d40098009002207ec13649b9804601b44ea426d86ca1ff2036c0130022002401f804104da0cbc036815084db0b8c0098011001200fc020826d029636fc408426d80260b8c044808303a636fc4dc41579386004c0048011007e01040ab8059102203a40e0814a82af008c40e82c505d200fc02080c30296055c044808304da0ccc0e9426d804600fc02080c3029606844ed801300120044454808b0112020c41481c1105a0ebc1d4899506de1c0c1368e5313f220e428d8de1194109b638186bf06a209b24fcce53097a1ac413649db8046207416289db105e127c0958013001200444548089007e20a402085590b06125c28682e905ce030c013814b148e12f40d088390dae2a9441981f719c21e4460c89f7816213324edc0230112011402089d309b21ac437085850a1a226c06180ef13ab269c40e49cb804620a4009800900220d2c1a2881d11be20b24e1c0ef13730cc40ab481f8c1e20ca302c605106908a6114883288af00240088013102101b60e088108047207c04580890106010c020899505ae293c41d8023063e0dbc1c1806d135e20e40098011001220b407f84c5008a20a40098cd908ae3422036c01300220024408806d12970d4441c406d8082010c4a5832b0082010c527883b0026004400482d7063e0e0c416882f06de342436480410086293c41d82d7063e0dbc3768013002200241c1882d0e5619ac3968567147a001c4148b0d1d7229aa011c81f0082010c044808301162654527883b0026002400886e70dd220bc011836f070620b44d7883900da2a44454406d907221ec2c486ed105e20a40368b0d0e5a1cac53585670cd63ae24d7c013002200243e240ff8bf22062011c81f0112020c04589951b2e008c19386e9105e03fc373887b0082010c527883b00260044004881100260044004882d000e16241a8883914d62c342218a2110520fcc75687e10b862fa207fcd970656205a011c81f1b2e010402180890106022c4ca8a4f0046205c19480588047207c374882f0082010c044808301162654527883b0026002400888a91b2e20a407f802310721bb45fc8811135e207422e89b1869a1ff24d7c083011602244f786e9105e1afc35880130012004419080df105a12f40d6851b1399008e044808301162654011834b1039008e07f881f1b2e1ba441786bf0d62010402180890106022c4ca8a4f064e20ec0098009002222a4414882d004606b44e6851b097a1e86061813681ff04ac40f86e9105e004c00480111152010402180890106022c4ca8a4f1076365c373887b09fa100c07f87a10f8b0d4440847a180260044004882d035a158441488391a1e27342c98aa50cd6147c5c5894f193d03fe193881e81770224041808b132a01040218013001200444028a4f103e0dfc3e387c50ed21e8406280ff0175248e615892293330ba406880c9124513e656981c509f11556030811d0aaa280c70044b78dc61bdc1c5874b0e7d12be25784b702a5260e04c840e93030f64014802b05d925e61038a10828b38040a28a02928b034452f802b05dd248e0cf88b491df04943ef455589da155243dc87b130122e619382bb0e9e2d4c3718a731c0235946f5489b892a139c25e445d879a117243dc87b11de248c4a288b9069a226c66b8dcc826f0ba416382ef035a04c409b83a9075e061404d80211b1d25c612e82e692df149438a49678e8e289a4b1c6f10a3e1c324adc1890999040e081813113b6060c4c749578dc21cf24a8c64118f92536260891d07d517e600385f8928f18dc74e494590f60d24477493f86560b641128cb11bd524f6195811505b639646f5493b985e085a036c49f00da17e249bc7111d7e1c3a495c12518f1248e1a8898291c71bb468d812518ed237e1ba893e8f170fcc3c548d5818a2e9a399cc2b0e65234628286ae91930184273832b0dd2047466c8a1313ee053a45acca300c633fc3ef48ad8d5e34cc1f4c48f091a306468b8e98821f0c141808185021d0826006820907d1223e16a80e316d921563588aea817b04e405e8c2490430f7c1ed8dae901f1bfc60346278c4e1cf4360862a8f9f10d400c800f002e0ef41e084b88f771afc3e747ad8d9a1214579831a8f531cf414986348f4f19e468647a38ab232723c5c107192631446f384d08ebb1bbc63046c98dda2bec3958bed074d1a062b084d08ca30b5c738462d8dc6325a306c75d10ad17a638a85e58a4e1f7a2e8c85b1d4a21522b7c6c9123115b6167832313610a5619b829304b1095e12b829489a7134c66488a68a5b138c62b4511884e10cc33244d381c6) (ReplayFast.packedGroup 6 0x6ae512887a834b32d443d41578b9a21ea099c22b10f5040e2fe887a81af1b7c43d40d38c1621ea062c6e710f5022e2f6822e811317b434240838c0221ea036c5ed0d05017e33c887a808b17b420040438bda1a2201fc5ed0c29008e2f683fe8027182443d40118c0621ea004c0231052004c00480110086069440e82c507a2011422b82e905ce237c0618027100a0d341a8802310360bdc0458089010620a441c80051246205c01f89ee808b0f4441180090022004c1a18810807f13c401f404182fe0ea201fc03f00822902021c0430026002400888a900be206403688390a4a008c414882d008a0dc41b980c517ea33fc38a86ef088232144ec83a51bc103160098009002204cc45440458046004c0048011115201b441c805f10321494022812b018a035c181815701a600a408141578026002400888a900da20e4099c05f103214945894103969e20e2069c8390a4a2d3c41c812b105202c406988590f29035e01186ad05960b3425484a700522612062c02300260044004882d10520b14174893b05cd01b6004801100262044022806d018636fc4d3802280db008c021801300120044454882d1022017c40c808b0112020c414806d03420d9440d83a906e20dcc4ca834b103a0b14615897080db011401f80410292008c0098009002222a4416805f103220a4198881d058a0d9440d82e918560b9c617821706e20972021c0090022004c408804506660114011806d0382010c01f80410292030c50781f1018901b60e0803f0026010440e8dbf065e052202fc02300be207416282e703e201b40228043007e0ccc062406d8046017c40e82c500da0114273882f09e6209c0098009002222a40458089010620a4416899105d20b9c10b8371132a20441a6881b17c609744198e7f07e6181205dc6090205017e114804500b201b4279833101de0224041803f008205240e9817300bd0116041808b0112008c0228995058a207400980090022055a022c045026601b2022c0bb01ae20bc0098d09001200444548829092a069440e82e710220dfc41c804503561c2c22e87fd069a27aa1bfc013001200441a889ea808b01140098009008200442c88b0d0ab2201437084e08357235441489630e1e1c543778527106e1f7c092881e834b022c044808300260024008899502af0d2440840df8dc2273a062c0df048d02ee062881d002634240048011017504ce50f84fe81bf0aec41b40c58046004c68480c5025a269a062c0131a12008c06f881d018a04bc4d340c58026002400888a91a12008c1818305050a037c40e81a5035604cc06580c5194e29b206fc0090022004c05dc0bb1151035e03684c5143e13f204ec1ab15610266538802b0bb101b60098009002222a40368d090132035c04e86eb01be2a9c388883881bf011436280410d76137441780df0046022c04480830ac22d2c4ca89ef0e0e245c21a40df80260024008870513d5035e04c801300da00240088089008a010406180d706fe20bc26c8559075a204437080df1076299c2c284a90a1a055a1d6c0c300460bdc02280130012010400889d318be359c40c437f8186004c0048011158209b606f881081af030c4ea8022813b0264009806d1a12002400888a90116022404180450082027441784d90ab216440d6882310220d0c4ca40bb835a08a4411409d8132008c009806d1a12002400888a91052041c05d81ad132204c409a85910b2a007c2ad809d01ae0c1c55183ad04fa1e1a06bc023011602240418371132a105c4d788388177004c0368d090046041c04c8009002222a44118229103a0b146b68305050a09b406b887b043202ec247837f031206942c8437f90522a1c1bf81ab0f8e04c409a801f0ed102ee0118107058a0c1410c8d6d050a264c26683f30ac6156c41380bb0c2220cc175c0cb05d5035e0098009002222a40368d090132208c114881d04da20140118d6d06de020c045808901ae27bc26284a50cf220da252c6df0112011402187450c02160c2868a3a84db008c6b68107058a0c1414285610d020df44e6858f099a06ac352848d17fe17c441a846d16f2101453488370c0620ca114c013001200441aa881082070fcc43d40d7802601b46848099001200440038ac1019e2044411835510390266009806d1a12002400888a90a36040c4178099018608a44d880d704da1afc25e84a481af004c0048011115220bc0118107011602240418acf188e35b416582cd0b1a265409a801f0eda1e5406b8013001200444548525129620424d8c51b0046004c004801116ae20642928b4b10721584553426d8026002400888a900da3424081882f04520264061851b04da27f4252c819019e1494408881d06c620e2136c3d1135e004c00480111152008c0368d09020620bc0838099018602242c183d106de08a441488390a4e147c1368811105a0dc453f89b087a3004c004801113d509b628d808b0112020c0098009002214944f784bd090a13342b0880504da20da114c0230132030c083851b011602240418829045227bc36d86d30dae12ec40e883910660f1416280cb018a149c28f89bb0b7e0c1451a85d903ae18e4462426d8e9e1cfa114c0cf0a4a207436a88388207004c00480111152040c40c80070a4a208c408835d1071040e022804109b2156404580890106274c370883b0b0a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xca223ac47506511d363a683288a83150419441c383860ca20e2c1c50651151e2a383288b2f165c19447538eb20ca2278c4f1065114fe29f83288ea31d4c19444ef8ea20ca20e3c1c70651117e277832880b31d1c3a9805888b72524009845b0b7a2504307894888b7116c22f85f288b311646638527190d11764a4845c8bd333842f4407d88d6149c2ca405980fa0164088cd871215016640988810652016403e881310fe219c73181ad075e26cc13f8c2d08b20442409c32900b206b422c807d1026262c46f807d102623cc1a6889e9027204c1948059035a116415388df985a26cc1d7827f0223044451642a786ca3522088c1ad075e0a8c22c8137019631ec63a405980fa01645d4885c80fb016403e8111054e1e2641f834d10890a9e66b860c82cb2c3428f8527185a3832088c329054e06b422c88d5075e26cc13f8007026e032c0b286ed161a0dd41bc841714d6238c28f8527133a200c4a7809b0c36158409a8b9902220b1c3cc87890d5d059619482a7035a11641d789b304fe237c47583d305460592475cb7f00f9237e19482a7035a116403e8c2f07a62dfa153c05900fa243447d8329108e1bb422e82a690df23bc40142a7925e237203ec05911020ca441e886f10fa23544718b4880f704d45cc807d00f606041d482a681f3005400680f891931ac464648b981ae1cfa454c2b30552024244bc2db022a2b0a0a0c603044e05045014041858a2b541748041060521de56a81f7004e33843c887150a521cca194c8eb06520d3443b487b822a187242cc6db01de0bd241dca9704f110ae16d842a90730b3c19182f4906f0dd43644835818a34ba419c4d70e82008c02f47b383921eca194c3291af11ff60f887fc905f0f142ec879f8b7a004a3bec2d108c91db6167832514062cf430184ff15c60522000c567194629ac32287df0fa23adc3cf877d0ad60fcc3b6810d00020f661ec8e068edb0fcc62884cf0cda1ab4599898114c50ca63b68dd280130ca4004476d912e25cc3b68267161d20a616b862c904f0a243384823866607041dd4821996e024240fc0d700be1cf240ec05f0e750c1e08383751926307418385f10025206e38e88178c6e1ff653880128fb727c400947cd8e320eea3e3c4ff09591f1635f86cd0c0607241c384ac8f4f180c0a847a19192008c66c47958dc634323b6c97510ee0d44475474389fe0eea328c38b0ca11c1e1948b52876f0ccc1db84350e0b046418a46e78656093a372cca5042f046404840418082085a36fcbf301a216fa344c0ef11351a1616e825113fd1a0e15c8b228cc3098c330467d8c2224c233cc2dd05be006a2efc51b0f7d15560fd85de801300242aa414580120512328c00911710be600482f88c6700244104629801237da30ac0091cc1182e0048a808c130024759444b8012112a302c00911ed180e0048e008c0300246fd45fd8012382a18ec009063917b60048d068bcb002467945cd801234a22adc00918290abe00482ae8aaf00245d643bd80120ef21e1c009078510be004842e8863002421843c180120f02212c009084914b600486e489ff00242ab40a9801202a227cc0090cf913760048a50896b002451844ad801228ba155c009055512a600487da894b002453a445780122a12048c009012110d60048742868f0f8c6b7426d81e2212438486d303490786004886b17b61b8c5d641a58012127c21888111b7a2d7447b40ff801203c442483a3084a10bc218871f00b203fc36984a881e303c422b888a81e30694415800704da03c40038819034a20ac36d8346834b069400388190f9a03c458080c3086a202c36b8346834b002428d800710320ef41df80f1100a129447b84bb0d621acc36b880b19ae1ff425686f10a3e1c3c454863700360784277874d102a1fcc75683f300be069439d82ab0b3e1a82256c00911aa001c40c851b01e2129447b86d7101624ac67087cd0bca002400388190a3603c425288f70dae202c67083bd09761f3445484ef0fe61f841e4863f18f9129609587cd018604dc25688a8886b338446a8cd714b61c4438a82e705d61bc46764347801210c4212842f11ca115c4458805000e20641e083c30f9a0ef447b8da10a3621ac1a3882b16022b5446a87110e2a032c0f886ef0de218dc48c880b0c8233b21a3c009078610c4212842f11ca0f046d0888b068e0012078c4570012001c40c8425085e10c444584350dae202c50d87fd01e2204221ac0091116001c40c87cd077a10d440a84a510562c3428d852d11ee1e8445444a5801212944454435801210d441584a5800e2064586851b094910d6004800710320f0c21287cd077a10bc2188a6b0c6e2c3428d87cf11ee030c09b82ef115207c427789190fe6202c00d8435002512b640288111092001c40c800901ea20ac2188425085e23942a08d4501860f041e182e9058a21ac6d084b509f2006a254c58909e2295c3e744a584da23da22bc7c513d510d60048589000e20643e683f30b7a17cc33588110a8223dc0618d590ffa0d9444586ed14d61c4431f8ead0fc110b66f2842c882f1bb422e44018cf60e343a0428f8bda0a3a0f6c5ed03d90ffe328887a87a31e9c43d43ad8bda2e1a1bfc5ed1ce50cbe2f68628859718cc43d424f958a21ea117c4ad10f508ae702887a8453375c43d413d827a21ea0e9c24f10f5) (ReplayFast.packedGroup 6 0x30c5748a0e8faf26a430b866e88e312f451d86b101050bee2b08107013a0bec26843dd87ba1f5a17dc56105f60dec1be8b7908da17c423849cf880a163a1eec00306ea0f724a0cb4b0a4a21721eec941067e0f724a0cc0911b91f5e0018375114e1efe452834310c51cbe001837b06fa0dd42b087bf0b22132c2c78619036211ac0838eaf12a50ab615686028bdf1bb4001837b06fa1584243852505f630a471e8c5d09962de2182c00306ea0c146e28305068a3302265c7d70b21132630c866e88fb14bc2c8434f843e075c33786190bb635dc009897a860b000c2b0834f020e0bec26684d1060a1a942f88bfe85f71ab417d84cc88e311c4182446d8ac21aa423684ca88e31324238446d8d4617bc5ff43f7928223721a7c00306ea0dbc1fb82c5069e211446e88f105761d544118866869f0d3c1a28b02869f0d14482834f16150fde001837507ee2ecc45243f797660d1445342bf802622ea04bc06109e6054a001cecb0ac2263c51e872f14ba042c35286f50de60c0426582870be211b42c780970f0a020423e89cf0eee1ed421f8411009a000c10f40978ac228f437a872f0de6263c0858a5d06020a1c35284cb0be211b42c783f71966104421f82be812b025404b85928faf02842c743f78ac228f439786a50de6132c1fb87d7146d2b963a981cd07752b8e2b0894e95b70dd40204ad781c603dc2124ad399aa18e41738cbf18b20f5a41ac327026620d2564c479038613d42dc4877918a21da562c0611269186e377870f0c36186462149e387e639fc3c845cd8dd213fc4f185cc94971d4c5254ac39746262a55dc3f30b7a0f2c7218b111a3a17cc5318187050e29a421b4ab385f20242558c287086d2ab63f68e7c954b2adc00948b5822a036472c811f012100ae015802905dd17ee45a8c2b0bf52a7607280d910092a2e6158cff0e222c4c38a8a5b0dde1104173899910dd2a26369853f0e392a1e1b883a6950b0abc3504a818e7a11fc27c42ab8cea2f942be82aa94ff07140484a798a4e147c4ec4917894a0ec448b4a758a66150c487480f851a0a2c72d880e8e931d244734a6d87e6100c0838c9318a21c9c74d4a6783fa0f3c2ee49b987e616f432085d90e1e338435286f11372042608484ce87d316f41f48c7f112129861ce857d0e7d297e2bc84d685570aac3504a57837a073c0484a51925e2f2a527c6571591293623f8328949711fc2d68742949311fc350465b8cb619344874a478dc215e439f4a41824a175416486af016a0ba251bc8090cdd28d62218619100528c6299854301fd28be2898584903b035c40e4a2d87aa1f443ef4a258e9a0a7c15583a70afa2fda510c89b138a08c22f4c08700861a8222dc45b0bd10f5e22d83d682cb116c0b2486f88b621ba020c45b008121de22d88768003116c000499988b6266236fc45b0dbd24de22d893691c7116c471441788b6105a09bc45b026d0fa622d83e88e67116c39948b588b622d2456c45b11590f4e22d83d280ff116c03f4a1f88b63ada4d1c45b1345284622d8eba940f116c75a49ff88b631ba4fcc45b1ab927d622d8bd493df116c723425d88b609724edc45b1c19267622d899c822f116c08b49d988b629fa4eac45b1cf5273e22d8c548b7f116c2df492588b624920d8c45b0361273622d8b2c9397116c6a549c388b6346a4dcc45b1a2d26c622d8b7a935f116c644499588b631d23bfc45b0efd264e22d8c84930b116c650497588b630624b9c45b182125c622d8b8c92a7116c4ec480388b6200a3f0c45b0fc1108622d84208edf116c3b747ed88b61fb23f2c45b0fc91e3e22d878e8f0f116c3c3408188b602023c2c45b0f091f7e22d87de8ee3116c3b848c588b623124a5c45b15b5252623b85b8925f24bc37e894186ba219a3e3c6bb0d8e1f1a497c60f1212183c4978a9d0bf2257249dc6fb0df21b1401b800f0a92130207fcb69002e006400780fe925f1b4437c86fb1b621b144a984c10d86174c5b78919006e183c103887d1446038421242fd8d560bf456645cb88f6106a28bc50f0b95145628a85170d9d0d4e41f80071111050e19f88f1067e0d4c3078142842308444fa49238186285c4c341438a4a139205ec143017a0bd248bc57d0e81243624a8c2091f711dc29e85ae91ef11fc25a40ab8b6602ac2d748ef8dc215e45f248eb8a7e16bc23c86530d1e28a435f873a91bf15e44e448138af21cea178c45b05e1050619981408f670ccc3d9468383921a0a200c74f08011d8629c8e1285f3021c17c475b89e636923acc53f1b2901663aa80588b1316243ad44f78b1213da2a9c5890aa513f62c484fc8b6f16243b044838b12120a2c2c5890b09160e2c48582865316dc19445b18b620ca22dac5b5065116ce2d983288b5f16bc19445b98b720ca20e5c1cb0651073e0e78328836f06dc19441bb83760ca20dec1bd065115ce2b983288a6b14d419445338a660ca22d5c5ab065114c629883288b4b169419441cd839a0ca2271c4e3065113ae275832889d313a419444f589ea0ca22d3c5a70651167e2cf83288b47168c19445ad8b5a0ca223fc47f065111ee23d832888f311e4194459d8b3a0ca22ccc599065115ee2bd83288b431684194457d8afa0ca22bbc577065115d62ba83288af315e4194459b8b360ca223bc477065114f629e83288a8b151419445438a86)) (q (ReplayFast.packedGroup 6 0x17c401f80910e0e1d5434e8b23075a019403383f510ea05644968935143622320accd1d1d1a25fa03bc0f3063a0cac1da8423077212cc03b84f715ca1d5c1ec4077863a0cac52983b51416108c11e84f100ee03b4089c0dd075901de27883b506560c5418e83190d7e1ac45298a0b1406108c1dc823d028a1db40a48b3d008e015c1d680770f9a1d5426083c502b224c203bc09102260cac45a836d00ee13041f58eab0852098203bc32b116a02440b08077085220ea259c31d06561c5c34c83d8875b20543f98e8d1009058619588b5018205842a940f3863a0cac1da8423028a183c1d680f306320c541ec8b45047e1d5c0a484b309ed03ce1d6860f063a0cac1da84230772051411e81150232051c09f824712f2089c189895d09e21b5c07984af0bd611743e686c30b8e1624044874488bb14342c140f38dae03cc30243f581fa3a5c49983e187e62b3435484ce875b183c18e832b076a108c1dc823d0c6e1c5c2f385e107b204640a3813f048e089c18983ad12ba13c42c483e10d8a1bac37f8701123a1c3c5e643e18d9e1d1424b858287b3294c2c484f112b90c7619586cb0d720b6c16b82d907b20c74123814106160c241dd815102920f841fa860f0bd6117466888e688bb1c5c31b845d09de261c5358a9d1101117638b892287eb08f419585f1059e0b6422e80c3058615bc50b86790eaa0fd233cc58906b60d7445d82ed10f207ec44e456f85b20b6c2b7461b92be03b444545f195ca13d401f456f96ba2044076887288bb08f43a784ef0e9600fc279841116ba21ca208c0c3142e0fd670c887e863b1b0411c831c87c300e42ad43d985b60b6402b8e48847b004c11e43d38656091c0a0805b0e8508f641a88f084770d7443e401f803e1f544c3401f803e08f2070c7110a4e1c3c31c8ad3148226ba00fc9f712ba1b5c11d83d30d4e0b1c164861112621c4428d82ef018635dc070885b0f22226c014801f02b10386308893101c20f4c35387110e1e35dc28f82c9058e0b1435585d3136606b40248c9f08ba09fc51a8e6f0be90f4e173823b87a608ec47843d38cfa21f44fb895d0dae174c07087110a36147c293870f1aee0f4c42d80e9113625a430d83f3135e200c3e8877b03f20f621e9c70f01c21c44293851f08ba04dc46a80cb146a1d8c4a58c268477184449886a705d2009c06186ed13121bc435286eb10fa0e8c38480e10b6e27dc4ae823b035a069c42d834d113a07cc1e98791074e02c41b783e112d2133473f855907e622e21f0c6d709ce125444d86e114f612fc29c867913190f4e1348d4d13b508ee37686f10d4a03841d783a900fa0dbc13f834d113a276c4ec83d3030a062446b885b099a250c4b441599cbe25a2070c23d0be227dc4ae80e10e1e29ac37886ef13121c543f0843b087e1844498802308160fcc4b4812f89c612543708a5e81c318dc4fb895d047a1b5c2e985f110fa150411d885b11aa038417482e70186032c07981590ec6191409741598a8207542e281d70f5a17dc22f84e312620fcc4b4412f8476216c4fb85f1047a235407082e901960b9c2e988fd0ec61da43ec87d30fd6287c13489810de20ebc1d38711035227d4096812f0a0a140c2398289050a133420883f481c318dc4ae86d710fa150416282c714b6235c478844301c20d3444e863d0fc214040798159040e08947518bd282b3150400d87ad02b2117c4b48e551d5903ce36b821307ca15ba070c6370dae030c07980e105de006c0f88225069a2f4c5b8889d07c200640fc863d0a02268a3d6cec70c1117c643e8d7712f6335c2f888f0847727dc4ae87ad047603a443e47ad93ee25742a0887c847727dc4ae823d0dae28ec49884f11d42271425d84bd13fa226c3028db112d21eb446b82c514ba088c11d8aab839606ec0484a5d840e2dc447847ad8d7e0cac6bb822507e61eb211ec97b19ae08f251dc9f712ba13c443e8541038603a4555897b03620cac46b8be30479283e24c83c093ef1f544c385fb047926a62928a8a925f001c24f8aa7125e02ba4a3c49f0bf12506131836690ef1ac43ebc73b0e7e13e426e829b02451e5e4a3871c8e5f1374523468185460a843b845f1869a22722a8c2c505ce07fc0fb89a719c2001c67f8c2b10ed132e13e899c88db063c04843f78da61b4405743dd8b6a16cc23c84fa86fb161c2da437b88be11e42dc42ff884e11dc2da819d0b0d0bee278853f138906c627a8550813b0e8c1a283f6800715841ee82c5013a04ac17d849f05fe343c001837506fa0dec0d885270a3e0b9c1748a6b004e18643f2879701aa02d44fb42ff860a000c4c384cb08da184c49983f3159a0bfc34044cb8026261a0d8c4cb0362164217dc30500060dd417d85ef92160d3e43f834311e50bee0018375069e17bc17d434f8ac2343c00183750e5e149417dc8ff10e60d0c473409d87ba000c1bd837d0ac21f5c68782fb12822144083809d15da133426880810d5217c43da880d069d25063eb83050ac2250455e85ee85f7000c1ba82fb108e21141a1883c85f726a41ee85610fae343c3348003098a041c17d8aed099a1344201872f07e6085424283f109fa146c23849a998da0f723ebc3dd060a000c1bd837d0ac2131442e81071696027457684cd09a2257c0408215090a1a941f887b5101a2ffc33482fb0be2100c27e87d708e2) (ReplayFast.packedGroup 6 0x16c403c84ef0b0e1a0c21984ff012201b414e420f93d2058201dc045007600dc4ae84f30eb608dc3d9841b0892120a0b0c077046a090411e832b02c2083c1198261042600dc019803f02ea194408e896112aa3a340e68ae502a613fc5258b2284c301dc11a8241047a0cac40c81e50406081c549889312b200fc4aa865112c23a3450d81cd15ca1d4c4af84ff06ba11fc1e98682846708f419582db022a2834501831514a62554301896102a23a34089895c841f08cc107826104ea2014328801a861f1b8c1c58651065618bc1dd8583039909d611e80770406081c102803f0ca222844bf88bf061e23d403b8207046a090419583831a5e282c1dd86b10d7e051409c8d0284c3083c119823d004633640b0807704ea20541018207112a259450d826112d509d638f8233047a008c66c807704820cac13a81cd09e208dc66680e9063a10bc2c3801b075b07345728753149a13fa18ec1cd00ee090411e832b0406081c01f8ae50ea613fc23f82b9933616e213acaa90479083e11e802319b2058403b832b041e084c01b803f02ea194411b827511663a3445f4275847a01dc109803f0ca2083401b803b046a0cac13a897f11420c3c15c87c5028a0ecc0aa88c90d720c5a187cabf04ce262a15cc65100ee090419583bb070623d2156ccfd1562314213ac23d00ee084c106802319b20cac0958e8d12ca225450d8e9704c30d144744237839a13c40a9416180ee249c11982370fe6084c0b0423780ee081c0b04233822a03740ba4161847a008c66c892900ee0904195892d007e194449a82330d621afc11b817502aa0c440a283bb02c2286c4df4237806e03743f98203111a286c499834511c108ce03b8235065634bc470422d94061e9a0bac32b1406180c0a44159848601da089c4ff057201dc50186030656044c0a480370ea6292c591827502ea0f4a089c077065608cc02d84ff062901de03b8261022625a20a0c0dd01da2052089c23d00ee0504156832b046e05240618151063a08943d084eb12ba285c1d6407782820cac03b815905760eec1c188f5065608f40ac807702820c7411282ad046e05440a482bb0c260eec1c1860f061e0dbc06183b502260ec44938a17045a21b21dac32b02820c7411282ad046e05440a4826109d6385c43a43b18046030c08984f70762256450b822d10f10ec649c8add11cd09861d8832b02820ab4130836d076a0f6449843b587620cac0a0823d063a0ab4130836d042a0ed468e886c876b183c43c83b180ee0504195831d055a08dc0a4815104c20ed41d884ff044a089c652817501b21a0c525801a87b30c7410a823d1a3a2cea1e9c0790773114c17f43b584720eea11bc31d028201dc195805b046e1d0a1b6c06109ea0542130c2ad063a089403b814102b20cac130806102a20524279836d07760aec4c4895d0cce0eb6116887c86db0e0c7264261898a0ab40a0832b04c20db427f805b09ee05421b6c2ad063a050403b832b14e60eec6dd823709ee3332130c26106390ab618e822700ee0ab218ec07706560f4c21a83b10e09098603b814102b208f41958227044a044c130805702920ab608c830d14e60242130c4c504c205040ac8077047a0cac74683ad1262045415d8b3d0e8509860a0815900ee08f4195898905760f4c1dd822509fe0c3402d8b3d02a213dc089c0ed022508b61ae8e1882830ab40a040f3865603cc1dd415980ee0c746f5838b14e503ce666843480ef08f418e807701e6089c301836d008a09840ac822d12d90db6195811d1c061732116c32b0e9e31a44b4415984c201dc07982270476030c3018225063a0db41da811502b21fcc49a80ed09de1d2c4938a171265056603b80f3044e08ec18e860304c20db41da813b0232024408a823d044a184c0ac84ef0e9608b4208895c82b31314022815910090ed61958a53158a05421b6c23d00ee03cc1138603042a0cac1f080fd1bb9098611e80f3042a09841b680fd07c203cc113836d00ee08ec08a8225076e03b41da43b7886210bc21287f30c26288a1dac07701e6089c11d836d027604643018091022a08f413084c5008a1c7c1128215076a249c40c861302b300e420d815908f50ed608a80fd018633f453284671582156428d85b108f61fcc0728e3886db01dc07982270c060cac6ee426180ee03cc11386030656377403b80f3044e08ec3018225022a046408e843501222054018891b0d3a25a211dc60306561ecc10b814c81e70c7411e832b02560edc549824700c2015c02d8deb09fe12b418a86bd022a0464048823b04c203cc40a81ef0496225450d8e4512c903ce11e831d06560edc123806100ae016c6f584ff095a1af418a811502761ac408c8091025601dc11d82610d7e03cc3f981ef0496223450d89dc81e71bb411e832b1d1a1c443a9851b01e612f44ae4261900a1a1447a423b87462b0c0b08e9706ba1d5443e416182c224cc3aa893082c305847468753130d058674687568227008c66c811280ef051418e832b077201dc03084f50832184c123822502b237ac5298b23022a21f4032801a82b308ec2c44077863a0cac1da8423077201dc24f84f715ca24c4079c32b084625a411e832b07e62c4443e80fd14060c645058ca50d7e22d400d4077863a0cac1da8423077208f40a2812b01e601dc08a8119028e091c10a8227044a))) (q (q (ReplayFast.packedGroup 6 0x2a82089cb7f110103ee5668d1d0b8a1d8a05fc2db017e37ac08982db017e37ac08a832b11ea09c407d809101820e4c35f8318817f016c08a832b017e0be40a4811381b2220205fc05b065621ec05f811505b60cac3718145063102fe06c88668037006c00488f9022a0b6c19580bf01ba044c49a86e31bd60c6402d814586de392a089c2db01ba04544f6832b0e3e238452a82f901f7057c1388090817f002447c812b017e24d44e880ae817f0cac43d88e080ef03ac36c80be80db0aa43e0403b85b237aa00dc01b126100de36d80be8037002447c812b13ba183c01b88ab003600ec3f980f3126a01dc03689ab126503ce16c893f057a37aa036c1fb015e35644f8849f005201b203bccd7111a0934470403b8036002447c803711562774307832b0256007402b803b126a02bc24f80ed00da223415a8247044e26ac4998a6b161a18dc28d886d00e23294314803d04f20d3408c830b0626054c0be84b103da14540b4406d83f635644dd8d1914e202cc740403b8656015c01d888d056a091c1138077125208542de85f50cd201b449380f30c3a2382079c0ed125219a444686e3003a16f407e811906160c340488067007a0f141f18cbf0bb229a40fb863704f207b40798559099a123c07d848d118a003c2c189330dfe1d3454440fb8a02145c36988c5126503ce371874515fe1bfc54b406d844e1b8c38f806d01fa0c3453285590e8a1d043758aa70e9a2fd4499406d865601b203bc32b023a01b6652886c80771b8c00e832b13760b0c16382c90ed6238421183190e0624a407e803b03f61f743218cd31a3100ee0fd87dd0c8224cc02c8a650ab226b200dc0371156183c4ee81f1046a01b43f98615003624d401d82c305cd006e00488f9041a22340f8832b025602bc50d801b14e21e8449980fd0c6e24a402c83f712762a241738561188901b60f8800911f204ac0ea82d90406223401d8935015e356453889f1093e00a42208cd305920b9a01dc32b0dc60c5c3b582e6806f265c3078037059e27742de800911f20cac095803b01de03ac05787f30ebe08943718c4c80770b3c00488f9065604ac17a86b10d661b6c6268927015e08543af8deb007603f408e830d125229945a085f480770cac72c886c806f0b3c00488f9065604ac02d82431bd624d442c80ae803707ec6ac8d1905ce29c4470802b058e02cc220861d19a6251c49a400982b201dc11e832b02c200ec00d8009023a1ba45498a0d004605d4116831514261b34270803709d60e2c217858480370584195803b086a006c03b80f3045a03f408a811301f601b40618037085e2054243846715b22014445874b061d01b607d80f3045a0454195807702a607040368213102101b6079832b02a6070400d8113045a03f411e807703e201b43098651028901b607987b30656054c0e081a1047601dc116811501f6185400d8113047a01140b0803b086a00fc20d84690906109c2148425041a01b4187874b0b2a149443f406d870e01b414e825f068a064a07dc11301e608f40228161065600ec21a801b093e01dc00681e303ca081c07d861302f608ec3d98387182e0a74036842907de120c20d417b82c20cac01d843501f6184c03b82070406006c08980f3045a03f40f88139041e0e2c4c4846712d103ee1958077040e08f401f86510036044c079822d022a03f40f880fb02a607040a2c875028a3a343ba414588ce24d207dc205040e127c0f880c301f6285c1ae8e9f12f9044e0798161065600ec21a8077047a07340898207028a00fc32883ad15ca1d4c2c3850d09fe11fc2dc414581e6044c00d832b0c2601dc0e68153045a045424f8205162a03ea089c07701e60cac0e68153006e08b408a823d003607c440a8113101634fc1db4113803601dc01b811501fa08f43088b290fe503ce07981610656044c0e4811504c20c52079c11303920b6c195811514a6058418a801b093e03ca089c14502c20cac01d84350036127c03b823d001a07941018207040a079c11b86130ca213dc2f88a4b02261d4c27f831116460ee403c835d02f61b742da85170b0d08de03b8207040605140b0832b007610d400d823d03e200fc27a8261041f0c541dd80fd046d07260a28161065600ec21a801b093e08f403b81f1041e084c01b820d02ea03f40e484ff0be20eec27b8613046f22744b4897b05a6119c55f89868393084c0e4841909ee08ce23f803e841f20540b0801b047a083c07e8b1107e60eda107c32b062a0e0c4f541c98066246a079c0f30c2613da0c9ce1f1101058611a807681e713ac089403b87121c1200dc23d00ee0cac120823502c2002430980450076083c2798cdb0326106c07981c90466006c11b8261870623c211bc32b14e62a642c4871910a908ce27f8483084a112442a8a9881e708f4004804509e6106c1958cdb039a11ec23a84ff01e6169c42a8a99062e10c421786b90f9d08b6195822c83930cac1c586e3062a2a6418b8119086210bc21283c10d720c3c3e784bf0e9603a42a941938656336c27986110c26002403b823504820f1430a855b082a0f6c0f182030466064c1c58a7683270cac66d823d00ee07c411b81c90c061f1c27f8a03053a01b42198193090108de279823d00ee07c4195809701d201e434184ff01e616241a28480846708f419581cd046e333425780e90b72) (ReplayFast.packedGroup 6 0xcac431803b194a34b4048882b0932047a01cc14d0292018427b402d805a08941958039007613e201cc02d0612089c00480c100ee00b41128227065620ac452805701da0e4c5598148805b00b401c8009065600f441582db08561b8c060807781ba27b40ca809107420be452a403d803a0cac509822f0dc6030445f88a50726024402d82f902a213cc74688aa80730cac00e80390dc6187427c839d06361ae436386cd1bbe131401e89e509ed00f60068b431bbe015c00584c509e603b445581490152091c1098615116e130428d845d1176139400988bd07e616f42f98747187d00e61958057018203b40a4818f05f20244016c3911149007601c811d0dd200b4276803d004604cc60d832b142628341df8013003a014c1b78a930586015c45d82e90186392a01ec039005a139c03b805305b60cac5068227007a036c061811d0dd201fc270855906de007405380c11cda02fa060c8b10bf222fa053c077003a1c7c05f407780a600e408e86e900fe13840ce80650656284c03b842f0b0a18744f540778072047401684e7003a0cac0538ca510e617e403b8880814f00e408e86e900ae00b427384ed00a60074195812b044e0e6c146829b1526306c12386cb0426020c057801b022622fa03fc039005a139c36686b7093a1ba4195811d14261b142ab8d3b1526089c652813309da007400d887310c617e408980778c3a219a016c053005a06846ff801c805b014c01c811d06560544016806100b60d645498227026601dc048406580a600e4374811d065613ac03283591526089c099806f140a02441b68077833a008c4e4406f80b6072c0a84065807213ac02986e9023a0cac0168ddf03960c24502405380721ba408e832b08461b3402984eb06b2136c016857b039636ea029c039023a0cac18a82270dd211847688a1300a620ac652886280a7014c01c811d045616f41958315042a00743d085d30bea108c36685f707e22ad4276801b00ca0f2c5348d3f19e2156409580af0dd211840898d3317e607dc66285810ee6030c6dd89b100b632042c8406580720cac08e822b062a1e8411386e908c2284c0324053803a00e408e8ed106560c5411389430dd21184509805280cb2064652887280a7014c65289ea80a7218c0ba8878803b002401c832b0dd204745098053105a0074072886880a7002401c801d01b221a200ec32b0dd204745098009003a20b416d8a0d08c2029c113813309da008c01e401d8012014c45386e9023a0cac00e80570292053c27584ed09ce23e447f8065010e02341138a051b760b0c146824703e2084c48283cb09460bb45f9807e80cb0024195811d194a21a2029c32b0dd204745098009059e0b2c60d8a591c661e8411380a711fe13ac276802311f200f4416807700e224146bf890a807b0cac05384eb023a127445a80c10cbe06542898a2f0c3a059a01dc8631b7e396201cc15f065600e416c822503d900e601e815f0dc60cac01c842b007618544b482470dc60af462686950d3e13e4363873c807300e416b88e8807300f403783bd006a00e400e815f0266014c1318193001237ac728823900ca22cc01b83e7088e3994038891b037e0daa032c19300ca2592075c47f015901c636a8d3a80df00f40c9815f0656002c16d811510f607246f58a2b00b601c4213816700de39441f6406f81ba27b2029c03d0326057c371832b112a014c16d887b085637ac02d82b300e208d4037407180160fac66d83ee80df10a4226806f1075014e01e8615077a22540af803b12d200f401a83c5032625940af832b056a004c12385bd042a17d42ec86690c6e21d415a82790656091c03686e30c5205ec652834d015a0c3454b869d19c900f60af86e3065625a401e889501d6014c11a820d08562052029c15f01d6057c38f800912020cac05f803b102a21d40368e1700e2014c0bd40eb840603ca01ec9690c2624a4009819312ca00f40fc814112aa34fc0f880ea82830cac0af86e3032625944b480130c2600f421581f9102a05040f241f98656057c16c81ed8c5a23a20f2c19312ca25a40098613003a00dc459806583f6079201ec92902be1c7c0048901044e089411f823501d625540a080bf102a21d401e806502f5079e36d883881d7057c19582f7156e34fc32081fb12d61d9445986f7115e20e407581e0839307240af41e583262594494812b1ab20b9c69f883081d7030c0758d591165064e0af86e30656064c00a82d9044a081c01d8c4d12d1064e0af871f001224040c980bf1029072670b893c832701dc459800902ea24020bdc32b0dc9057e004890102be22cc0bd887502be22cc474834d112a335c1a8896a82bf21d44b6835f02be0d8c44a8965143625aa0afc00912021b642b680ef02bd05ee4b281758c1e007a0b0c22505b20cac69382510d7a1ac435f81ef040e312a0afc5f912a9056627588de828b1d3400f403b80ae016c01d881482270cac440811312da04743748a13100a2a7470d411391020bdc1f98113028a030c54e82e905de075435582c903f2310c5668147850e39ba0a2c8f502be0cac0ac8145008e015c2068805078a089404786b10d7e051c5058271072602420a3c0fd028e2c4425f896082bf0cac17b81a10c52070c1d783a904f609c415180fd18c613420a2c32b028a05220acc32b1cb2051607e84cf0d5a)) (q (ReplayFast.packedGroup 6 0x139c05880b50dae12ec4e989c7122622640b683c5023615641b782af104622242de81d98d5e1bc42ec863f0e161f94492859082c30124384800502c2222203ec2c505ce009c0f68aed0f221da4096807d03f20f5c38785c30c3217d202ec1f700b907260138049110a1e2c1f98e7f01f71e440eb80fa822b009c0248885011e224c2a0874d002607244468023022a0dbc488891303ae03f4058806f0f221e2c44a4115804e030c4498203040e2d5c0eb81d9148e04520e4c74d0a821c2402481c915922224002883e840f030c4498049110a080c5ab8a47112a1e2c4f142038092221427184f1112a1e2c41f4115959a2252037c6e100dd033e25086ae811f181c4418a8b022a181c4418861019e20fc06480d1113a221c0248885058a0b9c292851b093e0d0c444808f0aa22b6c5648763114222340eb870312220dbc523881f01f622520fcc6ef0de21f7a0f6c2cd1af904560248885134e045202ec60f113100c624384f5010e017401889b702a507ae3a9889c83cb0b3c0a18c1700f107263a981c70a820dea0ddc51b1ac506763a7840114ae16d20c9c703110d0126024816790c205861a18886811f224c4448059113e14942fc874d1141012617b8889022a023c41f8353165e2264500888d1ae2227c02488a10dc62354495880919c2227403d816102ce004c0bdc5bd0bea330c14283a682c308545a8813280f70584338404991aa24ac40487f50f7a33843768a6b161a238c31f852b0a0614143948d5715f619bc4fa89710b7a22441d7804901361abc163807a82ef138c62b40d98e0603620b3c7bd011e20fc44382d7111227d41d783a9054a0dbc04d8da7063d05861448281074d057e03a8a88828f17cc0a385f682a3184c4464147850e08720a0c8d51cde0b1c653408f811e2cc209ec2e7197e1f7416382c90056383a047c13d022a007417b808f0d560b1c1648d331a7a04fe68e81471885023e08a801d05ee0ba4173802703e207dc04785bd1a3a0fcc6218e7f028d023e195888705ae222406281330dce023c1b7805b1a22091a09eca011119047e22584c0822b3b144434015859e1b6c37186cf0a7e2ec454480150bfa0cbc2f184c0802b1b6c1678015001a17240f589d705e62532089c74d148d036e279829081b31d3440f40bf8a6e1bec24b8a28815b14dc53e40a78a7e28a203cc75314ae0eea037c4e313a5019e60f8da9097901462da83290a7e13ea023ca830a2100fe27983df18e2014201dcb950e7d00e62ba85330b6900c60488de30396172c0a883f11d0900b6195802d1cea011c01f8031007201ba018c047010a00fc454802d0396016c73a812b007602bc45f86e3116e0cac27a88ab0072052445d801308fe00c4056403980b60cac042843d1152072c08a8039105604cc03380d9015900fe01680470396016c042803f1cea04ac01d80af117e1b8c00e88b1090e22dc19588bb00260abc23f80ad0c2622ac1f9807900622bcc0a44031803a0cac09f80311a3a284c4158215085501e60e5805b015a054c15c81770b71011e01f8e75025600ec05788bf0dc600b46f584f90d8e1cf439f857d012219ec45d403f9cea04ac01d80af117e00b43a688ba807739d445b802d003a131419584f1007603b406e80e91056011c05f8119027210f4441803f057e036403c8a990dc622fc50d88bd0a7e029c2dc407981b213c403c82bd117501e6056899b057201e42d884270e62161a06cc47b046500fe05f8119007603b406e882b044a00742628091007e03140ab813d053608a201fc047065600ec07680dd105602fc08c843d01d20244004803f005a39d445b8047065600ec07680dd105602fc08c843d11060b646f588bf0122286c45e853f044a13c435e8855078a2134123828b03dd02fe023803b01da037441580e9005a13c4004832b00de05440dd8091087a09c41b340a78ea222ea023c03b01da037441582d903aa39d445b801d06560bdc023806100b604ec4558deb045e22fc2de83f31d16159c5ba85f3081a19b433583c9043a1edc3f2403b805a13c4195803b00b6029c048811903760532053c03b00ae018401684f11cea0cac11380bf014e0364415849908561ac462540d9811a22a411382d90406092c0f78eab181502fe02b806109e20cac0e18541029a12ec08a844f077a0fac0be8161084e2a52053c8830076015c05f88bf1cea22dc01680a7143622f205fc22706561b8c60b842b1c9d029e02b84f100121b4c29f82fb0c0a05841b3403b805a13c473a88b700120cac0a78ccb02a604540e181cb012200ec41582d9087a37ac44188bf143622f4369853f097a1afc01fcd2706cd00ee195802d09e2332c0a981cb0122053c08a800d007618544648d27114900ee195802d09e2332c0a981cb0122089c73a88b7003a131403682471106118c15780a9095201fc01f853f0b3a22f401d8a1b117d00fe3ad803f08e101fe36686bf095901de5d58b9d007b1fb464d402d9cea007401e88bf0ac200b407e832b099a1a94452872d05ae0dbc3738e8d13cd00f64f2801d0e3e22dc016811901fa0cac45588bb00260abc68e83f3042a314426886690ab2158c01d809300b60ab41238619133d00ee37184f90b5237aa01cc119022a0cac02d8b43087a20aa016c32b005a282c18a822710c600ec3148dbf0656007426280388077) (ReplayFast.packedGroup 6 0x107c05281a7035e06b404a84370efe1ee42ae86f50e5a0e940ed81fb040d076e2de824904d6077c0ed86af16ea14144e740a583920ea4116841f0b7a08bc3d880a5086e1c9c39183750b22164c28284050d5e2dd40ee8146814b16f42af80a50b22164c2838505080a1abc0ee8b74845f20244b88670845b3484237820f8a06164a052c18906e6164c2028146812b069c0d78786804b07241e4816d0796083c31d85bd03920f2c1e4816d041e188c3358229079e29c40fa80950f021f8c2978d21004a02940d3822d0b21029669087670cd61e3c3b887ff0f6215c42c8858f074a10140a38c0f154602e408140958f5e1fe411785710f0e025415181af08de32cc052422f834e30bc0a384050b2608b60c483a8841f1fb43b7820f100e1fdc15186710a5e15944a9416d84c6174c3208a1b12c605b4556422983920f242de83f31a3a17cc57e8287045219044ec8a7108b607d43d88146845334742de83f30be60a1c57e81c9079e0f241e58229054608b40eb8a710c761dbc3f28c7f0fee249423e422d87e617cc1438afd0102264408b87870ece303c247810281030fcc2f98287028e39bc3da848f010208ae2678187112108a668e85bd07e617cc1438afd03920f3c1e483cb041e18ec3118a7104de07d41148e6f091e040c05b84ce845326441d781af0efd083e3f6876f0fca201c3fb89250ce214bc1d58d2113fd07262de85dd0bb207ec0fe81f504d2190431d8643039206b410787ed0ece1244108820707e62bf2108c51d094d081e10382111b9221fa108c21112be0d8c45842118422316c45e4211948a0d8c459420f835e069c3c3820d83b20e9a103c9bd10b9080e253848b0912268a0f5ce2b108107661448902839316f42ec85dd04d20eba0dcc2850439065e37186e1119d064e0db8a7e82d3138c521416786ba2caa0b0c4c10976125427e412989321254094415f8db60f7c07b84be82a3144c0cb8582802300440b38888811f0b1402ec6ed14d618e431f82e7161a29042ea88d10fbd01262dc87310b61004602488851ae2227c597816d02a2004402e85270a3e264a02ec89d0022146c02488851ae2227c0a883af0342221c0af83751142023c449886107461d341bd805d0692220a008c049110a35c444f8151075e2cbc0b6815f06ea22841b8808f1126218444c87110e2a1bc431f87ed132622744fc874d0a8220fc5648011111905460af8d71113e023c4498861074a058405181510a3616542a041519ae2227c0478893009222140af83751142001441f889d002205420b0c049110a057c1b883731339057e024888510c2221c1a480411105046e24a84e3097904563a688ee8207188430f40fb81de0cc404b407d801605a203ac007015d00be0a480fd1225009e3ae870d0c7e1f92010c6b91869004644e802111062ebc00840218022100c01788950092221403780591132269c061802111420c142788b57017e057a010c6d3144e18dc03a882f1505004601788950256127c0248885113e004444c8021058a269c173802703ee03ec450888710c21e441a180b11112244c1b7837100f903ee0fb86ed14d633842ea88ac8043220c07786db0022226444f802f112a012444280fb002616f468e83f30662086c10c85f3089613041e285dd0bb210345318a690c7e00841f440fb81de1b6c20180fa80230044441888701de1b5c2e982d10662084417a40fb89e20b02008c049110a00bc44a812b093e00441f98ad5134e39fc01380fa805f0124442802f0dae0582037c05914a100be44e84e70806040c48686db110607240c984bb078a0fac017811500de017408d81c110c1046e1998152822b100c27381c9113e040c486819309760f1402488850db6220c3588495022a11a423f840b07e2274c26b80fd023616842b98aed1226024402e8b5f042a0dbc1588677053a0954443410389ce040c0c984ba8207109c20181c9113e139c24a83c5089e1134223819316ae12f435886db11060454037889d00ba06e429689c70236008c25281030d4106e602e81d90b0a06e40cb817d10c107662c08cb70f66024202ec049110a0b1444f888905d22b6c430805d114101be0248885092a139c44c81c9113e064c25e86db11060b143588b57093e080c0f58559113a1d3c65f8ce101c201bc44486a30d4a010414281d883d701244428495080614b44e380fd0046244c1b781eb1139080e44f88a10dda03820f5c05f0e8904560f581150b62070c4304115809222142ac857911421bb4601811483d7012444285af0b7215642bc81cd1142301444441c980922214369816182c2226a0c9c049110a058606180ef134e220a08ac1eb111101f600981f700fa22541f984cf091e045203ec5bd0806008c0fb8049110a0b14370807d0e9e1d344d380e1111204540618161016a1bbc41f84e7138e15640ec83c50bae341425d407d8dc2100c0248885058a01f433a81930e7e15fc1748b5f0a96017203ec74112ae15e437580e080df07dc0248885058a224c03781c900fa0ba2037c049110a100c57680fd0026008c68e806f112907260248885058a0ba401381ed002222640b681f701c2049437888c508b504560248885058a0ba4013808f02c21e4202ec013111a012444282c505ce045401380c3011e224c01181c9112a1b8402e807d0436058441f87911136)))) (q (q (q (ReplayFast.packedGroup 6 0x41638a864113c101264558e77114e328c45980490c821c3c38a86a30de2146c2ec83c507920f2c08b81771161012645d88a703aa1acc35881051166042c36b88b70c82286c38a870f117e229428d86a70e9a01240ee873e80930dbc26e83a9159e11fc0d0884109e20122085c8b303aa22c40608cff00c6076c2ac81dd14ca0dbc08589db074d076e45881d5117603043a6806319fe22cc24386b30d62207439f836f074e0ea430989db1156060c4484105914e075435b86b30d620bdc0ed88b70dae22c406080070af21d344208a470e7613ac33d84db020a37ca0edc1d50d66098c38485d30c82076c50d86dd0e2a22fc27188a50a361d34055872e83ab081c45886d7116e19041fd896303aa1c52103c96f0c8a18f40f4cc8b022d077e64583fb13b2149c11041dd91761acc35885590af21d34459881f0e7a19a430988ab18861aa444841db8022286c32083fb0e2a22fc38785790de2075629389d883931b4c29f8c570dc215e45d889c7082616ba0b6c3f31802390a063c0c70a5216fa0aec4f90e7d040e33a8a81020504c63258c36823f0d0400841058d661ac439f839709ba2aac52641038c9a0aaa05cc28d0e7902de1ad80108097012c20780a10269024e2de8a670b7a17741f98a631a3a0fcc2de85f3050e07d401283f30b7a17cc2ec840b14d2190c4ba822b140d013601285bd0542024c0fe81f504d217642de8d1d07e60f24040804d081e281c05b84730312061c55187e8809b16f468e808107e617cc02680b70172040c17e84ce81731ab424784c70ed20c0c1b98770816f0fcc44884d1091e1da40858770809b0f241f98975009a304c448404d8ef61da40268101099d024e4f88093079e0f2415083f30b7a17cc538840f0c7602dc0268105166601ec21b88070ad202e2082c3f311221344246810512a502de31d83c90ef21dec05c8c13091a2242049c025079211cc3f3878d0fd20a841f985bd0be629c4503863b017219c42b486f506f21cb2032c5bd00ca299c68e83af0546024c0fa808081270ebc151829f075205b404980b700ca029c0988d1d042a16f453383f30be600941d18a71136a27c431b83c50102075408f81db0e9a1d444c588d91a4a072208fc065016e029c098816d01261b6c012815d11ae3ac429f8323023d076e1b7866907e61a8423b819711b23494216875f03931c9c745419795121be437d80ff154d05b62de806514ce34740fd8ad505ce0ebc16382a30101024e05b8065014e04c41f985bd0be619a45338d1d004a024c45d83af053e0a8c04081f514e226d431b816d0a7e1b4c3a8871d0d4211dc5df4093804a0ea40e488bb0e9a02dc03280a702620fcc2de85f30cd2299c68e8025032e05b429f86d30dee289c31b87ef14e217640fa83c501261e2c1d4884106de13c442a873c81270fcc2f98669042a228c040842d012613e20cbc3f30b7a17cc33482670c822a3c45281f50f2a26e4451416d8b7a22f40fd8ad505ce0b24163813e82bb01942de8a671a3a0ebc15189870c822a3c0fa89b9010104c61f985bd0be619a45338025026225840f4874911ce22c43ca81fb15aa2332098cd1d0ba602bc536814102431d2445840a7893e17e455d406580ca38fc1d74069814a228a032c0250b7a100c53383af07520a8c032806912d22554053896d1436371c4b540a786de009413180a702421b8c0cb8be3116623a41a5800512d504863a685bd0e7e1cf42ba86690cea36d42fa82150242195c544412184c625ac133800511660b3c5f340a78e0623a2034c36f004a100c0118263014e1b842bc80b512ba01a43a686f7148d02d627189c6814f0dbc151829f004a100c0e480b50ebe258445f8cd7014d02d61b785bd14ce009420189711436029c3a481db1161029e01184e3014e230447986e90a7e1b4c4e9815d0235029e01180a7003e261c1a588ba814f138c0908495014e1d4446c86e9138e274c2cd80fd1b2202d2090c6bb143a05744e940a7892a138c13185d3014e236437482d7138e274c2b980fd024204c406180b50a7a16642a08bcd119618ac19e82570d4102d625d84bd078a1b6c68c88bc80cb008c032816d06de02d40ee8955119e13c45f188b30efa23a20eec4eb0dc215e44e384d712ba1b1408940b58392236c4b88a1b03b602d20e4cbe306ea241a0b6c36f10862144429816d10b60dd424a885f0dc215e43a6883280cb0dbc032885110a605b43748495138e15e40e4885f108225c40edc1fb1701072619182cf15322c6c5b6416d90a2138c42940b78b7a0a8405b40b98c76190c3f640b783b20eaa05accf711b102960168840804b009415085bd041900960e483c9079616f401285f30bea101405287af012a165405c80b50a5e1fdc3b7863b14e207d410e8095075e30bc1518786816b190454789d903ea0872052c1c90b7a00942f98407080a17d411483cf07920f2c052816d0f6a1ec43db80b50d5e07743b382c9016e077c3f280b9034e06bc3b840b9841e165205ac1db09261fb405a80b91ab2077e6518d81040d05b62de81c907960f2411480250be6101405285f5079e05b435781db0fda18ec31287ef14e209946518c9f040d02963f180a50fda1bbc379852f0b2a163c0d389251241076e28485050b1d05b60ee8c0f0439029628585070b1d00960e483c902da08a41e783cb004a) (ReplayFast.packedGroup 6 0x21c443e8209022a01c443c4085807a0b1459c8879137600c403bc87f1cc6219a038c8750c26029c436403d90ca01e44348007107a00f44318325093e17e444086e300e2081444b8e2c80e301e44348007107a219401e8863059e127c2fc8881006221fc03883250daa24bc45781e101e621f201eca33006221fc176886500f221a4003883d003a21b401e807910d2127c2fc888110ca1b8c018887f125e001c2438e39112205b458885630d56171453782e880c71b8c530403d80f221a424f85f9146601e44348007107a219400e8487006221fc4408bb10dc624bc4368e39112205b458881870b8a170c5378076806301e44348007107a127c04485f912de2204433806310ca0b5c371832b1a4e00746f58aab007a0214018406380c601e443480890e1e1a9c17385fb18561c5429481f9024a1eac17480d10402075c43c879b12de001c08786110079018e031852501121c52031c06310ea28cc01ec07910d2127c2fc808910da38e47218b110e2a1c3c67f81870a521bbc01e406390c601e44348007107a127c082802300c621940ac85f91101018e03c88690112219c0118007107a13ac10384d901fa388c3878cff00c6328c35386eb028621f2103c5590af23014440410580f221a40448007107a13ac24f85f90e2a220428d8579021621f2044c089020a2a2c4314105820a07967118866828701e4434849f0bf22204003820707f60c0c3a6826b06de291c1bf4089820a0222067c1870079022643380cf10ca3b1403c88690e16148429485250a36001c41e89451856252c195807910d2251416b849f0bf222041ca86e30e06001c41e88290c3a108c07e887514ca2c442438e390ab21abc27a8745058e042c14c87330c2e0222067c70b0a4214a47628945058a30ac4d3894b019d01e60a182d910fe29ac03c414385e6218c16c887f020a2f7203cc2f310c60b6443f8881028601e2082c641167501e643e8079070a219a03cc2f310c60b6443f807903ca219203cc2f90576041403c883d080215642bc8b4b10e90be6179832d10c507961c5832105760792179c2d910fe17ec08f886685db016443e42d9868a219a169c60f12fe1c944c5875f117e220447a8cd70511067e651819f08b101960328012859b235449582c0859712e460f83eb084e11dc47d8c3b0b710b064e18d4f03f10afe00e88ce84431c7c6a3822101e106e64258007124d05062de814082f707dc0ff85bd0592247c3b387bd10121ebc0598141874e0ea4661809f197502ce41381b90be900ae67085bd15aa29c44f882ef05ce18fc01582c70166247c39988090f2201ec0bd81410be903c600c80f083ab21b443a88650b7a0b140ea88ac857b1b4432e8543144d0ae646188cd000e210a081c10312b103c600b800f01e221220edc5bd02d9040e0ed89048023040c008406d80da004215ac65b0021098e512801083a7074c008400584c60012159ce3100210ab63398010849b093400842ab94320042154c263158d01ae035801084e709cc00842a584c6198a14ec2630cc9096e131825a84b3098c12c427984f2004214ac64d00210a3632c801084ef09dc008428b856a0042105c20b00210a261a68010850b0d7c008428184c60da213ac6e1102509a6134887c84e33aa417a426b93de062401e426984d609a2137cb35002109ae00f8b15121109a645d834911e109964848253803e22ea111c5cf0446094c0f7426183120fe212fc3bd097d095e00e88c282f305e44348ac911f108262e38751154e19d431a86d106960d841048259052a0a2c3a085991ab508ee1198846846b08d4119885f10b61d1c309823b109509565de8a64808f216c11f885f008e08d611a8846849707ec40b423f8dee1d44125823f0c9619d451386b50d6218d45f2873d052615f4124c091055e292211fc24b047e1ac437189670492210a11fc7510dee092c12a873b0cf61a4c11f85b484ab1d442ac85790aea15f44298dfd0cae0884428848704a2017c30988911095094623b8a848497151c41e424990b6194c42b865900222f8c4de4243804a07ec09e423b9c6a090c42e823b002608d4423802500220d9441e4243908a389c76d823d99ae210211dc6e3002608f411d8703108908fe0c9883c847b0e54422423b8e7a291c3348853046f0fcc565423586ba20f2119c84504662e8442e4233808e20f43c48165845a1bb40b28937124a0eba023c0471db508b63768cf906ee1b22023c04710ba286c3064047808e1bf44224047895614fc02385d110ad011e704885b0b7a174c25583a30ea22a2431b864b0cb2195c2ec801101fe0f143f78047108203d441e422b8ea22a22114c02d11450886369854912cd083e486811b08ee04e42d8420d8a6a05fa0eec019001e005c1df41db800e215a0abc1570785060e429800712a905fe0bf85430f9105fe5e6854710e104160e684ef0775012617b82630e12229c02481df117604141d4817f13aa001418388be82ff060c0bf898e820b229c02481df13ca22ac45d8ca307f60dbc1ba8373114a22fc381874d103e0fcc0ea87110e1e3ab43228953020a0286050898283ab0fcc35186a5163e2b32082c3a9075e0dcc4ed4049914e22cc1fd8049020a29e4082851b09d2075453588bf0af222ec085c479021507562748641116e22ec3d28479018215e4085c74d0b5d)) (q (ReplayFast.packedGroup 6 0x1b0435880a9122e18d45138051066e09cc12c851b0a8e078c4a0833104e103963a886f704ea184c49480e50aea15f43a886f704ea05146da865704a105163a886f70afa192c0a289670d6a1ac431a873d052609220a2c64b0ea215f42cc8a8481cb1d4437b8275103a1cec35880e50a8e00c2072c6f7179632bc4b340738a66150c6da40358ea2195c2a186a112922bc405c8456806700cc16f82dd006a0b7416f803300e61ae436681c910320b4441585fb051101ce16882df05ba00cc41582d710d60ef436686b905861b2c039881916ba30cc30281a50fe6146c0728343105903961de8d2119161c4417387150dde07c431b89191016353c0208985132501ce14482d105be0b74019882b0586266401ac351111500ce1a8807300660a2407282dd0d9a1ae40a281c906860b4416b88c3114e242c01a80a317c62c340dd8904828b0a2403982d105860d0c453890b133223fa039c03305120b7416882d70d9a1b1c36086b902560e8c03981c906a205dc0a480af028905261d182d705a20a241a881d8828b028c19a81450e7d01ce1a883a300660a2436386c100e6052405183350e7e1d1434885b6829317e40b2895e80e70b5c1d18289006600d4051819b00060dd403984e7157101ce051816512d500d63b086c70d820cd439f87450b6e1a3434b8675001e01cc1a340338512039416e82d105ae1b3436386c10d720b0c365855902920e8c1a8817703660cd40ea8c490392054403980350066245428d850d001e185c0e741518d721b3416e81d503923124072818703660cd41a882d705a205241d1828902ee156416181c30a3614342a5800f0c2e05440e7c1cf1376163c4be88d308d607a20a8c6cd0d8e1ae43658a7b07ca084c27385eb02a219242db8626806701cc01980350c1e17ac2db8c3d0549075616b82d102920e8c144835102ee0b0c0ea81df03c217ec5f1897c83c3257c66b895883bf0b5c144835105a205241d181d982ea05da0eac8d9133223320d9c35105ae0b440a483a3051205dc16e812b0146007c0d986cd0d72072456d819b82ca23620a4c18701ca0b7c16b81490335073e4dd892c82930ccc02b814883370a2416882d7114e066c46141c98a8213c4304419b97c62c120bcc179121105260a9814909aa066a0e1c33b02f9061e14483510386070416b812f04d2004c0c3890511a6071e0ef897c830f0b5c168817703f6061c56a88d8830f0b5c168826702ef228c02488bc81eb03d401840d18ba6028c24f807501a223e42e9849f00ea2822068c3cb03f62fcc69f8555155e177431d864301a21b7c35185c10406140c3b487291aae28da0b6c51b097603a60748030829b184c134402f80b600ba0a3c2a7006105060098268825f183c134411f86a200c208ac2890061043e2a08030819b070c01840b39556054c0a6805b042d028e16982688133071c0184053839e2932018c03110ce0d1443f811f167221e40188cd7067e218a018c0b3167221e404c888100a6286c43f80cd006221cc43386fd0146218c3f7887d0c6e08aa051cb3910f2026444080a300a502ce59c887900a600c443480cd0132220412188630147286c698887e8133014c59c8879019a21a404c80251471026604c8053167221e40668031163221fc3ac80b30fde372204cc51b014602cc08a851b00a62ce443c80cd0b7a00c443987ef10c61b6c2ed85d9013207d41e2843f021e05dc3f0852b080621d43fa8e3918861ec43b481470c42123c5f8411580a62ce443c80cd0b7a21a401880250bb617640fe810f887e0f5451687d10fea328c29740b3816621f2051c0a310f9041609784e30392008a051c5070a02146c05980a30e1e21fa051c747014502ce0298b3910f200c443986370c8221fc3698966814700c443986d3144e192c261407781de082c0f3405383ca2ce443c80cd0b7a21a4431810500ee338408782c11916353c3d887e50fda1f0c4038053161a296c17381f702820764059892513261654051898480a72ce443c82cd107a353c64582c10062146c029870b01c20226520813c80a72ce443c8ce100a603342de803110e6176c04c85d90e1e04941e28a2d0d4a02c425d840309ce022443a410f967221e4431807719c2041406685bd0062043c08a81598bb21c540a1c43f0fc10456431810500ee043c59c887910d2338406685bd006218fc43e87e10fca1fb458687110f6e1f0c403888100561bac0a0874d03ee0dbc0598a470c260bdc0ea410f80a62ce443c80cd0b7a00c443986f10e22146c28185050d5e0b944f8813d078a224425d84e310e90416061886700a6398c43f405390d22ce443c80cd134e0ba41778ce110ca1ab416382c903fe04943b3887d02f61ef43cc814106de0de4082883d021a014c3098088820b033459c887910d2269c17782e919c205ec16481250f7a05044b8822d01e727d44fd40cf94d61bb43958afb0a0628d2044ce39099d021606784ce80f33ab43f0843b1b8101c64e683cd0ee100f65d88a8880630334042807910d200c443f803d00e230bc1b888670696218c6158ad504ba398a042c07910d200f4018887f00823722038c87d00e218dc03c8869093e17e4440803110fe001c41e864b0cae2f044388ab70a6615d443684f5021501c6018887f010a218c36a807910d2127c2fc8881176224bc38e85330a86) (ReplayFast.packedGroup 6 0x28a039c0470ea200d429980cd0b65019e01a857309361ba40338047023a13ac26d4067806a14cc2c580150ea22944033807309c602da039c0350a6615cc37d849b0a321d440b585b280cf04ac01a85330ae61bec24d85190ea2019c2d9818b00e5019e00a80a30ea200d42998a5100ce1b4c01c858b09d2014205bc4e9014600e4028c051177601d465588f880cf04ac01a85330ae61bec24d85190b1600543a88a510e3a18dc146894102c6019c039c5b301560742033c0a309c600e466f80518182229a021c039015e229c06888fe806b004c3078613002a028c04e8751004602dc07f8a310cae11dc578803500e62eec3698a890d8a1bf405c8067059613c406f816700a2010c0c986a105fe0a7c1228239074e0c5c0ad4051802a1d44153865708ee02342c3805102e211541e288a51a3223b206fc7510046027400a80a3016e03fc5188af10cae01cc5dd86d315121b1405c80670dfa11dc4a0828b0d42010c043808d01c9019e271811b13a625240b7813900cd02e604e8015014602dc07f86570ea201cc5dd8a890dfa1b1436186d308ee28c401a8baf06c6037c3508043010e0234072868909c602e2072c6d3013a00543a882cb09e207441be40df848a090411c82a905ea07bc56b4073813a0054051849f00ea01cc01c40b988ee195c00a80a314621d444a485af03220abc2f481d0816f005405187510852192c0cb8039177601d4039cddb002a014e0688146807b2aac27586008073241403a8958806b1ae4363871c802b014c00a80350c6e0a341ab80390aea2dbc66f8130807300e400a8751033a23dc0ae40398e3600d60298709006a052406f4035802a00f40e680530ea200e401a854306ae2dac004860f170602dc5f18df4806b1d4400a8035007a06742be84a501221a8439c8a72807b005437b803d0ea208fc039803514ae039430980b881cb08fc0398751002a00d452b803900a60512039c6f7002a014c3a8847708fe11e425a81ab0226037c2cc853300e612dc6d1878b1705037e00a847f096a1bdc3a8896702ba1ac42be8820817306742dc857909f500d61588b06802b1bdc3a8801501be00f40828543057a11dc578894901ca00d405c85790cd2017c55586130206048c2de871f021623fc55d89008217310c0c1410582161bdc06f803d002a014c3a88b690032003c00b80f1121e0ef41df81510ab215e42be8db5020a259c358817f1b46390c009417f88f202e474441058026014c085801516d203c400b8019001e0ef41df81510afa16643a886f701be05fc05c8e891b4600f44878579020a36d205cc67b01721a820bfc1510b32037c2be87510e6a2a120a8c053021603940a2c70902fd039606f80150dee1d44072410b81be005437b87510aea14cc072c5b3015621dc4b340df802a014c37b87510cae03940a28b690aea23ac08585af0b6602ac47f88f901be0572072c01301ca0a3432b86530c6e0054029815103f6184c0c38019001e005c6d1826d156e20620c3c6f70ea215d405f8121156e26b20a8c0130c6e29c4072c6570ca6005402986f70ea237d42ba853311d6042c2d785b3015605744ac892d01bf13740c387d6802b014c37b8751002a15e42ba85971796037c32b828d179236d407884f509e2368c52781510025037e37b80150af200f45908013023e00542bc88e90dee00f4473801509ea156472188e0802b014c37b8751103a005423b847f08f2168c5e580e501be13c427589ad02ba137447381870e7619a4347867b12ce024435b81950a3236d411b8df4830f1d4437b8bcb103a1ac45138637156e23b20a8c1511be9057637b873f0e821ac43478a2681cb1b8c0ae40df8ea21bdc00a85a30b5a037c334827501c9037e3a886f7002a168c5e5881d08f2008c23b8053030e24145b488f90b7a310c06f8900830f1bdc3a8881d002a11e401185a308ee014c07880df002a1d4437b85a30b5a03961ee869b007900563a880530e12061c37b80150ea21cfc3a086b10b4a1a2c51340158ea2014c0728087002a05142da819300610056072875100a61c2400a8007008e072c0c3c5b5007205fa082c1db0c1e37d200ac0e500a61d4400a84f1039629d42da401580a61bdc3a880150442239c3a488b114ea0e545e588cd02062f8c731401581ca021c37b8751103a014c3298657051a03c401c8193002a0e540828749116223345f18102820b0ce441240158dee2694473810508be125c00a894081cb014c37b875109ba0394473853f007a13c42da8657031e07440b58167104a03c2072c0530e1203940a4c53302fd039637b8751103a0524003804709ea26b426e8bcb0b6a1f5c05487370d420394146815111d9052626e88dc828b14cc2a18b6880a71bdc3a886750c9600f40a4873b0e821af43588635144e0cdc02985a311ce051430989ac824706e447c40538cea1d440a487410246014c25a41518796024a091c6f70ea2052440e86750c9600f43a0873b0d7a18d419b88e701ca350c3718123065211e40a889ad07e611a41cf81990d62289c28d8ac10186314c0a541518cea1d4437b864b007a05243a0873b0d7a18d419b88e701ca1b8c40e823f0572001c3c588f88293192c33a87510afa2a142be864b0dee1d442cc847f12ce024435a86b10f51051637b87510c961a8440780e5080609d439d87410d7a))) (q (q (ReplayFast.packedGroup 6 0x12b407c8090815716cc05581590121048e078812280bf19a411b805e82bb1acc35880a3015604b42d980f108d900c60be803082b306dc0184151838a00c20a5c5450061052629a8030828b06d4018406b80d600c209fc173006104e60df8030826f070401841358a9a00c2098c3550061039e0738030825f1c7c34340a38e76028a096c73f0145048e39e80a2823b1d0405141138afa028a086c4ef0145042e33f80a2820b0e5c05141038732028a080c38f014503fe1c680a281f30e6c05140f7870a028a079c38b014503c633d80a281cb19d4051405f80be028a06fc395014503663a780a281af1d1c05140cf81ae028a065c7010145030e37f80a2817f1b8405140b38dc6028a052c703014501ee278820e809b0a8c0264079865602ca02ac489042100fe02a803e80eb1bb439540698932223a033ca0f0bc9018e2e98066809f1b6c344403781ee00da025c075017d00ae05f88fe803f1afc35885990b3e308a00ac6b10d822682002c175000900462ba80a2800b033c00289bb0d56356406183a3003e00ac00a8031000e02fc2a081fb0022012c4b584e316fa12ea025c0cf000a356406589bb123e012c1d383a903461a02025c0cf000a356406580110746007c01580151376247c16386ad11e62f8c46c836f00960ebc0d4812d12e213340518a3f0ab21d345eb404b85460a84340897312b500ae067800513760b1c6ac80cb035a23541d483af054607ec0348af9030206243bb804f0b26102468c4005819e00c44768005035a0ebc1d488d5026e032c0cf835112f900161d180a5000e033c1e68ca312f60014051822d0dda2c3450889f50a060ebc1d48729054608ba002c71f000a033c1e688091946001c05f84e312ca117c49688ed0e9a01ec01580d701b20f441b78d6d11a500ae62183f30d4601e438840058062001c05f854111da033c1d1897b002a25f401580a317be1c0c02580048057033c03182a105460e8c4bd801512fa001c0154063874e25ec47680cf00620f3400380bf0a820ebc0d489f512e20fec0518bdf11a61c0c025c06300961b8c30540cf819e03260648030819f00440a3806e81930a2447640a592fa00544bd403b814a00cc01d80cf017e30ac26f80c91a29033e0a38032807700cc052803b028e02fc003823501be069c1d48185019d037e61584df000e08d417b806903e61d9c3cc810d019f299400e406985ce0b1c48f87670f061a041d783a7035e02541418444806700ec05f80a5006201a4003885d019e137c2fc8c2b014623cc01980c901be2362064cc2f0191037e37183950656095400e40cf80d201be08a88f280770294034806f04d223cc0188289017e137c2fc8c2b0076236413080c995aa09740678a86807723cc51f80a30ab21b8c1ca803a80df02942ac80bf006224bc06f80c90dc609a402c8be50e7e0dbc1ca854f00de0a9c47684df13760ea41d3891f034e1a02064c0a504d202fc68a80e512220dc406440e5925e037c2ac8059103a086c064cad504c2269c01880c904ba0a9a06fc94701450296452803100d20d4445e4069817e26a405f85250e221bbc645896f162611043f28069014a228c6178371132624946f0878e814b02fc00380a480d314943888c8b12de2c4c35386ef08820ea41d387ed01a2001c4d4806881a30c0413e8094819f33ac34040bf825e02fa060c349006102fe134801312b202fc06082430241030613480bf12b200d44af8cd7024102fe08a88e680e30a14018402b8dda1c3c388844300e20de44b88785079a1fc4400802b0a5501c637687110752033c0d18070817300d413440438e9a028a015c41d083e191a008c2cd0172338466b82e3000e04ac1d186a70d560b1c1628a5b0e1e099431b863f017e1f8428085030086028c015874d01ae017c13186a108ee3514078801103a62cda021c70f15f61ca41bc822d05de032c46a80071256265440489f509920ebc04d813d026a010c5cc40bf8d4e1c3c52d82c719c2335c46a81ff05ca24ac4628503017e028c1168afb01e625c205fc3a305c609941628ce10e3e05ec00940b999c2335c46a800705ce0bac05c86a30de205640fb88c481733384388870f0c7e175446887e0816f15e405140af8d8e2b7a056c8ed01030d0c018407396b2052a033c64f0caa261a029c20d0061014629c8030809711fc0e285b880870fcc68e813f010204040254035813a00562c58439006a1d44028853314a2005402384f10c2602fa00ac015014601cc01a875100a2109c0cb828d008614cc528805311a626ec08f8b3680a70b141ba8d6d05d200c4061835102d223a2028c0430ea200d42998a51002a028c2c5803900a2229c02988fe80a302bc03a88e7025622c446683751ada00c40c185730a75010e3a880350a66294400a80a300ce010c0288073015e04ac5904073828e014447f858b114e00540518751006a14cc52880d10071014601a8751084e065c14686370a6629442c5801300620d4445287ef11d9010e3a880350a6629442c586fb0866109c021812b00a21b4c24b8197017e02b44fe8c1f0c6e0a3423c837b0ab616bc0d0816f0aee144c4a080f903a2021c12d833d06de0ea4039890480a3010c2c5801501461d4401a853314a200e4309805080e7337c45340438b1600543a880350a66294402380730a1e00c41538e530086) (ReplayFast.packedGroup 6 0x9a43098933014e004a010c071004200fa01bc28b019a01ac02d80ea804309a46158ce119fe008431f86130026017c55d8037118d017e467803790de2b52010cc2b0fba1c5438781250a5207e200ac085017201cc0878021002a02dc27180ab01f204740788268802b0004050890b0c8201cc0108015121201f445387fd006d008604280b900e6043c00a88c3108e0284000890900fa229c36d80f50236017c22f837b13fa12f425d802102b2054424c85ed07be18cc048822300cd017e480810711f2017c04f811d06de05aa03eccd7121501ce00080a1002a211c0158a15018a0f2c32087211b0633745fe85d903fa031a00ac07d09e20054059832b010601e4043808d044e03e40b180af095a01fc625802102a616742d5812c802b2824461807d09e202840008be3114e27cc034807d1b1a005200cc0b7017e029400c8073025901f6042802b018a028405688f900fa05e445340ad800219045528908802b1b6c27880ef115e0a4400a844b05ea312c25e86c70462054c02980b7007a16ac0b34037806e079c0598ad101c620b2050c11511b9027e3d18012802300441344097808600f417a80f10d8e0062042c04304d101f606680e7066206c2029c53d02a9011e06180e5003100e6023885c803f010c4a485b90b6611fc089801f00720242018c51b00a62bd4061801912d50046278816901d2043c066804306f625242d9844f07d6044c008811500fa00c2039c29b0206024201cc0a5020a048a004c0f3021a0c9c00480b3037a295c1138a03062e02bc16d812f016e049a017c0df07fd000601780c9010a22dc6e1897d00e6000401c89050012027a01cc00100e603246e1816512f900060568dc312fa01cc01782f70192021445b89050072001424f8857019a007419580e9012e24b44bd801300023a2a04fc41710ad01ce05680a112b200bc04288b7120a001442b801d065603a44bd801300e6025c49688ed01660b5c06f809f062e03f410a83e080e7021445b8905005e001442b832b016604e40a280911a4e23b202bc6c701860a3c127402f805e234c0568085116e2b6c482402f805e021445b8857000a02b4482402f91a6032405a802f120a015c4698dc3038d015e05a80e9019a13c4087816912f62f7c1bd89490b66113c1f580b70062015c039402f81d2021445b813712f6036419982bb07760dbc01780fe816b2564050c085116e370c4be85fb0191027e05980df0631021606088ec80eb244426583a680df03dc452406d80da09a445e814d11560fcc54880750e5a19ac33685590c1e22dc2de802714c602841e588b109e20ea445381cd0ea62a7c2d9406d947a02e2013c56b0ace2ccc3c7863f056e009a026c33100c2036c07d861113be13cc36d80ef031a25f409484bf02be0f1402689f103e202f2012c02500dd01661d7894f1339013616a8b62808b005c330403f9d8a229201ac0f3021a0eea014c5ef0007012c014800312fa22f4002885d11e62b6c46c801d0656131402680350b7a01143ce832b093e24cc09e84f300c207c40fd8cdb00da093430d888b199600fc048404d917a001442e8adb11b2127c195801d11e60ea41d381a1013e295402c85bd19860134499813d012e07c40fd81190c3501360268e8b0ad6267202cc3a30026099201ac36f06ea236416b86e6800700a40018059116e094c45588a5006a398c031c025002501666e1804b074609940a381fb00b2001411d86d3026a03a4031824b0e39018e02586c509820f143ed400380520e8c06e8029000608cc00284388007047c02584f30da60184001801d065604d407484bd029e121407e8e828007230409a86d3000603a457388e88053162c6f440178c2600d40a4801700c618dc28d810f0109005e00b86370bbd005e30980170c9211440a4803502ae2f3200bc68b08a202d4065801712b224b401a851b0c6e021402186370a3600644b28ac1090e2bd401483c70026390c1f98559099e39fc08e813b06de234c17e830104321da40fc870c816b00d428d8637002e021405a892702120a5409085fb1155048605a89c0821302d422881491b4502d601a851b0c6e005c0428637016a0f2c09081090bb607ec0a482b4821318dc28d8c64816b18dc28d8c72810b24cc4be895f07962ff200cc0b7017e028a00bc53108a218dc28d8109052a0ab46fa81dd001e006400b8da3016a205438986a30d4a1bbc37885d9010a004a084c0350c6e146c084871512f9042601a8451053a185c0ab8108810b0fcc1e480851121042631b80351266004c01185bd016a25ac68e83f3188629c40eb82870ce207f440487b10ed208742478108816b02dc05f80b482ab14c427880ef0db6003c00c80170782097a080c0ef0db6112c0aa8ae081ff040407f80908277010c09d41578c6e3412065c0cb018637d209dc0b3014504be05980f3025903b636985370f2e2a0a06ec03504c9020e041816e818b242401a890a81072854635822501da33d417b8257098a037419584d308060ff409d8171018a093c0ab808303de004c6718631025d04ee635822501da33d419584d30166284c09d8c4d121105c617b82571d1a242401a860f1216286c482416f98d6093446e4119844a13cc03082b3048e046466680a9062905ae05d8c9280a301444fe416981d2043c25d41678216028a0b1c6b10d72)) (q (ReplayFast.packedGroup 6 0x8cc67c8b0d0002001400381ad0c7e18e428f87df193e30b44e5879b01362b8c6a8401380ee08a2007c009028e003c005c0190016000a007c0190006001c009800f1619004e00380190006000431f863902821bb40028009002201c4451837512ee33e43f680950751004600c80090021000e00380031215003e00285270a3e001c376800d000218e400a80890fbd003624f800f000b001c002804b00120aaa002c2690c26006c00284f1001209a4145801f003a008436d80ef04160cc4080800d089612f42278247002e09e404580128043008400980070dda009411488b306ea01b2010c0210046009600380090002017408a8b368047001c41b82288043001c0048023153e00842ac8afb022a056a010c49509e2361429686b100f5007613480130002001c00c88f90036230c00284f1003e1bb42de8023003a24041f98d1d0be60864335802113e6229c03486db01de00341184021858a22b200ec0190036230c00284f1003e007436d833108ca013c080800d15361674257401d800e000404788a6803709a43098005003209a400f80010f3e0084009832b003a04ac003800100363a2c68e8c43050e1c9c4f74021800200743cf832b09e223e4041807904f6004c003800109e21bb41f98e8b0be619ac0138a63078a05a2002c019001201c400280090229001645280070476001446e401f800e000c0628019801209ba007c00f0a4a2c34003400f8012001c025826f02210036077844b1895002e5358006801300240038a1b000100260038009013a00a2004c00700060442003c00704de05040048131000d0026003800100121efc133834e80130274003c01f0012376c0038009003e0064000890903f62a9c06b800b00561b4c09a881a8013007c2c58009003e047c45280051089002600f858b00122424004801f001a1b4c09a88a7003203a400081fb154e035c38e80ed1791003600489090056000400c8009114e07ec30988f91a7e004a005c1fb05e22c72004c01f0b1609a400f800700761b4c09a80e900022a9c00c80d7023e1c7431b86570c9600841e2802507d6002c006800f092e00242aa82288013000417b82e100121762012c0e909e60144319401f8032001c00082690062009400f806316c9007e320802d005e100c00f849f0026190401a402f805e1b6c07a802f1632254428d83c502c100be0158037037100b63208033093e00b4201802f006b16f44da870f0e2a07f437886ef0a4e00d2017c0d3005b00b411e8005035a0194455402d97c60122012c007006209a400c8001004a00b40178039009a004a01cc063126500be0168001000e00641348031005600bc46c801d00b63b5a017ced70796015401786430c76045a017c3cb00aa2ff45f58523022d00b60008007003200c4012833101ce00e401586db089600b401f8001000e0064134803100c600ba01fc001000e0064018802501ce0cc401c802b0db60bdc01f806101f613cc09f8a20807f0004003801904d200c401280c100c62382017c05f118d00960198025093e335c121803f11b20cac099802f11e500fe5f18024806317fc01840398c8225ba018c90b0002006432088a703f62a3a016c0fb09e604fc25e4025805a05da010c6d3150624543dd84c08033051c05080190142001c000802104d2004c0128ed6804302840038001006209a40108038807b02241604039822a32b201aca2d0bb1008676d8071004200fc00a8d210c7e18e4134871114b61a8c1738d330bae00d4160877b1c0e045446080bb003900d66458c2f00ea0dc44a940219db601c424f8715007e2a342ec83c502da139c670870f0d4e0ba43528cd503fe149c4b187df0fca1e4c3e5802101aa02c415f84cd0b1a158c1d783a904fe0e02010c963084220343b787fb0fbe1ec43c987ed19aa269c0fb82c5132630bc54681ff01aa010401081ed04fe209c02c821f188615c2018c071006500861d280d0803f25bc01540158e160382008c071114d00262dd85bd019e1b3a003c0b9000e043400880f3064e002401a82bb086a044c08e8057025d004600080070022236409888bd17c609ba008c011000e043413482bb002a02641dd40158002001c13480150c820cb4040801314e207ec452401584de001a008c007000204c4137864104d2004c3f7806e800f02e400a8011000e001470840078022001c00a80010032127c320870f0de22c64651814312a100660028071007d004600881eb0002004442e8cd71db5004600f8011003209a200fc00709e21b6c19880ef0896312c25e815300a62aac2d5859d0186042c08e80a301520a5c6a18247008a09da00cc043000e13c4066810f06f6007c14040118022001e05c8015004200040158019000e00e401b807280430064015800100ce00845b284c5003a02fc27580b7109e0f2c02383311cba039c01e82690086025c078803102b9019e000801500422d944b5805b8796024c0a0404791b22f8c0bb40218002008401b8066804309a40108613138200de1e58950804317ec0bb4019802a006402d802a8033000400a8021010a09a402384eb016e033401b85b3003205240a588e4804300ac010818304d2004c55d806a80e709a4035c6130371016e0038eda804300ac02d802080cf09a4309805f8036004a02dc2690c26007413480131576006a010c02112d6) (q (ReplayFast.packedGroup 1 0x183c004814700160064001800f0002001400680070dda2c3400a803c801f004400c800f05ee003401580090026006400181410022001c376800f05ee) (ReplayFast.packedGroup 0 0x4d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313460 : (runProg 6 (evenMask 217) (s2313460,get4 s2313460 0) p2313460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h14 h28 h29 h33 h44 h56 h58 h59 h60 h64 h84 h94 h116
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2313460 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3810,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z887 u20 20),Z1817,Z2646⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z3979 u14 14),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u7 Z1139 7),Z2060,Z2850⟩,⟨⟨Z497,Z4071,Z497,Z497⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2276,(R u121 Z3143 121)⟩,⟨⟨(R u7 Z713 7),(R Z4158 u56 56),(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1579 u29 29),Z2427,Z3373⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3908 u29 29),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z942 u3 3) u20 20),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u37 Z2714 37)⟩,⟨⟨(R u7 Z343 7),Z4016,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1184,Z2124,Z2909⟩,⟨⟨Z535,Z4100,Z535,Z535⟩,Z1421,Z2335,Z3225⟩,⟨Z758,Z1603,Z2469,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3942,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u116 (R u84 Z1009 84) 116),(R u37 Z1911 37),Z2771⟩,⟨⟨Z436,(R Z4034 u29 29),Z436,Z436⟩,Z1232,Z2168,(R u121 Z2938 121)⟩,⟨⟨Z577,Z4120,Z577,Z577⟩,(R u94 Z1528 94),Z2368,Z3261⟩,⟨Z796,(R u101 (R u65 Z1703 65) 101),(R u57 Z2497 57),Z3550⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z3961 u14 14),(R u84 Z187 84),(R u84 Z187 84)⟩,(R Z1075 u69 69),(R u101 (R u71 Z1988 71) 101),Z2801⟩,⟨⟨Z473,(R Z4053 u29 29),Z473,Z473⟩,Z1282,Z2222,(R u121 Z3037 121)⟩,⟨⟨Z638,Z4139,Z638,Z638⟩,(R u94 Z1544 94),Z2388,(R Z3316 u124 124)⟩,⟨(R Z833 u145 145),Z1755,(R u116 Z2568 116),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3821,(R u65 Z19 65),(R u65 Z19 65)⟩,Z899,Z1831,(R u116 (R u84 Z2680 84) 116)⟩,⟨⟨(R u71 Z327 71),Z4002,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1149 7),(R u57 Z2070 57),Z2858⟩,⟨⟨Z509,(R Z4075 u56 56),Z509,Z509⟩,Z1378,(R u37 Z2287 37),Z3158⟩,⟨⟨(R u7 Z725 7),(R Z4164 u56 56),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1585,Z2435,Z3385⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3919,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z950 84),(R u101 Z1892 101),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z368 71),Z4021,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u84 Z1209 84),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2926 57)⟩,⟨⟨Z545,Z4106,Z545,Z545⟩,Z1426,Z2346,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z775,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2476,Z3488⟩⟩,⟨⟨⟨Z156,Z3947,Z156,Z156⟩,(R (R Z1049 u5 5) u29 29),(R u101 Z1933 101),Z2780⟩,⟨⟨Z450,Z4039,Z450,Z450⟩,(R u57 Z1245 57),Z2185,(R u121 Z2942 121)⟩,⟨⟨Z593,(R Z4124 u56 56),Z593,Z593⟩,(R u94 Z1532 94),Z2372,Z3293⟩,⟨Z801,Z1724,(R u121 Z2523 121),Z3610⟩⟩,⟨⟨⟨Z286,(R Z3965 u14 14),Z286,Z286⟩,Z1089,Z2011,Z2806⟩,⟨⟨Z479,(R Z4057 u29 29),Z479,Z479⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2254,(R u121 Z3041 121)⟩,⟨⟨(R Z651 u69 69),(R Z4143 u56 56),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u94 Z1548 94),Z2395,Z3321⟩,⟨(R u65 Z849 65),Z1760,(R u116 Z2583 116),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z905 84),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u116 (R u84 Z2689 84) 116)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4007,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1167 71),(R u57 Z2083 57),(R u116 Z2890 116)⟩,⟨⟨(R Z519 u3 3),Z4083,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1386,(R u101 Z2316 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z740 71),Z1590,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3412⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3926,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z997 84),(R u101 Z1899 101),(R u101 Z2742 101)⟩,⟨⟨(R u1 Z389 1),Z4025,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1217,Z2157,(R u121 Z2930 121)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z4110 u56 56),(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u84 Z1434 84),Z2356,Z3247⟩,⟨(R Z779 u14 14),(R u94 Z1634 94),Z2483,Z3501⟩⟩,⟨⟨⟨Z178,Z3951,Z178,Z178⟩,Z1060,(R u101 Z1939 101),Z2788⟩,⟨⟨Z460,Z4043,Z460,Z460⟩,(R u121 Z1268 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2977 121)⟩,⟨⟨Z597,Z4130,Z597,Z597⟩,(R u94 Z1536 94),Z2378,Z3300⟩,⟨Z805,Z1729,Z2537,Z3635⟩⟩,⟨⟨⟨Z290,(R Z3970 u14 14),Z290,Z290⟩,(R (R Z1102 u30 30) u150 150),(R Z2034 u56 56),(R Z2830 u56 56)⟩,⟨⟨Z483,(R (R Z4061 u29 29) u56 56),Z483,Z483⟩,(R u94 Z1325 94),Z2262,(R u57 Z3111 57)⟩,⟨⟨(R u94 Z692 94),Z4148,(R u94 Z692 94),(R u94 Z692 94)⟩,Z1558,Z2408,Z3325⟩,⟨Z864,Z1765,Z2613,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3898 u14 14),(R u65 Z33 65),(R u65 Z33 65)⟩,Z932,(R u116 Z1861 116),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z339 7),Z4011,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1174 71),(R u121 Z2100 121),(R u116 Z2896 116)⟩,⟨⟨Z525,Z4090,Z525,Z525⟩,Z1390,Z2325,(R u94 Z3200 94)⟩,⟨(R u71 Z748 71),Z1595,Z2463,Z3424⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3936,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u116 (R u84 Z1003 84) 116),(R u37 Z1906 37),Z2758⟩,⟨⟨(R u1 Z402 1),Z4029,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u84 Z1225 84),Z2164,(R u121 Z2934 121)⟩,⟨⟨Z573,Z4115,Z573,Z573⟩,(R u94 Z1476 94),Z2362,Z3257⟩,⟨Z790,(R u94 Z1647 94),Z2487,Z3519⟩⟩,⟨⟨⟨Z182,Z3955,Z182,Z182⟩,(R Z1070 u69 69),(R u37 (R u7 Z1962 7) 37),Z2794⟩,⟨⟨Z467,Z4048,Z467,Z467⟩,(R u121 Z1276 121),Z2218,(R u121 Z2981 121)⟩,⟨⟨Z628,Z4134,Z628,Z628⟩,(R u94 Z1540 94),Z2382,Z3310⟩,⟨(R u1 Z821 1),(R Z1737 u33 33),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3651⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z3974 u14 14),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1125,Z2054,Z2837⟩,⟨⟨Z487,Z4067,Z487,Z487⟩,Z1352,(R Z2272 u124 124),(R u121 Z3136 121)⟩,⟨⟨(R u94 Z697 94),Z4153,(R u94 Z697 94),(R u94 Z697 94)⟩,Z1563,Z2414,Z3352⟩,⟨Z881,(R (R Z1791 u3 3) u33 33),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3816,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z891 84),Z1818,(R u116 Z2674 116)⟩,⟨⟨(R u71 Z319 71),Z3999,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1143 7),Z2061,Z2853⟩,⟨⟨Z499,Z4072,Z499,Z499⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2278 37),(R u121 Z3144 121)⟩,⟨⟨(R u7 Z714 7),Z4160,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1580,Z2430,Z3375⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3910,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z944 84),(R u101 Z1889 101),(R u37 Z2716 37)⟩,⟨⟨(R u7 Z344 7),Z4017,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1196,Z2126,(R u57 Z2923 57)⟩,⟨⟨Z538,Z4102,Z538,Z538⟩,(R u84 Z1422 84),Z2340,Z3226⟩,⟨Z764,Z1606,Z2472,Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3943,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u116 (R u84 Z1012 84) 116),(R u37 Z1913 37),Z2772⟩,⟨⟨Z440,Z4035,Z440,Z440⟩,Z1235,Z2169,(R u121 Z2939 121)⟩,⟨⟨Z578,Z4121,Z578,Z578⟩,(R u94 Z1529 94),Z2369,Z3262⟩,⟨Z797,(R u101 (R u65 Z1704 65) 101),(R u57 Z2499 57),Z3551⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R Z3962 u14 14),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1076,(R u101 (R u71 Z1997 71) 101),Z2803⟩,⟨⟨Z476,(R Z4054 u29 29),Z476,Z476⟩,Z1288,Z2250,(R u121 Z3038 121)⟩,⟨⟨Z641,Z4140,Z641,Z641⟩,(R u94 Z1545 94),Z2389,Z3317⟩,⟨(R u65 Z843 65),Z1756,Z2573,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z901 84),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u116 (R u84 Z2683 84) 116)⟩,⟨⟨(R u71 Z328 71),Z4004,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1158 71),(R u57 Z2074 57),(R u116 Z2886 116)⟩,⟨⟨Z512,Z4077,Z512,Z512⟩,Z1381,(R u37 Z2290 37),Z3166⟩,⟨⟨(R u71 Z733 71),Z4167,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1586,Z2437,Z3386⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3920,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z952 84),(R u101 Z1895 101),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z369 71),Z4022,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1212,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨⟨Z546,Z4107,Z546,Z546⟩,(R u84 Z1428 84),(R Z2351 u14 14),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z776,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2477,Z3491⟩⟩,⟨⟨⟨Z159,Z3948,Z159,Z159⟩,Z1050,(R u101 Z1936 101),Z2781⟩,⟨⟨Z454,Z4040,Z454,Z454⟩,(R u57 Z1250 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2943 121)⟩,⟨⟨Z594,(R Z4125 u56 56),Z594,Z594⟩,(R u94 Z1533 94),Z2373,Z3294⟩,⟨Z802,Z1726,(R u121 Z2525 121),Z3612⟩⟩,⟨⟨⟨Z287,(R Z3967 u14 14),Z287,Z287⟩,(R (R Z1097 u30 30) u150 150),Z2022,Z2817⟩,⟨⟨Z480,(R Z4058 u29 29),Z480,Z480⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2256,Z3105⟩,⟨⟨(R u94 Z681 94),Z4145,(R u94 Z681 94),(R u94 Z681 94)⟩,(R u94 Z1550 94),Z2401,Z3322⟩,⟨(R u65 Z853 65),Z1761,Z2592,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z906 84),Z1845,(R u116 (R u84 Z2692 84) 116)⟩,⟨⟨Z334,Z4008,Z334,Z334⟩,(R u71 Z1169 71),(R Z2086 u33 33),(R u116 Z2891 116)⟩,⟨⟨Z520,Z4084,Z520,Z520⟩,Z1387,(R u101 Z2317 101),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u71 Z742 71),Z1591,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3415⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3928,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z999 84),(R u101 Z1901 101),(R u101 Z2745 101)⟩,⟨⟨(R u1 Z395 1),Z4026,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u84 Z1220 84),Z2158,(R u121 Z2931 121)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4112,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u84 Z1437 84),Z2358,Z3251⟩,⟨(R Z780 u14 14),(R u94 Z1635 94),Z2484,Z3503⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3952,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1062,(R u101 Z1940 101),Z2790⟩,⟨⟨(R Z461 u14 14),Z4044,(R Z461 u14 14),(R Z461 u14 14)⟩,(R u121 Z1270 121),Z2201,(R u121 Z2978 121)⟩,⟨⟨Z598,Z4131,Z598,Z598⟩,(R u94 Z1537 94),Z2379,Z3304⟩,⟨Z808,Z1732,Z2541,Z3641⟩⟩,⟨⟨⟨Z291,(R Z3971 u14 14),Z291,Z291⟩,(R u94 Z1104 94),(R Z2035 u56 56),Z2833⟩,⟨⟨Z484,(R Z4063 u29 29),Z484,Z484⟩,(R u94 Z1326 94),Z2264,(R u57 Z3116 57)⟩,⟨⟨(R u94 Z694 94),(R Z4149 u56 56),(R u94 Z694 94),(R u94 Z694 94)⟩,Z1559,Z2409,Z3327⟩,⟨Z869,Z1773,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3743⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3902,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z935,Z1866,(R u37 Z2706 37)⟩,⟨⟨(R u7 Z340 7),Z4012,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1175 71),(R u121 Z2102 121),(R u116 Z2897 116)⟩,⟨⟨Z526,Z4092,Z526,Z526⟩,Z1391,Z2329,(R u94 Z3204 94)⟩,⟨(R u71 Z749 71),Z1597,Z2464,Z3425⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3938,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z1004 84),(R u37 Z1907 37),Z2760⟩,⟨⟨(R Z410 u137 137),(R Z4030 u56 56),(R Z410 u137 137),(R Z410 u137 137)⟩,(R u84 Z1226 84),Z2165,(R u121 Z2935 121)⟩,⟨⟨Z574,Z4116,Z574,Z574⟩,(R u94 Z1479 94),Z2365,Z3258⟩,⟨Z791,Z1657,Z2488,Z3545⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z3956 u56 56),(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z1072 u69 69),(R u37 (R u7 Z1971 7) 37),Z2795⟩,⟨⟨Z469,Z4049,Z469,Z469⟩,(R u121 Z1277 121),Z2219,(R u121 Z2982 121)⟩,⟨⟨Z631,Z4135,Z631,Z631⟩,(R u94 Z1541 94),Z2383,(R Z3311 u124 124)⟩,⟨(R u1 Z823 1),Z1749,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3661⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z3975 u14 14),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1129,Z2055,Z2841⟩,⟨⟨Z491,Z4068,Z491,Z491⟩,Z1353,(R Z2273 u124 124),(R u121 Z3137 121)⟩,⟨⟨(R u94 Z698 94),(R Z4154 u56 56),(R u94 Z698 94),(R u94 Z698 94)⟩,Z1571,Z2415,Z3353⟩,⟨Z882,Z1799,(R (R Z2620 u59 59) u179 179),Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3818,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z892 84),Z1819,(R u116 (R u84 Z2677 84) 116)⟩,⟨⟨(R u71 Z320 71),Z4000,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1146 7),Z2064,Z2855⟩,⟨⟨Z500,Z4073,Z500,Z500⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2281 37),(R u121 Z3149 121)⟩,⟨⟨(R u7 Z722 7),Z4161,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1583,Z2432,Z3382⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3914,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z945 84),(R u101 Z1890 101),(R Z2722 u181 181)⟩,⟨⟨(R Z360 u136 136),(R Z4018 u29 29),(R Z360 u136 136),(R Z360 u136 136)⟩,(R (R Z1205 u20 20) u56 56),Z2135,(R u57 Z2924 57)⟩,⟨⟨Z540,Z4104,Z540,Z540⟩,Z1423,Z2341,Z3227⟩,⟨Z765,Z1614,Z2474,Z3471⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3944 u29 29),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u116 (R u84 Z1014 84) 116),(R u37 Z1915 37),Z2773⟩,⟨⟨Z443,Z4037,Z443,Z443⟩,(R u57 Z1239 57),Z2170,(R u121 Z2940 121)⟩,⟨⟨Z579,Z4122,Z579,Z579⟩,(R u94 Z1530 94),Z2370,Z3263⟩,⟨Z799,Z1712,(R u57 Z2503 57),Z3608⟩⟩,⟨⟨⟨Z284,(R Z3963 u14 14),Z284,Z284⟩,Z1077,(R u101 (R u71 Z1999 71) 101),Z2804⟩,⟨⟨Z477,(R Z4055 u29 29),Z477,Z477⟩,Z1296,Z2251,(R u121 Z3039 121)⟩,⟨⟨(R Z647 u69 69),Z4141,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u94 Z1546 94),Z2392,Z3318⟩,⟨(R u65 Z845 65),Z1758,Z2577,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z902 84),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u116 Z2685 116)⟩,⟨⟨(R u71 Z330 71),Z4005,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1163 71),(R u57 Z2076 57),Z2887⟩,⟨⟨(R Z514 u3 3),Z4078,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1384,(R u101 Z2304 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z736 71),Z1588,Z2439,Z3388⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3922,(R u65 Z63 65),(R u65 Z63 65)⟩,Z958,(R u101 Z1896 101),(R u101 Z2738 101)⟩,⟨⟨Z386,Z4023,Z386,Z386⟩,(R u84 Z1213 84),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨⟨Z547,Z4108,Z547,Z547⟩,(R u84 Z1431 84),(R Z2353 u14 14),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z777,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2479,Z3495⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3949,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,Z1054,(R u101 Z1937 101),Z2783⟩,⟨⟨Z455,Z4041,Z455,Z455⟩,(R u57 Z1251 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2944 121)⟩,⟨⟨Z595,Z4128,Z595,Z595⟩,(R u94 Z1534 94),Z2374,Z3298⟩,⟨Z803,Z1727,(R u121 Z2529 121),Z3613⟩⟩,⟨⟨⟨Z288,(R Z3968 u14 14),Z288,Z288⟩,(R (R Z1098 u30 30) u150 150),Z2026,Z2824⟩,⟨⟨Z481,(R Z4059 u29 29),Z481,Z481⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2258,(R u57 Z3106 57)⟩,⟨⟨(R u94 Z688 94),Z4146,(R u94 Z688 94),(R u94 Z688 94)⟩,(R u94 Z1551 94),Z2404,Z3323⟩,⟨(R u65 Z856 65),Z1762,Z2594,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,Z917,(R u116 Z1856 116),(R (R u116 Z2694 116) u124 124)⟩,⟨⟨(R u7 Z336 7),Z4009,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1171 71),(R u121 Z2093 121),(R u116 Z2892 116)⟩,⟨⟨Z522,Z4086,Z522,Z522⟩,Z1388,(R u101 Z2320 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z745 71),Z1592,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3417⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3930,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u116 (R u84 Z1000 84) 116),(R u101 (R Z1904 u69 69) 101),Z2748⟩,⟨⟨(R u1 Z396 1),Z4027,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u84 Z1221 84),Z2159,(R u121 Z2932 121)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4113,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u94 Z1474 94),Z2359,Z3254⟩,⟨Z785,(R u94 Z1636 94),Z2485,Z3505⟩⟩,⟨⟨⟨Z180,Z3953,Z180,Z180⟩,Z1064,Z1957,Z2791⟩,⟨⟨(R Z462 u14 14),Z4045,(R Z462 u14 14),(R Z462 u14 14)⟩,(R u121 Z1271 121),Z2203,(R u121 Z2979 121)⟩,⟨⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z4132,(R (R (R Z623 u5 5) u14 14) u29 29),(R (R (R Z623 u5 5) u14 14) u29 29)⟩,(R u94 Z1538 94),Z2380,Z3305⟩,⟨Z811,(R Z1734 u33 33),Z2548,Z3644⟩⟩,⟨⟨⟨Z293,(R Z3972 u14 14),Z293,Z293⟩,(R u94 Z1119 94),Z2048,Z2834⟩,⟨⟨Z485,(R Z4064 u29 29),Z485,Z485⟩,Z1338,Z2267,(R u57 Z3117 57)⟩,⟨⟨(R u94 Z695 94),Z4151,(R u94 Z695 94),(R u94 Z695 94)⟩,Z1560,Z2411,Z3328⟩,⟨Z871,(R (R Z1787 u3 3) u33 33),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3745⟩⟩⟩,⟨⟨⟨⟨Z35,Z3904,Z35,Z35⟩,(R (R Z938 u3 3) u20 20),(R u37 Z1875 37),(R u37 Z2710 37)⟩,⟨⟨(R u7 Z341 7),(R Z4013 u56 56),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1177,(R u121 Z2106 121),(R u116 Z2902 116)⟩,⟨⟨Z529,Z4094,Z529,Z529⟩,Z1392,Z2330,Z3205⟩,⟨(R u71 Z751 71),Z1598,Z2465,Z3427⟩⟩,⟨⟨⟨Z87,(R Z3939 u14 14),Z87,Z87⟩,(R u116 (R u84 Z1005 84) 116),(R u37 Z1908 37),Z2762⟩,⟨⟨(R u65 Z415 65),Z4032,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u84 Z1227 84),Z2166,(R u121 Z2936 121)⟩,⟨⟨Z575,Z4118,Z575,Z575⟩,Z1499,Z2366,Z3259⟩,⟨Z794,(R u101 (R u65 Z1692 65) 101),(R u57 Z2490 57),Z3547⟩⟩,⟨⟨⟨Z185,Z3958,Z185,Z185⟩,(R Z1073 u69 69),(R u37 (R u7 Z1973 7) 37),Z2796⟩,⟨⟨Z470,(R Z4050 u29 29),Z470,Z470⟩,(R u121 Z1279 121),Z2220,(R Z2998 u124 124)⟩,⟨⟨Z635,(R Z4136 u56 56),Z635,Z635⟩,(R u94 Z1542 94),Z2385,(R Z3312 u124 124)⟩,⟨(R u1 Z825 1),Z1752,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3663⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z3976 u14 14) u56 56),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1135 7),Z2056,Z2843⟩,⟨⟨Z493,Z4069,Z493,Z493⟩,Z1355,(R Z2274 u124 124),(R u121 Z3138 121)⟩,⟨⟨Z700,Z4156,Z700,Z700⟩,Z1572,Z2418,Z3359⟩,⟨Z883,Z1813,(R u116 Z2626 116),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3820,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u84 Z894 84),Z1822,(R u116 Z2679 116)⟩,⟨⟨(R u71 Z321 71),(R Z4001 u29 29),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1148 7),(R u57 Z2067 57),Z2856⟩,⟨⟨Z503,Z4074,Z503,Z503⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2284 37),(R u121 Z3150 121)⟩,⟨⟨(R u7 Z723 7),(R Z4163 u56 56),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1584,Z2434,Z3384⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3916,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z948 84),(R u101 Z1891 101),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z365 71),Z4019,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1206 u56 56),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2925 57)⟩,⟨⟨Z541,Z4105,Z541,Z541⟩,(R u84 Z1425 84),Z2343,Z3231⟩,⟨Z768,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2475,Z3472⟩⟩,⟨⟨⟨Z141,Z3945,Z141,Z141⟩,(R u84 Z1017 84),(R u101 Z1932 101),(R Z2776 u56 56)⟩,⟨⟨Z444,Z4038,Z444,Z444⟩,(R u57 Z1244 57),Z2183,(R u121 Z2941 121)⟩,⟨⟨Z581,Z4123,Z581,Z581⟩,(R u94 Z1531 94),Z2371,Z3292⟩,⟨Z800,Z1723,(R u121 Z2519 121),Z3609⟩⟩,⟨⟨⟨Z285,(R (R Z3964 u14 14) u29 29),Z285,Z285⟩,Z1080,(R u101 (R u71 Z2000 71) 101),Z2805⟩,⟨⟨Z478,(R Z4056 u29 29),Z478,Z478⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2253,(R u121 Z3040 121)⟩,⟨⟨(R Z649 u69 69),Z4142,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u94 Z1547 94),Z2394,Z3319⟩,⟨(R u65 Z847 65),Z1759,(R u116 Z2578 116),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z904 84),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u116 (R u84 Z2686 84) 116)⟩,⟨⟨(R u71 Z332 71),Z4006,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1165 71),(R u57 Z2080 57),Z2888⟩,⟨⟨(R Z515 u3 3),Z4080,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1385,(R u101 Z2313 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z739 71),Z1589,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3390⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3924,(R u65 Z65 65),(R u65 Z65 65)⟩,Z969,(R u101 Z1898 101),(R u101 Z2740 101)⟩,⟨⟨Z387,Z4024,Z387,Z387⟩,(R u84 Z1215 84),Z2154,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z557,Z4109,Z557,Z557⟩,Z1432,(R Z2354 u14 14),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z778,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2482,Z3500⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3950,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,Z1058,(R u101 Z1938 101),Z2784⟩,⟨⟨Z456,Z4042,Z456,Z456⟩,(R u121 Z1265 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2945 121)⟩,⟨⟨Z596,Z4129,Z596,Z596⟩,(R u94 Z1535 94),Z2375,Z3299⟩,⟨Z804,Z1728,(R u121 Z2532 121),Z3632⟩⟩,⟨⟨⟨Z289,(R Z3969 u14 14),Z289,Z289⟩,(R (R Z1100 u30 30) u150 150),Z2029,(R Z2829 u56 56)⟩,⟨⟨Z482,(R Z4060 u29 29),Z482,Z482⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2260,(R u57 Z3110 57)⟩,⟨⟨(R u94 Z690 94),Z4147,(R u94 Z690 94),(R u94 Z690 94)⟩,Z1553,Z2406,Z3324⟩,⟨Z859,Z1763,Z2606,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3896,(R u65 Z32 65),(R u65 Z32 65)⟩,Z928,(R u116 Z1858 116),Z2700⟩,⟨⟨(R u7 Z338 7),Z4010,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1172 71),(R u121 Z2096 121),Z2893⟩,⟨⟨Z523,Z4088,Z523,Z523⟩,Z1389,(R u101 Z2322 101),(R u94 Z3199 94)⟩,⟨(R u71 Z746 71),Z1594,Z2462,Z3420⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3932 u56 56),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z1002 84),Z1905,Z2753⟩,⟨⟨(R u1 Z401 1),Z4028,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1224,Z2161,(R u121 Z2933 121)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4114,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u94 Z1475 94),Z2361,Z3255⟩,⟨Z788,Z1641,Z2486,Z3506⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3954,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1067,Z1958,Z2793⟩,⟨⟨(R Z465 u14 14),(R Z4046 u56 56),(R Z465 u14 14),(R Z465 u14 14)⟩,(R u121 Z1274 121),Z2217,(R u121 Z2980 121)⟩,⟨⟨Z626,Z4133,Z626,Z626⟩,(R u94 Z1539 94),Z2381,Z3306⟩,⟨(R u1 Z814 1),(R Z1735 u33 33),Z2560,Z3645⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z3973 u14 14),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u94 Z1120 94),Z2051,Z2836⟩,⟨⟨Z486,Z4066,Z486,Z486⟩,Z1341,(R Z2270 u124 124),(R u121 Z3132 121)⟩,⟨⟨Z696,Z4152,Z696,Z696⟩,Z1562,Z2412,Z3351⟩,⟨Z873,(R (R Z1788 u3 3) u33 33),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3906,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z940 u3 3) u20 20),(R u37 Z1885 37),(R u37 Z2712 37)⟩,⟨⟨(R u7 Z342 7),Z4015,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1182,Z2117,(R u116 Z2903 116)⟩,⟨⟨Z531,(R Z4096 u56 56),Z531,Z531⟩,Z1393,Z2332,Z3211⟩,⟨Z754,Z1600,Z2466,Z3430⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3941,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u116 (R u84 Z1006 84) 116),(R u37 Z1910 37),Z2770⟩,⟨⟨(R u65 Z424 65),Z4033,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1228,Z2167,(R u121 Z2937 121)⟩,⟨⟨Z576,Z4119,Z576,Z576⟩,(R u94 Z1527 94),Z2367,Z3260⟩,⟨Z795,(R u101 (R u65 Z1698 65) 101),(R u57 Z2493 57),Z3548⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3959,(R u84 Z186 84),(R u84 Z186 84)⟩,(R Z1074 u69 69),(R u37 (R u7 Z1974 7) 37),Z2799⟩,⟨⟨Z472,(R Z4052 u29 29),Z472,Z472⟩,(R u121 Z1280 121),Z2221,(R u121 Z3036 121)⟩,⟨⟨Z637,Z4138,Z637,Z637⟩,(R u94 Z1543 94),Z2386,(R Z3313 u124 124)⟩,⟨(R u1 Z828 1),Z1753,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3665⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z3978 u14 14),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1137 7),Z2057,Z2847⟩,⟨⟨Z496,Z4070,Z496,Z496⟩,Z1358,(R Z2275 u124 124),(R u121 Z3142 121)⟩,⟨⟨(R u7 Z710 7),Z4157,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1577 u29 29),Z2420,Z3372⟩,⟨Z884,Z1814,(R u116 Z2630 116),Z3757⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313460 ok2313460)
