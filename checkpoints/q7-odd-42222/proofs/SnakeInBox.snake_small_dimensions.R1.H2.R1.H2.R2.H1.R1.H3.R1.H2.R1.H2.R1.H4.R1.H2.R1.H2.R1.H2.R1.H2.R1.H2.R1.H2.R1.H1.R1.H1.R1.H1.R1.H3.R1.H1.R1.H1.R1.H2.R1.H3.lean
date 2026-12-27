import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14228676692) (lf 155653) (lf 155653)) (lf 792726454291169416) (lf 53331750395977) (lf 16712007896)) (node (node (lf 9731940489) (lf 138553901154406) (lf 9731940489) (lf 9731940489)) (lf 106114751783081) (lf 136903762043033) (lf 3178821)) (node (lf 7896026202252887867526) (lf 8389140525) (lf 123709823844512) (lf 917511)) (node (lf 123705863954585) (lf 125908377215173) (lf 8255299691) (lf 105565196386356))) (node (node (node (lf 319495) (lf 116561655005256) (lf 319495) (lf 319495)) (lf 7315234853) (lf 6107603027) (lf 2072812)) (node (lf 10403111059) (lf 12148170899) (lf 1794139) (lf 3244369)) (node (lf 88520954912905) (lf 106115691405487) (lf 55531914428452) (lf 10201194520)) (node (lf 1351717) (lf 40136939708425) (lf 68726792429613) (lf 105565330604086))) (node (node (node (lf 79791760605864921497911300) (lf 16643981391) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4228243495) (lf 46734747664404) (lf 3260675)) (node (lf 46730922074117) (lf 279253416822489110) (lf 68725987057749) (lf 3187075)) (node (lf 6241394715) (lf 4362592305) (lf 56631493189671) (lf 13087604776)) (node (lf 88255274414894044026257412) (lf 647245) (lf 139654017433774) (lf 12482797626))) (node (node (node (lf 1187975) (lf 126458199326806) (lf 1187975) (lf 1187975)) (lf 62125695688749) (lf 119311441748119) (lf 3227927)) (node (lf 47830836387863) (lf 104466155454618) (lf 1135030266232520916) (lf 1597447)) (node (lf 1318945) (lf 1630403) (lf 1071984270166769830) (lf 11543273516)) (node (lf 100617059377319) (lf 14832771277) (lf 1007667) (lf 109964048269376)))) (node (node (node (node (lf 1597587) (lf 15033983072) (lf 1597587) (lf 1597587)) (lf 1044931881915957384) (lf 53331750363153) (lf 16712007896)) (node (node (lf 11879456905) (lf 2080880) (lf 11879456905) (lf 11879456905)) (lf 106114751733905) (lf 136903762026697) (lf 3211591)) (node (lf 18143619768341) (lf 1024053) (lf 6913040483) (lf 16912539772)) (node (lf 123708011454617) (lf 1026937276964839618) (lf 62129722712165) (lf 12080242740))) (node (node (node (lf 1368199) (lf 126457259802696) (lf 1368199) (lf 1368199)) (lf 130303739125901) (lf 14430150867) (lf 16980476124)) (node (lf 14161240211) (lf 837769598330101906) (lf 14832853203) (lf 3244383)) (node (lf 972865490711134356) (lf 106115691372703) (lf 130307497681093) (lf 125354526933016)) (node (lf 55528357404707) (lf 40136872591368) (lf 139104127590573) (lf 12214460470))) (node (node (node (lf 110512261243017) (lf 2080847) (lf 110512261243017) (lf 110512261243017)) (lf 11879702695) (lf 121510599237781) (lf 3350935)) (node (lf 46732801122309) (lf 531458844581478422) (lf 8389402717) (lf 11274616839)) (node (lf 414348759649124364) (lf 35738289045536) (lf 531481387455791142) (lf 116559507521576)) (node (lf 125906229502117) (lf 12175328519692063703106) (lf 62129722499121) (lf 13893058618))) (node (node (node (lf 1433735) (lf 17047404630) (lf 1433735) (lf 1433735)) (lf 26941055115281) (lf 972895731106496662) (lf 3227941)) (node (lf 47832447049751) (lf 532539) (lf 53332690034719) (lf 647175)) (node (lf 53328528793625) (lf 46734412161093) (lf 128108608659625) (lf 13892943916)) (node (lf 819750800968704134) (lf 13758931085) (lf 549504032302579762) (lf 117660629778496)))) (node (node (node (node (lf 4630585349) (lf 1597552) (lf 4630585349) (lf 4630585349)) (lf 10994520702001000833058) (lf 101553901283135817486237712) (lf 8389615675)) (node (lf 7674638256168252833928) (lf 3959857203) (lf 123709622395033) (lf 3162443)) (node (lf 17593863946260) (lf 35738356244535) (lf 6913024035) (lf 94568200896536)) (node (lf 1008911880453079192) (lf 98531217785703672605851654) (lf 59930565189677) (lf 123157382692916))) (node (node (node (lf 40133852209157) (lf 17047289928) (lf 40133852209157) (lf 40133852209157)) (lf 1062946280693907596) (lf 14430134419) (lf 17114710206)) (node (lf 29138736029715) (lf 99517816152213) (lf 1810525) (lf 3195245)) (node (lf 3959644179) (lf 105015911309487) (lf 130307497435301) (lf 138548666662936)) (node (lf 55528357437477) (lf 110514274869385) (lf 138554371571884) (lf 123157516910646))) (node (node (node (lf 3020005381) (lf 125358553464916) (lf 3020005381) (lf 3020005381)) (lf 12819226795) (lf 972894631594852500) (lf 3326217)) (node (lf 117110136316053) (lf 100617260679318) (lf 123709890978005) (lf 12080021511)) (node (lf 4228112407) (lf 106115624206496) (lf 131407277777095) (lf 11275206696)) (node (lf 30239321546787) (lf 119860593524930) (lf 508967238280806448) (lf 125356808634426))) (node (node (node (lf 1187857) (lf 136354475212896) (lf 1187857) (lf 1187857)) (lf 35737416572945) (lf 119311441764553) (lf 3309867)) (node (lf 100615582834835) (lf 8389091381) (lf 53332689952801) (lf 14228185172)) (node (lf 6509830169) (lf 55530236715013) (lf 136904835899593) (lf 125355869110316)) (node (lf 26940786663461) (lf 663631) (lf 15168323762) (lf 12885819456)))) (node (node (node (node (lf 2508919334607006007301) (lf 16913031292) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 12483674283) (lf 941365585509941392) (lf 68727732019293)) (node (lf 10134659219) (lf 3691405347) (lf 8265118743802991411352) (lf 3293515)) (node (lf 88520954929301) (lf 34638576148511) (lf 59930162520133) (lf 105563317338136)) (node (lf 3422855203) (lf 8486430125394151096454) (lf 68727060930637) (lf 136351522422836))) (node (node (node (lf 40134926016521) (lf 15033172047) (lf 40134926016521) (lf 40134926016521)) (lf 3288719399) (lf 46734814781461) (lf 3195139)) (node (lf 1677893637) (lf 99517749035156) (lf 68725718605909) (lf 3285391)) (node (lf 120409073901723) (lf 140200551833759) (lf 1044961022799544484) (lf 100066832859176)) (node (lf 55528894341157) (lf 8560226109437932765320) (lf 62129856897071) (lf 136351656640566))) (node (node (node (lf 647185) (lf 138552693194836) (lf 647185) (lf 647185)) (lf 16040583343) (lf 531476438915366982) (lf 3260687)) (node (lf 1237015) (lf 4228341803) (lf 139103322218709) (lf 12482723847)) (node (lf 10805829783) (lf 581699) (lf 131407143297191) (lf 98967589650476)) (node (lf 56628540137507) (lf 7315529805) (lf 974931) (lf 138550948364346))) (node (node (node (lf 5435957257) (lf 136354743648356) (lf 5435957257) (lf 5435957257)) (lf 91880723694654925561987088) (lf 136904298930391) (lf 3211583)) (node (lf 118209782161559) (lf 4362510381) (lf 53332622835744) (lf 15033491552)) (node (lf 53328528744465) (lf 97926681079912863791333380) (lf 1117020816129425608) (lf 138550008840236)) (node (lf 26391030841352) (lf 1712335) (lf 7986798679) (lf 13423370312))))) (node (node (node (node (node (lf 286725) (lf 14362001475) (lf 286725) (lf 286725)) (lf 1044931881915957412) (lf 62127843418185) (lf 2040040)) (node (node (lf 10805715085) (lf 17047535718) (lf 10805715085) (lf 10805715085)) (lf 106114751766697) (lf 123709622493385) (lf 3195205)) (node (lf 7896026205551489900678) (lf 1024065) (lf 123709823778976) (lf 1106032)) (node (lf 123708011454623) (lf 125908377247941) (lf 7449960491) (lf 12080144436))) (node (node (node (lf 581639) (lf 117661166649416) (lf 581639) (lf 581639)) (lf 97318390292645) (lf 5704933395) (lf 2072796)) (node (lf 12013723795) (lf 12550856883) (lf 6376104027) (lf 3342673)) (node (lf 119307817394325) (lf 106115691405471) (lf 59380406452260) (lf 116558433779736)) (node (lf 24741763391523) (lf 44535120453641) (lf 110016382146554406048989228) (lf 12214362166))) (node (node (node (lf 92919001391241) (lf 16644694136) (lf 92919001391241) (lf 92919001391241)) (lf 7449468967) (lf 414377900465750036) (lf 3285391)) (node (lf 46732801155093) (lf 531458844581576742) (lf 6510321749) (lf 3219847)) (node (lf 270357) (lf 4362592289) (lf 61029808136231) (lf 109962437656616)) (node (lf 99517413531813) (lf 745551) (lf 62129856946257) (lf 13087752250))) (node (node (node (lf 1302673) (lf 14362214486) (lf 1302673) (lf 1302673)) (lf 62125695688745) (lf 119311441649815) (lf 3277079)) (node (lf 47832447000599) (lf 102816283967642) (lf 1135030266232520908) (lf 1105987)) (node (lf 2214846489) (lf 1728707) (lf 1071983720075411622) (lf 13087637548)) (node (lf 127005338443943) (lf 15906513101) (lf 811091) (lf 12885549120)))) (node (node (node (node (lf 13020315782) (lf 15301640259) (lf 13020315782) (lf 13020315782)) (lf 1044931881915941000) (lf 62127843385361) (lf 16712007896)) (node (node (lf 14026940553) (lf 138555109113976) (lf 14026940553) (lf 14026940553)) (lf 797232803100295312) (lf 119311307448473) (lf 3227975)) (node (lf 13745439023113) (lf 1024045) (lf 7181475939) (lf 2080775)) (node (lf 123708011454609) (lf 1630279) (lf 68727060930667) (lf 13893009460))) (node (node (node (lf 1630343) (lf 13422690376) (lf 1630343) (lf 1630343)) (lf 130304007577765) (lf 14698586323) (lf 2089198)) (node (lf 7748434236364146507923) (lf 1482805) (lf 14832853147) (lf 3277151)) (node (lf 972861642219094152) (lf 140200686117047) (lf 130307766132933) (lf 126454038577176)) (node (lf 55528894275619) (lf 43985364631560) (lf 130307497500845) (lf 13893025846))) (node (node (node (lf 756688309946753158) (lf 2080975) (lf 756688309946753158) (lf 756688309946753158)) (lf 12819243183) (lf 121510330671253) (lf 3178761)) (node (lf 99516071190675) (lf 855784546461073558) (lf 68725718556749) (lf 11275395112)) (node (lf 2214846487) (lf 12953567408) (lf 531485236082032678) (lf 117659019165736)) (node (lf 98967590600869) (lf 1679555) (lf 62129789829200) (lf 116560715481146))) (node (node (node (lf 1433759) (lf 125359358771296) (lf 1433759) (lf 1433759)) (lf 62125695672361) (lf 118761685827734) (lf 3309863)) (node (lf 84023517438318590189256710) (lf 8389140539) (lf 53332690001951) (lf 1105999)) (node (lf 53330676293663) (lf 55530505183301) (lf 136904835915977) (lf 116559775957036)) (node (lf 1035923583082487942) (lf 15906611405) (lf 1859795) (lf 123158187999296)))) (node (node (node (node (lf 2483200005) (lf 16643981379) (lf 2483200005) (lf 2483200005)) (lf 10994736881380318609451) (lf 123709085556937) (lf 8255266875)) (node (lf 1204243) (lf 3557187619) (lf 136904298930329) (lf 3195211)) (node (lf 13745371906056) (lf 35738356211759) (lf 15504023779) (lf 98966247473176)) (node (lf 1008911880453079184) (lf 98531217821735768159698950) (lf 68727060930661) (lf 125356405981236))) (node (node (node (lf 40134925950981) (lf 14227767375) (lf 40134925950981) (lf 40134925950981)) (lf 1062944631225090188) (lf 14698569875) (lf 17114710206)) (node (lf 46730922074131) (lf 12148162724) (lf 53332555817045) (lf 3342701)) (node (lf 6107389979) (lf 140200551866551) (lf 1062977070778040516) (lf 17046896664)) (node (lf 29139809902597) (lf 128107668906183) (lf 1957999) (lf 125356540198966))) (node (node (node (lf 112711552868493) (lf 126458065109076) (lf 112711552868493) (lf 112711552868493)) (lf 16040452267) (lf 990909030104334484) (lf 3162383)) (node (lf 98966248267922) (lf 104465886920854) (lf 139103322218715) (lf 12080701492)) (node (lf 6375596055) (lf 12953452704) (lf 131407277777063) (lf 136350717116456)) (node (lf 56627600613411) (lf 1679437) (lf 62129789599792) (lf 126456320278586))) (node (node (node (lf 1140957193) (lf 138553498501216) (lf 1140957193) (lf 1140957193)) (lf 62126769446953) (lf 136903762043093) (lf 3178801)) (node (lf 118207768879251) (lf 483373) (lf 53332622934096) (lf 14362001415)) (node (lf 6509830161) (lf 55531042086981) (lf 136904835899561) (lf 126455380754476)) (node (lf 26940786647049) (lf 647239) (lf 8121147495) (lf 136352327729216)))) (node (node (node (node (lf 1105927) (lf 2080835) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 1008921229322190992) (lf 8389501021)) (node (lf 10403094675) (lf 3691405331) (lf 9150593986187843240088) (lf 3342667)) (node (lf 84122774184073) (lf 11732417495893935505438) (lf 59930162274341) (lf 10201096216)) (node (lf 6644097059) (lf 8486466157489704943750) (lf 68727060930605) (lf 138550545711156))) (node (node (node (lf 40134926082057) (lf 15301640271) (lf 40134926082057) (lf 40134926082057)) (lf 4228259887) (lf 51132995510293) (lf 3219847)) (node (lf 3556974613) (lf 12148048020) (lf 6241869909) (lf 3309935)) (node (lf 120409073868947) (lf 7084410014100092207262) (lf 1062975421309026468) (lf 102265856147496)) (node (lf 55528357404677) (lf 8560262138234951729288) (lf 13503516619794991923246) (lf 138550679928886))) (node (node (node (lf 647199) (lf 17047388244) (lf 647199) (lf 647199)) (lf 8781505959783715651750) (lf 531476438915366934) (lf 3293455)) (node (lf 30238247673875) (lf 4228341787) (lf 139103322218701) (lf 12483354682)) (node (lf 12819112095) (lf 680003) (lf 1071984270166999238) (lf 100067101294636)) (node (lf 56628540203047) (lf 6241755205) (lf 974899) (lf 17047175226))) (node (node (node (lf 3288604689) (lf 138553766936676) (lf 3288604689) (lf 3288604689)) (lf 91882494649641645491191824) (lf 123709622509721) (lf 3244351)) (node (lf 118209782145171) (lf 532533) (lf 53332488618016) (lf 15301640199)) (node (lf 53330676293657) (lf 97926681115943859833552900) (lf 1049465172316979368) (lf 17047060524)) (node (lf 26391030824968) (lf 1695943) (lf 7986798647) (lf 647235))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14362894422) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560081976655523119240) (lf 62128917192781) (lf 2040024)) (node (node (lf 14026940557) (lf 16643981424) (lf 14026940557) (lf 14026940557)) (lf 97318390276241) (lf 136904298930389) (lf 3227973)) (node (lf 7896026205551422750854) (lf 434221) (lf 123709555343520) (lf 16644104312)) (node (lf 106113677861009) (lf 954875284611965122) (lf 4501501009324950700074) (lf 13087703092))) (node (node (node (lf 1122439) (lf 123158724870216) (lf 1122439) (lf 1122439)) (lf 130304007577771) (lf 6107619411) (lf 16980476124)) (node (lf 14161207443) (lf 12282388627) (lf 8255168603) (lf 3162463)) (node (lf 720660063086346376) (lf 140200686117051) (lf 130307766132963) (lf 117657945423896)) (node (lf 29139809902627) (lf 44535120437257) (lf 110016824868412175078228012) (lf 13087719478))) (node (node (node (lf 110511187435657) (lf 16912449615) (lf 110511187435657) (lf 110511187435657)) (lf 7449600047) (lf 50583239688212) (lf 3293443)) (node (lf 5704425477) (lf 531458844581576726) (lf 68725987057741) (lf 10200743943)) (node (lf 761889) (lf 35738356162593) (lf 531485236082262086) (lf 11274936360)) (node (lf 125905692598437) (lf 876623) (lf 62129856946225) (lf 109963645616186))) (node (node (node (lf 1433745) (lf 136353804124246) (lf 1433745) (lf 1433745)) (lf 62126769446959) (lf 118761685926086) (lf 3277083)) (node (lf 30238650327059) (lf 4362559541) (lf 1135030266232471756) (lf 1597575)) (node (lf 6509830175) (lf 1859779) (lf 136904835916005) (lf 109962706092076)) (node (lf 127005875314855) (lf 14832738501) (lf 811059) (lf 13893107776)))) (node (node (node (node (lf 1409359877) (lf 15302418532) (lf 1409359877) (lf 1409359877)) (lf 32438613270563) (lf 62128917192721) (lf 8389615723)) (node (node (lf 11879587985) (lf 17047683192) (lf 11879587985) (lf 11879587985)) (lf 1466419) (lf 136903762026649) (lf 3260743)) (node (lf 18143619768329) (lf 11658900736126495391788) (lf 6778806307) (lf 2080903)) (node (lf 864779649745617040) (lf 56630687899719) (lf 62129722712109) (lf 116560312827956))) (node (node (node (lf 1122313) (lf 136352864600136) (lf 1122313) (lf 1122313)) (lf 792728653582860428) (lf 14295916691) (lf 17114710206)) (node (lf 1220629) (lf 3557072917) (lf 14698569883) (lf 3318163)) (node (lf 972865490711134344) (lf 140200686117039) (lf 130307766132901) (lf 10201464856)) (node (lf 29140078370853) (lf 43985364615176) (lf 139104127393965) (lf 116560447045686))) (node (node (node (lf 900803498022609030) (lf 117661971955796) (lf 900803498022609030) (lf 900803498022609030)) (lf 16040468655) (lf 990910679573217476) (lf 3211529)) (node (lf 117108257235091) (lf 104465887019174) (lf 6241820749) (lf 11543085063)) (node (lf 4228128799) (lf 12953567392) (lf 131407277777123) (lf 123156577386536)) (node (lf 125355869667493) (lf 1794253) (lf 62129789829168) (lf 117660227125306))) (node (node (node (lf 1695903) (lf 126458870415456) (lf 1695903) (lf 1695903)) (lf 62126769446957) (lf 118211594469526) (lf 3326247)) (node (lf 84023517546408279781031942) (lf 3959857197) (lf 12913148743045081579550) (lf 1695879)) (node (lf 2214797329) (lf 55531042054213) (lf 136904835915945) (lf 117659287601196)) (node (lf 1035927981531652230) (lf 14832738445) (lf 1859763) (lf 125357211287616)))) (node (node (node (node (lf 4630683653) (lf 16644595832) (lf 4630683653) (lf 4630683653)) (lf 102816082665643) (lf 123709085524113) (lf 8255135803)) (node (lf 1543675923) (lf 3557187603) (lf 136903761928345) (lf 3244363)) (node (lf 17593863946248) (lf 35738356211743) (lf 126459139875010) (lf 100065759117336)) (node (lf 1008911880453030032) (lf 127008023060679) (lf 62129722662989) (lf 126455917625396))) (node (node (node (lf 22541666230281) (lf 14228774996) (lf 22541666230281) (lf 22541666230281)) (lf 1062946280693858444) (lf 8043744303020015894674) (lf 3162371)) (node (lf 5704425491) (lf 12148162708) (lf 68725987057755) (lf 3162479)) (node (lf 10404369013426501148690) (lf 140200551866543) (lf 1062977070778040484) (lf 94569274638376)) (node (lf 55528894308389) (lf 8560262142083443769540) (lf 62129856929895) (lf 126456051843126))) (node (node (node (lf 13691617421) (lf 14227996756) (lf 13691617421) (lf 13691617421)) (lf 12819226791) (lf 1761367) (lf 3211535)) (node (lf 116558434312338) (lf 855784546461073558) (lf 139103053766869) (lf 12214255623)) (node (lf 6375858207) (lf 1597507) (lf 131407143526599) (lf 138549740404776)) (node (lf 30239724216359) (lf 5436448837) (lf 62129655382064) (lf 12483166266))) (node (node (node (lf 2214731785) (lf 17047486560) (lf 2214731785) (lf 2214731785)) (lf 62125695639569) (lf 119311441764505) (lf 3309873)) (node (lf 100615985504407) (lf 8389091373) (lf 436900847076114464) (lf 14362402902)) (node (lf 6510092321) (lf 55531042021381) (lf 128108474212521) (lf 11543642156)) (node (lf 26391030841380) (lf 778319) (lf 8121147479) (lf 138551351017536)))) (node (node (node (node (lf 73735) (lf 2080963) (lf 73735) (lf 73735)) (lf 3288703013) (lf 1728595) (lf 68727664902236)) (node (lf 12013707411) (lf 12282405043) (lf 9150593986187843141784) (lf 3178833)) (node (lf 88520954929289) (lf 11732412989545260630046) (lf 59380406698052) (lf 13087473688)) (node (lf 3422904355) (lf 1646665) (lf 62129722466349) (lf 17047126068))) (node (node (node (lf 79790579942186610048679940) (lf 917583) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7449485359) (lf 50583239802948) (lf 3227907)) (node (lf 5704458261) (lf 1499191) (lf 8389369947) (lf 3342703)) (node (lf 102265185853586) (lf 9371806279240076607646) (lf 1062977070777794724) (lf 105564391079976)) (node (lf 55528894275589) (lf 8560262142083443769480) (lf 140203773452463) (lf 17047142454))) (node (node (node (lf 647215) (lf 123159664394326) (lf 647215) (lf 647215)) (lf 1450033) (lf 531472590289027094) (lf 3326223)) (node (lf 47830433718291) (lf 105015911276715) (lf 139103053717709) (lf 12885426183)) (node (lf 10671579287) (lf 811075) (lf 1071984270166999206) (lf 102266124582956)) (node (lf 88859811084653856798556166) (lf 7315497029) (lf 1007715) (lf 12885450816))) (node (node (node (lf 5436088337) (lf 17047519332) (lf 5436088337) (lf 5436088337)) (lf 97318524526761) (lf 136903762043081) (lf 3277119)) (node (lf 6715326495144419672198) (lf 8389140533) (lf 123709890961569) (lf 15301927012)) (node (lf 53330676293649) (lf 117111747322053) (lf 1117020816129196200) (lf 100067638165556)) (node (lf 92919941079177) (lf 1958095) (lf 7986667575) (lf 1597519))))) (node (node (node (node (node (lf 1204359) (lf 15033172035) (lf 1204359) (lf 1204359)) (lf 1044928033423917192) (lf 62128917192777) (lf 16712007896)) (node (node (lf 10805715081) (lf 16912449648) (lf 10805715081) (lf 10805715081)) (lf 106114751766673) (lf 123709622493337) (lf 3342661)) (node (lf 1253401) (lf 8389042221) (lf 1859683) (lf 16912449543)) (node (lf 123705863905425) (lf 1026932878649893058) (lf 1941613) (lf 109963242962996))) (node (node (node (lf 1237127) (lf 125357748158536) (lf 1237127) (lf 1237127)) (lf 130303739125925) (lf 5839151123) (lf 16980476124)) (node (lf 12013756563) (lf 12550824083) (lf 4501428942933745877018) (lf 3211615)) (node (lf 7969714099905612644488) (lf 106115691372719) (lf 128108474425509) (lf 123155503644696)) (node (lf 55528088969251) (lf 43985364631620) (lf 139104127590605) (lf 109963377180726))) (node (node (node (lf 110512261177481) (lf 16913129596) (lf 110512261177481) (lf 110512261177481)) (lf 11879702699) (lf 121510599237829) (lf 3326211)) (node (lf 5704687637) (lf 531454995955236886) (lf 6510321741) (lf 10201653272)) (node (lf 761877) (lf 4362477601) (lf 531485236082262054) (lf 13892911144)) (node (lf 125906229469349) (lf 876635) (lf 62129856716849) (lf 12482895930))) (node (node (node (lf 1302663) (lf 138552827412566) (lf 1302663) (lf 1302663)) (lf 35737416605737) (lf 118761685926038) (lf 3178789)) (node (lf 47832446984211) (lf 4362559533) (lf 53332690034775) (lf 13422878792)) (node (lf 35736342749209) (lf 1613893) (lf 128108608659657) (lf 11543371820)) (node (lf 127005875364007) (lf 15906480325) (lf 679987) (lf 116561118134336)))) (node (node (node (node (lf 2483101701) (lf 917571) (lf 2483101701) (lf 2483101701)) (lf 58827831877675) (lf 101553310987325458780586000) (lf 8389615707)) (node (node (lf 14027071633) (lf 17047715964) (lf 14027071633) (lf 14027071633)) (lf 3691421747) (lf 136904298930377) (lf 3342663)) (node (lf 18143619751945) (lf 1564735) (lf 7181492323) (lf 92369177608216)) (node (lf 1008894837821472912) (lf 98530627489893313900199942) (lf 68726792478821) (lf 117659824472116))) (node (node (node (lf 22541666164741) (lf 138551887888456) (lf 22541666164741) (lf 22541666164741)) (lf 1062946280693907620) (lf 14698602707) (lf 2089150)) (node (lf 1677893651) (lf 29140413874196) (lf 120960977617050) (lf 3342687)) (node (lf 972865490711117960) (lf 140200686117023) (lf 128108474179749) (lf 136349643374616)) (node (lf 24741763391493) (lf 119310502125765) (lf 130307430383788) (lf 117659958689846))) (node (node (node (lf 900812294652502150) (lf 123159530176596) (lf 900812294652502150) (lf 900812294652502150)) (lf 11745452199) (lf 990910679573217428) (lf 3227913)) (node (lf 117110136283283) (lf 104465887019158) (lf 8389369941) (lf 11543830572)) (node (lf 6375612447) (lf 106115624206496) (lf 128108608643239) (lf 125355600674856)) (node (lf 1368103) (lf 1794243) (lf 508967238280806448) (lf 123157785346106))) (node (node (node (lf 927837191354318982) (lf 15033303136) (lf 927837191354318982) (lf 927837191354318982)) (lf 62125695672337) (lf 123709622509781) (lf 3195179)) (node (lf 87421443301523) (lf 483381) (lf 1843297) (lf 14227767303)) (node (lf 4362346521) (lf 46734143692805) (lf 128108608430249) (lf 123156845821996)) (node (lf 1384489) (lf 15906480269) (lf 1728691) (lf 126456722931776)))) (node (node (node (node (lf 4630814725) (lf 16912449603) (lf 4630814725) (lf 4630814725)) (lf 11678351531) (lf 1008921229322191048) (lf 2072701)) (node (lf 3025491222364862709779) (lf 3959873587) (lf 9150593986187843240136) (lf 3260747)) (node (lf 17593863929864) (lf 34638576148527) (lf 1876069) (lf 102264782405656)) (node (lf 2617548835) (lf 7896134315035445444742) (lf 62129722662957) (lf 12080513076))) (node (node (node (lf 40133852274697) (lf 14362001487) (lf 40133852274697) (lf 40133852274697)) (lf 1433647) (lf 1744981) (lf 3187075)) (node (lf 46732801122323) (lf 99517749035156) (lf 6510321755) (lf 3211631)) (node (lf 102815008776339) (lf 140200551866527) (lf 8707908163813707907236) (lf 98967321215016)) (node (lf 55528088969221) (lf 7969930299079227113608) (lf 62129856929839) (lf 12214730806))) (node (node (node (lf 385041) (lf 136353669906516) (lf 385041) (lf 385041)) (lf 16040452263) (lf 52232641372183) (lf 3244303)) (node (lf 116560313360530) (lf 1531963) (lf 123709890928845) (lf 12214919222)) (node (lf 10805829787) (lf 565315) (lf 131407143526567) (lf 17047027752)) (node (lf 56628540153895) (lf 6241787981) (lf 974947) (lf 136351925076026))) (node (node (node (lf 3288473609) (lf 15301738596) (lf 3288473609) (lf 3288473609)) (lf 62126769446929) (lf 123709622509769) (lf 3309885)) (node (lf 118208171548823) (lf 1024059) (lf 53332622934048) (lf 15033171975)) (node (lf 35736342700049) (lf 97926090784102505085681668) (lf 136904835670185) (lf 136350985551916)) (node (lf 22542538801160) (lf 909391) (lf 8121147447) (lf 17047224384)))) (node (node (node (node (lf 188423) (lf 13422420040) (lf 188423) (lf 188423)) (lf 7315267629) (lf 5839167571) (lf 16980476124)) (node (lf 14161191059) (lf 12550840499) (lf 9150593986187708924056) (lf 3211601)) (node (lf 119307817394327) (lf 106115691405495) (lf 59380406698020) (lf 109961363914776)) (node (lf 3615787041520735256611) (lf 44535120453701) (lf 68726792429645) (lf 102266795671606))) (node (node (node (lf 79791760533807327459983364) (lf 1695856) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228243499) (lf 50583239802900) (lf 3252619)) (node (lf 29138736029701) (lf 34638307581975) (lf 53332555767885) (lf 3252619)) (node (lf 119857371898002) (lf 1581121) (lf 1892455) (lf 11274838056)) (node (lf 88255274378863047984037892) (lf 8560262142083443753096) (lf 131407076245678) (lf 105565599039546))) (node (node (node (lf 9961593105864873607174) (lf 125358687682646) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 26941189365801) (lf 531476438915268630) (lf 3211543)) (node (lf 30238650343447) (lf 104466155454634) (lf 1008927827197329612) (lf 12886007872)) (node (lf 12819095703) (lf 1614019) (lf 1044962122311188646) (lf 105564659515436)) (node (lf 88859811120685952352403462) (lf 14027432133) (lf 1007699) (lf 13087801408))) (node (node (node (lf 5436219409) (lf 136354877866086) (lf 5436219409) (lf 5436219409)) (lf 106114751783085) (lf 119311441666201) (lf 3350935)) (node (lf 7895918115861830975622) (lf 532525) (lf 123709823844560) (lf 15436144742)) (node (lf 106113677910169) (lf 125907840344261) (lf 1117020815994978472) (lf 102266661453876)) (node (lf 128104984289445) (lf 1712209) (lf 2039929) (lf 14227767363))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13da448c3810899 0x13ea449c4b709ce 0xb12263c405098e 0x13ac18a845b0bce) (w 0x16e42a3489581d2 0x38c22e489783b6 0x10f244dc5fd1133 0x1f443e5889d86da)) (q (w 0x1b04339489f8f8a 0x136430f46738ca6 0x18f435f86949143 0xcea451c0050792) (w 0xf42452c06300ca 0xb12453c4d309b6 0x11b2454c46d01b2 0x18fc31e48ab885e))) (q (q (w 0x1b0c32a463f800a 0x22b6002805f0c72 0x1812457c4330be1 0x2b415a48b1891a) (w 0x22d6214846c9167 0x22de0c1818b00dd 0x192602f86490cb9 0x34415d465d8d1e)) (q (w 0x151c2f282c69173 0x1b0432548bb8bf6 0x22f602f80410ca6 0x22fe066842d089d) (w 0x1192460c32b0c5d 0x75c2a348c38852 0x231e2c38620918b 0x1572464c2a10015)))) (q (q (q (w 0xb3a465c5130ad2 0x5d427b48cd853a 0x3c416748cf8986 0xa8406782b491a3) (w 0x2356214846891a7 0x180a303c48d0c0d 0x149c2f848d78aca 0x2366187862e8a4f)) (q (w 0xf2432a86c30d25 0x112431148db80be 0x237e239860491bb 0x81a470c5ed0a71) (w 0x2192471c575038e 0x182a472c49508fe 0x1b6c00548e78ae2 0x20d403747c38f86))) (q (q (w 0x200400548e98de2 0x23ae24a860a9003 0x189a476c1c30ee1 0xa0c10048ef8b52) (w 0x19be361866e91e3 0x23ce24580cd0255 0x23d60e285750409 0x80247bc5a90c41)) (q (w 0xad247cc2830386 0x23aa47dc2a10196 0x130c22248fd8aee 0x2406258862491ff) (w 0x1102481c49511cd 0x6240934905883e 0xeec1ef8388824f 0x10ac22743df877a))))) (q (q (q (q (w 0x2426192862e920f 0x242e18582f30fb1 0x1ba486c32505c1 0xfec1de490f8502) (w 0x56c037491187f2 0xc9c169424b8496 0xc8c037491383c2 0x245614782c28647)) (q (w 0x245e1af83610775 0xcac31649198016 0x624249812c9237 0x247e2848520923b) (w 0x106a490c28f055d 0x248e1de83bb06fa 0x82a305c4890c15 0xf7a492c2830386))) (q (q (w 0x156431949239246 0x249e1ca84688ab3 0x106a346c6b90d19 0x24441dd83bd06fe) (w 0x24ae31788749253 0x24b61f383e50c3d 0x14e2480c5871201 0x16a429a492f8a26)) (q (w 0x144c29949318392 0x24d649087389267 0x1de249bc25100dd 0x1ba49cc2f905fa) (w 0xc7c167493b83c2 0xcb4197806e927b 0x1d724a0c34d127f 0xb3a4a1c2f905ca)))) (q (q (q (w 0x12c431149458666 0xb8c0ad8936928f 0xd2a49bc15705c2 0xc8419149498502) (w 0xcd419b806e8643 0x6040ad892a8647 0xcc619882de8303 0x11b2349c6930791)) (q (w 0x161c313492b872a 0x25361c085329297 0xd4a198c2150661 0x6d443c494f8312) (w 0x107c22d49518f32 0x644031819492a7 0xe6c2b783968323 0x255620685d4832b))) (q (q (w 0x1b0c31c495784ee 0x256e284851e92b3 0x18de31b86910791 0x1a46046824d00dd) (w 0x11324aec3951185 0x3d4037495f8856 0x258e21485f092c3 0x144c1c085670a71)) (q (w 0x259e215845292cb 0x19f24b4c08d00dd 0xc744b5c6590d72 0x6640e0431d80be) (w 0xa7c1594199851e 0x614144835092db 0x25c6255813e92df 0xb824b9c3eb07a1)))))) (q (q (q (q (q (w 0x259a4bac2a3063e 0x75c0fb496789aa 0x25e60eb81f492ef 0x25ee00f8021058d) (w 0x25f62fd81d70585 0x144c1ca85670abd 0x260607c82d092ff 0x147a4c1c4070755)) (q (w 0x93c10c49858bba 0x75418b82c2930f 0x18ec32a805f1313 0x37c2fb80050c72) (w 0x1a5a31dc29701b6 0x7ea321c3c90c86 0x4741004697835e 0x262e0618440823b))) (q (q (w 0x220a4c6c5690a69 0x124c302498f8be6 0x264e01d81169323 0x264a4cac3670889) (w 0x1204302499782e2 0x266e1b684449333 0x11024cec36d1209 0x147a4cfc5210bc6)) (q (w 0x266a4d0c5090b2e 0x269606389a38986 0x11a24d3c36d0a45 0xfb411a49a981f2) (w 0x26ae284851c87db 0x1ef234ac6950791 0x3ec16849ad8bee 0x26c620384fa935f)))) (q (q (q (w 0x265a4d9c4070759 0xfa429d49b5817a 0x26e60e482b8936f 0x10fa4ddc1c70565) (w 0xd431d49bd883e 0xb3231dc1170222 0x125430249bf83ca 0x270e2b586009383)) (q (w 0x17a4e2c0d10569 0x5c427d46558caa 0x9e4339805e938f 0xa1c13f806e84f3) (w 0x27261c685488ce7 0x272e07185fd0589 0x18124e6c1cf03f1 0x36423649cf88f2))) (q (q (w 0xabc2f3843e93a3 0x26ae1b689aa93a7 0x22b24eac1b51241 0x124ebc0df01b6) (w 0x195c35f863d015e 0x177c21f463d80be 0x276e01689cc93b3 0xeea4eec4c1087d)) (q (w 0xdb422049df8092 0x278e061811693c3 0x279615b85ef08a1 0x1c3440e88c90569) (w 0x102620483aa9193 0x1e724f3c4d5095d 0x229c31149e985f6 0xb1a453c81d1096))))) (q (q (q (q (w 0x122430249eb851e 0x27be247860493db 0xf224f8c29f0571 0x794169469b8d36) (w 0x21c090804c93e7 0x27d6141834a8243 0x188c31084a912e5 0xab44c2497386c6)) (q (w 0x1afc32749f78c3a 0x27e619b862e8c9f 0x1a124fdc0e30225 0x18d400246858d7e) (w 0x139c22c46358d82 0x11c10449fd884a 0x28061b6899e93ff 0x18ba501c0d908cd))) (q (q (w 0x1b6c0374a058666 0x9c015846c940f 0x13941e684e09413 0x139620385d489c3) (w 0x10f2505c41f08b9 0x10c0484a0d8bbe 0x284649f862e941f 0x3e40964a13882a)) (q (w 0x243e144890e942b 0x25f250bc8c10e31 0x1ba50cc631061e 0x119250dc329064e) (w 0x3c40924a1d8952 0xb3407a893a943f 0x144c29b493b859e 0x7144974537838a)))) (q (q (q (w 0x28860798466925f 0x10e62f184390a41 0x10f2511c5df0c39 0x3641634a25883e) (w 0x28a6187834e944f 0x1eba1c4c35f0711 0xb82515c5f50bee 0xf8420d4a2d8956)) (q (w 0x196635c865887c3 0x25ae18d896b00bd 0x10fa517c26304ea 0x212c1904a318186) (w 0xe542354321864a 0x1b9437683d09467 0x1bb617887da8dcb 0xcf603280630679))) (q (q (w 0x1bd251ac1c50a79 0x28e64de8a3788d6 0xe7e279839f08b1 0x174c51dc5b30c65) (w 0x10e621c843c947b 0x274a51fc3250c61 0x6d43944a418186 0x1f245034a438e1e)) (q (w 0x1c344258a1a940f 0xa41654a458656 0x23043bd42cb804e 0x288e51189dc948f) (w 0xb52524c5e5055d 0x3ec16745598ab2 0x92e046824a9497 0x151a526c4c10c39))))))) (q (q (q (q (q (q (w 0x8641164a4f8b66 0x18e631c800494a3 0x197a12dc1e304b5 0x17a4acc00512b2) (w 0xe544ef46598cb2 0x107c071845a93bf 0x29561ca855a94a7 0x151a52bc32b06a1)) (q (w 0x940904a598a12 0x296e12982168243 0x402027c025009d 0xd841cc4101804e) (w 0xe5e1b083968733 0x14521cdc3610735 0xff42e0451586ca 0xe1e1af83868b83))) (q (q (w 0x7b221ac3630869 0xa40f44a5d8052 0x16fe1fe85be83d3 0x7b20f5c02903d5) (w 0x9c08141ed849e 0x3f601380fc8207 0x3fa082c0270209 0xfe420b40ff804e)) (q (w 0x106e1fc841a882f 0x13220cc3f90831 0x94025404d804a 0xe161af83848097) (w 0x18ca348c3fd0d21 0xfe41f04a5f8666 0x3ae00f80ea87c3 0x103a076c01f01d9)))) (q (q (q (w 0x8c1c743f987e2 0xe460118390871f 0xf21c9c0230725 0x7401f403d803a) (w 0x10600e8040807f 0xdea1bbc35706ed 0xfd4276437b86ae 0x13b61fb85ba881f)) (q (w 0x10421bcc35706f1 0x840ee441187e2 0x77e01081de83bb 0xcc22ddc04911c5) (w 0xd840ca43318546 0x238e21589e6832b 0x225a29bc5690a6d 0xa8c16748978bf6))) (q (q (w 0xce619c862e93cf 0xf7a45ec01d1179 0x1b449b43df922e 0x24de0618a0080db) (w 0x275a44ac5fd1129 0x9cc51749d7803e 0x245e48b8922945f 0x12323c6470009)) (q (w 0x191400246418c82 0x191632b805e800b 0x17a329c65300bd 0x1a641e4405f8cb6) (w 0x195e36086a48793 0x194a32dc6c10d69 0x1b0c34146538d82 0x1a6636186b08d07))))) (q (q (q (q (w 0x1a4a31cc6c30c71 0x1afc34546938d86 0x198635f86608d17 0x1902334c6bf0cd1) (w 0x1ab400246418d72 0x17e356805e800b 0x19421e4c6ad0791 0x19fc33646518cfe)) (q (w 0x191e33f86468cdb 0x2a1b2c3650015 0xf2c005435f86be 0xd8e1b1800a8797) (w 0x2a1aac3550015 0xf3c005436186c2 0x19fe370800a879f 0x2a352c7fd0015))) (q (q (w 0x1d8c00546ad8ff2 0x1ad63a0800a8d63 0x2a35cc81d0015 0x201400546bf901a) (w 0x1b0e3c2800a8d83 0x2a370c7df0015 0x205400547418f4a 0x1c7638e800a8ec7)) (q (w 0x2a3c2c8190015 0x204400547a59012 0x2600483d08017 0xe421c7c359071d) (w 0xd641c9439186b2 0xe3e1f9838e8727 0xe4a1c8c3f30721 0xfec1cc439387e6)))) (q (q (q (w 0xe5e1fd83968733 0x7b21cdc3fb0735 0x1b8c1aa41ed8052 0xd86015836086ab) (w 0x1a921e8c01b0cfd 0xfec0ca467f8dd6 0xfee37386ac832b 0x1ad2352c6cf0d61)) (q (w 0x1c3435c46ad8d96 0x1ad637e86be8d63 0x200235cc6f50d81 0x1b4c36146bf8de2) (w 0x1b0e36f86e08d83 0x1d8a370c6d70e81 0x1b1c38e46f18e0a 0x1d0638487848e3b))) (q (q (w 0x2a3b1c6f90f49 0x17f4529400b8e06 0x1b6033806c8f0b 0x1b0a3d2c929122d) (w 0x6fa3efc7e50012 0x18fc33386950b3e 0x2435f41bf8c6a 0x4ec1e747e5906a)) (q (w 0x1fe415382e28ff3 0xa3c16247fd879e 0x3bc09b80aa9003 0xb7a055c2a7085a) (w 0xb82402c2a30666 0xa0c1a848098ff2 0xd5433f88ac901b 0x20e437b88ac9023)))))) (q (q (q (q (q (w 0xbfc3ae4815900e 0xf9c1c2481985d2 0x268240ec5390a6a 0x19741c948358362) (w 0x68c0fb465d87e6 0x97c0fc491783a2 0x1752491c9d703aa 0x7444eb492984d6)) (q (w 0x298600486f094a7 0x294a531c8d91395 0x6bc00c4a5383aa 0x314028836f0066) (w 0x14601d89828033 0x20ba532c0090f85 0x1f62533c86708fa 0x243524a6985d2))) (q (q (w 0x29b61c5846a94d7 0xac537c43106c5 0x236a538c46b08ce 0xec4d94a73880a) (w 0x29de23e860094eb 0x165c4d34a798ad6 0x29f617287d894f7 0xaba53fc0090d81)) (q (w 0x108c21f4a81836a 0x108c06d80969507 0x2a1601d81fa812f 0x2a1e01a8179022d) (w 0x25061a982871281 0xaba473c47d11cd 0x14242a44a898186 0xe42545c5fb03ae)))) (q (q (q (w 0xe9a546c6450d16 0xffc2814a8f8716 0x12cc25f869a9523 0x2a561b685209527) (w 0x936316824d0b7d 0x7aa54bc29d0565 0x2942f84a9984aa 0x2f4261843e814b)) (q (w 0x2a7620385d29537 0xd2254cca9905a1 0x2a861398a9f82f6 0x1eae3d580090dc1) (w 0x3fa551c5b30c55 0xb440af8aa58132 0x6c428f4aa7859a 0x1e2e3c58a7e9553))) (q (q (w 0x18dc34e4a7f8b4e 0x740894aab8822 0x252c28f4aad803e 0x2ac625d843e955f) (w 0xd4c1a683290ce5 0x2ad61878a3a9567 0x14ca55bc02d022d 0x10fa55cc37f0ace)) (q (w 0x147a55dc4210966 0x223255ec5890a16 0x2b063dc8abf9182 0x270a561c2e50fe9) (w 0xcac1a64ac5891e 0x2b2600486ac958f 0x2b22565c5950d29 0xdcc34947478e8e))))) (q (q (q (q (w 0x17a2564cabd0a46 0x3b2566c35b06ba 0x128c21f495992b2 0xd5c2204acf8842) (w 0x2b3c2534ad186b6 0x4ce21081330976 0x1102567c145087d 0x7e21edc43f07b6)) (q (w 0xfd427c4ad384d6 0x146c2e64ad587e2 0x98c120824503ea 0xd8c1b285f095af) (w 0x2b6e139834895b3 0x13b256ec5a910ed 0xf5422246bb8d76 0xfdc2e94adf87ae))) (q (q (w 0x13a427b4ae187e2 0x2b9614e82b495c7 0x2b9e00f801d0229 0x13da574c5110a91) (w 0xa5c3d14aeb8966 0x7244354aed959a 0x16dc34a4aef8ede 0x2bc631c863f0caa)) (q (w 0x2bce0fa800f03f1 0x13ea57ac1a103e9 0x69c28f4af782e6 0x9ac139875e95f3) (w 0x2bf62fb877c95f7 0x2a57fc5f512a5 0x16b441fc83f0012 0xd40b681169603)))) (q (q (q (w 0x2c1646087ac9607 0x211e42380090e81 0x191c21180b30881 0x16542c4851b0d36) (w 0x2c2619582ce960f 0x2af456485950d25 0x2c2e18c82c49593 0x195e3408657081d)) (q (w 0x442586c5b70b99 0x6dc0fd4b0f82e2 0x68415d4b11805e 0x2c561c785489627) (w 0xb1258bc6670381 0x7d258cc2c314a6 0x1a5a58dc1a303a2 0x2c6c31f8697805e))) (q (q (w 0x2c7e2da8544963b 0x1ce2590c42f0be1 0x236a591c5f71182 0x2c9641d880b0df6) (w 0x2ab65568ad111b5 0x2c9e28985670a69 0x161c30d89950a75 0x2be62868af89653)) (q (w 0x2cae1f883f70b95 0x10f2596c97b0da9 0x1b82597c35b06ae 0xfd42794b318542) (w 0x166430e4b3387e2 0x98c0ea81f8966b 0x5a406f8114966f 0x2cee15086be9673)))))))) (q (q (q (q (q (q (q (w 0x45a59ec4210879 0xa840054b3f80f6 0x9ee33a827a9683 0x1e0233ac29712f9) (w 0x1c725a1c2eb05e2 0x6dc4cf4b458542 0x7241594b4786ea 0x2d2e15087c29693)) (q (w 0x7e25a6c3030f7d 0x143431f42bf857e 0x98c5864b4f8d2a 0x2c5e31a8b16961b) (w 0x178c2a44b5183f6 0xa5c06f8b0a96a7 0x262614b898896ab 0x28a25abc50b0a39))) (q (q (w 0x72429d4b5984ba 0x90c11e81f496b7 0x2d7e21185e896bb 0x13da5b0c02f0225) (w 0x2aa20a5c14b02a6 0x108c2204b638a16 0x10cc15085f096cb 0xc6418b864496cf)) (q (w 0x1e1c2b5879496d3 0x2db62c98a4c96d7 0xada5b7c2a10de1 0x149c54b4b71853a) (w 0x7243524527853a 0x2dce15a82bb0542 0x11b407e815f0699 0x2f40b7899296eb)))) (q (q (q (w 0x14742f1843c96ef 0x2dee23c860096f3 0x156c12bc25703d1 0xda446d4b7d8abe) (w 0xad25bfc4451576 0x75c0fc4b818542 0xdb42ee851c9707 0x27c25c2c59316da)) (q (w 0x1a0c3264b8781a2 0xa6c31c4b8986ee 0x9ac4bc4b8b8532 0xa741684b8d8362) (w 0x16462c88b62971f 0xb3416781e712c1 0x2e408b49619436 0x28c0824b63805e))) (q (q (w 0x26f44cd8a668147 0x2e460ac80fc94cf 0x20bc2b88a6710f5 0x2332533c4fb080e) (w 0x2f45334a999532 0x21cc44384c302e2 0x280e501811094cf 0x1fd2533ca670c09)) (q (w 0x6d42904b9385f6 0x14fc4f7857a972b 0x27be28b81ef14ce 0x29260da8a491729) (w 0x24145cbc9cf10cd 0x2c1c28e4b99817a 0x20bc1b68b989737 0x299c4f788810ad6))))) (q (q (q (q (w 0x2e6623c846a93df 0x2a4249ec2a31279 0xe344de83ab0962 0x2a445cc88669523) (w 0x264c089816101b2 0x20bc1cc803b017a 0x21ec2b285711102 0x27be533870913de)) (q (w 0x2e5a548c1c312d9 0x15cc417887b133a 0x299c4f787550aee 0x11cc46149ef817a) (w 0x2e5e0de82ae94cf 0xe3a5ccc24f042d 0x1efa5cec6390d12 0xbac3bf4b9f85ee))) (q (q (w 0x198c07542eb85fa 0xb1c161864102a2 0x2b36566897b1743 0x188a5d1c48b08a1) (w 0x71c15d4ba589b2 0x135426e8a64974f 0x2eae289855e9753 0x2a125d6c7c914c9)) (q (w 0x15cc3014baf84e6 0x188c3e48ba89763 0x101c0ba84fa9753 0x18125dac4c31767) (w 0x33c3e14bb7890a 0x107c21b889e9773 0x29260618a489777 0x1f2426d84d314c9)))) (q (q (q (w 0x16fa5dec62314cb 0x2efe317862b04b2 0xdb45244bc18fb6 0x2f0e06189d49493) (w 0x1f125accb5903f1 0x11f43e58bc5936a 0x2ef43e7860511be 0x2f2646087da978f)) (q (w 0x2b40618ae50efd 0x2f3614483529797 0x1f2c5e7c0bd1345 0x15dc3e887c511be) (w 0x1f3c5e3873b0ae6 0x16fa5e3c603177a 0x2f46317862b065a 0x266438b4bd38fb6))) (q (q (w 0xe341d34bc7978e 0x14fc2bd4bd5880e 0x1f344a38bba97af 0x1f2c24a8517178e) (w 0x2f4a5ecc605091a 0x2f4e5ec87d111ae 0xe745ecc4990c09 0x2f7625889bc97b7)) (q (w 0x1c5c3e68bcb0c46 0x2f2e5e38bd30f96 0x151c2d9862b0fb5 0x17e45e5879f03ae) (w 0x15ac3e985090f9a 0x2f1c5e98bdb0f8a 0x2f2e3e88603177a 0x1f3c5e585711789)))))) (q (q (q (q (q (w 0x2f4c38b8603177a 0x15dc5ec4bc58f96 0x2f4c3018bc50e76 0x2f165d48bc7177a) (w 0x2a7e316830f153d 0x1efc5de8bb50f9d 0xfac3114bc5978a 0x2f2e31085af178f)) (q (w 0x107c4758a9b0e2d 0x2f0253bca770f9a 0x2f143e28a770ad6 0x270a53bcbbd0f9e) (w 0x2ea43e54bbd8912 0x173253bca771783 0x191c3434bc58b2e 0x2f662b6860297a7))) (q (q (w 0x2f7e2f385d91631 0x1f525f0c0bb132d 0x10345394a7794ee 0x2f8e26a844e94e7) (w 0x11325f2c5e30a89 0x16245654be78852 0x2fa620f84589597 0xaca5f5c3850a65)) (q (w 0x101c27c4bed8386 0x178c2108b9a97df 0xdb449b81ab1316 0x2e6e5e487be926f) (w 0xedc5f8c3670a39 0x279606889e497e7 0xeaa5fac5dd0c39 0x2b45014bf7871a)))) (q (q (q (w 0x2fee20e89dc97f3 0x2ff620f80c313b9 0x2e6a305c5770c15 0x2ffe53b87d90606) (w 0x227a600cbf50a39 0xe7428b84370982 0x2eee2608bba913f 0x300e27584e711b5)) (q (w 0x260c2dc803909e6 0x143c3ea838d080e 0x1f043e385490a96 0x1e7c0eb85fd0db2) (w 0xda43e7838d17fe 0x29dc3ec84c1087a 0x1f3c24687cb083e 0xe9a4c1c6050926))) (q (q (w 0x144c5be4c0586da 0x107c44f4c078aca 0x124c24687cf0f96 0x18143e88a770fb2) (w 0xe5c4c187d3180e 0xe745ff86db08aa 0x26643e6498383de 0x1f2a4c1c7171306)) (q (w 0x12343e687cf1776 0x29dc3ec84810926 0x1cec1ce86051762 0x1f124c1c7171306) (w 0x260e38b89831382 0x4525ddcb8b058d 0x2cc08942bf857e 0x2cc06086389813))))) (q (q (q (q (w 0x282a606c1131817 0x17ec0718c0f871a 0x163c0d388a29823 0x30562f3845c9827) (w 0x2e2c32a4c17858e 0x3f40af862e9833 0x3f6232846b0862 0x17ec071838d182d)) (q (w 0x1f2c4da87ce9837 0x1f34302847308f2 0x260c0eb87c51836 0x14e260ecbff0f3e) (w 0x22cc21f4c1f8342 0x18c42d988ba9843 0xb1c1468c209847 0x13040718bfd0efe))) (q (q (w 0x1f3c3e587cd083e 0x1814247848908fa 0x1f642fd81d7183a 0x260c5ff879f14ee) (w 0x18142b5849897fb 0x1f4c08384370c06 0x30764c1845517fa 0x1f1401d88b30225)) (q (w 0x2ff43e98983177a 0x1e7c147877f051a 0x38c60e87cb17fe 0x2ef65ff879f1306) (w 0x1f2c1b688b30881 0x18143e287d1090a 0x1f4c5de8ac511ae 0x1dfc2f3828d17fa)))) (q (q (q (w 0x22ce5ff879f051e 0x1f443e2889f0f95 0x1f6446b8a7911be 0x1f344e787cf14ee) (w 0x2ff43e985e71166 0x1f545c287d0913f 0x1f4c53b87d90aca 0x11cc3e5860317fa)) (q (w 0x1f3c53c87c50c0a 0x1f345fe87d3139e 0x7540e888ac9167 0x2b160bc8114915b) (w 0x2ef6071803b0229 0x101c2ea8a2f1395 0x1f642c98bbd02d2 0x1f142b287d114ee))) (q (q (w 0x2ff43e987d50ad6 0x1e7c44f88b30c06 0x260c3e386d917fe 0x74405c863c977b) (w 0x18f6163811303aa 0xeb41b68bb70f95 0x15ac3e289830076 0x1f4c30185650fa2)) (q (w 0x2ef65de87cf17fa 0x38c08a814d1395 0x2ef4205863d183b 0x227c36c87c10f8e) (w 0x2ffc3cf80e30bfa 0x15ac3e2803b0faa 0x22cc5fe87d30c06 0x58408a440b9306))))))) (q (q (q (q (q (q (w 0x237c3e680e306a6 0x58405e81168c7b 0x1f2a3e9c98306a6 0x2ffc3cf87d30c7a) (w 0xa24508463d9306 0x1b6c31e87db0fa7 0x2d34205873b0f92 0x8b231eca770fb2)) (q (w 0x70c47c8bd903da 0xc24185877f0eba 0xd4c1a5893f0106 0x1f6c18187bf0fa6) (w 0x29dc3ec87c90db6 0xb4205873b17fe 0x2974100440b8c7a 0xaec1a58121065a))) (q (q (w 0x2f6414189410386 0x151a090c6030aee 0x151e4be81d70bca 0x13e231ecb5308b1) (w 0xdea03ac07900ea 0x50408847d38022 0x108c06d8097087e 0x1e42ea4141817a)) (q (w 0x2c1c020889f80ee 0x2f40a284bb022e 0x1cc09a81489167 0x45c088804101be) (w 0xfe457885ca80e7 0x1cc0b8816d02c6 0x111421083730a36 0x1a7433288b3087e)))) (q (q (q (w 0x50431a86410c96 0x6ac1478b97126e 0x1f1c3ea80bd1242 0x2ea43e586d90f82) (w 0x4d61478a6280e7 0x1b6c45b832d0c5d 0x284c28141418f92 0x5063e486db0282)) (q (w 0x144c4bf825714a9 0x95e0da85228293 0x4aa320c1ab0c7d 0x18b2332c12f02b2) (w 0x1f262de86db865a 0x22ce31a868106ed 0x1f645e080c713a5 0xaba4c1c1b50612))) (q (q (w 0x2abc0da85e5028e 0xc243ec89830962 0x139c1cf4983836a 0x284e0a384fa873f) (w 0xc243ec4a778286 0x260e4c1873a955f 0x1f2c28f8901087d 0xabc5d485e50bce)) (q (w 0x1f140a087da969b 0x1f043e387d5126e 0x1efc5d487cb0db2 0x2d340de8a6505f6) (w 0xa0c4a741418176 0x24dc182875c926f 0x24de17d87bf1306 0x2abc49b81410e2d))))) (q (q (q (q (w 0x1bc07a82d28283 0x24de14482811436 0x2b324a7c50b169d 0x177c2118201039e) (w 0x6ac3e2843f0092 0x24841b683750342 0x31c26188ff137a 0x1d7414181410f9e)) (q (w 0xbec3df8107060a 0x102c3eb85f71306 0x1f643cf8bc1051e 0xbec3df8bc90612) (w 0x286e17d8b9a8283 0x1c5c50d80730f3d 0x1f644c181ef0282 0x179428f40738612))) (q (q (w 0x2c1c21084408283 0x178c28e49838a36 0xaba532c4411437 0xa560da82950162) (w 0x26f2557c9d90c39 0xff43154acd818e 0x1b941548ad8969b 0x240694b4f8012)) (q (w 0xd8401388aa81a7 0x26da5a9c3cf0d72 0xbdc3ed43ef87de 0x13045948aae936f) (w 0x55e0ab89689737 0x25a642185a714c1 0x1e725d4c29f05c1 0x21f4418885b134a)))) (q (q (q (w 0x144c1b0855e977b 0x26be15289ae9783 0x1c8a5e4c3091725 0x81a5fec0c70176) (w 0x26f2044c2030112 0x57407f4bff899e 0x29cc2e3858481ff 0xd6c1ab844282bb)) (q (w 0x30962c9895a8b8f 0xd2a613c8c10f75 0x94410b4c29863e 0x33c1af425185c6) (w 0xe22615c44f089a 0x1a742084c2d87ce 0x3fe05080fe8d3b 0xb42617c1e505a1))) (q (q (w 0xe1a618c0270052 0x30ce228844f07ca 0x18aa61ac42d06c5 0xa41694c378aa2) (w 0x16fc3154c39804e 0x30f647c85ae9877 0x83e2da820f0b09 0x30fe1b583711145)) (q (w 0x11b2620c5091391 0x2682621c43101f6 0x17bc23241b98372 0x25d407f82ce988b) (w 0x1341034c478546 0xac1cb404d8112 0xe5e18f8c468113 0x2eaa4c1c1ab1305)))))) (q (q (q (q (q (w 0x13743c54bab8ad2 0x11b41d98466988f 0xc7c15182cc9893 0x313662186f09897) (w 0x1bc2627c1e51755 0x2f9422e4c51854a 0xa9c128880897cb 0x17240ae42518276)) (q (w 0x212c00486b082bb 0x10c082812c9013 0x75c60d4c5380c6 0x31560718b0e9837) (w 0x12a62bc38108a1 0x18542f4404b8116 0xd40178c188117 0x316613981f49833))) (q (q (w 0x1a3c34d838f163d 0x2c7e21084230c8e 0xe623ebc40b0fad 0xac1cd43998056) (w 0x65601581948737 0x2aa5a5c29f1695 0x210c53040ab819a 0x1da63b48a6a9087)) (q (w 0x1b2530cadd0ee9 0x2c043ba406d80c6 0x1976011865c94d7 0x2e7a55cc5131571) (w 0xa6c04b4add8606 0x5262b38148812f 0x22ca5cfc5691781 0x17e45f248b386ae)))) (q (q (q (w 0x1e9648887a49783 0x4ca408c3d11021 0x17ec2a341338c2a 0x18561ad8bde8a8f) (w 0x300a456c0211159 0xfc4539491187ea 0x2f7e1ab8c3e94e7 0x28425f2c01d1831)) (q (w 0x10941cf4a11969a 0x2bc61fb8af0873f 0x5722e3c5c716fd 0x1c128415d87e2) (w 0x25e059809684a3 0x2b125a6c0370811 0x135430f4b7f806a 0x17ae2f585329807))) (q (q (w 0x17ec60cc1d7058d 0x316e0d081fa987f 0x18fa62ec5091551 0x3b262fc1b3034a) (w 0x2882630c6590cc6 0xd408a4a218862 0x3196260844498c7 0xb7a633c36d14c9)) (q (w 0x2b45894c69864a 0x2fd4557851f18d7 0x2a0a637c4c118db 0x3045a34c718166) (w 0x2e5c4c182ae98e7 0x50415749838186 0x135426e87aa98eb 0x31e614f82b498ef))))) (q (q (q (q (w 0x1882204c0390811 0x164c2914c7b978e 0x31fe20385ca98fb 0x32063cb82730e6d) (w 0x1cda641cadb110d 0x68428f4935926a 0x8c6118822d0b0e 0x18e434fc69f07f1)) (q (w 0x321e31a864a990b 0x322659780b70c71 0x2a72645c36d14e9 0x323e3158c8d8b66) (w 0x32462f285d70585 0xe2c44cc41f1131 0xec0fc4c9390ce 0xb242ed82c0992b))) (q (q (w 0xb260a881108583 0x212a64bcc7b1011 0xb1a1fec3fd0c56 0x2eb2425c29b01b6) (w 0x2541634c99853e 0x327606a8ae49937 0xaea64fc4751185 0x3e42364ca18386)) (q (w 0x32960eb82c09947 0x27c2653c17d0c91 0x85c16f4ca98392 0x32b607882d09957) (w 0xd4a657c50d033d 0x50c5674cb18516 0x32ce0688ae4959f 0x13da63ac1b518e9)))) (q (q (q (w 0x116265ac1470286 0x164c4d54cb7871a 0x32ee323868e9973 0x174a57bc40d15ed) (w 0xd9c1dc4cbd80f2 0x330614e89ba997f 0x230a4c5c36d1315 0x13e2661c39508e2)) (q (w 0x1db2662c4f707ae 0x221a663c85f0b52 0x292442a4cc994c2 0x136c26988429997) (w 0xfbc1c24ccd8c46 0x21dc665882a87df 0x2134524885e9997 0x176c5444ccf9046))) (q (q (w 0x36449e4cd1836a 0x3356668887a99a7 0x147a66bc5db1501 0x33660da85d70b26) (w 0xaba66dc4711121 0x33762ed844f015a 0x337e2b6856b0e85 0x33862b685650e9d)) (q (w 0x1d243a1898b0e9d 0x17645184ce38bb2 0x1134496838699cb 0x135426e8842870f) (w 0xff40048ad899cf 0x1f5c3118a2d18f6 0xa8c16585ff05ca 0xb2e2ff82e50fae))))))))) (q (q (q (q (q (q (q (q (w 0xccc674c2ef0fad 0x33ae2ff87f70c5e 0x24676c6e515b1 0x2b0a677c3fd145a) (w 0x2b0e2ff87d715ba 0x24e43fa83070ebd 0x1eec2fe88669273 0x1ecc66887ac99e3)) (q (w 0x24243eb4cf38e72 0xbec3fb4cf585e2 0x1e842fe87e899ef 0x1fba67dc2fb19f3) (w 0x33e267ec7a10bf6 0x227267cccf105fa 0x134c404489d8982 0xff40374cff89b6))) (q (q (w 0x22de1fe88b680df 0x24ea4b9c3fd12e5 0xff449f493b87fa 0xc8e1fe8322927f) (w 0x19ca125c3fd0495 0xff4004467387fa 0x2ace1fe8ab28013 0x25024b0c3fd12c1)) (q (w 0xff4090494187fa 0x2d3e1fe8b4e8243 0x24da069c3fd01a5 0xff40ab493787fa) (w 0xff61fe890e82af 0x128e27d84a3081d 0x2202357c6af081d 0x17e43d7490f8bf2)))) (q (q (q (w 0x1db42fc87728f5f 0x243e48788668ee7 0x34063da85fd10c1 0x33b23d7c5fb0f5d) (w 0x2ec4c94ced8012 0x17f442f48299052 0x17f44114d038f66 0x231c28f4d058f4e)) (q (w 0x1fa42fc87ee9a0f 0x1ebe3d78d009a13 0x1eea680c4dd0fbd 0x2132685c8810bf6) (w 0x21a2429c8530bf2 0x153c4b14d0d8bf2 0xb8416681eb01fe 0xa8c199833113ce))) (q (q (w 0xc1c56187e70ebe 0x220a4f3c61705fa 0x54408a4d0f9a1a 0xb342a9862c9a23) (w 0xb943eb82a30666 0x344e1398c8e8aa7 0xb2a68ac8f70ef5 0x11e468642cb8666)) (q (w 0x63a68bc8751106 0x2b1c1a58339011a 0x41c2398d050656 0x20c417d87e10c0a) (w 0x2b1c5448820958f 0x176c66f8827036a 0x337e301856b11ae 0x1fb4681839719d1))))) (q (q (q (q (w 0x346e0da851e9a33 0x346468ec7470bae 0x31ec311858709aa 0x21f268cc1070c42) (w 0x223c3ab888919b2 0x347e46b86030ada 0x33c63fa88c119e1 0x279e30188c113cd)) (q (w 0x1f5c4f3890919f1 0x41c68f8cf105e2 0x18142398d19086e 0x180c17d856d11ae) (w 0x292442d49e78bfe 0x2142678c75710fa 0x28c467cc5d71a36 0x161c46b89e70bb2))) (q (q (w 0x346e31184b10c42 0x1764670898b0e91 0x337c3018d1b0ada 0x33e24c5c9e709de) (w 0x337e42888590b26 0x337c06189dd19a9 0x262c67185d91996 0x15ac46b856d13ce)) (q (w 0x2304681498b8c06 0x122456349e78fda 0x28c44294ac78c0a 0xe5c3d74a318bb2) (w 0x11cc68482ef0fae 0xbec30285ff020e 0x332e672885a872f 0x332a66acceb19f9)))) (q (q (q (w 0xe5c31184b117a2 0xe5e17d898b19aa 0x20ba518c4c11461 0x28c44874cd58612) (w 0x181466a847d10a6 0x13bc56383971316 0x28c6184888e90a7 0x2b1e6848cf5121d)) (q (w 0xb34316825303d5 0x2b0c1518333100a 0x9341a54ac399fa 0x342c17887d7064a) (w 0xbec5188ac30bfe 0xbec5188ac31182 0x1f9c65c87ee849b 0x1fbe3f887ed0fea))) (q (q (w 0x1fbc46083091a15 0x17fc56388df1762 0xe5c4298a31049a 0x33c2126c98b05f6) (w 0xe5e43a8831176e 0x15b417d85ff1a31 0x34723f7c60311ae 0x161c3f7849909a6)) (q (w 0x18143108c7b0c46 0x15b42b5839713ce 0x180c17d88d7049a 0x336443947ef820e) (w 0x2edc3a6886f10d6 0x934301856d11ae 0x1f9c66887ec90a7 0x262c4608cf29317)))))) (q (q (q (q (q (w 0x214c6718ccf0bfa 0x15ac1cb82fb0fde 0x934301856d11ae 0x2094524884e872f) (w 0x273c46f874d10d6 0x15b446b856b072e 0x1eba1cbc24d0c06 0xbec68487ef9182)) (q (w 0x181412683971a2e 0x262e46087b090a7 0x273c3f5886d0bf6 0x9341cb8d1710a6) (w 0x1eb2126c60505f6 0x243a1cbc84d0bfa 0xac234485385fa 0xbec3f9486d804e))) (q (q (w 0x335a4f3c24d139f 0x34a561c85f0176 0xe0466d845109ba 0x1192069c4710852) (w 0xb9439d4ac788e2 0x333e17d873c9973 0x1efa668c2a30be1 0x25441574b439686)) (q (w 0x335617d87ea92a3 0xccc66fc2ef0f7d 0x17dc3d0862f19c3 0x339618487f499c7) (w 0x1efc4a2c2a31289 0xbec6714cf185e2 0x33ce4f38ce399ee 0x188a65cc3331971)))) (q (q (q (w 0x33e61268cf599ce 0x33e467ec3091115 0x1dda67cc24d10ae 0x33f4685c8f7060a) (w 0xaac2ed8951049a 0x254667c80c3049a 0x33e663d84d51011 0xa8c3764cfd8c46)) (q (w 0x336443e85130be2 0x21a4214898f135a 0x254467e888f0bea 0xaba376c85b1112) (w 0x176c4b281a10176 0x2ec0b88a0299b3 0x3364430842908e2 0x34a430c5f50be6))) (q (q (w 0x21742148cdb09aa 0x17d408382ab10c2 0x21865f0882281a7 0xbbc3d38cd10f89) (w 0x1f1628980bb132e 0x10a43e281711051 0x17dc2fa85f310c2 0x20a62d3861e8f8b)) (q (w 0x34c3e2486189ba 0x25442fb8cf31316 0x1f1617787d881a7 0x219c289842919a2) (w 0x17cc06987bb1102 0x1bb44a885f70bea 0x330c2fa8ac281a7 0x280c46087b49407))))) (q (q (q (q (w 0x280e67985f70be6 0x2ec66b8997104d 0x2ec54049979406 0x25442ed899710d6) (w 0xd7a069c6ed01a6 0xe0e1c186e50012 0x29ba069c30901a5 0x2c124cbc97f0052)) (q (w 0x25440698cf30bee 0x12c466540d38dda 0x223c06984370c46 0x34c2ec8a9a8ddb) (w 0x280e004876281a7 0x17dc67980d31315 0x34e18486ed12a2 0x1bb61268d0b1115))) (q (q (w 0x254644783051a29 0x28aa4c5c0090d71 0x136c4144a2b9182 0x12bc053813c9053) (w 0x1eac269842f1642 0xcbc19287b50a26 0x20a4515862f0656 0x17dc61385f70be6)) (q (w 0x3372257c6ed12a2 0x1bb626c842908de 0x21a43768a8910b5 0x223c43e85f5036a) (w 0x12bc12685db111a 0x1ee22edccf301a6 0x1bb612685fd1182 0x11dc43f839501f9)))) (q (q (q (w 0x29243dc882d0bf6 0x2e9431788570656 0x222c43c86ed10ca 0x1bb6257824d020e) (w 0x1e9c20a84770a09 0x1b5c52488b700de 0xcbc19687b30f5a 0x28ac5d2862f0656)) (q (w 0x1bb42fb8c270bee 0x34c67984af0bb6 0xbc43eb40d38612 0x33ca2edc325095f) (w 0x34c3a987571646 0xa941b040d3849a 0x20a621885f08ddb 0x312c4a8c2ef0fb5))) (q (q (w 0x26b40698cf703ca 0x34e126888d131e 0x2eaa126c9d10221 0xb52515c1e50dda) (w 0x280a16ac3330546 0x28ac2f84a4989ba 0x5c44d84a6f8a26 0x2a2663b86229503)) (q (w 0x33a2536c0d914d9 0x34c4f3862f064a 0x2b0e17287c293cf 0x1fd253ec2fd14f9) (w 0x31fa53eca7d1686 0xbbc3cf4b058b66 0x2c8e460862f064a 0xccc5a1c2fb19bd))))))) (q (q (q (q (q (q (w 0xaac53e4c278c5e 0x158c0ca855c94fb 0x31fe18487ba832b 0x34c4f385f71645) (w 0x31241cc40d399e6 0x2a562eb8a9493cf 0x2c8e2b685770731 0x120407c846b0c12)) (q (w 0x3126022806e8c13 0x33ac301855319ed 0x330e4cc87188aa7 0x332e39285f90e55) (w 0x15ec17c88f70ee5 0x332c3028603092a 0xbe6684885301a6 0x154c17c82fb1985))) (q (q (w 0xb2c20542f981a6 0x342417e890f05ca 0xbec38c42cb97b2 0xb2c304855381a6) (w 0x14ea165ccf705f2 0x16f40ca42f98b52 0xb2e16589ce8c13 0x235c5218a950e51)) (q (w 0x11f4391871f01a6 0x1cac392860508e6 0x34c38a85fb0bfa 0x1ce42fe874a8ee7) (w 0x187c6018a4890a7 0x6d454a490f9142 0x1dcc4cc8cfa9987 0x2435a47738596)))) (q (q (q (w 0x110415685209997 0x1dca66cc5d90bae 0x17f4392477397b2 0x2438e4cdb8e2a) (w 0x1c542fd872a99bb 0x1dcc3d789990e57 0x210a165c2cb01a6 0xdb428e47738b56)) (q (w 0x10bc2328395105a 0x175c2c385ad1086 0xb2c4e747af8c42 0x339c4ae83868597) (w 0xdb466c43878852 0x1d5c1b68b9492bb 0x175c43e883110b6 0x235c3018bd90ad6))) (q (q (w 0x175e06987331162 0x34c2eb88c119b5 0x290c54a871e972b 0x1c8c301856d0ad6) (w 0x34c3948b9511be 0x330c1cb4a4391ae 0x23046818d0510a6 0x235c3018bd90ad6)) (q (w 0x266452185d71162 0x266468743979486 0x1cac46085d78e66 0x175a395c0d3072e) (w 0x1cac24080d30fde 0xe5e1658605072e 0x175e0c2817f00dd 0x8260f289370411))))) (q (q (q (q (w 0x2304395c3971119 0xe5c68547ef8596 0x17f41c3886490a7 0xe5c42987ef0f72) (w 0x290e317872a9333 0x21e417687af0eed 0x1fbc3dc85fd10ca 0xe5c4cc885710a6)) (q (w 0x1cac52183250fae 0x11d41c3472b8596 0xd4a1c3c86510ae 0x257441647af87fa) (w 0x17f41c3872b11ca 0x214c43c87ef0f72 0xe1e06983970e5e 0xe1c44585db1485))) (q (q (w 0xe1e1cb82cb111a 0x2b022edc1e5126d 0xe5c1c3887f0bf6 0x1bb416842cb8596) (w 0x25421c3c1e51756 0x21a44d680f9127a 0xb2c06987330bea 0xb9438b439799ee)) (q (w 0x17d417d87e88e57 0x31ec3b447ef8596 0x16a457d85d490a7 0x31c66b487f8b0e) (w 0x17bc670855891cb 0x1e8407c846708d6 0x17d42a982fb0fd2 0x154e16583970bee)))) (q (q (q (w 0x26c22acca610c41 0x189c258843f0286 0x17643f8840710fe 0x1f8423a87e70fd6) (w 0x154c069871908fe 0x1fb243fc2fb0fde 0x11d43f3887f1986 0x34c38c847f0fc2)) (q (w 0x21fe17d87ef0aa6 0x3e443f8cf10fe9 0x34c17d87190f42 0x1fbc16583970bee) (w 0x18bc199872a90ff 0x21fc23d87190e2a 0x17dc06985530fde 0x1d6a2a9c2cb072e))) (q (q (w 0x1eb2395c8f7060a 0x1cac3d98a8911ca 0x154c16585f71182 0x23042a9472b872e) (w 0x134c3d54553872e 0xb2c2fb8c7e8f57 0x33722a9c5530e56 0xbec50b472b89ba)) (q (w 0x1ae23f7c39701a6 0x154c3a589f301e2 0x1f3243fc2cb0bea 0x1fa443f833305ca) (w 0x1fbc1cb82cb0bea 0x154c4f98cce90ff 0x1fbe3f7887f01f2 0x1cf42a98cb9072d)))))) (q (q (q (q (q (w 0x2b0a472c7ef0aa6 0x26bc36183970666 0x21fc3f788e503ca 0x1eba3f7c3971182) (w 0x1f242eb862f065e 0x1ce436b82fb0f42 0xe5c06987150aa6 0x34e16585f70fde)) (q (w 0x263c4608ce30595 0x34c2f985f70f6a 0x33c56c40d38596 0xe5e06586f08597) (w 0xbae1758a7d0f35 0x154e1b684391335 0x1a4a3d7c3f31519 0x1ed627b8cc50966))) (q (q (w 0x2b323f7c0730fa1 0x32c361487f8986 0x24de5a1877e91cb 0x117a4aec0251891) (w 0x1f5a4c7c01f0046 0x32c358499985d2 0x2986347838e9487 0x24da546c3dd1165)) (q (w 0x12b421a493785d2 0x12b626a8d00886b 0x2e3a54ac41d08b1 0x940954ac1839e) (w 0x2e5605689bc9587 0x1241c085750775 0x2e7e0f28b9e9893 0x31fe06580f10255)))) (q (q (q (w 0x9c1b1835f08a1 0x30ca095c0d10256 0x34415b81c7186a 0x4aa619c049004a) (w 0x4ae14e8c3318fe 0x1d92560c0f11581 0x1482619c77106da 0x39c4564c7f86ea)) (q (w 0xfea65cc2c3058a 0xa7c2f84cc38012 0x335e2968620999f 0x3366310858704ad) (w 0xb0265dccbb0721 0x2d2266dc01f0042 0x5ac6534cdf853e 0x10fc2118c5e994f))) (q (q (w 0x24c2670c0c713a6 0x2922498c5670a26 0x90c1614a4989aa 0x339e579803e99c7) (w 0x296263fc1b718fd 0x29b445d4ce983ae 0x301a536c1d70a96 0xa9c4574ceb8112)) (q (w 0x2a0e05b8a82915f 0x2d9231ec38d0c79 0x2dbc15a4b65816e 0x23ec3614cf1872e) (w 0x33de47d86be99e7 0x13ea67dc0c9172d 0x34060be834900fe 0x1de2681c0ad0575))))) (q (q (q (q (w 0x234c3a04d0585fe 0x343e2b485389a17 0x1d8a5f1c42b17c5 0x32c15b4d1591f6) (w 0x1a241c84d178542 0x346e2d686249a33 0x114268ccd191415 0x1ac268ec381186a)) (q (w 0x34863ce8d1f91f6 0x14f2691c5931111 0x1934020453d932a 0x101427d49958c72) (w 0xdcc2224d25897e 0x34a651684de9a4f 0x34a2695c4b113a5 0x45a694c62318f6))) (q (q (w 0x1d408a4d2d805e 0x34c62028af09a5f 0x104699c6510d45 0x1e456f83a50822) (w 0x104622284fb022e 0x2fb256fc5ad0fbd 0xa7c16f4d35853a 0x70c15086a49a6f)) (q (w 0xd2269cc2bb056a 0x7545f24d3b84ee 0x34b60608d2c9a7b 0x318269fc47d0c09) (w 0x5dc32a4c61803e 0x350e0d0896c9a83 0x4fa6a2c29d11a1 0xb3c17080f5079e)))) (q (q (q (w 0x35166a28c39053a 0x351e35681c30d49 0x35261ac835d0a89 0xfea1cbc3970569) (w 0x9b45e24d4b91f6 0x353e47d8d469a9b 0x147250dca1b0885 0x1e2a6a8c35706ba)) (q (w 0x354e3118c7b09a6 0x1eae3118c7b0f55 0x1da26aac4db1a35 0x86c2d74d578b4e) (w 0x59e0b38d409ab3 0x1326a0c16f0691 0x1e2a026c573038e 0x167c30e4d5b8b56))) (q (q (w 0x5dc69d4d5d8996 0x5bc05e811082ef 0x35865c582c49abf 0x17342e983d907f1) (w 0x1b2413981f89ac7 0x189a00ec01d0042 0x178c2214d6594fe 0x2cc614e8b308887)) (q (w 0x33220f4c24f03d1 0x13645244cc98a2e 0xbae19f82ea9493 0x200248ac0d31229) (w 0x15a4497480181a6 0x31062fc8c40925f 0x343a3d7c0230f5d 0x34c4f54d0f8a26)))))))) (q (q (q (q (q (q (q (w 0x277e23f89de93d7 0x253a107c613041d 0x11ec538494f86ba 0x18f62fc863c94e3) (w 0x32e23dacad50f69 0x2cbc6704cb98bfa 0x2c7e2ec8b1e99c3 0x277a49bc33f126d)) (q (w 0x17ec67449df8ade 0x83e2c6820e99d3 0x322269dc17d1a75 0x17ec5364c898192) (w 0x2c7e20f8b1e94db 0x353e14e8d4f0565 0x359e3978cf10f31 0x2a446b4c8fb0d49))) (q (q (w 0xdcc2ca8a1a9ad7 0x2a605484349437 0x27c221ac4770731 0x193c0204d6d8386) (w 0x2e641694d6f8d52 0x2e6614f82df1a6a 0xb3c61c80fb15b1 0x28ce23b8a329873)) (q (w 0x1af26b8c59f0a39 0x842a44d738cda 0x33c38e4d758046 0x38c60a89ca9aef) (w 0x35e62878544982b 0x1e2a6bdc4a10705 0xa5c4e54d7d89aa 0x354e17d8d529aff)))) (q (q (q (w 0x31ec35f84d30011 0x237463c4d818c46 0x95455288cc91bb 0x1ae14e8aa700d6) (w 0x956662869d09f1 0x275a34eca490c45 0xb0c16281db03b2 0x2a96003871c919b)) (q (w 0x2cf2662c8fb0015 0xbec3cd4b3d8972 0x1e541ca878e9b07 0xfa61f483848f2b) (w 0x360a6c2c00901a9 0x304c28e4d878606 0x304e59e894f0a42 0x32ba6c4c94f0a41))) (q (q (w 0x1bcc46d4caf8426 0x94c31946f39006 0x17d45f44d8b85be 0xfcc5f488369b1b) (w 0x1dce3b9877697d3 0x1bca07ec47901f9 0x53416446f3906e 0x2fa61fa8be88593)) (q (w 0x2b9e37b817b15cd 0x363e41c817b15a9 0x11042ef85e302b9 0x13e45f788bd0022) (w 0x2aec08b8ad1081e 0x1020aec6590d56 0x103c1088bef0006 0x193c08b8abb02ba))))) (q (q (q (q (w 0x19c432c86ab0c8a 0x6c40fa400380be 0x846210843e82bb 0x33b2129c2530b7d) (w 0x15dc24c4ad198f6 0x364e20e8a9a9b23 0x8862e6822103e9 0x21c26cac40d09f5)) (q (w 0x130c4de4ccd999a 0x24ca6ccc0bd1b2f 0x223a496c92d0b4e 0x229e46c8303114e) (w 0x27a4694c29f1a51 0x223c1878437114e 0x1ef418887db0606 0xba43ed4d9b91b2))) (q (q (w 0xc3c4538d291b3b 0x2364181888f086e 0x1f6c1518cee914f 0x1e74172862318f6) (w 0xc0c447830f114e 0x21d2453c8d91b36 0xb465f4cef99fe 0x1ae03581ea997f)) (q (w 0xcea67fcbd9177d 0x17f460a4d2982b6 0x349e25f8d26982b 0x366e0038b530dc9) (w 0x229c20e85e71151 0x22a421a84669153 0x279c2364435883a 0x279e20e846c9153)))) (q (q (q (w 0x2dee07e8c3716f5 0x2dde4118b770e95 0x330a61bc0e31abd 0x2ffa6cfc7650b5a) (w 0x30dc4314da1817a 0x14fc2df4da38f6e 0x369e13288bc9b4b 0x180a4c2c9850c39)) (q (w 0x36a6181888b13de 0x21e26d5c42f08cd 0x1ddc6668bcf11ee 0x36b66d4882d05fe) (w 0x2efc2a685570409 0x16b44218b210c56 0xc8c14280470c42 0x70c14f87050c5e))) (q (q (w 0xba43eb82ff0eee 0x11c62a8864808f 0xbfc3bb8d350f72 0x36a43cc8ccd017a) (w 0x11e67f82fb1b5a 0x1d4c44282731a81 0x2efa2abc047114e 0x13c0484b7b96f6)) (q (w 0x85c1148225082e 0x12ac1718d9b0646 0x11545bd819109be 0xa7c310862318f6) (w 0x2dda027c333066a 0x13c19987ab186e 0x36a402385570c5e 0x246083833f086e)))))) (q (q (q (q (q (w 0x333c292854d0af5 0x126425486010c56 0x41c027809109be 0x31ec0238437067e) (w 0x155c31786210c46 0x29e45df404f9b52 0x1ce461b874a8123 0x2440b78da315b6)) (q (w 0x229c3178333009e 0x180a027c557008e 0x2a843cb409196d6 0x13c39b8d530f22) (w 0xbec6d48047114e 0xcd46c540479332 0x64623686f4809f 0x3622112c14b18c1))) (q (q (w 0x8a625f84b30876 0x81225fcc830ea9 0xc0c44345578ad2 0x73c2ab88808af7) (w 0x21145c582c3119a 0x10d22abc707102e 0x4441784411466 0xc62fb80bd0062)) (q (w 0xb0c0cb8a0110f5 0x2e2c31c88bd0aae 0xb432a88670062 0x36406f80db01c6) (w 0x357c08b825d04ca 0x229c2bd81770692 0x5bc3838817108a 0x11c3dd85f7017a)))) (q (q (q (w 0xbfc3bc81c303de 0xcfc5e483030f36 0xe946d384108063 0x340427d80df0022) (w 0xd246af811711fe 0x7bc01888730986 0x2f40b78845114e 0x229c25f83030f76)) (q (w 0xc6502830302de 0xc6018830314d1 0x31ec2698d8518f1 0xc421b81070c46) (w 0x4430a841082ef 0x45c54d84451a02 0x1edc41e886f0986 0x5dc4538c79015a))) (q (q (w 0x10d613683488823 0xe62a80df0005 0x34ec1a482651abe 0x1dbc3b3875b017a) (w 0x229c21a8adb0d9a 0x16b41f68626897f 0xecc52e820487db 0x13c236849f072a)) (q (w 0xfb4501842f1b56 0x364071802d10ba 0x1d340e18d5f022e 0x2b6c14f84370f62) (w 0x12fc63c80ad114e 0xc416b81770822 0x11e08380470bfe 0x2b9c6c780030221))))) (q (q (q (q (w 0x9dc13288a715b6 0x26f463882248007 0xc3d484c30222 0x9741328277008e) (w 0x31e405688a7086a 0xd2416b81770822 0xbec3ac4047914e 0xbec3cb404f85fe)) (q (w 0xc2102c04702ef 0x1e42112c0471aa6 0x2f417d877d0006 0xbfc11282050692) (w 0x5bc16b88a7008e 0x30e407f8b98808f 0x11a07fc2a305c2 0xc3cf4047940a))) (q (q (w 0x1cea001c8a7086a 0x2eb2102c75d1a6a 0x355431182e909a6 0x81400142259032) (w 0x1f5456d80bd0692 0x206410d88a70f9e 0xc4112816f05d2 0xe0238937008e)) (q (w 0x2a444448adb0ead 0xbfc3bd816f114e 0xc60018d9d0006 0x1902023cd2b0c49) (w 0xc44f4416f837a 0xc043aa40038006 0x6f617f87768063 0x299a112c3031a09)))) (q (q (q (w 0xece23986011646 0x206402788dd0c09 0xfb617f876a809f 0x3642208c0030766) (w 0x41c30186051b02 0x6f402784110006 0xbfc39a404f844a 0x33d442b404f809e)) (q (w 0x13543a341bd8006 0x1046181888a844b 0x104221ac3830a75 0x164c42841bd837a) (w 0x155e1528a4a897f 0xc0c3cd8a911331 0xcfc5e4457b809e 0xc0c3aa457b8af6))) (q (q (w 0x1e322bdc57b0c03 0x26640018a9105f6 0x188c26a8b008c83 0x35f4311474b8c42) (w 0x2a4440ccc7b0f57 0x262a440c6411332 0x188c26a8c77026a 0x190444083b318f6)) (q (w 0x6f60de857b009e 0x6f21d9c4dd169d 0x13c19f8881184e 0x894311404f8af6) (w 0x13c3a48c7b037b 0x3442027c0030af6 0xa74166414d829a 0x15ee2fa89c8844b))))))) (q (q (q (q (q (q (w 0x4ba320c1531001 0x19d2440c0d1090e 0x78c30446758622 0x1d7c0d8873c8c13) (w 0x9c56148a78fda 0x324114855291bb 0x27261b6899f016e 0x27c2501c0af022d)) (q (w 0x9ac0ae4a33819e 0x116407487ae82bb 0x39c65d4a4b88b6 0x297620f8aff08b2) (w 0x2f9a534c46f17cd 0x196c2764a7988e6 0x16ba32dc3770d02 0x33c36143cd879a))) (q (q (w 0x1a0625686268b5f 0x2f245a182e3044e 0x1e04361809b013a 0xc143af4aa18b5e) (w 0x16be2d787811542 0x25e2550c4ad0c45 0x16ac00445c58b8a 0x216c001873292f3)) (q (w 0x2b9e05e8c549587 0x1ae14e806b154d 0x28d257fc8d7177d 0x16d46bc4a358ae6) (w 0x1cae26a872a9603 0x2c8e1dc83ff0ba5 0x30aa5b5c72b0c45 0x14fc5df4b778852)))) (q (q (q (w 0x1a8634286a096f7 0x163e306858f0c39 0x2e6613a826311b5 0x2f02613c09b05c1) (w 0x30ae0718c15156a 0x33a4163824517c9 0x1a2261bc1d7194a 0x1ebc1c88035181a)) (q (w 0x7440eb81d502aa 0x11743c282c71396 0x148261cc0e3083e 0x2ec62a4a8d951a) (w 0xde01b8ac498c3 0x7d2562c6110bd1 0x16ac3ef41ad835a 0x32ee13a81f89907))) (q (q (w 0x241af83630899 0x2b7c3af4cff8dca 0x31261b08c489a03 0x2e4608c80991721) (w 0x3aa080c0990201 0x341616382c302a2 0xd4c1a581850641 0x234619588d09a23)) (q (w 0x100431c80330755 0x102620488db0caa 0x11a621880f308d1 0x34ae13182750cb1) (w 0x8624c6c5131319 0x320c29d4d3b848e 0x91407384089907 0x14442878c91058e))))) (q (q (q (q (w 0x27f42a584eb0bca 0x75c1c6863d0af6 0xe3461544098bea 0x1fdc50287a08af7) (w 0x27f62c9851c8c7b 0xd4a491c9171245 0x2efc4414d418ce6 0xa740788a989107)) (q (w 0x287e0658a1e9533 0xd4c1a6832907f9 0x354e26189c6977f 0x67a6aac16509ed) (w 0x83628681d1041a 0x26ea6afc5710c05 0x195c1bc4d79853e 0xe9406f801107aa))) (q (q (w 0x23fc55d84f71aa6 0x130c05e81170222 0xacc2f6881c8caf 0x37c0b181109b03) (w 0x1a240ea8bba9b0b 0x318a3d7c3910f5e 0x4c404b4bbb82da 0x2624322863f012f)) (q (w 0x318e14f8c688263 0x24a2634c26b0d2d 0x12d430e4d898b36 0x194435e4d8b8c1e) (w 0xd3414383209b1f 0x11fc50a4d9186a6 0x35562618d54942b 0x82a6cdc16f1579)))) (q (q (q (w 0x47c4894d9d8092 0x71417c411f8bae 0x19146cd88da85f3 0x368e2c98aae9b37) (w 0x13042c989f70982 0x285448985d693ef 0x13b250ac04901f2 0xa241904d739ae6)) (q (w 0x35026d3cd11069a 0xb5438648b7916e 0x1840148027140e 0xb5636b806900ce) (w 0x1b5e36b8b311861 0x22d601580271169 0x1b9a618c5ef08d9 0x1ac26a0c5d5080e))) (q (q (w 0x107c37a4da99182 0x36b626e86e49b57 0x1b926d7c8f70d49 0xbbc3694db18b5a) (w 0x1b9216ac2d50dae 0x1c2436bc4dd09aa 0x36d606888dc9b67 0xc246dbc6230e11)) (q (w 0x36ce36983091b66 0x36c66d68db10c51 0x1bf44ea88f10d95 0x1a946d884d511de) (w 0x1c49083050342 0x23c616a8029004a 0x32aa6d8cdb51b65 0x9c51c4cab861e)))))) (q (q (q (q (q (w 0x237405684c30056 0x1c6d886bf0ec6 0x106e20d83b691bb 0x28e606f81690221) (w 0x11aa6d8cc5505a9 0x172a6d9c02b004e 0x2ea43694db58b26 0x19c003813f0176)) (q (w 0x1bd40a38db09b73 0x2a9400387631b66 0x2b9c3b14db391ba 0x237455282d5000e) (w 0x2f8c6d686229b77 0x4fc4b889069b5b 0x281c5a5832505c2 0x19c030800705ee))) (q (q (w 0x23a46d6870900d2 0x18403480671b76 0x4d416a413f8e1a 0x2a9409f86d30d62) (w 0x4d636f800711ba 0x18fa09fc0bf172d 0x19ec0888115001a 0x6c4b5831b02f2)) (q (w 0x36e233dc6e30dd6 0x281c181870917c6 0x19c030830f0622 0x1952483c2d500d2) (w 0xb046b083490472 0x13ec0068079120e 0x5ec44a8111022a 0x38c6dd88e9026a)))) (q (q (q (w 0x18437186eb0036 0x1c3b1806900ce 0xb542fb88dd154a 0xac0138a371b66) (w 0x28dc0568db0826b 0x1c3b1802b004e 0x4d609a88dd154a 0x1914323802f0299)) (q (w 0x1bac00d8b7f03a2 0x1a3c12082d50dc6 0x2b2c28f48dd8d16 0x7745d581970dfa) (w 0x19b438188dd0d96 0x1bfc1c8868f0d16 0xac01486e30dd6 0x9041ce80070ec6))) (q (q (w 0x7760bc8d2e832f 0xb240a6800d1329 0x1bf2336c6e30036 0x237629086d3174e) (w 0x3400780111242 0x5446e490785aa 0x241c08980bf0026 0x1b2c0ee866d1022)) (q (w 0x117c0cb81d703b2 0x178c0038763073a 0xb1c1208425084e 0x17dc2f389cb01c6) (w 0x22b4020419785aa 0x5c40888115001a 0x1bac00d86530c96 0x77612082d50dc6))))) (q (q (q (q (w 0x16cc336c5d30e05 0x45403b80790c66 0x65c27581dd02f2 0x109c4e582c7061e) (w 0x1ac41ce80e30bce 0xb542fb80070ec6 0x1ac461182d4832f 0x1c0a0eec30f000e)) (q (w 0x15d445e80771646 0x15040eb86cb120e 0xe040ee82410a86 0xe7401580250dd6) (w 0x65c44d845b09d6 0x127424d80070ec6 0x38c2ff813508aa 0x77655282d50bee))) (q (q (w 0x22f403b80790cd9 0xe7437582410a86 0x1e450981108a83 0x914408867b02ce) (w 0xa6414d82971716 0x241c2a082c71176 0x1bf461b85090d96 0x1b8c375801b03ba)) (q (w 0x65c22d84eb1136 0x17fc09a8455093a 0xb542fb8aa501c6 0xdda0b3c0070ec6) (w 0x241c28e85cb07aa 0x157c37e85071596 0x1b8c375856f1756 0x7761ce802b0052)))) (q (q (q (w 0x1b2c5bf802f0f5d 0x1a0c2d9870303ba 0xe44344868b0c66 0x6c18781670dfe) (w 0x1ac421b839d0dc6 0x116c27384eb1136 0x115424e849b032e 0x2a9407185ff026a)) (q (w 0x1c3b182d50bee 0x1b8c3758d3c82cf 0x774381454185aa 0xe44344868b0d06) (w 0xb5412181db0dfe 0x13246db41db873a 0x5e403c84fb0962 0x1b2c0ed89071022))) (q (q (w 0x179414c829b0a82 0x10dc0b389cb0582 0x116c27384eb1136 0x115424e849b032e) (w 0x2a9407185ff026a 0x1c3b182d50bee 0x65e0b8811482cf 0x1d8c55280e302ce)) (q (w 0x31520b3c00705aa 0x1c3b18167015a 0x1bd20b3c2d5154a 0x25da0edc167116a) (w 0x242438641dd8076 0x11b42f78ad088b7 0xac013800716a6 0x15060b3849d8dea)))))))))) (q (q (q (q (q (q (w 0x11b42f7841d1841 0x9c2a087090982 0x1afc0b386f50056 0x1506003876303b6) (w 0x12742368bfb0e11 0x30c37a802b004e 0x76c35f85410da6 0x59c55280070ec6)) (q (w 0x76e2588db682cf 0x188a2a0c43f13ba 0xbdc38485438dae 0x59c06882b51696) (w 0x19b65a582b48c67 0x1b0c31982fb0da5 0xc24369467b800e 0x101c3a546838c66))) (q (q (w 0xc1435288f114ee 0x122c37380070ec6 0x18cc369813502ce 0x18ce34187090cf6) (w 0x19ee01280270249 0x7d40fb8077007d 0x6c327863f03a2 0x7da00dc2d50dc6)) (q (w 0x1bd203bc1f500ee 0x9c512843d13ce 0x1afc3b184c30056 0x642341c0070c66) (w 0xac013841d083e 0x1840c9867a8323 0x64421f80ad00ce 0x1afc3b184c302ce)))) (q (q (q (w 0x1c320c8c0070c66 0x25b40e4821718c6 0x11fc37389a30dfa 0xad405689bd0dea) (w 0x130c0b3813500d2 0x1d8c0c886330d7e 0xbcc3674217800e 0x1b9c4d186fd0392)) (q (w 0x2b44de86f508fe 0x85c3e182b50566 0x18cc35f84c3026a 0x85e003876302ce) (w 0x350233dc2f316e5 0x1c0c23f86cf04d6 0x14ec37a85870b52 0x19ec05682b1137a))) (q (q (w 0x1afc2618167026a 0x17b434183670c66 0x1d8c5a582f70e12 0x11fc6d546d7800e) (w 0xdb428586e70bd2 0x17dc30986d70dfa 0x1afc0b3813505aa 0xa3434180070c66)) (q (w 0x6c34a46139696 0xfac26f81a10942 0x2d431182bb0c42 0x11fc37a89bd015a) (w 0xdb41b983750dce 0x41c09a86e30dd6 0x1a0c31986bf0986 0x2d2c17b870902ce))))) (q (q (q (q (w 0x85c30980070ec6 0xf8429683b88037 0x2b431182bb0c42 0x9422a89bd092e) (w 0x4d42ff80610056 0xd9c31986bf0986 0x1d8c17b87090d06 0x30f436543e1800e)) (q (w 0x1bf431083eb0036 0x282437a83e10c46 0x17bc5a582f70e12 0x6440148025042e) (w 0x269447b86fc8037 0x1c2423f86a50dce 0x21fc18486f5060a 0x59c09a801b0da6))) (q (q (w 0x1c31986bf0ec6 0x36840ed843e8037 0x76a09ac41f017a 0x2b420f843f17fe) (w 0x6240128027024a 0x4d609a86c70036 0x1c09a83030d85 0x31ec26986e4826b)) (q (w 0x4d4384801b0c46 0xbdc24e8708826b 0x116c5034167826a 0x1a4033806102ce) (w 0x11ec23541678dbe 0x1bd40b380030d8e 0x6c0158027026a 0x10a4237886c826b)))) (q (q (q (w 0x19c09a88e90036 0x281a0b3c06100d2 0x1a403380611212 0x76e0c488808323) (w 0x23a40ed8a631549 0x1840348067026a 0xb5414b80250036 0x1c340c881670dea)) (q (w 0xc0c38441678dbe 0x4d44748167174a 0x6c030806900ce 0x1c17787c28037) (w 0x84209ac01b0da6 0x242409a41678972 0x1b4c17d870d0dbe 0xa7c486401b8036))) (q (q (w 0x6c3028704826b 0x1f0c14b8a188323 0x301c44185bf147e 0xaf4034802b000e) (w 0x6c382870d03de 0x180c38241db85aa 0xec0cb42178036 0x1d8c16a80e3032f)) (q (w 0x6c3828007090a 0x11021f0c6f50322 0x127620f845b817a 0x1bd41f086bf06da) (w 0xf860ed86fd000e 0x1afc5c286210e11 0xf8407e8a670ec6 0xac00381db0dfa)))))) (q (q (q (w 0x1c3438182d5057a 0x3f6083801b0e0a 0x1a4301856b1875 0x3f4373801b0e0a) (w 0x235c61d40fd8e1a 0x76e00d870500d2 0x1c221f0c41f1139 0x1afc1f0c3e118f6)) (q (w 0x1bd400387631162 0x1c140138025123a 0x125424086e70036 0x1b1c0ed86fd0322) (w 0x6c382870d01fa 0x1c5da86c281fb 0x124c3b1848d0d7e 0x184e003801b0e0a))) (q (w 0x16fc003862b0d61 0x1c0c30986e68c67 0x26440c9812c8c27 0x9401386c70c26) (w 0x3f4382806700c2 0x6138036 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,5704785945),(2,14942159955973048942596),(4,14631403667),(5,1196144),(12,382846103521140741),(13,1106041),(14,92366560567303),(24,1134999469436543016),(27,436889297707253777),(30,9740061028098951421956),(31,9740205143287027277828),(32,9740205152083120300036),(35,9335115397541893799956),(37,114910240637065),(38,75264081780615867719270552),(39,1148483880039546905),(40,4169401049959085973529),(47,14942214005766452543494),(53,69521130658562974120345749),(54,102816283893919),(55,95668115996806),(57,102261359853621),(58,53332622319625),(59,22542538801169),(68,14362935495),(69,4353873004192218964018),(72,1121495270107447348),(75,382838407610703891),(81,963870387829194903),(82,124256760553619),(84,117661972979867),(85,959369535638675603),(105,974901),(117,10256777031044749778962),(118,10256777044239291965458),(126,1062962224954400809),(127,7010605021757409927320),(128,963870386017198229),(129,963870386419859607),(130,963870386419851410),(142,53198971810228306418278551),(143,65591346981557735961862278),(144,631424682789077917966160699526),(147,68010047216041584393093256),(149,7969952807180618244249),(152,10779522463165412380332069478347620364107311529988),(153,50033483800596),(154,1148524020402397338),(159,454892702778204165),(160,59380406312996),(164,8523427204579471048872),(165,53332488216599),(166,34636696854536),(171,797232802361991302),(174,508962286250303526),(179,68725584338964),(183,119989614136321549866778630),(187,12080513089),(192,88521357598816),(200,1769607),(202,8781690634858845773990),(203,436889298781020182),(204,88255274428408691668852740),(214,238717171549937702),(220,508963389520125997),(222,1139527817404678184),(223,11419197076555677939049360733958707010131013451780),(237,17114636423),(238,3800358072196287201305),(239,10847144912193109418018),(244,100067035119783),(245,126455515512999),(246,126456052408487),(258,6863013053661456990248),(260,574474000815766656490729963654),(262,250081721620853184141132595235),(263,4169446102449913290797),(264,50583642480660),(267,1900679),(272,4169459583008668721190),(274,104465887043750),(276,16783471070798656966043445651969196036),(280,6494033130149181694050),(293,105015240040582),(294,7933045816470653837332),(296,120409074008211),(297,16040902827),(298,117269937010192386619605008),(299,486444289657053225),(301,71939609518613187676946601),(316,1582186420220897410657437207363590),(317,122105640140007374858846224),(330,454892702174224403),(351,19042611016973841802141704),(352,34088551759894),(356,34636696854548),(357,959366238378827910),(362,1105974),(373,138550948823105),(380,9335083949869669654697),(398,193137688850243785514731831302),(400,869299743993495686),(401,1148522920890466438),(408,102816619552941),(412,17114259615),(414,1144019321196298385),(426,1196099),(431,13221642374),(432,1630354),(433,14161166470),(434,15234908294),(443,11953868503918762827780),(444,11953940561512800755716),(445,11953940565911115702276),(449,125908712857797),(450,116561924391109),(451,1040457420286271638),(452,125358554316997),(455,179226167279687),(456,179227241021511),(457,179227241136199),(459,1116992225336828024),(460,15436677319),(461,15436792007),(463,35666890761363059643064389),(473,76472712533407704160846004),(484,14942340130748496445506),(485,13758513286),(486,130307430506668),(487,14698037382),(488,1196039),(493,46734747738132),(495,70126110225840184923570312),(496,61962429331066541300162633),(500,116561655931021),(502,116559775957057),(503,69219342056131922356371597),(508,12396644407632368042000),(509,13422968904),(510,869292046204256390),(516,20106662764622693335685014427665768454),(517,16711630906),(519,1576312102422495262),(520,138555109081153),(523,123159329734856),(524,114912656949392),(525,554662427121286467593645981832),(538,8707894651365021622436),(540,3726656680788855390229),(545,445906946349367316),(557,46734747664409),(564,972895730300821651),(590,47834460618777),(593,105784588312519601408966686),(598,1139532216055365696),(599,102262970974261),(607,8412670129459619012692),(611,62128917159968),(624,138553499295956),(626,508966138030923824),(630,1648378493627318318),(650,15436906723),(659,1049464621353066677),(667,8707903660212067082409),(670,71335183677927803335647252),(672,608039281713889300),(673,16980287623),(675,495452588020785193),(681,454914145604149284),(683,118210252169363),(684,139095737925676),(701,9408303396187145691161),(711,68726658211932),(712,58830650449961),(727,959372284820365376),(733,8449514108801221181593),(735,16040902830),(736,17047609518),(738,34156250072246625629446180),(739,144295842330118957532808900163662967341062),(747,869290396399902854),(749,69822587350213336656715910),(757,1062977070777917636),(768,138549739921448),(771,136904768659609),(772,9408879933364970578089),(773,136903493492905),(777,8707786550674742124568),(778,205521622862499596563317391364),(793,15436464263),(794,14351864145614343290884),(795,14352044320389790793794),(796,14499438098204019703812),(797,1349301263576909796441479993949771851439849476),(798,105565666148406),(799,14647012050793696116740),(800,427876053152079903),(801,14794766178158820032578),(802,14610172612439680614406),(803,15089733908562725355524),(804,15089787958356128956422),(807,3252489),(808,3350793),(809,14351918195407746891782),(810,14462598659850004201478),(811,30226724546072329909960729),(812,14794640053176776130566),(813,2251609940124371713167009396408324),(814,3763523139640452431888),(816,3252503),(818,972864940955304072),(820,3252517),(822,12147916858),(823,3219755),(825,869292046472691846),(826,463906499706937385),(829,125906229297211),(831,1196111),(832,1139540462392574016),(834,3252549),(837,3252551),(838,3285319),(840,1076457628526428294),(841,14499618272979467206722),(842,14610298737421724516418),(843,216197523877076997),(844,3219821),(845,15053020595190753755202),(846,16980287584),(847,14462679743887837822992),(848,2761029),(850,11543920684),(854,11275485224),(855,1837520880809984030),(856,2080914),(858,15302017124),(860,14362493014),(861,1819515279467397166),(863,14228275284),(864,12080791604),(865,12886097984),(877,140203706032303),(880,12215009334),(886,13356163251),(888,16644194424),(889,529870376669163829950157144080),(910,10201743384),(917,1139532216055037976),(928,16912629884),(931,119860459012136),(933,139102516519024),(945,15033581664),(948,119860459044908),(953,9150652539580336504876),(962,423386199433338905),(965,119860459110452),(970,7416487432919978786868),(978,70125962651881547731435656),(981,1139527817404776500),(986,118780872923781789446062112),(993,12483444794),(994,138550948364341),(996,140203236270255),(1001,11953940565911115702281),(1003,12483231802),(1007,119860459208768),(1010,119860996178004),(1015,125356808290357),(1020,120409073868934),(1022,120409073991814),(1024,34088551882774),(1026,140200283398314),(1028,17047437516),(1030,869299193298362528),(1034,554626153516774707917492453380),(1036,139102516576308),(1038,8560320698774942449828),(1044,124259243802771),(1050,508963389520060457),(1055,14631403632),(1057,136354073247864),(1059,138553096503420),(1061,531454995149824019),(1065,139102852055084),(1072,139103590588621),(1087,53332153114677),(1089,1884262),(1096,8449599696438547857609),(1097,53332421566496),(1098,436896996973273119),(1099,508963389318815791),(1100,4353823461296977666073),(1101,391858252256043033),(1102,4612140935321771196489),(1103,62129654865929),(1104,139104060448981),(1105,2150158270771006118228631549427716),(1106,864796144299327633),(1107,8412580083309285474341),(1108,1049465171444646038),(1109,120410953269398),(1110,1582191373794258791636246970105860),(1111,124259512311955),(1112,16711852185),(1113,207996898847158477818741964804),(1114,14430150791),(1115,8301904123566503477382),(1116,117110136406169),(1117,495452587550883862),(1118,193140408490553001469529890820),(1119,990910679572750483),(1120,17114341559),(1121,118761685950662),(1122,4353927053985890885673),(1123,2072685),(1124,17047134356),(1125,1071983720276500646),(1126,19608202219155280939571775580621897732),(1127,53332622876737),(1128,9408708772937214402707),(1129,14295670931),(1130,972895731307823254),(1131,16711999717),(1132,2089023),(1133,2150158270771006118235229424582662),(1135,16711868629),(1136,1044961020786139300),(1137,139102919499930),(1138,864790644526325824),(1139,136904567349449),(1140,954858789118541908),(1141,136904768561305),(1142,8412530542063915925548),(1143,139103590645933),(1145,7859218283048077516936),(1146,69218419556783805007446152),(1147,16980418733),(1148,7121258459103539544200),(1149,12147957907),(1150,136902687924377),(1151,53332018757652),(1152,16979435613),(1153,136904567234713),(1154,47834460618772),(1156,17114341563),(1157,16912957485),(1159,139104060350560),(1160,2150175607069896720337866078683142),(1161,869295345141883030),(1162,34088551882790),(1163,247722721268752392),(1164,8560262138231461576838),(1165,140203706032311),(1167,56631627382820),(1168,30240126828564),(1169,12961311734123777020668210853762367492),(1170,8560158544446727987336),(1171,8523368657784919367830),(1172,508966136889843753),(1173,1040449725517078678),(1174,1139538264577581261),(1175,1040457421158719657),(1176,9335092958718527447213),(1177,1062977070912282820),(1178,6715425583124864860180),(1179,12483723329),(1180,138551351410741),(1181,57430728741759516167766150),(1182,106115422937238),(1183,1148524020670529670),(1184,1148524019462701190),(1185,102266124640309),(1186,140200283398294),(1187,2072669),(1188,106115624198313),(1189,16980344941),(1190,8707908163813708046537),(1191,250093812170447533423001124868),(1192,17047175221),(1193,531476438915391510),(1194,508966138030718993),(1195,508966138030858257),(1196,1744450650320982405170890815881220),(1197,59380540940324),(1198,905319193217540233),(1199,990912329042010308),(1200,69822587350213885338714246),(1201,124259244089522),(1202,1040457422299799716),(1203,1139531116543770772),(1204,9335169524312118607992),(1205,193137991266184144307630505990),(1206,12550840484),(1207,869299193029795985),(1209,2072787),(1210,106115422937242),(1211,463901000940683272),(1212,1067479020399337619),(1213,64874877435911),(1214,463904850171019305),(1215,1040457422434017446),(1216,968374537145335961),(1217,18777556473198315224145453590945931270),(1218,563009333827960868),(1219,12483649703),(1220,531457195314110505),(1221,119861130395734),(1222,1062976521021759652),(1223,64877494984711),(1224,16711950489),(1225,328785314934104084),(1227,1040457422434099401),(1228,12483231809),(1229,454914145604149268),(1230,454911396825079828),(1231,454910296172298260),(1232,508963389520060452),(1235,486444290798067748),(1236,7969961829224420925593),(1237,486445391383535689),(1238,139650191532151),(1239,118209782268051),(1240,508960090381426720),(1241,508960089106317320),(1242,436895897998401561),(1243,17047175293),(1244,1031423832416952468),(1245,125906229543081),(1246,50583374045204),(1247,1040435979809603753),(1248,16711753881),(1249,136904701575369),(1250,117110136520857),(1251,53332488618009),(1252,250093207523070283724399869958),(1253,391847256133091353),(1254,91812442480648),(1255,136352327729205),(1256,118211594469399),(1257,414377898519330836),(1258,454893802491289620),(1259,1582191373794443236556237485244420),(1260,67626139820052),(1261,91818415226921),(1262,563003285440184340),(1263,8523364146487770816665),(1264,454910297112125460),(1265,382835107532316680),(1266,7969952814327443783833),(1268,17047126081),(1269,30240126844950),(1270,16711852233),(1271,9298280537558256099353),(1272,102816485245076),(1273,1040435979809530006),(1274,106115624181929),(1275,4612194980717128228917),(1276,17114292383),(1277,391843405828882440),(1278,563012082607079492),(1279,8560194570494699421841),(1280,454910296507842580),(1281,17593863921672),(1282,17114292407),(1285,531472590490353686),(1286,67626139820100),(1287,62870636635070971071570060),(1288,140200685731974),(1290,64987179264699294119305350),(1291,1148518520494489624),(1293,4169419074803962847252),(1294,995415928669397190),(1295,6752323570481449033864),(1296,118761685459091),(1297,4612172460519632576532),(1298,50583374045252),(1299,680108418610380838),(1300,106114684551231),(1301,1040457420286353577),(1302,995415926924337330),(1303,279798025256529416402686427142),(1304,17047715893),(1305,959369537115160723),(1306,9187541524126652276905),(1308,436879402505281556),(1309,17114316911),(1310,1148522366168072240),(1311,140203706032315),(1312,414377898519330841),(1313,139650124685461),(1314,106115691372688),(1315,106115154411564),(1316,139103053717600),(1317,2393576901411878191349221695012880),(1318,563017030879158357),(1319,1076425189040603174),(1320,6862981524623493202060),(1321,1582191373794258791633498526580740),(1322,8781695141208057897161),(1323,1148524020133920928),(1324,531485236082286630),(1325,16040427691),(1326,1349355714737853091205345470804717856746422276),(1327,140203705983159),(1328,224306144018503),(1330,486444290798026772),(1332,1013430876867567812),(1333,1139541012483276844),(1334,7969961774242463146025),(1335,1040457422098325673),(1336,123709487784086),(1337,2292174757820739162940200003551238),(1338,4169401049958951755801),(1339,6510215189),(1340,1121517267924459716),(1341,4169419070954866581540),(1342,138551351525429),(1343,9335119980317432512564),(1344,508960090381426713),(1345,50583239565331),(1346,328789163828871193),(1347,436871705521192977),(1348,139102516592694),(1349,463926291654434857),(1350,18112780208601085385666925855263211524),(1351,109406776270916),(1352,102816485318825),(1353,123314344747336099095494722),(1354,950324398870159430),(1355,12282405028),(1356,8486326532155280400531),(1357,53332018872345),(1358,508967237542551600),(1359,9408911387633861918745),(1360,139102516674624),(1361,2089071),(1362,10201653272),(1363,7896030720147173081237),(1364,486444291670253609),(1365,2271892346101135253292025345753104),(1366,17614096571487847502423012084151386128),(1367,563009333223923732),(1368,50033483989012),(1369,869295345007591558),(1370,17113669695),(1371,75318694191124),(1372,1062976521022054601),(1373,53332421550100),(1374,62129588445220),(1375,136352395354232),(1376,824258247879974951),(1377,139652205051969),(1378,4612217497064990793778),(1379,968391031967523014),(1380,973055026759360682935169073188),(1381,119687825596956837415600194),(1382,50583374045237),(1383,5704925217),(1384,16980328626),(1385,508931499656265736),(1386,6510207008),(1387,4169419062158102487081),(1388,11946573958),(1389,508942496181854240),(1390,12886425725),(1391,9335119974268373672000),(1392,7583948848),(1393,436899747496984607),(1394,12282405012),(1395,436896998315450393),(1396,531481385576480803),(1397,436900847009046560),(1398,819722210310119483),(1399,8264956587270854148140),(1400,153826074712310752356334116195437035700228),(1401,26391030841349),(1402,90712930852902),(1403,62128917282833),(1404,59380406231075),(1405,864785694038827049),(1406,819754096349077556),(1407,17114800357),(1408,531486885618180166),(1409,22541666254865),(1410,1076422440597069897),(1411,1260140483612286810789112826616193675690033156),(1412,1148524020133937302),(1413,4353697344013394501654),(1414,508966138701799465),(1415,53327991848980),(1416,454889953395154949),(1417,12147916837),(1418,98531808194118316653608998),(1419,2028404384168011847711556643110916),(1420,19607695129203419520865495694713159684),(1421,247724370804678691),(1422,8052280037359399938320097612021766),(1423,1260132316336918792846868206885571883733925892),(1424,124259512541362),(1426,564532698138107373520033136656),(1427,1062976521022021796),(1428,69219341839917902650318868),(1429,7584186447),(1430,100063477383175),(1431,6174711875),(1432,12148170806),(1433,6510313551),(1434,563017031214661709),(1435,508936997617082376),(1436,436879402505281544),(1437,116560380715092),(1438,68725584339012),(1439,220690126978818056),(1440,12148170864),(1441,12886425653),(1442,99517816045592),(1443,454910294360227845),(1444,125906229543085),(1445,12148170810),(1446,436889300727177233),(1447,981896881436541108),(1448,136123913954144765874656359839850557390852),(1450,531457195313979417),(1451,59380809375812),(1452,7121163823029634252808),(1453,8707894651363544965293),(1454,61026049794084),(1455,4501537032622934736915),(1456,184661330094096389),(1457,22542136057861),(1458,46733808017427),(1459,124259512262803),(1460,119686534117683002794442758),(1461,139102516346904),(1462,4612235519711112863829),(1463,136351590015096),(1464,100617461989524),(1465,125906229297196),(1466,532377692804023234221657227410),(1467,8117540288163510395014),(1468,486444291267928132),(1469,2089063),(1470,8560329705973257519272),(1471,436871705521209361),(1472,12147916947),(1473,463901001410486280),(1474,4612194980717128228937),(1475,959369537115160729),(1476,9777152703221035737092),(1477,14499438109751106387972),(1478,4169428086949006385193),(1479,100617462005910),(1480,100066363891861),(1481,138551351017525),(1482,81919790997589),(1484,18777495598732707710884511605890203654),(1485,69219341839917901845012500),(1486,212947450041573385342862540804),(1487,1040457420286271634),(1488,160627567726412864958653021312499385942020),(1489,7859258841836089974932),(1492,104466155479194),(1493,1040457421292904614),(1494,119860459159610),(1495,4169292959168036372505),(1496,16711983273),(1497,508960090381426753),(1498,508960089911664705),(1499,16711950549),(1500,959368987359223866),(1501,22541666271249),(1502,9371972926721148485729),(1503,869295344739156102),(1504,495452589698629654),(1505,3726625139097782788121),(1506,508967237810782253),(1507,16980484301),(1508,16913006645),(1509,16980410540),(1510,106114214789265),(1511,454916894383218713),(1512,17114644673),(1513,11990680904179520684036),(1514,4169428084752130842692),(1515,1049464070926041191),(1516,16711999657),(1517,9187487472685860192329),(1518,121501874036756),(1519,2150185509078721673959301611405318),(1520,436889299586457625),(1522,1582191373794627758048966672064521),(1523,990910679707459780),(1524,117655663714383),(1525,71335183677961896250147016),(1526,99517749108905),(1527,508960090515644448),(1528,108309143920738),(1529,534852968530387144605004767330),(1530,68726725304412),(1531,463918595744276488),(1532,7969961829221131354137),(1534,116558433525781),(1535,68725315903508),(1536,563009333827960900),(1537,139104060399829),(1538,454910296977907782),(1539,9187519006128649715880),(1540,382819713698390024),(1541,118780098020886115820675078),(1542,973046562987099060803037364230),(1543,4353895519991534002198),(1544,3800421139085892444185),(1545,170157966688113974223202846770516189036548),(1546,391851654649405465),(1547,4353823453049633685526),(1548,4353895502396998885398),(1549,3800421132487614603289),(1550,3209981194294838632456),(1551,1044961022799544357),(1554,563012082741321764),(1555,855786745484189843),(1556,106115422937264),(1557,9408303396186944364569),(1558,130307430449349),(1559,1040432131183288470),(1560,118210789007510),(1561,8412616112100734443564),(1562,14295916678),(1564,19607877717934596599143690807701348358),(1565,17114644654),(1567,463901001544704022),(1568,463926292795432998),(1569,118210789040275),(1570,118761685827763),(1571,9335047916675745087540),(1572,69218973125754595669385362),(1573,106115422937254),(1574,1117010918376923256),(1575,1040457421293019305),(1576,136351724232824),(1577,534854781218009700555769921681),(1578,436896996301938708),(1579,8449581680390569533588),(1580,508942494772543524),(1581,90712930852872),(1582,486445391383207977),(1583,119988322805682997972582406),(1584,436896996302168089),(1585,1148524020402397354),(1586,563003285440069652),(1587,486444290798067732),(1588,508931499656159237),(1589,12147007509),(1590,6678284364016685645909),(1591,6678284364016685686869),(1592,50583239335955),(1593,454910294360268805),(1594,486444288650321940),(1595,1139532216055283766),(1596,12550840468),(1597,2072781),(1598,563012082606833700),(1599,454917444138770437),(1600,810740296265924657),(1601,567044850345175619681226358848),(1602,15952379012785535331404239574199746564),(1603,9777071615334374490116),(1604,118780356360881986638880774),(1605,34155881083312061513277465),(1606,1076422439858675760),(1607,1148480033896603696),(1608,54429986775078),(1609,623986464673543693777091616793),(1610,328789163828887577),(1611,17047724250),(1612,981896881100972090),(1613,4353679326865300561939),(1614,954863738464436370),(1615,118211795796121),(1616,99517413531796),(1617,968389381894627481),(1618,463904850170945558),(1619,123616244075262640916799494),(1620,1031427131153162388),(1621,842270998531506239),(1622,824256599484997779),(1623,49515893028487522547644576202355933219),(1624,7121226933356324978832),(1625,117110270763161),(1626,6510329877),(1627,4353895523839958990921),(1628,14456936645536870513363243336462368772),(1629,508929300431511560),(1630,508967234253758473),(1631,8560226109437931724809),(1632,125906363785385),(1633,119860459274312),(1634,12147957872),(1635,9335119972063175688236),(1636,1067479014090604588),(1637,125358956970084),(1638,139104864895072),(1639,124258908332213),(1640,124258908332215),(1641,106115422937111),(1642,123158187999285),(1643,139103859155109),(1644,1139466235625775145),(1645,4161200135),(1646,119860458881048),(1647,125906632220845),(1648,14647129172423903354886),(1649,4353931535042644164655),(1650,138551350526005),(1651,653654103178505948025053118473),(1652,495452590638030889),(1653,75264155698214695773585576),(1654,14631403698),(1655,139654957080672),(1656,136351589802104),(1657,105565264224320),(1658,139104865656952),(1659,116560380502100),(1660,139654957080789),(1661,454910295165779973),(1662,17047724245),(1663,990911779286196428),(1664,9335119974268372779052),(1665,12148047893),(1666,688330328327437770552456183826),(1667,139094999711780),(1668,1035945574925262912),(1669,138552760770684),(1670,139652338999399),(1671,1040457421158686884),(1672,869297544232116358),(1673,9408348437680977616937),(1674,123157450268768),(1675,99516809420947),(1676,118479084213250051027828758),(1677,139102986543277),(1678,8449581680389965119622),(1679,17047134361),(1680,17046904884),(1681,139646366228581),(1682,508960089911697440),(1683,454916894383251476),(1684,7084410014100092207265),(1685,121198982731834944844447750),(1686,382828510462550021),(1688,1260143205206608170497214324796108801478541316),(1689,2760969),(1690,100617462063273),(1691,104466155479210),(1692,99517144924204),(1693,12483698859),(1695,16711868617),(1697,12550840357),(1698,855786745819996313),(1699,815242252061605928),(1700,64878568857667),(1701,109963310735432),(1702,508967237810921517),(1703,824258247879131176),(1704,7248584771),(1705,53332018855961),(1706,53332622876703),(1707,9335119980317432447020),(1708,130307430383661),(1709,8744788135111843749940),(1710,563017030409297997),(1711,16711983305),(1712,973056536625236998775969464324),(1713,101553938307238249435103248),(1714,9335083946572611223604),(1715,136347495333912),(1716,99517346291756),(1717,842272647463247916),(1718,842272647731814548),(1719,12949938620908582281220),(1720,563005485335814212),(1721,1328622920084013102),(1722,64878099054599),(1723,959366236633997336),(1724,125906632220841),(1725,125908377182299),(1726,9335047913926362038324),(1727,391847256401567769),(1728,8560320691077555593380),(1729,138550545711169),(1730,30238650343444),(1731,16912908353),(1732,563012081197359145),(1733,68726725288027),(1734,544987237797503046),(1735,3006729),(1736,869297544030847110),(1737,116004986986521),(1738,508960090381090833),(1739,53332153114644),(1740,53332153114649),(1741,1260129592748613435352230889170429229203062790),(1742,8560194570494699405465),(1743,9335119974268909715500),(1744,68725315903513),(1745,4612194980716792684564),(1746,16040444007),(1747,7121285478501676425350),(1748,12953510034),(1751,139103590039596),(1754,563012083211083856),(1755,14765056124)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb54071817b0229 0x11cc3b186f50d07 0x6c3828007090a 0x1a4033800311d2) (w 0x2edc37c46d780c2 0x1b5c46a86f50d06 0x184c001803b11d2 0x18401580270dce)) (q (w 0x3f4361806900ce 0x184e00d8705000e 0x15ac3b185bf153d 0x12241db83bb0826) (w 0x9400188e906fa 0x1a403380610056 0x6c38280070d62 0x1e942b5863286fb))) (q (q (w 0x1a4030802b004a 0x9cc1be86c7092a 0x1c1400386c30e06 0xdf436389910036) (w 0x3f436182730c26 0x1c0c00d8705000e 0x2f64608888281fb 0xb54373801b0e0a)) (q (w 0x6c5ec870486fb 0x220c61582d48827 0x104c61d45bf8826 0x3f436580690e1a) (w 0x184e61d86b081fb 0x18ce00d88b10e09 0xac0128495076d 0xf8c1f3801b0e0a)))) (q (q (q (w 0xf84373468381fa 0x76c38643e18d06 0x120437a83e10dfa 0x1b1c31986bf0322) (w 0x1c3b1801b0e0a 0x306c60386fe83b7 0xb5415e802b03de 0x1b2a1f0c01b0e0a)) (q (w 0xc1c369804d1b12 0x169c2d587090d9e 0x3f400d87050052 0x101c0ed839d020e) (w 0x2932014c0070ec6 0x1bf42c3889d0bbe 0x3f41f580291b6e 0xa638180070ec6))) (q (q (w 0xe3436585bf0d61 0x13616a80071836 0x1bfc20981970d95 0x29e437a80e3009a) (w 0x23a407e83eb07ce 0x18403480670052 0x76c16a801b0e0a 0x184a014c0070ec6)) (q (w 0xa437383b90ad6 0x1a40158025000e 0xf8c1f3801b0e0a 0x123c1db402981fa) (w 0x6c382802b004a 0xa407e83e307ce 0xf8c1f584fe809b 0x116a07ec02901fa))))) (q (q (q (q (w 0xf8437e819786da 0x1bd420f804d0dce 0x1c24286bf08f2 0x6c3828493154a) (w 0xdf436541db8052 0x2a9435f86f503b6 0x3f4249848508f2 0xa400d8705000e)) (q (w 0x235c4414029809a 0x3f629f857c809b 0x15e20edc53f0731 0x14fc1cd43998a7e) (w 0xf8e28988828737 0x220a1f5c53f0a29 0x153444144138a9e 0x144e2ad888288b7))) (q (q (w 0x220a28ac55f1105 0x1584441454d8aba 0x156e2b188828a9f 0x7b20f5c53f03d5) (w 0x159c44141ed8a7e 0x157e2b588828abb 0x220a2b0c56f1105 0x15a444145638ada)) (q (w 0x15962b288828acf 0x220a2a8c5511105 0x155444141e583ca 0x15a62de88828aab) (w 0x220a1cac3951105 0x79c44141e383c6 0x15ae493888283cf 0x220a2b6c97f1105)))) (q (q (q (w 0x14dc441456f92ca 0x96e12d88828a6f 0x220a2bccb271105 0x2584441457d9572) (w 0x16fe5be88828b7b 0x220a309cbd91105 0x24cc44141498292 0x1a0e52a88828c67)) (q (w 0x220a363c53f17a1 0x2eac44146cb8f92 0x1b4e49588828d9f 0x220a0cac1951105) (w 0x8244414387870e 0x1b5e4ef88828413 0x220a36fc92f1105 0x265c44146e394de))) (q (q (w 0x1b9e4f988828dcb 0x220a375ca2b1105 0x14fc68446f59196 0x176e2ed88828df3) (w 0x220a37ec9311105 0x2e7c44146ff99d6 0x1c3668788828e13 0x220a3d2cc4f1105)) (q (w 0x30bc44147af937e 0x20464e188828f93 0x22a2436c92d1105 0x14fc03548818a7e) (w 0x22764c6888280d7 0x94a304c6091105 0x14fc54c42538a7e 0x1c1600d87048a7f)))))) (q (q (q (q (q (w 0x123c23c837d0d71 0x1a4033848511d2 0x644249871d00c2 0x1ad21bec705000e) (w 0xdf435683e1032e 0x23a41fd871d083e 0x121424784930d72 0x184003819108f2)) (q (w 0xdf6382806900ce 0x41c1be8bdb0e09 0x9420d43e188aa 0xdf401480610056) (w 0xb541468c18804b 0xad405685408837 0x38c2fe855f0836 0xb545e186c1083e))) (q (q (w 0x1c14003837d0ec6 0x1ab438286b50c06 0x184034806711d2 0x357c00383e107f6) (w 0x1c1f083fb0e0a 0x1c1423e802487c3 0xdf464587628837 0x106c1fd800b000e)) (q (w 0x23a401486b50712 0x1c030806900ce 0x9c6188b488837 0x2b4c35240278056) (w 0xb540eb800b004e 0x239c1fd803b009a 0xf8435c87050836 0x264a013c0070d5a)))) (q (q (q (w 0x7e2015c35302c2 0xc361802b04ba 0x1b04061803b000e 0x1341fd81d7004e) (w 0xf8435c841b11ce 0x1c356870505aa 0x184034806711d2 0x942b88388804f)) (q (w 0x1c14014849511d6 0x161c55185ce804b 0x130c21e402b8c42 0x107c1b6837d0ec6) (w 0x64400384810d72 0x23a401283fb0e0a 0x1c030806900ce 0x2d240918cb08713))) (q (q (w 0xf860348061056a 0x16a420dc2f70e81 0xac41a9853b0516 0x1c03480610246) (w 0x19ec1f08b4b0bda 0x1c1430283e11696 0xc146d787408517 0x1ad414586c10612)) (q (w 0x9401483850712 0xa600380270e3a 0xdf43b18bb50015 0xfec01480070d86) (w 0x1a403388e9004a 0x1c013871d00c2 0x1f5a013c543004b 0x18bc18783251afe))))) (q (q (q (q (w 0x1b0c35888b10e3a 0xb5401387410606 0x22d435c87050036 0x85a00dc025000e) (w 0x9600d87050ac6 0x1ae4474838d1809 0x1840c88481091a 0x15cc35a806900ce)) (q (w 0x15dc1fd8407004a 0x6c3818705042e 0x9e003837d0ec6 0x15cc35a89ab0049) (w 0x1a403388e907f6 0x1c1410b857700c2 0x1d02014c0070036 0xa42c385930c42))) (q (q (w 0x6c2b986b50e06 0xa63828217000e 0xa445a857b0d71 0xfec01282d50d62) (w 0x6c013871d0aee 0x1e10b8705000e 0x1b0a00dc26b0b99 0x2eb2012c6c105f6)) (q (w 0xd941e583cf199e 0x94174800706c6 0x2ec5874025867e 0xa62448450804f) (w 0x2152030c01f12b1 0x248c0894067897e 0x2ba2034cb030076 0x13645344191871e)))) (q (q (q (w 0xf8c2b28538842f 0xac648487f08517 0x1c03742d58faa 0xc86003832080df) (w 0x24ea1bec0070d21 0x1c49f4389800e 0xc8e003832287c3 0xf2a125c0070495)) (q (w 0x1c3fe43cb800e 0xd8e0038362897f 0xf3a2a0c0071231 0x1c1b243cf800e) (w 0xd7e003835e86cb 0x1fe22a1c0070ce5 0x1c5594563800e 0x15ee0038ad88ae7))) (q (q (w 0x25022dec0070b79 0x1c0904673800e 0x19ee0038a108243 0xff20abc00702ad) (w 0x1c16543fd800e 0x82600382088597 0x176a2ebc0070bad 0x1c61a45db800e)) (q (w 0x1c0e0038d1c8d23 0x2dda382c0071a21 0x1c6c847f9800e 0x47e003811e8ffb) (w 0x369a441c0071429 0x1c5df48a9800e 0x1e00388b6916b 0x22de26e84d5107d))))))) (q (q (q (q (q (q (w 0x7e2465c2d51111 0x283a10ec1f7043a 0x1c43748d58512 0x5fc2a140078fe2) (w 0x1ba46bc7fd0e0a 0xd341248159011a 0x237618f8c290493 0x1edc474c8c11111)) (q (w 0x2d94064894e91d7 0x23c634e88728193 0x6b2483c6c70099 0xbbc3e741ad84d6) (w 0x335443a862f064a 0x44c0b689d6921b 0x230443a416d822e 0x24762458c489233))) (q (q (w 0x25d41a6828102ad 0x188a491cc29063e 0x234c3b1492789aa 0xad415087629257) (w 0x228a496c90d0f22 0x24c2f1850d1562 0x6843b18abd0a3e 0xdcc37b88071072)) (q (w 0x21d2497ca6506ea 0xa8406a493191b2 0x24bc49dc2b31267 0x24ac427892d015a) (w 0x2fb2497c90d0f22 0x24bc2cb876f1266 0x24343c8892d1256 0x21ac49989ba925f)))) (q (q (q (w 0x1e44495892d125e 0x34543c8492b921a 0x24ac437492f921a 0x11c42b5492b925e) (w 0x9941898348927f 0x25661f185f09283 0x213c001892f0e4d 0x11a61ca846892c3)) (q (w 0x17c24b2cacf0691 0x23c44b049718a0e 0x15fe2bf85be92c3 0x21ca48cc9190f61) (w 0x86c5e5497f8c46 0x10fc4988614931b 0x22b45cc81f49263 0x2c0c6c28211157a))) (q (q (w 0x2f44cf837306ea 0xc9c0f586d29323 0x1ec407d8557135e 0xdb421888251322) (w 0x2f44de899f10ba 0x201c41c81a115de 0x1e444b087eb0dee 0x213c4bf84b1121a)) (q (w 0x1d34497872711e2 0x3ee3b180931256 0x2bc4451823f0b09 0x69c5838b19102a) (w 0x20e44c88c731436 0x361458186f7100e 0x178c2f389d90422 0x21aa0f5c5f7087e))))) (q (q (q (q (w 0x1ec405681eb11ee 0xa8407d8a970572 0x1e443b787630126 0x25fc2588873121a) (w 0x24bc39388f1109e 0x32aa07dc92b0e9a 0x205430a87cf046e 0x2c6c34b843f0262)) (q (w 0x20e42fb8b031b0a 0x2f410d86f7100e 0x12c44b087eb1232 0x1c9c478884f12fe) (w 0x1d3407d826b125e 0x1e4415080931256 0x1a5c49841eb921a 0x327405e87b11606))) (q (q (w 0x1c9c07d826b03d6 0x20e44bf84b1125e 0x24ac3a6890d0f22 0x3ee43788f1109e) (w 0x7ae30188810099 0x27c0f5899b10d5 0x25fc25880d50132 0x1264496884f017a)) (q (w 0x23c441280fb10e2 0x2f45ee41eb8e4e 0x7ac69f885d109e 0x21c44bf872711e2) (w 0x3ec438860501f6 0x3ee48687911a2a 0x13a0f5c1b114f5 0x33c381423783de)))) (q (q (q (w 0x88c52d455786c2 0xc94631834b0c5a 0xbdc205422392da 0x1a5e06684508817) (w 0x8262b080490411 0x2b1237bc48b0e05 0xe542324727852e 0xddc35083f88e9b)) (q (w 0xd432246a187aa 0x3ea3b1cb1d03f2 0xa94656476f8606 0x1ec607889448f23) (w 0x175c0f0811d1225 0xa1413e806e823b 0x3ee17b80fa84fb 0x3ec3e7890910e9))) (q (q (w 0x3ec3b787ea81f7 0xa161c5851481f7 0x13ea3b7c5931309 0x1512200c401098a) (w 0x21222a2c3f307ee 0x178c2a247cf96f6 0xec1d5454588b2 0x201e1f983f10fd7)) (q (w 0x20561f983f11809 0x13ca412c0e308bd 0x20ea41cc0fb0982 0x124c41c4815902a) (w 0x3ea41cc3f507e2 0x2f4c1bd448f891e 0x1f8c0c4834e86f7 0x20f4570825d04e6)))))) (q (q (q (q (q (w 0x3e43d48801061e 0x20dc214846701b2 0x20dc54a844c869f 0xfcc243821709b2) (w 0x51456a421787ea 0x13661fa83f109e6 0xbf405681270fc5 0x6941bd4127855e)) (q (w 0x109c06c8127036a 0x116422f88450bce 0x3ec243834f042e 0xfd41f9843709b2) (w 0xd9c3fd83c10dd2 0x20043d4412781a6 0xc3c53880d901f2 0x13ca0d2c8490c5e))) (q (q (w 0xfc441e85cb1202 0x2cca10bc3f507ee 0x85c422834f8982 0x20cc5f481a501f6) (w 0xe9c0168033024e 0x34c3f587210756 0x2112093c3f307e2 0x12c42c385930c52)) (q (w 0xfc441e84f30b96 0x20f20d2c3f507ee 0x18cc1bdc5871656 0x1f3c0d2883b0ace) (w 0xe9a0d2c1270e8a 0xfcc1f881a506ce 0xdb429b883a834b 0xfcc1f883a706ce)))) (q (q (q (w 0x13660e2889c884f 0x20ec2c988a11089 0x1d9c213883309b2 0x2cac570858704da) (w 0x3ec09387450f9e 0x1f1a136c83d034a 0x211442482f11212 0x69407d88a1084f)) (q (w 0x6961bd826d0fc6 0x1d1417c83050ecd 0x20ec1f18367024e 0xfc41f983a706da) (w 0x109c3e781a51066 0x1452093c26d0fc6 0x2433f41a5872a 0xbe62d3857c84db))) (q (q (w 0x3ea1bdc2730ba5 0x121407d44278906 0x11e623c80fa8907 0x3ea242c49301f5) (w 0x136c07d4487890e 0x135e26b80fa8927 0x3ea20ac41501f5 0x11dc07d44918922)) (q (w 0x11ee23d80fa88ef 0x3ea237c46f01f5 0x13f407d41898312 0x134626880fa89b7) (w 0x3ea269c4d301f5 0x62c07d41838306 0x61e0c380fa8317 0x3ea27ec4ff01f5))))) (q (q (q (q (w 0x140c07d44ff8a02 0x3ee28280fa8a03 0x105a270c4ef09c1 0x13bc24c441789de) (w 0x137e27784de8933 0x64a271c4ef09c5 0x13bc0c7419389de 0x126e277849a831f)) (q (w 0x125a24fc4ef093d 0x61446a449789de 0x11a623f846889df 0x3fa281c5f9196d) (w 0x6a410640ff9a8a 0x141609389c8841b 0x233228ac5fd1495 0x17f452e457d8bf6))) (q (q (w 0x195e0b886568c53 0x188c24984d304d9 0xfcc6c64217842e 0xfcc2a2467f87ea) (w 0x18122a2c5f907ea 0x124c31245f9890a 0x1f1e23c86048dd3 0x13f23f5c2591b49)) (q (w 0x9b2047c4ff011e 0x23c27ec4d709a2 0x18ac0af825900de 0x11bc21484670c5e) (w 0x20061ca8ac68ff7 0x11323fdc7fb1091 0xfc46da444d89fa 0xf8c4a644fd87ee)))) (q (q (q (w 0x164c592884f8aba 0x17402d80590b0e 0x21141e283c30782 0x49c40f87cf042e) (w 0x344025485d9656 0x1c0c1dd83b5038e 0x109c2ab83810ade 0xed624186048097)) (q (w 0x85c42284fd1079 0x21407d43bb9076 0x94c31883e10316 0x1d9c0e4822f046a) (w 0x2b842c3859b04ba 0x21141fb83f10b96 0x21743c4883d042e 0x12a129c83d0776))) (q (q (w 0xd9c226404b8aba 0x207c22c83a7083a 0xfcc1f882530096 0x17d442e878907ea) (w 0xeec1da8841106e 0x94e424883d0ff6 0x1d9c3a2854509b1 0x2b842c3859b04e6)) (q (w 0xfc412987e30b96 0x1fec1dd883707ee 0x94e10b8845107a 0xec3d487a50e89) (w 0x151422f83ab01c6 0x109c390881f0112 0x21042fa8253090e 0x1fec41b83bb076a)))))))) (q (q (q (q (q (q (q (w 0x94e1fa83f307e2 0xfd41f884c909e5 0x94e10b884504a6 0x201c39088390c09) (w 0x94c4198217108a 0x20cc5d8881487eb 0x15c41dd444d84a6 0xfd440f44598c06)) (q (w 0x207c226874508b2 0x71c68b43f588b2 0xfd433f8840889b 0x9b21fac2531066) (w 0x11942f5842f06fe 0xd3c2e584770b0e 0x21141fb83f1107a 0x94c419855d042e))) (q (q (w 0xf0c1fa86f3072a 0x16402e805b0782 0x71c40e4059878a 0x1e2412983e30ace) (w 0x16e02c881f024e 0xd9c3b3858716b5 0xfc41d38d891656 0x1e2410b884507e6)) (q (w 0x16c3a2883d024e 0x1661f18059103e 0xeea02dc47708c9 0x3ea02cc7cf00b2) (w 0x1ba02ec4150316 0xe3c58041278306 0x1aa4353868b0d26 0x174a10bc40f00b2)))) (q (q (q (w 0x23b2129c5b904c2 0xbdc3cf4261838e 0x1c44001875e84db 0xdfe18789ca869f) (w 0x25921ddc0e3058d 0x26bc04443c1883e 0x22f21e1c7a503ca 0x16418e43c580b2)) (q (w 0xfc602c863a863b 0x28ba1f9c05913ad 0x1640df43f580b2 0xfde02c8644837f) (w 0x294a22cc0590d29 0x164329446580b2 0x17e02c805e89fb 0x19622a2c0590ca9))) (q (q (w 0x164324455780b2 0x18ee02c869a8bd7 0x190a322c0590d25 0x16431b464380b2) (w 0xf2602c83c88c6f 0x2b22324c0591559 0x16446d465380b2 0x196602c8b188cab)) (q (w 0x2c1a33fc05916d1 0x1642e3469380b2 0x1a5602c896a8b8f 0x22b230ac0590c29) (w 0x164549469b80b2 0x1c8602c8bde8de7 0x2f9213cc05904f1 0x1644c1474580b2))))) (q (q (q (q (w 0x1e2602c8b1e8ecf 0x32e23d2c059194d 0x1644a747a980b2 0x15f602c857c8f9f) (w 0x304a3f1c0591145 0x16411447fb80b2 0x201e02c8aaa8453 0x2b2a40ac0591731)) (q (w 0x164695481f80b2 0x102602c84089067 0x4c241bc0591b35 0x164034413180b2) (w 0x32602c80c880d3 0x1d8a0b6c05902d9 0x124c3ef405980b2 0x20e62d985128ec7))) (q (q (w 0x33b241dcaa10fcd 0x2e24020483d90c2 0xddc34284589083 0x20062148800908b) (w 0x17c2424c68d0d55 0x337c3bd485d853a 0x218617b830b0fb6 0x21ae21584d11121)) (q (w 0x24f2437c4d30fc9 0x62c190487191ba 0x1e32439c7fd0696 0x21d605680bb1942) (w 0xfca450c62110b1 0x245c0d7825f04d2 0x75c01d81dd192a 0x16862d0895a9147)))) (q (q (q (w 0x188c437cc7b10dd 0x444071884c915b 0x2336191862e917b 0x235642c8c7b0fc9) (w 0x236e0c1818b00dd 0x215413980670b99 0x228411384be91bb 0x16cc0e488dd11aa)) (q (w 0x1f9c54887490c56 0x12fe14f82b30446 0x216a46ac4d30c45 0xe5450e44bf897e) (w 0x23b66d2862a91bb 0x23c625f82f70f95 0x240628f850710b9 0x243648081a1152d))) (q (q (w 0x15141f880af0c71 0x2d544c48af9036e 0x21d455b43f18bee 0x10341f88749124a) (w 0x5c417484fb0fce 0xfc637787ff0e46 0xc5c35589cb081d 0x2d5414b8a730c86)) (q (w 0xfc455e43178bee 0x131c27d84f7062e 0x1eb467b872302e2 0xc5e37787ff121a) (w 0x1f2c18b860310ad 0x16a44288855097e 0x12a426984b10942 0x21642d687e50c46)))))) (q (q (q (q (q (w 0x92c528431791e2 0x116a125c673065a 0x216c31585f107d6 0x12a42d486bf0542) (w 0xc5c2d687e50c46 0x48218bc8f110b2 0x150c1a541219a6a 0x216219cc32b0672)) (q (w 0x12fc3e5862105ee 0xf841a543f1862e 0x12fe0c1818b0a86 0x724321cb3b0565) (w 0x161c310885900ce 0xfbc29d406787e2 0x15e21f7c3e30af2 0x2340c743f18392))) (q (q (w 0x21640338bca90eb 0x441d286a091e3 0x7ec29185d5113e 0x1a862cb81b104d6) (w 0x196a486c18b06a5 0x148c20384050022 0x17340fd8b5d0b22 0x6c42cb86a10baa)) (q (w 0xff232dcb8d04d6 0xa7c1a5834d00da 0x246603383ec8d43 0x249603382f50ed5) (w 0x1f9c49282230f95 0x23c4492c85b1232 0x15f6038857c91e3 0x24ae0e38d170d7d)))) (q (q (q (w 0x1afa496c32105bd 0x180c2b28bb10a7e 0x316c54b453f91e2 0x9ac29f87230076) (w 0x1dac42a8bb10e92 0x180c2b8882100ce 0x35229fc85711e2 0x2b94293806b0862)) (q (w 0x2ec447845278aca 0x357c478492f90ae 0x3254410493190ae 0x19c3b5826b1262) (w 0x23c442b804d03ae 0x1eb4497874910aa 0x33dc391453f8a7e 0x161c2bc453f8a7e))) (q (q (w 0x16cc0fa85cd0342 0x15742b68683039e 0x15e61f185ff093e 0x1afa497cc430d7d) (w 0x16f40c28045143e 0xa74497849b092e 0x15742df40458bfe 0x7bc1f185ff092e)) (q (w 0x19c1f687e7008a 0x2282022c53f11e2 0x101c2ea8d890b0e 0x1142bc847f1042) (w 0x23c4033876b04d6 0x2c82022c53f10aa 0x14e41f387e51676 0x71c44e83e30ace))))) (q (q (q (q (w 0xfb647880450e92 0x1d241f6892b0935 0x14fc2ff88f1008a 0x17fc67b849a808b) (w 0xe5467b849e87db 0x14fc2ff804507da 0x159c1ce881c808b 0x22f21f6c1c707c6)) (q (w 0x1afc04f874d02e2 0x2b439181e50f5a 0x81c1d886ce892f 0x159c29c82b7092e) (w 0x71c1f18b3b1256 0x11447883ed1042 0xc0618087e6840f 0xef62a789db0779))) (q (q (w 0xb41d88c1f03f5 0xefc298864287db 0xffc2d983bd07da 0x161c2ae85d50b9a) (w 0x139441043bd87c6 0x23c43108587077a 0x19c3b5826b008a 0x11642a82070e92)) (q (w 0xbd43e5890910b5 0x19c3b5804510b2 0x1dac02288590602 0x249442c88ad00ce) (w 0x1f9a022c85b0d8e 0x1c22022c0451232 0x27f2033c38701e2 0x18ea103c59317ea)))) (q (q (q (w 0x10f432384bb099a 0x178c2868013016a 0x1474633852316ae 0x170c5f9430186da) (w 0x188c447438787fe 0x2f422284b1099e 0xefe2c98a64877b 0xef668f83bd0e65)) (q (w 0x2f42678d23155d 0x9321f6cd1f0e66 0x16e1ca805b02e2 0xaec159809d0d61) (w 0x161c02d895b0342 0x21a421f841d0c42 0x188c25880bd137a 0x1ccc1de836d1062))) (q (q (w 0xfb4447405b9a3e 0x33bc311405b80b6 0x26f432b84d2849b 0x188c63d84b11012) (w 0x218444743bd817a 0x347c399887d077a 0x1ac202dc7bd00b6 0x16c42d83bd91a6)) (q (w 0x1f241f585f080b7 0x3274572809f0132 0xa7468f83bd1982 0x87c2e5405b80b6) (w 0x302434d44978ba6 0x98c13a81d107e6 0x126e59c81fb03ee 0xf6c55d8a390c91))))))) (q (q (q (q (q (q (w 0x32ea1edc4230166 0x30342a244cd806a 0x7e40d3826307e6 0x13346398b390936) (w 0x13dc0aa87448937 0x43c11482c70582 0x28e440a410f8216 0xf6c0878abb1a4e)) (q (w 0x31cc13181f3157a 0x43e2fb849b099a 0x1a4c2ea8d310b99 0x10f456b82c087b7) (w 0x108455d84b30216 0x126c26683f707b6 0x7d40d3884b0c7e 0x43e2fb8c73021e))) (q (q (w 0xf6e2b283e30a99 0x12c469f89bd10d1 0x216c4478623017a 0x288a24dc88f19fa) (w 0x14c626080c30b26 0xb740f684130be1 0x8b4100820b12e6 0x27d41908083010e)) (q (w 0x7b63fe82831246 0xb3a16ec69b03ed 0xc7c15389750142 0x31fc1b987e28143) (w 0x2be430e85dd0a3a 0x7440cf431f8b1e 0x18fc3e781a70532 0xdd42218c7e833f)))) (q (q (q (w 0x8fc16140c5818a 0x67c0ce81d10426 0xf2422c87e30ce2 0x6762c7831f0b3e) (w 0xb0c06d81d10c71 0x1a6a109cb8b1ac2 0x1194057811502c6 0xee20b6c1d102da)) (q (w 0x642040c0850102 0x37c1fb83f30d16 0x13b42e7408581c6 0x6cc05f89208323) (w 0x8fe1508828817f 0x4ba1e4c2711705 0x14d2209c0490916 0x274613444387c6))) (q (q (w 0xa0614085d688cb 0x153e24984d3107d 0x3ea2bcc7eb0c5d 0x1ba2cfc187082a) (w 0x17c20c0c1870302 0x11bc4614187854a 0x47c2288bbc8b87 0x8241a881890232)) (q (w 0x182437380670bb6 0xd7c07a80f900de 0x17bc14e82a50dce 0x19e2de8a450bda) (w 0xcac2e0411992de 0x1940f281950232 0x328a08cc5ed00ce 0x4662f781190dda))))) (q (q (q (q (w 0x1941b285c10329 0xcac16880f100ce 0x79408c89810f5e 0x22d4140811c80cb) (w 0x124248812c80cf 0x31045d8887c8233 0x180a08ec06510d2 0x35a0ffca5703fe)) (q (w 0x35e1688b8f054a 0x7fc06b81cf0239 0x49403389130bae 0xb4a06bc9130bae) (w 0x19c0fe8043148a 0x19c24680d680cf 0x3144584888c81af 0x175c033812d01ae))) (q (q (w 0x31441c440d79226 0x47645a8185148a 0x295c43441fd8c0a 0x47c06b80f507fa) (w 0x303c42d41ff83fa 0x343424680d903fe 0x47c03283fd14ae 0x1bc406b80f503fa)) (q (w 0x313206bc0d701e2 0x19c2eb812d0902 0x76c06b80f91226 0xf7a033c065073a) (w 0x182c48184950736 0x19402488830aee 0xa94468883080cb 0xfec08e806500ce)))) (q (q (q (w 0x19608e806500ce 0x187c24984d30011 0x7842eb88b480cf 0x35c3c88da881af) (w 0x3d62598ae281af 0xba43e687b10d71 0x47643480d70fd2 0x47e07c894513d1)) (q (w 0x47e08f82fb0efd 0x47c02d89450409 0xba407c81ef05fe 0x35c16b8b42823f) (w 0x1efc4a287f683fb 0x3e406b878103fa 0x35c08f8cf3023e 0x47e14e87c881f3))) (q (q (w 0x1b0207cc0f90239 0x784476411d8f22 0x47608e879d03ca 0x21720f0cd170d61) (w 0x2b040fa41fd87c6 0x8161b3891e83ff 0x22104c4d30a01 0x1ec44cc42d18b4e)) (q (w 0x1943f9888d0de2 0x13c44640658ea6 0x29141fe89fe809f 0x13c3f942d38652) (w 0x13e032872f157e 0xd42032c18b06a1 0x2042032c065024e 0x8dc3bd4127891e)))))) (q (q (q (q (q (w 0x1c4445887768713 0x140626a895e87bf 0x1d9424a86050eed 0x1de41ef876b170a) (w 0x15de3bb87110eea 0x1dea2dec6030eed 0x1dc42de856516f6 0x1dda2bbc7770aee)) (q (w 0x1c442bb85c18bf2 0x17062e087108aef 0x15dc3bd89071795 0x2ed43ba45778eee) (w 0x1c4430284950eca 0xf7c3b585c10eee 0x1daa1efc5770ebe 0xf7c083834f076a))) (q (q (w 0x306c37f45778eee 0x17060f78455073a 0x11e43b6849d07bd 0x123c241876b1866) (w 0x1ddc5d8849d8eee 0x306c523875a8bb7 0x127402685db0e6a 0x11e4247876d0eca)) (q (w 0x18143bb857707be 0x21c4625449d8eee 0x176e46a8d568aef 0x1dea2f6ccd7152d) (w 0x1ddc02686098d8e 0x234c352460b9796 0x31ec26a87688c87 0x19c63b586498c46)))) (q (q (q (w 0xf7c0838693869e 0x27b43b2460b8c16 0xf7c3bb80030ed6 0xe243bd87351a26) (w 0x1c821c4c49d07be 0x2be412b8abd1b16 0xf7a12bc593052a 0x1274264849d1502)) (q (w 0x2dca376c60b0ef2 0xbdc3ae46ff815a 0x1d364f6876a8e43 0xbdc3eb82230ef5) (w 0x182c3bc85310eb2 0x1ddc3a6849d07be 0x1bb43b283890ebe 0x1dc42b885bc8713))) (q (q (w 0x1bb43b287770712 0x2c434d43898eea 0x1d646b4834e8163 0x1276248859e87bf) (w 0x1daa298c2cb0575 0xf7e3ac83df0c86 0x1dd22cfcd031325 0x250c1ef45bd8b26)) (q (w 0x1ec4352460b8ebe 0x24e4349877b0c16 0x90418e43df87be 0xf7e46083de863b) (w 0x182e1ee83d90759 0xb4e0f2856105a5 0xd2a1efc3df0ef5 0x98444e42498492))))) (q (q (q (q (w 0x186c0d0853c8d27 0x159c34987591242 0xf7c3ad87710b0e 0x9844b687208a7b) (w 0x41c484834e84c3 0x1a4e3bd82f70eba 0x2312376c29b16bd 0x7640df47218bee)) (q (w 0x111454180171a0a 0xa3c490861b137a 0x116433082610eb2 0x1b340f7853d02ce) (w 0xf7c3ad85f70ec2 0x162c1c485930d26 0x317a0dfc7750b32 0x986490861b1506))) (q (q (w 0x11641308d690eb1 0x16640df873502ce 0x1a4c38887750b16 0xf7c3ad87610d9a) (w 0x341407482c6837f 0x197c13a81f10a8a 0x227c03e811683e3 0x1f641985570baa)) (q (w 0x6fe0df84cf155d 0x31fc30c86ed0ff5 0x98626585090a3a 0x7da29ec29b1935) (w 0x1fea006c00d0026 0x16f44c246199ae2 0x1dd221dc1bf0876 0x186221dc43b18fa)))) (q (q (q (w 0x10ea2dec5e30846 0x10ee0df80ad1626 0x10ec3b886ff037d 0xbf4484875e837f) (w 0x6fc3ac82f10eba 0x20e42e541bf8ef6 0x10ee2c3852b0a52 0x5b2294c69108a5)) (q (w 0xa5c4c482c70172 0x8f413c416d8226 0x1a4422746198b96 0x104e06884128c37) (w 0xddc00a8011022d 0x1af40ec84ec86ef 0x1bfe67381f88d27 0x32ba0bec17d1b29))) (q (q (w 0xfdc337863902de 0x27ac48a81510a8a 0xc54162466f851e 0xc8c51e474d8296) (w 0x9de0388277081a 0x39c1b386d70ed9 0xc8e1ef875b16ca 0xe3c2da80e70cdd)) (q (w 0x14244f5854914b2 0x1e4658087e28eef 0x18842ed83cd10a5 0x145648885148f63) (w 0x1da631083cd0ed1 0xae432280ad1575 0x7d437f81a10c9a 0x17ac3d280f48f93))))))))) (q (q (q (q (q (q (q (q (w 0x13b435b86bd0c8a 0x1cd43e481d70486 0x1d84366829f1ad6 0x1d7419f834f0006) (w 0x19c41ef875b05d2 0x1da41e987b112ae 0x1dd431085870b9a 0x32242f5869281eb)) (q (w 0x191455d84b30e9a 0xd22349c243051e 0x338a0b5c16b062a 0x1ddc27643498626) (w 0x17ac349868f0d7a 0x33ec0b583490a8a 0x173407a8759051e 0x1d6c2fb87610d9a))) (q (q (w 0x255c33882e907be 0x161c3ba83890ee2 0x1da41e987b10c42 0x17a40cd866e81eb) (w 0x12cc25280b71912 0x19143da84211576 0x76432340b7851e 0xb1437986d701ca)) (q (w 0xc543a6876d0586 0xd1c05b8545112a 0x35ac3ac828f19f6 0x3d413982650e6a) (w 0xd3c2fb87610d9a 0x1d6c174875d067e 0x1dc44ab867107be 0x1ec42c387750712)))) (q (q (q (w 0x18843b483e707a6 0x2c0436b40b78eca 0x151444a876d071e 0x1d6c2fb86cd0d12) (w 0x19c419f834f07be 0x1ec42c3838912ae 0x1d94310876907ce 0x9cc39a8265016e)) (q (w 0x298458040f58eea 0x39c07283230bd6 0x3d431c8341058a 0x35ac3ac828f0356) (w 0x1b3413982650e6a 0xcfc1a785f70ec2 0xf7c3ad82e90eba 0x2af43b287b112ae))) (q (q (w 0x161c05b8b5706ea 0x19c41c487750c42 0x35ac3ac40e58ee2 0x1bb40cf88370e6a) (w 0x16042db858307ee 0xdd407285cd02d6 0x2dc1e3850b16ae 0xd3c2fb87610d9a)) (q (w 0xba43ae8671067e 0x1dc44ab83df0eb6 0x18842c387750712 0x2de3b483d30f62) (w 0x172c2768d8f0079 0x9cc1328b57075a 0x13941b684070026 0x2dc4d38c671356))))) (q (q (q (q (w 0x1dd4001877112ae 0x19c43d886210b0e 0x355c12886a48027 0xba43ae86210026) (w 0x2de213886a8027 0x4e00983030ef1 0x396214846f089d 0x17540b9816504f1)) (q (w 0x66e484875c81eb 0x69c16380770109 0x84c31c8b8b048a 0x2a2c425838f0d12) (w 0x67e2fb81d719d2 0x271a109c17116c6 0x176c31042518992 0x145c61988fe84cb))) (q (q (w 0x18bc02e83e0862b 0x19243bc405d88ee 0x190c3ac43238612 0xa0445443238646) (w 0x182446e42818e0a 0x2f2c31186211aae 0x9921a3c0130ebe 0xf7c3ad87710cae)) (q (w 0xd1c0df877884cb 0x137a1a3c3230ed6 0x99463d8517079a 0x11dc22a86210c46) (w 0x11fc38881bf0ef2 0x9961a384710ed6 0x12c432489bd0ed5 0x996132876d0c46)))) (q (q (q (w 0x9921a3c69b058d 0x2dcc5e54265815a 0xbbc0cd426584ca 0x18a21a7c0130ebe) (w 0xd3c3ac438989ce 0x66a132c77b04ca 0x1d7c132877905ee 0x119a009c77b0026)) (q (w 0x103a0cdc42908de 0x5c45408bef096e 0xd3c3bd42658d52 0x130c4d88558869f) (w 0x2f43d8831502e2 0xd3c3ac8d690e22 0xc8c3b581bf0ef2 0x319a009c0130eca))) (q (q (w 0x1ee20dfc7670186 0x9bc4aa404f809e 0xc564b387de84df 0x1d8a01ec89f0079) (w 0x10843f1432389a6 0x10f21a7c43d0846 0x17ac35743c78966 0x1c8c237872487a7)) (q (w 0x1094070865487bf 0x10961c6850308be 0x3a631f80e907ed 0x16c3ce892312a1) (w 0xbbc3f7444f9182 0xd4c19783fc894b 0xdcc3c443fd869a 0x2522259c50906da)))))) (q (q (q (q (q (w 0xff61fe85d7065a 0xc7a281c35f0a71 0x142e2608c711b16 0xc7e30e860f063d) (w 0xb7a2acc68b07ed 0x18ac3ce4335866a 0x1e1c408879d0af2 0x124c269878a8af3)) (q (w 0x1e6c311879b0b03 0x1e5c6408c8e8b07 0x1e3400187128b6f 0x1e1a2edc4730902) (w 0x181424184890b6e 0x1e0400182370f1a 0x75c64a42378bfe 0x16de11b891b0efa))) (q (q (w 0xec2db89cd07b5 0x1df21edc797191a 0x20643cd45b79182 0x18262c984e48bd3) (w 0xae304802b0f35 0xf6c3c98797080e 0x2ec4015879287b7 0x1e5c20383db0e6e)) (q (w 0xf6e36382368057 0x2f3c3c682510bd1 0x9422f4c797080e 0x23dc3cd8251880e) (w 0x2ec439b826b0026 0x1e5c2f487930056 0x22ec28883f28057 0x17a60eb85fb118a)))) (q (q (q (w 0xae01583db0121 0xaf45d885c10e6d 0x2cc26587ce8123 0x10f459e89fd0182) (w 0x160c1b6841f133a 0x1e5c36880910f26 0x123c3c384830f1a 0x16dc01584790f1e)) (q (w 0x4a015c605046e 0x251c21e40918ce6 0xdb420f80b38f36 0x12043c3878f170a) (w 0x1e4c30285f9092a 0x1c4c458878d0f2e 0x15e211bc9070056 0x2ca1edc787092a))) (q (q (w 0x1343c98b8506da 0x12143c7878d083e 0x2dec30285db091a 0xf6c11b87810f2e) (w 0x10f2015c02b0e26 0x2ce1b68c730b7a 0x1c22015c02b0f39 0x15cc00942378786)) (q (w 0x74c3468b148787 0x3b403086630a22 0xf6e2628b3483a7 0xd4223cc4d10f15) (w 0x1bac3d743518312 0x83e287820e8903 0x19cc205c40b111d 0x138c1da44958ffa))))) (q (q (q (q (w 0x138e46983cb079e 0x18122b9c4490c09 0x125427184e109b6 0x136e6798718892b) (w 0xfd2270c1c50025 0xa8435c44e385e2 0x134c4c54579856a 0x188c63d84490932)) (q (w 0x15e430186050abe 0xc3944579820e 0x16de00483608b07 0x222a1f8c3f10025) (w 0x27415445bd99ea 0x38c6058d18813b 0x176e2698cca8553 0xe9e1d587d3074d))) (q (q (w 0x7162ba81c51b39 0x172a1d5c11d0ef9 0x1c5a2fdc5d5047a 0x16bc15a460992da) (w 0x23bc00945af8566 0xdcc5068d5c8c1f 0x190e0e480128c53 0x19262c3859b0a76)) (q (w 0x188c269849319b9 0xb4e16984808cdf 0x1c5a07fc33301fd 0x34d400980ff05ce) (w 0x89c31340ff8e66 0xb9e00985310e56 0x2b6c0aa831d0f91 0x173437e87290b12)))) (q (q (q (w 0x233c52f85b31b4a 0x101c38f82e70e46 0xcc42638277147a 0xccc40282ff0026) (w 0xaf4362871b0e2e 0x1cb4139829d0e66 0x19bc0ba80ff0e1e 0xbec38940ff85d2)) (q (w 0x3fe3998a1701fe 0x2f1213bc5971251 0x23dc00942e784d6 0x14c617487168903) (w 0x16263118c7b09bd 0x116c0c7862b0679 0xd4c5b3815b07d6 0x19bc115871d0696))) (q (q (w 0x56e30180ff0c42 0x92a0c7c6c70e65 0x18bc0ad86730106 0x19bc33d85891796) (w 0x15920adc7330446 0x180c399815b0d8e 0x1b1c5a2895882b7 0x188c63d8cdd0952)) (q (w 0x31ec66e424b8e66 0x12ac09a8732867b 0x8c41b38080826b 0x116c2aa82190a3a) (w 0x1c7c5a285f10a0e 0xf341f082870602 0x1ccc317862b0d96 0x92c2c38729031e))))))) (q (q (q (q (q (q (w 0x12a4362871b0c42 0x188c09a84d50e46 0x9ac0094081867a 0x3429e8b9c826b) (w 0x127c260843f073a 0x63e362871b0e46 0x87430588330b45 0x1a6431c803315e6)) (q (w 0x8c6682865f0cc6 0x8c4125c0930e39 0x1794362871b17ea 0x92c68242318bee) (w 0x12d426286450cbe 0x63c238871f0462 0x1c6c2ff845514da 0x143c28885e319d2))) (q (q (w 0x75c16381510a96 0x17dc39085e512fa 0x2fd20c7c0810e62 0x68425881f5043e) (w 0x26e415c84530026 0x1c74150842d019e 0x32d421f421f8702 0x1c7c10f87230982)) (q (w 0x63c392840908ae 0x33a439486c50e36 0x75c163854b0bc6 0x20439887210bca) (w 0xf745fa418f8bee 0x14f4323868706f2 0x1c6c21f843d001a 0xe742fb85e30d8a)))) (q (q (q (w 0x9a432a421f899e 0x25dc0fc81c10476 0x404a84410742 0x18dc32f86671a0a) (w 0x54425c84cb0c8a 0x17dc4be81d7058e 0x14f45d04001871a 0xe34000843f001a)) (q (w 0x1c7a000c5f703ae 0x1b1438d8001043e 0x143c28885e30556 0x1a8a000c5e503ae) (w 0x1fc11d83f90bd6 0x2fd42e585cd07ae 0xe741c0872d0c92 0x29b210fc5070d8a))) (q (q (w 0x1c7c1c6872507be 0x63c0008723043e 0x25f4163854b02a2 0x33a439487210bca) (w 0x75c2fb80810e62 0x31646a187168003 0x1c6439681d70cea 0xbb424040018002)) (q (w 0xd2c4fc8874831f 0x1c64399866f069a 0x1c5c147897d061e 0x1c4c6748729031e) (w 0x438982fb0002 0x87e1848712831f 0x60c780010e62 0x3415f823b07e5))))) (q (q (q (q (w 0x2e72084c10b0212 0x21da0c7cc9515e6 0x236443e423199d2 0x33a439085e512fa) (w 0x17ac0068a868497 0xafe344868f0c72 0xcf6431847714d9 0x22ec29a88a31991)) (q (w 0x77439081a10a0e 0x17fc415880f01fa 0x92c00081d703de 0x9ac307433d867a) (w 0x208a1d0c1d7192a 0x20f21ebc1db0b86 0x2dc21388910bde 0xe8652483a107ae))) (q (q (w 0xe3c06f82630ab1 0x22ec2888023031e 0x212c6a487210a96 0xf5e0eb84cd0bee) (w 0x141c07e81a11039 0xf5c390839d03ba 0x92c0f785ff0742 0x35ec32a43a18002)) (q (w 0xeb4201881d0a72 0x98c0d085e9002e 0x141c28780df01fa 0xe7401d8c9503ba) (w 0x17fc1eb87211176 0x75c266824b03de 0xe8440b87070002 0x12f430e433d867a)))) (q (q (q (w 0xeb420185c90caa 0x77413185e9002e 0x1774287803b192a 0x13341eb801f01be) (w 0x17dc45d8d490e42 0x17c13d43a183ae 0x199c15681c084f7 0x1ec4c9800d0c6a)) (q (w 0x9ec1a289928383 0x77445181c10212 0x8ec06f801f03ae 0xbc0068b3e8213) (w 0x1a2434786390bd6 0x8ec06f8109071e 0x4260eb801f031e 0x1c842a585470a22))) (q (q (w 0x17dc42588bb1a92 0xe84125851703ae 0x22ea156c001067a 0x17a219ec1d701c6) (w 0x4240e089b3002e 0x77401d824b0a2e 0x8ec15f838f1146 0x1c842888547031e)) (q (w 0x152c425801f01be 0x17dc6a4833d055a 0x60eb88bb0002 0x175c0bf837d0db5) (w 0x332a084c34d0696 0xa7c3118c7b145a 0x1fb418887d102ff 0xc3c67480010212)))))) (q (q (q (q (q (w 0x426674887d0a8e 0x1bfc2d286990c99 0x17342e9807907b2 0xfd20e0ca9d03f2) (w 0x21dc0d681c105de 0x54400f8001020e 0x75c390850f1176 0x4243c986170a8e)) (q (w 0xc0c43d410999d2 0xc6a0d6cce90212 0x7c2ab867d05ee 0x151c0eb88bb02a2) (w 0x6b4674810910f6 0x92e4ee8850835b 0xa7c15d89c5015a 0x1f440d083090f26))) (q (q (w 0x17dc11d898903ea 0x2b4068824a855b 0xc243c9424b8576 0x6b403b81a10496) (w 0x178c0eb8001055a 0x42443d85470e42 0x4d42e6410999d2 0x188409ac5870b52)) (q (w 0x6b6084879b0f2e 0x1d0431081351989 0x42400081ad11f6 0x70411d81f0835b) (w 0x23dc44341c18bee 0x1dc11d827a8497 0xb5c46542ad83ea 0x1f5417b824a857f)))) (q (q (q (w 0x702125c013057e 0x408386390612 0x7c2fb8ce91a92 0x17942a381d71176) (w 0x6cc390850f0a22 0x1a3c32886fe8367 0x2a742e9838f081a 0x172c30585a48383)) (q (w 0x1a3c359838f080e 0x9d40f985eb09c6 0x6cc07381c10476 0x152c6748001020e) (w 0x22ec0a8801f0bee 0x1c84287854703ae 0x172c2c385348367 0xe3c1ce840701fa))) (q (q (w 0x8ec13a85eb0d1e 0x7060f785ff0382 0x516279814509f1 0x51453984b7094d) (w 0x51611d83f505b6 0x7d457981b3162d 0x7040738457028a 0x352400081070496)) (q (w 0x7c2fb854b19d2 0x151c0eb88bb02a2 0x14442f185dd0a0e 0x6ce08487210a1e) (w 0x54400f84570289 0x25449086c0828b 0x198c0a28d050126 0x7240fa82ad1066))))) (q (q (q (q (w 0x41c00981b30342 0x17dc2a58d490002 0x75c45d8151003e 0x178c2ee85e50a8e) (w 0x25608487210a1e 0x2a084c26b0441 0x75c04a81090126 0x352400081071742)) (q (w 0x75c45d801f0bee 0x6bc39085110bca 0x1d401f4109812a 0x39c22b86390c9a) (w 0x41c0d781090812 0x17dc2a58d490002 0x1c8428888bb003e 0x4260eb8095043a))) (q (q (w 0x1a5417a82ed0359 0x25445d8151003e 0x4240fa823b00ee 0x13e204ac54703ae) (w 0x21241c741098946 0xf2403c80390212 0xe8c1a081f88073 0x1aac3478109071e)) (q (w 0xd0c01c85570bd6 0xc4c0a8801f03ae 0x75c45d85f70a96 0xfda01cc547012a) (w 0x2bcc0fc863f00ea 0xd1427e825480eb 0x115c03a827304e2 0xc4c01c840901ce)))) (q (q (q (w 0x7c0a88511012a 0x3524390854b0a8e 0xe60eb85f71176 0x114203ac64f07ed) (w 0x188a04ac0d106c6 0x1143c64145916e 0x6ce1c6854a835b 0xe40e0c54f0c45)) (q (w 0x87618481f3910e 0x34462b842d0015 0x4a40568bfe8443 0x1c842f282c701b2) (w 0x1e5c248822110aa 0x17dc0eb81b31056 0x8c400080390312 0x4a6431821d03e6))) (q (q (w 0x4a40f983030fe1 0xe8c03a86fe8253 0x9cc2e981f900f2 0x320a03ac0230626) (w 0x24143f38381016e 0x3400881c903e7 0x19fc178863f0f02 0x87613a8afb07ea)) (q (w 0x2bcc2cc80791909 0x1f8410e85cd0ba6 0x3400b81f2843b 0x2bec1fa867f0c7e) (w 0x7dc0fc81a104ea 0x6cc07387e1043a 0x33a401c87e90fda 0x1c8428885071a92)))))))) (q (q (q (q (q (q (q (w 0x22ec0a880750046 0x4a42a385f70a96 0x1d60eb8001020e 0xc3c01c83510001) (w 0x7e42a3825d00ea 0x9d465e41f383ae 0xfe469986fe843b 0x17342e985990746)) (q (w 0x6245144221843a 0x41c01c822104ba 0x75c2fb854b0002 0x4a403a81f30a8e) (w 0x75c2fb81b280eb 0x219c66386208367 0x974514854683e7 0x88600080390312))) (q (q (w 0x8843fa88f70fd9 0x4a4139826b0026 0x358a118cce900ea 0x174c1d186ff1a66) (w 0x17dc118854b043a 0xe4000810703ae 0x121c381421d8252 0x1f9c3f087ed11ca)) (q (w 0x5c48282210f02 0xfdc62f8639001a 0x8c0a880e703e2 0x152c45d85e50a22) (w 0x41c2fb8d490e42 0x9d40fb85470002 0x9cc0f981b304c6 0x75c10e81f904d6)))) (q (q (q (w 0xe403a8ce90252 0x188c2698ade801b 0x26409740238c42 0x11ec5364075825a) (w 0x60008039001a 0x26dc14b8ab512f9 0x2006c2d70002 0xa5c4be830f1476)) (q (w 0x18c4126888e8073 0xc3c00085b3001a 0x2222006c29712fa 0x11435580bd00fa) (w 0x325c25084d5081e 0x1884258858709ee 0xbbc3ce81710c46 0x2624399888f01c6))) (q (q (w 0xaf459681d7058e 0xbdc14b897d0632 0x3601c85f7001a 0xe400682ef1a41) (w 0xe647d8740801b 0x33dc47d835f0129 0x1e8407c873c80fb 0x3e646b8012812b)) (q (w 0x4a094c35f08a1 0x554320412d845a 0x90c1228914825f 0x80c024839882a3) (w 0x22fc1af41b38402 0x85400941f397ce 0x7ce23a81f28403 0x80e47b83050025))))) (q (q (q (q (w 0x4a10ac8e90fe1 0x33143cb421d9522 0x5dc3f8422185f6 0x1fc41fe8888845b) (w 0x2fb43cb42218442 0x8c617982ef0026 0x13fa121c0bd1379 0x8c2125c18908f6)) (q (w 0xbbc3cb87d51682 0x222415882318faa 0xc0a28854849b 0xc2c009424d849a) (w 0x934443896d0386 0xbec15f424d8462 0x8c6118824d0f2e 0x1cb2126c41901f5))) (q (q (w 0xc82110c2310442 0x8c638286a10512 0x1c0443b83750339 0x17dc1108751101e) (w 0x9541f18b5a84ab 0xc2c2c383670026 0x59c638844505ee 0x215426780bd155e)) (q (w 0x27ec017863884ab 0xa6c1c882a90d12 0x38c61c8a0b0532 0xa26218836284e3) (w 0x97c31f814d07ed 0x245c0d78ca504d2 0xec0ee88a3192a 0x55418d425f83ae)))) (q (q (q (w 0xa5c2a4838f0f0a 0x19e434480030bca 0x9a402c429b848a 0xa6c16380df07e6) (w 0x212c0d78639048a 0xe3a02cc1a303ae 0x3244160854901c6 0x68c31c868900b2)) (q (w 0x1660eb884b035e 0x32941638b8b0535 0x1dc5ae802f010a 0x412f805903ee) (w 0xbe2fb81d71096 0xa6c6058b610c71 0x75c42582c70532 0x2bcc03d827a80b3))) (q (q (w 0x1f5203bc0031a5a 0x45c0568ca9001a 0x21dc01a81f900f6 0x37c03b819f010a) (w 0x4122805901c6 0xbc00985f703ae 0x1c0440782210ea2 0x8f403b863880b3)) (q (w 0x37c1c7818f0d12 0xb0414c854901c6 0x402c897d1922 0xbc2fb81d71096) (w 0x1c0440782210ea2 0x2cc1b6826080b3 0xd9c47089b880ef 0x1fc4c983ad015a)))))) (q (q (q (q (q (w 0x329203dc03b00f6 0x1ec13d80df029a 0x68411e807710ee 0xec0ee8c9501fa) (w 0xbc0098059073a 0x17dc12a81d70002 0x1d442ff880f0e02 0x16642a80030442)) (q (w 0x2c3a03bc1e711b5 0x2224584805d01b2 0x368405988631056 0x203c38080bd099e) (w 0xc2c0098b4910ee 0x1fc402c87b7053a 0x8843a888550006 0x73404f895880b3))) (q (q (w 0x85202ec2210016 0x185454d407b8006 0x15ac156847700ff 0x26404f88630d36) (w 0x86c41582710126 0x6840e68a010016 0x31cc001880f0e02 0x17dc5818d8510ee)) (q (w 0x2161108751015a 0x1a6c0d3820d0559 0xa3404b81310cb2 0x2144b682b30faa) (w 0x1c040568d851606 0x17dc6398003101e 0x215443b807b0f6e 0xad2042c2210ea2)))) (q (q (q (w 0xad2042c0851682 0x72400582a100ba 0x17449d82ba80bb 0x2c0a02ec107010a) (w 0x26245aa83f7017a 0x69c31f888905aa 0x1edc0eb8d071096 0x1c042848c7300f6)) (q (w 0x1d442f98003101e 0xbc240407b8442 0x8843a8880f0e02 0x17403d88eb10ee) (w 0xc3f88059110e 0x178c554402f90aa 0x33143964059887e 0x3192017c02f00bb))) (q (q (w 0x1a03dc4c10872 0x79c16781cd0652 0x2c03580990a4e 0x8845728a97154e) (w 0x121414e86030f8e 0x1fc401788850c0a 0x21542fc872d0006 0x21da003c02f110a)) (q (w 0x20ac20f85c1032e 0x121424788630e5a 0x8843a886050f8e 0x221442a80070f6e) (w 0xc02e4007805e 0x2d22005c7f110aa 0x1f5c17a80131682 0x30fa042c02f0446))))) (q (q (q (q (w 0x2f5c23e886301c6 0x20aa059c2210ea2 0xa5c059855f136a 0x331439682230fae) (w 0x180c30282210ea2 0x23043db8085110a 0x221c003802f0016 0x4a003c88910aa)) (q (w 0x70c009400b850e 0x2ce2d48012810b 0x4a06fc2350025 0x16b400940fd845e) (w 0x63e2d58012829b 0x4a029c0530025 0x86c0e641978466 0x68e1418012833f))) (q (q (w 0x4a0d7c2270025 0x86c2d841c38456 0x15610d80548393 0x4a0e6c27f0025) (w 0x23d400941d791f2 0x79e198801283bb 0x4a0fcc21b14b5 0x2034009420d8a86)) (q (w 0x89e10d8afa842b 0x4a115cb490025 0x27d4009422f97da 0x8d64dc80128467) (w 0x4a11ecca90025 0x337c00942559a6a 0x9863a5801284bf 0x4a134c21b114d)))) (q (q (q (w 0x28d4009427192f2 0xa0e37e801284ff 0x4a143c5370025 0x1364009429b8dbe) (w 0x72e10d81ca8553 0x4a13ec27d0025 0xc5c00941ed83da 0xac64398012855b)) (q (w 0x4a15fcd1b0025 0xce400941218242 0xb5e6b6801285ab 0xf3216dc4bf0025) (w 0x356c009421b8436 0xc4e24a80128623 0x4a0e2c1c50025 0x11845ba40138046))) (q (q (w 0x8e0808b9108c6 0x188426f8aff0435 0x1fa2080c62318f6 0x12145614317872a) (w 0x21f218cc3b50c0a 0x107c3de85c113c2 0x1ac03b8aa68637 0x2b418d829d0786)) (q (w 0x121443487331192 0xed430287c710b6 0x16c3fb87571062 0x123c30240778632) (w 0x27bc398407780ee 0x1dc16d80908633 0xb6e2c187ec80ef 0x24ca18dc3030e31))))))) (q (q (q (w 0xaec3028485076a 0xc00943298566 0xed402280770cde 0x269a198c605090a) (w 0x1fc43f087f50b26 0xc6c39843398006 0x190c16d83310672 0x123c24283290342)) (q (w 0x1dc1da8605008a 0xc6e17b87d680ef 0x92194c0d11aed 0x1a442f84331819e) (w 0xcf600480248673 0x12b41a0c8d30049 0x88c20d87d68687 0xd1606783bd0bfe))) (q (q (w 0x1fd4128c2510fc1 0x12241a287f109b6 0x188c302834100ee 0x14a4469835e868b) (w 0x111c3024345868a 0xa41284351868a 0x136c1a187f50d22 0xd141a080770fe2)) (q (w 0xdfc1a5402986a2 0x2f5c0e1828d0af2 0xad454482bb11be 0xc4c24086210102) (w 0x2b94014860313da 0x15cc1a288b11a72 0x29868a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,544996034964021289),(1,5704785945),(2,14942159955973048942596),(3,138552693661808),(4,14631403667),(5,106114751537196),(6,544992183720534057),(9,1139516265283977260),(12,382846103521140741),(13,508967238280519721),(14,92366560567303),(17,65591346977044789814534290),(18,1196097),(19,53329870921750),(20,136903493328940),(21,16711581748),(23,116560380239984),(24,1134999469436543016),(27,436889297707253777),(28,138550613057660),(30,79793273545136935488528388),(31,9740205143287027277828),(32,9740205152083120300036),(34,14228562004),(35,9335115397541893799956),(37,8449568162992670687328),(38,16711983206),(39,136347495350312),(40,4169401049959085973529),(41,112709673787436),(42,13691363373),(44,32644723786275775028994068),(45,17047134377),(46,12147621912),(47,1823983139865886726),(48,212945636025510547506212257796),(50,869299193499730016),(51,139104059809888),(52,180759195041033694149603393540),(53,64684283672957540275232871),(54,102816283893919),(55,11678236816),(57,102261359853621),(58,972865490711109768),(59,136901345148972),(61,4612140935321771081764),(62,118759403757652),(63,240186059582674569861548605444),(64,1139516820744765464),(66,99517145063468),(68,14362935495),(69,4353873004192218964018),(71,120960775757920),(72,140200685862956),(74,7084238822330750910504),(75,382838407610703891),(78,837769598330101909),(80,106115422937235),(81,963870387829194903),(82,124256760553619),(84,117661972979867),(85,959369535638675603),(88,10967246628987793886212243917952385028),(89,139104127590444),(91,1031444725486919776),(95,247727119315181573),(98,454914145603887109),(100,2048768509300564448245748093591558),(105,974901),(107,106115154387097),(111,1062946280089681964),(114,990910129816895584),(116,14456693229382109350876470473903882244),(117,10256777031044749778962),(118,10256777044239291965458),(122,18777536180883679584318558153145065478),(124,106115422691372),(125,118761215754336),(126,1062946280492531756),(127,139100503080984),(128,9408979025201021591597),(129,963870386419859607),(130,963870386419851410),(132,12913157748044910034974),(135,1349348908924422015234269492124276749498523654),(140,7416352313939464470624),(142,824257699197952052),(143,824258248953741414),(144,9408960980014106746924),(147,136902687375456),(148,972894631594459282),(149,7969952807180618244249),(150,792727003912568876),(151,52230493741087),(152,1315859673685387648006153391020800199167623172),(153,50033483800596),(154,9335119980310385508393),(159,454892702778204165),(160,59380406312996),(162,16980287600),(164,8449577170191993077862),(165,53332488216599),(166,139104127393836),(168,61026586763311),(171,97318457319579),(173,76473745524043238679445528),(174,508962286250303526),(179,68725584338964),(181,436884901674221599),(182,2393487759149767946047280807804936),(183,119989614136321549866778630),(187,12080513089),(190,508960090381361169),(191,9335079426478229069924),(192,95668317397088),(193,106113677910112),(195,124258908299411),(196,106113677860960),(197,106113677795424),(199,130307497500716),(200,906206264896276632062570922030),(201,864779649745551457),(202,8781668110260619231334),(203,1062942981554798636),(204,88255274428408691668852740),(205,118211795402848),(206,93546884490065973566420076293822292018029179088977924),(207,125355601207341),(209,106114751733804),(210,8560307181928007909478),(214,14227767348),(215,130303604858924),(217,614087174751281763766183862375),(220,508963389520125997),(222,1139527817404678184),(223,2292162374792941593433916395692038),(224,16979460192),(226,8449514106052442005548),(228,138554371571757),(229,98967322140717),(230,106114751782956),(233,160630392741594194775545659108165744214020),(235,7121258456904314716204),(237,13423403111),(238,69218419556781605782618156),(239,10847144912193109418018),(240,139650124775577),(241,96218610196582),(242,100616656707686),(243,102816619552812),(244,100067035119783),(245,4169419070954866581545),(246,9334921798840795562028),(248,4371106690965649915494708008006807880927952902),(249,120960709206169),(252,16040419373),(254,1031439775671165030),(255,55315034657855527914381348),(256,102816082649132),(257,16980418613),(258,108308808376356),(259,563012082607030340),(260,1139531116207931488),(262,106114751643692),(263,508965588677648429),(264,50583642480660),(265,164713781448943503439138773233835893268486),(266,869299193029853228),(267,19608405105157085165894528872596652062),(269,130307430506541),(270,102816485285932),(271,98966248071192),(272,1384560),(273,140200686084277),(274,104465887043750),(275,864753254150807593),(276,2048763558447101491265794411118596),(277,125906229542956),(278,12886376560),(279,99517749076012),(280,869297544567791769),(281,106115624149036),(282,1031423832416747564),(283,1031434278112927846),(286,1031427131152957484),(287,124259243827347),(289,50583374045209),(292,106115624132759),(293,990910128474759264),(294,7969912284128411254880),(297,508963388110790701),(298,100617462030380),(299,20771479596517730233115709727635087366),(301,71938096822548198619160678),(303,125906632220716),(304,139102516019244),(306,119687825542905394408701977),(308,8412580081103282741285),(310,102266796220470),(311,508966138030694417),(312,1067479020399124524),(315,508962288599146537),(316,158471136067117589551607054342),(317,277317913421027124641863434246),(318,97318121750572),(319,9187541524126652244012),(320,106115422822553),(321,9335083936124767092780),(322,1044959369504800839),(323,8707894634869057962028),(324,1761491),(325,1121522214451314790),(330,454892702174224403),(333,1031432078149599276),(340,1062975417483051052),(342,8744711553572380770348),(344,869297544231649324),(351,139102986543148),(352,34088551759894),(356,34636696854548),(357,117110136520853),(360,1139541013222342803),(361,8449514115399230496870),(362,140200686051372),(363,842272647463206956),(365,1026926278358106197),(366,1338775219638149591551899116568580),(371,508967237810757673),(373,138550948823105),(380,1139536613565079654),(384,3984951630217771237382),(392,8744788135111842758700),(394,76472417322442784578371648),(395,7416487439517048553536),(396,9298280537560135467093),(397,12483272824),(398,19042721724458782177755142),(399,2535568626033715974153988802232326),(400,106115691405456),(401,1139532214645293120),(404,117110136283160),(408,117110136283201),(410,1148520721263485098),(412,15168348338),(414,14631403585),(416,14295670849),(419,19607451713049867542484281890147794948),(420,4353931536691911606319),(423,2150163224646783453100124716187652),(426,1196099),(431,1613970),(432,1630354),(433,1728658),(434,1859730),(443,97926090784102505085403161),(444,11953940561512800755716),(445,508967236401635369),(446,131403519107230),(447,860235361274970137),(449,125908712857797),(450,116561924391109),(451,4381498186131399628723096438718545),(452,1349333935835541806549300439253690969151815684),(455,179226167279687),(457,179227241136199),(458,118210990497894),(459,1116992225336828024),(460,1117020815994978407),(461,14362927207),(463,35666890761363059643064389),(467,97926681115946059326627910),(469,810740851927334964),(473,76472712533407704160846004),(474,16711852128),(477,4353823444802960932889),(479,4612194980716322783252),(480,391859901187997744),(481,106115154313260),(482,21762362033678585266511876),(483,436899197338927172),(485,1679506),(487,1794194),(488,1196039),(489,28715309017115569353261062),(493,563017031214702669),(497,15369789542),(500,116561655931021),(501,15302680679),(502,1144013819543855189),(503,8707894643664815759462),(504,8707894637618642337836),(505,163424709612943488351884935172),(507,1783450743219552262),(509,13422968904),(510,140200685936793),(512,563003284903239712),(517,139654890201274),(519,1576312102422495262),(520,138555109081153),(521,7859218298442515480729),(522,114912455172192),(523,114912656949345),(530,1315888263552598450917190089326914755518136326),(538,8707894651365021622436),(541,71637304312773573274812496),(545,1062977070777532518),(550,1031423831812808851),(551,12953510057),(556,1783483732595408962),(557,131407277744230),(562,104466155217043),(564,968384431072108646),(567,119311441764448),(571,119311441666144),(572,8154420259462518145076),(573,119311441272928),(576,16980418604),(577,136903762026592),(579,119311307055200),(583,136903761928288),(584,119310501748832),(585,139103053652064),(587,62129789599789),(588,8006850814871858249825),(589,1144051208039661593),(590,110511187435616),(594,15302344757),(598,1139532216055365696),(599,102262970974261),(601,18777434778740693498603868589167525892),(611,62128917159968),(614,508929300431577105),(616,121510733455456),(617,139103053766752),(619,121510330736736),(621,105565263495192),(623,995415378645057633),(624,125905424130092),(626,508966138030923824),(630,1648378493627318318),(631,7674714822310257369228),(639,120960775880800),(640,1139531116745236676),(641,1044961022799282322),(642,30528955996465790372315142),(645,2535568626033900441594725897805830),(649,1071984269831225446),(650,1182078346846480990967247469579196805022875654),(660,120960574849172),(664,102264782463000),(671,116560380231764),(672,1044953874295832712),(674,1765436344710070278),(678,1071984269830963302),(680,131407277514854),(681,454914145604149284),(682,131406874861670),(685,1071980969417031782),(686,128108474212454),(687,136904835670118),(688,128106594902118),(689,14698373275),(690,136904835899494),(691,128108473950310),(692,140203772993638),(693,7969961829224621981798),(694,1031442525658071142),(695,1031441426146426982),(699,12953542839),(701,1458322),(702,359033743667864827568477904900),(703,614087176596095800318981636198),(704,1139532213839986740),(708,139102852382817),(711,68726658211932),(712,58830650449961),(719,6678459985156672585753),(720,563006585048506404),(727,959372285894344768),(731,14631403719),(733,8449514108801221181593),(734,136353737048184),(735,8560307172580884021350),(738,34156250072246625629446180),(739,17614238565688349123615164721960976390),(747,106114550341785),(749,9335079443521799487584),(757,1841997538375368710),(758,1139538814198800565),(764,16711360608),(765,62129655382063),(768,138549739921448),(771,136904768659609),(772,815241702708559896),(775,139103590645804),(777,16711491686),(778,25087498400989216531152900),(780,18777536138788881991925838679640244230),(781,120960776315028),(788,563005484933226573),(793,1062977070777794662),(794,14351864145614343290884),(796,14499438098204019703812),(797,1837526928123854914),(798,105565666148406),(799,14647012050793696116740),(801,125906229436460),(802,1769972933713297474),(803,15089733908562725355524),(809,118781131196211020866011172),(810,262470491963644309505084358662),(811,3689785711190469959705),(812,2393487760056462351299445629517828),(813,4169419070403902808105),(814,3763523139640452431888),(816,3252503),(818,972864940955304072),(820,3252517),(822,12147916858),(823,139098422247448),(832,1139540462392574016),(833,8781695138458540515430),(834,3252549),(837,3252551),(840,1745107),(842,19345137664821423367127046),(843,7969952822025031721107),(845,163424709428498568361369796612),(846,16980287584),(847,14462679743887837822992),(848,869299194237984937),(854,11275485224),(856,2080914),(858,15302017124),(860,14362493014),(861,1819515279467397166),(863,14228275284),(864,12080791604),(865,12886097984),(867,17114341479),(871,1031433177661751398),(873,968389382095683686),(875,7933005282983690838118),(880,12215009334),(881,1031439775671066726),(882,1031442526329446502),(883,855784545856962662),(884,139104060285024),(886,4501537032622934777875),(888,16644194424),(890,1071982616738316390),(891,1031441426146336916),(892,963875881360351296),(895,79791760641907464358526992),(902,1031432078150107238),(910,10201743384),(915,4612217497064990793783),(928,16912629884),(930,163424709797464981081071755273),(931,119860459012136),(934,35666890761348763844231199),(947,2292182186669716159834600509743110),(951,563012082607030308),(953,9150652539580336504876),(964,153824745646596532329866161666842381303812),(965,119860459110452),(968,160632054621434458046784417203111749271556),(970,7416487432919978786868),(980,1764733062343260568157081175195652),(981,1139527817404776500),(993,12483444794),(994,138550948364341),(995,16711868512),(999,30529029805961730265759748),(1003,12483231802),(1007,119860459208768),(1009,262470491963644302907209203716),(1010,119860996178004),(1013,16040583271),(1020,990910679707459765),(1024,118211795820646),(1027,277330608654923735874344075280),(1028,17047437516),(1032,136903694819430),(1034,2292174755704602402217194485432326),(1039,14610330273066020192322),(1042,4353854987593880887321),(1049,14794797680813739851782),(1050,508963389520060457),(1051,153824413177316021212194034775603890225158),(1053,139101106503744),(1055,14631403632),(1056,207996898847158481117142654980),(1057,136354073247864),(1058,262470492258837264976979705860),(1059,138553096503420),(1063,1062975420436652134),(1070,124258908299445),(1072,139653346140285),(1078,1139538264443166822),(1079,1139532215987470420),(1087,53332153114677),(1088,1049456924771401831),(1097,53332421566496),(1098,436896996973273119),(1099,508963389318815791),(1100,4353823461296977666073),(1101,391858252256043033),(1102,1062975417483559014),(1103,62129654865929),(1106,864796144299327633),(1109,120410953269398),(1111,124259512311955),(1112,16711852185),(1113,207996898847158477818741964804),(1115,139103053717616),(1116,117110136406169),(1119,990910679572750483),(1120,17114341559),(1123,2072685),(1126,17114292368),(1127,53332622876737),(1129,14295670931),(1130,16980336736),(1132,2089023),(1133,106114550341728),(1137,139102919499930),(1138,864790644526325824),(1139,136904567349449),(1145,7859218283048077516936),(1149,12147957907),(1150,136902687924377),(1151,53332018757652),(1152,7748456769202871377956),(1156,17114341563),(1157,16912957485),(1158,106114684428384),(1159,139104060350560),(1160,2150175607069896720337866078683142),(1162,34088551882790),(1166,8449568162991865798802),(1168,30240126828564),(1171,16980336853),(1174,869297544366473360),(1177,954862638818590869),(1178,6715425583124864860180),(1179,12483723329),(1183,7933059333877948137574),(1184,508942495712141344),(1189,16980344941),(1193,531476438915391510),(1195,508966138030858257),(1196,125908175700070),(1197,59380540940324),(1198,905319193217540233),(1201,124259244089522),(1203,1139531116543770772),(1204,9335169524312118607992),(1206,12550840484),(1208,14094319715),(1213,64874877435911),(1218,563009333827960868),(1219,12483649703),(1220,531457195314110505),(1221,119861130395734),(1222,16980410413),(1223,64877494984711),(1225,328785314934104084),(1229,454914145604149268),(1230,454911396825079828),(1231,454910296172298260),(1232,508963389520060452),(1235,486444290798067748),(1236,7969961829224420925593),(1237,486445391383535689),(1238,139650191532151),(1240,508960090381426720),(1241,508960089106317320),(1242,436895897998401561),(1243,17047175293),(1245,125906229543081),(1246,50583374045204),(1248,16711753881),(1250,117110136520857),(1253,391847256133091353),(1255,136352327729205),(1256,118211594469399),(1257,414377898519330836),(1258,454893802491289620),(1260,67626139820052),(1265,382835107532316680),(1266,7969952814327443783833),(1268,17047126081),(1269,30240126844950),(1271,9298280537558256099353),(1272,102816485245076),(1275,4612194980717128228917),(1277,391843405828882440),(1280,454910296507842580),(1281,17593863921672),(1282,17114292407),(1285,531472590490353686),(1286,67626139820100),(1296,118761685459091),(1298,50583374045252),(1299,680108418610380838),(1304,17047715893),(1305,959369537115160723),(1308,436879402505281556),(1311,140203706032315),(1312,414377898519330841),(1313,139650124685461),(1316,139103053717600),(1318,563017030879158357),(1319,1076425189040603174),(1333,1139541012483276844),(1338,4169401049958951755801),(1339,6510215189),(1341,4169419070954866581540),(1342,138551351525429),(1343,9335119980317432512564),(1344,508960090381426713),(1345,50583239565331),(1346,328789163828871193),(1347,436871705521192977),(1350,18112780208601085385666925855263211524),(1351,109406776270916),(1355,12282405028),(1357,53332018872345),(1358,508967237542551600),(1363,7896030720147173081237),(1364,486444291670253609),(1367,563009333223923732),(1373,53332421550100),(1374,62129588445220),(1377,139652205051969),(1382,50583374045237),(1383,5704925217),(1384,16980328626),(1387,4169419062158102487081),(1389,508942496181854240),(1390,12886425725),(1394,12282405012),(1395,436896998315450393),(1397,436900847009046560),(1398,819722210310119483),(1402,90712930852902),(1403,62128917282833),(1404,59380406231075),(1406,819754096349077556),(1408,531486885618180166),(1409,22541666254865),(1410,1076422440597069897),(1413,4353697344013394501654),(1414,508966138701799465),(1416,454889953395154949),(1421,247724370804678691),(1428,69219341839917902650318868),(1431,6174711875),(1432,12148170806),(1435,508936997617082376),(1436,436879402505281544),(1438,68725584339012),(1443,454910294360227845),(1445,12148170810),(1446,436889300727177233),(1447,981896881436541108),(1448,136123913954144765874656359839850557390852),(1450,531457195313979417),(1451,59380809375812),(1452,7121163823029634252808),(1454,61026049794084),(1457,22542136057861),(1458,46733808017427),(1459,124259512262803),(1461,139102516346904),(1462,4612235519711112863829),(1463,136351590015096),(1464,100617461989524),(1465,125906229297196),(1468,486444291267928132),(1471,436871705521209361),(1472,12147916947),(1474,4612194980717128228937),(1475,959369537115160729),(1480,100066363891861),(1481,138551351017525),(1482,81919790997589),(1485,69219341839917901845012500),(1489,7859258841836089974932),(1492,104466155479194),(1494,119860459159610),(1495,4169292959168036372505),(1497,508960090381426753),(1498,508960089911664705),(1500,959368987359223866),(1501,22541666271249),(1504,495452589698629654),(1507,16980484301),(1508,16913006645),(1510,106114214789265),(1511,454916894383218713),(1514,4169428084752130842692),(1515,1049464070926041191),(1520,436889299586457625),(1523,990910679707459780),(1525,71335183677961896250147016),(1527,508960090515644448),(1528,108309143920738),(1531,463918595744276488),(1532,7969961829221131354137),(1534,116558433525781),(1536,563009333827960900),(1537,139104060399829),(1546,391851654649405465),(1547,4353823453049633685526),(1549,3800421132487614603289),(1550,3209981194294838632456),(1554,563012082741321764),(1558,130307430449349),(1564,19607877717934596599143690807701348358),(1568,463926292795432998),(1570,118761685827763),(1571,9335047916675745087540),(1577,534854781218009700555769921681),(1578,436896996301938708),(1579,8449581680390569533588),(1582,486445391383207977),(1584,436896996302168089),(1587,486444290798067732),(1588,508931499656159237),(1589,12147007509),(1590,6678284364016685645909),(1591,6678284364016685686869),(1592,50583239335955),(1593,454910294360268805),(1594,486444288650321940),(1595,1139532216055283766),(1596,12550840468),(1597,2072781),(1598,563012082606833700),(1600,810740296265924657),(1603,9777071615334374490116),(1609,623986464673543693777091616793),(1612,981896881100972090),(1615,118211795796121),(1625,117110270763161),(1626,6510329877),(1631,8560226109437931724809),(1633,119860459274312),(1637,125358956970084),(1638,139104864895072),(1640,124258908332215),(1641,106115422937111),(1643,139103859155109),(1644,1139466235625775145),(1645,4161200135),(1648,14647129172423903354886),(1650,138551350526005),(1652,495452590638030889),(1654,14631403698),(1656,136351589802104),(1657,105565264224320),(1658,139104865656952),(1660,139654957080789),(1661,454910295165779973),(1662,17047724245),(1663,990911779286196428),(1664,9335119974268372779052),(1669,138552760770684),(1675,99516809420947),(1679,17047134361),(1682,508960089911697440),(1684,7084410014100092207265),(1686,382828510462550021),(1691,104466155479210),(1692,99517144924204),(1693,12483698859),(1695,16711868617),(1699,815242252061605928),(1701,109963310735432),(1702,508967237810921517),(1703,824258247879131176),(1704,7248584771),(1705,53332018855961),(1706,53332622876703),(1708,130307430383661),(1712,973056536625236998775969464324),(1714,9335083946572611223604),(1715,136347495333912),(1717,842272647463247916),(1719,12949938620908582281220),(1721,1328622920084013102),(1722,64878099054599),(1724,125906632220841),(1726,9335047913926362038324),(1728,8560320691077555593380),(1729,138550545711169),(1730,30238650343444),(1731,16912908353),(1732,563012081197359145),(1733,68726725288027),(1737,116004986986521),(1739,53332153114644),(1740,53332153114649),(1743,9335119974268909715500),(1745,4612194980716792684564),(1746,16040444007),(1754,563012083211083856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3061ba80c1133d 0x1654114850d069d 0x2af4291899f0a42 0x8a65c086c28387) (w 0x12ca128cd1f1585 0xb6c428431386ea 0xd0e47d86b485b7 0x1d043088b6d000d)) (q (w 0xa403b85890d7e 0xf3c2ff8c790fae 0x2dcc15a82a10d6a 0x1eb40018714868b) (w 0x119406a43518f42 0x1fd417b87d70666 0x3561a280290bfe 0x36943098adb0e1d))) (q (q (w 0x18bc31588d904b2 0x1140018ac302ea 0x137a1c8c0770052 0xe8663d8623079e) (w 0xd14065802900ee 0xe4406587410747 0x1a1c8c3450606 0xe4439680290746)) (q (w 0xe4601480450006 0x180c2af8bcf0fc1 0x18bc31582591b4a 0x11424087ed0fee) (w 0xe4403b84db0052 0x1fb42c9850a8747 0x2b9c3f087e911ce 0x1fdc06a83511326)))) (q (q (q (w 0xbdc3eb821d0e7a 0x1b740b883a30fea 0x33cc26d87f10fba 0x2b403b85ff0722) (w 0x3560148045068a 0x88c3ab89b51061 0x354014804500ee 0xa44cd8044843b)) (q (w 0x22aa1c8c345015a 0x18821d1c62b0aa2 0xbdc18c43ad9b3e 0x2e445eb83a3075a) (w 0xe4441880911182 0xd142ff821d0fae 0x180c0838029008a 0x87606a8d3f0a2e))) (q (q (w 0x48606a812100b5 0x1ac3de8ae710d1 0x1ae08386030abe 0x1ac30186c70abd) (w 0x11408386050932 0x354014834500ee 0x188c18c406b8242 0x8721c8c4b10982)) (q (w 0x41c30183910242 0x1ac03b8029008a 0x217c57387b280d7 0x220210ecd3f0ae2) (w 0x2e445eb822b0bde 0x24416a821d0932 0x114301812100d6 0xa406a8605068a))))) (q (q (q (q (w 0x21ea090c077020e 0x15941d182f70b12 0x2e4410e84990242 0x24411182d50fae) (w 0x1141a280770bfe 0x180c30281070052 0xc62090c06b01aa 0x21f4240825f0636)) (q (w 0x17fc301806b0242 0x1ae0838029008a 0x1ca4090c0cb0d69 0x87603583450456) (w 0xa8409180910d61 0x35410e8605068a 0x134440849885ab 0xb5439480230ae2))) (q (q (w 0xa8414e86050c06 0xd1403b821d0bde 0x87603580d50052 0x157c3988c250e59) (w 0xa410e860302b6 0x1c7415082b30342 0x1cc216ac06b01aa 0x1c7c0ad872d170a)) (q (w 0xa4022807705aa 0xa610e80d500d6 0xa406a80911485 0x48c302406b868a) (w 0xa61a2802900d6 0x34435f80ad1b2d 0x2cc5cd874080d7 0xd7c1b286430a76)))) (q (q (q (w 0xbdc4b68bac80ef 0x67206ac3cb079e 0x27640b385190dda 0x351c557807b168e) (w 0xd5417b80d50342 0x1bc42fb84c307a2 0xe1c2ea407b8052 0x2c340f8811b0b9a)) (q (w 0x1e243f186390ad6 0x161c5358af90a3e 0x179c2f184230c4a 0xdd41b98abb087e) (w 0x2b41ce810711fe 0x3562fb847f0986 0x3546a38c450565 0x1dc35a807b0e82))) (q (q (w 0x1ae423f89a90dc2 0x34435f84df00d6 0xf3c1b08363015a 0x1bc41e583d106aa) (w 0x2cc29d406b8052 0x2e8c1d040778c86 0x1ee1b1835f00d6 0x20fa06ac06b0575)) (q (w 0xf2c1e789850b26 0x1ac5d186bf0982 0x1ec3a0836306be 0x35432186b50342) (w 0x10fa03dc3fb00d7 0x2c2a06ac423016a 0x74a08dc2970296 0x5c40888d2d0296)))))) (q (q (q (q (q (w 0x17cc63889bd136a 0xb2c0d08b708247 0x56e14e86911202 0x1d420cec3230c45) (w 0xc42c41f18442 0x1a141fb421d8e62 0x1d5c60d88308597 0x2bc08842d58f7a)) (q (w 0x54c20740dd81ba 0xa8406782348633 0xe1e47282b4868b 0xd2a1c8c2590301) (w 0xf0c2eb8327039a 0x42e2895a864f 0xe8e2738aea8743 0x2b9442e809f06c5))) (q (q (w 0xd9c36b43ad87c6 0x17e02f86ba877b 0x96a1c4c3890fc5 0x162c526425b8402) (w 0x11a42a043c38c1a 0x319a1e4c5610092 0x2421e5c9a718d6 0x68c0e240918312)) (q (w 0xf36214893e838b 0x37a16bc33105ad 0x1bc004827d00a6 0xb84100813b026e) (w 0x3342029c2a705be 0x6a445941378d22 0x4ee28f851d0376 0x812095c48b0255)))) (q (q (q (w 0xcc415b42058342 0xf54273884484fb 0x279215bc4fb09ee 0x2a3c21d43d78916) (w 0x8ec48a43dd86ce 0x5460a885cd0472 0xc7a039c2ef00e5 0x77a11cc593099e)) (q (w 0x2d742c88af91ae6 0x8ee2cb81b102ba 0x165c135895b0b9a 0x133c636431f8362) (w 0xc2c01443df8b26 0x86c29681e087c3 0x180c45886210b12 0x17e401483e1111e))) (q (q (w 0x12c44cd883083c3 0x2b430b86230936 0xfd4224853e87eb 0x1814185888f0c46) (w 0x11b21fac88d0052 0x1494254823f0046 0x112431084df0932 0x181431185ed18f6)) (q (w 0x180c2b8804d03b6 0x8c185888e8047 0xfd443e81070052 0x335c15d4023911a) (w 0xf861f0888f0c06 0xc2c24d8a851061 0x8c1f0887d0362 0x16c3ab888904d6))))) (q (q (q (q (w 0xa2011c88d0052 0x8c3fb888d05fe 0x216c0f588308047 0x222430283b5091e) (w 0x2234014805b0eae 0x17b420541eb8046 0x21a424782d50aee 0x1f1c3028603009a)) (q (w 0x2b0a16ac05b0fee 0x7ac43e82d5076a 0x8e44681070046 0x223401181e10e65) (w 0xc0c67e888e8047 0x7ae24982be83c3 0x8e20f0c1e104a1 0x206c385825181aa))) (q (q (w 0xb56258805b0eae 0xb5442d8a330d61 0x22243b789b70342 0x222216ac4b1111e) (w 0x14a40d0836718fa 0x1ac406782a10572 0x216a16ac2d5111e 0xb5644782d507da)) (q (w 0x6bc639807f00cd 0xc843de82e300e2 0x28404d885b061e 0x25b435880cf08ca) (w 0x1d5c68f873318f2 0x216a033c29f00b6 0x19c16a407f99fa 0x26e67e82d480cf)))) (q (q (q (w 0x4c42a281a70ca5 0x26245aa8b030266 0x26c42d80bd18e6 0x206c38587bd135a) (w 0x222402d87570046 0x19c3ed8d1f0e66 0x231c48040678fee 0x1ac404f8a970342)) (q (w 0x19e16a806715ca 0x19c185898d111d 0xad2033c87d03c2 0x48c369409b8662) (w 0x20c406c88690cae 0x2f44d88111137a 0x216c26984a902e2 0x31ec2588cf91012))) (q (q (w 0x19c28b881b0c46 0x8c02d87571112 0x1202011cd1f0e66 0x2184033405b85fe) (w 0x2aea011c023111e 0x2843584067818e 0xbec17787f70fb6 0x2863de80230f3a)) (q (w 0x48e01182030f39 0x4c6135859b09c9 0x4ce0118a310f39 0x1f6a0f0c6910dc5) (w 0x11fc1e4420381f2 0x3342168ba2856b 0x45a16ac381123a 0x278a190c179113e))))))) (q (q (q (q (q (q (w 0x44a198c179113e 0x54419883f3078a 0x4fc0df87670356 0x42420680408227) (w 0x18e435482650c9a 0x318451c81ab02de 0x45c007802701b6 0x3e14782af02e2)) (q (w 0x1f6a03fc07f0265 0x1d5c0d0888f03da 0x2754490830905de 0x8c3ce80a1060a) (w 0x1fdc011879d0186 0x48c44740a18006 0x1e74050887d0612 0xbbc10140a18046))) (q (q (w 0x36e011879d060a 0x36c3fb802313d1 0x8e03f80a10e66 0x314a03fc1a306a5) (w 0x1ba050c04300ea 0x176c31140db848e 0x17e4387412383d6 0x1ab2099c7530006)) (q (w 0xbd4014413f91a6 0x17fc01182230fae 0x7b62698746837f 0x1d5463d86230202) (w 0x4fc0148023037e 0x4cc0808028837f 0x6fc39e85ff0046 0x1cf4018813f0e92)))) (q (q (q (w 0x1f82018c029037e 0x40617e87f1170a 0x8a069c0d315f9 0x18b40114133919a) (w 0x6fe3178022827f 0x1fc2101c1310fe1 0x1fd2111c267044e 0x1e62101c7e10406)) (q (w 0x124c4c542278056 0x2b343c5424789a6 0x1cf4001874884cb 0x21bc132824685fb) (w 0x33fa132c4b109a6 0x40a198ca49090e 0x3960ac8b9101ca 0x40e05e80bb0f19))) (q (q (w 0x56642680e30f59 0x8a10ec21d0fe9 0x15a401143c591b2 0x243c2d383308793) (w 0x68c4c3812c8663 0xbc116412d83ae 0x8b6215885c83af 0x8a1f0c2f50fad)) (q (w 0x24401143338666 0xfb669d80de8123 0x8a1f9c3cd10bd 0x242401143f5947e) (w 0xfe417d87ec87f3 0xff61fe80228807 0xf661ea83d90a45 0xb260aa8cb50591))))) (q (q (q (q (w 0x8a204c2fb0359 0x80419a440b8c56 0xcd650280228403 0x16e181805b0f35) (w 0x80420cc2a70d81 0x116c1dc441b8046 0x1a6c37f43b98aaa 0x18843cd4423818a)) (q (w 0xfac1dc44278606 0x10cc61685f10c56 0x1b040a6878b054e 0x25740ba84fb07fe) (w 0x8c0eb8bb30f0e 0x18c261833f00b6 0xc389841b0266 0xc0c3cd84270812))) (q (q (w 0xba43bf405b85fe 0x16e17d805b00c7 0x7c01089eb0da9 0xee646080228043) (w 0xa741128249059d 0x8061008022844b 0x211a124c4dd057d 0x16cc09f42bf89a2)) (q (w 0xafa213c5cd07d7 0x1a4434b42bf89ae 0x101c2cd882e8863 0xae2219c5d30b9a) (w 0x12c43c58247172a 0x1a7463d82648873 0x41405180a484cb 0x29620487e68147)))) (q (q (q (w 0xab2082c02919e1 0x4442042ad8b0e 0xf1e21083c68813 0x18a2210c3571089) (w 0x336c6b0443b8996 0x115e2fe8c38888f 0xada1a7cb2f069d 0x263c21242b786ae)) (q (w 0xcae195802286af 0x8a192c3250045 0xcbc011432d865a 0x8e19b8022865f) (w 0x172c19bc5b30815 0x116e4d387e0884b 0xe2c1ca88990fd1 0x102c3f581be88c3))) (q (q (w 0x20441d785be88c7 0xf9c1c283e30aca 0x10dc2b284430516 0x1b74285428b88c6) (w 0x1fd21d7c5970fba 0xa43f883af131a 0x1f8409387ed09b6 0x1fb41348597134e)) (q (w 0xa43f8873d0516 0x49e231861308c6 0x165c301855f08b5 0x68423180290fe2) (w 0x1343f64127824e 0x49e23181270517 0x47a1d7c4630099 0xebc0cf86c30132)))))) (q (q (q (q (q (w 0xa41148127152e 0x118c309411f88c6 0x8a600987f4824f 0xa44147863d0f7d) (w 0x6d4157811f0f02 0x1e04093873d0186 0xc140094291823e 0x1e021d7c11f0f02)) (q (w 0xebc08f845b99ca 0xdb466c87f4875f 0x47c3c087e10202 0x27041d781270e7a) (w 0xb82080c2910e32 0xa2a054c5f10152 0x20ec080c4630202 0x49e1f585ca823f))) (q (q (w 0x1b7458083db1221 0x47c3fa84830fba 0x1f841c687f10df2 0x29423987e90912) (w 0x117422f85df0202 0x1fa41c68b4d0df2 0x1c6424487e108e6 0x4040528483091a)) (q (w 0xa2c2dc8bc08517 0x12243f0838d0fe2 0x40405284730fd2 0x17ec2c3827e8517) (w 0x1441b3873d04a6 0x101c246871917aa 0x1f841c687f10906 0x29423987e90912)))) (q (q (q (w 0x16e46da87ed0202 0x120c203811f0fea 0x29424487e10fe2 0x24441ab42538202) (w 0xdac2da838d169a 0x14242c9851d0b96 0x10041d3427f880e 0x2fdc2f5810d0d0e)) (q (w 0x384129827f169a 0x1c643ee86dd0516 0x101c08f87f5091a 0xe343f886f90906) (w 0x11cc3f484890fc2 0x1cf2070c101014a 0x384309410d8c26 0x10b40c385be84a7))) (q (q (w 0x11cc244808907c6 0x3842b28101014a 0x95a0c3c2530d86 0x1fb424186dd036a) (w 0x1fc408f87f5030e 0x123438c84890fc2 0xa20c3c101014a 0x17fc0c382270406)) (q (w 0x40405284830912 0x1814070810d023e 0x40606c86d281c3 0x147406483cb0f01) (w 0x1b741df843b167a 0x3263f6836d0b26 0x259a086c19f0565 0xf84445411f819a))))) (q (q (q (q (w 0x67e19e87de830f 0x80e197832d00dd 0x34400483630251 0x6b2129c4d1090e) (w 0x112c1c241ad88f2 0xaec102845084af 0x9fe1ea8420840b 0x1d02145cae70cad)) (q (w 0x21fc3cd4291889a 0xb542dd82b390b2 0xcb61f181a510ce 0x12440c480750e81) (w 0x1f6203acb930092 0x27ac14b879b1af2 0x15ac06c833d858e 0x1eec14485f7039e))) (q (q (w 0xa2c42c428983ca 0x1cc4144847108ee 0x7943dd887b056a 0x38c2fb833c8513) (w 0xacc03a433d8e62 0xcf416a82910f36 0x7943dd828910ce 0x21ec3aa882f039e)) (q (w 0x71c182879a8513 0xa462b783810536 0x1eec07182851415 0xa4442c821d05a6) (w 0x69443385f50e62 0xf8c3aa882f0aea 0x1d42ba832c834b 0xa240d285bb0f36)))) (q (q (q (w 0x1d63aa882f10f6 0xbbc0138cd30fb1 0x110a0d2c0d70e62 0xbec20c41c98392) (w 0x6fa031c2fb00c6 0xa840124285914a 0x80c09f406380c6 0xa4615087408513)) (q (w 0x13da0fcc1f9027d 0xcac09f42b382e2 0x1df4412871285a7 0xcf6310887a865b) (w 0x6bc665856305c5 0xa7c4f8833d029a 0xcf643d82e90fa2 0x21ec12489271995))) (q (q (w 0xd5c09082da86af 0x486181833f067a 0x48216dc333059d 0x86c665412185fe) (w 0xa410dc62118f6 0xcf4185887a867b 0xbd43e8433d8052 0x62c5e64357864a)) (q (w 0x234c35a43858406 0x4841ab87ec871b 0xd340e688da86af 0xcac11243a78696) (w 0xbdc5d487d0844b 0xd2c1a681cd02ae 0x1f420abc1210fda 0x1fb40ab832505ee)))))))) (q (q (q (q (q (q (q (w 0x36c49641578242 0xbd43e8829f00da 0xd5c1a5834d011a 0x1b60ab81210fda) (w 0x2d42046c5f70775 0x36e266827503a2 0xd601a8745068d 0x209a0abc29f0401)) (q (w 0x188c43d41cd879a 0x4321a3c4b100da 0x195c3d9829d089e 0xd0c39480bd137a) (w 0x1fb41a3838d10a2 0x86c43d410d8242 0xe34499421b80da 0x1fb41fe8d39045e))) (q (q (w 0x3641f943478242 0x264c0888c55104e 0xd5e145885102e2 0x73201ac10b0069) (w 0x38c32e885f00a2 0xd408a80db01b2 0x2d544c48357015e 0x2d8c2fb82ab001a)) (q (w 0xa2c428874f02e2 0x4341a383430e52 0x202c19e887910ee 0xc940bf40358df6) (w 0x21ec3e881210fda 0x1b4a01ac03500da 0x52c42f85d903a6 0x209c2618d99087e)))) (q (q (q (w 0x27c4c9811110a2 0x2b9405680cf0132 0x1ad404980350f66 0x202c1a3874f16c6) (w 0x4341a1872902e2 0x86c036887b0246 0xbbc1fc87d6806b 0xd4201879280db)) (q (w 0x33e10181be813f 0x355206dc4d30495 0x27c252410b825e 0x2a7201ac0350f26) (w 0xc9416f409f866e 0x486192834c821b 0x13cc3548165081d 0x8e011806e8247))) (q (q (w 0x89a070c0e10fe5 0x5fe082812f85f6 0x102c1ff85b306f5 0x1a743cd40fb81f6) (w 0x74e34e80a4839b 0xc3978029025d 0x92e33787308437 0x6fa19ec3090f01)) (q (w 0xd0e20584ff0722 0x6d4023858718e9 0x1f842488342808f 0xc8c0da80c71402) (w 0xcf43fa878103a6 0x2ec02381d2868f 0xcf43fa83470cde 0x8c0df43478f02))))) (q (q (q (q (w 0x1f843df849d02ae 0x1dbc06482f704d2 0x133c01a83470fe2 0x135c1294023814a) (w 0x32601a83470046 0x32424380d10c35 0x8e01a83470046 0x133c05e8da30fe1)) (q (w 0x1efc14f85ae8193 0x324052834705ee 0x8e01a80230e32 0x23e27f808f0319) (w 0xfc02b80790321 0x842064c64d0d6e 0x194c31c84bb016a 0x148c57c80110192))) (q (q (w 0x269c62e81fb0b22 0x41c05ac5970362 0x4c11187dd0dba 0x1a7c2e740c98fe2) (w 0x115c11d8b030ca6 0x31744d389bd0976 0x267c1b985970282 0x23a0c6c1b1017a)) (q (w 0x6fc235832302be 0x6343f4839508ee 0x19bc4d38c5d0fc2 0x6c43ee86dd0192) (w 0x1fc400985970446 0xd401187f503a6 0x8e1e283c08027 0x29417d878f1902)))) (q (q (q (w 0x16041a1408f8026 0x11ec18182fb0f36 0x4a047c013011e 0xbfc08240c98606) (w 0x367a0c6c08f0026 0x646310862309a6 0xb7a011c02310cd 0x2d2c1878439035e)) (q (w 0x134c1238bad0782 0x8c0f586210c46 0xbfc13982ab05d2 0x55c0c080fa8047) (w 0x2b4207dc47b0fb2 0x7ac1a184d31932 0x11ec17f82e901f6 0x51c51240238046))) (q (q (w 0x75a07dc36d133a 0x4c064818d0046 0x92a011c08f014a 0x8c047c0030606) (w 0x732011c013014a 0x26a064c30305f6 0xd040644147853e 0xaa009c0130046)) (q (w 0x1cf2011c03105f6 0x188a015c0130606 0xac3aa81eb03da 0xbfc39e402b8026) (w 0x368a009c02b0026 0x33cc38c802b817a 0x1e0405284cf006a 0x1b0a064c7f10612)))))) (q (q (q (q (q (w 0x21417b87bf1466 0x4c19e80c9031b 0x57c08c40c98452 0x6fc12c8d290676) (w 0x229412641198816 0x6fc24982591a52 0x57e23d83430816 0x3240e6c30b0fe9)) (q (w 0x35ac3ec40c9833a 0xbec3cd819d85d2 0xbec08e41d38606 0x74c04780a4823b) (w 0x292047c0130192 0xbfc06441d38436 0x23ec35c408f811e 0x99427f41eb8f1e))) (q (q (w 0x102c0df82590302 0x7ac07d81910922 0xc047866f006a 0x15820c0c0c9014a) (w 0x60447d854108c6 0x3ec0c884910092 0xc33782fb03d6 0x4c06480a5011e)) (q (w 0x35ac36040fb806a 0x57e23d8a2102be 0x57c24e81330231 0xc33780fb05f6) (w 0x4c04780c9014a 0x3ec6a7811c81f7 0x294001866f03de 0x23e009808f0192)))) (q (q (q (w 0x23c06483371a99 0x4e0098221006a 0xbec1138029009d 0x23e18180c8809f) (w 0x4a07dc2fb0755 0x23c3cd80630136 0x4c34e80c905f6 0x23e1fc84ae8027)) (q (w 0x32601481050e5d 0x89a047c08f044d 0x275401a41058612 0x1eea08cc0c70eaa) (w 0x41442c81190772 0x92a082c2270026 0x17e4301830b13de 0x4160828029008a))) (q (q (w 0x4c08cc3f90635 0x416082811d9116 0x3960cd80e509fd 0x412036c06d044d) (w 0x11bc0724105876a 0x416082811c8267 0x1dfa08ec25d084d 0xbdc38b415f80e6)) (q (w 0x4c1fc80910303 0x7b6048824a8323 0x86e24382bf09fd 0x646009819103d9) (w 0x2d442c41ed8616 0x64413588170e0e 0x86c0f68755006a 0x7b412580130312))))) (q (q (q (q (w 0xaa05ac1ed110e 0x8344864191899e 0x7b6009832f0406 0x33a412e83c900c9) (w 0x164c09f85b30b9a 0x8341fc826c841b 0x7b601a801303da 0xbdc0af81e700c9)) (q (w 0x7b41958225023a 0x19601a80130b26 0x9ec588880f0cb1 0x1f5414b8b551312) (w 0xc3c19f85f719b6 0x1edc1018071064a 0xee40df80350026 0x2d4082801300ca))) (q (q (w 0x79e17b873a80cb 0x79a0f6c013064a 0x7b42c9811d0562 0x1940f88013006a) (w 0x66c42c40658616 0xb140db80c101b2 0xa5c4e588670cb2 0xc9410187d900e2)) (q (w 0x6fc2fb8817061e 0x1d5401a80130f76 0xee405a810500ca 0x60c1be40658026) (w 0x39205ac34d0696 0x1f62060c46f09ae 0xe1403240e585da 0x57a032c1bf0026)))) (q (q (q (w 0x2d409f410585e6 0x31ec6ac800a816b 0x80c0c5862106a6 0x2e0328013016a) (w 0x2f243c0805b044d 0x8e401740138016 0x1cf43fa84cf01aa 0x29436e87dd01c2)) (q (w 0xf140ba8ada80cb 0x1943008065016b 0x1c01a800b0026 0x32411340078026) (w 0x16c097401385f6 0x476300873c80cb 0x19b2097c1ab0625 0xc2417b878101a2))) (q (q (w 0x60e00387f50e32 0xa7c2bd419b8606 0x13ac1d282dc83db 0x13dc27d886706e2) (w 0x114c23a882f0962 0x1c41b384511746 0x24c055806f0a42 0x7b40ab89710342)) (q (w 0x1f6414f8691170e 0x1eec0ba82e905fe 0xd400580d1102e 0x1cc46c180d115ca) (w 0x18040c180070336 0x2c0c40340078306 0x26d40c8843b02ce 0x5c427d858f017a))))))) (q (q (q (q (q (q (w 0x16bc05240938992 0xbdc3df829f0126 0x2c3ee83090f02 0x3002055c035000e) (w 0x362c27d858f04fe 0x2ae18180aa82cf 0x41c3fa809b0439 0x60e17d879b00c6)) (q (w 0x47405580070fea 0x145418b855a800f 0x73c0ea840d0b66 0x1b740ae827705ce) (w 0x178c3f085910fba 0x29ec55483d90a0e 0x196c2cb8277106a 0x31c26189d28157))) (q (q (w 0x1e040da883b023b 0x35520aec0350016 0x98c0ef869b09d2 0x193401f81fb03ee) (w 0x1431c87e30cd6 0x154c57b895b15f2 0x3540e18373157a 0xb0a01fc4c3018a)) (q (w 0x145414c81d115ae 0x17dc1b9841f0712 0x1fa4234807a8337 0x2af43d083a10336) (w 0x1b740e185530fc2 0xe1a0cdc0e10fba 0x1c640cd81c3853a 0x1fc457b80c501aa)))) (q (q (q (w 0x46c186419b8986 0x98c211411b8986 0x17dc180811b07ee 0x46e2618af701aa) (w 0x46c28d83c7103d 0x18e431f86770c9a 0x66c002c1a7000a 0x185c26180d5018a)) (q (w 0x1fc415587dd0dba 0x1c640e187a101c2 0x66e150835e8237 0x70e1b3851d12e2) (w 0xc540e185870d01 0xd406886910492 0x46c05241c3800e 0x2c01a815d0386))) (q (q (w 0x1fc208dc719000e 0xfc3f8415d8b2e 0x9a40ae87dd0dba 0x57601a800b0236) (w 0xd43d0865b0fe1 0xaf418f87f08387 0xd408d815d0386 0x46c21b80648237)) (q (w 0x2403d40658016 0x18e4122854480f7 0xc720aecaf90b9a 0x69c64341c38d36) (w 0x5540e181f50dfe 0x5f40628b2f05d2 0x233c06a8bb515b6 0x9cc00e81750986))))) (q (q (q (q (w 0x10dc03280c903ae 0x19608d800b006a 0x55617d814d0f55 0x5541248d7d0c4d) (w 0x194052811b05f6 0x26c403d4155800e 0x92431189270962 0x14c20bec00b02ea)) (q (w 0x2940aa817d028e 0x984003811b00ca 0x26340038065014a 0x2af402f4065800e) (w 0x17dc4bd816b0692 0x353413381410476 0x165c4ab81b112b6 0x46e0148cf480bf))) (q (q (w 0x29417d8227131a 0x19400380e10006 0x52c10b86d28283 0xacc20e85d901b2) (w 0x2aec08887e10fd2 0x26d46cc84c31536 0x2940b884c7017a 0x51e3ee80650016)) (q (w 0x3643d0828d05b5 0x1cc01389d5055e 0x5563c080bb036a 0x14740d0859f1165) (w 0x189c2c38af90a3e 0x224c06e87cf095a 0x131c5b184370dba 0x2fe4102416b82e2)))) (q (q (q (w 0x26c43f0880108e2 0x19720bec42902e2 0x17542fd815304ea 0x101c0288bef022a) (w 0x1fa440087e10076 0x11c44c987e0834f 0xd9c15d8501015a 0x14244ad851d0342)) (q (w 0x189c2c38d01034e 0x5ac3f4817d0962 0x1c0a3817102aa 0x51e032800b006a) (w 0x139456b82cb06ed 0x1bc2c3851d00e2 0x10ac09c862712e2 0x804170878b09aa))) (q (q (w 0x18c00182fb126e 0x924187827302f6 0x29426382c90136 0x18c0bd8adb003a) (w 0xd400381470006 0x5da00ec0650016 0xc03180a50136 0x76032801d0fe2)) (q (w 0x165c2e680ab0475 0x6c4135805f106a 0x17c17f87f080bf 0x2c01a8141003a) (w 0x17e12481bc803b 0x1d4a032c14d0e8d 0x8e00e873d0046 0x6bc35680cb13e1)))))) (q (q (q (q (q (w 0x1cec255829f05c6 0x188431182e900ca 0x2c003870f00b6 0x8e011801d0e7a) (w 0x2e8c25889b10e85 0x14842c383670c4e 0x2e1c4b881a10a3e 0x1a44174873b053e)) (q (w 0x5d417d873701a2 0xd438780070046 0x7c400e873d0016 0x7439e82ff003a) (w 0x18c04d82fc800f 0x1c39e82fb0e6e 0x31b43c04007803a 0x884260859313ee))) (q (q (w 0x101c212401d8fea 0x19604288b88047 0x1c6400e80a508b6 0x13040158034803b) (w 0x2c00380a50442 0x5a430c85d480df 0x10840b3840502f2 0x30044c2858f002e)) (q (w 0x116a00bc5931b16 0x1c00e806f031a 0x763fa80350016 0xc0c00e40138026) (w 0x1b4416b86d880df 0x740ce805a8137 0x1bc39880070026 0x2145c340138016)))) (q (q (q (w 0xbec174879b0fb2 0x1c03780130e62 0x1bc0c14013803a 0xf2009c013003a) (w 0x5bc31a881f0c96 0x2d941e389b30356 0x1fa200ec36d0a0a 0x21fc0638445077a)) (q (w 0x33ec00e87e10986 0x1b743ee8719051e 0x4bc490401d83de 0x130c063843f088a) (w 0x763ee86dd003a 0xf60a584eb12a5 0x1e0400e887f0129 0x1c0f7871919e6))) (q (q (w 0x44a00ec00b006a 0x30c14789211472 0xdd40d5806080df 0x23fc5208c710296) (w 0x1bc261887f004e 0x1f7436e81ef0186 0x85c23089d0804f 0x1f8408887e9083a)) (q (w 0x361469282b30422 0x2f3c05e8c551536 0x1e842fb81710986 0x74013878104aa) (w 0xd400587dd000e 0x2ec007401d81c2 0x4c00e883a801f 0x1b4a00ec0070442))))) (q (q (q (q (w 0x5fc00e4027885e 0xbec08d822680c3 0x74009806103a6 0x352c68b806a80c3) (w 0x29402d8bb5010a 0x26c403d878a80df 0x9203dc4b109aa 0x19545ab8367023e)) (q (w 0x7cc0f58895098e 0x26c4a0878b0942 0x35440ba807b05d2 0x5d403d894b12ae) (w 0x1bc032824905f6 0x179c3a683d2804b 0x2b44de8211087e 0x2bdc362871713e2))) (q (q (w 0xc2618085119e 0x1962fb80a500b6 0x1941248927033d 0x1844a082e9004a) (w 0x5d40098007006a 0x13a012c01d0016 0x2cc4117404f83de 0x158c0cf406181f6)) (q (w 0x92449b833305c2 0x49a032c05b00c6 0x1943be406f880e 0x9f2027c04f05f6) (w 0x954042835100c6 0x2c0128061009e 0x88400e8013000e 0x33cc3c04013800e)))) (q (q (q (w 0x961108006803b 0x13d2027c2ff0025 0x1a9c020840f00f2 0x6e400e40618c9a) (w 0x1e61898a9a80cb 0x1e409d84091405 0x6a428e84c704de 0x14242cb817112b6)) (q (w 0x1e4032871880f3 0xe743ee86dd03de 0x1fa443f801c80cb 0x130c5bc83670dae) (w 0x19941428192803b 0x344209812b18f2 0x29424583050f02 0x1942cb8049003a))) (q (q (w 0x3646c986d2803b 0x5c46cc81110fd2 0x7438c8065017a 0x11c425687f880cb) (w 0x4ec05c87ce80f7 0x224c3d080dd18aa 0x1ec3f4815b098e 0x19405283050f02)) (q (w 0x1b7400e871902e2 0x940e68597073a 0x4c003800b006a 0x165c0114007809e) (w 0x13c00387e1004a 0x1e00580350026 0x23f408383051acd 0xdcc04587e28027))))))))) (q (q (q (q (q (q (q (q (w 0x2de4107831301aa 0x130c4ad81a90376 0x1b442f985970a12 0x23ca00ec1b90f06) (w 0x9602486c101e6 0xa2406b81850141 0xedc1ff85cb0b66 0x941cd851d06ce)) (q (w 0xa5c00e878d0916 0x124284828102be 0x4c0dc877d0b2e 0xd400581ef03e2) (w 0x1e4200ec00701ae 0x355401e84e9071e 0x2bdc31c86890a8a 0x2de444b80d506e6))) (q (q (w 0x6ec38388170f76 0x130c4ad830b0352 0x962f985970a12 0xc2c42c8bf107ad) (w 0x263401289a10342 0x7c42cb8013003a 0x1c00581ef01ae 0x4e1ce80350a12)) (q (w 0xf3a00ec3050f2d 0x161c4ad402591f6 0xc2c443404f8c42 0xd40f881b1009e) (w 0x1962d983f4809f 0x263403dc30b0ea9 0x13c2cb8c5d0026 0x2f5c3014013806a)))) (q (q (q (w 0x57a045c753009f 0x89c01a828105da 0x22e009808b000e 0x4c02781b91109) (w 0xd404581ef044e 0x82c02180ce809f 0x1cdc0d085d504ba 0x1e1c203883512b6)) (q (w 0x742cb81b90732 0x17fc00980070016 0x242a00ec04f006a 0x1c00e898d0462) (w 0x10c01887528087 0xc2c417401d803a 0x219a018c98d0026 0x31041858859193e))) (q (q (w 0x175412e81b3039e 0x101c4ad81a11356 0x2c0f885970062 0x17fc4c6801303b6) (w 0x263403d801d006a 0x20d42d088868027 0x2634009801d8362 0x6e40f84013806a)) (q (w 0x165c01180788063 0x1b443c1871303e2 0xd4009800b0062 0xc1441a87968027) (w 0x1512009c0350026 0x1e6a018c695088e 0xc9435040438616 0x6844b6890a809f))))) (q (q (q (q (w 0x4c0f8859712b6 0x263400e8035131a 0x31a432c4013806a 0x1cdc1408104803b) (w 0xffc3ca8cbe80f3 0x354c6cc8b79022e 0x1ee0b884c3017a 0x36407183cd0f1d)) (q (w 0x193428686388117 0x2e405780410276 0x1b9a020c111022a 0x364045877d0656) (w 0x158403d878d0082 0x131c13780230f0e 0x165c03c871302e2 0x1c00580350f2e))) (q (q (w 0x1cdc3c186d10026 0x40c02c4013860a 0x196c21b84c3007e 0x6c2d982d30efa) (w 0x1e0c36887970b2e 0x1c00580130362 0x34da009c305006a 0x2634485832503f2)) (q (w 0x80a009c0070026 0x1a020c30f0afa 0xc4c0f8405980da 0x20da036c43f0356) (w 0x2a0c57b81510216 0xdcc49a851b00ce 0x31c26181f111fe 0x1cfc36487490e72)))) (q (q (q (w 0xc9c00580350e6e 0x1e6003801307fa 0x1c039c3f900e5 0x231c01f407b806a) (w 0x1e343c186d1020e 0x3543cb80050f2e 0x1e343be84c3018a 0x1e403d86d10f06)) (q (w 0xd4083832700b2 0x4c003833f0016 0x274c03688fe800b 0x14246ba8bfd007f) (w 0x1b626180d3165e 0x18e409f81d9149d 0x442f380610082 0x2a6c6c288ff1576))) (q (q (w 0x5c41218117179e 0x1b4389877d0206 0x14246ba8b2f01aa 0x402008c0d30986) (w 0x4443c78787083a 0x5c41218bcf1536 0x57c17787130206 0xd400881bf064a)) (q (w 0xee400584c3000e 0x3c0f84011800e 0x1bbc1dc87ad001f 0x443c687230ffe) (w 0x460058007006a 0x43a020cbfd008d 0x40c5818d850d36 0x1b44389877d0f2e)))))) (q (q (q (q (q (w 0x2cbc06a80c50082 0x2c26180350022 0x16400280070772 0x17941498a8c8083) (w 0x31d41578b6317c2 0x2ff40da8171052a 0x1043c687230dde 0xd400280590022)) (q (w 0x1c1c01f40058016 0x4626180c7102e 0x8542eb83c904b5 0x44177815f064a) (w 0x463cd87550346 0x4401fc1b50239 0x1c1c00740118f36 0x6943dd400f902e))) (q (q (w 0x1c01a8755001e 0x44398803f0016 0xd4002879b10b2 0x1600980070016) (w 0x9243c580730069 0x3e0098007124e 0x1400780730f35 0x202002c007006a)) (q (w 0x1ab2007c4df004a 0x4604083fd11f6 0x45c1ba8d6f0631 0x36645bc8abb0222) (w 0xeda012c171017a 0xd7c1018449010e 0x330c03f82331a72 0x249c02f80090b6e)))) (q (q (q (w 0x13ec1ff8025055a 0x31ec1598af71362 0x188c25886210b0e 0xd4008817103e2) (w 0x4600980070016 0x44443280d9004d 0x118c05e817115ce 0x1ee415689b5105a)) (q (w 0x2c08d88430192 0x31ec11286210052 0x9600880070026 0x3e3118c7b001d) (w 0x1ac1b2800d0afd 0x242db89c51696 0x2c4938c7716d6 0x31ec31182250052))) (q (q (w 0x440f780070026 0x1c005800f004a 0x3b40ae8614801b 0xc846388a9b165e) (w 0x1aa435586611066 0x2d8c18c801f02a6 0x366425082b30222 0xab426f802f017a)) (q (w 0x3e0b884b10b0e 0x84c28e85b5056d 0x2d8c4d885090002 0xa341bf400182e2) (w 0x200467681bf1316 0xf441aa83fb0002 0x22dc63b80091362 0x5c40078437124e))))) (q (q (q (q (w 0x12c40088025001a 0x8943118c7b0b0e 0x4c00580350c42 0x21c0964001800e) (w 0xd4c19282030106 0x3604281a30466 0x1400080070eaa 0xe4398400f8026)) (q (w 0x7e00280010023 0x2a1c34d810f110d 0x130c05e8c711b0a 0x5c45b188170e0e) (w 0x946858858804b 0x1eea012c0291116 0x3c00f8025044a 0x2c01a80050002))) (q (q (w 0x852000c013000e 0x163a487cb064a 0x175a007c2f70001 0x57c19282150836) (w 0xd41848737001e 0x87c0008013000e 0xfe43ea400f8002 0x962648250803f)) (q (w 0xe742108405024d 0xdac0b288148053 0xa43c384e51362 0x362c2c78207004a) (w 0x6dc2c987830da2 0x1dfc19284c90ede 0x3c184879705ee 0x4003800b006a)))) (q (q (q (w 0x26c40158016801f 0x1e5c00bc1710992 0x4c003833f006a 0x2c03d800f0da2) (w 0x26c40b340298002 0x24c3cb85930057 0x13240b8802916c6 0x2c007807b0f06)) (q (w 0x175a007c0350002 0x271400287cb02ae 0x164c63740059696 0xa417b80048053) (w 0x21417b8608800b 0x1c0f880050e1e 0x2c009800f006a 0x3e43e540058002))) (q (q (w 0x31b417b8b4b138a 0xa6264805d0b26 0x1c8c0d083290571 0x1cb42c98025130a) (w 0x1b1417b8717053e 0x132400280290e36 0x3c01a80010016 0x5a002c0070026)) (q (w 0x7c41ef833f0dde 0x9617b8bb8802f 0x234c6a382bb12da 0x40058035002e) (w 0x140038013001e 0x4e17b801e801f 0x4c2c981910055 0x3c264817116c6))))))) (q (q (q (q (q (q (w 0x2c0038001000a 0x32cc39c4001806a 0x3a2002c7490e1e 0xad43c3400781ce) (w 0xea2005c7370f1e 0xe43cd400f8066 0x5e28b80008027 0x2dc427804b0621)) (q (w 0xfe43bf401f8002 0xfe40f3402985ee 0xae014830b001a 0x18ec2d982d90b09) (w 0x1a542f5854d07b6 0x9040e785df0bc6 0x305460b845d09d6 0x362c1c58795065a))) (q (q (w 0x22c2c385bf16fe 0x7bc1f1884f0aba 0x34c3be86d1020e 0x1aa408440338002) (w 0xe4c32e868b02f2 0xfe21686c0806b 0x132454080330f0d 0x7e185801e8067)) (q (w 0x10dc09980c10359 0x58c0184041820e 0x2eec0b681150172 0xc601d80e313f6) (w 0x2cdc01880410f1d 0xcc00f87870076 0x1b443be80d30f2e 0xa7c19c401f867e)))) (q (q (q (w 0x45a582348067 0xfe4185802505ee 0x1bc200fc02b003e 0x61a012c001068a) (w 0x41f180250066 0x17c200fc01f044e 0x1e040318025807e 0x2b72015c00107c6)) (q (w 0xfe185800104be 0x17c200fc01f0056 0x41f186910522 0xce200fc01f0f36) (w 0x1dfa015c00107c6 0xae01582f70832 0x10600083e30869 0x1ae2023c3030f01))) (q (q (w 0x10dc47d807d08ea 0xf8c01981808097 0x2dcc00040598002 0x271417a8b4a80bb) (w 0x7c02c80d100ba 0x1134281402b8056 0x41f18567038e 0x406886f680b3)) (q (w 0xac009873080bf 0x7e1dc8013803e 0x41f182a30049 0x4c00f878105d6) (w 0x961c08000803f 0x2015c1c70001 0x14d400040618a76 0x1b6299800080d7))))) (q (q (q (q (w 0x2039c52f0001 0x5c1bc4079831e 0x1f6295800080f7 0x203fc5390001) (w 0x5c0cc408183ba 0x2164dd80008107 0x2043ca7f0001 0x25a4000408b9652)) (q (w 0x2565cd80008127 0x204dc23d0001 0x359400040a18706 0x2be5f580008157) (w 0x205bc2710001 0x159400040b98e1a 0x30e2b680008183 0x2062c6e50001))) (q (q (w 0x15bc00040c78292 0x3662ae800081af 0x206ec6cf0001 0x360400040e190da) (w 0x3a6319800081cf 0x2076c3e30001 0x1bd400040f3913a 0x3ee2b3800081f3)) (q (w 0x2026c04d0001 0xfc4000410185f2 0x41624080008207 0x2084c3ef0001) (w 0x2564000410b909e 0x4461688000821f 0x2089c3110001 0xa6c0004117846e)))) (q (q (q (w 0x47662b80008237 0x2093c22b0001 0xaa4000412b8c1e 0x4be1438000825b) (w 0x2099c7730001 0x2cc00041398c86 0x4ee14180008167 0x209ac1350001)) (q (w 0x7140004141846a 0x5262708000828f 0x203bc0770001 0xeb4000414b99ae) (w 0x54e16a8000829b 0x20aac1e10001 0xf740004157868a 0x576198800082b7))) (q (q (w 0xa2a0afc1c90001 0x7f40004163802e 0x5e00b80748003 0x15ea000c6910001) (w 0x1e4030407581e2 0x59e18187f281e3 0x1340098001003d 0x3cc0ad807e8027)) (q (w 0x5a6050807e803f 0xd8405b80a100d9 0x2de0a480ed0b7e 0x46a0b5c3090025) (w 0x5aa0adc12d02b6 0xa9c1aa416b8c2e 0x1f0440184290be2 0xd6407687271136)))))) (q (q (q (q (q (w 0x17dc38d835d06b6 0x5ae0b588130f46 0x1c4c3c38a750f2d 0x55c1af416d8e6e) (w 0x1eec05d892082af 0x2ee39880d70342 0x2344fd80370161 0x2ce459b803501c6)) (q (w 0x1d5405f80510076 0xa3c443840702b6 0x7a01ac0130f76 0xd200fc0fb01da) (w 0x4c05d882f060a 0xe9a01ac16b0e62 0x1fd417787d9064a 0x1f6201bc16b05f6))) (q (q (w 0xdc176805187f2 0x4c17d87f5006a 0x55c03b403582d6 0x43c20c809c806f) (w 0x94043842b12ce 0xa841b040258216 0xac34885bf021e 0x3b406c80d7004a)) (q (w 0x161c0118cc2804b 0x943108c7b124e 0x101c00f4023828a 0x4141828022803f) (w 0xf3c05388e28047 0x8e011869c811b 0xd60b585bd006a 0x5ac01a8023102d)))) (q (q (q (w 0x1b04152810e8047 0xd607680370d22 0x1e0201bc1a100c1 0x10ac116810f00c6) (w 0xee40114061833e 0x18e00982fb19ca 0x1f7204ec3b9139d 0x43c182fb0772)) (q (w 0x1e1a031c0630046 0x16cc54e81350216 0x51439b82d304d6 0xd601a8155029a) (w 0x1e5c1b38037175d 0x1e1c0b687370f02 0x554076810b0002 0x8c03180ff006a))) (q (q (w 0xdc5e38060806f 0x8c03180ed006a 0x4aa01ac0630d3a 0xbec1dc8305095a) (w 0x1340118063006a 0x34409c8b708047 0xde3c18012806b 0x2dc40d081ff06a9)) (q (w 0x164068800504ce 0x10dc00980370fba 0x1615e8023020e 0x17dc3e0861115d9) (w 0x204c3d188170066 0xce0768013006e 0x10ac1b080cd0239 0x36406b80b70b7e))))) (q (q (q (q (w 0x18601180ed0916 0xf3a031c0ed0b7d 0x134427f40a7915e 0x5a4457835e8163) (w 0x3b407d81490236 0x2fe18480328177 0x29c42380a101e1 0x3b453b82af0342)) (q (w 0x20bc20387bb051e 0xcc44380bb00c2 0xcc05f87c5017e 0x2ee03c884680c3) (w 0x1d02066c3f91725 0x10405b80730862 0x1fd40c480b10176 0x121c06687d905ca))) (q (q (w 0xcc01180bf00c2 0x205c18280128067 0x3e2009c033017e 0xee4009403383c6) (w 0x29f407681368083 0x4c0118035006e 0x1400940358082 0x4a002c0350082)) (q (w 0xc1c0724013866a 0x1601a80050026 0x13bc0674013820a 0x3ec0708055082e) (w 0x1cdc135809e806b 0x5140128787006a 0x1422a804b0026 0xde00983050046)))) (q (q (q (w 0x4c01181530069 0x300c6234035800a 0x9ac2ea85870c3e 0x943c38737080e) (w 0xd40028013028a 0x4c0e580d6804b 0x4c18280248083 0xaec0a58062804b)) (q (w 0x9402f80d10112 0x140118037006a 0x624058815c804b 0x140118025090e) (w 0x119c07b813c804b 0x135405388bf11c6 0x106201ac42908ea 0x2845f34037860a))) (q (q (w 0x258c00980370766 0x14076803508ea 0x8fc09440358046 0x11d4214803501a2) (w 0x10201ac02301da 0x43a020c02302a6 0x12e0028691011a 0x3a45e38037169d)) (q (w 0x1a44087804b0142 0x12e002801301f6 0x189c03e811f079d 0x22401184d500c6) (w 0x104002804b006a 0x10618280aa806b 0x12e01a80050026 0x13745a7803719d9)))))))) (q (q (q (q (q (q (w 0x4c00280350096 0xde5b383ce806b 0x344294404b81da 0x12e011804b0142) (w 0xd402582ff0959 0x960128013000a 0x10ac08782a5079d 0x1f0c17686c0806b)) (q (w 0x1401a80408097 0x33b2020c0250026 0x1600284dd006a 0x1415282a30095) (w 0x401280130082 0x3043034001804a 0x37a000c0230002 0x5240d1812f07d2))) (q (q (w 0xac07940058002 0xa841af80b88027 0x14a011c0850056 0x93c35f8219064a) (w 0x400280fd0186 0x289a012c1490346 0xd60618027039e 0xbc42e580650f95)) (q (w 0x1f9401a8821080e 0x4012858700f2 0x961838221051e 0x13c42c382790ba1) (w 0x454412812f02f2 0xe2c1d885b3183a 0x20406e8195005a 0x56416381cf0482)))) (q (q (q (w 0x51c39182211396 0x1bbc0f7833f01da 0xb60d18001109a 0x144c2c38b050441) (w 0xb44108089000a 0xc1c07d800101da 0x1e3414780d3004a 0x9600088590002)) (q (w 0x293401385e1144d 0x73c09685870226 0x7c11040278186 0x5243cd80270f0e) (w 0xe741848016803f 0x54407a402783de 0x130c00b89b1080e 0x142c382210612))) (q (q (w 0xcfc00f8021004e 0x5a002c1ef01a6 0x7e0f7839d0616 0xc94110859b00dd) (w 0x1e6c3c382f50efe 0x16002801f060a 0x7e342801500f5 0x130451283670235)) (q (w 0xca010c79b0f1e 0x21fc43340278792 0x860108309005b 0x125a019c1ef002d) (w 0x144c2d98221080e 0xc1c019839d0112 0x3ec07680210086 0x1df2002c025000a))))) (q (q (q (q (w 0x14010c7bb0612 0x98c0a185c6800b 0xc9409f85b3153a 0x53c17b8af70efe) (w 0x26c420383c309e6 0x130436880c70f0e 0x1e5c000878d0e6e 0x1164342807a804b)) (q (w 0x29dc56784050746 0x107c1e18783073a 0x130451289bd002a 0x1ea2019c0010f1a) (w 0x15c5ae82450106 0x1adc3348a9d09da 0xda43228459102a 0x540198787073e))) (q (q (w 0x1e3c4de8a25007a 0x34c3cb80250786 0x1cdc26086d10f06 0x963cd80010f1a) (w 0x177c22c801f0879 0x29345578d8b080a 0x166c09883c31b12 0x1cdc26080250f2e)) (q (w 0x43c6879b0f06 0x960028309003f 0x442c80c70059 0x48c4d8402d803e) (w 0x21fc2618ce100ce 0x21643838887080e 0x1d54016882f0002 0x84002801f004a)))) (q (q (q (w 0x28c07783ce800b 0x2b40368125010e 0x12451289bd06ce 0x3b41ce82b50016) (w 0x3ec0f780010f1a 0x101c2c384248017 0x175c0058787015e 0x38426181630e26)) (q (w 0x1e5c07680fb004e 0x4d2005c0010f1a 0x2bd403f401f8b66 0xf41b380150d36) (w 0x31c3c78a25137a 0x34c3c180ed01b2 0x5639b80010f1a 0x2bdc00a809f0f0d))) (q (q (w 0x2c39b826b01aa 0x1e342618797020a 0x412005c0050002 0x140058015860a) (w 0x8600a877c8017 0x8c002c0050016 0x8e00080448017 0x16cc19286830151)) (q (w 0x13045068a4c804b 0x17c420e8440804f 0x9c1488141015a 0x40c03f858706ce) (w 0xb606c80ed0272 0x1ac1b38587004d 0x943cf402780fe 0xb42cd82f50036)))))) (q (q (q (q (q (w 0x1eec07680d91662 0x2a200dc0010f5a 0x2d2c19285f1018a 0x3b442c82f70f96) (w 0xd842df40258002 0x1cc406c80ed11f6 0x94016830b02c6 0x254056805c804b)) (q (w 0x58c398402d8272 0xb6076802d0072 0x9141cf80eb0581 0xfdc32f863b069e) (w 0x191c34d859d0b1a 0x10cc2ea863f0c72 0x5cc00c8b1b01aa 0x9ac20389b102ca))) (q (q (w 0x1d544178887136a 0xb41858707102e 0x17dc01280230986 0x400d802e8047) (w 0x1c5447d86e08037 0x1eb400d87a7136a 0x2c01187390002 0xdc26f400b800a)) (q (w 0x14005862318f6 0x116a002c00101da 0x54002800100b6 0x4002805b0f02) (w 0x3b4013821c8017 0xac02c8001014a 0x6e005800501f6 0x26a011c0b503ad)))) (q (q (q (w 0xbdc04a87bf015a 0x1d52012c1390fea 0x3b401283030046 0x14052801b0016) (w 0xbfc3fa401b8002 0x1400d830b0047 0x65c04d83ec8037 0x4ac08483e504ae)) (q (w 0x2cc09c80770276 0x1882012c00101da 0xa7c2bd8b670222 0x2d9c004402781da) (w 0x364080806306c2 0x66c087400981da 0x294261843d083a 0xac05c83670002))) (q (q (w 0xce17f87a0805b 0x1efa004c02d0011 0x18fc1fb8989004e 0x5cc00c8b1b01aa) (w 0x75c11189b102ca 0x1b7439e80090fc2 0x405284c30fba 0xbfc2fb802d004a)) (q (w 0x140128033004a 0x23c002c01b0016 0xc6a004c0051116 0x144458009009e) (w 0x6e5b386f08017 0x1407681030266 0x944da882c804b 0x1d4c00088570192))))) (q (w 0x7a40614025800a 0x3b4192810d0152 0x945b781870002 0x9e002800b0012) (w 0x9c41681311109 0x2c3a98009004a 0x222c0b380051116 0x9800a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1744998),(1,5704785945),(2,100063679135841),(3,1764733060227308270370662765346820),(4,1135043457753858145),(6,106115020169260),(7,328801260268756997),(8,138550612819992),(9,129754520166502),(10,2072629),(11,9297717526030707130408),(12,382846103521140741),(13,1117016967100145784),(14,19608405013539547329330336048605241360),(15,1139542113269981225),(16,139100436201526),(17,138551351017517),(20,106114952699956),(21,12148088997),(23,116560380239984),(24,19607877688222222193778163772498845702),(28,138550613057660),(31,12886384765),(34,14228562004),(35,105565196886068),(38,2039910),(40,138551418126394),(49,1044943977416294502),(52,180759195041033694149603393540),(58,100617260572823),(60,15906480172),(63,127558517031076),(69,8338666980382398390292),(72,106113140523052),(73,1139547061073166456),(75,382838407610703891),(77,102816485113900),(78,136351723749429),(82,14228652116),(92,107763482263654),(97,118210990227558),(99,968384433018437734),(105,100067638714487),(108,15638012006),(109,9335038907825880506464),(112,139103791849574),(115,1044951675205755044),(118,1859686),(125,15637749862),(128,139101979877478),(129,1062960025125568556),(130,2072620),(136,139104127500435),(139,109963445084262),(140,12953034872),(144,12953542816),(147,12148162604),(156,12148056108),(166,12282404966),(175,9298203960424356692013),(196,106113677860960),(197,106113677795424),(223,190),(224,16979460192),(242,100616656707686),(257,12953575568),(260,1139531116207931488),(270,1135023667216056444),(275,12080578612),(293,83571205996568),(405,12953575607),(431,1613970),(433,1728658),(459,1116992225336828024),(476,1581239),(508,1581243),(517,238),(520,138555109081153),(522,114912455172192),(561,103),(617,139103053766752),(731,14631403719),(735,8560307172580884021350),(812,2393487760056462351299445629517828),(814,3763523139640452431888),(845,163424709428498568361369796612),(884,139104060285024),(928,16912629884),(993,12483444794),(1007,119860459208768),(1130,16980336736),(1149,12147957907),(1220,531457195314110505),(1225,328785314934104084),(1272,102816485245076),(1363,7896030720147173081237),(1367,563009333223923732),(1390,12886425725),(1394,12282405012),(1402,90712930852902),(1409,22541666254865),(1421,247724370804678691),(1447,981896881436541108),(1450,531457195313979417),(1452,7121163823029634252808),(1459,124259512262803),(1464,100617461989524),(1494,119860459159610),(1507,16980484301),(1508,16913006645),(1588,508931499656159237),(1609,623986464673543693777091616793),(1638,139104864895072),(1731,16912908353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x240028015044d 0x188400d80928017 0x14004800b01da 0x261b7800e800b) (w 0x2e3cd8029008d 0xbec17780510fe9 0x1c5a005c00b0612 0x3e05680bd0136)) (q (w 0x1fc1f3815f0019 0x4c07d80ed0056 0xd7c5b385b6801b 0x3b409c807f00c6) (w 0x6e081807901b2 0x2f4012c08b155d 0x4e41fc82f70e2e 0x402284cf01da))) (q (q (w 0x9e005803f0616 0x48447d82f50f85 0xd8a014c1890122 0xa7c4f885f10196) (w 0x3b456e802d8272 0x1400580270052 0xe7407340278616 0x40f780fb002e)) (q (w 0x1a6c5ac40178272 0x58432e80090cb2 0x20bc4c9803b0062 0x6c05e80971606) (w 0x1f6414b8b551312 0xcfc01c83f90496 0x440b870710b2 0x2c00b87550bee)))) (q (q (q (w 0x2601387bb000a 0x874174802d0fb1 0x2c07680090fea 0x8a004c001004e) (w 0x324c2df400d801a 0x17dc07680d9018e 0x20bc00088590f76 0x205c63480bd00d2)) (q (w 0x1d54000802f10b2 0x2400887bb001a 0x2d3a004c00b004e 0x3ec07083f911aa) (w 0x10541048b4e8017 0xfe40df82030316 0x3600280090202 0x1c3c780db169d))) (q (q (w 0xc3c10182c500e2 0xa5c3688783037e 0x1dfc00587371312 0x465e386e8800f) (w 0x641258b1b000d 0x1dfc1358297003a 0x7043c187370f0e 0x34c30b80010f1a)) (q (w 0x1c4187800b020a 0x5400881bf0406 0x2400683f90042 0xbfc3c04007800a) (w 0x1c082800b860a 0xbcc5d640078012 0x41446a801107f2 0xd7c5b38110801b))))) (q (q (q (q (w 0x3b401580130172 0x102a003c009000e 0x1f7c269861f003e 0x412008c0110e7a) (w 0x34003801105fe 0x1e00280090382 0x2600381191115 0x1c00484110fe5)) (q (w 0x160028007199a 0x361c3c040078772 0x2a9a004c0071792 0x79408b8ae50186) (w 0x133c012400d853a 0xbdc1858139001e 0x407683b9014a 0x2dc2007c0050012))) (q (q (w 0xbc04c826b15ea 0xb3c09380010e82 0xa7419582cd039e 0x34007821d0eaa) (w 0x3600280090002 0xa741958075059d 0x240068039007e 0x1c0058105000a)) (q (w 0x89a004c005029a 0x2e0028009013a 0x1fcc00183970e5d 0x40048857000e) (w 0x134002800b053a 0x8c6 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h30 h44 h52 h58 h63 h64 h66 h81 h92 h111 h117 h120 h122 h123 h125 h128 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4086,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1017 u92 92),Z2022,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z361 71),Z4160,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1213,Z2259,Z3632⟩,⟨Z543,(R u30 Z1515 30),(R (R Z2484 u111 111) u128 128),(R Z3931 u120 120)⟩,⟨Z791,Z1752,(R u37 Z2714 37),Z4019⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4105,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u30 Z1094 30),(R u57 Z2070 57),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨(R u65 Z424 65),(R u121 Z1271 121),Z2276,Z3691⟩,⟨Z583,Z1581,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3949⟩,⟨Z864,Z1822,Z2771,Z4035⟩⟩,⟨⟨⟨Z164,Z4126,Z164,Z164⟩,(R u7 Z1146 7),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3323⟩,⟨Z455,(R (R Z1362 u28 28) u155 155),Z2341,Z3866⟩,⟨(R u14 Z656 14),(R u30 Z1608 30),Z2610,Z3986⟩,⟨Z889,(R u37 Z1873 37),(R (R Z2856 u117 117) u120 120),Z4051⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4142,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1186,Z2200,Z3425⟩,⟨Z500,(R (R Z1496 u94 94) u125 125),(R Z2378 u78 78),Z3912⟩,⟨Z758,(R u101 (R u65 Z1698 65) 101),(R Z2645 u123 123),Z4003⟩,⟨Z948,(R u101 Z1933 101),(R u57 Z2925 57),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4090,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1021 u92 92),Z2029,(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨(R u71 Z366 71),(R (R Z4164 u63 63) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1225,Z2263,Z3644⟩,⟨Z547,(R u30 (R u14 Z1519 14) 30),(R u57 Z2490 57),Z3936⟩,⟨Z803,(R Z1763 u66 66),Z2754,Z4023⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4109,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1112,(R u121 Z2093 121),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨(R u65 Z431 65),(R Z1282 u81 81),(R u101 Z2307 101),Z3753⟩,⟨(R Z595 u92 92),Z1585,Z2573,Z3954⟩,⟨Z871,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2797,Z4039⟩⟩,⟨⟨⟨Z187,(R Z4130 u63 63),Z187,Z187⟩,(R u71 Z1161 71),Z2156,Z3328⟩,⟨Z460,(R (R Z1366 u28 28) u155 155),(R u14 Z2345 14),Z3899⟩,⟨(R (R u14 Z674 14) u142 142),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2618 u52 52) u179 179),Z3990⟩,⟨Z908,(R u37 (R Z1888 u5 5) 37),Z2875,Z4055⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4146 u63 63),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1194,(R Z2220 u123 123),Z3491⟩,⟨Z512,(R u30 (R u14 Z1503 14) 30),Z2386,Z3917⟩,⟨Z765,Z1723,Z2677,Z4007⟩,⟨(R Z964 u81 81),(R u101 Z1938 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4096 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1044 u5 5),Z2034,(R u57 Z3112 57)⟩,⟨Z386,(R u57 Z1242 57),Z2267,Z3661⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1554,(R u57 Z2503 57),Z3941⟩,⟨(R Z807 u78 78),Z1788,Z2760,Z4027⟩⟩,⟨⟨⟨Z156,(R Z4113 u63 63),Z156,Z156⟩,(R Z1126 u94 94),(R u121 Z2106 121),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨Z443,Z1322,Z2329,Z3811⟩,⟨(R u14 Z605 14),Z1590,Z2586,Z3958⟩,⟨Z877,Z1848,(R (R Z2803 u117 117) u120 120),Z4043⟩⟩,⟨⟨⟨(R u14 Z264 14),Z4134,(R u14 Z264 14),(R u14 Z264 14)⟩,(R u71 Z1169 71),(R Z2167 u122 122),Z3359⟩,⟨Z482,(R (R Z1391 u92 92) u123 123),Z2356,Z3903⟩,⟨(R u7 Z722 7),(R (R Z1657 u92 92) u128 128),Z2626,(R Z3995 u120 120)⟩,⟨Z919,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R Z2883 u64 64) u184 184),Z4059⟩⟩,⟨⟨⟨Z334,Z4150,Z334,Z334⟩,Z1199,Z2251,Z3524⟩,⟨Z522,(R u30 Z1507 30),Z2444,Z3922⟩,⟨(R u14 Z771 14),Z1728,Z2687,Z4011⟩,⟨Z971,(R u37 (R u7 Z1962 7) 37),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R Z4075 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z4100,(R Z61 u130 130),(R Z61 u130 130)⟩,(R (R (R Z1075 u69 69) u81 81) u117 117),(R Z2060 u120 120),Z3166⟩,⟨(R u65 Z415 65),(R u57 Z1250 57),Z2271,Z3668⟩,⟨Z573,Z1565,Z2547,Z3945⟩,⟨(R u1 Z819 1),Z1814,Z2767,Z4031⟩⟩,⟨⟨⟨Z160,Z4118,Z160,Z160⟩,(R u7 Z1135 7),Z2126,Z3319⟩,⟨(R u14 Z451 14),(R (R Z1339 u94 94) u122 122),Z2335,Z3823⟩,⟨Z641,Z1598,(R Z2591 u122 122),Z3982⟩,⟨Z882,Z1867,Z2813,Z4047⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4138,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1175 71),(R (R Z2191 u44 44) u171 171),Z3386⟩,⟨Z493,(R u30 Z1449 30),Z2367,Z3907⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1672 1) 37),Z2639,Z3999⟩,⟨Z932,(R u37 Z1908 37),(R u57 Z2921 57),Z4063⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4155,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1203,Z2255,Z3608⟩,⟨Z529,(R u30 Z1511 30),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3926⟩,⟨Z776,Z1735,(R Z2694 u120 120),Z4015⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 (R u71 Z1988 71) 101),(R u57 Z3013 57),Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4087,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1018 u92 92),Z2023,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z362 71),(R Z4161 u63 63),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1219,Z2260,Z3633⟩,⟨Z544,(R u30 (R u14 Z1516 14) 30),(R (R Z2485 u111 111) u128 128),(R Z3932 u120 120)⟩,⟨Z794,Z1755,(R u37 Z2716 37),Z4020⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4106,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1103,(R u57 Z2074 57),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨(R u65 Z427 65),(R u121 Z1274 121),(R u37 Z2278 37),Z3696⟩,⟨Z585,Z1582,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3951⟩,⟨Z865,Z1825,Z2776,Z4036⟩⟩,⟨⟨⟨Z184,Z4127,Z184,Z184⟩,(R u7 Z1148 7),(R (R Z2142 u58 58) u170 170),Z3324⟩,⟨Z456,(R (R Z1363 u28 28) u155 155),(R u14 Z2342 14),Z3868⟩,⟨(R u30 (R u14 Z664 14) 30),(R u30 Z1609 30),Z2613,Z3987⟩,⟨Z901,(R u37 Z1879 37),Z2862,Z4052⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4143 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1189,Z2205,Z3427⟩,⟨Z503,(R (R Z1498 u94 94) u125 125),(R Z2379 u78 78),Z3913⟩,⟨(R u14 Z759 14),(R u101 (R u65 Z1703 65) 101),(R Z2646 u123 123),Z4004⟩,⟨Z950,(R u101 Z1934 101),(R u57 Z2926 57),Z4068⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z4091,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,(R Z1022 u92 92),Z2030,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R u71 Z367 71),Z4165,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1231 u120 120),Z2264,Z3645⟩,⟨Z548,(R u30 (R u14 Z1520 14) 30),(R u57 Z2493 57),(R Z3937 u63 63)⟩,⟨Z804,Z1765,Z2755,Z4024⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4110 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1115,(R u121 Z2096 121),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨Z436,Z1288,(R u101 Z2311 101),Z3754⟩,⟨(R Z596 u92 92),Z1586,Z2579,Z3955⟩,⟨Z873,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2798,Z4040⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4131 u63 63),(R Z188 u66 66),(R Z188 u66 66)⟩,(R u71 Z1163 71),Z2161,Z3351⟩,⟨Z469,(R Z1388 u92 92),Z2346,Z3900⟩,⟨(R u7 Z710 7),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z2619 u52 52) u179 179),Z3991⟩,⟨(R (R Z911 u66 66) u81 81),(R u101 Z1890 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4056⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4147,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1195,(R (R Z2221 u111 111) u123 123),Z3505⟩,⟨Z515,(R u30 Z1504 30),Z2389,Z3919⟩,⟨Z768,Z1724,Z2681,Z4008⟩,⟨(R Z966 u81 81),(R u101 Z1939 101),(R u121 Z2942 121),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4097,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1047 u5 5),Z2048,(R u57 Z3123 57)⟩,⟨Z387,(R u57 Z1244 57),Z2268,Z3663⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1558,(R u121 Z2516 121),Z3942⟩,⟨(R Z808 u78 78),Z1791,Z2764,Z4028⟩⟩,⟨⟨⟨Z157,Z4114,Z157,Z157⟩,(R Z1127 u94 94),(R u121 Z2109 121),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨Z444,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2330,Z3817⟩,⟨(R u14 Z609 14),Z1592,(R Z2588 u122 122),(R Z3959 u63 63)⟩,⟨Z878,Z1852,Z2806,Z4044⟩⟩,⟨⟨⟨Z289,Z4135,Z289,Z289⟩,(R u71 Z1171 71),(R Z2168 u122 122),Z3382⟩,⟨(R (R Z487 u66 66) u78 78),(R (R Z1392 u92 92) u123 123),Z2358,Z3904⟩,⟨(R u7 Z723 7),(R (R (R Z1658 u92 92) u94 94) u128 128),Z2627,Z3996⟩,⟨Z921,Z1905,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4060⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4151,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1200,Z2252,Z3545⟩,⟨Z523,(R u30 (R u14 Z1508 14) 30),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3923⟩,⟨(R u14 Z773 14),Z1729,Z2688,Z4012⟩,⟨Z982,(R u37 (R u7 Z1971 7) 37),(R u57 Z3001 57),Z4076⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4101 u63 63),Z88,Z88⟩,Z1076,(R Z2061 u120 120),(R u30 Z3178 30)⟩,⟨(R u65 Z418 65),(R u57 Z1251 57),Z2272,Z3670⟩,⟨Z574,(R Z1577 u63 63),Z2560,Z3946⟩,⟨(R u1 Z827 1),Z1817,Z2768,Z4032⟩⟩,⟨⟨⟨Z161,Z4120,Z161,Z161⟩,(R u7 Z1137 7),Z2135,Z3320⟩,⟨(R u14 Z452 14),(R (R (R Z1340 u92 92) u94 94) u122 122),(R u14 Z2336 14),Z3824⟩,⟨Z644,Z1600,(R Z2592 u122 122),Z3983⟩,⟨Z883,Z1868,(R Z2832 u63 63),Z4048⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4139 u63 63),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1177,(R (R Z2193 u44 44) u171 171),Z3388⟩,⟨Z496,(R u30 Z1450 30),Z2369,Z3908⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1677 1) 37),(R Z2641 u123 123),Z4000⟩,⟨Z935,(R u37 Z1910 37),(R u57 Z2922 57),(R Z4064 u63 63)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4156,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1206,Z2256,Z3609⟩,⟨Z535,(R u30 (R u14 Z1512 14) 30),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3927⟩,⟨Z777,Z1737,(R Z2696 u120 120),(R Z4016 u63 63)⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 (R u71 Z1997 71) 101),(R u57 Z3014 57),Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4088,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1019,Z2025,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z364 71),(R Z4162 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1220,Z2261,Z3635⟩,⟨Z545,(R u30 (R u14 Z1517 14) 30),(R (R Z2486 u111 111) u128 128),Z3934⟩,⟨Z801,(R Z1760 u66 66),(R Z2722 u181 181),Z4021⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4107,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1106,(R u57 Z2076 57),(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨(R u65 Z428 65),(R u121 Z1277 121),(R u37 Z2290 37),Z3750⟩,⟨(R Z593 u92 92),Z1583,Z2568,Z3952⟩,⟨Z866,Z1831,Z2778,Z4037⟩⟩,⟨⟨⟨Z185,Z4128,Z185,Z185⟩,(R u7 Z1149 7),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3325⟩,⟨(R u14 Z458 14),(R (R Z1364 u28 28) u155 155),Z2343,Z3895⟩,⟨(R u30 (R u14 Z668 14) 30),Z1614,(R (R Z2615 u52 52) u179 179),Z3988⟩,⟨Z903,(R u37 Z1880 37),Z2863,Z4053⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4144,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1191,(R (R Z2217 u111 111) u123 123),Z3446⟩,⟨Z505,(R u30 Z1501 30),(R Z2381 u78 78),Z3914⟩,⟨(R u14 Z762 14),(R u101 (R u65 Z1704 65) 101),Z2675,Z4005⟩,⟨Z952,(R u101 Z1936 101),(R u57 Z2927 57),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4092,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1028,Z2031,(R u57 Z3110 57)⟩,⟨⟨(R u71 Z368 71),(R Z4166 u63 63),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1235,Z2265,Z3647⟩,⟨Z551,(R u30 Z1522 30),(R u57 Z2497 57),(R Z3938 u63 63)⟩,⟨(R Z805 u78 78),Z1773,Z2757,Z4025⟩⟩,⟨⟨⟨Z141,Z4111,Z141,Z141⟩,(R Z1123 u94 94),(R u121 Z2100 121),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z440,(R u30 Z1305 30),(R u101 Z2320 101),Z3756⟩,⟨(R Z597 u92 92),Z1588,Z2580,(R Z3956 u120 120)⟩,⟨Z875,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2799,Z4041⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4132,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u71 Z1165 71),(R Z2164 u122 122),Z3352⟩,⟨Z470,(R (R Z1389 u92 92) u123 123),(R u14 Z2347 14),Z3901⟩,⟨(R u7 Z713 7),(R (R (R Z1655 u92 92) u94 94) u128 128),Z2621,Z3992⟩,⟨(R (R Z913 u66 66) u81 81),(R u101 Z1891 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4057⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4148,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1197,(R (R Z2222 u111 111) u123 123),Z3506⟩,⟨Z519,(R u30 Z1505 30),(R Z2408 u63 63),Z3920⟩,⟨(R u14 Z769 14),Z1726,Z2682,Z4009⟩,⟨(R Z969 u81 81),(R u101 Z1940 101),(R u121 Z2943 121),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4098,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1051,Z2055,(R u57 Z3124 57)⟩,⟨(R u1 Z389 1),(R u57 Z1245 57),Z2269,Z3665⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1559,(R (R Z2537 u81 81) u117 117),Z3943⟩,⟨(R Z810 u78 78),Z1799,Z2765,Z4029⟩⟩,⟨⟨⟨Z158,Z4115,Z158,Z158⟩,(R Z1128 u94 94),Z2112,Z3317⟩,⟨(R u14 Z447 14),(R (R (R Z1337 u92 92) u94 94) u122 122),Z2332,Z3818⟩,⟨(R Z625 u5 5),Z1594,(R Z2589 u122 122),Z3980⟩,⟨Z879,Z1865,Z2807,Z4045⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),(R Z4136 u120 120),(R (R (R Z298 u66 66) u69 69) u78 78),(R (R (R Z298 u66 66) u69 69) u78 78)⟩,(R u71 Z1172 71),Z2170,Z3384⟩,⟨(R (R Z488 u66 66) u78 78),(R Z1393 u123 123),Z2361,Z3905⟩,⟨(R u7 Z725 7),Z1659,Z2632,Z3997⟩,⟨Z922,(R u37 Z1906 37),(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4061 u120 120)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4152 u63 63),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1201,Z2253,Z3550⟩,⟨Z525,(R u30 Z1509 30),(R (R Z2457 u44 44) u176 176),Z3924⟩,⟨(R u14 Z774 14),Z1732,Z2689,(R Z4013 u120 120)⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R u37 (R u7 Z1973 7) 37),(R u57 Z3002 57),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4102 u63 63),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u30 Z1087 30),Z2064,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z421 65),(R u121 Z1265 121),Z2274,Z3689⟩,⟨Z577,(R Z1579 u63 63),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3947⟩,⟨(R u1 Z828 1),Z1818,Z2769,(R Z4033 u63 63)⟩⟩,⟨⟨⟨Z162,(R Z4124 u120 120),Z162,Z162⟩,(R u7 Z1139 7),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3321⟩,⟨(R u14 Z453 14),Z1341,(R u14 Z2339 14),Z3825⟩,⟨(R (R Z646 u69 69) u78 78),Z1605,(R Z2593 u122 122),Z3984⟩,⟨Z884,Z1869,Z2850,(R Z4049 u63 63)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4140,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1182,(R (R Z2194 u44 44) u171 171),Z3390⟩,⟨Z497,Z1484,Z2372,Z3909⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1678 1) 37),(R Z2642 u123 123),Z4001⟩,⟨Z940,(R u37 Z1911 37),(R u57 Z2923 57),Z4065⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z4157 u63 63),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1209,Z2257,Z3610⟩,⟨Z540,(R u30 Z1513 30),Z2474,Z3928⟩,⟨Z778,Z1749,(R Z2698 u120 120),Z4017⟩,⟨Z999,(R u101 (R u71 Z2000 71) 101),(R u57 Z3015 57),Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4089,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1020 u92 92),Z2028,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z365 71),(R Z4163 u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1222,Z2262,Z3641⟩,⟨Z546,(R u30 Z1518 30),Z2488,Z3935⟩,⟨Z802,(R Z1761 u66 66),Z2753,Z4022⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4108,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1109,(R u57 Z2080 57),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨(R u65 Z430 65),(R u121 Z1280 121),(R Z2299 u173 173),Z3752⟩,⟨Z594,Z1584,Z2571,Z3953⟩,⟨Z868,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2796,Z4038⟩⟩,⟨⟨⟨Z186,Z4129,Z186,Z186⟩,(R u71 Z1158 71),Z2154,Z3327⟩,⟨(R u14 Z459 14),(R (R Z1365 u28 28) u155 155),(R u14 Z2344 14),Z3896⟩,⟨(R u30 (R u14 Z671 14) 30),(R u30 Z1620 30),(R (R Z2616 u52 52) u179 179),Z3989⟩,⟨Z905,(R u37 Z1885 37),Z2869,Z4054⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4145,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1193,(R (R Z2219 u111 111) u123 123),Z3488⟩,⟨Z509,(R u30 Z1502 30),Z2383,Z3916⟩,⟨Z764,Z1712,Z2676,Z4006⟩,⟨Z961,(R u101 Z1937 101),(R u57 Z2928 57),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4095 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1032,Z2033,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z369 71),(R Z4167 u63 63),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1239 57),Z2266,Z3651⟩,⟨Z557,Z1553,(R u57 Z2499 57),Z3940⟩,⟨(R Z806 u78 78),Z1787,Z2758,Z4026⟩⟩,⟨⟨⟨Z155,Z4112,Z155,Z155⟩,(R Z1124 u94 94),(R u121 Z2102 121),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨(R u14 Z441 14),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2325 u111 111) u125 125),Z3757⟩,⟨(R Z598 u92 92),Z1589,Z2583,Z3957⟩,⟨Z876,Z1846,(R (R Z2802 u117 117) u120 120),Z4042⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4133,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u71 Z1167 71),(R Z2166 u122 122),Z3353⟩,⟨Z476,(R (R Z1390 u92 92) u123 123),(R u14 Z2348 14),Z3902⟩,⟨(R u7 Z714 7),(R (R Z1656 u94 94) u128 128),Z2624,Z3993⟩,⟨Z917,(R u101 Z1898 101),(R (R Z2882 u52 52) u184 184),Z4058⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4149 u120 120),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1198,Z2250,Z3519⟩,⟨Z520,(R u30 (R u14 Z1506 14) 30),Z2435,Z3921⟩,⟨(R u14 Z770 14),Z1727,Z2683,Z4010⟩,⟨Z970,(R u101 Z1941 101),(R u121 Z2944 121),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4099,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R Z1072 u69 69) u81 81) u117 117),(R Z2058 u120 120),Z3158⟩,⟨(R Z410 u137 137),(R u57 Z1248 57),Z2270,Z3666⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1564,Z2541,Z3944⟩,⟨(R u1 Z814 1),Z1813,Z2766,(R Z4030 u120 120)⟩⟩,⟨⟨⟨Z159,Z4116,Z159,Z159⟩,Z1129,Z2117,Z3318⟩,⟨Z450,(R (R Z1338 u92 92) u122 122),(R u14 Z2333 14),Z3820⟩,⟨Z637,Z1595,Z2590,Z3981⟩,⟨Z880,Z1866,Z2810,(R Z4046 u120 120)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4137,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1174 71),Z2188,Z3385⟩,⟨(R (R Z491 u66 66) u78 78),Z1447,Z2366,Z3906⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1666 1) 37),Z2633,(R Z3998 u63 63)⟩,⟨Z926,(R u37 Z1907 37),(R u57 Z2920 57),Z4062⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z4154 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1202,Z2254,Z3603⟩,⟨Z526,(R u30 (R u14 Z1510 14) 30),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3925⟩,⟨Z775,Z1734,Z2693,Z4014⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R u37 (R u7 Z1974 7) 37),(R u57 Z3003 57),(R Z4078 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4103,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u30 Z1091 30),(R u57 Z2067 57),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R u65 Z422 65),(R u121 Z1268 121),Z2275,Z3690⟩,⟨Z579,Z1580,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3948⟩,⟨(R Z833 u145 145),Z1819,Z2770,Z4034⟩⟩,⟨⟨⟨Z163,(R Z4125 u120 120),Z163,Z163⟩,(R u7 Z1143 7),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3322⟩,⟨Z454,Z1358,Z2340,Z3854⟩,⟨(R (R Z647 u69 69) u78 78),Z1606,Z2594,Z3985⟩,⟨Z887,Z1870,(R (R Z2855 u117 117) u120 120),Z4050⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4141,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1183,(R (R Z2195 u44 44) u171 171),Z3424⟩,⟨Z499,(R (R Z1495 u94 94) u125 125),(R Z2377 u78 78),Z3910⟩,⟨(R u71 Z748 71),(R u101 (R u65 Z1692 65) 101),(R Z2644 u123 123),Z4002⟩,⟨Z943,(R u101 Z1932 101),(R u57 Z2924 57),Z4066⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4159,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1210,Z2258,Z3613⟩,⟨Z541,(R u30 (R u14 Z1514 14) 30),(R (R Z2482 u111 111) u128 128),Z3930⟩,⟨Z790,Z1750,(R Z2699 u120 120),Z4018⟩,⟨Z1009,Z2011,Z3052,Z4085⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
