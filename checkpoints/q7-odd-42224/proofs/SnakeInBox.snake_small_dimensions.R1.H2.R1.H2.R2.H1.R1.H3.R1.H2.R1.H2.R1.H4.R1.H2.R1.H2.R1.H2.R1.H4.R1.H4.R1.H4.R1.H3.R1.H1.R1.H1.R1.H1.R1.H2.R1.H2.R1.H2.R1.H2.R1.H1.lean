import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2485735 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (lf 15503515811) (lf 14430150867) (lf 13577312605488510992432)) (node (node (lf 1695919) (lf 139648446742556) (lf 1695919) (lf 1695919)) (lf 106114751783085) (lf 1827035) (lf 1720444884832075870)) (node (node (lf 2080563219) (lf 14228774996) (lf 2080563219) (lf 2080563219)) (lf 140200551866527) (lf 15504023779) (lf 3211559)) (node (lf 1318945) (lf 119311039013061) (lf 68727060930667) (lf 3359063))) (node (node (node (lf 2483200005) (lf 1695879) (lf 2483200005) (lf 2483200005)) (lf 10994736874783114616866) (lf 119311307415701) (lf 2056439)) (node (node (lf 14027202705) (lf 117660227125306) (lf 14027202705) (lf 14027202705)) (lf 12550824083) (lf 15101173917) (lf 3252619)) (node (node (lf 1261025489527685128) (lf 123159530176596) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 565315) (lf 59930162274341) (lf 3408183)) (node (lf 87046200935750735069642768) (lf 5436448837) (lf 132507057873125) (lf 3539297))) (node (node (node (lf 1630343) (lf 85772107743256) (lf 1630343) (lf 1630343)) (lf 6936768500368374268044) (lf 9076798002144061472918) (lf 16577781975)) (node (node (lf 1677893651) (lf 125357211287616) (lf 1677893651) (lf 1677893651)) (lf 1531963) (lf 105784551419033653416149022) (lf 3178765)) (node (node (lf 102815008776339) (lf 131956428636256) (lf 102815008776339) (lf 102815008776339)) (lf 55531042021381) (lf 61029808136231) (lf 3522881)) (node (lf 1335331) (lf 909391) (lf 9298240007368016167116) (lf 3359083))) (node (node (node (lf 42334217707533) (lf 138548666662936) (lf 42334217707533) (lf 42334217707533)) (lf 12819226795) (lf 119311307448473) (lf 16980598971)) (node (node (lf 117108257235091) (lf 2031683) (lf 117108257235091) (lf 117108257235091)) (lf 103916399599773) (lf 1585320401457250336) (lf 3424537)) (node (node (lf 1302559) (lf 17047683198) (lf 1302559) (lf 1302559)) (lf 56630687899719) (lf 1621353597059760200) (lf 3244363)) (node (lf 55528357404677) (lf 132505178579145) (lf 132507192090799) (lf 3424627)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (lf 1450151) (lf 14430134419) (lf 132507192107217)) (node (node (lf 3288473613) (lf 13892943916) (lf 3288473613) (lf 3288473613)) (lf 132504104607919) (lf 14967070931) (lf 1720444884832075870)) (node (node (lf 118207768879251) (lf 15034081376) (lf 118207768879251) (lf 118207768879251)) (lf 1581121) (lf 15504007331) (lf 3326247)) (node (lf 53328528793625) (lf 972891882211819656) (lf 68726792478765) (lf 3539287))) (node (node (node (lf 13221601413) (lf 14362402902) (lf 13221601413) (lf 13221601413)) (lf 129205167038635) (lf 52232641470487) (lf 2056419)) (node (node (lf 1812111379) (lf 131953878499386) (lf 1812111379) (lf 1812111379)) (lf 2523156) (lf 16980287645) (lf 3326211)) (node (node (lf 14563877001) (lf 16644735060) (lf 14563877001) (lf 14563877001)) (lf 1614019) (lf 13134568224772871192612) (lf 3522871)) (node (lf 123705863954589) (lf 14027432133) (lf 130307900350637) (lf 3391845))) (node (node (node (lf 9740205138888510980100) (lf 10201096216) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 8707709974640019669132) (lf 136903762043093) (lf 8523849851)) (node (node (lf 5704425491) (lf 138551351017536) (lf 5704425491) (lf 5704425491)) (lf 1414197357163397146) (lf 140202833862875) (lf 3260687)) (node (node (lf 10477894764999764770828) (lf 131956697071716) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 117111747322053) (lf 13208364209366475784230) (lf 3211591)) (node (lf 2886000675) (lf 1958095) (lf 1957999) (lf 3211631))) (node (node (node (lf 95117487743109) (lf 10469531676) (lf 95117487743109) (lf 95117487743109)) (lf 16040583343) (lf 136904298930329) (lf 16846250171)) (node (node (lf 117108257235077) (lf 17046683715) (lf 117108257235077) (lf 117108257235077)) (lf 139101174472877) (lf 193520556703776) (lf 3162395)) (node (lf 2080595991) (lf 127008023060679) (lf 7449960547) (lf 3457357)) (node (lf 15369281699) (lf 123709085524113) (lf 140203773485287) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 10470088732) (lf 1335443) (lf 1335443)) (lf 1450121) (lf 186922681647124) (lf 1085498367919390896)) (node (node (lf 3288604689) (lf 131952938975276) (lf 3288604689) (lf 3288604689)) (lf 106114751766673) (lf 15101288605) (lf 1148555360443678910)) (node (node (lf 963857191877664902) (lf 16107823216) (lf 963857191877664902) (lf 963857191877664902)) (lf 175926222913568) (lf 57731139264581) (lf 3244337)) (node (lf 53328528777241) (lf 1794253) (lf 68727060930637) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 16107044871) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1053937981860438178) (lf 1540278906820018198) (lf 1859763)) (node (node (lf 10134659219) (lf 12885450816) (lf 10134659219) (lf 10134659219)) (lf 2539558) (lf 1135030266031079580) (lf 3482023)) (node (node (lf 32437539397651) (lf 125358687682646) (lf 32437539397651) (lf 32437539397651)) (lf 1613893) (lf 129757741858980) (lf 3506491)) (node (lf 123705863938201) (lf 15906480325) (lf 132507057823917) (lf 3539301))) (node (node (node (lf 13490004101) (lf 13892780056) (lf 13490004101) (lf 13490004101)) (lf 3288719399) (lf 123709622509721) (lf 8523833451)) (node (node (lf 1677893637) (lf 14228676692) (lf 1677893637) (lf 1677893637)) (lf 9224227824150620029098) (lf 140202699612375) (lf 3358995)) (node (node (lf 88521223397517) (lf 131956831289446) (lf 88521223397517) (lf 88521223397517)) (lf 117111478853765) (lf 1071983720075411622) (lf 3342663)) (node (lf 11476983971) (lf 62128917192781) (lf 62129856897071) (lf 3375473))) (node (node (node (lf 95118293049477) (lf 13892812828) (lf 95118293049477) (lf 95118293049477)) (lf 62126769446959) (lf 9150593986187843240088) (lf 208915598884972)) (node (node (lf 954846693886673028) (lf 117661166649416) (lf 954846693886673028) (lf 954846693886673028)) (lf 1135011022429847708) (lf 1013431976446263456) (lf 3326235)) (node (lf 12819112095) (lf 1646665) (lf 16040960235) (lf 3277139)) (node (lf 15369281669) (lf 8855446076609906966672) (lf 9372026984762365821102) (lf 3375485)))) (node (node (node (node (lf 1089541) (lf 12886007872) (lf 1089541) (lf 1089541)) (lf 32438613270563) (lf 119311307530437) (lf 1007715)) (node (node (lf 14026940557) (lf 13087752250) (lf 14026940557) (lf 14026940557)) (lf 16174817457) (lf 15101239501) (lf 3162371)) (node (node (lf 13745439023113) (lf 16913129596) (lf 13745439023113) (lf 13745439023113)) (lf 12953559201) (lf 55531981545509) (lf 3473717)) (node (lf 35736342700049) (lf 1794243) (lf 68726792429613) (lf 3440993))) (node (node (node (lf 581639) (lf 16912449543) (lf 581639) (lf 581639)) (lf 59926672416781) (lf 9076798002144061571270) (lf 16712130791)) (node (node (lf 12013723795) (lf 13893107776) (lf 12013723795) (lf 12013723795)) (lf 1581209) (lf 69825498701911) (lf 3383707)) (node (node (lf 10404369013426501148690) (lf 138552827412566) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 55531042054213) (lf 1892455) (lf 3408193)) (node (lf 123705863905425) (lf 15906480269) (lf 139104127590605) (lf 3457383))) (node (node (node (lf 7379382255801213173892) (lf 125354526933016) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449468967) (lf 123709622493385) (lf 8255135803)) (node (node (lf 5704491029) (lf 15033983072) (lf 5704491029) (lf 5704491029)) (lf 9224227823600260169882) (lf 9371954918371161129118) (lf 3227927)) (node (node (lf 12684894365) (lf 16644964464) (lf 12684894365) (lf 12684894365)) (lf 7822338331541218279556) (lf 62129454243941) (lf 3457353)) (node (lf 3020202019) (lf 62128917192721) (lf 110621361578709332567638062) (lf 3482023))) (node (node (node (lf 9961593105864873607174) (lf 126454307012636) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446929) (lf 8255168603) (lf 16980599021)) (node (node (lf 47830433718291) (lf 16644636744) (lf 47830433718291) (lf 47830433718291)) (lf 140200686117051) (lf 6778806307) (lf 3178785)) (node (lf 14966579355) (lf 12101532526851584983048) (lf 15772442795) (lf 3424597)) (node (lf 6912532515) (lf 5704933395) (lf 62129856946225) (lf 3473789))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408255) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15503581351) (lf 14698586323) (lf 13577312605488510795824)) (node (node (lf 927837191354318982) (lf 102266124582956) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030849709) (lf 1794259) (lf 210015244730478)) (node (node (lf 5838659603) (lf 14362001487) (lf 5838659603) (lf 5838659603)) (lf 864796144299262110) (lf 15772459235) (lf 3227943)) (node (lf 18144022470681) (lf 972891882211819716) (lf 62129722712109) (lf 3408215))) (node (node (node (lf 78582687194285503361908741) (lf 14227767303) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 102816082665643) (lf 14295802005) (lf 2023651)) (node (node (lf 7674638256168252833928) (lf 123157785346106) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102266595197074) (lf 16980385949) (lf 3260675)) (node (node (lf 1261025489527668744) (lf 125358553464916) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 581699) (lf 13134568226422340206660) (lf 3424567)) (node (lf 87046201075363972919820304) (lf 7315497029) (lf 139104396091627) (lf 3309923))) (node (node (node (lf 1122313) (lf 94568200896536) (lf 1122313) (lf 1122313)) (lf 8707709976289488486564) (lf 9076798001593970114710) (lf 16712130777)) (node (node (lf 46730922074131) (lf 126456722931776) (lf 46730922074131) (lf 46730922074131)) (lf 172627285327898) (lf 105785658228184424664121374) (lf 3162383)) (node (node (lf 120409073868947) (lf 16644833376) (lf 120409073868947) (lf 120409073868947)) (lf 97926090784102505085681668) (lf 13208364209916567371846) (lf 3547567)) (node (lf 2617548835) (lf 1712335) (lf 8855504637150434525356) (lf 3441003))) (node (node (node (lf 24740957888517) (lf 139648178307096) (lf 24740957888517) (lf 24740957888517)) (lf 16040452267) (lf 136903762026649) (lf 17114816747)) (node (node (lf 117108525670547) (lf 2031811) (lf 117108525670547) (lf 117108525670547)) (lf 139100906021037) (lf 193520556818464) (lf 3473689)) (node (node (lf 2214846491) (lf 139654889193596) (lf 2214846491) (lf 2214846491)) (lf 98530627489893313900199942) (lf 1925227) (lf 3260747)) (node (lf 6778298373) (lf 132506252353741) (lf 140203907735783) (lf 3473779)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (lf 1368201) (lf 14698569875) (lf 132507192107185)) (node (node (lf 2214731785) (lf 116559775957036) (lf 2214731785) (lf 2214731785)) (lf 12953460909) (lf 14967070875) (lf 140204578693311)) (node (node (lf 118208171548823) (lf 15302516836) (lf 118208171548823) (lf 118208171548823)) (lf 175926222913568) (lf 15772442787) (lf 3309867)) (node (lf 53330676293663) (lf 972891882211803272) (lf 68727060930661) (lf 3211615))) (node (node (node (lf 11074183301) (lf 15033171975) (lf 11074183301) (lf 11074183301)) (lf 102816082649251) (lf 52232641372183) (lf 2056403)) (node (node (lf 5570207763) (lf 16644522042) (lf 5570207763) (lf 5570207763)) (lf 20669825044) (lf 16980222109) (lf 3350935)) (node (node (lf 7969714099905612644488) (lf 138552693194836) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1630403) (lf 13134568226422339960868) (lf 3359035)) (node (lf 123705863954585) (lf 1712333) (lf 139104127639725) (lf 3424613))) (node (node (node (lf 9731907717) (lf 13087473688) (lf 9731907717) (lf 9731907717)) (lf 8707709976289488437388) (lf 119311441764505) (lf 8389615723)) (node (node (lf 15944596496389) (lf 139650862661696) (lf 15944596496389) (lf 15944596496389)) (lf 105016045559979) (lf 140202833862871) (lf 3293455)) (node (node (lf 1279039888305635348) (lf 16644866148) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 125907840344261) (lf 131407143297191) (lf 3227975)) (node (lf 6644097059) (lf 1712209) (lf 62129856929895) (lf 3285391))) (node (node (node (lf 95118293082253) (lf 13087506460) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 136903761928345) (lf 16846119099)) (node (node (lf 117108525670533) (lf 17047249022) (lf 117108525670533) (lf 117108525670533)) (lf 139101174472861) (lf 15101321425) (lf 3195163)) (node (lf 6375596055) (lf 7896134315035445444742) (lf 8255299691) (lf 3178833)) (node (lf 125905692565667) (lf 132505178546321) (lf 140203773485231) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 11543830572) (lf 1597587) (lf 1597587)) (lf 96768164659336) (lf 1531270608053633044) (lf 1085498367919390896)) (node (node (lf 5436219409) (lf 16644407340) (lf 5436219409) (lf 5436219409)) (lf 132504104607917) (lf 16980336853) (lf 1148555360443547838)) (node (node (lf 963857191810515078) (lf 2031695) (lf 963857191810515078) (lf 963857191810515078)) (lf 175926222913568) (lf 57731139264549) (lf 3375413)) (node (lf 35736342732817) (lf 1925325) (lf 68727060930605) (lf 3342687))) (node (node (node (lf 73735) (lf 16107233392) (lf 73735) (lf 73735)) (lf 1053944579064422562) (lf 1540282755446259734) (lf 1728691)) (node (node (lf 12013707411) (lf 13087801408) (lf 12013707411) (lf 12013707411)) (lf 2539542) (lf 1826911) (lf 3514795)) (node (node (lf 50031738724379) (lf 126458199326806) (lf 50031738724379) (lf 50031738724379)) (lf 46734412161093) (lf 125909249589412) (lf 3522875)) (node (lf 106113677893777) (lf 13758931085) (lf 139104396091597) (lf 3359079))) (node (node (node (lf 10268844169) (lf 116558433779736) (lf 10268844169) (lf 10268844169)) (lf 7449485359) (lf 136903762043081) (lf 8523833435)) (node (node (lf 46730922074117) (lf 14362001475) (lf 46730922074117) (lf 46730922074117)) (lf 9224227824150620029082) (lf 140202699612319) (lf 3178773)) (node (node (lf 103914654638235) (lf 16644882534) (lf 103914654638235) (lf 103914654638235)) (lf 125907571875973) (lf 1108012517094375590) (lf 3375433)) (node (lf 12013854883) (lf 53331750395921) (lf 69826572574767) (lf 3408241))) (node (node (node (lf 112711552966797) (lf 116558702215196) (lf 112711552966797) (lf 112711552966797)) (lf 35737416605713) (lf 9150593986187708924056) (lf 25502392442)) (node (node (lf 954848893111279748) (lf 123158724870216) (lf 954848893111279748) (lf 954848893111279748)) (lf 1135012671898615964) (lf 1859683) (lf 3490077)) (node (lf 14966595743) (lf 40136939708425) (lf 16846266603) (lf 3342675)) (node (lf 125905692565637) (lf 1728595) (lf 9372022478413690945710) (lf 3391869)))) (node (node (node (node (lf 2483101701) (lf 1105987) (lf 2483101701) (lf 2483101701)) (lf 58826892337187) (lf 14295916741) (lf 1007699)) (node (node (lf 14026940553) (lf 109963645616186) (lf 14026940553) (lf 14026940553)) (lf 16174686353) (lf 16980386005) (lf 3187075)) (node (node (lf 18143619768329) (lf 17046683727) (lf 18143619768329) (lf 18143619768329)) (lf 12953460897) (lf 59930430971973) (lf 3506485)) (node (lf 53328528744465) (lf 1925315) (lf 59930162339885) (lf 3473761))) (node (node (node (lf 1122439) (lf 16912539772) (lf 1122439) (lf 1122439)) (lf 11068532859376786292772) (lf 8191327264458147414166) (lf 16712130775)) (node (node (lf 7748434236364146507923) (lf 116561118134336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 2040001) (lf 53332690001951) (lf 3178761)) (node (node (lf 102815008792731) (lf 139652339056726) (lf 102815008792731) (lf 102815008792731)) (lf 46734143692805) (lf 61029942616103) (lf 3440961)) (node (lf 123708011454617) (lf 663631) (lf 139104127590573) (lf 3506535))) (node (node (node (lf 1155085) (lf 126454038577176) (lf 1155085) (lf 1155085)) (lf 12819243183) (lf 136904298930389) (lf 17114833147)) (node (node (lf 5704425477) (lf 15302418532) (lf 5704425477) (lf 5704425477)) (lf 106115557187757) (lf 1843297) (lf 3277079)) (node (node (lf 12684861589) (lf 138554572243056) (lf 12684861589) (lf 12684861589)) (lf 8412634141899923931268) (lf 57731273498697) (lf 3490121)) (node (lf 6778298403) (lf 101553310987325458780586000) (lf 110621361574202983892762670) (lf 3506545))) (node (node (node (lf 1302673) (lf 131951865233436) (lf 1302673) (lf 1302673)) (lf 11215908654132681342992) (lf 6376087579) (lf 16980484285)) (node (node (lf 2080579607) (lf 138551887888456) (lf 2080579607) (lf 2080579607)) (lf 140200686117039) (lf 7181492323) (lf 3244321)) (node (lf 12819095703) (lf 12101532530700077023240) (lf 9224444023324234498218) (lf 3473749)) (node (lf 6912598055) (lf 6107619411) (lf 62129856913489) (lf 3506557))))) (node (node (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (lf 1035923583015338118) (lf 14295916691) (lf 13577312605488242360368)) (node (node (lf 1187857) (lf 105564659515436) (lf 1187857) (lf 1187857)) (lf 12953460911) (lf 2056411) (lf 210015244730462)) (node (node (lf 5838725143) (lf 14362992726) (lf 5838725143) (lf 5838725143)) (lf 1144019871287591070) (lf 15369789603) (lf 3260711)) (node (lf 35736342749213) (lf 936859236700815496) (lf 68726792478821) (lf 3424599))) (node (node (node (lf 10000343173) (lf 14228185172) (lf 10000343173) (lf 10000343173)) (lf 102815948431523) (lf 972894631594852500) (lf 2023635)) (node (node (lf 1204243) (lf 125356808634426) (lf 1204243) (lf 1204243)) (lf 20669825044) (lf 16980287693) (lf 3285391)) (node (node (lf 10805780631) (lf 126458065109076) (lf 10805780631) (lf 10805780631)) (lf 680003) (lf 13134568226422340206628) (lf 3473719)) (node (lf 88521357631641) (lf 7315496973) (lf 132507057873069) (lf 3342691))) (node (node (node (lf 40133852209157) (lf 102264782405656) (lf 40133852209157) (lf 40133852209157)) (lf 8707655931444491223180) (lf 123709622509781) (lf 16712122584)) (node (node (lf 1946329107) (lf 131954281152576) (lf 1946329107) (lf 1946329107)) (lf 172631513325610) (lf 105785658223678075989245982) (lf 3211535)) (node (node (lf 981871590655615122) (lf 138553498501216) (lf 981871590655615122) (lf 981871590655615122)) (lf 97926681079912863791333380) (lf 13208364209916567371814) (lf 3195205)) (node (lf 2885984291) (lf 1695943) (lf 9298240007368015970476) (lf 3457387))) (node (node (node (lf 42334217805837) (lf 102265050841116) (lf 42334217805837) (lf 42334217805837)) (lf 12819226791) (lf 136904298930377) (lf 17114816731)) (node (node (lf 86321931657349) (lf 16912449603) (lf 86321931657349) (lf 86321931657349)) (lf 139100906021021) (lf 1585320401457250336) (lf 3490073)) (node (lf 2214846487) (lf 98531217785703672605851654) (lf 7449976939) (lf 3293515)) (node (lf 10773348923200854310916) (lf 132505178579089) (lf 132507192058031) (lf 3506547)))) (node (node (node (node (lf 1204359) (lf 10200743943) (lf 1204359) (lf 1204359)) (lf 1450149) (lf 1744981) (lf 132507124990160)) (node (node (lf 3288473609) (lf 117659287601196) (lf 3288473609) (lf 3288473609)) (lf 11879686289) (lf 15101288661) (lf 140203773386943)) (node (node (lf 118208171532435) (lf 15436734566) (lf 118208171532435) (lf 118208171532435)) (lf 21475369008) (lf 8634112179769926238370) (lf 3457325)) (node (lf 18143888220177) (lf 12175328519692063703106) (lf 62129722662989) (lf 3244383))) (node (node (node (lf 13221666949) (lf 15033491552) (lf 13221666949) (lf 13221666949)) (lf 129205167022243) (lf 1540282755446358086) (lf 2056371)) (node (node (lf 1812127763) (lf 138550948364346) (lf 1812127763) (lf 1812127763)) (lf 20669825044) (lf 1135030266031145164) (lf 3416479)) (node (node (lf 1269787) (lf 139652204838996) (lf 1269787) (lf 1269787)) (lf 1728707) (lf 130307497435301) (lf 3391803)) (node (lf 123708011454623) (lf 15906513101) (lf 139104396091621) (lf 3457381))) (node (node (node (lf 10268778629) (lf 109961363914776) (lf 10268778629) (lf 10268778629)) (lf 1433647) (lf 123709622509769) (lf 8389615707)) (node (node (lf 1946361877) (lf 13423370312) (lf 1946361877) (lf 1946361877)) (lf 105015911211163) (lf 123710025162911) (lf 3326223)) (node (node (lf 1279038238836817932) (lf 138553766936676) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 112713432342661) (lf 1108016365720846534) (lf 3260743)) (node (lf 12013838499) (lf 53331750395977) (lf 69826572574827) (lf 3309935))) (node (node (node (lf 112710479126669) (lf 109961632350236) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622125) (lf 9150593986187843240136) (lf 2072701)) (node (node (lf 702645114753925252) (lf 13893173320) (lf 702645114753925252) (lf 702645114753925252)) (lf 139100905906333) (lf 15101272273) (lf 3244315)) (node (lf 10551960966121102983190) (lf 8486430125394151096454) (lf 7449960491) (lf 3342673)) (node (lf 11611185285) (lf 132506252353681) (lf 140203773452463) (lf 3187075)))) (node (node (node (node (lf 1597603) (lf 12483354682) (lf 1597603) (lf 1597603)) (lf 1400875) (lf 1531270608053633044) (lf 132507124760752)) (node (node (lf 82209907429036952849055752) (lf 139649520484396) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132503030833297) (lf 14698586269) (lf 1148555359906676926)) (node (node (lf 1253401) (lf 2031823) (lf 1253401) (lf 1253401)) (lf 12953575613) (lf 59930162520133) (lf 3391797)) (node (lf 53328528777233) (lf 1794255) (lf 62129722466349) (lf 3375457))) (node (node (node (lf 188423) (lf 2031623) (lf 188423) (lf 188423)) (lf 1417261) (lf 12617996332616565440534) (lf 1126035161941164210)) (node (node (lf 14161191059) (lf 109964048269376) (lf 14161191059) (lf 14161191059)) (lf 20804059158) (lf 53332690034775) (lf 3522821)) (node (node (lf 10404368998033204142098) (lf 131955757547606) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 55530505183301) (lf 1062975421309026468) (lf 3350935)) (node (lf 123705863938193) (lf 1941709) (lf 139104396091565) (lf 3408231))) (node (node (node (lf 13490069641) (lf 117657945423896) (lf 13490069641) (lf 13490069641)) (lf 3154468903) (lf 119311441666201) (lf 8523833403)) (node (node (lf 5704458261) (lf 14362894422) (lf 5704458261) (lf 5704458261)) (lf 9224227824150619963546) (lf 140202699579551) (lf 3227925)) (node (node (lf 10805813403) (lf 138553901154406) (lf 10805813403) (lf 10805813403)) (lf 125908377247941) (lf 1108016365720617126) (lf 3408201)) (node (lf 8338730055520019054755) (lf 62128917192777) (lf 69826438324327) (lf 3441009))) (node (node (node (lf 918820095555379332) (lf 117658213859356) (lf 918820095555379332) (lf 918820095555379332)) (lf 62126769446957) (lf 1794139) (lf 208915598884972)) (node (node (lf 1237015) (lf 126457259802696) (lf 1237015) (lf 1237015)) (lf 106115691405487) (lf 6913040483) (lf 3359007)) (node (lf 10671579287) (lf 44535120437257) (lf 15906726059) (lf 3375445)) (node (lf 1368103) (lf 5839167571) (lf 1974385) (lf 3416479)))) (node (node (node (node (lf 4630585349) (lf 1597575) (lf 4630585349) (lf 4630585349)) (lf 58827831877675) (lf 117112149942421) (lf 811091)) (node (node (lf 11879587985) (lf 13893058618) (lf 11879587985) (lf 11879587985)) (lf 132504104607889) (lf 15101239453) (lf 3195139)) (node (node (lf 1261025489527685140) (lf 17047347326) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 869299194305052832) (lf 59930430971941) (lf 3522869)) (node (lf 53330676293657) (lf 1925339) (lf 68726792233005) (lf 3490145))) (node (node (node (lf 1237127) (lf 17046683655) (lf 1237127) (lf 1237127)) (lf 11068532859376786243596) (lf 9076798002144061571222) (lf 17114783975)) (node (node (lf 1220629) (lf 117660629778496) (lf 1220629) (lf 1220629)) (lf 2039961) (lf 69825498701855) (lf 3211529)) (node (node (lf 102814874558611) (lf 125359358771296) (lf 102814874558611) (lf 102814874558611)) (lf 55530236715013) (lf 57731273252903) (lf 3473729)) (node (lf 123708011454609) (lf 647239) (lf 130307497500845) (lf 3539303))) (node (node (node (lf 24740152582149) (lf 131951596797976) (lf 24740152582149) (lf 24740152582149)) (lf 16040468655) (lf 123709622493337) (lf 16980599019)) (node (node (lf 83418980732527781374738436) (lf 16107044931) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 106115557187741) (lf 53332689952801) (lf 3375385)) (node (node (lf 12684861581) (lf 139654083887216) (lf 12684861581) (lf 12684861581)) (lf 8412670172895966150788) (lf 62129454243913) (lf 3162443)) (node (lf 3020201989) (lf 101553901283135817486237712) (lf 132507192090855) (lf 3359091))) (node (node (node (lf 1433745) (lf 16644276252) (lf 1433745) (lf 1433745)) (lf 11216124826914795126800) (lf 6107586587) (lf 139105000063164)) (node (node (lf 47830836387863) (lf 139651399532616) (lf 47830836387863) (lf 47830836387863)) (lf 140200686117023) (lf 6913024035) (lf 3178789)) (node (lf 14966579351) (lf 12101532530700077006856) (lf 1941613) (lf 3490133)) (node (lf 10847144907794593103878) (lf 5839151123) (lf 62129856913457) (lf 3539325))))) (node (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (lf 1368229) (lf 14698602707) (lf 13577312604388730732592)) (node (node (lf 1140957193) (lf 13087637548) (lf 1140957193) (lf 1140957193)) (lf 16174686383) (lf 1794203) (lf 210015244632158)) (node (node (lf 84023517438318590189256710) (lf 15033172047) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1144019321196232862) (lf 15772475619) (lf 3309863)) (node (lf 35736342749209) (lf 972888033719779464) (lf 59930565189677) (lf 3490135))) (node (node (node (lf 13221568645) (lf 14362001415) (lf 13221568645) (lf 13221568645)) (lf 129204227498147) (lf 1761367) (lf 2023603)) (node (node (lf 1543675923) (lf 126456320278586) (lf 1543675923) (lf 1543675923)) (lf 2523172) (lf 14295867549) (lf 3293443)) (node (node (lf 14563877013) (lf 131955623329876) (lf 14563877013) (lf 14563877013)) (lf 811075) (lf 13134550210374361710628) (lf 3506487)) (node (lf 106113677910173) (lf 12249124497688531337228) (lf 139104127639781) (lf 3375461))) (node (node (node (lf 40133852274697) (lf 105563317338136) (lf 40133852274697) (lf 40133852274697)) (lf 8707709976289488486540) (lf 119311441764553) (lf 2056315)) (node (node (lf 46731190509587) (lf 16644571200) (lf 46731190509587) (lf 46731190509587)) (lf 172631513325594) (lf 123710025195735) (lf 3244303)) (node (node (lf 1286173) (lf 139653010145376) (lf 1286173) (lf 1286173)) (lf 97926681115943859833552900) (lf 13208337187768711561254) (lf 3227973)) (node (lf 6644080675) (lf 1827023) (lf 9298226494919463764140) (lf 3309933))) (node (node (node (lf 9887797121270329483268) (lf 105563585773596) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040452263) (lf 123709622395033) (lf 17114816699)) (node (node (lf 117108525703317) (lf 16913031292) (lf 117108525703317) (lf 117108525703317)) (lf 106115557073053) (lf 1585320401457250336) (lf 3522841)) (node (lf 6375612447) (lf 98531217821735768159698950) (lf 7315742763) (lf 3342667)) (node (lf 11611185315) (lf 132506252353737) (lf 140203907735727) (lf 3539315)))) (node (node (node (node (lf 1335431) (lf 10201653272) (lf 1335431) (lf 1335431)) (lf 1351817) (lf 186922681647172) (lf 132507124990128)) (node (node (lf 5435957257) (lf 123156845821996) (lf 5435957257) (lf 5435957257)) (lf 16174686381) (lf 16980386011) (lf 1148555360443678942)) (node (node (lf 711652314142883974) (lf 16107044943) (lf 711652314142883974) (lf 711652314142883974)) (lf 21475368992) (lf 1876069) (lf 3178801)) (node (lf 35736342732825) (lf 1679555) (lf 62129722662957) (lf 3277151))) (node (node (node (lf 13221798021) (lf 15301927012) (lf 13221798021) (lf 13221798021)) (lf 837765199746654370) (lf 1540282755446358038) (lf 1859795)) (node (node (lf 10109185061857406386195) (lf 139650460008506) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 20669825044) (lf 1008926177527169180) (lf 3449251)) (node (node (lf 32437673631771) (lf 123159664394326) (lf 32437673631771) (lf 32437673631771)) (lf 1859779) (lf 129757741859012) (lf 3440955)) (node (lf 88521223381137) (lf 1679557) (lf 132507057823949) (lf 3506533))) (node (node (node (lf 110511187370117) (lf 10201194520) (lf 110511187370117) (lf 110511187370117)) (lf 3288719403) (lf 136904298930391) (lf 8389615675)) (node (node (lf 46731190542357) (lf 14227767363) (lf 46731190542357) (lf 46731190542357)) (lf 7010609527555859234970) (lf 140202833862815) (lf 3490065)) (node (node (lf 1279039888305586188) (lf 139653278580836) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 125908377215173) (lf 1108016365720846502) (lf 3293511)) (node (lf 15235063971) (lf 62127843418185) (lf 69826572574823) (lf 3342703))) (node (node (node (lf 112711552868493) (lf 10469629980) (lf 112711552868493) (lf 112711552868493)) (lf 62125695688749) (lf 8265118743802991411352) (lf 208915598884972)) (node (node (lf 954848893111279762) (lf 116561655005256) (lf 954848893111279762) (lf 954848893111279762)) (lf 864795044787617948) (lf 15101206689) (lf 3277083)) (node (lf 10805829783) (lf 8486466157489704943750) (lf 109412288176133265261609002) (lf 3195219)) (node (lf 15369347237) (lf 8265082710607389065360) (lf 8855513644349823500462) (lf 3219847)))) (node (node (node (node (lf 873787397950718084) (lf 12885426183) (lf 873787397950718084) (lf 873787397950718084)) (lf 32438747504683) (lf 186922681532436) (lf 132506990543024)) (node (node (lf 10805715085) (lf 105565599039546) (lf 10805715085) (lf 10805715085)) (lf 12953460881) (lf 16980336797) (lf 1148553160883421374)) (node (node (lf 18143619768341) (lf 16912449615) (lf 18143619768341) (lf 18143619768341)) (lf 12953575585) (lf 59930162520101) (lf 3424565)) (node (lf 53330676293661) (lf 1925327) (lf 68726792429645) (lf 3408225))) (node (node (node (lf 319495) (lf 2031751) (lf 319495) (lf 319495)) (lf 59926672416811) (lf 122610110881991) (lf 17114800375)) (node (node (lf 10403111059) (lf 12885549120) (lf 10403111059) (lf 10403111059)) (lf 20804059158) (lf 69825498701915) (lf 3547567)) (node (node (lf 10404369013426501156891) (lf 16644751446) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 42336097181701) (lf 129757741613220) (lf 3375425)) (node (lf 123708011454621) (lf 1679501) (lf 132507057627309) (lf 3424615))) (node (node (node (lf 13490135177) (lf 123155503644696) (lf 13490135177) (lf 13490135177)) (lf 7449468971) (lf 136903762043033) (lf 8255266875)) (node (node (lf 1946329093) (lf 15033172035) (lf 1946329093) (lf 1946329093)) (lf 9224218816401005428890) (lf 8265145767599913156766) (lf 3211543)) (node (node (lf 10537361549) (lf 139653412798566) (lf 10537361549) (lf 10537361549)) (lf 125908377182341) (lf 9076870067985174806694) (lf 3424585)) (node (lf 1351717) (lf 53331750363153) (lf 110620845065368920025317422) (lf 3457393))) (node (node (node (lf 385055) (lf 123155772080156) (lf 385055) (lf 385055)) (lf 62125695672337) (lf 6376087635) (lf 25502392428)) (node (node (lf 1677910035) (lf 131954818023496) (lf 1677910035) (lf 1677910035)) (lf 106115691405471) (lf 7181475939) (lf 3522847)) (node (lf 12819095707) (lf 12101532530700077023300) (lf 16040943787) (lf 3391829)) (node (lf 3154436131) (lf 6107603027) (lf 62129856946257) (lf 3441021)))) (node (node (node (node (lf 4630618117) (lf 13422878792) (lf 4630618117) (lf 4630618117)) (lf 58827831894059) (lf 14564368581) (lf 203417839222866)) (node (node (lf 14027071633) (lf 116560715481146) (lf 14027071633) (lf 14027071633)) (lf 12550824099) (lf 16980385997) (lf 3227907)) (node (node (lf 1261021641035644936) (lf 117661971955796) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1597507) (lf 57731139018789) (lf 3359031)) (node (lf 53330676293649) (lf 1053962173398220994) (lf 110016382146554406048989228) (lf 3514795))) (node (node (node (lf 1368199) (lf 17046757502) (lf 1368199) (lf 1368199)) (lf 130303739076749) (lf 9076770979996205891734) (lf 17114783959)) (node (node (lf 15944596496403) (lf 123158187999296) (lf 15944596496403) (lf 15944596496403)) (lf 16644571288) (lf 52232909938719) (lf 3326217)) (node (node (lf 120409073885339) (lf 126458870415456) (lf 120409073885339) (lf 120409073885339)) (lf 55531042086981) (lf 61029808365607) (lf 3506497)) (node (lf 8264866511433774596240) (lf 778319) (lf 139104127393965) (lf 3309929))) (node (node (node (lf 24740957921293) (lf 16644243480) (lf 24740957921293) (lf 24740957921293)) (lf 11745452199) (lf 136903762026697) (lf 16980599003)) (node (node (lf 86321931657363) (lf 16107724912) (lf 86321931657363) (lf 86321931657363)) (lf 139101174472891) (lf 193520556818512) (lf 3408153)) (node (node (lf 6936696433977169445004) (lf 16913465468) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1630279) (lf 62129454227529) (lf 3195211)) (node (lf 6778363941) (lf 123709085556937) (lf 140203907735787) (lf 3391859))) (node (node (node (lf 1695903) (lf 138548935098396) (lf 1695903) (lf 1695903)) (lf 11879702701) (lf 8255135771) (lf 2089087)) (node (node (lf 5838675991) (lf 14227767375) (lf 5838675991) (lf 5838675991)) (lf 140200551866543) (lf 106993846205060452603936802) (lf 3227941)) (node (lf 14966841503) (lf 119311039013063) (lf 62129722712165) (lf 3539285)) (node (lf 11745419427) (lf 102157552558725185994768402) (lf 13577312605488510992464) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p2485735 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1eac2914b1393de181a4b8c0ff05650a461b0854685030a44140808284f709ec4b8807896231eb42914b0f87aa292e0c884e88f5b292c3d646e18dc21fac586c79916011b9e3f586e08d6f1adc37346c58d8a01e238fc0ff14051ae638f86b90e6e0c3a585c361161313d42a14b07857a25824c8c65b123a197447586b3132224b2582c0bd055125e635c80ff12f12c0e39d896496030f5427447618ec20e3257fc18f061d1dde4e8877695fb0fd42074afb89ea148a57cc3f501aa104257bc3390abe14aa577c19d023925b606c8af08d67196c4b08aef0cb61974475891d15ee25b2358c2a90e361acc3be87190d621eb419c8a2d945a149a57bc65b12c22bdc4658715031e2bb238ac2a90d5b1c543568739061d2bde32d8af585762582579c33914652bc619c841695df0354576c2bd10c52bae13a831292db25b44404ae983de14c2573c52f15cb0cc420b4ae388ca1912570c0d508252b7e14c86168ec716e429846a5871a1a943b1423380e6092a0e8c25f03a208ca56ec79f0dc9262e281898a95970d4c299499f933e1b82357c7170e321abc35887f70f5a2b2a56dc2e30452092256cc501156d271e0d589c695af140432083690aa52b5631c8a9a95a709d42c98ad18c9e19c4567c9ab06192b3601a803705692b2e2928ac98c3219c253bc67d075e29da563c0d5055d1e064008780958b05cc04e80828da7000c06e86990fda1b4a561c50114912b060f883570a652afe2ef85a30c192af6263840708712aee0c0830e939b27343954ab993622a8255bc1e90a611ffe3ff88010e252ad6143808295671684558c5030a5d2abe0748424955b142410085529557013c1a883868ebb18a4348429d853a0a24041469b8d361d741c64aa98b9e12e43434aa785660ac408181fb03f22672552c27915470f643034aa18c9219c254fc2ad136219c254ec7eb0fed2a6e1b48a5b0c5e154a54cc179091613621bcc379011e0dda54bc0d505512a5632a82c4952726542934a918bce0a1c30a4a8f8fee1de63f5877894ab1c5c38d86af0d661fdc3be8a54951b0d3c2974a8b8b9e17fa544c36908852a1e15d8846950b1d7c1c646f38d661bca541c2ff0602020a540c8c10b5a231253fc4cb0c7e1a4a523c22505ad0bd617a8a4694fb12e43424a6785a60b5c0b88a6694f709fc0414a7988c2039c0954a778cba197c1cf4a7588f61392539ca1f14e3211c537c2bb10bd29b64e4841294d718dc3224a6993920ab2533c26101052996280852e94c716ec2984a618a0214ca52fc5ad0a61297614785b50c2d27ce4f987148e9b1f2c3a64a5b86d2190421f49f38d5a27ca52cc6490b3219c252bc64f0ce5295620a8a538c3619ca528c6390c760dba527c6230a61293631082d294971f643fc4a49869e14ca1dcc01706520cac1c340758482090c1dc8074948f0bdc0414a458f5a1f643bd4a438f3e1fea520c25b02e2020a51fc1e90a6528f61e183c507111c363ec870c850b0a140414a3b8fa61ea63fa87a894731ab43cb84e8946f16d433e4a358d5e1e6250dc62f0a0a286c2124a3387ea104a518c63f087928be36b86eb8fde1baa516c61d082527d64fa8776945728ac145828f118928ae4428299112128a62dd867c944f07bc1094a2586160a961528a2392ee1ce2468c8d1002d28861f38388943f0af415c88c6943b209448080829437038400b4a19880a02ea3d5c7eb0f55226644c8815002d285e3578779082d285614c860e8a7714ec3414a1388d6115449b4a118532185229fc53f0d051c163e58704941f18e43224a0d93da1e52505c5050a6528260bc8144940f0acc08e871f10021b72502c079071a1b143f7875e883318bc20c853294070c3c500c9a3056527fe4d58312934b269418649fd89c627ee39f879d8f3e1e724fcc4e313ef1fcc4fac7f50f2d27ce39c831293e3100421f49ef93521f4a4ebc9d70ffd1ede3f587b68e531adc39449ed90021ffa4f5c5010a9d27a60ba80b7021d279e25c84e293cb1ab44f1c7150549278615e884c93bf100421e49dd900a1c8e3f5872293b720143f5878493b3100c31a49d790021cda38ec6b70e392756200843893a7047c38a89d18fea1b7a4e7c57d0ce11f7630f86730fba273640087f09397272c3fb86af0e2e1de4153851f081d272e33b851d0a360a9c20789c9935e1c6a4e3c1b90105271635c83f313871f7430f49c187ea10424dfc07900921b0c3f686ba937b01ac12546cd8ea21aae03c86ab0d9926ee0ef82a6937307441024237858a19c411b830c88af115c47849b7833a0c3a4dac67513670aa44d8c9810fed26be359877c935b0c3c4d5c73913531fd43f949a7881618d23d9c8010f65269615889a38e6e2686400871e933f1fac39d499d800601e434e87ef0d891a86001869f8d421a7a4cdc71913331f643d649978a4a26563d686b10e320a9a4c9c40708851d0635b87409323124c252839e931f03d4159498d8fea1dda4c5c48f093e0e7a4c4c07b00fa0c0a4c3c003071a1a7c3f48760930b1cec4c1c2a713031abc38b497f87da0a6c30a497d80061aac354497b8c9e19c24bcc71f056525de3fa871492eb0a3c307497380f209f44b8c6c30fda1c3a4b7c1b50352020a1cdc39b002d25b624b84ab073d15160fd85d10a8925ae08282b292d30f442744967896a138a4b2c2750619) (q (ReplayFast.packedGroup 6 0x543f148db8f1e130246cc01500261f0a46ac2171339234619d84168d9b0ef43668366919b18e431d893291671404299853107620162443c99f024521ae07a81f5155505d631e85e90a9902de0ba80b70079212e170806b048120ce49e81db11ae241c415899c905f09c42c08a04905307d415a80f50417082c095482585c226f2410c225170a005240fc2a1153a004a40ec2b310370aa4409c9770e41204621d843d0c820db2400c5030c690e66150829f07311fd602580a28fdf189c52647ed854228623f5c13b059d1fa614f82d68fcf18ac21245518aa2188c2aa47e592020894114800b0fc7004c3ec46fd966a1a8437e87610b2e07923f0c8b90452002c45c82250452004c3e047df8c9e2a7a00bc833002d1f5e41687d68f9720ec3e547c5901e1f123e1c8370f851f0640c87c08fb3209446847b990521ee23d1c8110f451e7e417879e8f2320fc3c8478790261e1a39ac81f0e690e7e410839e86570104195431f90360c7a1acc3c506b100fe01f89b886df0f141b7436b878a0daa1b6c3c506d90d9e1de836686cb0ef41b24363877a0d8a1b3c32306cd0d96191836486c70c8c1b1439f903a0e7a00ac015073d002e005839e8027004c1cf401791be005a3ebc8d9002d1f2e47380168f8b212c00b47c391c6005a3e0c8b3002d1ee646a80168f4721ac00b479f91b6005a3c8c8eb002d1e1e44380168e6b233400b43998732005a195c32b002d0c7e18f8016865b0cb400b438f871e005a194c329002d0cbe19780168e131cd438446f18e6a1bc235fc7350d7d0e363c8838c80f31e4403c40038f22000a3a7c7910e9d1a8e3e586a28e071fa438146ff8fd21bfa36cc7e90db11b563f486d48e971fa43a546c78fde1b1a3a2c7ef15091a763f7869c8e871fbc3a246b58fda1ad2374c7ed0dd105b63a1816c80471d0c01146f78fd61bda3abc7eb0ead1bd63fa86f48e5b1fd439640958f3e02523b9c79f0f0d1d6e3cf875a8d9f1f6436743a78fb20e9a3b8c7d90fad1dbe3ec87b88eb31f643ac46d190021b42361c8010d8502be40080ae8c3f1f8c30f47698fca187a3b2c7e70c3d1bde3f0861e8deb1f7c30f456f8f8615ba368c7c10add1b3e3e2856e89ff1e8c27f43ff8ee60ffa365c77107fd1b1e3b783fe874f1da41d3438d8eca0e320b6c6f702d91b0e37a816c815f1b4405740958d9e025203cc6cb00f11ad636180788d4f1b1c03c40238d6a008a001c6a700051a8e351800295b70ccc58e429794860a5a56ac03516311d7e1e0875e94ef0ca453b4a1b865e286a4dfc033137d262e197898a9537190454d4ac58c762cc2555c45315a929462308aaa83fb16ac56d4037806e07f21ffc32507fd13fe19384fe8bb30f042ec43dd87760f721a2c3210689175e1e085d68bb70f042ed44c5877e1312260c3bf0981130e1df84c2868f0c841a3434386420d0a024c03300910d9e01c836686cb00e41b2436380720d8a1edc3bb07b5041e01a810687e30f1c56243598656294202cc32906b100ee01d805887df0f0c1f7411387860fc201ec03d0225043e01e810e822300f408849b984be26e22f7c3c90bdd081601f820489b30f1c26c435b86520d6a2f8c3c90be11436197850c89af0f1c26b436f86560dba1b5c32b06d517ce1e485f286db0cac1b64b4184c62d0254cc3c7153127a601e89e897232c6c3394b8f8c820da42a64b8d87ea03fc2174b8b8db618b6316807897131404298469d8d3a000a5b0c7ff0551290611382428e671d0c399472b90021caa04ec09d148129ee1468a7a8d33000c0f286990fda1bf24e1cb6108210a5640089c285070a5414180828f4b04d416446a9800613fc35487350f492e1e11282d0970b19a41684b8381b61a7e09a80030d3e1bb23afc38d0bae1d7c3f787c8970310f4317854e96ff075c1554b7d890a12043494b7b876a0edc1234a9d8cd208a41684717953a1c5a5bcc5df0d212dde2d8853683a7074c31a4b7580f21b0c3f686f896e716c45a5c1ef0a6d1d7606c8b4a8883042c266843b8876189422046c983ea0ac2316c7cb0d910b562f1875d14690b3e16a862d059d2a7654e8a5696e3228c45784b911412dbe035815e96b319245a54297852e2d621aec32906b92db62f1861496d703645964b6980aa028a5b3c36908712d96324867296c701c40f6824896c3186c3374b5f821210f25aec1ef14c12d6e3248b4496b3185430b83b50ae20e7a5abc483090210e2357c3af07560e0a34bc6af054d0a5e194832b07050a1614b82848d2b1a5c310869496ab16845a9c5030a61290e1e483c30c291df63be8a430ced2d463398b4f8c36103a5a6c3f508612d2e5a282a8969303d421e4b478a0228d25a2c717153a19ca5a1c0f5096610f25a0c57704612cfe0f88530967b079c1128240967708940ea44b587f612d42164b398fee19ba59bc6490d092cd63f6869900051d1e3f48746966709443004a39857a211a51ac63d0bc615323c2ca350f091fce51c87f29663113c21e4b2f81b20fd4596c2a9165727242084b298e820c3a3b3c76707192c9e06a89e3824627464e889e2964b0354591c1230dcb1b943cf871b05512c8606682a8963f0f5c1bd4b1d8aba0cec58e85470a8607e42e58986963b13ec27e89869347268c4b84b1b8c36104258cc0fb01ee267257dc33915f52c5e2598442962b) (ReplayFast.packedGroup 6 0x1c9c3918773100a31fa4fdc9fb09cd32461b7845306d9323e28083930b4e27ce5c489f30a5d32361ea84e6991709e41894c1b8b76306a4fac9f5081d2bbe3288aee99130fd4216475386ee150c3d98752983707bc5c44bb98afe2ee25b8c5cf170a1a1c3288b1c95df194c50246cd89722c74366833506ed26f607a843a915318742a148a78ca61a02452c351155d226e1ec89bc910709ac30248158c7622844518637115e2dc407f8c828eef229c45482bb112e1ddc45182bd108a067440a8c1b114218ec51786451136112444f80d5152e312438d871915ba26bc3ce899915de03d4441841115e2105c1f988a506620dd429784e10a0212cc1b68442910715f42da85ad110622940ef833915c2319630e85289837229c45482bb057a21146348c65113e306c25482ee990f14bc1d48c858c2e183412e85f2990726dc39b878113da31fe217861b14f927ce0178058914f1ddc4518c7f11360f5415d8897057a21140ce88a7113e2a5c5c9871a914f0aec44b89f304ea220c15e884518ca22844538c7298cb0aec44b87771146067407f8c69113e31941768865190303345034c7f914e0af45178645108a228422f8c69113d229e3bb88a30c6e18e431d88af114e2284554880b0e520af44b88844940328041884c7b93f60c424f9c2bb112e1ddc45182bd108a067463d8865019a27ca63ec977055131ee15e884518f612a444f4c7b8576225c3bb88a3033a310c1894c79832e03644f94a2394460aa2631c63918ab117c3224c1b98c6168c62a47bb8a861eec3db8773100a10b430d8c1a81e7272457840ef81de001c0794c778cba19f263acb31152d28be31d8a2e98e71124322477785761dda638c9af0e4d31be0ef82ae8eef1ddc24d889e8eef225c60988a107ea128c43282bd108a03fc067818f08221ddc08e4c6d852a1c4a635c4a305dd31a607f8c6781aa2072632cc630b563152631c67d0cba315644e849318a931860c8811c94ef16b433e8a770c5214ba62fc3af0a6d307660e868e98bb0af44224c5b83d607cc1cd4c598a02154a62bc0f50966204262ac4a51131314e230842498a31bdc3fb4c4f83160c3a626c0d51659312e4e482a8989306745924c478ee21cf2622c30f1887288c54b4c418c7611244ea4c3f84ca099c3484a258d3a1d241b1488781a22894189801b110d30f60f182aa985f006c00e8c2e970f0a7c5c34c3b854204f41694c3992e2302c5c64c3781b2207255ac29b156930d631d844f099610e421d862b081229fc0bd810e9867275c5cf4c3192ee2a5a617ca6d055530b65a184e298570f9c1c54c298ede1c92613c0b9007930961fd83fd130d03f6218843307fa1a8407e44bf845a075207ec761097e1a9a07cc0fd01f22672611c34f0a663086317842493ff27fc33b4c1f8dce1e6260ec5c90a85306e25c868093df19c44f785fe983319c460bc9b1054d305620b8bb306662812609c63b089e1912608c4130eee047a607c5230c3a103a2b3c2c7015a0b141638567026a1bc43b34c0d87ee30043394c0b8ee61c9a50bca170cdd30263ac877a980f0f64602c19b09d115a62b4829493bb2e844ee897098071d5c3fb4a17942e1fda600c7f70ef2103a5ffc3f908252ff62598b3697f705940b584e297f30c3c0b182c697ef13dc2914bf581f60aca5f9c5df0cc61a3a3e3c76109f21a822cfc59f071a1f1a375c6eb02692fc62e6868297df05a41634bed87760efc26f4beb864a0c84207476b8ed60f6a5f4cbaf179e28125f3c04702452a263208a8897cb172c2a14be383321a9a5decbb5177a16343a24be18b1a15fc290876712fa0fe406184128f97246400a800b00261f2a5efc4b30d091f8e48087e291bf197c32e88510016237a5eec65d0cbe2a723cfc90b0f3d2f6e54e85b31189005e2da85bf002d242e2d685b9002f244400a800b0026005a3cfc949121616cc00a800b0f3d237e428865d0cbe237a0cac19509d12f660cb830e87430e8420b4bd7865a0cbc31a4bd587760efc2734bd38d3a1c025e8c3f705292f3e192832108252f360c3816b02392f2e0b3868497932dd40d14bc787820efc3404bc5864a0c9c14a4bc38caa2f0625e8684977f19542e98682977b2ed4295833f0e892eee2e4854e8e0b1954187873713421cac4f682b305622a541638b9f0d0a1a0c07b80fb04b2072423d8135006e1c143774bb98b1a1d823edc19107aa1f6a5dbc5cf0d012ed62bf84f70a492ece1fb84109763010c09147e380161f8a54ec8b915391e8e00587a2975f00d4019811e93e727cc15446ad855206743564bad8e960d8c155854317571dbc38c4ba98f62149a5d3c0f5023d2e960ce818f10ed1f6e3ed86049747033c2084ba18caa29f25cfc65517092e762a6855304ce17c25cdc68113b610b25ccc3390a4d2e5e32a830d13ae2e125cac3d7079a2c723edc7db17271e742744b858b9e1a0a598c3f516552266005889891b3002c46c4b1d896e12f45024b1987f203dc0574787911222442d9800b0f0d1e7e009879e95570fe42084a9d802a004c00587c0950b27743414a4d8b1e2bda517c4530c892866314868e8dc71d6437149bd87a228124dcc56d133f000c38582208f0f004c00a878691d704d4517810691cf0da42a6862f0871238e396873891bf005400987c49133005400988988f47005400987a28fc7))) (q (q (ReplayFast.packedGroup 6 0x35e605e881c9aef2e4c68f83710c4a190c6924d758c4a118c0738d249ae7204c4b840fd8b0e166c07e4d1f9aaa127431b863b1276355468f80e710c603fc05e89470576232c0ce8a069a3f18dc47e845f1726253c6aa8625084a0ebc24a8d4f1aea347c31b895d1ae6077c44a828f0b4a183c2bb824302ba09126bac1d71ae718dc31d893b057a218c6b8c0ff1adf0a9c6abc7131a9b26841594d1f8c6e2e4c4a78d550c4a117c25489630c72255c27a8d56972718dc3128d6f172623f422f8c03869e10925c9cd6f1726355431b8d7103ae12a44b186371a9a18e44ab863b12760d843128d1f10c6118c212849d0662300a68fc6371a9a18e44ab863b12760d8407f82a70e26260468f4d719726355431b8d71112a35cc25489629ae7188c298857d0c6e0af415d8863093a232c4a3819d04ea27fa601cc03128d35c63118531076a355431b85a9092a353a6b7cd550c6e188c071879103d2108c2994ccb9996084a5c9cd550c6e18ec49d8b93017a039c4318d6d81fe20725c9cd55093a18dc4a386430c6e25746aa86250c4610941d784951a9e168429881d7057a0aec10682a710c6232c30b871b033a0f2c5c94d6b8dca35926b4c1971601300e6b18c030ced359e2d5867c9acb03fc6304d6387aa15741bb4d618d720ac268fc7810fee347a6afc2bb119535764d886769ab7123424c80149ab30cf40f185269aaf162c2ac87ac9aab18dc440863b12760aec46582bd10c603fc6a9c0cd031e281a6a8c7930985353e48e801500261e426a6c6230afa164c29881ef1129352e4948401126d352627a855b0a4912260bf848909b122a63c087b3115210c26a3c5bb0495351607587c299bb035466e4d43869e2ac264dc65d0b4e19f2366c55f07aa19242c5866f19361fdc3fc87fb097a1d5c3b8879d0bfe13a42e685d303361b32671c1db19c535062c78d3d14762a2a4f9c5010a9a2e741c9857113e50dae020836a9a7f18cc21c4d3d83be163c68247bb8aba173c3dd4d3b819e2bc2367c6cf100d34e628482010a9d1b4610e86d09733156c27a8b989a6f0f5c0cf84e89a6b156c27a82909a670cd419e89869a6312e453e861b085934be54c844292ff00ec03e897f07da17cc2b886169a5b10c43b4c7730ed134ae2e5821d0add302619c83d518122bc268ac3931a29303e33a87f70ef21eac6074d2982fe135a3bbc1970eed2d464c689a916a1349e5608503094e125400547ad884a0cc43d685229a4b10941d7835a9a470f540c887769a431eb457d4d1f8ce2186c2184d1d83de221268dc5931541346619883cb00860e1268bc57d0c0534561ce84ae9a270ec41ae4d118b921542687c8bd04ea2232686c8bb04ea222a685c7f714b134262f386909a0f2f043624d0589ea15642924d0387920f1c3474d01833e0b140e2824f133933fe31686ef140a04d432b82c699fb03440228122843f1d8410f86a699f71324332869299f3009c1ae4b918e3626044d787f7172133de06c80cd10a521c632489f88f4721c43d14cf58c361a023ddc36109721eec30c861d173533ce48a85a70b722362678c9150b66168c46c4cef8c820da42aa4ced8cc219ac3e54ceb84c209940ea4ce9802a004c005839f05462f5a673c64b0b0a19c2672c4130c3a148a671c52117c20fdc2094ce18ec21b2c32882948f8f13dc3e34cdf889627c266ec3390825336e0ed81e30d3a03141544cd983b61a82664c1df04f931762ee8507171d2ba62ee85070a9d08ce147823291571404450c5b115d10236046808f0c0d0d1e00e8346913f046c45548658bc618f4347817f0d211fce02a83848eef1fcc33b411b98ba1ddc44f82bb112e046c63382b310ca268439b89b68237046408d8714913f22bc664889f18ba067435c88a10d5a317266bc69d03860a9a450cc5d11421dda66ac64b0b1219c2450c1190565227e45188a1113e334e22d8a6a958b067418948a198ba22b463488a0915b113c53548158b162a823bbc81518ba1ddc59588ac93a703fc06a89d3152d205644f88151146116c53588af10cb227c4518c5d0eee22b466888a10802219440e82a901ea1c4c5628bfd93da2ff2668c64912e2333e3908ccd935219ca665c07d0075205662e82bb112e067440a8449114203fc09089790db9275e59b882f93ae26da40acc5d09b60aec44b88150c89164613c8591105d332615d8896998f1e2c2614cc58f0210ca638c17d021d2be607f8af918e20ad2661c33100860e1a65fc0ff06c232fc218861d056a33066148546997f1e2439482b4997b1adc4054a0d8d0a28342714cbb889218ec62089f102fa120426c4cb981fe0d845a64cb7823e030c069869c950b154c2a681f50b922a141584caf8c9a12d46578672962319dc30e8b10996b18942124cb38c9a19ca658c5910ced32be4d487828f0b1e1426f4c1d89663072432c0cd093a2192656c6c50d3a32ae06082a896272c4c33b4ca78b2619da595c0d5136603543398a970c362caa2c0c581194d32a6138882f140a329e3258670994b174c2e68a0493f327e43394ca387aa15745454c0998120df2650c797135219da64fc9a9154132762ae836106f5326e33789f793ee137a3c2c78508592c262ac85cf16112c2e2e78b0a8f5b1eb433b4c99935a2a8264bc43f087205f464ac0b1021d2ca6594880a99272e1430c854298ff) (ReplayFast.packedGroup 6 0x31a442843959b6601fc07f891d072a24341e283c90aaa07d403f82b1078712e463f439580fe0aec45c891d072a0f141e187bb11da2224428819d13b6240422f8389008603fc0908cbd1551276e1ca891d00fe1eec476888910a212e45c689db15512226235888880ff0af403f490595f628ec2ff407f80fe24121e3cc47062101fe42883c5078e310448082bb117201fc6d1890880ff18ec1e283c7089e01fa6d1c0d50d5922a62ae836101fe22a248ec0811232247432d8da29ac70cc41b08d629b53067c645419587b20652654c0c101a225f2040c915010236a2594c36108590206040891d0c920e546dd8b29170a24346b081f5195136ee0c08dbb121224541e183c709e211a422d8851165624026ddc19d10a20af448a4db983862672040c309010219fc01389149b6f07144cf4db58b2619c2547c61b176d01fe03f843892230ce42c5840f151e19ba03fc3c500fe0f1c4884c47988e1812681c97d0b1a1d9a488c43b0812043a1cac39512220f0c1e4860c8103020403f83c707921a546818667060536be06682ae9b1707b46c54dad83f21a72521c44b13a90e564888395051e290a51ec0a70569222602b8a3c872f09cc5024395872a24441e183c9041218521cac88912220e5448c8daf0afa245445c808100fe0f1c1e48a431b5a09ac1818db1072d35c63a2826d04e61b121cbc69512390e56654890d0afa0e541cb8d710f3d36ce15e88509ae313d40ef899703be156c48a88ed057a28bc4288d71120936b645c8a4304d636b46d8c30d13562a826d7c299148536b648e80270cce340a6d5c0f7056936a615d88b89b4b12ac6d24da7892e2a7255bc505156d369624b80149b47009c1e483c70d1e24726d0c1f51349366622d8d32948f34f43f4c7b10e3a26ea11fc465089e0daa004c00905c2089411f81e7076a0922004c2e1001e00245238225047e00546cc87e89b3f26343d48ce497cb18e42a74a9f81aa2a7a53dc9a1131d1dae1708225047e1dac14f8a7b02760b5c1da8be49b3b19a433385f0968726844f682b316861a126cdc25d0be12fae5f580c90d39208606a885e8ed70b84112823f03ce092234dc69b0ed508fe0078009148e0b84039823f10412cee1008b3a9b3304ec53dc00f14f62cf26cbc247048215f40eb852499d7252c4ac858b12bd142e3248a7c847f08940078009148e0b8414f807300d6005417a8a830a161fa43348177060a33ac134823f0af5338e1da867c948f0b8409f866b0732291a340c0d5187a338c15540c381862aaa2fbc653096e1a042fb84de870314dc52786170c8a0ea41c083ee9b2b18541d6860e9b2708b43f44d0b9302342a6c8c59903be2ae41574d8f85320c726c6c263059d362e038824a9b1301e43e64b798cc62de26c3c98d1352270a3efc59903be1f7a3f4c6690fd1361611182409b07168c33e4b5f88122d7a6c0c5970ced35fe4bb82a68f9716bc2d087ca96eb2dd40d04b3b853e14240f38b3a9a4b10044ea8c9702fa3494003810e9afb18ec3224d7b8e521ec26bcc27315a92eee0fa8bba9aef0af44304d75845216942ee857a9aab19a42ba82d89a9f18bc2974d33804e1912690cc210a5d33b6546834f08c230824f9c63913e5321e2d78c868dc7011c371435986b2191258cc0c3163112fe28584be9133199c3318665113132a61e283c90aa1329632486730fe227b453e4c1584f232a25e7cbcf18292b6e1908ada990712e46414c91864234ca604c55f18112e561df8b94985f156c690489b878232921ddc3bb113503e601a80f8963b0efc58e4c25864a3092410c29f10412c2e2ac8b0a846716dc11942d58c7a0b52606c64d181907ae2d481ea95f7156c57d45558c72155225fc29f097d1e1e00b8786921716b453240178b56005a44ec5a7121505d628381749133227444c48d9922a23625f2c66919d929060208c9086b301041ac436f80820dba1b6c04106d907ae0f58a40979b1884311826104d215ea576c91d0016353a573c46718551d4631185ad15cd190e1fb83f912fa1d443b3836317c9009e31b8d5f15da190c31b8027125a18ec49d80ff07ea18e44ab891b01aa0aac389871b13421e0456e82b5171a32e408e811f179a07ec0458c2f137d274e4b887290ec9190e5768637004e24b40eb863b1276188c6aa83310a66253c19c863711fa2bb4013892d0c7624ec41f83590c86010c4e946438c860e1a6aac3f515c235364bc877495db18dc5764b938e261c6c3d9875b15b6358a013c643004d1b8e1eb819b06f61b8c09040278c6e18ec49d82bd10c603fc6bc802681fb1c4c15440278c6e18ec49d8b93057a218c07f80fd1aaa253c31c89570c4a10941988351004e23f42ad8cbf03ea0aec10988cb1aea35343d34d758c6e18e44ab8d55129e156c31d893b01fe13d4293852303be2254147895d0b16258c254849b11022e9464040fd8c6e18945c9802f0056109423188631aaa253c22f88fd08b6251c0eb81ed01f935565c981f117260d5c31185329a3f188c52447c984520b5a07ec8950c6e18e44ab863b1276156c65f81f903f603fc48d883d11d203f406080d10d3a1f24153855b06c21c4c38c88a91332352469e85870bb103f62ad836109ea0aac389871b0e321e0456e8999023a35246ac819b01f92e4e31b863b127635545c98d1f06e235d443180ff1aee)) (q (ReplayFast.packedGroup 6 0x2e843ff880b03c61d04399830d1a020c3a0b8c66d0ed605c43e181ed00e207f46eb47ff854e1ffc5d049f5934a109c22a8d171c9a21f46b7894b03b6078c5a788f912960ce441a88e1022a27d4736c0f3055139ae4d78af093eb032435186db020e12f40c589f4969f252c0f181db11f20ce441a88e112260acc39089a10e46263439b8805103a313c186830f0192067c35086a704a62d3a726c1971c9935be6eb865d1979345e2138115106a244c6b78d1705620a9c38d8981135e1cec627830d061e09440cf86a70db22aac0834d179afe1c824d2c9a5125134460ec81dd0da5269644988c7134a11b4704891311c2284c72d81050206311e623899d8e261cdc15482a7061a036c0ec827304da2672623c4b913421e044f68d1105623854343854112a5269622a88f9084e04544d28913106a252c0ef8339054e1c4c38d8981134226bc39d82b30562313c186827304a218b436d81071cb2032420949a5822a04a46238e6b12b2254c4b283d504ea140432087390e7a26944bb877103ea0a9c4f581d70b92345c2984e6b8b5a254c5c4890b0c82075c1038331054e27ac389871b0b9227b44d78b4f969e1a0a623ce6b12b225941ea855d04ea173c6234e6b884e16b44898e6b054e0aa40eb80d910fa14c42818dd69cd720d4389898113421cec15982b1189e0c340fa81fb04d609cc35382130db207c40f48107014a1f0a734c1ef149d361613f8d849ccf07641534e65854218d262bcc570d0938ae0e181031c55398e3f886728ebf23943248bc482ef0b440bb82d687a709642a083bb0bae1d7c3e783d30d5539864d089ed0566315c59b4e5f832e390a72ec4931b892e06390880305660ac434180f503ea17245c04e5b87860aca688c9a10f0227b4688489b91362bbc341486b856621ac1584e5987ea0fe40834aab81922aaa72bc775081d27d650684e30c3627d20bbc1770289269e15089a69cab338c33e84970b461f8a688c2b11c2a344434341718cc20b9406f82a1027a30ec16b8229044605c40af8073092e004a704ce09104d394e150813d0f92004a728c3f9165926f61af89bc9c9f09441584e4d9252392e06c87149693189c3198b490565392604784e89a7f189c69f430581be0c12723ca771281391606c82a89c8726b45b2435b80520d6a6bdc54d0aa213cc0fa85231af60ac2704c03507862b32182c2a1021238220b8c171060924363bd8619121939062dd8de49bf701c40af8031090e37ea697c4091a5e02ea704c4091c112c360cb8b0c951f2a3c2174e3f9352295a71ec0571c770d3c1c34e39967e01642974e3781d21f0a4cbc619132d38d6281857a9c670fac1c44c7f892631fa711c13b1c4538c61a7838286a30d440184e2f87fa029c21845478386151a716c95d1a7a2252586cb0d12d938ae01086d297bf0fcc30d8bdf088538a663682a69c4f0bb451b865d0cbe12ac6e44de58cc23792712c93708c6247a711c1a502bd38862558aec96df003409e8b6f0105387e0cb89f89c3b1cac1634e1b814e1b4a70cc1ed0fb102be09b80ae9c2f06140c986a69c2b12e4644432393da1e041918d3111a500e601a8039169a209a706c3af1c19384e03887d89c2334041864e0f8316138a706c90b0b5a01640178b889c17198433e4b0d8ef22c325f7c6490eb9159e5f785669c1304f405d4e07894a37a2514c2e9145137a600580151bd12abe1ab8aae9c0b365446c4e0381b221f2700c85f1bff0c2450f4dfd8cce30ea6fdc3af095907ce1ab81f30a6937e634784370a9937de44985b70b4a23626fac5af0b4223626f9c66509a21a3a6f8cdd710f91d563aa83769bdf07c40f487c294c707bc5314ded8b7a16a446c4deb943e211a6f4c0130f89379e24a8dc49bcb0b8c33e4de380061f326f0c60d014302843074ddf893223626eec8011b8934060c58d009bb7065c38a4d1183ea0d7c6884d4581c635126ecc5ab11b1375e24b84ab11b137562d385349ba706444334dd19b8a14ca6e7c4bb1919373617282d2974f2e9c2214dcb8016004c00a87b89b93004c00580150fad371e1ee84de9b8b0d5c1aa839f002600541944dc3887624da6e0c3550b7a14da6dfc495094e23626decce3092623626ddc36b12662d1c49a4db3893e369624788d89aeb178c3064bdb918a168c5ed4d5b9242337449e4d279242128c4394d258b56125c3f1499389a2264a68ec275158933a62f1854e997b0bb45144c7f894a2a720e7c41f0a6e14bc0e786310a06004c1cf800b17ad27ee0ce89fb061d31c62008d25087d106e317841b0a6931062be85931a3a2e225c6cc71087101fe03f8da4801301fc004428580fe0a125adc07f1ab51dae03f876a95af01fc6744ab580fe349a53bc07f14ed2a0e03f8ab4801701fc005401380fe004a40fc07f103d0a0603f8280802b01fc00a409d80fe0272533c07f15050a0e03f8282853b01fc14e498b80fe262a4e3c07f138d28ee03f8a6685eb01fc17a408380fe020a4b7c07f12dd276e138830c923b076c37e491989661a1a48ac493094a2362486c9990a4524265ad82a69203141c3348d7491db197432f88d89173127c24788d9111319746b3485192be251422789388793254c49b88f915ae252a1e2c929072b21f4254895e810312a424984a50f4501fe48a808112320e54484807f0936240203fc07f057a) (ReplayFast.packedGroup 6 0x235c4838b2319fa011c56a862d03b207e40e586ef127e23ac49e8d5b06720fdc294813904720522475ce0d1215226e42b882b11ae241c0a382e511462a5c32a87130e3626044d0872b15ba26bc39d8a95058e086410b8c6718d22fd44978a2f11e623ac0cc8ad50c5a0cec377889b15c123ae1858cfd1af1226e1fb83f9026920b641682ed11d520b6416888e83fb056423688571baa07f44a0889b111e389c51b8ba50cc2197c32e88a31b922a5c38989810e561cec54a830b042a09ac5bd489b9c8e215c06a893d03be0abc38d89af18d224bc5178af111e507f60ac846d10ae035441588d7120e23ac0fe88a3152e311432a87130e3626040cc81870e5627b44d7873b058e2e7c5df868512ca11ec49f86ab111e226c60d8793127a130419f8a3291d721dc5d28e4a83fb051c41681fd111d20b6621896483fb21dc25584970cc200244168dc91ca607f40f6839a83fb1984004882d1b92394c0fe80710735237e2d58229048511b66d1846c8fff0cfc20b476b98fa1e5a236c46d02b21dac1768e4c8ed711b40ac876b108a38ac42087ff10ba28dc25588de8fff051c47581d71c4a21640ed8a990ffe0aa254cc80d1092213c06d80c90d461a8436d8a9910162e845e18bbf020e1a9c0cf8279140138962dd85310a06267625584971bd123ae15387ff9cbe1c4a3b5c1591c9a05643b5846d82b2210c73988410ffe0b94422880d1092213c23647ff82b2210c7398e25108a2034424884f1cea217453b885903be26743ff88ea9ceb259439b8e5f93da2e844754e2582b23894726c8411c5733dc6ed4e25908638940eb81df10b212ac24b8c471bd1389633084971c22217433e84ab0b4637a2708c98512c9383e42f8e099656257a6fdc69d0d7a01226eac15910be250c6d1892896c712ac24b87e30fca16ac123476b8cda1dac33084ab092e394c6f487c50b5608a45b14db983ae297a6b8c3250642233c57088488acb15943414d6f989e35ba0acc159160d35be6b8830c9a6326ec2cc8d5c872f313c66a83970619342e01082b3014e2fe2662cc4f020a12ec6628736992703a450d49f5819227d25fcc30d061e0ac404882511b7110a632489a113da14fc1598429166d2e5e3248ca50a7f26844f682950a7e0ac229dc9a113da14ec1584a7d861a0c3c4ed8091030a2aea53cc5cf0f6627b464943d38caa2e7c5cb880b04f209c43a0871d0e660c3c1548bf907a5056615e81589477140c6ea415982b2250a1e9c0d916e90c1668589ba82b30af40ac88c682e325f41ff4159857a0f4c0b88159081a0454470883512be0c1449b415982e2100421383d314fa04544af88370c92397c43e8ca5134223ac7308b430566227c02b86270c4203d453c81af02b2055451d4ca58c92398a53ec44b081a045470488e112be3894182ce5f06090f4e15e81711ade382448988e1126e12e472d8105194a065c5ec8d610e6e1cfc3c089ed0f3a29f4698868712ce139c32883d29adf045421384a911c220d443e81971ac22f6439b89a105661cfc3ce873912ee0a9c15481c30042031434e86d71c1e041a66dc4b91add32962068b8b8cda0f1255dc6c519b60a9a1e4c1dd03b21a720b8c171057a24a2182c50b10161c7439482a9054e0ac471582b282e30af41828171118e045465283c9171639cc1708e10860b0af40b888c71ce6393408a842712be21f473a8e1116ca242418287fd03ae01340728dfb0e822aea73ac115079139ce0cb8e4a9c9b24dc652cca512bd0f264af8ca5079138464af86490ce6227c47587f08793257c484889303be0f22182c30500121f0a6e6c8bb05ca0bb408d8d0d172d35be0cb8cd793fa2f6254cc7410e3a1ccc7084171857a05c2244c661087e10ec3198a99091237320b8c92902e2231a623c5030b4e14c25c5ce4d10f911b632a899d13da29f4475417188da393443e8171126e12e41fa8e5b0206041407a8b8b112635bc4a58c470eea1e54208840f09c602f419c818111f2015c0954c4793da2e847394b8b906a23844898c4691d719544d0872b13da0acc1638bc30d0a02b423d88ea933b1c4c39b82a9189e03244ce41719c9a21f423681151716224c6b7817094db036c1a08a6d18f527d662589f4938b0fcc30d8b42934b27145a141719296224c2138e4d10fa20d447089131ce2269438987370eea1e545558e0f19ae1c8439681711c22227a66bc2b319ae0ac2707c4bd1c1d384632a830f1c220a9a4d2c94b1ce2224c2138e4d10fa26844f682b3056226943d087970e3a26345558cd7178639ce0b8889e99af20d44708115020e335c36b49a593420ac4159894b1ce2045472889a49ce3036c1a08c7b1cdf272420b49a597f607d407a8427106a238448989a51cde07e469b8953153623e25c5c427106a244c738894b03be0a9c389871b130226844d7873b05662aac5c54e71884e143c1e4c83511c2244c72883c90e6e313c4ce43c99ca220d448989a105660ac45c587390e7e31f43ce80db07912e2e1868c4f04e609b45c58106879307d441a88e112262fec4d28e6f03f234dc1e44e5181923942737c9a5020e07dc5c54d17833e0c4404984e898f7036c61e4bff84ea2d3e63d8b0088db24a423688c693eb03245ff49a58d461b6c5fd810688db26944fa846d1c12244c4708a131c9a396c081887d1ade252c0b8889f0caa)))) (q (q (q (ReplayFast.packedGroup 6 0xaa449a87130c76113c4d246f9857a2172374c1350dd21be234dc69b129a12243d4c2bd10b11a6e5638e0d1c2620e447289170d3625543d486190c361944329885111f621ae2328a0e90a3035419c855f19ba29b43ba877f0ef6268438e899905660aac29180f703b6340a3d4c639158e1ea447d846510a2202c394897110d624e2428c0d50d061a142e484b311ce31d449c47a98c72035448b88e510720dc419c855f0f521a0c34285c9096626f442889d30e422e044b8893893a725dc4c6868090a318e426d823f10a215341fa84f313a526f631c8d7b047e0dac6cf8b808d37035448b88e510722b1c2e785591b4e1a6c61c86871016201c3d4871d0e521dbc1558c3d05662c240ed80f714491a6e32986510c3613d42ac85cf0a72035448b88e5158e136c2598e2510a224e453d8371137a1c4c3ba87a70fa20aac34d852108291a6e29186010bfe0cfc13c869a937b268453c89bd056529ee47d836d19ba10ec53d87749c4b03544b88721131a2c6a6d3c4f50ab2245c4728839170a202c40188070f521ca437a876f11f60acc4b883f31612119407a893906be369a3d4c33901aa202c401871d131a1ea43408ce49c2738342c58c771541383656384db057a2184406884f0c92162c550875d02cd375e06c8a7d0efe202c5c2861b0ca2194c15489810e760c34187827904e20614502833f082929f63a0871d14f937562e7858b0c922a843f889ed0d05371e51189649b4f18ec21f49f393e6283a3d1c48f0f4535e62518840990f136c4288d7d12712e6e1c98c86910f221c3bf43bf833225ca1dec90307ea0ef41e083bf1735356e32487dc9a2f12441f38465061a09ac14b42cd859a057a5f1c18717c534361628d0b839200da670c321064e148a4f9c23f13e5059e32487f10ffa27b43a08683166e0c3418785d302ce09e45ba4c77910e1ff2625cb85199a200a622c4910942310e729866900252ea60c78e4283c30ebc1ae402380c60784022802317512f7e24f848f11b233c463b4a5994b216643fb87ab15f52f3e4a983710ab615744a589590b5a2efc4c58b3f00b20e4c1f18c84977f16b44c5852e977719c43fb87ab15f6252a5bdc3f516512d9e4c58a5e96c700940168c2a964f16946e44ae1934227b41588bbb0d052b1e33f8309081a018254cc0f70d3d28063ce8bd4914700a402c46118b62185a2a5c54b0c21222612989728b7722246eb41398b762d2a030c15900c2211c45d813911372cac464470f945e22d235fc0d513ca1e5c0cd8e49164d17e63558b1d0eda371a1eec5bf153904e60ac8061108e22ec2fc81390e1e075c06a8c69055222f438d8a2f135e22d420b833906620e864608a810a6d0dd620b84e90246023c1d0837507ba012435f876c8273056403088bf108e22ec09c870e910f1c7454b413981aa31f43cb8803189604e2416c4ab1b4d1c3e03088c68bf301840ac88471176231c06a8ac70e261c6c4f689af0bf2319c63480f5117a28bc45a863b0c8a104420b8af117be0cc44608a8114ca29022fcc8bf02b2211c06a88c7158e1c6c3ce871313da26bc09c43bb98d222f209ccbb3102e22c445b84111382186c45e86850d0618ec25e85d30b9a04e41dd88b509d2066c5e74139882227041f9861b117a1a145c2845309662d9c4614061827201840ac8853124224ac236c9b70e7226a45b2427d8dfa0304356413980c204e413e846d128a122606a8b5888db018409c8da304f90f26021821286230fe414a427d82b2215c4308b650ff61e743fb87790ffa1d043f889ed0c922034424884f166e1a0c25e830d1556345c12989090d8a1ad438783c904f904e603081590272368c0ac813901aa251432482a90e2626044f6873b0fee1a0c18685f9154104e64278849101a215c430864916ca1fc43fe89a113da1d0438e8685097a04661548d0b054d01866ea81590272214c490819d00c2249c08c811b0caa0c3c39b87390e7e1cac4f689770f3a2a5434182570ada172418885ad0c1a0f2c2744311919e208c49182a9054e076c0f180c103be267a08cc921023207f633082e51ca9018609c892102b2214c6ea80610622046c0fe892110a606740a3870486230b9408c406182720564030892103fb214c08cc873012b03346ed4061828e04e4490815910a606746ea8095027224840ac8853033a26dc030891f097227f2030c1590272214c6ea80610956046413581fc847303fc72d41fd8012198424b8b631ca6384a08cc63b124206741888a010e6e1cfc07a89a10f6627b43ce811911de21ac22989250912173c1af8687161212cc491843d0c5e298a08cc19d16010256382811a80c3056409c88531116248468e873912ee34346ea82a910a6347439b89a1056604640ce888701f603dc4b8891f1ac21cfc3ce873912ee27b447f88cf10460a9c0ec86a10d462c04477886b124a2e140fd86190ca2194c56a8ce10776018404a41399baa0564236885711ae20ac0fe882d128204e471382e30b6a21dc5d288a3152e1954389871b1302268439589ed15ba1cec54a82c7061604bc099813104d6183c2e48c6905621a2449781c9098228bc3c688f319fa1a8209cc857105a2504447889b10ee2e9417782c101aa319c63482a9125e1c4c4c08a2f13421cec158830b04da23cc06a82a90e32266438d89af0de62b7407d80f71056) (ReplayFast.packedGroup 6 0x1dc0d04b818b6a046433f830910be05644d089ed056603d421d84b30d0e17242758612955b0c240ac892908ce114447c893714b31be406c8aac923b04644a5892902ce256433f830910be05643248b9707ea24dc228891d00ae2884615835f0662296429d87130fe20a9c28e8aa094b313d454981d703be224c147821303ea3304158491d823219fc184885f02b2244c4708835172e0fd449b845107f20fdc1f98649129613d441b88f91cc2156c19c8bbb14b21c4c549858518f624725b7cc0d0df9046615e8118954f11a40ac4119954e04644308d7d10aa00e44298b8116de215a5c0c0390936214a08ccaa70072214c324811910b2142c42a8ca5134227b421482b10d06216c0fa85c90c7227aa285c63b17350466553803910a62e0408c885b0c72142c5cdc64908022d0c7314119954e2e0432484f50232215431d89a51cc52e063248857141e304c42d88550852398a553c03910a6116c224885710aa2a9c4308b6f99b612a44204aa78072214c22d88570892142e42a8119909e21244068e5b0a16041440587410e3a1ca408c4a2381c603ac3e248e7894e1c2624a88e6839718b403c86db0e0e396401b81cb0ded175e4d0872b13da0ac454a868304b215b455385d70e121f3a244c5970a45059e0b38489019e288c57f84889607002c00a8bd695c7065c5a74acf82ca2dd2244c48902cf17d40b38039158e2ab6251887c82cb05941594aa78caa3434158448989121ce43b2c9771c89194e4d08169056512264b2830d061e0614138827901b22b1c26d85f502ce00e441a8913112630dc1548e170d8a1aac389871b0e321c7436c87030f2626844f689af1332396415884890bfa190e58d8682891327b448988e10912254c01b8c1b0386072c4a58bbd0ca61d92244c9a10b9e12245c240cb87ea190a011c0cb004529ee06d8bea93a7160c4e945f997da17e2516cacd154d008e19e8022944b19046fc49058aba24123e3c3270f8d27ce1708b6e93a7195c69549c58ab235022ddc2ed0b7507f625481fc937b0b8462248df85c6237a452c4611149246602a8e3291cf0b84621444188a21102435c63915591f2e31f8df286b316b43e5423f847e0d621adc3b306b5019e06482a8803f007c033419384f2064c189416782ce00e44af44898d0e29e432982b3085613020b3c03912b2122401c8913106a192456384db02cd1d4e0cc8c8a87a709d45678d1a877f165c33743bd841a185a01cc3bf158e00e41de8639141e08fc62c81f518621c8415843bd877e2b1c60983bd13790efe5638039077e0af41de885b0c72283c11f8c5903ea081c1588b6717121c843a98860877f0ef401c8ac70cfe103460982bd077e274c1b889f313790efe435885b06e227ca1dec039158e19fc2068539077a304c1b783bf16ce2efc0f8898b14490efe5638c13057a0f4c1df8c6912710efe56383bd18260af41e9891901aa2ea41548c6911ce0efa48ccb2b12721a6e4b88c0b19710f4e4308a2d10a90ef601c8ac7077a304c15e83d301aa1a6c1548c69130224d4581888c8d37262c53143d389b6103442e880d109e0f4c08d84a31c8221044218cf71b8d0ef648c869b158e113c31d80d505521c4c1de871a8d37246434d8ac7138a28ce6348934938b14e41b780d514f628cc23289c51c4a2e12519c48911f5246615e885d10c21924625469b958e28cc06a891912b6192463482a9126a1a6c38949198a720dc41b68ac70b9e2b8c22780d518ce0aa407a8713087627b448c4ae381aa157453d83f506c229e43ba841094f7122449c4a33958e136c15e885d10c22034427864902cf1d740b38b64945b0fd45cb4a2597360164232820f1441271640586b701fe2714661811e938b200c4c68a328ea715f464f403980722b1c60982bd126231a442c43bd938a14fc4d78b1a80732b1c1de8c130072274c19c87531393035473782a8922f077c44648cd8b6a37923a9cac71826274c15e88cd0df203646bc46f9855227245794039958e0ef437c8c13057a103429c836f007221441df884c807313d42ad83390ea6035461887210f0600e465c8c6715260ac44fa890311a6078c0ed81fb0d422b545f1804716451d4e19c855b09ea2154549836103be210c2da828f14ba183c1e585c90ea51be61de8ac7122e1be460989d3958e0af443583bf08ca283c4decc69126521ae42d886b10991be656386f91826035419c8c310dbe2ebc390873918ce0aa463489f501f61c6c38c89351206234c4d789990abe28b40f18bf88df32b1c37c8c13158e233425182bd081a2034424884f108233dc53e877f15e52336466885508d2191248bcac7077a304c5638917158e128c6348827126a240c4698dd710e9245e15e885d101a21244278dd71af1214623283e714420e0c1d78cf8877b2b1c15e83bd10b231a460989308d3714fc31d844f07e62d0a1decac7057a0ef44308c69190d0ef634d8ac7182621442fa83bc91cf260443a873b1a2d0efe63488f0877b19241de80d51b2230c439c87210f06200c01c830d05660c3c341825301f60efa15bc9a113da0adc34181f50b921552428cac7057a1924609885507ea2e5c42d863915c60dac54284f31ab520e653e81668d372b1c34d895b1292192437c80d51072254431c8c69055224d43898977089e2ff45c0483981aa192456384f518d2)) (q (ReplayFast.packedGroup 6 0x1c545f5c4a910ed2f3e49a8bc7847225025ddc8f1047223ca585c93f056630a45854ba9925e0254254887497372e5c24d825c972f097402783090072275c26d87151a4d2e062ba82d696df283c20f890a96b7107c55849fb926a20bc4a049e3974a0c3c39d873f0dce1e7409180cd10ea279c43b482f905e2e824ebc67f00c122261ea84b913f51bf601c89208d5b03344f1456585420caa12ec04f04ba238441a891312be19245ad8715111221f4494849d128606744db89d7096e1ab441c8c991ac21cdc06080d1038627b42b286fc81fb02f407e4b5b96b6109c12e804f12be20dc489883511c22dbc4948d4b170211144a1819d13ae12dc35688391932030406881d912fa21fa5c0ce6119492dbe704804e96c716bc29b4b5b84ba013c4af8cd1126d2226324816718621ce4401830f061a1a0c0c38199111121fe2ce85890ecd0b36334880084fb01ac166884a84bb013c12e827d10fe18ec01c8c73125521fe4a286fb127109f6609825d009e24e401c892b12f21cdc187818f10fd0976027825d04fa262c59fc46d166f33444974ae78b5e14ba2f0c66b1b8914fe27d854284fb097413e845b0a7e142c2f046c7999617c22f0c5010c7219242f0453f84ba013c60984db081a192465289a113da0acc4b88b3701f603dc499853f08ee1304363878a959f334443a4a599c7e1ce213ec04f039609f452c8945047224e4556c4491af9296613e8a018396269402749c7819a20724d2c71510ff127443f427d839609f44c5c4490a1509f6027827d123b3344498427d8396013c4d2898b19a209f448e49a599a21c5424e887484fb076c0f181df11a6209c49789b713ae1ce425b89a91542339c13e498b8c922f1c4838809033a280248ec92f107335fc3d6c739136d1c560c780cd0e290a960c780cd054a0c3a388c9ed1342195462b82b28df703fc641442988b6283a1adc4490c7631c20e5c04f0cfe0c240308039039624aa12ec0390cfe0c24030804f039733440d0cc13123d013e33f83090232217c0ac81a10936046412e89590396075c42f867f061205640d0845d106e0d6c214834f009e286c299442986b604644af864904ba25640e581d710be252c0ef889300ae0a3c10981f5199e0ac21adc11904ba25640e581d710be19fc184815903420d6c5aa86fa86b704644af864904ba217c33f830902b2068422e840d106e0d6c44f8ca5134227b42eb82b3166e10a407a84b3126e352c408435b823209744ac81cb1296077c44981a10cfe0c2442f815906b6254c48086fb891a377a2f0c36b15090d6e08c885f0cfe0c240ac81a10396075c4af835b16b62d9425f87f10a9707d4289c9a105610d6e08c867f0612217c0ac895f0342072c0eb894b03be224c12e8959051e13d46ad83f311f2156c22e8441129610943d6848d09320d6c2be88d904520912220c0e11c6d0f4e1a78a491926308a12ec11910be068433f830902b2126c08c895f034209740e581d70cfe0c2442f8159091a126446c85030a6237b41e9889284bb046442f867f061205640d0849b0232252c2fa885f0cfe0c240ac84db122620d4470895f19d62a8441c87fc8397046442f867f061205640d0849b023224244af402f805e0ca20d0c1190cfe0c2442f81591252059c4ac81a10396257c12e81d716cd097608c81cb12be0684494816712b219fc184885f02b216b44c58837054e1c4c38d89ed135e110423383e70a5e185c306833104ba17244e384f1094612cc43e80d919ea1052220c1190396257c0d0892902ce256433f830910be05642d6898b177e2cfc02c839307c618342208c8483970464494867f0612217c0ac84db122620d4324875d199a1ce4390830d061e0ac40488251159d013e027835315cd068608c892902ce256433f830910be05640d089530396144c1f384410c1a123c6784513823219fc184885f02b224a40b38959039606844a9894b0a26077c44985b514ba25d41f185dd1b49144e2a5811910be19fc18481591252059c4ac82a70e2626840d082b301ea0ac40fa871b135e27b44a588f90672254c2f089370c822ba437d851310fa036420a46fb906e0fcc30d88110966131c266868911b22a0c2e48d948bc30464494894b11f21be42898e028a970464494885f0cfe0c240ac82a70e3626bc4a588f90672114457e89368a27046442f867f0612056425181cb823224a40b389590342254c4a5867f0612217c0ac8913106a257c48481d703be224c14781cb0afa147428b85e10a4223e4289805707ce28842a58212839719245508db119321fc43fb809113420ac4159816504a2072a2f0c1191252252c0d0895f11c2242419c851303b6078c0ef864912a6244c41a85e1126e19044d287130f4e1fc4033852319ce2dba2f0c3f51ab5144e08c86490cfe0c2442f815908a224dc1fa8d5b0a2e144c60744418bba36ca0d0c119129624a40b389590cfe0c2442f8159106e14e427a891d12be2ab40d0805707ce30ac52e83311126077c15387130e3226844cc82b30a5203d42be860d190a0e4c2f0835d138e2d8c09541a18cfe046442f892902ce256429c84f5155a0c240ac883711f20db45e7833914b22a4c49b8441150604640ef889303b6078c33f830910be0564494816712b2136c41a88e117021c4c39b82a900ce0c3418780d90d42024437d87111992) (ReplayFast.packedGroup 6 0x26b4359887d12b212ac24b888905ca19ec4c583090c7e2b5c2ef8bf30d221354181825b0c1d222601986b31111275e6348dca913b22743cf85a312911e8e43a84cb17e6127c3d149ad965626b46d18944935b31a449c88ad12bd0f0e32783c2934b283c2f185510a9e10dc50c49a390ca0c0a4c5cc69126d24ce02380450271247629483410d3d24662d7860c922f26b433848f5833a1c7a478c03312c122e61d785b914c9228e1ec84e8911319f424b8cf090a315dc13185ee873f0e7c0098b028feb0eb43fa48398c9e27e2417ccb3130d209e5418616814737b4449406d80da028a3e4ca8316d11d4e2458a088e0b167433b46fd98ca105237dc4c509c507fe10c8a9483ab07fc0ea45d784b21a0a29dc669170111b633487c887670ecc45143c78e3a39121e1cc6d05510d26152832381b6077415742a59cce1a8212ec34b16c504e615882b303f607e456a404f825a052a019c033009e01d608a803986120afa019c033145e00cc03a8c63007103e615989a10e6e1d4c3908977061e207415389db030e0304068883280eb03e40278239009e01d401c84a9179d03e601c807509362fb40274075809e01d407c846d047224e207ccb37128901d6019803908be0dbc03a8e3b0646315203ac0390066117c1b780f9009e19fc09c825d07ce288448c838300a2084410783490c2e18542b885f30b8e098c24e807484bb0a944ad4139809e00e409c895519a224ca09cc04f0066117c09c825d129904e60278dd5134900e601c804f123e03fc1e383c302721bf21e1c039009e247c07f82b309461c841e1850b92ee2c821e3c3c70072247c668804e878700e443940f9806628bc29d80f90066013c28583c30bae1bec4988bcf10720bb448b45d7925e24f407f8d570bad0f0e22f83c28baf0a9c15481df019a223c17688768a7703e4019804f0a7625141e3819d08be1bec4db89390e6e1cfc31d840113421e7461682b28adb12cc271453b8a76262c02780f9167d14ee07c850b8612275a1e3c03912550f0e631834f0c8a0dbc1c38323841e347a07cc033007203e419183c30936249c1f385ad077a2d9a1e1c323006603e401c849b08ca283c609836f10a2249a191c0f9093600cc23280f9141e00e40278309124a37340e5c71510e503e650080330396013c2328715093a03e2152ccd112690976285891c81f3142c5674033809e00cc470883511f203e444f86550a76250c0ce89b70e6e1cfc39589ed0f3a2a5434186850ada095c5ca84e881f300cc12e832301f2224c48a85ab1bc903e6019825d01f20c8c33082a5092633cc33e42a58066013c1e1825c81f3013c01988f9106a238412e830901f2227c32a853b128606744db87370e761cac4f686e7058e2a545e186830d0a33f42b68257096e0f1c2eb8893133e0bb40e282a510f9175e11a821905de051c34f43c7818202b408e40f984ba0c8c027803301f220dc33f866105ca21f40c780cd078e14ec4a189b7054a1cec0eb86e7023a03d42eb89590b5a297c5278537171218c4282835706da2f5c4f884211a5d175e01988f9009e0974172887d031e14ec4a182e317fe224a29dc25d09360c8a1e3c033009e0974171889307870c8c4a581df093620e44a14323809e00cc12e867f061224a4030816712b22a5c38d89af1252035447c832312962b945df432381aa2bc20fece6f055d03e6019825d009e24dc0fe889f105e250c07c8bdf12b20c8c45c889281f300cc0fe889f04ba24dc47c891311c2013c1e1889305da21f4066818f0caa0a9457f87370e761cac4f686e7058a1a0c67e8123023a095c0e2804701f10f0e0fe825d061208d46354323806624dc027827513460c320fec033009e24dc12e866d03fa250c563819d0972335c1e241fd806609741918bdf12b2059c0fe432380660974172887d0066013c0c7871f126d0ade0ef8e1083fb126c4944139878625c2019c25d0cfe2e5c01984490936020665d8a0f06d900ce5cb825d009e0adc5cd8033113e02045b781fd027223c20fec82f01fe354c5f541398caa240c4698827125e24cc0ce89b71ac21cdc39d81f903f626844f6853b0dce1d5c15986830d0a33f42ea8541172a2b54023837a81030dac4fd8bbb010222244b889a10e461cdc4028965173e223c60d893e810324bc040819d1ac218e40fa8c58810324bc4998c33136d00ce206808116de07f42528493174a2eec18789e30e6e1cfc019879d12f2234c49789331b96138c2748d610ac607ec5ca408182722f1c09c836b0cfe020431c850118362e74623823903ae3844447408182720f1c11c80ff111e354c0f78c47010104e61b58309126a04e41918d0f0c72368462c4139827207bc1aa8c470926372a1e3c9650e6e1cfc4f6879d078e067425c8aa9191a23d21e3c8f3127e0d842ae8a7886470c24478892f126a24cc687819d07aa15742e783c6856f2e5c12e804f17362ea444f82b70bea19545dd8bf9028e1c140ce89b70e6e1cec4d0872b13da0c8c3738acd058e2f0c3428cfd08f635842eb82b303f22a62382c92f127a389c4b8888f0e42077c6bf42b786d627ec5dd8bf9028e0adc0ce8704856f1954497893d01fe1c1440e8b0b056e061c0cc80c101a21c4c39b82a713b620ca5d4c40d175207f45fccbcf01fe08e46a98876979f1c5443a4ba997762f3c5d4888917db))) (q (q (ReplayFast.packedGroup 6 0x3fc4b8881d0e42268406880c112ee1cb439b82a7058a0c3412788328a8301d466980308703207407f88ff127103e607c803100ea1c2422d847d040b2e942a0871e80fb0a3c0f788a10b6222ac28286170702026c03e8205144d1c7e5d2804b179d1506066887481f311f40188075012a0024170870901f2239c2a0800503da01c46c28495094e002c1148241051a299c3f580828a8306742a0423383da362c11984950b4a002a2a0c71f0f7103e622d82e100fe227407f87d70a8212543ec80f912811f660f6828f04662c9c6c54541894e15023ebc1ef1b822ad42a0470994d601d237dcde70849150600487090fad11f603a888f006109f62d48b52808315042ff4031915a02f403f892b119e208c03a8095022a010448f80ff19ee034406088730062227c32789710e421c9c4bb872d0ee60a9c16282c7038a24d40c3847d0d3d00c633f802700fe002417086fb033a248401889bd05fe0c043ec800503da09f237dc07f0e3e247a018c6670d26002433382e118761f640f680711b0a33ec26780311439010603f88ad125601d404a8041113e24d408b82b31c7e1c82020c07f022a02f467b887300821bec0ce8920806301c40f680308df701fc08a80bd19ee21cc02089210182034421388cf104619fc4db8a031ac21ce439f80fb12ee26a43ce82a703861a743c586730c9a1bea018c28d104a00c442583b10fc9010617080090cce30d453f804105fe0c0413e89bd1c3122b603f88ad1ada247a456c07500fe0aa44c0873b136e22b249fc1ef147524f62df8dd88b2323fc068864f0e5e1cac4c087370fe20a9c186867104e2164465683fb038e1bda49aca59061d24c66b38dbc924f01441a8447d88fa11ec21743c981fe156c4bc8cbf0dba07d41e48120924b295c4d58bd8921f37145734903962e323247fc9b314ad23ce1d58296915b22b449048d3819a35aa0e7c4a50cb616b424981ce90ef35cc4dd41a19b0636f20c7c3b50b8902560d08075031e02540ce81a10cfe01fc4398d33089221d638f887490df03d440e418f8cfe01fc6998877031e0334154871b15ba047407f886f113b2484224892e90df116c609886e90ef21cc6cc88769123178c31e82d5146a15445338629187e268a446c48d04220a5a445c73b17b11e8e0fc86a08d73265469e456d99661d820d0c07f034215b4254888a8adb0684254807f0342196c2b6867f004e23fc46786b9033a223449189bb0e261c6c4c089a115ba1cec4b88d1d0616247c4938273145e1e8c477892519fa04e2446c19d00fe22344938a0301fe247c5178bff11dd223625585ad092e1f8c62385df0e2b083430746b980fe051c693456d834201fc0a38b8a834319fc35c80270342067403f856d1116280c07a80ff111a11242008715087922260e186988adb068435c856d00fe24ac0ce888f0e3e24e22b6c19d061e1cdc39c89a112ee2244444856d12e226ec498456d8e6e268439f879d0892100415980f50ada28c2444c8f3033a0c3c39b89a1159a22744b8890311a624d413a8888913b0674187873713422b3439f879d0e7225dc33f80270bea31545ea82b312e2358415380fb11a636ec0ec888903f609cc44e48f3833a0c3c39b89a10892100415980f50e2a28c2448c19d061e1cdc4d08acd0e7225dc03f88ff119e0acc153888901f60764139826d1139223e33f887a8d7306840ce883512262384449895f111209cc13686b905660c3c07d873912ee243a444c19d158a1ce44bb89a9054e0aa40ec81dd018225f4339864d10fe27fa0d0c1a100ea01fc444888b093a223a444c67f00fe23cc49088d7120e20ac4488888926716640ef8d48921f0a9c0ec889c91e7127433f807f11fe208c4678891123e113c699489181fe25c440e8721134203040688977112108de327872113421cb44d48737046d227615381dd1959224639b82a5061a09b45f14889925e21ee2248d32834301d403f867f0342248469984490e3e24ba0d0c67f00fe366450180ff034121e60ef869690df012c48f486d822a0afa3c3c1e319b109f6041896f051a09f200bc0170f0e168c448404b81fe281a018c04b03da00c203fc03300fe21b46d1894690db00cc03f886d18d224ea436c07f0066304c4b048698106299c68447a3941e26942f182090f9628946ca86310a0e0e7a38ac4b313fa0c3a1dec5ad075e0eac1de853680ff1c5403f473587d6185a2ddc5ad15ca14da1d2c14f074a19d203fc9ad00fe16ec43e8a9718d2260443a873b136e22b443b45bb81aa128c2dd8c7d0e7226dc39a45bb892e12ac25185bb01aa10345178e5118fa1ce439086df136e2ebc46b89071b9223cc54b82b10ac62cb438d83f7135e105c19c8333067624f44c38c8f03f224fa39acc69125d16ee06a8c7d0e7216ec4498d1d12851ace0ef8af680ff26b40198889004e01fc434886f10f62a5c634871310ea268451782b110da07d43d189a510ee21e44998c4880ff00cc4448027135a1acc25184ab092e01fc51989d70bbe2fcc694869080ff125c18480330d66009c25180d5145e31f4390807f1282237448788f7152e3124499871b12a226bc20b8af106622274532894880ff28bc24b84ab00fe2b5c2ef85a317e61a4426a898906060fbc12d861280ff125c25580d505ca19f444e85a3152e01fc00580130e3639ac39a48898066) (ReplayFast.packedGroup 6 0xd8407f82b312f21c9c3f8877314a610c2016c45b0059030602788bd143e211c6b6807d1192287c423804f117a03fc1b8836b118a009440c88171162035406680c101a222ec433845b117e08cc465887701c6225c32789710e421c9c4bb872d0ee60a9c0ed82c70e12230c1b08433096a12ec34f4121808e066c0904233804a211c06a88bb08b622fc066886713ba225c18280e381c6231203eca1f108e013c45e80ff0fae2072027ca1f004a211c224844f117622fc06a807d152e1c6c4d78af1117603541b888c511822a041de85bb009e07c402c407d943e23140128449089e211c45d80d5102e22dc45888c90466230403e8885189a2a5c63e8e510c360fdc38d89810e4226bc3fb841701a619d419883a30afa16245328987118607e41584233943e009422488bb108e073e06a888715e1056e0668d64824f18dc33f81cf1a6503f62d583dc81e310dc1b5406188a60182069c0d311a103ae22f84651a29018615e8025908e009445a80eb117e283c3228d33118618dc31d88bd01fe0d8443987890f061adc4d4806116ca232425487d71aca219a075c025116a211c6098a0f1a6622f446180eb0d3622ea075c49b093a232443380b5819a2d62012c8c5004a0f9c05a823f111a0e2205ac8c5004a22ec42380d507ce08fc6098389070622f4021833101fe0fd46084025917e211c01280b518aa28bc6998625117a10941a788c101d6232425487d71ba6012a075c847117e12e4462887113ba34c4433889701c722145158232816b29ac03040259472009445a8a2f017a1b92058c8bd005b31a445d4025805a22fc1b880eb118202c405a88cb02b2211c0128a0f11860db40ad40258b2223040128449084222f450583a109721f0446488710a8102d62c88025017a29ac2318421108e282c3e080e31ba62272058c02d024e00b445d80eb11820dc401280bd118a211c07880ef00c202d405882a918d218dc535871b130222f44d787f701fa110c52088b3040e269207ec8bb118a135426880fd11920d64255882a81fb231440c8a83082e2c6c19886750afa209c297860f0a06179c54e83e5010503ae2878371017a03ac1b680fd117a0af41ad8e6d117503f607e89791471056e01688bf017a232c0ac80611976211c45e82a906c203fc389878110e503ae05e802d117e0dc401282bd108e03ac0308a0f0552112438d88bd06d62b746b2886b06fa219a075c8c506e2178c075836b0f96056c21b8a0e82b723142f1863917e61a3c54e86291b2a08242e340eb918a178c05e855503ea206c158402d857a03ac01688ba81d7056c46088c50852230c2ad845b047e16444238371004a02f41ad88bd197e29ac0fa8d99093623243878a2b0b3203aa387c97f0425056e05e802d1176116c2c8849b1b321914527857d01d72324040cab9055100b660988bd057a31a44234025918a00ac012802d010222fc0ad88b501d6230429986230a021914461846908b6211c45d8c130d3622f2075c8c5004a00b404088bf02b622d405e80eb117603a44238c130dcb35b445e415b88ca30aa075c081117e02f437c8c131179020626d81270e1e232426d808101d6125c5ed412782b2049c5354081817a1b9404040eb81d61fac0ad867c8103211c26d80bd10ce03bc6b288bd145e223c22480808e1f02f438788bb01d603a4433884705521c6c4c08add0fee35945b2887b1179227629986230c8a112402588bc8e1f02f43878885005a00ac44e88c10b32077c157871b130226bc3fb89c2913b14dc2be82bd108e0aa462689810c362ce2387c02d004a00ac05e88c516ee0af442388c1046a28ac10981f5110e2be4578870f1179018603088ca878f0f1c3bf423380120b8447382330f8121c60c888708bc319a42f0475596a21d52448c3eb0c2921d6004884290e712e4219484b84f209c45ba483b85be382a2e5c4931c0d14fe2e5853e830b32cc186830f030a3052419c19706251f9603a885e809f22ec06a8c7d0dbe0dc402788c70fca20ac07a8c6110cd013e08a84ab10ce03bc02747eb9322196c03047e5917604543f5882b01de1f92415c82d1047140c71c47e589b61f9425747eb81aa28bc29b88bd03ae29a44e0404f83221f5c63e86df023a03d440c8ab71a9e14bc29b863103ae07c4155838f0e3602ec379804e8fcb121c2418ab70a5e14dc31881f101761f02116c22d05a11f66019892d00fe218a3ebc0d5019a22ec254886684c30b2c130822e8f73162c33b471f858a095c34145918b22231a2e3c63d19d1164615e884703ae02f41558713134225c455688bc8a83038c433447d8f7622f21e4c44906d50f061c8839d0b8d0e065228af286fb038c3e0433782d60aca127c045066e0df2102c3c11b1217620e5c1dd054d0666136830c81f316bc30b409583de311a03ac0750062025407c84a9111e126c10240f980fe196c07c81ca830f26245be40f985da12ac692867c8063025411a847d01f2227c2a08031049e193c49a8381030e06640ce80d10182045c46b8907105624bc4a082b30b221c844d082c512ee26a439b82a70b02276c6db424f928a23d449c4031812a01d4018854100fa11f433f802718aa0dac535828f061203e444f824f1076251449c894d11f606744b8872112ee0a9c0eb83c912aa1c2616a89891121093e327807f126a061c0cc819d113a)) (q (ReplayFast.packedGroup 6 0x136c23841bf89b606fa258c4db096112be26d84ae895b136c256446f89b611ba1f7c4db07dd044e26d811289b3136c26c44d789b6135a278c4f110ad06e60dc8856837b06f442b41a98352215a0d5c1ab10ad06b60d68856898f131c42b44918922215a247c48f10ad12362468856837706ec42b4445888a215a228c45110ad1136226885688cf119c42b44ef89de215a276c4ed10ad0fb61f6885687d30fa442b43e787ce215a275c4eb10ad13362668856899f133c42b44c98992215a265c4cb10ad0f8e1f188568933126442b44a18942215a24fc49f10ad0f7e1ef8856893b127442b41b18362215a0dac1b510ad128e251885688bb117442b449b8936215a234c46910ad113e227885688b7116c42b41b7836e215a22cc45910ad246e1da8c5e922719041b4855291ab07bc45948b78c52080c432808288cb119442b484f92260af448982bb109e22dc019807512350f4e23083d2879323541e486448dcf00cc4b084a91102250c4ae86e7112a124c252809515d9250e0138645094a124c20f8ab315d91b9e0198d1d0e760304373815a88fb11f445a47098c76277445e459f8e12167a45fc34f08c226b2146c339152509fe146827f0105216e3bd8619133212220e8c57d10b5026e04c809b048a074410943598c9e295c47f89090fe2268439589ed06b120961708825137a37f2425cde30bb1058e3278ad10aaa245c0b1884a8f1303143c34149845216a4124405b80b605222abc5c90aad0f4e1a7805707a61e240f481f106de0ee420080e108490cbe282832e90af28d445f8943128e215a51ac2bb128528ce31e85e30d2128c62808634928f00cc03a894694570da41d04a258b5a22ca510c5e30d1d2876223880e94370d7c2a14a198cba141c2ee857a941f169c6a14a0b8532168c2ee860e86fb07fc1be423388c208ca504c5d314032ccc15849fd8246047c0c68ad493f70ac4159803701ee2f4a4fcc5e306071a44347860f1bc205fc4de825b0605043e087816f82f605bc18e49eb85ea0b4a42bc2bd10ad1d4e17c82df0ea500ae01580ec918b0aec15e88c510ba00cc03a895c83ab011c58f4177853e08ac0ea40118022089400481768e23100432086348103033404045d78bae0ac2002c0050e2100be002802e846700141194869800a21a2413c005104d278e0028b028f9300143e443d3800a0f4a4ebc00518b527360028a82873300141cc4281800a0a02194c00506510cbe002832e877300141dc439b800a0e6a196c00506590e3e002838e90230014408409d800a02724dec00514cd0a0e0028282853b001414e43f1800a0fc217ac00505e926b60028a1a810700140414285800a0a12356c57d0d5926ae1008550934b12f45e584e29347111c21c4851819a31823f9c3eb0fe5171e5c6843e801f157c19c858b1622003a29cc53910a115062e38540931726942a048b9917215024bfcae10a8125be69c854092af306c2a0495594c21502475c8eb0a8121ae435854092a727ac2a04951988215024a6cd750a81252651a8540928b2d742a0494197ca1502480c9010a8124e65448540926b2cec2a0492f99de1502490cc590a8122ae4558540921b14e4520490b950a1502483cb8f0a810b5616a854091f72e742a048f594ca1502473cc5d0a81235e574854091ab318c2a048d192161502432c8650a81230e5a3854091672e242a0417582ea1502456ca0f0a8121c65b68540907f2b642a048379586150240cca9b0a81203e52d85408407080c2a04201840215021b4c3690a8117962f285408bdb17b42a045e98bd215022eec5dd0a81142628485408c7b18f42a046418c82150231cc6390a8100fe29c803e8bdf14e42f745578aae15022a8c5510a81153e2a785408aa7154c2a0454d8a9a15022f1c5e30a81143629c850c8a0f141c2a045018a0215021b7c53906dd17ce29c85f286db14e41b6400f86722444486840e801b00cc03a8790800b001441f803310e22062002c837001e001400688710f8201d415e880e91431684306489d85160c72446c0d1187921ce3108a3690e30aec41b438183be0e023a9c6670d221a4c4388b4105a20b3c150875290e3004414f875305a5014e029812a90b70cc45a5482f8c9e36d2415c2e91acd206e5c882a88fd73574722470f8d4e1c3c502478988c238f2387c78717691c263c387608dcb162c356c9b30ced15062a088c30576254a2a0c95300661502342c64d0cdd16ee32a86848b2304c458c418381f6060c08e4381870229322aac2c7139a19c22a0c957057a01d442d44b58f0e0a9a244c58b0abe148a21bc1910d5910a6033882e8843157c1eec025118d0ef666a87050ad905662038439157a13440ac43a38caa0a521d0c409021210fa0d0c1a10cba24521bec655058e2a54097813111a90d6e1fe83fb184a324424443598e3e008415982b1152a1a0c05381c3137108fe31b8c5484670f4c71e8ac103d20caa07ec0ff138d038e07e8884818301fc03a892d127621ec4b040b18f0227b4547407d816229ac507849b00f902c6058850318fd02c654685a718fd01f645a88cb117e0094461836d0f7632ec45e40618caa1a0a027c5bd0b522a72016c64f0529009650f8847004a00b445a806108be02c2016ca1f118a00944238371009e22f41b5807d11920304460802d117e08e44658b471186) (ReplayFast.packedGroup 6 0xc6418d824686570054005801306552f6e597884097af227c38bc717054d2f562648bd3876a2362588c07f10b1115e1b8845708be247e42a807f123d203e2298369101e2c442a94bcf8c76009c01988bc93a3056c06689d093a707bc42144fb89f6274a5e5c1ab09e10e5e0cc8705072d2f2631d8bc7889e19125bbcb7710852f0e0c880cf1496307c08e44bb86c21e043d98c1d16f507561b0875b03aa32fc07f81f903f612ea5dfc2931085244616d884290b70fd419c840f10b62442563c5a5158d2ef66f288429777276c5ba87369773065c4ff425b8bce185412d869084bf2d04117825f0a9d2ea631c88fa974b15f42c7867d05d30ba442140cb89ea0ce419f80ca95cf10045734b9d8e962a225cdc0cd18dd229e716894e820b1a8408286a6896f11144ea447788ee137a0cfc4b7114d062e0c5819f0d892e5e2078b9587f22e4e1fb898696cf177c5b38bf2971f219431e85e30c1e0a741814ae7888a00120d4c1a915cd01661f38058814302841f74b8d974222f2551c2771545221e0f4888697130aec4944b81895224a415d88ba92ff19544bf4b7d9766261a116c669053e08b2245c6290a0e19f467185c282db06240b6403d880a100401e4179891605e426b4b438c3a0d6a2b5c4010c822d0a2b4c56b0ad12dd64d081fb05612dc60cf88a282db03ec32984bd02d92dbe023876296db1c0c3534b698a0a0a7c31a4b678d2205fc26b45db8a462fdc27a85da946332c42c084288c03192c32687608127180404985fe912700bc5184093812609ea443c505149122164438d3a909f353466e484391260aec15e8885108600cc427437d80c6017c1be47c987d61f224f8c44513e12d8e1748d4696bb16142cb859e90db21b442f4b5b8a0e15ea5a9c71b0e3226bc4cc8ce48b07160c5024b478e8a331a562c05708ce2b1259fcc0114ad2cee30c82c688af284c22b88f89673120426b4441888224a20dcc36b02e906ae0dc81ab01052cde202832c966726a41a483bc964f0a9c62781d90d422c7e58b830c963708d417743e987d213c258bc27304da1a9a4f9c66705c2037c61d89bd05fe0c040d789f2962307d407a82b49617260439d871313420acc1588105061a0c3c128809112e52b2e1fe8103085d21d6422884110ea288a08fc1f11595022e08e808b023d236e35288da90f3166443c405987c60162576c4a7092a2bb254fc0d5153e29a458d4b078ec632dc3624aa7960e26444b080270cfa12a417588cb0fb22a9c3224b078b462bfa581cb0710c52bfe24b8e2095f332842714a65818a29921a4c06706912bce15283bc95df05f40954ae987120ea41c34ac78bbe2fcc2678ac695cf06d4041481983ea03d440c4ae58a5e0ea430644cd899228820d6c1ad099a13c214bc299052d2b86042813895b70eac2784ad986d6153256ac28f0c2d2b462f18974959f01d44294ac987220e742e04ac78506184a0dec1ad037a020a562c3e70711266e4cd8932936b193c4da4ac380ea0af4429468d899e1a3455ec9cd0c292aee1538719130226643fb8ac90a512ae6232844f06d52ab65aa8dd0817f04c405f814a904306244104aa9804e18d23a6c74d0f1d22862ee88a0944318f451049a38c8210044d1434386861d1c3b04a9b88b6191244ac03304ea213e03a8894905b213c2d3882d18fe22ea25dc36107aa1d6c3b98c9d086210cc02283fd09762a6635086a6905b37ac41683bb143e211c51788b50c760094322876b089d20b642785a7105a219a045c08b14592a3e297853114f30cc40eb81fc909f0af4423884f00fa2d6c63f484f804a22c440b88bb01aa2a5c38d89af138222f4517863b116a191422784171ca22ecc198852f0a6e23d428181d714f220b41b9843710cd15b6427856c8b3f213c2cf4163909e058a1bec84f06f927f642789fc8e1f213c387435b909e0d6a214c84f08510ef642783bc9513213c5dc4185909e061243fc84f10fd261e42789868273213c09c4a7d909e29f2542c84f157525ce42789729507213c6b74397909e0e5a540c84f15dd1f1e42787c694ff213c70b40cb909e032a340c84f0d0109ee427827a94f3213c5c9421f909e087a533c84f1a0129964278c908d9b213c3664a61909e33fa52fc84f1a0d296e4278c1494b3213c5b84a53909e32b22b3c84f0acd293e4278c24949b213c5f04a2d909e2f22502c84f140926fe4278bbc9043213c5f4438d909e0e32352c84f0d491d1642787448ecf213c3b346ab909e1aaa316c84f0c591b1642786c480f3213c03c46b5909e1ad23b0c84f0ec11a9e42786a68f3f213c56d4763909e2b5233cc84f145916e642789be82cf2084494402f8b72059c3b1865f0cba18a40098015005e14ba2dcc1670c520ebc29741678cbe19742dc8013001600544c8850f0f3e19e43f181670f820aec67947638cbe18a43b182bb19e623b41d785348ed703641ea876b14951d8e4c880330cbe19743148763153919e632e865f1b8a18a433c852e81db051c0764a458c7e132c22884388ba31744137860494830fa40de84f0946b305c65349a386d2268a515c63f09962fca4d6c3e70c2d254628482011225251e1c483870752002a4a1c4cb0d1d155632785548e3f195438f490f8722243a48cc95100491ace2c786b28f9301ec3e4485788aa28aa26dc3e1123111ce26d847288e3))))) (q (q (q (ReplayFast.packedGroup 6 0x81404a81d702d6046c1d883f5081a18dc491820d03e207a4107800d165e0a9c15088410e261e0414a8b7b09e612cc31a8bf30d1e1a4c20585e7137a0e7c0d483ed00d905ae327816a812b34cc234809510c10ec620686470cce0ec444f81d702d50ec6331867f1a6611a41d8892282d70fd41b08e29054e0c9c27e87130e361cac3c089af16f62d340b5841101b20b1c23d88be885b26545cc420580ea18dc102842d0cb635da216c55b0975081603a820506f30af440642058ab60ce427a83f506c219fc5c386470c3e1bd4216875913321dbc390833706f22bec69a85430b0a07ec1024b878ab618dc25d43b18c5219942998531076237a21c0c67f0701213e1fa884e914b03644524b838bc636525b9c67f08de34ca1cec39d0cc62d9a588c01516210fe65fd82b2818f0fe4063841092472b8c491412790c2049c42040cb8682032a293cbb50a56149c2c684f9172d279e0c889e7183e3592588c013001600324ecc66513b1003600687c489770fd427a83390976395a571cb111181211632e882a90872114421468d8d1a210a11ac23515c52d8e734884285270a4c42143198632210a12fc23504bd122e11a848a96a32d8c42148a7846a229a44ac235112927ce4f98842958f2b1c4214ad595aa210a0f9c1f310852336466884295a32b4442141498292210a008c011108509fe13f88428137026c4214825904a210a46ac8d5108525164a28842926b24d4421482b9056210a480c901108521ce439884292eb25d4421489d913a210a0c7c235031d098611a8260878308d41e0404f809e210a308c611108524c6498884296973614421493d927a210a49fc93f108528de51b884284fb09f44214b4196e6210a236c46d1085255e4ab884291bf237c4214b3d9b82210a572ccbd1085298e5318842915722ac42140098012210a0f5c1eb10852a3e6cb884294e32e1c42149d793ae210a3f0c7e11085207e40f884285030a044214a5d967a210a528c23516810a0e1418842945329744214a27944e210a035c06b108501a60348842845308a44214227844e210a2e2c2350b8916ae2d588428b5316a442145c3846a170a038c07110850896112884285db0bb4421428b8516210a118c235046108be11a822e849309244214245848a210a123c247108501ce039884280df01bc42145bd8b7a210a2dfc5bf1085090e12188428497092c42142f1846a0bc22d2c5a5108516de2db88428b6b16d442142e385c6210a0f6c1ed1085079e0f38842851f0a3c42142e785ce210a170c2e110850bce11a82f2928718fc4a148c5918a25624fcc9a10569267e57082f4918709a42f748a58c9e105c3bf87790e3a1fdc45282ac917f03245c148a5914a145c33a48a58ef21fdc3ba81db03c6193c33a82950b0a165c5ca4845805e28a2111c22310851dde0ed81e3133d1a3642280090f89096612c82b084830904421468b8c82215c1b4805712a229441dc46518ca22fc21a6c62f114a22fa0f0c34d03c11a0e5ce83668aaf26844f682b10d0607d42ab442d8ed210b2276cda908cb313c18682710d4d0eb613b823c85df217c04ac09510b2128c24d884110a633dc154871b135e2cb420b83f506722154517884c812b0bbc42180950eed0bbe177849b10a50bbe15d884700660bbc426838188ca34ca177c2ef17922152177c2ef09462102177c40d075a21740a38cf705de0e0442c42ef846a0aec423803310c613b407782ee89db326c3bb43ad875a218c0198a70875b1ddc55f84ed14d6217a0dcc63d0bc606e45108bf30c5219946f48541041236520dcc63d0d161a3426584c913f20eb41f381b91bd11dde24787768f1316bc5724777893e37a23a9c4cb0d291ab664d85ca8857162c42e8599108615f456a4313832e1ddc27485970b0a1e843cb871d135231f415387890ad907be259803310c6009c0cb8925113e2f6450186670e6e10ac3478a210f66172427a855b0a85049e423831303de049c42e45b18b62210a093c03310c608fc535844906d6230c42a884d004e065c492889f0cce049c34984b31c3e138c30d87950f022ca2189c31310a5074642181d116a10c4e5b5861b0eb907be423831304ea210c0f78753109a117c1a78c23169602f43564753908e0c4c13a8843032e0f543a9844909d21ddc42a87990afa1d5c5a58d6311a90c4e0cb831318f21ce439f885313521e7433b8ca70afa210c5a5834f1ad22132543c80d1092162c33b886f94fa1ff23a9c847006634ca093ca8710922cbc429812708be116c430884d124a2f641b0889f0e6e1ce463e8cc5137a268406b80850cf103be42086371c8203bc4378753108d21be42980d914d618dc0178c7d0f2e2dac72283f307ea1c6c5b488550de626bc5e48453082e065c4268331029635a409688c50b5a2a3c29b863103e21f1443780ba95c70dc442187d900662fe442e827515c621044ce84ab0a06169c71c4bf9804e00bc2d68a7706060bbc2ef899c97ef125c4204bcb883e14ba310c9a10e560ac412a82c283ef07dc158437b8c42189c31186390e2224da129c60704a617fa1a3c3e717950b6e1bd834706ed0a4e14982db06392fb624084f097d7234472e88ea97d3253c01988c097cb19746c14be3891e2f8624f88d897bf164c60c48d791ae1774320836b0aa1278e6018633080a100c1da89e28633) (q (ReplayFast.packedGroup 6 0x377204dc339114901b615e816102360db42fa82bb004a03bc04d83b102d618dc03a880d1092214c72881ef030e2fcc03686670d260c044de89cd103602f467b80db108206e430b857d185e19dc49187f10b5e268458882b301ea264a0dcc3e5013e0264588813f1326057c07a82e105661c844bb89a915e501b604d85f50576009403a885301de05840b5806d07623944424880d0236227c3278a5711fe1fc43fe87fb01b61cac3a0871d0f3a0a9c593828f0372185c1e584e914ce0c320dcc57d0b6230bc49141878bea0aec01281ef01de026c1d8806d096613540c389cd113e295c3fd879d09be0f2c30b86150bbe06e20f7c09b00da05845b94187830e177c0dc86670bea0aec012863709a21354588886907ca209a0dcc0ef0bea0aec01280750136214c08d806d076205840b5867f0afa30bc4918d330b5e06e423741878cce17d415d802501de026c1d8806d00ea214c0b0816b0c6e046c18186910afa0c0461789cd12462dcc6ca85a10f962c4208dc5f50576009403680ef01360ec431b85e30236199c1818865144215f425989cd0c2a0f2c4fb86768237227c04d82bb02c218dc03688ad08de17d4012898b03ea178c3e580ef076208241588b830c1e08dc2d28b108137058415d86370cfe046c43d836b0136178c16a854d0aa2262445b409b8236227c15d85f5004a03bc03686370cfe21ec1ce840d02c20814406884d1092218442a864f124a0d846578cc5030e216404d823705660ac408181fb03de16242ce8a8311c6159a0f7c64f122e1554375818a81370a3c4e98b3d0b62184404d83ee830f0d84327855b09ea21e458582a70552078c0ed86d31c5e0ff43b4411b8cce03bc0b0806d0bea0aec01286370cfe21ec1ce811b040a2134430885514d6061c4328b391441061e3338361195e061c42c855b10f2002428681ef094e125400541ef80120b043468b371cc9061e424880d156a061c4c0873b0fee0e5c16085b1051e274c412868c830f2ad4424880d028e199c20682a9054e075c010841916d2003405286d303b216c41478824823717d415d802500ea0584426806d0cfe21ec42a85f505760094420819701de2184424880d024e216418983cb03de10ac57c40ef81de124c2fa82bb004a03bc11a80ef0cb601b431b888f16cd03be10782bb01de248c27a85f5004a05840b5855b030e046c46681df00ea0a3442940ef8bea0aec0128161030e046c036867f1a6629dc23782e5084e03040774235892608462528b10830f01b42fa82bb004a18dc33f818710f60e7403a85ca830f083c2fa82bb004a0b040c38ace841f196c0b0806d0bea0aec01288ad171e288423785a30b6606e62688b10830f0aec2fa802502c205ac32d806d0c6e06e451b8a2905da0eac257818707dd06e603f82351246077c216416180da17d415d80250c6e08fc0b083e1057a06e41078a2f073a247c588807510a62cbc5fb41b9857a05841f083eb0bea0aec0128637023622644de81b8841f17d415d8025047e0af41d8864f00da05841f0863714d6114c22b837f073a2c4423a892500ea0de442488530702206c1fa87f10ff61f744d0872b0f3a13cc1588b3b07f225240fc88be83732de434886931622179c269808282c30af412d85f50576009414181b9113e083c11f83b10c9e01d4548880d1092214c041867302c223fc3fe80db01921d0438e82a5163d06e612d8283041e08fc2fa82bb004a18dc33389bd10d22de434984d3057a0ec458881b90c2e16bc20541b9841e199c4de8a330c6e21a434984d506de0af42fa82bb004a2de42698b11047e247c141825b00ea06e4108838483730ec4198834b03721664491425b841e08fc2fa82bb004a18dc56a85a50b6216dc12d8667137a21a4519869309a61354588800b06de11ac689838284b70af444f82bb05062b542db85b10b4a15f411f820f0bea009431b83b112462c4432784750cca25ec12d87f10ffa020c3958bc50e3a058415382a903b633dc03a837910a622fc163428394d611ac2fa82bb004a28bc22b8abf047e01d4429899d17b5083e11f82bb00f629ac2358055041e248c208828308f615f414d8871121a13d41c2833103be1fa4294447b80f6209a141c2830b6a185a208c23f14d611ac15d80550bea0094229845700f6104414188710c2e24342be8385066201d40dc44118bea0aec012823f14d611ac1d8820f081734c449143b190c201fc495420f80f6083c413438194ae2182107c05514d617d415d802508a6115c0368637073a11ac11f857d0b5e16b45888665040a218442981b9066219dc1c287f106be0dbc3c08c8909662882102c5f5057601d401241b990c2214c1fa877d081d01b61c0806c82d7213403f88ee80db17d415d802500ea27840b585f50576009403a806d057a06e20f8c36109ea19fc0ef89bb15261c4c19e89a10f66144c159854303f207ec081884a837319fc42981a988b634ca0b5c5f50576009403a88ad08d22ae40dc82d480db17d415d802500ea01b415e8637178e2152036c40d0bea0aec0128075040a0af4491806d16aa2cbc04ac841123612446f4406d881a17d415d8025040a0af403a8849124619fc04a83f506f2075c03681f103d2193400682a7014a1c4c38d89a10f0226bc5bd83370822130c15880db1b5a1e2a036c67f0bea0aec012807506f2) (ReplayFast.packedGroup 6 0x33406a8b8102c10286050860c84cb1794132855088a7161c368440b8562204c72243e3889a131c27840b39b7e0582015c1cd1a8a02cc01543b9892e05821adc49502c10d1e312862f0caa155a173c5dd12e908fe11181bd113900c627e8546801319b441a88e10a1e0e5c463809d033a2564675803102c6227c698800882c725ec43781628013231c1cb819d013a25643f2866d0a1e33ac00487fd0ced002641a88e10e3a29f41548161017a0b8400489f30f86124425080710016388c11483b084430b14163822102660b9a0f8c0d1054902760368397033a0d1c20581f11456114426588d907c613c40d583b50bce184c04e875283e301b4205835b06de07c456288f883e30d6c1a3806d03e223641f18937052e257c1c085b707721ef438e823e8773156c1b084f50a8617241478612847f01b424c84a1047e24a21c0c1df13360a9a1adc34700da07c446c83e3072e06741ad871313420ac40fa85410c5228845ea894c86b726ec2db8ad083e301b41cb819d0bbe0d6c5f984cf139a07c4283838115b107c60368397033a0d6c5f98835081624dc2b188e10bea0dbc56288f90ab607c42758ac686b701b414b895f072e102c49b819d0cc6177c311863d06de2b1447c835b03b607e41538bab1a690d6e2ad84f50ac601b441a83b90e261c644cc89331ab20d6c2d282950af6193c114889e8773158c0368835054e26ec0f185a50af60854114889f0c9e0b1439787ab06b61bda1a3c06d118e114c1a3885f00fe0ee21a3c3e700da0e5c0ce84c908ce2a441a3445380da073c1dcc48d1251073e03688f9039e217c1dc806d11f212440b080d9039e217c241845306da291437c893688a71994266442d8922058214bc48f052d10ae5a9871b0e3226bc4cc81a90a510ff62f2860e8433086410e8986852f0ff40ce806d052e0e5a20cc96f135619041b5429780da0a5c67882990822185c47c83e311b2282c24d855b0832252a14bc4a3052e058220cc5a30726208a208c29913590a5e208865d093601b449480d9105610644a581df055a1ac438d88f9135e0f9c4e08937089a0a5a20cc0d90a0636e4156871b135e105c1988ab2882713dc2c3852486270bac189441180da2f82199c333130d102e03682be87fb0ff40368be287fb177c036849b12520ff41fa84a316d605821fec06d0cb6250c49b43e587ca0fe642e806d10bd0f964308275109220341e4873906190f264bb8b32877323c450f43b184fe07b4120439d918a01b44af8d3112950e5e01988c6871b0bd416743898802111c60141e187060e240f08cf887030f9c438437f899a06720d4c61d0a22104a0acc45500ae239c3208369035205644a343038fe6020a173c38d0e150b5606c8c6e82cb0cdc0b28c8c836306c40b042c18caa27b42b58b8c850702dc16b82cf02f6309a133c57d0b262d8a11ac06d1189080601988b50f762f3a073c0e702c106760ce8283125906760ce8963046a2584036895d04ce23f42af894f0402075c51a89d2840308d44b0806d12ba099c47e855f129e15742808ac104021e4459b819d12c6009c45982c10b5215cc40082a1115e0aec56988ca8583258411a806d12ba099c47e855d0abe253c2808027079223ea100c23512c201b44ae826711fa157c4a7855d0a022b0415e8027156e07a4100896f0ae2366c363426785aa25820cec9610cda067469982c108d224b41338862833b258411a806d12ba0b9c2af855d129e0af44ab82bb10c6232c0ce8895169d0b9e4b088fd057a2bd446589610fb20b5622f8d32846b2584141892d05aa0b9c22f84630892218c49d836b046a0c0c4b1837981fe12a40b0819119010c0e07f8d73055232ac068896100da2574474883d054e075c18182b50e4226a42c08cb10ada0a943c3894f0a0209f45d4430392c2009c03688e9107a07d40e185530aa21a7428387010be2093401b4235850624b44b082e708c6218c224893b01fe0b54036895d08be23f41ea88e9107a0d840ea8cbf0dc61c9c3fd871b0f5e07e40fd823512c60aa40688a530ce60cdc30d8784846b2584231886300da264418188a7046a0c4e59081608607258415d86e711950b9e6998960830b1cec3fb8cb103090b56141892d12c20af415d887b10c6232c49d80ff1aa6083a160c49b12c50a36173816085072c0c133c07f1abe2582046c183028627f404685b884b7066c046812284670d3c11980e1080a314a12cc267042506a632081a8847f39140b042379496142c3cb423585da19f42d58afe841f12740b042098c9e2f7a102c4a302c106de0db8160828709645004141941209ec303400183ca000406e406f85420b44169822302860504041881f04fe01bc12541ef8b6222ca0dcc401143906a602b895110ae0ee203bc72b13420ac401b80770c42095409a8659058905860b0887c830f0a845544161857a0aec420886700ea00cc44040f98dc2048a060c3e301f101b603685f505760094019818711020af443180cd02c2067402580c0830f01b415d818717d217d40128033057a1f640d4873912ee0a9c0eb8b5515d906a60b085f505760094019806d057a26dc431418782c217d415d802500da00cc5538963057a218c474883d0f5a25dc6558977135212d408d4161857a01b42fa82bb004a00cc0d487d8823719cc6c0860081df178415087ed0286))) (q (q (ReplayFast.packedGroup 6 0xaca03ec00f03a200941bc80e3058201f422f844908f901f6071800f03a201f416084b911810b06007849b03a1038e00781d10c722a6c1bc800f03a2009450f884701c6225c4ee82c1117a1e540be861c81c7003c0e88a1f108e12d436e80e309da22f2071c4b50e26003c0e8837902fa038a25ac00f03a2287c4238379134212d411c88bd080215042838c7e896b1844071c8b5004a0f5441688c10842198400781d1143e211c25484a5092631fc25a81911376141c1558b010fc2038c0eb879b0af6237c3b885c91105184600781d1143e211c012871b0f3a184430ec8b5161e12a2308cadd1342003c0e88a1f108e12a463f815b0a0e22f42008540858327b41bc800f03a20b045d08449117905f60dc89a302fa124c26c4379801e074450f884710f622f4699837908b513b60ad84a889af135c0ce44b9804a291c50f88470972038c5de889709da191225cc00f09260742058c4b901fe02c436e815a8c1b10fc236c17d09b10eee09e846c86cf286c21d400f877622d430688c1143e211c42788bd004a0ce421080d50c262f241dd88b50c1a2304012800f11920f5440b8a1f108e213c5e780d508420ce4458861115e239c43ba877f0ef6268438e875913320aac1bb81db06ce15f433e8bdd1c8a12aa1b3c35f06722bec291836709e61d242a9869d03ea36aa309c58f03be2d4c1554611910a0bb21ddc2bd145e0eec423460d947220b444d45f3833a230c2f445f195422322179c5b70bcd0236066808c828f051c17944b1828e2c6a0dfc147037d12be0a384ae85e3051c2584161828e0bc20a2c1470289057e0af816085db0bb40b041b5836a0582250c4a102c106960d28160834f069c0b0406b80d605820aec15d02c101c6038816081cb03940b041b3836605820d7c1af02c112a6254816085cb0b940b042dd85ba0582175c2eb02c1037e06f816080e701cc0b044a7894e0582255c4ab02c104fe09f816082a7054c0b0415582aa05820abc15702c104ee09d816082a305440b0413d827a0582183c67f060d136633f84d88bdb19fc2f945eb8cfe17c20cec68f033917a6349819c8bcf1a440ce45e38d2a0672267c4cf033917862f4819c8bbf17ac0ce42ff85fe0672180c30103390bf617e819c85f70bec0ce44d189a2067226ac4d50339172e2f6819c85f30be40ce45b78bce06722d7c5df0339168e2f1819c8b4318f40ce45898cca06722c3c663033915ae31f819c8aaf199c0ce4547888e277a045cbaf0115150631d880e8a27077c3bb40ef880a03ba286c3270d51114e32b845284030804013434386420d0a207c3f7081d13b63848026899b19ac4d344a38cd2128a14dc29b1121004614f8010896b01d43eb4495851e18420d0c06d034111be14d8734838719740e1441d80da37da1f2c2e910e50d360368df4859b16c45b142918b46286212bc2551a1508ce0368cf083cb0aec0e8c4cd1175071e5de849f15ad070e2d38e3482eb0d34119412780ea07644b287370e7226844bb83c90566386c15440ad88de193c4d0872b024e0acc05682c6824f0ac4569888882330364722898114aa0c840c2400d857a003204ac1c3038e0a4203bc2571371003603a8119001a01dc5e48d3310aa116c25a83e507ea274c5b5827d0129003603a807710c201b442e81e5001a2b4c44f400d83a2133403a83090232067403b8127004e199c0068a230a0a2da420e8a3e801b01d408c819d0cce01b442e807710c207942c9827503a213341848127004e2ad4006850516d20a7c0f48a490a662764200884d1b8a0dac1ea849502e9003603a8119033a199c036885d00ee21840f2859304ea07442668309024e009c0068b3705420b3431a86fb0a02117c42683d5092b157458941e580ea01dc0e884cd0612049c4e9827d167a12546f4400180ea1d0438e84ed05520a9c36a86ff004200020e8c07500ee21841f281e50e7226a40e8867683cb01d403b886110922034036885d09ee1ff438e807500da2174406884900ee218427b87f11342276c6278da90d4e1bfc1f2850f05520a9c06d81e50a17070c15844f7989e32cc6588a5b061901de03a8119033a01b432d84f7096a0af442e880d10920bbc28580770e4226844bb8737069213b2285cae51ce6058227bc49300ea0af408c819d094a1ab4588867b0a062f2c53544e991f201b447b44c9906a01b4418421189920672075c493042212a407544df87961382075c1610066067424d819700ea217c036885d17b21cfc3ce8b01109a03ac5354075806601d40ce446791c201b446e4457940e2dbc591444181ae03144c341cd819e06440a741bb88ce0f9c0dd8bec80570734206844100550e4e1c9890e80ef133426f8033033a01fc036863709d21cdc39c873f0e5625dc3ce8e450646019c1538349118a0764376869d0e020ac427b807703f6062c58082bd109a1914517845716e225ac4b4896714c113de27484cd0e7225dc4dd8e4502c2227c15e807f06120f9457182e519362672274c06d12ca231226fc8e100fe0af4424406980f609fc03481ed0495134e3d186a684a32b3415882510315133625a8928899700fc12242e185c2058225dc981030912d60198ac30339128e1148b5a893b123422c834f07ce38c455984990655125e3278bc489233144338447b89960672237c64f1cc511ae230868a88d3) (ReplayFast.packedGroup 6 0x12840b583cb1bd224142f044df89be0a7a214c09d135902be26f891f015e07421e6c429054d02be03f880d109212741fc858b02c6046442d80ae86070b841e6830301050026004895e89bf137c276c2bd12bd137e15e800887d306d41f4446d88f615ac2ab81bb08da17a225cc5a312e910a60ed81e319ce10a225bc5e117c512d62c385af037512761778860890b17842bd447d85c2227a238c557002111b61348301010502be1fa846d03b6078c2388713130226843fb896b196632c42c086a5130e1bbc0648103015d11c60f181db00ce1e1c51887f10ffa26843a0896b13b61a9c13c830c88db0fd42c582a70d2e2aec3898559067e14444d08781052a25ac326864b0c022d1c3a583651911118e2ab82ff05e50ed614c83b4884306dc17c82dd1b1d0a0e141812a86670b840af82d3076e01c41cc84ac85930b2453a869e8313062425e8a0c815b1c5c05680db11fd0a7e4a58421118201d43d44011853e0042069c0d50fa21f4c4f6898d13ca067c555841701a60764199445f85f2179a22ac1fd0bd111261db824a88570df40e644218576252a1fec5570bc60b442f485390b4105e62ab85e30bce15ac0bc413b93d604ec04143b58b4618546ca83ed07690fae0d98082879b155c18083cc8607155c17f8302879b0b8409d82d28783161c2f443b58b42168c0fe810f06590b061e682c0874f133c142439188f617a21bfc8c51296157c47c43798a02168445985c50bc2161c1aec54d03760daa196c5a30bcd0c0e11182d08513102408f832c84c736740f0c2a1027a0b4a0e9c09d0c1d06ee23d856b033906b623d856b096d02760f0829700da257c0dd834d12960ed446c85710ae610742be809d03be06b434b88f90ab6074a0f0c29700da257c0dd834d12960c1420e41bb852e01b44af848d125210b42be87ea835b0a5c036895f0afa17d41f381e1069a12742408485090e06ec494816707f226d4634889f126e11341f18a41035a06f417a829d0c2a098c16c8631023e0e620f0c29700da257c1f3857d0bea0784243848d078206ec494816707f226d4634889f126e244422683e3035a06f418b8d8d1579078603683b511b215c40f0422f8b42179a0fec2fd05f6020a0f0c3e71421074e2d0819d0bce13ac0bf8abc8133043c1bf85a1013105be5888a9c821f168431485890b0e0266195854c800f001c33d809905120ff204cc099000e0ba416f806d021e08bc1488914821f026424984a51416005204cc00705d601b404c8a2511a2075c198892901b207f204cc00700da0bac1748099052e17d4087864106d205bc22a83f9129624a40c880cd152e077c5968b2313ca1c6c1f980430dbe1e5c4d7811d082e03d41988939070a12cc26f416f96ae1abc257411197620e12087c007021e0baa003c099000e0da41bc806d03420e2c1dc400786f2001c1dc86410342043a086c50903a5001e08683790902120c0d0809914ee080c00384430772043e036838a800f0a64003810f02de020a087c07b05720442003c29907222d5c22a8006821b0de432f8481090619f41c881a1013229dc14b806d0aa21794305860903c20ae42388939000f043c003810d06ba0c0a1c5c929165e24da1bcc3a706f202645f2838b00250e9e04c8be5071600521bcc09906f22f94005838b87c216cc56f437980da1f0a16ac1b908da268a160c59b00ca0cd41d34099813201b4505891481430a5c5f585ad11721774050409985820b541c8806d11d60a5c4a5892905320de456f83b907de0364578826701321dfc174824b0e3a2dfa1bcc06d12520ce41bc82b902cd0de62da81df0afa10ac15542d58bea13a2160ca0b0bea13a4036892900da23ac4a5806d11b216cc1608bbf0756185a160c4ab04cf25b43bf871d05a9089600788c681c7168c2a84081880211142b5847b0a8e204203ec30100da0bfc04183eb053611bc51485a30afa16b44a581df09ea01541f582bf13761c644cc852906621fcc1c5845506dd013e25980f51271009654680a0801f003c02788ac801f0af442380e31182089403e88c9009e003c0e88025010219120c3c57d0b26274c2984081804e061c1338080844b02f407188c100fa232401282a913021fdc112802704ce2a82112c04f0c8908060fd8a2c830f18946018201041d038e02780e31a65044e1c3838300aa044a071c02500fa23242c5864901c61fc44f68b8481c701f42f8401185c20894008813f05ad013e00781d10892118c45e884701fe009400781d108b6117c45a83d500fa23242318847089222f440b804f030e038c460858b10f225c439287270ee22b743ce8607024209ec0c48dce81c7003c0e8844908be0dac07186390a02154c0fa854d0b92061c012845b116a0f5416085ff13f21f420c3c0e30c72003c0e8844908be0dac45a8421118224840fa81870e460ad20c3c0e3001e0744224845f06d621ac45a84211182140456087c1166e0b0403e88c90fee25ec44b8aa10aae061a027c2b301c60b0431c8025001e074422d845f116a0f54224836b0e421c944d4877104a610844608501009e15342e4826f0c05013e071800f03a2112422f836b10d6140456087c1058218e403e88c911aa013c4bd84cd112d0b0603e88c9004a162c48c88c081c7003c0e8845b089222f4012845f116a157423188471162205c07f81d50e4e)) (q (ReplayFast.packedGroup 6 0x1b6c08382b28153132423383f9118a0a3c05484e900ae02ac2c2859702361fc43fe89a10e3a0a9c0eb86c90425046e2648467079a32cc38989810e8a268439d8101861a094418740ab8d2e19dc0eb87f10a96084a054c3391ce2394460680a90b0a165c2cf87c7152502a633b8c0f0fee186458a4079844a002414f80790ab202ac05481d1150e217c40688490b160d6c253867716221fc43fe85070bc226843a0871d128236a423282a7055207d451e878681532034424858b0cee1ff438e80670e8236a405440ab853e01e42ac855f044a00242c580ab0cee1ff415e88e1106a29f2055c58b0156074415e88e1106a23e42358101113e0e9c38b41018b42155c253835b11b205342f0830109ad02ae2c586770ffa1d0438e8da900ce0af447088350153116c1534079853e089403c858b0cee1fdc3d58ce10ffa1fc44d08acd14f901e614f82250012162c34b81d708f210340548849101a0ff444f887508e201e442687b90ffa1d046d484650f0e02943e28071124d01e61ea858b0d2e076c589827104f2040423f87f10ffa1fe44d087410e3a1dc46278465055217fc36280790e061e1c51e87cd015600dc2ed856909ea0cd4248864d0e8902a6112829f001211e408d858b0d2e076c0f1840d06a2227c4bd87f11342125c56680a886a3039c14f82250012162c34b81d708e20af447088f900ae19dc3f887fd13421d046d4846d014a1f0c038835082370a7c2c5869703b6078c206811b113e25ec3f8849701520af441a411b801211c415e883511c20f5414f858b0d2e075c589826b04f204043f887fd13421d0438e846505521e1c51e80a503ea1f0c0268212820309c42c586851962046c673874514b61e1c0c58101140511fe3d887ab0e821fdc62786851962296a23cc58b03a219dc3fc8771154a1fdc3d58ce10ffa1c743a087f113421a5c033846d959a116e3c38464889f19f41dc8233118910d62d0832c802f0bb433e83b9002d10862f084a287fb1a5c1d3c1e303b602a6327897b0fe21ff438e82a90da602a470e422f835e0c0a0ddc5cb045d00e606584168013002401c899103760c540de82eb05720bbc15d842e84770ff41d382848377002401c8991093608ec15c82ef05760a5c1f48391037508ee01c8009132210840de82f90ad6123c11d442185720bbc15d849b07d324dc63489288477127c11d43918cfa338c2b885c286cf20ec67185c28477211456b41c799c62b5a01cc039036a00220dec56b072105ae145816a836b0aec4af40398476002415d83e9085e0a7c00481b5057600e411d83e9086a227c066883511c215ac2f485890b0e23641b388f9038e06f456d8445013624a21b3c42106cd071e00481b5057600e411d83e9086a227c3278b2113021fdc2f185b7038d10d62ab85e90ad610be07e893688430a6421443e980120aec11d842f07d10ff62ab82dd084217a431383fc885f002401c81b5057615ac2f483df8b12161c1dfc4a111b100e614f800905760be40fe823b0072095e1df8936842f0b14163821704ae04bc5b643bf81fa0f7a01cc89f0576193c4708039019a2c84389898113421cac3fb82b1058a19d41df87df039209542c282208073021401c88f9041e0f6e08a864f106a2384494816706722a5c6338c3113ea1c4c38d898101f61c8439589af0fee0ac41628bb3077e095453041b5853e002411d82bb08f60f6c0da43e9926e0f7e634820f12510f6e43b8936850b06dc16e831c836b11ec004823b036a0aec49b84cf050a03f40b5436799d626d21a1c6290a9d071e6758674836b00240da829f047621dc23d81c6836b002417c889f047611ec259829f038e0aec470883512e203fc39087270ee62b2c21783fb12ee06d4153858b16b908ee0048211857638020e3c2bb126d06d632789a90ce9064e326864b068505ae0db828d063905362d085870bc2179a040c0f501fe020449b40af8932123446c85870bc206ea01cc47b0ad606dc2268a4109e207f41ef842d0bd2007e2c388d88013002424d801e8013137c00f8225001221ec01c400989be007c112829f00ea002424e8849101a0fe442a802708b631542c588ad109a13d42ac83610d2e076c107818514fa26043d587b70ffa0aa4244853f1966299200fc01f015e08940e8807f05de0af414b88c513220a7c0a681bb17c6291c2f0414d815e08940e8807f05de0af400f8297118a24dc41a88e104ea0a7c2c781df13761c4c38c89a10e1a25ac11d823d040a018c02f82b1056609540e48103153101062d08991096e179a00fc0af044a0a7c0e8807f05de0af414b88c51322081406c8e450e261ecc00f847b08a206ec2e48be3103a178407a84f50ab20d9a00fc07f05de081415e8e450e26268441a88e1052e231449b816b1c8a1c4c1fa84f5052a2dd44d0896b13021cec0c9801f0d5611e46a8401f9c8a1c4c1fa84f5052a2dd44d0896b01b21be44c0873b0e321dc44cc871b135e1bcc3c081930d561ad4353876d0d8201042bf858d140a11fc0a6801f082901062ac84f507ea14942918787067e040c1ed843500820ad20b5c2bd132216840b584b7033905ae2d08991042212dc49e82b103ea153c28381c682c7168c30a40af844a0a7c05784df03a201fc24e83f90b16217c227880d109211ec0b18119113e155c23681bb036a0fa42e484f1085a) (ReplayFast.packedGroup 6 0x58c0da41798ab213d4155871b0e322cc44d789990ffe2ecc5da8bad0ec1058e42282bb1be105564af806d12b504ee0d383ea80f3155c22f402380460a7c00b82bb00f1008e00b82bb0046005c00389910276227c17c82df029a0d9a09dc155053e077c047885f019a0ab438989a10012238441a81631252274449b8023002e001c09d814d122904ee14f88c50b1e008c00b81fd0566021407a813b03720dfa0b1cb9b0e361e744d786f315ba1c4c4d081df13a203340c88267039a2c947288e7103062ecc02f807d0b7207dc34e4155802e19b415d83c5002e0aec047885f05d6008c003848b053e23142c7899103be103406a81310e322cc44cc893715ee23e41c889068277077c153899713061c4c39789a1042e0ac2071c29905f2155c16e8159063a189c3f781b305a205e409d822b14a1031e06780c716f9008e14f81df011e005c004802302aa038c11a8d3d0f621eac38e87f7194e36bc43040e383be13d44af885f054e16641c08191019a1c6c38c89810de626bc4cc87f7029e038c294867500c60194206819282ab077c0aa86b9118905560ef806d0532257c2cc82a713021fdc4bd889f05f20b740ac831d02aa1fba0acc55705f20b74231831d0bd205cc1f540e382ce270c4944023811e005c004829f01c6058c0ac81df09ea17d4274846707f2156c01189bb086e1c4c02381d1934204e20b1c29f0012005c04780e303be0bac0ac80f38bea01b40d084e90262059c079892881c7038c0acca47118904c60b382aa81c7077c2fa806d07f2038c0d082eb062627443898937134215ac06f8265131e151a071c5f507f21324233806d1322077c27a816712520aac389871b166226844d789370ffe2ecc2b580df04ca06742f485c905f207f415882b3113e02140fd80fb08a6281206fc99105f60bca04fc67d077208ca047c2b9002f005c112407d8d7a1e2c02484c5011e138201ac96b0cf1005e01a801700120a7c03a81df00fa0fe413a8985106501f601a801700120a7c03e80df04ea163c5dc84ec80fb077c0cb82a713021cec57580e303a20af44c888c5034212c403e85a3086a0b2c1808291139a124c702407d918a06840ef82bd054e1c644cc87130f661e044d08835132213d403e84e906da156c6a48d590582104c2be89150b5e027c311856b0af624dc1658d350bc607e42598a4f1651027e2f3819d06020acc59c80f519bd01f627a82bd00ae118404f807d06de0e1c57483310a5215f424988d9084616bc30785e3050e27341f88aee81c7038c15e8267165e23e449b8159118a03c613a8c7881c703640ef8197148e0a9c462823508ce1324389871b1302099c59789a10de61cec27489370296053c031805f013e227c18582b1025e04c413684d2813f15ac4c8807d08c609942f440538b722c1a01ac225002e0a7c03a8035056e0fe201ac29f002e00d400482510952089403689bb0e262684158871913321e042fa84c908ce077c4c881d100a6027c0fd81f902c624dc2b580e301e1099626884d5046611bc041416393761c4c4d082b313021cec1fa896b020629b4350869d162e062c18540f189ea01b44c885e7033a12cc0bf89cd0c1e15f4119852509a214f4644893681c716bc6f8409f83a201b42d085a3086a05640ce829b126e12cc0bf808319120d7c132405380da17d42748b990b42168c21a896f033a02ac0bf82b30562273407a81f502c6365407183ef013e03c40294251844a005c46282b7053d08c62ab813d0c6a0b4c16b82ff0af208c201ac29f002e00d406fc23500f334c44af4035802e0a7c0ef8e110449005e0048079044a00d400b88c50b6a12e414782351322132406f82e3113e02240e8891501d716bc3074089832e391406c87130e3626044d086f30e760ac40a5814f061607ec097808912e5037e51b88c4806b08940048079053e037c12882e3113e065c72581d101d60af44708915032e280c01a8bd90e7225dc1538d6103ea158c13881fb0b42141c2f0854e84e32f6439c89770552035c06281db0d3a1c043c3873d0ee21cdc3958513006e0b0c2ac8133025e2a245528a8484a3089400480df00f20a7c12880eb03a201fc42f8b0d165e2134517891e84a3089400480df00f2264473981d1057a24c2124c56b126d069658088f881bf01e40d282ed1322037a0d2c079034a0af46f841af8ad601c40f68249049615dc13f84d50339069617685ab020105be1cd811b85420eea080c9910cf903962d0840709a20da422140df99c619f42d583b902dd02ae07280df0f85005e4c88016815306bc0d2808280f3089403a807909da2182053c3390efe1ec42078a890f0e1ac406d852680f30894004829f00f2119c05480ab014e16142cb851d054e1c4c4c089a10e761fdc65987450201029e0538676815702a40558235118a0a3c08d80a78fe21ff44d087410e3a0a9c15481e303b6029a08dc5970b0a13242338cb30236094463e8d7f03b61102128c73917b1046e52b889f1966165c2c2857d0992119c23882e10236075c2cf824b014a01c43e1411b99661d146bf87390e420402055c69703c6076c33b87f10ffa26843a0871d0552029e5ec84c908ce1b4c05382b28153132423380a90156147415389810fee19cc30d89ca815719dc3f887fd0fee26843a0871d0ef2313c153806718f6076c28f86a315fa)))) (q (q (q (ReplayFast.packedGroup 6 0x173c01c833907aa241406a82a913ea1c7405340398012257c03b88c500660894029885f007224a2036c08304460b3a01cc0090b9e0a7c2ac883511c2008c14580d502f2075c0f181db0072227c04d819100da2e8c20b8bb3149a032c3de87b30d6e1ca43e8808c80db156427a87750efe1de43d986b70f321514036409b91be37c201cc0090b9e0a7c2ac84f50caa01844018807131a1bd43b7803880ef008c0048033044a0ba4029828b053e16d404d80f303ae092c1db8076813700240198225004616d41748ad507c201de476867c80a701dc004402d857623e2013c913125e141c13485ea8047025c016809b12be126c02988f9004600242fa837f106a2384019822504220a7c01183d5001227140ef858f054e260c4cb87130e361c643cc87d5100a268456e89991546094c0b2852b0a4a297c19e84f9004e1a7204dc00900660894494805311f2008c14f81df0d661ec438e82b90261025e04d800880a7002404d802d00a6257c24d809f053e077c0048117012e27440be8936822f008c523829e822b0a7c27a80090b9e195439587b313da0e8c1638b090d120fdc09783630e9a130205fc191019e1b743ba87950246105c68c8a4a80a7008c14f809f03be24a406c82ad0e32266469e87131342002401982250422014c6348937089a102c40c82b280a724a402980be813f00b404f4111893606d204fc0090066089415d895f040a0024019822505760e5404b8009013e044404dc033013502fe06a829f03be0024011858f0556184c389871b0e320c844d089ed15ba26bc4cc8771159a02fa088c929022a059c41a88e10046002414f81df0b1e04c4389871b0e3226844f68add135e26643b880bf9766149412d8143137e186452f409f812e0024019805301370aec1124053853e008c2ac8009022a077c1b8858f11c220d44948167026231a4389871b0e32260449b89a113da2b744d7879d13321dc41b487ff035214a419883410136014c04f860307961374088409b813602fc2fd8686817f2ecc30184e70ba617340cd8820813f1724364892e80a712f413782770bfa2c740298a81043615ba04dc5fd0d0d025e004803314e501de0198a1e809f27b44d085bb05660d1c027405f8d4a261c37781371631009e6d580f7006e04845b640238012009c11a8155001200cc1ee805f00d20b7c44f8959052e008c264846700ee0fe4066831303221c4c38d872b0de60df40a74077801200cc15c83dc80bf055411a829f12b20a5c011800900660f7400380d903be119c15587130e36268437982b907f20734738805f027101a64ac81a1125101260f289288047008c1ce402d8012009e182829e804708d4004803307ba231414f81df0992119c17580070572068427a83f91252059c09887130e361c644d789990ffe2ecc01182eb0cc2027a011c72b13420a7c0ef8009113e195415982c70ace0c440ff8bf51239007e2c4801e802f15ac2c484d10bd100260138077012e008c00b8009053e033437280cd032208d423384c912b20aa4389871b13022b7437987f702b6052c49b812d0ad600b444f855705f22444538829308c60b4c2f481730542134404187c3083a01a2016c0cd0322053c0a5864f017e26d409983a50afa161425c87450d4a13d435e802d0d96026c5928e71010e0122075c151059d037e3b182b280ef008c00b828d012e0a7c013866d01be17d42c580eb00ee227c2388117034e06cc18d80830606088c31382a1059e01e40a885df063209042e081ed071d045e01184710aae005c146828b0576045c169830305a204f409f806b04521f0c46c87f500d1045e00b8023051611c414680270cda0a843e1807103da092c1208ac904522f4a03bc29f004e00242c5897b0ffa1c7415381db195622343fd879d0ff21dc43f884970e5626843278017004603ac56681170302069c0d98083049a1a741848bf50d8a0f6408e809300ee0b2208ec5590b42172c10183430375045e14f80270b16005c01180eb051a2272075c28d05f207f418b889f00d625ec2aa87fd025a1c74582815e81bf008c00b828d012e0a7c0138009046a23145df80df113e03ac44e8181034e06cc04185b70bc612cc41c40eb977e037c44f81fd062e021403587c909d20f6c1ad84a711b2107407541018b6e183a06fc2f9051a056444e862703660c0a04bc211002d023e07a8117120501b608e88a30ec5009e013806d0046005c4c882e9057624c2013c02700db06d400b404387e6013a013c08f0046005c0b18009053e009c5c482bb0516168467b82e91322238441a885f07d2010c0eb81db00da05342f484d1127a112446c406d9ce206440fe8a07010a03dc7228b35164a1c6c35d89af12da0122021ce7118d2064447082ab13ca1c6c36f8797135e048c08e818312da105c3ff8bb3008601f407a88f906621d141b480e50ac60e141d588d8804f0ba404b8991125201b401381010b7e16ac0df84ae812f025c06f41bf890217ca04bc5f5051633dc174899103ee075c0f1822b063a0aec42f83e90ad6179c2f4853902e6090404b81be84573914389871b134226bc5378d71037107de4c882ab0e3226645d28d0481bf0a2c1748235118a0fe42da83e507d2037c079847306da075c5ab824b076e12ba06fc0df132211bc132845483732b840fe419387721f8a0b1c0170046) (ReplayFast.packedGroup 6 0x14c400440c78a6a0022061c5370011025e00885608127141400440698a060022030c5b10011014e2d68008809f0d2c0044039869e0022016c0090a0214cc1aa8378804f0be411d402391560022008c50f00130024011805300be00444678027094a124c42280150016030a013c011009e119a008c011004e025c004805f042200b4011800900be031c174805300d2173c06589370072227c04980d511f100e601c80cd00122d8403040cb80120044058803881270dc4008803903220a7c011800900be0ba402980690ab2173c14588350066109c06587130e321ecc4f687711612067c1b1874b1512024c25e80fb0ca61b0a065c039019a008c06740c78012017c01c80c712bd00b604b800900be0844004801100be032c4af803901d6227c0c880cd13ba0aa449b87130e3605f44d0872b13da2b7401682b10e3e2a5467e81c908ad03ae04b800900be084400480110072033407589e7126d03ae008800900be032c4af817d005a0356008800900be008c488805300d200e4066819105162c043d0871d019f0aac0eb88df1229032e004805f0072031e5b287fd0e3a2c8410840398012017c0298039119e119c254804e8187004c18f404f853e0024472875f0c92162c3f8866e8073013c2548038814f01ac125404f836a0024011804f014e030c11a88c5099202fc5df828d01661694114824700d6055c1c640c38012375414f40a78046013c00480a7046a231426480bf120202ca053c04f0576029a05fc359113d029e10880110012029c11c8936814f20d40088009053e0d6c36682d511f1027e14681a703660a0417a8083044603ac123403980a6008c422803880b70ee40e34053881a013e01380118022013c024401180a6002401982250576029c33680090066089404f8023051a0a2c0b5805b113e0bd417b801100d602fc250809d0b8208a41d8811b0f8502fe03582470452128421688d880b7217c0048033044a027c0db802301aa029c14f82a918d21c4c38c8981126e268439589990fee0ac454a881503ea0854462805b083a073c1f383e280b70024019822500460a34145829f0822090c12388f9039e075c0398b9900b5029e0048033044a0aec04f820512bd027e0048bef013e00240198225014e0aec011895f091e24f2053c0090066089415d80090066089441d895e813f227c14f80a701b20aa44da87130b0a165c3958497013d029e0048655053e00cc112849d019e2a5c389871b0e3226843958bc5135e26640da8297118a27042058a95159a09540e480bf014e27ec0f183410df902fe14f858d0afe027e00486550046102c54a8255013d029e14f8afb0229024e0118009053e13d42e785450125027e0e4822081372684573808d92e224da03bc1030209017e0198224809f013c02f82bd072e002202fc2b9009f0024019804f02220892027c04f044900460088a5d0cd619a403988d8809f013c004829f102a1ff438e82bb10be2c84107404f846a00241cb82b9118a008c147805f046a10a4264846709d2013c0118499091a107417388d880b7235c46c404f90be0024011828f0c920a7c20684f50ab601dc027820f16420334389871b0e32268439582950de626646ac808d113e267c6c7823f03020b3c547812d00b5023615982b1011a0b1a027c29f0ab613d4004864900460a34488804f019a227c3898719078626843958999138e0ac41638d59011b03dc0fc813302e101de14f855b09ea002432480ff06c232fc69681f912e225e439287130f4e1dbc44685430baa2d0a02fc8c5046a0a5c4af404f96420a32021cb570c1a10e2013c0970012009c3248053053e013c2c5866f0fe21fec4f6879d134a24a442f858b0cde1fec3ce8c070fee1de406187f90ee21eac3f889a1106a23840b387ff1766010c0a1870e809f014c42f8929106a2384013829f02ce017c19c804e80bf009c494829f00a6217c7388009004620d447083590c921d740b38a17082e16142cb87750efe1c740b6813103b6145c5e8805e809f0a7c73880090c92013c29085190cde361c3f887fd0fee1c8436f879710060c440b6877906ea1e1c0cd85d70d4d013e0048649053e2a7c4f285850a2a1c8440185d7053e39c40048649067e013c0ed85210cde1fc414a83111725013e32486bf13ca1e5c4018bc10bf1010e0218a17082e147453440438a3e146c54f4027801200cc11282bb004d00e62558192804f0024019822500a6238441a892912be217c01c8007118a009c004829f18d203541ea855f0672008c5788c090eea1dfc3bd8779008e26844f6816d0eb21dc43cc814106ee17dc341402791f200240198225000e2314494805310be20d4470829f01aa31a449b8369004e02fc738804303b601dc3ff804f0b9a031a03bc1910efe1de435b879910a2048c0ca80f71bf5013e00489ed01aa190a021c19101aa0aac4f2871b0dbe1e5c4d7885109c6010c5d1402780a6217c49480090066089400388c518d224dc0278027113d013e029885f125220d4004829f11c231a449b83690c82035432a804f12161b7438987750fa213cc0988bb30d020a7c0ed80d50ffe002432a8e7103122aac20b87870a3e261c12d85cd0ca2087c367402792a2001c01182e905160024330809b03da081c3e1802703c100e6494805310be257c41a88e100120a7c03b88c50ab2)) (q (ReplayFast.packedGroup 6 0x39404d895101721f0a001c3710002001c011892911c220d40ef825b023e0054463805b054e019c19181d7050207640da8959000615f438387bf12ca025c39b873d13421dc41588143006d016e389898113421cec02d896512b102a60da8a7903b5026e32084070441001e1cb82b9013623e40008023072e001c4ac892910be1dac03fcdf1022e01fa04dc0a9000224a40ef83710136227c32a810d126e19041b4890a821b19541fa8ba11016200c40487330dea1dcc54a81ff1c2a08741b2874f0261026e1cb80230136084400083e88137077c08f864112a202b404d87c28153096c011407f8002077c0ed83af0325008e4af8079118e0004494839711c220d408680011252257c03c88c71036036c06c80bd1ca20e5c000892900fe217c4af88e1106a008c13680a901e6227c52b87170fe207ac4d0850a821b0f243908739021a016c4ac410d903606646278ca7146a36a43fb81d90d8a1de453d405b8d92016a079c2e101e6121c0af807100d60e6418140f383c612b203cc95f000224a45958e0080b716840ef85a30a9d005601781c90046001c2d082eb043e016c1dc82f900f2098c1958015038e0ca410381ba809f013c06140eb8e8e040a011c5a10b96008a04dc2a1044101b60d981a705ea01b2046c12f0766092a016c43f0172171a000c02d057a026c079800102821684046802f03be06fc0da81db044208cc0b282a101d503ce24980008137026c1cb40eb8bc215ec0ef81cf04bd023612d80008047080c0f04001800202344af8023113e03ac4ac809b15a6231a075c0eb0059008e000808d004503ae0ba85a1005a077c2d182870a9a153c087836b08961004388810d04be0a8c0708b5f084a13440fb8ad701d615ea011c0f30aae16840ef8123004605c42f08111166e18d41cc82a102ca0e3c2e280ce81e7155c2d085a30047077c2a6802d02ea048c4b7818706d5002607982f0800306744af802312b204f444f809b118e249441a840d03be002400087fd12f504f6046813c833b077c136819c827b16840ef812304da08d449a813d099a0ca20c3c5650e21026e15c802c811b026c4728649064e0c943af84910e2615f415381d7036900b601680338576003a016c8e1006600b44af886d011a072412a85a103be06d40e7883b0466097c0c341bf83be048c2018b370282073a0c3c02f03be124c2428012815f0a8411840338136126c04d885f006600bc0ef8469015e075c11982af0e2608e449b837b0e2225fc150889e815f06d4046c493028100b6470866d005a061c04d81d710be0a9c38980af13420232007c00d001d00b615f81ef030e026c0df83b5005907be0c381df033b123409e4187857e026c0c381d710be16840ef826d054e26043fb820913a2329c49b8959050e168c0f7801f09a20672104c26d03ae16840ef8233080a0d6c0f7895904122f7c44f86471cc907be0ef82870b46099c012418790be026c0ef81bf11f2061c0da81150afa03cc00f81ef0b42033469189b512b2227c17c832c83df06fc47c88350b42077c2068123036a0454079801f03de25640b885c507aa10642a6856307362cdc1b580a5025a109c150889f0412193c41781d903ba1fdc3fd827d12fa1bdc3ce847707fd07be1ad8266830f07bc4ac81bf11f2217c0ef8009027a348c1ad409b8136017a0b8c1df036a04542b880f30b8904f608a819b02c9026e15c895f0136075c484409b8c92217c04d8b2113021fdc4e781b48137061c0df88f910be20d432481df081a0a444ac859317be2a840ec81dd0fe21ff43fd8123036a1c743ce8115195603cc2e285630ae209f420c8295065205c404d889f027a0a8416e853a82e30f5411c847702e10a460ef835b03ed061e4af826d10be061c59089810fee2a842be8246830f08d40cd835b02c900260c38008814302840044289865e0022056c2890011004600880ac804b0094004425d84ba0022143c39300110a066dc80088387070c004400180220002006c00d001107be0f7800882eb05d400440ef81de002213ec0110a190306060800884f30e240044271927e0022136c9d3001109a6507800884cf0d34004426593ae002212dc9570011095642180088147028c004425380220b6a128c2cd0011091e46a800883e707cc0044241967a002211fc9e3001108ee6018008846b251400442339bde0022115cb69001108a6443800884472d4400442219126002210fcc9b001100be017800884371e2400441f7955a00220fac8a1001107ae008869882930524004411f823e00220f4c3d300110796559800883c7246c00441e192a600220efc5010011076e47a8008839f20fc00441c9917200220e3c921001106fe41b80088377255400441b5916600220d4c4950011068626d8008833709f40044195968200220c9ce39001106265aa8008830738ec004417d99da00220bcca3b001105ce557800882db106c004416b94c600220b2cdc50011058e3a8800882b7350c004415983d600220abcd21001105566a78008829f2ac4004414d949200220a0ccf3001104de53b80088263004427f412f96ee0022096c8010011048e56080088243289c004411d8b52002208bc5a7001104562998008822307a4004410586a60022081c011068903fe2de800881e70d5400440eb8a5a002206ac3570011033e29780088197) (ReplayFast.packedGroup 6 0x11cc64b83e880870a34538828b04da092c037807105120ca406340179c02010c4ac802f000a014c33e829915be183c18a83ab0b5e245446c801707d1010e15c8042801315ac521842509020022021c00112b2217c00788f9000a23841b68043019a0644590804b140e2c8c389871b126e03d402289a10f3a15ac0dc8299002e099c3078adf0b5e0f2c46c84e1075212cc0aa84428087257c00289590056003c0718043113d013e13381650185010e327885f11f22d1401cc0010c9e238415381dd0ce61fc43fd89a10f3a019409c402b851a00e402a40059bfe000400788f9000a00ac42f806b081a059c021876b0aba173c47088351be2158c0698b61009d010e000800f11f20f542ae85cf106a1034184804303222f0c52587db01f21e5402389a101f6018a021c00f1be20a2c13682710766088a015c005001e01ac01582b9000203644ac840d06da11cc42f8a9707162cb438d83f3135e058c021406d813e0a3444e828b04da029c17a406b8572383c002406587ae3012031ce4f04f5015600788c5053200da028c09303ce032a002c2b90009013e00085cf07aa328c30285d10b2a09dc52c40058002013c0078055106a238442f88f9125203340c880510f76352c00280010aba0f542e78191019a0aa45038b230e261c6c38c80fb008e27b43ce8771033e25a454585d10b050016000800f11f21eec49b828b04da245458088df04e21e5444f841f00090146000800f06da23140298299092612940288617083e0fbc03d8a070096136407a8dc280ab2e2c027c04f125100de13680371189013e15c804f00aa00042e7800f12be23e432483d50aba0194146806280cb164c4f7406391c220d405f826d0516016c18e82f5016601ac0a4405b84da04ec03681511695013e027805592be02d442f404f918a257c253835b121223640eb81888073000414c800f051a01840ca826d04960354121806b007e00ec109400f85760ae4007402b805e0bac227400f8002003c015804105be227c1028255007224a414b895911c220d417780cd055203f43898719130224dc4d0872b13da164438684fb009e0ac45fa85cf0caa07ec0fc868906fa0b1c09984c10f1a1e2c3c786a10e8a18b40ee85950759013e007802f089a11ec0de8a4103f900e624d800e805700ac42f83e9001e0154003802b04aa0dc4213892910be064406682a918fa281c38d8797165a2c9407d86f3135e013a015c00f00aa001c42f8063007200bc20082790ad624540bc802b0259015602a805b1252059c0008c7d165a200c30d8b84800f0bac003405b918a01540078053026e095441d82eb106a238442f8929113e0c4c389871b0e561bcc21540558072003c1348051118a0154000893710be02c4059405584d200e42238493094a0cac089405180a61294067849300b5003e15d895f0572003a00ec70501d60ef2007c00f10be004e5958928801f0004032836f00fa007424c8459091a00e4007822903060e0c02a805109d607f459b85e3047603b4009857102b501f6000801d00ca0dbc324867308b208a40c18051166e08ec05e89b280cb007404b8459093212340d6847b0ad6290419581fd0781007615d82b9001e007442f806391a624da00ec01d12bd013e1fb81cd082e018c032807d0e86040a00ec001001e013c67b88e110be24a40c882a9139231f4592871b0e42007437981cd010e04e2027c279017a02344628097009e26cc653404f800215ac007826d009e05340cd82f10c5213442f9409784f202f45ac408d84f202f4223800f05322d642b5808d002e134417e8c950a8d023647982f0801f0aec007408b973e0002007c2b9001d020e01c846101ce05f40f287e7196a08fa03cc29d0202020a007ce0f001d01b616e806c801f003c494404f84da03fc027405b8c4618a43188069073d003e4af800f007202cc02d81e512b1016e0598069029a075c51a400f84da0534120819b0c4618a4318835b073d0006000800f05760002020c02f011619f2016c6e90345008e08281ed0229000e08281ed018500060018001005a127c0178041091e050446c867d036a178408881c304c2096a000c02d0006008c4ac8079118e0004494895f011a000c02d83bf005a01e4463895f0006008c4ac8001125220d44708011113e016c04b8e1103ba049a04bc02d0146108202dc95f000600b40118079118e0004494895900b6023641a811880b7000c216402d872e0ae4001805b093e00040ef802d0326022e2478140805b217c001805b005e00040ef83e90c8225441b4844d015a00b431a407f81ea022a02dc07f12be016c324839712be0ae4000892910be02342c98c770ce10236051824680ff257c32480011252000c3ae842c80b7000c1cb895900b60a64060800103be02740c9405b92b20a6400184288047077c2d1802307ce06840fa8098806f018404640238046077c2d1821b021d008e2d081df0b460d7200ac2e5000f087c6f840038046000c0508959000224a412d8015000e03c44634007806e008c0008929002a096c06c80a90282001c44f80011252036441a8e4507162cb463e8713002e186c390872b03fa0ac40428216806f008c0008929002a03640548141000e16840ef84cd046606ec19883c7082d0056001807f0045000e0018001125203640038023015205041c581df023e))) (q (q (ReplayFast.packedGroup 6 0x17c004845d004a1014107823b030a0db447c89810f6e00840d6855d054e025449b4025801a002424680330146117401580170f8607041078021800a00cc463895f11c220d40c280191302035c06281eb054d005e002800d00121234019895904ce017c22e801702ae05942d7820d03a5006e004849a802f0034004848d08ba06240fb8165184100260068001000a00cc4638009032e005c00d827503d220cc39f879d0349002601980090729006e00280330012257c46384a911c220d4000819717b2358439c81f912ee0a9c1548021018a07aa00bc005006600244af805f12b2014c48a84a500d216bc0124009801a001400b88c7106a238400480bd01ce006625d82a880130014000800d118e238441a80170cda10340f4836d11f215741ea801b005a002400c402d8b2609d4589401b80020d842ae8bbb07aa32bc662802d0fe21ff43fb87810f661d0438e87571b520aa41538c9d0d8a38bc00d80310d3900b600083d50aba16046588a5b0ec20c343a3873b0eae094a00cc0050002003413681e906da017c20689371a96112c2b5802d02e610941ad84a70742135419480a311b209fc113815902ba091200bc00d002e02f407380051bb6231a004c005001a017c20689371a96112c0044017918a00e401d8017032e20d4470888b13021c8c15482a701ae03140eb81d9054a06244be804f08ea21fc5dc8af9066e2c5a00bc00d0002009c01c803b000e23142068083106a238447c8019126e0d8402187f10ffa1e0438e82a7002e0aa2021c705004e3354657856d15061b5439b87390f0225dc15382a903ba38bc06e401980020034041836d0ad61004225817307420d6c212828900320ca201dc039118a018401d819704a20654492805101aa227c3e180ef01ea280a01dc8c504da06241ad804e80730014463402d8ad62752015c0d5184207ca013c0750025005e7178d10801b0014009800d057d004e0028224801f0b842388557023a06bc0b7400780be001615d82b90002217c00788f9002e24a40138013000a001c470883506da27243b28b6b06760fa472887210f6a1b7c1fb81b90ad61e7c1b98044804f000400985f510be0014003800f11f2238441a836d0612005c4948167152e1a6c389871b126e268456e847b0ad62fd402381bd0bc618ac2c385ef0886093403f401780020014003800f10be0db40d68256802700144ac829712be217c00b801300020014003800f06da06b42174017800a217c003800f11f2238441a801712520fa454b87130e36268456e8bf5008e0f7c0de40178002001c013889f000a005c42f800f11f20db40d68081126e0d8440e885f0102256414b895f11c220d401587130fe20a9c0eb81d9031232a4027897b08ea21fa015c00113421e044fc8bf5086210cc0fc83fb098632a43c94017800a256402180078572217c00788f9000a0c24003895f052e095410284690082256416f889f000219542ae85cf11c220d415480fd103a1c4c38d898101f603dc39589ed0eb613ec16381ff0d1204cc26088db0f1a0f3c12786a0800f217c00788f911c2001400381b7002e231404e84ef15bd001e42f800f11f223840028007002e083c0b3804b00aa227c036842d0145005e00085cf164200e44548712800f0004336885f001e23e4470800716420334389871b13422b7407e8937002e24a44e4802b067604e200bc001118a0a6400280c1001e0db400b8445005a05841598d8f01ea27c421d817f098e0c1c1338bcd11b100b6002802d05ea0fb404e8ade805b0004002844505320304007836d013a12340e98adf11b213ac33485771a7e10ec4f482d8802f231414c800f04da01840ca81a9142a0fb401d4007918a0a64324885f001e23e44708835000a0c24003820f1252059c54b87130e361c644d0872b135e1c345d9805b113e0acc00b8bf5058e07fc07b8135005a1a7c378805d0122077443f823c80b7000454b871b15ba1c4c4d08309050a0bd44cf8c670562021467e80fb040101564d98d1a80972d840454039800219245908713130226844f687f7176e0cdc01c404780020c240fe81b9056202141008cfc804f0014013404588f606f4066862b174d010e03081a904a209b41f681fd00f2133c2f48629019500ee00080d5031200ec12c85ec807332cc2c08cb111b500ae0c68be6803304440fb4007857200aa002c2b9001e23e4184885f000a001c2348191002f000442f88e105522c8c3898047008a0742002c017001e23e442f83d5046e000400b895f001e23e442f855d11c220d400280430096075449b856b0032227c41789b10071012e4af885f11c220d43fd871b196216041548cab03e215b200cc00105ba155c4af885f1656164c00788f907aa157447088350f3a07546a5822b015e1f0c00c8a350cee2c4c03281d90fe209bc4d080de8087000400788f910be005c2ae88e1106a00141b6826d05160a34021889f00aa0754124804a80ab257c327885f11c220d439387310ff61c6c5fa8cb10b0232cc1548cab054e1d9c65486f1038a1e92025c95f0c9e012c38989810e561fdc4bd857d04860854162404b8002257c42f8b2b106a23842ae81d51a9624dc3ce864f055232ac15380d1011e07ac0fc81c5056a1c8439682c480870004146885f000a003c1b682f90aae010c02d80a3027e1fbc1ad84830666) (ReplayFast.packedGroup 5 0x1540168021007a238441a8371006e021439c87210072075c153871b130226bc3fb801d012100e600980450d92084c135830c806f0114030826d032a0a3c0908331007e020423e8242805b004c01988e1106a31f415487391302016c3fb8331196619cc33b81950c96167454140038066256447088350006070401688f9006e01c4035828f001200f401081eb05c22f5a016c0030222001c019825d003e109c02c80930ad6238441a80cb00c2099c042840709a21c845a48634800700b40098007084e0164022856b0066000c0eb826d04660a9c38b80490812260444f8039111602bc1508153017500b6003856b006600b447c803700c209b40ca828f003201f4194824500de00fc0238212806f004c0198071007a01ac4708835010a1ce43908797189e066469b86c50d3a012c158401980c2065414780188007001c2138059008a15ac01988e1106a062412e88d9080e1344032843d0f86013c0288003139a0214109872100bd0026004803681130024079400d845e003201ac0ab0019000601a8000802f005c044800081232bf400b40118022005a047c5f3000102360d8800c800b0014258408b8232005a043c349002d02161e48016810731e400b4081967e005a03fc755002d01f600483b280f7114400640799c8a005a01fc03f000101d65b5801680e3206c00b406f87420032033c067002d01b67258016804f009c72c801680d7394400b406596be0032031cb91002d017e414800c80bb005c3cf800080b7295400b40599426003202bc4fd000101561fa801680a3042c006404f824a0032026c1fb0001012e0fc800080930424006404782520032022c0570019010e0648016807b036c00b403b882a005a01cc12b001900c62a48000805b0db4000402b86c20002014c55d0001009601381068043036400b400b85c201c40a4800a803700240ca80590351000e030800280330034000826d009a00a42658212802f0124004c01b000a003401988c711c220d44af8017017a039c00c8017001a00cc4ac800901d203841448233091a07da00bc005000200cc463895f002e238441a8009004209d42c98bbb004a02941078185003227fc4c080d7054a29fa012c001000a003402f80090066231c4af8017004207a41b681ad15a6227c2ab859304ea17d4246845d046600940158b37041e05b40c7804d13fe051c2ba8181050500ae0008005001a18cc317805f001207a41b681ad08ba05dc0d5802b031e12fc10580b7007a05ec6aa402b8c5e032a012c00d000a017c004845d0066083c24c8173028e23643e18d93045a0c040a24021800a00340008033118e257c00b88e1106a)) (q (ReplayFast.packedGroup 4 0x256414b88350012008403c81970e362604379873b029601d440e830b02d2009c36c8b168013001c4ac80531be216bc38a81888007004c000802f00662564029867d052e20d417688cd002e227a000c0130066238441a895f000600040458011113e0024042873912c90026003847105c210b425088d90236099400587c2800300cc4ac8003001200cc4af80010042018c03c4001806620d447080850e721c84006893700e200f4009800104e60c32006c007011a256403d847b096a10b456d88d88013006400d40038006004c019895f001e007c2fa88350116003400e88f9113e00a41ea800900d624dc0158caf00ba01fa007c0130066238441a87bd0f6a1d044d484f68013001c170855704da15ac007808f0012135407f807304fe092a00fc0130066238441a8085194e1ce43fe8da9189e276c38e80870d4d0036003803312be09b400e889f08e200d4044800d0c620a8401187c2803b00cc470883514ae23fc38b87f1007a26841588043009607aa004c0070ad6007c46c84d1011d000e019895f0066256401680bd000624dc00e8013000e01540198959005a008401e88e1106a23e40158cc50012021439c87b50f061e5c0cc84311a6e01dc355805700961f3c3ee80310c961762004c195051e002419882e10102227a00ec033126e) (ReplayFast.packedGroup 3 0xcc00080030082002400380050409001e00380330002000c00a80790e3626bc0108041005e2f8c33d8069029e032c198823300760a841f98055049218d2004c001000600cc5f1806902d5000e0098003006600244708835001624dc4b287370e721cfc4d089770f3a0ac415981cb009601345b880768017004c0018033001209d40418001084e002c00a889e8017004c00180330012238441a89650e6e1ce439f89a10e5625dc3ce82b10566019c0e5804b009a1a7436b818b004a0cdc0b484e5058e0b0c1e88659043100260098001006600240cb806c801309b40cd8df08007004c00180010066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2485735 : (runProg 6 (evenMask 217) (s2485735,get4 s2485735 0) p2485735).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h27 h30 h31 h44 h58 h59 h60 h64 h84 h92 h110 h116 h122 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2485735 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z947 84),(R u121 Z2093 121),(R Z2881 u64 64)⟩,⟨⟨(R u71 Z332 71),Z3979,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1210,(R u110 (R u101 Z2304 101) 110),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u27 Z505 27),Z4115,(R u27 Z505 27),(R u27 Z505 27)⟩,Z1595,(R u121 Z2516 121),Z3500⟩,⟨Z758,Z1855,Z2755,Z3716⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3920,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1046 u5 5),Z2158,(R u121 Z2935 121)⟩,⟨⟨(R u71 Z370 71),Z4057,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1280 121),(R u110 Z2370 110),Z3322⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4133,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u37 (R u1 Z1666 1) 37),Z2560,Z3574⟩,⟨Z780,(R u37 Z1906 37),Z2780,Z3764⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3939,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1123,Z2221,(R u121 Z3039 121)⟩,⟨⟨(R u26 Z443 26),Z4073,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1447,Z2404,Z3372⟩,⟨⟨Z637,Z4149,Z637,Z637⟩,Z1732,Z2613,Z3619⟩,⟨Z811,(R u37 (R u7 Z1974 7) 37),Z2800,Z3801⟩⟩,⟨⟨⟨Z263,Z3958,Z263,Z263⟩,(R u71 Z1169 71),Z2264,(R u121 Z3138 121)⟩,⟨⟨Z470,(R Z4097 u60 60),Z470,Z470⟩,Z1534,(R (R Z2457 u44 44) u46 46),Z3434⟩,⟨⟨Z705,(R Z4166 u60 60),Z705,Z705⟩,Z1773,(R (R Z2671 u20 20) u60 60),Z3665⟩,⟨Z883,Z2049,Z2836,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u92 (R u84 Z1001 84) 92),(R u121 Z2106 121),Z2888⟩,⟨⟨(R u7 Z337 7),Z4007,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1217,(R u101 Z2313 101),(R (R Z3237 u31 31) u59 59)⟩,⟨⟨Z523,Z4119,Z523,Z523⟩,Z1606,(R u121 Z2529 121),Z3506⟩,⟨Z765,(R Z1869 u116 116),Z2762,Z3724⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3924,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1058,Z2183,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z392 1),Z4061,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R u110 Z2374 110),Z3327⟩,⟨⟨(R u92 Z592 92),(R Z4137 u60 60),(R u92 Z592 92),(R u92 Z592 92)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2566 u58 58),Z3579⟩,⟨Z788,(R u101 Z1932 101),Z2786,Z3776⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3946,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1127,Z2252,(R u57 Z3106 57)⟩,⟨⟨(R u26 Z450 26),Z4077,(R u26 Z450 26),(R u26 Z450 26)⟩,(R (R Z1472 u25 25) u30 30),Z2411,Z3386⟩,⟨⟨(R Z673 u30 30),Z4154,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1749,(R Z2620 u59 59),Z3644⟩,⟨(R u1 Z823 1),(R u101 (R u71 Z2000 71) 101),Z2806,Z3820⟩⟩,⟨⟨⟨Z285,Z3966,Z285,Z285⟩,(R u71 Z1175 71),Z2268,(R u121 Z3149 121)⟩,⟨⟨Z481,Z4101,Z481,Z481⟩,Z1541,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3441⟩,⟨(R u7 Z716 7),Z1799,(R u37 Z2712 37),Z3675⟩,⟨(R u84 Z894 84),Z2055,Z2843,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3898,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 (R u84 Z1013 84) 92),(R (R (R Z2140 u44 44) u46 46) u58 58),(R Z2908 u116 116)⟩,⟨⟨(R u7 Z342 7),Z4013,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1222,(R u110 Z2359 110),(R Z3259 u128 128)⟩,⟨⟨(R Z544 u91 91),Z4125,(R Z544 u91 91),(R Z544 u91 91)⟩,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2544,Z3547⟩,⟨Z771,(R u101 Z1891 101),Z2767,Z3756⟩⟩,⟨⟨⟨Z87,Z3931,Z87,Z87⟩,(R Z1072 u69 69),(R (R Z2194 u44 44) u59 59),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z415 65),Z4065,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u31 31) u59 59),(R u110 Z2379 110),Z3335⟩,⟨⟨Z605,Z4141,Z605,Z605⟩,Z1712,(R (R Z2589 u116 116) u122 122),Z3595⟩,⟨Z797,(R u101 Z1937 101),Z2792,Z3783⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3950,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u7 Z1135 7),Z2256,(R u57 Z3116 57)⟩,⟨⟨(R u26 Z454 26),Z4086,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1495,Z2420,Z3401⟩,⟨⟨Z680,Z4158,Z680,Z680⟩,Z1753,(R Z2643 u116 116),Z3651⟩,⟨(R u65 Z849 65),Z2025,Z2813,Z3826⟩⟩,⟨⟨⟨Z290,Z3970,Z290,Z290⟩,Z1191,Z2272,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z490 u90 90),Z4106,(R Z490 u90 90),(R Z490 u90 90)⟩,(R Z1551 u90 90),(R Z2486 u128 128),Z3449⟩,⟨(R u71 Z739 71),Z1818,(R u101 Z2729 101),Z3703⟩,⟨(R u84 Z906 84),Z2061,Z2856,Z3873⟩⟩⟩,⟨⟨⟨⟨Z35,Z3910,Z35,Z35⟩,Z1028,Z2145,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z364 71),Z4052,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u84 Z1226 84),(R u110 Z2366 110),Z3317⟩,⟨⟨Z548,Z4129,Z548,Z548⟩,(R u92 Z1644 92),Z2551,Z3568⟩,⟨Z775,(R u101 Z1898 101),Z2771,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3935,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1092,Z2217,(R u121 Z3027 121)⟩,⟨⟨(R u65 Z427 65),Z4069,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u92 (R u84 Z1437 84) 92),Z2388,Z3341⟩,⟨⟨(R Z625 u5 5),Z4145,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1726,Z2594,Z3615⟩,⟨Z802,(R u101 Z1941 101),Z2796,Z3789⟩⟩,⟨⟨⟨Z189,Z3954,Z189,Z189⟩,(R u7 Z1148 7),Z2260,(R u57 Z3124 57)⟩,⟨⟨(R u26 Z459 26),Z4090,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1499,Z2432,Z3425⟩,⟨⟨(R u110 Z694 110),(R Z4162 u60 60),(R u110 Z694 110),(R u110 Z694 110)⟩,Z1760,Z2648,Z3656⟩,⟨(R u26 Z869 26),Z2031,Z2830,Z3830⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3975,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1202,(R u37 Z2290 37),(R u110 Z3192 110)⟩,⟨⟨Z497,(R Z4111 u60 60),Z497,Z497⟩,Z1583,(R u57 Z2497 57),Z3469⟩,⟨(R u71 Z746 71),(R Z1842 u44 44),(R u101 Z2745 101),Z3710⟩,⟨(R u27 Z932 27),(R u57 Z2074 57),Z2863,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3882,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z950 84),(R u121 Z2096 121),(R Z2883 u64 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4001,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1212,(R u110 (R u101 Z2307 101) 110),(R (R (R Z3233 u31 31) u59 59) u64 64)⟩,⟨⟨(R u27 Z509 27),Z4116,(R u27 Z509 27),(R u27 Z509 27)⟩,(R Z1600 u91 91),(R u121 Z2519 121),Z3501⟩,⟨Z759,(R Z1865 u116 116),Z2757,Z3718⟩⟩,⟨⟨⟨Z61,Z3921,Z61,Z61⟩,Z1051,(R u110 Z2161 110),(R u121 Z2936 121)⟩,⟨⟨Z386,Z4058,Z386,Z386⟩,(R (R Z1282 u90 90) u91 91),(R u110 Z2371 110),Z3323⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4134,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2562 u58 58),Z3575⟩,⟨Z782,(R u37 Z1911 37),Z2781,Z3773⟩⟩,⟨⟨⟨Z141,Z3941,Z141,Z141⟩,Z1124,Z2222,(R u92 Z3088 92)⟩,⟨⟨Z444,Z4074,Z444,Z444⟩,(R (R (R Z1468 u25 25) u30 30) u31 31),Z2406,Z3382⟩,⟨⟨Z644,(R Z4150 u60 60),Z644,Z644⟩,Z1734,(R Z2615 u59 59),Z3620⟩,⟨(R u1 Z814 1),(R u101 (R u71 Z1988 71) 101),Z2802,Z3805⟩⟩,⟨⟨⟨Z264,Z3959,Z264,Z264⟩,(R u71 Z1171 71),Z2265,(R u121 Z3142 121)⟩,⟨⟨Z473,(R Z4098 u60 60),Z473,Z473⟩,Z1535,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3436⟩,⟨⟨(R u7 Z707 7),Z4167,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1787,Z2700,Z3666⟩,⟨(R u26 Z884 26),Z2051,Z2837,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u92 (R u84 Z1004 84) 92),(R u121 Z2109 121),Z2889⟩,⟨⟨(R u7 Z339 7),Z4008,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u84 Z1219 84),(R u101 Z2317 101),Z3253⟩,⟨⟨Z526,Z4121,Z526,Z526⟩,(R (R (R Z1627 u28 28) u30 30) u31 31),(R u121 Z2532 121),Z3524⟩,⟨Z768,(R Z1870 u116 116),Z2764,Z3752⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3925,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1060,Z2188,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z396 1),(R Z4062 u60 60),(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R u110 Z2375 110),Z3328⟩,⟨⟨Z594,Z4138,Z594,Z594⟩,(R u101 (R u65 Z1698 65) 101),(R Z2567 u58 58),Z3589⟩,⟨Z791,(R u110 (R u101 Z1933 101) 110),Z2788,Z3778⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3947,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1128,Z2253,(R u57 Z3110 57)⟩,⟨⟨Z451,Z4078,Z451,Z451⟩,Z1475,Z2414,Z3388⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4155 u60 60),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1750,Z2639,Z3645⟩,⟨(R u1 Z827 1),Z2011,Z2807,Z3823⟩⟩,⟨⟨⟨Z287,Z3967,Z287,Z287⟩,Z1182,Z2269,(R u121 Z3150 121)⟩,⟨⟨Z484,Z4102,Z484,Z484⟩,Z1542,(R u110 Z2463 110),Z3443⟩,⟨(R u7 Z723 7),Z1813,(R u37 Z2714 37),Z3689⟩,⟨Z897,Z2056,Z2847,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3902,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R u84 Z1019 84) u116 116),(R (R Z2141 u44 44) u58 58),(R Z2909 u128 128)⟩,⟨⟨(R u7 Z344 7),(R Z4014 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1223,(R u110 Z2361 110),(R Z3260 u128 128)⟩,⟨⟨(R Z545 u91 91),(R Z4126 u60 60),(R Z545 u91 91),(R Z545 u91 91)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2545,Z3563⟩,⟨Z772,(R u101 Z1892 101),Z2768,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3932,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1075 u69 69),(R (R Z2195 u44 44) u59 59),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z421 65),Z4066,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u31 31) u59 59),Z2382,Z3337⟩,⟨⟨Z609,Z4142,Z609,Z609⟩,Z1723,(R (R Z2591 u116 116) u122 122),Z3596⟩,⟨Z798,(R u101 Z1938 101),Z2793,Z3784⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3951,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u7 Z1139 7),Z2257,(R u57 Z3117 57)⟩,⟨⟨Z455,Z4087,Z455,Z455⟩,Z1496,Z2424,Z3412⟩,⟨⟨Z681,(R Z4159 u60 60),Z681,Z681⟩,Z1754,(R Z2644 u116 116),Z3652⟩,⟨(R u65 Z851 65),Z2026,Z2815,Z3827⟩⟩,⟨⟨⟨Z293,Z3971,Z293,Z293⟩,Z1196,Z2275,(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64)⟩,⟨⟨(R Z492 u90 90),Z4107,(R Z492 u90 90),(R Z492 u90 90)⟩,(R Z1552 u90 90),Z2488,Z3456⟩,⟨(R u71 Z740 71),Z1822,(R u101 Z2734 101),Z3706⟩,⟨Z909,Z2064,Z2858,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3913,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1030,(R u110 Z2148 110),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z367 71),Z4053,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u84 Z1227 84),(R u110 Z2367 110),Z3318⟩,⟨⟨Z551,Z4130,Z551,Z551⟩,(R u92 Z1649 92),Z2553,Z3569⟩,⟨Z776,(R u101 Z1899 101),Z2772,Z3761⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3936,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1098 u30 30),Z2218,(R u121 Z3028 121)⟩,⟨⟨Z436,Z4070,Z436,Z436⟩,(R u92 (R u84 Z1438 84) 92),Z2389,Z3351⟩,⟨⟨Z628,Z4146,Z628,Z628⟩,Z1727,Z2601,Z3616⟩,⟨Z803,(R u37 (R u7 Z1962 7) 37),Z2797,Z3791⟩⟩,⟨⟨⟨Z247,Z3955,Z247,Z247⟩,(R u71 Z1163 71),Z2261,(R u121 Z3132 121)⟩,⟨⟨(R u26 Z460 26),Z4092,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1528,Z2435,Z3427⟩,⟨⟨(R u110 Z697 110),Z4163,(R u110 Z697 110),(R u110 Z697 110)⟩,Z1761,Z2650,Z3658⟩,⟨(R u26 Z873 26),Z2033,Z2832,Z3831⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3976,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1203 u20 20),(R u37 Z2291 37),(R u110 Z3204 110)⟩,⟨⟨(R u27 Z499 27),Z4112,(R u27 Z499 27),(R u27 Z499 27)⟩,Z1588,(R u57 Z2499 57),Z3471⟩,⟨(R u71 Z748 71),(R Z1843 u44 44),Z2748,Z3712⟩,⟨(R u27 Z935 27),(R u57 Z2076 57),Z2865,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z969 u91 91),(R u121 Z2100 121),(R Z2884 u64 64)⟩,⟨⟨Z334,Z4002,Z334,Z334⟩,(R u84 Z1213 84),(R u110 (R u101 Z2310 101) 110),(R (R (R Z3234 u31 31) u59 59) u64 64)⟩,⟨⟨(R u27 Z512 27),Z4117,(R u27 Z512 27),(R u27 Z512 27)⟩,(R Z1604 u91 91),(R u121 Z2523 121),Z3503⟩,⟨Z761,(R Z1867 u116 116),Z2758,Z3719⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3922,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1054,(R Z2167 u122 122),(R u121 Z2937 121)⟩,⟨⟨Z387,Z4059,Z387,Z387⟩,(R (R (R u26 (R Z1309 u25 25) 26) u28 28) u30 30),(R u110 Z2372 110),Z3324⟩,⟨⟨(R u92 Z578 92),Z4135,(R u92 Z578 92),(R u92 Z578 92)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2563 u58 58),Z3577⟩,⟨Z785,(R u37 Z1915 37),Z2783,Z3774⟩⟩,⟨⟨⟨Z156,Z3944,Z156,Z156⟩,Z1125,Z2250,(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨(R u26 Z446 26),Z4075,(R u26 Z446 26),(R u26 Z446 26)⟩,(R (R (R Z1469 u25 25) u30 30) u31 31),Z2408,Z3384⟩,⟨⟨(R Z647 u69 69),Z4151,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1735,(R Z2616 u59 59),Z3633⟩,⟨(R u1 Z817 1),(R u101 (R u71 Z1997 71) 101),Z2803,Z3806⟩⟩,⟨⟨⟨Z267,Z3964,Z267,Z267⟩,(R u71 Z1172 71),Z2266,(R u121 Z3143 121)⟩,⟨⟨Z477,Z4099,Z477,Z477⟩,Z1536,(R (R Z2459 u46 46) u64 64),Z3437⟩,⟨(R u7 Z710 7),Z1788,(R u37 Z2703 37),Z3668⟩,⟨(R Z887 u20 20),Z2053,Z2839,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3895,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 (R u84 Z1007 84) 92),Z2117,(R (R Z2906 u116 116) u128 128)⟩,⟨⟨(R u7 Z340 7),Z4009,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u84 Z1220 84),(R u110 Z2356 110),Z3257⟩,⟨⟨Z532,Z4123,Z532,Z532⟩,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z2537,Z3531⟩,⟨Z769,(R u37 (R Z1888 u5 5) 37),Z2765,Z3753⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3926,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1067,(R (R Z2191 u44 44) u59 59),(R u121 Z2941 121)⟩,⟨⟨(R u1 Z398 1),Z4063,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R u26 (R Z1313 u25 25) 26) u30 30) u58 58),(R u110 Z2376 110),Z3331⟩,⟨⟨Z599,Z4139,Z599,Z599⟩,(R u101 (R u65 Z1703 65) 101),Z2586,Z3591⟩,⟨Z794,(R u101 Z1934 101),Z2790,Z3780⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3948,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1129,Z2254,(R u57 Z3111 57)⟩,⟨⟨(R u26 Z452 26),Z4080,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1487,Z2415,Z3390⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4156,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1751,(R Z2641 u116 116),Z3647⟩,⟨(R u65 Z845 65),Z2022,Z2808,Z3824⟩⟩,⟨⟨⟨Z288,Z3968,Z288,Z288⟩,Z1184,Z2270,Z3158⟩,⟨⟨(R Z487 u90 90),Z4104,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1546,(R u110 Z2472 110),Z3445⟩,⟨(R Z728 u31 31),Z1814,(R u37 Z2716 37),Z3696⟩,⟨(R u84 Z902 84),Z2057,Z2850,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3908,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1023,(R (R Z2142 u46 46) u58 58),(R (R Z2910 u116 116) u128 128)⟩,⟨⟨Z360,Z4016,Z360,Z360⟩,Z1224,(R u110 Z2362 110),(R Z3261 u128 128)⟩,⟨⟨Z546,(R Z4127 u60 60),Z546,Z546⟩,(R u92 Z1633 92),Z2547,Z3564⟩,⟨Z773,(R u101 Z1895 101),Z2769,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3933 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1076,(R Z2196 u59 59),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z422 65),Z4067,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),Z2383,Z3338⟩,⟨⟨(R Z621 u5 5),Z4143,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1724,(R Z2592 u122 122),Z3613⟩,⟨Z799,(R u110 (R u101 Z1939 101) 110),Z2794,Z3786⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3952,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u7 Z1141 7),Z2258,(R u57 Z3118 57)⟩,⟨⟨(R u26 Z456 26),Z4088,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1497,Z2427,Z3415⟩,⟨⟨(R u110 Z682 110),Z4160,(R u110 Z682 110),(R u110 Z682 110)⟩,Z1755,(R Z2645 u116 116),Z3653⟩,⟨Z859,Z2028,Z2817,Z3828⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3972,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1197,Z2276,(R (R (R Z3183 u30 30) u46 46) u58 58)⟩,⟨⟨Z493,Z4109,Z493,Z493⟩,Z1581,(R u57 Z2490 57),Z3460⟩,⟨(R u71 Z742 71),Z1831,(R u101 Z2736 101),Z3707⟩,⟨Z917,(R u57 Z2067 57),Z2859,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3914,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1032,Z2152,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z368 71),Z4055,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1228,(R u110 Z2368 110),Z3319⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4131,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R Z1656 u128 128),Z2554,Z3570⟩,⟨Z777,(R u101 Z1901 101),Z2773,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3937,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1102 u30 30),Z2219,(R u121 Z3036 121)⟩,⟨⟨Z440,Z4071,Z440,Z440⟩,(R u92 (R u84 Z1440 84) 92),Z2392,Z3352⟩,⟨⟨Z631,Z4147,Z631,Z631⟩,Z1728,Z2604,Z3617⟩,⟨Z804,(R u37 (R u7 Z1971 7) 37),Z2798,Z3792⟩⟩,⟨⟨⟨Z259,Z3956,Z259,Z259⟩,(R u71 Z1165 71),Z2262,(R u121 Z3136 121)⟩,⟨⟨Z462,Z4095,Z462,Z462⟩,Z1529,Z2444,Z3432⟩,⟨⟨(R u110 Z698 110),Z4164,(R u110 Z698 110),(R u110 Z698 110)⟩,Z1763,Z2653,Z3661⟩,⟨(R u26 Z881 26),Z2034,Z2833,Z3833⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z3977 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1205 u20 20),(R u37 Z2294 37),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z500,Z4113,Z500,Z500⟩,Z1589,(R u57 Z2503 57),Z3488⟩,⟨(R u71 Z749 71),(R Z1844 u44 44),Z2753,Z3713⟩,⟨(R Z940 u20 20),(R u57 Z2080 57),Z2866,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u92 (R u84 Z998 84) 92),(R u121 Z2102 121),(R Z2885 u64 64)⟩,⟨⟨(R u7 Z335 7),Z4004,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u84 Z1215 84),(R u110 (R u101 Z2311 101) 110),(R (R (R Z3236 u31 31) u59 59) u64 64)⟩,⟨⟨Z515,Z4118,Z515,Z515⟩,(R Z1605 u91 91),(R u121 Z2525 121),Z3505⟩,⟨Z764,(R Z1868 u116 116),Z2760,Z3722⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3923,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1056,Z2170,(R u121 Z2938 121)⟩,⟨⟨(R u1 Z389 1),Z4060,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R u110 Z2373 110),Z3325⟩,⟨⟨(R u92 Z588 92),Z4136,(R u92 Z588 92),(R u92 Z588 92)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2565 u58 58),Z3578⟩,⟨Z787,(R Z1931 u46 46),Z2784,Z3775⟩⟩,⟨⟨⟨Z159,Z3945,Z159,Z159⟩,Z1126,Z2251,Z3105⟩,⟨⟨Z447,(R Z4076 u60 60),Z447,Z447⟩,(R (R (R Z1470 u25 25) u30 30) u31 31),Z2409,Z3385⟩,⟨⟨Z652,Z4152,Z652,Z652⟩,Z1737,(R Z2618 u59 59),Z3635⟩,⟨(R u1 Z821 1),(R u101 (R u71 Z1999 71) 101),Z2804,Z3816⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3965,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1174 71),Z2267,(R u121 Z3144 121)⟩,⟨⟨Z479,Z4100,Z479,Z479⟩,Z1540,(R (R Z2460 u44 44) u64 64),Z3439⟩,⟨(R u7 Z714 7),Z1791,(R u37 Z2710 37),Z3670⟩,⟨(R u84 Z891 84),Z2054,Z2841,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3896,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u92 (R u84 Z1010 84) 92),(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R Z2907 u116 116) u128 128)⟩,⟨⟨(R u7 Z341 7),Z4010,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u84 Z1221 84),(R u110 Z2358 110),(R Z3258 u128 128)⟩,⟨⟨(R Z540 u91 91),Z4124,(R Z540 u91 91),(R Z540 u91 91)⟩,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z2541,Z3545⟩,⟨Z770,(R u101 Z1890 101),Z2766,Z3754⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3928,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1070 u69 69),(R (R Z2193 u44 44) u59 59),(R u121 Z2942 121)⟩,⟨⟨(R Z410 u25 25),Z4064,(R Z410 u25 25),(R Z410 u25 25)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u110 Z2377 110),Z3333⟩,⟨⟨Z602,Z4140,Z602,Z602⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2588 u116 116) u122 122),Z3593⟩,⟨Z795,(R u110 (R u101 Z1936 101) 110),Z2791,Z3782⟩⟩,⟨⟨⟨Z182,Z3949,Z182,Z182⟩,(R u7 Z1132 7),Z2255,(R u57 Z3112 57)⟩,⟨⟨Z453,Z4085,Z453,Z453⟩,Z1494,Z2418,Z3397⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4157,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1752,(R Z2642 u116 116),Z3649⟩,⟨(R u65 Z847 65),Z2023,Z2811,Z3825⟩⟩,⟨⟨⟨Z289,Z3969,Z289,Z289⟩,Z1186,Z2271,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z489 u90 90),Z4105,(R Z489 u90 90),(R Z489 u90 90)⟩,(R Z1547 u90 90),(R u110 Z2476 110),Z3446⟩,⟨(R u71 Z736 71),Z1817,Z2722,Z3699⟩,⟨(R u84 Z903 84),Z2059,Z2855,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3909,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1025,(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R Z2911 u116 116) u128 128)⟩,⟨⟨(R u71 Z362 71),Z4050,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u84 Z1225 84),(R u110 Z2365 110),(R Z3262 u128 128)⟩,⟨⟨Z547,Z4128,Z547,Z547⟩,(R u92 Z1638 92),Z2548,Z3566⟩,⟨Z774,(R u101 Z1896 101),Z2770,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3934 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1080,Z2201,(R u121 Z3026 121)⟩,⟨⟨(R u65 Z424 65),Z4068,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2385,Z3339⟩,⟨⟨(R Z623 u5 5),(R Z4144 u60 60),(R Z623 u5 5),(R Z623 u5 5)⟩,Z1725,(R (R Z2593 u116 116) u122 122),Z3614⟩,⟨Z800,(R u110 (R u101 Z1940 101) 110),Z2795,Z3787⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3953,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u7 Z1145 7),Z2259,(R u57 Z3123 57)⟩,⟨⟨(R u26 Z457 26),Z4089,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1498,Z2430,Z3424⟩,⟨⟨(R u110 Z687 110),Z4161,(R u110 Z687 110),(R u110 Z687 110)⟩,Z1758,Z2646,Z3654⟩,⟨Z864,Z2029,Z2829,Z3829⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3973,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1198,(R u37 Z2287 37),(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64)⟩,⟨⟨(R u27 Z496 27),Z4110,(R u27 Z496 27),(R u27 Z496 27)⟩,Z1582,(R u57 Z2493 57),Z3467⟩,⟨(R u71 Z745 71),(R Z1839 u44 44),(R u101 Z2742 101),Z3708⟩,⟨(R u27 Z928 27),(R u57 Z2070 57),Z2862,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3916,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1038,(R u110 Z2154 110),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z369 71),Z4056,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1279 121),(R u110 Z2369 110),Z3321⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4132,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1659,Z2557,Z3572⟩,⟨Z778,(R u101 (R Z1904 u69 69) 101),Z2776,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3938,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1121,Z2220,(R u121 Z3037 121)⟩,⟨⟨Z441,Z4072,Z441,Z441⟩,(R u92 (R (R Z1443 u90 90) u91 91) 92),Z2395,Z3359⟩,⟨⟨Z635,Z4148,Z635,Z635⟩,Z1729,Z2607,Z3618⟩,⟨Z806,(R u37 (R u7 Z1973 7) 37),Z2799,Z3799⟩⟩,⟨⟨⟨Z261,(R Z3957 u60 60),Z261,Z261⟩,(R u71 Z1167 71),Z2263,(R u121 Z3137 121)⟩,⟨⟨Z467,Z4096,Z467,Z467⟩,Z1530,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3433⟩,⟨⟨Z699,(R Z4165 u60 60),Z699,Z699⟩,Z1765,Z2659,Z3663⟩,⟨(R u26 Z882 26),Z2048,Z2834,Z3835⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3978,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z1209 84),(R u37 Z2296 37),Z3211⟩,⟨⟨(R u27 Z503 27),Z4114,(R u27 Z503 27),(R u27 Z503 27)⟩,Z1594,Z2511,Z3491⟩,⟨(R u71 Z751 71),Z1849,Z2754,Z3715⟩,⟨(R u84 Z944 84),Z2086,(R Z2880 u64 64),Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2485735 ok2485735)
