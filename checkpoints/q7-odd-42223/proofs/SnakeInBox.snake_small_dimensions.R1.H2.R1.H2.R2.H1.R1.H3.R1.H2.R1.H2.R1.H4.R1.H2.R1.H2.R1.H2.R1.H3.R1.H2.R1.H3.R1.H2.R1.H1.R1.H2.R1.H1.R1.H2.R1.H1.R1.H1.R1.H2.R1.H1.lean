import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13892911144) (lf 155653) (lf 155653)) (lf 56628003282983) (lf 1925315) (lf 1153052362329948336)) (node (node (lf 13758603405) (lf 17046683715) (lf 13758603405) (lf 13758603405)) (lf 7449468967) (lf 531476438915366934) (lf 69827243532351)) (node (lf 6715326495144419672198) (lf 135801968320663) (lf 53332555735073) (lf 3309863)) (node (lf 53330676293649) (lf 1859779) (lf 57731139051561) (lf 12885426183))) (node (node (node (lf 1409359877) (lf 117659824472116) (lf 1409359877) (lf 1409359877)) (lf 8486285992611741450374) (lf 14832738445) (lf 2023635)) (node (node (lf 1695919) (lf 15034081376) (lf 1695919) (lf 1695919)) (lf 12953460905) (lf 123159866687688) (lf 17249067233)) (node (lf 119309428072601) (lf 106115288604825) (lf 7181475939) (lf 3178821)) (node (lf 123705863905425) (lf 1026932878649893058) (lf 7449960491) (lf 15301640199))) (node (node (node (lf 581639) (lf 126456051843126) (lf 581639) (lf 581639)) (lf 101716705222823) (lf 12396576851988690042896) (lf 8523800631)) (node (node (lf 1812127763) (lf 125358687682646) (lf 1812127763) (lf 1812127763)) (lf 12282405043) (lf 53332555767885) (lf 3350935)) (node (lf 88521223397517) (lf 35738356211759) (lf 486445941139456036) (lf 3178845)) (node (lf 1351717) (lf 44535120453641) (lf 15906676941) (lf 10201194520))) (node (node (node (lf 92918464454789) (lf 13423370312) (lf 92918464454789) (lf 92918464454789)) (lf 11879669925) (lf 14430134419) (lf 16980599003)) (node (lf 1237015) (lf 101167217918116) (lf 53332690001951) (lf 3227927)) (node (lf 4228112407) (lf 35738289045536) (lf 4353927053985891008550) (lf 3285391)) (node (lf 125906229436579) (lf 8560262138234951729288) (lf 16040943791) (lf 1278031)))) (node (node (node (node (lf 9518817198302440767492) (lf 125355600674856) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540203047) (lf 5436448837) (lf 974947)) (node (node (lf 385055) (lf 13422461000) (lf 385055) (lf 385055)) (lf 16040452263) (lf 119311441748167) (lf 572024230804963390)) (node (lf 13745439023113) (lf 9076626847213796245654) (lf 53332488618016) (lf 3309873)) (node (lf 106113677910173) (lf 55531042054213) (lf 128108608659625) (lf 1597575))) (node (node (node (lf 4630683653) (lf 16912908340) (lf 4630683653) (lf 4630683653)) (lf 26940786663461) (lf 663631) (lf 2056371)) (node (node (lf 3288473609) (lf 15436734566) (lf 3288473609) (lf 3288473609)) (lf 1581233) (lf 1794139) (lf 17249050817)) (node (lf 972878685320454294) (lf 864792845495894168) (lf 7181459491) (lf 3227975)) (node (lf 8265006124671624773776) (lf 1630279) (lf 15772442795) (lf 2064391))) (node (node (node (lf 1630343) (lf 13087801408) (lf 1630343) (lf 1630343)) (lf 8560118009301034123428) (lf 14027432081) (lf 17114783975)) (node (node (lf 14161207443) (lf 125359358771296) (lf 14161207443) (lf 14161207443)) (lf 1499315) (lf 123709890977949) (lf 3162383)) (node (lf 990879889489084556) (lf 69823350956063) (lf 1062977070778040516) (lf 3342685)) (node (lf 29139809902597) (lf 468414498119122952) (lf 1941709) (lf 123155503644696))) (node (node (node (lf 92919001391241) (lf 688195) (lf 92919001391241) (lf 92919001391241)) (lf 15906152589) (lf 51132995624981) (lf 2089211)) (node (lf 47832446984211) (lf 12349513892) (lf 105784551419033653416149022) (lf 3326235)) (node (lf 10805829787) (lf 140750441873568) (lf 9076843046387410583718) (lf 3187075)) (node (lf 99517145063557) (lf 876621) (lf 140203773485287) (lf 15033663584)))) (node (node (node (node (lf 1597573) (lf 100067638165556) (lf 1597573) (lf 1597573)) (lf 127004935774371) (lf 7315497029) (lf 1007699)) (node (node (lf 1187975) (lf 126457259802696) (lf 1187975) (lf 1187975)) (lf 35737416572945) (lf 9076798002144061571222) (lf 1153061709118619886)) (node (lf 13745371906056) (lf 101717107974313) (lf 9445746397716005191888) (lf 3244349)) (node (lf 123708011454623) (lf 46734412128261) (lf 15638241481) (lf 1105999))) (node (node (node (lf 11074117765) (lf 13087719478) (lf 11074117765) (lf 11074117765)) (lf 216195324652584968) (lf 1712335) (lf 1126035161941164210)) (node (node (lf 5436219409) (lf 17047347326) (lf 5436219409) (lf 5436219409)) (lf 11879653521) (lf 16846135515) (lf 3187075)) (node (lf 1269787) (lf 11946770586) (lf 15369789603) (lf 3162443)) (node (lf 6644080675) (lf 98531217821735768159698950) (lf 200118431989836) (lf 10470227992))) (node (node (node (lf 22541666230281) (lf 12885590080) (lf 22541666230281) (lf 22541666230281)) (lf 8560118009301034107016) (lf 15101206673) (lf 16577781943)) (node (node (lf 46730922074131) (lf 126459138850916) (lf 46730922074131) (lf 46730922074131)) (lf 1466515) (lf 139103322218653) (lf 3293455)) (node (lf 120957017759884) (lf 11732696719070564040734) (lf 1062977070777794724) (lf 3277151)) (node (lf 10773132748219717271556) (lf 110514274869385) (lf 16980484301) (lf 139648178307096))) (node (node (node (lf 7379454313395251101828) (lf 15033172035) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 129754184630412) (lf 50583239802900) (lf 1153060609606910172)) (node (lf 84023517546408279781031942) (lf 34638307581975) (lf 140202833862871) (lf 3277089)) (node (lf 14966579355) (lf 1597507) (lf 7047274597) (lf 1277959)) (node (lf 15369412773) (lf 12175328519692063703106) (lf 17248936169) (lf 17046929534)))) (node (node (node (node (lf 1597587) (lf 109963242962996) (lf 1597587) (lf 1597587)) (lf 100617059360931) (lf 14832738501) (lf 679987)) (node (node (lf 1302663) (lf 1695828) (lf 1302663) (lf 1302663)) (lf 12953460911) (lf 123709622509769) (lf 1148555360443678942)) (node (lf 119307817394327) (lf 101717107875993) (lf 9445746397715736690848) (lf 3244351)) (node (lf 106113677893777) (lf 125907840344261) (lf 1049465172316979368) (lf 14362001415))) (node (node (node (lf 1105927) (lf 12214501430) (lf 1105927) (lf 1105927)) (lf 468400752277356552) (lf 1712209) (lf 974935)) (node (node (lf 11879587985) (lf 15435874388) (lf 11879587985) (lf 11879587985)) (lf 3557187619) (lf 16846119067) (lf 3260675)) (node (lf 14698127515) (lf 137450900242586) (lf 1876069) (lf 3342667)) (node (lf 11476967587) (lf 8486466157489704943750) (lf 139104127639781) (lf 105563317338136))) (node (node (node (lf 79790579942186610048679940) (lf 126456722931776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1925291) (lf 5704933395) (lf 8523833451)) (node (node (lf 46732801155093) (lf 139653412798566) (lf 46732801155093) (lf 46732801155093)) (lf 32988906012708) (lf 1826911) (lf 3227925)) (node (lf 4228128799) (lf 35738356162593) (lf 4353927054535982596166) (lf 3244397)) (node (lf 99517145063587) (lf 128107668971721) (lf 69826438291503) (lf 12886179904))) (node (node (node (lf 112710479126669) (lf 15435874371) (lf 112710479126669) (lf 112710479126669)) (lf 3288719399) (lf 1761367) (lf 140754468831452)) (node (lf 118208171548823) (lf 531454995955236886) (lf 1843297) (lf 3260709)) (node (lf 53330676293663) (lf 811075) (lf 7047274537) (lf 12080021511)) (node (lf 1368103) (lf 1925325) (lf 17248886961) (lf 11274838056))))) (node (node (node (node (node (lf 286725) (lf 11274977320) (lf 286725) (lf 286725)) (lf 56628540153895) (lf 1925339) (lf 1153052362061512880)) (node (node (lf 253969) (lf 17047249022) (lf 253969) (lf 253969)) (lf 7449600047) (lf 531472590289027094) (lf 69826438225983)) (node (lf 7895918115861830975622) (lf 828762948696850582) (lf 53332622934096) (lf 3326247)) (node (lf 10625612834976808763408) (lf 1613893) (lf 7047028777) (lf 12886007872))) (node (node (node (lf 2483101701) (lf 123157382692916) (lf 2483101701) (lf 2483101701)) (lf 8486322021408760414342) (lf 15906480269) (lf 2023603)) (node (node (lf 927837191354318982) (lf 15301640271) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879653521) (lf 123159866687640) (lf 17249067201)) (node (lf 119309428007049) (lf 864792845495992488) (lf 6778806307) (lf 3195205)) (node (lf 123708011454617) (lf 918844288368394372) (lf 16040960235) (lf 15301927012))) (node (node (node (lf 1122439) (lf 16912924726) (lf 1122439) (lf 1122439)) (lf 97318121808009) (lf 14027432137) (lf 7986798679)) (node (node (lf 3422740499) (lf 126458199326806) (lf 3422740499) (lf 3422740499)) (lf 1482931) (lf 1567305453124927564) (lf 3178761)) (node (lf 121506840682651) (lf 35738356211743) (lf 468429893160960036) (lf 3195229)) (node (lf 29139809902627) (lf 57729259986953) (lf 1941733) (lf 13892780056))) (node (node (node (lf 92919001325701) (lf 1695811) (lf 92919001325701) (lf 92919001325701)) (lf 11879669901) (lf 14698569875) (lf 2072827)) (node (lf 30238247673875) (lf 12349513906) (lf 69825498701855) (lf 3277079)) (node (lf 6375596055) (lf 35738154827808) (lf 9076870068535266394310) (lf 3309935)) (node (lf 12148088997) (lf 8560262142083443769480) (lf 17114718439) (lf 1695900)))) (node (node (node (node (lf 1106053) (lf 126455112319016) (lf 1106053) (lf 1106053)) (lf 88859811084653856798556166) (lf 6241787981) (lf 974931)) (node (node (lf 647199) (lf 117661166649416) (lf 647199) (lf 647199)) (lf 1071953480082866342) (lf 119311441649815) (lf 572024230268092478)) (node (lf 18143619768329) (lf 1107986675685179542) (lf 123710025212065) (lf 3326257)) (node (lf 123705863954589) (lf 46734143692805) (lf 15638257865) (lf 13422362631))) (node (node (node (lf 4630814725) (lf 139650057355316) (lf 4630814725) (lf 4630814725)) (lf 57727112241189) (lf 647239) (lf 1859795)) (node (node (lf 5435957257) (lf 2064463) (lf 5435957257) (lf 5435957257)) (lf 1450129) (lf 6376104027) (lf 141304224555201)) (node (lf 972878684850667656) (lf 864792845361676440) (lf 106993846205060452603936802) (lf 3260743)) (node (lf 8265006124671624741008) (lf 56630687899719) (lf 9224444023324234498218) (lf 2064519))) (node (node (node (lf 1122313) (lf 109964048269376) (lf 1122313) (lf 1122313)) (lf 8560081976655523119240) (lf 15101206729) (lf 17114783959)) (node (node (lf 14161240211) (lf 126458870415456) (lf 14161240211) (lf 14161240211)) (lf 12282388643) (lf 139103053766813) (lf 3211535)) (node (lf 120957017759898) (lf 69823216672815) (lf 1062977070778040484) (lf 3162463)) (node (lf 55528894308389) (lf 468418346611163144) (lf 139104127590605) (lf 125354526933016))) (node (node (node (lf 110511187435657) (lf 1597524) (lf 110511187435657) (lf 110511187435657)) (lf 96768433094796) (lf 46734814781461) (lf 2056427)) (node (lf 47832447049751) (lf 1499191) (lf 105785658223678075989245982) (lf 3178785)) (node (lf 10805829783) (lf 140750441808032) (lf 9076870068535266164902) (lf 3219847)) (node (lf 125906229469349) (lf 745551) (lf 140203773452463) (lf 15302099044)))) (node (node (node (node (lf 1204359) (lf 105565196386356) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 7315628109) (lf 1007667)) (node (node (lf 1302673) (lf 16913072200) (lf 1302673) (lf 1302673)) (lf 1369121227842846736) (lf 9076770979996205891734) (lf 1153061709118619870)) (node (lf 17593863946248) (lf 101717107974297) (lf 8302034753247350751392) (lf 3277117)) (node (lf 88521223381137) (lf 55531042021381) (lf 15638241449) (lf 1695879))) (node (node (node (lf 13221601413) (lf 109963377180726) (lf 13221601413) (lf 13221601413)) (lf 468400752277372964) (lf 1695943) (lf 2023543)) (node (node (lf 9731940489) (lf 14362001492) (lf 9731940489) (lf 9731940489)) (lf 12953460881) (lf 14832853147) (lf 3195139)) (node (lf 155037179559963) (lf 16778674346) (lf 15772475619) (lf 3195211)) (node (lf 3422871587) (lf 127008023060679) (lf 15906726117) (lf 92369177608216))) (node (node (node (lf 40133852274697) (lf 117660629778496) (lf 40133852274697) (lf 40133852274697)) (lf 163834346455083) (lf 1728595) (lf 16577650871)) (node (node (lf 46732801122323) (lf 16913301604) (lf 46732801122323) (lf 46732801122323)) (lf 1482805) (lf 139103053652125) (lf 3326223)) (node (lf 1302559) (lf 1581121) (lf 1892455) (lf 3318163)) (node (lf 10773348921001831055364) (lf 114912455614601) (lf 1957999) (lf 11275567144))) (node (node (node (lf 86321394720901) (lf 15033983072) (lf 86321394720901) (lf 86321394720901)) (lf 129753781928076) (lf 46734747664404) (lf 140754468946156)) (node (lf 100615582834835) (lf 279253416822489110) (lf 140202833862815) (lf 3178789)) (node (lf 1318945) (lf 565315) (lf 57731273498697) (lf 1278087)) (node (lf 15369281669) (lf 1695949) (lf 17248936113) (lf 98967321215016)))) (node (node (node (node (lf 1597603) (lf 12080242740) (lf 1597603) (lf 1597603)) (lf 127005875298467) (lf 15906480325) (lf 549504032302579762)) (node (node (lf 1433735) (lf 14362001487) (lf 1433735) (lf 1433735)) (lf 1450159) (lf 123709622509721) (lf 17249067261)) (node (lf 101715094462601) (lf 106115288703145) (lf 9445746396616225063072) (lf 3277119)) (node (lf 123705863938193) (lf 112713432342661) (lf 1925227) (lf 14362402902))) (node (node (node (lf 73735) (lf 117659958689846) (lf 73735) (lf 73735)) (lf 97318121824421) (lf 53331750395977) (lf 974903)) (node (node (lf 7674638256168252833928) (lf 2064468) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3557187603) (lf 9224371956933029675162) (lf 3285391)) (node (lf 10671579283) (lf 137450900242586) (lf 55531981545509) (lf 3178833)) (node (lf 11476983971) (lf 1646665) (lf 15906726117) (lf 10201096216))) (node (node (node (lf 79791760533807327459983364) (lf 16913006656) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11745452195) (lf 6107619411) (lf 8523833435)) (node (node (lf 46732801122309) (lf 17047715966) (lf 46732801122309) (lf 46732801122309)) (lf 32988906012692) (lf 53332690034775) (lf 3277077)) (node (lf 6375612447) (lf 35738221944865) (lf 4353927054535982596134) (lf 3211631)) (node (lf 125905424130211) (lf 8560262142083443769540) (lf 13503516619794991923246) (lf 1278019))) (node (node (node (lf 13758505101) (lf 15436636262) (lf 13758505101) (lf 13758505101)) (lf 4228259887) (lf 47834326425623) (lf 2089087)) (node (lf 118209782161559) (lf 531458844581478422) (lf 53332690051153) (lf 3309861)) (node (lf 35736342700049) (lf 1614019) (lf 57731273269289) (lf 12080701492)) (node (lf 30239321546787) (lf 1794255) (lf 1153052362330144976) (lf 13087604776))))) (node (node (node (node (node (lf 286739) (lf 117659019165736) (lf 286739) (lf 286739)) (lf 30239724199971) (lf 1053962173398220994) (lf 1153051262549885104)) (node (node (lf 385041) (lf 13422420040) (lf 385041) (lf 385041)) (lf 11879702695) (lf 531476438915268630) (lf 572024230805094494)) (node (lf 1253401) (lf 1107986675685277862) (lf 53332622934048) (lf 3309867)) (node (lf 10625756950164884619280) (lf 46734412161093) (lf 15638257893) (lf 1597447))) (node (node (node (lf 4630585349) (lf 125356405981236) (lf 4630585349) (lf 4630585349)) (lf 8486322024707295297670) (lf 8707854109071898083468) (lf 2056419)) (node (node (lf 1187857) (lf 15302516836) (lf 1187857) (lf 1187857)) (lf 1450153) (lf 119311374549144) (lf 141304358772929)) (node (lf 828750302635278472) (lf 864792845495992472) (lf 7181492323) (lf 3227973)) (node (lf 123708011454609) (lf 1026930679425286276) (lf 15906726059) (lf 15435874311))) (node (node (node (lf 1237127) (lf 139650191573046) (lf 1237127) (lf 1237127)) (lf 128104984289445) (lf 15101206733) (lf 7986798647)) (node (node (lf 3025491222364862709779) (lf 16913186902) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12148170915) (lf 1567303803656110156) (lf 3211529)) (node (lf 121506840682637) (lf 69823350956087) (lf 486444291670442020) (lf 3244381)) (node (lf 55528088969251) (lf 44535120437257) (lf 16980484301) (lf 10201235480))) (node (node (node (lf 110511187370117) (lf 1597519) (lf 110511187370117) (lf 110511187370117)) (lf 11476967565) (lf 981902380672499858) (lf 17114816747)) (node (lf 30238650343447) (lf 101167217918116) (lf 69825364451415) (lf 3326231)) (node (lf 6375858207) (lf 106115221553312) (lf 9076870068535266394278) (lf 3342703)) (node (lf 11342749829) (lf 8560262142083443753096) (lf 16040911023) (lf 1278036)))) (node (node (node (node (lf 1204357) (lf 16912810024) (lf 1204357) (lf 1204357)) (lf 88859811120685952352403462) (lf 7315529805) (lf 974899)) (node (node (lf 647215) (lf 123158724870216) (lf 647215) (lf 647215)) (lf 1450033) (lf 9076798002144061571270) (lf 572022031244836926)) (node (lf 18143619751945) (lf 1107986125593821334) (lf 141302345474265) (lf 3178813)) (node (lf 106113677910169) (lf 55530236715013) (lf 15638257833) (lf 13422878792))) (node (node (node (lf 11074084997) (lf 105565330604086) (lf 11074084997) (lf 11074084997)) (lf 26940786663433) (lf 778319) (lf 1859763)) (node (node (lf 3288604689) (lf 2064591) (lf 3288604689) (lf 3288604689)) (lf 106114751733905) (lf 14967087323) (lf 17248821441)) (node (lf 7969822190145161576584) (lf 12013887643) (lf 15504023779) (lf 3293511)) (node (lf 2617548835) (lf 98530627489893313900199942) (lf 1941613) (lf 17046683655))) (node (node (node (lf 22541666164741) (lf 12885549120) (lf 22541666164741) (lf 22541666164741)) (lf 8560118005452542083208) (lf 123709085524113) (lf 17114783927)) (node (node (lf 945853788618670227) (lf 16913268832) (lf 945853788618670227) (lf 945853788618670227)) (lf 12282388627) (lf 139103322218701) (lf 3244303)) (node (lf 990879889489084556) (lf 69823216672799) (lf 1044961022799544484) (lf 3211615)) (node (lf 55528088969221) (lf 468418346611146760) (lf 16980484325) (lf 126454038577176))) (node (node (node (lf 110512261177481) (lf 14362001475) (lf 110512261177481) (lf 110512261177481)) (lf 129754184630436) (lf 51132995510293) (lf 2056411)) (node (lf 84022336846697872777953286) (lf 34638307680279) (lf 123710025195735) (lf 3211553)) (node (lf 14966595743) (lf 1153027619828400288) (lf 9076870067985174806694) (lf 10200743943)) (node (lf 125905424130181) (lf 876623) (lf 17248936173) (lf 15436316774)))) (node (node (node (node (lf 1335431) (lf 12080144436) (lf 1335431) (lf 1335431)) (lf 127005338443943) (lf 14027432133) (lf 811091)) (node (node (lf 1433745) (lf 139651399532616) (lf 1433745) (lf 1433745)) (lf 1369129474381430800) (lf 9076798002144061472918) (lf 1153061709118554334)) (node (lf 17593863929864) (lf 106115288719529) (lf 9445746397716005191840) (lf 3309885)) (node (lf 106113677893785) (lf 97926090784102505085681668) (lf 128108474212521) (lf 688135))) (node (node (node (lf 13221798021) (lf 12214460470) (lf 13221798021) (lf 13221798021)) (lf 468396903785332744) (lf 1827023) (lf 1040503)) (node (node (lf 10805715085) (lf 15033172052) (lf 10805715085) (lf 10805715085)) (lf 1466419) (lf 14967070875) (lf 3227907)) (node (lf 10671595675) (lf 16778674330) (lf 15504007331) (lf 3244363)) (node (lf 3615787041520735256611) (lf 7896134315035445444742) (lf 16980484331) (lf 98966247473176))) (node (node (node (lf 40134926016521) (lf 123158187999296) (lf 40134926016521) (lf 40134926016521)) (lf 1433771) (lf 5839167571) (lf 1144050110474928310)) (node (node (lf 29138736029701) (lf 139653278580836) (lf 29138736029701) (lf 29138736029701)) (lf 33538661834789) (lf 1135030266232520908) (lf 3178773)) (node (lf 2214846491) (lf 35738356260913) (lf 61029808365639) (lf 3195235)) (node (lf 10773348927598900822020) (lf 128106595147913) (lf 69826438324327) (lf 12080873524))) (node (node (node (lf 9731940485) (lf 15301640259) (lf 9731940485) (lf 9731940485)) (lf 129754184581260) (lf 414377900465750036) (lf 140754468946140)) (node (lf 118207768879251) (lf 531458844581576742) (lf 140202699612375) (lf 3195173)) (node (lf 35736342749209) (lf 581699) (lf 57731273498665) (lf 11274616839)) (node (lf 125906229436549) (lf 1679555) (lf 17248919785) (lf 100066832859176)))) (node (node (node (node (lf 873787397950718084) (lf 13893009460) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875364007) (lf 13758931085) (lf 2056439)) (node (node (lf 1433759) (lf 14362992726) (lf 1433759) (lf 1433759)) (lf 106114751783081) (lf 119311441666201) (lf 141304359002337)) (node (lf 119307280507017) (lf 106115288703129) (lf 1859683) (lf 3326271)) (node (lf 123708011454621) (lf 125907571875973) (lf 7449976939) (lf 15033171975))) (node (node (node (lf 188423) (lf 123157516910646) (lf 188423) (lf 188423)) (lf 92919941079177) (lf 53331750395921) (lf 8523800679)) (node (node (lf 1204243) (lf 17046683732) (lf 1204243) (lf 1204243)) (lf 3691405347) (lf 1810525) (lf 3293443)) (node (lf 14698111123) (lf 21206925373) (lf 57731139018789) (lf 3211601)) (node (lf 15235113123) (lf 44535120453701) (lf 16980484331) (lf 13087473688))) (node (node (node (lf 79791760605864921497911300) (lf 139650862661696) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15772016811) (lf 5839151123) (lf 17114833147)) (node (lf 10182836929063844724740) (lf 29140413874196) (lf 69825498701915) (lf 3326229)) (node (lf 2080595991) (lf 35738289143856) (lf 4353900032388126785574) (lf 3244399)) (node (lf 12148056227) (lf 7969930299079227113608) (lf 16040943847) (lf 1597596))) (node (node (node (lf 10537246853) (lf 2064451) (lf 10537246853) (lf 10537246853)) (lf 7449485359) (lf 52232641372183) (lf 69827243663455)) (node (lf 118209782145171) (lf 135802102669463) (lf 53332690051105) (lf 3326245)) (node (lf 53328528744465) (lf 1630403) (lf 7047258185) (lf 12214255623)) (node (lf 56627600613411) (lf 1925327) (lf 1153052362330144944) (lf 109962437656616))))) (node (node (node (node (node (lf 548883) (lf 123156577386536) (lf 548883) (lf 548883)) (lf 56628540137507) (lf 1679437) (lf 1007735)) (node (node (lf 647185) (lf 13893173320) (lf 647185) (lf 647185)) (lf 11745452199) (lf 122610110882003) (lf 572024230805094462)) (node (lf 18143619768341) (lf 1107986675685277846) (lf 53332622835744) (lf 3178801)) (node (lf 88521357631641) (lf 55530505183301) (lf 128108608659657) (lf 1105987))) (node (node (node (lf 2483200005) (lf 126455917625396) (lf 2483200005) (lf 2483200005)) (lf 1384489) (lf 1695823) (lf 2056403)) (node (node (lf 2214731785) (lf 15435874383) (lf 2214731785) (lf 2214731785)) (lf 12953460881) (lf 123159866572952) (lf 17249050849)) (node (lf 972865490711134344) (lf 833265998702641304) (lf 6913024035) (lf 3211591)) (node (lf 8264866511433774596240) (lf 1026932878448541828) (lf 16040943787) (lf 15436144742))) (node (node (node (lf 1368199) (lf 12885450816) (lf 1368199) (lf 1368199)) (lf 6789194545579406164104) (lf 123709085556881) (lf 7986667575)) (node (node (lf 10403111059) (lf 139652339056726) (lf 10403111059) (lf 10403111059)) (lf 12148170899) (lf 139103322218715) (lf 3227913)) (node (lf 87971467575436) (lf 69823350956079) (lf 486445941139210276) (lf 3277149)) (node (lf 55528894275619) (lf 468418346611163204) (lf 2072813) (lf 117657945423896))) (node (node (node (lf 110512261111941) (lf 1695939) (lf 110512261111941) (lf 110512261111941)) (lf 15906201765) (lf 51132995625029) (lf 17114816731)) (node (lf 47832447000599) (lf 12148162724) (lf 69825364418591) (lf 3277083)) (node (lf 3468267126628559306774) (lf 140750441873584) (lf 8781695141208057757862) (lf 3252619)) (node (lf 15369314469) (lf 647245) (lf 17114718383) (lf 14362574934)))) (node (node (node (node (lf 1335429) (lf 139649252048936) (lf 1335429) (lf 1335429)) (lf 100616656707747) (lf 6241755205) (lf 1007715)) (node (node (lf 9961593105864873607174) (lf 125357748158536) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416622121) (lf 8191327264458147414166) (lf 9445881521099734106334)) (node (lf 17593863946260) (lf 106115288719541) (lf 141302345441441) (lf 3195197)) (node (lf 123705863954585) (lf 55531042086981) (lf 128108608430249) (lf 1695751))) (node (node (node (lf 13221568645) (lf 12214362166) (lf 13221568645) (lf 13221568645)) (lf 26940786647049) (lf 909391) (lf 1728691)) (node (node (lf 5436088337) (lf 17046683727) (lf 5436088337) (lf 5436088337)) (lf 12953460905) (lf 14832853203) (lf 3162371)) (node (lf 972878685320454280) (lf 16845725851) (lf 15772459235) (lf 3342663)) (node (lf 3422855203) (lf 98531217785703672605851654) (lf 1639370194860933196) (lf 17046757502))) (node (node (node (lf 40134925950981) (lf 13893107776) (lf 40134925950981) (lf 40134925950981)) (lf 8560118009301034123400) (lf 14027399313) (lf 16577781975)) (node (node (lf 29138736029715) (lf 139653010145376) (lf 29138736029715) (lf 29138736029715)) (lf 1466531) (lf 123709890863261) (lf 3260687)) (node (lf 120956816408716) (lf 11732417495893667069982) (lf 1062975421309026468) (lf 3244383)) (node (lf 55528894275589) (lf 128106595147973) (lf 15906676941) (lf 16912678936))) (node (node (node (lf 110512261243017) (lf 14362894422) (lf 110512261243017) (lf 110512261243017)) (lf 1062946280492531852) (lf 50583239802948) (lf 141304224653533)) (node (lf 84023517438318590189256710) (lf 30239992635415) (lf 140202833862875) (lf 3244321)) (node (lf 10671579287) (lf 1153027619828400288) (lf 1908841) (lf 10201653272)) (node (lf 12148056197) (lf 876635) (lf 16040960177) (lf 2064540)))) (node (node (node (node (lf 1335443) (lf 13087703092) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 14832771277) (lf 811059)) (node (node (lf 1695889) (lf 688207) (lf 1695889) (lf 1695889)) (lf 11879702697) (lf 9076798001593970114710) (lf 1153061708850118878)) (node (lf 88520954929289) (lf 106115288719513) (lf 9445746397716005126304) (lf 3326269)) (node (lf 123705863938201) (lf 97926681079912863791333380) (lf 15638012073) (lf 1106004))) (node (node (node (lf 882795696314450053) (lf 13893025846) (lf 882795696314450053) (lf 882795696314450053)) (lf 468400752277372936) (lf 1958095) (lf 974951)) (node (node (lf 10805715081) (lf 15301640276) (lf 10805715081) (lf 10805715081)) (lf 3691421747) (lf 14698569883) (lf 3252619)) (node (lf 10537361555) (lf 16778608794) (lf 8634112179769926238370) (lf 3260747)) (node (lf 11208532131) (lf 8486430125394151096454) (lf 1941739) (lf 100065759117336))) (node (node (node (lf 40134926082057) (lf 125357211287616) (lf 40134926082057) (lf 40134926082057)) (lf 1400995) (lf 6107603027) (lf 2056315)) (node (node (lf 46730922074117) (lf 16913317990) (lf 46730922074117) (lf 46730922074117)) (lf 33538661720085) (lf 1008927827197264028) (lf 3195157)) (node (lf 2214846487) (lf 35738356260897) (lf 61029808136231) (lf 3178861)) (node (lf 11342749859) (lf 128107668906181) (lf 69826438324271) (lf 12215091254))) (node (node (node (lf 10537279629) (lf 15302418532) (lf 10537279629) (lf 10537279629)) (lf 1433647) (lf 50583239688212) (lf 139105000063196)) (node (lf 100615985504407) (lf 531458844581576726) (lf 9371954918371161129118) (lf 3227941)) (node (lf 53328528793625) (lf 680003) (lf 7047274569) (lf 11275395112)) (node (lf 8412526037914533249156) (lf 1794253) (lf 17248919761) (lf 105564391079976)))) (node (node (node (node (lf 1089541) (lf 12080283700) (lf 1089541) (lf 1089541)) (lf 6715398561535624495238) (lf 15906611405) (lf 2023651)) (node (node (lf 1695903) (lf 15033172047) (lf 1695903) (lf 1695903)) (lf 12953460911) (lf 123709622395033) (lf 141304359002305)) (node (lf 119309428007063) (lf 101716973658265) (lf 6913040483) (lf 3350935)) (node (lf 106113677861009) (lf 125907840311429) (lf 7449960547) (lf 15033491552))) (node (node (node (lf 319495) (lf 125356540198966) (lf 319495) (lf 319495)) (lf 128104447402149) (lf 53331750363153) (lf 8523800663)) (node (node (lf 1543675923) (lf 123159664394326) (lf 1543675923) (lf 1543675923)) (lf 3691405331) (lf 53332555817045) (lf 3326211)) (node (lf 981871590655615122) (lf 21206900788) (lf 486445941139456068) (lf 3342673)) (node (lf 8338730055520019054755) (lf 40136939708425) (lf 16980484325) (lf 109961363914776))) (node (node (node (lf 84122371432581) (lf 13422362691) (lf 84122371432581) (lf 84122371432581)) (lf 15771984035) (lf 14698602707) (lf 16980599019)) (node (lf 10182981044251920580612) (lf 32988905898004) (lf 69825498701911) (lf 3211543)) (node (lf 6375596059) (lf 35738289143840) (lf 4353927054535982366758) (lf 3260783)) (node (lf 15369281699) (lf 8560226109437932765320) (lf 17114718443) (lf 13423050824))) (node (node (node (lf 112710479093893) (lf 2064579) (lf 112710479093893) (lf 112710479093893)) (lf 4228243495) (lf 531476438915366982) (lf 69827243663423)) (node (lf 118209782210711) (lf 100617327796375) (lf 53332689952801) (lf 3227943)) (node (lf 53330676293657) (lf 1728707) (lf 7047258153) (lf 12214919222)) (node (lf 30239724216359) (lf 1794243) (lf 1071986469257216176) (lf 11274936360))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2376240861905ed 0x237e07584e10686 0x80c2ad861705e9 0x1006200801c91c3) (w 0x238e2c68217049d 0x23960cd818b0145 0xa4c36487690e0d 0xc841b748e7811e)) (q (w 0x2436086be91d3 0x1ad43b387348d7f 0xe3c475c00907e2 0x23be15b82da91db) (w 0x1ad2478c45f092d 0x1b2a35ac0090d6e 0x2404786b30ed6 0x23ce03b82748d6f))) (q (q (w 0xb6247ac17f06bd 0x191447048f78396 0x170c0f8854a91c3 0x23ee1c1847291f3) (w 0xbd247ec1c105b1 0x69405148ff8406 0xaa41b549018322 0x24160dd82249207)) (q (w 0x1b4a483c0770175 0x1cbc360c08f0d82 0x156c30b82f88da7 0x4d419a49098c8a) (w 0x1b243b486c29217 0xb9a486c08f00ba 0x15e4448490f83e2 0x244e0d080a29223)))) (q (q (q (w 0x156a48ac1eb05c9 0x137c28249178406 0x5bc06381009233 0x14b42c485648203) (w 0x247633186309237 0x19ca48fc2c705c5 0x1dac39949218cba 0x248e04783f10d96)) (q (w 0x165418f81eb0499 0x249e2c88824924b 0x28a494c44b0a35 0xf8a495c7971132) (w 0x21ac00e492d8896 0xc7c190881290d7 0x24c63148676925f 0x24ce19082a1048d))) (q (q (w 0x24d60f385950495 0x91a49bc5cd0ce5 0x24e615081e30636 0xe9a49dc45508e5) (w 0x24f61f183e1082a 0xb8249fc5c70ce5 0xa74051494183b2 0x10c421983e29287)) (q (w 0xa74109824e928b 0xc0c311830a928f 0xb724a5c2131293 0xdf41f0494d856e) (w 0x254600e894f86f6 0x150a4a9c64d0d21 0xcd24aac51f0ae2 0x256618389578c3a))))) (q (q (q (q (w 0x256e1d9864f0925 0x1b8c395c7610e55 0x257e2f1869092bb 0x9424b0c2170499) (w 0x25960f18963854a 0xb9a4b3c5bf0a95 0x14b42a4496983ba 0x25b60ed824c92d7)) (q (w 0x25be15281e704a1 0x9424b8c2130145 0x146a4b9c24f036e 0x13440cb844b093e) (w 0x25de330840492eb 0xa5c05149798cbe 0x25f626f868892f7 0x25fe164813512b1))) (q (q (w 0x2606331866911b5 0xcd24c1c197024d 0xce24c2c3451302 0x192c349498784ae) (w 0x262e34e898989e2 0xd924c6c5bf10ad 0xabc1b7498f855e 0x264e2cb824e9323)) (q (w 0xfc24cac58f10b1 0x14c42a549978e66 0x266e0f182e69333 0x267633a84d10f61) (w 0x24824cfc3b3092d 0x170c2a849218d3e 0xcca4d1c1e71343 0x242c05149a584aa)))) (q (q (q (w 0x114c24849a7934a 0x26ae353893e9353 0x91a4c1c49f1305 0x1a9c45a49ad852e) (w 0x18343098688935f 0x1a34303868a9363 0xb6c30c84728d17 0x12024d9c0d90d1b)) (q (w 0x12d427b49b588aa 0x167c29f49b782e2 0x29c1b049b98b3a 0x18ac2b449bb8152) (w 0x25da4dec3b312b6 0x19e433a85b50b8a 0xee42c783b492ef 0x27063b586b2937f))) (q (q (w 0x3a410482070d6d 0x15024e1c2f705ea 0xecc24949c58a3e 0x1cc41f849c781f6) (w 0xa7c05146b18d62 0x19744af42b38566 0x158c312869092bf 0x272e29785489393)) (q (w 0x12324e6c0f70145 0x158a4e7c4ed08be 0x17ea4e8c5dd0a66 0x16fc33849d38b6a) (w 0x1abc3b486d493ab 0x93206fc00901be 0x1d8438d46d583da 0x1c6e04783510d9e)))))) (q (q (q (q (q (w 0x23a60cf82ad11d1 0x275e20f85a50809 0xb7a4ecc2c90669 0x10644bc49db81b2) (w 0x8ca4bbc9770ce6 0xbe24bcc5750406 0x23fa4eec03d007e 0x161c2b448ff8c8a)) (q (w 0x277e296864f0766 0xe8a489c18f1225 0x152c2a6841b005e 0x9ca4f0c1ed049a) (w 0xea42b649e384b2 0x38408749e58ba6 0x27a61ce854c93cf 0x233a4f5c0570221))) (q (q (w 0x20413a49ed8d4e 0xfc435d873693df 0x1cde10783048d77 0x5424f8c117048d) (w 0x108e0ca86790846 0xb724f9c28d06c9 0x36423949f581b2 0x27e6040815093ef)) (q (w 0xc1a4fdc5890a95 0x23624fec0fb0632 0x15c08a49ff8c6e 0x280e07d83069403) (w 0x24ea502c38908ed 0x18542394a078712 0x5fc0874a098a86 0x283607d84929417)))) (q (q (q (w 0x14fa507c6270c3a 0x11542374a118a3e 0x1cd639a83f09427 0x152a50ac63b1089) (w 0xc6c1704a178b0a 0x16442a442e183d6 0x11542384a198732 0x287610b83049437)) (q (w 0x33250fc5d113dd 0x2041394a2181ea 0x289628f85589447 0xbda365c6cb011d) (w 0x11c2513c0e70c8e 0x28ae16e8a298c32 0x2532508c3891421 0x38c35b4a2d8396))) (q (q (w 0x18442384a2f81ca 0x149429388ea9463 0x28d606c81149467 0x17fa51bc62b0ad9) (w 0x10fc1e54a398b4e 0x28f615b82f89477 0xc3251fc5ad0ced 0xb0c1734a4183f2)) (q (w 0x1ce639c83f09487 0x13da522c31b05d1 0x291e249849508be 0x1352524c3151295) (w 0x52c0a384af0842 0x19cc25789d69497 0x12be313837f0cea 0x275e32485350c61))))) (q (q (q (q (w 0x293632485e30ac5 0x11ba363c7670d8d 0x1bc1274a4f8706 0x294e06c818294a3) (w 0x22392c7670e49 0x542357c7690d5e 0x11fa52ac0770326 0x159252bc45b09b6)) (q (w 0x95c0df4a598b16 0x75c12b826a94b7 0x297e0f6854a94bb 0x298607084d90921) (w 0x364514ca2905b5 0x29962968a4c94c7 0x1242533c5e30d1d 0x19c36a4a6981c2))) (q (q (w 0x29ae20184d48dab 0x11ba536c4550905 0xc844c84a6f8c22 0x1a5c30e86949323) (w 0x1a5e15689428d2b 0x1e324a1c2b705b1 0x1ff2538c7770b06 0x15dc40549119222)) (q (w 0xf6a488c9110b06 0x3842404a738706 0x27fe31a89fe94eb 0x25c253bc31706d1) (w 0x25c6183830501ee 0x150a482c2551209 0xcca235c61508d6 0x7941394a7984b2)))) (q (q (q (w 0x12cc19a4a7b80fa 0x29fe1c1855094fb 0x23da540c1cb05b9 0x179c34a48f7856e) (w 0xdaa285c50b1202 0x260c3b7490182e6 0x2a0e02280430ee6 0x18021d3c37b074d)) (q (w 0x1dc0a34a858b92 0x2a2615b82f4950f 0x20ea483c44f120d 0x29f2545c6390c76) (w 0xadc47f44b18962 0x2a3620f84d494fb 0x285253fca7f08ed 0x18a41984a158c6a))) (q (q (w 0x178c4e44331866e 0x3640e08a2a866f 0x2a3e23e855c9393 0x49a367c7610d9d) (w 0x4a2548c0e10096 0xecc24a4a9381c2 0x1dac37a4a958c9e 0x123c31084948deb)) (q (w 0x1b243b486ea891f 0x2a5e0478183092b 0x159254cc5d30ad9 0xef423f4a9b8b0a) (w 0x125404743bd8a06 0x14b42c28548892b 0x2a7e235846e953b 0x139e27384e51245))))))) (q (q (q (q (q (q (w 0x28aa550c0d911dd 0x3640874aa381b2 0x29e63358a78954b 0x11c1814aa78592) (w 0x28c554c2c9008a 0x2ab62bf88569557 0x11c3d7864d0619 0x10841384aaf808a)) (q (w 0x298c3d84421883e 0x194c07f830694c7 0x1ccc3b5875a81ff 0x144a399c3f10bb6) (w 0x1364344444d889a 0x241e03589069563 0xcca559c66b0665 0x34c35b4ab584ae))) (q (q (w 0xaac14d80a2956f 0x112c24c85108537 0x185c16e4ab989e2 0x16ba55ec5411577) (w 0xfc439887690eae 0x16be30b854087e3 0xb6a398c5c904e1 0xe242a34abf81b2)) (q (w 0x2b0e1c483c69583 0x8d2562c5850ac5 0xc5c1b24ac78406 0x2b2e19083649593) (w 0x22566c061048d 0x19a434c46b38d66 0x2b46351836a959f 0x270600489c10dbd)))) (q (q (q (w 0x1b8c367c6cf011d 0x1154073848095a7 0x193c1d9856295ab 0x2b6628f855a95af) (w 0x40256dc6a306d9 0x10d44db4101808a 0xede1be83b6936f 0xed2111c0470445)) (q (w 0xdf41dc43b586fa 0x14de1c085368773 0xe821d2c37b0749 0xdfc23243a186f6) (w 0x13de21a84f688cb 0x87a112c0470449 0x11c110421f808e 0x40e02281028443))) (q (q (w 0xe8a038c04300e1 0xf407743a386f6 0x3c601e80f081df 0xeba1d6c0410759) (w 0x1041d843af8082 0x16601d80588763 0x17202dc03b00b5 0xdcc1ca405d8076)) (q (w 0x13a621684e8872b 0x176a275c42d09d5 0xdcc1cb45db885e 0x11062148440872f) (w 0x82a295c3790a55 0xf4076420b807e 0x83601f820c81db 0x251a492c06f1249))))) (q (q (q (q (w 0x164c4b74947862a 0x25a6162896892df 0x26fa56ec2c91349 0x15c44e249bf86fa) (w 0x278e2de89e2938b 0x2562568c2a915a1 0x134c21149598592 0x26f632789bc8847)) (q (w 0x24f2486c03b1219 0xdec4bb493d929e 0x25de1bc8a32929f 0x142a399c42f0e65) (w 0x191c46f450b8d5a 0x269e16489a691bf 0x28ba4f0c01113c1 0xc644b84a2f807a))) (q (q (w 0x270e32189c292e3 0x2235cc6b90011 0x1b3404740098d7a 0x1b26364808e8d7b) (w 0x14aa047c6d1011d 0x1da43a5452b8eaa 0x1b263b486c88d9b 0x1c3a368c76b0dad)) (q (w 0x1dac39146d78ed6 0x1c8e3b587428e1f 0x265a359c76b0d65 0x1dac29547438ed6) (w 0x1ca63b387288a57 0x1b8236cc7670db1 0x1d9c37b46e18ece 0x1bfe3b386fe8def)))) (q (q (q (w 0x1d7a37cc7610df1 0x1d8435c474b8ec2 0x1cb63a9872c8d73 0x23a004c7530011) (w 0x1c7c36e408f8ea6 0x1b9638f86e48dbb 0x1bf2374c71f0dd1 0x1c7c38146fd8e3e)) (q (w 0x1c2e38f870a8e07 0x1c7238bc71f0e2d 0xe0400e471d8e3e 0xdee1bd801c8703) (w 0x721fac3f50039 0xdc400e437f86fe 0xdf61be801c86e3 0x721ffc3ff0039))) (q (q (w 0x219400e471f8f0a 0x1d56433801c8ea7 0x723afc8610039 0x220c00e47618ff6) (w 0x1da643b801c8ecf 0x723b5c7dd0039 0x21bc00e478590f6 0x1fee40b801c8fbb)) (q (w 0x7240bc8490039 0x1ef400e48319062 0x212643f801c8f7b 0x101200ec8730039) (w 0x4420240198032 0x6e00d84048023 0xeb2202c7890809 0xdd41d743ad86ea)))))) (q (q (q (q (q (w 0xec61ba83b0875f 0xeba1d6c42b0759 0x10ac1d843af8856 0x1d563c987548763) (w 0xed21dbc433076d 0x10cc1dc43b58866 0x1e2602389048773 0xdf21b8c78706e1)) (q (w 0xe438f437d8092 0x1d4e3c887528e3f 0x26fa202c7930809 0x1e343af48618866) (w 0x1d863bb87608ebf 0x1da23b3c7af0ecd 0x1dcc3b547698f46 0x1dce3d387848ed7))) (q (q (w 0x21aa3c2c79b0fb9 0x1dec3fd47978f2e 0x1fee3c188168fbb 0x1ef240bc77f1061) (w 0x1eac42447bd8ede 0x763cf801c9063 0x1fea424c64715a9 0x440fb48658032)) (q (w 0x9ac2db85c30036 0x1d54051486784e2 0x1da2435c25504ae 0x21be2e185b70036) (w 0x44439c0190f2d 0x21de44c825704b2 0x159e2b3861f0ad5 0x1faa43dc2b705ed)))) (q (q (q (w 0xcc243fc7d30396 0x188c4ab4883826a 0x255e290861a920b 0xcca4cbc0610175) (w 0x28ce16489bf8cd2 0x2b7e15c82bb0d69 0x2b8609c866d13b1 0x2b8e035844f0175)) (q (w 0x2b9616882cf07fd 0x19b409e84ed0975 0x2b9e33684ba89db 0x29e61688a790031) (w 0x2ba612b8ab30035 0xccc575c2570441 0xc0c183861d0ca2 0xa8456543038592))) (q (q (w 0xacc07b83029597 0xc5c56583650532 0x6fc30f83048533 0xb2412b81d7041e) (w 0xdc43a986b695db 0x23242bf880695df 0x19242f4856295e3 0x152c20d83a295e7)) (q (w 0x1b4c1d84af58a9a 0x7ec5174af78856 0x6c4394af983fe 0x26a626c89a890e7) (w 0x2bee00d80190ed5 0x2bf600d80190f79 0x4257fc62b0919 0x19e432f86610ba2))))) (q (q (q (q (w 0x1d8c2ed4b018cea 0x6c4324b03811e 0x17442de884f1602 0x219633a86610cf2) (w 0x6c00c80110ff5 0x6400887dc9603 0x17143308b058036 0x207433c86750b6a)) (q (w 0x2c2622c8470960f 0x312585c0190ed1 0x8d2062c45901c6 0x28dc24b4b0d809a) (w 0x1440be8114946f 0x13742718922961f 0x2c4e2e386789623 0x160458ac3891411))) (q (q (w 0x15d428f855c962f 0xeba58cc6450406 0x25f258dc6bd0e52 0x72455b497d8c7e) (w 0x130439c4ab78386 0x2c7e35f8b1d897e 0x23aa590c3890a85 0x205a591c0d301b6)) (q (w 0x20dc00d80110032 0x2c9e0708110964b 0x1cea582c81d1609 0x1af2594c4410d62) (w 0x3c2595c3470692 0x174c2b14b2d89c6 0xec0884b2f8752 0x4457d4b31807a)))) (q (q (q (w 0x2c064278b0095f7 0x1cfa439c01110e5 0x161c2a44b338dca 0x12fc2384b358732) (w 0x2ccc2204b3788ae 0x6c00c87609667 0x7e454c4b398022 0x2ce64008b389533)) (q (w 0x1a1259dc3d70a95 0x1a2259ec42f085a 0xe5a59fc15902b6 0x11642388473081e) (w 0x1b2436587210d66 0x27064e080f09683 0x3c25a1c45508b2 0x12ac2384b4589be))) (q (q (w 0x58c0874b4788ae 0x5ec1b04b4982ea 0x1d342744b4b8522 0x173433b474d8d66) (w 0x21725a7c8d5169b 0x227a5a8c6a90d36 0xdcc2394b538d4e 0x115c30d4b5586ee)) (q (w 0x11c420784c296af 0x1d4427484551276 0x2d1c36486cf0e82 0x1aec3a384c28e83) (w 0x11c420784728e8f 0x24ea5adc74316b3 0x10b42834b5d872e 0x2438a4b5f8852)))))))) (q (q (q (q (q (q (q (w 0xdfc1c086308e2b 0x2d8e026811496c3 0x2d96205840908ed 0xca24f6c69b13d9) (w 0x2d9e17382e90582 0x2da6160830f05c5 0x44a111c2230515 0x15725b5c03d0076)) (q (w 0x12fc2824b6d8a4e 0x2dc602b823496df 0x8da5b9c27d0d0d 0x1d1a5bac2330046) (w 0x2d1c238874796b2 0x7e40e08232968f 0x197c3308afc96ef 0x5ec08a4afd8f86))) (q (q (w 0x1ad45954b7980a2 0x2dee15c82bb0392 0x5dc5bec161021d 0x2e060e2854096ff) (w 0x2e0e1a6834b0d95 0x2e1632f86611609 0x26d25c3c5bf0fd5 0x445854b898c72)) (q (w 0x2c2e45285c50036 0x2c2a5c5c5c51601 0x19845804b0b8b7e 0x171433c4b8d8cbe) (w 0x2e461c1854e971f 0x197c3e1801115f9 0x19d42e28afd8cc2 0x22644394b938cf2)))) (q (q (q (w 0x20c25cac66110e7 0x22b400d80110032 0x2e6603e8830972f 0x8da5cdc0810849) (w 0x6b411b4b9d8502 0x1f401b4b9f8472 0x1340e682389743 0x2e962c883a29747)) (q (w 0xbda5d3c17b0d79 0x267a5d4c2f515f2 0x117c318499f8c9e 0x21d43d089229757) (w 0x2d5449147a19146 0x161c2a54bad9662 0x148c5c04baf8a5a 0x2ec64ee877c9703))) (q (q (w 0x2ece1bb837308dd 0x2ed6214842d0a05 0x2ede148817b06c5 0xa522ebc5d70d0d) (w 0x73450447098e12 0x86c2b24bb98726 0xd725ddc6510a6a 0x8da5dec28f068e)) (q (w 0xea424b4bbf85e2 0x2f0e2788a669783 0x2f1639a85230d69 0x2f1e11981f90609) (w 0x14fa5e4c6150ab9 0x75411a4bcb8a42 0xa0413e8232979b 0x2f4622c861a979f))))) (q (q (q (q (w 0x2f4e0ab81630a09 0x23e25eac45908e5 0x167c30d4bd78a5a 0x3f4230895a97b3) (w 0x2f760f882e897b7 0x2f7e29f861508dd 0xdba144c289043d 0xe14491436f8552)) (q (w 0x1a125f0c477166e 0x2f8e31f847f165e 0x2f9631f84df0d09 0x2f9e1a286410d11) (w 0x2a125f4c203046d 0x1aca542c2ab0892 0xdea5f5c2bd057e 0x27325f6c2cb059a))) (q (q (w 0xc5c1828307043a 0x2fbe3098686939b 0xeb25f8c44b07c9 0x72c2a146d38da6) (w 0x2fd6394873497e7 0x2aec5f94bf7875a 0xb241834abb8396 0xadc1a282f697e7)) (q (w 0x25ee158897a97f3 0x2fee16881370669 0x20c455ac2cf1569 0x73c16e4bfd97f6) (w 0x1acc39383ac97ff 0x300e0bc835e9803 0x164c4b34c058686 0x30262968568980f)))) (q (q (q (w 0x302e0ef81f30801 0x19cc4a786250a91 0x1a0c2834c0d8b7e 0x2aee06c8aba981f) (w 0x19ca608c0d91459 0x5fc1b04c138cbe 0x305e01a83a2982b 0x2c8e25f84c11645)) (q (w 0x120260cc3a90909 0x306e0738a270c32 0x156260ec5330c61 0xa341234c1f8c2a) (w 0x3842474c218096 0x309632d89229847 0xbd2613c0c301d9 0x115423f4c299362))) (q (q (w 0x309632c8c249857 0x3fa60bcc170a91 0x3fe2498a470c5e 0xe8a616c4d90a0d) (w 0x14c42a6854b0b96 0x19dc312854a8a63 0x30c60e082e6985f 0x30ce33a85f50ced)) (q (w 0xb2c328821b0619 0x3840b9812c986b 0x18ac30f8a0c986f 0x30ee05f80ec9873) (w 0x2aea61ec1cb0465 0x2b7c30d4c3f8712 0x310e2d782d89883 0x1acc56f80cf05b5)))))) (q (q (q (q (q (w 0xd8a622c6cb0d7a 0xb62623c2910302 0xadc1ae82f50452 0xd143208a888453) (w 0x2efe5df81129893 0x312e06880d70d65 0x31361c1845308dd 0x1ada627c1c10a99)) (q (w 0x26ca628c1ff03f6 0xeac23f49b38712 0x2f265e4847e98a7 0x315605580a70a0d) (w 0x315e2f186490d21 0x316627886a10d1d 0x152a532c58514c9 0x316e29685c303ce))) (q (q (w 0x14b44ef828915ad 0x317e0c480a298bb 0x1592630c2a513dd 0x2b5a631c5dd0a66) (w 0x317a632c5dd0a66 0x171433b4c5f8332 0x16145eb4c6789a6 0x31a60e386b497af)) (q (w 0x31ae16c86170a85 0x257e34d864912bd 0x4bc095816b12f5 0x31b618c8217049e) (w 0x31be097816b0255 0x4b2638c31911c5 0x1c6a639c31901ee 0xc644b04c758152)))) (q (q (q (w 0x31de2f5869092c3 0xe5635787210729 0x19e24e6c6511399 0x31ee2d68c79897a) (w 0xc2a63bc64918ed 0xab414e80a301ee 0x14845e242ad8642 0x2f1632c861a8617)) (q (w 0x31f623986150a7d 0x72c15d80cf05b9 0x11432588f098ff 0x23c61ff878506fa) (w 0x3206331866d172d 0x114c3088ab10975 0x163c1d9856a9907 0x1944110456b8c9e))) (q (q (w 0x1f8c57d4c85843e 0x2bee16183348fc7 0x7b40ed837d0ad1 0x160461f4c878a5a) (w 0x3226165837c987f 0xc22645c00f0441 0x1a4a646c2cb0436 0x40a647c4ef0cce)) (q (w 0x5fc500416f82de 0x19cc312854e9923 0x9424a7c5bf129e 0xdcc23a4c9380da) (w 0x1bc128447586ee 0x10dc21a868e992b 0x326616387fa992f 0x1b2c64dc4e30d11))))) (q (q (q (q (w 0x1a4264ec6411706 0xecc1f04c9f8bce 0x328e62f83649943 0xe9a652c5d30acd) (w 0x1cec220441b8836 0x32a625e8674994f 0x250257dc66315f5 0x7b41284941858a)) (q (w 0xd1c2ec86869957 0xa846514cad8c7a 0x328e16483050426 0x5320b7c0c702dd) (w 0xb2c39b4caf80ee 0x32c60f282508e6f 0x93a659c2a300c2 0xc1265ac249005a))) (q (q (w 0x11c1844cb78426 0x7a41bf4cb9808a 0x26dc24b4cbb83b2 0x25f4308847e997b) (w 0xe344754cbf89be 0x10fc1e64cc1870e 0x331609b814e9987 0x331e21f81810a11)) (q (w 0x332623080fd092d 0x85c2b385f30491 0xda414e8c5e8be7 0x18bc246429d86ce) (w 0x333626986789997 0xed265bc2c9196d 0x23ec2a643b58092 0x281247dc51d0c2a)))) (q (q (q (w 0x16246044ccf897a 0x272e2ca89ca9813 0x1b52668c6570ced 0x13745fb46d58b2a) (w 0x194c0b74bf789be 0x2b360f28acc99a7 0x302266ac2c90609 0x152a66bc2170ca2)) (q (w 0x307c241461f8c3e 0x10940a1813e983f 0x98413383350176 0x1d40068035005a) (w 0x99e2de8678827f 0x22c400d80190ecd 0x33662de8672884b 0x2c8219cc2590671))) (q (q (w 0x4a2590c51f0ae6 0x2fc266dc0e102e6 0x442124bf1893e 0x1241db44259162) (w 0xee602483b8876f 0x3202430c04910c1 0x14cc5794c818cd6 0x33763548b1295e7)) (q (w 0x319254ec5bf1539 0x194c6644c658b16 0x28862308a209993 0x2bda276c46109d9) (w 0x170450c4af78082 0x2cd62968b349433 0x285a66fc2c705cd 0x194c5064a178a5a))))))) (q (q (q (q (q (q (w 0x31663258c58941b 0x2842670c6a3193d 0xa8c56645738ae6 0x31615f80c49423) (w 0xcda566c58718b9 0x172463043378c92 0x31862c48c8698bb 0x27824e3c49d138d)) (q (w 0xb3c57446d58daa 0x2ba618c8aec93c3 0x2d0a437c5c910dd 0x3c2984aed807a) (w 0xe561b983948a63 0x328a5a1c58518b5 0x10b45fb4c5b862a 0x307e3218c1e97ef))) (q (q (w 0x2bba588c42d1621 0x10b42734aef8e3e 0x306e3238c1a89cf 0x2372628c03f18a1) (w 0x18fc65f48dd8c8e 0x320e3058c82990f 0x31b2651c3731981 0x10b45a34c6d8b1a)) (q (w 0x1d062168740968f 0x2d0223ac47517c1 0x10dc2b34b4196aa 0x3440624be18866) (w 0x271e32989c6818b 0x2fda576c37715d9 0x2d545a34bf786ea 0x2b9e09c8ae6968f)))) (q (q (q (w 0x9642db85dd0b55 0x17242db8b96997f 0x25e61aa89789983 0xbe25fcc64117f1) (w 0x338e15b86450406 0xb3c29a81d714b5 0x33964d888fe94b7 0x339e0ee81ef1061)) (q (w 0x2e5a24ac4950309 0x87a674c5c10b66 0x189429a895318ee 0x31de32485670ac6) (w 0x33ae0e481c30d69 0x33b646a8345107d 0x33be36786e301e1 0x33c626585b51649))) (q (q (w 0xcd22d2c5a51565 0x33ce3368ab38272 0x2a8a67ac25504d5 0x33c267bc1c1097a) (w 0x304c5924cf1883e 0x1aa426584d319e2 0x152c20c8ba499e3 0x33c44214ba58a9e)) (q (w 0x33e60e08bce99e3 0x290a67dc25d0665 0x1440894cfd83de 0xa0c3424cff82fa) (w 0x1f413a4d018d12 0x341609c814c9a07 0x341e2be838918f9 0x33c66788cdd1085))))) (q (q (q (q (w 0x2044684c2c305c5 0x34363148ce09a17 0x2c4a5fbcbf70ab1 0x3445844d0f89a2) (w 0x344e06b8bb89a23 0x261a68ac0d908e1 0x261e09c866d15ca 0x2b962e686610ced)) (q (w 0x1d7a535c3f914d5 0x28ea68bc00b002a 0x24c41734d1980aa 0x19cc20f86749263) (w 0x34762e7801a9a37 0x219e13885c910cd 0x347e2e885bd0035 0x289a690c17f0f9d))) (q (q (w 0x16ec68e4d23856e 0x348669083609a3b 0x34960ef8d1d04e5 0x9ac2d681c10a81) (w 0x84452d4d2784e2 0x261c04089e094b7 0x31424f0c015001e 0x220c14d4d29817e)) (q (w 0x95c4f082711a57 0x347c6604d2d802a 0x5400789871a5a 0x2ecc06986b29a3f) (w 0x298653086889a5b 0x34be30b860905e9 0x34c6401857f116d 0x3c4c389e110cd)))) (q (q (q (w 0x6fc0ee8a5b002a 0xb3c12b85350436 0x5412b88830536 0x261c6958866837f) (w 0x278412b8015001e 0x9ca441ca5b05a6 0x5c41281dd10de 0x261c12b89e11a4a)) (q (w 0x5e4418015001e 0xbce17d860d05e5 0x1f2a17dc29b0e61 0x1fca398c8b701b2) (w 0x2502437c8250afe 0x132c00d49878636 0x193c51b49e189a6 0x34965208234946f))) (q (q (w 0x34ae15f80e305f1 0xb8a699c5c71159 0x34de1888d358582 0x325e32e869b192d) (w 0xbe269cc389110d 0xb0c4cd4d3b817e 0x34fe09b87549a7b 0x33026a0c2c30665)) (q (w 0x72c11a4d438b8e 0x351e0e08a429a8b 0x18cc31a8c971161 0x194c07d8bf29a93) (w 0x198c3394d4b862e 0x1aa415486009a9b 0x354607083029a9f 0x354e0ee81ef0ea9)))))) (q (q (q (q (q (w 0x22a40fc80e1146d 0x10dc47f82f505ee 0x157251bc433086a 0xc74684447b88f6) (w 0x10dc6a788ac9aab 0x353e4278d330862 0x340a6abc1e31489 0xc4c1714d0383ca)) (q (w 0xcc26adc2c31ab3 0x9840ee81ef1a7e 0x80c1794d3f9486 0x99613281469abb) (w 0x1f0a6afc1810d81 0x2bfc2b64d599ab2 0x35860f88a4295ff 0x35626b1cadf05b1))) (q (q (w 0x290a6acc2c102fe 0x22746648d539aa6 0x12f46ac850509be 0x10cc21a86630cee) (w 0x356645688a11a66 0x22c264bc64d192d 0x35664568c971ab2 0x19ca6b2c1cb1545)) (q (w 0x2fec3aa4d678bf2 0x95c13a866300fa 0xfcc3f18d3304da 0x34cc6b383fb07fa) (w 0xef45994d678cc6 0x28ac5098c3b0812 0x7046a484811132 0xd5c3444b338a06)))) (q (q (q (w 0x2ccc30c861105b2 0x3524282818102f2 0x228444e84df0382 0x34cc25e86769667) (w 0x5fc5994d698cc6 0x227426f8d690a0a 0x228464b88b105d6 0x77c3aa4b339ace)) (q (w 0x2a8c44c4c9783e6 0x34e42374d69897a 0x125c2478453093a 0x35a43e180fb1132) (w 0x325c4528677097a 0x7045998cc90ca6 0x356440e86631ace 0x22b46998433086a))) (q (q (w 0x22a42c584a09667 0xc8c47f8a370256 0x9d40f2802d1002 0x2fec55a875500fa) (w 0x22c41a28bf901c2 0xd4c69985f90d36 0x2ccc41b82b705a6 0x353c4568d490fc6)) (q (w 0x19cc1f983fb07fa 0x22b433188ad1a66 0x20042cb84a6992f 0x38444e8a37091e) (w 0x10cc21a887b144e 0x10ce3e182b71a92 0xd14458869b0d29 0x10ca21ac435086e))))) (q (q (q (q (w 0x2ccc41b8435192e 0x354a219cd4f115a 0xfcc33187e317f6 0x19ca513c3fb07fa) (w 0x289c40e4a378d36 0x19e2219c8ad0866 0xfcc3f18a2789a2 0x34cc35383fb07fa)) (q (w 0x280a219c8ad0866 0x1944354a038ca6 0x1e4c04f8097128a 0x8e40e588a4928b) (w 0x207401785831342 0x356c43582611002 0x27c04b804b054a 0x10dc2ff828d0f26))) (q (q (w 0x2cce41b8d330862 0xb6c67580d31131 0x207400f8adf05b2 0xa946ad886b1002) (w 0x1e4c3c7809f012e 0xb241998bfb10c6 0xd1459588370cc6 0xd8c0c087e306ba)) (q (w 0x109c1fd83fd07e6 0x17fc450828d0f1e 0x22c4354884f0d4e 0x10c469985fb0d36) (w 0x29f44544097886e 0x20dc10f843517c2 0xc3204fc8010142 0x284c30f889d01f6)))) (q (q (q (w 0x2ccc01b83830742 0xbac69983f3110e 0xb5c50d44359132 0x16c24e8239113a) (w 0x1b1c21a83bb128a 0x10c421b85ff051a 0x226400f81051a66 0x10d65f088a90af2)) (q (w 0x80430fc60f0ab5 0x10d435e8cad0bb2 0x109c5f088a90af2 0x30f2100c84f0f1e) (w 0x88450b88a50afe 0x200469980a103f2 0x138c5e981668143 0x10d41008b2b02f2))) (q (q (w 0x806427878f084e 0x137c4a2849d1139 0x6046638505110e 0x98409880a10402) (w 0x213c1468333066a 0x10dc2ff82a51002 0x1d5403e8d330862 0x19dc25e8ab517f6)) (q (w 0x1a9c45088b11a92 0x34fc40e809f0592 0x1a6c1528663156a 0x17ec354884f0bfe) (w 0x1f8c21b84311a66 0xfec1fe83f3012e 0x2843298304812f 0x137c40e832b113a))))))))) (q (q (q (q (q (q (q (q (w 0x19dc25e85051a7e 0xa341528ab504c2 0x5fc34d88b10bfe 0x2284354884f0f86) (w 0x10c469985fb0d4e 0x198c1648333086e 0xd841a288370fc6 0xfcc04b87c302fe)) (q (w 0x213c14683fb07fa 0x1a6c35388a11162 0x10dc2ff85fb0d52 0x25e2198d330862) (w 0x22b204fc0f30611 0x7ac6034097812e 0x80607084848143 0x19da130c1bb043d))) (q (q (w 0x137c4da43f38cc6 0xc14669894887f7 0x109e25e8a3e87fb 0x1ada218c07d029d) (w 0x1bec0e84433835a 0x7a417444358012 0x1ade35f872e886f 0x1d560fc80e11291)) (q (w 0x27f23c7c7170679 0x1f0e32987938592 0x313a400c38913ed 0x3644fb82dd0706) (w 0xc2240ec60b0c1a 0x171c33b48378592 0x141a431c663109f 0x32fa205c5050816)))) (q (q (q (w 0x112c1ed486b8a66 0x30fc44848878b16 0x30fc460489991a2 0x27d244ec88b1166) (w 0x2b9a450c1cb0c1a 0x228446948a588be 0x14cc3358cbe9153 0x22c63058d14915b)) (q (w 0x2d824a2c0d91415 0x12c400c8011080a 0xe7c2a849fd812e 0x12421cfc5cf03e6) (w 0x16f42124a3f936e 0xe6c6504b338996 0x25c4724be180ce 0x28e04b80a291cb))) (q (q (w 0x244a4d3c097134d 0x25c1594913812e 0x12be04b84ae8567 0xa6a523c097148d) (w 0x25c555429b812e 0x25c604b89709557 0xa62285c0970a15 0x25c00d4299812e)) (q (w 0x29e604b8a788037 0x4200cc0970031 0x25c4bd4011812e 0x273604b89cc92f7) (w 0x317a606c0971819 0x25c6364c3d812e 0x3fe04b80fe989f 0x253a62dc09718b5))))) (q (q (q (q (w 0x25c156494f812e 0x317e04b8d1e855b 0x3472433c09710cd 0x25c34b4c6d812e) (w 0x6fe04b81be8d2f 0x5a441c0971105 0x25c17d4017812e 0xa7604b829c85f7)) (q (w 0x13aa04bc09713c1 0x1592275c5090956 0x7e44a449e18bc6 0x132c2de8b38992f) (w 0x334e49f88929943 0x34762de84cb10e5 0x347e46784d10fe1 0x34ce45a84d10fc9))) (q (q (w 0x182c45a88011191 0x235461f88bc9a73 0x22c445e4d3f901e 0x30fc45d48b18c6a) (w 0x34fc44a4c3f91a6 0x203461f88929a7f 0x35261db848c987f 0x353e02280490925)) (q (w 0x3fc0708aa51179 0x27fc50a86330766 0x233c0bf8639118e 0x22f2552c63510ba) (w 0x2a9444a8057146a 0x18d442e88cf02fe 0x10945f68baa954b 0x2a742968a19073a)))) (q (q (q (w 0x2a025d5cc650f5e 0x2eac46a460d8c1a 0x36446d86630c1a 0x27fc50a8633117a) (w 0x129c31a8639118e 0x2aea552c105154a 0x2eac1c188d50afe 0x28543198663110e)) (q (w 0x231c24c89ff0766 0x22f446d86350c72 0x161460648878c6a 0x236c31a89ff13da) (w 0x2a9427c88871a7e 0xb4c1958635101e 0x1a6c4ea4887820a 0x13646548504954b))) (q (q (w 0x2e2e2da8b8a9757 0x293269fc01b0ebd 0x3840894a4d8b16 0x224c02b82c9060e) (w 0x354e31d86331086 0x134c26588771465 0x12f468a88390fca 0x197431d860b109e)) (q (w 0x359e1d98a649ab3 0x18dc45c88a111a1 0x35666ac88869ad3 0x235c6a98d671189) (w 0x221c08282d30656 0x35640bf86390c6e 0x234c45088ba9aa7 0x2032450cd591aa6)))))) (q (q (q (q (q (w 0x221c450880b12be 0x12f45a648a18c6e 0x2a726a9c60b1a2a 0x183442b4d598706) (w 0x216c06c865d1aa6 0x221c45088510fee 0x134c55389fc9143 0x1fa45a68c5f0592)) (q (w 0x18ec41e86330cba 0x354c30688c89aa7 0x233445a80d9100e 0x17ea306c8871142) (w 0xf2a450c5e30b16 0x29942fd83a90872 0x230a6a9c5e30b0a 0x22e2532c3b514ca))) (q (q (w 0x22ca6b3c68f0bc6 0x13c46b34d6b8c72 0x18dc319865d1ad6 0x183444386a11176) (w 0x6400887849acf 0x1a3c45084ef0b8a 0x178c2258bbb13a6 0x2a2c461865d0b16)) (q (w 0x18e431b8633118a 0x13443f648a18d42 0x1a3c22585e30a22 0x13c431b86330cba) (w 0x14463068499110e 0x235c2c583b3066d 0x1a8431b88a10a22 0x227219bc8870c1a)))) (q (q (q (w 0x197449b451194ca 0x199c6748d52913b 0x178c2c1805718b2 0x1a8444e88d71126) (w 0x228631b86390a22 0x197434785e31131 0x144427888a1187e 0x221c31986a1066e)) (q (w 0x18346b386390c6e 0x197434e8a66866f 0x18dc4058633101a 0x221c31c880509e2) (w 0x31da19bc3370c1a 0x1a8c1d985e30b16 0x183631a88bc8a23 0x144628886390fcd))) (q (q (w 0x6400d80110ee5 0x1a8c2f18952910f 0x33c4450c3371133 0x254e306863b066e) (w 0xb244818aaf1879 0x254c42086a319c2 0x18dc19b86350c66 0x1f5a4a9c60d0c76)) (q (w 0x254c306863b1142 0x228631b89530fda 0x254e2c1857f111d 0x183630686691141) (w 0x2d4433a84bd1161 0x18d4331833706a6 0x210a450c63511b6 0x1a7c44e48b19132))))) (q (q (q (q (w 0x299631b88d7113b 0x19d42dc84cb1615 0x22c429c869f1242 0x228431d833714ca) (w 0x235c2c2881c9163 0x22c4312865d0c6e 0x33c240ec8a10c1a 0x20746b4863b1132)) (q (w 0x22a2458c3371142 0x228440e88b10cba 0x18d43f8460d8c1a 0x22743f7481d8c1a) (w 0x227640e860d066e 0x64008801b0039 0x183428883369143 0x257c61f4511903a))) (q (q (w 0x22743f6881d0a22 0x1e12288c6370c1a 0x183600880190036 0x226240ec4990a31) (w 0x1fd431b880b0cd2 0x144440783370c76 0xb3464443378c6a 0x227623086308a23)) (q (w 0x301c52f8bed18c2 0x236c33185bf153a 0x1ebc31985890a5a 0xcdc4ff8a15042e) (w 0x22a631a8639118e 0x19da458c0e11289 0x22c41864a5f8996 0x231c1d985690c5a)))) (q (q (q (w 0x18cc50a82170c72 0x217446788bd0b1a 0x299631a89ff066e 0x22f453288011129) (w 0x18d430588a911aa 0x18cc18a8cd48c17 0x182c19b89ff042e 0x5bc186460b942a)) (q (w 0x5ac05a81aa9153 0x28a532c14b029e 0x22a419a4a678426 0xc32454c65d0592) (w 0x85c4544bbb8592 0x18cc54588c3118a 0x19d2454c6390c6e 0x32d42884a8b8d36))) (q (q (w 0x30fe31682170ad2 0xc5418286291131 0x33c43eb4899842e 0x18dc31c88c298b3) (w 0x32262dc854e98ef 0x316c65ac04719a9 0x17444794c5b862a 0x134c5924ce18546)) (q (w 0x257c3054b258996 0x5fc4f38bba99d3 0x210c319885b01b2 0x210c10b88bb0c76) (w 0x279e31d833719d2 0x7941518a1f0021 0xcd43b989a70272 0xb245538bfb155e))))))) (q (q (q (q (q (q (w 0x210446b87ed18be 0xcdc31a866913ce 0x279e31d86370c16 0x1594446852d1a71) (w 0x85c2c685e30ad6 0x279c46588bf107a 0x18dc30583370c66 0x31624f3c63b0c72)) (q (w 0xcdc30589e71132 0x1dca305c63b0c66 0x1fb244cc0130016 0x279c305884118b6) (w 0xcdc31986370c76 0x278c22384248c17 0x4dc3b381e5132e 0xa8c03b814d0272))) (q (q (w 0x260452d89a70336 0x13e43d787f11a3e 0x1a745e188a893cf 0x41431989e70cd2) (w 0x279e30583370c6a 0x4e405d8447172d 0xcd403e80610546 0x1fbc1648bfd134e)) (q (w 0x1a642f485eb11ca 0xb2455787ef09e2 0x279c46d86691152 0xcdc31a81050c66) (w 0x343c3eb43378c16 0x182c34e863b0bd3 0x210a454c337142a 0xcde19b88a90c76)))) (q (q (q (w 0x19a431b898b11ad 0xcdc4ff8c770c16 0x16342f18566866f 0x15b443085648c17) (w 0x22a633189a690c3 0x150a4f3c193134d 0x1fc252dc3890b02 0x19d468d86731666)) (q (w 0x7e41d48ca49787 0x18263048a5a98b7 0x252252dc0630255 0x4ba652c319042e) (w 0x1ac0514ce98326 0x34e60358ce899e3 0x25c24b6c20f12d9 0x86c2b44d539972))) (q (q (w 0x35a60f9854a9acf 0x241e1558193120d 0x1f4a6b5c97b11c5 0x6c3b44ca19942) (w 0x28a6b6c0110032 0x643de4d6f8326 0x35ce1cc854c9ae3 0x2e824b3c1e712cd)) (q (w 0x6340514d7580c6 0x106426a4d77833e 0x20420c81509af3 0x19a45fd4d7b8746) (w 0xab610b82ac9afb 0x22726bfcaf70795 0x285c01a876717da 0x1ebc2df8a9d0cc6))))) (q (q (q (q (w 0x18d446d4d818a5a 0x36040ef8a169b07 0x28543198d830b7e 0x360631a8639118e) (w 0x22546c1c907134d 0x22f433187f10c12 0x1ebc19b87d1142a 0x236c31a88d50396)) (q (w 0x329440746098c6a 0x231c50a80fb0c12 0x18d419b87d10c72 0x3ec65246099b02) (w 0x1d9c166889c9b03 0x17342a781df03e6 0x257c3e7454f8cc6 0x49a6c2c3370c12))) (q (q (w 0x362602f8d878326 0x426c5c4bd149d 0x257c3044d8d89a6 0x364625e85049b1f) (w 0x29526c9c5d10c19 0x171c51b4d9589a6 0xda6cbc669146f 0x295420b8419027e)) (q (w 0x4e402f807d0022 0xcd45fe89a7026a 0x1eac1648a33154e 0x36146c787ef1086) (w 0x1826304863b0cd2 0x35c6008801b1ae1 0x8826c2c1370199 0x2ad45dd8d8f84aa)))) (q (q (q (w 0x27fc31986691466 0x210419b87cd01f6 0x18dc3048c770c76 0x28ce18c8bf293ff) (w 0x18ec420879313fd 0x18cc63b83370f9a 0xf7a19bc6090c6e 0x359a304c02d006a)) (q (w 0x197c60e47938a6a 0x3f451f80cc93ff 0x332251fc2cd08c2 0x118407e80cd136e) (w 0x3326090830698ef 0x359e328821d0619 0x54401b84d30741 0x366e48580a29b33))) (q (q (w 0x33245254d9d9ace 0xb240798137019a 0xcbc09f89a69b3f 0x2a34433841704ea) (w 0x51c09a813909aa 0x367c418807d02a2 0x28a197cc5f0592 0x27fc0084da180be)) (q (w 0x134c09b846516c2 0x198c52a81470996 0x269c03b819318be 0x368e33182c90ca2) (w 0xc1a197c28d065d 0xd450b4da58ca2 0x369e54e85bf0746 0x128407d82c91b49)))))) (q (q (q (q (q (w 0x36a60bc85049b4b 0x426d5c38b08dd 0x54426584d310d6 0xb240058d9d00e6) (w 0x2a7c50240738cc6 0x148c5914dad8712 0x150c6d68b170a42 0x1da458bc1cb0712)) (q (w 0x1d4c5388d7b153a 0x1d7c3b083710e3e 0xb2432887dd16c2 0x1e4a1b8c0730cc6) (w 0x317c1b8471f8b0a 0x128407d866317f6 0x5421b8cda50242 0x44591c4d300fe))) (q (q (w 0x369a6bdc6610cbe 0x36be2df867709a6 0x15a26d8c5c704e1 0x36b44694db38b0a) (w 0x106401b81c103e6 0x51c25e84b309aa 0x160c6ce807d14aa 0xb2444987ab1062)) (q (w 0xdc5bb830c9b6b 0xcbc03e81510832 0x1eac4188c810b06 0xb2425080fb1126) (w 0x20346da880d1b3e 0x19446cf84a101f6 0x484091837118be 0x1944646432f9b4a)))) (q (q (q (w 0x134c435887286e3 0x198c4958a550996 0x242c08f8d6716ef 0xcbc6d282c90cc6) (w 0x323419788ba991b 0x2d3420c84d6865f 0x14b4318845f153a 0x1f842c18b170fd6)) (q (w 0x1f7c3e987db0ee2 0xf045ce4c8d8942 0x25f4643868b184a 0x10ec1ad817906ae) (w 0x137c66385030a0a 0x36d625e884e9b4b 0x32363318c8d0fc9 0x36de54e84191b4d))) (q (q (w 0x1af4595828f06c1 0x36ee6db8b4c9b73 0x19441648c8d0fa9 0xcbe19787ef065e) (w 0x2cdc5ac86590e69 0x5e41ab8c3b12fa 0x10245fa4c8d88aa 0x140c32c865b075e)) (q (w 0x137c4be8c871426 0x32fc265860c97eb 0x1045368798997f 0x321c4364dbd807a) (w 0x2c3c24dbf86ea 0x241c6e0c9a70026 0x368a6e1c66318be 0x2e24070830d008e))))) (q (q (q (q (w 0x12743288dc309be 0x241c4954dc58592 0xb24331890b15ba 0x19644be4dc59b8a) (w 0x37263318d829b8f 0xcbc6e28dcb8f5e 0x2c6e2158b1a9b8b 0xb6a6e6c4df1855)) (q (w 0x373e61d80ed0186 0x373a601c3491805 0x37345c483af12ba 0x32346c8495d89be) (w 0x1f466486e502a2 0x20c4070872f0e52 0x37346cf8b89075e 0x21f445588c509be))) (q (q (w 0x236c45d82c918be 0x19442a982eb020a 0x22ec4ae88c49b23 0x37146c888db1806) (w 0xeec2a982eb020a 0x15026c8c32f093a 0x2f942bf85210b3a 0x2d3432c87eb10fe)) (q (w 0x102c25e84bf0e86 0x1ca43728c8d0a0a 0x2e241d787270e5e 0x1f9c33184df1b9a) (w 0x1fc43e987db0fc2 0x1f9a6cfc7ef0fca 0x1f944aecc0312ba 0x4146c88d9f0fe2)))) (q (q (q (w 0x12741dd855305d6 0x309c30d4d91865e 0x2f944be859f0692 0x12fc3a14c278cb2) (w 0x2c6a6e2c5050816 0x5e40c08c8d177a 0x1ca43728c271b8a 0x2e241d787270e5e)) (q (w 0x207c26f84551b9a 0x206c41587f31042 0x12746c88779102a 0xbac082832f0776) (w 0x2c00e432f8aa6 0x36544504c8d8026 0x198c19a8aa70272 0x3ec6ce8d918592))) (q (q (w 0xb2446686630942 0x360c3f48c5f191a 0x23343318c5f191a 0x1cb43804c8d8fd2) (w 0x22a2106c20d0762 0x3232396c79f1b22 0x1b5c19e432f865e 0x2b12454c1830dda)) (q (w 0x195c2e986310912 0x138c0ac8b3f0d16 0x128432882c91152 0x213458b88570a5a) (w 0x160c42e88470f02 0x8da454c8551096 0x15468c8b9f041a 0x160c4548085015a)))))))) (q (q (q (q (q (q (q (w 0xbac250884b08f2 0xe5a042c8550aa6 0x24ec00080c31502 0x1b9461d80ed16b2) (w 0x55c393872f0e1e 0x11546e68b89075e 0xeec24e885309be 0x154c1758105010a)) (q (w 0x36ea042c85510ba 0x14b46d9420d8cc6 0x86c039837e9153 0x118424488a9008e) (w 0x332429686630c62 0x1ce32880fb0592 0x2c5c42b84a110b6 0x204c4238781109a))) (q (q (w 0x21543fb884b0b06 0x5841a74489865e 0x1c7432c897d1a02 0xebc393872f1b8a) (w 0x214c26f8dcd1712 0x21424483bb093a 0x211c426855305d6 0x215442e87f71026)) (q (w 0x4e45c54085865e 0xfbc2ed434f8cee 0xfbe3a48765098a 0x1f64197808510a1) (w 0x1cc42b4085865e 0xeec2c18b170942 0x216c3c08847109a 0xcbc42a87f71026)))) (q (q (q (w 0x5846e38dc480e7 0x1cbc3728dcf02ae 0x37345c483af0e4e 0x212c24e885309be) (w 0x154c175810500e6 0x21744098847109a 0x2144042832f10aa 0x1ce19787d9065e)) (q (w 0xc6410b865119a9 0x2182039c073010b 0x1a142e983050c5a 0xcbe26f82170ca2) (w 0x2e22039cd5b00e5 0xfec45d448981c2 0x137c5c443fb918a 0x1f943a4c7e70e3b))) (q (q (w 0x2a060f7801c90c3 0x2b160f081f50ff5 0x19cc2a485f10b55 0x363c1994b9f8b72) (w 0x194c3318c8d861a 0x371e265814a9b23 0x1faa6c8c0731b21 0x1f843f287df162e)) (q (w 0x37463ea87db0ee2 0x17346e9c29b04e9 0xc340dd83329bab 0x364433186530377) (w 0x35ec3298c8c9b23 0x36461648d909af7 0x375e2df85910a95 0x30ec0c086e11655))))) (q (q (q (q (w 0x137c50d8b890a0a 0x28a6eccbb50692 0x2a1e0098137150e 0x134c20289070145) (w 0x4e42e38ddb8cee 0x242c56e8335154e 0x37766c884a10cc6 0x2ca2678c04319e1)) (q (w 0xd8420585070522 0x252414383329653 0x37860b981249bbf 0x1b3c5ac86e31875) (w 0x319c00d4de3984a 0xcd4199813904be 0x6046f14de58cc6 0x18744274de782f2))) (q (q (w 0xa3c1d587329bd3 0x10ac1b0840b1652 0x196c2ec8de71bd7 0x137c4be868b0cb2) (w 0x379e215837508aa 0x2ad425e8de91919 0x198c1758de71bb2 0x25726f6c4df1712)) (q (w 0x37346f688271b3e 0x37be17587e71b7a 0x37c625083bb0fca 0x37ce01e80410909) (w 0x37d63f683ab0fbd 0x364403981051be1 0xb246ee87d31bba 0x37760dd8c8c9b23)))) (q (q (q (w 0x14bc3188c4d0a9d 0x12f426584d3084a 0x23543318653169e 0x22f444a8b170592) (w 0x22bc44087ad093a 0x203c03988d90af2 0x1092626cd911056 0x372c2504df189a6)) (q (w 0x36443f88d91189a 0x2fec6bd801c989b 0x194c664866318be 0x241c2504d7b8592) (w 0x1e7c3318d7b134e 0x31360398c4d0fd2 0x1146bdcdc90941 0x36326c8cc4d01f6))) (q (q (w 0x3844304d8d8996 0x1fc462680fb1b22 0x35ec3f448619b22 0x313402280fb10c2) (w 0x2e7c12f8c8c90c3 0x117c2378b010706 0x194c24b862b08a6 0x12f416483b710a2)) (q (w 0x3136331884f09a6 0x213c62684cb09ed 0x3ec16486631216 0x61c0a34c4d893a) (w 0x2c5c62688569af7 0x204c24e88511096 0x1fdc3c08847109a 0x1bbc0c14c4d90aa)))))) (q (q (q (q (q (w 0x2f4c61d80af0dc2 0x60e50d85050a06 0xb243318c5f1919 0x60c25e8de90ddf) (w 0x137c1758b8901c2 0x21440c1c85510ba 0x15e40828c4d10a6 0x21843fb807310b2)) (q (w 0x288a430c8610fb2 0x441868a8d1b1e 0x5440a38a6b0272 0x31dc418807d03e6) (w 0x194c1648c5f1992 0x2c5c46983b701f6 0x21f4455849d1126 0x2184039849d1222))) (q (q (w 0x218445d88610f52 0x320466489f89447 0x12f452a89a70c3a 0xb240708de71bb2) (w 0x23143d583fb1b9a 0x36f4175810511ae 0x137c23f4a6b91b6 0x2a361ba837710da)) (q (w 0x22ea626cc550471 0x1cc4308a2314d6 0x29ae3708dce9447 0x288e4308a231019) (w 0x20a2664c3570a09 0x21843f788611446 0xd7c14884949447 0x288c466449586ba)))) (q (q (q (w 0x2bc54b4a2390c2 0x2184511885a9b1f 0x288e1438aea90c3 0x36461648333060a) (w 0x21826dec5c31ba5 0x280c25048619ab6 0x372616488610632 0x114c3088ab1092d)) (q (w 0x2aa453389489563 0x28ce519886094cf 0x137c28284bd1bd1 0x2c00a87851b97) (w 0x373e4a580a30026 0xc640b98193030e 0x28cc4308dc9093a 0xc646e4806f024a))) (q (q (w 0x64c0924df790c2 0x372e6e587e69bf3 0x127418c8df71bc2 0x28cc4308dc900de) (w 0x94401887849467 0x165c4bd8ae312e6 0x37de5c48de180de 0xc646fb8cb70145)) (q (w 0x32dc6f080a29bf7 0x37ee6fd84df0632 0x1e126fec71d1185 0x96c12e860d1646) (w 0x2c8e19a83330272 0x37de6fb8b890146 0xc645918de11555 0x18743118df709be))))) (q (q (q (q (w 0x127407081191bf6 0x28cc02280f301ee 0x1d2443083191b92 0x28cc0708dc9093a) (w 0x28ce1668c768e93 0x494555c1871add 0x299a63bc3191296 0xc6409281870326)) (q (w 0x137c244886100de 0x372424e87ef118a 0x1a46fc44898e92 0x252c4bf892b0e93) (w 0x122443087e50632 0x1f9c6fa84849adf 0x25c40188ae29b93 0x93c4b983010f2e))) (q (q (w 0xb242cb897b04a2 0x3dc08c811d0942 0x35bc02280fb01e6 0x122624488610632) (w 0xc643a4897f14cd 0x12141d588929adf 0x2f926f0c8d7118a 0x61c0514df78baa)) (q (w 0x18c3a481251bf3 0x185464b855c9bf7 0xc6469a4c9788fe 0x7640f487969a6b) (w 0x35bc3f44dff85d2 0x1d263a48df89c03 0x7405d83d91965 0x2ba44d380770546)))) (q (q (q (w 0x1e7c18c88cd0cc6 0x380e4bd824687b3 0x47425083d90fd1 0x380407d80f30232) (w 0x91a08ec48910c2 0x3ec6b743d98426 0x1ebc63b44898fe2 0x1824227897098ef)) (q (w 0x25ec127825105fe 0x165c07b806f0632 0x2ba43b349718f5e 0x1bc63b80f312e2) (w 0x165c4bd824e92e3 0x380a6b7c7af15d3 0xc046b74e0183ae 0xc6463b80f712e2))) (q (q (w 0xee425087f100de 0x47403988610912 0x117405f848280e7 0xc346458070823b) (w 0x2740498187024e 0xedc5068a470c5e 0x9c2038c0fb0ca6 0xa6c46985c704aa)) (q (w 0x1245d080310b22 0x12263298a47079e 0x2b7c358865b16ad 0xe3c2d887590eae) (w 0x2d7c2ea803f06e6 0x27142ac855d12aa 0x7c0e088618a3e 0x5cc2b784891742))))))) (q (q (q (q (q (q (w 0x12405183cf0752 0xc321e7c653148e 0x14441be84898432 0x12405183cf12e3) (w 0x49c0c38193148e 0x1c43298a3f01f6 0xcea1e7c0730aa6 0xcee4db830d15d6)) (q (w 0x291c247862f013a 0xf3c1ea8a0d141e 0x154c038865301f6 0x31b42a543cf80e6) (w 0x124431389a695d7 0xf9421c850709b2 0x25c41f2c653006a 0x291c02480a30ca6))) (q (q (w 0x49c0b981870326 0x1c43298a3f01f6 0x25c46784b578aa6 0x194c0398971948e) (w 0xc32636c06501f6 0x18bc1bf8c77836e 0x322e07d8653141a 0x322c2888c7706f9)) (q (w 0x3ec5ab804300ca 0x154c0388653147e 0x1f41354b5780e6 0x35be2e3827498ef) (w 0x31da701cc810669 0xb241868285050e 0x194c52380490146 0x2544288848898ef)))) (q (q (q (w 0x291c02480a318ee 0x3ec09381870326 0x154c0388653147e 0x52a244cb5700e6) (w 0x2d5e4db84f7095a 0x194c51f80fb12e1 0x154c038848900ca 0x317c110448980e6)) (q (w 0x25c604e82c9061a 0x31de28f85710ab9 0x154c32980fb12e1 0x1faa1e7c3cf0912) (w 0x7c0e0886103e6 0x6e46d887ee8913 0x12261d4848906fa 0x2d424485790fa5))) (q (q (w 0x49c0b981a90172 0x291c1db8a3f18da 0x154c07d865300e6 0x291c63683b68913) (w 0x154c07d865300e6 0x2e405a8d6e90c3 0x1fbc43081270352 0x3ec3298073147e)) (q (w 0x6ec11040b58912 0xb2404e8663061a 0x154c1e780b50fde 0x2dba05ac0fb0ca6) (w 0x1d5c2d841a989ba 0xe3c1e7c6b10377 0x704244c955138a 0x21860258d248eaf))))) (q (q (q (q (w 0x147c2ac85d50ead 0x15e440d8815124e 0x1f723abc3a90fe6 0xf944b8c30d0432) (w 0x6a43ab80a30ca6 0x218409381730326 0x1c41648a3f0382 0x194c52380490aa6)) (q (w 0x1cc07d87f30af2 0x1944b843e58626 0x20923abc12719e2 0x147428f892713d2) (w 0x7e410c855d06fa 0x1d5c0c980a3061a 0x291c1d4804907ca 0x1fcc2bc8653147e))) (q (q (w 0x1c418980fb0592 0x123a10cc0730aa6 0x154c1ea8a0f0676 0x1b4a19dc0fb0ca6) (w 0x8dc2ae8291051e 0xc3441281f90a3e 0x30e4645845f15d6 0xeec40d8779141a)) (q (w 0x49c03287dd0096 0xc4c3298a3f01f6 0x17fc2e1882487ab 0x157c146851f0ba6) (w 0xc340fc82370aba 0xcec1ea83a907a6 0x54c0c381270096 0x1c410c8099013a)))) (q (q (q (w 0x1fcc2bc86530aa6 0xc4c07d80b50592 0xc4c05a87d500e6 0x198c62f8dc080e3) (w 0x36843c240b58326 0x10c5fd8de51646 0x242c05a8073024e 0x23143f382c90cc6)) (q (w 0x442d4863082a7 0x1e14018815109a6 0xcd409c83330372 0x183210cc2c90cc6) (w 0x166463386310a5e 0xf4e6e187e68677 0x18c4269852f0021 0x2304298884f0f0a))) (q (q (w 0xf4c445833b162e 0xcd409c84650432 0x198c0a980f305fa 0x15e446280b50592) (w 0x1e6443688210fce 0x154c03888051136 0xb246f640718626 0x54e1d585531126)) (q (w 0xa441aa8a6b1655 0x7e45dd42198692 0x1aca17ec04b046e 0x8cc19dc6df03fa) (w 0x36c06982d71876 0x10e41ee83831276 0x49c0b9850706c6 0xd240a9821905fa)))))) (q (q (q (q (q (w 0xee40398de70af2 0x37cc23c8a8d0aa6 0x373421584df1712 0x20320a9c10505d6) (w 0x54e2a981530dde 0x154c0a986ef1051 0x2d720a9c0710626 0x1cd437287251876)) (q (w 0x155c3428659163a 0x8e411b81cb0392 0x15e41d5842b09be 0x248a17ec4bf0982) (w 0xbf462a8de31bee 0x376410c84c1097e 0x11546f38349068e 0x2e246f98479151a))) (q (q (w 0x8666e6842b09be 0x4e42698ca11bb5 0x2a9c19a890b1bd2 0x8643fe880d15ba) (w 0x37341d582eb020a 0x20a217ec61d0c46 0x188c17e87f31bda 0x4146f98dcd02a6)) (q (w 0x1c426f83130aa6 0xb246f787d282a7 0x154c3f78dcd0756 0xc4c082815308f2) (w 0x137c22a8a7500e2 0x13dc248407180e2 0x884313866d013a 0x8861648ddc82a7)))) (q (q (q (w 0xbf632986ef10b5 0xbf4429818310b5 0x1c42a981050fb2 0x3ec38e88528307) (w 0x1c6038818301c2 0x60e543805f0f2d 0x2b744958193024e 0x198c485807318be)) (q (w 0x194c37742fd8592 0xc340a9822087a7 0x54e62f82c90ca6 0xbf603882fd1175) (w 0xbf617e80710fc9 0x198c43b8d95134d 0x198c19a83330272 0x1143f288bb0592))) (q (q (w 0x141a038c07105fa 0x10441ca42fd8162 0x317c02f8784872b 0x11407983d5934e) (w 0x1f9c05a8129025e 0x198c17581050432 0x33c205ac2c91406 0x3843fe812b1bbe)) (q (w 0x137c6e68b890756 0x2d43e988051216 0x2d61648a030cc6 0x4a46ef80b70145) (w 0x2d205bc2c90256 0x4ba05ac07300e2 0x317c49581930306 0x2d43f2890b15ba))))) (q (q (q (q (w 0x1cc03882c90cc6 0x60e0328510816b 0x4a40218187016d 0x3843ea83e58256) (w 0x198c41084df136a 0xb8c40f82c91406 0x1c403980b50592 0x231410c880c816b)) (q (w 0x356c41444659176 0x4141648a0308ca 0x2d603880b505d6 0x18743ec897f016d) (w 0x1e0c5c480e1060e 0x21441648a0310a6 0xb24501885309be 0x1c605a807300e2))) (q (q (w 0x280c0958183076d 0x2d632980fb01fe 0x2de3f4872d1199 0x317c1be407180e2) (w 0x28c0c9812700be 0xf4c5238d670092 0x242c32980fb147e 0x361a0c1c2c90cc6)) (q (w 0x340058d9d07aa 0x64c6ce400d8592 0x343c28013150e 0x2b740df82c91216) (w 0x340228da2801b 0x360c188c30cc6 0x35ea0a9c0fb02a5 0x362405183d3826a)))) (q (q (q (w 0x6fc3d5883100fa 0x54c0dfc2c91ace 0x1cc32980fb147e 0xf546744465918a) (w 0xf561648a03134e 0x1c4039800d08c9 0x160c6dd8dd0801b 0x26dc19a44658fbe)) (q (w 0x119407d82c9152a 0x1fb43f387ef0cc6 0x360388073001a 0x64c6c48a870ee5) (w 0x317c56e8899134e 0x1cc45c8dfd01c2 0x144633182c91216 0xc32298c4791b45))) (q (q (w 0x19441648531008e 0x3845c48b768a63 0x242c26f8add0a62 0x11e416485110cc6) (w 0x279c525451180e2 0x1eac09b80cd0c4e 0x22ea0dfc2c9037e 0x137c0df80e11712)) (q (w 0x1c4039851111ae 0xeec6cf41bf801a 0x14463ea87ed08ca 0x119428883bb12b9) (w 0x11e417586630fca 0x6fc3f787d50fda 0x356c0388105001a 0x6fe6138dc4801b)))))))))) (q (q (q (q (w 0x203403981830fa5 0xef45094511801a 0x137c6da853188aa 0x1b940b981be8da7) (w 0x33c4393872f024e 0x359c36987fd075e 0x11544da80e11216 0x41440187d31b9a)) (q (w 0x1c4405807305d6 0xb2426f87f90ffe 0x3428888050cc6 0x28aa006c00d101a) (w 0x12f42984511897a 0x1ac059884b02a2 0x64c5c480e1024e 0x137c5c480e11b3a))) (q (q (w 0x2164039818310a6 0xb24006878300e2 0x216c00687d90cc6 0x315411b4071801a) (w 0x3403888508167 0x1c60b08480801b 0x2334006872d0fd1 0x3ec07f400d801a)) (q (w 0x60e22783e281ff 0x3732100c201192d 0x2d82369c7e51bea 0x94409681ed01e6) (w 0x25ec034819312e6 0x198c65c890b0146 0x164c18c82c9196e 0xe8a377c073001a)))) (q (q (w 0x25bc62e89a100c6 0x80238ec1e70b26 0x137c100c5770756 0x1bbc46088d1111e) (w 0xc6403983b701fe 0x3cc09546ef801a 0x1cb618c80b48e4b 0x198c4858d390145)) (w 0x1bbc3abc2c9196e 0x3418c8cb500e6 0xddf 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14942159955973048942596),(6,628941246887245574288060702838),(8,128657491853445),(11,127004533039204),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(44,9740061028098951421956),(45,9740205143287027277828),(46,9740205152083120300036),(56,4353854987594686259231),(57,76775054664260659010805878),(66,127005875314841),(71,14942214005766452543494),(75,1139539363417579677),(79,74355727132375418844422291),(80,1139536614974202025),(81,95668115996806),(89,31435650401695414199042065),(90,628943061456715261577541378201),(91,123157584486496),(98,382836206641291283),(111,207993875130454222513822023684),(118,10256632915856673923090),(119,10256777031044749778962),(120,10256777044239291965458),(127,5152341173534668555019712390946969),(128,100065961246871),(129,963857191877664914),(142,531472589483319315),(159,41542796948617237451180931734974898309),(169,5152301559453411422842668207808665),(183,117658147291287),(193,8560262138234951311496),(212,572010485097603104),(221,213312571523148),(223,19736912086140629312004265946533406343980865651285034411425815),(256,55617339742085306919870537),(261,10847144907794660253730),(262,139103724937416),(268,172883050598102942789535865043756022833176),(271,819750800968704162),(272,9224480048819228442774),(273,589328978649876424612900044962),(274,1035927981531652258),(276,35665710034617308832768041),(304,819750801170038951),(306,770206256728350874),(307,140754468823260),(324,1076460377775333538),(332,869295344135118982),(333,11879563398),(334,9445602261633785372806),(342,609136321915757308587025834118),(345,106114751643782),(368,1031430429688086697),(377,34088551759894),(381,923331392703660166),(382,436900844190040081),(385,828762948428431510),(389,2048768509300306193827614299308036),(407,38385799269561876336406985169624113239),(408,1392794),(411,974901),(412,137454725513370),(413,690801674196252156851027755012),(423,76473782453559631751110720),(439,140750441873568),(440,1040432681274597526),(445,887298196832829572),(446,109412279795844),(447,950348591616016516),(448,1022406185653944452),(458,269896318663066720822047588356),(459,11953940561512800755716),(463,127558718431365),(464,125358017413317),(465,112163609419908),(466,125357748953220),(467,125358017388676),(470,179226167279687),(471,179227241021511),(472,179227241136199),(474,14362935495),(475,15436677319),(476,15436792007),(478,292183169190877664491053064261),(487,4021867639112441888834),(489,87421711753356),(490,5071137246627228808018752911229014),(492,55617340003333672759754888),(498,75565833548117113232892054),(503,123314529237294834260738094),(504,32947139744651717431099458),(505,16980476124),(506,923326993851793540),(509,9298122853296779304982),(510,6789226075724600008856),(511,986377388634980484),(512,1058434982672908420),(514,128657491853447),(517,53332622811168),(525,130307430326404),(528,121509793628330),(529,9445872489157910306969),(530,1144042962843959422),(531,139104999022685),(536,120956816408709),(537,12961311711839042777250506621497425924),(538,163423802697231364241838096388),(539,101167217844357),(544,1513254010118275088),(550,68010268698602296885641361),(562,626473226265424914368179216425),(565,3837377677628765667349),(570,144295842330118957532808900163662967341062),(573,292185285143130405016711774231),(580,262474421895003368570135003172),(583,999917878962077846),(586,15952318138319020976258692068065607686),(599,140754468626603),(600,14832853170),(627,2576128491667288936085706539925510),(628,12913153249393756520478),(629,866596112242180292797012377630),(630,1013430877136019603),(635,1144037465621479582),(645,9408852909017017884806),(648,995342250450124820),(661,14499618279578013556770),(664,35666890770370808653717577),(667,1053968771944571042),(679,5152358511344790223118880443129982),(691,1071984270166769830),(693,8781690628810659405990),(697,486445391383535689),(722,15906726066),(727,486445941139071012),(747,4686022498755132506159),(749,1648378493627318318),(756,1153060607928746038),(761,636371306413510685737667076260),(772,8560226109437932511365),(773,1148544911861424294),(774,1053962173935091798),(783,4538430527368699109414),(837,69826371108926),(838,382843355748802580),(842,140754603065566),(843,869292046204256390),(855,14351864145614343290884),(856,14352044320389790793794),(857,14499438098204019703812),(858,14647012050793696116740),(859,12064467880474358890500),(860,14794586003383372529668),(861,14794766178158820032578),(862,14610172612439680614406),(863,15089733908562725355524),(864,15089787958356128956422),(867,3252489),(868,14351918195407746891782),(869,14462598659850004201478),(870,3187039),(871,14794640053176776130566),(872,3219733),(873,69520614028102030144053335),(874,70126147164348933305843845),(875,3219773),(876,3252501),(878,3350805),(880,3252503),(882,3350807),(884,3350811),(887,23204159871771766849128340874248056239356405121121),(890,3219749),(891,3252517),(892,3285285),(894,3350821),(895,3252519),(897,3350823),(900,1819489437118480400),(901,3350833),(903,3219781),(906,11695532999000167858180),(907,3350845),(909,311984466277931287501548421126),(910,8449509606850861179033),(911,9076838541686392414371),(913,3219805),(914,7969822202789545271432),(916,3252551),(917,3285319),(918,628943061456715261577474154649),(920,1026904284635504661),(921,33551602663466231138893870),(922,14610298737421724516418),(923,1107986675685204131),(924,15053020595190753755202),(928,237713202667162534831030665222),(929,14499618272979467206722),(931,2150173130585465960775638837641236),(932,455614528965897840307744194694),(933,3285359),(934,15952663001186538795149480332208685060),(937,89070240825423),(938,101167350997015),(939,42041825374311315074453173953826594950),(943,900808995714924616),(944,756693807639068712),(947,1144003375592931454),(948,1026909785281298532),(949,89070912028804),(953,1035916984536039526),(962,963859390498111574),(964,126456052408487),(967,27448049725),(969,9076843046385531412643),(971,89070240825428),(976,564532698138107373520033136656),(990,729666712316706840),(993,118209782292633),(1006,810737003167514676),(1009,128657491853468),(1021,864780198695960640),(1024,3726625153942532038681),(1035,819744202422255670),(1038,77379554490086765215948960),(1048,138549337931908),(1051,1107986675685179542),(1060,423386199433338905),(1063,16980590812),(1073,2072796),(1074,1153060607593283648),(1075,8043591160838724321420),(1077,16779141351),(1079,1026919682362122292),(1081,128657491853396),(1083,119860459036756),(1085,531458844581601302),(1087,1026913084486623269),(1089,127004533039157),(1091,1053968771273293926),(1102,9224480046622352752787),(1104,1053965472738410592),(1106,999920078253908125),(1108,1108012517295702182),(1110,1925351),(1112,5571353606157746216985),(1134,423386197889835030),(1135,436896996973273119),(1136,4058752127206357917737),(1137,8523224525002375504008),(1138,1013405584475791494),(1139,23575861470592067547824134),(1140,1153027618821578897),(1141,2150158270771006118228631549427716),(1142,144296506903552030783294527340900364894212),(1143,32989040254996),(1144,77077212341178725563400278),(1145,1062946280089821329),(1146,436884902144081945),(1147,454896551404675113),(1148,127558718603445),(1149,8560320664682497744916),(1150,90713736257586),(1151,463904850171019305),(1152,140750441807905),(1153,17181450400),(1154,2023578),(1155,110511455936657),(1156,4058752127205888016406),(1157,137450900152477),(1158,193140408490553001469529890820),(1159,15369412786),(1160,126457260343401),(1161,1013405584475758726),(1162,1031425481885761705),(1163,35667370430758769427669033),(1164,572010485164728352),(1165,9076870067985375895718),(1166,1139545960823275698),(1167,12349513875),(1168,140204713017537),(1169,2150158270771006118235229424582662),(1170,8449514108801221181593),(1172,9445746396616225005728),(1173,95668115996756),(1174,8560302678878136615048),(1175,833258850064269364),(1176,1139540462862246052),(1177,7121204412059384750216),(1178,8449514106052442112136),(1179,140754468946149),(1180,869294245227577480),(1181,47834460618772),(1182,70126110225834137407783044),(1183,17181942010),(1184,101167217844387),(1185,32989040255012),(1186,3579051192005664382998),(1187,8560158545546373832840),(1188,101167352037526),(1189,828762948495548566),(1190,30240126828564),(1191,140754468774052),(1192,574469467638996418572978274436),(1193,125357748199465),(1194,56631627382820),(1195,4501537037571811065906),(1196,101167351939222),(1197,8523368657784919367830),(1199,17114833127),(1200,70126220757662197494259848),(1201,1044936279962452104),(1202,1044936280767799432),(1203,1139538264443338921),(1204,1482915),(1205,1062977070912282820),(1206,70126146975197199200444552),(1207,125906430795912),(1210,9445872500153563455641),(1211,255045572327589054522597621764),(1212,255046175868094095913442943012),(1213,97318121750662),(1214,572024229395619902),(1216,2056318),(1217,8301940143016331362440),(1218,801725400429879351),(1219,106115020169379),(1220,1153061709118447831),(1221,1148557009979449559),(1222,1139541010738348096),(1223,106115221495968),(1224,1153027618821636249),(1225,7416419876731041923208),(1226,8597088067438211022912),(1227,62870636635070970534658181),(1228,1062977070777532579),(1229,12148162729),(1230,9445872513899069374488),(1231,8523395679382683590806),(1232,127558718357668),(1233,127558718357673),(1234,16778674351),(1235,1126000522693836934),(1236,9076770979992178516051),(1237,16980590817),(1238,6789190041979778793608),(1239,141304223498324),(1240,69825297104947),(1241,3726625148993857298457),(1242,531476438915391510),(1243,139653010940059),(1244,499958389490360388),(1245,35738288791561),(1246,70126220906306276448059542),(1247,17114218666),(1248,1744450650320982405170890815881220),(1249,140210792108072183817423701499176711929860),(1250,59380540940324),(1251,8523364151435908800665),(1252,743144521755697177),(1253,8707921674610912297129),(1254,69822587350213885338714246),(1255,9076811514592278274246),(1256,1108014716520554694),(1257,9445872507302671352016),(1258,1153060609606852828),(1259,9408965504506401276067),(1260,16778715290),(1261,382838957232390169),(1262,64874877435911),(1263,1040457422434017446),(1264,9408947490659057287334),(1265,139103992840332),(1266,9076838540034976899143),(1268,8560320698774203957381),(1269,328785314464317460),(1270,141304223744096),(1271,1062962223813787805),(1272,455615133428830169469295992983),(1273,106115221422129),(1274,382835108740366361),(1275,382851052867067929),(1276,120960037683357),(1277,8707903660214080315556),(1278,75566940577962411049762978),(1279,9335160516013486391474),(1280,328785314934104084),(1282,454914145604149268),(1283,454911396825079828),(1284,3837377677627759034388),(1285,436884899660742676),(1288,828755251309977733),(1289,50583374045252),(1290,17047142519),(1291,129757876101284),(1292,125909249663177),(1293,50583374045204),(1294,9076838516946374115497),(1295,1139523417479086237),(1296,968371786755547283),(1297,126455314186407),(1298,4353927054535982620742),(1299,1153060608667295901),(1300,414377898989232148),(1301,414377898519330836),(1302,454893802491289620),(1303,1582191373794443236556237485244420),(1304,67626139820052),(1305,9371954913971772252307),(1306,382835107532316680),(1307,17114833146),(1308,8707921676260649337003),(1309,3837359656632313847816),(1310,531454996156563478),(1311,76775866352538295909933203),(1312,1107986125593690151),(1313,1482916),(1314,106115020169380),(1315,628947897159993720095179522198),(1316,869295345141883030),(1318,1148544913740734662),(1319,108308070047826),(1320,70125113957525223174881433),(1321,713079154663467799570886598672),(1322,120956816400529),(1323,531478088451285062),(1324,9076870067985174831270),(1325,7969822195092963901573),(1326,96768365977740),(1327,1139548160517693597),(1328,4990007617582793217391287194861591),(1329,5756068748723980042293),(1330,67707963330589116440182935),(1331,6789226070776260771984),(1332,9076798002144061571095),(1334,531472590490353686),(1335,67626139820100),(1336,109962438172777),(1337,8560262142083443769413),(1339,1153027619761160345),(1340,14631403667),(1341,1062942981890482309),(1342,463904850171043881),(1343,71335183677927803335647252),(1344,8264956587275015307360),(1345,123708548112408),(1346,140753461944465),(1347,783714306697175187),(1348,531458844581601318),(1349,140204713132252),(1350,963840147165290563),(1351,292185285143130409415026720791),(1352,972865490710093833),(1353,972878685320454167),(1354,8523395679932774949014),(1355,193137990638882247014325813254),(1356,9076838540037124382759),(1357,9076870067985376362662),(1358,139103724937412),(1359,31435797966661147397750805),(1360,382838957366747161),(1361,414377898519330841),(1362,1148557009979482332),(1363,1925303),(1364,12349530247),(1365,783714856385847430),(1366,1026926275203694633),(1367,100617260425342),(1368,609131486396797644528505479230),(1369,137453651771549),(1370,2048163),(1371,115708966064848249896642402167256806195206),(1372,9445881507354093740233),(1373,31435797935126603150729241),(1374,3984965149811403948052),(1375,382838957232504857),(1376,3984965149813551734820),(1377,3837377677628564643910),(1378,8449473576404306247744),(1379,3837386668332527419400),(1380,869295345208918169),(1381,106114214789273),(1382,69823915659915026832359586),(1383,140204243271902),(1384,17114341536),(1385,10293634499191645536262),(1386,4353854987594887520281),(1387,8781695141208057897161),(1388,4353927054535982620710),(1389,1148524020201029792),(1390,16778715311),(1391,14647012061241271173124),(1392,14698340509),(1393,7416383839136856023180),(1394,139103590645979),(1395,999920078253867165),(1396,60755311598653848239014022),(1398,25692736069540179337207812),(1399,3286111874179291240596150509764612),(1400,1026943871617933408),(1401,1148547113166889158),(1402,8560320698774136848516),(1403,3763523139640452431888),(1404,1582191373794258791633498526580740),(1405,16980025498),(1406,1139548708125474840),(1407,609138438938069845619039060134),(1408,1053962173263904832),(1409,274854729019061305799199555590),(1410,1053962173263806516),(1411,1153060607593185332),(1412,50583239294995),(1413,1139541013557887076),(1414,3837107435809445978117),(1415,436871705521192977),(1416,2576128492272046993798200480104454),(1417,17181941980),(1418,3837377677628094578708),(1419,17282012708759935339513769215345893382),(1420,463926291654434857),(1421,30830265051100522454581254),(1422,123314344747336099095494722),(1423,17614238568164229386743440200291106820),(1424,463926292661215268),(1425,5132068664427614485886911841976406),(1426,9335106465118087782454),(1427,83014805782536),(1428,144295842370696156140468291417395861725216),(1429,119688341966159519812812806),(1430,688333048816540436867087261714),(1431,9076843046387409870919),(1432,1677885447),(1433,76776124665504871040131198),(1434,1062976521022054601),(1435,53332421550100),(1436,1053962173263708200),(1437,71335072983981706570145956),(1438,69827176611919),(1439,572024230804463647),(1440,136127071398036826470888273034426607255556),(1441,15504023721),(1442,688333048816540419273290604562),(1443,3911142141423159754772),(1444,427877700808679444),(1445,292768063391211537),(1446,139105000005852),(1447,9372085537603895410788),(1448,141304223744064),(1449,141304223498319),(1450,5704802324),(1451,9371954918367268421789),(1452,46734747738132),(1453,973052910733325468065098907668),(1455,6510207008),(1456,75566940325728392431321220),(1457,184665178586120197),(1458,46734680629268),(1459,864790645533081752),(1460,12953510069),(1461,2147688455),(1462,4353900032386247475235),(1464,3837251552646923583513),(1465,4686022498752112500783),(1466,468400752277372933),(1468,292756517445337105),(1469,172876403707595627457809703618777637322758),(1470,283744370790965268),(1471,436883800551792660),(1472,486445941138989091),(1473,118479416146543790589607942),(1474,1139548708125704244),(1475,139104126992484),(1476,51682885672982),(1477,1139541012483932224),(1478,1139548708125802560),(1479,140754468700365),(1480,1062975421308764229),(1481,1153060607592955928),(1482,1139548710139166804),(1483,138554170360012),(1484,1134996177076502669),(1485,8707854109071898083485),(1486,4095645585116200509448),(1487,76473782521133971757629610),(1488,882795697455300741),(1489,3837377657284981891077),(1490,8707894651365222547588),(1491,980472087565787576298069237766),(1492,19607695129203419520865495694713159684),(1493,9445872513898934706208),(1494,17614096571487847502423012084151386128),(1495,1062976521022021796),(1496,100063477383175),(1497,6174711875),(1498,6510313551),(1499,292766963879583761),(1500,3837377677625946963973),(1501,135252212498582),(1502,571992890830872617),(1503,257510570782376071020819980296),(1504,9076798001593969721415),(1505,1153061159564165246),(1506,4686004478308705255474),(1507,609122116668419397081599647780),(1508,35667149065321336745279526),(1509,486447590608248900),(1510,5922721126019523259307649279262724),(1511,499956736397221924),(1512,4501537032622934736915),(1513,53332488216599),(1514,46733807747091),(1515,15504023733),(1516,4501537039771236974642),(1517,8523368657784315240595),(1518,15369437365),(1519,3984965149814021595204),(1520,574474001664461018863875989637),(1521,4990047236500343923828957760905298),(1522,572024230268117079),(1523,572024229194113079),(1524,3837386668332997222408),(1525,14499438109751106387972),(1526,887309743919513732),(1527,572022031244574771),(1528,8560302670631463493768),(1529,135252279746710),(1530,21103563479053288078062407182604320830),(1531,172883050740102098074403659647592524513352),(1532,571992890495377430),(1533,16778502291),(1534,138555243602052),(1535,454892702778163205),(1536,212947450041573385342862540804),(1537,572010483352567839),(1538,436884902009823263),(1539,1139536614974103716),(1540,9076838541686392299686),(1541,1058471817587605638),(1542,140754468798693),(1543,4685972947612547407904),(1544,3726625139097782788121),(1545,140754468831467),(1546,436884902143983641),(1547,71335183677961895713243301),(1548,896281203341713430),(1549,423386197889835033),(1550,9224480051571229081778),(1551,4058752127208035762198),(1552,6789163018732611969033),(1553,999917878962077719),(1554,2576170576490284032236265043787782),(1555,378415095904105938629720321260302410907671),(1556,4686004471159463534630),(1557,531476438915391558),(1558,122602056712224),(1559,9335115478367811109028),(1560,12148162597),(1561,139105000038620),(1562,127005875265686),(1563,7969822186295729070103),(1565,10256632915856673923093),(1566,869290396399935622),(1567,609136625549169268745078964393),(1568,8052418705686226400895598757724164),(1569,3984965149811873849380),(1570,106179065827373837923690248959914928029700),(1571,436884902009708561),(1572,571992890495377446),(1573,118780098020886115820675078),(1574,31435650401695414199025681),(1575,69823435900436328175698054),(1576,1582191373794258791636246970105860),(1577,4353895523839958990921),(1578,53332622319625),(1579,140754603163879),(1580,12953501750),(1581,1044962114592628775),(1582,112711284588701),(1583,1335453),(1584,74357461333478982599090322),(1585,1108014716520554662),(1586,129208120172745),(1587,139104999809181),(1588,982954919004746136508650536964),(1589,3837377668281373466660),(1591,972878685253345416),(1592,8523220017553987543176),(1593,65288746528717261757423752),(1594,2555776747748813120732280580546566),(1595,531481387657117734),(1596,140754468831325),(1597,140754467790941),(1598,3984965149813551693844),(1599,454892702174224403),(1600,2056396),(1601,75565981279679744934830142),(1602,1112484776747786402),(1603,572010484829044798),(1604,9335110973118714773668),(1606,619044377066922967649819574422),(1607,1153061708850012379),(1608,3578997148809330630676),(1609,70125113957525223174865041),(1610,70125113957525223174865049),(1612,7084364974254185283648),(1613,4686022498754461417503),(1614,7951019038277249810684646955024390),(1615,1153061709118619823),(1616,9335119975918446379048),(1617,2150185509078721673959301611405318),(1618,1040432130579177622),(1619,1747441190741540880),(1620,140754468946013),(1621,70126146975193350909526149),(1622,572024229798092847),(1623,990879889489084561),(1624,8560118009301033877637),(1625,1044936279962296453),(1626,135252279746695),(1627,1107986675685253289),(1629,7785341243557791547526),(1630,628947897159989213746773057686),(1631,5132068669567320313875434778632278),(1632,16913375450),(1633,3837359656632179630088),(1634,120956816351372),(1635,436899746289295377),(1636,3579091739246523310141),(1637,9076798002144061472947),(1638,1153060608667132061),(1639,995351048690933780),(1640,139104060407931),(1641,140754267209800),(1642,135252279746726),(1643,1040457421293019305),(1644,140754468946155),(1645,972878684849709079),(1646,16980345025),(1647,12148048019),(1648,9334975832140383756433),(1649,463901001746030614),(1650,4685936917165052977193),(1651,138550613155986),(1652,7969822188495894093960),(1653,119988322805682997972582406),(1654,9371972910221762240575),(1655,1744480360882367976155257424183302),(1657,14698299549),(1658,96768768639116),(1659,995386233062858777),(1660,743154968391180329),(1661,137454725513391),(1662,1482885),(1663,436871705521209361),(1664,572024230804963375),(1665,1062946280425365637),(1666,990912325283455116),(1667,486444290798067732),(1668,1507509),(1669,101167284011060),(1670,1148553157863170223),(1671,140754468741277),(1672,50583239335955),(1673,3837377677625947004933),(1674,414377900465627161),(1675,109960961777736),(1676,3837359656632314044433),(1677,140754468946125),(1678,9335119975918446288980),(1679,1144053408405110880),(1680,9297843613623650861104),(1681,391847256133115929),(1683,6494019602855209246818),(1684,12961311734122568021084137928221917188),(1685,531454995149824019),(1686,973048679308345234545711300612),(1687,54429986775078),(1688,125355600715860),(1689,139103052759124),(1690,100617462030489),(1691,12282405033),(1692,7969898764533234868369),(1693,4353679326865300561939),(1694,1482921),(1695,70730204146716229030150216),(1696,16778698922),(1697,1941722),(1698,3837377660033761067016),(1699,1482789),(1700,74357424408491479600349384),(1701,118210453495961),(1702,17181941996),(1703,1108004270019068039),(1704,828762948428431383),(1705,74355727132375419045748880),(1706,12953493657),(1707,12953493673),(1708,139103724937285),(1709,12282405017),(1710,463904850170945558),(1711,1012664271464551554390421651462),(1712,1876149),(1713,119988322837214792366735364),(1714,3726656680787848798233),(1715,1040432131183337622),(1716,1062977070778040453),(1717,69822255308815611099938950),(1718,1053967671761666148),(1720,1053962173263577112),(1721,8560320698774472695972),(1722,7231884875401660670085),(1723,869290396399902854),(1724,1135030266232520901),(1726,17114046611),(1727,2109623164542644871220977918410760),(1728,1040449723704877209),(1729,9224277360995728564358),(1730,945853788819996819),(1731,7969700589106730508424),(1732,7969700589106730508421),(1733,121509256011858),(1734,1139539363417530501),(1735,200569862779104514964201865222),(1736,9224480048819295674536),(1737,9335119983066211860566),(1739,2089213),(1740,5132014190834128984113905482662021),(1741,9224173773256496644230),(1746,1416238893690089325889103369448087500800466950),(1747,1139537714687344840),(1748,436900847075991583),(1749,414377900465790981),(1750,3837377681477190885412),(1751,9335178528212838318237),(1752,139100033466508),(1753,9076838541688271585446),(1754,16980590685),(1755,1139537714687484104),(1756,8032148663392491718352965956927494),(1757,1139548160182231240),(1758,1031414485225668742),(1759,963840145755758654),(1763,1139531112986681498),(1764,69521130735110420534378518),(1765,76473671746053798506536992),(1766,4686004472810408943686),(1767,2821380502153223018356879007311650579630792736),(1769,1062939682617262214),(1770,9335083915782258786438),(1771,1139536614974365860),(1772,21103462054624358195704909875957137414),(1776,76170813101875823739912214),(1778,139100167626909),(1779,11601817866735781684292445676386432698780722847750),(1780,16980566236),(1781,1237835654360820280514092878624046227667623968),(1784,76776124651994073097543806),(1785,64877494984711),(1788,6420192103512862228614),(1789,455614528965879823710009999493),(1790,69521130406317959513022486),(1791,828761848581079124),(1792,55616823449457014810411142),(1793,13691666586)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479550 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3724430c0e1060d 0x1f9c18c82c909be 0x1cc1db80ff1133 0x2d2493c00d0632) (w 0xc1a05ac31900e6 0x25445f6895d81e6 0x16544b683e1073a 0xee43f5806f0632)) (q (w 0x1cc3778927016a 0x1bbe0068319196a 0x242c051806919d1 0xc641648cb70cc6) (w 0x3418c8073196a 0x1cc1db80ff1132 0x1d5a44cc00d0632 0xc6465a80730632))) (q (q (w 0x1fb23abc00d1132 0x1bbc07f83a918ee 0x3ec039883703f2 0x3fe00683190eae) (w 0x1f945c482c910c1 0x1d5c07f87e709be 0x222207fc00d0632 0x1bbe5c484850756)) (q (w 0x1874311890b1b9d 0x4b40c981730ca6 0x1d5e006831900e6 0x45c59184df0ddd) (w 0x28c4a580e101e6 0x187431183191216 0x20de03480430ca6 0x1c943ab804507a9)))) (q (q (q (w 0xc6430e8073106e 0x20dc3ab43d5801a 0xf5426f86ef01c2 0x10c09543d5801a) (w 0x37f407083e48ddf 0x187403983d51172 0xf56329800d0632 0x242c022830115d1)) (q (w 0x187431183190eae 0x3fc1ea800d00de 0xf5636987e68603 0x1cc6e58c371711) (w 0xf5403787e709be 0x194c180800d0632 0x3fe18087e501fe 0x3fa180c3190255))) (q (q (w 0x2582042c00d010a 0x85c328858918c2 0x1204308832e81ff 0x2d4006432f89be) (w 0xc64039812a816b 0x137c6f043d5801a 0x3841fd43e5918a 0xf5604280b507aa)) (q (w 0x28c1fdc1870251 0x1bc1f280e11296 0x1cc1ea804300d2 0x21405a800d0632) (w 0x20c205ac0850fde 0xdc41848a5b059a 0xf5610b86510632 0x23141ea80e1065d))))) (q (q (q (q (w 0x1cc05a8d810632 0x1412042c085001a 0x1c7446440b59352 0xc0402583c90712) (w 0x15dc1d5848301c2 0x22d422a8319111a 0xc06039800d010a 0x1e7c3318d39134d)) (q (w 0x22fc46583190602 0x1cc006872d010a 0x21446680850fd2 0xc24166801c8603) (w 0x72197c65106e2 0x18c19780f30e6e 0xcbe10b86510632 0xc04197879f189d))) (q (q (w 0x360068073010a 0xe74042c1f31741 0x54e0a987f08603 0xcbe50984fb078d) (w 0x25dc076833b0ab9 0x12f43318b4e81db 0x34c238833b91b6 0xcbc1c2838b01da)) (q (w 0x295c23f8a6d09c2 0x15e444083ab162e 0x3b622a87ad115e 0x1fc43d789811b05) (w 0x236446380ed112a 0x54c08282eb101e 0x3b600688cf00e6 0xe0c0b980b508dd)))) (q (q (q (w 0x1d9a05ac085024e 0xcec05a8017802e 0x2d646a80fb0ca2 0x5c017854f11b5) (w 0x2c5c46a852d016a 0x22043d688950b06 0x5e328880f115e 0x30d43b38065024d)) (q (w 0x5c1d98a47030e 0x194446780fb147e 0x2d6328871e802f 0x64c051821d1b65) (w 0x1d9c0798127030e 0x284c1c18085016a 0x14b432887af0676 0xed42c18b1711aa))) (q (q (w 0x22bc44087ad112a 0x37e2042c8c70fe2 0xb240938d671b0e 0x18942f2856282a7) (w 0x162c4838d830146 0x38407b84830752 0x54c22a86510f5e 0x231c04287f10f5e)) (q (w 0x1ebc4c089a6810b 0x17c543876682a7 0x54c04a80930326 0x2c5c46a87f1016a) (w 0x220445787ad0b06 0x1fc205ac895076a 0x2d4035800d02a6 0x1fc40768017010a)))))) (q (q (q (q (q (w 0x34467880f00e6 0x1ae6ad882a802f 0x269a00bc00d002e 0xc6409781930f5e) (w 0x5c3f888db0cc6 0x1b3a042c00d00e6 0x4a4371874904ee 0x13ec21f84711876)) (q (w 0x29b41e584e101c2 0x22542bb83ab08fe 0x1154042804b00de 0x41446c872d118e) (w 0x22bc3d6807305d6 0x1fc400b83190f5e 0x17ca039c00d119e 0x198c2c686710382))) (q (q (w 0xc2c46d85c70a86 0x36c25e84c1097e 0xe245038a1301a6 0xed460488d50afa) (w 0x231c042806f112a 0x1cc32882171b02 0x233c45788810f5a 0x1ac00b8319001a)) (q (w 0x2c8446a4017801a 0x3400b88bc80d7 0x5e2308d84801b 0x1ce2308cbd0199) (w 0x2161c48c3112a9 0x2dd205ac839107e 0x2fac076c6cf0522 0x138c07786df0dc6)))) (q (q (q (w 0xf421785d906ea 0x34bc2ae82bf1362 0x80c47f8d5d11c2 0x4142bd80b502a7) (w 0xd1405a4277801a 0x2d6161800d04ee 0x16b425e89311019 0x150c2b9846f0382)) (q (w 0x15dc1c4851f1562 0x1fd44018809068a 0xedc0068d61016a 0x361440b40b58776) (w 0x20e4590883e84ef 0x20e2197c57b02a6 0xdc61a28ced1642 0xcbc4018b211011))) (q (q (w 0xb9c0e08d6106e2 0x3408280b50c46 0xcbe56282e6816b 0x5c197808510ad) (w 0x21605a88510586 0x1d8205ac1f5102d 0x12821b8c1f503c2 0xc8c08f83bb010a)) (q (w 0x24440a94085801a 0xe1641987fd068a 0xe2e2bc834502a5 0xe1424e883b100a) (w 0x12744294385820a 0x3404283851096 0x78400b8772810b 0x2b021eac2e703ea))))) (q (q (q (q (w 0x189c0e086770b5a 0x235c4db849705ce 0x2ac423784bd0296 0x19dc46b43e58712) (w 0x2b046d685ad097a 0xf9430e82e70382 0x244416183d511a2 0x12741a283b71122)) (q (w 0x216446188b91082 0xc8c08f8121010a 0x379c41c4085801a 0x26c430888ff0902) (w 0x137c6f9897d190e 0x37342ab868a87ab 0xf965f3861305ea 0xf922a7c10507a9))) (q (q (w 0x137c3fa8803068a 0x346b0832287cb 0x106c2fa83de8be7 0xb9c33b84390062) (w 0x5443318ca90a0e 0x20e46ec84bd1086 0x153c1a283570efa 0x48c090800d020a)) (q (w 0x11e41dc84a109be 0x1b8461389b48837 0x376459586c1163a 0x20d441c8c4708aa) (w 0xd241a3877d105e 0x17cc20d854f068a 0xf9426f8323020a 0xc8c161800d010a)))) (q (q (q (w 0x189c066441b801a 0x156a2a7c13717f6 0x147c2f9c61b0cfe 0xb0c2a7832f10ae) (w 0x115467289b505da 0x1fdc42882030af2 0xc8c08f841b105a 0x106e04284df001a)) (q (w 0xbd4338c1ff0e65 0x196432d84c10d16 0x2f9c5fa86d38c26 0x216445c8841068a) (w 0x106c43c88a71016 0x11e426f84a10776 0x205a042c00d010a 0x7d40f0827708c2))) (q (q (w 0x30c42a1427785ce 0x1b2a20dc6890c1e 0x1d0c1b08bcf0522 0x148426084fd0d0e) (w 0xe242a18dad0c1e 0x30c438fc4e309ba 0x20d4417877d0836 0x9dc41f83890b06)) (q (w 0x20ec41c849d1066 0x6046944277823e 0x141417a82f702f2 0xb9a392cbb51362) (w 0x2fc238472d83de 0x1acc5f5845905ee 0x1d2c2ed47579766 0x2f3c3a5c33f0e26))))))) (q (q (q (q (q (q (w 0x20de5f3868b0cb2 0x36b4430c0170ed1 0xf1c1c48d6c9133 0x19dc57b865f0cc2) (w 0x9a40408291051e 0x13f427d815106c2 0x7042a98899097a 0x1ea438f426989c6)) (q (w 0x21841c4854306f2 0x218621681c104d2 0x218444cc0170ebd 0xb4c39681dd106e) (w 0xb9c0e089530aa6 0x77400b879690c3 0x218617388610e5a 0x51c01b84b31af1))) (q (q (w 0x36b2483c07d02a2 0x13fc27d8361045e 0x249e1c483c70792 0x47c090849d10c1) (w 0x845dc486184ee 0x7fc35e86c700b6 0x8cc11c81790302 0x150a4a5c57f06c2)) (q (w 0x185c5f589618726 0x1b844b8c0ef05ee 0x1e1435e86cb017a 0x20dc0f781dd09c6) (w 0x7044a58291051e 0x21b43cc889b05a6 0x23041dd82e70afe 0x41443084a11166)))) (q (q (q (w 0x2c0a41bc2770aa6 0x1a2c32c8bb1085e 0x234a430cbe71362 0x77444c892704d2) (w 0x2bdc4a982e703de 0x60460188610aa6 0x7765de855306be 0x13c1168beb05e9)) (q (w 0x1b2c43084ff0796 0x1e5443488971112 0x300c0c08af703ba 0x254c5de835f06ba) (w 0x154c08f8121093a 0x1e1405e897083bb 0x1b2c0e081ef0dc2 0x2ef417386bd12d2))) (q (q (w 0x15fc623835f02f2 0x1e6443688b31182 0x41441b81dd1136 0x34191890f04ee) (w 0x1f46cc41dd810a 0x77213bc90704d3 0x77600683230586 0x317c40b81ef04ed)) (q (w 0xb0c00b849d1ac2 0x4840ee83451076 0x34191811f0246 0x1c9c26087428247) (w 0xebc32c865b17ea 0x36fc6e6897d0856 0x162c2b341dd88f2 0x1a2c0fc83a90ba6))))) (q (q (q (q (w 0x184c30882f508fe 0x77441c84df17ce 0x11c213bc3bb0aa6 0x3a462847258e4a) (w 0x9da41bc2f505ee 0x11e42508085001a 0x1b940df42778246 0x2c6c393872f0302)) (q (w 0x6fe4da8dcd075e 0x20bc41a883908aa 0xd141a483470efa 0x137c25083bb04ee) (w 0x34082812308f2 0xc8a091c0850aa6 0x82a13bc00d121e 0x1cd434382810dfe))) (q (q (w 0x183c29085231a5e 0x36b42a18413097e 0x30c437fc3890a8e 0x200c1a288090afa) (w 0x9dc2a987ff0ff2 0x3419187f5010a 0x48c402849d0ffa 0x9de00683230586)) (q (w 0x11e40ee83bb0941 0x1fd4401834504ee 0x2142a9800d0246 0x1cb462f87fa8247) (w 0x9de08f82c3002e 0x196417a81ff0bb5 0x137c4be89b10d16 0xbf605682fc9133)))) (q (q (q (w 0x153c11b832f1559 0x2c6c62a82fd0586 0x1d7444c834b05e2 0x373407583af0e52) (w 0x214c1dd84df136a 0x1fdc42882770942 0x154c0918781105a 0x47c0068323010a)) (q (w 0x48e2e68d4c810b 0x1b7c37180ed0d65 0xafc0b185d901de 0x33946ae88e1057a) (w 0x3b61a2820311fe 0x36ea13bc2c31239 0x7248ec90f0c52 0x5c62f89718e5a))) (q (q (w 0x150a4b9c4a10586 0x9dc173851d0382 0x34bc54749778586 0x80c2bc8ce51aba) (w 0x25fc2c588ca92ff 0x279e4038855068a 0x213c25e8d591425 0xa22503c6631407)) (q (w 0xa262b48563036e 0x150445085ad14bd 0x704144851d0a66 0xb0c33182e718ce) (w 0x16741c784e6941b 0x150c148828f0d0e 0x34bc11986130b5e 0x371a273c34505ea)))))) (q (q (q (q (q (w 0x318c4508a0f8272 0x319c0e084e703f2 0x21c4161866305ce 0xd144bf88cb0f3a) (w 0x232450683a908fe 0x25fc4658455140e 0x20f44038855068a 0xbd427389b0941b)) (q (w 0xe4c47644e7868a 0x196417b854301d2 0x1a1c27286130c1e 0x104c2a34a4b8d16) (w 0x167c399838f1426 0x139433e82ef0c36 0x159c1d4847f14da 0x7fc0fd8a4b0ba6))) (q (q (w 0x280c46484e703f2 0x188c30e82e70382 0x1e74438889f141a 0xd144bf88cb08aa) (w 0x22fc4f3880710aa 0xbbe006883d093a 0x139652181c109cd 0x47c4b982ef1199)) (q (w 0x3445a83230242 0x2f5c57842ef810a 0x22fc4bf88cb05de 0x47c1918973093a) (w 0x20f44038855068a 0x35a2042c085001a 0x2e7c2d583a30be2 0x319c592852f04b2)))) (q (q (q (w 0x198c2df884f126e 0x24444218b17107e 0x20bc41a88391066 0x3ba08fc8110efa) (w 0x1af43ab86e10002 0xbbe6638bd30d96 0x2d340ff81fb097a 0x224443d8a890cc6)) (q (w 0x54c3d288a7104e 0x23424b9c10509cf 0x229c4138891162e 0x1e960a987a510f2) (w 0x1e944b9815311ad 0x47c2508479020a 0x22e2468c911001a 0x47c48888d102a6))) (q (q (w 0x3408284a108f2 0x20ec10c884082a7 0xe1446148d19022 0x25ce1ea81dc870b) (w 0x140c4f3c40908dd 0x6043608c25163a 0x25cc1ea88b8941b 0x54c1dd849d070a)) (q (w 0x20fa0a9c00d020a 0x160c58b8843041a 0x1df441788351066 0x195c34343859022) (w 0x369c2b28c670ba6 0x14b454481f90b0a 0x297e3318c6694b7 0x35b2535c1531b4e))))) (q (q (q (q (w 0x2ed45d98b1710d6 0x30cc63384bd0996 0x2c5c6b6486b8cc6 0x12f42658bb51766) (w 0x319c63185c70cee 0x2ec40fc866310d6 0x372435c2b71512 0x116436dc6b90db6)) (q (w 0x281423781c5039a 0x1c7a502c3891b5a 0x27bc53acbe70382 0x30cc2fc8657170a) (w 0x20543bc85c7160e 0x249a2fcc8251036 0x195c5f38687165e 0x12f42fc884f0c4a))) (q (q (w 0x1de440a8825140a 0x193c0828a6b10d6 0x340a983850942 0xa445e98c508bf3) (w 0x252c06980db097a 0x198c0e58a2d109e 0x21ec5448a5b111e 0x20643c5885f110a)) (q (w 0x128432781050bf2 0x17e60068153070a 0xdf43c5c2d1002d 0x25ac50b8569006a) (w 0x234c29685c30b0a 0x3840fc8b1718be 0x2a245d8887d1156 0x193c15b889310f6)))) (q (q (q (w 0xe1425085f91052 0xc2a2fcc00d02a6 0x12fc3078379167a 0x150c06980db0982) (w 0x72c1c48a2d1b5a 0x138c32c8b28950f 0x1acc62881a9193a 0x34c06d829106b6)) (q (w 0x2a3e0e58a2d1296 0x38426c8bc1124d 0x2ab617a82f31362 0x160c40c8a5b1125) (w 0x341c285f912a6 0x17e60a984a10c9e 0xd8461284ff0d11 0xf241e3822d0876))) (q (q (w 0x13fe6638bd315ee 0xf1c116850106c1 0x1e2c3cb43c98792 0x28b405f80df003e) (w 0x3840fd8a6b116e 0x317c43d8a891176 0x20e440f879510d2 0x3408284a10bf2)) (q (w 0x213c59a8cbe8bf3 0x1e2e331852d0b9a 0x7ec3c58a8f1181 0x23141148a8903fe) (w 0x20ec44d879910da 0x3408281dd1042 0xeba3c5c3bb0aa6 0x12743c54a6b8d6e)))))))) (q (q (q (q (q (q (q (w 0x2ac60c08860951f 0x2a2446f8b2903fe 0x137c5f386590cb6 0x207c43488971166) (w 0xeec24e8a8f1072 0x340a985530bf2 0x1a1c2e98a9a82a7 0x2a240fc8dbb0cae)) (q (w 0x215c53e88590a5a 0x21444258583162e 0x17e6423884d0f02 0x2164250864f10b6) (w 0x1d7444c4a8f94fa 0x214c6e683af0e52 0x29f454783bb093a 0x54c416881310a2))) (q (q (w 0x3d400b4153801a 0x2146848152802f 0xd540fe823282a7 0x34b46d382d91082) (w 0x34c06d8ceb15be 0x166c59586cb08ea 0x12f459284d3198e 0x160c58b883f109e)) (q (w 0x1df41a383491066 0x210c3318835105e 0x6fa0fec3451072 0x20ec26f84550432) (w 0x4140fe83bb093a 0x20bc3be83470692 0x341a28839106a 0x340a983451a16)))) (q (q (q (w 0xcc4f141bf810a 0x96460587fb173e 0x132c580852f18be 0x198c5fd884f09a6) (w 0x160c58b88570f06 0x213442887811096 0xb4400b4219908e 0x11d610c885a802f)) (q (w 0x22662828d8f0a05 0x2a3e25e886310b5 0x127442984df1132 0x1e04426810508ea) (w 0x34416834b069a 0x2a6e684881288eb 0x2140df815308ea 0x81c10482ee82a7))) (q (q (w 0x12f42698da71016 0x1fdc3ba87ff109e 0x278a0dfc7fd1006 0x132c6d68b390382) (w 0x219a23ac4bd09a6 0xd84051828d04aa 0x53c0b981870272 0x1f423a8a5502a2)) (q (w 0x1fdc00b87610016 0x11d64048c5f0afa 0x12843fe8479037e 0x21ec5448803020a) (w 0x198c00687f50fe6 0x20141f281dc958b 0xd1440183bb093a 0xd145624ae98fea))))) (q (q (q (q (w 0x54c3fb8ae90fea 0x255437f4ac5801a 0x2bde2be838915d7 0xbd417b81bf1012) (w 0xb8c0e082b50c52 0x2140828ac505d2 0x1fd41a287f90ffe 0x128423c87fd1006)) (q (w 0x340a987f715d2 0x2c7a0a9c153101a 0xc2a562c5230a42 0x2f9c54f84130956) (w 0x28b42a180d30c1e 0x23240e583891582 0x5c00e801f1b76 0x3b4465866318be))) (q (q (w 0x227c23c888d0b06 0x20f43ce88b510e2 0x104e0828855001a 0x26ec11c4a9f8942) (w 0x28b406d88370522 0x280c57888c90396 0x2a7c24e88bf01d6 0x29f443d88cb0cc6)) (q (w 0x2146848823056e 0x22d41a28871113e 0x2154006883d100e 0x2160a988cd02a6) (w 0x7fc43081811bd5 0x2d60f080b482a7 0x1fb254fc00d0fad 0x11961a28a7d08ca)))) (q (q (q (w 0x198c3f3849d0faa 0x25cc3f24ae9953e 0x2c0e23c84a10776 0xd14006810515d2) (w 0x29d41734ae9953e 0x12f442786290cae 0xd1448e87eb140a 0x1f6c3f0877105a6)) (q (w 0x4143ef85830fca 0x1fb424e8ae9153e 0x1f6c3ef858301da 0x2a7c08287710fc2) (w 0x2ecc434491d893a 0xf401f82f294eb 0x29be537868695d3 0x2476042891d0fcd))) (q (q (w 0x2f9c32c865b1651 0x2c0c48e4b07868a 0x2a7c1a2800d020a 0x247604287ef010a) (w 0x1f4a54fc1791abd 0x19c248ec085123a 0x196432d82f50876 0x33944d8868b0a06)) (q (w 0x24743ec46718d12 0x114c4bb491d810a 0x198c42784bd08de 0x21448e87e892ef) (w 0x11fc6f5868a810b 0x184432c865b1b7e 0x247626f834517ce 0x1fd441c8385023d)))))) (q (q (q (q (q (w 0x2ca40bc8a0c823f 0x184432c865b0bb2 0x36c21c2c6890d16 0x5cc12a8361051a) (w 0x31bc69c812f0146 0x5c40b806500fa 0x2141918c5f023e 0x332a506c00d0efe)) (q (w 0xe2420d4b038c46 0x5c17380b5107e 0x2d41734b1f8586 0xb9a05ac2c3002e) (w 0x249c0e083a91606 0x136405a883f0e3e 0x1df44198583163e 0x20ec41c8835105e))) (q (q (w 0x166c1e74b1f801a 0x16b41c78677164a 0xb9c0e089c512aa 0x20d441782c30cc6) (w 0xe1405a883f09ba 0x3441a882f0efa 0xa246eb40b58776 0xecc32785870a5a)) (q (w 0xe3c5e787329647 0xb0c173841b0382 0x1a2434586590cb6 0xa2220dc57f105e) (w 0x1234173862b0b16 0x106c26c8b03105f 0x193c1d98b23107e 0x283458f80b51082)))) (q (q (q (w 0x20ec41c87f5010a 0x50c42740b5801a 0x34e405182550662 0x205c0328c6f025e) (w 0xc8c40881fd156a 0x198c3fa877f010a 0x7bc40b4143801a 0xb9c0fec3330372)) (q (w 0x198c00b81430586 0x3441d87d7016a 0x47a05ac00d1086 0x20e43fa88d10f16) (w 0x50a08fc105001a 0x47e331811f17f6 0xb0c1738bfb03f9 0x11e44218663023e))) (q (q (w 0x2d600687d7016a 0xd142c18da709cd 0x193c52d411f88f2 0x50e1a288191122) (w 0xe2c0a18a5f023d 0x194180411f88f2 0x2c8c62f80170ee6 0x11e41c5800d023e)) (q (w 0x2c8c52d411f820a 0x47c45c881f0c9e 0xd1400681050716 0x36d4502411f88f2) (w 0x4144358815104a 0x254c1a28ae9001a 0x31442718b068287 0x34c06d829106b6))))) (q (q (q (q (w 0x2a240e58a2d1296 0x221440c888f0452 0x7f61a28ae910be 0x1a1c1e481f913c9) (w 0x195c1c48a05155a 0x205441286250c4e 0x193c0fe886b0286 0x41423c800d0f4a)) (q (w 0x47c4a9834515d2 0x7c3cb4143816a 0x7ec05f80df1106 0x2fe45448017145a) (w 0x21a440f88b71172 0x2ba408284790716 0x47c0a180df868a 0x194095411f816a))) (q (q (w 0x317c07087730287 0xc064138bf9002e 0x256c4db862f0669 0x174c57f43c9952a) (w 0x184c4d8868709b2 0x193c17982f703f2 0x1a2c54c82f48837 0x256c26c862b1362)) (q (w 0xecc20d80e1152a 0xe2c08f83010c9e 0xc8c1a28085020a 0x47e05a8479001a) (w 0x36c69686df01dd 0x375c0e0894d01a6 0x2f4c59c82070a5e 0x12f426984cb1016)))) (q (q (q (w 0x11e442781bf13be 0x2a240fc88030eea 0x317c0a18760837f 0x3840df84750ffa) (w 0x1fcc5fc8663002e 0x214082811f1006 0x2d40068323068a 0x7cc0c38dbc823f)) (q (w 0x5c418812900fa 0x2fe43d580e118be 0x234a0a1c3231052 0x20a41a28ae9150e) (w 0x291a0dfc95303fa 0xecc20d80e107f6 0x2140df83010c9e 0x41423c838b068a))) (q (q (w 0xc8c042814301be 0x203408f80b5001a 0x130439940df823e 0x1a2c32c865b023f) (w 0x224426f897d1b4a 0x36fc48888c3114e 0x296c30e8dae8287 0x29f454481ff0286)) (q (w 0x50e1a28ae90452 0x137c3318db50ce1 0x36fc0a188211032 0xe2c4614143868a) (w 0x4141dd878b12e6 0x24720dfc345001a 0x230426f88df1562 0x29f45448a8703fe))))))) (q (q (q (q (q (q (w 0x1b4a180c34515d2 0x281426f897d07aa 0x7f41808821104a 0x4140df814312a6) (w 0x37c5748dbf001a 0x54a0a1c0b5068a 0x2a2434586590cb6 0x237c643897d07aa)) (q (w 0x36fc459881f09be 0x336c48e4153868a 0x50c46284df1712 0xc8c042810502a6) (w 0x50e06f80b5001a 0x20dc0b9829106c1 0x2fe407080eb0252 0x47a0a9c2b7068a))) (q (q (w 0x2a24298868b0502 0x7745f386590cb6 0x20143f984df07ca 0x37c0a187f91006) (w 0x37e05a8345001a 0x19c40a1c6571b69 0x1dca0dfc34517ce 0x7f617381e103ea)) (q (w 0x13642478b0301ea 0x21e41db8891037e 0x6fe08284790716 0xdf41bf80471151) (w 0x9dc17381e103ea 0x14b432780170586 0x2fac30c8daa8603 0x331c17786cb05ee)))) (q (q (q (w 0x8b46bf43fb95d2 0x13f427d83610522 0x6fe18081be88eb 0x2c8c00b82c303f9) (w 0x11e41c58085037e 0x1cca0dfc00d020a 0x19dc2d6854110ea 0x7ec17784bd0982)) (q (w 0xbd417b842f179e 0x1a2c30786590cb6 0x2ba41c58be71362 0x7bc3b441fd868a) (w 0xd14574871f12d2 0xbbe21681c112a6 0xbbc1ba892710e9 0xb0c17381c103fa))) (q (q (w 0xd140828663002e 0xfea0fec95308f2 0x10b40ff81fb08ea 0x25a40f7875e85df) (w 0x7f400b82c305ce 0x25a40f7877283fb 0x106e070841a87f7 0xb9c1fd83b30792)) (q (w 0xe2c33180170586 0xfee1a2810508f2 0x106e1d9841b1529 0x2140df83fb03f9) (w 0xbba0dfc0b501be 0x7f60ff84751766 0x7c36e80bf01b9 0xe244188b1d08e6))))) (q (q (q (q (w 0xf244498c5f0ce2 0x184432c82f701c2 0x22ac46b88d30cae 0xd145f389b110fa) (w 0x1b3a177c4790716 0xea468c82e719f2 0x1a1c077848f0dc6 0xbcc30982bf01c2)) (q (w 0x2ba423c81fd05ea 0x138c21684d9068a 0x8dc5ba805a83fb 0x254c0fe889287f7) (w 0x235a0fec4790716 0xbbc26c81fd0836 0xb4c1a280170586 0x358408284790716))) (q (q (w 0x18bc53482f683fb 0x6fc0fe42ef856a 0x6fe06f80b5010a 0x19c20fec38b1171) (w 0x16b44448677097a 0x183c07085410792 0x21a44d8868905ee 0x104458844e78cc6)) (q (w 0x7fc34385430b3a 0xbcc30986170b5e 0x30944ab42f385ee 0x11d427f83871622) (w 0x138c1a282f503fe 0x150c2ce8ca2870f 0xaf415f85af0d0e 0xe1a27fc6130c2e)))) (q (q (q (w 0x384663849108a6 0xbd417b81ff08ea 0x136423c834509fe 0x106c44484e309ba) (w 0xb9c0e084e709b2 0x21a43ca83450586 0x22dc3278553112e 0x7f404283011a62)) (q (w 0x6fc45d810508f2 0x25820dfc0df016a 0xd41f041fd839a 0xea42ae4387927a) (w 0x80c6ae80e1091e 0x1ce223ac51f0aea 0x14142378409153e 0x213c14084bd0a06))) (q (q (w 0x184432c865b05ea 0x1a244d8868b0cae 0x188c17744e7868a 0x5c1b882e705df) (w 0xd1404284e709b2 0xdc63ba87f90ffe 0x13fe3fe857d0dfd 0x704244880b0792)) (q (w 0xbdc07082c305ce 0x26c432b86590cb6 0x1fe43ff83450d12 0x196433e8bf68b5f) (w 0x1a1c2ea84888ce3 0x25541c4838f0ce2 0x122628f857109ba 0x1224405841b09fd)))))) (q (q (q (q (q (w 0x136417782e70382 0x2141b888090b5e 0x20343fc87ff068a 0x37c05a81bf1006) (w 0x1a2c21784e6837f 0x14c21b8c34515d2 0x196c32c8973023e 0x1c92273c68b0d12)) (q (w 0x23042bf81fd023e 0x196c17a81ff09ce 0x1a2c30786110cb2 0x36fc3448ce51362) (w 0x2f43c2411f868a 0x1b8c4b481ef01de 0xa4414782f30d9e 0x36fc0e0871f1296))) (q (q (w 0x138c216834515d2 0x2304521857f09be 0x4146b0811f09be 0x6fc06f80b5001a) (w 0x2f3c2088732823f 0xf540e085410a86 0x34c445b82c305ce 0x358430786590cb6)) (q (w 0x22cc26f897d0d16 0xd14082811f10d2 0x340df80df016a 0x19dc2fa856681bf) (w 0x12f42e981f90cea 0x14c434582f5076a 0x77430986570776 0xf944068be71016)))) (q (q (q (w 0x37c401880509be 0x2d41a2800d037e 0xf244b987e681bf 0x1fb407084650776) (w 0x1f5453e8bf90cc6 0x1f941a2800d020a 0x34591820c823f 0x1f4c23c838b0fda)) (q (w 0x6fe06f8105016a 0x18440fe8db50e49 0xd145f386570c1e 0x25da106c57f0fb6) (w 0x106c3ef82f38712 0x1fac2bf820d09b2 0xe2c3f6864f037e 0x1f941a2810508f2))) (q (q (w 0x2d406f87d3023e 0x137c1b8411f810a 0x2d408f87e7037f 0x1fbc06f87e50fb6) (w 0x2c447340b581be 0x47e5f782f481bf 0x2262106c27904fa 0x7fc42784bd17a6)) (q (w 0x216c32b82f505ee 0x1e0442686891362 0x106c32785f886e3 0x214c26c8a7d10b2) (w 0xcbc409438b89be 0x214c00b82ef0716 0x3441684d909be 0x20b4082837110b6))))) (q (q (q (q (w 0x204a177c7d9001a 0xf242fc884b05e6 0x195c2bf88530c9e 0xbdc0708ce510b2) (w 0x214442d86891362 0x1afc58e889885e7 0x7ec17980e901d6 0xbd417b81fd03fe)) (q (w 0x1a244d8860f0cb2 0x21443c08847109a 0x25dc42d42f38afe 0x212c54383891026) (w 0x11d442c841b0c9e 0xbcc26c84df10a6 0x41417788570afe 0x2144006882d0f02))) (q (q (w 0x8646058dd685df 0x2c0429787f70f06 0x198c42784cb09a6 0xbce161832e8433) (w 0x5c42d82191026 0x2a3c44c84df10a6 0x1f643c0884d020a 0x1fdc177834b069a)) (q (w 0x2d4006882d010a 0x11b418585428433 0x72c51680d301b6 0xb0c1a78334865f) (w 0x216c331832f1026 0x213425e84c1097e 0xcbe2bf8781108e 0x11bc30d838f0615)))) (q (q (q (w 0x28b406980db08d6 0x2b621a7c2b70396 0xecc41743718406 0x212c1b888590c9e) (w 0xd3c4098a050586 0x137c341868110a6 0xcbc44c84d909ba 0xd2c10c88570afe)) (q (w 0x4143ec82ef069a 0x1e04423884d010a 0x214400687f7105a 0xea461140b5816a) (w 0x80c2bc855f1212 0x7cc4f180108433 0x2d3426584d300fa 0xce400c42ef8cc6))) (q (q (w 0x2fea197c2d1026e 0x316c345434f8cc6 0x1dca1c5ca891b9a 0x19ca1eacc5f05de) (w 0xf9633a8d1b1a3a 0x2c22208c065006d 0x1164077446581a6 0x10f4360447588aa)) (q (w 0x139e2ed87330eca 0x1a2c28382810aae 0x196c17a88df08fe 0x2f9c30986110cb2) (w 0x21ea27fc4df068a 0xeac5e4453194c2 0x189c6dd45af8af6 0xdf4064812a8bf3))))))))) (q (q (q (q (q (q (q (q (w 0xa2401a81df07a2 0x17e42c38baf12d6 0x188431580850b9a 0x29f446582d30646) (w 0x20f44038855068a 0x104a064c0b5001a 0x54c07088bf0792 0x253406d87e917f2)) (q (w 0x21406488c90396 0xc8c3138871113e 0x22d453e88cb05a6 0x20f44038855068a) (w 0x3b2064c0b5001a 0x3b61a2857912fe 0x22fa095c3010fd1 0x4ae45a812b1406))) (q (q (w 0x18bc230896912e1 0x174c52c888c8603 0x7ec5098a4b0712 0x139425e81c103f2) (w 0xc0445f884f05ce 0xd1409588c915e2 0x215445a80ed1196 0x1e74006883d100e)) (q (w 0x18ac082889f10e2 0x208c31386210c5e 0x1fa2064c0b50192 0x3b44658b230826) (w 0x3441e880710aa 0x41444f88710f3a 0x281c45f412b816a 0x22d407688cb0256)))) (q (q (q (w 0x3441e880710aa 0x41444f88710f3a 0x256c209412b816a 0x2fe40a980e1117e) (w 0x72c4a680db0fd2 0xb4c191812b1192 0x22d407688cb010a 0x3441e880710aa)) (q (w 0x41444f88710f3a 0x2a02042c0c9016a 0x1fa44b48a43069e 0x21441180b50193) (w 0x21605a88cd016a 0x342205ac5b51141 0x54e408812b863e 0x1d24180c29719e9))) (q (q (w 0x28a1e8c1190242 0x54452a81870602 0x79403e89e3164a 0x1f5c62f834f102e) (w 0x104e006877f010a 0x2162272c57d15d5 0x2a24345838b0aae 0x155c4ca438b89be)) (q (w 0x137c544868b0716 0x19c62c98c2e8bf3 0x6041b080df0a11 0x1b8c69682050d9e) (w 0x2ed45e980ef0dbe 0x36c0698671097a 0x2ba415b822705ba 0x19f66248bf9068a))))) (q (q (q (q (w 0x3bc01587570dbd 0x12f42328bd308ee 0x1b4e57482d70ce2 0x3bc0e986f90dc5) (w 0xb6c60280db01a6 0x79c33e81ad0da6 0xadc11385390b9a 0x19f66248bf9068a)) (q (w 0xec435e89bb1475 0x1acc3958205040e 0x3bc36f86e30dc2 0xa4c3858b1c8763) (w 0x2f4c5f383610cb2 0x22404184e302f2 0xec61a28ae90762 0xdcc1bc854310e9))) (q (q (w 0x79412546d38762 0xd3c3b486dd80c6 0x15f43f582a518be 0x89c08286d30ade) (w 0x26b43a446d383f2 0x18c0f282690242 0x317c1a78d170ebe 0x10b434546f98fbe)) (q (w 0x1b4c37c4725885e 0xadc16e80db01a6 0x2fe4070849d08f2 0xd143928c4903f2) (w 0x15f437d81d28da7 0x1c9457483b10012 0x1da21d8c1ad068a 0x73c3f58c5f069e)))) (q (q (q (w 0x14041e34757803e 0x2d542be82d706be 0xdd41b988751766 0x317c6ba87688a03) (w 0x11cc1c183890fd6 0xec405e80d308b2 0xd1411381050a02 0x1be40e08c4917f2)) (q (w 0x7e433e86d30eae 0x4145fc8c4901c2 0x127423c8413010a 0xe8414b8a1e8763) (w 0x19f2280c1210e92 0x48450741bf837e 0xf5c1cd824d0c1a 0x79403e803713c6))) (q (q (w 0x1f9c62f834f0f0a 0x6044e1412180de 0x48427f81dd11be 0xadc4ee80db049b) (w 0xd143928dbf0776 0x9321ebcc4903f2 0x6fc1eb894d0eae 0x36fc624872503f2)) (q (w 0xd1415b89dd020a 0xec425083bb0826 0x14bc60341bf810a 0x132c2698b01049b) (w 0xec62e681e70ce2 0xe246d68ac50a85 0x1f641d888570afa 0x213416e80db01a6)))))) (q (q (q (q (q (w 0x1f621ebc781108e 0x196458e46d38762 0x2240418bd3193a 0x1ae435986e301de) (w 0x34c5ea46f98d7e 0x1d9615282748e93 0x15cc3fd85ad00fa 0xd2c1058c5f069e)) (q (w 0x1be4380887b05f2 0x73c3ec87490012 0x1b4c42b8389038e 0x127442583d70382) (w 0x214113810508f2 0x1e04423884d056e 0x4e41cd8b008da7 0x1f4218803713c6))) (q (q (w 0x317c1a787fb03ca 0x3ac1a58899097a 0x37344da87d90bf2 0x1284429806f09be) (w 0x6fc42687810da6 0x6fe2098085020a 0xdc005850104d1 0x14060f2806300fa)) (q (w 0x21cc369c173141d 0x1274090839b09fe 0xbbc01b89e30a02 0x1e5c03181e500fa) (w 0x7e43f28c5f069e 0x225c5fc8c4901c2 0x6fc428879510d2 0x29ba090c413010a)))) (q (q (q (w 0x1b3c06e82810052 0x3bc36f86e30da2 0x1b3a0dfc725017e 0x11d434386e30502) (w 0x1c940df84710c22 0x1b4618f8914837f 0x1a2c4d8855705e9 0xd1426f81dd1b9a)) (q (w 0x134c1268b048f17 0x17340f386710996 0x317c1a787dc849b 0x9a408c85008f4b) (w 0x13940e087a500c6 0x89c12688250712 0x104c1a28725010a 0x12740908819102a))) (q (q (w 0x21409581210faa 0x1e2c095882084d3 0x21413484a10776 0x1fea134c4130242) (w 0x204c4a0891f086e 0x2141348437925e 0x247c6ff42698242 0x207c280c31f09cb)) (q (w 0x486042812104d2 0x2532134c0db17fd 0x14223abc0db0eae 0x201e0c083610162) (w 0x1be437182050d9e 0x2ecc2328bd301de 0x1c946248bf915d2 0x195c2984817868a))))) (q (q (q (q (w 0x12f46f4884f0c4e 0x41433e8757102e 0x104c1a28121010a 0xbf4149453188f2) (w 0x2c743858a9f06c2 0xa04430470b8e4a 0x1a2c0c083ab105f 0x13fc3c588df1b9a)) (q (w 0xd143928ae909be 0x441468a1e90bf 0x53c0b9813906c2 0x1f425e812713c6) (w 0x1e1440b806303ca 0x317c1a7867d0eae 0x14c46df885f0fce 0x4145fc8c4901c2))) (q (q (w 0xd140908085001a 0x81456945318826 0x3ba102c6f901de 0x163c4de467d95a6) (w 0x205e13c80de8eaf 0xd84284827d01bd 0x21862718da881bf 0x11c423783930db5)) (q (w 0xbda36dc619057a 0x209a0dfc2f5037e 0x217c614441b8836 0x1f5242fc34509be) (w 0x205c284486b849a 0x21840df481786c2 0x21d61a281bf900e 0x209443a82bf0db5)))) (q (q (q (w 0x21ae40a877910d6 0x14845f389a90c35 0x138c38548758cb2 0xa0438548798112) (w 0x122420d470b8d16 0xe2440c870b09b2 0x405f81d108e6 0x21e40778475000a)) (q (w 0x21d458e86e50dfa 0xd1417a82f701c2 0x208440d88150ef2 0x7c38a833e8837) (w 0x26c427e87a506be 0x209420d82bd057e 0x12f46f487d5049a 0x1de440a885f10d6))) (q (q (w 0x89c00681050a62 0x104c1a28121010a 0x217c1b98a128837 0x6fe1a28ae9037e) (w 0x106e20d812b0109 0xf5c42c87571095 0x7e415b81ad040e 0xcf438b8b1c87af)) (q (w 0xb6c29d861b0cb2 0x11642328749129a 0x215c13486f901a6 0x211c42687d90762) (w 0x214c1eb82b70f02 0x3845448085020a 0x6b410543d790f6 0x2c7442b87030dfe))))))) (q (q (q (q (q (q (w 0x15bc42c88990b12 0x155c32c82811096 0x3ac34585f90716 0xf5c26f8dcd12fa) (w 0x89c0828a8910f6 0x1e04423884d010a 0xf5e2be8dac8717 0xe8223ac5711449)) (q (w 0x14c603e803718ba 0x12ea2fcc1e500c6 0xe6c58081390996 0x11bc26c84530bf2) (w 0x1e0442681051132 0xdc1c189e30cc6 0x79403187d900fa 0x2fec1d887fb1b6a))) (q (q (w 0x2143318ab50fb2 0x4841c5834b069a 0x106c21b841b0826 0xa3467a438b810a) (w 0x5cc0c383610146 0x1f46c481270763 0x1e5c005806303ca 0x3843f2801718be)) (q (w 0x22cc1a2881f17f2 0x155c417441b8a02 0x6046248c870d16 0x207c43d84ff01d6) (w 0x225c4348795001a 0x214420d84df068a 0x21420981210716 0x4861c580850a02)))) (q (q (q (w 0xe2e09c84cb0861 0x20c2209c1e5120d 0x104c20dc01718be 0x1e2c46244138fde) (w 0x104a25dc4a10776 0x18c03e81e507a2 0x1fbc25d841b0016 0x104e095882887a3)) (q (w 0x1d921e8c3d11085 0x216a25dc07d03ca 0xec448343d187a2 0x18c03e81e51b12) (w 0x2fe43d5841b01c2 0x210c20983450fde 0x36fc42f88c48763 0xf4442183b1068a))) (q (q (w 0x484042800d10b6 0x9c2090c1211176 0x14bc64443b184b2 0xb9616382e487a3) (w 0x18c0f282ef0a61 0x1fa41a78c5f003a 0x53a209c121010a 0xe6c45081390996)) (q (w 0x79403e89e3006e 0x1bc1a78c5f003a 0x104c3f48121010a 0x21609088cd0242) (w 0xbe41a183410cf9 0x331c46c820314fa 0x235419d8dbb08ca 0x127444a8583162e))))) (q (q (q (q (w 0x22043d6810508f2 0x211415b8663115e 0x217446788bd001a 0x25e447b4121810a) (w 0x1d9c17788d50396 0x211453e8c5f069e 0xa444a5433b90ba 0x72c46f82b7106e)) (q (w 0x7ec5358a6c8827 0x104c1aa823305e2 0x15fc0e58a2d01a6 0x1d9c00f82ef11aa) (w 0x1eb40828c5f069e 0x211419d88af1102 0x2ada209c85d0fe2 0xb6c20dc9430682))) (q (q (w 0xeec2098229188e 0x48446384a111be 0xadc45788810f5a 0x233c0068845117a) (w 0x2c0a090c08510ba 0x8e462a833309b2 0xd0c1aa8c5104aa 0x3e443d82f90146)) (q (w 0xecc69c83c901c2 0x2c5c516889501a6 0xbbc46a857f0396 0x317c00b8767003e) (w 0x1ebc45788810f5a 0x233c3f882b70cc6 0xb6c602841a8793 0x8a615b8229188e)))) (q (q (q (w 0x160c58b82ef11a9 0x317c1a784130ece 0x48411483c9118e 0x22f43f8833b11b2) (w 0x211445788810f5a 0x214407885d119e 0x36169800d0646 0x278c1c58c5d0849)) (q (w 0xd3c3b381e500fa 0x9e4219412198be 0xd741af8a89015a 0x21409087f08453) (w 0x154628400d801a 0x7bc19787668243 0x25a426584d31486 0x198c006882b109e))) (q (q (w 0x236c04287f1010a 0x2fc114400d810a 0x2bb2042c02710f6 0x251468a81c90386) (w 0x1ef43cb82299546 0x213c26984cb065e 0xcee62f866305de 0x8a63e58229116d)) (q (w 0xc2c63f80d30f89 0x2af42a385410052 0x2f1a1a7c57f0396 0x19642ce868706aa) (w 0xc0a1c5c2c9079e 0x134c265832f0206 0xd3c1c586531bd2 0x3416982270656)))))) (q (q (q (q (q (w 0x198c56e82c91216 0x1422081c57f0396 0x1024181c7c502fe 0x11bc181438b871e) (w 0x150c2a38615081a 0x72c2bf81030716 0x34430833b0452 0x137466486888207)) (q (w 0x25143b643038cb6 0x40a1c5c03d0f2a 0xc0c1c58bb514ea 0x27dc3dd4103801a) (w 0xc0e1bb837310d2 0x40c1bbc4bd10c5 0x359441c410385d6 0x8a619d82290f6e))) (q (q (w 0x1ef46dd89c9175d 0x132c19783d50f2e 0xbbc42785cd09a6 0x253219dcc5f0cc6) (w 0x1cc445b8d1119d6 0x1f121e4c3030f96 0x2fc62880d501b6 0x1af419d83c9145a)) (q (w 0x2fe453e880703fe 0xe2c11483451892 0x8a64308bb50606 0xcee5518ceb1b71) (w 0x3408183770451 0x2184688833a8207 0x167439a422982fe 0x36d4114433b8d0e)))) (q (q (q (w 0x5fc51a866300a2 0x40c3d887e50fc2 0x40e00683030716 0x164c0f380d914fd) (w 0x173419787610f7a 0x134c2658c5f05de 0x29ea114c663109e 0x35c43de85bd04b2)) (q (w 0x198c26984cb065e 0x1ecc1e4c84f18be 0xe5a1e7c663001a 0xf140e386df0e1e) (w 0x11dc5768b6501e2 0x345428480231436 0x28d44a280d91546 0x218423283cf02fe))) (q (q (w 0x21dc2de8270879f 0xf5626984cb10e6 0x1e5c2e8813f11e5 0x2a9c5fd833310e6) (w 0x242c56e892b18be 0x23ca209c2c90cc6 0xf54427441b8b8e 0x2b7449582a300ee)) (q (w 0xb2448583cf1006 0x20fa1e7c6630206 0x8a40118aed038e 0x28d44a28aa31a2a) (w 0xf3c3db883902fe 0xf3e00688610206 0x2ed43e582690409 0x2ed440b4205856e))))) (q (q (q (q (w 0x8a410243d590c2 0x5fc3e2846510be 0x31245fc880707aa 0x21841e782eb068a) (w 0x40c00683030716 0x8a60f28c5c840b 0x1740418b4518a9 0xe4c35986c50dbe)) (q (w 0xae415d880113ee 0x19643a140838c32 0x17429d86c50c36 0x2bb21e7c80113ee) (w 0x26ec1e786111936 0x5fc5af8945146a 0x36416e81c704d2 0x3154340861a87ab))) (q (q (w 0x2bb44fb83cf0a76 0xb740e383d50692 0x251451a808304d2 0xf3e0bf8b5f01b2) (w 0xefc2838dcd1659 0x1b7c3908397078a 0x27dc01286b30d5e 0xefe30c82b90576)) (q (w 0xf560f385cd0ce1 0x1fb2102c3770409 0x1f7c486899f195a 0x2ac1e284d90fce) (w 0x11dc01184530c22 0x345428485051436 0x28d43f088611546 0x251407080d902fe)))) (q (q (q (w 0x9e451744338fca 0x26ec1348279835a 0xadc624894d06c2 0xf543f583cf068a) (w 0x6a421984bd0982 0x5fc51a894501b2 0x1ec43f287d30fc2 0xc0c1c58103040a)) (q (w 0x33ac6b14103801a 0x300c6238bbd0d7a 0x1ecc33183c8840b 0x2ed423280db040a) (w 0x28a406c838b0606 0x104a102c103001a 0x20e416483350272 0x14241a2828d0872))) (q (q (w 0x5fc47a866306c6 0x3408182050f8a 0x81453187e4840b 0xefa081c00d0206) (w 0xd8c1a2822f0106 0x23d455f89db128a 0x40a102c17f146a 0x2d24274410386ee)) (q (w 0x1ad43a78b2b0d12 0x1dc6ea88c9038e 0xb2448589a7014a 0x21c444f800d0f92) (w 0x1fa4331879f0f3a 0x6b43a6438b8382 0x31245fc80e517ce 0x115c015838b107a)))))))) (q (q (q (w 0x345450d84770c22 0x1e744388d111546 0xe2e00687c901b2 0xf2608a8c2106c1) (w 0x22d43318db50715 0x37c34341038206 0x1acc362805c8717 0x186415c82bb1002)) (q (w 0x2b7c595833a87ab 0x20c1a78051009a 0xb742608613077e 0x454505894d1546) (w 0x20e06c8b3702fe 0x218419dc6110715 0x36f21a7c17f1a2a 0x1eac48589a700ee))) (q (w 0x27ba1dfc8d30592 0x234c1df8c810b9e 0x8bc1a784c1079e 0x1ea443e8d21051a) (w 0x2cdc0bf81151156 0xd3e42181c101b2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14942159955973048942596),(6,1144037463540572278),(8,128657491853445),(11,118208037331091),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(44,9740061028098951421956),(45,9740205143287027277828),(46,9740205152083120300036),(53,76775201828336747751743524),(56,4353854987594686259231),(57,628947897159989207148361072787),(65,1695029518138803737528600487644240681887801350),(66,1315850145779235573523702049059669615573114886),(71,14942214005766452543494),(75,1139539363417579677),(79,74355727132375418844422291),(80,1139536614974202025),(81,95668115996806),(89,31435650401695414199042065),(90,9335119977568653639776),(91,123157584486496),(98,382836206641291283),(100,139103254782048),(111,18445006063051805628919876446629117958),(118,21103888012457994960991766700489900038),(119,10256777031044749778962),(120,10256777044239291965458),(127,69823915515782244624121992),(128,100065961246871),(129,628950012780069910921297272885),(142,531472589483319315),(143,4686004479955556556838),(144,12961453738228705761251635348446978052),(145,17181941989),(149,12148088985),(159,41542796948617237451180931734974898309),(161,16979550301),(169,819748051182075956),(183,117658147291287),(193,8560262138234951311496),(212,572010485097603104),(221,213312571523148),(223,247746667006440808347767626339732771192856),(238,314472437053737909420095504446),(254,3837377684775725506565),(256,55617339742085306919870537),(258,172883050476378771281436013161742277484550),(261,10847144907794660253730),(262,4686004453566807679023),(268,549710667369599468961834393641),(271,819750800968704162),(272,9224480048819228442774),(273,589328978649876424612900044962),(274,1035927981531652258),(276,112711284531333),(294,9335083924579090145332),(304,819750801170038951),(306,770206256728350874),(307,140754468823260),(308,454910295165779973),(315,1139545960823275701),(316,12961311734124985872754893483608768516),(324,609136625549358428175966994597),(332,869295344135118982),(333,11879563398),(334,9445602261633785372806),(342,609136321915757308587025834118),(345,106114751643782),(368,1031430429688086697),(370,101167217803411),(375,139103590129797),(377,1031429879932010560),(381,923331392703660166),(382,53332622581777),(384,96218610172044),(385,10201096245),(389,2048768509300306193827614299308036),(407,1126019767301546131),(408,1392794),(411,974901),(412,137454725513370),(413,1416257949502636888539536708977128156923412486),(423,23020401603372588591552837284970466303981734109209),(439,140750441873568),(440,35667370430758769628995625),(443,2072669),(445,887298196832829572),(446,109412279795844),(447,950348591616016516),(448,1022406185653944452),(450,11601985130493209187639614145578525047313469349894),(451,70126110225834137408020616),(453,1416263397509832546821295254832305282891366406),(458,269896318663066720822047588356),(459,11953940561512800755716),(463,127558718431365),(464,125358017413317),(465,112163609419908),(466,125357748953220),(467,125358017388676),(470,179226167279687),(471,179227241021511),(472,129758144102540),(474,14362935495),(475,15436677319),(476,15436792007),(478,292183169190877664491053064261),(484,3732381840981658155370560411082772),(487,95043462166699623801999093093012039649064314720165894),(488,1139539913710534820),(489,87421711753356),(490,137488200622284624870807494853313851080708),(491,454914145604149284),(492,55617340003333672759754888),(498,1153060609606262868),(503,123314529237294834260738094),(504,32947139744651717431099458),(505,16980476124),(506,923326993851793540),(509,653663775470538107444107870224),(510,6789226075724600008856),(511,986377388634980484),(512,1058434982672908420),(514,128657491853447),(517,53332622811168),(520,7416473913328426647685),(525,1139507473755119761),(528,121509793628330),(529,9445872489157910306969),(530,1144042962843959422),(531,139104999022685),(536,120956816408709),(538,163423802697231364241838096388),(539,864784047455862836),(544,1513254010118275088),(550,68010268698602296885641361),(565,3837377677628765667349),(570,531485236082286662),(573,292185285143130405016711774231),(580,172883050598112849332533722089189903155236),(583,999917878962077846),(586,15952318138319020976258692068065607686),(599,140754468626603),(600,14832853170),(605,129753714761861),(626,101167217844308),(627,151102985252886795056965713345359145844742),(628,12913153249393756520478),(629,866596112242180292797012377630),(630,1013430877136019603),(635,1144037465621479582),(640,99517144965204),(645,9408852909017017884806),(648,995342250450124820),(661,14499618279578013556770),(667,1053968771944571042),(679,97867072192659),(691,1071984270166769830),(693,8781690628810659405990),(697,486445391383535689),(722,15906726066),(727,35667112131296943449382950),(747,4686022498755132506159),(749,1648378493627318318),(756,1153060607928746038),(761,2576158204948905274243567503949862),(772,8560226109437932511365),(773,1148544911861424294),(774,1053962173935091798),(783,4538430527368699109414),(824,9335115476717939269796),(837,69826371108926),(838,382843355748802580),(842,140754603065566),(843,869292046204256390),(855,14351864145614343290884),(856,14352044320389790793794),(857,14499438098204019703812),(858,14647012050793696116740),(859,12064467880474358890500),(860,14794586003383372529668),(861,14794766178158820032578),(862,14610172612439680614406),(863,15089733908562725355524),(864,15089787958356128956422),(867,3252489),(868,14351918195407746891782),(869,14462598659850004201478),(870,3187039),(871,14794640053176776130566),(872,1031423832416919705),(873,139102919041057),(874,70126147164348933305843845),(875,3219773),(876,3252501),(877,16783369638937854833003918725222645766),(878,8560081976655523029125),(880,3252503),(884,3350811),(887,972878684850667655),(890,3219749),(891,3252517),(900,1819489437118480400),(906,11695532999000167858180),(907,3350845),(909,311984466277931287501548421126),(910,8449509606850861179033),(911,778596042343679486205485920379836140293900080452408213510),(913,3219805),(914,8523472958),(916,3252551),(917,3285319),(918,12148162693),(921,33551602663466231138893870),(922,14610298737421724516418),(923,1107986675685204131),(924,15053020595190753755202),(928,237713202667162534831030665222),(929,14499618272979467206722),(931,2150173130585465960775638837641236),(932,46733808017427),(933,4095654622003208814638),(937,89070240825423),(938,101167350997015),(943,900808995714924616),(947,1144003375592931454),(948,1026909785281298532),(949,89070912028804),(953,1035916984536039526),(962,963859390498111574),(964,126456052408487),(967,27448049725),(969,9076843046385531412643),(971,89070240825428),(976,564532698138107373520033136656),(990,729666712316706840),(993,118209782292633),(1006,810737003167514676),(1009,128657491853468),(1021,864780198695960640),(1024,3726625153942532038681),(1027,436899745752399889),(1038,77379554490086765215948960),(1048,138549337931908),(1060,423386199433338905),(1063,16980590812),(1071,3691713020301473242589985673584695),(1072,572010485164548127),(1073,2072796),(1074,1153060607593283648),(1075,8043591160838724321420),(1079,1026919682362122292),(1081,128657491853396),(1083,119860459036756),(1085,531458844581601302),(1087,1026913084486623269),(1091,1053968771273293926),(1102,9224480046622352752787),(1104,1053965472738410592),(1106,999920078253908125),(1110,1925351),(1112,5571353606157746216985),(1134,423386197889835030),(1136,4058752127206357917737),(1137,8523224525002375504008),(1138,1013405584475791494),(1139,23575861470592067547824134),(1140,1153027618821578897),(1141,2150158270771006118228631549427716),(1142,144296506903552030783294527340900364894212),(1143,32989040254996),(1144,77077212341178725563400278),(1145,1062946280089821329),(1146,436884902144081945),(1147,454896551404675113),(1148,127558718603445),(1149,8560320664682497744916),(1150,90713736257586),(1151,463904850171019305),(1152,140750441807905),(1153,17181450400),(1154,2023578),(1156,4058752127205888016406),(1157,137450900152477),(1158,193140408490553001469529890820),(1159,15369412786),(1160,126457260343401),(1161,1013405584475758726),(1163,35667370430758769427669033),(1164,572010485164728352),(1165,9076870067985375895718),(1167,12349513875),(1168,140204713017537),(1169,2150158270771006118235229424582662),(1170,8449514108801221181593),(1172,9445746396616225005728),(1173,95668115996756),(1174,8560302678878136615048),(1176,1139540462862246052),(1177,7121204412059384750216),(1178,8449514106052442112136),(1179,140754468946149),(1180,869294245227577480),(1181,47834460618772),(1183,17181942010),(1184,101167217844387),(1185,32989040255012),(1186,3579051192005664382998),(1187,8560158545546373832840),(1188,101167352037526),(1190,30240126828564),(1191,140754468774052),(1192,574469467638996418572978274436),(1193,125357748199465),(1194,56631627382820),(1196,101167351939222),(1197,8523368657784919367830),(1198,9076626847213796139155),(1199,17114833127),(1201,1044936279962452104),(1202,1044936280767799432),(1203,1139538264443338921),(1204,1482915),(1205,1062977070912282820),(1206,70126146975197199200444552),(1207,125906430795912),(1210,9445872500153563455641),(1213,97318121750662),(1214,572024229395619902),(1215,38387748668284466287271977),(1216,2056318),(1217,8301940143016331362440),(1218,801725400429879351),(1219,106115020169379),(1220,1153061709118447831),(1221,1148557009979449559),(1222,1139541010738348096),(1223,106115221495968),(1224,1153027618821636249),(1225,7416419876731041923208),(1227,62870636635070970534658181),(1228,1062977070777532579),(1229,12148162729),(1230,9445872513899069374488),(1231,8523395679382683590806),(1232,127558718357668),(1233,127558718357673),(1234,16778674351),(1235,1126000522693836934),(1237,16980590817),(1239,141304223498324),(1240,69825297104947),(1241,3726625148993857298457),(1243,139653010940059),(1244,499958389490360388),(1245,35738288791561),(1246,70126220906306276448059542),(1247,17114218666),(1248,1744450650320982405170890815881220),(1250,59380540940324),(1251,8523364151435908800665),(1253,8707921674610912297129),(1254,69822587350213885338714246),(1255,9076811514592278274246),(1256,1108014716520554694),(1257,9445872507302671352016),(1258,1153060609606852828),(1259,9408965504506401276067),(1260,16778715290),(1261,382838957232390169),(1263,1040457422434017446),(1264,9408947490659057287334),(1265,139103992840332),(1267,414377900465856589),(1268,8560320698774203957381),(1269,328785314464317460),(1270,141304223744096),(1271,1062962223813787805),(1272,455615133428830169469295992983),(1273,106115221422129),(1274,382835108740366361),(1275,382851052867067929),(1276,120960037683357),(1277,8707903660214080315556),(1278,75566940577962411049762978),(1279,9335160516013486391474),(1280,328785314934104084),(1284,3837377677627759034388),(1285,436884899660742676),(1287,139102919065757),(1288,828755251309977733),(1289,50583374045252),(1290,17047142519),(1291,129757876101284),(1292,125909249663177),(1293,50583374045204),(1294,9076838516946374115497),(1296,968371786755547283),(1297,126455314186407),(1299,1153060608667295901),(1300,414377898989232148),(1301,414377898519330836),(1302,454893802491289620),(1303,1582191373794443236556237485244420),(1304,67626139820052),(1305,9371954913971772252307),(1306,382835107532316680),(1307,17114833146),(1308,8707921676260649337003),(1310,531454996156563478),(1311,76775866352538295909933203),(1312,1107986125593690151),(1313,1482916),(1314,106115020169380),(1315,628947897159993720095179522198),(1316,869295345141883030),(1318,1148544913740734662),(1319,108308070047826),(1320,70125113957525223174881433),(1321,713079154663467799570886598672),(1322,120956816400529),(1323,531478088451285062),(1326,96768365977740),(1330,67707963330589116440182935),(1331,6789226070776260771984),(1333,252561531298705554139634515972),(1334,531472590490353686),(1336,109962438172777),(1337,8560262142083443769413),(1339,1153027619761160345),(1340,14631403667),(1342,463904850171043881),(1345,123708548112408),(1346,140753461944465),(1348,531458844581601318),(1349,140204713132252),(1350,963840147165290563),(1351,12885663808),(1352,972865490710093833),(1353,972878685320454167),(1355,193137990638882247014325813254),(1357,105565464821812),(1358,139103724937412),(1360,382838957366747161),(1361,414377898519330841),(1362,1148557009979482332),(1363,1925303),(1364,12349530247),(1365,783714856385847430),(1367,100617260425342),(1369,137453651771549),(1370,2048163),(1372,9445881507354093740233),(1373,31435797935126603150729241),(1374,3984965149811403948052),(1375,382838957232504857),(1376,3984965149813551734820),(1377,3837377677628564643910),(1379,3837386668332527419400),(1380,869295345208918169),(1381,106114214789273),(1382,69823915659915026832359586),(1383,140204243271902),(1384,17114341536),(1386,4353854987594887520281),(1387,8781695141208057897161),(1389,1148524020201029792),(1390,16778715311),(1391,14647012061241271173124),(1392,14698340509),(1393,7416383839136856023180),(1394,139103590645979),(1395,999920078253867165),(1396,4161200135),(1398,25692736069540179337207812),(1399,3286111874179291240596150509764612),(1401,1148547113166889158),(1402,8560320698774136848516),(1403,1416257950167352303431773356088604196950310948),(1404,1582191373794258791633498526580740),(1405,16980025498),(1406,1139548708125474840),(1408,1053962173263904832),(1410,1053962173263806516),(1413,1139541013557887076),(1414,3837107435809445978117),(1415,436871705521192977),(1416,2576128492272046993798200480104454),(1417,17181941980),(1418,3837377677628094578708),(1419,17282012708759935339513769215345893382),(1420,463926291654434857),(1421,30830265051100522454581254),(1422,123314344747336099095494722),(1424,463926292661215268),(1425,76473081517829874771214504),(1427,83014805782536),(1429,119688341966159519812812806),(1432,1677885447),(1433,76776124665504871040131198),(1434,1062976521022054601),(1435,53332421550100),(1436,1053962173263708200),(1437,71335072983981706570145956),(1438,69827176611919),(1439,572024230804463647),(1440,136127071398036826470888273034426607255556),(1441,15504023721),(1443,3911142141423159754772),(1444,427877700808679444),(1445,292768063391211537),(1446,139105000005852),(1448,141304223744064),(1449,141304223498319),(1450,5704802324),(1451,9371954918367268421789),(1452,46734747738132),(1453,973052910733325468065098907668),(1455,6510207008),(1456,75566940325728392431321220),(1457,184665178586120197),(1459,864790645533081752),(1460,12953510069),(1461,2147688455),(1462,4353900032386247475235),(1464,3837251552646923583513),(1465,4686022498752112500783),(1466,468400752277372933),(1468,292756517445337105),(1469,172876403707595627457809703618777637322758),(1470,283744370790965268),(1471,436883800551792660),(1472,486445941138989091),(1473,118479416146543790589607942),(1474,1139548708125704244),(1475,139104126992484),(1476,51682885672982),(1477,1139541012483932224),(1478,1139548708125802560),(1479,140754468700365),(1480,1062975421308764229),(1481,1153060607592955928),(1482,1139548710139166804),(1483,138554170360012),(1484,1134996177076502669),(1485,8707854109071898083485),(1486,4095645585116200509448),(1489,3837377657284981891077),(1490,8707894651365222547588),(1491,980472087565787576298069237766),(1492,19607695129203419520865495694713159684),(1493,9445872513898934706208),(1494,17614096571487847502423012084151386128),(1495,1062976521022021796),(1496,100063477383175),(1497,6174711875),(1498,6510313551),(1499,292766963879583761),(1500,3837377677625946963973),(1501,135252212498582),(1502,571992890830872617),(1503,257510570782376071020819980296),(1505,1153061159564165246),(1506,4686004478308705255474),(1509,486447590608248900),(1510,5922721126019523259307649279262724),(1511,499956736397221924),(1512,4501537032622934736915),(1513,53332488216599),(1515,15504023733),(1516,4501537039771236974642),(1517,8523368657784315240595),(1518,15369437365),(1519,3984965149814021595204),(1520,574474001664461018863875989637),(1521,4990047236500343923828957760905298),(1522,572024230268117079),(1524,3837386668332997222408),(1525,14499438109751106387972),(1526,887309743919513732),(1528,8560302670631463493768),(1529,135252279746710),(1532,571992890495377430),(1533,16778502291),(1534,138555243602052),(1536,212947450041573385342862540804),(1538,436884902009823263),(1541,1058471817587605638),(1542,140754468798693),(1543,4685972947612547407904),(1544,3726625139097782788121),(1545,140754468831467),(1546,436884902143983641),(1547,71335183677961895713243301),(1548,896281203341713430),(1549,423386197889835033),(1550,9224480051571229081778),(1551,4058752127208035762198),(1554,2576170576490284032236265043787782),(1557,531476438915391558),(1558,122602056712224),(1560,12148162597),(1566,869290396399935622),(1567,609136625549169268745078964393),(1568,8052418705686226400895598757724164),(1569,3984965149811873849380),(1570,106179065827373837923690248959914928029700),(1571,436884902009708561),(1572,571992890495377446),(1573,118780098020886115820675078),(1574,31435650401695414199025681),(1576,1582191373794258791636246970105860),(1577,4353895523839958990921),(1578,53332622319625),(1579,140754603163879),(1580,12953501750),(1582,112711284588701),(1583,1335453),(1586,129208120172745),(1587,139104999809181),(1588,982954919004746136508650536964),(1589,3837377668281373466660),(1591,972878685253345416),(1592,8523220017553987543176),(1593,65288746528717261757423752),(1594,2555776747748813120732280580546566),(1596,140754468831325),(1597,140754467790941),(1598,3984965149813551693844),(1600,2056396),(1601,75565981279679744934830142),(1602,1112484776747786402),(1606,619044377066922967649819574422),(1607,1153061708850012379),(1608,3578997148809330630676),(1609,70125113957525223174865041),(1610,70125113957525223174865049),(1612,7084364974254185283648),(1614,7951019038277249810684646955024390),(1615,1153061709118619823),(1616,9335119975918446379048),(1618,1040432130579177622),(1619,1747441190741540880),(1621,70126146975193350909526149),(1623,990879889489084561),(1624,8560118009301033877637),(1625,1044936279962296453),(1629,7785341243557791547526),(1632,16913375450),(1633,3837359656632179630088),(1634,120956816351372),(1635,436899746289295377),(1638,1153060608667132061),(1639,995351048690933780),(1640,139104060407931),(1641,140754267209800),(1642,135252279746726),(1643,1040457421293019305),(1644,140754468946155),(1646,16980345025),(1647,12148048019),(1648,9334975832140383756433),(1649,463901001746030614),(1651,138550613155986),(1653,119988322805682997972582406),(1654,9371972910221762240575),(1655,1744480360882367976155257424183302),(1657,14698299549),(1659,995386233062858777),(1661,137454725513391),(1662,1482885),(1663,436871705521209361),(1664,572024230804963375),(1665,1062946280425365637),(1666,990912325283455116),(1667,486444290798067732),(1668,1507509),(1670,1148553157863170223),(1671,140754468741277),(1672,50583239335955),(1673,3837377677625947004933),(1674,414377900465627161),(1676,3837359656632314044433),(1677,140754468946125),(1679,1144053408405110880),(1680,9297843613623650861104),(1681,391847256133115929),(1683,6494019602855209246818),(1685,531454995149824019),(1687,54429986775078),(1688,125355600715860),(1689,139103052759124),(1690,100617462030489),(1691,12282405033),(1693,4353679326865300561939),(1694,1482921),(1695,70730204146716229030150216),(1696,16778698922),(1697,1941722),(1698,3837377660033761067016),(1699,1482789),(1700,74357424408491479600349384),(1701,118210453495961),(1702,17181941996),(1703,1108004270019068039),(1704,828762948428431383),(1705,74355727132375419045748880),(1706,12953493657),(1707,12953493673),(1709,12282405017),(1710,463904850170945558),(1712,1876149),(1715,1040432131183337622),(1717,69822255308815611099938950),(1718,1053967671761666148),(1720,1053962173263577112),(1721,8560320698774472695972),(1723,869290396399902854),(1726,17114046611),(1729,9224277360995728564358),(1733,121509256011858),(1734,1139539363417530501),(1736,9224480048819295674536),(1737,9335119983066211860566),(1739,2089213),(1741,9224173773256496644230),(1747,1139537714687344840),(1750,3837377681477190885412),(1754,16980590685),(1755,1139537714687484104),(1758,1031414485225668742),(1766,4686004472810408943686),(1769,1062939682617262214),(1771,1139536614974365860),(1772,21103462054624358195704909875957137414),(1778,139100167626909),(1780,16980566236),(1784,76776124651994073097543806),(1785,64877494984711),(1789,455614528965879823710009999493),(1792,55616823449457014810411142),(1793,13691666586)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2479550 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf1405581c31219 0x345423b850915da 0x2d021dfc02301b2 0x72c02880570386) (w 0x186a1e2c02301b2 0x140d880f108aa 0x309437086f703a6 0x161a383491656)) (q (w 0x189464085951ae5 0x29402989a71126 0x20341e788d3000a 0xd1c1df84c1078a) (w 0x1eac421834f0692 0xb540e08b371416 0x1ea445580830046 0x5fc06c811510fa))) (q (q (w 0x34844dd8278800b 0x8c002834505ea 0x282c08a808305aa 0x21f43d488ab02fe) (w 0x1f3c3f780d9119a 0x28a2002c103001a 0x21f43d482050982 0x1446687cf01b2)) (q (w 0x40c45d8103001a 0x14e2da8d70800b 0x11da041c1391ae1 0x5b45734103871e) (w 0x1c6e680f083a7 0x132c682400786ea 0x16f412c826c840b 0x278c03e840084f3)))) (q (q (q (w 0x317c3cf88a1065e 0x36dc4ea42d58cc6 0xefe33183e4869f 0xf3e4d382ab11e5) (w 0x315408944138c4a 0x43c01289c08867 0x27dc27184fd146a 0xae415d89b112fa)) (q (w 0xb744a686130c32 0x3643c088471546 0x215c1c98ade88cb 0x211c19e8b4d0e22) (w 0x215227ec6630f02 0x214400687b908ca 0x132c5804465800a 0x71c47644ff89a6))) (q (q (w 0x21342cd83d110ae 0xe0c0e08781108e 0x1c4419e45318056 0x16f603e87fa8a77) (w 0x1af454e85d910b1 0x72c5878ceb10ae 0x17363c08847109a 0x198c427853109fd)) (q (w 0x2cdc23b8d110fb2 0x343dc885501b2 0x144288465151e 0x14c62e5867688cb) (w 0xb7430c84fd13ed 0x36455184bd13b6 0x14428800d0f72 0x173e13f855a89fb))))) (q (q (q (q (w 0xe0c67585cd0d7a 0x11dc6888b7f0c2a 0x2164547857908e2 0x2c3c42b898d142e) (w 0x1e04423884d0396 0x36427e81c108ca 0x143dc885110aa 0x16f413a4465801a)) (q (w 0x2fec15285c7156a 0x198c23287f70fb2 0x216c00284fd0382 0x6fc3db4005800a) (w 0xba41738311056a 0x7ac232c7b30f6a 0x35c227ec7b50f66 0x19d468d84b30b4a))) (q (q (w 0xb243318afb0ce6 0x2d9a2dec3450f6e 0x3411385cd83e2 0xe1624483848bf3) (w 0x14246b886d30f61 0x19f630484390886 0x193c3c98a330f79 0xa2431682e28d03)) (q (w 0x19f4369c6810652 0x1f1c632864f0766 0xe143e681dd0b16 0x1eec3e08dad0f7e) (w 0x89c3e48b670eda 0x342fc87cb0afe 0x150c30786888cfb 0x6aa372c3890e3e)))) (q (q (q (w 0x53c0a8844f02d2 0xecc36980310c12 0x7742c587c70c9e 0x1b943df83850f9a) (w 0x15fc33e84bd0f62 0x1f045b385f90f96 0x343e4876d0f76 0x194c51f41ab844e)) (q (w 0x37640fa87c70f7a 0x129c3df83d70f96 0xd143db87c90eda 0x3f40f787bc83bb) (w 0xccc0dc8227191a 0x3f632986630582 0x110c2fb89fd0ced 0xecc63286810c12))) (q (q (w 0x1f1c32980fd0b16 0x16f43b681dd1bb2 0xb0417383330372 0x1f2433183450f6e) (w 0x16d42e2808281fb 0x3f425e86770f62 0x1ed40d5866315f6 0x6fa041c00d000a)) (q (w 0xb8c18887b70db6 0x7a43de80bd058e 0x13f423287cb03b2 0x1ecc3b687bb0f6a) (w 0x16fc0f5867081fb 0x16b466886888357 0x29920dfc9c50912 0x193c1d980730202)))))) (q (q (q (q (q (w 0x217c57b87c70f7e 0xb1c48f83110f6e 0x1ecc3e487bb0f82 0x7a43de4073801a) (w 0x15ac3df41dd83b2 0x2bdc0fc85ed0f8e 0x1edc17a867510be 0x24c418882b50c52)) (q (w 0x1cc0ee82e905ce 0x6ac3e581bf0f9a 0x1f0407e84bd0f62 0x1ecc3e487b50f76) (w 0x34dc3db4073801a 0x1ecc3da8073068a 0x1ce0028083001a 0xcfa041c4d3171d))) (q (q (w 0xa3c07ec6cf0e26 0x1de41af8c15100e 0x6ae0bf88611036 0x44c63280571031) (w 0x364409c80e1160a 0xb2419a830718ce 0xd1440886530cc6 0x20843ea82270356)) (q (w 0xddc0bf850509be 0x1cc00682270656 0x32120d5c0051046 0x198c1998307050e) (w 0x204416489491bca 0x29cc23741bf868a 0xf5c126882483bb 0x1844527424d86ee)))) (q (q (q (w 0x174c58286871396 0x218c2ff84d30996 0x22921c2c5970b7e 0x319c58244658996) (w 0x319427ec66308ca 0xe144128489104e 0x136426f84391042 0x206c40a85050a12)) (q (w 0x208c1b0828d0fe6 0x28e21c2c81906ee 0x10e441084fd0b6a 0x165c282850909be) (w 0xb24331890b12f6 0x16d433b456b8ef6 0x13f625e866309fa 0x1f7421c806707c5))) (q (q (w 0x37346f285070752 0x13f441084a309be 0xccc19a89b70ad6 0x2044164866317f6) (w 0x20642cb8385068a 0x1fcc0bf800d049a 0x1441180730356 0x3f20d5c0050faa)) (q (w 0x23d45af8b6b10c2 0x5fc1b08291051e 0x50e0a18688849b 0x160c648846d0799) (w 0x50c27d838580ae 0x13f60028073049a 0x110439e86d7067d 0x2f5c6a4456b8a0e))))) (q (q (q (q (w 0x23e22dec4a71116 0x189c30e85bd0b22 0x3f22dec84f0c4a 0x13f42b585f789c6) (w 0xa3c148824d0982 0x2dac00288f506c2 0x936039817f16be 0x1d0c36486590bad)) (q (w 0x13f6220873d0e76 0x196c19f87170e71 0x37c343856b8cb2 0x1ffc284843b10c2) (w 0x44a06fc7f90eea 0x124447380e11376 0x37a4343862704fa 0x1dd43ff856b109e))) (q (q (w 0x137c40283610ff2 0x13040a184d909c6 0xeec25380df097a 0x9341af8005001a) (w 0x17fa06fc07302fe 0x174c40485bf0b22 0x184430a86870a8a 0x13f4204840d08de)) (q (w 0x218428488070872 0x6a43fc87750ffe 0x15163fe8361051a 0x175e2b58b7311cd) (w 0x17e63fc87750ffe 0x189c244899f1015 0x44c427880901c2 0x20142fc89bb0b7a)))) (q (q (q (w 0x50c26c84e309be 0x1ff42a284bd0982 0x1fe41af836101be 0x14006824d0ffe) (w 0x37e039817f0356 0xd7c1b08bb30bad 0x331c4308725044e 0x37c00285090876)) (q (w 0x50e039817f16d6 0x13f4204833b08dd 0x21840d487251766 0x89c403817f0a12) (w 0x37c0a1817f16d6 0x14a430d414380e6 0x1ad435d80f1057a 0x93638887130dc2))) (q (q (w 0x12f442786291335 0x37e0d580df0286 0x2ecc30889e70ad5 0x1a1c13e80fc8287) (w 0xd84392835f0286 0x5fc2848861100e 0x239c02b844081fb 0x6d219dc6c10e7e)) (q (w 0x94c23786190c2a 0xcec11683e90812 0x44c1b18c4b11ce 0x1c14078833f1416) (w 0x23c36586e10e26 0xd241a28b2b0d9e 0x2d7c6888bb3068e 0x5fc28284df0a12))))))) (q (q (q (q (q (q (w 0xcfc36b86de845b 0x2c4089836301e2 0xd241a2822d0156 0x141426f85091a22) (w 0x37c002822d82fe 0x1ce039817f16d6 0x312c2cf81b30c35 0x44c11a80071246)) (q (w 0x110419d86850b06 0x1b2c25f84c109f6 0x11a45af86c10e7e 0x1ce1bb8072800f) (w 0x2ea206fc33f06c5 0x1c942eb41b397d6 0x6cc3098c9c84a7 0x6aa19dc7251752))) (q (q (w 0x28c2039c0730192 0x134c29841ab8e8e 0xe2e430838a8913 0x21f407e84c10ad5) (w 0x13ec2fb868889f7 0xa3c0bf8b6b0e4a 0x203447a8c150522 0x3400280730f9e)) (q (w 0x15ac6238c2489fb 0x38430e8a408a53 0x14467f89a70462 0xcfc38986cf014a) (w 0x2804220453186aa 0x23e2003c4c1000e 0x170c0f885910826 0x3c2209c7ab11a6)))) (q (q (q (w 0x119c505861b0186 0x15fc290854308da 0x141c44984df0826 0x1b8439f8007070a) (w 0xd8c59589230d82 0xb042948531188e 0x8b442184c1097e 0x21f445587ab0fde)) (q (w 0x2dac1a38349068a 0x8e2003c80d02fe 0x1f3a061c0570b06 0x1cc41484fd000e) (w 0xcfa003c00d000a 0x35c0688469049a 0x94c05481150226 0x25f4344836109c6))) (q (q (w 0xd7c26084bf09f6 0x89c43e88ab01fa 0xe2a07ec17f16d6 0x1f3a116c689085a) (w 0x34dc42140fd81fa 0x20a400380fd068a 0x1e006800500e6 0x36f2039c5c30c09)) (q (w 0x35c5b140fd83e6 0xa44147833a849b 0x243c31688f8870b 0x104e01e8cee8717) (w 0x1e33d8353000d 0xcc1d144fb9a8e 0x13f630c846e8747 0x1b2c11786d701bd))))) (q (q (q (q (w 0x8be518822c81bf 0x15ac34484e304a5 0x4544dd822f0982 0x142208ac17f06c2) (w 0x4520a1c22d0286 0x5fc1af872516aa 0x33fc06f8112822b 0xd1c1a481bf01c2)) (q (w 0xcac40d8779000e 0x1ed40bf87d5044e 0x1427d8829001a 0x269a06fc67b06a6) (w 0x9d44f78077170a 0xe1414688110b8e 0x9343ea80df06c2 0x1de441480070382))) (q (q (w 0x1ed40bf88150ef6 0x19ec006800509f6 0x338458240df86a6 0x198c3bd8139134e) (w 0x198c1648335154e 0x7041a288110faa 0x37c3f98829000e 0x13ec33d8353000a)) (q (w 0x6c42b5861a837f 0x10d42608469035e 0x45406880d70286 0x37c0df817f06be) (w 0x1ed43bc88151036 0x14006800709f6 0x43a003c67b06a6 0x118c19740df86ae)))) (q (q (q (w 0x331406680810c4e 0x266208ac13714ca 0x324466414383c2 0x19ec00380051046) (w 0x5ec365400786a6 0x6be13e88e68193 0x2fc20dfc6511439 0x157a116c06f0b2e)) (q (w 0x8042bb83ab0d06 0xeac3418c1e845f 0x314a129c2010aee 0xde42ac427d88aa) (w 0x165c496438586ea 0x244a234c3b9086b 0x4ba27dc12d0426 0x324c051452980d2))) (q (q (w 0x922298c59712f6 0x165c4bd85310426 0xd7c0ad84948a8b 0x55c042415b977a) (w 0xcbc33580188ad7 0x16f626484cf065f 0x20419a866d065d 0x4dc2de85d7998a)) (q (w 0x317c52181ef0ee6 0x2afc5bd89da8bef 0xac56f45f9976e 0x32045598b968ce3) (w 0x1a0602b82368cfb 0x52a369c66d17f5 0x1f7236dc1370b7a 0x5440a5807d026e)))))) (q (q (q (q (q (w 0x23940a646e598be 0xdcc1bc853e8def 0x1be60ba8ba686e7 0x1fb237ec1350535) (w 0x2ea2fbc2c30bee 0xa6c4f746ff80be 0xe940c5800b006a 0xe9626387e28317)) (q (w 0x1f52381c6631339 0x13345c747059a1e 0x640088d3e8e17 0x334c32f86610e16) (w 0x3260ba80c88e1f 0x1a22389c5c71a99 0x133c4fc471782b6 0xb0c38fcaa70cfa))) (q (q (w 0x65c38f47318fde 0x210c16487ef0f9e 0xf1416e471f868a 0x2cac1268a3515be) (w 0x3642fc8b7906ae 0x21f41a383490e3e 0x6aa126c7a91156 0x6ae32c865b0c22)) (q (w 0x8be1298755045d 0xd7c477856b1285 0x2fac17b425397f2 0x131c55387e28ad7) (w 0x91a2fcc4d1099a 0x14b44b3424780d2 0x98614382608e7b 0x2fca143c6510f25)))) (q (q (q (w 0x19345dd47478c9a 0x1d3e1648d668e9b 0x21ea3aac3371511 0x132c5724757866e) (w 0x1d9633183348ec3 0x242a3bcc65d1515 0x10458d478b8592 0x9f6321827c8f27)) (q (w 0x2f823d2c3371479 0x188c61f47bb8b1e 0x1fe620f8ca08f7f 0x354a156c6510559) (w 0xb442a748078632 0x202e00a8e008a9f 0xdc2408c63f1b99 0x2c6fd43718aea))) (q (q (w 0x3f600580fc8aeb 0x1c0a185c3790615 0x1a9c38747038d4e 0x16be32185ae8e1f) (w 0x139a321c63f12fd 0x160458b44e7885e 0x4fe049813e8b03 0xf521e2c03b0789)) (q (w 0x1aa4606403b8076 0x201e326880687ab 0x2b021b8c64506e1 0x191410c48158afa) (w 0x4fe1fb813e8433 0x1cf2042c2d70109 0x26c417b473d8b12 0x11da0aec15f02ba))))) (q (q (q (q (w 0x184c17b415f8722 0x2d821c8c157167e 0x14da40bc0110036 0xc320dec5a9037a) (w 0x157229bc651042e 0x35c2020c041007e 0x208e1648aa719e6 0x2fc2090c04f0241)) (q (w 0x20be2c88065073a 0x1bc3e181bf08d1 0xdea234c49f0632 0x15241438837806a) (w 0x217e2968585142e 0x2e6a435c18f18e5 0x27ba222c4450b92 0x21d6679867d1a86))) (q (q (w 0x1bda43cc3370009 0x2e5237bc2550102 0x304087487b8cbe 0x329c28340c1819e) (w 0x137c60d40cf8816 0x22360f183289107 0xbdc1048207145d 0x62c0a8420785ea)) (q (w 0x208c04084450b92 0x1b6c5cc418b8f62 0x1fbc0cb8c5f02a2 0xb2423442098f9e) (w 0x2266126880c9123 0xd4c00680070f89 0x208a452c6350cf6 0xd143db87b1099e)))) (q (q (q (w 0x356c3dbc8a50412 0x284c3e188c4914f 0x20a41268389101a 0x82425e88a71126) (w 0x20a2104c7b7114a 0x82423488a71132 0x234c3db88a50592 0x82645d83451086)) (q (w 0x229435385f91625 0x17e6353897488d3 0x2c2a3dbc4690411 0x13446798a2704ce) (w 0x1a9c2f442678d4e 0xd1445287b70bd3 0x2a0c1fa42098412 0x1114662818b0736))) (q (q (w 0x317c4118081099e 0x2c3de418b8f62 0x62c45247b78026 0xa6c1d88b968317) (w 0x4e409a84cf1a86 0x20c403e814702a2 0x1fbc0cb8c5f0db6 0x62c45283b18f56)) (q (w 0x61404482928317 0x73c35786eb0e0e 0xd7c63580ad038e 0x171c300408986ba) (w 0x1bae2da83a48527 0x208e3398d1b0cea 0x9e433c8a270749 0x1dc404442798e16)))))))) (q (q (q (q (q (q (q (w 0x1a9c27c8d0f0fb6 0x205416b8c7c8113 0x11aa1d2c3890afa 0x12f423b846f05ae) (w 0x2241d285ad0cf2 0x1a9c2be83890e92 0x62e234818a8113 0x1f3a16bcd090f69)) (q (w 0x12521d2c8a50e06 0x18d45de835f0722 0x2c62234cae90e4a 0x3b631a80ed06ea) (w 0x5cc1b0828d0525 0x1c3c24f844b0a32 0xafc38a42938d4e 0xbd45ba833f038a))) (q (q (w 0x2ba40ff828f179e 0xe244dc874a892b 0x12543928ae901da 0xa4c31a857f08d2) (w 0x13e41d283b10bd2 0x1a2426c85d3114a 0x14842ed42938c6a 0x11ac004861b0ec6)) (q (w 0x9a45e781fb01a6 0xadc0e58c49145a 0x17a457480ed0526 0x1c9445283a50762) (w 0x343a004c6350afe 0x12563ed82938d4e 0x150c36b81cb067d 0x1ccc2ed838f0eb6)))) (q (q (q (w 0x196432d82f503fe 0x11a400486130c1e 0x12543928ae901da 0xe941d884f90bd2) (w 0x2631a88a50afe 0x1ad436680e909d1 0x3b60b187110e1a 0x28b42a180d311d9)) (q (w 0x7ec076833f0396 0x196c17b82f503fa 0x1a2c309860f0cb2 0x11a424a80090d0e) (w 0x1c941d885e915d2 0x18d445284f90afe 0x2240a94009874a 0x1f5c42185f91066))) (q (q (w 0x241d288a50fea 0x2592076c2090316 0x54e0378597063e 0x1f462f86db1061) (w 0x2c842d681c104ea 0x260a0b1c1970ae6 0x1bc414875701c2 0x20c20fec7ef02a6)) (q (w 0x317c0fc86db0dba 0x163409588291892 0x7f4449816311ae 0x20343f78197054a) (w 0x62c00483a5114a 0x1f4a076c0ed0412 0x1c120b1c6a71a1e 0xe9c11641fd8d4e))))) (q (q (q (q (w 0x9e404481e50e1e 0x7f42e382a50e16 0x240b186a70256 0x3b40c58209074a) (w 0xa4c4694009914a 0x2645280090fd6 0x26bc4d5870b10f5 0x2445d408989f2)) (q (w 0x2600488a50112 0x2314449822f11ad 0xc643e18891037e 0xd1431a88430592) (w 0x13ea044c8a5074a 0x25ec4a8824f01e6 0x10d4435896d0092 0x164c24f882f00de))) (q (q (w 0xc7c5ee40ed8632 0x20a40fc8c488317 0x3b40a989351086 0x1fba076c2a500de) (w 0x94c42183190e3a 0x18d43d4887d1156 0x54c0c5882882a7 0x24452808901da)) (q (w 0x356c4104089874a 0x54e38f88a481db 0x356c41488fd079d 0x1c5c42189b10cae) (w 0x1fbc0a9846902b6 0x18d41d288a509f2 0x22440687a91156 0x22600485c30f56)))) (q (q (q (w 0x35320a9c5911819 0x22940adc5bf0d4e 0x152a044c0090112 0x10741d1418b982e) (w 0xa9413a89a10413 0x20342c985c303ce 0x18d40ad8006845b 0x189450c8c80845f)) (q (w 0x269c0cd8cae84a7 0x27dc1c184451902 0x12f430c8843026e 0x28ac16e894d1062) (w 0x317c3d581c103e6 0x12f427643a381b2 0x11dc418832f118a 0xe0c1ce83991276))) (q (q (w 0xe9e62f85911342 0x1a1c3448b9d0e81 0x2804126817506b6 0xe9c449858300ae) (w 0x3645bc81ab0746 0x21f43d487ef1052 0x18d400384f91156 0xcba1d1c22f1ac2)) (q (w 0xe741cc87dd0da6 0x1f5462f85911342 0x3641d387ee8763 0x8b440681e70762) (w 0x1c1178d610746 0x16745a3422f8c6a 0x2af4343868908ce 0x93455d81ab1456)))))) (q (q (q (q (q (w 0x20a42bf80d90396 0x13e4455887d11a6 0x9361178635000e 0x289c33c887f0a21) (w 0x7f406c85c70d4e 0x8bc31a8007049a 0x1bdc53c424d844e 0x4dc2de8cf30662)) (q (w 0xa94681883105a2 0x1d121d1cc5f0f56 0xe4c26185211882 0x27dc68a8b59168e) (w 0xc0c06c86891906 0x210a1d3c4a9020a 0xe9c1a28cf30592 0x350c26481390cda))) (q (q (w 0x22ac46981ab0746 0x3643f783031662 0x13e4082880d1052 0x9341178635000e) (w 0x18d40fe8006845f 0x19e467b827883fb 0x9e635385c7054a 0x1c11781fd02c6)) (q (w 0x374a0b1c24d0c6a 0x7f6005807d03de 0x53e0a780811c05 0x4d409b81fd1061) (w 0x8be62f82c3029e 0x58a126c2c30bad 0x2394132422f845e 0xb0c198825505ce)))) (q (q (q (w 0x96403e827284cb 0x317c5cb8ce71062 0x132426785bd0747 0x18d40b18007045e) (w 0x132409c814e845f 0x17241d3c2c3172e 0x58c003822f0b6e 0x19ac19c41638c6a)) (q (w 0x58e0b187ee845f 0xb9a0d7cb49035d 0xa4c00341d983b2 0x1f8a19cc1630c6a) (w 0x1a9c41143b18b6a 0x1c0b186630672 0x6bc34441638c6a 0x1baa0d7c6350d0e))) (q (q (w 0x19cc33a8d1b1a1e 0x1a2219cc6a70cc6 0xf3e31a81ab0e82 0x107631a8339000d) (w 0xf3e3928b55079d 0x2a9c21acce710e9 0xb0c3f788430a9e 0x9940638434888b)) (q (w 0x1eac4218445154e 0x150a063c2c30fde 0xa3406342658616 0x58c1a2841d06c6) (w 0x210a063c635000e 0x31c0b984358e62 0xd1420e8635000e 0x111633889da818f))))) (q (q (q (q (w 0x1be41b180a91469 0xae40158445188a 0x3644ed8abf0d1a 0x58c3d4882910fa) (w 0x31c233c41d1156 0xe8a063c349068e 0xe9c36d84030b6e 0x1c3f781e318ba)) (q (w 0x18d4063835f02e6 0x10d21d1c41d02c6 0xf3c06480d70366 0x21f41d1880d177a) (w 0x22ac00384f90f52 0x5cc1ae80ad083a 0x18d4063835f02ea 0x6ac0d740c982c6))) (q (q (w 0x21f423380d9051e 0x5d406487a91052 0x31c1ae835f015a 0x22ac0b1800709f2) (w 0x2622063c635083a 0x136442440c98d42 0x57e06b815e82c7 0x6ae43687991245)) (q (w 0x123a0d7c1f505cd 0x1e1427889890a1e 0x6ce472800b0092 0xe8e684888d05cd) (w 0x30aa0fec5c903f9 0x5fc5af43a78c72 0x10ac615889a879f 0x6ae44d81aa883b)))) (q (q (q (w 0x15842ad83c30759 0x10d619587468787 0x1c2233c15916f9 0x14dc21a407182ca) (w 0x10b420e41658592 0x10d609f88f2883b 0x2fec4f7813f0039 0x317c15582fb0b92)) (q (w 0x1e603c84490f3e 0xba2081c4c10205 0x13d4232413f99ce 0x1fbc26788cc85f7) (w 0x12565d5869288d3 0x2ff2274c019102d 0x101427444ed8e5a 0x13a668d86730b46))) (q (q (w 0x1fbc41482c309d9 0x12f45c744ed8cd2 0x125634d849489f7 0x265a276cd9709d9) (w 0x2034223c4470546 0x1f41e2867d0146 0x95409a81010366 0x2ff44a68a3504b2)) (q (w 0xccc19a8d7d156a 0x36408282db06ae 0xd0c1a088ab0f56 0x40642184ed056e) (w 0x37e06c80df1541 0x7041e28c5d1019 0x9644a68a350cfa 0x404466817f0666))))))) (q (q (q (q (q (q (w 0xd0c1a088ab01b2 0x210c27680df01ce 0x32446241018fde 0x119c63a8a348193) (w 0x23340bf836304f6 0x13b406c80c70192 0x32617588ab0f52 0x38418382290655)) (q (w 0x2ff4553867d021e 0xb4c1a9810506ae 0x14f41cb41b38c9a 0x59446b855b04fa) (w 0x130c2558b8901c2 0x9fc13d836302fe 0x1d1439083510506 0xac22286af0e32))) (q (q (w 0xaec4ed868d16b2 0xb6c51486170572 0xb4c0638353020a 0x1c4175887d0f52) (w 0x13b406c833708aa 0x13b406c81b30192 0x542038c7ef0202 0x13c4248850d0a1e)) (q (w 0x2d0c46b40c99312 0x71c0d883c311a6 0x31543608a2f0e5e 0x1a4c34884d90ba6) (w 0x21f445587a9066e 0x942080c80d01ce 0x40415282750bea 0x38403e80c9119a)))) (q (q (q (w 0x70400f80e7118a 0xf143f7880d0096 0xb6c1ab894d146a 0xbc416882cf1062) (w 0xc941a0834301be 0xb4c1a981051086 0xad445584ed01b2 0xb24038862f0c46)) (q (w 0x10d2038c66900e2 0x33cc6a1829b0892 0x4d419982550146 0xbec16a40df866a) (w 0x1fa44a681c118ce 0x262c27680d9107a 0x2282080c0710cc6 0x2a9c1648cf300f2))) (q (q (w 0x4043f4878b134e 0x1c4331898b0f3e 0x28bc0e382dc80f3 0x4d412a80a3014a) (w 0xadc1a089850666 0x8841208d028203 0xb240b283070e9a 0x1e4325849482cb)) (q (w 0x81203cc0710cc6 0x183405184cb03a6 0x28bc1808c67014a 0x71c402862f13c6) (w 0x253451681010382 0x2c436889b0682 0xbbc460807d003e 0x7e5fd8c5f0f0a))))) (q (q (q (q (w 0x2a9c0b28cf31b25 0x7c41d864d0592 0x2fec3c2810f01c2 0x41403c87e718be) (w 0x13b406c82d306a6 0x232a00fc0710cc6 0x3c408883c312be 0x1ae435f86e30e5e)) (q (w 0x276c015828304fe 0xae415d89f70e36 0xb6c30b8619056e 0xcdc438879d113e) (w 0x5ec0ba84ed01b2 0x31c00f835702fe 0x1c2c306407980e2 0x323c34883330b4e))) (q (q (w 0xb6c41d82b50c9a 0x1e434e898b1542 0x13b406c801f06ae 0x1c200fc0710cc6) (w 0x36450d84bd0ef2 0x2f0a00fc01f09da 0x7c46d80718cc6 0x17442124079818e)) (q (w 0xcc437e827081e3 0x10943b3825900fa 0x134c2658bfb156a 0x198c3d786770fe2) (w 0x40600f80c711b6 0x1e4080866f10c5 0x7e00f80c711b6 0x19d468d8b330ce5)))) (q (q (q (w 0x2fec5b040798cc6 0x4dc2de824c8203 0x112c278881c82cb 0x1a8455c41758d42) (w 0x6ce03683de82f7 0x11320e9c5b51615 0x327c05142218932 0x1cb466f87668453)) (q (w 0x1fc416181e318be 0x1fc44f68d0e8483 0x79401b424d919e 0x2abc080406180c2) (w 0x41469e82e30652 0x1cb462f80c706a6 0x19341d141018586 0xd4c08282c30202))) (q (q (w 0x18bc6cd41019052 0x7e432580c91422 0x348c3aa80e1118a 0x1f418087ab0eae) (w 0x210c00f8bfd03ca 0xb4c1a98105064a 0x1dc22340c98202 0x33cc5fe88e50022)) (q (w 0xb2456e8aa7134e 0xf22064c7ab0192 0x1d544a681f90382 0x414421832505ab) (w 0x364169801f06a6 0x2ff406f801085df 0xbbc1648aa719e6 0x1eac06488cd02fe)))))) (q (q (q (q (q (w 0x2d2c5d440c98202 0x7244a640df803e 0xadc06c833701be 0x21f4455884301bf) (w 0xbbe08080c9101a 0x13c411089eb1125 0x44070816f099e 0x33cc19a8bfd11ca)) (q (w 0x2b7455389a70e8e 0x1eac06c82ef0592 0x414064832b101a 0x5be08082d306a6) (w 0x37c42188b10e8d 0x2034195816f119a 0xb4c455887d0192 0x3261a981050202))) (q (q (w 0x130425f846d04c9 0x19a406487ee8203 0x8c02e40c99b2e 0x454265832e80bb) (w 0x319c396876702ca 0x41446d898118be 0xb0c06480c706a6 0x45606480c70fe2)) (q (w 0xb520b2c1cf18d1 0x211441580d9003e 0x41419280c70192 0x233a00fc11506a6) (w 0x236c00f817f04f2 0x32406381151056 0x340c4f180f0803f 0x81409b876703ca)))) (q (q (q (w 0x233c68f819b029a 0xa8c3f8807718be 0xec01289f681e3 0x79c16e88d50c32) (w 0x203c06c88810382 0xa8c0528a350836 0x1fc43d7801f134e 0x20ac46d880f0cc6)) (q (w 0x5fc06380c9022a 0x203c00f89a701e2 0x1fc446d86630f5e 0x236a00fc0c70192) (w 0xee06380c9049a 0x2b7401d8d511289 0x89c19580df108a 0x20ac46d8663003e))) (q (q (w 0x22bc1a98105022a 0x7e06380c91102 0x92201dc65d1549 0x85c30540a583b6) (w 0xeac2bb855c818f 0x35dc00640c98c72 0x164c12840df8342 0x4563328c1c81e3)) (q (w 0x5360fa81e106fd 0x1bba0b7c65d0ced 0x4046d6419b808a 0x15f450480d301b6) (w 0x83c40541db8712 0x11fc07587928443 0x3a4535424d8902 0x99622a8b8908fe))))) (q (q (q (q (w 0x1ca407483af0905 0xb5632489e084f3 0xc12177c6a9129d 0xff448242fb8c9a) (w 0xcae26f8484864b 0x1a021a1c87910b9 0x7044b143518af6 0x3c0f08ba486c7)) (q (w 0xbd40b080ee801f 0x1a7c589439785f2 0x1acc02783ca8747 0x346449186cb0876) (w 0x118407a84928787 0x16343df81be81eb 0x273c27a800c837f 0xf2619b845f091a))) (q (q (w 0xf0a1e5c52d13f5 0x34bc17c828301d2 0x138430b85270a4a 0x16bc0648a570abe) (w 0x160c31c82030756 0x142405882388193 0xe2a1e1c17d00a2 0xb140ec43fd8b22)) (q (w 0x106e21f850283b3 0x10d62d985c10021 0xb2c1078247100d 0x7c45c42478632) (w 0x10ee42c8d5b0f9a 0x10ea222c5f71195 0xa7c1b3443b96d2 0x113661e87ec888f)))) (q (q (q (w 0x119e330865f110d 0x5ea236c5b5110d 0x1fb20bac1750a16 0x5ee23385c5199a) (w 0x346c3f684cb08d9 0x5ee0bd86750ce6 0x235a233c2c3137d 0x2740d3448382f6)) (q (w 0xb405d409d812a 0x69e35488d6805b 0x7f444344838906 0x33cc3b98259026a) (w 0x19a46be8333066a 0x210431d800711b2 0x1fb462f84f90876 0x22e4161848310b2))) (q (q (w 0x198c66c41fd888a 0x1c51b88d88877 0xcdc46b86631172 0x19ca003c1fd104e) (w 0x111626584d308da 0x292003c4f9000d 0x18c65540a5841e 0x35dc686880688db)) (q (w 0x1a8c56d864d11d2 0x2162241c315055e 0xd9a248c007034e 0x113442c44958642) (w 0x2c4a226c7a7000e 0x124446b8663088a 0xc8427c844d013a 0xa741b5800710b2))))))))) (q (q (q (q (q (q (q (q (w 0x1c42c8491055e 0x240a04ec7ed0f4e 0x4d43b2429d832a 0x216414e87ec888b) (w 0x30f4481444d800e 0x1c42c87a70fda 0x221c04188d68923 0x2740fe832715c2)) (q (w 0x124414f83670fda 0x7f60038859089a 0x97416482cf0445 0x7f43358cfb0bc2) (w 0x216404e8491053e 0x111c61e409d800e 0x69c04e41fd86d2 0x1cd2003c00710b2))) (q (q (w 0x594388409d82ca 0x1bc1908250834f 0x35dc08c8a488447 0x94616483328233) (w 0x1c46586a702f5 0x28ac63d8abc800f 0xabc1b5417b8afe 0x1e00388d6888f)) (q (w 0x1d343d783771231 0x194c3cd8045008e 0x4c00e87fb02fe 0x1012226c0150016) (w 0x143d744918b4a 0x346c2588490800b 0x1aa4248c6750ce6 0x11c3a682c9000a)))) (q (q (q (w 0x1dfc319861d008a 0x1dec187844c800b 0x1eac3bf8aa9000a 0x1dbc18b800c800b) (w 0x114023874d000a 0x163bf8aa90c66 0x2429c82670f55 0x1dbc18b87fb0ed6)) (q (w 0xb2400a800b0026 0x114023874d0f5e 0x7c49542679552 0x5400580130ff6) (w 0x99c04d80990122 0x1eac3558d0e84cf 0x1dac3bf800504ce 0x1600a800b0026))) (q (q (w 0x99e02280471775 0x99a044c01f0111 0x1daa002c77f000a 0x5943d14267832a) (w 0x12ae17787a2889b 0x130e26585b50809 0x18ec0068d970f55 0x99c09644cf800a)) (q (w 0x10c02284cf063a 0x99e00a80130016 0x1eac0ca87790019 0x2c31d84bd0ed6) (w 0x133e00280150026 0x1e8c270c5931345 0xe0c1ee878d0712 0x6543cd83231426))))) (q (q (q (q (w 0x136421c876b091e 0x66c26785050a12 0x124021804502e6 0x1e5c133801d05d6) (w 0x1400a80130016 0x49e0218045024e 0x19d20cdc57f0955 0x18843138a470d3e)) (q (w 0x99e04c8049008a 0x1874255c6a90ce9 0x1e0c3d582671a9e 0x2c0098797003e) (w 0x1eaa133c4bd002a 0x1a7c3b344cf99ba 0x1e0c3d584df0cea 0x1e5c276c01f1092))) (q (q (w 0x14133879b097a 0x4c00e81270f6e 0x1eaa133c0150016 0x12133c2670cc6) (w 0x54005801309da 0x248426984c289db 0x137c3b384ed0f56 0x7c424876b0f06)) (q (w 0x140058013003a 0x24ac00a81270f6e 0x130e04d80990122 0xf746288a710469) (w 0xe0c014810d0eee 0x11bc238831b0382 0x114c68882e305ce 0x192c24987970c5e)))) (q (q (q (w 0x10c3c3879116ae 0x5dc0be81730132 0x5fc3c185030872 0x123c26c85050ed6) (w 0x141338049008a 0x5400e81270f6e 0x3452086c00b0026 0x4c249879708a6)) (q (w 0x12400a800b008a 0xf743258b5687bb 0x5cc3b5810d0ef6 0x1e6c24784d90a0a) (w 0x26402480450986 0x1edc0058013003a 0x4361338015024e 0x24426f88491255))) (q (q (w 0x1e6c002809b0132 0x189c022861d0926 0x19a43b342678092 0x49c3db810d04ce) (w 0x540058013003a 0x49e0be8432821b 0x99e08684790945 0x4444a683c500b9)) (q (w 0x1b3c378800514a6 0x1e4401c86c90d86 0x10c49c877680bb 0x13462843c5808e) (w 0x1e440028787078a 0x314418d8776809b 0x13408880d71a12 0x1dec57d8131018a)))))) (q (q (q (q (q (w 0xeec3cb87ab00ba 0x5fc3c180050f0e 0x1edc0be817704fe 0x540058013003a) (w 0xbdc17c84a70f22 0x136002863b021a 0x1e1c3c881c915f1 0xabc125405d800a)) (q (w 0x15742ca88fa8263 0x5941d687770f46 0x1b0435e872f19d6 0x1e4401c87af0696) (w 0xeec0e080050f0e 0xf16351844684ff 0x1ddc19389f3046d 0x11321eec00505d6))) (q (q (w 0xd2c3d386bd13be 0xf741e287af04fe 0x11c3c387910072 0x253416982670f36) (w 0x1dda13fc0050c76 0x1e1c01c8ceb0262 0x15bc0e080470086 0x1e8c4ef87a6878b)) (q (w 0xda4157832687bb 0x1d9c351843386d6 0x9fc1e286bd0696 0xe4005801305e2) (w 0xb4c07182eb0f22 0x1400a87b7129a 0x10c2cb813084ff 0x1d5402e8777008e)))) (q (q (q (w 0x7043cb84a704fe 0x5cc002810d129a 0x5fc3c1817702fa 0x41c0058013003a) (w 0x543db804d0216 0xc6c157899280bb 0x1e8a098c0470086 0x2be43d38d1313be)) (q (w 0x1e1c3c882350406 0xf7213fc005008e 0xf16023857f0af2 0x157430a852516b5) (w 0x1b04365872f075a 0x23fc101823704f6 0x143c387910072 0x28bc13d823687bb))) (q (q (w 0x344c0e28c511752 0xf743d389df0f46 0x4c43bb83c504fe 0x1e441dd8797166e) (w 0x1e6c31d80470f0e 0x1e0c0bb817d04ce 0x2c009801d02fe 0x42c083800501c6)) (q (w 0x1dec00a87b7009a 0x13608684a700ba 0x124202ec057158d 0x1e0c35486630586) (w 0x4c3db8797003e 0x13a2085c0150016 0x23c424b868f0c5e 0x1d9c331864b0d3e))))) (q (q (q (q (w 0x5400580450026 0x1eaa098c79b0092 0x4c43d5410b8216 0x1eac25e83a28263) (w 0x1d9c09884d90a0a 0x1e0c00a800b0026 0x69c3d1427f803e 0x1e1c01c8b4d067a)) (q (w 0x141425e87ab0cc6 0x12f466e43a3803e 0x1eac00f878307bb 0x1a0c178855a888f) (w 0xf7c003856f040e 0x114c30a8383133e 0x345423b84390156 0x1e1c3c880450a12))) (q (q (w 0x36400280490086 0x9fc1d1844709b2 0x43c4a680e30046 0x1dec06c8abf146a) (w 0x1343cb84a70216 0x4340058013003a 0x1431d80150f6e 0x133a011c2670f36)) (q (w 0x7c3c18471097a 0x119424484048093 0x1eac2cd87a30cc6 0x1e4401c8b1d0202) (w 0x2f3c343404d8f0e 0x1341e18aef1706 0x70418d8777078a 0x312c17382e30d7e)))) (q (q (q (w 0x1e0c3b5804901ae 0x1e4401c801f094e 0x18ec3db810d0f0e 0x186430982b50f36) (w 0xadc3bd82bf057a 0x7427180050046 0x136400a800b0026 0x24404d892b04ce)) (q (w 0x11cc49540498132 0x2640488111004a 0x35c49540258136 0xbb40938aef004a) (w 0x1246808689069a 0x1edc0058013003a 0x1864309863b002a 0x1401182bf057a))) (q (q (w 0x9604c80910136 0x16a42028c670f55 0x4c00a876b0c62 0x4c2024c2b50016) (w 0x119c6798049090e 0x1e5c00f87830ed6 0x1dec15a87b7021a 0x99c3cd864b056e)) (q (w 0x4c01287670cd2 0x1401180150016 0x14bc2dc8b3a8047 0x198c244840507a2) (w 0x10c49940258ec2 0x2a402d4047808e 0x1ad40fd8233046a 0x143c380390d8e))))))) (q (q (q (q (q (q (w 0x8cc05482348093 0x34c024853a809b 0x66c47b8a2d0396 0x1e8c13480470eee) (w 0x1e5c0118105004a 0x4c00a876b06a6 0x11e425083bb0016 0x9600282b7021a)) (q (w 0x7dc023c6a90245 0xb4c01281250642 0x1dac0ca8043008a 0x8c0058013002a) (w 0x1dec18e8124804b 0x1260ca8043008a 0x65402180450249 0x11c3d140438046))) (q (q (w 0x10c19087770b02 0x943cd849d0f1a 0x1e1c3c880390092 0x1e5c011810d003a) (w 0x2c00980150ed6 0x18ec6cb800c8017 0x2c01180050027 0xce43d540058f56)) (q (w 0x55c1af4005800a 0x562d985fa8017 0x1a00ec5530ca9 0x238c00340238b0a) (w 0xe62a983b6804b 0x1a021c5530771 0x14cc00340458a5a 0x2462f180068093)))) (q (q (q (w 0x1a04cc563000d 0x1594003409b8ad2 0x42e2b380068153 0x892086c56d000d) (w 0x154c3c441118aa6 0x66e2c580068263 0x1a0fbc587000d 0x154c2cc42078ca2)) (q (w 0x99e2c78006844b 0x1a13fc589000d 0x193c00342b58b1a 0xd7e32480068673) (w 0x1a10bc217000d 0x177400343a38a6a 0xee62f58006876f 0x1a1e2c5e5000d))) (q (q (w 0x86c00343b38766 0x84610880068437 0x1a10ac215000d 0x256c003421d843a) (w 0xf7e4ef800687a3 0x1a202c9bd000d 0x154c488444793ae 0x119e5798006889b)) (q (w 0x1a23bcbaf000d 0x2f6c0034487966a 0x125e4e680068923 0x1a251cbe3000d) (w 0x315c00344c392be 0x13b654e8006899f 0x1a285ca17000d 0x2b34003450d98ca))))) (q (q (q (q (w 0x14464b580068a1f 0x1a296cad7000d 0x2f5c00345339686 0x14de4e380068a6b) (w 0x288a29ec8ad000d 0x1eec00345638aa6 0x159e65280068acb 0x1a143c287000d)) (q (w 0x35ac0034569949a 0x15ce3df80068adb 0x1a2c0c91b000d 0x27fc00342ad855a) (w 0x161e3a780068b0b 0x1a2c4cda7000d 0xa24003458b9646 0x3fe07f80068513))) (q (q (w 0x1a1a7c34f000d 0x335c003458d8e7a 0x166642f80068b1f 0x1a2d1c9d1000d) (w 0x31c00345a998e2 0xb5616a8006818f 0x1a08ac115000d 0xf2c00341bf837e)) (q (w 0x6f62a981bc800f 0x6ce2cb844f0365 0x221e5c01f0f2d 0x18d433d800d02b6) (w 0x56e1a983cb0f7a 0xf2e2718b3f0a09 0x1f5a227cc591059 0xeb45b6455398be)))) (q (q (q (w 0x28e00280a28b5f 0xa6a159c0050565 0x1414c429b800a 0xfd600283f48533) (w 0x10021bfc00506fd 0x144a84401800a 0xffe00283fe8b67 0xdea1c0c0050701)) (q (w 0x145b0437b800a 0x125e00284968b73 0x2fb22dec0051815 0x1465d45d1800a) (w 0x177600286968baf 0x35da2b6c0050ad9 0x1415645e3800a 0x17960028d82855b))) (q (q (w 0x16622a2c0050a89 0x142984599800a 0x17a600288168a63 0x20da114c0050451) (w 0x1455545eb800a 0x536002814c8bef 0x5d206fc00501bd 0x142414175800a)) (q (w 0x7f600281fc8907 0xaca002c0050231 0xdbc08cc367031a 0x2e605c80a2831b) (w 0xc2e3a480db0615 0x28a005c00b0109 0x182e2ba808581ee 0x1774306c0f71291)))))) (q (q (q (q (q (w 0x12c59346338642 0x81c2b980250612 0x31e45154309842e 0x18e604886908ae7) (w 0x16aa096c5e30259 0x192632f8049076e 0x1a3a288c27f0a21 0x16fc285464f8122)) (q (w 0x194625e803a8a17 0x20f232ac3b301e9 0x23341a980b70026 0x1f2400f88b48027) (w 0x1aa45c740138026 0x19e433080b4816f 0x233435480b70cea 0xf5205bc01310aa))) (q (q (w 0x2d460946698046 0x1fa426984cb1142 0x4c42a86a9016e 0x1143184013919a) (w 0x8c02282d4816b 0x134e1908a50816f 0x19ae18a82af037d 0x31c2b6806f0769)) (q (w 0x67c24b40c78632 0x67e0cf8528892f 0x8ca294c59513d1 0x16ec139456d9a8e) (w 0xb3404f427384b2 0x16ee2cb8c94813f 0xbda337c0f30e8d 0xcdc4a182db0016)))) (q (q (q (w 0xc64337400b856e 0x5ac0b4895885ef 0x84c4f88a4882d3 0xf4c07e46718bc6) (w 0x1f4208467d80fa 0x27604e83f08823 0xd0c00f88791179 0xfc445287d087e3)) (q (w 0xd0e19b800d0686 0x15621f8c01f1175 0x15e42acc42b085e 0x7c44b4681866e) (w 0x1a261a287248d0f 0x17e645585f90fc1 0x24d2269c2af09a5 0x2b42346c2a500de))) (q (q (w 0x10b4214850702e6 0xf3c42688af0026 0x1a36009868d0f82 0x7c20e81751099) (w 0x1a342fc87c1112e 0x21320bac337115e 0x10763e083d50d0e 0x10742fc84d30019)) (q (w 0x22140ba867b1156 0x15642b0857703f2 0x164c217842b066e 0x1562006c6810ffe) (w 0xcdc00688a30ae2 0x10bc19b8684801b 0x5d6006860f085a 0xa4e3f082931155))))) (q (q (q (q (w 0x4c45586510a05 0x228c0ba88af0526 0x10b4214800d0a3e 0x5d627688aa801b) (w 0x5d44514293801a 0xf1c1c188970712 0x3421584290b06 0x10762be8ac282eb)) (q (w 0x10ac21482931146 0x10a41e34293912e 0xa4e14983830856 0xa4c2be85331145) (w 0x5d60ba87ff001a 0x22ac5af86a91201 0x22bc00684c28527 0xce41d9809a878f))) (q (q (w 0x1aac0d189908ac3 0x1aac26889288bf3 0x1a060ce87e08ca3 0x221434086510fc1) (w 0x34335465182ea 0x226c56a88968d03 0x1a0441a86510932 0x10b419b85f90f82)) (q (w 0x17a22fcc175110a 0xa1c02487530aca 0x12642b08491139e 0x11fc44d82c90766) (w 0x195c3088207042e 0x21343448b3d106a 0x10ac19b83c70bf2 0x5d44428267085a)))) (q (q (q (w 0xabc24a4049801a 0xa4c00942178d52 0xd0a149c2af0092 0x124149800d0986) (w 0x6400887528093 0x172c24342938036 0x197434288ae878f 0x1246216842f0cae)) (q (w 0xd0e34d86a70685 0x4a24ac3b713a5 0x67400944998d56 0x15963528012833b) (w 0x4a2e5c6a70025 0x134400945e98d5a 0x65e0cb801289a3 0x4a2fcc6a10025))) (q (q (w 0x13c400944cd899a 0x13be277801289e3 0x4a279c4f30025 0x1144009444b8896) (w 0x127e24f801288a3 0x4a24dc49b0025 0x131c00941a38346 0x13262648012898f)) (q (w 0x4a0c8c1910025 0x694009418f831e 0x6860d08012834b 0x4a28dc51b0025) (w 0x145c00945158a2a 0x144e28980128a2f 0x13da009c5190025 0x13e426a44f789f2)))))))) (q (q (q (q (q (q (w 0x135e27c84d689ab 0x1282253c4f9094d 0x1aa41a144a189f2 0x25604a80de8687) (w 0x67a06fc49d0ca9 0x165c269419f8642 0xcae31f832a89a7 0x6fa08cc3170231)) (q (w 0xc8433841bf8642 0x576320815c89f3 0xe4202ec57b00b9 0x5d40ed415982b2) (w 0x936323824c83b7 0xc22100c63d0401 0x191c1324309856a 0x127c0d1851a84cb))) (q (q (w 0xacc1e286028723 0x1aa421d45198146 0x18fe26382928af7 0x2e3a320c6751a36) (w 0x19043308293099a 0x140a2bdc6a90af6 0x197c330829309f6 0x140a27dc42d0852)) (q (w 0x13ec33a8641897a 0x10b42bd84290d52 0x10b4214864089f7 0x10b421583a68af7) (w 0x6ac1d985688c83 0x22c043862b0c82 0xfb41f583e7011a 0xf8420a80108ad3)))) (q (q (q (w 0xe0427a862b87c6 0xf4406f848d0236 0xb8c32081ab0766 0x21c08a8631088e) (w 0xfac1f3808d0116 0x7c3e0865d07da 0x225c2b484fb109a 0xe6c1494115915e)) (q (w 0x123423383e109ea 0x19432081ab0766 0x45416382c50ea6 0x23404580870ad2) (w 0x22bc1f683eb07ce 0x213444b801f0f82 0x190444d411589f6 0x7c3e08115093a))) (q (q (w 0x45627d884d112e 0x6ac0f080df0bd5 0x1f040228dd709da 0x21c00f80090c82) (w 0xfac1f3808d0116 0x225c27d884d07da 0x1a2441a4115822a 0xd7c10388af0237)) (q (w 0x452162c4fb109a 0x18e208ac2c50336 0x22bc33183390686 0xf9c1f586410356) (w 0xfb4043808d0116 0xb1608a881b112e 0x14e42c581d30b31 0x37c1e482c50012))))) (q (q (q (q (w 0x6ac19c83b3093a 0x225c00f86410f82 0x213408a881b0092 0x234045808709f6) (w 0x1261f683eb07ce 0x456149841907e5 0x192410382610215 0x8c08a85a3076e)) (q (w 0x206c2df80a109da 0x114024888502ea 0x46e103811a8143 0x16120d5c6691099) (w 0x56c08a82c708c2 0x13b4285803503c2 0x22140ba881b03a6 0x1e8405083b50672))) (q (q (w 0x2341f383eb0116 0x6ac02483ed010e 0xf9c1f5808b0f42 0x2861f68087011a) (w 0xfac045850b0f41 0xfb4043808d07ce 0x18c408d81aa822b 0x7841ff8463058e)) (q (w 0x284330811503ea 0x22c04387a1008a 0xfb41f583e7011a 0x12444281751036) (w 0x12f45da85ca8143 0x15042d683f30ce6 0x18d42488b3d0c1e 0x221405081c10afa)))) (q (q (q (w 0xb9c40d40a18092 0x12444280a102ea 0x5d4161881a8143 0x28602488850142) (w 0x45621584290839 0x284457865d069d 0x221444b81150f42 0xf9c1f5808b0092)) (q (w 0x1a6c1f68087011a 0x1562024c0a1115e 0x286024860f0c0e 0x1e8208ac5790091) (w 0x147c45784bd0076 0x10a42ac86850a06 0x22c043842d085e 0xfb41f583e7011a))) (q (q (w 0x12431b81150142 0xc43a9403b8ffe 0x247c0a8894105d2 0x5cc3e087e1063e) (w 0x206c2bd8b5f079e 0xc601d8049001a 0x213401d81e91489 0x124006881b0062)) (q (w 0x21c48f8752810f 0xc4426831b130e 0x124006881b0076 0x34266863e801b) (w 0x345a98b128063 0xec21d80308077 0x36455800d16a6 0x18c2018c1eb05c9)))))) (q (q (q (q (q (w 0x29da01dc4b70972 0x440ad40498232 0x21e58080190036 0x22e3f28abf0f61) (w 0x1af2046c00d145d 0x3439a40a1801a 0x46600686c8822b 0x1b2a047c00d011d)) (q (w 0x34367411b801a 0x5d600686c082b7 0x1d0a0d5c00d0e71 0x3435d41e9801a) (w 0xb1600686b08527 0x248a171c00d1759 0x345c142e5801a 0xe6e0068b408637))) (q (q (w 0x31421e7c00d1751 0x3464e43d1801a 0xf9e0068b1c87c3 0x30921f5c00d152d) (w 0x3420943ed801a 0x107600688e68827 0x23aa090c00d0241 0x340804429801a)) (q (w 0x32600680c88203 0x2a185c00d0615 0x3404e400b801a 0x2766b0881e801b) (w 0x52215c35f0c9d 0x1cac3a84015876e 0xb041038630885b 0x7c5a88070885f)))) (q (q (q (w 0x6940c8851880e3 0x12d427b44478bd2 0x119e0f0837c88c7 0xd0c1dfc3bf0fc9) (w 0x34c404ec8bb013a 0x131c4394491844e 0x198c2e5834e896b 0x131c2668086896f)) (q (w 0x16fc2e58d4c8973 0x13de3ae85da89eb 0xdaa036c06d0495 0x1b5457a44fb833a) (w 0x1140f5827f124a 0xf961a183e48a33 0x16d425a45598cc6 0x26bc33986751a36))) (q (q (w 0x15a633189d4896b 0x6960c881a50145 0x22ea2bdc29b0c01 0x10e461645858e26) (w 0x80626f82008b47 0xaca277c4ef0855 0x17ea0b4c36702d2 0x2e220ac549082a)) (q (w 0x14640978c6f050a 0x1534017831f08da 0xbe022827f03d6 0x2e62b380f301fd) (w 0x284147834106b9 0xc207fcc05188e 0xa416f4031863e 0x132c6f840298056))))) (q (q (q (q (w 0x65c24f851a83d7 0xd0c6a3882a84ff 0x109c1eb435d80f2 0xd76331835d102a) (w 0x2f43b381ef0821 0x25a43ac86d901ba 0x37641587d10b62 0xea426d811d0851)) (q (w 0x37208ec10b04ca 0x11bc1c1838f0726 0x904407857f08d6 0x166c44a801f1056) (w 0x40c16281ba81bb 0x166c44080dd166e 0x98408e847081bb 0x18541c78393118e))) (q (q (w 0x14340cd83b70c92 0x27142a085471702 0x12f40f5859b01ba 0x198c44087ad0cee) (w 0x1f446ad8a15108a 0x203c2bf85cb003e 0x2d441a1882b0482 0x3761ae889500f2)) (q (w 0x4542148279118d 0xe3c1c984a90a5a 0x109428e86150a42 0x27142a085471702) (w 0x16b42da85f50bda 0x319c44087ad01ba 0x356c50a88450cc6 0x203c2bf801f0fa2)))) (q (q (q (w 0x2d441a1882b0482 0x351c1ae889500f2 0x22f403c83431056 0x5c0d7876681bb) (w 0x162406488c70586 0x122444087ad0776 0x19dc0f5852f001e 0x7c3e88d5b108a)) (q (w 0x172c5a88241101e 0x235433185bf117a 0x1e41a1882b01ba 0x3c1fe8894801f) (w 0xd0c41580dd11aa 0x2a4417c400f80f2 0x2c3203cc2b71a8a 0x4ec05140dd839a))) (q (q (w 0x1aca08ec2d1066a 0x15ac17a80e303f6 0x1ca42d741af97d6 0x39c07280a1011a) (w 0x72406a894c8377 0x726163889c81ab 0xc5415785e906cd 0x7ae1488be8839b)) (w 0x48a120c3431819 0xd0c38941238686 0x9e626f82fc84cb 0xbf62f481a306d9))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,8006756223334684565657),(3,1062975417483559014),(4,125352848924696),(5,19949674379627129561587718),(6,2211045117289995720523604235010054),(7,139654956556414),(8,128657491853445),(9,9445732883617782431840),(10,9445791439210440949862),(11,118208037331091),(12,128657491853459),(13,128657491853475),(14,1144050109400924263),(15,5704785945),(17,15638241382),(18,6789226074625289551974),(20,37937178124293),(22,62870636617056572025176197),(23,69218972981621814333579366),(24,1031423831812808851),(28,13423403111),(29,1108009767845380251),(32,531481937547378695),(33,14362927207),(34,15369789542),(35,16980418753),(36,140750441865369),(38,468396903785332753),(41,9335119974269178806296),(44,9740061028098951421956),(45,9740205143287027277828),(46,3800358072196287201305),(48,882798445429096581),(53,76775201828336747751743524),(54,70125113921492577663877265),(56,1144053402029432857),(57,1153049063325302960),(60,35892401450574632006053279001638936614),(65,140754468577437),(66,824254399589310608),(67,9335106463470297022591),(68,69824693149756),(69,702645108780474418),(70,163424709612943488351884935172),(71,1823983139865886726),(72,17114718310),(74,1144002826306986102),(75,1139539363417579677),(76,9076870068534930620518),(77,9076843043636752203878),(78,1876052),(79,9076626847212990832787),(80,1783450743219552262),(81,11678236816),(82,70126146975197199670255779),(84,9076870068534930358374),(89,31435650401695414199042065),(90,9224480048271284650086),(91,140203101831270),(92,8449433037409784758374),(96,238708374248824851),(97,328789163828871193),(98,382836206641291283),(99,77076917031147808721412198),(100,255044967753976259272541282310),(103,14315110302044345597968),(106,247727119315181573),(110,3837377653436489867269),(111,9076766468696171503718),(118,963870935839588404),(119,10256777031044749778962),(120,8449437544858776797320),(122,9076770979995400216723),(126,125904685727877),(127,119687235102965552768163846),(128,17282012708762353449240757578055598084),(129,454916894383251476),(133,1071984267951915110),(134,9076870065234516426854),(136,819750800901554279),(138,1783483732595408962),(140,1751925545827958790),(141,1765436344710070278),(142,137450631618704),(143,4686004479955556556838),(144,180759195041015678651917811721),(145,16980418613),(147,436900842579345425),(149,12148088985),(150,65289115531160426537730184),(152,100067035111527),(159,138550814613650),(161,1062977070777671843),(166,1031440325292630162),(167,120958225719450),(169,140754468774089),(172,572022027553349663),(173,1805968741356404742),(174,571991241227755547),(175,414377900129853445),(177,1004350551364132889),(178,119989614136321549866778630),(180,1153027619828457633),(183,140204713017564),(186,1841997538375368710),(189,633901768398830464041117581332),(193,8560262138234951311496),(197,8707908163813707972808),(198,140750441873561),(199,88521357598816),(200,106113677910112),(203,88521223381088),(205,15638012006),(206,106113677893728),(207,972883633726759057),(208,88520954880096),(209,106113677860960),(210,106114550341728),(211,95811097744028966372655110),(212,572010485097603104),(213,1837526928123854914),(215,7971279148033941493983188487290884),(217,905332389907341457),(221,10779734354274032176319467837779868041422905065476),(222,125359560679527),(223,7121267467952061620326),(228,9224480046622352777363),(230,106115154387040),(233,139104127500388),(236,12148088995),(237,30528955996465790372315142),(238,574469467897426504574728577106),(244,1769972933713297474),(245,31435871632023757810442248),(251,128108474212454),(254,140750441873565),(256,55617339782617703767531593),(258,1139531112986681484),(259,16577388646),(260,13423386765),(261,10847144907794660253730),(262,4686004453566807679023),(264,92919941062758),(266,96218610196582),(267,139101174309017),(268,67103352950386161659338793),(269,100616522457190),(270,100617059360870),(271,819750800968704162),(272,6789226070776596381832),(273,70125113998057619821199513),(274,1049464070926041191),(276,9445881521099733450896),(278,138553834668072),(279,15772041370),(288,139103792046133),(291,77075773301490041740353689),(294,252568180981081323446043262992),(296,16778715306),(297,16846201033),(304,100067035119783),(306,2072629),(307,128106594902118),(308,454910295165779973),(313,129207985537164),(315,1139545960823275701),(316,572010484828872721),(318,463922444504834121),(319,77379369959587933332906080),(323,1044943977483362406),(324,609136625364764877852272533606),(329,1806001730732261442),(332,106115154313369),(333,1450142),(334,140750441652377),(342,7121267468501817434214),(345,12953460894),(346,15637749862),(354,1751958535203815490),(362,1148545463496261734),(363,101165270728728),(368,1031430429688086697),(369,2150158272886626212480041504374800),(370,262470491963644309505084358662),(375,139103590424740),(377,1031429879932010560),(379,1148518521636069523),(381,1148519072331612326),(382,869295894964674656),(384,96218610172044),(385,10201096245),(388,55617340003330369727438868),(389,2048768509300564448245748093591558),(397,14462819345579271913478),(402,9113520335361215348888),(405,572010484829044758),(407,119860458922131),(408,1392794),(411,974901),(412,16577650790),(413,1416257949502109493889408091026491224323309572),(417,17249050677),(423,9445872513899338203238),(424,3800358068347996520473),(431,17114783846),(433,1044936279962222629),(439,140750441873568),(440,495452590638030889),(441,59380608049219),(443,2072669),(445,108312768168068),(446,109412279795844),(447,116009349562500),(448,124805442584708),(450,531485236149411907),(451,70126110225834137408020616),(453,15571132597),(456,77379369959587935748825184),(458,269896318663066720822047588356),(459,688330328327437770552456183826),(461,16617074130405028361817667588107321348),(463,127558718431365),(464,125358017413317),(465,15235047526),(466,83571407069208),(467,51682885673030),(470,179226167279687),(471,179227241021511),(472,1139541012484030620),(473,118210990497894),(474,14362935495),(476,140203772993638),(478,292183169190877664491053064261),(479,17181941844),(481,31435650392684366317953041),(482,16040452198),(483,1139536613565079654),(484,609132695986992818824632541237),(485,4686022498754461663263),(487,2393487760056462351299445629517828),(488,163424709428498568361369796612),(489,87421711753356),(490,139103792046273),(492,55617340003333672759754888),(494,16980123741),(495,1031442525658071142),(496,970583378695953333385852747782),(498,1139548155214987317),(499,15053020599040051159106),(501,19344510362924130062434310),(502,314473947251642101741538902022),(503,123314529237294834260738094),(504,16911966233),(505,16980476124),(506,112710814679172),(509,653663775470538107444107870224),(511,120407396073604),(512,129203489095812),(514,70125667499472766603804774),(517,53332622811168),(521,25993897577256564964868112),(522,77380034168492423705805005),(525,436900847076057105),(526,1807988106798641053702),(528,121509793628330),(529,9445872489157910306969),(532,262470491963644302907209203716),(533,1153061709118423142),(534,2875719),(535,9224389965831564861542),(536,120956816408709),(537,9445602260535011967128),(538,130307497607301),(539,864784047455862836),(541,17181941995),(544,1513254010118275088),(546,139100167594141),(547,8560226105037402456160),(549,14027399264),(550,109962437927015),(551,12214337590),(552,14026940512),(561,1144036911503073377),(562,1139532766214021277),(563,8449505101601697841284),(564,138553297838176),(565,3837377677628765667349),(566,70126146975193350909665413),(570,531485236082286662),(571,1062975419631042662),(573,292185285143130405016711774231),(577,1148524020133863577),(579,1062975419899781222),(580,1139548160047816861),(583,999917878962077846),(584,7047118889),(586,9445872505653202387046),(587,7121267469051036377190),(588,141304224292960),(589,119311441272928),(591,119310501748832),(592,119311374549089),(593,4990047234985534171455083548172370),(595,119310434631777),(597,139104999932097),(599,140754468626603),(600,14832853170),(602,139104998916180),(603,1139536613228724320),(604,9335106465118758625376),(605,129753714761861),(609,17114832998),(611,139103053766752),(612,121510732996704),(614,139103053652064),(615,140754603163750),(616,139103053258848),(617,905329639316308121),(618,1135028616763637857),(619,995415378107793505),(624,15369535657),(626,101167217844308),(627,18445188629502782599727253331441336326),(628,77380587633872727027957938),(629,866596112242180292797012377630),(630,139103590449254),(631,9445881521097921052768),(632,140202699579488),(633,140202699120736),(634,16980418656),(635,1783486482448433198),(636,58337423097463289532391577),(637,1153027619291373664),(638,50583239688243),(639,9335106465118758871104),(640,99517144965204),(645,139103590187110),(646,129207046316134),(647,69218936178212807294337126),(648,1062975419295539302),(649,8191345279406278180960),(650,9445732885817342558304),(651,9445732885816805687392),(652,69217792390001097794855014),(653,9445723876418527690848),(660,8449626709787021705349),(661,14499618279578013556770),(662,8781695138458540515430),(664,7416419875631530279070),(665,15369314406),(666,15369412710),(667,7933045818130055766118),(669,26575634493),(670,1925222),(674,7416419880579332604062),(679,10537320595),(681,12215148598),(684,139098757693493),(688,8560307181928007909478),(689,94019519832167),(690,141304358510688),(692,140754468774108),(694,815208710380265510),(697,77380587570733809074995220),(698,55617007930405251917725829),(701,1153052362329948318),(704,9076870066881837711462),(706,2097236),(707,100617059221606),(708,1139536613497962598),(709,76473007667795487293243494),(710,139103590228070),(711,1031433178601300070),(716,8707894635969509474406),(721,122609573044256),(722,15906726066),(724,6752301057431114416230),(729,70125667436400930001584260),(732,9224480020230516654212),(733,7416419876731041906841),(734,129207985545362),(741,17249050720),(742,1031429879932190872),(743,35667370430758769427734575),(744,108314177724548),(747,950359038520238226),(749,1648378493627318318),(750,106114751733918),(753,106114550341785),(754,1126010420043423897),(756,17248559200),(757,108312969625746),(761,2576158204948905274243567503949862),(763,95668317429913),(764,17249067104),(772,8560226109437932511365),(773,455617249233495442757501714565),(774,828762947891486873),(783,4538430527368699109414),(789,579426064126848921316006887557),(793,7121267468501817540761),(801,4685936913316762279977),(821,106115154387046),(823,1148519072331407507),(830,125904618725509),(837,69826371108926),(842,140754603065566),(857,14499438098204019703812),(858,14647012050793696116740),(859,12064467880474358890500),(863,15089733908562725355524),(872,1031423832416919705),(874,70126147164348933305843845),(875,3219773),(880,3252503),(882,990890884806713396),(884,3350811),(890,3219749),(895,62870636594534725597626501),(900,1819489437118480400),(905,2097405),(913,3219805),(916,3252551),(918,12148162693),(921,33551602663466231138893870),(923,1107986675685204131),(932,46733808017427),(938,34088551882790),(943,900808995714924616),(944,139103590637725),(948,1026909785281298532),(949,89070912028804),(956,17114833116),(962,963859390498111574),(967,27448049725),(969,3763460089245669244944),(971,89070240825428),(978,30240126844950),(993,118209782292633),(1006,810737003167514676),(1009,128657491853468),(1020,1139541012685062184),(1021,864780198695960640),(1024,3726625153942532038681),(1027,9408663734191557648528),(1032,572010484829167686),(1048,138549337931908),(1060,423386199433338905),(1063,16980590812),(1072,572010485164548127),(1074,1153060607593283648),(1075,8043591160838724321420),(1079,1026919682362122292),(1081,128657491853396),(1083,119860459036756),(1087,1026913084486623269),(1089,4685909891718998056985),(1134,423386197889835030),(1136,4058752127206357917737),(1143,32989040254996),(1145,1062946280089821329),(1147,454896551404675113),(1148,127558718603445),(1151,463904850171019305),(1153,17181450400),(1156,4058752127205888016406),(1159,15369412786),(1163,35667370430758769427669033),(1164,572010485164728352),(1179,140754468946149),(1181,47834460618772),(1183,17181942010),(1187,8560158545546373832840),(1188,101167352037526),(1190,30240126828564),(1191,140754468774052),(1193,125357748199465),(1194,56631627382820),(1198,9076626847213796139155),(1204,1482915),(1206,70126146975197199200444552),(1207,125906430795912),(1214,572024229395619902),(1216,2056318),(1223,106115221495968),(1232,127558718357668),(1234,16778674351),(1239,141304223498324),(1240,69825297104947),(1241,3726625148993857298457),(1245,35738288791561),(1260,16778715290),(1261,382838957232390169),(1265,139103992840332),(1268,8560320698774203957381),(1269,328785314464317460),(1270,141304223744096),(1271,1062962223813787805),(1274,382835108740366361),(1280,328785314934104084),(1287,139102919065757),(1289,50583374045252),(1292,125909249663177),(1296,968371786755547283),(1302,454893802491289620),(1316,869295345141883030),(1322,120956816400529),(1323,531478088451285062),(1326,96768365977740),(1331,6789226070776260771984),(1334,531472590490353686),(1340,14631403667),(1342,463904850171043881),(1346,140753461944465),(1350,963840147165290563),(1353,972878685320454167),(1357,105565464821812),(1361,414377898519330841),(1363,1925303),(1370,2048163),(1375,382838957232504857),(1380,869295345208918169),(1381,106114214789273),(1383,140204243271902),(1390,16778715311),(1391,14647012061241271173124),(1392,14698340509),(1393,7416383839136856023180),(1396,4161200135),(1402,8560320698774136848516),(1405,16980025498),(1406,1139548708125474840),(1410,1053962173263806516),(1415,436871705521192977),(1416,2576128492272046993798200480104454),(1417,17181941980),(1418,3837377677628094578708),(1420,463926291654434857),(1424,463926292661215268),(1432,1677885447),(1435,53332421550100),(1436,1053962173263708200),(1448,141304223744064),(1452,46734747738132),(1460,12953510069),(1464,3837251552646923583513),(1466,468400752277372933),(1475,139104126992484),(1476,51682885672982),(1477,1139541012483932224),(1478,1139548708125802560),(1480,1062975421308764229),(1481,1153060607592955928),(1483,138554170360012),(1489,3837377657284981891077),(1496,100063477383175),(1497,6174711875),(1500,3837377677625946963973),(1503,257510570782376071020819980296),(1506,4686004478308705255474),(1509,486447590608248900),(1510,5922721126019523259307649279262724),(1512,4501537032622934736915),(1513,53332488216599),(1516,4501537039771236974642),(1519,3984965149814021595204),(1522,572024230268117079),(1525,14499438109751106387972),(1532,571992890495377430),(1533,16778502291),(1534,138555243602052),(1536,212947450041573385342862540804),(1542,140754468798693),(1543,4685972947612547407904),(1544,3726625139097782788121),(1546,436884902143983641),(1548,896281203341713430),(1557,531476438915391558),(1560,12148162597),(1569,3984965149811873849380),(1572,571992890495377446),(1574,31435650401695414199025681),(1578,53332622319625),(1580,12953501750),(1583,1335453),(1589,3837377668281373466660),(1596,140754468831325),(1600,2056396),(1608,3578997148809330630676),(1612,7084364974254185283648),(1624,8560118009301033877637),(1625,1044936279962296453),(1632,16913375450),(1633,3837359656632179630088),(1638,1153060608667132061),(1639,995351048690933780),(1642,135252279746726),(1644,140754468946155),(1646,16980345025),(1649,463901001746030614),(1654,9371972910221762240575),(1657,14698299549),(1662,1482885),(1664,572024230804963375),(1667,486444290798067732),(1668,1507509),(1673,3837377677625947004933),(1677,140754468946125),(1679,1144053408405110880),(1683,6494019602855209246818),(1685,531454995149824019),(1688,125355600715860),(1689,139103052759124),(1690,100617462030489),(1691,12282405033),(1693,4353679326865300561939),(1694,1482921),(1696,16778698922),(1699,1482789),(1701,118210453495961),(1702,17181941996),(1706,12953493657),(1707,12953493673),(1709,12282405017),(1710,463904850170945558),(1712,1876149),(1718,1053967671761666148),(1720,1053962173263577112),(1726,17114046611),(1733,121509256011858),(1734,1139539363417530501),(1739,2089213),(1754,16980590685),(1785,64877494984711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2479550 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ce26f82790165 0xd761e6840f0e65 0x11fc1d7872909ed 0x25f434586110cb2) (w 0x2bc281436d89be 0xdb462a835c876f 0x174c1d4810b0ade 0x155c273850303f2)) (q (w 0xbd4140861108fe 0x196446e80eb1362 0x2ba423c8a8d0d16 0x137c31d897d0cb6) (w 0x164001820a86bb 0x1c0420783cd0242 0x23c12683ed0d86 0x15bc281835d0232))) (q (q (w 0xea42ab810b09ce 0xbd423f81f90502 0x184432d86590ba6 0x1a2c4d880eb01d2) (w 0x2ba454688dd12fa 0x220c26f84790c76 0x1fdc02388088007 0x16610b8812808f)) (q (w 0x18c406585d705cd 0xb0c57d8333037a 0x1643f940cb8cc6 0x85c3e240598f6a) (w 0xc1a2880310a2 0x183c2aa8be481d7 0xd0c6068856837b 0x85c60687ca86bb)))) (q (q (q (w 0x1aa40a9436d8d52 0xd741b687fd1012 0x1b4417087b886bb 0x16416180470196) (w 0x17cc2b7857106ba 0x9f417682f1037a 0x137c31d8b891022 0x11e400e8003068a)) (q (w 0x3ac22a867b05d6 0x11e23d85f2803b 0x137c30a81bd08fd 0x11e02382f880b3) (w 0x32e30c82ed0901 0x80c2bc8059008e 0x137c31d801d008f 0x155c5f2401d8006))) (q (q (w 0x120424282f90c22 0x18ec00e80e70196 0x202200ec00309be 0x16742a08023056a) (w 0x82c0d6856f0bb6 0x23c3b187010c2a 0xd2c1a68df3024e 0x18445f285d30216)) (q (w 0xbe40fc801d0902 0x12141d480030196 0x16626f80e70c76 0x27ac01382950471) (w 0x15bc02c805707a2 0x2f9438385d30216 0xea43c9811903f2 0x49c17c861108ba))))) (q (q (q (q (w 0x37cc0658481090a 0x11e431d80e7151a 0xd2c1a6834509be 0x141202cc01d0006) (w 0x49e1f580eb898a 0x8e413c831b0e46 0xd341a284df0242 0x3132090c0030696)) (q (w 0x4820d6c4df04f2 0x2f943c985db07d2 0x1214308845d08b6 0x741788b890902) (w 0x1d8c23c8a8d00b2 0x18ec6f981ad011e 0xc1a5834d09be 0xf041f585068243))) (q (q (w 0x9f626f8df30417 0x2f940da85a10bb5 0x9f423f86110c2a 0x11e4546804f0d66) (w 0x137c6f9808f0ec6 0x176c1f48126809f 0x295c308812797ca 0x1e4c12681b59856)) (q (w 0xbe411a80e9009e 0x23c39187630242 0xd341a281ad0636 0x37cc02c801d0696) (w 0x18ec26f80030196 0xbc414a83fa809f 0x1b0c1a287930656 0xd341a581190e0e)))) (q (q (q (w 0x115422d81268243 0x1d8c39184df0c22 0x82c11b4127811e 0x120423f82f1052a) (w 0x4643838121024e 0xd2c1a683450636 0x140a090c4df1be6 0x2bc0754127898a)) (q (w 0x1d742ed83e9024e 0xac66183af0e52 0x3ae62a87230d66 0xfa41f7802b0d7d) (w 0xebc2ed841b1986 0x2f9407587270eb6 0x1214308845d08b6 0xbc40fd8b890902))) (q (q (w 0xd2c09080b318aa 0x2a3402c801d0006 0x137c31d8df308f2 0x1142a5404f809e) (w 0x1fac354829c81d7 0x171c07587cb10ae 0xcac17882310382 0x49c3a28729075e)) (q (w 0x15bc00e8003068a 0x315413c85830afe 0x215a090c45509be 0x171c075857f19ba) (w 0x42a075c1c10ade 0x49e0fc82f11832 0x1414075c4bd01d5 0x8c41a28121015e)))))) (q (q (q (q (q (w 0x742b785d3024e 0x315413c863b0006 0x3ac281412189be 0xd1409080eb887a) (w 0x15bc2e981270462 0x9e431d8003003a 0x1c9a090c4df18aa 0xebc0d8859f0a56)) (q (w 0x4820d6c47f0c36 0x49c11881ad08b6 0x16400e85d30cfe 0x15fc2b780030196) (w 0x315413c804f0b06 0x7a2065c63b09be 0xebc118872701d6 0x1964240847f05e2))) (q (q (w 0x32c5f286110cb6 0xd1426f827918aa 0x11e4546801d0006 0x32e02785830c76) (w 0x93439187630369 0x32c18d808f0f26 0x18ec6f9804f0b06 0xd2c1a6834509be)) (q (w 0x7602c801d0006 0x141428180af07d5 0x2be1db8504809f 0x1412065c1ed0a51) (w 0xabc1b5817307ba 0x3ae3dc87b30d52 0x115423783bd0499 0x85c0754121815e)))) (q (q (q (w 0xc1a28059003a 0x99421b412789be 0x16400e80eb024e 0x49e26f8003068a) (w 0x6545078cd91671 0x198c35487d30846 0x7407581270fee 0xc1a284df00b2)) (q (w 0x353425881d2803b 0x18ec02340599626 0x20a2023c00309be 0xd1442d40eb803a) (w 0x22ea093c003003a 0x21243e741ad803a 0x7426f831d035a 0x452093cd09024e))) (q (q (w 0x6f42cf83af0e52 0x49c07541158c36 0x1f3c42488ba81d7 0x452093c01d09be) (w 0x2b2c40641158cfe 0x216c3f78195008e 0x49c00e8003068a 0x1c9c32c81e8808f)) (q (w 0x45608a83af17ca 0x6b632c8bd917c9 0x2b2c40685830165 0x130425f811505ca) (w 0x6b426f83a710fa 0x654023812108aa 0x22ec5c487ef05e2 0xd341a284df10b6))))) (q (q (q (q (w 0x2ec400e80030696 0x3ac17582b70c76 0x112c2fd4003824e 0x2ce1a18b12808f) (w 0x1f6208ac2650fdd 0x68c1a985e906de 0x4543ea8003063a 0x190c29a80088243)) (q (w 0xd14684831f0fa6 0x1f5408281210fb2 0x172c5894115822a 0x1ec4001801f1a66) (w 0x131c1d84115822a 0x126468d86730cea 0xc33181150fb2 0x4866ab87d2822b))) (q (q (w 0x6aa08ac1150fdd 0x112c25241278f1e 0x15820d6c5170a2a 0x220d8c3a30422) (w 0x28a0dac01f126e 0x6fa0c7c1a1031e 0x1456541a1855a 0x18cc27c8364800b)) (q (w 0x21409441bd8632 0x84c2f18319033e 0x2522002c005037a 0x2160028319047a) (w 0xc6452485e30249 0x4b6524812c8253 0x22f4459820105f9 0x2224094848301f6)))) (q (q (q (w 0x1412281a10632 0x4b618c812c833f 0xd920cfc597033d 0xc6409480f70bba) (w 0x3de0cf89470bc6 0x178c002823b06c9 0x7320cfc3190426 0x6f60cf84d30942)) (q (w 0xc6430685dd05f9 0x80403541bf833e 0x178a035c7e70fbe 0x1242f8812f0516) (w 0xc6430685dd049e 0x140dc81bd033e 0x134c241806a8373 0x67c0d080050382))) (q (q (w 0x4bc0ca80f7037e 0x1daa035c1bd0632 0x4bc0ca806b03da 0x4b40798319000a) (w 0x4a2035c1b9037a 0xd92035c06b01f6 0x90c18c8085022e 0x292002c00500d6)) (q (w 0x253a035c319054a 0x2064113822d0686 0x18c035875f0062 0xc642b7896f03ce) (w 0x1ae2bb8571111e 0x201a042c0631961 0x29616582470562 0xf6207bc2cb100d))))))) (q (q (q (q (q (q (w 0x4ec53340fb852e 0xbdc04a8124822f 0x18dc03480f30632 0x3343108306812b) (w 0x2540798319022e 0x3dc3c24095859a 0x22066c06300d2 0x214c46381050a72)) (q (w 0x48c46240f7800a 0x208407b88c1022f 0xac407840f79a6a 0x3c60f680630632) (w 0x1b5414282ff0ae9 0x4a6316831908da 0x4a2096c3190c15 0x3dc40387e70b26))) (q (q (w 0x2543c240f181e2 0xed42c780f10253 0x3dc32683190e6e 0x17444ae878481e3) (w 0xc642ca896d073a 0x67e07b864d00de 0x18b416680cb0f09 0x10c0cf81b3100e)) (q (w 0x1bc2ca80b912da 0x2e607b831901e2 0x1e1418c82a50109 0x31a065c2cd0596) (w 0x31e07b88070126 0x31c1108cb30251 0x32c403809300d2 0x292049c0f70632)))) (q (q (q (w 0x18409640a583ae 0x1e143f380fb00fa 0x3dc18c8095019a 0x1e12030c0f7014a) (w 0x18411f81e5013e 0xc6404982b5014a 0x4b2030c0f70c9a 0xa9418c80fb11e6)) (q (w 0x147c29f85ad0fce 0xa9401285bb00d6 0xe0c05c88c10632 0xdec07b80cd00c2) (w 0xc6433780610bd6 0x83c17d402581ee 0x3dc18c80250596 0x1861a181b4804b))) (q (q (w 0x1f0c012406b8cc6 0xb241928cd4804b 0x115426f84a28127 0x2bc1e583ea812b) (w 0x137432d81a91a02 0x2961a18672813f 0x1582057c2670361 0x2e610d83a30336)) (q (w 0xae415d80290729 0xa616c8c6b1886 0x28a063c1910565 0x31c1b340cb82d6) (w 0x2dc2063c5e906d2 0xafc5e840cd8b06 0x18ec2bc891681e3 0x3ee0b181ac81ef))))) (q (q (q (q (w 0x8d2094c2bf1a75 0xe5a010c021004e 0x24434c412d8dc2 0x5c60b8846282d7) (w 0x59a0c8c01f0011 0x67e072815d09c6 0x2e1ad83590015 0x68615285970bf9)) (q (w 0x71417c804d0375 0x6bc3598beb0506 0x2c6469583ad0e4e 0x15fc31d820306e2) (w 0x127c0d1812e8353 0x5dc1a6819e8347 0x3040aa813282ef 0x10a40d580c50dd2))) (q (q (w 0x55666786788183 0x11ba0cfc2830b9d 0x60408d41ad897e 0x3c3f8411b82f2) (w 0x5e614d8866801f 0x2320c0c01f0f69 0x191448b89090a4e 0x198c1a741af8406)) (q (w 0x6ce31b861e8363 0x6d65cb84d10fc5 0x6d40dcc4cd08d1 0xfd41ff84d4836b) (w 0x1f1c00f88b28377 0x23541ef8894837b 0x24408541bf918e 0x2dc44788c10766)))) (q (q (q (w 0x1f2a05bc5830ade 0xf7c46241c5803e 0x641be41cd9126 0x62a0ebc01b0022) (w 0x1141fc80150896 0x7b6225839083d3 0x15bc105c04511f1 0x132c5c3420f8406)) (q (w 0x1aa433a867309d2 0x1894316810b11a6 0x230419c85610766 0x15fc2b7820f12a6) (w 0x34c2107c1f90406 0x1aa433a84bd1546 0x1894022882511a6 0x15fc2b782270136))) (q (q (w 0x254c1d988c08437 0xf540e642218afe 0x734110821a839b 0x80c11585830ade) (w 0x22ca0e6c20f03f2 0xce4410894d01b2 0x80c115820f039a 0x83e00f8490839b)) (q (w 0x83c425421b90a6 0x83e2c1821b07be 0x83c42b801f1a61 0x7e40e6857f044e) (w 0x60c05141cd8406 0xf143b480f900ca 0x42c07a84050746 0x88424e83390ac2)))))) (q (q (q (q (q (w 0x15bc4a987cb1182 0x72423340658afe 0xd40d883431032 0x224c331850b09da) (w 0x11419c83df0136 0x213c26587e681eb 0x4dc57d40f98cc6 0x784200884f09ae)) (q (w 0x172c07c8821010e 0xe7460686a90686 0x198c28584ed078e 0x19407a888b118a) (w 0x7e405b81bf039a 0x15fc2c1856f0406 0x172c075800e80cb 0x15bc16a80650686))) (q (q (w 0x2de101804503f2 0x2a4a075c8f91051 0x3ac1698bf90646 0x127c42d87ef032e) (w 0x1f3c46d80030bd2 0x1941758227016e 0x1140fc856f05aa 0x132413f40eb8406)) (q (w 0x5450c8b970fde 0x1f3c46d80030896 0xf5425c40f9808a 0x15a42df800303d2) (w 0x3ac07c800f0307 0x7e42b782d500ca 0x22f2075c203008a 0xb54032818300e2)))) (q (q (q (w 0x80c02281f90ade 0x41423c80fa80e3 0x13240da40f99176 0x111c07c87ef01f7) (w 0x22ec00a801f10b6 0x1c446d80030896 0x7e42b782d500ca 0x560758203008a)) (q (w 0x17a4248801f10b5 0x5405b88db0006 0x15bc0fc82d501d6 0x56101804500ca) (w 0xb5444a8003096d 0x15bc0fc80151126 0x80c02280650b06 0xe9c26c816a802b))) (q (q (w 0xb54312835f00ca 0x80c048810b0752 0x89c69881f90ade 0x6446984071802a) (w 0x1c446a80b7844e 0x34c2075c57f002a 0x7b428b87cb02c6 0x3e600185e90896)) (q (w 0x133424a84c71ad9 0x17a422380f911a6 0xc22580eb10ae 0x544a9807111aa) (w 0x89c2b7857f00ca 0x5640b340158406 0x138c1a68bd302ba 0x2094161805880cb))))) (q (q (q (q (w 0x88a038c8d30d52 0x11d2075c59503ce 0x57c17140f98c6e 0x35e06b83e7166e) (w 0x21a039c28d00e5 0x27a2043c5b50b8a 0x1052085c1f503ee 0x13443d841598b82)) (q (w 0x111a0aec5cb1726 0x2ee20afc44b0336 0xe943dc416381b6 0x2bf4354808282cf) (w 0x174c08f40838f62 0xce404d852d03f2 0x14c339409b8766 0x14e35480831a36))) (q (q (w 0x20c25584cb0f61 0xb1c487405380a6 0x47e0ba873e8107 0xb5a029c0530f9d) (w 0xbac029832905a6 0x9943da4053844e 0x215a029c7cf00a6 0x232063c371018e)) (q (w 0x41c0108bbf04f6 0x2dd460041078212 0x35c45b410986a2 0xf41b881af02ea) (w 0x35e101890901ca 0x10fc42b83dd0a11 0x234c06b829102fa 0x35e470827b06e2)))) (q (q (q (w 0x1acc0ba8021161d 0xeb2010c7270e5e 0x42413d802101ae 0x39c07285270a4a) (w 0xe1407b855f007a 0x18ec69588e11212 0xc9a06bc2030af2 0x215c03880c705a6)) (q (w 0x35c1b8822705d6 0x7c45b407180a6 0x1c6029837100e2 0x13ec3f740c789ea) (w 0x34ac2af8109051a 0x216c07b85e90a4e 0x21f43d488bb003e 0x80c029863b018e))) (q (q (w 0x23c38440c78af2 0x15e4073890881af 0x324406b40e78406 0x9ec072803d020e) (w 0x41c5c88cc2820f 0x15c02e81c10b86 0x42413d8021075a 0xf4072851d0a4e)) (q (w 0xe1407b855f11c2 0x15e431d8d2b1212 0x39c06380710406 0x16946b6402180a6) (w 0x2c4c68d86730962 0xdc432e869b0586 0x33b46aa885680a7 0xdc401082eb00a6)))))))) (q (q (q (q (q (q (q (w 0x2092029c57911c2 0xdc4029805d84ca 0x282029c37111a6 0x13400e834b025a) (w 0xb1c17381c116a2 0x15e431d82f3017a 0x198c33981050406 0x1f46408bfc803b)) (q (w 0x1c613a87ef13de 0x14c2e1885b0552 0x13413d80d6817b 0x74409404d8466) (w 0x2f4177894f0686 0x842e1804d0382 0x80c4848161007a 0x3dc30b857911c2))) (q (q (w 0x13ac283401d80a6 0x13421683ac809b 0x14e0f580ab00aa 0xeb400083c11799) (w 0x1bec397804d072e 0x23c0ba87510dc6 0x6101805302b6 0x8cc5ba86f503a9)) (q (w 0x80c00083590236 0x1ad2000c341068a 0x2dd407f82db0252 0x2e31d800b06ae) (w 0xf044778355046d 0x1341cb83ad017e 0x5d43a886e30e5e 0x18ec005805302b6)))) (q (q (q (w 0x58401e82030af2 0x4140008341068a 0x157c1b883850042 0x24240b0803d0c76) (w 0x3dc29386170406 0x62bc88e1003a 0x8dc35a8c550141 0x464067400b96ea)) (q (w 0x11f4005829106b2 0xd0400080c901d2 0xf40b08527003a 0xe1407b855f11c2) (w 0x80c2bc863b1212 0x198c0e986768003 0x762bc88e08017 0x1c4a026c3ab0abd))) (q (q (w 0x15600080538b96 0x17e400e834511b5 0x12f40ee401d8002 0x127c22581ed0b22) (w 0x17a422a804d1126 0x8dc00e8072811f 0xf8c047804b10b6 0xdc446985911176)) (q (w 0x134449849f0896 0x15e431d8055118a 0x10c00080210406 0x170c68f83f2803b) (w 0x13c434288d511b6 0x3dc10c860f09b2 0x7424d863b06e2 0x157200ec0210002))))) (q (q (q (q (w 0x8da010c37506f2 0x10e1f580a7015a 0x9641680250fed 0x12e14082830ea9) (w 0x11cc5ac802b0181 0xae06c86110cb2 0x215a026c6630665 0x1fea02ac8b7038a)) (q (w 0x1ce4b48d5519fa 0x1df43c080050ee9 0xfc43e7408f8eda 0x317c21883fe8143) (w 0x1352053c1391afa 0xadc22740ab8892 0x169c13640ad86a6 0x6a410180dc817b))) (q (q (w 0xc5418440c18afe 0x13fc3ec40c7855e 0xa641648496819f 0x189c0b8833481bb) (w 0x396249848f0c5e 0x1fbc073c6a90e25 0x7c6ad87b081d3 0x3fe6ad87d481ef)) (q (w 0x2243f88d970fdd 0x1fc2044c0e90fb2 0x1f643f783451b2e 0x324077410781d2) (w 0x26ec0ab818500b6 0xafc6ae801f06c2 0x2fac37686df0d8a 0x15e45ba823711fe)))) (q (q (q (w 0xf842e5405b8406 0xcfc38987f10dae 0x16c14782911b2e 0x41c53e88ff0c26) (w 0x2243f787db0ee2 0x16e07487d90fa6 0x1f5c3d8826501fd 0x1f643f7801f00b6)) (q (w 0x9943ea405b81d2 0x1fbc00f87b10256 0x16e02d80e90fb2 0x19cc68d84ad0761) (w 0x197434d842b0ef2 0x38c0d3408980b6 0x1fac0b9810f067a 0x1aa417782af06d6))) (q (q (w 0x22c06c82dd0382 0xadc3ed87710f62 0x1f4c3ec81210faa 0x32623080b48117) (w 0x1f4c3ec82170115 0x1fc41a184ce8117 0x198c02d85390322 0x1f4c3d8812b0faa)) (q (w 0x1faa045c08b003e 0x16c3e9808b0b1a 0x162c1a181b08117 0x16c3f881150fce) (w 0x224045822705d6 0x534285408b8fd6 0x22c3ea82770392 0x1fc408a87e70672)))))) (q (q (q (q (q (w 0x16c3f580450112 0x39c3ec408b8cc6 0x14e404487f10322 0x3dc3eb40898116) (w 0x2da43ec408b8112 0x22e04487d70116 0x1ae045806b0fa9 0x16c03584c30fe1)) (q (w 0x1fac43f817a80d7 0x12bc3d880b501b2 0x9443e986a90092 0x1f5403587d90cd6) (w 0x1f5c10382c90116 0x12602d86630112 0x16e2f4815f1205 0x16ca024c0490fdd))) (q (q (w 0x99c03780af01be 0x22615080ea80d7 0xe2a024c0490fc9 0x1ec13a408b8b26) (w 0x4ec0518a79054a 0xccc19a8255027a 0x674024407b85a2 0x3e00788da816b)) (q (w 0x1aa074c1970091 0x3ae24e806b8672 0x131c5c68b8b0ce5 0x210a077c865099a) (w 0xf2431540f7800a 0x143419c83b300d6 0x1ae24e806f0b2e 0x3a07fc60905cd)))) (q (q (q (w 0x17842fb410789de 0x4242db85aa8213 0x17dc12e86290c5a 0x1f40f283008213) (w 0x414004800e821f 0x46e12a8178822b 0x424161801100fe 0x45405385f7030e)) (q (w 0x514256811a80ff 0x188c2f38acf00fe 0x4540c385f70586 0x1fc03e80fc80ff) (w 0x1fe0ca885b030e 0x42440984ff0165 0x29e03f82c3032a 0x122400884cb109d))) (q (q (w 0x2ce03f81090c52 0x18a4311869b0451 0x64c0c380b3022a 0x17dc087807f014e) (w 0xa940f2826a80ff 0xb0c1e980a782f2 0x5440a384b3065a 0x1a2a03fc07d00fe)) (q (w 0x34042ec860f033e 0x29f2027cbb1009e 0x194000804f0d06 0x1f7413288308003) (w 0xb3c03f82d10586 0x1966668048809f 0x1fe42b8191116d 0xc14183821d0195))))) (q (q (q (q (w 0x32e1e285fc8167 0x12207ec0a110b5 0x10640054109832a 0x2e276858907ee) (w 0x45600a834505e9 0x20ec41f85530a1d 0x15e42c182271066 0x10d42cc41218afe)) (q (w 0x37c29b837f08be 0x224c10383b30172 0x160c248801f0f9e 0x15fc1a9807f0af2) (w 0x1fc00740b9801e 0x17ac2e880c881bf 0x13b428581b7006a 0x2e406f866301ea))) (q (q (w 0x15fc2c183530ade 0x3b201ac579040e 0x15bc0de8c0d0686 0x23142bf80351182) (w 0x13f408a4035806a 0x198c4278383097a 0x230424888c509da 0x2e631a857f0af2)) (q (w 0x26e02286350135 0x26c62485351031 0xd1400a85830ade 0xd409080b90af2) (w 0x15fc1a9807f001e 0x2dc0074035801e 0x2de2bc85348137 0x2dc0298c491051)))) (q (q (q (w 0xd400780150006 0x36d450940b78136 0x13b433183830922 0x26c05b85791086) (w 0x3ec024409b806a 0x161c0c78513016f 0xa1c1ce837a8173 0x3cc53683a907b6)) (q (w 0x127c22580b901c2 0x18d4251809509b2 0xe9422a8045040e 0x17940244095803e) (w 0x7c1d280950cae 0x2540058892812b 0x160c2b784910a7a 0xd404d857f0af2))) (q (q (w 0xd4c2bf807f001e 0xb2402c400b801e 0x15fc00588570d52 0x1660fe8048806b) (w 0x384072849d064e 0x230411083390f4a 0xd441f80150006 0x15e400782270d52)) (q (w 0x2c42b8583111e 0x15fc46982d30afe 0x89c5b4886e802b 0xce414482e6806b) (w 0x3fc2dc40958586 0x25431283a317f6 0x1246798d6d0886 0x2304161850d0672))))))) (q (q (q (q (q (q (w 0xc110883f0006 0x544378035107e 0x223c2bc856f044e 0x15fc00588570b06) (w 0x14c4694015801e 0x12200ac57f002a 0x2b8402440358992 0x231455a850e812b)) (q (w 0x19b457088430006 0x224c0248579044e 0x28645cb409b8b06 0x15e4022809b0a7a) (w 0x210a04dc5831126 0x32646280b98006 0x542b783d50135 0x16c449409b801e))) (q (q (w 0x160c2bc809b00a6 0x26e029885a80b7 0x82c409824110b5 0x15e4005856f00b6) (w 0x47c220400b802a 0x16e0a88048802b 0x3a06fc4f1001d 0x156445d40e58bf2)) (q (w 0x151a076c81f0092 0x104a07ac409081a 0x15c5008113017e 0xd141c6833a817f) (w 0x110429080bf0a86 0x1cec61880f51622 0x246443085090232 0x5fc33b84bd0a0a)))) (q (q (q (w 0xa3c14889af0b8e 0x22dc33188690f2a 0x2c31a809d0012 0xb0c45d85850cf6) (w 0x14400a40bf81da 0x5661880c30472 0xea028c3770a11 0x22cc28e88770ca6)) (q (w 0x102420684df0a7e 0x14400a84070816 0xd1457d83331072 0x5fc60a83470692) (w 0x2445b86630f2a 0x22ec33d800b013a 0x12d405f80ed0586 0x207a005c8bb0cc6))) (q (q (w 0x48c00588030116 0x119402440159176 0x137c1f988b3010e 0x142428384bd09b2) (w 0x54004805302fe 0x20e200ac8bb06a6 0x2c40183451a6e 0x2c4106841c8077)) (q (w 0x5fc41c817706c2 0x140427283a50622 0x200c31a87950076 0x207a005c0150016) (w 0x198c024800b07ca 0x2e45d80531176 0x2c0078d971175 0xa9415a80848017))))) (q (q (q (q (w 0xee62f8048802b 0x3a028c091001d 0x4c413740878d36 0x4e405586fe8117) (w 0xf4c0a380a30536 0x5e2048c5f700fa 0x36342e382590976 0xf4c4d285f70dca)) (q (w 0x13c679866300fa 0x20a4005801f0f6a 0x2ae03b80a2813b 0x317c3b0832f0fb9) (w 0x96c3ee40b18912 0x3c05fc04d1afa 0x13c33180b10012 0x2c6005801f0f6a))) (q (q (w 0x20a405884450155 0x2c00f87b5009e 0x111405140ab813a 0x3c0b788288163) (w 0x1714005801f0012 0x1f7412f8097160a 0x81404e804d1afa 0x2400780ab0bee)) (q (w 0x2c00f87b5009e 0x2400780bf1052 0x7c3da804f1052 0x2c12004c09d0016) (w 0x13c0268cf304ba 0x198c244801f0f6a 0x278c19785bc809b 0x1342fb8205160a)))) (q (q (q (w 0x1ed405580090912 0x2c4148663003e 0x18400740098092 0x2c2026cd970cc6) (w 0x542030c9a514aa 0x20c42fb807d0122 0x3c4c08d7d134a 0x153a048cc5f009e)) (q (w 0x5c08b80b901e6 0x2440c8867d1062 0x7c3e7804918be 0x24600480178016) (w 0x242030c04f00c1 0x260058009009a 0xf401f87a50ef9 0x20c403e80a6807b))) (q (q (w 0x964117832f026a 0x317c16983f90806 0xfe02480a1009e 0x4d4040811b0145) (w 0x33cc52a814f172e 0x5c07d404d809e 0x28402482d3009a 0x105c5cb4017807e)) (q (w 0xa8c0a380bb0272 0x1dc0348a550326 0x20c408780a2809b 0x1a662f8137026a) (w 0x1a40a7800901f5 0x13c01f8017009a 0x5e02482d30142 0x134201fc00900a5)))))) (q (q (q (q (q (w 0xb4c33180610012 0x572026c0170092 0x13e005801f0012 0x5e00b82d3009a) (w 0x2142026c01f0015 0x64400540618016 0x1a6022810a8017 0x6b204bc31f0a31)) (q (w 0x81c059409d88ae 0x29e1a5820c8143 0x3a055c6350d09 0x193400740b18cba) (w 0x2e6325800e8167 0x3a05dc665001d 0xd7c00740bf8cce 0x3b6351800e8187))) (q (q (w 0x3a079c5df001d 0xee400740f58bce 0x3fe2b2800e81f7 0x3a085c4f3001d) (w 0x1a44007410f8d2a 0x456349800e8227 0x122007c68f001d 0x5040244117826e)) (q (w 0x46e09a80488233 0x12208fc1390091 0x64c02440818102 0x48e0cc80488243) (w 0x12203ec07d0091 0x1dc0244129828a 0x4b60c4804880ef 0x122098c1870091)))) (q (q (q (w 0x52402441358296 0x1260a38048826f 0x15ea09cc0f50225 0xae4214413b8b6e) (w 0x36e16f82d901b6 0x11a09ec117045d 0x178c19340478336 0x28a0a0c36706d6)) (q (w 0x51e0b681458246 0x44a065c29f0195 0x260402880ed0186 0x2ec0eb80988293) (w 0x2ee0618625017e 0x210a05fc045085d 0x4320a5c80d003a 0x75c00d80190702))) (q (q (w 0x2cc08940118022 0x37c05c800e8033 0x6e02683a4801f 0x1f3c1908109131d) (w 0x2c42d88bb1366 0xc842dd40b391a6 0x2e61508abf0f9e 0x147c2ae80030759)) (q (w 0x14c42a282151086 0xd9206fc1f91126 0x165c12480df025a 0xa840e08893066e) (w 0xb4408b833481bf 0x43603e8ab51062 0x70444980b91175 0x37c0d240b990b6))))) (q (q (q (q (w 0x24c109872f06ca 0x210c35f8005062a 0xa8405c82b70576 0x21f43d481cf038e) (w 0x3dc3e740b990b6 0xb6401489db056e 0x216c3d480b30172 0x4ba014c8d30016)) (q (w 0xc462849d0212 0x210c190806f0346 0x1f402d40b3800a 0x105c01682748173) (w 0xed2016c075083e 0x44a007c099001e 0x7c030407580a2 0x44e08d833481ef))) (q (q (w 0x2692097c0870e25 0x2604089414d9302 0xdc01683a0829f 0x45c3b481ef00be) (w 0x484024805b15c6 0x53c14d80a300ee 0x2604161814d156a 0xde1a9807f00aa)) (q (w 0xda202ac0f30275 0x46c051405f82d2 0x45c024407f866a 0x4ee0fd842881e7) (w 0xdaa0a8c08100b5 0x53c15980a30246 0x5320abc2c3029a 0x74028415b8586)))) (q (q (q (w 0x2d41b5401d8ba6 0x5a6154815f8bd2 0x8dc053c0a701ad 0x39c42b40d787a2) (w 0x27aa01bc8d3006e 0x172046c39b011a 0x6ea01bc8d3006e 0x98c024405d84ae)) (q (w 0xd94159811b0662 0x1084016805c8237 0x12408f811709aa 0x4e202ec07700b6) (w 0x53c05141399302 0x260455a416b82b6 0x664c0801882db 0x87c0838a850021))) (q (q (w 0x2ad400c853d02d6 0x394161815b1302 0x180a008c0510186 0x5ac11284510556) (w 0x7407282c30022 0xb1437981d0803b 0x2f2c01385230616 0x15f468385470a7e)) (q (w 0x27b407740278712 0x41e00b80ef90b6 0x14c4498b210021 0xc4c00e88428023) (w 0xdc00881c105d2 0x42c02a401180a6 0x112c28d8013016e 0x3944148011093e))))))))) (q (q (q (q (q (q (q (w 0x3a4083806100a6 0x44029880c8023 0x7c0ae80fc8023 0x760ae87ce8027) (w 0x18202ac14d0145 0x4600880ef0026 0x5aa009c1cb02f5 0x53c02a40ef8586)) (q (w 0x4ac00b882880ab 0x26c030801f003a 0x3502008c0530022 0x3fc481401f9302) (w 0x216a008c011016a 0x41e00880ff8122 0x4407782ab00b9 0x4840774107820e))) (q (q (w 0x4442d809101fa 0x3dc42d4011820e 0x46097801081df 0x2a6a03ac0c300e9) (w 0x41441683291822 0x19cc3fc867481ef 0x1ae0358852820f 0x1f40ec8c9905cd)) (q (w 0x4c4051410b84ea 0x73c4aa41218242 0x2c449f412b8726 0x130401340b196a2) (w 0x9e1c4809d17be 0x212a097c2d10279 0x51c08a406b80d6 0x3b44c0813906d6)))) (q (q (q (w 0x4c60968144822b 0x240a09ccadf0a75 0x4407680110212 0x51e0768156828b) (w 0x6341b382a10f65 0x3b4481414d81da 0x188c0918054829f 0x45607681150866)) (q (w 0xccc08f82591ae1 0xc5408a411f866a 0x440a287b30542 0x16a0a6c011029a) (w 0x1dc09183f5005a 0x15408f8117054e 0x26040b682c913b2 0x89c0088145064e))) (q (q (w 0x3b402c402d829a 0xb6008802d00ab 0x6415481050229 0x4b409180a301ea) (w 0xcc200cc0ed029e 0x6400840598232 0x51c0084019805a 0x2cc44940118032)) (q (w 0x1ea4008803703b6 0xe3c09d80788033 0x224c04f846f093a 0x58c069846b0202) (w 0xdc2bf800b03b6 0x231443e81050c6a 0x312016c0110006 0xa4c21486e70266))))) (q (q (q (q (w 0x80c01080c080ef 0x862b8851f0082 0x19842e380651671 0x92a020c43b020e) (w 0x156c1d481f9070e 0x12740d085d301f2 0x171c1a1806f0b2e 0x2c42d884b10a6)) (q (w 0x15c428f80110c6a 0x85c4494065806e 0xd9c1a1801880f3 0x1e4037859706c6) (w 0xa940328321054a 0x224a00cc0110006 0x39c00a88c501d6 0x2c00c806b0642))) (q (q (w 0x2f200ac0110006 0x6633c80cf0382 0x592032c2650f9d 0xac388852101e2) (w 0x2cdc0e3833d00ee 0x2afc0bb894d0206 0x54181806501b2 0xbac01e800b0c6a)) (q (w 0xadc01b801104d2 0x9b412c80ce802b 0x70442d83430cf2 0xdc175803d03b6) (w 0xc8408483648057 0xdcc013406b8056 0xdaa013c0370afa 0x1f3c66e86a90252)))) (q (q (q (w 0x1dc19e89b280ef 0xc0c13a86b50e22 0x9c2d6802b00d6 0x76c3a481c1038e) (w 0xf413480150712 0xa9401b82eb056e 0x2aa00ac0110016 0x174c2b881f90366)) (q (w 0x137c0d085a9049e 0xd0c03785970632 0x212c41680250b8e 0xae008803710b6) (w 0xae015800518b1 0x3640d080190ae5 0x212c0b385c70686 0x66152801110b6))) (q (q (w 0xf60088659024d 0x71c06f84590d6d 0xf409c82dd0c36 0x147c2b883430052) (w 0x40c59b812b00be 0xc540638b310606 0x6403280d9089e 0xa9431a80370056)) (q (w 0x6600a80110016 0x941a18c791425 0x14227402590b6 0x23c01385ad004a) (w 0x1601b8389020a 0x171c1a180d902a9 0x4401b885b02ce 0x123426c80aa804b)))))) (q (q (q (q (q (w 0xe400686530baa 0x40c01e8453118a 0x200449d8309162a 0x1f3c01380d91366) (w 0xc5402f83430f52 0x129c1818025089e 0xe2404e8749000a 0x5400c83bb0afa)) (q (w 0x4401b800b054a 0x1fdc3548040800b 0x2c002800d901a 0x78c08540058022) (w 0xa9442d88130b8e 0x39c6ab8828802b 0x2c002800d002a 0x1aa41df40058022))) (q (q (w 0x1600288bb00c2 0x35a006cc810219 0x2e8c02b89eb01c6 0x15fc0088635014e) (w 0x18741864015806e 0x2c0b4809a8033 0x20400640258022 0x12408b813e801b)) (q (w 0x9e414800d063a 0x27d44ed8b310271 0x72c2bf8d1301b2 0x1641384029806e) (w 0x34c16e402b84aa 0xaf41cb40398576 0x14845e2403d83f6 0x2b4516846b005a)))) (q (q (q (w 0x94002857f0396 0x2c2278635006e 0x42401381090022 0x29c11940278f9e) (w 0x2c08083c307a2 0xdc0bb857f1a26 0x9400280110c6a 0xa44148d4701a2)) (q (w 0x440058025000a 0xfb428e80f0805b 0x7e40ff83d10ac2 0x84449819b0ada) (w 0x40c5878015014e 0x344c00188c5005a 0xa441481770afe 0x940028635006e))) (q (q (w 0x113c01380110016 0x1ad200ac0110016 0xcf438886e1007a 0x2c0b188f701a6) (w 0x18d401b80050afe 0x8600880250006 0x1ea200ac0e70029 0x2b2200ac01501ce)) (q (w 0x9e15480150212 0x28428f85631a4d 0x3404983650246 0x94002857f044e) (w 0xb0418782a9006e 0x9c3e780291052 0x4401280050016 0x2eca00ac0e7002a))))) (q (q (q (q (w 0x5600a887d07ba 0x1e0442380211459 0xdc002822701ee 0x2c00a8025105a) (w 0x45c51040218022 0x8440980730586 0x3dc001816710a6 0x940028227105a)) (q (w 0x440058015006e 0x6ac3c780da8007 0x27c237859b071e 0x19e4080846b019e) (w 0x58c1a180390026 0x59c6ad88130396 0xdc01280050afe 0x171c3c088470c6a))) (q (q (w 0x44005801510b6 0x4f43fd40138006 0x198c1f98ab5019e 0xa440982c10e5a) (w 0x9400280030026 0x2c42d85c7108e 0x28a001c0150022 0x4b409182b30056)) (q (w 0x39c00188ba800b 0x14e4001c00300c2 0x4629a80028017 0xa009cd610005) (w 0x14cc00140158b9a 0x962ca80028043 0xa013c3990005 0x170c00140298b26)))) (q (q (q (w 0xb62a880028057 0xa01bc5490005 0x16440014039873a 0x1062a68002807b) (w 0xa024c9a10005 0x13b40014059981a 0x1961cf800280bf 0xa035caf50005)) (q (w 0x94c001406f8286 0x1de0c5800280e7 0xa03cc4e10005 0x8c001408f890e) (w 0x24e1ef80028047 0xa04dc4770005 0x1c0014045808a 0x2762c08002800f))) (q (q (w 0xa04fc1530005 0x25c00140a184e6 0xc60188002812f 0xa051c1590005) (w 0x1a4001402f805e 0x29e0ef800280d3 0xa055c5110005 0x22400140ad83e2)) (q (w 0x2ce0f380028113 0xa05ec1f30005 0x2c04640838106 0x23605f80028017) (w 0xe04381b10005 0x1a04ec2150139 0xa2404d40bf8166 0xce4022819b0766))))))) (q (q (q (q (q (q (w 0x11401180768137 0xffc059807a80ef 0x9d41048033015e 0xce05982a10156) (w 0xa2413082a904d9 0x1140cd83b30126 0x24e104827480f7 0xfdc03b40498092)) (q (w 0xce4336803300f6 0x26a019c02b0192 0x24c055407b817e 0x46a049c0b30542) (w 0x1ec0498327000a 0xfd2049c0331982 0x12404080a701e6 0x8c154807700ca))) (q (q (w 0x324049807b0212 0x1a019c0331982 0x4c019400783c6 0xcc00880fe8067) (w 0xf3a03bc0e70067 0x2c3c0e1800b0696 0x3640bb80d5129a 0x162005c2b70c6a)) (q (w 0x204c02cc0230686 0x4403b80330012 0x27203bc1490067 0xb203dc0c301f6) (w 0x1dc07f4027804e 0x198c5a880748127 0x1d601980930012 0x4942f7848b0131)))) (q (q (q (w 0x21425080450242 0xdec034802f00c6 0xc7c04b80310422 0x1140f18041000e) (w 0x30c03d80fd056a 0x1e03a80770066 0x2a200fc261003d 0x30c02280510046)) (q (w 0x1c03a8033003e 0x21c04f8002800f 0x1aa001c0070066 0x6044094007814e) (w 0x144072800e803f 0x2ea007c0c3008a 0x11402880e50146 0xac302400f801e))) (q (q (w 0xbe2f4844b0552 0x2c12018c00d00b5 0x216a019c0350372 0x1a01ac829002e) (w 0x32c0a04007808a 0x8c2f482a90056 0x8601a80210006 0x144072802b008d)) (q (w 0x104011800e8083 0x1060158048801f 0xc02980110041 0x2e5a010c0950007) (w 0x11e6608aa7011e 0xe601c80bd0059 0x11e0018021008d 0x45c09b8419006d))))) (q (q (q (q (w 0x11403280070f2e 0x1401180810b92 0x11c55388730b92 0x1e07f80030042) (w 0x7041468cc100e1 0xc340fc80cd046e 0x160c02b89eb01c2 0x8e449880d01b2)) (q (w 0x19ac00388290f9e 0x11c00182070592 0x542003c02101fe 0x2d45538873016e) (w 0x6e40a84021812a 0x25405a8aa7160a 0xdc011801c806f 0xb2433580950042))) (q (q (w 0x1c0018047040e 0x3a00dc01b10b6 0xa003c01b000e 0x4401a800701ba) (w 0x204a007c0e7000f 0x1c0078059007e 0x17c6c5884e801f 0x198c04684530cc6)) (q (w 0x1c0078b6900c2 0xacc02e40038006 0xb2456e811300fe 0x942e48026800f) (w 0x474418400f8166 0x444125806d00ce 0x3c52e83011902 0xc01282a10166)))) (q (q (q (w 0x20340058054801f 0x210c006800f064e 0x1ea443e87cf1052 0x1cc003400b9176) (w 0x3e04a8cc1000a 0xe41bd400b8016 0xac01e806f005a 0x2e0058083015a)) (q (w 0x17f421c8c0f01d9 0xac154803d0bfe 0x12c0b080430ba6 0x15e41018a7d19c6) (w 0x20a440688430296 0xd4c044800f0f52 0x3554001800b020a 0xf4017400b8016))) (q (q (w 0x1aa404f400b8016 0xa4020400b8016 0x3e00582a10166 0xaa4015800506c9) (w 0x22ea002c00f064e 0x2c449401181ce 0x158c00c80068037 0xb2404a800d10ce)) (q (w 0x5cc07080030552 0x203406c8a0113d6 0x44007801b0f9e 0x22a002c829000a) (w 0x1e401582490412 0xc8401482af0166 0xc2003c0030016 0xd4c0848001097a)))))) (q (q (q (w 0x210c15b81050c7a 0x1c226880d0006 0x600188290016 0x224c1008d4b1189) (w 0x140058001062e 0x43a000c0e70006 0x4c407a86010b46 0xac154836b02e6)) (q (w 0xaa40af800101da 0xe07780018026 0xa002c5c70149 0x59c030801f04ca) (w 0x1e69e80038002 0x400380150005 0xc058885a8007 0x13400e40038002))) (q (q (w 0x4c001804f0122 0x1e00080fe8007 0xca005c00110b5 0x3a403e80b90142) (w 0x1c00580170fba 0x5c3ee40078006 0x400380bd0ff6 0x240028812800f)) (q (w 0x1a002c66300a6 0x1e00080050076 0x4bc07480330269 0x240018017022e) (w 0x400280070016 0x26 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h14 h22 h28 h44 h56 h58 h60 h62 h64 h74 h86 h93 h94 h95 h106 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3989,(R u1 Z5 1),(R u1 Z5 1)⟩,Z924,(R u101 Z1899 101),(R u120 Z2909 120)⟩,⟨⟨(R u86 Z293 86),Z4101,(R u86 Z293 86),(R u86 Z293 86)⟩,(R u7 Z1148 7),(R (R Z2193 u44 44) u171 171),Z3227⟩,⟨Z540,Z1387,Z2450,Z3505⟩,⟨Z778,(R u101 (R u65 Z1704 65) 101),Z2663,Z3909⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4026,(R u1 Z37 1),(R u1 Z37 1)⟩,Z966,(R u101 Z1940 101),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z332 71),Z4119,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u86 Z1219 86),(R (R Z2270 u106 106) u124 124),(R u120 Z3298 120)⟩,⟨Z591,Z1437,(R u57 Z2493 57),Z3632⟩,⟨Z802,(R Z1759 u106 106),(R u37 Z2716 37),Z3927⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4045,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1001,(R Z2034 u56 56),(R u57 Z3012 57)⟩,⟨⟨(R u1 Z398 1),Z4141,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z1265 121),Z2340,Z3328⟩,⟨Z680,Z1558,(R (R Z2563 u58 58) u178 178),Z3742⟩,⟨Z864,Z1825,(R u120 Z2791 120),Z3949⟩⟩,⟨⟨⟨Z179,Z4080,Z179,Z179⟩,(R u86 Z1103 86),(R u121 Z2106 121),(R u121 Z3137 121)⟩,⟨Z493,(R (R Z1336 u94 94) u122 122),Z2389,Z3425⟩,⟨(R u7 Z722 7),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2620 u179 179),Z3823⟩,⟨Z899,Z1868,(R u120 Z2836 120),(R Z3969 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3993,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z935,(R u37 Z1906 37),(R u57 Z2920 57)⟩,⟨⟨(R u7 Z314 7),(R Z4105 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1174 71),Z2198,(R (R Z3234 u64 64) u191 191)⟩,⟨Z548,Z1391,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3550⟩,⟨Z787,Z1726,Z2677,Z3914⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4032 u62 62),(R u1 Z44 1),(R u1 Z44 1)⟩,Z971,(R u37 (R u7 Z1962 7) 37),(R u121 Z2941 121)⟩,⟨⟨(R u7 Z340 7),Z4123,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u120 (R u86 Z1223 86) 120),Z2276,(R u120 Z3305 120)⟩,⟨(R Z595 u74 74),(R Z1445 u124 124),(R u57 Z2506 57),Z3645⟩,⟨Z808,Z1765,(R u101 Z2745 101),(R Z3935 u62 62)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4066,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1018,(R u120 Z2053 120),(R u121 Z3036 121)⟩,⟨⟨(R u65 Z428 65),Z4147,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u121 (R u93 Z1274 93) 121),Z2359,Z3382⟩,⟨(R Z700 u74 74),Z1563,(R Z2588 u122 122),Z3749⟩,⟨Z878,(R (R Z1842 u44 44) u164 164),(R u120 (R u86 Z2795 86) 120),Z3953⟩⟩,⟨⟨⟨Z184,(R Z4085 u106 106),Z184,Z184⟩,(R u86 Z1121 86),Z2124,(R u121 (R u93 Z3144 93) 121)⟩,⟨Z509,(R (R (R Z1340 u74 74) u94 94) u122 122),Z2404,Z3449⟩,⟨(R u71 Z733 71),(R (R Z1655 u94 94) u95 95),Z2644,Z3866⟩,⟨Z904,(R u37 Z1876 37),Z2843,(R Z3973 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4017,(R u65 Z23 65),(R u65 Z23 65)⟩,Z947,(R u37 Z1911 37),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z319 71),Z4109,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1199,Z2219,(R Z3259 u95 95)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1422,Z2482,Z3601⟩,⟨Z794,Z1730,(R u120 Z2685 120),Z3919⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4037,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z991 u28 28) u148 148),(R u101 (R u71 Z1988 71) 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u7 Z344 7),Z4131,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u120 Z1227 120),(R u101 Z2310 101),Z3318⟩,⟨Z599,(R (R (R u93 Z1494 93) u94 94) u95 95),(R u121 Z2523 121),Z3661⟩,⟨(R u1 Z821 1),Z1791,(R (R (R Z2777 u22 22) u56 56) u62 62),(R Z3939 u14 14)⟩⟩,⟨⟨⟨Z158,(R Z4070 u106 106),Z158,Z158⟩,Z1022,(R u120 Z2057 120),(R u121 Z3040 121)⟩,⟨⟨Z444,Z4153,Z444,Z444⟩,(R u121 (R u93 Z1280 93) 121),Z2371,Z3388⟩,⟨(R (R Z704 u74 74) u94 94),(R Z1579 u29 29),(R Z2593 u122 122),Z3754⟩,⟨(R Z885 u22 22),Z1848,(R u86 Z2799 86),Z3959⟩⟩,⟨⟨⟨Z190,Z4089,Z190,Z190⟩,(R (R u86 Z1126 86) u94 94),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3205 u122 122)⟩,⟨Z519,Z1358,Z2414,Z3472⟩,⟨(R u71 Z746 71),Z1659,(R u60 Z2649 60),(R Z3897 u14 14)⟩,⟨(R u86 Z908 86),(R u37 (R Z1888 u5 5) 37),(R u120 Z2890 120),(R Z3979 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4022,(R u65 Z32 65),(R u65 Z32 65)⟩,Z954,(R u101 Z1936 101),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z327 71),(R Z4115 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u86 Z1210 86),Z2254,(R Z3263 u95 95)⟩,⟨Z579,Z1428,Z2486,Z3609⟩,⟨Z798,Z1750,(R Z2697 u124 124),Z3923⟩⟩,⟨⟨⟨Z88,(R Z4041 u106 106),Z88,Z88⟩,(R (R Z996 u28 28) u148 148),Z2011,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u71 Z368 71),(R Z4135 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1244 57),(R u101 Z2322 101),Z3323⟩,⟨(R u93 Z635 93),(R (R u93 Z1498 93) u94 94),Z2541,Z3670⟩,⟨(R u65 Z843 65),Z1817,Z2784,Z3945⟩⟩,⟨⟨⟨Z162,Z4074,Z162,Z162⟩,(R u93 (R u86 Z1058 86) 93),(R u57 Z2074 57),(R u57 Z3116 57)⟩,⟨⟨Z456,Z4161,Z456,Z456⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2382,Z3415⟩,⟨(R u7 Z713 7),Z1614,(R Z2615 u179 179),Z3813⟩,⟨Z892,Z1861,Z2824,(R Z3965 u14 14)⟩⟩,⟨⟨⟨Z288,Z4093,Z288,Z288⟩,(R u7 Z1135 7),Z2170,(R (R Z3210 u94 94) u122 122)⟩,⟨Z526,(R (R Z1365 u28 28) u155 155),Z2435,Z3493⟩,⟨Z768,(R u37 (R u1 Z1678 1) 37),(R u60 Z2656 60),Z3903⟩,⟨Z917,(R u101 Z1892 101),(R u120 Z2903 120),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3990 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,Z926,(R u101 Z1901 101),(R u120 Z2910 120)⟩,⟨⟨(R u7 Z304 7),Z4102,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1149 7),(R (R Z2194 u44 44) u171 171),Z3231⟩,⟨Z541,(R Z1388 u95 95),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3506⟩,⟨(R Z779 u14 14),Z1712,(R u60 Z2667 60),Z3910⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4027,(R u1 Z38 1),(R u1 Z38 1)⟩,Z967,(R u101 Z1941 101),(R u121 Z2938 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4120,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u86 Z1220 86),(R (R Z2272 u106 106) u124 124),(R u120 Z3299 120)⟩,⟨Z592,(R Z1442 u124 124),(R u57 Z2497 57),Z3633⟩,⟨Z803,(R Z1760 u106 106),(R u101 Z2729 101),Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4048 u62 62),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1008,(R u120 Z2049 120),(R u57 Z3013 57)⟩,⟨⟨(R u1 Z401 1),Z4142,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u121 (R u93 Z1268 93) 121),(R (R Z2353 u14 14) u62 62),Z3351⟩,⟨Z682,Z1559,(R (R Z2565 u58 58) u178 178),Z3743⟩,⟨Z866,Z1828,(R u120 (R u86 Z2792 86) 120),Z3950⟩⟩,⟨⟨⟨Z181,Z4082,Z181,Z181⟩,(R u86 Z1105 86),(R u121 Z2109 121),(R u121 (R u93 Z3138 93) 121)⟩,⟨Z496,(R (R (R Z1337 u74 74) u94 94) u122 122),Z2392,Z3427⟩,⟨(R u7 Z723 7),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2641,Z3824⟩,⟨(R u86 Z901 86),Z1869,(R u120 Z2837 120),(R Z3970 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3994,(R u65 Z19 65),(R u65 Z19 65)⟩,Z940,(R u37 Z1907 37),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z315 7),Z4106,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1177 u95 95),Z2205,(R (R Z3235 u64 64) u191 191)⟩,⟨Z551,(R Z1392 u95 95),Z2465,Z3551⟩,⟨Z788,Z1727,(R u120 Z2679 120),Z3915⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4033,(R u1 Z45 1),(R u1 Z45 1)⟩,Z974,(R u37 (R u7 Z1971 7) 37),(R u121 Z2942 121)⟩,⟨⟨(R u7 Z341 7),(R Z4128 u62 62),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u120 (R u86 Z1224 86) 120),(R u37 Z2278 37),Z3306⟩,⟨(R Z596 u74 74),(R Z1446 u124 124),Z2511,Z3647⟩,⟨Z809,Z1773,Z2748,(R Z3936 u62 62)⟩⟩,⟨⟨⟨Z141,Z4067,Z141,Z141⟩,Z1019,(R u120 Z2054 120),(R u121 Z3037 121)⟩,⟨⟨(R u65 Z431 65),Z4148,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1276 121),Z2365,Z3384⟩,⟨(R (R Z701 u74 74) u94 94),Z1571,(R Z2589 u122 122),Z3750⟩,⟨Z879,(R (R Z1843 u44 44) u164 164),Z2796,Z3954⟩⟩,⟨⟨⟨Z185,(R Z4086 u106 106),Z185,Z185⟩,(R (R u86 Z1123 86) u94 94),Z2126,(R u121 (R u93 Z3149 93) 121)⟩,⟨Z512,Z1341,Z2408,Z3469⟩,⟨(R u71 Z736 71),(R (R Z1656 u94 94) u95 95),Z2645,Z3868⟩,⟨Z905,(R u37 Z1879 37),Z2850,(R Z3974 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4019,(R u65 Z25 65),(R u65 Z25 65)⟩,Z948,(R u37 Z1913 37),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z320 71),(R Z4112 u62 62),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1205 u22 22) u56 56),Z2220,(R Z3260 u95 95)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1423,Z2483,Z3602⟩,⟨Z795,Z1732,(R u120 Z2686 120),Z3920⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4038,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z992 u28 28) u148 148),(R u101 (R u71 Z1997 71) 101),Z2999⟩,⟨⟨(R u71 Z361 71),(R Z4132 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u120 Z1228 120),(R u101 Z2311 101),Z3319⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),(R (R (R u93 Z1495 93) u94 94) u95 95),(R u121 Z2525 121),Z3663⟩,⟨(R u1 Z825 1),Z1799,(R u120 Z2780 120),Z3940⟩⟩,⟨⟨⟨Z159,Z4071,Z159,Z159⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),Z2064,(R u121 Z3041 121)⟩,⟨⟨Z450,(R Z4156 u62 62),Z450,Z450⟩,Z1288,Z2375,Z3390⟩,⟨Z705,Z1606,Z2594,Z3756⟩,⟨(R Z887 u22 22),Z1851,Z2806,(R Z3960 u14 14)⟩⟩,⟨⟨⟨Z284,Z4090,Z284,Z284⟩,(R (R u86 Z1127 86) u94 94),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3206 u94 94) u122 122)⟩,⟨Z522,(R (R Z1362 u28 28) u155 155),Z2418,Z3488⟩,⟨Z758,(R u37 (R u1 Z1666 1) 37),Z2650,(R Z3898 u14 14)⟩,⟨(R u86 Z909 86),(R u101 Z1889 101),(R u120 Z2894 120),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4023,(R u65 Z33 65),(R u65 Z33 65)⟩,Z958,(R u101 Z1937 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u71 Z328 71),Z4116,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u120 (R u86 Z1212 86) 120),Z2256,(R u120 Z3292 120)⟩,⟨Z580,Z1431,Z2487,Z3610⟩,⟨Z799,Z1751,Z2700,Z3924⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4042,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z997,Z2022,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z386,(R (R Z4138 u62 62) u106 106),Z386,Z386⟩,(R u57 Z1245 57),Z2325,Z3324⟩,⟨(R u93 Z637 93),(R (R u93 Z1499 93) u95 95),Z2551,Z3689⟩,⟨(R u65 Z849 65),Z1818,(R u86 Z2786 86),Z3946⟩⟩,⟨⟨⟨Z163,(R Z4077 u62 62),Z163,Z163⟩,(R u93 Z1060 93),(R u57 Z2076 57),(R u57 Z3117 57)⟩,⟨⟨Z460,(R Z4167 u62 62),Z460,Z460⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2383,Z3417⟩,⟨(R u7 Z714 7),Z1620,(R Z2616 u179 179),Z3820⟩,⟨Z894,Z1865,(R Z2829 u56 56),(R Z3966 u14 14)⟩⟩,⟨⟨⟨(R u86 Z289 86),Z4094,(R u86 Z289 86),(R u86 Z289 86)⟩,(R u7 Z1137 7),Z2185,Z3211⟩,⟨Z529,(R (R Z1366 u28 28) u155 155),Z2437,Z3495⟩,⟨Z775,(R u101 (R u65 Z1692 65) 101),Z2657,Z3904⟩,⟨Z919,(R u101 Z1895 101),(R u120 Z2906 120),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3991,(R u1 Z15 1),(R u1 Z15 1)⟩,Z928,(R u101 (R Z1904 u69 69) 101),(R u120 Z2911 120)⟩,⟨⟨(R u7 Z305 7),Z4103,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1161 71),(R (R Z2195 u44 44) u171 171),(R (R Z3232 u64 64) u191 191)⟩,⟨Z546,(R Z1389 u95 95),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3524⟩,⟨(R Z780 u14 14),Z1723,(R u120 Z2674 120),Z3912⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4028,(R u1 Z39 1),(R u1 Z39 1)⟩,Z969,Z1957,(R u121 Z2939 121)⟩,⟨⟨Z334,Z4121,Z334,Z334⟩,(R u120 (R u86 Z1221 86) 120),(R (R Z2273 u106 106) u124 124),Z3300⟩,⟨(R Z593 u74 74),(R Z1443 u124 124),(R u57 Z2499 57),Z3635⟩,⟨Z804,(R Z1762 u106 106),(R u101 Z2736 101),Z3929⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4049,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1009,(R u120 Z2051 120),(R u57 Z3014 57)⟩,⟨⟨(R Z410 u137 137),(R Z4145 u62 62),(R Z410 u137 137),(R Z410 u137 137)⟩,(R u121 Z1270 121),(R (R Z2354 u14 14) u62 62),Z3352⟩,⟨Z693,Z1560,(R (R Z2566 u58 58) u178 178),Z3745⟩,⟨Z868,Z1831,(R u120 Z2793 120),(R Z3951 u106 106)⟩⟩,⟨⟨⟨Z182,Z4083,Z182,Z182⟩,(R u86 Z1108 86),(R Z2112 u106 106),(R u121 Z3142 121)⟩,⟨Z499,(R (R Z1338 u74 74) u122 122),Z2394,Z3430⟩,⟨(R u7 Z725 7),(R (R Z1653 u94 94) u95 95),Z2642,Z3825⟩,⟨(R u86 Z902 86),Z1870,(R u120 Z2839 120),(R (R Z3971 u14 14) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3997 u62 62),(R u65 Z21 65),(R u65 Z21 65)⟩,Z943,(R u37 Z1908 37),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z316 7),Z4107,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1182,Z2217,(R (R Z3236 u64 64) u191 191)⟩,⟨Z557,(R Z1393 u95 95),Z2473,Z3598⟩,⟨Z790,Z1728,(R u120 Z2680 120),Z3916⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4035,(R u65 Z64 65),(R u65 Z64 65)⟩,Z976,(R u37 (R u7 Z1973 7) 37),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z342 7),(R Z4129 u62 62),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1225,(R u101 Z2304 101),(R u120 Z3310 120)⟩,⟨Z597,(R u93 Z1490 93),(R u121 Z2516 121),Z3649⟩,⟨(R u1 Z814 1),Z1787,Z2753,Z3937⟩⟩,⟨⟨⟨Z155,Z4068,Z155,Z155⟩,Z1020,Z2055,(R u121 Z3038 121)⟩,⟨⟨(R Z436 u74 74),(R Z4151 u62 62),(R Z436 u74 74),(R Z436 u74 74)⟩,(R u121 Z1277 121),Z2369,Z3385⟩,⟨(R Z702 u94 94),Z1572,(R Z2591 u122 122),Z3752⟩,⟨Z880,(R (R Z1844 u44 44) u164 164),(R u86 Z2797 86),Z3955⟩⟩,⟨⟨⟨Z186,Z4087,Z186,Z186⟩,(R (R u86 Z1124 86) u94 94),Z2135,(R u121 (R u93 Z3150 93) 121)⟩,⟨Z514,Z1353,Z2409,Z3470⟩,⟨(R u71 Z740 71),(R Z1657 u95 95),Z2646,Z3895⟩,⟨Z906,(R u37 Z1880 37),(R u120 Z2887 120),(R Z3975 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4020,(R u65 Z26 65),(R u65 Z26 65)⟩,Z950,(R u101 Z1932 101),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z321 71),Z4113,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1206 u22 22) u56 56),Z2221,(R Z3261 u95 95)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1425,Z2484,Z3603⟩,⟨Z796,Z1734,Z2689,(R Z3921 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4039,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z994 u28 28) u148 148),(R u101 (R u71 Z1999 71) 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u71 Z362 71),(R Z4133 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1235,(R u101 Z2317 101),Z3321⟩,⟨(R u93 Z628 93),(R (R (R u93 Z1496 93) u94 94) u95 95),(R u121 Z2529 121),Z3665⟩,⟨(R Z833 u145 145),Z1813,(R u120 Z2781 120),Z3942⟩⟩,⟨⟨⟨Z160,Z4072,Z160,Z160⟩,(R u93 (R u86 Z1051 86) 93),(R u57 Z2067 57),(R Z3050 u124 124)⟩,⟨⟨Z454,Z4157,Z454,Z454⟩,Z1293,(R Z2376 u106 106),Z3412⟩,⟨(R u7 Z707 7),Z1608,Z2606,Z3767⟩,⟨(R Z889 u22 22),Z1854,Z2817,(R Z3962 u14 14)⟩⟩,⟨⟨⟨(R u86 Z285 86),Z4091,(R u86 Z285 86),(R u86 Z285 86)⟩,(R (R u86 Z1128 86) u94 94),(R (R Z2142 u58 58) u170 170),(R (R Z3207 u94 94) u122 122)⟩,⟨Z523,(R (R Z1363 u28 28) u155 155),Z2420,Z3489⟩,⟨Z764,(R u37 (R u1 Z1672 1) 37),Z2651,Z3899⟩,⟨Z910,(R u101 Z1890 101),(R u120 Z2896 120),Z3982⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4024,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z961,(R u101 Z1938 101),(R u121 Z2935 121)⟩,⟨⟨(R u71 Z330 71),Z4117,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1213,Z2258,Z3293⟩,⟨Z581,Z1432,Z2488,Z3612⟩,⟨Z800,Z1754,(R u37 Z2703 37),Z3925⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4043,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z999,Z2026,(R u57 Z3010 57)⟩,⟨⟨Z387,(R Z4139 u106 106),Z387,Z387⟩,(R u57 Z1250 57),Z2329,Z3325⟩,⟨(R u93 Z644 93),(R (R (R (R Z1524 u14 14) u22 22) u29 29) u62 62),Z2557,Z3690⟩,⟨(R u65 Z856 65),Z1819,(R u86 Z2788 86),Z3947⟩⟩,⟨⟨⟨Z164,Z4078,Z164,Z164⟩,(R u93 Z1064 93),(R u57 Z2080 57),(R u121 Z3132 121)⟩,⟨(R Z461 u14 14),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2385,Z3420⟩,⟨(R u7 Z716 7),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2618 u179 179),Z3821⟩,⟨(R u86 Z895 86),Z1866,(R u120 Z2833 120),(R Z3967 u14 14)⟩⟩,⟨⟨⟨(R u86 Z290 86),(R Z4099 u62 62),(R u86 Z290 86),(R u86 Z290 86)⟩,(R u7 Z1139 7),Z2188,Z3225⟩,⟨Z535,Z1377,Z2439,Z3496⟩,⟨Z776,(R u101 (R u65 Z1698 65) 101),(R u60 Z2661 60),Z3905⟩,⟨Z921,(R u101 Z1896 101),(R u120 Z2907 120),Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3992,(R u1 Z16 1),(R u1 Z16 1)⟩,Z932,Z1905,(R u57 Z2919 57)⟩,⟨⟨(R u7 Z306 7),Z4104,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1167 71),Z2197,(R (R Z3233 u64 64) u191 191)⟩,⟨Z547,(R Z1390 u95 95),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3545⟩,⟨Z785,Z1724,Z2676,Z3913⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4029,(R u1 Z43 1),(R u1 Z43 1)⟩,Z970,Z1958,(R u121 Z2940 121)⟩,⟨⟨(R u7 Z339 7),Z4122,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u86 Z1222 86),(R (R Z2275 u106 106) u124 124),(R u120 Z3304 120)⟩,⟨(R Z594 u74 74),(R Z1444 u124 124),(R u57 Z2503 57),Z3644⟩,⟨Z806,(R Z1763 u106 106),(R u101 Z2742 101),Z3930⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4065,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1017,Z2052,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z424 65),Z4146,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1271 121),Z2358,Z3353⟩,⟨(R (R Z699 u74 74) u94 94),Z1562,(R (R Z2567 u58 58) u178 178),Z3746⟩,⟨Z873,(R (R Z1839 u44 44) u164 164),(R u120 (R u86 Z2794 86) 120),Z3952⟩⟩,⟨⟨⟨Z183,Z4084,Z183,Z183⟩,(R u86 Z1109 86),Z2122,(R u121 Z3143 121)⟩,⟨Z503,(R (R (R Z1339 u74 74) u94 94) u122 122),Z2401,Z3446⟩,⟨(R Z728 u143 143),(R (R Z1654 u94 94) u95 95),Z2643,Z3854⟩,⟨(R u86 Z903 86),(R u37 Z1873 37),(R u120 Z2841 120),(R Z3972 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3998,(R u65 Z22 65),(R u65 Z22 65)⟩,Z945,(R u37 Z1910 37),(R u57 Z2923 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4108,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1187,Z2218,Z3258⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1421,Z2480,Z3599⟩,⟨Z791,Z1729,Z2683,Z3918⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4036,(R u65 Z65 65),(R u65 Z65 65)⟩,Z982,(R u37 (R u7 Z1974 7) 37),(R u121 Z2944 121)⟩,⟨⟨(R u7 Z343 7),Z4130,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u120 Z1226 120),(R u101 Z2307 101),Z3317⟩,⟨(R Z598 u74 74),(R u93 Z1493 93),(R u121 Z2519 121),Z3651⟩,⟨(R u1 Z819 1),Z1788,(R (R Z2776 u22 22) u56 56),Z3938⟩⟩,⟨⟨⟨Z157,Z4069,Z157,Z157⟩,Z1021,(R u120 Z2056 120),(R u121 Z3039 121)⟩,⟨⟨Z443,Z4152,Z443,Z443⟩,(R u121 (R u93 Z1279 93) 121),Z2370,Z3386⟩,⟨(R (R Z703 u74 74) u94 94),(R Z1574 u29 29),(R Z2592 u122 122),Z3753⟩,⟨Z884,Z1847,(R u86 Z2798 86),(R Z3958 u62 62)⟩⟩,⟨⟨⟨Z187,Z4088,Z187,Z187⟩,(R u86 Z1125 86),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3198⟩,⟨Z515,Z1355,Z2411,Z3471⟩,⟨(R u71 Z742 71),(R Z1658 u94 94),Z2647,Z3896⟩,⟨(R u86 Z907 86),(R u37 Z1885 37),(R u120 Z2889 120),(R (R Z3978 u14 14) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4021,(R u65 Z31 65),(R u65 Z31 65)⟩,Z952,(R u101 Z1933 101),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z322 71),(R Z4114 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u86 Z1209 86),Z2222,(R Z3262 u95 95)⟩,⟨Z577,Z1426,Z2485,Z3604⟩,⟨Z797,Z1735,(R u120 Z2692 120),(R Z3922 u106 106)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4040,(R Z87 u74 74),(R Z87 u74 74)⟩,(R (R Z995 u28 28) u148 148),(R u101 (R u71 Z2000 71) 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u71 Z365 71),(R Z4134 u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1239 57),(R u101 Z2320 101),Z3322⟩,⟨(R u93 Z631 93),(R (R (R u93 Z1497 93) u94 94) u95 95),Z2537,Z3666⟩,⟨(R u65 Z840 65),Z1814,(R u120 (R u86 Z2783 86) 120),Z3943⟩⟩,⟨⟨⟨Z161,Z4073,Z161,Z161⟩,(R u93 (R u86 Z1054 86) 93),(R u57 Z2070 57),Z3105⟩,⟨⟨Z455,(R Z4160 u62 62),Z455,Z455⟩,Z1305,(R Z2377 u106 106),Z3413⟩,⟨(R u7 Z710 7),Z1609,Z2613,Z3810⟩,⟨(R u86 Z891 86),Z1858,Z2821,(R Z3963 u14 14)⟩⟩,⟨⟨⟨(R u86 Z287 86),Z4092,(R u86 Z287 86),(R u86 Z287 86)⟩,Z1129,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3209 u94 94) u122 122)⟩,⟨Z525,(R (R Z1364 u28 28) u155 155),Z2432,Z3491⟩,⟨Z765,(R u37 (R u1 Z1677 1) 37),(R u60 Z2655 60),Z3900⟩,⟨Z914,(R u101 Z1891 101),(R u120 Z2899 120),Z3984⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4025 u106 106),Z35,Z35⟩,Z964,(R u101 Z1939 101),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z331 71),Z4118,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u120 Z1217 120),Z2267,Z3294⟩,⟨Z582,Z1434,(R u57 Z2490 57),Z3613⟩,⟨Z801,Z1757,(R u37 Z2712 37),Z3926⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4044,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1000,Z2029,(R u57 Z3011 57)⟩,⟨⟨(R u1 Z389 1),Z4140,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1251 57),Z2330,Z3327⟩,⟨(R Z647 u69 69),(R (R (R (R Z1525 u14 14) u22 22) u29 29) u62 62),(R (R Z2562 u58 58) u178 178),Z3696⟩,⟨Z859,Z1822,(R u120 Z2790 120),Z3948⟩⟩,⟨⟨⟨Z178,Z4079,Z178,Z178⟩,(R u93 Z1067 93),(R u121 Z2102 121),(R u121 Z3136 121)⟩,⟨(R Z462 u14 14),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2388,Z3424⟩,⟨(R u7 Z720 7),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2619 u179 179),Z3822⟩,⟨(R u86 Z897 86),Z1867,(R u120 Z2834 120),(R Z3968 u14 14)⟩⟩,⟨⟨⟨Z291,(R Z4100 u62 62),Z291,Z291⟩,(R u7 Z1146 7),(R (R Z2191 u44 44) u171 171),Z3226⟩,⟨Z538,Z1381,Z2444,Z3501⟩,⟨Z777,(R u101 (R u65 Z1703 65) 101),(R u60 Z2662 60),Z3906⟩,⟨Z922,(R u101 Z1898 101),(R u120 Z2908 120),Z3988⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
