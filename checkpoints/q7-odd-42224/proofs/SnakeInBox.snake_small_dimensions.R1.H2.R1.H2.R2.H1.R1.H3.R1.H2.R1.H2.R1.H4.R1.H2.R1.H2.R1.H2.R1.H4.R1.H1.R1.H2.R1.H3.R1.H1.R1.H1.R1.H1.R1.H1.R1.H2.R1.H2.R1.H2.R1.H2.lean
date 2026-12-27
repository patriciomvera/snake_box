import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s1862849 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 11543273516) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 24741763391493) (lf 1695949) (lf 3293443)) (node (node (lf 1695919) (lf 15435874371) (lf 1695919) (lf 1695919)) (lf 837765199746654370) (lf 122610110881991) (lf 3260721)) (node (lf 47832447049751) (lf 3691405331) (lf 811043) (lf 3391845)) (node (lf 14832345237) (lf 106115691405495) (lf 16040960209) (lf 14227767303))) (node (node (node (lf 78582687194285503361908741) (lf 13893009460) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 774711505958748292) (lf 7315628109) (lf 3162383)) (node (node (lf 1812111379) (lf 17046683727) (lf 1812111379) (lf 1812111379)) (lf 11068532859376786243596) (lf 6376087579) (lf 3473723)) (node (lf 1261025489527685140) (lf 1396149973036613654) (lf 13208337187768711561254) (lf 3309935)) (node (lf 12819095703) (lf 9371810785588751483038) (lf 679987) (lf 100065759117336))) (node (node (node (lf 1368199) (lf 126456051843126) (lf 1368199) (lf 1368199)) (lf 6715398561535624495238) (lf 1712209) (lf 3490073)) (node (node (lf 29138736029701) (lf 139654620758136) (lf 29138736029701) (lf 29138736029701)) (lf 12819226795) (lf 15101304989) (lf 3195211)) (node (lf 972861642219094152) (lf 1581243) (lf 16712016041) (lf 3187075)) (node (lf 123705863954585) (lf 581699) (lf 25233924200) (lf 100066027552796))) (node (node (node (lf 756683911430455428) (lf 12885549120) (lf 756683911430455428) (lf 756683911430455428)) (lf 97318121808009) (lf 12544200348022960848916) (lf 3309863)) (node (lf 99516071190661) (lf 12953460911) (lf 140202833862815) (lf 3424599)) (node (lf 18143888236565) (lf 35738356244535) (lf 15906726061) (lf 11275395112)) (node (lf 2886000675) (lf 1630279) (lf 14093889002893577404478) (lf 102265856147496)))) (node (node (node (node (lf 1597573) (lf 116559775957036) (lf 1597573) (lf 1597573)) (lf 2751766533) (lf 1794255) (lf 3416479)) (node (node (lf 3288473609) (lf 17046683715) (lf 3288473609) (lf 3288473609)) (lf 26941055131685) (lf 136904298930391) (lf 3473717)) (node (lf 87421443301523) (lf 1387137825643986964) (lf 7047241797) (lf 3539301)) (node (lf 4228128799) (lf 106115691372703) (lf 15906513073) (lf 1835015))) (node (node (node (lf 10000375941) (lf 126455917625396) (lf 10000375941) (lf 10000375941)) (lf 30239321546787) (lf 14832738501) (lf 3293455)) (node (node (lf 10403111059) (lf 126458065109076) (lf 10403111059) (lf 10403111059)) (lf 3288719403) (lf 122060556427418) (lf 3375425)) (node (lf 88520954929301) (lf 1531963) (lf 8121032807) (lf 3391859)) (node (lf 18144022470681) (lf 70922862469153) (lf 2040023) (lf 13087473688))) (node (node (node (lf 22541666164741) (lf 12482797626) (lf 22541666164741) (lf 22541666164741)) (lf 26940786663461) (lf 15101206673) (lf 3277083)) (node (lf 46731190509573) (lf 1450033) (lf 1826911) (lf 3342667)) (node (lf 32437673631771) (lf 1532077) (lf 7315742763) (lf 3383707)) (node (lf 123705863938201) (lf 1630403) (lf 8523833435) (lf 13087506460))) (node (node (node (lf 42334217805837) (lf 15033958464) (lf 42334217805837) (lf 42334217805837)) (lf 8560081976655523119240) (lf 121510330671253) (lf 3424553)) (node (lf 117110136348821) (lf 11879686289) (lf 123710025212113) (lf 3359067)) (node (lf 18143888187405) (lf 35738356211759) (lf 69826438324327) (lf 12080701492)) (node (lf 11208532131) (lf 1035941177349128326) (lf 17114718399) (lf 11274936360)))) (node (node (node (node (lf 1597587) (lf 136350985551916) (lf 1597587) (lf 1597587)) (lf 3557072901) (lf 1925339) (lf 3490053)) (node (node (lf 5436219409) (lf 14362001487) (lf 5436219409) (lf 5436219409)) (lf 59926403964941) (lf 123709622493337) (lf 3408183)) (node (lf 118208171548823) (lf 1387137825643986964) (lf 1603338648525766692) (lf 3506535)) (node (lf 6375596055) (lf 105015911309487) (lf 130857723101360) (lf 16643981319))) (node (node (node (lf 13221798021) (lf 105565330604086) (lf 13221798021) (lf 13221798021)) (lf 56628540137507) (lf 663631) (lf 3211543)) (node (node (lf 29138736029715) (lf 126458199326806) (lf 29138736029715) (lf 29138736029715)) (lf 3154468903) (lf 1567303803656044572) (lf 3547567)) (node (lf 119307817394327) (lf 11585104751532957909034) (lf 66527500754985) (lf 3252619)) (node (lf 35736342732825) (lf 11806492703664705503264) (lf 2089143) (lf 117657945423896))) (node (node (node (lf 1677860873) (lf 116560715481146) (lf 1677860873) (lf 1677860873)) (lf 10920940892388331929636) (lf 5704933395) (lf 3522845)) (node (lf 86321931657363) (lf 35737416605737) (lf 12913148743045081579550) (lf 3375445)) (node (lf 10404369013426501148690) (lf 1581229) (lf 15906726059) (lf 3211649)) (node (lf 123705863905425) (lf 5167947781) (lf 1933532) (lf 117658213859356))) (node (node (node (lf 1187975) (lf 1695811) (lf 1187975) (lf 1187975)) (lf 1400875) (lf 120960574849172) (lf 3195179)) (node (lf 1237015) (lf 12953460881) (lf 123709622460577) (lf 3277149)) (node (lf 10477894764999764770828) (lf 69823350956063) (lf 16040943847) (lf 12483354682)) (node (lf 1351717) (lf 1477237857080344584) (lf 211114890608760) (lf 15033761832)))) (node (node (node (node (lf 2483101701) (lf 105565196386356) (lf 2483101701) (lf 2483101701)) (lf 95119098552453) (lf 6241787981) (lf 3383707)) (node (node (lf 11879587985) (lf 15435874383) (lf 11879587985) (lf 11879587985)) (lf 59926403915789) (lf 1117012018962530456) (lf 3522871)) (node (lf 7896026205551422750854) (lf 1499191) (lf 57731273252903) (lf 3211631)) (node (lf 12819112095) (lf 140200551866527) (lf 1007699) (lf 85772107743256))) (node (node (node (lf 319495) (lf 13893025846) (lf 319495) (lf 319495)) (lf 100616656707747) (lf 1712335) (lf 3375385)) (node (node (lf 46732801122323) (lf 16644833400) (lf 46732801122323) (lf 46732801122323)) (lf 11879702699) (lf 123709890928845) (lf 3408201)) (node (lf 119307817394313) (lf 12819325099) (lf 860201) (lf 3449251)) (node (lf 10625612834976808796176) (lf 12953575585) (lf 2039929) (lf 139648178307096))) (node (node (node (lf 92918464454789) (lf 136351925076026) (lf 92918464454789) (lf 92918464454789)) (lf 97318121824421) (lf 46734814781461) (lf 3359011)) (node (lf 117110136283283) (lf 11215841098488869093392) (lf 140202833862875) (lf 3490133)) (node (lf 102815008776339) (lf 1482909) (lf 7315742765) (lf 10201653272)) (node (lf 8265006124671624773776) (lf 5704884293) (lf 70927023726655) (lf 139648446742556))) (node (node (node (lf 1302663) (lf 14362001475) (lf 1302663) (lf 1302663)) (lf 10994736874783114616866) (lf 1540282755446358086) (lf 3457325)) (node (lf 47830836387863) (lf 3557187619) (lf 1013431976446263456) (lf 3318163)) (node (lf 10805813403) (lf 69823216705583) (lf 16040911023) (lf 1597575)) (node (lf 29140078338083) (lf 745539) (lf 3195139) (lf 98967589650476))))) (node (node (node (node (node (lf 1106053) (lf 13087637548) (lf 1106053) (lf 1106053)) (lf 3020234789) (lf 1679555) (lf 3326211)) (node (node (lf 927837191354318982) (lf 15436636262) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053937981860438178) (lf 999917878962077846) (lf 3375413)) (node (lf 84022336846697872777953286) (lf 3959840803) (lf 7181492323) (lf 3424613)) (node (lf 1302559) (lf 106115691405487) (lf 16040960177) (lf 14228185172))) (node (node (node (lf 10000343173) (lf 116560312827956) (lf 10000343173) (lf 10000343173)) (lf 810742502000967812) (lf 100344827939109294114897932) (lf 3211535)) (node (node (lf 1812127763) (lf 17047347326) (lf 1812127763) (lf 1812127763)) (lf 11879686315) (lf 104576584825608357357961242) (lf 3506491)) (node (lf 1261021641035644936) (lf 105015642742935) (lf 13208364209916567142438) (lf 3342703)) (node (lf 14966579351) (lf 9371806279240076607646) (lf 1666398938913718322) (lf 102264782405656))) (node (node (node (lf 1630343) (lf 136351656640566) (lf 1630343) (lf 1630343)) (lf 8486285992611741450374) (lf 5436448785) (lf 3522841)) (node (lf 46730922074117) (lf 12819226791) (lf 14832804045) (lf 3244363)) (node (lf 972865490711134344) (lf 12550840493) (lf 136355080093864) (lf 3219847)) (node (lf 123708011454623) (lf 680003) (lf 206716776947816) (lf 102265050841116))) (node (node (node (lf 24740957921293) (lf 13893107776) (lf 24740957921293) (lf 24740957921293)) (lf 128104984289445) (lf 1531274456545656852) (lf 3326247)) (node (lf 117108257235077) (lf 97318390276241) (lf 8265145767599913156766) (lf 3473751)) (node (lf 18143888236557) (lf 35738356244527) (lf 1941709) (lf 11543085063)) (node (lf 3422871587) (lf 6912925767) (lf 14093889002893577273406) (lf 105564391079976)))) (node (node (node (node (lf 1204359) (lf 117659287601196) (lf 1204359) (lf 1204359)) (lf 29140078338053) (lf 1925327) (lf 3424517)) (node (node (lf 5435957257) (lf 17047249022) (lf 5435957257) (lf 5435957257)) (lf 26941055131661) (lf 123709622509721) (lf 3506485)) (node (lf 100615582834835) (lf 169328347856932) (lf 6644342821) (lf 3359079)) (node (lf 6375612447) (lf 140200686117047) (lf 15638077617) (lf 1835143))) (node (node (node (lf 11074117765) (lf 136351522422836) (lf 11074117765) (lf 11074117765)) (lf 30239724216359) (lf 15906480325) (lf 3326223)) (node (node (lf 84672462880915) (lf 136353669906516) (lf 84672462880915) (lf 84672462880915)) (lf 3288719399) (lf 1810525) (lf 3408193)) (node (lf 84122774184073) (lf 34638576115739) (lf 860263) (lf 3424627)) (node (lf 35736342749213) (lf 1441187619047604256) (lf 2039991) (lf 10201194520))) (node (node (node (lf 1677795333) (lf 13087752250) (lf 1677795333) (lf 1677795333)) (lf 22542605918217) (lf 1008921229322190992) (lf 3391773)) (node (lf 46732801187861) (lf 26941189365801) (lf 69825364451415) (lf 3440973)) (node (lf 32437539397651) (lf 1532061) (lf 7449960547) (lf 3408255)) (node (lf 123705863938193) (lf 1613893) (lf 8523833403) (lf 10469629980))) (node (node (node (lf 918828892453707908) (lf 126456722931776) (lf 918828892453707908) (lf 918828892453707908)) (lf 1044928033423917192) (lf 120960776315076) (lf 3457321)) (node (lf 117110136283269) (lf 106114751733905) (lf 123710025179297) (lf 3490139)) (node (lf 51129505521685) (lf 35738356211743) (lf 69826438291503) (lf 12214255623)) (node (lf 11476967587) (lf 4765294601) (lf 140203773386943) (lf 13892911144)))) (node (node (node (node (lf 1597603) (lf 139649520484396) (lf 1597603) (lf 1597603)) (lf 95119098552483) (lf 1053962173398220994) (lf 3514795)) (node (node (lf 82209907429036952849055752) (lf 14362992726) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 26941055082509) (lf 136903762026649) (lf 3424567)) (node (lf 118209782161559) (lf 169328347742228) (lf 1603340847549022244) (lf 3539303)) (node (lf 6375858207) (lf 105015911309471) (lf 130857454665904) (lf 16644104312))) (node (node (node (lf 1105927) (lf 12214362166) (lf 1105927) (lf 1105927)) (lf 56628540203047) (lf 647239) (lf 3227927)) (node (node (lf 46730922074131) (lf 136353804124246) (lf 46730922074131) (lf 46730922074131)) (lf 7449468971) (lf 15101305051) (lf 3227975)) (node (lf 119307280507017) (lf 11585104751532957909018) (lf 7047274537) (lf 3375481)) (node (lf 35736342732817) (lf 11806492703664705503264) (lf 1892567) (lf 15033630744))) (node (node (node (lf 2751602697) (lf 117660227125306) (lf 2751602697) (lf 2751602697)) (lf 10920940888539839889416) (lf 6107619411) (lf 3178785)) (node (lf 99516071190675) (lf 26941055115281) (lf 12913288357382577569822) (lf 3391829)) (node (lf 102815008792731) (lf 1581213) (lf 16040943787) (lf 3244417)) (node (lf 123708011454617) (lf 696389) (lf 2089087) (lf 15033663516))) (node (node (node (lf 1302673) (lf 1695939) (lf 1302673) (lf 1302673)) (lf 32438747504683) (lf 990910679573102740) (lf 3244331)) (node (lf 30238247673875) (lf 7084346957107568115856) (lf 1013431976714764496) (lf 3211615)) (node (lf 10478164982626875818004) (lf 34638576148527) (lf 17114718443) (lf 12885426183)) (node (lf 24741763391523) (lf 1477237857751449608) (lf 211114890608704) (lf 126455112319016)))) (node (node (node (node (lf 2483200005) (lf 12080144436) (lf 2483200005) (lf 2483200005)) (lf 99517145063557) (lf 7315529805) (lf 3178761)) (node (node (lf 7674638256168252833928) (lf 15436734566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11068262641749675245580) (lf 1794139) (lf 3359035)) (node (lf 1253401) (lf 1396149973036711974) (lf 61029808365607) (lf 3244399)) (node (lf 14966595743) (lf 140200551833775) (lf 1007667) (lf 92369177608216))) (node (node (node (lf 581639) (lf 116560447045686) (lf 581639) (lf 581639)) (lf 127004935774371) (lf 1695943) (lf 3408153)) (node (node (lf 15944596496389) (lf 17047486590) (lf 15944596496389) (lf 15944596496389)) (lf 11879702695) (lf 15101305045) (lf 3424585)) (node (lf 720660063086346376) (lf 12819325083) (lf 8121032745) (lf 3473785)) (node (lf 88521357631641) (lf 12953460897) (lf 206716776947816) (lf 92369446043676))) (node (node (node (lf 92919001325701) (lf 139650460008506) (lf 92919001325701) (lf 92919001325701)) (lf 92919941079177) (lf 1531274456545771588) (lf 3211559)) (node (lf 86321931657349) (lf 11879702701) (lf 123710025195679) (lf 3539285)) (node (lf 837756402579759250) (lf 1417373) (lf 7315497005) (lf 10469212167)) (node (lf 1335331) (lf 46734412128261) (lf 69827243663455) (lf 94569274638376))) (node (node (node (lf 1433735) (lf 14362894422) (lf 1433735) (lf 1433735)) (lf 102815948431523) (lf 1540282755446358038) (lf 3522861)) (node (lf 47832447000599) (lf 3557187603) (lf 1013430876934635680) (lf 3342687)) (node (lf 10537361557) (lf 69823216705567) (lf 17114718383) (lf 1695751)) (node (lf 3020202019) (lf 876611) (lf 3227907) (lf 100067101294636))))) (node (node (node (node (node (lf 1204357) (lf 11543371820) (lf 1204357) (lf 1204357)) (lf 29139809902597) (lf 1794253) (lf 3350935)) (node (node (lf 1140957193) (lf 16643981379) (lf 1140957193) (lf 1140957193)) (lf 1053944579064430763) (lf 123709622509781) (lf 3391797)) (node (lf 84023517438318590189256710) (lf 3959840787) (lf 6913024035) (lf 3457381)) (node (lf 2214846491) (lf 106115691405471) (lf 15906709713) (lf 14362001415))) (node (node (node (lf 11074084997) (lf 117659824472116) (lf 11074084997) (lf 11074084997)) (lf 810742502202318980) (lf 14027432133) (lf 3244303)) (node (node (lf 3422740499) (lf 117661971955796) (lf 3422740499) (lf 3422740499)) (lf 11611185293) (lf 14967087323) (lf 3522875)) (node (lf 1261025489527685128) (lf 12819292311) (lf 1071984270166769830) (lf 3482023)) (node (lf 14966841503) (lf 1581121) (lf 2089209) (lf 105563317338136))) (node (node (node (lf 1122313) (lf 139650191573046) (lf 1122313) (lf 1122313)) (lf 8486322024707295297670) (lf 1513254010252525584) (lf 3195163)) (node (lf 46732801155093) (lf 16040583343) (lf 14832803997) (lf 3260747)) (node (lf 972865490711117960) (lf 1532085) (lf 1925227) (lf 3416479)) (node (lf 88521223381137) (lf 811075) (lf 16712007896) (lf 105563585773596))) (node (node (node (lf 42333143965709) (lf 116561118134336) (lf 42333143965709) (lf 42333143965709)) (lf 792726454291169416) (lf 121510599237829) (lf 3375401)) (node (lf 117110136316053) (lf 11879686313) (lf 9371950412022486253726) (lf 3490135)) (node (lf 51129505521691) (lf 35738356244511) (lf 1941677) (lf 11543830572)) (node (lf 6644097059) (lf 98531217821735768159698950) (lf 14093889002892771967038) (lf 11274838056)))) (node (node (node (node (lf 1335431) (lf 15033794604) (lf 1335431) (lf 1335431)) (lf 3557138469) (lf 1794243) (lf 3449251)) (node (node (lf 3288604689) (lf 14227767375) (lf 3288604689) (lf 3288604689)) (lf 59926672416811) (lf 136903762043033) (lf 3522869)) (node (lf 118207768879251) (lf 169328347856916) (lf 1603340847951921220) (lf 3408231)) (node (lf 2080595991) (lf 140200686117039) (lf 130857723298000) (lf 15435874311))) (node (node (node (lf 11074183301) (lf 139650057355316) (lf 11074183301) (lf 11074183301)) (lf 56628540153895) (lf 14832738445) (lf 3440913)) (node (node (lf 1220629) (lf 139652204838996) (lf 1220629) (lf 1220629)) (lf 4228259887) (lf 51133398294557) (lf 3440961)) (node (lf 119307280507029) (lf 67624193450011) (lf 7047274537) (lf 3506547)) (node (lf 35736342749209) (lf 1441222253865320496) (lf 2089191) (lf 13892780056))) (node (node (node (lf 2751537157) (lf 12482895930) (lf 2751537157) (lf 2751537157)) (lf 26940786663433) (lf 5839167571) (lf 3440925)) (node (lf 46732801122309) (lf 35737416622125) (lf 52232909938719) (lf 3178833)) (node (lf 50031738724379) (lf 12953493677) (lf 7449960491) (lf 3441023)) (node (lf 123708011454621) (lf 5704884293) (lf 8255135803) (lf 13892812828))) (node (node (node (lf 385055) (lf 136352327729216) (lf 385055) (lf 385055)) (lf 1044931881915957384) (lf 120960776315028) (lf 3506473)) (node (lf 6641530511650192507012) (lf 12953460905) (lf 123709890961617) (lf 3178845)) (node (lf 51129505521677) (lf 69823350956087) (lf 13503516619794991923246) (lf 12214919222)) (node (lf 11476983971) (lf 7046995977) (lf 140203706269886) (lf 116559507521576)))) (node (node (node (node (lf 873787397950718084) (lf 100067638165556) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517145063587) (lf 1679437) (lf 3522821)) (node (node (lf 10805715081) (lf 1835087) (lf 10805715081) (lf 10805715081)) (lf 59926672416805) (lf 136904298930329) (lf 3473719)) (node (lf 6715326495144419672198) (lf 12148056213) (lf 1603340847951675428) (lf 3244397)) (node (lf 10805829787) (lf 140200551866551) (lf 129757943038128) (lf 17046683655))) (node (node (node (lf 73735) (lf 13087719478) (lf 73735) (lf 73735)) (lf 88858040197222780681601030) (lf 778319) (lf 3277079)) (node (node (lf 29139004465171) (lf 139652339056726) (lf 29139004465171) (lf 29139004465171)) (lf 4228243495) (lf 14832853205) (lf 3342663)) (node (lf 88520954912905) (lf 11585104751532957843482) (lf 991337) (lf 3408249)) (node (lf 35736342700049) (lf 1441222253865205792) (lf 1892535) (lf 126454038577176))) (node (node (node (lf 2751668233) (lf 15033909306) (lf 2751668233) (lf 2751668233)) (lf 10920940892388331929608) (lf 5839151123) (lf 3244321)) (node (lf 117108257235091) (lf 35737416605713) (lf 105785658223678075989245982) (lf 3424597)) (node (lf 102814874558611) (lf 12148121757) (lf 130857723322538) (lf 3342721)) (node (lf 123708011454609) (lf 5704818693) (lf 70927023824991) (lf 126454307012636))) (node (node (node (lf 1433745) (lf 14227767363) (lf 1433745) (lf 1433745)) (lf 32438613270563) (lf 1761367) (lf 3309867)) (node (lf 47830433718291) (lf 3691421747) (lf 1013431976714764448) (lf 3244383)) (node (lf 10478164980977407000588) (lf 34638576148511) (lf 16040943791) (lf 12886007872)) (node (lf 29139809902627) (lf 1477237857751433224) (lf 211114890559552) (lf 136350717116456)))) (node (node (node (node (lf 4630683653) (lf 13087703092) (lf 4630683653) (lf 4630683653)) (lf 99517413499013) (lf 6241755205) (lf 3211529)) (node (node (lf 1204243) (lf 16643981391) (lf 1204243) (lf 1204243)) (lf 11068532859376786292772) (lf 6376104027) (lf 3391803)) (node (lf 13745439023113) (lf 1396149973036711958) (lf 13208364209916567371846) (lf 3260783)) (node (lf 10671579287) (lf 140200551833759) (lf 811091) (lf 94568200896536))) (node (node (node (lf 1122439) (lf 117659958689846) (lf 1122439) (lf 1122439)) (lf 100617059377319) (lf 1827023) (lf 3424537)) (node (node (lf 29139004497941) (lf 136354877866086) (lf 29139004497941) (lf 29139004497941)) (lf 12819243183) (lf 123709890928797) (lf 3457353)) (node (lf 7969714099905612644488) (lf 104466155389082) (lf 16712016103) (lf 3506553)) (node (lf 123705863954589) (lf 106115624206496) (lf 206716776947816) (lf 94568469331996))) (node (node (node (lf 92919001391241) (lf 12885450816) (lf 92919001391241) (lf 92919001391241)) (lf 128104447402149) (lf 1531274456545771540) (lf 3227943)) (node (lf 99516339658901) (lf 106114751783081) (lf 140202833862871) (lf 3359063)) (node (lf 981886983952629915) (lf 864793395117523100) (lf 1639370194860736556) (lf 10470088732)) (node (lf 2617548835) (lf 5704818693) (lf 69826438225983) (lf 98967321215016))) (node (node (node (lf 1433759) (lf 1835075) (lf 1433759) (lf 1433759)) (lf 129204361715875) (lf 1540278906820018198) (lf 3178801)) (node (lf 30238650327059) (lf 3959873587) (lf 843875) (lf 3514795)) (node (lf 10805813397) (lf 69823216672815) (lf 9372022478413690945710) (lf 1105999)) (node (lf 3557072931) (lf 876635) (lf 3252619) (lf 102266124582956))))) (node (node (node (node (node (lf 1335429) (lf 13892943916) (lf 1335429) (lf 1335429)) (lf 3557105701) (lf 1925325) (lf 3391749)) (node (node (lf 2214731785) (lf 16644595832) (lf 2214731785) (lf 2214731785)) (lf 1417261) (lf 119311441764505) (lf 3424565)) (node (lf 84023517546408279781031942) (lf 1482805) (lf 7181459491) (lf 3506533)) (node (lf 2214846487) (lf 106115691372719) (lf 15906709681) (lf 14362402902))) (node (node (node (lf 13221568645) (lf 15033860148) (lf 13221568645) (lf 13221568645)) (lf 1368103) (lf 14832771277) (lf 3260687)) (node (node (lf 10134659219) (lf 15034122324) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 14967070875) (lf 3350935)) (node (lf 1261025489527668744) (lf 104465886920854) (lf 1908841) (lf 3359091)) (node (lf 1318945) (lf 70922862583841) (lf 2040039) (lf 10201096216))) (node (node (node (lf 1140924421) (lf 105565599039546) (lf 1140924421) (lf 1140924421)) (lf 1384489) (lf 15101206733) (lf 3244315)) (node (lf 29139004465157) (lf 8781505959783715651750) (lf 14832738461) (lf 3293515)) (node (lf 1269787) (lf 12550774941) (lf 7449976939) (lf 3359103)) (node (lf 106113677893785) (lf 1614019) (lf 8523833451) (lf 10469531676))) (node (node (node (lf 24740957888517) (lf 117660629778496) (lf 24740957888517) (lf 24740957888517)) (lf 1044931881915957412) (lf 121510599237781) (lf 3408169)) (node (lf 99516339626117) (lf 12953460909) (lf 123710025212121) (lf 3539287)) (node (lf 51129237069845) (lf 69823350956091) (lf 1957999) (lf 12080021511)) (node (lf 87650737709102135901454371) (lf 963883583311200390) (lf 14093884496544365527102) (lf 13087604776)))) (node (node (node (node (lf 1335443) (lf 126455380754476) (lf 1335443) (lf 1335443)) (lf 3020201989) (lf 1925315) (lf 3482023)) (node (node (lf 5436088337) (lf 14228774996) (lf 5436088337) (lf 5436088337)) (lf 59926403964965) (lf 136904298930389) (lf 3359031)) (node (lf 100615985504407) (lf 1387137825643986964) (lf 1603340847951921188) (lf 3457383)) (node (lf 4228112407) (lf 140200686117023) (lf 130857723297968) (lf 15436144742))) (node (node (node (lf 13221666949) (lf 102266795671606) (lf 13221666949) (lf 13221666949)) (lf 30239724199971) (lf 1695823) (lf 3178773)) (node (node (lf 15944596496403) (lf 15034138710) (lf 15944596496403) (lf 15944596496403)) (lf 7449485359) (lf 51132995575837) (lf 3522881)) (node (lf 88520954929289) (lf 11584834533905444192282) (lf 8121032807) (lf 3539315)) (node (lf 18143888220177) (lf 1441222253865320480) (lf 2089175) (lf 116558433779736))) (node (node (node (lf 22541666230281) (lf 13893058618) (lf 22541666230281) (lf 22541666230281)) (lf 26940786647049) (lf 6107603027) (lf 3490077)) (node (lf 83418980732527781374738436) (lf 35737416622121) (lf 69825364418591) (lf 3211601)) (node (lf 10404368998033204142098) (lf 1581237) (lf 16040960235) (lf 3539327)) (node (lf 106113677861009) (lf 630853) (lf 1941725) (lf 116558702215196))) (node (node (node (lf 9961593105864873607174) (lf 139650862661696) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1044931881915941000) (lf 118761551593620) (lf 3522857)) (node (lf 7822230220957683957892) (lf 11879653521) (lf 123709890961569) (lf 3195229)) (node (lf 51129237020685) (lf 69823350956079) (lf 13503584176538449985582) (lf 12482723847)) (node (lf 93469629776035) (lf 1477237857751449668) (lf 70927023808577) (lf 117659019165736)))) (node (node (node (node (lf 872488965) (lf 102266661453876) (lf 872488965) (lf 872488965)) (lf 99517413499043) (lf 5436448837) (lf 3547567)) (node (node (lf 11879456905) (lf 1835215) (lf 11879456905) (lf 11879456905)) (lf 59926672416781) (lf 1117015867454570708) (lf 3506487)) (node (lf 7895918115861830975622) (lf 12148048020) (lf 1892455) (lf 3309933)) (node (lf 10805829783) (lf 140200551866543) (lf 1007715) (lf 17046757502))) (node (node (node (lf 188423) (lf 12214460470) (lf 188423) (lf 188423)) (lf 88859811084653856798556166) (lf 909391) (lf 3326231)) (node (node (lf 46731190509587) (lf 15436873830) (lf 46731190509587) (lf 46731190509587)) (lf 7449468967) (lf 14832853149) (lf 3375433)) (node (lf 119307280490633) (lf 11585104749883086422042) (lf 8121032745) (lf 3424633)) (node (lf 10625473221738958618640) (lf 12953575601) (lf 1761463) (lf 136349643374616))) (node (node (node (lf 79790579942186610048679940) (lf 126456320278586) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 10920940892388331913224) (lf 1744981) (lf 3277089)) (node (lf 99516339626131) (lf 35737416572945) (lf 123710025195735) (lf 3473749)) (node (lf 120409073885339) (lf 1482925) (lf 1941613) (lf 10200743943)) (node (lf 7084274890716363292816) (lf 565253) (lf 70927023726687) (lf 136349911810076))) (node (node (node (lf 1695889) (lf 14228676692) (lf 1695889) (lf 1695889)) (lf 58827831877675) (lf 52232641372183) (lf 3440941)) (node (lf 30238650343447) (lf 3959857203) (lf 1013431976714698912) (lf 3277151)) (node (lf 10478164982626875768844) (lf 69823216705591) (lf 17114718439) (lf 1105987)) (node (lf 2751766563) (lf 630851) (lf 3162371) (lf 139649252048936)))) (node (node (node (node (lf 4630814725) (lf 12080242740) (lf 4630814725) (lf 4630814725)) (lf 810742502202319010) (lf 7315497029) (lf 3227913)) (node (node (lf 1543675923) (lf 16644694136) (lf 1543675923) (lf 1543675923)) (lf 11068532857727317475340) (lf 8255168603) (lf 3440955)) (node (lf 18143619751945) (lf 1396146124410372118) (lf 13208364209916567371814) (lf 3285391)) (node (lf 12819095707) (lf 7084410014100092207262) (lf 811059) (lf 98966247473176))) (node (node (node (lf 1237127) (lf 15033876534) (lf 1237127) (lf 1237127)) (lf 127005875314855) (lf 1958095) (lf 3473689)) (node (node (lf 46731190542357) (lf 139653412798566) (lf 46731190542357) (lf 46731190542357)) (lf 11745452199) (lf 15101305037) (lf 3490121)) (node (lf 972865490711134356) (lf 12953542829) (lf 15638257833) (lf 3539321)) (node (lf 106113677910169) (lf 565315) (lf 25233981561) (lf 98966515908636))) (node (node (node (lf 684626317392527492) (lf 13087801408) (lf 684626317392527492) (lf 684626317392527492)) (lf 97318121824393) (lf 1531270608053633044) (lf 3260711)) (node (lf 117108525703317) (lf 11879702697) (lf 123710025162911) (lf 3408215)) (node (lf 1286173) (lf 1564735) (lf 1941739) (lf 11274616839)) (node (lf 2885984291) (lf 112163408068740) (lf 14093889002893577404510) (lf 100066832859176))) (node (node (node (lf 1695903) (lf 1835203) (lf 1695903) (lf 1695903)) (lf 129205167022243) (lf 1540282755446259734) (lf 3244337)) (node (lf 47832446984211) (lf 3691405347) (lf 876643) (lf 3375461)) (node (lf 10537312397) (lf 69823216672799) (lf 16040960233) (lf 1695879)) (node (lf 29140078370853) (lf 12175328519692063703106) (lf 3285391) (lf 105564659515436))))))
set_option maxRecDepth 524288 in
private def p1862849 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x99251ec5670a3d28ee1e983ee94731cec46e85148d4b1ac4352469b8e921a6a15ec099057928de2cf850e928f14ec2e049018e922402174c2e905b6020a2fdc14f000217ec32346c187fe15b436087430e311a0639b87328caf1a0438f86568da701745098145085a00a4035468d8b821cfc39a86b10e8a1a343698947061928d6077813a946715ec2c84a318226120a3b8c84f0ee128be103879a945b133c2658916945715dc2c74a2980de18843a08652944f01d403983a28223044426f8482944b10f421c84f88c4f1c7c313447788ee1482511c2f5138115862b985610b21288617a8537143f081c4f14a1d91e616fa498c44d126216fa50dc66b04a111662ce84590a212866226845c942f0e241c38082942b0bd447f49458a7614bc3f9439d85d625121cdc39b073a020a509c05d0135284621f84390b25283e226847c941b0bb41de47718ee2020a2fbc7410bee0002505c2ab0635187e398861e926324c422d4a098ac6174209ac095004604d402f4a07861a241c22e4a058b7e1cd43a286d30196251c4df45538aa61642364c6c907fd280e27e852d137a27642874a018b4e22fa4ffc12713fb1a1418649fb85ea0c7a4fcc4b5095123a647485be93ef031409349f5889a0f4c22f89510a19140e281850511a527ce1b082fd075623b44f549f18b3211724f7c0f701e623824f6c20712b524be1e9892e928f168422e466b928e19aa4f5c0fb063927a61f185208c7b1ce431e46438a7e24fa30bc6170c85188e311806e93cf1a1409349e591be0c424f1c9b90b8125964b2866a8c1f183c335468f91e6170230cc68f0a5218644f0c7330b81277e15c82848e0311342e0893108b919a639c86688c131c04304893882bb067c0ae46c38d860ffa4eec1b1075d276e2ac88d28e031b4c38089d49213242436949d99286199a4ebc9cf0f7124be27e850c8e4f13f4226845f125e1b443a4872693ab14442ce845e93a7111c27d49d187a623e24e7c4951175273602a81269397031422f49c98a5e17024dfc9bf0b7d271e09782648d8b26fc2e145ff87fe17fc36249c58b86048439e86418dfa1902472c8e50c79270e17b88fe9207070448149c1845a0c6a4dfc8cf061926f6296822d04a123be17a88ee937708b429982529373233c18549b7896a11c236ec0c5062508963a486dc843f087c00382248c5f073c17583bc819f000406785f70e8218ba4dac5350b8126ce2f785be935f15cc4d749b1834e0eba4d7c55f0b190bc617882e1010526b622484f893570bdc18549a989fa143a4d3c31d063603fc119823111c126963a185f89347067c0ad45478a8e152c28649a187e2022c1f7499f818a2676186899b8b42117a4ccc5cb0661265e2cd85e2932b165c2cd85111327237c18549918a76170a4c7c20710551b5639c86d4931b0ddc18e415582aa02aa4c5c6c107fd193e04483b48c27184c32749618c121b4c22f439992c216fa1cbc3970732020a4c4c37710dd261e1098264930b037c4c1c4c508d90e162f688a287070e0c1c249818a8217124bfc23d07220c9a33bc2a10cee1b521c7c38d071e020a4bec26d03d209ba4bdc90708bd25e6483831092ef16f4467895a92eb155c2e8464b8e8a192a4b9c3b5126a0c4a4b8c55712df12ac2e8493f85ca24fa4b6c4f309f6066c0eb496b885610a42e84969892a17124b3c5650ba11c1638285bd12cb183c39d496386c20eaa4b0c8e70769257e1b0885492bb1abc1da495b85ea0c3a4acc4fd0a5214424abc1d3092a050a4aac30f12a7237c2884385870a020a4a8c7050e4a1b5a4a5c23d1295253e11c8326857b0af40cc8082929b0b7c041494b870e0c9a4a4c2dd047a09b24a3c60f0d11194630b86508cf31c9433c48d191a21c024a2c2dd0105250e3a287009283074c09e48f9889a117a357c6af11f216f249fc5650b2919163a18644927b036405546778e7219da49dc2e505da1ffa49cc7350b8124de1d58309126b233435546718e8619c2499c45f1263235c39a487790ee0052497c44d0b4524b63c1888f010524ae15085130cee1c0e39c87029097212c3b880149253113423049278976209a492c2ed04d9248e17685929243219c1a788248cbf1c7c32f491f91d6199248ec3770bc5246e09089198d1e1d2431c491780de0ffc31187430d8124561d788ed0639244e2478911897611b2477c36d11de0eb23a3c6a907591a6630b86988e6f1d243a3419d8e721cda08ac70b0e6502a60ce80a90229243e16881b107691a4e39c86928dc31d3439c86e0921b185c346490b8b0213da342c68512131d1431d49078db21a2a482c0d508d9240e0e8808292031c9c2d146b585da06fc1de462b8d6a181603786050c5523fe0ff830a91fb083418548fb8d1a170447cc6170e7d23de103830a8db3184c36c48f585ee0c32479c8eb0e6523c60f882668e171d2438548ef863623b635488eb8e921a3a474c3af11cf1cdc472c7390d59238e0bb817300ce052c0a488e1800201bc2fc87430c4517f600085fb8bfa17ea46fc68911bb1c9438248db85ea0c3246cc6170d5d235e3a286d291ab01cc03a839e91a700041ff85fb0e621b0a343c4bb0ba11836306868691a31d1439a48cf8e6a23363a286849197032c18648c980de0b6431087410cf9231e29f823f04d9231642888c387a6116a207c40f0029) (q (ReplayFast.packedGroup 6 0x3140ff89c3077a1a0c345868911d6190436c86790b5e22cc22680fb14ce09344e5845d024212b40d7860505920a6c2a4841f0d9112863db886d05fa1284460835110220d3c41589c30d0623ac4f5887f8b5e22ca250c7b70b960d44408834f1056270c34188eb0d361cdc2f184a10bc12076004898a861320d440e887f06120ddc53083770ba2155c17e80c514aa1a0c345868911d6190436c867914960d4452e81ff14da29ac126c0fb14ce0c7c091824d0541079e13a850503cd29b61a985a50fb129ae2d285a91169299e22680fb08ba05b40904a5d8b4a204a184ca6706122974530c5a51159297617e8a5514ba1a0a372c2d300c60a82184c2fd0b961b941a8880903fe0c24348874b13d6178c45284c9114e122427a4309919a0c241a980bd0f9d1b962e582fd06a2295434188eb0d361cdc4e085e30bc22984250c739045615bc07b82fd138227ac2e58999066609dc27286e509421bdc2684a69900e158c52dc00914b5299e43280c50e9203ec2d48866910f114422e487f910e0d3c411835310fe1efa532c0130022002438e488790ca20641ac8886948f004c00880090e3d20763d2834f103a0ddc2d287b8903b1e7c1a8879d05fa207447f4835906a22ac3db885906c2291c06288f5119a1aac4ee8a5714bf1f5c1ad8810948f20d43db88ab1056297c1ac8a4694c709d41984a5f906a217e1ab882a906b20d417a885f10a21e8c4b387fd14aa0b4446686ab075a0db42d2885a90bf0bd41b0885f14be298c52a88ff1011298e1b08683119a23ac35589c114ae29862d3880e94bf1e7452b86ab14a7233447f485f85ea217c1ad8a5314aa1f3c52cc0bd06192956062830c94a70d8434188cd11d61aac4e089dd10e7169c3ea485f86c20bd43d7835b0f32032c186881d903a1a0a41ac83506b620d4529883510be295233ac0010cea09e242fc361106a0d5c41187bf017e06c442f89dc906b296441a87c310a221cc3d14835906a297c3de88731011297e1b082fd14ae1aa452ec8eb138227ac43d4a5b8022004c3744a5986b21fe440b82d105fa0d841d685a70d5220a447589c094af0b441d64a5586ae1e7a529c357102d294600980111095293e00980110df129362d388a88e63004c39846018f360bf41b089dd0d5223ac4f587ef09121fc2100c0c900ce0f5402682010c01292e2d2886e8f530dcc3d44a49869e209a523c8730fad280609080fb115d26a640a834f1061262e00980110e5124861a787fe91cb09cc470488b840626a2443c88710da0d3c4154887910621fc3df834f0f89220e423834f102d21fe05f887f01f6220c31c80550245220e07d82fd11d615bc18f822d0b4a280243fc5a9124118ae219862b07c921ee2d385a9116121ce05f81b110e60d843fe82d110ef01541da88e5024d21ce1d7885f8d5a18f44e648358f3a1e8c16882fd06c20eb4354881d91d62704401c5a70f691f9e1a788648f93080c12b47a985fa08ac18d47838a6e1fc23bfc7e90fca23823bcc87d112a1e24470475d89b212a213dc27b042608e40f7410981aa042c084813b12fe0174041474985ea1d041868745919a1a423a1c4830b660fa204dc2f905f617f202cc05901350426084815901551d0617a831c8e730bd418d473180221cb2397c3c708e100563c580148e571d6439547298f261ca2392c76d0e491c7e3ba871e8e3b1da438e472d8f0621da387c7870e1d1bf63c786fc8df31d7437c46ef8f2e1bba375c7610dd51ba63b286e888271dfc20943c988760f221f4c43b07d11a9e3bf86a687cb10cc1e083e488271de420940138026104a004c009082500460088412802b21fc00a472b8f520052394c88700291c9641a80148e3f217c00a471d903a0052387c87b00291bf644180148df31f2400a46ef91160052375c7e700291ba640180148d4f21cc00a440d881a0052201c40300290f1e1e380148c071a9c30146638d4e198a1ffc6f907fd01be37c806e80031be400046e58e3e1c7232ec7310cb918ce39886328d671cc435946cb8e86262a2fcc7430bf11ac63a186ee8c2b1d0430a40218d620082337c6b10cdd19ee358867a8c531ce4314460b8e72182a35dc7390d7518963a286248c031d14300469d8e8a1a72310c6fd0c41181e37e86068d8f1bf437246bf8dfa1afa35ec7250e1d196639286bc89471d2425141e78e92079a2d1c72d0b4518b639785a28c531cac2d146258e52168a251c6e90945188637584a288471b2c21143ff8d8e0ffa0f3c65903cd024e316809280df18a403746158c4201ba308c62500dd008630a80208c17182c01046078c220082300c6070041000630080008c07180c00049ef806e27ba360c4370d81140e1e28502931b14a44d4456f85fa263211ac0390469040e01b8102846f00e411b456d886e15ba272c4370ad9135621a84d489a310d426844d3886a134a02bc03500ad0f9601d83e4888b10c42224107806e041a082c0370209018601e806080bf00f402f444b8872112a08bc03f022d046601f811884870104121424180820902122c04104890f7e1e383de89c710f427243e7887a138a1e4c3c907cd15f621f857c87d30f241f44135807a04d2054c03f0151291627e851e9487113407d847a8c4f189c03749a58002269431846378c6e1a9c3914a4185f60be410285fc8bf317e40004a3f80b2) (ReplayFast.packedGroup 6 0x267a54bc207152e167c2ce897b061d2a5e1038a9695eb12f406f846c95e708b44e0852315e31af434a4aef88d611b4576c02f07bd274e25c89d28093012405d812695d7166c2f04ae988a6115446944cd88fa11fc22a85fd099909fe13f81ee899b1b0c266861081f303e407a88e095cf0bfc18085f895cb080c50147118a661c442cf859d13822b8423c4711845a148438987110d321b1c4e085a108f12b8e05f81b113992b863638696835305240d481728e33114422f46718d02178a0c2c365030a0eba073c6710e32139206bc0e701ae1cb256fc3030a02189256ec30508a218920c2c18506652b6e15786c095b313fc2864ad78ad214721bac2fd01ee0dd256ac6c30a0217f2569c2cf06de0eb2568c6710c452b3e1bb85e087ff0ffc38b4acd85ae06d41da4ac58fa60d544064aa387860efc22d4a898a022b12126ca89156a245a08fc24d023e1f8456687ed0f362a8c3ee82f7018a26fa551c34f0fc62b3c55189b2959f1fdc29485ad0fe52b363f6879b0b862a8e39f88d9121a2a8c3f1834f155a1f72551caad0fba2b345338aa2959b1fdc1ac87bb13ba0d842d887de957b089423e48e7836a1842398c8e713650dd61ba831c823f093408f88510a6e1ebc2e1873f11b22434398882305ee270c1868809017a243e1ad87ce8e630d3c1ab835910ca202448787ce82db223c398411f849a047c29b87a302da16f439f88d9121a2af43cf82f713860c343ce80cb06b61e6255ec34f06ae1e9455d879c82db1ee429b85c30e7e24340b6879f05ee28bc185416d869e0d5c1ac85d10f4a1e743cc8557040605b4445c73f0b7905b616888d90cf60ed4150816902da16bc38087b0823f093408f85370b86222c39f8817121a081c36e488b869e0d5c1ac88470ffa1f0c0f9c2d10362257208fc11f0b7e1cfc46c888b018a02fc55e81f30f7d2b262b18a46911716fc39f890d11b22b2455681f30f7e299c40c835111161fe2564c5bf0e7e23641a78357157a299c44587fe809f013c0d78126911716fc39a88d712862b2a08fcac90a6e030c05980bf018a170c39f873511b219bc4a1888b0ece206c40f87bf06a60d6c40c87f91562295c1688365023d222e44585d0959314dc56485d10b861cfc4868aad0e6a250c46b856515961fe2564c5370ba20d5c1a785c30e7e1cd446c88d712862b243ff8acb84060c22564c357111606c44ee83b506c20b443fd8ac78b62204a445c55706b20d5c3ec85ad111507ce1a9835b10322aec3fc411f92ba06d408f862304ae07cc2fc4ac583ee143a561c2f905f608142fe8a8295830bdc1994abf883a17fa12ac2510032095255ecab715722aee1b38a56806b00dc01a812495730d3c1ac87c48833106420b8462956f0d5c378c3590f79107622e841d08bd17fe2ff86f109611bb624e86150c4e1bb437b84d1089a23e422e841d0961128e227814d095a12742514ab587860efc22f4ab3835a0d941d74ab1859e0d8c1d64aaf835a0644090449d889e127422e4aad818a23d2554c44d08a226964d281069533172c0c88a98954f06240c585e2837328a40dc45df886e10d42ef4aa5860607dc2808459120118061ee85f8849b09343f087ed0fea16ac5528aa90fbe0d843cd85cb155a2a8c30089dd0d521cdc2f184c9154d21de3f58876955b1f7c1b0879b0fba03143a480fb155716a43f74aa58fc216ac3ef87e3069e2a94554c5a50fed2a962e583770fda0bf43cd87dd018a0c343a486830e6e178c2648aa5154f13d43f84aa58fe203ec24487ee95470d643dd4aa192ea1432549c3670bc526a61e9845e90ef002400980110dd5093612689a910b2210c43b8a93153716c44604a9390560bdc3db88ab018a2a6c18688cd0d562a4c436836705a2277452f4a9f86b61f5a54dc82b05ee1edc45580c5061a23343558a9b10da2a761b383ac95371edc4558a93818a0bdc1868351102207fc5494a9986f6178a43bc7b711560d3c1ab835910da204443b87d69523051c26484a8935309344d48a8f8b5620ea398c0090e61299e1b389dc9353093453389a9151e2a4254bc5110e121c1c48686d9061e16844e54a938d161a2446e86d9018a0c22548ca93018a2a540ff8a910db92a562d587fa948f218c5234a93818a0d4442382f7040e2a4452a4a8791ea0d9c5434a8f818a2a3c16889670ffa081c47a8a918d161a2436c88dd0611293e0048a4e951f081c36e868900aa14e43078256951b1694545c5ab10892a2601b8035024519ae3358256950f24d41d74a858d7a1a22541c36f06e218424d4c24d13522a062d5881494ef13f4296850e935329dc2d589a894ff0fc42888a7d92861ae253dc6d711ba144253bca670b5629da53cc7090a2129a62b28a6894ef0d5c1ac87fb0f8221de16881b1017e21da532c82114c9222e3de888b0fa929d6101850e94e7029c08b4a7183621f4a537c83900260024008872494db089431c4a6b8406202a533c5ab0f4129461e9851094970d5c3ce498b845a14b441a4883845a20d627e8520861314e41e989d4849b20d4184884710b221443d1835111061ff417a80c503fe0c3c341868b0d1223ac32086d90cf20d443fe83530f8609342e844a180122942126c557049a16a44294309906a0bf4184886d110a22ac3db8791113a12841af837706ea0dcc460835110220d3c1a9882b0fae))) (q (ReplayFast.packedGroup 6 0x16945d285a517422c4c017846b097622ea589c5a517422e743fb8b130f7211bc01385a50b4e22fc54685a9116a14ac3718227173a1fdc5d3854104d52c4e00285a90b56038c02d8b130c3b187408c4b9d8b4a2ea441685a7117e13f45d085a9116a2a34116852d040e2e745cf87b901c611bc1e585110dfe0f8c385883497532e9c5d080eb062d2e9e2d28ba1006200b42378ba5891e22ea5d0c5a5174222ea5d1c361075d2e762498b9c9743123c25d85d108d610ac1ef4b9f8b4a169c45f85a9116a2e5c5464b9d8f722e5e1168b969737014c02688e097330f5c1088510972f14cc37149fd93fa04825cac8a3002600443774b1589fa14ac2874a3f844a1c2c58a847c8433086451f43c980860f2204bc09700be09aa41ac52b10692e4e1ef847093d314ac27e89e897232e2c3d74b8f879e0f5c4694b8d89fa14ac1e98b3b170a14425c5c48f0f65153e2ca854f0b252e2638186d507a602fc5ad4b8788fa1b1c2d14b858d8e1c1a58bc1f1162d10a6237846d08520f7a5c1c511170302b40f8831696ff099c012826c96fb029c2384b7b83c208d25bcc36f0ad617825bbc21504361bba2a7c54f0af92dd61a2834f10b20d9c4364b738182012c0934911890a24425b8c0610285008e09f802302852a5e29c8a96812f099c04b826a949f032c05e87ae8f9b1f34527467193660db43384aef890a12ec5774b6f913e158c2af881c96db07fc3ef4b6b85ea278a5b0c0cb0e012d6e22f859d0a192c8e2cf8b230b81142e285885495ab0bd45ae484989fe2b52285c50b14da21642e08a6d0a6a2162285ca6d10b214d428588470e6a250c39f890d06a21ff4106830b0626167c065850f109221425abc5c10e7e24341894b2984a225964b285c0964723442874aa1833a16fa515c10f028518760a281970281142e30e8a6d10b214d42858b610e7e1cd448689430626144405680cb017a0f2c42887a310aa124425d84729093155c343461d94da216410687fd0c3a21244288855133b159434348499392032c1e9873f0e6a243446b899c8c870abc155851e8c3b08343fe82070fc208440fe81f114da216429a876f1092213442b861d0c860b2451587330e7e23ac46c8aa1016a17e459183af035606cc31182ab0e7214fc417823f04cd2c8e42b85ad0b6a2d5c42d4aa194561cfc4868b23061928ae53685bd10b1190e53688590a6a215410387e1041a1ff430e82110a16190c0d881b30f4616f439f873511b2243446b8943075a28ac4298b5b10a2124425d8b23061a02b423983cb15412c8e17a85b5105d28ae2458a6d10b21dbc424884d1336214425d846d015a2c8c59489be933714d42de873511ae032c1e9864f933626fa321ca6d12ba216230eca6d10b217bc42d853f0aca0b94515450b94da21643b788490b3e13f428088570c8614d45b58b690b7a1cfc39e88d9121a1afc186830b016a02f4063850b0bf218741fa80570366193a5b5ca6d10b217bc2d6885a96d3167c29b8207137216f2321c44114da216429a84fd10ae167c4f18207041a1f8432187fc96cf07f4108809b0bf22d9605a830c96c70c2c2cf851096c329b42e0885896bf07f42fe4b5d841a278a5adc0cb13a12d66103851496af0db44174b558a6216f25a9c9c1045a167c28f4b51931a2d3e46885c0969b1ccc4e44b4b85ea0c2a5a4c2e50b1d2d1e0ee830a968b1b0c0ee85fc9687069c1de4b4180ea017a59fc91913d51bce37984d295e308ac11488e08dc703ec1f186e308fa16842ce831f15e21482371c6e70dc61a6435e831f0b3e148259ec5a108f92cee07d83e3141d2ce605980c30bf12cde05785fc966b0bd446c890d0d322cd41d64a7d8a1a29f41f74b35863609241854b338d7a1b5a598c0bd0362279e4f38312965f188c30885f9013602c41864a37946e0c2a54bc3d3152d2cb64bd831296570dbc1b889168a47089c2914b2981362a0a593c09f02052c960788045034e050a591c5af10b529b653688549643246c3a04b1d8b8e2c7258fc3ef0a3a1c2c35b4b1d8b92245a58dc04507e52c660228b178592099258ac59d0a392c4e071846f004e0502588c4b508d92c2e385851c94ef081c53b4b098a5613f458448f785ea23da584c6df0dc6250c32c86bd0a220fc41258520960f113422e847911ae1b7a536cb0714da214424785c494db2c2c2d4885314da155c2958b08961f03143a44b0989fa113458483d309562c36286895192a2116a583cb071617169c42b4b0794da173c58388510b52214c293855716130f8c22684fd07a627d428686ff0e0e089435f847d08f20fbc1f884c90882047427984950f452c1e536848f097611ac489842b15d929b6536868710a12a5e0628a96960b066c2714a6d8b52214c2268a6d0a4e213c3b78849109a16942d385d110b6215c25584bf096613f446284a10da21b5c2a283d307c60894385865911ba143423c851d07de268426584cf0ad6106c48b4a6d88ae16a4429844d12de29b2484c90902412af64808682918b113422b88c494db16a442985c50b56169c24a882f10ae1e8c46280fb07c62af4368447b88f629b4090471187c61c42581c6ad07552c06483830c95ff02b40d3814485070afc1414afd84220c3a570c9eb15c2290a141c1ed05052536177894c95f7012c4704af986da1d2257bc2f506da0c724cfc8cd11ae) (q (ReplayFast.packedGroup 6 0x1dc1c286a78b5620e221ec3e3161211e21c2c077087e10e4024858d0a7a226c2c882c90fd610f41c2822d112e16a44498b9707c61eb441a84950e2613e446c81a70755102e078847e8813290436e44019672188a03fc1ff062501de03b8049087210fc2c64077913e01dc44b8439009210fc2c882c90a4e1024205840100fe16c445185ef0b7a1cfc46c8a9d09421a1c447834b0f9a1a9c2558345140a2082353c439009210fc353859080ff10e4024843f0b220b241d28839070a01fc2f785bd01031cfc46c83ac80ff0124204808100fe102c21e8401087e228c2d785ed0d0e224c1cf888f0ba20d141a584ab10422d843e64385887a10fc1c246a7887210f416483b5034e13da217c47100620f7a179c22d064101de0248439087e218c03b87eb05da164203bc077113d0b9e17e8bb880ef218c29385c10e7e243421c8049087e164417388070812102c200834f1042270c1a084a0809301dc35382f30092218c2b288070406227c44b82d10a4e155c21c843d085e1eb421d888f09761244279442f8a4e01544b287c8809301dc29386a7113e0bcc2ab8871085e10242058439087a100453482030876223c44b8bcf15de12ec3e6889309e613dc24881a70b821eb439f873500aa185c33789430f9204940248a8905960b4c07c443b87a628e42e040778d4e227c17980770a6e155c21c843f0b260b241738807040610ec5a8889a887714dc21d8747844e2ca203bc2f30aca091c03b470583a62892353c2f30aae159435385ab0a7a20e444d88070e8e1c141a782d110c51d1e41082f517a10e161af836d07091c1641c8ae5100d1a9e40382030aae10e421f8593059216ac41c85a71406226a179c5650fd6248c44f88070aae10e421f86a710c60bb42c9853f11360bcc427834f1042083417b899313191a9e3828923113e0e94403855711de1a9c3a3882091df020403f843d087e228c2f685b10b5a0e7c179889a8e8f083411385ef0ef6226c29f823f142220e416488ee8d4f1d1c1d282270aae102420584010a4e14fc12e889b05e62f8c427883904720c5c1ac80ad0b621f344518b890d4e03642db888f1666224a5c4c5ef01d6038444787ad17121ab453347479422096416483a5044e1024040807f081610f4200843f062e0d141ac884f0f9a2f5c41c839f06c20bf42f6831b114623ac2f7874697af16c411c88a30bde2f645eb87ac97b306c41cc4923900e155c21c843f0a82248c43185a711360bcc4278bdd17c220825dac2f506da0c6a382c80717b6226c179870495eb2ed4344477b8a522f62382c84f0e0a218c5ed889b0aae2f744108be1113e2f8c41c85b1114614a443184fd0ef610bc040807f0ba617bc1d083270b6e03c444983e30b761ccc39a82250e1628fc4a1847d106a15a44c6850d08a611540ee8af497c714a44278863010201fc21e843f06320bf41b0839f0bda228c2e585ef0b7a1ccc39f87350d3623644a18331075a0a244c64be18802102420583590f9a15042d58a11107216a4164889317be1eb45ca889697bf06c44f94bdd89fa08342958bd30a1d1c164278bdb113613f42ab8439087e248c293834f10420bdc10689930a1d0bce2ab8341068a218c410820d05e620e45a5868911ba2c52179c5b10b56228c44f8529131a17bc3824077810201dc21c843f05e6164a5edc53f08752f66382898c97af034c07086a697ab081c53b8bd391be26aa5e8c207132629da5e7c1cd098213da5e6c7dd0a6e20aa5e5c18f02412f2649a88da978f2e5c433491f923e26f25e2c2071051195632a81b68d0b1a140904bc38b3e0c6a5e0c45f120e27b230dc5f70c352efe06287b6937316f417a89b8977b23444ac4bbb85ea27aa4b9c0bd036225ca5dcc37706352ede063809a910f031422e40b38166221a5dac8dd13192ece105809a97630f4c5ad4baf8ae617b25d6c06f0e4108162af8a6e820f189c31a810683eb08140fa85fc975713f45a78a74945328a40db491992320c72581c66916052ea64cb89c08f9314e43e44a858a5a2a125d3c2d513dd2a1627e822d13da2a142904b95892a26020abc15709512e3e25a85d09627017409d410980160422554c3c3155110ee21d843f0a491bb621a86ec95eb0efc5c74af180722bc207cc03701f128b621a8a2c894717342514ae987862ba2554c03715511dfe3af877e94b30bdc52c41e78606079a10cc2e3043124be295892e8c5700ec3154a8d89222bd206bc0e901ad296e4038a5a8943213c250481d913e20721f4c04307d121665368858858b0b04162855493af228c0048b94939f2a344e789d70b4a2c4c45685a9116a169c5c688be967f27ac316c6990c59275e2d28a8d0b5222d44e789d7105a07c418b80ad01f60d641a783450fb221bc42d81b105fa0d8459f812093af273c2d28b13115a2a342d488b50b4e22fc1e9844d13961b441128b3a939f16945d3882d139e1fdc10385a50b4e275c45f49cf8b4a15043dc89cf0b892e9e2d285a7117e2e9c0f889d793ae1ee458988ad0b522e8445a4ba78b4a169c45f8a8d0b5222d458988ad174e0c5c05685410fee08b42938b3389fa11341f183d30a422ccc22f4ba793ae17125d2c34514d92e861f1844d09fa14ac1e985110dfe1c1c11286bf0db211f41f8845f173f03c402280ad0281275e2d289d6973b038410d83169627) (ReplayFast.packedGroup 6 0x229c457815d0bde14bc22683e3062e16ec06e80e10e660054112823908fa03c41a2812d02850346069810b028102962d585b5104e02943e988b7117221a43c4887d112a2d9412380cf0b6e22bc4d9873d0d7e1ccc38585ef016a0c6429783e317e60a0c26580d1008a0fc41f98417003e140c28e85210ad22d12068c5ef17e60f8c29789b30e7e2364399822501a203c423e8a3f0b4217743628aff075d034639f88d90e661c2c1a389b10285029606789850b6e22bc45b80cf16ca21a445c8827114e2fe4267844d13661cf435f873f11b21ccc385822502be17bc18c811b0a5e0f8c23e80f1068e034402283f3075e029404786330ca903463c58141028602b406881a7038a06ec543894f01060e4442a4bf98bde2fce29783e317e52fde01e814097eb0f8c23f412d825a0c9a5f9cbf30b7518261e9820d0c112fce0a98732957b0bdc55e4b658b562d92205c1f11741054e112840b02a52f761a487f896cb21a445c8b650bde1fc43988bdc96cb22e441388690bde1fc44c88ab190d222e42f787f10f1221f444a811b0e661cfc34d88d9121a2d9455887d297e309c40f74bef91b224345b24bdb86ae20325b2cbd903eb07d417d8b6497b32b4c5eb83af17b20ed258bc2d10ff91a0647a88468c871a042e141d98c521a7a067c0cf117504ce22a809f08f9033e2d580ce825b06640ec83a0819f2f6c0678133021604b40ae83168267033c43485b502662f6a0aec21504360052099c8b90bde22dc29785b7115e125c1f180e5062e07c410a821b002a02ac2dd87330e6a1c2c4a1883512b2089c1e5832706b20d144db815c819f21a42da88b717b60c6441380cf01e2044c08781330c8523be1d783ad011a0b345144643915e21a445c85ef104e16fc39f890d0e661c2c112878b0f1221f4123852f07c611f42ce8521044e224c13281f113560a0c42a80db86961f4a067c8b70b6e033a068c0db01a1033e0678137115e22e42f785bf0e7e2364399870b0f1221f41238319092e14bc1f180df01c603540a987d3002a0d1c1418239162e0eb2067c8af117217bc2df873d0d7e1cfc48688d90e661c2c34d878910fa22541238319092e14bc1f180cf0fa602d40a984cb099e0a0c1a383af075a069c0d9813b008a0fcc1f88417003e140c29086430a4707743bc434786be17742918326850717bc05a85bf0e7e243439987370e160c4c4f180c70b36167c17c8b790a4205562fc865b0469054e39b8154819f115c3c5878910fa046c0af815310aa172c1b382f713560ccc47a833103be033a068c0d100290556112870b08f216642ce85e311de14820a9c0df17de25fc0aa81530726020a0a9cbef129e25341938a110376054c09d833d068e016c207828297df01740e2813a94232534508832697c7165c2ed851e9527172c5494bdb917621a42d58bda92a313f41e989510a212f6e3f885b5116e2f6c45c85ef0a622f8c2e14bed95762fa61a2885497b72f6c2da8827117622e424988a7091a22bc22687f1116e2fa442c85cb05ee081c27e8abd957a26aa5f4c7f1091a22bc24988a7089a0d2c3e98b2d81962cb2584c3d316112f9e1d683af05ae28a25edcbdb10d12ac65588be697b716d441388bb112a21f43c487f10bde26cc39f88d9121a2fa43e980b503ea2b4c5ed4be99176209c4d9873f0cde23643f888b70a621e2444a811b02be2fa45f5c35b10192fa62f782d114ae07fc5f08ad306e2095c0438a289563172c17b87ad156206145148367011a0eb25f3c34b10a92f962b18a6497c71cfc46c8bdd86ae0d145ee880c97c30b441da4bdd95762152568cad104f1033e00d80ce97b72f5c1cc83af17b30b5c5414bd7835606cc30841f583ea090205ac2fb016a26fa5e8c00b00060052052cb27020602944df4bcf806e00ec507878497730bec081424184820c2a5dbcb690a1d2e2606980e10e512cb610383d316592d2606880db0e1d05560858154926b07fc4d5893515752ca618b821b08512bb61f889a100ad2b96106880c85c7002400982e29593032c3eb4a9d839e06fc0414a89828a11bc0138428930f14fc5a442e380221caa067c0a1019d086610c82e3130e1ca20ecc07503b129061af8567099217b251cc69b1331228e29f88a2944b01141f84a178986280a508c23d01052816004801100261c3a501c0110012004c00a49d98022004c00486fc91a323442884993897e12cc40e49658abe2b224a6c03f00820c9a483c9070e09248e38288a6921f229c26087ce92070d6c40448ef844e0d7c19348e1921e2022451c5770a49227e25d8862913714e429587f2912f01544ff439d841a081c3ed404980920e72449c04912990026024800880230124008410980920422009c0490025223e0248a16857b012415e439b80920e6a1cbc049072d0e3e024838e85d3012417442f180920bc2438c04912050e0e024838281070124041402f88d600bc236486388d611b44b58aec909f0d44408483986962162410c6db121a2952403c9d90a211fae26284b509861f323d6c367075d1c161e989ca8d4f0d841d6443f81f62c3a21cc3e308f10e160ee88e084832edc18941ed83da090203bc1a7023d012603b838510c6225c02487ad092a1c12024c077087e10e4024858d0a7a226c2d488930a821fac5cb86a6870b01dc0248439087e0e142a0858c870b)))) (q (q (ReplayFast.packedGroup 6 0x22544ff8b7300a227bc31381f903ca192449183d3089e144c0a8829702e10f563d9878910fa22540af834b10aa2ab42e5836705ee1a0c345860d11d61a6c32086d90d5a2664199827504e616ac41f8b0f06ea148c0da89ef0c4e0f54324851b1395148e4b18b73174d146e2278451029d140e325806302e1125e52a8bb30db9107620e88b888ef1684382441d808a17bc3d9889510fa1e2445380c50b7e1cfc39a88d9121a185c46b8aad10aa26fc18985a11396007c04d834b14e20ebc1cc812701122a0a1e8c12716320eca00cc08900322cba052c09b0615027e00d8741013e0292022c04511750e4605c8b010e310e164a98b4a8507014c5784185923e2702052c3ad075e1ce404682ab0709011623b8391008a123445c4045814a20fc23b841d104e0d1442a82fd10d20e44072836d0bde011414181450282069c0788914808b17bc1ac834501ca0d5c40687d310aa0db424388af0792011445b85cb0a7e16fc39988eb0e6e0b9c28185e0808b17bc17e85cb06da1e2443e88950a5e170c399873f11d61a6c39b88d905ce15bc4cc8333030a2de42f083ad075e08c407880ff0a9a0a2c144814d02c20b540d3813b0ef2245c02283d1004110761c88477083a12362498980883b22e4052883f10d20e4420e848d130a0e42246c7d30a6a17bc17a836d0b7a26e4399873f11d623644868741176a0eb41d7830d013e077415581ab011a031c3bc441d8bde0bd41b684870b7e22bc399873f11d623644868741176a03fc08089bf075a0ebc5a5801b05560234291439188ee12344c088a710d2029423b88b9092e209c41f834510aa0bf42e585ef06da1e2443e8895048e16fc399873511d61cdc46b894315320b9c2b786710bc211d422680ff044e132c2b382b70792189428d81e50a9622dc11b85250cb6149c36585f9083a006c1c8449797d622e2246c869014a20fc24b848d115e2fe4413834510aa0d645fd87d281a7034c18b4bfb85fa172c453844d06da1e2443e889507a6169c45b83e30a5613f43938625170f2e1c06486910d7204044d089a697f3229c24b848d115e1134052883f05ea169c45b8bf910aa172c5fd87d301960c3434184fd12012fee1ad880d09fa083455e4bf9907e0bd4453848d115e0d2c3e980cb061a2b1634586d913a1125e45c8ac508ea125a562c869014a2fac4138be9153317bc41f85bf0e7e236439987370d3623ac1b68789112a046c2e582fd05ce15bc2f08a99056e0d643e983af06662f5c0a58ac497d721a42f788a7014a20fc2df873311d60db43c4889502360bd43a08bb50b7e1cfc46c83ad075e26fc155808d030e032c5144bc98a6a151a594c0e516510436005810c96cf188c3088b6704812f0e02d814095fb077411b40cd819a2bf209bc137062d1c6605c8718919710dc21a85e4821b04343a1473186b21f0223bc7311196209c07284771751264652b86ad033a26425dec55f1405232e052883f10d21fc41b688cb0b4e22dc558ca230d22233447b48cb90d21fc445c8ab10bde2642398c731114e21a43f880a5107e0db423b8bbd115e169c45b88cb104e0d5c5e0880c91970bd45118691119a23fc406835b11961f4a5e0c20317412ef62d48730958b18cc0824731958a209c0528357101a22e443487f1107e0db43988869117217bc52b42f386b21f4a096c5ef06da14c45aa87330e7e0bcc337812c958b029441f87f1158a21a25d4c0e1062d0ffe20d83fe96cb1134228810496a703341ee8bc0965b157c0b64aff86b20d6c3fc4af381ba04fa534c55f14d129161168a4495d708b4173471185560abc575831a882f2f241d742098412105a1ffc3ff0ab911de05284770e22124c41f87f10fa622e429d886910fa22543c488b90bde170c5a9873e942f12d450b48ed845a27a2388c477014a20fc3f88869114e1f4c5b2848d115e1134596882711da0db42d388b70e220f8c29985d715e60bf45f448ed907e229c24688af089a2cb441387f111da2bfa0b3c16708b523b6116836d068a0d5c42a880d14ae23b41734b2d8fe22cb44534b658fe211dc5b287d2973b0b5c0d983b296cb21a4052883f0f1222e42f785bf0e7e21f444a8b5386da236452b880d17de0d5c4134b458196236a362c03700720c8223bc0a510d21b1424688af107e1fc41b684770b4e22dc38883e30a66175c57982f5166911de23b8b3586b2209a23bc83f0fe211dc57fc5a7116d1b1643488b90bde029441f87f10b7e1cfc46c836d0d8a2bfc41346c582be1b1257fc869014a20fc562c8b90bde16fc39f836d166911de1b68a2311d61aa452b8bea87230f6449884210a290bce38588eb045a14c41c882f3178611da39dc1f10a211b1652b8ac4825b1c2c475836d045a27041c882f316a60bfc18081910ad604143188635025a17e232ac31b063a03fc57845038ace089c292441787ba14421c8c8eb0e6e2ea21a3c36d06ce20ba12ac9c907a62ef20e2c3d312b104b631382d704a90386214803108dd029605288ba81a3083418940a58b560292067c28301a204b2052c869014a2d9406780e1050616d40e2428380b6039421441c581c216dc02288b9116e229c45785ef0a520f8c1e985bb07e206ee32c873a81c302945b280cf01a204b42da80e0825b03940a08317173a00fc10a83c708dd03860678b65014a03442db88b9116e) (q (ReplayFast.packedGroup 6 0xc7418d823104661f440d880bf0042049c02889ee87ab13f407b80f30b5616a45ca87570f4e1eac3cf87a10f620d141ab83d506b2113429583d307c629b43ce87990b960bf44e68b870e4d0dd62ab892e861306b428d41f785ea2952079c1f7061203cc3ee80c506ea1a2c36c89d115550dd655686dd14da0d241ce40f3861207dc1a28a6d06b21eec2d585a70fbe1fcc44d83570fb613f417e80bf03620d9c2e583d300422734355869107560dd4173856f05aa0b3411880f30efd0fd62608076861307dc07b879b0b561f7c2d387f309fa226c1e983090fba0e141ce834914da0fd41ffc35b0f750fd62e581f70b561f7c17a80cb11ea1a0c480844d15550c261e985ab0fbe12542d487ef0cbe2e820fbc309152e07da184c1f70ce6220c53683670b96207c3b3881b06122bfc1ff87be86130d9c2e583d30a72015416882030f921994333866d0cd2235c4a186bf0d5a0c2428a83f507562a9459c855b036a1b3c22243ff87a614e402a83a502be02fc571835d0c7218ec31f82870d36235c4a1865908be128c0b383f50b420ffc2a4833091070f4c29c834b0f7e02fc571863b11ae250c439c46312e22d6a339c34514da220c1e986730a720d6455b89bd10e5220e1ac8357110616ac3e0488387a614e405f8ae30c76235c4a189d113aa16a4535467386da06c405f8ae30c7218ec31e88eb11ae250c35682e7061209241d541f783ee16ac2d3830711061e3444c8881178a210429c83d311ee26541b682f5070a1a0c34586890c1a167428084ff11d61a6c36c860f11ba1ab457b8bb516b208ac0298673101d014e1e982d10f92156c1d58053030e28a448b80cb1611220e441836d1561220e299820707a613f42888709121a0c4c4d580cb14da18961a587c0844312fc50441f7963203dc24a85a70b5607dc414884106da16a443d82210faa18941ab880e8c4b11341e9853905a2080c31285570a2a1c2438388d90db20eac4a989d08c4b1744255834508b629b436886db05fa23ac46c866f063a0eac592825683ef03dc0fb8b2687870b44101818505fa2e920fbc533045a0db407b83d309fa26f44f8834914da172c17e82e70d221a5434e89430c4a2b7435e8331125e144410483c311062914159854903ee00ec33a49f1892a1fe42d489f110152c9e2d58495102a16a441e8ba104060d5c3fd4b198f3e0d5c3ce853907a616ac3d08803137b13f41688203100e26f2339c34914da0cc41998279014619cc5a985fc961312b42304af386961efa4f8cba1170217521aac4cf0c21088624a81c901ba27c4579831706aa00941108061001e01cc08c4b01831628a2473c1ad11cd2b5e265810494f3236453c4ac38662078411b4abf877e0f1428644098812295254cc01f013529e64868acd14aa2b0c36e4a39830e027a010c067041e012c0108a78939b0f4c27e869d128627341984a318c9a175c28e465f83e20d1418b865f14d910760568b8913a208ec0f7841d0da127c60e480dd0289059e2868b5b0b3e16740b38332939b24bc1478510906b250c46b89cc8cbf02b42e582fd0e4d176e27e83e3089a0c643858737120227c441a8b7905f218d432f823482a7165c38585db02a5280629588bc92c3133c265844d0d9628b431889a1164e258435c49f1889a0c6411281531202283c2678bb8939b113447c845b015a032405b84af095a0c5c424873a937316ac2da88bc92a705ac22d4923895e0f6422d43b183660ec248fc5cb0d770d1442c43cd812202241f94103879a040a2edc5db0a390f3629785bb0e6a250c46b86bb079a0c5a35dc1f103890f3605689d087630b541d841038a5e16ec3998225179e1cdc465873512861cfc46c834510f20d641ab885309fa0f4c4ac892f0fa2202c2e58add041e07ec14a8b790bfa2f5c1d8409387a614ac27e889d110a11341f18093062e07c428889510dfe12bc256870b15ae1b2a049c0ad171227442ea81db0da208d439b8b7880cb0f8c2268319044a1cdc0a9847d0bc22de426584cf020615a431886350c661b2c3138bd700ca110c1e6805313421aec04949158a5e14cc3fa46f5891628c2326c44d087119265848a0e8bab14ac59945a389fa14b453a40f78ba60e9422b80f68afb29c41d7451b836a188a20ec271147102ce16682d50c46238c2fc864d0daa02ca083c037020d0c0629f857c85ff0154179c53b04ad03de28d80f70c920bcc20e80bf036216ac41f8bdb0dea169c45b85a9115e113407d84fd024211ec31c863b0c7a19042ea84cf11d6235c35685a30642117c1d5830105fe08cc1ee82d50ef11bd60d885ab107e0ebc356863d0b522802179c2f301ed192607b851b117217bc4d9873f11b20d641a287d314ce2152291c59908bd12de55f89f081ef03dc4134157896e055a28dc0450f6510761b38ba487ab0d9c1a287a281ef21a4453841d008a1ecc43e878901ee0d6c1a485650fa629c442a8aad0b960d9c17b86830d161834475869b0e6e1904356899906660eac0a4814d02960b241ea87f10a8216ac2c7883f0ace10fc18d85e703c2134437a8b730bf90f563d98aad0d16190406289cc81ef1ecc183880d07aa1f4c538835d065203dc1b681f98b5620fa07bc0c50b5620fc17a8b0f11b61a0c30688eb0d5a0c6c1d582cd018a236c34488dd0d161b64309864101ee03cc17a878910fa) (ReplayFast.packedGroup 6 0x79617e8999066609d413b828b029605240a6806f0c22245c33085fd095e188406486910c9605da09bc0b3068a216445e87f50b6a210c17e853f06ae20441ac87d7123e2274442879102c61a7c350869b0d3a1a4c33c86a90e9615bc17383ab044e069c0d581e504e608bc15b85e7026e03fc100c5b3116504de078889d110a1e443db820103e2083c13585f9026e18c409f841d0209080614d829d00d2019c2ac85fd0bf21b0c3188ad683cb06ac5eb86330cba05965b2823703ca18a20b1c2fd13320ccc139827504ee052c0a4814d02ca0eac0d98bd702c6245c32e85fd0ab6188410782a10cf21a520b2c2fd133209d413986a90d5a23ac310865b0cc217e403780c900ce083c1ee80470c15024e05988bd06ae0d1442c83590fae247c2da884305fa02cc40882d1113a22143c880930d3e1a8c34d869d0d261b5430986a90e9615bc17387a9075606ac0d98bd70c4e01bc31986f70e422d9431484ff09ca179c0b2814b016e03fc31f83d9095a13420b2cb6515e203241ee845e812702cc408820305fa0b4444e88850f222664199827304ea09dc0a58149029a024c2ce820103662f5c0b0816502c6245c2fe83db0ab619dc230420190220b4444e888507561aa435586ad11d619a417387c904020a0a049c2fd066605240a5899904ea02cc10182d1113a22143c8854b075606cc049454b85fa22143c886a90d5623ac480856f16ca18c410085f882cf02cc1ab8811068a21641ac87d7123e227444287910a96210c17e84fd0a560f4c44186910ade0b9c119823102ce1a7c38186290a2224bc2278451041e156c4ed416791061aac4cc83330296052433183ab03662f5c0b3820f0bf9198e27e82d5051a189c49786350dfe2d94480454b8a2e02cc2db88b314020f8c27e83d3099e235c4a18b8313a1133e38686df1461059e27e809393320ccc139827504ee052c0a681630c4617e448b83db0ab624aa032c0b3105627340328843012602cc1a2885905fa0d5c40883590fae247c44e88850f22059c21086a907620ebc1d681ab059a181403786fb0e4619840ec874f0d321a9431041d98bc2178c27283fd0a9a152c2688999089a0762210c2fd11d61a6c39b82e71332178415b854d0c421394331872282cf0bf455d86a90d5623ac34d87370c9615bc17387a913320ccc2f085e3032208a42a6814b029a1394360871b0e4612bc03485fd0c0a03240d98176812702cc1a2885905fa0d5c40883590fae247c44e879109fa220c29583d30d561a443a583af075a15bc5bc8aa717ae18cc5b289010dfe24bc14a851080cb02cc41589cd13e2216450b89510cda16dc05988bd0b960c644598065048e280404985e30dc21932049c0b307a60f8c22685cb113a22143c887b7099e024c35486ab0d36089439b88d71286059c5078b7908b610842ac8960812702cc44e8791075a0ebc1d882cd17ae188c32e809280cb02cc3fa8a570d561aa416888b30b9622744428791122a01941828882942f145c4dc49f181660d1441549cd81662dd44154107831a028c08345df8b36177a24bc371017202fc0d884970c8e2a0c031817102ee05462568150937b0d9c4d3c3590f85246648c849c92e30d141a347318e622052494c187154e166c18e462185fa172c56182e687b306ac1ec8b1d122e113c31043d99252181437d83d9122d24a622783d308c10f6626883d91251254e1a2881492a31f5c1ac882a92130d2c1a487bc91370ebc1d6808d1601008605d8020911714ac4a8443b8a6a10ea441c52b1399217e36289a68a370efc28d402187ae0082424c52d17550f161e288488ce317bc338477f8a5a2912367c1cf162504462458110857f12ec50b41ed857e07b2339c34517b919b642f8810817302e4332c2fb06190f56065830d06da0d9c417876b106620dc54182410136082c1ea465f8196243418682fb05f20c4c1b8836f0cbe1dfc10583490fb5197e5f781ff0692200232ccbef111518fe257806902e9146e1208a99061912de0d888e8893b06c405f8120849b1ccc39f88eb11b2243457b83af11b628e45a541e3955e127412640f38b8e17242cc84b6816702cc2d585a903c603cc062851b072221ea28dc0c5107a274436d890d155a1b74536820d07ab0d243fd40f381ee03cc5ca880287232b1446d41e381ee03cc2a085a90b562e5405984fd0a560f4c0f180c5133e1a4438686df0d722f3c1ea836d05ea2cec587838506360e444488879042207f411985fd13de239c02889fe87ab2f3c1e9852b09fa20cc41e83e313ea193428e89a107de15a42b5841b1459078e1e9852b09fa1e843d8838507c608343ce856505ca24fc2c784410ace2c7a059c0f701e602cc5ca85ab0b52078c3cf881b0ece2054412836d01f611340d487bf069629b42e582fd0ade18fc57086910a02132c267869d11ae0ccc4e880a1018617ea0f1c5ab172a169c43d87b510820d6407d87d5035306c405f890913a102ce1ea85a90b5602cc40a882501f62cec37386df0d32235c2b789d114da02fc57940b387a614ac2d584fd06ae146c226834514da0d1c2e5863f106e1dac41987310ff606c405f802113ea17544e887270aae1b6c0f185d111b2194425583ab035202ca31fc2fd167d146e1ac835707a614ac2d485ab09fa224443c883d10160db41a28a6d0b960bf44e686910c76))) (q (ReplayFast.packedGroup 6 0x1c0c309845f02e21674149851282cf015416b40a183f222e40fc804d11660284415816710b206a445585cb06ce2674459882b10b20bdc44e8791102208344d5868311d61a6c4f58331108609dc13a89b9041a26ac34488dd09fa14ac58a8abd1732156c57441a9889a241c556416783f2028441588b302ce22ac02681f906920d2c40887d7041a06c405e83130d161a2432088dd024203ec42186870aae2c544dc4167809a07e422687050db6243436e820d06922042050c1f91172059c0fc804d116622743c8888502360d1442c83670b9606a41ab835910221f5c0d883c310860bf407d89f313d60b3416a86930d2e1a7c32089990666049409082750292028457d43c389760f0c18b8471043628241ef43c386ae03ac06c83150e5208e40f780970d0e15442c38285168209920d4c34510b20d9c0fc804d116622ac1ac87d7017e06a44e880fb0db6235c42188d90b6a277445e8a0109fa0f8c267416783f201343fa805502ce21641b383d91056263c1e18b3105a2297a1ecc05506ae0d6440887d703620b5a0b3c1f90fea013402a83451056263c598816683f316a41ed81f9009a0f6420e88590b56209c17b8417115e20fc1ad89eb101a1116348820d119a2d2a20ec5ab0696209c20bc8af107e03ec20b87d287b3095c1ec43db8b5201341ec825703f216ac2d3834510b20f6c457883f116e0bf407d84fd0a560f8c4f586950d2e1af4363851d0bae11fa1edc8af107e22dc1f180650d520d642be43d98b520f640fc83da882f06c405e8b2087b702cc411804d114a0f6c3e7834b10b20bdc54789eb0d2223344d5820d12050f6e05e8a8f01f62be21ecc1f9009a16a42d380b3114a22a427e852b07c60d1442c8a8f05fa03ec4f580650d2a1a5c35486bd0d8e0d6428e8bf50f9e175c4ee43c3840e14e433583a9840e26aa1c2caff0f7d0b5e1688b030f910a0e05e89e683f30db4141825703f10a0e059836d151d09ae3f88257891e227a117c34b0f9d080630a86cd0889054e0d880bd150d019607d88eb044a019209bc0bd0e9104460d880bd082d019659e89ea80af0894266404d80ca01342e983a50f6e0114248889e806300c41e3405387c60894385864d0bba1472026c065026e20ac2e983a50f6e01144558057117a01343fa853f0f2626e44218053041a20442b2893f130e112422385710af2020c40e88710966136c27a835b09161f5c45980cb0721014e03287b7026e20ac2e983a5008a22ac02b804d0fea26e4421836d07a622f429f822f0d061a2c47586d90e72089c0a981110b3a16cc1e4852508b6014c25581698b021742088c06500ae22f41008065026e20ac45580571372210c226839102222b220a9c13700ca20ac45587b70ba60e940228057009a1fd44dc884306da08bc34188eb0e72089c34586d90e6e0f4c45e853f0f26122c45983c9089a0e44292845b0196159c2bc84ab0fae21c408885970bce132448585d08223019409b882b04ae20e2029c7930ae215e4438899309f501360328137105622ac103822f0c1a1ab434488dd0c1e1a2c36c86830d3623ac44e8791110a14e41e989950a2a0a0c2cf859d09fe1404088884306da1ce457b822b00a620441a4885906660cc4051818d009904464dc805780ca015c42185d300ca04dc41587b71156145c27e826b05ae0e94022879307d228041e98153070a22cc10681111022224c0b4868311b6032c54f416980ca22ac2b281371056174c1d287b7008a0db4475873715ee03c424184c90752179c2cc85cb02d225ec46d43a98906159c2c884e90ba10b5e1d280451156122c4598a0102a70f4c1c28391041a032c52f405780ae01943db826b048e145c09b88ab10561e444428a0107a616dc4598ba107c6054c10881fd0d6e1b4457687190c35015e03287b704d6091c27e8517026e22ac41585d3074a01143c88885091622cc50083d307c6054c35b86d10dfe0fc44d087191732144402b81fd0c35054e1f184fd044a1c2c51883e302a6176a141c51111be08ba135c065026e20ac45587f5040e14b427e822f0d12237452842578b962af2117c9ab062605a642c80cb02cf0d2c3eb406582ce05a4032404d809a095c16882d715a101360268282840b158c10241f58d361c2c39b833113d22de45bd4169874a174c0b4889f008901960b3806501660e942e985ab10760114135836d016623dc34188eb14462932032c13700ca208a0b4c4950089059e09b81690f36059c4c041698f3e02cc3d7816909761eca0b4c803048e28bc3d587a70eae17442ab8a7717aa1c243d188d9121a19ec1a5834906261e643ce81f505a21b941508a8302d20eaa0b3c0b31721059627e862d138104de18380650ba60e940b38137115603940b2413782ce08bc09b429b80b610a2117c49301ca2ea209bc30700ca059c09b85d3074a0114117826b972a1fb2117c83b06da169c45483c303cb0d5c4044167826e0c1c03287af0f6e059c3cd8b8b1301059e40187a106da0f0c5254137860e019409b85ab115603942e983a502cb011424884bb16222dbc2e841378b561eda049c5b70f0900ee01d80390a4101964e680b3105601940598167117a0d5c408834510b20d643eb891f113a22143c880930b6a210c17e813705aa0ea416681e50d3e1a4c2b782e702ca040410041658c4e01bc31a866102c9) (q (ReplayFast.packedGroup 6 0x40c029809301fa01342f78081083a1ccc39f88eb0e6e236409640818206014c04980fd009a17bc29a85bd01021ccc39f87350e7a23ac39b88d911ae250c35f86c511960ebc0b583e4836f02342f08aa7055e0f62096c04d0bde232c36283ad075e06cc0d587111191040e029809301fa01342f78103083a1cfc39a88d9121a235c4a181b70e61040e02685ef03f2254c41785cb02061784550874c8207013429a81f912a620bc2e5830110661dac41b804d0bde16f4399873f0e6a1cdc46c894307620eb41d782af0356189c03786230dee1c8420b84e503b2151c18283030c0103f602685ef0a6e16f4399873f11d61cdc46c80fd059e01342f785370b7a1cfc46c87c106b6295c3fd40fd809a17bc29b85bd0e661cdc465873512861cfc46c870b11d6295c5ce83010d8a04b407e85e10bca166c2cb85c70b920c7418d8209032208ac313806f0dee1c5c268865507ee157455f40fd809a17bc29b85bd0e661cdc07e81030bc503f602685ef0a6e16f439988eb0d8a1cfc46c8b9d0e6e232c39a89430b36165c2e3831d06360824115822909ca1c8c3908605035603f41d9800104920efc2884103809a17bc29b85bd0e6623ac362873f11b22e7439b88cb0e6a250c56983af0356189c03786230dee1c8427283fb07fa13fc268820902050c060fc87fb06ae2052096c04d025a0f044c542cf8d8a01342f788cb15a60ebc4948be682072b9c32a40938786013402983010bde107439f873511b2243446b89430126040c0fc81b7809a17bc29a83d30e320b3c1ad87c70eb606da167cb63041a1d8c40081b6820701342f7853707a60b5a049c73512861cfc46c809302061efc1ad87f9009a17bc1d684170b6a20a2081c04d0bde0d642db85b502061f52049c2cf0e7a1afc39f88d90e661cdc39a80930e7a1afc39a894311ae1cfc46c87330e6e01342f78081075e0f4c02687670bde232c0d381b3035605ac41283e50916044c464813f055e02b429185e0812701342f783ad075e013429a85ef1196250c46b816b01260f941ab85b708ed0f960d581b307a614d420b82cd17ae18ac30f83ef15da08040648418859f1cfc46c804d0bde0b3c1f287bf06b61fe455d834b102d0f961ac804d0bde0d5c3de8abb07b70d143e142cf88e21cfc46c804d0bde1d9c399873711961cf435f87351286235c385808107b60b3c1e9804d0bde2e7429b83af17b206ac359816b07ca0fbc1f88201049e106c21d416b87a627440b5893087b7091c2dc85170a860f6a238c7330e161cdc39f88d90e6a250c238804d0bde295c29b83d306ae1d8c26684cf08ea044c02685ef0e661cdc465873d0d7e1cfc46c83af034e2f6435983e5144a050a267c76308ed13363b1848b08ef0f4c4658801106a202a238c517048e01342f785b90a860eb41edc2c909fa14dc49781c50aae092451e858e836f0eb41d78b63011a07f4108820d0bee194c33e81b700da0b621e1c04d00a617bc3ab87ab07b61e7c20e87330e7e1cdc46c890d07861e641ad879d041a118647783af0616166c55343c3949e0f0a20ec5350b790f6e02685ef06ae1e741ed85bd0e7e1cd446c8943075a16d43da8417925e0a540e243db8a5216d43da43d985b2195c0db43cd809a17bc29b8658845f002c001872a80a70d9c0298851045e014c1b6883b06ce21441a2882306de0dc402688750f0222342f785350b7a1cfc39e88d9121a1afc2db8b670b6a22940d988a9076a0f8c1e6405386da014c1a38971102a18940fcc04d0bde266a029c04d06ce17bc0fc8053102e142c3e1835b0ffa083429a83d313c616f42cf88d080a70d9c0fc805315e601342f785350b7a1cd44a1873f121a0f64106890887b30f4c5b14053809a17bc4cd804d0bde14d42de87330b6e16d4412882909fa014a0fcc04d0bde0d641a281f90f8616fc39a88d712861dbc4268535118a0f4c4e884af095a02b405b80c9078a1cec18b43c3809a17bc29a83d30b7a1cd446b864e8603174c1d2804501ee1eba16bc20716d214420fcc5b710a5078e585873283530c6c18e8233046227ba0b1c0bd11b5028607d8748809b07e402680a1117204d6242889e809b01340fc8135105622743c883a5115603140b181a910b20d9c2e582f7155a1a0c34586890c1a1a6c36c88dd0d5a0ccc19881e310220d6c3eb81b1029227fc1d58051055223220f1c859105622ac44e8885050e09dc1ae815f018a08341e9870508c6167422785130ab617fa0d4c1f9026a20ac455889d0f2222140268349069620443eb81b1018a08341e98b310626267c028868b0d1218ec3a586d911ba1c14231847713aa16642ce844f095e14ac2898559165624dc1668adb03c6179a0b1c1f9026a20ac0268a97115504d60fc88b903f201341ac87d703620d5c4088b750142046c2e983a502ce1fd40b184bb090a2444577846b13a60c542038447085604d44b6807505de09bc180859082c707e40268b75068a21641ab881106b21f5c0d885cb014222743c8888511560f4c05f8163059a0b540d484ab08c61b4436d869b0ca2238c1818a6282c702fc1e981b102ce172c1d586a90d561ab434d88d70c7a117c24e81270b42012c1998883066205240b18275155106a645583d3068a21642e583590fae0d5c4088b750ba2155c5b784d70952051c2db884305fa0ccc34f86a30daa) (ReplayFast.packedGroup 6 0x21ca08fc82b087e210a025c051009606a2083c49909e9040e01a89ce802f00d44e78016810b127431d88d71431005e157803502d6230400b882d010a06c40818845020e155c2b28813041a1b7434488dd131a0b62083c16b006a0abc00b882d018a11342e884ab110e281c36d82f7121a216c36e8349041a204a042c16b006a2304157844d002e20b406287d90696216c55682f70d1623344df86410db21cd41d389f7059e272a00bc2af02d600d44608301017e0d141ab885b10260d844228017095617442ab85b5117e14a427e89f4802f0d8c157844d017e041c0d8803502d62224450879514321b4436d86170ca21274093817302ee0cb40a6832b002e0214034811f12010c060b5803506b21f620b9c1b1017e05ca16cc5b5117d0abe01a816b116a16dc15742cf87da1702157c03502d622d42d4816b006a21141b0885b068a20b417a8a55119a1cd414bc9b5118109062b2880c82d700d44e7816a832713041ae416b8b6209041d3816b018a064c15789bf05ea0a5a157c24103621f5c4218361107109060c9816b020609042d8829782d603141af883f0b5a210411081d9096617442ab85650a521fec149c20d049f2c8c4f1424182d6064c08185b1108506de1a58852832716bc459816b032607dc46687350b5a2724458416b82d606dc120824d8b622052124c563098e1742120c16b036e0d8407d88170b4a16b4415882904570d2c3df849d0c82082639e89c8836f16c40db41f98e6626d20dbc1b7068a07964af883e836f00d41ac81b706be07e41b0836906d603ec104849b096613642548147068a0d5c0f287c3109a1dbc3fe84d3036202fc24e86f70c76140c313420986c20d641af8221068a079425084c9175d07e623a85b908ae046c3e080bf0442076425984d90ba217b42c0849909e507660ec85ed14de157c2e884ab09d207d63808527135d07961b080fb14861f0c3738617093907662b9822114dd06de2d885a510860d8435d416b82d60d840d6c5af032716c441e418986b229c20b5c5af02a320941a28852820f064c083412d83122f2a08fc9170a0e03e2083c189031e11ea081c0c503ee03ce07d868481271f642d787d080ef0f142884035809a17bc2df873511ae1cfc48688d90e661cdc34d809300ee00d408183670b962ab455988cb075a0ebc2f0876710360e1404682af01e603f420041038f86205c1ad86dd041a1ff203bc03500ee0d643ad4077809a17bc2df873f11b2024c01a89bd075a1ccc39b83af011a06b455b82cd11961cd446b869b06121ac403b810307ee0fe42588aa282072ce44d380fd860609d44cc407791962ad40794035812601dc123804d0bde16fc39a89430e7e185c46c81b1017e299c1d783b5006a049c426837106de0d1c04485b51192105c42b409381260d1402685ef0b7e1cfc4868909025a2bca049c345065201dc123804d0bde16fc39a88d70e7e194430b890d11b206c405f849d01260ebc1da8035024e0db41b8836f011203f42da81030146047c40f8623020e19140a88a18823f01342f785bf0e6a235c05f8ab50e7e185c0d8803511b20ebc328890d0e661cdc52a85df092d040e05f8171052e0a4c36e877b105103f61b683d51029024e02685ef0b7e1cd446b873f0c2e243446c81b1017e0ebc1da8035024e0dc41b7808905b2232433f8093103d03ce07986ed0bc501de02685ef0b7e1cfc48688d901ee115c07e8077050e0d5c0818385155a0d6c3e14103809a17bc2df873511ae1cfc30b88d9036202fc53383af006a2ad440b884d14f21f8203bc04d0bde046c08180770f761f8426083671362047a03bc04d0bde01dc1b38abb075e0fd43de40778f861ff4260807717c1040e02685ef0362299c1da8b170fc103f602685ef0b7e1cfc486834501fa040c3ee816b025b083436e410386920d1402685ef0b7e1cfc48688d90e661cdc5668ad30206232c1d683af05a206b43fc8763100210243084103809a17bc2df873f068a03f41a587cb0f8e1d6c53c87be81fb0d241a2804d0bde16fc39f861711b206c405f83af076a00d4093808901fa1f743f4865e81fb01342f785bf0e7e185c05f81b1024e23641da890d05a2093c36e87f88127032c28d864e80a7020404987cf1206013404080930f9e0d644118781111a014c2f7820d0a6a16f4399873f0e6e23644868460812702040298093009a21d43c0888d0bde03f44048357104614d42de8103049a20ea081c88d0f0201342f785bd0e661cfc385873711b20eb41d781b30356232415582af0bc217945f185b5115103f602688750f0222342f780fd10460834081873f0839040e46c890d075a0ebc12082cd17ad03f61a2885101fa20ec17e85cb009a17bc29a85bd0e661cfc39a869b084223644a18999075a0a241468b1481fb21442e5804d0f0222342f783190b6e22942da88a90a5216f4399873f01fa1cdc46c8bf316f20ec432e835481fb1cdc385804d0bde2de40fa89e9060608d2049c04d010221d43c0888d00a617bc29b83cd0b7a208c39f88d914ae0792040c0810206014c04980fd009a17bc096841d009a17bc399873f11d61cdc46c86c511960eb41d7808d036e24a42cd8a0b145105ae1ff87da825b02040818053009a17bc20e804d0bde1ccc47587370d8a232c02685ef0e661cfc475873711b20ebc49488ee8103))))) (q (q (q (ReplayFast.packedGroup 6 0x9e625d849108d908762e5891c812f0d3c2d8886b012e16ac45e88bf0bde0d643ea83451366215c10bc73f11b2299a04bc097117e22dc43587b500a6124425d8904812f22fc43580971152037600b8052812f16ac45e886b117e17bc10b80ad01d6037407286fd0faa1ed40d8821d042a08e43da80970a4e27142e180f10e7e0c9c46c861706be0f4210ec86b0b5622f410b80e50f6a03743ea88bf0bde1fcc10e86ad033a25142e1421d8b5622f40d885ef14ce2f8442b8343101d085e2d588bd10d622fc2f788b704f21ed42488317019e085c3f9880f0a6e16f439f88d91576087213cc86b117e0f5439f88d904f20d643ea43d58b5622f44d9886a84f316ac45e85ef14ce08761a2885681bb03a406e88a9002e1ed210bc21d042e1bf2073c0e704f10f3645e836f809a273a00cc5ef036202f44d984b7137e0e6439f837106de0be448686170626006409343b38a5e0f8c1d943c78162199215ac53504a621b2125c0fb018a0bd436886db11d60894486861717760c7c507830f0246048409682b5010e01bc1f18661049509ae2e58333133205240a588e4804f0f1c013826b04ff0d3c411402380462dc2135c7ed0b5620ec135853d156222a2135c969114d071e213844a804f124c2d485ab004e03940e3889f107d071e24985a90b56009c06a80e3015a071c4e785a7079a11ac13587f30dfa20a43ea89ed05ea1a0c475869b0e72089c1a884c3096a087c00981ef04fe09c44cc850a84d7124c2d485ab004e0f342358927156209aa1e6c0e312d60f7a013c42908de001401341c781be071c54443c7891a2e54453413781f604da1e1c7e310da212443543a78826004c0048011078e11aa125c24b15f90da6185831305ee02f4423834b0f890d562e58ace861313f41e98539100e26ea129c5a904a61e942d5830884a7094c2a083c30b890c264338309103220c41aa8865018a2194184839110310d56129854106d21712184c2530a82171418483a70b56169c3d28317106221ac0f88b8d06d22192129c5a710d61f8c1aa83cd0b52219c2d587e31032081c2998831172e08b447687a504a61c4a1e6c3a70b561e9441885a9178d0d561aa83c3892a21a21e0c4810791094e17a890d0d3219bc4ad831f173e094a1dfc3e30a6608b417a830b0d061a24475870b0c1e270418f852113760dfc1be80ff0a0a2e6a184c30910d10ed653d89d0876703ec1128065147e290423f4309815a0c241d38b9510321f8c2d58831076627b434488dd0c1e14e410384fd150a26ec1f5851086130c2443280ad077e16a443385ab07690efe1848865103202b42d48867072216ac4184309891e0c221dac3a70f4a20c44e886d1044a2cec1d9c5a710d50c264c08354804f009c18443a7874e219407285a5122601121d3c3a710d212542d485a710ce0c5c205886a874f21a405685ab106216a443385a710d62e543f1822d0ba90e1617e86a50d320c6c198822717e10dae17b88fc85830ce4160828086d3123c43442b386f20cc415985e086ab1f8c3d285a70b5616a44358bc710610cb6242846a865714d44f143218b5a0c02184c61d02810c1601f8bf68607080c3f143018a521bf208bc197022d0b660e88a9d00890b3e1f1852f0a41012e02589e8851710dc5d6856c84570bf41b089ea8177169405d80171156159434388b8820f08fc45140bb8b62169411588110fae06c400b88ab108622143c885d31172041c34384bb0b5e2dbc45984d90952051c05d8859068a20ac17a80bd13f902ee0d88bdf06c20bf418e869111d6192c34e86a9065e0ebc13a828b0be205c43a980bb166d08ae2d8822b0ba6273a115c81110860d2c1ac85af10b220ac4598361088a2eea0ecc20d169505ae1068b1481e703cc46d410781f621fa042c21116bd00d62e088f313d5005e00b8035010a041c4168115818a024a083c017006a02141ac87d9020702fc049c5350b8205ac39a4085802e00d408188c0809704542e040178b4a16c40258093002e1ab431e849d107e03ec2d788ae802f16c42d680930096041c0d88017075622dc41f80850aca203429485c10e6a250c20b4085817e174425585af115e03ec04241079172012e2d881070b5e0764025883d045616b4420422b8442024c05f81b1002e08ac53784b30ba2159429487fb0b821cfc39a88d91286105c1d5422b8abe1744255852f0e01012e2d68093002e012c17e885710a603ec24e86390c8223ac032873d064214642e041d9812602fc115883d03b212cc2e88349068a155c3fd881503eb083421d41d98eda088453781d90abe0e5c2e88449095607d2115c5ad00960bd41a28825105203ec115404b812602fc0d88017123203ec4488879009622c208fc2f5140d012e4e487330e7e23ac30b804a820f024c00b88430b5e047c459834501f6216417e89188097012c09340938b6200d44e78093002e0b3c08380170b5e22bc21f883e859f1f043eb82af83ee092646789b4820f115c08d84c10ba216bc124855f055e13642548179020d0abe537843f140905de17a82f7105d047e08f88b2812716c404987bf002e20541a5881705fa16bc2d285ad104a20ac414861913d505ce0cc839e81270d6404985a50fad024e2d8809282d7250c46b816a812700d41ac87c101260d644da873311d6005c4f5834505fa1f0a0b5c53507a6) (q (ReplayFast.packedGroup 6 0xcc2d28792808300cc3c98541008200f4492404385ea23f41068af4806700cc1fa8078806701e4001800b001a010c37c8033018e01ec255878b09761cb404f871f0bde1bbc2b9855f0b5e1e1c22681870ed20d5c1a282810aa9061e17a80cb140d04164808732813f0d3c006800b00061e2c25d872d0956010c37c8769013e1a341a8810480f30034001800b00f2005425984bf082501e601980790f2e17bc3ba878b069e000c005800d00861be43b4809f018e061c0e6c8fb11b5061e1a8834f020b149c020803d001a000c29b822304d21d8203cc04300f2002c3c581050ed208841a2841302b61d72082c0030016003408289670dd10416063809784920762038c3b31699010e1ad8033018e0034001800b0eca0d4c38f85ef0dde16b41ac830115aa1da2019c0330696031c02187690b7e1cfc48682f5012e01ec03c8071001a000c00586f9137e2d1405680bd125a09e43ac409f815a01ec03c8071007a00fc06580bd125a1d6424889408067031c02187690b7e1cfc486800d0006002c082872d00661dd40e68b450df100ce00680030016212c06380430ed216fc39f890d11b21ccc47587770efa00cc1b089ab11ea027c3a08187075d07361178097039a00340058003020a1cb406380430ed216fc39f890d007a00fc0fb813b0eb108be06380430ed216fc39f890d015a236a082c00d0006002c42580430ed216fc39f890d020a0c1405688f4820b000c005800d020a1be406385bf0e6623ac04b8491090a08bc3c3822b06a61dd2182c0970006002c006884b020a1be425e846c820b031c02187690b7e1cfc48688d905ea025c01e800d000600fc0058a590eb226fc24880ad027a069c0e98ba30e3d010e038807b00f20c1449680430eb2025c24881048087031c18a85bf0e6623ac021878700e201ec03c822b0705010e18a809700e201ec03c8305125a12142d78797008600fc24184c9018e19c42e58383868a1dc2182c305062b0d3c3ba4305802e1d6406385bf0e7e2364020803d001a000c01f800b06ae0d143b2884b06c21a9c1d78a570592069c3b08265062a04ea134c2ed04d104160728304818f1db403d8105065216c403c80c707422532063c3530006002c00686f9018e0d3c3b440c7820a0034001800b07061cfc48680c70ec2270c1a886e8818f04143b6803f00820c9c1af85b10f2e172c17b83830e661a6c199814d0296266439a89430e7e243438585b5010216ac3c985b70f0e00f43bb877d00660bb413281f1062225644f48b15018e0f3c0f0854911a50e0e3b685ab0f2617043b685ab0f2616d40408041007a149c29889250ec104163b6807900e201ec3b885b10b5604141af8381001a002c0018383079b0d2c37c43838f2e003400580030e3e00543c985ef001a0e0c1e684b7045d0f363c9803d007e12440a181a711d10e0e00680030016064e06e872c820b25343b64097801a2f42040c19310d60fb40408829012e0fac45480cb0faa064c1a9886a812f22dc04b8105117a12541c1889f11510e0e04b8105117a22dc24a89810fe60e0c4e8887a8707041445e808110521b6c48689ed0b562102082c10511620fac4548081105208340c9886b13a21b6c48683d10621041604b88b7010220a4106810507060fa437a83fa870722dc04b819310d6074c3c784df05e20ef2082c3f90ba6025c45b848b08ea16e4143819310d6074c3c783cd0992137c178810500ea112427d854f09821b4c2a1410586be0204414820d032621ac04b811b0f1e223c1c18083108205dc42b82a712b6172c34187490d361cdc19983310bce028c0c6827709ca18dc08243cd810220a410688b7012e064c435878f079a223c1fdc8410a6a2daa1fcc5af117d0fde47d8b4487eb157c2e843f184be0c9a1f6c351101d0f360e889ac8327064c1e68349101d0f361e683eb916e12ec04b849110c50f361e688a903260204414834b0faa032c29a8608872309245a24193874a025c45b808110ae0e4414383cd03260fac4548557010207d441443eb951a0d720c9c85707220a1c04083a5116e064c2e8439187d622fc45b880f010220a41ad85650faa1a1c45480cb11ea233439a89b5117a16ac2d78841072222c21f5c80f012e046c45b899d00a5025e3da808110520fac39f890d012e215c1a587d5069202f4068880e812f020441487b514b226ac3ea835b012d0fae1f589b511790f46040882905ee0f421f5c5b907d60f3443543eb916e1ed4040882907d622a42d588410682215c43d89cf122603ec1bb80ad0e910fae43d87b5010220a4062834110ae274417b882087cb1194234814482632a74098894a87b30ddc21043d58a6a093a1e8c34110ad0d0e17b8135841a0caa07fc48708d9025e106880e81030d141a7886b079a22dc04b8557069e21ac04080170d0e22a2040c0970aae1a1c454834f10d6115c04088bf0ba216bc1a1844d1161025e1a7886b012e210442b836105fa2264440878d116e04d44548017010222fc1ac87d50b5e0884458844d068617442af89d9093614d42e087330e6a23ac46b8943063a0c6c07f809308760f4c06481dd08b62b6425788d2868712ac4da873511ae230a09ac34f10d6025c420836105fa0d0c07287b5136a1ccc47589eb026a22c21a1c34f10d6025c420836105fa244445882790f6a27ac0fcc8eb03f1) (ReplayFast.packedGroup 6 0x1e2443e889507ce0b9c2b783770b9608a44cc833304e209dc051818d038e280c20a83530fa605344698917008e0b4c17941c7874215520c7c2f502a620340ff80571172036c4348789112a14c411681c704a20b4c16588ff0d062334475873513820c7c5aa818f0c0a1d542f982e704fb0d0442a41c794a6199a00ac80d10d222e400a83cb038e280c2158425041a0bb42ca8341060221545e98958838f21a4192801504fa071c41f427d90d20e44234846505360fc41f2814107860eec085823d04fa00c413243f188ca11a414d83e507860ee41dd823d0aea0b1a1c8c4070721071e2038391002a22e4406840310d20fc431781c70c5e0bb435a84010b210fc6232846907720a6c1f24015901a21a445c801507f50c961808324802b005441f83f115a9100e2ab8042880315d404143f1857e14bc293832585da157c1d0858e802b00542338003064a0ef4024810f07e204ea192c467071a0c94367426b81fa09aa00ac46f01aa038c00a8401070e0e3419283c300ba050a200c94f021e04a402483bc87f728241c8cbbd0ba107d61e1814282a7036c1a8886881b7015c0a987f1117207d41c8880d01b60f9e1c188ba872322e43f88349072221520fac78910fa22540fa83e70bde2d5439f8bef07f50f9e45d85b107cd0ffe05e889687cf07d41a485310d1e0ffa0fac531101a0b440ff80db117616c441f8a15045a286a06dc1ff05a20e942e985ef008a24d43d9885512e6036a0a9c0571172031c0fa8153101a0f9c3e9834b10aa083429483fd85ee278a1f3c3fd07cd093e2e88557049d0ff61d280450a52054c406820d0b622dac41f43e782a620343d980bd049203420a9c34906b61f4c1728565074a21540a985d1171e0afc26185610ae6112c03a80730b5e0f9c2d8839f0bd9054e1d288bb008a17bc0a987b283eb0e9402b80c703ea0e0c45d88b9008a1ecc3c4887d112a00641fdc35b0fa507d645c81f50ba20e943c4887d112a13143e983831176011400c87b287ab08341ea41f5901a047e106855707a903de1b281ab075d031e02b88b9018e0fec0fa88a710d203dc45d88a70b5e16c42e888af107e12ac226811e87f7229c063805701961f4c1ad880d1172229c06587d30696215443480f711760dac46687350b820906294838283eb09042ab81f5114d0e4612382f70f06287a157c9470fe1031e02b88b9018e229c157883f03ef0d4c3e9834110aa2964466873507f61702063c05711721ecc06387f1114e0bb41c8883f07f607dc31786b5077a09a450880830006044c097823d115e102c13241f785da0d0442a82f706a61f4c065838d00ba07dc27e83d307f90fee2978268877f0e341de439186a61f4c1c888a6818f015c45c83bf0682215417b80c6877f07fc1df40b3821e0c9a02bc057114e0fec05989ce87ff20fc0f28a2287f7015c43483fb114d0ff61a88ae512a90fee2d488af068229b417b835106a620343e9820d019625e44e843f9868221621dfc3511019015e4e78057057e0efc2498862877f16e4026886906a220341a08a6d0f6616a4457836b0d0623ac2d5883f035f03ec2b740578b7201344348351101a0d4c3e9878910fa22542d583050b5220fc45780570f66124c4c087f103fe0efa02bc8af07c620fc17a85450f1221f444a80bd01f627f40d7820d0a5613f447e87490dc600844aa868306fa08c41e7805687db03d409140ff81ca03fa1f5c3e3141e2e1449743cd85d6284a098c20d0ef5000e001813085b3000c16c4031800600c21e1c0031539012600180488737000c4494397800610321c7c0030e850e36001888e857b000c15e432d80060e6a194c003072d0c86001838e85d3000c17442f180060bc2041c0030105064e101843a82bf12ec19640ed85ee035e0ff80c78a76278a03dc03713490106001840d0806103c019872b0082005201ec003074a00cc39585d3008a100c206840f0082064a019c00308061034207803f103a00cc01e89b280f316c4392403f8b720dba019c07b02361bbc03c8329007e00ca03dc003002e1cb4397803f8006005c396840f057d00f600183a5002e1cb401e85ef0e7e103c01f800311b2005c201840d081e035c37c8a67068a128203cc0030806103420784a100f20d1407640798006103c201840d06961282020c491057e0e9a019c003109600cc1a7871f002e1cb439780ad01ae1be40d885b10b5e1c94387822b01f6246a019c0330b4a1ca2019c003023600f41a980ed0e5e00cc396403d8e3a1c7c00b872d007a010442588f505ee23344df87350bde170419086ee8083000c38f80170e5a046c20783cd02be03b401fc2bf0e5d00f6001840f015a02f43f5872e80671c7400b871f136a1cd44668341155a212a006c4c90bcd002e2bd838d0bd9000e0058003001a0054020800d0006002c019807b0e1d00ce0068003001600cc1e1803f007a255c39586eb018e2e5c1824033801a002c001803300f10f0e0198792820f145c1e14081820e02021f4c987010108ee11d808087a315e404043a18ae2020211fc23f01010e0e2d68080862b16cc04043058b4e0202180c53f010109e628b854284d316d404042438a2e090a122c517048908be2928080844315dc04041f7918e020204fc53d010101ee01985a90f250106019800d0006002c020807980f21c7c026879680f3))) (q (ReplayFast.packedGroup 6 0x1cd4063408d8836208c07b88f5091e0eb41d7808d02c2106c411852f05ee16f4399869b09120aa4197448f86ce0d8445685b1107512263c088750895072e0e5808288070bc41db8402883706a41c1841b1159121e0c4848683670ae42aa41a98fce122c41d848911560d5c40481b303521eba0d9c1b3114a046c02985af115906a64da873f11b21ccc475852909fa21d41ac83450f9e21440d8802105fa0d844b182d50351122e0d985b7114906ce0d9841b0915123611985d0891716c4456441b869e120c432406587c614a407d89b50e6608940328a3f0bba2fd20d9c489115620ec29484fd06ae20244e487330e7e1cd447588d912860d3c432834510a206cc18ec20f07ae14420d9c87505fa0d8418e810106b2106c3e781b305aa258a244c5b904fe21940268a608297052c0a68466890f08cc0b64485931a09a20e1c1c303aa020a241c4850f9e0d642418822890b013402989b30e7e23642f7848514ce208c1a28850890b01343c088750031120e026834b06b621441a188088903158c59644718596005213fc27f08e2009a23dc1d3077911e62a0818c84ff09fc238c5a5115a2a3c1bb834110a109fe23887af04fe293c54785a90142229223bc2cb05a60efa238c3530f9d11a60c483fa87d30b942c7854111560fa42c884410a4e07c42d788a507c62724025873d044e1afc58d826480af01cc02b42b383aa070c15940c5802e21bc06283511025031600b886f018a0d3c41640c58a6e03140dcc1ff16ad021e04381b884d701342f780dd104621443f689351011047608e826a8033047400c424b823a092a233c11d11a5080608e820080ef047403b41a9823a06a2232c11d11cd118608e889a889704745b34449823a23ba1e2c11d0789111e08e8bd6888b0474597443f823a2ba207cc11d01f106e608e81b8886f04745414435823a245a219c11d0d9510c608e86c8884f04743024425823a188a037c11d00dd108608e86108837047442f4419977e22aa209c25707c9102e185831305ee102a207c68f15d510363e080cb1075102e42880cb0f8500f652380110026002401e44098f3a005c3ff43858b820e1439f44078386020a201c2bf0bd90f4612b825107cd059e165832082bf06ec431411d82ce04740af43cd8aae073208ec11d103e0f441e683d10a6a047440f8435086e0d3c1a28861109a0d9c32185e487a30c1444e43cd8bde0d3c43042b381060bc41e8859282ab172c159403980720552025c52b0095073e0e783cc85b301d416c44018376243a00ac4f900290fee27b801487e313d400a43e789e600521f2c4fb002907460e8801483ab075400a41bd837a00520e0c1c10029070e0e1801487b3135c00a43bb89de00520e9c1d300290e462758014863f121400a430f89160052179c4ed00290b4e27880148597112400a42c789d2005215fc4e100290abe26d8014851b136400a427d89ba005212bc4470029094625c8014846712fc00a41c9839200520e5c1cb002908c62608014845b139c00a42298922005210bc495002907de244801483cb123c00a418f8a6e16f439a8943040e063a0e6c5d1037712ec00a418f8ba2155c5db41898966005208ec167023a057e1c188a0823b063c44e8167136a1ccc39b811d10c206241348836823b063c44e8015136a1ccc39e86bf0e7e24341128435086610c429a83f307de0f2c1e9888d0376057c1a887ab1122201423c847f041a168408e830e8377005424884bb08d506ae29d805507e606ec2e0418f860a059e0b3888d086e10cc21884fd0a560f4c58f418d92d200520b3c01502ce095c44e416789fa2724399870b0a5e059a0c4c5ef06da232a0c2c5310b81059e21984370a3905761e1823d138e252a0a9c8cf14b1028e34d88eb05fa0c6c198822704e20b1a02bc10f004501161e98726802b005445c805706de21a200ac015104e01141a78868808b0054413804517b5027649985c0808b011441f85b1013a1fc429b8015104e22ec2f785bd0e7e23645f64045802a209c5f48015104e01143d98189008a1ecc04e87f106c2059a022c09d0fe20b4417e820306c206141d283830089027602b80a3039a20fc0228869002a209c1a281e5031e05740f88357101a21540c687d307060bf404e85290b821ccc39a88eb12860c6c4ac82330462054c0d581b307ae1de20a9c2fd0a52170439988eb063608c411987351286256427e850f0e7e236434d809d0756054c16a828d114e0cbc1ee81490ef1073605180570b6201120c7c0a3002a209c18b80e5114e02b4049418d802a2cd2051c05710d21ecc00a8827068a0d6442a87d301460054413834500ae16bc2d8886910aa20fc12087b3115e1a3c115415385fa14a42e087330e7e1cd4475869b11b2250c18e83ab131a03c4146893d028e0cba08fc5ef0b96299c35486ad07b2036e0ce80c78a5216f2051c8bb0bde085c4d940579492005602b80c702a6005440688b9096a047c2e8401580ae031c06d8153101a00540c6883f039a1fc40c7840705ea2ef405188fe839b21a441f88b90f6607dc1a987d3017a07320fbc529064a063e15f8a091405063645c886903ee1eca00ac153101a036c43480c700ae22e400a87f1031a233439a82ae831b270c13e40a380ae22e434188eb01b621a40c7834110aa1ea40a9880d0d12183c34d82f503fe) (q (ReplayFast.packedGroup 6 0x23d4055885282531c3c0718bc28227037445240df839a06ec58885630abe0e9a067c2b7007102ae4bf8393010500b601680aa80b316c407b40498b960d9c560402d82b225fc0414029819e014a001c00302ba00a4130812f092d000e0018113061e07d2001c00300b202cc02481d30b6200ae25c847b09c612941c682cb07c9000e001802b021616c402c817f064d000e0018059016601240148007042616c423d8477071a284c0d2835300d500ae001805901660124014802d09620b2c015402d805a0c1c0148351044500b6016834f0e3900b606f8269005207c410d802d104a04ec078818080b300a412c8129064611ea015c02b00b104a610a838b047a0f0c12e814281bf037c4a483c303d2073c094872d0216050c2d8825d042a0c9a12ec30f02fd085612f80288253037c4a48029005a04ec087812883d300a40f484b312f902ce1c480b2839f08a44a483c303ea28ac094c049010609b4191862e81bf00a412e826301be04a40e7802d0056074c23d8145071a11dc50941cf8052098c39682130b6e16c40e9847b071a0d4c16583bf039d04a608585b712960c9c2d883c302fe050a06fc2a5085a037c09485b10ddd04a60128527005207c410a85b1105a04a41fe885a825300a41318381129e0ef400181290851037e21685d3054a16dc014826303a608a416e8a2b01be12741cb84e30973074c23d8471071912760e9802904c6084c23d838d05961b4c1f2442d805200b416e42eb879e156c53e42dd83a608a40a242a58216035409d425b879a26320fac94b03e904ee4a583c30275086617b8310804b0094089894b02ba0f0c1878142804b00a40f8826904b603c401282191166060411488aa8433085c012418187c6283c5c2812b89fa14ac5284025804a074c0c0402584b600a40f88269004a04ac2d588b308522e84455418184b606041c682a48303051412d810f0092042c152832304da1504165821907ca060436942a5821e012423d425b92960f0c0ae81430052096c193825f84b211ea12dc5b102ff0e34175802912960f0c0ae813b005a11dc50982a502fe0efa0aec02904b601741c6832681c70354071870e805316c40ae849d04720b7412f8143027610b417683bd071a0c3c23b8b49005110b6216815d05ba097c09d8143141a0edc1c6817f08ee073a216c25f02ba16c416e813b028628341db838d08ea11dc014ca1300520d441dfc06b034b10b40d2425f893a057402e825f077d0b7624e823d05b9127624e84b380920edc05942dd821e0c8c317808282bb0b740ae44b1871a11ea24ec26502ba125e02e83be838307440e08082892b115c06e4493850e0d7223fc8eb1445111e2fe844688930764534437f85ea28744f5437d89320fc2173c22907e10696202825707f606942714087936a1cfc48684490f7e0bd418584490f7e0b9c3cc80fb136a1cfc39988eb15ee24343e2849505ce1e6407d84490f7e26d439988eb0e8227ec39f861706fe0df43ad8af7010e03043e381dd016217e432d8237136a1ccc11283e308fe11f42ee859d018d1126173879901f626d439988eb0ade0f6a173c4490f7e124c3e285ef136a1ccc39f88eb0e6e23641b6811b0eb60d143e182e7043a0d5415b8460892711241a787be889326d439f890d023611241d2834109260d441b587bc889326d439f88d90e661cdc34d88eb05ea1d6c3e285ef06da2bdc080844906921f0c0aa849688931d6c22487bc892f118410e449586a20d043de89c30f850b7616e83c2847708ec1cb4493908e0d4c3e1449186822062091c345069e211a043c121010e048a247c48f04621742247c359105a155c2b288130696216c17b820d06161a2446e816b01ee0c1446041e383c60a5c3dc8017115a123c1a28357037617442b1855f01b22ddc18b80eb006608e424889df03dd12460f182970f72005c45681bb0ba2158c06c8b77068a0d5c24840d9800a03645c94491891e0a5c18b80eb01b21bbc11c826503de017c03a82cb050a15442a9448f869e123c45681bb10de1244247886311591246248834510b5124614b87b9108a123c456831f116a273c46081f983f208aa247c2970f72005c0f1428b87c613f41e987330e6a1cf4112870b12861afc3268a0f13d214744d08191056e151c145448988a2119a1f4c55b0ab20fa214bc9cf1182038445688890f2a0f4c29a82970e6a235c4a1835706b2204c3ec84830aae156c2ac896f08c9120e29a83d30a1a2ec428a8ad90b3a140400d80b708b6180c25684af08610a5e4e7829688cb235c4a1845b08c6113c22880c908b20fa60fd8466819f08a406740e187d2039411480e087d3039418b41e3869e21ba00ec01f003a0c4a07bc0f7115a14d41e985c10e7e1cd4486894303c6204c1ad87d90692032c47a850a83c708345b140f7837617442ab856507aa204a046c08d01ed077e17b87330e7e1a6c46c890d06620eb41d789ab11ea0f1c15481df08ca006c2fe40f78706120c456408d8836208c42882f7011a20242948b5c81b72b5441d40c78a5e036a046c08d0aca17bc45680c70ae6121c2e840db93920f8c0f140c7811a031c29785ef115a214420d882305ee159420d882307d2278a063c8510fda14c420d882305ee287a046c08d10a2106c41185290b7a1cfc486836b11c1023604680db0d590236428808d119a) (ReplayFast.packedGroup 6 0x1ef400687fb06c2019c00687fb05fa20043b183d30a6a1704399873511d61a6c46b89430636116c23182ab0b32114406484590662077433a405980b2204c04480dd1011016602c80251011016603383830a52174c3b185af0135007603380590bde204c00e88091026019c3b183830b5e14a404dc01b1015016600686a70ff5007600687fb06c201641d581bb034e06c400e82e70f3901663de805915fd01ee2948b4f12b10166262807a804b0224033800d0ff600943ce89b50e7e243402c87fc8113019c012879d136a1ccc475807b0ff2026c044880a813700343fd822b1241022618f886280f700343fd8067004a1e744da873f121a1ccc4758a590f7a0d4c2e887ff11b608ac056844910160c7c58840598ce6058c48440258452044c097401b85162722006c00d0f3a01ec3fc8067022a0162006c07b0ff2006c00681f100ce000c3ed853b004a02243fe402587fa019a006c01b004a0d7c1c58381071a204c3fe83b7077202842e5806700b2006c17b83530f7a0b2c065830d0d06233439b87350b82149c2ca85930b9e159c00683fa804b016403d87f901361ef4065802481370d4c00d402580f61fe404487fd05ee0c34466873500ce17042938025128e1f6a044c3410035016602c87f900f70d3c00d40599012016403d89b500cd01ee00d83810ffa0e341c3873f121a06ec0e182cb07ca08a43ce8a5906a61ef202cc80900ce01643ed801b00f60b2417880890f3a251c39f866f073a0bfa044c01b037e08a402b407b8fb6006c1a083bd0ffa069c1a982f70f7a0ffc0e9879c80b3006c033800306820d4c3ce82690ffa1ef40a989c8804b006c1d2893b004a099a005c00b03860fea024c4c30ba1007605881cc8037019c05d87ff00b202ec00d8067040e007412a8268803b019c29b85bd0e7e243439a8943040e20043b1880905ae28dc1858313079600741e78557013602b438a855d0ba226dc2a28128803702ec00d804906321ffc3ce806700b2033c1a580670b7e1cfc30b890d10021ef405e81b1016a12dc4df83130242049c096839905f2084403d808901f1033e0678067055a12dc1a587bc819f019c1cc81b11211030628e8521056e08d2040c3c700720be45a3401b8176019c3ed80290a6a170439a89430632200400d859f05f20bec5cc82690097012c06780c6803702ec03387db005214d42e0873f121a1ccc112831910020c34185801b03fa09a427e804b07c6031c09980ce80931f6c3ff80670ec6012440480dd0812204c0148475079214d42e0828b0101012602480bb060e1e74114898506b9012605d87ff00ce012402cc5ef00b1012605d87fd0ffe019c40087630b7e1cfc48689ab03fa01241b38ac681630a3453440498b7e1cfc46c8ab3121a1ccc34d82f7137e02c406084b703be17341d783ad036a11142fd804881771ffc3fc80bb1012019c2d888130bde09a429780e10f3a170c39f88d9027604fe33987fc8277019c2f78a670de104be53481cc8253094452d411d87a6027205dc7ff092a2b1a050c34f0ff1019e05d806702360d3c05087f8822f092c38240bb90220dbc3ff406790222a543ce8811060a02ec3ed8117009a019c3ff4117939e2042033c34100ce1ff2089c4b510c5043e25a846a817720442a0818d10210286408879d01761ffc1a083530ffa1ef452e80bd0b5616a43fd880b06ee028205dc04d0176204a033c5a50b52202c2dc82fd102601342e583770ffe009c226816480c7019c03180d585fa0472010c7f50226035408780210716009611e811680430094134810f01aa044c3db88c11056089c3c8888506a60d441a087d71022216405e820d0b96086434181e7017a083410c868911ba1a2c30986830d360bdc27e852b02d600840978559083e052c19b833305220d7c5a18170822f04ec20383bc822703540878269004a1fd4089882b022e22ac20c81290702216417b84fd0a5604fa094c3510b6e04a209fc3d3109e04be1068954822f044c3fa80d5021e09a401287b7025e04fc19385b7077a065c08b8a73000a017c13281bb039a2df4215842e827f1edc097813b83aa0ef2097c82b0702216417b835306a21f5c40880bd039a155c10689e502d504a619383bd022e0754002800f0446017c1324113869e0352087c7f505da035601287b701aa21b2085c68b0d121b6446e8b5a81ab013405d88c0804b1fd401280d510d90426146846881c71abc1d740d5809a2a6a055c4330de501760a68149086901261548031865e166c19a402d9046037441640298b6e16c40018867116a013429a80290fa2000c43388b50236013401688250bde1e142de81b705ee0d9c2e5804d0bde1ccc39f869b0e6e23642f1815508c100b601483590fa100a60018867116a046c0168029104900b60018867116a044c114800310ce22d4026853504d222d42f785bd0092214c0898031021603540848141012a00b2018c8b50bde16f439f890d11b2044c02e810f01561c3c071805b028a069c16c895d01060b2411e8265006211ba055c5ef0b7a0124429873f121a23643998737022621e43c2827b101602ac4ae83af05aa0b341b8844a8157076c2f781a7015602b418683130b360bec1058b79088d02ae14d814480931cfc48688d90e661a6c2f787ad0092058447a405d8252253c1af83af034e050c09f805d015a)))) (q (q (ReplayFast.packedGroup 6 0x72e10b8ba082a7054c1364117889a045a019c013006506fe418883b002e1e820dec5b9009a2a2a061c3dd01862752019c011001200cc395417182e200fc12941b787a60ed20d4c28704d5069614382c0801b0d6c00641a385d200320cec2a30019065e16d800c80d70a1c0354191850e0a020c6c28705090616143821e83031594006417f869200320bac2e5001905c61a6800c828b23ec52c414386c22622053c143014e05120b2c41b104504ee09d8733030904ee385877e821f0d5c006404587b20fc200fc01b0f72007c3d2810f069e1e7c1a087a305ee172c1a98799060a04ec0fb81e50f621ebc527804482770c144c085ab0f361e841bb8ab0821f006c3dc801f0f4a0d3c3cf8351001a08343db83410f4603a617b832a80371d5c2e980e903761ebc2d783830f6216943db852f003503a62e9813b0ba2158c2af82e3051a059400587a501d2043a0b2c5630abe0b8c14685d3059616042f689cf0b620c843db87a101d21e9209dc9cf0f6d043e2d887a081d3007c3dc80e90aca00342ab801f0f721d5c3d38383008627243cf873506b2235c4a184830f3103a62af856305c61ebc2b2800d0b9e155c146838302be27e427e804302761e7c0638359068a03642b389a30bd900f62af85630079007e02981bb009a17bc1d2801f039a155c2af85650ac6003401e80e90f3e0d143d185cb06ce26443cd8301022614d418f85bb07921ccc34d8737011217843d08567047e08ba074c3d50099007e02685ef0a5216ec39a89430e7e236439987370e16089434d84fd00a606ec22b83a50f4e07342ab855f0aca158c4c6850d001a00f400f81fb079604c410189b7021e1e7c074813b068a1e643d182cf06ce02241d8803880630dcc475869b0e720ac40184163904a22cc41e8a210fdd05860dd8b9282bb02dc1f4415992ce0032062c0c5115905563d880171149054e4be824482a301543ef414d846608c43e6414b85fa0ddc4cc40f9860a03e43cf814b0a821f742d48825172e2a020a5c14b01f21e7a0a5c5b90b4a20b402688190b56205429585a9104a2e5c3ee898105da07943718823044e23c45c64149817e27420a0c55f17c904ce02a830881f3085c07c412f867e003207cc5ab01f1049603981bf0346008a07cc815139e16e4026881901f20ddc1fc40f98b72013440c85a9104a0c144c08351004e1f745e0800c81b70d4400640c195720d443df836b0019023e52c850a80f7124440b40518e7a1afc39f861700a20fcc047812480cb08942298901093e10e201dc03b041e01ea01dc07b00761c2c5a6403b87c614d401d89a10d7e082201dc9e907c614d427e851d056e07ec2e083e309fa14d439987350e7a089438589430d7e00ec28e850d07de2f242ad843f01f20802014c4fd0052107439a894302521cfc46c8be10e661c2c4f482250a6a257416a806503f60a5455f803880cb14d40998029083a1ccc385873f121a1cd44a188d917c2029412d8064810304cc014841d0e661c2c39f890d0e6a250c46c8be10a6a029403284fd025227a4112881b0102257416a803903f6096a040c41d0e7e23645f087dd121a14d4071813f026600a420e87330e161cfc4868735128623645f08535014a019427e81bb0ba2155c0b5850d079609341d9879f045211aa032c53509fa04a403288ad0352208c2d880da80cb21d44f4805300ca02040d48822814b13f4399870b0076115c06e828a805314d401485bb0e6a250c20b8398805313f429a85bd0e661cfc39a870b11b224344a1803b17c204a44ae80e305aa00a40528879018222d41b3885306960d143e88019104903060d681d906c20542052c5af05aa030409f80a500de22b2052c4fd025210dc037883b10ea122c052882281831fb4037c31f02bd00a6014806f0fde1f7c2d7836d0fed01be01480c100de16bc452883d04520764594882480df04fc0978845086e0d9c052806e827f07641b681e3105903063d087b106da16bc3dc4029818200a42db87b0814b0834052413b8f5e0c7c3d841338a6a0b344ae412f8fca20cc01487a6825b15642ad8432825314d418e412789fa14d401d84210cba109c37d84350ab226340fd823513d2147c2b484d481fb00a4060c5b70fdd01be4a9882e80730f8c28e82b70076030401c866108aa01bc07cc47d032210e2073c55b0ab2235c29a83d315461192070c2691085033e298840e8177172c19980fd029502d622784ad08b502c61e984630db61b5c32888dd038a24bc10781fb0ab60a640a58174814306f40e5406792ca073202cc35304a60d4c1ac88190696211c1a1886c804b0c7c4c1401d86ee0e12006c0590ff2019c00687fb004a202400e853507ee1ef204dc8cf1689007600e83530ffd022617e83770b960ccc548821c80b3248400ec08900ce00743fe8059001a1fec04d85bf0e7e24345a289088137007409f405980b2022640480258376009202cc067003a1ff400687fb10021d8c1a587bd0ce62d1434586890db2237402c85570905016603385ef102600743fe834b0f7a19cc065800d0ff62d1434586d90ba212ac50c85af1015007602c800d0ff600741b082fd0d5223ac18d87370d36026c04482fd06aa05544cc854d03c2039a04dc0670bde02261c1881280b3019c00e86ad033a272200ec01d00b212ac0c48233037608c452d88090a8a) (q (ReplayFast.packedGroup 6 0x21b442e877309fa14a401883fb057a17a45048591148e060424d84a902f2049c0004031831208cc5234015804615cc2af81cd015617b42aa85d10672005417985910806019408c40158ae602ac2f6801500620c8200ac55f0ae602ac2e88231000212ac2f68555067216c41c181cd004604640738015108614bc0928b611029049601185b11086039c1c1810f023f0f4c01d401581560e0c2b980230abe07342f685550672046407382c50b6205cc00a83e3089a11042e88231000212ac2a2811f110a1e440c380f9021e0f4c27e852b05d60fbc23286b8823f02ac1c185730046157c0e685ed0aaa0ce408c80e7058a16c40b98015023e0f8c220839f03421744255852f0b821c0439e80ad0d7e2c6c09e411f8ae6008c2af81cd015617b42aa83390232039c2d88383003606fc00b807110d90466455808d10c902ae2af8573023101962af8591036626bc293854501ce11342e98023070617b41f185b1080615542e88339033a06442558231073e07ac2498183062e02b438088851086216417e845d160e0f4c27e86d1161a01942ad80aa823317442af82bf058e16342c8839b004609e41c140e7804616bc4598383035a272439f8735121a250c08c823101fa00040738b45104904661ba85d081fb06241198a0481cf043c4a183830b5e1e1401188b30abe174425580e7125d03e607c882a809b013443640f78fbe1fd404b87dc81bf046403bc12500ee0d143f0407781be1f7c13480770fda037c3ef80f70376043c08f80e501fa11cc1e5803a823f037c3ef810f02921e6c0d8811e81ef052403b87ed04521e6c0d880df0fbe043c29a85c10e7e236407b811f805217bc2d8803e81ef08a43cd811f14ce03da08fc5ef01ed037e03b87ed01be0c7c11487ef03f21e6a06fc0770fda037c072879b06c20bf40a48535023e00d4099803e82930d64000407788ae049406e803f00ee04ce2d787ee824f170439a894311ae0f4c241809302520574288407786b2000408c85350b821cd44a188d700ed04961a787e28233008c3fa411781ce120a03bc44d0ebe1f941e989d10906116c05a80c9016e12bc03b83e9021d03de1c1803e81c71674284845e819b08340668535012e03143ef859f036e03f2066c20d000614d4062834102ed03161e9831112aa1a2c2ce86d9135102e601f845701ba14d405c85c0818313f413440b9841a1cd44a181c5012e09a441840af81960342022c1890089029e1a58000810f032c0dc40578e6a272201fc057007e20b202bc29700ad02160d8800080af015c3dc406d8a4e14a416582210b2500c60ea8470800300c43e18341000100c601187d7136a1cfc4868001074a0302000c7c5014e1f6403680230fae17bc04280b90e7e243439987370002178c4cb85cb0f860d1447e87be800300c405387d9018a15ac05781a70f8a01b401187d7010a1cd400084010f9e250c399870b0f8e13240c583f107f60c7c11484410fa21e64043803b07c6132c0da83cf0356049a062c0af034e1f1405387d900461f5c2f780850062000420087cf01721ccc39b84fd0bca031c26487d1063e0fc205cc7c5014e1f6403680230fae17bc01880010f9e02e43df83cd026102e63e280a70fb20d9c1ed40af8f8a029c3ec806d00461f5c2f780310a52038c1b68028814f008c3eb803100021f3c2d787d102be08a43cc80710b621f02042c023136a1f5a036c00103b21f3a018c06d00461f5c1c183150fb2021c3e8400180621f141a080010f7e2ae4018c0af08ae03741c187d880031f0c01187d7014e1f0c17b80af00461f5c3e3875b0f8a26d4399873f121a0ea406689ab017207f404280010c8e1984018806d84d21f02018c69b11d60bdc1b0831b046e01b401882b1029e173419840af815e1f1422b80dd0fb2008c3eb89b50b5e1f4412080a4815f0d043e180230fae0d3c3df80a7936a1cfc486836b01b5027e05783ec80d30f941fd83d90931015e034848f0fb206c443780231182036c1a78057105901a6053848f0fb200fc416809f004623040f187f711121e541a281cd10b60d3c2ab85630abe21bc10189d705a2126c03487090b46121418a884517be22d2034c2d111b219ec1d586e505420a741b28363084a01a413b8432814f00fc087882c813f008c460803f105a078c06287f680af0d0c1a0885a807f008c07b88c0805f11ac01783df080a095c1e88b0507c9009e23b8594804700fc12980570b8a027c4c08023003e16ac2d4815f01b609fc08b812b0e0e1b640538149004d029e3f781331079015e01f82530046079413f8057003e02fc182803f04a6036c08b812b0e12243406880a6822f083405340578b56015a053c34f01f1015e011801f007e094c0f2827f03ee009c1a987d0804f0d3c1a980f90f821d6c08b402388f216e4011836f04a5008e10b8027063216942e2805708f6008c1a08a268047085c2e2805708f6074c09280270632008c05385a90231029e0028061014d009e10b81bd1302171404f805708f60d7c01381db071a072c3ef80f902e216a40e7883c83b7085c0de81d31302171402b847b024a1694165801507ca12942d484e283970e343ef81cb0b5220f2092c0730342008a02bc1d305e2162c09280148057074c02b82f1005506f62d281bd04a501265c78049006507660c081cc8397081c0e541cf8406) (ReplayFast.packedGroup 6 0x561e980c90c0e02c402384af002900ce1e985cb051e156c05d80150192011c303403187a613f417e85cb038a04a449781fb051e156c0a5869f0daa18a405a8488804f0d3c2a288230f0221d442882f710760ddc27e804306d6156c34186890d3623745cc80ba8007002c1a980010026036c1a0855f069e073401880030066009c41180ed10a1009e00583530002004c01880db000600cc1a78087104a0f8c01380f10c91009e005855f039a008c1a783530002004c0188003001200ac0e9803705e209e40134037800601f403980b30486003c0038061146900ce1a980010abe07341a787dd006e1fb2018c0db06820d4c000855f039a0d3c004803f006200cc40a883b006f032c0664033801200fc1a7835300020d0406d83a5006600dc03d88250b960bf422684fd020a170201bc0cb02ee0c3446680568067157c1a781cd012e208a018c0310066208c4288a150e8a2baa019c13b0066033c40b4033819601fc0ff89770d06176423f4031848e008640a817716da278a009c3f90016157c1a781cd01b603e417b80231156032c10680c48017008c0058b6f103a08cc1a980db06820d3c000885901f2083417b801303a6104c11488ab01960312009c023069e03e41a0885905ee036c1068353000210543c88885001200fc00f80bd06221a0c34586890d36190436c88dd0026073445580c3094602ec219837706f20dec4218425009e0082009c4ff0ab2143a005c013091a002a00ac331066609cc02e400b8016036c1a0834f040612841fe8a6480170d3c009848d10ee299400a800b003e272439f890d06820d4c2508a590001002e005800306a605b453780010037026c4e4401584d229bc56a80da802706040098269040a0d3c56a81408027158c0c0855716a2083400d400b837608a41d3400980460024009855703020d3c005828d16de0f540a0400b802a002400581670091006e1a78a64802b173c009c009002a008c0e6834f0026095c2e884ab0312053424383830b5e2074532852f16c203f2009c0090036074c0e68023069e00540848013095608cc0a68487103a299406585af01fa286401888d710ee1cd42e08531070500c61a78a6500462074001838314de036c2948ad480270024009801b0046002c15f82f1010616442ca82210bd618bc13c401b8012073400d80330026070c018801b0066002400981c302120d3c0e68015004608cc0a68487103a29941c1852904aa0514106812f0a1500ce00a802304ae0e0c2d785d1031203f42d8881d00e229ba018c02300160f9413e849880270b8451940098012123400940178fc6005c3f64013802a004c00481cd070600c42d885af14de03f4255816d00460534226818714ca0164087403180121742009c009002306242e84009806600542b18011001200c4523828d02be0f9c01b8864802300cc0118b6f051a06240af83e7006e22aa004c3830a5206042b185570066005401d820d0b821cd44a18067002600240088041125e1cb2033c113125e059201dc3830aae14a45a840378882019a019c015004600dc13e828d0076158c0c08965140a00cc114848100b20e0a01dc037045a174201bc023006e110416582f30b6200ec114804906520464033c3830ba2039c2ab83e309fa14ac1e98a7c80b3047c40e404982d217b201dc01b006e0bcc165825705a60e0c00a80230092159c2d785ed06fa0ca40e681d90aae16242c2803b095200cc03340498706008c024886d09fa031c2d78866809316bc00d803704ae005401982f305960b4c1c1802306fa07340ec89f90aae16042c485850bda0ca401dc19f01060b0c01d849302f605845bf816301ee2e5c424884280770d640324037802a00dc2d785ed0ace15ec0248059010600ec1dd81c1032a2824254803280770e0c011801507f6042411980fd0076207202cc0370b5e17b402485670b620e0c00a802300b20fec08484ab046208cc0a681bb01fa2074004816d14de00cc09d844d10ee061c1778a1314ca01ac087405980e600dc2d785ed009215ec2d88383002a008c0d383bb0142070404c809514121744000801b006606042bf801709520164032815301ee01b45cb816280db20540ff8151050501961a280d902b5016620d8823114a06fc52780f28093159c1c1802310da219c01dc4fd018d00de00a803700ea012401883fb034e0744050806510ca019c02c803a80cb000400d802310da0e0c2948457017e01941ca81bf0b821cfc30b812101f6039a032c45711aa16dc0118498809300dc00a8049002e007c18781d107f604242558233029a03f400980090022113403288d5063201e2032c39514de061c1a28a64809300dc00a80490452074424383fa809300dc00a802300ca012408c841b1156208c243839507f620ec15e817f00da2b52032c0370706005401185570ac60604019803b072a016420d88ab1046010c41d4059867627e201dc5b111a900de00a8023065200dc08c81bb039a08a40ec83fb0ac606640eb817900b227e40194037870600540118065002e007c1878037031208cc07e881d0a5e02942e040378706008c0328017003e0cb419483fb057a05cc0e481390bd2164415382c30002039c2c985570302149c13c826503e20f8c226802309fa0f4c1f5888b14fe29f401d8037095e022c4218101040101961c180150046))) (q (q (ReplayFast.packedGroup 6 0x205400783cf07ae004c13480c113d22c540ee83e3136a1ccc38589e9044a14d4025803901ea0142009ca7500aa027c1e2400f81821432006c00706820d4c000800b8492023a003c02300060624004803f009a003c00580130bde001c40a836d001a007c4d987330e7e1a6c39b88d901120ebc00a8816801b00c40064007801a001c018801e800f002401f8023009a004c001800d039a0604005801710661dac09a800702ed005e2f7818905ea0db4088837f136626fc0008733015a0d2c34d8737004a02244294013800600340e6818100460624004803f009a003c40c820d056a093a006c00b0046000c004803f009a003c009881910ca20c405c800d00022d1415a88fa802717bc02980dd011a046c411883b06da04441bf800102aa0f640ab400b8046002401f85b70016004c00b80530236126200bc009007e008c00985b7001e013440c886510ce113400b800d0002032c15a811c802f004c432800f1032002401f802301720132009c023001200fc026800f039a155c0c0801310320ad41494013801200fc0058229003e000c0e681810aae008c0c4804d001e17bc4d987330e7e1a6c39b88d904d214bc00983670b962a4c1d684c90952051c19a833305122c8a00ac34b0109004e2f78013036200041a58131102d004e2f781310101002e00181130026003c004803f0046002a008c0110005004e0078009007e008c02680030312044c013400b809a004c08a800a802700b440c400f801200fc011804d0006004c007818907b212a41ac8001080a005c022831f0029005e000819500ca0056081841a801f008c009800f001200fc20d804d06b2040c000400f8026000c0c485d10aae0d640008345021e003c004840501b200fc011804d002a17bc4d981b107321cfc16888d9121a01dc1d7813f068e00a41344015807e008c026811b0246219c15a8019106200545a78484802b10440f88303062e03ac1cb823903de09945a0818c8027000c0c48009003e004c11480ff005d004e00f800303120d640008345021e003c004803f0046013424d8053083621743b98015002e004c0f880d3056a006c180826f04ce016c11d401b89fa049a00bc3d9061e043425483f1032a056a009c0030312048c2e8855706b20004087849b10ce1dcc42e82b50025005600181890ba2155c0878009007e008c02683030875004e22683d30a2a1c24383867b0db223e4491845b019202dc0b7829f04ea09dc233400f801200fc011804d000606240078013021e17442ab858907ca0fec157839b01be0054010801e802b000c0c48013001e17442c483fb055e0e6c06f83e50b0e160c2ab83590002043c1648009007e008c02683c10a76005408383030e8e08ba009c009007e008c026802b0036004c00681750002005c0bf85370232170406e80bf0e7e206448686808027002401f8023003600ac164804d0026206408a8864802700fc2f780dd011a00b41a58012803700ac01180030312002401f804d001e0b240e681810b120fec157839b003a17bc4d9801b0e7e06c446c8001075a0d2c1b38817031e1f82015c01f005600c6114815e8057002401f8023009a000c0c4802780a6206443280b902b1003e04c80030312003c1ac802703ae06540cd84a8804f000c0c4800f0ba2161c2c485830aae043c004803f0046013408d81c105be0aec06f802107ce13241ec802701ca11b2013c0530836219c22683c9045e0f4c21e40218452064c20d400f857a002401f8023009a003c08d81c10392065c15c8493004208a4029881901722192010c00303120cf42538026801f000c0c48009007e007c00780210336009e1f385890ba10086011804d01320e6c0d181d7069605f458881a90039003e04c800303120e4400781d702f212a200ec8190fc60c0c4a388cf06d1003e0ca84a88007002401f8003007a0734007401b8bde0e6200cc14305fa00d200ac5ef03e5004e10689730001003e2e882310002002401f80230006013400580dd001e20640658092801f000c11880010956002401f8023009a0ad43b9885d021e24e446b8943022d002e02688650232106c411878110ea014c003c019014d000e01180030a4e001c5b7800b05da165412b881d0a560c92005c023000e000c29c87f4800f14d4001c00b0a8a157c1a9800100260d0406d8003003e001c00788fb011d003e0e6834f02ca206c3b38817017e25bc058400781b60d041a980010abe07341a783250b821cfc39a890d11ae250c04787dd02ca02fc565400380160d4c000801300060c5400d832500120fd4179802b00360b2c1e483f505e6157c0e681c704e20e8419281d301b60d041a98001069e002401f81ed004208bc2c5800703220694007820d08161a0c34d814b0a15003e40b85cb06ee028c4f04007830a003c00380ef00c204f4078801500020834205868311d615bc285401b864a036c2af834f030a0e840e38341001200fc2c882e1032209a4010801502ee2d7200ac8170b960072001c00b06a6000400980db0682157c0e68009007e000c000834f0b6e009c00a8815081a05dc06b834f019a205200ac34f074a006c3b3881b0a8a01ec17e837707a600c437f87090e0e1c0c34d867b0296018c0198015041e035405d8443006d005617e83770296018c01983d30b960a8400a80d50176024401bc4af0845) (ReplayFast.packedGroup 4 0x8c00680db07b212a400e8441059600442ab85890b0a16042db80a9071e0b4c1a083bd0002067c4d183a30586001402f826d0036005c29783e1045d005e00b8bcd041a05dc1954017802e170439f873d121a1afc51d8018803b000c0c48975003a001c01180030312003400780690386069c00a8001003e0d3c06d801b069e005c2e0873f0e6a243430b88d712860484078894b1762006200ec02300060624006800f00d2001c293852f0565006e00b85c10e7e1cd448688d712862ec4411807f0fd9006641188db1075005e05f80bd104500561a98006801f001c1a98015061e001c1a78023001a036c000800f0002000c003834f00120054187800d01b6126c01f80170682004a00bc00701b608341a080e90a1500560118003000e036c1a7800d03a601141a98001001e002424d803f0682004c10682490815004e40d876702ca205c41285cb089a0f4c29a85c1013a1cd406480b711ae250c56f86031246120c2ac8430801f03e445988ab01962b14057400d806201bc003834106a600040e68557069e036c0118009007e007c00680f910b222cc05e820d04321a2446e816b004603841bb8136801b000c003834f001200fc00f834106a600040e6855701b6126c006881b0ece205c41289b50a6a1ccc39f873511d61c2c30b8943035e)) (q (ReplayFast.packedGroup 2 0x2ab434186890d361cdc46e8005025604b407087510bea0222005c341000d0016003834f001e000407c8023001a106406d820d11560f4c068810b0d161a2436c88dd01c6144a000c007068200140068009007e003c00f8003000e0d3c00a800101b6126c0058012800b0054004800f003e000c0c48007069e) (ReplayFast.packedGroup 1 0x8c004803f0006126c0c48007074a036c1a7800d001e007c000888501f222ac106800b10b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1862849 : (runProg 6 (evenMask 217) (s1862849,get4 s1862849 0) p1862849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h36 h44 h48 h50 h58 h59 h92 h94 h100 h120 h122 h123 h125 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1862849 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4003,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z876,(R u101 Z1889 101),Z3325⟩,⟨⟨(R u71 Z332 71),Z4093,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1070 u69 69),Z2201,Z3548⟩,⟨Z512,(R u57 Z1251 57),(R u57 (R u50 Z2497 50) 57),Z3776⟩,⟨(R u94 Z697 94),Z1580,(R u120 Z2888 120),Z3921⟩⟩,⟨⟨⟨Z61,Z4024,Z61,Z61⟩,(R Z913 u114 114),(R u37 Z1913 37),Z3382⟩,⟨⟨(R u1 Z392 1),Z4130,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1102 u30 30),(R u37 Z2291 37),Z3594⟩,⟨(R (R Z569 u28 28) u44 44),(R (R Z1366 u28 28) u59 59),(R Z2618 u59 59),Z3824⟩,⟨(R u71 Z748 71),Z1603,(R u57 Z2928 57),Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4045,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z964,Z2011,Z3437⟩,⟨⟨Z454,Z4166,Z454,Z454⟩,(R u71 Z1169 71),(R u126 Z2371 126),Z3663⟩,⟨(R Z596 u92 92),(R u126 (R u94 Z1530 94) 126),(R u120 Z2691 120),Z3866⟩,⟨Z791,(R u37 (R u1 Z1672 1) 37),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z3963⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4068,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1008,(R Z2142 u58 58),Z3505⟩,⟨Z480,(R u120 Z1217 120),Z2418,Z3719⟩,⟨Z653,Z1554,(R u120 Z2783 120),Z3900⟩,⟨(R u1 Z823 1),Z1765,(R Z3233 u59 59),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4008,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u50 Z880 50),(R u101 Z1895 101),Z3331⟩,⟨⟨(R u7 Z340 7),Z4101,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1077,Z2255,Z3568⟩,⟨Z520,(R (R Z1309 u28 28) u30 30),(R u50 Z2544 50),Z3783⟩,⟨(R u7 Z713 7),Z1585,(R u120 Z2901 120),(R Z3925 u48 48)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4029,(R u65 Z66 65),(R u65 Z66 65)⟩,Z919,(R u101 Z1936 101),Z3388⟩,⟨⟨(R u65 Z424 65),Z4135,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1132 7),(R (R Z2325 u105 105) u125 125),Z3614⟩,⟨Z573,Z1447,(R u50 Z2649 50),Z3835⟩,⟨Z759,Z1626,(R u123 (R u121 Z3028 121) 123),Z3947⟩⟩,⟨⟨⟨Z155,Z4051,Z155,Z155⟩,Z971,(R u120 Z2057 120),Z3446⟩,⟨Z458,Z1182,Z2382,Z3670⟩,⟨Z602,(R u126 (R u94 Z1535 94) 126),(R u37 Z2710 37),Z3881⟩,⟨Z797,(R u101 (R u65 Z1698 65) 101),(R u57 Z3117 57),Z3967⟩⟩,⟨⟨⟨Z267,(R Z4072 u48 48),Z267,Z267⟩,Z1019,Z2161,Z3510⟩,⟨Z485,(R u120 Z1224 120),Z2463,Z3733⟩,⟨Z663,Z1558,Z2817,Z3904⟩,⟨(R u65 Z840 65),(R Z1814 u100 100),(R u123 Z3255 123),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4014,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u50 Z884 50),(R u101 Z1901 101),Z3336⟩,⟨⟨(R u7 Z344 7),Z4116,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1086,Z2262,Z3574⟩,⟨Z526,(R (R Z1313 u30 30) u58 58),(R (R u50 Z2565 50) u58 58),Z3791⟩,⟨(R u7 Z723 7),Z1590,(R (R u120 Z2909 120) u128 128),Z3933⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4035,(R u65 Z71 65),(R u65 Z71 65)⟩,Z932,(R u37 (R u7 Z1962 7) 37),Z3424⟩,⟨⟨Z443,Z4142,Z443,Z443⟩,(R u7 Z1141 7),(R (R Z2353 u48 48) u62 62),Z3620⟩,⟨Z579,(R Z1469 u30 30),Z2656,Z3854⟩,⟨Z770,(R Z1630 u30 30),(R u123 (R u121 Z3038 121) 123),Z3952⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4056,(R u36 Z159 36),(R u36 Z159 36)⟩,(R Z992 u28 28),(R u57 Z2074 57),Z3458⟩,⟨Z467,Z1193,(R Z2404 u48 48),Z3707⟩,⟨(R Z625 u5 5),(R u126 (R u94 Z1541 94) 126),(R u101 Z2736 101),Z3888⟩,⟨Z802,(R u36 Z1725 36),(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128),Z3972⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4082,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1023,(R (R Z2168 u105 105) u122 122),Z3519⟩,⟨Z493,(R u120 Z1228 120),Z2479,Z3746⟩,⟨(R Z673 u30 30),Z1563,(R u120 Z2833 120),Z3908⟩,⟨Z864,(R (R u36 Z1842 36) u44 44),(R (R (R Z3285 u48 48) u56 56) u62 62),(R Z3992 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4019,(R u1 Z38 1),(R u1 Z38 1)⟩,Z902,(R u37 Z1907 37),Z3341⟩,⟨⟨(R u71 Z368 71),Z4122,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1095,(R Z2273 u100 100),Z3579⟩,⟨Z545,Z1341,Z2604,Z3820⟩,⟨(R u71 Z739 71),Z1595,(R u57 Z2924 57),Z3939⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4040,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z945,(R u101 (R u71 Z1988 71) 101),Z3432⟩,⟨⟨Z450,(R Z4150 u48 48),Z450,Z450⟩,(R u71 Z1158 71),Z2366,Z3653⟩,⟨Z590,(R u94 Z1475 94),(R u50 (R u36 Z2663 36) 50),Z3861⟩,⟨(R Z782 u48 48),(R u94 Z1635 94),Z3052,Z3959⟩⟩,⟨⟨⟨Z179,Z4062,Z179,Z179⟩,Z997,Z2126,Z3477⟩,⟨Z476,(R Z1205 u56 56),Z2411,Z3713⟩,⟨Z637,(R u126 (R u94 Z1545 94) 126),(R u50 Z2760 50),Z3896⟩,⟨Z808,(R u50 Z1729 50),Z3220,Z3979⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4087,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1046 u5 5),(R (R Z2191 u44 44) u59 59),Z3531⟩,⟨Z500,(R u57 Z1244 57),(R Z2486 u128 128),Z3756⟩,⟨(R u94 Z681 94),Z1568,(R u120 Z2839 120),Z3914⟩,⟨Z869,(R u37 Z1882 37),Z3319,Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4004,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u50 Z877 50),(R u101 Z1890 101),Z3327⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4094,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1072 u69 69),(R Z2218 u105 105),Z3563⟩,⟨Z514,(R u57 Z1253 57),(R u57 Z2499 57),Z3778⟩,⟨Z705,Z1581,(R u120 Z2889 120),Z3922⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4025,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z915 u114 114),Z1931,Z3384⟩,⟨⟨(R u1 Z398 1),Z4131,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u94 Z1104 94),Z2299,Z3595⟩,⟨(R (R Z570 u28 28) u44 44),Z1384,(R Z2619 u59 59),Z3825⟩,⟨(R u71 Z749 71),Z1605,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3944⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4047,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z966,(R u36 Z2024 36),Z3439⟩,⟨Z455,(R u71 Z1172 71),(R u126 Z2372 126),Z3665⟩,⟨(R Z597 u92 92),(R u94 Z1531 94),(R (R Z2697 u100 100) u114 114),Z3868⟩,⟨Z794,(R u37 (R u1 Z1677 1) 37),(R (R (R Z3078 u28 28) u44 44) u58 58),Z3964⟩⟩,⟨⟨⟨Z261,Z4069,Z261,Z261⟩,Z1009,(R (R Z2143 u44 44) u58 58),Z3506⟩,⟨Z481,Z1220,Z2430,Z3721⟩,⟨Z654,Z1555,(R u126 (R u120 Z2793 120) 126),Z3901⟩,⟨(R u1 Z825 1),(R u36 Z1773 36),(R Z3234 u59 59),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4009,(R u65 Z25 65),(R u65 Z25 65)⟩,Z881,(R u101 Z1896 101),Z3332⟩,⟨⟨(R u7 Z341 7),Z4102,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1079,Z2256,Z3569⟩,⟨Z522,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u50 Z2551 50),Z3784⟩,⟨(R u7 Z714 7),Z1586,(R u120 Z2904 120),(R Z3926 u48 48)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4031,(R u65 Z67 65),(R u65 Z67 65)⟩,Z922,(R u101 Z1937 101),Z3390⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4137,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u7 Z1135 7),Z2329,Z3615⟩,⟨Z574,Z1459,(R u50 (R u36 Z2650 36) 50),Z3837⟩,⟨Z761,(R (R Z1627 u28 28) u30 30),(R u123 (R u121 Z3029 121) 123),Z3949⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4052,(R u36 Z156 36),(R u36 Z156 36)⟩,Z973,(R Z2059 u100 100),Z3452⟩,⟨Z459,Z1183,Z2394,Z3674⟩,⟨Z605,(R u126 (R u94 Z1536 94) 126),(R u37 Z2712 37),Z3882⟩,⟨Z799,Z1712,(R u57 Z3118 57),Z3969⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4074,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1020 u92 92),(R (R Z2164 u105 105) u122 122),Z3512⟩,⟨Z486,Z1225,Z2468,Z3739⟩,⟨Z665,Z1559,Z2824,Z3905⟩,⟨(R u65 Z843 65),(R u36 Z1822 36),Z3257,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4016,(R u65 Z33 65),(R u65 Z33 65)⟩,Z891,(R u101 (R Z1904 u69 69) 101),Z3337⟩,⟨⟨Z360,Z4117,Z360,Z360⟩,Z1088,Z2265,Z3575⟩,⟨Z529,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R u50 Z2566 50) u58 58),Z3792⟩,⟨(R u7 Z725 7),Z1591,(R (R u120 Z2910 120) u128 128),Z3934⟩⟩,⟨⟨⟨Z88,Z4036,Z88,Z88⟩,Z935,(R u37 (R u7 Z1971 7) 37),Z3425⟩,⟨⟨Z444,Z4144,Z444,Z444⟩,(R u7 Z1145 7),(R u126 Z2358 126),Z3645⟩,⟨Z581,(R Z1470 u30 30),(R u36 Z2657 36),Z3858⟩,⟨Z772,(R Z1631 u28 28),(R u123 (R u121 Z3039 121) 123),(R Z3953 u48 48)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4057,(R u36 Z160 36),(R u36 Z160 36)⟩,(R Z994 u28 28),(R u57 Z2076 57),Z3469⟩,⟨Z469,Z1194,(R Z2406 u48 48),Z3708⟩,⟨Z628,(R u126 (R u94 Z1542 94) 126),(R u101 Z2742 101),Z3889⟩,⟨Z803,(R u50 (R u36 Z1726 36) 50),Z3211,(R Z3973 u48 48)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4084,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1025,(R Z2169 u122 122),Z3521⟩,⟨Z496,Z1229,(R Z2482 u128 128),Z3752⟩,⟨(R Z675 u30 30),Z1564,(R u120 Z2834 120),Z3909⟩,⟨Z865,(R (R u36 Z1843 36) u44 44),(R (R (R Z3288 u48 48) u56 56) u62 62),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4020,(R u1 Z43 1),(R u1 Z43 1)⟩,Z904,(R u37 Z1908 37),Z3351⟩,⟨⟨Z386,Z4123,Z386,Z386⟩,(R Z1097 u30 30),Z2276,Z3589⟩,⟨Z546,(R (R Z1363 u28 28) u59 59),Z2607,Z3821⟩,⟨(R u71 Z740 71),Z1597,(R u57 Z2925 57),Z3940⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4041,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z947,(R u101 (R u71 Z1997 71) 101),Z3433⟩,⟨⟨Z451,(R Z4152 u48 48),Z451,Z451⟩,(R u71 Z1161 71),(R u126 Z2367 126),Z3654⟩,⟨(R Z593 u92 92),(R u94 Z1476 94),(R u36 Z2667 36),Z3862⟩,⟨Z785,(R u94 Z1646 94),(R (R (R Z3073 u44 44) u58 58) u59 59),Z3960⟩⟩,⟨⟨⟨Z181,Z4064,Z181,Z181⟩,Z999,(R (R Z2138 u44 44) u58 58),Z3500⟩,⟨Z477,(R u120 Z1212 120),Z2412,Z3715⟩,⟨(R Z646 u69 69),(R u126 (R u94 Z1546 94) 126),(R u50 Z2772 50),Z3897⟩,⟨Z811,Z1730,Z3225,Z3980⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4088,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1054,(R (R Z2193 u44 44) u59 59),Z3534⟩,⟨Z503,(R u57 Z1245 57),(R Z2487 u128 128),Z3757⟩,⟨(R u94 Z684 94),Z1569,(R u120 Z2841 120),Z3918⟩,⟨(R u50 Z871 50),(R u37 Z1883 37),Z3321,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4006,(R u65 Z21 65),(R u65 Z21 65)⟩,Z878,(R u101 Z1891 101),Z3328⟩,⟨⟨(R u7 Z335 7),Z4097,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1073 u69 69),Z2250,Z3564⟩,⟨Z515,(R u57 Z1254 57),(R u57 Z2503 57),Z3780⟩,⟨(R u7 Z707 7),Z1582,(R u120 Z2897 120),Z3923⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4026,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z916 u114 114),(R u101 Z1932 101),Z3385⟩,⟨⟨(R u1 Z401 1),Z4132,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u94 Z1119 94),(R u101 Z2304 101),Z3596⟩,⟨(R (R Z571 u28 28) u44 44),(R u123 Z1386 123),(R Z2643 u113 113),Z3830⟩,⟨(R u71 Z751 71),Z1606,(R u123 (R u121 Z3026 121) 123),Z3945⟩⟩,⟨⟨⟨Z141,Z4049,Z141,Z141⟩,Z969,(R (R Z2035 u48 48) u56 56),Z3443⟩,⟨Z456,(R u71 Z1175 71),(R u126 Z2374 126),Z3666⟩,⟨(R Z598 u92 92),(R u126 (R u94 Z1533 94) 126),Z2700,Z3875⟩,⟨Z795,(R u37 (R u1 Z1678 1) 37),(R (R (R Z3104 u92 92) u122 122) u128 128),Z3965⟩⟩,⟨⟨⟨Z262,Z4070,Z262,Z262⟩,(R Z1017 u92 92),Z2154,Z3508⟩,⟨Z482,(R u120 Z1221 120),Z2434,Z3722⟩,⟨Z656,Z1556,(R u126 (R u120 Z2794 120) 126),Z3902⟩,⟨(R u1 Z827 1),Z1791,(R Z3236 u59 59),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4010 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u50 Z882 50),(R u101 Z1898 101),Z3333⟩,⟨⟨(R u7 Z342 7),Z4114,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1080,Z2259,Z3570⟩,⟨Z523,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R u50 Z2562 50) u58 58),Z3786⟩,⟨(R u7 Z716 7),Z1588,(R (R u120 Z2906 120) u128 128),Z3929⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4033,(R u65 Z69 65),(R u65 Z69 65)⟩,Z926,(R u101 Z1940 101),Z3394⟩,⟨⟨Z440,Z4139,Z440,Z440⟩,(R u7 Z1137 7),Z2336,Z3616⟩,⟨Z576,Z1463,(R u50 Z2651 50),Z3840⟩,⟨Z764,(R (R Z1628 u28 28) u30 30),(R u123 (R u121 Z3036 121) 123),Z3950⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4054,(R u36 Z157 36),(R u36 Z157 36)⟩,Z976,(R u57 Z2067 57),Z3454⟩,⟨Z460,Z1184,Z2395,Z3689⟩,⟨Z609,(R u94 Z1537 94),(R u37 Z2716 37),Z3883⟩,⟨Z800,(R u36 Z1723 36),(R u57 Z3124 57),Z3970⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4076,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1021 u92 92),(R (R Z2166 u105 105) u122 122),Z3514⟩,⟨Z487,(R u120 Z1226 120),Z2472,Z3742⟩,⟨Z667,Z1560,(R Z2829 u56 56),Z3906⟩,⟨(R u65 Z849 65),(R u36 Z1834 36),(R (R Z3261 u125 125) u128 128),Z3990⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4017,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z892,Z1905,Z3338⟩,⟨⟨(R u71 Z365 71),(R Z4118 u48 48),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1089,Z2268,Z3577⟩,⟨Z540,(R u94 Z1331 94),(R (R u50 Z2567 50) u58 58),Z3813⟩,⟨(R u71 Z733 71),Z1592,(R (R u120 Z2911 120) u128 128),Z3937⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4037,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z938,(R u37 (R u7 Z1973 7) 37),Z3427⟩,⟨⟨Z446,Z4146,Z446,Z446⟩,(R u7 Z1146 7),(R u126 Z2361 126),Z3651⟩,⟨Z583,(R Z1471 u30 30),(R u50 (R u36 Z2661 36) 50),Z3859⟩,⟨Z775,(R (R Z1632 u28 28) u30 30),(R u123 (R u121 Z3040 121) 123),Z3955⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4058 u48 48),(R u36 Z161 36),(R u36 Z161 36)⟩,(R Z995 u28 28),(R u57 Z2080 57),Z3471⟩,⟨Z470,Z1196,Z2408,Z3710⟩,⟨Z631,(R u94 Z1543 94),(R (R Z2748 u113 113) u125 125),Z3892⟩,⟨Z804,(R u36 Z1727 36),Z3214,Z3975⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4085,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1028,Z2170,Z3524⟩,⟨Z497,(R u57 Z1239 57),(R Z2484 u128 128),Z3753⟩,⟨(R Z677 u30 30),Z1565,(R u120 Z2836 120),Z3910⟩,⟨Z866,(R (R u36 Z1844 36) u44 44),(R (R (R Z3290 u48 48) u56 56) u62 62),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4021,(R u1 Z44 1),(R u1 Z44 1)⟩,Z907,(R u37 Z1910 37),Z3352⟩,⟨⟨Z387,Z4126,Z387,Z387⟩,(R Z1098 u30 30),(R u37 Z2278 37),Z3591⟩,⟨Z548,(R (R Z1364 u28 28) u59 59),(R Z2615 u59 59),Z3822⟩,⟨(R u71 Z742 71),Z1598,(R u57 Z2926 57),Z3941⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4042,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z948,(R u101 (R u71 Z1999 71) 101),Z3434⟩,⟨⟨Z452,Z4159,Z452,Z452⟩,(R u71 Z1163 71),Z2368,Z3656⟩,⟨Z594,(R (R Z1499 u89 89) u125 125),(R u120 Z2678 120),Z3863⟩,⟨Z788,(R (R Z1657 u92 92) u128 128),(R (R (R Z3074 u28 28) u58 58) u59 59),Z3961⟩⟩,⟨⟨⟨Z184,Z4065,Z184,Z184⟩,Z1000,(R (R Z2140 u44 44) u58 58),Z3501⟩,⟨Z478,Z1213,Z2414,Z3716⟩,⟨(R Z649 u69 69),(R u94 Z1547 94),(R (R Z2777 u56 56) u62 62),Z3898⟩,⟨(R u1 Z814 1),(R u50 Z1732 50),Z3231,Z3981⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4089 u48 48),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1062,(R (R Z2194 u44 44) u59 59),Z3545⟩,⟨Z505,(R u57 Z1248 57),(R u57 (R u50 Z2490 50) 57),Z3763⟩,⟨(R u94 Z690 94),Z1571,Z2858,Z3919⟩,⟨(R u50 Z873 50),(R u37 Z1885 37),Z3322,Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4007,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u50 Z879 50),(R u101 Z1892 101),Z3330⟩,⟨⟨(R u7 Z339 7),Z4098,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1076,Z2253,Z3566⟩,⟨Z519,Z1288,(R u57 Z2506 57),Z3782⟩,⟨(R u7 Z710 7),Z1584,(R u120 Z2898 120),Z3924⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4027 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,Z917,(R u101 Z1933 101),Z3386⟩,⟨⟨(R u65 Z415 65),(R Z4133 u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1129,(R u101 Z2317 101),Z3613⟩,⟨(R (R Z572 u28 28) u44 44),(R (R Z1388 u89 89) u92 92),Z2647,Z3833⟩,⟨Z758,Z1616,(R u123 (R u121 Z3027 121) 123),Z3946⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4050,(R u36 Z154 36),(R u36 Z154 36)⟩,Z970,(R u120 Z2051 120),Z3445⟩,⟨Z457,Z1177,(R u126 Z2375 126),Z3668⟩,⟨Z599,(R u94 Z1534 94),(R u37 Z2703 37),Z3880⟩,⟨Z796,(R u101 (R u65 Z1692 65) 101),(R u57 Z3116 57),Z3966⟩⟩,⟨⟨⟨Z264,Z4071,Z264,Z264⟩,(R Z1018 u92 92),Z2156,Z3509⟩,⟨Z483,(R u120 Z1223 120),Z2462,Z3724⟩,⟨Z659,Z1557,Z2806,Z3903⟩,⟨Z833,(R Z1813 u100 100),(R Z3237 u59 59),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4012,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u50 Z883 50),(R u101 Z1899 101),Z3335⟩,⟨⟨(R u7 Z343 7),Z4115,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1083,Z2261,Z3572⟩,⟨Z525,(R (R Z1312 u28 28) u58 58),(R (R u50 Z2563 50) u58 58),Z3789⟩,⟨(R u7 Z722 7),Z1589,(R (R u120 Z2907 120) u128 128),Z3930⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4034,(R u65 Z70 65),(R u65 Z70 65)⟩,Z928,Z1958,Z3412⟩,⟨⟨Z441,(R Z4140 u48 48),Z441,Z441⟩,(R u7 Z1139 7),Z2347,Z3619⟩,⟨Z577,(R Z1468 u30 30),(R u36 Z2655 36),Z3841⟩,⟨Z769,(R (R Z1629 u28 28) u30 30),(R u123 (R u121 Z3037 121) 123),Z3951⟩⟩,⟨⟨⟨Z158,Z4055,Z158,Z158⟩,Z982,(R u57 Z2070 57),Z3456⟩,⟨Z462,Z1187,Z2401,Z3690⟩,⟨(R Z621 u5 5),(R u126 (R u94 Z1539 94) 126),(R u101 Z2729 101),Z3886⟩,⟨Z801,(R u50 (R u36 Z1724 36) 50),(R u126 (R u94 Z3204 94) 126),Z3971⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4078,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1022 u92 92),(R (R Z2167 u105 105) u122 122),Z3515⟩,⟨Z491,(R u120 Z1227 120),Z2474,Z3743⟩,⟨Z670,Z1562,(R Z2830 u56 56),Z3907⟩,⟨(R (R Z859 u89 89) u113 113),(R (R u36 Z1839 36) u44 44),Z3271,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4018,(R u1 Z36 1),(R u1 Z36 1)⟩,Z895,(R u37 Z1906 37),Z3339⟩,⟨⟨(R u71 Z366 71),(R Z4119 u48 48),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1092,(R Z2270 u100 100),Z3578⟩,⟨Z541,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2594,Z3816⟩,⟨(R u71 Z736 71),Z1594,(R u57 Z2923 57),Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4039,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z940,(R u37 (R u7 Z1974 7) 37),Z3430⟩,⟨⟨Z447,(R Z4148 u48 48),Z447,Z447⟩,(R u7 Z1148 7),(R u126 Z2365 126),Z3652⟩,⟨Z587,(R Z1472 u30 30),(R u50 Z2662 50),Z3860⟩,⟨(R Z780 u48 48),(R u94 Z1634 94),(R u123 (R u121 Z3041 121) 123),Z3957⟩⟩,⟨⟨⟨Z162,Z4060,Z162,Z162⟩,(R Z996 u28 28),Z2117,Z3472⟩,⟨Z472,Z1199,Z2409,Z3712⟩,⟨Z635,(R u126 (R u94 Z1544 94) 126),Z2753,Z3895⟩,⟨Z805,(R u50 (R u36 Z1728 36) 50),Z3219,Z3977⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4086,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1032,Z2188,Z3530⟩,⟨Z499,(R u57 Z1242 57),(R Z2485 u128 128),Z3754⟩,⟨(R Z678 u30 30),Z1566,(R u120 Z2837 120),Z3913⟩,⟨(R u50 Z868 50),(R u37 Z1874 37),Z3317,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4023,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z912 u114 114),(R u37 Z1911 37),Z3353⟩,⟨⟨(R u1 Z389 1),Z4127,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1101 u30 30),(R u37 Z2290 37),Z3593⟩,⟨Z557,(R (R Z1365 u28 28) u59 59),(R Z2616 u59 59),Z3823⟩,⟨(R u71 Z745 71),Z1600,(R u57 Z2927 57),Z3942⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4043 u48 48),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z952,(R u101 (R u71 Z2000 71) 101),Z3436⟩,⟨⟨Z453,Z4161,Z453,Z453⟩,(R u71 Z1167 71),(R u126 Z2369 126),Z3658⟩,⟨(R Z595 u92 92),(R u94 Z1528 94),(R u120 Z2680 120),Z3864⟩,⟨Z790,(R u37 (R u1 Z1666 1) 37),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59),Z3962⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4066,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1002,(R (R Z2141 u44 44) u58 58),Z3503⟩,⟨Z479,(R u120 Z1215 120),Z2415,Z3718⟩,⟨Z652,Z1553,(R u126 (R u120 Z2781 120) 126),Z3899⟩,⟨(R u1 Z817 1),(R (R Z1761 u100 100) u114 114),(R Z3232 u59 59),Z3982⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4090 u48 48),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1067,(R (R Z2195 u44 44) u59 59),Z3547⟩,⟨Z509,(R u57 Z1250 57),(R u57 (R u50 Z2493 50) 57),Z3775⟩,⟨(R u94 Z695 94),Z1572,(R u120 Z2886 120),Z3920⟩,⟨Z875,(R u37 (R Z1888 u5 5) 37),Z3324,Z4002⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1862849 ok1862849)
