import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1186035 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293515) (lf 57349) (lf 57349)) (node (lf 57727649128487) (lf 14227767363) (lf 57727649128487) (lf 57727649128487)) (lf 12101424440460528091144) (lf 109412288176133265261609002)) (node (node (lf 11879456909) (lf 3539321) (lf 11879456909) (lf 11879456909)) (node (lf 62125695639569) (lf 139654620758136) (lf 62125695639569) (lf 62125695639569)) (lf 101553901350691461298487312) (lf 132507124990128)) (node (node (lf 119307817394325) (lf 13087473688) (lf 119307817394325) (lf 119307817394325)) (lf 136901614297269) (lf 6376087635) (lf 1139548160517701820)) (node (node (lf 35736342732825) (lf 139649520484396) (lf 35736342732825) (lf 35736342732825)) (lf 106115691372703) (lf 1585320401457348688) (lf 3178785))) (node (node (node (lf 581639) (lf 3178845) (lf 581639) (lf 581639)) (node (lf 10994736874783114616866) (lf 13422420040) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 745539) (lf 139104127639781)) (node (node (lf 46730922074131) (lf 10200743943) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607889) (lf 745555) (lf 2056371)) (node (node (lf 120409073885339) (lf 102265050841116) (lf 120409073885339) (lf 120409073885339)) (lf 136901614182553) (lf 68725718605853) (lf 9408965512754617893054)) (node (node (lf 88521223381137) (lf 139650057355316) (lf 88521223381137) (lf 88521223381137)) (lf 21475369008) (lf 7181492323) (lf 3309867))) (node (node (node (lf 110512261177481) (lf 3408231) (lf 110512261177481) (lf 110512261177481)) (node (lf 846773498580123788) (lf 16107044943) (lf 846773498580123788) (lf 846773498580123788)) (lf 7315497029) (lf 62129856929895)) (node (node (lf 117108525703317) (lf 1597447) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 121510599237781) (lf 16712122552)) (node (node (lf 121506840682645) (lf 100066832859176) (lf 121506840682645) (lf 121506840682645)) (lf 9224227824150620029082) (lf 121510733455517) (lf 3547567)) (node (node (lf 3422855203) (lf 105565599039546) (lf 3422855203) (lf 3422855203)) (lf 1597507) (lf 61029808136231) (lf 3473719))) (node (node (node (lf 253959) (lf 3441009) (lf 253959) (lf 253959)) (node (lf 12819226791) (lf 136354475212896) (lf 12819226791) (lf 12819226791)) (lf 647239) (lf 8855513644349823500462)) (node (node (lf 100615985504407) (lf 16107044871) (lf 100615985504407) (lf 100615985504407)) (lf 1396146124410372118) (lf 136904298930389) (lf 16980599003)) (node (node (lf 12819112095) (lf 98967589650476) (lf 12819112095) (lf 12819112095)) (lf 139101174472885) (lf 1826911) (lf 3211543)) (node (node (lf 30239724216359) (lf 109964048269376) (lf 30239724216359) (lf 30239724216359)) (lf 1026932878649893058) (lf 66527500755017) (lf 3342661)))) (node (node (node (node (lf 1409359877) (lf 3375445) (lf 1409359877) (lf 1409359877)) (node (lf 10920940892388331929636) (lf 1867843) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 119311039013063) (lf 16040943787)) (node (node (lf 11879587985) (lf 3391869) (lf 11879587985) (lf 11879587985)) (lf 132503030849709) (lf 123709085556881) (lf 132506990543024)) (node (node (lf 6789122479188201341064) (lf 116558433779736) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107875993) (lf 14832853203) (lf 210015244730478)) (node (node (lf 53330676293661) (lf 12080144436) (lf 53330676293661) (lf 53330676293661)) (lf 105015911309487) (lf 123710025212121) (lf 3178789))) (node (node (node (lf 1630343) (lf 3244383) (lf 1630343) (lf 1630343)) (node (lf 128654538801323) (lf 15302459464) (lf 128654538801323) (lf 128654538801323)) (lf 1695949) (lf 132507057823949)) (node (node (lf 29139004497941) (lf 11274616839) (lf 29139004497941) (lf 29139004497941)) (lf 3959857203) (lf 1744981) (lf 16712130791)) (node (node (lf 1286173) (lf 109961632350236) (lf 1286173) (lf 1286173)) (lf 9150418326558640242840) (lf 68725987057741) (lf 3227907)) (node (node (lf 123705863938193) (lf 13087719478) (lf 123705863938193) (lf 123705863938193)) (lf 175926222913568) (lf 15839568068) (lf 3457325))) (node (node (node (lf 1155085) (lf 3539303) (lf 1155085) (lf 1155085)) (node (lf 1062952877965025420) (lf 17046683727) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 14027432133) (lf 62129856897071)) (node (node (lf 116558702772373) (lf 13422878792) (lf 116558702772373) (lf 116558702772373)) (lf 1387137825643986964) (lf 990910679573217428) (lf 2056315)) (node (node (lf 121508719730829) (lf 13087604776) (lf 121508719730829) (lf 121508719730829)) (lf 106115557187765) (lf 123709890928797) (lf 3244301)) (node (node (lf 24741763391523) (lf 12482895930) (lf 24741763391523) (lf 24741763391523)) (lf 811075) (lf 13208364209916567142438) (lf 3391803))) (node (node (node (lf 1433745) (lf 3539313) (lf 1433745) (lf 1433745)) (node (lf 26941189365801) (lf 16107995248) (lf 26941189365801) (lf 26941189365801)) (lf 1695943) (lf 62129856946281)) (node (node (lf 1253401) (lf 16912449543) (lf 1253401) (lf 1253401)) (lf 135802505339063) (lf 136903762026649) (lf 17114816699)) (node (node (lf 14966579355) (lf 11543273516) (lf 14966579355) (lf 14966579355)) (lf 103915996946589) (lf 6510338079) (lf 3375385)) (node (node (lf 56628540203047) (lf 123158187999296) (lf 56628540203047) (lf 56628540203047)) (lf 98531217785703672605851654) (lf 66528037642281) (lf 3293511)))) (node (node (node (node (lf 2483200005) (lf 3539285) (lf 2483200005) (lf 2483200005)) (node (lf 101166882300070) (lf 16107044931) (lf 101166882300070) (lf 101166882300070)) (lf 7969930299079227113608) (lf 68727060930637)) (node (node (lf 1543675923) (lf 3539325) (lf 1543675923) (lf 1543675923)) (lf 106114751766697) (lf 132506252353681) (lf 811091)) (node (node (lf 7969822190145161576584) (lf 131951596797976) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288703129) (lf 14698569883) (lf 140204578824383)) (node (node (lf 53330676293649) (lf 13893009460) (lf 53330676293649) (lf 53330676293649)) (lf 140200551866527) (lf 123709890961617) (lf 3260711))) (node (node (node (lf 40134925950981) (lf 3375457) (lf 40134925950981) (lf 40134925950981)) (node (lf 59926672416811) (lf 138551887888456) (lf 59926672416811) (lf 59926672416811)) (lf 1794255) (lf 132507057627309)) (node (node (lf 46732801155093) (lf 12080021511) (lf 46732801155093) (lf 46732801155093)) (lf 3691405347) (lf 1531274456545771540) (lf 16577781943)) (node (node (lf 51129505521677) (lf 15302098972) (lf 51129505521677) (lf 51129505521677)) (lf 1414197357163462698) (lf 68725718491165) (lf 3293443)) (node (node (lf 123708011454617) (lf 116560447045686) (lf 123708011454617) (lf 123708011454617)) (lf 106115557105825) (lf 15839568068) (lf 3391797))) (node (node (node (lf 95118293082253) (lf 3244397) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449485359) (lf 126458065109076) (lf 7449485359) (lf 7449485359)) (lf 15906480325) (lf 69826438291503)) (node (node (lf 30238247673875) (lf 14227767303) (lf 30238247673875) (lf 30238247673875)) (lf 103366442524850) (lf 6376022039) (lf 8389615675)) (node (node (lf 8117414157133615890572) (lf 116559507521576) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103916399665325) (lf 139103053717709) (lf 3244303)) (node (node (lf 24741763391493) (lf 15302344762) (lf 24741763391493) (lf 24741763391493)) (lf 1613893) (lf 135255904018598) (lf 3408193))) (node (node (node (lf 1187857) (lf 3539315) (lf 1187857) (lf 1187857)) (node (lf 62126769446959) (lf 131956831289446) (lf 62126769446959) (lf 62126769446959)) (lf 53331750395977) (lf 62129856716849)) (node (node (lf 1261025489527685140) (lf 85772107743256) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 9076653869361651925158) (lf 136903761928345) (lf 1711436586065690716)) (node (node (lf 8191210140627843104918) (lf 13892943916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7084401006900703232156) (lf 105785658228184424664121374) (lf 3490073)) (node (node (lf 127005875314855) (lf 136352327729216) (lf 127005875314855) (lf 127005875314855)) (lf 44535120453701) (lf 1925227) (lf 3424585)))) (node (node (node (node (lf 1105927) (lf 3473751) (lf 1105927) (lf 1105927)) (node (lf 101166882300040) (lf 16912449603) (lf 101166882300040) (lf 101166882300040)) (lf 972891882211803272) (lf 13429788191944845393964)) (node (node (lf 1812127763) (lf 3441023) (lf 1812127763) (lf 1812127763)) (lf 132503030833297) (lf 1728595) (lf 2056439)) (node (node (lf 32437539397651) (lf 92369446043676) (lf 32437539397651) (lf 32437539397651)) (lf 136901614280857) (lf 68725987057755) (lf 1148555360443678910)) (node (node (lf 106113677910173) (lf 126455917625396) (lf 106113677910173) (lf 106113677910173)) (lf 9371810785588751483038) (lf 1013431976714764448) (lf 3457321))) (node (node (node (lf 40134926082057) (lf 3514795) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068532859376786292772) (lf 15033172047) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 1053962173398220994) (lf 139104127393965)) (node (node (lf 46732801122309) (lf 12482723847) (lf 46732801122309) (lf 46732801122309)) (lf 12282405043) (lf 121510599237843) (lf 3080313)) (node (node (lf 121506840682651) (lf 138548935098396) (lf 121506840682651) (lf 121506840682651)) (lf 11585104749883086422042) (lf 123709890978005) (lf 3416479)) (node (node (lf 8265006124671624773776) (lf 131953610063926) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 869299194305118368) (lf 61029942616103) (lf 3522869))) (node (node (node (lf 139271) (lf 3309935) (lf 139271) (lf 139271)) (node (lf 12819243183) (lf 139652204838996) (lf 12819243183) (lf 12819243183)) (lf 15906480269) (lf 140203907735783)) (node (node (lf 3691192343) (lf 1867783) (lf 3691192343) (lf 3691192343)) (lf 103366442524820) (lf 188021991850006) (lf 8255266875)) (node (node (lf 2080595991) (lf 131952670539816) (lf 2080595991) (lf 2080595991)) (lf 139100906021037) (lf 9298167940976811344076) (lf 3490065)) (node (node (lf 10773132750418740527108) (lf 138550948364346) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 117111747322053) (lf 1108016365720617126) (lf 3522881))) (node (node (node (lf 3288604689) (lf 3424633) (lf 3288604689) (lf 3288604689)) (node (lf 35737416605713) (lf 136355548954736) (lf 35737416605713) (lf 35737416605713)) (lf 53331750363153) (lf 13577312605488510795824)) (node (node (lf 119307280507029) (lf 100065759117336) (lf 119307280507029) (lf 119307280507029)) (lf 9076653868811560468630) (lf 1117012018828214424) (lf 208915598770268)) (node (node (lf 53328528793629) (lf 126455380754476) (lf 53328528793629) (lf 53328528793629)) (lf 106115691405487) (lf 1144037465621381278) (lf 3277083)) (node (node (lf 1384489) (lf 13423370312) (lf 1384489) (lf 1384489)) (lf 57729796874309) (lf 7449960547) (lf 3162443))))) (node (node (node (node (node (lf 548899) (lf 3342667) (lf 548899) (lf 548899)) (node (lf 26940786647049) (lf 14228676692) (lf 26940786647049) (lf 26940786647049)) (lf 12101532526851584983048) (lf 16040960235)) (node (node (lf 10805715081) (lf 3187075) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446929) (lf 139654889193596) (lf 62126769446929) (lf 62126769446929)) (lf 123709085556937) (lf 1085498367919390896)) (node (node (lf 119309428007061) (lf 109961363914776) (lf 119309428007061) (lf 119309428007061)) (lf 106115288719529) (lf 6376087579) (lf 139104060407996)) (node (node (lf 53328528777241) (lf 100067638165556) (lf 53328528777241) (lf 53328528777241)) (lf 140200686117047) (lf 1585320401457348640) (lf 3211553))) (node (node (node (lf 1122439) (lf 3195229) (lf 1122439) (lf 1122439)) (node (lf 10994736881380318601250) (lf 13893173320) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 876611) (lf 130307900350637)) (node (node (lf 29139004465171) (lf 10201653272) (lf 29139004465171) (lf 29139004465171)) (lf 7084346957107568115856) (lf 679955) (lf 1728691)) (node (node (lf 102265185861787) (lf 105563585773596) (lf 102265185861787) (lf 102265185861787)) (lf 7084382990303170461848) (lf 53332555767885) (lf 3162371)) (node (node (lf 106113677893785) (lf 102266795671606) (lf 106113677893785) (lf 106113677893785)) (lf 21475368992) (lf 6913024035) (lf 3326251))) (node (node (node (lf 110512261243017) (lf 3424615) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062952877965025450) (lf 16107823216) (lf 1062952877965025450) (lf 1062952877965025450)) (lf 5167947789) (lf 69826572574827)) (node (node (lf 117110136316053) (lf 1105987) (lf 117110136316053) (lf 117110136316053)) (lf 169328347856932) (lf 119311307415701) (lf 136905708208312)) (node (node (lf 121508719763613) (lf 102265856147496) (lf 121508719763613) (lf 121508719763613)) (lf 9224227824150619963546) (lf 139103053766813) (lf 3383707)) (node (node (lf 6644080675) (lf 12482797626) (lf 6644080675) (lf 6644080675)) (lf 565315) (lf 13208364209916567371846) (lf 3506487))) (node (node (node (lf 9961593105864873607174) (lf 3457393) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 16040452263) (lf 138553498501216) (lf 16040452263) (lf 16040452263)) (lf 778319) (lf 9372026984762365821102)) (node (node (lf 86871620378758) (lf 16107233392) (lf 86871620378758) (lf 86871620378758)) (lf 170427993604118) (lf 123709622493337) (lf 16980598971)) (node (node (lf 14966595743) (lf 100067101294636) (lf 14966595743) (lf 14966595743)) (lf 106115557073053) (lf 6510338139) (lf 3227927)) (node (node (lf 56628003282983) (lf 12885549120) (lf 56628003282983) (lf 56628003282983)) (lf 1026937276964839618) (lf 66527500754985) (lf 3211591)))) (node (node (node (node (lf 2483101701) (lf 3391829) (lf 2483101701) (lf 2483101701)) (node (lf 10920940892388331929608) (lf 1867971) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 114912455614601) (lf 1941613)) (node (node (lf 14027071633) (lf 3416479) (lf 14027071633) (lf 14027071633)) (lf 106114751783081) (lf 132506252353737) (lf 1007715)) (node (node (lf 7969714099905612644488) (lf 123155503644696) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614297257) (lf 16846135515) (lf 210015244730462)) (node (node (lf 35736342700049) (lf 13087703092) (lf 35736342700049) (lf 35736342700049)) (lf 105015911309471) (lf 123710025212113) (lf 3309861))) (node (node (node (lf 1122313) (lf 3277151) (lf 1122313) (lf 1122313)) (node (lf 128655344124075) (lf 126457259802696) (lf 128655344124075) (lf 128655344124075)) (lf 1679555) (lf 132507057823917)) (node (node (lf 46731190542357) (lf 11275395112) (lf 46731190542357) (lf 46731190542357)) (lf 3557187619) (lf 51132995624981) (lf 16712130743)) (node (node (lf 18143888236565) (lf 10469629980) (lf 18143888236565) (lf 18143888236565)) (lf 9150449853405433495704) (lf 68725987057693) (lf 3252619)) (node (node (lf 123708011454621) (lf 109963377180726) (lf 123708011454621) (lf 123708011454621)) (lf 106115691421873) (lf 1933541) (lf 3522861))) (node (node (node (lf 24740957921293) (lf 3211625) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 17047347326) (lf 1433647) (lf 1433647)) (lf 14832771277) (lf 69826572574767)) (node (node (lf 116560313385109) (lf 1695751) (lf 116560313385109) (lf 116560313385109)) (lf 169328347742228) (lf 972894631594852500) (lf 8523849851)) (node (node (lf 6936696433977169445004) (lf 109962437656616) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557187757) (lf 139103322218701) (lf 3326221)) (node (node (lf 29139809902627) (lf 13893058618) (lf 29139809902627) (lf 29139809902627)) (lf 1614019) (lf 13208364209366475784230) (lf 3522875))) (node (node (node (lf 1302663) (lf 3359091) (lf 1302663) (lf 1302663)) (node (lf 35737416622125) (lf 16644866168) (lf 35737416622125) (lf 35737416622125)) (lf 1827023) (lf 62129856946257)) (node (node (lf 18143619768341) (lf 16912539772) (lf 18143619768341) (lf 18143619768341)) (lf 105015642841255) (lf 136904298930377) (lf 16846250171)) (node (node (lf 12819095703) (lf 13087637548) (lf 12819095703) (lf 12819095703)) (lf 139100905971885) (lf 69825498701855) (lf 3408153)) (node (node (lf 88859811084653856798556166) (lf 15302393920) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 927851487757353094) (lf 62129453998121) (lf 3342663)))) (node (node (node (node (lf 4630683653) (lf 3359063) (lf 4630683653) (lf 4630683653)) (node (lf 96768366002312) (lf 16107724912) (lf 96768366002312) (lf 96768366002312)) (lf 936859236700815496) (lf 68727060930605)) (node (node (lf 1812111379) (lf 3359103) (lf 1812111379) (lf 1812111379)) (lf 132503030833321) (lf 8265082710607389065360) (lf 811059)) (node (node (lf 7969822190145161560200) (lf 136349643374616) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136902151184565) (lf 9224371956933029675162) (lf 140204578693311)) (node (node (lf 87046200935750735069642768) (lf 116560312827956) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200551833775) (lf 123709890961569) (lf 3309863))) (node (node (node (lf 22541666230281) (lf 3408225) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926403964965) (lf 139651399532616) (lf 59926403964965) (lf 59926403964965)) (lf 1794243) (lf 139104127590605)) (node (node (lf 29139004465157) (lf 12080701492) (lf 29139004465157) (lf 29139004465157)) (lf 3691405331) (lf 1531270608053633044) (lf 2039929)) (node (node (lf 10478164982626875818004) (lf 126454307012636) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1414197357163462682) (lf 105180088500219139439820828) (lf 3326211)) (node (node (lf 123708011454609) (lf 123157516910646) (lf 123708011454609) (lf 123708011454609)) (lf 106115288670369) (lf 15839568068) (lf 3424565))) (node (node (node (lf 112711552966797) (lf 3309933) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468971) (lf 131955623329876) (lf 7449468971) (lf 7449468971)) (lf 13758931085) (lf 110620845065368920025317422)) (node (node (lf 1677910035) (lf 14228185172) (lf 1677910035) (lf 1677910035)) (lf 846777897163571348) (lf 6375923735) (lf 8523833451)) (node (node (lf 2214846491) (lf 123156577386536) (lf 2214846491) (lf 2214846491)) (lf 103916399665309) (lf 121510330736797) (lf 3260687)) (node (node (lf 29139809902597) (lf 126456320278586) (lf 29139809902597) (lf 29139809902597)) (lf 46734412161093) (lf 130857387475110) (lf 3440961))) (node (node (node (lf 2214731785) (lf 3252619) (lf 2214731785) (lf 2214731785)) (node (lf 35737416605737) (lf 136354877866086) (lf 35737416605737) (lf 35737416605737)) (lf 62128917192781) (lf 62129722695729)) (node (node (lf 1261021641035644936) (lf 92369177608216) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 9076653869361651925142) (lf 1117015867454554312) (lf 208915598884972)) (node (node (lf 1318945) (lf 116559775957036) (lf 1318945) (lf 1318945)) (lf 9298010295745849426076) (lf 140202833862875) (lf 3522841)) (node (node (lf 127005875364007) (lf 138551351017536) (lf 127005875364007) (lf 127005875364007)) (lf 57729259987013) (lf 7449976939) (lf 3457353)))) (node (node (node (node (lf 73735) (lf 3490135) (lf 73735) (lf 73735)) (node (lf 32438747504683) (lf 16913031292) (lf 32438747504683) (lf 32438747504683)) (lf 630851) (lf 132507057873125)) (node (node (lf 3422740499) (lf 3473791) (lf 3422740499) (lf 3422740499)) (lf 106114751733905) (lf 696403) (lf 2023635)) (node (node (lf 10404368998033204142098) (lf 94568469331996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288604825) (lf 53332555816989) (lf 1148555360443547838)) (node (node (lf 123705863954589) (lf 131953475846196) (lf 123705863954589) (lf 123705863954589)) (lf 9371806279240076607646) (lf 1013431976714698912) (lf 3522857))) (node (node (node (lf 79791760605864921497911300) (lf 3539297) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068532859376786243596) (lf 1867855) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 5436448837) (lf 8855504637150434525356)) (node (node (lf 83418980732527781374738436) (lf 12483354682) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12550840499) (lf 121510330785989) (lf 25233924200)) (node (node (lf 121506572230805) (lf 139648446742556) (lf 121506572230805) (lf 121506572230805)) (lf 105015911211163) (lf 139103322218715) (lf 3449251)) (node (node (lf 8265006124671490523280) (lf 136351656640566) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 869299194305052832) (lf 57731273252903) (lf 3359031))) (node (node (node (lf 253969) (lf 3342703) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 15302656096) (lf 16040468655) (lf 16040468655)) (lf 8707854109071898083468) (lf 140203907735727)) (node (node (lf 3691175955) (lf 1867911) (lf 3691175955) (lf 3691175955)) (lf 1499191) (lf 188022797156374) (lf 8255135803)) (node (node (lf 6375596059) (lf 136350717116456) (lf 6375596059) (lf 6375596059)) (lf 139100906021021) (lf 9298167940976811344028) (lf 3178773)) (node (node (lf 1368103) (lf 139650460008506) (lf 1368103) (lf 1368103)) (lf 125908377215173) (lf 66528037642343) (lf 3547567))) (node (node (node (lf 5436088337) (lf 3449251) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446957) (lf 138554572243056) (lf 62126769446957) (lf 62126769446957)) (lf 62127843385361) (lf 13577312605488242360368)) (node (node (lf 119307817394327) (lf 102264782405656) (lf 119307817394327) (lf 119307817394327)) (lf 106115288719541) (lf 1117015867454455960) (lf 139105000063196)) (node (node (lf 35736342749209) (lf 131952938975276) (lf 35736342749209) (lf 35736342749209)) (lf 106115691405471) (lf 1144036915530023070) (lf 3326235)) (node (node (lf 26940786663461) (lf 1695811) (lf 26940786663461) (lf 26940786663461)) (lf 44535120437257) (lf 8255299691) (lf 3195211))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178833) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 57727112224777) (lf 15033172035) (lf 57727112224777) (lf 57727112224777)) (lf 12101532530700077023240) (lf 15906726059)) (node (node (lf 11879456905) (lf 3219847) (lf 11879456905) (lf 11879456905)) (lf 91882494582086001678942224) (lf 132505178579145) (lf 1085498367919390896)) (node (node (lf 101715631349897) (lf 10201194520) (lf 101715631349897) (lf 101715631349897)) (lf 106115288719513) (lf 104576584825608357357961242) (lf 2089087)) (node (node (lf 35736342732817) (lf 102266661453876) (lf 35736342732817) (lf 35736342732817)) (lf 140200686117039) (lf 1585320401457250336) (lf 3244321))) (node (node (node (lf 1237127) (lf 3277149) (lf 1237127) (lf 1237127)) (node (lf 102816082665643) (lf 116561655005256) (lf 102816082665643) (lf 102816082665643)) (lf 876635) (lf 139104127639725)) (node (node (lf 46731190509587) (lf 10469212167) (lf 46731190509587) (lf 46731190509587)) (lf 1466419) (lf 14698586323) (lf 137455463973042)) (node (node (lf 119857371906203) (lf 10469531676) (lf 119857371906203) (lf 119857371906203)) (lf 9150449853405433594024) (lf 68725987057749) (lf 3187075)) (node (node (lf 123705863938201) (lf 105565330604086) (lf 123705863938201) (lf 123705863938201)) (lf 175926222913568) (lf 7181459491) (lf 3375405))) (node (node (node (lf 756688309946753158) (lf 3457383) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 8707709976289488486540) (lf 16643981391) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 7315628109) (lf 62129856929839)) (node (node (lf 117110136348821) (lf 1597575) (lf 117110136348821) (lf 117110136348821)) (lf 169328347856916) (lf 121510330671253) (lf 136905708208312)) (node (node (lf 121506572181645) (lf 105564391079976) (lf 121506572181645) (lf 121506572181645)) (lf 9224218816401005428890) (lf 123709890928845) (lf 3178761)) (node (node (lf 2886000675) (lf 13087752250) (lf 2886000675) (lf 2886000675)) (lf 581699) (lf 13208364209916567371814) (lf 3522871))) (node (node (node (lf 1187975) (lf 3482023) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 139653010145376) (lf 16040583343) (lf 16040583343)) (lf 909391) (lf 9372022478413690945710)) (node (node (lf 100065759912070) (lf 16643981319) (lf 100065759912070) (lf 100065759912070)) (lf 101717107957927) (lf 136903762026697) (lf 17114816747)) (node (node (lf 10671579287) (lf 102266124582956) (lf 10671579287) (lf 10671579287)) (lf 139101174472877) (lf 69825498701915) (lf 3277079)) (node (node (lf 56628540153895) (lf 13893107776) (lf 56628540153895) (lf 56628540153895)) (lf 1630279) (lf 57731273269289) (lf 3227975)))) (node (node (node (node (lf 4630585349) (lf 3424597) (lf 4630585349) (lf 4630585349)) (node (lf 10920940892388331913224) (lf 15435874371) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 119311039013061) (lf 68727060930667)) (node (node (lf 14027202705) (lf 3441021) (lf 14027202705) (lf 14027202705)) (lf 132503030849705) (lf 123709085524113) (lf 1007699)) (node (node (lf 7969822190145161576596) (lf 15302066200) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614297241) (lf 14832853147) (lf 210015244632158)) (node (node (lf 53328528744465) (lf 109963242962996) (lf 53328528744465) (lf 53328528744465)) (lf 140200551866551) (lf 123710025212065) (lf 3211559))) (node (node (node (lf 22541666164741) (lf 3318163) (lf 22541666164741) (lf 22541666164741)) (node (lf 1417261) (lf 131954818023496) (lf 1417261) (lf 1417261)) (lf 1794253) (lf 139104396091597)) (node (node (lf 29138736029701) (lf 11543085063) (lf 29138736029701) (lf 29138736029701)) (lf 3557187603) (lf 51132995510293) (lf 17114783975)) (node (node (lf 51129505521691) (lf 116558702215196) (lf 51129505521691) (lf 51129505521691)) (lf 9150449853405299277976) (lf 68725718556749) (lf 3260675)) (node (node (lf 106113677861009) (lf 12214460470) (lf 106113677861009) (lf 106113677861009)) (lf 106115691389105) (lf 15839568068) (lf 3178801))) (node (node (node (lf 24740957888517) (lf 3359083) (lf 24740957888517) (lf 24740957888517)) (node (lf 3288719403) (lf 123159530176596) (lf 3288719403) (lf 3288719403)) (lf 15906513101) (lf 69826438324327)) (node (node (lf 116560313417877) (lf 1105999) (lf 116560313417877) (lf 116560313417877)) (lf 103915996995733) (lf 990909030104334484) (lf 8389615723)) (node (node (lf 8117414157133615939732) (lf 11274936360) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187741) (lf 123709890863261) (lf 3162383)) (node (node (lf 29140078338083) (lf 116560715481146) (lf 29140078338083) (lf 29140078338083)) (lf 1630403) (lf 131407143297191) (lf 3350935))) (node (node (node (lf 1433735) (lf 3391859) (lf 1433735) (lf 1433735)) (node (lf 35737416622121) (lf 16913301628) (lf 35737416622121) (lf 35737416622121)) (lf 1958095) (lf 62129856946225)) (node (node (lf 18143619768329) (lf 17046683655) (lf 18143619768329) (lf 18143619768329)) (lf 135802505322663) (lf 123709622395033) (lf 16846119099)) (node (node (lf 14966579351) (lf 109962706092076) (lf 14966579351) (lf 14966579351)) (lf 139100905971869) (lf 8523604059) (lf 3424537)) (node (node (lf 88859811120685952352403462) (lf 126456722931776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1035941177349128326) (lf 66527500509225) (lf 3375433)))) (node (node (node (node (lf 4630814725) (lf 3408215) (lf 4630814725) (lf 4630814725)) (node (lf 101166412513416) (lf 16643981379) (lf 101166412513416) (lf 101166412513416)) (lf 972888033719779464) (lf 68726792233005)) (node (node (lf 3422724115) (lf 3383707) (lf 3422724115) (lf 3422724115)) (lf 106114751766673) (lf 8855378520966094717072) (lf 679987)) (node (node (lf 1269787) (lf 138548666662936) (lf 1269787) (lf 1269787)) (lf 101716973658265) (lf 1810525) (lf 140203773386943)) (node (node (lf 87046201075363972919820304) (lf 123157382692916) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 140200551833759) (lf 123709890896033) (lf 3326247))) (node (node (node (lf 40133852274697) (lf 3440993) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926672416805) (lf 14227767375) (lf 59926672416805) (lf 59926672416805)) (lf 1925315) (lf 139104127590573)) (node (node (lf 46731190509573) (lf 12214255623) (lf 46731190509573) (lf 46731190509573)) (lf 3959840803) (lf 12544200348022960848916) (lf 25233924200)) (node (node (lf 10478164982626875817996) (lf 131951865233436) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 1414197357163397146) (lf 105181121531399715726917660) (lf 3350935)) (node (node (lf 7084274890716363292816) (lf 15302311990) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 7121298999747529801888) (lf 1892455) (lf 3473717))) (node (node (node (lf 112160656195725) (lf 3211631) (lf 112160656195725) (lf 112160656195725)) (node (lf 7449468967) (lf 136353669906516) (lf 7449468967) (lf 7449468967)) (lf 15906611405) (lf 132507192090855)) (node (node (lf 30238650343447) (lf 15033171975) (lf 30238650343447) (lf 30238650343447)) (lf 101167217918100) (lf 188022797254726) (lf 8523833435)) (node (node (lf 2214846487) (lf 15302197288) (lf 2214846487) (lf 2214846487)) (lf 139100906021045) (lf 139103053717661) (lf 3293455)) (node (node (lf 29140078338053) (lf 131953878499386) (lf 29140078338053) (lf 29140078338053)) (lf 46734143692805) (lf 135255433986214) (lf 3473729))) (node (node (node (lf 3288473609) (lf 3375481) (lf 3288473609) (lf 3288473609)) (node (lf 26941055115281) (lf 138553901154406) (lf 26941055115281) (lf 26941055115281)) (lf 53331750395921) (lf 13577312605488510992464)) (node (node (lf 1261025489527685128) (lf 94568200896536) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 9076626847213796245654) (lf 1008925627771322520) (lf 208915598884956)) (node (node (lf 18144022470681) (lf 123156845821996) (lf 18144022470681) (lf 18144022470681)) (lf 9298023808193998979228) (lf 140202833862815) (lf 3195163)) (node (node (lf 819750800968704134) (lf 139650862661696) (lf 819750800968704134) (lf 819750800968704134)) (lf 44535120453641) (lf 7315742819) (lf 3490121)))) (node (node (node (node (lf 188423) (lf 3539287) (lf 188423) (lf 188423)) (node (lf 32438613270563) (lf 17046683715) (lf 32438613270563) (lf 32438613270563)) (lf 745549) (lf 139104396091627)) (node (node (lf 1220629) (lf 3506559) (lf 1220629) (lf 1220629)) (lf 132504104607913) (lf 6107603027) (lf 2023603)) (node (node (lf 10404369013426501148690) (lf 98966515908636) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 136902151184553) (lf 68725718605909) (lf 1148555359906676926)) (node (node (lf 123705863954585) (lf 136351522422836) (lf 123705863954585) (lf 123705863954585)) (lf 1581121) (lf 1013431976446263456) (lf 3195179))) (node (node (node (lf 92919001391241) (lf 3195235) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318390292621) (lf 1867983) (lf 97318390292621) (lf 97318390292621)) (lf 6241787981) (lf 9298240007368015970476)) (node (node (lf 83418980840616371454885892) (lf 12885426183) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12550856883) (lf 117112149942421) (lf 25233924200)) (node (node (lf 121508719730843) (lf 94569274638376) (lf 121508719730843) (lf 121508719730843)) (lf 7010609527555859234970) (lf 123709890977949) (lf 3482023)) (node (node (lf 2617548835) (lf 138550679928886) (lf 2617548835) (lf 2617548835)) (lf 869299194036617376) (lf 61029808365639) (lf 3408183))) (node (node (node (lf 385041) (lf 3375473) (lf 385041) (lf 385041)) (node (lf 11745452199) (lf 126458870415456) (lf 11745452199) (lf 11745452199)) (lf 1695823) (lf 140203773485287)) (node (node (lf 3691241495) (lf 15435874311) (lf 3691241495) (lf 3691241495)) (lf 170427993702438) (lf 1540282755110715414) (lf 17114833147)) (node (node (lf 6375596055) (lf 138549740404776) (lf 6375596055) (lf 6375596055)) (lf 106115557138605) (lf 9298154428528259072156) (lf 3227925)) (node (node (lf 30239321546787) (lf 12885450816) (lf 30239321546787) (lf 30239321546787)) (lf 125908377247941) (lf 62129454243913) (lf 3178821))) (node (node (node (lf 5436219409) (lf 3473785) (lf 5436219409) (lf 5436219409)) (node (lf 35737416572945) (lf 139654083887216) (lf 35737416572945) (lf 35737416572945)) (lf 62128917192721) (lf 13577312604388730732592)) (node (node (lf 88520954912905) (lf 105563317338136) (lf 88520954912905) (lf 88520954912905)) (lf 101717107974313) (lf 6376104027) (lf 139105000063164)) (node (node (lf 53330676293663) (lf 136350985551916) (lf 53330676293663) (lf 53330676293663)) (lf 140200686117051) (lf 1843297) (lf 3391773)) (node (node (lf 57727112241189) (lf 1597519) (lf 57727112241189) (lf 57727112241189)) (lf 57729259970569) (lf 7449960491) (lf 3244363))))) (node (node (node (node (node (lf 1589382) (lf 3211601) (lf 1589382) (lf 1589382)) (node (lf 10920688686960707141640) (lf 15033983072) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 12101532530700077006856) (lf 16846282987)) (node (node (lf 14026940553) (lf 3375485) (lf 14026940553) (lf 14026940553)) (lf 106114751783085) (lf 132506252353741) (lf 132507124760752)) (node (node (lf 119309428072601) (lf 13892780056) (lf 119309428072601) (lf 119309428072601)) (lf 136902151184567) (lf 14967087323) (lf 1720444884832075870)) (node (node (lf 53328528777233) (lf 105565196386356) (lf 53328528777233) (lf 53328528777233)) (lf 140200686117023) (lf 1585320401323032608) (lf 3326241))) (node (node (node (lf 1368199) (lf 3211615) (lf 1368199) (lf 1368199)) (node (lf 129205167038635) (lf 123158724870216) (lf 129205167038635) (lf 129205167038635)) (lf 12175328519692063703106) (lf 139104396091621)) (node (node (lf 46732801122323) (lf 10470088732) (lf 46732801122323) (lf 46732801122323)) (lf 3691421747) (lf 119860996235458) (lf 17114800375)) (node (node (lf 119859250970779) (lf 13087506460) (lf 119859250970779) (lf 119859250970779)) (lf 9150449853405433594008) (lf 53332555767837) (lf 3195139)) (node (node (lf 106113677893777) (lf 12214362166) (lf 106113677893777) (lf 106113677893777)) (lf 175926222913568) (lf 13060772241828601151522) (lf 3391789))) (node (node (node (lf 900812294115631238) (lf 3506535) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1062952877763674252) (lf 16912449615) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 7315496973) (lf 69826572574823)) (node (node (lf 98966516727957) (lf 13422362631) (lf 98966516727957) (lf 98966516727957)) (lf 1387137825643986964) (lf 990910679573217476) (lf 16711876792)) (node (node (lf 121508719730837) (lf 11274838056) (lf 121508719730837) (lf 121508719730837)) (lf 9224227823600260169882) (lf 139103322218709) (lf 3227913)) (node (node (lf 6644129827) (lf 109963645616186) (lf 6644129827) (lf 6644129827)) (lf 680003) (lf 13208337187768711561254) (lf 3359035))) (node (node (node (lf 1302673) (lf 3506545) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 15436906598) (lf 1450033) (lf 1450033)) (lf 1712335) (lf 1974385)) (node (node (lf 100066162565254) (lf 16644104312) (lf 100066162565254) (lf 100066162565254)) (lf 105015777091751) (lf 119311307448473) (lf 17114816731)) (node (node (lf 12819095707) (lf 105564659515436) (lf 12819095707) (lf 12819095707)) (lf 139101174472861) (lf 8523620447) (lf 3326231)) (node (node (lf 56628540137507) (lf 116561118134336) (lf 56628540137507) (lf 56628540137507)) (lf 6912811079) (lf 66528037642313) (lf 3260743)))) (node (node (node (node (lf 4630618117) (lf 3490133) (lf 4630618117) (lf 4630618117)) (node (lf 828759099802173576) (lf 15436636262) (lf 828759099802173576) (lf 828759099802173576)) (lf 972891882211819716) (lf 68726792478765)) (node (node (lf 7674638256168252833928) (lf 3506557) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607919) (lf 132505178546321) (lf 1007667)) (node (node (lf 7969822186296669536392) (lf 126454038577176) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288703145) (lf 14967070875) (lf 140204578824415)) (node (node (lf 53330676293657) (lf 12080242740) (lf 53330676293657) (lf 53330676293657)) (lf 140200551866543) (lf 123710025179345) (lf 3227943))) (node (node (node (lf 40133852209157) (lf 3342687) (lf 40133852209157) (lf 40133852209157)) (node (lf 26941055131685) (lf 136352864600136) (lf 26941055131685) (lf 26941055131685)) (lf 1925325) (lf 139104396091565)) (node (node (lf 46730922074117) (lf 11543830572) (lf 46730922074117) (lf 46730922074117)) (lf 3959873587) (lf 1531274456545771588) (lf 17114783927)) (node (node (lf 51129505521685) (lf 123155772080156) (lf 51129505521685) (lf 51129505521685)) (lf 1531963) (lf 68725718556701) (lf 3285391)) (node (node (lf 123705863905425) (lf 13893025846) (lf 123705863905425) (lf 123705863905425)) (lf 106115557171361) (lf 1876164) (lf 3375413))) (node (node (node (lf 9887797112474236461060) (lf 3195245) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 3288719399) (lf 15302557780) (lf 3288719399) (lf 3288719399)) (lf 14832738501) (lf 69826438324271)) (node (node (lf 1237015) (lf 1695879) (lf 1237015) (lf 1237015)) (lf 103916265447573) (lf 990910679573102740) (lf 8389615707)) (node (node (lf 8117414157133615939724) (lf 13892911144) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472891) (lf 139103322218653) (lf 3211535)) (node (node (lf 29140078370853) (lf 123157785346106) (lf 29140078370853) (lf 29140078370853)) (lf 1728707) (lf 135255904018630) (lf 3375425))) (node (node (node (lf 927837191354318982) (lf 3424627) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 62125695688745) (lf 17047519358) (lf 62125695688745) (lf 62125695688745)) (lf 1712209) (lf 62129856913457)) (node (node (lf 18143619751945) (lf 17046757502) (lf 18143619751945) (lf 18143619751945)) (lf 7010591510958326464662) (lf 136904298930329) (lf 2072701)) (node (node (lf 14966841503) (lf 11543371820) (lf 14966841503) (lf 14966841503)) (lf 139100905906333) (lf 8523603999) (lf 3473689)) (node (node (lf 100617059377319) (lf 131954281152576) (lf 100617059377319) (lf 100617059377319)) (lf 1646665) (lf 13282196226605860044872) (lf 3408201)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3424599) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 828759099802173576) (lf 16644595832) (lf 828759099802173576) (lf 828759099802173576)) (lf 972891882211819656) (lf 13429734148749316948012)) (node (node (lf 5570207763) (lf 3408255) (lf 5570207763) (lf 5570207763)) (lf 132504104607917) (lf 8855446076609906966672) (lf 1666398938913718322)) (node (node (lf 32437673631771) (lf 139648178307096) (lf 32437673631771) (lf 32437673631771)) (lf 136901614280873) (lf 53332555817045) (lf 1148555360443678942)) (node (node (lf 88521357631641) (lf 15302295604) (lf 88521357631641) (lf 88521357631641)) (lf 7084410014100092207262) (lf 1013431976714764496) (lf 3424553))) (node (node (node (lf 40134926016521) (lf 3490145) (lf 40134926016521) (lf 40134926016521)) (node (lf 11068262641749675245580) (lf 14228774996) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 1925339) (lf 130307497500845)) (node (node (lf 46732801187861) (lf 12214919222) (lf 46732801187861) (lf 46732801187861)) (lf 3959840787) (lf 1531274456545656852) (lf 25233924200)) (node (node (lf 10478164982626875768844) (lf 136349911810076) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 11585104749883086422042) (lf 105181121517887267174711324) (lf 3391749)) (node (node (lf 8265006124671624773784) (lf 126456051843126) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 869299194305118384) (lf 61029942616135) (lf 3506485))) (node (node (node (lf 112161729937549) (lf 3285391) (lf 112161729937549) (lf 112161729937549)) (node (lf 11879702695) (lf 138552693194836) (lf 11879702695) (lf 11879702695)) (lf 14832738445) (lf 140203907735787)) (node (node (lf 2080579607) (lf 15033491552) (lf 2080579607) (lf 2080579607)) (lf 103366241173652) (lf 188022797254678) (lf 8523833403)) (node (node (lf 6375612447) (lf 126455112319016) (lf 6375612447) (lf 6375612447)) (lf 103916399599773) (lf 139103053652125) (lf 3326223)) (node (node (lf 10773096719422698307588) (lf 136351925076026) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 11953832472922519257092) (lf 1108016365720617126) (lf 3506497))) (node (node (node (lf 5435957257) (lf 3408249) (lf 5435957257) (lf 5435957257)) (node (lf 62125695672361) (lf 139653412798566) (lf 62125695672361) (lf 62125695672361)) (lf 62128917192777) (lf 13577312605488510992432)) (node (node (lf 1261025489527668744) (lf 98966247473176) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 9076653869361651826838) (lf 1117015867454554264) (lf 1711436586065690716)) (node (node (lf 35736342749213) (lf 15302230060) (lf 35736342749213) (lf 35736342749213)) (lf 106115691405495) (lf 1008928926708908190) (lf 3244315)) (node (node (lf 1035923583082487942) (lf 13422362691) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 57729259986953) (lf 7315742763) (lf 3539273)))) (node (node (node (node (lf 319495) (lf 3359067) (lf 319495) (lf 319495)) (node (lf 10994520702001000833058) (lf 17047249022) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 876623) (lf 132507057873069)) (node (node (lf 29138736029715) (lf 3539327) (lf 29138736029715) (lf 29138736029715)) (lf 132503030800529) (lf 5704933395) (lf 2056403)) (node (node (lf 102815008792731) (lf 100066027552796) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184537) (lf 51133398294557) (lf 1148553160883421374)) (node (node (lf 123708011454623) (lf 138550545711156) (lf 123708011454623) (lf 123708011454623)) (lf 175926222913568) (lf 1013430876934635680) (lf 3244331))) (node (node (node (lf 110511187435657) (lf 3359079) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304007577771) (lf 15435874383) (lf 130304007577771) (lf 130304007577771)) (lf 6241755205) (lf 1957999)) (node (node (lf 99516339658901) (lf 12886007872) (lf 99516339658901) (lf 99516339658901)) (lf 102266796671155) (lf 121510599237829) (lf 16712122584)) (node (node (lf 103914654638229) (lf 98967321215016) (lf 103914654638229) (lf 103914654638229)) (lf 9224227824150620029098) (lf 139103053766869) (lf 3514795)) (node (node (lf 2885984291) (lf 139650191573046) (lf 2885984291) (lf 2885984291)) (lf 869298094524989600) (lf 61029808365607) (lf 3424567))) (node (node (node (lf 647185) (lf 3408241) (lf 647185) (lf 647185)) (node (lf 16040452267) (lf 131956428636256) (lf 16040452267) (lf 16040452267)) (lf 663631) (lf 140203773452463)) (node (node (lf 84022336846697872777953286) (lf 15436144742) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 170427993702422) (lf 123709622493385) (lf 16980599019)) (node (node (lf 10805829783) (lf 139649252048936) (lf 10805829783) (lf 10805829783)) (lf 106115557138589) (lf 9298167940976408625308) (lf 3277077)) (node (node (lf 56627600613411) (lf 13087801408) (lf 56627600613411) (lf 56627600613411)) (lf 954875284611965122) (lf 62129454243881) (lf 3227973))) (node (node (node (lf 82209907429036952849055752) (lf 3506553) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 62126769446953) (lf 138555109113976) (lf 62126769446953) (lf 62126769446953)) (lf 101553901283135817486237712) (lf 132507124990160)) (node (node (lf 101715631349909) (lf 10201096216) (lf 101715631349909) (lf 101715631349909)) (lf 101717107974297) (lf 6241869851) (lf 139104999932092)) (node (node (lf 18143888220177) (lf 138550008840236) (lf 18143888220177) (lf 18143888220177)) (lf 106115691372719) (lf 53332690051105) (lf 3522845)) (node (node (lf 26940786663433) (lf 1695939) (lf 26940786663433) (lf 26940786663433)) (lf 12101532530700077023300) (lf 7181459499) (lf 3260747))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe82542c69d05a1 0x176c5344a8784f6 0xf6c2634a8994ce 0x146c2b185829517) (w 0x135c34a82de8a37 0x2a3e06e8569151b 0xb72548c0d909b1 0xc5c3624a938d26)) (q (w 0xd8c0d583ba952b 0x6a40cd806e952f 0x1b9437384388337 0xd5c19d82448353) (w 0x2a661ae82d0848b 0xa143a688830f59 0x222c3d8428580c6 0xb7a54dc8770f5b))) (q (q (w 0x222c43b4a9d8f76 0x2a8635b8a9f9112 0x1cd43994aa38de6 0xa7c3434aa5800a) (w 0x1b443794aa78922 0x2aae39d87b29553 0x1572556c60b0b55 0xd8437e4aaf886e)) (q (w 0x151c37d4ab18c4e 0x2ad618a82d49567 0x109c39488730ff9 0x27416b4ab7800a) (w 0x2aee31385aa9573 0x1f4455ec88b1015 0xe0c1c68370957f 0x2b0e3a087d89583)))) (q (q (q (w 0xb12562c811073e 0x99c1094ac7854e 0x1ca639587289593 0xe344d5472b800a) (w 0x2b2e15482a7138e 0x18c39388850e9d 0x46408b8acd800a 0x45e09b8133009a)) (q (w 0x1f4a567c3010d81 0x2b4e43c8ad190f6 0xbfc16a4ad58746 0x23244fc800695af) (w 0x2b6e44a87ba95b3 0xe7c16e8add8f9e 0x20fa56fc27303ca 0xc5c360483f912a))) (q (q (w 0x2b8e01e821895c3 0x166a572c0c305a9 0x2fc16a4ae78922 0x2bae27486c295d3) (w 0x222c4444aed861a 0x1bd4578c7d115df 0xe8a57ac3a315e7 0x63c57a4af795e2)) (q (w 0x2be615482c495eb 0x1b0239fc73f101d 0x18ac2d54afb8d4e 0x12ca57fc96d15fb) (w 0xc4c3604b0187a2 0xa74571806e9607 0x8c41d04ae3870e 0x22243e983310de6))))) (q (q (q (q (w 0x1d0c39c873b0f8e 0x2b8e18d8ae28463 0x2c1635d87411101 0x6cc0374b078f72) (w 0x1440474b09833e 0x2c360e782c29617 0x1d5a587c52b0b05 0xb623abc0630e6a)) (q (w 0x1441244b11862a 0x2c5606282d69627 0x1ba58bc86b0d2d 0x14bc37a4b19835e) (w 0x2c7639f87b69637 0x1ec458fc88b0ed5 0x2c8e3a087b89643 0x21d443b823110f1))) (q (q (w 0x14f421c42318d72 0x22543e74b258a9a 0x2ca625286a4964f 0x2264595c87b102d) (w 0x2cbe0f885d4965b 0x22643dfc87b0f7d 0x2cce2aa87009663 0xea259ac5610e0d)) (q (w 0x159c2c14b378302 0x2cee43d88789673 0x226259ec2b905a1 0x224a59fc84310f6) (w 0x6242c14b41912a 0x9225a2c5271687 0x1d043e24b478092 0x210e43d88428f8b)))) (q (q (q (w 0x224a5a4c6ab0d89 0x2d2e1d38b27964e 0xae45a6c35505a1 0x2d465938708969f) (w 0x173a42fcaef10bd 0x1f441d44b538c06 0x2d5e445883296ab 0x2baa5acc5831112)) (q (w 0x20e441b4b5b8632 0xea25aec7d7106f 0x1aa43604b5f95e2 0x2d8e2a384c896c3) (w 0x1bfa5b2c6dd0df9 0x13845b14b678aaa 0x2da62a484c896c7 0x1afa5b5c69b0d7d))) (q (q (w 0x138435f4b6d8d52 0x2dc634e82d496df 0x2dce15c830105a9 0x2dd616a869d0d81) (w 0x109c3a788850ff5 0x22543b44b7780c6 0x2dee0788b798f76 0x1b1a5bec1690249)) (q (w 0x2d044184b7f8626 0x2e0e18b86c69703 0x2d225c2c3190d8d 0x2d441d04b878602) (w 0x1e4642b879096a3 0x8522dfc5bf0e11 0x1a9c5704b89862a 0x2e3614e82169717)))))) (q (q (q (q (q (w 0x2e3e39d880d096d 0x2e4627681b10221 0x1a5c9c3db0b51 0x1ba5cac9c51176) (w 0x1ada51bc8d3146e 0x139c52a4b978bb6 0xc7c3634b9989e2 0xc544ce4b9b89d2)) (q (w 0x13943634b9d8642 0x13c43634b9f862e 0x2e8e1ed84149743 0x25245d2c8ab000d) (w 0x2ea631a85aa974f 0x2af443b4bab92c2 0x2ebe148820e975b 0x2eba5d8c3db0b5d))) (q (q (w 0x22143ce4baf8636 0x2ece3d687d08f3b 0x2d525dac6350df9 0xa744bd4b558e72) (w 0xa4c4f74bb792ce 0x83a149cbb70522 0x202a5dbc291061e 0x285c0034b5796ae)) (q (w 0x284c0034a1791ce 0x222c3d34bb991c6 0x1dd644287748f4f 0x2eee45f89df000d) (w 0xe9a3eccb050fb1 0x2ef635b8b0595a6 0x18ac14b848b0d11 0x2f0624d84b2977f)))) (q (q (q (w 0x20d25e1c1b10215 0x2f162c3873b8e76 0x105c20a844907c5 0x2f2625284c8978f) (w 0xb725e5c62f0df9 0x2eb435c4bcd855e 0x22bc4b58006979f 0x2f4e145806e97a3)) (q (w 0x1dfa3d4c8650f51 0x22fc003477f8e82 0x2f5e39e87b497ab 0x8525ecc0cd0211) (w 0x1aa42e84bdb804e 0x5860b0806e97bb 0x20e44474bdf84b2 0xbde34e82f697c3))) (q (q (w 0x10521bdc37b00dd 0x1c5f1c3cb079a 0x6c4277811097cb 0x2fa615382c697cf) (w 0x2fae4518901000d 0xbcc5f6c6990681 0x2fc635483ec97df 0x1bd25f9c68d0de9)) (q (w 0x262c0034bf58da2 0x2fde37483469317 0x1f9e3b288570fcd 0x1bea5fcc6ad0e35) (w 0x196438c4bfb8dba 0x2d565aa87b097fb 0x13bc3634bff8596 0x300e1b582d09803))))) (q (q (q (q (w 0x1bea602c1f10429 0x6d2603c451089e 0x30262cb859f02c6 0x1a0a5c9c60b1725) (w 0x189c2d946838c16 0x303635386be9817 0x1df2607cbb30595 0x2a6c5f4477d9116)) (q (w 0x18d42d44c118d6e 0x234e46980069827 0x305627480c1021d 0x161a60bc1ef00dd) (w 0xe1c0374c198a4a 0x229c0034c1b870a 0x307e2a786fe983b 0x30724c5c8b31315))) (q (q (w 0x21dc35c4c1d924e 0x30863d887398e72 0x139c469ca0311a5 0x308e1b386fe9407) (w 0x1b8421c4c258aaa 0x167a614c6df184f 0x249c0034c2b8906 0x235c5038006924f)) (q (w 0x30b618b82d0940f 0x8dc11d85f70445 0x30be060810a8447 0x30c60f7838905dd) (w 0x30ce3a188930e15 0x1bfa61ac38d05e5 0xc843634c3786b6 0x30ee2b3870a9873)))) (q (q (q (w 0x200a1bcc37906f5 0x1cd6213837b8e6a 0x30845f447678ece 0x47c1c58bee987b) (w 0x6940854bef857a 0x31064d48006987f 0x1ae2621cba9132d 0x27fc0034c45960a)) (q (w 0xe3c1c8806e988f 0x31262ff8338871f 0x1c6a164c2a90591 0xe2419f4c4b8aea) (w 0x313e3fd8426989b 0x16a2628c0c905ad 0x8946264c538c16 0x47c1c58340844b))) (q (q (w 0x3156112806f189b 0x250262bc68f0de9 0x13b461f4c59854e 0x203643d880c98b7) (w 0x2d7c37a4c5d911a 0x196c146868698bf 0x318e2f686bc98c3 0xcc2632c68f0e15)) (q (w 0x1a542594c678dae 0xffa634c0b1058a 0x135a635c40300ee 0x1cc1d34c6d8936) (w 0xf2c2d84c6f80ea 0x6dc03381ba98e3 0x18743168c26836f 0x22320ddc7030dfe))))))) (q (q (q (q (q (q (w 0x1b2c3794c2790f6 0x31d615482c298e7 0x31de32385670e19 0x1c9639287f9084d) (w 0xf5c3fc88830fb9 0x12bc21380b90ff3 0x1a3436786cd0962 0x31e640588890de2)) (q (w 0x31ee044825b00dd 0xa3e150828f00dd 0x8625fec6dd17f9 0x7c42e842198086) (w 0x16e62dc870898fb 0x221a146c28d00dd 0x22543d74c7f95b6 0x5cc1d14c819126))) (q (q (w 0x321632a85ce9907 0x1c7a643c6210b55 0x1a1c14783870aea 0x5c2644c6590d5a) (w 0x1c6c28686af01ca 0x15cc0cf83870b36 0x1ab41f585ce81cb 0xd8437f419f8cb2)) (q (w 0x323625284cc9917 0x2ec39188830eb5 0x2a7c379475b800a 0x5a4330871c991f) (w 0x1ab419f8341044e 0xef20b4c6e90d3a 0x6b60d6829b0636 0x10e2648c50d0249)))) (q (q (q (w 0x204a649c4550c0a 0x2c41654c95912a 0x151c27084ce992f 0x323629f8c8c9933) (w 0x1bca64dca9b0585 0x30a264ec18f16be 0x6ee0dd86fd089e 0xb825a8c68f16a1)) (q (w 0xe82614c01d003e 0x1b443798c9f95e2 0x2a6e54d82c49943 0x328e15385e70d6a) (w 0x328613d86131941 0x2c62652c1e505b9 0xaa45864b19833a 0xd641138246994f))) (q (q (w 0x32ae568876c9953 0x1dc22d6c62b0b59 0x3cc43f8cad9072 0x49a657c0390d7a) (w 0x23bc0034cb182ca 0x78416e4cb3943e 0x32de0298248996b 0x1cbe213872f0ffd)) (q (w 0x74410647ff904a 0x32ee31985aa9973 0x1ae265ec6dd1965 0x178435d4cbf9536) (w 0x330e05884b29983 0x1b0a662c3650e05 0x33261868cc789de 0x1afa665c03901ed))))) (q (q (q (q (w 0x333e34c8ccd89d6 0x3c2668c4f10d7d 0x15fc0784cd3831e 0x335e27886c499ab) (w 0xe8a58fcb1f1015 0x1ff42134cd98302 0x336e23b85868ffb 0x8341d38ad10f2d)) (q (w 0x33765ae858695a3 0x1e5a582cb0518c5 0x2eb4258479790f6 0x1b0266fc49b0d76) (w 0x6245de4ce18d32 0x2014441874c99c7 0x2b7a672c47f00c6 0x339e53b8adf855e))) (q (q (w 0x91a39ec73d0f31 0x339c4df424780a6 0x1f4c3df8ca499cf 0x1d0c06c8a9c99d3) (w 0x131c08184cc8e87 0x3141694a9d8d3e 0x326c35d4ceb86da 0x2c161398b049937)) (q (w 0x2baa676c32115d5 0x2c8407b4cef863e 0x1d3e3a7806299e3 0x1db23a0c7410ee5) (w 0x2f843b8476d90f6 0x2f8606c82de8ee3 0x33ce379885f0cf9 0x1e6267acc5d0961)))) (q (q (q (w 0x2f5e64b879997ae 0xb1c67bc6950961 0x314a67cc7b11016 0x33f63788cfb87a2) (w 0x33fe4058889096e 0x202c201888b0fdd 0x3540688acc9a03 0x341615382c29a07)) (q (w 0x33fc683c68d0961 0x13ac3634cff9016 0x342e56e8be09a13 0x12c2686c2af073e) (w 0x168c55b4d0f8a4a 0x2c407b45a38b42 0x344e1af82d89a23 0x21e268ac8350b0d))) (q (q (w 0x2f1623b86bd178a 0x345e16a86a30995 0x222256acad50d71 0x9840b047398e72) (w 0x10120b0c2f505e6 0x137c2674d1988f2 0x14fc2894d1b8a92 0x347e2aa84c89a3b)) (q (w 0x1b1a690c69b098d 0x2c841624d23863a 0x339a693c0f71a4b 0xd1a673c6a90d56) (w 0x32ac1d44d298452 0xb5a696c0f51a57 0xe8a697c2bb06a2 0x34ce5f08d3195ba)))))) (q (q (q (q (q (w 0x34d60ed82670421 0xb62401c803084d 0x14ac37a4d37861e 0x32fa69dc6d11a73) (w 0x222c40580b719ee 0x15269ec6b910ee 0x1aa4362405588ae 0x2c7658e84b09a7f)) (q (w 0x2de407a4d41858a 0x351635586c09a87 0x324a6a3c31705b1 0xf3c37f86fd0a12) (w 0x1cec40b45098d3e 0x135c40bc5830e77 0x173a6a4c0d90306 0x12ba6a5c6ad0cb2))) (q (q (w 0x21cc3a34bad975a 0x11dc21d8c788e8f 0x218263cc5250cfa 0x85a6a6c87910f6) (w 0x4426a7c1f10086 0x21cc3ef4d5181ce 0x220c39180048fbf 0x1440d081508e47)) (q (w 0x3556365870a9aa7 0x355e250856309a9 0x8a26accc57197d 0x1ce462b4d5b8c12) (w 0x1ecc61386f49abb 0x35866ae8cbe9abf 0x1ecc43d888d1ab1 0x12c23d9c5150162)))) (q (q (q (w 0x2f3e1628695179e 0x1ece28a80b10f66 0x2f3a6acc8bb00dd 0xf442d44bcf8a2a) (w 0x359634a8cbe9ac7 0x1b2c6b3c7390de9 0x35ae6af82c49ad3 0x156e2af842d0ab5)) (q (w 0x1a022afc6590ba1 0x1ada6b6c06f0cb6 0x30845864d6f8bd2 0x10dc2ac4c219aba) (w 0x156231ec4550c7a 0x29a2215c42b0866 0x126c26c44338c26 0x35c639c86f89abb))) (q (q (w 0x1a3425744338866 0x22344058d738dea 0x21e443b887b1116 0xaf41a683409aeb) (w 0xf446ba86b89aef 0x18f428a84330b66 0x10ce37784a9045a 0x244431ec6131ae1)) (q (w 0xa741be83bc9ae3 0x2fd44aa89d10636 0x1ae443c887b111a 0x1bbc254855b0346) (w 0x27ac48685151842 0x1c726bcc4330f66 0x18a42ac81a90a0e 0x1bc6b683850cb6))))) (q (q (q (q (w 0x23cc4518907053a 0x156c0d381990346 0x1ce45fa4d6d8856 0xd346bec8fb1af7) (w 0xdf46be4d7f8776 0x35f6479829d1afe 0x35fe23684670d0d 0xc6c1de838515c5)) (q (w 0x422571c29d1afe 0x2b8c6c0c0250046 0xc6c14e83bf028e 0x35b46be8ba515c7) (w 0x10ac28a8c210ab6 0x35e45ea86ef0952 0x12a4377842b0866 0x186c2d544338f66))) (q (q (w 0x14f421c89eb174b 0x10cc4f289df0a9a 0x2abe2178aae97ab 0x203c6b6c49b0961) (w 0x2dc16287b71072 0xa9c5ea89231af3 0x36025eac515134a 0xe1c1b9806f028e)) (q (w 0xef41df837d070a 0x2dc66f43878636 0x14f46c0c8f11afb 0x195c48784390bc2) (w 0x6a460d871d0cb2 0xe1c48088a31206 0x122c2ca84870b16 0x1bbc16084670922)))) (q (q (q (w 0x10e26c1c29d0a2a 0xa74344845501ca 0x6a42a6837281cb 0xeec0728d858dd2) (w 0x196c32b8b0900de 0x1a6438e40e5853a 0x396072871f8e3e 0x3942ba8c6100dd)) (q (w 0x115432b843881cb 0x240428386890d0e 0x34a41b94d87920e 0x1c6c29e850d0d3a) (w 0x1a2422a81a90872 0x6cc1dd871f0cae 0x8b416080e500d2 0x241c4518901053a))) (q (q (w 0x1ee405b8bce81cb 0x224429e87db11e2 0x115432b86f70872 0x1b4434486870c16) (w 0x361c072837d11f6 0x14543778901120e 0x3961168d83053a 0xdca694c03d011d)) (q (w 0xef41df837d15c6 0xa7407281b10636 0x8b437782c117aa 0x2fd2072c4330f66) (w 0x35ec4e54ae3953e 0xdcc0a48d29070e 0xc6c1de83bf06fa 0x145437782c10362)))))))) (q (q (q (q (q (q (q (w 0x2f5631e89ee8293 0x34a601280230221 0x1674235857500de 0x42404e8ca29b07) (w 0x8c47188b71192 0x2fe43304d87804a 0x1c7c1b98aaf0dd2 0x2a8655086f8955f)) (q (w 0x284c4fc86130bce 0x27e638f865d0872 0x13645fccc9510e9 0x29c424d83e71982) (w 0x5c26c4c63d145a 0x4f44fc8d89019e 0xee4557854d0a7a 0x1bbc1608c1b00de))) (q (q (w 0x4f611685150952 0x361c09e863d1485 0xa2c6c184ed0b12 0x6c418d81490536) (w 0x10cc116851517aa 0x1ecc28a8d7101ca 0x51c557413d81ca 0xa2c02183b90226)) (q (w 0x119c1c384951836 0x35420a4c31b0896 0xc6c0a48067007a 0xb045ea831b1a52) (w 0x165411685150dde 0x4f46b8858b0b22 0x10cc3d985150952 0xe5403740e581ca)))) (q (q (q (w 0x7c4330413d8726 0x11b4350860705e2 0x526357871f0e36 0x5242c585891b05) (w 0x6b41de829d0516 0xc245dd81b10706 0xef414d8bd28293 0xee20b8c58d0aea)) (q (w 0x15340f783731612 0x1a8437481a905e2 0xe0c18181710e36 0x240447e88a3120e) (w 0xb0407286af0292 0x10cc3d9822d0dde 0x178c2a68d8081cb 0x196432b890f0872))) (q (q (w 0xa3c1dd8d850e32 0x141c2ba863d1222 0x145437782c10b1a 0x241c4518901045a) (w 0x11542d4890c8293 0x52438d81a9089e 0x23f447989070706 0x39421987b31202)) (q (w 0x51c06641498d5e 0x96c6c180850226 0x1c6c38c858b0b12 0x6c41dc83bd0d5e) (w 0x284a0a3c383060a 0x3614462828f0c7a 0x8b428a86ef0582 0x11b4235871e82e3))))) (q (q (q (q (w 0xbcc0708171035b 0xef41dc81470d42 0xb040d883050706 0x27aa0a3c6af0952) (w 0x6a422784550b52 0x248a0b8c9e513be 0x27b42a685e31afa 0x145432b86590872)) (q (w 0x141c5ea89e513be 0x1abc28a871b0e32 0x5240a38171128a 0x27b21b9c43301ca) (w 0xe1e2f1867f0cb2 0x27043688d5f194d 0x251428a8373071a 0x3942198149028e))) (q (q (w 0x184c2f48aa0828f 0x186c28384388293 0x19641c3871708aa 0x27844f6848b0d5a) (w 0x326c2f685e313d6 0x222c43b8d6f13de 0x73c1538d050f62 0x27944a289a502e2)) (q (w 0x51c072843313be 0x8c014841682e3 0x16742ba828f06e7 0x23222cac1b109da) (w 0x1c7a303c8ab0bda 0x277e1478c1b0aea 0x1a1c15085950c0e 0x17b42768a2293f3)))) (q (q (q (w 0x27e4235894f0b3a 0x306c38f49f98362 0x122c2c586071447 0x27e64fc84670922) (w 0x2a864a585e31455 0x2abe2f68cc112ad 0x2f4e1e583cd081d 0x1a2428384550872)) (q (w 0x122c27685950b3a 0x195c32c8aaf1542 0x2abe0d889f908da 0x240c487848b1911) (w 0x228c48385ed0bc6 0x1b444e24bd591e6 0x10e41dd86f7069a 0x1c5430584550aba))) (q (q (w 0x16542ce86890a0e 0x1454377848b09da 0x165632b846d0362 0x2a842f685e112ad) (w 0x21ec44685950e2b 0x27e4557865910f2 0x24622cac4a917aa 0x10e24a4c949164a)) (q (w 0xd341a081210a9a 0x26a448f837d0dd2 0x2c3468289a3054a 0x27e64a481cf194e) (w 0xb2c16281cf18b1 0x195c58389f9016e 0x162c51149f988da 0x186c511c67f0922)))))) (q (q (q (q (q (w 0x253c455894912aa 0x162c38f4aa1961a 0x268c305837d0cfe 0x1a3c15382a90dee) (w 0x2f3c05b85151542 0x21ec3ed888d0f72 0x27e435d88791102 0x11a40cf45958b2a)) (q (w 0x17446a58027079a 0x25520cfc6590d5a 0x51c2ca49f9839e 0x10cc0b887b301ca) (w 0x25040a489b88b2b 0x2a861e8840e8293 0x158426a84af07ca 0x178c35d4aaf8b3a))) (q (q (w 0x1c6c3568a71179f 0x14542768aaf0b16 0x21dc3d788951026 0x20e440787b11116) (w 0x162e1538b0d0f6e 0x162a62cc5ed1935 0x112c24681a91836 0x28b4276849b155e)) (q (w 0x284c47181b118b2 0x203c6b789111486 0x222c41c881310ee 0x1ebc3d887b7112a) (w 0xa9c28a81cf161a 0x162c31e89588b17 0x51c0b885950292 0x1ecc28a843301ca)))) (q (q (q (w 0xe041bf806e81cb 0x52631f8b34828f 0x103a0b8c63f0b9d 0x135a1bfc44f0896) (w 0x179c5154433819e 0x6c42ad458b8bb6 0x180c21c45958346 0x18f6343868908aa)) (q (w 0xbcc17880e1182d 0x1ece507800681c3 0x3102407c42b000d 0x14546b44813916e) (w 0x2abe1e885ae941f 0x39428a8d691965 0xb1c3cc820881cb 0xf5c3e687e08f33))) (q (q (w 0x1f8600284410e66 0x2cd624d8bad0d71 0xeea1c3c48b070d 0x2eb660d806f050e) (w 0x2c2460d865b0e3d 0x1a120d9c58d0366 0x35fa2c6c6570c3e 0x2dc6a04b09852e)) (q (w 0x25c44b5863c982f 0x310415089de9883 0x25ac29e8b250cae 0xa862458971115e) (w 0x26a45928d3d123d 0xa5c2c68b090a2a 0x196434349a98916 0x229c62d88a293bf))))) (q (q (q (q (w 0x2482620c0250046 0xeea694c9c5164a 0x34a41a58d5186fa 0x2dc0588c410366) (w 0x122c14b858d013a 0x21ec4468bf5197e 0xa9c28a86b910f2 0x246a0d9cb091352)) (q (w 0x14540d982a11a7a 0xf5c3ef88508367 0x12c422080b90c2e 0x222c405849b166a) (w 0x2602150c6b910ee 0x84a2c6c1b3141e 0xf3401483ed0b9a 0xf2c1f145cd8d0e))) (q (q (w 0x2dc05888f087c7 0xf8c2e6841290a3 0x122c34484550952 0x173614b8b09177e) (w 0x23c24d4c5151ac1 0x2dc0588901164a 0x187c2e680431352 0x2c2414b848b0d12)) (q (w 0x115c028855c8b9b 0x2f4c31e49a9811e 0x23bc1bc89da8c7b 0x141c31e4bd39aaa) (w 0x1bbc2ca84ed0b3a 0x24ea6afc2970916 0xd8c6b08d69016e 0x164e28a8593077e)))) (q (q (q (w 0x157413286310d09 0xd8c1a585070736 0xef41df859d02de 0xde449043bd852e) (w 0x21446b04631914e 0x164c1de81ab10a3 0x12a437782c10652 0x357c14b85150d66)) (q (w 0x6cc2c68b090b9a 0x2c2a0d9c4a90916 0x159c4ed43bd891e 0x159c46b458d939e) (w 0x2f4c2c6837911de 0x1ae443a88951126 0xdf445d8c1a8b27 0x10c42ac45938b26))) (q (q (w 0x14341a045cd8852 0x12a44074b098a16 0x164c1dd4b0b8dde 0x21e443d888d17ea) (w 0xd8c2e685150d72 0x156c2ca8297077a 0x164e37784a90366 0x3292613cc2717e9)) (q (w 0x250c4e98d5f854e 0x1eec4468bf51346 0x21d443c889510f6 0x35f64578b0a9ae3) (w 0x115e0a5845700ad 0x164e0d985931af9 0x1bc434b85f90541 0xa9c36587070936))))))) (q (q (q (q (q (q (w 0x270c4d189db0b1a 0x21ac449888d17ea 0x21d443c889510f6 0x8c58542a18d72) (w 0x164e0d985930bf3 0xef614b81a70779 0x175a6bec0270425 0xfbc1504d818c7e)) (q (w 0xa861bc8c1b0cce 0x236c25b862b1ac5 0x2c443b888b1016 0xa8615088a30d72) (w 0x9246c1c60b0de1 0x2740a284b10d1a 0x21e443d888d0a2a 0x51643b888b1016))) (q (q (w 0xcf61a186a10679 0xd0e14b8d7d1615 0xa841a18329076d 0xb0414b8363077a) (w 0x17342ad85150d66 0x6cc2c986ef0952 0x182c2d989768543 0x12dc34683d10de2)) (q (w 0x222c446880b0962 0x2c443c887710f6 0xed21a1c8f50d72 0xede0d380410652) (w 0x164c1a185f90541 0x1ae20d9c5150366 0x14340a58145828a 0x23e047844b0ab2)))) (q (q (q (w 0x165414a803f00a2 0x1bbc254855b06c6 0xd0e22584968543 0x14342ac84550491) (w 0x134c2e343bd8296 0x268c5718d6e8897 0x1d4a24bc9b91282 0xf4420944d390ae)) (q (w 0x2c2c0118029166a 0x173415083430a2a 0x2eec0d986ef0952 0x22bc00342a181ca) (w 0x1bbc254842b01ca 0x164e015810a8687 0xef2150c2a10685 0x69c14a8051028a))) (q (q (w 0x1bbc254855b06c6 0x30640c68d028687 0x6f4378866b0c96 0x12dc3658709002a) (w 0xb7c4ed83bd99f2 0x306c05882a705ba 0x273c4e188b91392 0x22ec47d89d51346)) (q (w 0xef22fccbf51016 0xa9c16e82df0162 0x238c45b88a311de 0x6446688c311ae) (w 0xd0c2fc837906fa 0x1bbc25485cd0a2a 0x21d444a88930f76 0x21e443d8835111a))))) (q (q (q (q (w 0x1ae443b888b1016 0x1441db808e8687 0x1acc16081a7052a 0x1bbc254855b06c6) (w 0x69e0118d7c811f 0xb041da83291616 0x12a42ad83630d66 0x31e21dac3430dde)) (q (w 0x222c1538c290fc2 0x21d444a87bb10ee 0x1ae443c887b10c2 0x540e5849f116e) (w 0x17a467c84b1096e 0x238c45188ab0162 0x202c46688c311ae 0xede35c88771116))) (q (q (w 0xed41338291000e 0x1bbc254842b07de 0x80c67c43b58a2a 0x22ac0588d11076e) (w 0x145458588a3034e 0x1dcc43b888b07de 0x5cc35c88810fb6 0xedc03741a7876a)) (q (w 0x69c1338291050e 0xd0c04783b50332 0x17342ad83ef0a2a 0x109a047c6ef0952) (w 0x18340ccc6110ff2 0x1a3424e80150de2 0x223440584b1096e 0x21dc61e887b1116)))) (q (q (q (w 0x23d435c80b110f2 0x25a44b7896312f6 0xfbc28a82a1011e 0x23e0728bbb0366) (w 0xfc4d485070b39 0x69e2768595091a 0x80e23584670b39 0x274c2ce840b0ba5)) (q (w 0x33c31f864718b6 0xb7c365870903b6 0x276c2b082a705ba 0xde45e989d51346) (w 0xd8c0a282031836 0x12a40d384ed0b2a 0x225444987bb0dde 0x21ec4468bf510ea))) (q (q (w 0xa8628a86b910f2 0xd0e21484310ab9 0xd8c15081451881 0xa8628a8d3d01d2) (w 0x34f415083430c61 0x21e443d888d17ea 0x12a40d385150d72 0x1bd20d3c1b30dde)) (q (w 0x2fd44ed82a18d96 0xa9c4d143b58a2a 0x307405b82c515f2 0xed444887db0f72) (w 0x12a41a18c1b06f2 0x69c54b43438dde 0xede6b489da876b 0x2c9409d82270679)))))) (q (q (q (q (q (w 0x2a6c6b743bd9882 0x10a649d895f016e 0x10c636585150de9 0xeea2aeca9f0de9) (w 0x17e637784a90b2a 0x34f443c8c271241 0x2dc57c46318d72 0x17e41a586308cd7)) (q (w 0x69e28a81a7076a 0xed601280231721 0x76c3a9c63f0ba5 0xb7436587090ee7) (w 0x22345fa8d7113b6 0x225443d87bb1126 0xa9c28a887510f2 0x16745c8840b0d72))) (q (q (w 0x306c24b816f02d6 0xed4101837900de 0x12a42ca8515075a 0x282a1d6c4ed0dde) (w 0xcf411f83b598e2 0x8fe0378007023e 0xef609488c50779 0x5a637481691895)) (q (w 0xd8c07483bd047d 0xa441438295075a 0x19ea11fc1b3034e 0x1c7423783bd8c7e) (w 0x276c37285750b3a 0x22ec2f4806f1ad2 0x2fd469489d51286 0x21e443d888d10c2)))) (q (q (q (w 0x12a42ca85150d72 0xeb411f84ed0dde 0xa5414382670252 0x13b40d382910406) (w 0x6cc37784a90b2a 0x5a46b48428847f 0x247c1d6806f054e 0xa1c69e8935114e)) (q (w 0x69c1488203052a 0x1bbc254859509da 0xd2c11f85150366 0xeb605b8d6a834f) (w 0x145411f81a70c61 0x8fe32e8718834f 0x26a20d3c1a717a1 0x2a5a205c48d0082))) (q (q (w 0x14f40d5840b06f2 0x222c4058d6c8817 0x1ae424bc8770853 0x1f8648380b10e3b) (w 0x22345fa8be111f5 0x21e444a887b0f76 0x1fe615386b910ea 0x12a437787e10816)) (q (w 0xcec120440b8a2a 0xca41df433b8296 0x6ac35982c10816 0x1a346c1432986c6) (w 0x90e11384b10486 0x228c205c0b11ac1 0xca628a83290fc3 0xcf411e80cb0295))))) (q (q (q (q (w 0x6ac0378379023e 0x32e14a828706c6 0x253c05885e919bd 0x1fe211eca43120e) (w 0x8f425482c10196 0xca43f085150522 0x102c47c423d8a2a 0x14544288515047a)) (q (w 0x540cc86f0847b 0x12c425b868d093a 0x17c4446880b19f2 0x21dc592887b1116) (w 0x2c435c885110f2 0x25ac4b8897b11ea 0x69c11e896912de 0xfbc5dd81b3011e))) (q (q (w 0x1a02047c0e50a2a 0x52a0ccc7090c7e 0x22fc40741a7848a 0x1e020d9c4a90dde) (w 0x33f211ec74d1106 0xf7c2d942458d1a 0x115465b4329996e 0x13cc085440b8ab2)) (q (w 0x51458580250046 0x16542ad83630d66 0x6cc04786ef0952 0x2c424d8d0e8f03) (w 0x1e0458588d71146 0x1ae443b888b1016 0x337c04e810a8f03 0x9435984a909e6)))) (q (q (q (w 0x165458586070046 0xa4428a84a90dde 0x1fe60588cde8fc3 0x1f8400388a30c0e) (w 0x10ac28a87810522 0x23c0d986ef0952 0x16041f884d48f03 0x1b341e987348fc3)) (q (w 0x1bd46ba87330d9e 0x21ec44681cb000a 0x1cce05380b910f2 0xb0a11ec23d00c5) (w 0x91425b47358e66 0x10ac22783de848b 0x1bbc25489770b66 0x223436586f10c16))) (q (q (w 0x145435c887910f6 0x203e072898101ca 0x17e239ac73519bd 0x2fd44b2896706fa) (w 0x1ae443c887b111a 0x1c822fcc0e50a2a 0xd042b0863f0d3a 0x11dc08f85810cf6)) (q (w 0xa6c149806f0bce 0x1ba41be834d0516 0x17b439a428b84ce 0x203c2fc828b127a) (w 0x25bc4b488ad0b9a 0x20d4153896d115e 0x22043ed87b910c2 0x22345fa8965069a))))))))) (q (q (q (q (q (q (q (q (w 0x145435c887910f6 0x156c072896712ea 0x343a145c6ef0952 0xa2c47a80b1048a) (w 0x222c4bb888d1016 0x1ae443c887710f6 0x14543c0896312ea 0xcea122c08f01ca)) (q (w 0xd2c1dd837900a2 0x119c342428b852e 0x69c028837908da 0x69e1a582970776) (w 0x1bc414586cb1495 0x14540a281a70c16 0x1ae443c887b111a 0xd2c14b83bb06fa))) (q (q (w 0x69e37784a90b2a 0x1c24378863f0d05 0xd0c49d84910d96 0x224c28a8d3d034e) (w 0x21ec4468875112a 0xeec1be86b910f2 0x12a42ca834b052e 0x164434241a78dde)) (q (w 0x1c2430f810b0c7e 0x23bc59281450d96 0x23144678023114e 0xdf416f80cf034e) (w 0x12a42ca82970776 0x145469e82a70dde 0x21d444a88930f76 0x29ba0a2c34b0d72)))) (q (q (q (w 0x1b2c50f8b250c46 0x69e28a860b0de2 0x69e0d383b5000d 0x1ae443c887b111a) (w 0x182c1948a3c8517 0x27fc52586cb0de2 0x223425485150516 0xd2c35c887910f6)) (q (w 0x1bbc25485951aa2 0x35a4525428b8696 0x21ec4468515034e 0x2eb20d3c6b910f2) (w 0x6b41be834b02d2 0xa1c14a81a706fa 0x1bbc25485950516 0x15b45bb4145828a))) (q (q (w 0x127455b41698ade 0x12c40e981cb093e 0x249a0d3c80b19f2 0x5160a285151a7a) (w 0x1a7408585890e35 0xdf419e833f0276 0x89c3758d6911de 0x233c01188a7164a)) (q (w 0xd2c0a28025118a 0x34f437784a90b2a 0x2fd41db81458a2a 0x1ae443c887b111a) (w 0xfac2ec41ad8a2a 0x35c40ed86ad0cba 0xefc18d81ad05ba 0xa9c37784a90b2a))))) (q (q (q (q (w 0x22ec43a88950f76 0x271469e89cb1a52 0x21e443d888d17ea 0x51431883630d72) (w 0x1ab46b841ad8a2a 0x6a460d85750e36 0xa540378d6913b6 0x15340d68291050e)) (q (w 0x18c44e588bb138a 0x2eec122808f028a 0x21e443d888d17ea 0x51640985150d72) (w 0x1bc4505860b18e1 0x240405884b10d1a 0x21ec4468515000e 0x21dc445880b10f2))) (q (q (w 0x2c412141ad8d72 0x6b446288a3164a 0x21ec44683630a2a 0x21dc445880b10f2) (w 0xf4c0d341ad8d72 0x2c9405885f1096e 0x231446688c31146 0x6b414880cb1156)) (q (w 0x202c28a84a90582 0x1eec61488771116 0xa9c35c8875112a 0x1bc46298a3c835b) (w 0x12c425b868d07a2 0x202c0d689070162 0x21dc43d888b111a 0x2b6428a86b910f2)))) (q (q (q (w 0x2c467f89d0835b 0x222c4468bf511f6 0x1ae443c887710f6 0x2eec42881ad0a2a) (w 0x14540a2808f048a 0x180c2d541459026 0x90e54f86f6835b 0x2602145c8771981)) (q (w 0x186c4bb42939ad2 0x35a44c086571446 0x22bc4b3851512f6 0x5144b8896b164a) (w 0x316214dc24501ca 0x23d418d893d0e66 0xdf41dc8cdf0162 0xa9c4b78969115a))) (q (q (w 0xa4c6bd89650d72 0x35ec4b2834d0bce 0x91428a81ab0536 0x5144b6896312ce) (w 0x25e2122c08f01ca 0x1ec40cf888b0516 0x328c162898112f6 0x91448d80b71ad2)) (q (w 0x5144b1896d054e 0x23e0728515011e 0xddc15e8b090815 0x51637784a906c6) (w 0x51414b85b114d1 0x2c242ac8455089e 0x12a41b18377057a 0x35ec45d41458dde)))))) (q (q (q (q (q (w 0x14540a28007033f 0x1bbc254842b011e 0x18340d341458366 0x35dc09c83ba848b) (w 0xaf41bb82f90d32 0x2c2c0cf8027004a 0x6cc1b1808f0a2a 0x9164458244833f)) (q (w 0xbbc18287f91145 0x2fd445d82bd06ee 0x1af443c887b111a 0x9401388ab0bd2) (w 0x67c14885151616 0x51604781b3028a 0x67e36582430d6d 0xaf43758227067d))) (q (q (w 0x90e3588c7c8367 0x1441248c930481 0x272c45d89c5028e 0x9061bb83630a7a) (w 0x51a124c305077d 0x14412489071146 0x45404e80b10296 0x1f1c3dc833315f2)) (q (w 0x221c44888950fb6 0x90415486d117ea 0x51e1b181ab0a2a 0x27540d9c1b31649) (w 0x24040d942419426 0x222c0d3424991f6 0x35bc0cf88770c22 0x250c69485e90be2)))) (q (q (q (w 0x270c45c89c913b6 0x184412241a78a2a 0x17a46b7819f10ee 0x292c483894f0162) (w 0x117446589fb1486 0x24446b788f2833f 0x21dc3dc8af90162 0x2224448888b0fb6)) (q (w 0x51c54b424597ea 0xa2e4e58d58828f 0xa4e1bb83811af6 0x51c14382950772) (w 0xa6e1b185150356 0x69c35781a91895 0xb0403780cb138a 0x9042a681290952))) (q (q (w 0xa6c18282490162 0xa4414382950526 0xd8c28a8147052e 0x23140d988ba8197) (w 0xa5414983630196 0x32e28a8147050e 0xee20d3c55d0d6d 0x1ba438c41a9860a)) (q (w 0x272c0d4819f0d5e 0xa4c1b180cb08da 0xa5c1488287052a 0x32e28a81ab028e) (w 0x145412281ab0351 0xa1c14a82930196 0xd8c0a382970522 0x23c28a81451776))))) (q (q (q (q (w 0x32e67a86f4811f 0x516012802317b1 0x9c47786af05f1 0x2dc6b04147804a) (w 0x6a667b82c4833f 0x1f6c44587b91016 0x1c6a0d9c88110ee 0x1c6a120c50b0a0e)) (q (w 0x34f460e42458d42 0x3945e8808f0a2a 0x109c1bd87a2811f 0x2d0443a40e58442) (w 0x1fec44288548493 0x1dda143c4270ca6 0x46c149c0050e52 0xa6e2928d7a852b))) (q (q (w 0x2b32194c6eb067d 0x46c19b433b814e 0xa64144806e867b 0xd0e44a8b168513) (w 0xb0c0e185f5156d 0x22343dc86970de6 0x225443d87db10d6 0x1ae443a88791102)) (q (w 0x29c25586d10552 0x14741548cbf0172 0xd2e6b481c38a5a 0x1f1a044c08917bd) (w 0x1f6c3e54379912a 0x1b4439c86f286f7 0x22544498198876b 0xede1548cbe8333)))) (q (q (q (w 0x532205c5e914d1 0x222c44b442b813a 0x1c9c002450b8f92 0x156e0588af88ab3) (w 0xab415581d30e55 0xeb629783ac8abb 0x135a269c4d300c5 0x67a2c4c49b01b2)) (q (w 0x282c003419f8a5e 0x1736246806e8b2b 0x19922fcc25f1ab5 0xf341f5461f88da) (w 0xfb61e683ec87d7 0x15da2bcc46b0af1 0x11ac2bd457788d6 0x15ee236866288d7))) (q (q (w 0x129a1f0c3cb07c1 0x9c0fa44a7879e 0x188e236866083eb 0x39a0fbc02703ed) (w 0x9407140e7804a 0x124e233849281c7 0x112233c4670929 0x8c02340458046)) (q (w 0xf7e1e583de808f 0x31ea24ac3cd17e1 0x117c240446d88da 0xfa601083e88903) (w 0x15c201dc01b0075 0x1194329457188c6 0xf5e1e183d68c63 0x169a23fc45f08fd))))))) (q (q (q (q (q (q (w 0x7c0f545a78792 0x37e00e80de83d7 0x2e220f6c01f03d9 0xc7c5f346538086) (w 0x198e15782de8cc3 0x892332c2bd1861 0x18946544225857a 0x1bde2528d1c8d07)) (q (w 0x35da390c94f1291 0xc2c6a2472786ee 0x1cce5f18bc68e53 0x2f120ddc3cb0375) (w 0xf242d147358bce 0xa1e23282868b47 0x340a3c0c2bd18a9 0x1a9c67347a3803a))) (q (q (w 0x18f66bf863c8f63 0x12070c30901c1 0x1cc4002472d8e5a 0x5e39b8016800b) (w 0x18a398c75100c5 0x1d5403147378e9a 0x1fe3ac807e80c7 0x1412213c801084d)) (q (w 0x20f42d34505903e 0x180642686008b4f 0x1a5a3a6c86d0d2d 0x21c434b475190de) (w 0x141644a85048d2f 0x1fca300c8950c01 0x2194422475590ca 0x1ee643288628eb3)))) (q (q (q (w 0x206a3ddc8390fe9 0x20e403f47c79072 0x1f2644587c880ff 0x1d3200bc88b002d) (w 0x21ec3f8474d9116 0x1d4643d87508f97 0x1e6a3d5c7db0f55 0x220c39b479b8fb6)) (q (w 0x1f6e44288228e6f 0x15623f8c885109d 0x22146274559910a 0x169e44285a68fe7) (w 0x1d723f2c8730fc9 0x21cc3b1475d90e6 0x1e3e439878e8ec7 0x1fa2396c8570e59))) (q (q (w 0x20b400247e9905a 0x18e4168062800b 0x1d2a213c82d084d 0x1f343bd474b8f9a) (w 0x1e1e3e687868ef7 0x1a3cac7cd0f29 0xf3c00343cb8796 0x10d621a8006879f)) (q (w 0x1a1e0c3c1000d 0x230400343cd879a 0x1fd64fe80068f9b 0x10e2003ca1b000d) (w 0xf141f44439918a 0x233c62343e988c2 0xfae23483ea8ff3 0x12521f6c46907d9))))) (q (q (q (q (w 0x230c1e0446988d2 0xf3601483cc8783 0x1fd224ac0190f99 0x233c21c47cd919a) (w 0x1bde37086f68873 0x1eca2cac8db0b29 0x23ac00347b391be 0x1fd62f68cae800f)) (q (w 0x2cba3c0c3570f01 0x1e240eb47fb8d62 0x1fe403748018e46 0x203e1e584cc9017) (w 0xb7a40dc2a705b9 0x1a8c266481f854e 0x39e07381089047 0x1ff2416c69f0995))) (q (q (w 0x1bcc29085310d9a 0x1a745f648398df2 0xaac156872a907b 0x4843768726908b) (w 0xaf41c68bf68e4f 0x144e3768512909b 0x207c16287ad0f79 0xa5c1dd484f854e)) (q (w 0xbcc35881f690a3 0x2b3242ac2bd05de 0x20ba42bc3c10f9a 0xd5c58948638eae) (w 0x21ae248868890cb 0x21b6138860d16ed 0x281451c88d51599 0x21c634f84c890df)))) (q (q (q (w 0x1b0a439c2af1969 0xc4c43cc6ff0d32 0x338437f487b86c2 0x243a441c3610626) (w 0x1f3c56d8ca516da 0x23ec13982af0742 0x77416e488591ea 0x271c43982af0f46)) (q (w 0xe401989f71442 0x1db407880f7005a 0xe8c3e787d315b6 0x222e65580f69113) (w 0x222605581811111 0xf7a442c8851225 0x16bc2d5889388a2 0x1db406c80f0912b))) (q (q (w 0x2ac13983a90fa6 0x342c66c48bb8302 0x22ec4b288c1855e 0x23044794885910a) (w 0x22164428943118b 0x232e1578d0b0741 0x2484478891904e6 0x26ca442c8851236)) (q (w 0x1c2c2b085670b32 0x2d0435f87b10dae 0x9cc0c083a90f9e 0x250447c89a3123e) (w 0x234c44289631376 0x2784189898c8f63 0x265418989e8910b 0x27bc189899a919f)))))) (q (q (q (q (q (w 0x241e3b68d149203 0x1bfa493c2af0e85 0xd8443c49498d32 0xe44f0898d110a) (w 0x364493876901e6 0x1f1c26c48798156 0x126c06c894f8f86 0x1aa453a8ca507ce)) (q (w 0xc4c361896b855e 0x21e451889f3133e 0x276443d898490f3 0x21ec49c49719382) (w 0x21e44d4c91d1246 0x2de4331487992e2 0x272e06c89c581e6 0x24dc0558a2f0072))) (q (q (w 0x8ea43cc87913ae 0x9dc098867d040a 0xf442378901096e 0x1ccc20a84170c4e) (w 0x3c4363802b0c16 0x1e94404885d01e6 0x1bec06c89270ed2 0x2ac35f869908d2)) (q (w 0x27cc5bf899e8263 0x1e8a098c9a90262 0xb74439820583ba 0xcc01682af15b6) (w 0x4c609889708e67 0x46410e821b1599 0xccc63380f102a6 0x1ef43e187c9195a)))) (q (q (q (w 0x2714331802d0066 0x1bfc3648cbd01b2 0xabc52288e5142a 0x77402581168233) (w 0x1df416e8873026e 0xabc3b4876b15b6 0xd840558118826f 0x29fc4eb8937133a)) (q (w 0x46643c813113e2 0x23dc47e887b1225 0x21ec4b34131922a 0x1e964be897f12c2) (w 0x25144ae887b12b5 0x21ec4d2485d927e 0x4644c189bb137a 0x1ec409887a510ba))) (q (q (w 0x1ddc08d411991a6 0x1e9628182948263 0x319c199870b043a 0x24823d8c2af0dae) (w 0x217613988891196 0x2484497818f1a19 0x9cc42e84eb1176 0x3dc39980f090bb)) (q (w 0xe843e787d30eda 0x275c49b80ab0302 0x9cc42e8a15148a 0x217646786c08e67) (w 0x21e601c88850d81 0x3cc43dc7430ed1 0x36415789e10072 0x21e643c89ca910b))))) (q (q (q (q (w 0xd844c680391389 0x221443c86990dfe 0x2c0a43cc0ab01b2 0x28c44f9899f12d6) (w 0x220c4c2487990f2 0x248a442c9c113b2 0x3c2465c91d1106 0x149c0c18137826e)) (q (w 0x22f44ee89e313d2 0x3c2467c0d90156 0x2ac42e818310f6 0x159c6a4485d81b2) (w 0xd844ca89a10a4e 0x217434c86a70dfe 0x21e4275849b119e 0x217644282af1196))) (q (q (w 0x149c0c180d9026d 0x2ac43c84eb14c6 0x24e44748a19148e 0x81209bc85d110a) (w 0x4dc50b420583c2 0x1c2209bc8d30e66 0x1cce5a086d71b02 0x11ec48886271219)) (q (w 0x12e01b804b00fe 0xf5401881d1002d 0x12a00bc0b5009a 0x5c3958731030a) (w 0x7743998cbd0df6 0xb7406e80db03b6 0x23fc48183eb05be 0x1f5c3e889051142)))) (q (q (q (w 0x329448786a910e6 0x9cc1d087cf15b6 0x2d43954017855e 0x244423e8731022e) (w 0x245c65e87170cb2 0x15842b380db03ba 0x161c2c182df05ba 0x242c2938189151e)) (q (w 0x228447f801709d6 0x1f443be8c95120a 0x1aa443987d7106e 0x1f3c56d8ca5121e) (w 0x5e15782730742 0x244c00b888311f9 0x245447d88f711e2 0x5e08c88d3026e))) (q (q (w 0x26cc025c5271ad9 0x3dc01c89ab09d6 0x1f443e98abd0eda 0x2ac13981810752) (w 0x13444189a4809b 0x26ec4de88f9123e 0x46446980171306 0x1db406c8cd2802f)) (q (w 0x336427587d312ea 0x13648d80ab1112 0x258c026888312cd 0x25f44bf896111ea) (w 0x5e08c88d3002e 0x256c46288831289 0x250c4a0891912ba 0xb7200bc017127e)))))))) (q (q (q (q (q (q (q (w 0x230460e404d840a 0x198a03fcbeb172a 0x228a026c2af009a 0x5c45788a71176) (w 0xe8200bc2db11a6 0x2ae4079411784e6 0xccc3e487d08233 0x8ea09bc2730742)) (q (w 0x1f440a787a70092 0x9cc09b83a1022a 0x1cce2ea88de88f7 0x2d04384863f0ba1) (w 0x1e9e1578be08efb 0x1f3c42ec11717a1 0x1ec243cc7a715b6 0x11ec04c815903a2))) (q (q (w 0x32f430581370cc6 0x4a437f87030d92 0x2d041bc8adb055e 0x22841b681170f9e) (w 0x21e447a88f711fe 0x49c0a74137972a 0x5e09b801688f7 0x1600287a10441)) (q (w 0x18d42ca41378bfa 0x11cc5bb47b18e06 0x1ec61b787b090f3 0x18c200bc01700fe) (w 0x17f403fc06310b2 0x1b5c384833904a6 0x5e00b800690b3 0x1eba08ac1150855)))) (q (q (q (w 0x2c4162442b8e86 0x22165b08a5090f7 0x22263e78adb194a 0x10ac43d892d19b2) (w 0xc8c1538beb0f62 0x1ec616d839d0582 0x45c3e887ad1619 0x45a45dc8f5114f)) (q (w 0x10ac43d89731112 0xc8c15387b11176 0x1ec616d839d0582 0x2764058842b15f1) (w 0xa9c3d88a57122a 0xb6200bca17002e 0x2cc438447b1813a 0x78432582dd1113))) (q (q (w 0x230635082d69177 0x220c4c548c58dfe 0x127c25848839776 0xabc215887a9197) (w 0x5c5f5888311a6 0xe42f5820c802f 0xcc0c680f68857 0x15942b58b769107)) (q (w 0x1de4110833c919f 0x23ee03184d30f42 0x5e5ca8017142d 0x1cfc2c48cd50961) (w 0x1ebc3db8c95195a 0xfa2480c0d90936 0x1a493c7310fca 0x191c3844017802e))))) (q (q (q (q (w 0x25c61e786a492d7 0x166a4d4c6430fe5 0x74c19d49c588de 0x272e0c8833b8396) (w 0x1b5c1d08b2712d5 0x182c31f867693af 0x27fe18386c093fb 0x282e3838b2d09a9)) (q (w 0x2ada509c36702a1 0x98c0fa4a1b8172 0x98c2bd41f58b9e 0x2cf22bdc5cf0baa) (w 0x63c5034a1f8602 0x290e36b896a9447 0x12c2525c6d71875 0x219a54bc0ab0a4e))) (q (q (w 0x32543b44867906e 0x126c66984d71537 0x63c0c0892e953f 0x2b3e3558ace95c7) (w 0xbc417a816b01c5 0x2c2e567898a9607 0x2012589c0171026 0xe8258bc47f0e4a)) (q (w 0x2c9657c87ad0fa2 0x5c25bfc1cf17fd 0x5c626a870707ca 0x2be25c4cbb30745) (w 0x110c0274bad96aa 0x2c925e2ccc3001e 0x2e5413f8b258162 0x7400d80f2978f)))) (q (q (q (w 0x2c965928b9497a7 0x9cc5eccba917a1 0x73c4bb4bdf964a 0x2f9e3178bb897c7) (w 0x2f9c381836f1839 0x2e2457c4bed8302 0x2e545fbc0b117e3 0x9cc4bb8bed1833)) (q (w 0x2c965e38bdf164a 0x1edc39f849b1985 0x16a415483d110f6 0x2f1e31a8cc51382) (w 0x1bfc67083071025 0xd944f54bdf9776 0x2eea5e3cbc717be 0x1a643608813060e))) (q (q (w 0x2fb635589fe97bf 0x258a613c9e11356 0x1d22618c96717da 0x3c22183d70fbe) (w 0x126c4418cc3178a 0x4a435f84eb13d2 0xb044d283710d56 0x1edc39f8cad0162)) (q (w 0x309c61881cf192e 0x110e5f68812801f 0x1ea411d842b001e 0x1bfc64b87b50e7a) (w 0x9dc0e7860b17be 0x2f7c37d400f9862 0x2fb44da400f801e 0x2f1c007423b93d6)))))) (q (q (q (q (q (w 0x27ba007cbeb164a 0x3c11d84431576 0x5c5f58b13164a 0x5e1b686fe801f) (w 0x1c02007c00f11a5 0xb4211dc6df0c42 0xf4422d444385f6 0x127428b84b088b7)) (q (w 0x1d2623785848e7b 0x285a3d4c6470e0d 0x5b4071400f801e 0x1ed627586c482db) (w 0xe8a147c381051d 0x2c4e5258381964e 0x1de2007c00f000d 0x140c08d81eb0f22))) (q (q (w 0x34406a8255038a 0xccc521870b0e12 0x2d0433182dd18ce 0xe8c3e78adb06f2) (w 0x2a7a3c8c6d7055e 0x11254fc0d90ace 0x2c9620a840f010e 0x334a3a8c7511131)) (q (w 0x2e9a5e2c66316f2 0x192c384400f801e 0x11cc4d44bc78dae 0x1c2a4d4c67d0cee) (w 0x309e36b8bdf8ad6 0x30c61e383c90685 0x30f623284630e0d 0x1c2a623c23d0329)))) (q (q (q (w 0x5743854c4b82ae 0x2c8c2ad4c4f8dae 0x1412629c6b91102 0x141624e85170aca) (w 0x315624e84fd0961 0x31660bd815d01e1 0x9f4638c18b074d 0x31ee2ad898a98f3)) (q (w 0x1b5c6258c4f01e1 0x31f631a8700989f 0xe8a649c26d0741 0xf0c2594ca382f6) (w 0xae42214ca9878e 0x7b42d3878c8887 0x6f424f80d10686 0x1e345f081ec8b4f))) (q (q (w 0x12dc2228618995f 0x1fc42ac801503a2 0x2b6c36b85a7195e 0x1e322d3c1bd1952) (w 0x12cc0f680150ab2 0x169c34a82af056e 0x8342f98647037a 0x17a433e820b0cf6)) (q (w 0x2f4c43e87b90f36 0x21dc55e8ca910ea 0x1ec03c80f300ba 0x22043a0803301ee) (w 0x10fc29a407b8d72 0x208424d8bc10962 0x14d20f6cc550e6e 0x12ca2d3c72f104a))))) (q (q (q (q (w 0x160221fc4b1087e 0x1fca30cc4730a46 0x54106478d887e 0x95433d47f1805a) (w 0x32be13f8c449043 0x330622f84630b09 0x31261bc8c490685 0xe8a662cb3b0d79)) (q (w 0x324c2694cd39586 0xdac1b6891a99ab 0x339e13f83a099c3 0x1af44408cf59586) (w 0x12da67ec5e919f3 0x32ba67fc43d0876 0x119433d4d0382f6 0xae41954d1188be))) (q (q (w 0xb4a195c2d705b2 0x248a68ac2b905f6 0x3d268ec36106da 0xe8a694c01d0036) (w 0x22045618d49831e 0x145c2c14d518d72 0x30c415789a69ab3 0x35ae12887089ab7)) (q (w 0x35be67081171a39 0x1cac3a786450ff9 0x10fc2d346458ab2 0x35de62a84b11ae3) (w 0x1d3a6bec1890745 0x26a633e89a908fa 0x1ff2195c09d0655 0x2b8c5de4d7f908a)))) (q (q (q (w 0x9dc13f89669b03 0x34742938cde9b07 0x36061b6857d1b02 0x19140e4821d0471) (w 0x1abc38c813d00e2 0x269406b87f10a3e 0x31b45e08cdf01a6 0x259c2cd85610b12)) (q (w 0x22fc4fa8d1d13d2 0x360467f8cfd13ca 0x19dc22f846f0c7e 0xdac3058d830cfa) (w 0x325437f86fb06c2 0x1ee43cd87ab10ea 0x1d045e98cbd10fa 0x21dc55e8ca91102))) (q (q (w 0x1bfa28fc5e90d7a 0x147c63d4645997a 0x17a435e88811646 0x8340e485588a3f) (w 0x2ef40c580ef0e9e 0x24944958d031926 0x34746708d83114a 0x1bfc1b0836b06da)) (q (w 0x1af4440879b1586 0x2bc63d89678bd2 0x32f428f80ab0142 0x17a435e88811646) (w 0x190c24d878c8a3f 0x30f4385870918aa 0x1d3c43b8abd1952 0x313c5e98bc700f6))))))) (q (q (q (q (q (q (w 0x1b5c61e88810e82 0x17a435e88751682 0x35bc460896680f7 0x17a435e88811586) (w 0x45c4b048c1813a 0x2bc460898a92cf 0x1ec05880ab0142 0x189c498407b8a3e)) (q (w 0x189c4bb451f926a 0x122c2cd48c192f6 0x22045918c7a93cb 0x189c5dc4cdf8d7a) (w 0x347638185951a07 0x5fe019817f01ed 0x2eea6c0c4870b35 0x34741b08d6f19b2))) (q (q (w 0x31ec35c88811586 0x1ec35c88811646 0x31ee31386fa80f7 0x2fac007807b1729) (w 0xcda007c00711a6 0x2d04627407b8132 0x313e440874110ea 0x347610681bd0415)) (q (w 0x2b4c35c4d6f8e56 0x25fa6c2c1171b07 0x14423d4d8795fa 0x11ee2ba857300de) (w 0x8e411b8447009d 0x1cc2027c1c9043a 0xbec1dc42378316 0x1e240ec42398706)))) (q (q (q (w 0xb7410282de888f 0x7240ee8208840b 0x1cac0168cb88393 0xa3c1dc41c98392) (w 0x24f2104c2fb077e 0x2ea449e428f84f6 0x36260078ba69973 0x28ec50488d916ed)) (q (w 0x22b44b48b769b17 0x32a45bb4d8d92de 0x30a445a4d8f97a6 0x364e15282d69b23) (w 0x36561e383c3095d 0x1bc629686110de1 0x2f020acc1590665 0x32a439287dd07ae))) (q (q (w 0xd7448d4d97805a 0x1ffc2994d9986be 0x1ffe17d8d128a67 0x25ea65bccb707bd) (w 0x2dda6cdc93506d2 0x2dda6cec8d5140a 0x1c226cfc8e11422 0xadc03d4da18c9e)) (q (w 0x368e5778aa880f7 0x214a6d2c6bd10ee 0x156230bc617084e 0x369e3a788538396) (w 0x1d3c04f80ad10a5 0x328c63c8af90586 0xaa45618b231926 0x1ff427f83329b53))))) (q (q (q (q (w 0x2b40e584450e56 0xb0c5fa86f3013e 0xde45918aef15f2 0x1b4443a888110ee) (w 0xabc19c4dab8552 0x2bbc5548d888673 0xcf2554c6bd10ee 0xcd219ec695093e)) (q (w 0xcf41a182b70236 0xde45e984d30ef2 0x36be15a83369b5b 0x17d42fb832b1b59) (w 0x14bc36886b3083e 0x1f346c74db18a3a 0x21dc55e88810e82 0x24945bb4db38d7a))) (q (q (w 0xcac6d94db5914a 0x14743a086b31b62 0x31e46498ca30a5a 0x1af443a88811586) (w 0x1cac08d8dae8657 0x1de46d680a1015e 0x1cc426985f50bee 0x22b44b48d8d1b5b)) (q (w 0x14bc1bc86d112de 0x36d26d7c52d0a3a 0x24ac45289251b5a 0x328c6d7832b06d2) (w 0xde43688c791926 0x22043a08ac310ea 0x14b428e852f0d7a 0xcae6c48aa91776)))) (q (q (q (w 0x362a6d6c5f30e11 0x324c6518daf8b56 0x1af44408ac318f2 0x3dc6658d969b63) (w 0x2bc027872a9b2f 0x6541348d970142 0x1e1c3a587fd0eae 0xadc552404f9006)) (q (w 0xcd4199802d043a 0x365c0aa815301e6 0x87419842699006 0x284057872b056a) (w 0x3ca134c7fd04d2 0xadc05083370132 0x83411981d1154a 0x13c01982751a3a))) (q (q (w 0x277445e880304d2 0xcac3078db113c6 0x14bc292851d0a5a 0x1eac43a83790da2) (w 0x2af444087410f36 0x2aa430586bd10ee 0x362436886f51b12 0xcae35e887715de)) (q (w 0x156415a85a50685 0x204a19ac4230e9e 0xcde2218d93040a 0x34741068723088d) (w 0x171a221c0330502 0x1ffc6ad44478d22 0xa5c53e45a5924a 0xbec11c83bf1302)))))) (q (q (q (q (w 0xe1423d89e48473 0x22dc4d789ab10a2 0x247c4b189bf1366 0x332a1c2c2391372) (w 0xb7a3a5c7f502aa 0x1d2c1c282af01aa 0x108c20f804c870b 0x21445738c1a8f0f)) (q (w 0x26cc45b89af08f6 0x26fc4dc891f12c6 0x264624447b8472 0x1e2439182b7093e) (w 0x2f02428c42303b2 0x347416088510fe2 0x19342e14851841a 0x36843c3847a917b))) (q (q (w 0x92c5bb47878496 0x8e611c89ad08f6 0x362c6c68afd1481 0x8e41578cb51b1e) (w 0x2f4c43a8adb070a 0x2af465488810e82 0x288211cc6bd10ee 0x25bc51d83ff177e)) (q (w 0xa1a1ffc45f08c2 0x1d2c1eb49af84a2 0x365c3c187dd032a 0x1d2e65487f30e4a) (w 0xb40ca815501e5 0x1fcc3c18d970e96 0x54c199474b9952 0x12cc0ca869502a7)))) (w 0x1fcc6cb874b0f06 0x16ac51d474b9952 0xfbb 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150098839976533167854894152990724),(3,2064508),(7,544757697216952384430357315625),(11,1139548159443640477),(29,9740205152083120300036),(34,92369178460297),(35,109962438246537),(37,1531277205324406804),(38,6287740115727599337909132443385860),(39,9387386144825827483205240294944903835976689678209405115442841149467918342),(42,121506505031821),(49,14942214005766452543494),(61,11585104749882549395475),(63,2271904730338006148787891343589382),(68,927846538478362758),(71,8154023897059201384501),(101,4612235508165166907412),(111,10256632915856673923090),(112,4989982851225225242723798423306374),(113,10604445847),(114,2150158270771006118235230364327970),(115,55617303037778584380014728),(138,8117414157133614899221),(139,175926222889001),(140,84631744164045147787673608),(152,14610226646838981910546),(155,2251510887994791519974630409420804),(158,9408767324130752200838),(162,64079857652130375701569671),(163,855784546460819582),(164,1720506464261365882),(169,11585104749883086348319),(172,11585104749883086331927),(176,4989982849411836513297456413409414),(180,2576128491666956894692379767996422),(182,14966522007),(184,945889562248446066423566680146),(191,10330361344806667583505),(204,15238096102148470202490),(205,8301962670360853979270),(207,563016479579480093),(211,563017031751630940),(212,12545173129390964776980),(214,16040943845),(217,1697907642758242324),(219,1008911880453062808),(221,9335137998563427524796),(225,2535600810056627468869649712979974),(228,540417582215828345356596821566431277760518),(245,10847144907794660253730),(246,3791295479756861708343669752924177491648708614),(250,9076838524642888319143),(251,126455515512999),(257,123709555335328),(258,6287740115727451741438544630120452),(260,596749365736553435703169777798),(268,905324691983769753),(273,6085460710890110692861538700902412),(274,9224218816401341014189),(280,37783433413482439839727661),(283,980472087565787576298069237766),(284,3339319767007079949197965680741386990904427409233206319803465330522834303844779982864),(285,1139539913710731452),(286,10662569380665836568582),(287,9408965512754416640190),(288,1148553159742546110),(289,130857387352233),(290,1148553159809417395),(291,8707786544080223551645),(292,3137913),(308,17075641744183119093844347102266749854080114826163888855392262),(322,2271823009066154195719340926566406),(323,277332120402588647808542720046),(324,8892258482369632387206),(325,837765198806908986),(326,72845381487569829492818054),(327,6346436628220253446184),(329,10441154401987918348292),(330,1825580282690812405835944039596036),(333,563016480385048635),(336,208915733127260),(356,1387141124380196884),(379,7010591510958393573526),(404,8670825501939333480618),(405,164642911466772278387249503819332637093615308449849369),(410,4605269959071718891044524668767707791095808004),(411,421982206420903190303886979999213797113860),(412,11585104749883421966362),(413,115708966064848249896642402167256806195206),(414,52177918776150751335428420210790744092),(417,1860053722890649650),(421,2576175541246725830062147631489030),(441,118761216090247),(444,3383611),(445,3547451),(447,995414278663643334),(448,25703227424),(450,8559109158666093019133524958470446223961486054882641533364917212041912340),(451,42374031010734381537889709264655089705),(455,9408767324131020636294),(470,4612235504314728464413),(474,68727597793339),(475,66524413337620),(478,13577880060690558484528),(480,67),(485,1613958),(486,199),(487,1728646),(491,1459208065542299652),(495,116561924391109),(496,125358017413317),(497,125358554316997),(500,179227241021511),(501,13423403142),(502,15436669062),(511,812161511853745326818889072684),(517,1080989263015518249),(531,14942340130748496445506),(532,229254349103124),(533,89464679944432381115793433),(536,208922041376893),(537,188026622558290),(538,1925254),(540,128657491853447),(543,1531270608053706772),(545,3300664114293683202129582890112912406389768196),(547,13208337187767704928294),(549,108202698242201286787514391),(555,547226323224060592695087890576),(557,8707854109071897624645),(563,1080978823225868432),(564,136905775177862),(565,139652943790238),(566,1076457628526428294),(573,20097799791134821477428538221470448007793233723420),(575,12396716465226405969936),(576,12396716473473078755344),(585,1008921229187940496),(586,7),(587,207264116547604),(595,14631469267),(617,14794640053176776130566),(642,124826276897697671475273754),(644,1139526718027432107),(645,3137851),(649,8191345281055680061594),(653,1585320401255530525),(655,1139541008322527260),(665,2150173130585465956269840052797468),(684,14499438098204019703812),(685,1387155418434150425),(686,119988322805688495799312390),(687,1148553161084821670),(696,12913288357932669026334),(699,123160269373598),(700,139653010940062),(701,9372054006909886062790),(708,1540282755311919129),(709,1035937873579090025),(710,1144037463137443898),(713,7969714099905612644361),(714,228),(721,255045572327589054522597621764),(722,1022596809798908467426770771996),(723,2515281263158786803703400460992540),(726,132506520682669),(732,14093884496544030056487),(735,14093884496543895805991),(742,68009789020197737504948358),(764,16040427691),(768,124826092376219787239112746),(771,900812293511520361),(779,277331515939624790701357154348),(780,12987016787982040080461),(783,1144045712696983726),(785,1080995317913796782),(792,13503521126143666995246),(798,72845935074565467380719792),(802,139102986403966),(809,905323042246541465),(816,9187491964736656031880),(817,170428262178838),(818,6899911046515867852950),(821,1387155418434150429),(833,1139539910891774092),(843,1945622115810689074),(888,14020088513050473832525),(891,1139532766214004890),(906,1035937876733272169),(910,66526628192276),(911,140203706269886),(912,8634089657919538003996),(913,14351864145614343290884),(914,14352044320389790793794),(915,986394433817075869),(916,16711606441),(917,14647012050793696116740),(918,14794586003383372529668),(919,14794766178158820032578),(920,14610172612439680614406),(921,1107994371125469286),(922,4464621025928092917792),(923,14351918195407746891782),(924,3121273),(925,2892119),(926,1531277205727518740),(927,3514709),(928,3547417),(929,227052842532889),(931,3252489),(932,1585381974309847072),(933,1145926919523107741590397725863912363557544064738452949401011337986064),(934,1878068121400131634),(935,14462598659850004201478),(936,1724945734069534770),(937,127006881923183),(938,3481929),(939,15089787958356128956422),(940,3481959),(941,1703885825068828578298268649308164),(942,3252501),(945,3252503),(947,10293760624173689438274),(950,3449113),(952,3121433),(953,127006881472551),(954,3219739),(957,3350811),(958,15238118617397156896890),(959,3547421),(960,619032286222306828269533659270),(963,86400312986351838861835998397340061137871486450383531784027238222798054883332),(966,7971828805501675551770195547144212),(967,3252519),(968,2576145813759862172041821817110553),(970,3350823),(971,3449129),(972,257507548283359593711190442004),(973,3547433),(974,3219755),(977,1582191373794443236556237485244420),(978,1926992330709070757955680296026116),(979,170428262178841),(980,14093884496544566927454),(981,3547437),(982,3416373),(984,103366442524693),(985,1884262),(986,1121531562246611128),(988,3481969),(989,3514697),(991,3449143),(994,3547447),(995,3514711),(996,3416379),(997,3449161),(998,79),(1004,21542936680),(1005,3219805),(1006,1933391),(1007,3252549),(1008,871613154393576503571085074501),(1010,3252551),(1011,2679063),(1012,3318087),(1016,89464347885024655834292229),(1017,14499618272979467206722),(1018,4464440851152175808532),(1020,207),(1021,127006882062505),(1022,14610298737421724516418),(1023,869295345544437908),(1024,163421384845592134983488684036),(1025,15053020595190753755202),(1029,95668115996806),(1030,3449173),(1031,990909030103941254),(1033,1490998),(1035,1544788004811014176),(1037,170427993727014),(1039,170427993726998),(1040,111225344837124887364886567),(1041,990909029164671124),(1046,1130522268021588116),(1051,3514721),(1052,119697676230353639839383581),(1054,1112493574183149722),(1055,3383655),(1057,3449191),(1058,14647012061241271173124),(1062,1148520721598988442),(1063,30240126713876),(1064,169915421074744947434268555265641239506709534537457989038393851910),(1065,973040820109872077192202076164),(1066,57430876342741401599279254),(1067,13903901439283133258186756),(1068,4259869748675968034267924902659249044453457926),(1070,175933403701289),(1071,3121521),(1073,12949965645805820968966),(1074,8707705472689861009553),(1075,3023201),(1077,1085497267669303441),(1078,1393950400650569263106893410370587686361759750),(1079,554626153516774707917492453380),(1080,1130524467246309524),(1081,1396148323769245737),(1084,153825244086824920865670534109678828388358),(1085,1387155418031472665),(1089,10330613552982870097937),(1090,1121512867796664404),(1092,170982581944430),(1093,1445673074249859080),(1097,130306356609221),(1098,15369666760),(1107,292763116193030185),(1117,38387896287255459245973545),(1118,108203546810446375008616518),(1120,1139541009396269100),(1122,1139531664621740180),(1125,1531274456545263635),(1127,21103644608692609047026881621257224198),(1129,1736788),(1149,1924905700249282630647034802247058569367169066872187518982),(1152,11400524733449293209620),(1155,1265564827779727392),(1171,252563344724350988826827685894),(1188,139104798605500),(1191,170979561619478),(1203,11806726949669402214441),(1205,1720444884832100455),(1208,137455463710854),(1221,1474612),(1236,33615953909756450349072306871418365109981552033798),(1239,277332120402588647808542720049),(1250,1013431976714305617),(1253,8861301564168602421879240508575940388307591143430),(1259,4685981958109330366512),(1263,1148550411634475184),(1266,8892344075504718520480),(1276,1026913077574344741),(1278,13577880128860883583024),(1279,136905708019895),(1281,119310501748820),(1283,1835104),(1285,4686022494356213743686),(1287,121504558719097),(1289,76472675527300427052908684),(1291,2031736),(1293,144294679113628446740587288344055836196870),(1295,136901815623861),(1297,123149664657433),(1307,954858789118541908),(1313,1720444884228038715),(1317,210015244525627),(1346,135802304004277),(1347,175929444278317),(1348,1080990369707925609),(1349,8449599696438547857609),(1350,1540401503171698710),(1351,1540401503373025311),(1352,1540276157235519513),(1353,170430946533414),(1354,1121531561642467497),(1355,12544222866021097381913),(1356,869295895300423853),(1357,2810137),(1358,9261256434031359631513),(1359,38386973823956482095521812),(1360,972891882211819589),(1361,563017031751663720),(1362,15089733908562725355524),(1363,1085498367180873873),(1365,3449141),(1366,1876077),(1367,1876037),(1368,9335178533710396399797),(1369,1139548160517742805),(1370,815249400431583380),(1371,2150158270771006118228631549427716),(1372,103366241173525),(1373,16980517093),(1374,3416405),(1375,2793793),(1376,77076068507949713904205980),(1377,3547457),(1378,187471095005216),(1379,169328482099220),(1380,92919873732657),(1381,9408740302525538148403),(1382,1582191371073917402547305542893572),(1383,16711606453),(1384,31434469602905265302405128),(1385,3088705),(1386,8120705056),(1387,824258249557745812),(1388,1638472),(1389,3383607),(1390,2629943),(1391,31132238197548901095252000),(1392,136905707921577),(1393,1008892082800304153),(1394,959367887847833753),(1395,8892344075504718184593),(1396,828761849185149081),(1397,1121531561441165465),(1398,1121531561441157273),(1399,3416445),(1400,3121473),(1401,176480005865564),(1402,4612235510914415599641),(1403,25569009696),(1404,169328750534676),(1405,17114800312),(1406,16175112365),(1407,1085493417700032556),(1408,1531332180906229780),(1409,9076626847213796245656),(1410,4464440864347657674784),(1411,20737630312),(1412,8154447273364238590130),(1413,16711606324),(1414,1387137825644060713),(1415,12987070831177568092189),(1416,846776247090618516),(1417,572010483352559648),(1418,959370086871089309),(1419,2271892346101135253292025345753104),(1420,8301962670360853946502),(1421,1711436586065502237),(1422,1391662868097286164),(1423,2793753),(1424,2531609),(1425,3547445),(1426,7969898772232433631384),(1427,3137857),(1428,1126035161471426738),(1429,3449175),(1430,3137879),(1431,1108012515215204521),(1432,3137847),(1433,9335178530960543547549),(1434,66526628192324),(1435,1441187618107924505),(1436,1585336894333091872),(1437,3449209),(1438,103366442541237),(1439,3137895),(1440,3383679),(1441,12986944728738600329245),(1442,12986944728738130567197),(1443,1062952877965025293),(1444,136903694680247),(1445,210560839188512),(1446,1139513522411446450),(1447,1139513522411462837),(1448,572017630178074672),(1449,1108015816233509062),(1450,169878908960800),(1451,2892117),(1452,1715924790651093024),(1453,1121531561441140889),(1454,2892097),(1455,209461327560736),(1456,16711999672),(1457,9335174021313602404500),(1458,140204713017532),(1459,1139548158973935773),(1460,8302007727800892760212),(1461,16711876819),(1462,16711999704),(1463,136905708282069),(1464,135802035544212),(1465,136901480063124),(1466,136901547171988),(1467,2150158270771006118235229424582662),(1468,2547993),(1469,1400637077976170516),(1470,122610177507483),(1471,19647000139807061178581012),(1472,3137889),(1473,136903694655657),(1474,136903694655641),(1475,136903694672053),(1476,20737171488),(1477,140204444131497),(1478,8892199939422498898056),(1479,1896066026362667028),(1480,68009493813736415738118280),(1481,125908377215085),(1482,1523770),(1483,206716307120231),(1484,977391630326628436),(1485,136903493427353),(1486,833258850064728116),(1487,1121513418693976233),(1488,136902688047257),(1489,8449581680389965529224),(1490,16175161573),(1491,1376296),(1492,16980418733),(1493,1139536611886137388),(1494,2398342471100536193044),(1495,7121222428107295891592),(1496,15369674953),(1497,2629941),(1498,1139548160047677613),(1499,7121258459103539544200),(1500,1966192),(1501,1572928),(1502,544992733878943776),(1504,186922681532436),(1505,68010047216041584393093256),(1506,29318849468126955990859796),(1507,1720444884227678255),(1508,990912329042010260),(1509,1139548160852983981),(1510,170428262178854),(1511,206716307038249),(1512,1409068),(1513,153933305774087),(1514,5172611204039310064622701822943256),(1515,1337615822130282521),(1516,16980418604),(1517,101166412267655),(1518,136905171460262),(1519,1720444884831969311),(1520,170427993702425),(1521,1026915276597567525),(1522,118760745795718),(1523,139104127131760),(1524,1387138925356941332),(1525,1245208),(1526,16711688375),(1527,56826413432934086005203094),(1528,292766414929133588),(1529,208915598639187),(1530,208915598639163),(1531,3136239258945552908313),(1532,3088727),(1533,140204713017564),(1534,9408979023553701404862),(1535,2398315446753187594260),(1536,136904298659993),(1537,1139511872942653613),(1538,1040432681274646664),(1539,139104999809221),(1540,557139516568430222437820596368),(1541,139104396026052),(1542,17114800344),(1543,176475173322772),(1544,4464580470439084851220),(1545,139103590449325),(1546,75263491412734719762284680),(1547,3394583760614417907741),(1548,6862571637125964627993),(1549,9408767325230800699526),(1550,1277980),(1551,1139548159779242141),(1552,4612231004563391750185),(1553,1139548159443738781),(1554,1139548158973976733),(1555,1720444883153936415),(1556,170427993702407),(1557,8302025743848334500000),(1558,1121499673456427177),(1559,65289853292827638014066824),(1560,227057338966066),(1561,227057674960990),(1562,77078097640791172657332374),(1563,1139548159443689629),(1564,136903694557337),(1565,210015244730465),(1566,210015244730447),(1567,68010047053911997807755400),(1568,8301940138067320078360),(1569,139100301926452),(1570,66524815949856),(1571,1947304459941199242945950717706246),(1573,1720444884831445023),(1574,75564800543959785789448349),(1575,13909417021167351570452),(1576,7822266263500544508056),(1577,544982288115867673),(1578,1531276106215890964),(1579,208915598639155),(1580,10330604558978157584404),(1581,68009493651589786521206920),(1582,3121493),(1583,4612235508163824451616),(1584,1148550410090700969),(1585,206716306792489),(1586,210015244501043),(1587,1414200105942532138),(1588,12545173125541533229081),(1589,12101532526851584983057),(1590,188022797279254),(1591,175926222659593),(1592,1441187618107891729),(1593,208915733127276),(1594,169328750534692),(1595,1720444884228038753),(1596,1441187617638129681),(1597,1139548160853319900),(1598,9335178527112722612397),(1599,3121463),(1600,3137845),(1601,21476155457),(1602,1108018015256764614),(1603,16980467941),(1604,631422266339584907939335905414),(1605,1139548159443738805),(1606,1139531116543770772),(1607,207266331443308),(1608,121506639347867),(1609,175926222905385),(1610,3383639),(1611,1387155418031357977),(1612,9335174021313602289812),(1613,544992733073653796),(1614,37783433354953237272592409),(1615,25569009712),(1616,563012080190840877),(1617,175926222774297),(1618,1396172513025081385),(1619,1387141124380270633),(1620,186922681524244),(1621,2629913),(1622,3514649),(1623,544997681681211424),(1624,119859250946199),(1625,2080894),(1627,584371778990724007074964283549),(1628,1139536611080765480),(1629,16980418765),(1630,16980598910),(1631,66524010659860),(1632,193520556695584),(1633,12544168821175362166809),(1634,28253823080),(1635,1121531562246471833),(1636,1121531562246463641),(1637,10330505466592283009044),(1638,136905708282057),(1639,138005421236425),(1640,136905708085401),(1641,29058670624),(1642,992924628450428982819545022470),(1643,1121531560635859097),(1644,175926222757913),(1645,12987016787981905764384),(1646,1445708812874547232),(1647,6641372859270659792921),(1648,1139514621720625180),(1649,4464580493529634439197),(1650,2271830445472209030955562512285702),(1651,175929444278313),(1652,1445712108926156841),(1653,9335011869184880951453),(1654,1121531561441042585),(1655,1121531561441239193),(1656,1391629878721413128),(1657,37783433377477285340905520),(1658,238051851247657),(1659,1531274456545517588),(1660,544997684298653737),(1661,15368822853),(1662,66528037314601),(1663,1531270607986597908),(1664,12581147872768033325064),(1665,139104127590512),(1666,169328482099236),(1667,1531291499445788692),(1668,136904298799288),(1669,176475307655193),(1670,2398342472200047820825),(1671,12544348973407935283220),(1672,1657386792259280944),(1673,869295895300251796),(1674,869298094457921684),(1675,7969952814327645249684),(1676,99135754568056224639754248),(1677,8301994210404001357972),(1678,10920940892388331905032),(1679,9335025395928627650708),(1680,1112510068736827588),(1681,136903694753961),(1682,154484940881940),(1683,1955580069388444925960),(1684,153933775577095),(1685,154485746171936),(1686,2398292919958219440136),(1687,102816485318804),(1688,20871389216),(1689,292764215704551449),(1690,101166411554855),(1691,869298094323605652),(1692,1711436586065600541),(1693,1711436584387567645),(1694,544986138151395357),(1695,136904701575352),(1696,3394583760614417907732),(1697,1400637077976170504),(1698,16711614647),(1699,1121499673456353428),(1700,175928370536473),(1701,140203907670214),(1702,3088753),(1703,69822882502625414641688729),(1704,66526963572761),(1705,66497856833785376866992273),(1706,210015244755038),(1707,188022998655046),(1708,12986944728738533384224),(1709,1860086709849972795),(1710,188022193176598),(1711,1396172513025105961),(1712,563016480049242132),(1713,15839567941),(1714,66526023950356),(1715,68727665008732),(1716,69827377963100),(1717,1720444884831576111),(1718,186923151433748),(1719,65968943141580608305751740870173966340),(1720,3791295481418417005295087090829540971006623764),(1721,14021056788618216644676),(1722,1697925785170124868),(1723,462804624196584107695963864745856731414548),(1724,414377898519445533),(1725,68727597662267),(1726,175928370536477),(1727,2150158270771006118239079124484100),(1728,8892344075504718553248),(1729,2629753),(1730,66524815925289),(1731,1135039612617457708),(1732,66498742336053757865033852),(1734,425883413369146834369548369936),(1735,3791507817615253956627998588333557120564887568),(1736,170436516528135),(1737,103366240927795),(1738,186923151433795),(1739,462830544142487055252441233924687527092244),(1740,869298644078395420),(1741,8855288435223476666396),(1742,4543522223523843111589386278649872),(1743,4868055635485055811972414025482256),(1744,1720444884832051247),(1745,229256563884091),(1746,563016481123401787),(1747,106179065685379638026531966610743079518212),(1748,8782476496976976179004525519249414),(1749,62642404865031481786613963917128572934),(1750,1720444884832067691),(1751,71330534472372498725060624),(1754,3164318368661698062457567396986896)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1186035,get4 s1186035 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1186035 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x76419e87f10965 0xa0468e820d0442 0x1de402e805b0066 0x1cbc3a587a10f16) (w 0x149428e87dd084e 0xde416086d10a5e 0x22043a0879b10ea 0x184c306860b073a)) (q (w 0x21dc55e8ca90c22 0x2bbc36886f50d7a 0xcda02dc6bd10ee 0x16940578adb1b32) (w 0x1af443a809d0156 0x76602c844280bb 0xeec61e8c1b1965 0x25bc0a8826700a2))) (q (q (w 0x1174466892b1a22 0x36642d281d900ba 0x27405580a1015e 0xb04368861300b6) (w 0x22043cd88751682 0x14635e887d0f72 0x34a202dc6d11635 0x1d3202ec061032a)) (q (w 0xe12030c2b7093e 0x1d0443a8adb189e 0xcf20eccd991102 0x1e1c19a874f0eea) (w 0x36645a0837915b6 0x11ec08d8338856f 0x1e0c1258da10eea 0xb407b8195188e)))) (q (q (q (w 0xe745a08379056e 0x2142125cd9917a6 0xcc07980f700f2 0x17d42fb80610496) (w 0x2f4c3cd88750c2e 0x2af465488810e82 0x18635e81d910ee 0x17c20f8c3d0471)) (q (w 0x21d45a08d9900c2 0x1ec395405f8d7a 0x834079823303a2 0x1d2c03c80331a3a) (w 0x21d41bc87fd1b2e 0x22043a08bd30f36 0x1af443b8abd1952 0x14b402f860f0f9a))) (q (q (w 0xe7436885250a3a 0x21dc577805b1b4a 0x2bbc36886f50d7a 0xd0a02fc6bd10ee) (w 0x28e2030c5f51b26 0x1694030861707fe 0x13a030cd991772 0x1fcc3c1805d04d2)) (q (w 0xcc13a8d6e809f 0x13e3fe804f00b2 0x230c4fd82091ab5 0x176492835f1422) (w 0x183c02e87dd009d 0x14b425684ab00c2 0xde436885250a3a 0x1d043cd87ab10ea))))) (q (q (q (q (w 0x21fc3dd8abd1102 0x2bbc02d860b073a 0x28404e86bd10ee 0x14402f86f5015e) (w 0x21dc577832b1b4a 0x13e6c486d10d7a 0x14636885f70661 0xe8a027c04f11a5)) (q (w 0x5742c1405d82a6 0x924385405f82aa 0x13e0278bea80c3 0x337a03dc8810d79) (w 0x1443794153809e 0x21dc6d5837915de 0x264c15486bd10ea 0x54c4688a01146a))) (q (q (w 0x1460278d890da2 0x21dc57781c317e9 0x228448288f70d7a 0x13c028890911fe) (w 0x29a2027cb951b12 0x196433f40518b56 0x299c52d848b02a7 0x92438441c39452)) (q (w 0x185c53785f30d72 0x2bf451d8a090386 0x1474296860b00a2 0x1ce437a86f30a4a) (w 0x178c2f486d1045a 0x14946b340518bda 0x76655683b483a3 0x28e46ce423994d2)))) (q (q (q (w 0x124412b82a28497 0x19642e8867f0d02 0x27841c389e884af 0x183c12542698bda) (w 0x1ab412b424b92ea 0x28343078b7684af 0x95c4bc8a3f11ba 0x31e46498ca30496)) (q (w 0x92e30585e304d2 0x36146c68dad1301 0x1b4463c8c931946 0x27940a4867e84af) (w 0x27844fa89e90916 0x2d04561824b04ae 0x1b442f688751102 0x14b41da86b90c16))) (q (q (w 0x17a411c85250a3a 0x362402780511af6 0x5266c288fc80a3 0x23d211ccac3022d) (w 0x244447e8afd1b0a 0x13c2f48051121a 0x223440684ae80a3 0x2bbc55686f28497)) (q (w 0x1622134c6b910ee 0x158443a8275992a 0x8244f286b9136a 0x28f446d8a2914b6) (w 0x17b45dc829b04d2 0x35a2104c6d10bd2 0x92435c42698a4a 0x158415bcd550547)))))) (q (q (q (q (q (w 0x242c5ea89e5122e 0x824481891103a2 0x13c2f485ed00a2 0x1464698d890da2) (w 0x16c1e88b8f1119 0x366c2d780ab0a5e 0x14744014209845a 0x1bd43ab86150c1e)) (q (w 0x2b0c5778c930de6 0x220443b817b0316 0x25ec13986b9188a 0x29044f78a690412) (w 0x82636888e11422 0x14741b481c304ad 0x1bd4498860b088a 0x2b0c577805b0de6))) (q (q (w 0x21d444088771682 0xa6c36889eb0d72 0x17b42f185e90412 0x8262978d688387) (w 0x13c02881d90385 0x1ce402d41c39b12 0x70c1af8c1d03b3 0x23c20e1c0511b12)) (q (w 0x23d40a4835f03b2 0x70c486891115fa 0x14402785e91b12 0x314c4cd405191a6) (w 0xfa42b884d48387 0x20bc3ba8709067a 0x1d3c2f985f70fd6 0x324c6518b770eae)))) (q (q (q (w 0x261c222851d18f2 0x1bd44588989131e 0x2c8c577855b0de6 0xde464a8b411586) (w 0x1ae443a888110ee 0x1b442f185ed0536 0x1c1c4d041d983b2 0x166c644863f0ac2)) (q (w 0x2654305848b0cfe 0x22cc4c8898d1332 0x2c8c577855b0de6 0x21d444088771682) (w 0x17b40ec829b0d72 0x17a40e186d10bc6 0x7661a589168387 0x52447a862b02a6))) (q (q (w 0x122c48288a111fe 0x243c486829b1216 0x24442f689030bc6 0x2f540ec41498bd2) (w 0x244414d890b0292 0x23fc450890511ee 0x14446985e90386 0x13e5ca804f1b12)) (q (w 0x1b440c7827f18bd 0x5265988a4280a3 0x2f820a9c52515e9 0x70e1578a4b1662) (w 0x2cda028c52500a1 0xda450f41d984fe 0x26246808cc284af 0xcae1e283c70786))))) (q (q (q (q (w 0x333219ac2b905a9 0x1f1c3e143378d4e 0xcf62758b868673 0x9de309827719e5) (w 0xd2e05581811995 0x17dc08d877b1005 0x2641c2c3310666 0x13ac2cf43878666)) (q (w 0x7d42ea43b58916 0x2745b941f58d52 0x2d040b843bb81ee 0x159c3834171992a) (w 0xf9c6b1840287ff 0x1db441a441f8bca 0x31cc42f8676884f 0x11765af86f88887))) (q (q (w 0x135223dc0c31a5d 0x1f143e38ca50d2a 0x7942e38849108e 0x329419c84d48b4b) (w 0x17942d286930d22 0xac415985588b4b 0x35c0698acc8d03 0xae417f82f48e97)) (q (w 0x1dee34787088e9b 0x21c23c1c0a90589 0x16623c3c82d089e 0x173229cc5390ae6) (w 0x17362cc859f0aea 0x17243e6c7590f81 0x13223eec1e5194a 0x1ff23f5c5490182)))) (q (q (q (w 0x74c6d347e58fca 0x20b61e884108fe3 0x21263d68abd18d1 0xd4416848518fa2) (w 0xc1c361485f8576 0xa7c14648fd8d56 0xa7e05b884e851b 0x242e5f083390b11)) (q (w 0x222a48bc25d0451 0x2b45ff83a90016 0x98413187189117 0x98e18b885e84c3) (w 0x19f44c8c7b90fa9 0xe8a4f7c3a5137f 0x1b444de49fb82fa 0xf2c2d84a3d9346))) (q (q (w 0x2aa641f85c694fb 0x16aa57ac3cb1a2d 0x301c1f04b3796a6 0x10ae13f842a96a7) (w 0x219e2c388670cf9 0x331a5afc5470dfd 0xc5c5ba4b8f8632 0x189c0dd85a896eb)) (q (w 0x16961f385a48377 0x3c25dfc18301e1 0x219a5eac4d71536 0x219e29384770312) (w 0x274260dc4e10d85 0x33a41d04c479576 0xd0c3d74c4984fe 0x12c458f80f0989f))))))) (q (q (q (q (q (q (w 0x2c44274b1f8302 0x317e132862298a7 0x2052634cbb310f5 0x126c25884d5157a) (w 0xffa65ac5271913 0x1f1c44c84d50d1a 0x210e2e188471086 0x12c2423c18f074d)) (q (w 0x139435f4cdf957a 0xb12679c6a919d3 0x2dc1d48d019766 0x17ac33d4d118312) (w 0xc2c3604d1788ee 0x359e5ae83a69ac7 0x35be38b85610b0a 0x317a6bdc3e70b85))) (q (q (w 0x2c9c4234d8b8c06 0x135c3468c3a9b1b 0x1f3c64a8b411b27 0x1a5426b4d979a92) (w 0x21e26ccc0d917c2 0x1b545bb487988fa 0x367663282dc9b37 0x366a6d2c49b09a9)) (q (w 0x2d5c2574d9b8da6 0x186629183d30c32 0x2d5e1d389910cf1 0x15ea6d3c36d05a5) (w 0x2d742c24dab990e 0x1f1c44c8d9296bb 0x16026c9c7c30f7e 0x2ddc4d48879088a)))) (q (q (q (w 0x64432586430daa 0xe9c3868c3b02fa 0x1f4c41a88611132 0x25ac34585c290c3) (w 0x34066808d489353 0x16125bdcb7b103d 0x32ec1ef4dad88ee 0x91612282f29977)) (q (w 0x2bd22fdc5fb0685 0x1f842574af58186 0x24406f4db1906e 0x25ac59f85c89b67) (w 0x2cfe5eb842a8b93 0x3d25ebccdf1065 0x355266fc3a31956 0x2d6437a4db79682))) (q (q (w 0xb2c2ae82c496b3 0x192c3218b769b73 0x36f627286c49b77 0x2ddc6dfc6cd0de5) (w 0x36fa6e0c27110da 0x192433d460d8c1a 0x1a3458e4dbf8bbe 0x2c462b86f510f6)) (q (w 0x2c8c40681a8963b 0x2c458e8891111a 0x370e1858b60963b 0x912483c90701ed) (w 0xb120afc15f02c6 0x1cc42ac8845013e 0x2b442241638e9e 0x2bb2122c2cb0586))))) (q (q (q (q (w 0x33c41654aed8d56 0x1362678c0a90302 0x158c5bb4dc587ce 0x5cc0844dc78ad2) (w 0x372e35386c29b93 0x2d42575c6a715d5 0x3736624864704fe 0xea22e4c6470b91)) (q (w 0x2dda6e7c27d0322 0x15fc6aa4dd18322 0x22646eac6f51ba7 0x1b2c3de87bf15de) (w 0x2d044468dd49baf 0x7ec16187af1556 0x1b2c1538dd705ba 0xb740fd82c29bab))) (q (q (w 0x111428c87fc9baf 0x1bd26ecc6f50de6 0xa441084ddb8d9e 0x37763538b8e8523) (w 0x133a6efcb4112d5 0x222440d4de18182 0x17542e781db0c7e 0x1f146eb83a09113)) (q (w 0x375e1538ac31646 0x111432684fd0c2d 0x1bd43848d55161a 0x224444f87ad0de6) (w 0x206c6248dd70f7a 0x31260f286cb054e 0x15626f1c68105c1 0x17526f2c0a1015e)))) (q (q (q (w 0x3145b44de78d52 0x3641f38d5c96d3 0x1c2c5c085829bd3 0x37b634a84d89bd7) (w 0x30ec07a8741113d 0x141c31e4def831e 0x20c04283b50b3a 0x13ac2458417008a)) (q (w 0x37c6340874e808b 0x37ce0c785250b05 0x1d6417086930b8d 0x37d640e88190f8a) (w 0x1a4417087cd0b8d 0xf9c6fa84d90d2a 0xac20a47cd81b2 0x7745664df787a2))) (q (q (w 0x18444364df983c2 0x17cc299486d8506 0x355438484fd088a 0x2bbc44c8c730dea) (w 0x213c3de87bf0152 0xa9c36580d917c2 0x14945f98d0e9bf7 0x2dba5f9caef157a)) (q (w 0x183c3794dfd8d4e 0x1f3c1d14dff8d9a 0x380e3478be09c03 0x1c7c248857500dd) (w 0x111c26a406f8d0a 0x1c5c0b787188923 0x532342c6590d5a 0xc3c108445788ae)))))) (q (q (q (q (q (w 0x28c162430f853a 0x2ff63568bfc9c0b 0x1716128824f0b89 0x3012703c78f0e61) (w 0x149c69e4c058612 0x382634786f29a7b 0x472290c5211bb5 0x1332149c5030526)) (q (w 0x11dc2c04ddb8d3e 0x38361b48b149c17 0x383e21c82bf12e1 0x1ae2708c63516c9) (w 0x1a44505406180c2 0xf9c2b388430d16 0xbbe17b82ee8d23 0x1aa417bcb370af5))) (q (q (w 0x210e1e68b2e8af7 0x2d62597c6cb1a71 0x2a44844b378a56 0x21410a4909816e) (w 0x14bc6b640858422 0x34e629286f48423 0xabc6528c7f0de9 0x385632a85d89c27)) (q (w 0x385e2b986e70e35 0x3866056802f01ed 0x332a0b2c16501c5 0x9345664e1b831e) (w 0x9360c88331037e 0xb6270ec27b11e9 0x2bbc02d4e1f86d2 0x388e2938dea9c43)))) (q (q (q (w 0x2f5c2c14e258ace 0x2f7e5ef874e97af 0x85a219c5610865 0x131a713c023004e) (w 0x9ec4bc4e298796 0x9ec4b94e2b93da 0x145437f4e2d93ce 0x292c15787509c5f)) (q (w 0xd541a047518dae 0x292a718c6e30576 0xd545ca8b4b9696 0x38d61e88bc09c67) (w 0x38de055852f0195 0x32ca71cc35305a5 0x149c5eb4e3b95f6 0x19443844bd78312))) (q (q (w 0x38fe3098c729c7b 0x39060f7839305e1 0xbd20b2c1651099 0x35ca721c025004e) (w 0x15da6b9cabd15de 0x5be38c871702de 0x27be0c7847713dd 0x1c1a722c4a70d49)) (q (w 0x5ac1784e478d96 0x1a3426a416b85ea 0x31ca724c5671876 0x11e42c24e4b955a) (w 0x11e40c885869c9b 0x39462d785949c9f 0x2252729c2bb1729 0x130c4494e558952))))) (q (q (q (q (w 0x2e0c5ba85af0b56 0x177432386908987 0x2dd62b38dac9127 0x16ca72bc8371b59) (w 0xa41f54cbb9976 0x39662b3890a87d7 0x263272dc5251639 0x1a6c3f54e5d9126)) (q (w 0x397e3538cb28fd7 0x1f360f285e50f99 0x3c2730c68d0de5 0x1b447094e639572) (w 0x34c6698881a9c27 0xb1416180b310a5 0x13643ac844690a7 0x111e1708df50f82))) (q (q (w 0x1bf25dfc0d9177d 0x2ab45374df58c4a 0x1a7418b82d49ccb 0x39a6004875a9ccf) (w 0x432113c2270689 0x38d2735c0cf02e6 0x2c7a71ac5af157a 0x1f1434b4b1f8a5e)) (q (w 0xb46f84e6d97c2 0xa41f64df18066 0x11a6014846887db 0x2faa460cbe71181) (w 0x3144694e6f817e 0x2bae18f8aea9ce3 0x1ed23f5c4e30fd5 0x1b5428247b58d52)))) (q (q (q (w 0x175e35485d68a0b 0x390210cc3210431 0xaa43c14e418d5e 0x57e1ca815e8f07) (w 0x582137c26f1b7d 0x7e400741619c86 0x36d64958db4801f 0x233a6cfca411b3d)) (q (w 0x125442b48cf88c6 0x80e10185cc892b 0x1d2a0b4c46302d1 0x7c6fc45cd803a) (w 0x215e2318dc68e97 0x36ea43cc45f10f1 0x6c6f84dbb88ca 0x365e2b38d969b7f))) (q (q (w 0x7b26bbc4631aed 0xa0c6e041ed88c6 0x21862b388609b83 0x221c6e3cb411875) (w 0x37c629286cb0dea 0x37e601380290ba5 0x210a739c6e91729 0x11a435f48438d62)) (q (w 0x57e357815e88d3 0x35da58fc0ab163d 0xae44094d779952 0x39de72f86be9ceb) (w 0xd1a289c1210a25 0x30e273cc6eb0c0a 0x149c6bc4e7b89de 0x39f613082f89af3)))))))) (q (q (q (q (q (q (q (w 0x39fe07a8b7905c5 0xb7a740cc651949 0x8f40c94b7996f2 0x74c0e5872a8327) (w 0x38e605f8e38847b 0x32a741c6ab198d 0x1f3a742c52f0936 0x2c526dbcd491b6e)) (q (w 0xca2743c3530576 0x4841a043298c0a 0x182c0cc4e898dda 0xaec16b419990ea) (w 0x3a3672982d69d17 0x21120a7c121029d 0x153c3224e8f83aa 0x3a4605088ca8c8b))) (q (q (w 0x1c02749c4e51515 0x3a561b786350dc2 0x211274bc0470215 0xaec16940b38166) (w 0x2bbc62b82c49d33 0x224c4af4e9b8f5a 0xdc68c4e9d92b2 0x1bf422a86fe9a33)) (q (w 0x3a8618b8b609d3f 0x2ffa751c4f107d5 0x28a25ffc0a90302 0x26ca752ca690bd6) (w 0x25ac4cc4ea79876 0x3a744ab4ea99336 0x2f8274ec9531296 0x3a944aa4eab854e)))) (q (q (q (w 0x1b2c61d4ea58cce 0x254c13f8a5e9d5b 0x266c13f893e9d5f 0x3ace5a08eac9d63) (w 0x156275ac6e316cd 0x3c275bcd95014e 0x2fc16c4b219642 0x3aee56d82e29d73)) (q (w 0x297a75ecbb3158d 0x294c4cd89111cb6 0x3b0627583ea9d7f 0x2f3a761c4e11ced) (w 0x2bc46394c8f991e 0x6046864ec58742 0x2cf617e8b3c9d8f 0x1d3a764c3db081d))) (q (q (w 0x3b2e3f9826b04f2 0x1e0a766c27916ed 0x3143ff4b07960e 0x3b3e2958d688fff) (w 0x211a768c1e505c5 0x99c1d04ed384e6 0x3b5e018820c9dab 0xb4a76cc8450e61)) (q (w 0xbfc1694edb86aa 0xbfc1684edd8572 0x30460e4edf8572 0x3b8e15c8ad69dc3) (w 0x325a772cde50e9d 0x1ba41cb455d8aba 0x3ba64c8867a9dcf 0xbca775c4fd0de9))))) (q (q (q (q (w 0x2fc6894eed81c6 0x2b6c64a8d989a27 0x1ff2777c8470f9e 0x359c6d64ef1847a) (w 0x1b8c3804ef384fe 0x1a8408182d09deb 0x3be605f8edc9def 0xb82059c0b30595)) (q (w 0x14c437c4efb8e96 0x184437c4efd8c22 0x3c060de8acc9dff 0xe82781c3e709a9) (w 0x3646294f058ce6 0x19ee23b867a9e0f 0x644784c2830751 0x3c3635885d89e17))) (q (q (w 0x3be209acb470269 0x3ba41d34b4786da 0x3be61858b489dd3 0xbd26c9c5671b25) (w 0x155460e4f0f857a 0x160c21e85849e23 0x24dc2aa8a7e887b 0x155448f4f1394aa)) (q (w 0x1bf278ac9bd1362 0x1de408d4f179182 0x25fc3158a7a8ef3 0x18d45e84f199182) (w 0x33ee67d8c729e37 0x100a78ecafd12e9 0x2bbc7254aaf955e 0x3c860e789789e3f)))) (q (q (q (w 0x131a77ac3591de9 0xd6c75a4b5396a6 0x3c9621c89709e47 0xf363d983cd03e9) (w 0x52c0a8850d024d 0x66e3fc819a8297 0x2c62286c7f90f01 0x1fe428447818ff2)) (q (w 0x5863fc81608a13 0x382144c7f90511 0x1fe41c740e18ff2 0x4f63fc813c871f) (w 0xa32044c7f90111 0x1fe40dd428d8ff2 0x1be3fc806e8377 0x24f23fcc4bf0b65))) (q (q (w 0x2d9a58cc9f917c6 0xe8a793c6dd06de 0x349a5aec18f16ba 0x151c5a94f298072) (w 0x3cb61b78bb49e57 0x25d2797c1cf167d 0x9ec4234f318b5a 0x3cd601383ca9e67)) (q (w 0x3cde5188bb512d9 0xbba79cccbd16cd 0x9840fb4f3b804e 0x3cee0128f3a84c3) (w 0x1662101c19b0405 0x196c4054f3d8336 0x1ba415e86a49e7f 0x3d0e23784049e83)))))) (q (q (q (q (q (w 0x2fea61ac2bd1869 0x3d1e2a88f458c66 0xf747a4c4390795 0x3d2e37385af07bb) (w 0x30aa7a2c54b1e89 0xd027a6c54509be 0x7bc405434186b6 0x3d3e788800683df)) (q (w 0xbe27a8c5e71451 0x1c027a9c38d057a 0x3d445344f5597ce 0x3d5e37286a49ea3) (w 0x1762114c6390451 0x5ec0b1465d8cba 0x3d6e36e87169eb3 0xa66286829910c9))) (q (q (w 0x21961b7811712f9 0x1d4e0ed83e50ea5 0x14ac26480c1126d 0x1b841ee4f5d8a2a) (w 0x13bc77c4f5f8dbe 0x345e13f8d169ec3 0x93201fc03f1015 0xf2c265424d82fa)) (q (w 0x37862aa8de09ec7 0x1bf27b2c6dd0e31 0x9c41d04f6786b2 0x3dae1e584149ed3) (w 0x3db62d4855707bd 0x542611c5151845 0x113e1ef8053089e 0x2dda11fc6e5047d)))) (q (q (q (w 0x17b467c4f0b9e16 0x3dbe049824c99f3 0x2f5a7b8c0431809 0x5641c34f73816e) (w 0xe1e0d0816082b3 0x45a7bac7cf1af9 0x9327bbcc751766 0x2dc67b4f79814e)) (q (w 0x73c7bb4cf7875a 0xeb434a80ca9eef 0x2dfa7bdc0b70d96 0xc44224b7f84e6) (w 0x144e25285129efb 0x29547b9c49b1ee5 0x1b2c59b4f7f933a 0x1eb46328b0c9f03))) (q (q (w 0x3e0e3e787d11682 0x35f4593cb271495 0x3e0e7c181169f0b 0x1ac47c3c6e312e1) (w 0x3ec1c34f89857a 0x2af43e38db081f7 0xe1e24d8897113a 0x2ece6738bb318e9)) (q (w 0x3dca6d8cdf112a1 0x254448c8f738ace 0x3dce7b989309f17 0x3a127c6c1891f01) (w 0xc343604f8f8d96 0x2ba27c8c6b1142e 0x2d2a574c2ff0572 0xd544be8b9504e6))))) (q (q (q (q (w 0x19c0234b4b86d6 0x4240f98f870732 0x390c07d82f505e6 0x12a427940478d62) (w 0x3e4e7c886b303e7 0x304a7cac269000d 0x5f42c14c13889e 0x93612683a09f2f)) (q (w 0x2e524e5c9cb15f1 0x34e27ccc98b076e 0x2e41654d398d96 0x3adc3a74f9b83a6) (w 0x3e7e08b89649f3b 0x72c456857f1f39 0x2be461e870b0322 0xe8c63a8117184e))) (q (q (w 0x21d45a08f9f0dae 0x324c43b8abd1646 0x3e6c35c88811586 0x3e6e35c88811646) (w 0x31d4198822f0741 0x250c49e82a90dae 0x2b0c43a83791f36 0x3e6e35c88811646)) (q (w 0x2b0c7cd8967127d 0x276a4b3c6b91102 0x257c7cdc981194e 0xdbc1ad89671342) (w 0x259e35c88811646 0x3e761ab811712fd 0x2be41d081d31ef1 0x234a7bcc3a318ea)))) (q (q (q (w 0x3044694eb59d6a 0x3ad67c98eb49f43 0xccc1d081d31edd 0x1b5c1d18c7515f2) (w 0x280446889cd0552 0x114c1f04fa3946a 0x1b7c3708a9d07ba 0x2d9c2aa80c102a2)) (q (w 0x53254ec10708a7 0x1b8407d80471962 0x3e7a023c6b10d42 0x11c5b34cb1994e) (w 0x3e8c0608555153a 0x21d41bc8eb51f26 0x1ae44408b231586 0x292c4a140479f22))) (q (q (w 0x21d45a08047153b 0x11e75a8f910d72 0x3e7e43a8b411495 0x26142f68fa58d7a) (w 0x11c49f8fa7931a 0x2962023cf911d6a 0x11e7c980471e72 0x32c475aca4b12c9)) (q (w 0x2a744af4cb19f36 0x2d045618b231962 0x2a7635c88751102 0x25842f687d9022d) (w 0xd6c54e893f131a 0x11e7c8804706de 0x25fa3ecc57f0e15 0x1ae443a8b411d5a))))))) (q (q (q (q (q (q (w 0x14546b480069963 0x3ea675688ea9f37 0x3ea4286869f101d 0x2ea286c0c11aa6) (w 0x1e843ae80630002 0x54402482230f3e 0x5cc0be8191187a 0xb2c34782ab055a)) (q (w 0x9cc0e78b0d0752 0x3047cd850d1962 0x4a40748c9311a6 0x2b0c43a8b41065e) (w 0x1ae444087ab1646 0x2572000cf911966 0x44af80499d5a 0x3e4435c88751682))) (q (q (w 0x21d2000c0471f26 0x267c05dc6b91d66 0x3e4400089a102a3 0x3e8c4a84001808e) (w 0x1d7652589d88447 0x35a43cfcdd30745 0x2b0c43a8b410eba 0x2a8a3d0c6b91102)) (q (w 0x276c2f686d11cca 0x1e844af8a331506 0x374e7cf86b88f57 0x1ae44408ac31f39) (w 0x39943ec8d689ccb 0x9cc58683a90d1e 0x21d45a083571962 0x1ae44408b231586)))) (q (q (q (w 0x1ae443a8b410092 0x14a47be87fc8093 0x73c586820d0a32 0x17b46108dff04e6) (w 0x257c5198a831302 0x1244768a1d1492 0x21dc591879b15de 0x1261ab86b91102)) (q (w 0x21d4582857f1865 0x258435c86cb1ad2 0x268449f898d133e 0x1eac00083570092) (w 0x246a000cf91008e 0x24c45da8047822e 0x22045618d3d1232 0x35f449640498d72))) (q (q (w 0x1f666be891a8f57 0x1eac37f84b90d49 0x220456186e30092 0x2ed44cb40498d72) (w 0x1eae1398ce28973 0x24742f684b912c2 0x1b8c024893f131a 0x47c886b1057a)) (q (w 0x12e652589208093 0x35f449d4b059afa 0x2462619cb051843 0x2b0c6194cb19afa) (w 0x1ae443a88811682 0x2b4e5698d7c9867 0x24742f68e658d7a 0x30ca7bec93f131a))))) (q (q (q (q (w 0x1260008f910092 0x2b0c69e80471231 0x1d6a023c6b91102 0x249445285ed1dae) (w 0xaac15681891252 0x73c58683a90596 0xb0a3ecc7d904e6 0x1f6465840b38166)) (q (w 0x22043cd8b231586 0x3a41ac80470d72 0x21d45a08b04808f 0x308435c88811586) (w 0x1ae44408ac3008e 0x3df402480011f22 0x24e2023c0011f22 0x1f6669e804984d2))) (q (q (w 0x14a42f98cf9050d 0x31cc1ff8b058a32 0x249449c86cb1ad2 0x16d46498d7d1252) (w 0x257476789189867 0x21d45a08c331963 0x21dc57788811586 0x22045618c210d72)) (q (w 0x3b3c48e4c338d72 0x30ca67cc9a1133e 0x67c88001008e 0x1b541f4843b0fc9) (w 0x392459a85810da6 0x2d0464a85671876 0x11e43f883710ea 0x1f9600e80211ab9)))) (q (q (q (w 0x2d0464a83c51c91 0x249e23089269867 0x32fa76bc5671b49 0x26e6d980df0136) (w 0x3b5c63683e90fce 0xb6c07480df8ace 0x21d464a83ef0b6a 0x1ae44408ac313f6)) (q (w 0x1f9e27388d31f22 0x2be27bec8ef1f11 0x276c63a8c930676 0x23b40be81911efa) (w 0xe8c52c8a49143a 0x427387e712be 0x1ae44408b231586 0x325406f433b9f22))) (q (q (w 0x1f9e35c80df90ea 0x14a42f98f0b050d 0x35a46398e470a32 0x254452b85671926) (w 0x1f9c51a8a0111a2 0x2b0c43a8b4113f6 0x1ae443b8aef1102 0x110477882c28fcf)) (q (w 0x1be436686cf014e 0x7446b08d7518ae 0x257c5418a590a4a 0x1f9c4768a1d1492) (w 0x16d416d80e90676 0x2c8c00084e707de 0x1ae443b8aef1102 0x27ec06f433b9f22)))))) (q (q (q (q (q (w 0x37e35c88811586 0x10f42c2827d19c9 0x62462287e7995e 0x28d4468892d0ace) (w 0x27ec7c58c9301be 0x21fc41b88811586 0x1b4c61d4ce58d72 0x145c3f94d619682)) (q (w 0x249a785c583087a 0x3c2c0be81911926 0x3b5c1f487e31ac2 0x21fc64a8ac3106e) (w 0x159c35c88751102 0x263c4d0893f1326 0x139c19d88b11312 0x3e442da800107de))) (q (q (w 0xcee3f487928003 0x1e4e15582ad1435 0x32fa3f4c35918f9 0x2ca051c2ad0146) (w 0x61439849a1847a 0x45034a1b82ee 0x72c3ad40019776 0x128c65f82c303a6)) (q (w 0x1ae44408b230d2a 0x1b2c36a85369ac3 0x26c3b087db0e16 0x3c2e35c88751682) (w 0x214c26b87611b65 0x3254347868d197e 0x1ae44408b2310ea 0x61c72648538146)))) (q (q (q (w 0x2d04429870a9c9b 0x1d6a429c6b910ea 0xdbc79c4f7d8122 0x642180009e73) (w 0x3e4e29380b71ad9 0x38e2000cae90001 0x36c44ae4ae98572 0x3e6e6be8c1c9b63)) (q (w 0xe8c13981891235 0x3e7e1a88f9d8742 0x3e8e4408ac31f35 0x3e8a7d4c2730751) (w 0x62459b40018002 0x3e4400086b8966f 0xdac7d489808003 0x3e467d186b89303))) (q (q (w 0x200c0bb81850ead 0x3eae2908dff1f52 0x65dd8001140d 0x7da7d6c2650ba1) (w 0x7de17c833f04ba 0x21727d7c5430299 0x217635c88811586 0x3924010846110c1)) (q (w 0x2d0464a8b3b1866 0x191c3d94fb190ea 0x2f9c205827f0cee 0x1bf4305862f0c6a) (w 0x2182205c35b0dc6 0x2172430c27f0bd2 0x1ae443e87b90816 0x8c01f440b8002))))) (q (q (q (q (w 0x161413e8b16807f 0xcfa42ec3a7087a 0x9761c482ef04ba 0xe8c328819109a5) (w 0x26c3b289fb0e1a 0x2b0c43a8b4113f6 0x2e9a1c4c6b91102 0x1d946d9440b8816)) (q (w 0x2c5e6cd84d3087e 0x2c5a7d9c38918d9 0x2e527dac17d0322 0x21d45a08fb79496) (w 0x374c4a14fb98d72 0x102e2058fb89ba7 0x217413683e7050d 0x220456183a7087a))) (q (q (w 0x3eee230887f106e 0x24ca7dec6e3186d 0x1eaa7dfcd3d0712 0x258448e87ab8bc6) (w 0x31b42308fbf1332 0x21d464a87e51dae 0x3ea27dfc5670d72 0x24b44b98fc18312)) (q (w 0x1ae44408ac31f7e 0x19447da8fba9f7f 0x30ec38686d30daa 0x2af443a8b4118ee) (w 0xf1424d856710ee 0x31b416d8fb588c2 0x3f0e43a8c950ace 0x3b5c7e180df1331)))) (q (q (q (w 0x1ae443a8c950fca 0x27ec42940df85b6 0x264c49688d11402 0x2204561856701be) (w 0xb6c27986b907de 0x8426d40df8d66 0x2b0c7ce4fc3803a 0x24a27e2c6bd1102)) (q (w 0x6247e3c93307ce 0x1b5423088611f76 0x30ec724870d0da6 0x2d0464a8b3b1866) (w 0x13527e4c56710ea 0x3f227e5c3e71ac2 0x21d464a85671f86 0x37c27387150d7a))) (q (q (w 0x37e205800101d2 0x24647e6c18915a9 0x32cc20580df1f9f 0x64c03c83a081bf) (w 0xaa41d18c9300ba 0x37c503440b8dae 0x139c38a8fc481bf 0x2eea7dfc0e91f7e)) (q (w 0x37447d440df81be 0x11047784dd19bfe 0x2cd437c80a71936 0x178c34786cd0d9e) (w 0x29dc0e885251d36 0x3e5450e8a491506 0x2bbc43a8c950fca 0x26a64dc6b910ee))))))))) (q (q (q (q (q (q (q (q (w 0x135c32687f30ec2 0x27ec1ff85290a32 0x1b2c15085671ac2 0x294452b8a351402) (w 0x2b0c43a8b41192a 0x1ae443b8aef1102 0x3f161c484d69de3 0x325450c85671ac2)) (q (w 0x3f2a7e8c6b910ea 0x37444b68fcb8ace 0x374615085190a52 0xf141e3856709a9) (w 0x2bbc6e88fd09fa7 0x21d464a8fd310ee 0x220456189fb1926 0x45c4bc4dd18d72))) (q (q (w 0x1ae44408ac31ba2 0x3f4c7e58a309ba3 0x3f4632686169f97 0x3f563658e470f52) (w 0x3f5e29485190ace 0x3f2c6398fd98542 0x2bbc5a0812901d2 0x21d464a8fd310ee)) (q (w 0x391a7e5c22d0d72 0x31cc1508c93160a 0x3f2c5158a750ace 0x22045618b411ba2) (w 0x32547e9887715de 0x3bc427386b910ea 0xb6c00081291936 0x1a445104b0581d2)))) (q (q (q (w 0x2c146e8c465147e 0x3a477884e70e2a 0x37c64d812905b6 0x159c7e14b058002) (w 0x1ae443a8c95160a 0x26c66a8764960b 0x135426c8d190ad2 0x35842738a3307ce)) (q (w 0x292453b8a590bc6 0x326c58288ed143a 0x4a400082db01d2 0x22045618875192a) (w 0x37c35c887f0f76 0x37643b1809a91db 0xf9c32684db0ec7 0x139c4a5856707fe))) (q (q (w 0x27ec365826912a2 0x255c4a6894712ba 0x2b0c57788ed12be 0x220443b8c951682) (w 0xb6c07486b910ea 0x23b64c580df0002 0x28764968ecf14ad 0x214e2b388531271)) (q (w 0x14a428c8fd51265 0x214c76782a118e6 0x27ec43b8aef1682 0x159c7e188811586) (w 0x374435c8875192a 0x3f4c0748fbf045a 0x1c5435c8875192a 0x32c43ec8a1d09ce))))) (q (q (q (q (w 0x1ae44408ac31842 0x416d88ed19f2 0x9f40c940df81be 0x281a3ecc3a10746) (w 0x351206fcbbb01be 0xaf40fb4853861a 0x37c4298a1683ef 0x1eb455e81a881bf)) (q (w 0x24dc274892c8353 0x23b63718f6690a7 0x28c250ecdf114e9 0x14bc7bd4a499be2) (w 0x2d3e17f8b4e960b 0xd5475a8fc10971 0x2d045618edf06d6 0x2d1c35c88751102))) (q (q (w 0x6245a582d09843 0xae45a38c21126e 0x29d2610c0df05fe 0x21d45a08ead1f6a) (w 0x325476b87e518da 0xb6c07486b910ea 0x37c453f4c9b8ace 0x46108c9b1963)) (q (w 0x326e2f18e649843 0x25ca66ac0c311a5 0x30723d5ca510f56 0x2d0475a4cf9968e) (w 0x3746671887504e6 0x1eac27387150d7a 0x335476e836b06aa 0x2d2c76e4cd599f2)))) (q (q (q (w 0x295442980c30312 0xe8a66acb4719aa 0x6445de4f678afe 0x14a428c8b7704fa) (w 0x178c7238d690c9a 0x2ef65288a57146a 0x3dee28c8d1916ed 0x3efe52583531729)) (q (w 0xf9c32685291ef5 0x24ac4948e471ad2 0x3dee2b389391266 0x2c3c4bf83510eb9) (w 0x3efc7bd81891f52 0x139c06187151dba 0x3f0c64989fb177a 0x2b0c3dd88371fa6))) (q (q (w 0x220443f8c951682 0x2ef62b386b910ea 0x5f45bb85290541 0x1f1c1d28d191aae) (w 0x22745618aef0f76 0x292c139889f112e 0xda45ca897d074b 0x239450a8a4506a6)) (q (w 0x355c59b88529aaf 0xf9c76e864d0ca2 0x28bc06185e50d22 0x29fc5cc8a550d96) (w 0x33542b38bbd14e6 0x2e6606f80011842 0x3b5c7e381891c45 0x159c525889d0f8e)))))) (q (q (q (q (q (w 0x2d1c5a78b950dae 0xf9c76b4bbd89e2 0x29d451887c71843 0x2e545258df1113a) (w 0x335617f82b91c72 0x62429388171dad 0x28c449c881787ce 0x159c66a8df114ea)) (q (w 0x38ca5dec4f1177a 0x24b44b9818904e6 0x25ca66acb4706d6 0x38e412b8b95074a) (w 0x234451a82ff0572 0x2cdc49642579402 0x335452b86cb04ae 0x1a441f3864d0ca2))) (q (q (w 0x289452885670bca 0x13c42748bbd1dbe 0x95e06f80011732 0x3b7452583551285) (w 0x2f5c418809d1682 0x149c2b3849b0b06 0x37c5a389190312 0x95c2548db104ae)) (q (w 0x1a466628898874b 0xd4c4ae8f8d1231 0x1a44525894306aa 0x30c38a8edd0ace) (w 0x37c1d2895109ce 0x36c21d2c00104ae 0x22645258b95169e 0x126c1f384d51656)))) (q (q (q (w 0x13a44a589510ace 0x255c1d2895b09e2 0x281c06f800104ae 0x1fcc369870a84af) (w 0x4ac21d87610a0a 0x12c4257805f1b66 0x126c63685830b02 0x2d1c49185270ace)) (q (w 0x27744f182db01d2 0x2af443a8b41192a 0x1ad443f883710ee 0x17e4f689450bc6) (w 0x2bbc02f8d3913e5 0x27a406f86b510ee 0x95c4f689450bc6 0x2b944f3405f8002))) (q (q (w 0x37c17f82b900be 0x35144f8405f84ae 0x37c17f825700be 0x2744c082d280bf) (w 0x24ec0c485270962 0x4ae17f82b9168e 0x276c12bc35305b1 0x2bbc17f86f50da2)) (q (w 0x257c2f186bd10ee 0x24ea1d2ca8314ee 0x343c04e83a51cca 0x126c0958a830a4a) (w 0x2af44408ac301be 0x27d453286bd10ee 0x29dc4af8a810bc6 0x2962095c00100be))))) (q (q (q (q (w 0xbfc15c812b15ca 0x25c2095c05f01be 0x1aac65e88ef0572 0x20240ed8aa8874b) (w 0x32c687874d0d16 0x14945b9809d01f2 0x17941f383a51506 0x13a45198a590936)) (q (w 0x29dc09586ab09e2 0x37c02f8a6512be 0x1b5c385405f8002 0x274c36b806081bf) (w 0x34f449940f994e6 0x1934467412b9332 0x3e621d2c7091c7a 0x3ec084809d1f0e))) (q (q (w 0x32547e240fb9c86 0x24ac282c6b910ea 0x1c562b3891d114a 0x135438685b70d69) (w 0x20d464a8b411676 0x149c38a45b79062 0xb6c0b987158b06 0x1d862b3849b0b6e)) (q (w 0x42404e8bd71839 0x4ac2b3849b0ec2 0x10c18480e901f6 0xe6412c821681f7) (w 0xbae15e82eb04b3 0x7be79d81ef05dd 0xc240d0819705d6 0x3e62175c05f0086)))) (q (q (q (w 0xc241758109013a 0xbae15e805f0086 0x62429385b70b05 0x4ac2b3849b183a) (w 0x17c00080fb05d6 0x141207dc1f3142e 0x23344c585670936 0xb6c332880b0032)) (q (w 0x7bc176825905d7 0xc2407481a1032e 0x3ec02f81f30086 0xd0409d894884b3) (w 0xd6c34c869d05da 0x96408480fb042a 0x17c18481f30086 0xbb66c183a08277))) (q (q (w 0x42404e813b1f31 0x7cc021830904b2 0x145461b413b80be 0x1ae402380f904b3) (w 0x4ec5068a3f0ace 0x1a640f983ef0002 0x2746e440fb81f6 0x159c2db87148277)) (q (w 0x194458b41f38936 0x2af426b870b0e1a 0x21d443b8c951682 0x2494452892b0d72) (w 0x7cc0be81910312 0x3ec095849b0ace 0x285c00082db01d2 0x21d464a8c6c81f7))))))) (q (q (q (q (q (q (w 0x1ae2095c6b90ace 0x4aa0f9cc6d17f2 0x3ee50b80fb019e 0x3ee07d8cb11f2a) (w 0x4ae01e81a10211 0x3e921a0c3e71c91 0x14164c689850bc2 0x2d0464a834115b1)) (q (w 0x16de28a8b428683 0xd0635c834110e9 0x1ad443a8c951c91 0x1c561f385e10d22) (w 0x35f44994761931a 0x1ae44408ac31e46 0x41a08a5101f2 0x3dbc1d0483581f6))) (q (q (w 0xde456183330746 0xaa436b88751102 0x159c41a48cf8022 0x135a41ac0fb1406) (w 0x32545a0870b0d1a 0x159c49dc6b910ea 0x10d448b495f819e 0x2fbc34c834706ae)) (q (w 0xbbc0f782f3023e 0xaf4184812b1e76 0x1ecc2f08690823f 0x202c4758ad91aaa) (w 0x4ac332811f0716 0x1d9a08fc3090182 0x111428c8c3d0c9a 0xa843658e470136)))) (q (q (q (w 0x3f4c3ae89fb18e6 0x32545a08ac315de 0x1ae443a888110ee 0xd1e49d80f90a0a) (w 0xd0453a8f8d1265 0xb6c0748347023e 0x17c00084f30ace 0x1d2433f411f906a)) (q (w 0x294c3058b770322 0x27ec639863f0c9a 0x20dc72387a91c7a 0x14645a08ac315de) (w 0x220443b887f0a52 0x1b2c35c8d6910ea 0x23445008a570ace 0x139c5288347946a))) (q (q (w 0x14144af811e8a0b 0x607d8001106a 0x39240c48cd31039 0x3ee0c4838107ce) (w 0x65dd8001142d 0x17c1848ae509e5 0x2f5a08fc0010572 0x27460e88d30936)) (q (w 0x24e21c0c3551dba 0x21fc41b8b451be2 0x295c597892c8a0b 0xc2457483810a0a) (w 0x1d721c0c87715de 0x2732348cb471aaa 0x1a4425c8a4b168a 0x21fc5a088370702))))) (q (q (q (q (w 0x159c27386b910ea 0x285c000811f00be 0x443ad40019776 0x1e41358192823f) (w 0x281a1c0c3a30742 0x1f1c76b40018002 0x1a4652583e7113a 0x205a3a4ce5d1335)) (q (w 0x26344c9891d0ace 0x205e05b8cb48ecf 0x1aac02f83090d81 0x3562000ccb30002) (w 0x3f0c7da405f8aca 0x325476b856718da 0xe9a41ac6b910ea 0xe2248bc58500fa))) (q (q (w 0x31b47e182db01d2 0x325476b84610ace 0x24fa1c4c6b910ea 0xb6c07483891f6a) (w 0x32546368ed71f86 0xbfc35c88750ace 0x27ec4e58c748713 0x2b0c59183a31926)) (q (w 0x285a49dca4b113e 0x1ae450b43898712 0x2c8c1bd8f789303 0x7da4e5c2a91586) (w 0x1cc20fbc6e306b2 0xe245dd49db84fa 0x3a416d88348713 0x280e79188d293eb)))) (q (q (q (w 0x323a2c9c1730b25 0x25bc3658d691fae 0x32547e98b4112fe 0x832519cbcf10ea) (w 0x9cc0e78fa90b26 0x2b0c3cd8a330b27 0x29662f18bcf1102 0x1432532c8d11de1)) (q (w 0x2d04218c0070862 0xd5c43b8aef10ea 0x3a452c8a650a1b 0x2f3c2da800105b6) (w 0xe245018a598252 0x2a06641810a94ef 0x1b547dd81730215 0x3924386803f0da6))) (q (q (w 0xe2c7e48c3b18ee 0x21d45a08c950b6a 0x3c44496438b8ace 0xe2c0fb89490b6e) (w 0x47e985671f86 0x21d464a83890b6a 0x1b8c112887f106e 0x22045618f9d06b2)) (q (w 0x24e20fbca77179e 0x2d046aa83a30312 0x16de4408ac310ea 0x24e43658fd9191d) (w 0x7dc6be89251256 0x178c000859314ee 0x1e6c56188751682 0x2f3c43b8aef1102)))))) (q (q (q (q (q (w 0xab400d8e6883ef 0x2c3410682cb0556 0x28ca2c9c273039e 0x3f4c53285930a1a) (w 0x178c2da82db01d2 0x1e6c5918875192a 0x280c0948bcf1102 0x25266b084d68a1b)) (q (w 0x35f449288a50ace 0x3a40fb80cf0a1a 0x2b0c43a8c950712 0x35f20fbcbcf1102) (w 0x326c60e450d9586 0xe240fb8a339f42 0x2ddc0c8891683ef 0x38f472389fb0c9a))) (q (q (w 0x14645a08ac3106e 0x21d4440887f0a52 0x1b2c2b386b91ad2 0x262c0fb8ba6922f) (w 0xde411141f785fe 0x22045918ac310ea 0x21c41b786fe8447 0x164a53bc5551d6a)) (q (w 0x4a453b8f771386 0x2c8c3cd8f9101d2 0x21d444082231682 0x164e6e985e3179e) (w 0x2a0e0fb83890002 0x1e7e3ae879f0541 0x220456188751682 0x2aa65e7887715de)))) (q (q (q (w 0x251c454891712b9 0x2a0c5548ae9929a 0x178c7d24a8383ee 0x2a0c554c93f130a) (w 0x2e52541c1f705fe 0x22045918b1795f2 0x2462595c09d179e 0x25445f880c10312)) (q (w 0x2aa404e8b2b1286 0xe2417f81f71506 0xf9c26e41f7942e 0xf6c7ae8a2f0932) (w 0xa8428a84cf14d6 0x225c44e8aef0f8e 0x3d544be43898ace 0x2b0c08b8ce710ca))) (q (q (w 0x3c4c4388a4b113e 0x3e1452a86ef126e 0x7dc5dd44dd972a 0x2a0e1f3847e83ef) (w 0xfa595c0e91069 0x33c4a5810f04ba 0x159c76b8c6d07ce 0x27d448c835b189a)) (q (w 0x1b8c35c8875192a 0x20c405403f857a 0xaf4087810d04ba 0x7dc01f8a1693eb) (w 0x3dfa01fc8d30002 0xb0401f8fcd0ace 0x3a441a8dd2807f 0x88c5e74b3785b6))))) (q (q (q (q (w 0x2e5259bcb3712a2 0x23944ad8a551276 0xfc59b8a45142a 0x8c0cb89f4807f) (w 0x2474087810d06b6 0x20dc6368b45019e 0x159c43a887f192a 0x264c371893f179e)) (q (w 0x3b6c4ce82bd1db6 0x374460e4197857a 0x38924fac5e30d72 0x250c48c86d70312) (w 0x1eac49649f593ea 0xb4c1b589f512a2 0x16d455482b9168e 0x24dc0c48b4a8f57))) (q (q (w 0x267415c8b4705a6 0xfc0cb87ab12b6 0x257201fc1f70002 0x25420cbc269106a) (w 0x16d47e6819714ca 0x1eae6588a54832f 0x38e42824197832e 0x54415e86b90ace)) (q (w 0x3a40cb87ab068e 0x3ab43ae415185b6 0x65e35c88751682 0x7dc01f81510f56) (w 0xb6c5958ba6807f 0x3f347d0892c82a3 0xfe50b803f02a2 0x178c35e838b10a9)))) (q (q (q (w 0x135c1ac8225019e 0x1b8c0748d611f3a 0x3f0c7e988811586 0x1af443a8c950ace) (w 0x338a0a8cfcd0bc6 0x247407d81890fce 0x324c4fd8151131e 0x2b0c41b85671f86)) (q (w 0x220443f8f23192a 0xfc25486bd10ea 0x7dc15e8edb0002 0x252207dcba70bc6) (w 0x12a40748a59019e 0x159c7e18fd30252 0x5465e78875192a 0x5444cf898f122d))) (q (q (w 0x32547e985671f86 0x245a0a8cbcf10ea 0x35f4112c9391256 0x3f0c5e788811586) (w 0x21d464a8fd30ace 0x25fa0a8c151179e 0x8940c48b0f1f52 0x20dc7e985671f86)) (q (w 0x220443f8c951586 0xd442f186bd10ea 0xaf40a882d31c72 0x7dc01f80fb15d2) (w 0x12a451940fb942e 0x3047e780fb007e 0x3ee50b803f01f6 0x419a85931551)))))))) (q (q (q (q (q (q (q (w 0x3ec01f84a903ee 0x374a0a8c0fb0f42 0x5440608c1d1936 0xe220a8c0fb007e) (w 0x5cc53f810d019e 0x2b0c25483a309ba 0x2e540008a4b113e 0x3047c28936844b)) (q (w 0x5444ad8b95044a 0x2eec0fb803f01f6 0x324c50d83a2807f 0x26841568e0481f7) (w 0x281a0fbc0fb02a3 0x2ed4498403f807e 0x26ba112c6e306b2 0x32bc61d870d0da6))) (q (q (w 0x5cc21e805f074e 0x159c7c480230216 0x31b4469434791a6 0x2d040008347019e) (w 0x3f4c2b3887f106e 0x22045618f230f66 0xd1e01f8875192a 0x35842f9876309ad)) (q (w 0x31cc72389fb0713 0xe24723438b8d96 0x25bc365826918e6 0x3f4c2b38fc312fe) (w 0xb6c07489fb0472 0x355452b43899586 0xd5c21885671f2a 0x2d041a3898b0712)))) (q (q (q (w 0x325443b8aef1102 0x89448d434790ea 0x1241c58938844b 0x24744958239044a) (w 0x159c7e18fd3068e 0x32545a08ac315de 0x3a443a888110ee 0x7da024c6b905b6)) (q (w 0x2b0c46e8a0d147e 0x28040fb42259646 0x2c8c5618a3511a2 0xe264488b2e868f) (w 0xaf456b8fcd0091 0x88e11189928093 0xe2e57c88cf18e9 0x248449288a51256))) (q (q (w 0x10c64408b23123a 0x137613e81911889 0x134c63687650135 0x26e3f289c90b1a) (w 0x26c36b8c3d1395 0xb6c4fd8c9309ba 0x3f4c4408ac31682 0x21d464a82230fca)) (q (w 0x88e52589848137 0x3a404d823914ed 0x2d0411188810002 0x10c43cf804910ea) (w 0x2b0c43a8b410092 0x35f443b8aef1102 0x1ae477188811586 0x2204591838a8093))))) (q (q (q (q (w 0x126c3f08b348717 0x1260248ba68a0b 0x10c6440850d0861 0x12c2286c63f0e19) (w 0x2742c6c49b1c5e 0xd6c43b8abd0dc6 0x9fc33d459391a6 0x27ec26e85e91b76)) (q (w 0x3dcc605893519ca 0x2d1421f83d1123a 0x2b0c39e849b1782 0x20dc43b8abd1102) (w 0x3f4c43e87b910fe 0x21d464a85671f86 0x264c1a3892c8e7b 0xb6c07485930e7a))) (q (q (w 0x2204024809d007e 0x62466081f6807f 0x159c7e18fd31dc2 0xfc4c58ac31646) (w 0x220443f8c95106e 0xfe35c804910ea 0x270c06081f71839 0x2be404d89c91172)) (q (w 0x2d045618b230446 0x27407488751102 0xfe35c803f0092 0x3b8404dcf9511a5) (w 0x8941c4434795a6 0xd1c35c422594ea 0x3e4201fc049007e 0x2e9c024803f017e)))) (q (q (q (w 0x303c08b403f942e 0x7da1a3c1cf0093 0x22440fbcac31646 0x129a2c9cb2f0713) (w 0xfc5dd44a78a22 0x155443886fe807f 0x281a288c0c106de 0x224c4bd403f807e)) (q (w 0x9fc4eb473d92da 0xc3400086c48ec7 0x105a01fc03f0d56 0x31941614765891e) (w 0x1f3c3e88b410f5a 0x3f1c76b479f8746 0x1f4c20547a1925a 0x31d43d78aab06f2))) (q (q (w 0x1eae7b687028817 0x2b6239ec73d12f1 0xd6c37e8d031126 0x3e944ea47e18dc6) (w 0x3e944e347e794f2 0x1f843f38893145e 0x38ac7d886b88fcf 0x1f9e3f38a7314e2)) (q (w 0x2e523a4c7491331 0x1a465178a550d22 0x3e62b380f91f72 0x1bf450b858b1a05) (w 0x1f9c07c86e306b6 0x1bec31083dc81f3 0x37842648871094a 0x2aec07c80c10aaa)))))) (q (q (q (q (q (w 0xdbc3d540f98002 0x407c85110c6a 0x299c38a8a2881f3 0x3e607c858b94d6) (w 0x1b479d8f0f0731 0x1c56012802700d6 0x3e43d5c04317c9 0xfc18487150002)) (q (w 0x39246be8fc681f3 0x220464a8b411586 0x1f9e50b86b910ea 0x2662218c4310d71) (w 0x1eac3f347618ec2 0xc2438a800101f2 0xf9c51240f9807e 0x28da3d5cc6d09b6))) (q (q (w 0xd6c626825d05d6 0x68434c869d01d2 0xfc18480010222 0x50409f86fe8343) (w 0x1eac067810f0222 0xfc18480010ace 0x1ae443a8c950d32 0x33c2b387aa8283)) (q (w 0xd6c626880b0cca 0x8c34c869d0612 0x30844e3425d807a 0x50412e8a4b139a) (w 0x21d45a08c95007e 0x9644e941418d72 0x28ac1c585670a0a 0x50446e8a3f14a2)))) (q (q (q (w 0x3f4c43f88370d32 0x3e435c8875192a 0x9660608d1e8283 0x29cc53587e10d21) (w 0x9740a0876084bb 0x407c869b04b2 0x6840128be48283 0x686000803f0086)) (q (w 0x6844e689c91f65 0x32547e182db01d2 0x21d45a08a4b0ace 0x239c7b541a18d72) (w 0x1a6c12c81a084bb 0x22cc7b541a18002 0x10c3d9825d0342 0xfb401f80010282))) (q (q (w 0x8c08740f981f2 0x285c07c8f908283 0x202a07cc03f1086 0x3e45dd41a19f5a) (w 0x5843518f6281f3 0x304184810d0256 0x438a809b12be 0x4ae07c803f0612)) (q (w 0xf2a04dc0f90135 0x132c184810f004a 0xf2a0b0c69b0182 0x30426581610046) (w 0x4095869b0136 0x16dc35c409b807e 0x26e07c809b0ace 0x1ae207ccdf1000d))))) (q (q (q (q (w 0x26c50b412b90ea 0xc245a48a071776 0x162a04dc001007e 0x194a0b0ca07112a) (w 0x5841f684151e6a 0x3014000803f0136 0xae401f830915ca 0x10c44a41618136)) (q (w 0x285c1a087b284bb 0x58412e8a5b0086 0x5ac0d04043807e 0x10c35881f101c2) (w 0x584011803d15ca 0x26c15c803f0612 0x32cc000809b170e 0xf664987f08003))) (q (q (w 0xfe00881bd0eb5 0x384a021c6bd142d 0xdac16b409b8a4a 0x135c7da89b081c3) (w 0x3924632868d194a 0x32545a08fc31876 0x1ae42b3887515b6 0x3b5c2e0870c82c3)) (q (w 0x2b6c64a8b4105ba 0x1ae403088750d1e 0x2b6c5a08e808343 0x3a40b08a1684bb) (w 0x6844ad42eb8002 0x6862b3894112a2 0x3a2a175c00105d6 0x2b6c5e689c106a6)))) (q (q (q (w 0x27c40f286b910ea 0x40c17589a5128a 0xa1a175c001064a 0x148c38682dd03c2) (w 0x218434786d30daa 0x1840238adb1682 0x26dc35c88751676 0x28fc4ab89ed14a2)) (q (w 0xbac53988dd141a 0x42b384f307de 0x3644232807e85d7 0x184632870d0da6) (w 0x45c2928af280ff 0x2e5453f897d0dae 0xd061a9836d06d2 0x11c3f185230fe5))) (q (q (w 0x11841f486d30daa 0x2d046198ed71876 0x11e35c8875192a 0x234a265c7530e19) (w 0x162e1f785b5008e 0xb7416f80db0e95 0xbac2c58a168b6f 0x6ec4da42eb89e6)) (q (w 0x26f44dc8b9506b6 0x26ac6f888931276 0x26dc45a89a7135a 0x3e0c39e44f39306) (w 0xd6c37181bb176a 0x266450e893b172a 0x159c46e8a0d147e 0x194e31a88ec8b17))))))) (q (q (q (q (q (w 0x24ec518896d172a 0x28843e78df1022e 0x9744c688c713ee 0x162e2b3858b0b4a) (w 0x28a42b385a514cd 0x3ab2279c4f30b16 0x162e2b38525070e 0x2584456896f1275)) (q (w 0x19961ad836f172a 0x3ab2279c1f509e5 0x295c348cdd7113e 0x2e9c27988d28ea7) (w 0x357c19c8ed689e7 0x7d44f6433987ce 0x25144d283390ec3 0x13cc4c389e713c2))) (q (q (w 0xbac2788ea30632 0x1a845da42eb8002 0x2a4c22544f385ae 0x7942f1825d1da2) (w 0x3eba225c83f15b6 0xbac50341218242 0x1f86365888885d7 0x357c3f3c1f514b9)) (q (w 0x11a3f8c7af15b6 0x1b8c5da416182c2 0x268c4b189b512ce 0x9a41c58117137a) (w 0x260c45a89a7135a 0x9a635c88811586 0x262a41ac6e31729 0x210e35c88811bae)))) (q (q (q (w 0x2202134c00104d2 0x9a450b48559bae 0xb62134cbbb11a6 0x387c4b948cf86da) (w 0x65a476cac3022e 0x65e05f88cf04ae 0x65c52a834105b1 0x65e1758269017e)) (q (w 0x3b6a134c0bf04ad 0x65c5dd43418576 0x375c41d4197974e 0x31f453885151c16) (w 0x159c2d289791796 0x2d8479b82a7114e 0x245e15388a70dde 0x24ee00e8d931851))) (q (q (w 0x266248bc9170b29 0x26342d2894996c2 0x30ec6eb889e92bf 0x257c48b89678d92) (w 0x3f4c33249178ace 0x227456187c7022e 0xd6c5ca8a4b113e 0x16944424665922e)) (q (w 0x19963328a250ace 0x1994442c0bf119d 0x29d2332c81309e2 0x37c4518833903ea) (w 0x26342c5899e922f 0x1d4c4c94917922e 0x162c0034753922e 0x23b444f495f9492))))) (q (q (q (w 0x2fc4af8a571d5a 0x13c440986650ea6 0xce44f646659d46 0xce64f089e716c2) (w 0x269419c8885130d 0x13c400082eb0cca 0x162c4f94339832e 0x19944f389e10672)) (q (w 0x65c27882eb0002 0x1f820cbca07174e 0xdb422942eb8d52 0x139c2748107064a) (w 0xce637186fe820f 0x1a7c37083dd0999 0x1bfa229c6ff0476 0x1b2437f466592ce))) (w 0x159c332899d00c2 0xccb 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1144037463540818073),(2,2150098839976533167854894152990724),(3,2064508),(7,66498742336049359281422377),(11,1139548159443640477),(29,9740205152083120300036),(30,435574390970560118228777566605317358354438),(31,1703885826580317912225929867968518),(33,25234964584),(34,75264524615074624495222936),(35,4686017986358741213256),(36,2398315445104255729684),(37,1531277205324406804),(38,6287740115727599337909132443385860),(39,544757697216952384430357291049),(40,309519165554800374005033672729),(42,121506505031821),(45,1711436583582261277),(46,96725650673923516201844767),(47,12987079838376621940768),(48,69827176636510),(49,14942214005766452543494),(55,5172611207969905655086658834776198),(61,28992020584),(63,520002967931743658870832499861437402038288),(66,101166412513425),(68,105015240040582),(71,8154023897059201384501),(77,37782732329132242936193065),(81,66524010487827),(89,119997251088368065554128902),(93,69827377963105),(101,4612235508165166907412),(111,210015244501051),(112,1139510223473844372),(113,10604445847),(114,2150158270771006118235230364327970),(115,55617303037778584380014728),(124,138546988720213),(125,119695462409371970223448070),(131,5131986960083306749767266713444505),(138,8117414157133614899221),(139,175926222889001),(140,84631744164045147787673608),(143,1703885825975744321954173023305734),(144,76472638611309125105328276),(149,3375225),(152,14610226646838981910546),(154,5760788691961624654865603942916122),(155,2251510887994791519974630409420804),(157,6789090952340601839637),(158,1148522920622030982),(160,7969822186296669536391),(162,64079857652130375701569671),(163,855784546460819582),(164,1400689310684733499),(165,56826376431345803499569292),(167,66499000599488434414002316),(168,119997251088368065889673222),(169,4612235510913945837593),(172,427414925790639929659021419506189495140375),(175,1148519072331473055),(176,35228233601321478799549173708836118552),(177,419240837358325359305714266051415610802180),(178,9408681751338913300631),(180,314468810017930061360973086726),(181,9076626847213796245663),(182,14966522007),(183,9408965512754617909466),(184,124830667713696068486807634),(191,10330361344806667583505),(201,1947304454500553425822304321011718),(203,5152286702057172136410140181209215),(204,13909930495852745277549),(205,1013405584475791494),(207,563016479579480093),(208,614082339269359709089801445416),(211,563017031751630940),(212,1878051627853062164),(214,16040943845),(217,1697907642758242324),(219,1008911880453062808),(221,139104396026044),(225,572010482949873689),(228,540417582215828345356596821566431277760518),(232,563017031751573589),(236,11806425149668885504025),(245,10847144907794660253730),(246,462804623993757532755614960456840637448198),(247,57430765657765662059315344),(249,66526762410006),(250,1121523314097307816),(251,1072079650509884784176798081030),(257,631417430230437543553942134918),(258,6287740115727451741438544630120452),(260,572025880273657885),(264,1531292598487195668),(268,1121506819946389657),(273,14094150240809358467124),(274,5111736710925450567201575506616349),(275,75566534542408513138040986),(276,9335119983065339117739),(280,37783433413482439839727661),(283,980472087565787576298069237766),(284,238048629858345),(285,1139539913710731452),(286,119988322805682997972582406),(287,1148553160682168510),(288,1148553159742546110),(289,130857387352233),(290,119997251088368065554096134),(291,8707786544080223551645),(292,3137913),(293,1715922041267961924),(294,239481111590405252718306564951389849813831887297232900),(299,842274297536028820),(300,9335025395928627650713),(302,15237582618667923202089),(304,9408965512754080579751),(305,1121499123700572329),(308,842274297536028825),(311,13577312601638340780073),(314,1860038328855224345),(315,37783433377475084706750505),(322,2271823009066154195719340926566406),(323,277332120402588647808542720046),(324,1085464828586475654),(325,837765198806908986),(326,1085464828318040198),(327,6346436628220253446184),(328,869295894763479206),(329,1926992337962773258603244275417092),(330,1825580282690812405835944039596036),(332,619042866131027395395489865862),(333,563016480385048635),(335,382836208453263382),(336,208915733127260),(337,3137657),(347,69827377963102),(356,1387141124380196884),(373,75264155558555273535086645),(374,8120705072),(375,855785096552431766),(379,9372054006909684719814),(391,1085473625216458918),(404,8744815141316982169778),(405,54405499188271749445918728),(410,101167352160404),(411,140204444491977),(412,139102986404027),(413,2679079),(414,1121520015763759285),(416,1139513522411446420),(417,1860053722890649650),(419,292763115857453076),(421,84627943648315082530856985),(441,118761216090247),(444,3383611),(445,3547451),(447,995414278663643334),(448,6490608781232529090569229977190406),(450,3501383072076922303766703468594704344324210706),(451,14130642861308592693321),(452,943333886424205235587289161734),(453,7646782886665987351421507783270406),(455,1148522920890466438),(466,63473212966837899697884726256059154438),(470,4612235504314728464413),(474,9187564039927376715936),(475,66524413337620),(477,84633994675830989344940040),(478,13577880060690558484528),(480,67),(485,1613958),(486,136901412847718),(487,1728646),(491,1459208065542299652),(494,1053968221517553861),(495,116561924391109),(496,125358017413317),(497,125358554316997),(500,179227241021511),(501,1638599),(502,1884359),(511,1720444884832075873),(517,172879394713975057553417917618655452135430),(527,99140625102983327650226184),(531,2892057),(532,229254349103124),(533,89464679944441726964629529),(536,56221692142578161041547329),(537,188031454863442),(538,1925254),(540,128657491853447),(542,1585320401457225760),(543,1531270608053706772),(545,38388006967750141965828144),(547,31435871654541756551446550),(549,15237582628564131831849),(551,524947030216845904905967476884),(553,9335083946572275744916),(555,56825859922511189674983568),(557,8707854109071897624645),(558,4612172457769041264672),(563,1080978823225868432),(564,16711876807),(565,139652943790238),(566,1076457628526428294),(573,959369537115234457),(575,12396716465226405969936),(576,12396716473473078755344),(584,108211478896886720873676838),(585,1008921229187940496),(586,1697253593662491852804),(587,207264116547604),(595,14228807835),(604,14094150227615218933788),(609,1121522214719889577),(613,14094352873653317197863),(617,14794640053176776130566),(622,544988885588189201),(633,9335083928977942093972),(642,871613155279033731008208478281),(644,139102382424235),(645,3137851),(646,210022760964190),(648,9335025395926144622745),(649,8191345281055881388189),(653,1585320401255530525),(655,1139541008322527260),(656,208915598630941),(665,2150173130585465956269840052797468),(668,9408852907919050186912),(684,14499438098204019703812),(685,1387155418434150425),(686,8052879209406021828303816793202694),(687,1148553161084821670),(696,12913288357932669026334),(699,123160269373598),(700,139653010940062),(701,9372067517708566831302),(708,1540282755311919129),(709,572025878663045193),(710,12544925518279790469140),(713,21104029974469940051260169932947824646),(714,228),(721,255045572327589054522597621764),(722,463922443565064233),(723,2515281263158786803703400460992540),(726,132506520682669),(731,6287740115727451741438544965664772),(732,14093884496544030056487),(735,14093884496543895805991),(738,13208337187768711389231),(740,38387896287282400837812262),(742,193138595101796555179694358532),(747,1121527164602728614),(764,16040427691),(765,15237510563273177186354),(768,124826092376219787239112746),(771,900812293511520361),(774,208915598811243),(779,277331515939624790701357154348),(780,34155733495848673559027785),(783,1144045712696983726),(785,1080995317913796782),(792,13503521126143666995246),(798,72845935074565467380719792),(802,1139534413400612990),(809,139103590375597),(814,9408947492308324499622),(816,9187491964736656031880),(817,170428262178838),(818,42041865949030113535337122745301786665),(821,1387155418434150429),(829,111225344864159682557190192),(832,14499438109751106387972),(833,1139539910891774092),(834,1148555360108077215),(840,38388006895667805359087657),(843,1945622115810689074),(888,14020088513050473832525),(891,1139532766214004890),(906,9372053980518251159687),(910,66526628192276),(911,140203706269886),(912,8634089657919538003996),(913,14351864145614343290884),(914,14352044320389790793794),(915,986394433817075869),(916,16711606441),(917,14647012050793696116740),(918,14794586003383372529668),(919,14794766178158820032578),(920,14610172612439680614406),(921,1107994371125469286),(922,4464621025928092917792),(923,14351918195407746891782),(924,3121273),(925,2892119),(926,72544035579966148873822252),(927,3514709),(928,3547417),(929,227052842532889),(931,3252489),(932,72544035579970546920333364),(933,1582191373794258791636246970105860),(934,9076622342513851834518),(935,14462598659850004201478),(936,4685914400817525776439),(938,3481929),(939,15089787958356128956422),(940,3481959),(941,1703885825068828578298268649308164),(942,14094447481683300024417),(944,75262938046455050396287040),(945,4685981958109330366505),(946,8892303531561723240584),(947,4300366066397286120809871199182900),(950,3449113),(952,3121433),(953,127006881472551),(954,3219739),(956,14757800599428658323474),(957,210015244632115),(958,15238118617397156896890),(959,3547421),(960,1013405584475758726),(961,1387141124380139545),(963,1130522268021661844),(966,7971828805501675551770195547144212),(967,3252519),(968,2576145813759862172041821817110553),(969,17614096571487847502513096722827354118),(970,3350823),(971,3449129),(972,257507548283359593711190442004),(973,3547433),(974,3219755),(975,4685896368824883904544),(976,846820507928148242157301145628),(977,1582191373794443236556237485244420),(978,1926992330709070757955680296026116),(979,170428262178841),(980,14093884496544566927454),(981,12618527819496411611158),(982,3416373),(984,103366442524693),(985,1884262),(986,1121523315909402808),(988,3481969),(989,3514697),(991,3449143),(994,3547447),(995,3514711),(996,3416379),(997,3449161),(998,463910897484898329),(1004,53171067135856878346886160816244195334),(1005,3219805),(1006,33249297426078882108686377),(1007,3252549),(1010,22951927815),(1011,75263897304168481057194080),(1012,9335178527112722604205),(1013,1112512817314111641),(1016,51346482211840671000137898215778721833),(1017,14499618272979467206722),(1018,4464440851152175808532),(1020,1062975420973654229),(1021,127006882062505),(1022,14610298737421724516418),(1023,959372835784401053),(1024,163421384845592134983488684036),(1025,15053020595190753755202),(1029,95668115996806),(1030,3449173),(1031,990909030103941254),(1033,1490998),(1035,3579091735398568075293),(1037,170427993727014),(1039,170427993726998),(1040,111225344837124887364886567),(1041,990909029164671124),(1046,7969930299079226622021),(1050,16980598842),(1051,3514721),(1052,119697676230353639839383581),(1054,1112493574183149722),(1055,3383655),(1057,810714457742696489),(1058,14647012061241271173124),(1059,1441205211434975257),(1060,1878047778421514265),(1062,1148520721598988442),(1063,30240126713876),(1064,1445702214193946649),(1065,8006589573652508475420),(1066,1697892797338001449),(1067,262472608284849956899566780422),(1068,4259869748675968034267924902659249044453457926),(1070,32156604292975743719334785286896290057933293953056),(1071,102816686710957),(1072,69787045944343392330079519124238966790),(1073,12949965645805820968966),(1074,792358098851170328439966670889),(1075,2292179711696774761222180664901661),(1077,1085497267669303441),(1078,20771479616322655426023469252228661254),(1079,554626153516774707917492453380),(1080,1130524467246309524),(1081,1396148323769245737),(1084,2292174757820739162940200003551238),(1085,1387155418031472665),(1089,10330613552982870097937),(1092,74357461193844301452730421),(1093,2398315446752919101445),(1097,572019281996030025),(1098,15369666760),(1107,292763116193030185),(1117,38387896287255459245973545),(1118,108203546810446375008616518),(1120,139104126631980),(1122,1139531664621740180),(1125,1531274456545263635),(1127,1139511872942481556),(1129,1736788),(1149,1924905700249282630647034802247058569367169066872187518982),(1150,136903694753975),(1152,11400524733449293209620),(1155,29319845686869884097691656),(1156,954846687443263509),(1157,423385097908404249),(1163,2810232849487028032932112037240911280902430761),(1171,30830265051100522454581254),(1181,572010482681397255),(1188,1121497474365440052),(1191,170979561619478),(1205,1720444884832100455),(1208,137455463710854),(1216,3080440),(1221,1474612),(1224,3023169),(1236,945894393560868001294305779782),(1239,277332120402588647808542720049),(1247,11843318661460032880688),(1250,1013431976714305617),(1259,4685981958109330366512),(1261,980472087565801094244515168262),(1263,1148550411634475184),(1266,8892344075504718520480),(1271,279807093712985193746897698841),(1276,1026913077574344741),(1277,175928370536479),(1278,13577880128860883583024),(1279,136905708019895),(1281,139100771557460),(1283,1835104),(1285,4686022494356213743686),(1287,121504558719097),(1289,76472675527300427052908684),(1291,2031736),(1293,119686534126683053747314694),(1295,136901815623861),(1297,123149664657433),(1307,954858789118541908),(1310,1135009372893569078),(1313,1720444884228038715),(1317,210015244525627),(1339,63475768783213935937848745476771029036),(1342,15839568006),(1344,96722035251743392795787329),(1345,101553901382216658555822096),(1346,135802304004277),(1347,175929444278317),(1348,1080990369707925609),(1349,8449599696438547857609),(1350,1540401503171698710),(1351,1540401503373025311),(1352,1540276157235519513),(1353,170430946533414),(1354,1121531561642467497),(1355,12544222866021097381913),(1356,869295895300423853),(1357,2810137),(1358,628929761354021892525826514997),(1359,38386973823956482095521812),(1360,972891882211819589),(1361,563017031751663720),(1362,15089733908562725355524),(1363,1085498367180873873),(1365,3449141),(1366,1876077),(1367,12102095493847637868552),(1368,9335178533710396399797),(1369,1139548160517742805),(1370,815249400431583380),(1371,2150158270771006118228631549427716),(1372,103366241173525),(1373,16980517093),(1374,3416405),(1375,2793793),(1376,77076068507949713904205980),(1377,3547457),(1378,187471095005216),(1379,169328482099220),(1380,92919873732657),(1381,9408740302525538148403),(1382,1582191371073917402547305542893572),(1383,16711606453),(1384,31434469602905265302405128),(1386,8120705056),(1388,1638472),(1389,3383607),(1390,2629943),(1391,31132238197548901095252000),(1392,136905707921577),(1393,1008892082800304153),(1395,8892344075504718184593),(1397,1148554808472903833),(1398,136903493345433),(1399,3416445),(1400,3121473),(1402,7969952807730373927046),(1403,25569009696),(1404,169328750534676),(1405,17114800312),(1406,16175112365),(1407,1085493417700032556),(1408,1531332180906229780),(1409,9076626847213796245656),(1410,572025877857476637),(1411,4464580472638108049433),(1412,8154447273364238590130),(1413,16711606324),(1414,1387137825644060713),(1415,12987070831177568092189),(1416,846776247090618516),(1417,572010483352559648),(1418,959370086871089309),(1419,169337273360404),(1420,1026915284315185189),(1421,1711436586065502237),(1422,563000536660877337),(1423,37782068178780597851987990),(1424,1391629878721429524),(1425,3547445),(1426,7969898772232433631384),(1427,176480139878459),(1428,1126035161471426738),(1430,3137879),(1431,1711437685778554909),(1432,3137847),(1433,9335178530960543547549),(1434,66526628192324),(1436,1585336894333091872),(1437,3449209),(1438,103366375415977),(1439,279800141245680150874348093465),(1440,3383679),(1442,12986944728738130567197),(1443,1139511323186667673),(1446,1139513522411446450),(1447,1139513522344337561),(1448,572017630178074672),(1449,626473226154834541713504747720),(1450,169878908960800),(1451,34156213174242234870399008),(1452,4612235510914550038560),(1453,1121531561441140889),(1454,436900846270685209),(1455,1139548159779446972),(1456,16711999672),(1457,9335174021313602404500),(1458,140204713017532),(1459,1139548158973935773),(1460,8302007727800892956829),(1461,16711876819),(1462,16711999704),(1463,136905708282069),(1464,135802035544212),(1465,136901480063124),(1466,12987079847173117517856),(1467,2150158270771006118235229424582662),(1468,154485075099670),(1469,2029380556482165260308),(1470,122610177507483),(1471,2398315445104255696916),(1472,3137889),(1473,136903694655657),(1474,136903694655641),(1475,136903694672053),(1476,20737171488),(1477,140204444131497),(1478,8892199939422498898056),(1479,1121531562246447257),(1480,68009493813736415738118280),(1481,125908377215085),(1482,1523770),(1483,206716307120231),(1485,136903493427353),(1486,833258850064728116),(1487,1121513418693976233),(1488,136902688047257),(1489,8449581680389965529224),(1490,16175161573),(1491,1376296),(1492,16980418733),(1493,1139536611886137388),(1494,2398342471100536193044),(1495,7121222428107295891592),(1496,15369674953),(1497,4169256927073287872548),(1498,1139548160047677613),(1499,7121258459103539544200),(1500,1966192),(1501,1572928),(1503,10330613560679719968788),(1504,186922681532436),(1505,68010047216041584393093256),(1506,29318849468126955990859796),(1507,1720444884227678255),(1508,990912329042010260),(1509,1139548160852983981),(1510,170428262178854),(1511,206716307038249),(1512,1409068),(1513,153933305774087),(1514,3468357198620704030740),(1515,29319919496391667547873300),(1516,16980418604),(1517,101166412267655),(1518,136905171460262),(1519,7951650389209365051927854758100998),(1520,170427993702425),(1521,1026915276597567525),(1523,139104127131760),(1524,1387138925356941332),(1525,1245208),(1526,16711688375),(1528,292766414929133588),(1529,1878069770600488980),(1530,208915598639163),(1531,3136239258945552908313),(1533,140204713017564),(1534,1148557009375518910),(1535,2398315446753187569689),(1536,136904298659993),(1537,1139511872942653613),(1539,139104999809221),(1540,557139516568430222437820596368),(1541,139104396026052),(1542,17114800344),(1543,176475173322772),(1544,4464580470439084851220),(1545,5132016670342313305401236894490772),(1546,75263491412734719762284680),(1547,3394583760614417907741),(1548,6862571637125964627993),(1549,1121531562246709432),(1550,1277980),(1551,1139548159779242141),(1553,1139548157631504477),(1554,1139548158973976733),(1555,1720444883153936415),(1556,170427993702407),(1557,8302025743848334500000),(1558,1121499673456427177),(1559,65289853292827638014066824),(1560,227057338966066),(1561,227057674756163),(1562,9408947465916891193494),(1564,136903694557337),(1565,210015244730465),(1567,68010047053911997807755400),(1568,8301940138067320078360),(1569,139100301926452),(1570,66524815949856),(1571,139104395673658),(1572,2576175535806301333335538858893353),(1573,1720444884831445023),(1575,1391679361644118066),(1576,7822266263500544508056),(1577,382836208453230614),(1578,1531276106215890964),(1579,208915598639155),(1580,10330604558978157584404),(1581,68009493651589786521206920),(1582,3121493),(1583,1080995317913796799),(1584,1148550410090700969),(1585,206716306792489),(1586,210015244501043),(1587,1414200105942532138),(1588,1445702213187289113),(1589,12101532526851584983057),(1590,188022797279254),(1591,175926222659593),(1592,1441187618107891729),(1593,208915733127276),(1594,169328750534692),(1595,1720444884228038753),(1596,1441187617638129681),(1597,1139548160853319900),(1598,9335178527112722612397),(1599,3121463),(1600,3137845),(1601,21476155457),(1602,1108018015256764614),(1603,16980467941),(1604,423388948212531220),(1605,1139548159443738805),(1606,1139531116543770772),(1608,121506639347867),(1609,175926222905385),(1610,3383639),(1611,1387155418031357977),(1612,9335174021313602289812),(1614,37783433354953237272592409),(1615,25569009712),(1616,563012080190840877),(1617,175926222774297),(1618,1396172513025081385),(1619,1387141124380270633),(1620,186922681524244),(1621,2629913),(1622,3514649),(1623,544997681681211424),(1624,9298275975684244119637),(1625,2080894),(1627,584371778990724007074964283549),(1628,1139536611080765480),(1629,1139540463466479816),(1630,16980598910),(1631,66524010659860),(1633,12544168821175362166809),(1635,1121531562246471833),(1636,1121531562246463641),(1637,10330505466592283009044),(1638,136905708282057),(1639,138005421236425),(1640,136905708085401),(1643,1121531560635859097),(1644,175926222757913),(1645,12987016787981905764384),(1646,1445708812874547232),(1647,292751569643028488),(1648,1139514621720625180),(1651,175929444278313),(1652,136905708183753),(1653,9335011869184880951453),(1654,1121531561441042585),(1655,1121531561441239193),(1656,2398315440155648008200),(1657,136904701550793),(1658,238051851247657),(1659,102763306902751645016694813),(1660,1139511323186634780),(1661,1711493761006018629),(1662,66528037314601),(1663,1531270607986597908),(1664,3578961113415845879828),(1665,139104127590512),(1666,169328482099236),(1667,1531291499445788692),(1668,136904298799288),(1669,176475307655193),(1670,2398342472200047820825),(1671,12544348973407935283220),(1672,29319587364910404303454237),(1673,869295895300251801),(1674,869298094457921684),(1675,111225344864155832655814697),(1676,99135754568056224639950865),(1677,8301994210404001357972),(1678,10920940892388331905032),(1680,1112510068736827588),(1681,136903694753961),(1682,154484940881940),(1683,1955580069388444925960),(1684,153933775577095),(1685,154485746171936),(1686,2398292919958219440136),(1687,102816485318804),(1688,292764215905927200),(1689,292764215704551449),(1690,101166411554855),(1691,869298094323605652),(1693,1711436584387567645),(1694,544988886930464797),(1695,136904701575352),(1696,3394583760614417907732),(1697,1400637077976170504),(1699,1121499673456353428),(1700,175928370536473),(1701,140203907670214),(1702,3088753),(1703,69822882502625414641688729),(1704,66526963572761),(1705,66497856833785376866992273),(1706,210015244755038),(1709,1860086709849972795),(1710,188022193176598),(1711,1396172513025105961),(1712,2454379561056098031118407612694534),(1713,136905707937961),(1714,66526023950356),(1715,194068164771872),(1716,69827377963100),(1717,1720444884831576111),(1718,186923151433748),(1719,5172633493308537641615927313563680),(1720,3791295481418417005295087090829540971006623764),(1721,1878069770264944708),(1722,1697925785170124868),(1723,6896326306411387140988765131210772),(1724,436895896656298013),(1725,13208364209916567371849),(1726,175928370536477),(1727,2150158270771006118239079124484100),(1728,8892344075504718553248),(1729,2629753),(1730,66524815925289),(1731,1135039612617457708),(1732,66498742336053757865033852),(1733,1080995318115123391),(1734,1724931987959316505),(1735,3791507817615253956627998588333557120564887568),(1736,170436516528135),(1737,170982581739542),(1738,186923151433795),(1739,572010483352281110),(1740,1540401503171698713),(1741,2576170576490284032236265043787782),(1742,14094708658023879335974),(1743,594245072691046850945888796688),(1744,1720444884832051247),(1745,229256563884091),(1746,188022797279302),(1747,9334881263146218266772),(1748,8782476496976976179004525519249414),(1749,76776124706047714859458758),(1750,12987016787982039982112),(1751,71330534472372498725060624),(1754,386269332112014665571836854288),(1755,4686035998008270135321),(1756,119997251088368065889599494),(1757,2576145827663652890332513010057222),(1758,1121531561441304760),(1759,1582191373794627758048966672064521),(1760,517249969199395741771411336494911381028870),(1761,136904701305001),(1762,1540287702913064982),(1763,227057674960993),(1765,140204444418232),(1766,4685981958109330333737),(1767,1441205211434917905),(1770,314474552489265624405592317985),(1771,1950094376470749225),(1772,980563363679120083354257047618),(1773,1130524467044843668),(1774,1148554809278111897),(1775,1860056473280585831),(1776,9335025395927688126617),(1777,973114565064546966433114931204),(1778,118780098020886115820675078),(1779,136904701427878),(1780,12618036863913096044569),(1781,4686022487209388245024),(1782,188021186387990),(1783,38387896215203361088258056),(1784,69827377766485),(1785,106390084249006641368277017),(1786,1139548160450330797),(1787,972888033718738953),(1788,15973802119),(1789,2576175533690902563982567602036761),(1790,140204444491989),(1791,208915598762029),(1792,27649384480),(1793,170432557146137),(1795,10883930309550351187974),(1796,208915598770227),(1798,959366238379024541),(1799,619044377214654560521313239220),(1800,1148557008569860269),(1801,4612149939770501816361),(1802,9076883580983415718054),(1803,1148553160010981566),(1804,10330505473189352775685),(1805,84628386370172851560062996),(1806,6346364570626215518232),(1807,828761848849604756),(1808,1878069769794969629),(1811,101166882300039),(1812,990910679573217414),(1813,8486367059600433004593),(1814,7822284272946888998961),(1815,139104999669853),(1816,1139515171880214682),(1818,229263543017492),(1819,4612235504316674449433),(1821,16711614590),(1823,1711437685778685997),(1824,9408668240540568248489),(1825,1107986675685277831),(1826,1126035161404309682),(1828,1720563082667499590),(1829,208922578247805),(1830,12986944728737324965905),(1831,12986944727637813633041),(1832,196),(1833,12148170810),(1834,15369568341),(1835,15827815375333310930976),(1836,4685909890619016626201),(1837,563003285439946777),(1839,16712130686),(1840,208915598770259),(1841,84631744164045148257460246),(1843,1121532109049372820),(1845,7969822186296534376471),(1846,4501446951832281038873),(1847,99516339626008),(1848,99516339626068),(1849,17114816570),(1850,12148170806),(1851,16711876734),(1852,8744815141316914987162),(1853,136904298537113),(1854,631424986975923723333533032598),(1855,2029313002487754702856),(1857,1121520014622908569),(1858,563017029335097364),(1859,117110539198621),(1860,8080529691580627828893),(1861,103366643851412),(1862,103366240927802),(1863,119988322805688496067747846),(1864,1531274456545304595),(1865,9187509993982599512265),(1866,9335083946572678275229),(1867,534850549461091679044652662928),(1868,846779546632364180),(1869,1878069770264682516),(1870,76775645018635406199291944),(1871,139104999809212),(1872,136904701288617),(1873,136903761911961),(1874,1026930677478465641),(1875,14094321378694710378550),(1876,115461271246279345634754612),(1877,170427993727001),(1878,210015244755041),(1879,8855446054062535483441),(1880,8855247895676850700337),(1881,227057674985569),(1883,7971828801270250571536676159537156),(1884,846777897163399321),(1885,227052842434582),(1886,176475307679764),(1887,72543814273084859612110960),(1888,136904298930375),(1889,136904298897534),(1890,572025879401078832),(1891,2398342472200047796249),(1892,8449581680390435315910),(1893,17614096554156082120668578286408024070),(1894,144294678971646624732516993322805295824902),(1895,572025880273756189),(1896,1396172513025007638),(1897,11806353092075116109849),(1898,21476286529),(1899,1540300898059329606),(1900,1582191373190164848235603831078916),(1906,14124629646585805067005501169647878150),(1907,77078282130753756113256606),(1908,34156213156227836360917024),(1909,1711436586065584219),(1910,74355948497810652570828952),(1911,3579091724402445123609),(1913,34155733495842075348115488),(1914,1139540462862295213),(1915,9261242909487575277717),(1916,136903694672041),(1917,421963096293697819982762478461981328277508),(1918,1711436585461456925),(1919,1711436585461579853),(1920,12961311711839042777250506621497425924),(1921,1540287703718445129),(1922,1441214010481254465),(1923,46732935602201),(1924,1441214007527866385),(1925,1416262032392599726266633678595959356915908631),(1926,1071983718196240550),(1927,9076640358562769715350),(1928,139103053717532),(1930,8154280603887161753628),(1931,1139548157295591468),(1932,1067479014090604588),(1933,139104127590444),(1934,1085493419310841900),(1935,229263543361661),(1936,8486276949120951590949),(1937,139102516633757),(1938,9224480051020600803506),(1939,1148557007495995549),(1940,22064851788041319155441684),(1941,626473226154857059711641600200),(1942,1139548160047554717),(1943,279800141245680150874616569881),(1944,8892362091001128157228),(1945,11806425167262682292249),(1948,1139527815324213374),(1949,104465954168967),(1950,68010268698602295073677446),(1951,9408924976504311513222),(1952,1148553159004086455),(1953,12102005421855090458632),(1954,1148557008570163405),(1955,1148557008570065101),(1956,128657491853509),(1957,1148555909394112725),(1958,1013427027905683616),(1959,121510330073116),(1960,1080989268317249641),(1961,9408947465916823945366),(1963,1148553160681996466),(1964,3434420939639644749682442562602438121987555332),(1965,1148557009711120606),(1967,1139548709803696325),(1968,1121520014555685017),(1970,1148557009711120574),(1971,1441205213448609857),(1972,175929444278319),(1976,1040442027123482777),(1978,226505905414173),(1982,1703885825068828578299368362262532),(1984,4686035998008269864989),(1985,4685896368824883978281),(1986,572010483352559645),(1989,524937357297381212463298945064),(1991,572025877857280020),(1992,85770027933761),(1993,1531277205324603421),(1995,12986944728738600329247),(1997,175932330221633),(1998,11806690912078437818409),(1999,792338753787517688032287793193),(2000,86321931657300),(2001,207268411613249),(2002,572023680109649979),(2003,495232237406164080431351627817),(2004,1441187617906696224),(2005,4237577169921246848400250581401117624841248774),(2011,210019204194401),(2013,4203842934868591659733589998682049191606558752),(2014,139102986395805),(2017,22952001543),(2022,66526963572765),(2024,21103766337816784219808984883396100140)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1186035 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd6c5ca8b2710c9 0x1d4c54e8fa68ea7 0x1554332835b06de 0x65c27484e71026) (w 0x41c4678ba70002 0x19960cb80c10002 0x14a426b89fb1e15 0x35a43a9cc951586)) (q (w 0x159c43a88811ac2 0x269c4c189bd0d72 0x1f8607489bb116a 0x3eea42ac8550d71) (w 0x21960f0807f0322 0x1354386888590c2 0x112c523881b151e 0x2b6c64a8b411866))) (q (q (w 0x1a3436586d30daa 0x1ae403088751676 0x23b6153893b0ace 0x1a46476869114fd) (w 0xadc4cf48ed89d2 0x1f842b388ed133a 0x268a3f0c4e90952 0x26ac2f68fa51d0e)) (q (w 0x23b627384e91376 0x1b4c36a888505b9 0x3924632870d148e 0x3f0c5478ead1876) (w 0x32545a08c330896 0x1ae443a8b3b15b6 0x339c53c48858ace 0x45c4be8a6b15fa)))) (q (q (q (w 0x29fc756889f1586 0x1f84476888512bf 0x25723f0c4e90252 0x1f84476c95b0176) (w 0x65c27480010cca 0x375c4ca46659776 0x22040608107119e 0x139c51385ed0d7a)) (q (w 0x26cc0cb84e914c2 0x19944f489530002 0x273c43987d8820f 0x15bc4ba899508f6) (w 0x298c6aa81171bae 0x2b6c5a08ac3020e 0x17b435e88751102 0x254c4f48a61144e))) (q (q (w 0x199451c88d51366 0x4a40cb84e909ce 0x204a083c00101d2 0x7c17141978002) (w 0x41c7c8447b803a 0x2b0c41b885c8adf 0x220443f86d30daa 0x199665786b900c2)) (q (w 0xa822b7c56f142d 0x7d449947e195ee 0x247c49485670b4a 0x26ba42ecea309e2) (w 0x12bc1f3827f07a6 0x2af476b870d074e 0x1b5464a8b411586 0x20c441d88330da6))))) (q (q (q (q (w 0x159c24d85831bd6 0x269c4d889ab0a4e 0x2dc56348738312 0x20dc2b38b4492cf) (w 0x29424d0cd7d0fae 0x28942b385a503ea 0x13c442e88731342 0x41c000856f1d46)) (q (w 0x62456a895a8adf 0x2e5404e834090bb 0x2574439c6d717ae 0x126c2c583191bd6) (w 0x3e2c4a5893f0ace 0x149c0c4885d09e2 0x41c2b789511232 0x61c0bc85b68adf))) (q (q (w 0x160c63284b10026 0x278c2b3849b166a 0x248c29389a513ba 0x2af443a8b4115b6) (w 0x1ae443f883710ee 0x4e4f8800113ce 0x1d820bcc3190681 0x27844f3881707ce)) (q (w 0x1d8615d8b4c830f 0xe1c4f98a4b1382 0xc642b385270b16 0x27842b38187130e) (w 0x248c00984f11d46 0x42b7894513ce 0x3bdc2794013820e 0x265452d836b176a)))) (q (q (q (w 0x2b0c08b897503ee 0x1ae44408a051472 0x298c4f488d514c2 0x24bc5268a610412) (w 0x61e0098953020e 0x293405b87f1158d 0x297a104c9531366 0x2f32279cdcd0376)) (q (w 0x273c4ba811715ba 0x296a2b7c35506d6 0x1f9c0f2856f09e6 0x3a8c104899512a6) (w 0xac439542099366 0x2b6c56185b701f6 0x221c44880b5014a 0xa847c7818502ee))) (q (q (w 0x824531852f0fc2 0x293446a8a051472 0x24bc0c389531366 0x41c000801313d2) (w 0x1b5443282dc8027 0x30ec632870d0da6 0x2d044308a8f1c92 0x21d459d8adb192a)) (q (w 0x159c63185a5016b 0x229449589251252 0x3ee48f88531232 0x61626a8fbb0e19) (w 0x288451785670cc9 0x30cc0c2418793ee 0x1b4c36a8c951682 0x318c03088750d1a)))))) (q (q (q (q (q (w 0x62450b8567195e 0x12a407d8189030e 0x4c27484e7020e 0x93c6cd41858002) (w 0x2a3c1d38e4d087a 0x3254561883705ba 0x21d4440887f15b6 0x62403086b90d1e)) (q (w 0x25044ad894b0ace 0x6144a689471152 0x12a4083800101f6 0x2eec00984e909ce) (w 0x1dc2c34013940e 0x65c4218a1681f7 0x148c1434107974e 0x2cec0b088610a0a))) (q (q (w 0x1b4c43f8837192a 0x1c34232870b0daa 0x78435c88751682 0x2d0412e8c6505ba) (w 0x21d456d847b1866 0x3a40b0c5670d72 0x6160cb8a170002 0xa8c5258e8b1399)) (q (w 0x2fc1b6818514aa 0x5846584107820e 0x295405d8a5682c3 0x4074810702c2) (w 0xfac3b94107832e 0x1a3c1f7870d05ba 0x255c0238adb1682 0x159c0d0887500c2)))) (q (q (q (w 0x41c4a8895b0d72 0x3f3460e81970002 0x58675e83a2820f 0x29544ce8185816e) (w 0x2eec0838a16830f 0x68624f8d40820f 0x82605f831904ad 0x26d212bc3190d89)) (q (w 0x2264386449f9752 0x13ce6af86470f7e 0x28aa282cb6d12f1 0xf322b7c3eb0af6) (w 0xd6c0dd8bb909e6 0x1c321e6c001020e 0x11842328ed7165a 0x206c2658ed689e7))) (q (q (w 0xf361e685948997 0x7d22c5c0bf02f1 0x162c4c545b787d6 0xf360cb8107079a) (w 0x43605f83190219 0x162e3858cf5113d 0x19961b6836f12c1 0xb623dfcb6d1331)) (q (w 0x19943df80bf0632 0x1f1408b8ca51bae 0x1b5c385889f1586 0x4c1e68b95055e) (w 0x121e6c107032e 0x198c19983310132 0x2b6c1bc8c3108f6 0x190c3e781cb03a6))))) (q (q (q (q (w 0x229c6738bb31176 0x369a332c6d7054e 0xf323f3c0bf0632 0x227c6aa43cd8ace) (w 0x1c40bcdd70fe3 0x214e1f589169087 0x262a12bc257133d 0x2cc4385485d8412)) (q (w 0xa82430c6d7179a 0x14946aa889715de 0x12bc2378aa090cb 0x149424d88530b02) (w 0x20c45ca8209133e 0x9741f688611012 0x95a257c5b503ca 0x219412bca750d52))) (q (q (w 0x4c0008843095e 0x159c1e68197020e 0x160618c8e1e895f 0x25cc6eb8993017e) (w 0x3ab444f8ac3022e 0x41c1e684af14ae 0x34421e6cc1d032e 0x2f2c4dc827f18ca)) (q (w 0x2e544b186e306b2 0x7dc5f88b7f113e 0x269c45a8189016e 0x2e144c144af935a) (w 0x37c44de44af895e 0x12be0008013095e 0x12ba0b3c1670249 0x41c00089b10ace)))) (q (q (q (w 0x7ec69844af879a 0x6241538d110f3e 0x9745c287be8f3f 0x34fa3cfc79f1eea) (w 0x2db452847bf8632 0x1e7c6be87cf04ba 0x4c1e684af0ace 0x29c4654107820e)) (q (w 0x41e0838ba6879b 0x192c34686191b35 0x1c22257c70d0e16 0x21ca30ccdbb1b36) (w 0x149c0c48deb0d1a 0x32545a084ca8f3f 0x364c40f44cb95b6 0x41e0838bba9087))) (q (q (w 0x1322429c6a91b55 0x164c48f80c1141e 0x22d44d389ad137a 0x3d9c03048659376) (w 0x1b2c4408ac31ad2 0x30422948738d72 0x268c48f8f1506b6 0x1ae4440838b03ee)) (q (w 0x26ec45a89a7135a 0x21d21c5c6ef0952 0xe2a225cbcf0896 0x25f2229c00110aa) (w 0x229c22989370a22 0x114e000838b054e 0x1eb468281fd0085 0xe8c69888810fa2))))))) (q (q (q (q (q (q (w 0xe2c22981891bae 0x36144b140438002 0x22040fb891f0a22 0x22d44d389ad0d72) (w 0x1ae21c5c0011376 0x21541c544539102 0x10c5358013020e 0x255a021c013020e)) (q (w 0xf942e0863f0ba6 0x206c26a870d03b6 0x1a3456d8c951682 0x159c35c806110ea) (w 0x4021894112b6 0x21d43a988808087 0x12642b386b91ad2 0x26b44de88650b26))) (q (q (w 0x3a44dd88b5134e 0x10c47686910952 0x10e08380130002 0x1f821c5cd030b55) (w 0x3a2a1f2c1890a56 0x292c4d1851186aa 0x26ec35c88751682 0x44c180c30002)) (q (w 0x2d2348c043020e 0x26244c786b90ace 0x30c28840b59162 0x30c08b8a768a23) (w 0x2d0456185111f36 0x2d435c88751102 0x10c08380130896 0x1d5a021c0010d22)))) (q (q (q (w 0x18c4143885b08ea 0x10c50b40b590f2 0x9542e080b48087 0x2a3c26a870d0b0a) (w 0x32545a0883705ba 0x1a3436986d515b6 0x18443a887f0d1e 0x2e9a05ac5670d72)) (q (w 0x2ec4de40438086 0x23b44af88850177 0x962021c0010086 0x2d04753444b879e) (w 0x2f2c4dc44758f9e 0x112c31284388a23 0x1c042288259094a 0x3784371835b0aaa))) (q (q (w 0x112c4538bd08897 0x974282444b854e 0x229c7ce87cf0ace 0x59c1a24505854e) (w 0x31f42ca4167867e 0x12942848166868b 0x14261ac86e30d46 0x142426485151671)) (q (w 0x20ec3d68ac7013a 0x6246be8dd70fa2 0x112e2258505183a 0x2e546eb889f1495) (w 0x41c00981970896 0x30c0bc444b8086 0x159c43041799316 0x1f9c4c5450583ca))))) (q (q (q (q (w 0x246a12cc2590d46 0x292c7c2889f0472 0xc641b582d88473 0x8e47c2891d0186) (w 0x112c0bc8b9504b2 0x2e9c02181070026 0x12942f883dc82f3 0x13242678617136a)) (q (w 0x1bcc28a85290a32 0x2b0c5778ce70dea 0x159c44f88971f06 0x26b44de86cb1d5a) (w 0x37541d14239934e 0x109411042598742 0x964003411b8236 0x28643658c308443))) (q (q (w 0x2b1c0e98f7c884b 0x1094225c2a70586 0x11ec40f881b03ba 0x1f3c3e88adb0f5a) (w 0x3a411c82a70442 0x5e425480130002 0x88608380c10252 0x26b44de8593123d)) (q (w 0x24e211cc8b5134e 0x89212ccd7d04b2 0x357c212844b16da 0x11ec40f881b03ba) (w 0x1f3c3e88adb0f5a 0x12a400980e904b2 0x8e41538043020e 0x88600081790442)))) (q (q (q (w 0x22dc4c1831915e9 0x7944308b94844b 0x267c12b85670412 0x25843df89788473) (w 0x36c08d42598a0a 0x77433183310666 0x1dd43ce87c506f6 0x159c3a7889f10c2)) (q (w 0xabc458898f0446 0x27ec13e82590b02 0x21745ca8c930742 0x1b2c0608129022e) (w 0x408382250472 0x4c02181790442 0x46c75987ce8237 0x4c00082250472))) (q (q (w 0x8840bc81070086 0x8e67cf8e988237 0x3e140618319172a 0xe8a12cc99f1272) (w 0x2e543e286631cd6 0xc647568239113e 0x9646be891d0186 0x95c2b3825c8473)) (q (w 0x8e43e78b411d5a 0x4110811b044a 0x5e402181070026 0x6f406d811e8237) (w 0xb0c40f881b158e 0x22a44a3893f054e 0x33c0b9810c823f 0x8245ca86630746)))))) (q (q (q (q (q (w 0x2b0c59187c5023e 0x3a40948ead113e 0x10c08384a90026 0x46c4a0817912ba) (w 0xf9448c40138002 0x46c0bc895d0026 0x18fc5ee40139776 0xf9c248404383b6)) (q (w 0x41e3e387590bca 0xb0a009c013140d 0x3adc086c845039a 0x220459181b30172) (w 0x1c2a08dc877157a 0x46c291857f1b36 0x9ac13c87310e9e 0x21d45a083a10746))) (q (q (w 0x46e4408ac313f6 0xe8208fc35b0241 0x170453941219a6a 0x132c40d8ed70e1a) (w 0x159c56d8c951682 0x9e41358acc82f3 0x34141d080b9039a 0x6ce3d787cf158e)) (q (w 0x118c386417982f2 0x2ea42ca420988ca 0x61e0c481868443 0xdb4112c0bf1621) (w 0x31942e082dc8473 0x159c0238ed70e1a 0x21d45a08c9515b6 0x359c66d40478d72)))) (q (q (q (w 0x365408d8bd084af 0x2b6c23d8877157a 0x1ae443a8b410412 0x46c3648c3084b3) (w 0x11ec1538bd10dfe 0x21d45a0820915b6 0x65c12c85150d72 0xe9c03e85868237)) (q (w 0x88408d42598322 0x954257807e8237 0x3b5c386819107ce 0x159c05a8047151e) (w 0x82456d847b192a 0x11e35c88751682 0x31d203fc0a70341 0x68636b83a3049a))) (q (q (w 0x285a110c56b1f2d 0x29c0d9411b8236 0x1ebc3e78ac713f6 0x28545228178849b) (w 0x11c6ce417991ca 0x21d45a08adb0ace 0x46c4c540478d72 0x11c1e18b348237)) (q (w 0x9740bc897c84bb 0xa9c03f884301ba 0x36d41ad89c280ff 0x1b5c36982551b36) (w 0x11ec40d82090e1a 0x15fc56d8b4100c2 0x2b5443a817d0322 0x145c29185270d72))))) (q (q (q (q (w 0x1b5c6e3824c80c3 0x25f449b835b172a 0x1845228a1511ca 0x24da030c07f0a4e) (w 0xdbc1ac8431030e 0x46c0cb800100c2 0x26744c4804680c3 0x11e0cb800100c2)) (q (w 0x97429382391839 0x1860008013142e 0x11a03fcf851729 0x234c5dd819700c2) (w 0x6ec5b0873c808f 0x18d465d406192ee 0x13c419080610b2a 0x1f5c0c88e5680c3))) (q (q (w 0x15bc5388a87095e 0x206c76b870d0b82 0x2b6c64a8b411866 0x159c27982a71276) (w 0x284208dc84301ba 0x46c3e781b3150e 0xa9c49d81bb16c2 0x37406d856709e6)) (q (w 0x175c533411b9086 0x1c340ed863f0b82 0x32545a0881b1dae 0x6ca0bcc56715b6) (w 0x24ec08d81791412 0x36c2b384f3054e 0xc84030884301ba 0x682030cea309e2)))) (q (q (q (w 0x2c8c1bd8af90172 0x36c44f83c91586 0x210c52584f30ea2 0x262a08dc5670936) (w 0x30e4023406180c2 0x4c02380610026 0x1d9c4a44061832e 0x351a0bcc12909e2)) (q (w 0x159c3cf417d817e 0x1840be8c1d030f 0x18602380130642 0x46e153893b0235) (w 0x32540becb610f41 0x24ac492891b049a 0x46c5ca835b06b2 0x252208dc2a71276))) (q (q (w 0x22743e38ed707ce 0x24744c6835b0446 0x22743e3817c8323 0x6441b683550972) (w 0x30e419084f10236 0x1840cb8013008e 0xc840c3817880c3 0x1843638189030a)) (q (w 0x65c00980470642 0x275a023c8d31776 0xd6c1b78b951c5a 0x3ae44ce406193ce) (w 0x262a08dcb9d126e 0x11c07c417984c6 0x24401f404791a6 0x206c40f8d7d1a0a)))))))) (q (q (q (q (q (q (q (w 0x2b6c6198ac31646 0x1ae465f88751102 0x3a450b82a71276 0xfe0cb80470952) (w 0x26dc4dc88931355 0xfc2748c3881f3 0xfe4c580470026 0x5f60608315119d)) (q (w 0xd040be807f1839 0x11c0618013062a 0x2ec4dd407f807e 0x218456181208177) (w 0x9a43ae89d9113e 0x159c05a81891272 0x28644748a4714fe 0x21cc50b40b5862a))) (q (q (w 0x2d6a05ac0bb016a 0x30c18a80b516e2 0x4c000807f007e 0x64a000cbbb008e) (w 0x4503403f816e 0xb1402e803e8003 0x2b0c591837b0746 0x275c44f828304e2)) (q (w 0x26a201fc6d71486 0x11e323883f1682 0x5546258b31103d 0x206a03fc3a30702) (w 0x2d656d8b410b72 0x2d041a185bf1035 0x206a05dc2a715b6 0x168c0de86970f8a)))) (q (q (q (w 0x29c28e852d1002 0x2b1c03f82a10022 0x1ebc3e788871a0a 0x1b2c15383ad0176) (w 0x486133821880ff 0x2ec40f84d11aa9 0x2ee3658adb1682 0x32ca0bec7e307d1)) (q (w 0x5444ed40018002 0x6165618b230752 0x206c03c824f1e01 0x1d2a0c3c3a10746) (w 0x2440c34191806e 0xe820c3c011103e 0x2fc70f41979d96 0x65e4fd81968343))) (q (q (w 0xf0c5008cc311fd 0x159438541b3878e 0x45f542198daa 0x15ac32784d2849b) (w 0x1cbc369870b0e12 0x86610c8537104a 0x97634686d31aed 0x9a63e78b4118c9)) (q (w 0x161a1c0c56b1b75 0x371a1d6c52308e6 0xe8c68087cf0d1e 0x281c126818f0162) (w 0x21ec7478c9687cb 0x2aac3e98a86884b 0xf9446944318ab6 0x10f410c858287cb))))) (q (q (q (q (w 0x1f5c41b87cf1682 0x10f606c88428433 0x3a6c162851d1afd 0xb407b444b8f5a) (w 0x17cc28e87f288e7 0xa840bd874f088a 0xe8c6498c7918e6 0x2d043e9888d0e12)) (q (w 0x124636587af1556 0x31cc28e852d1fa1 0x2d045778e9b0e12 0x12be36587cf0fa2) (w 0x2eea265cdff1d99 0xe0438543e587ca 0x18cc38043818e12 0x13ce70e83a089a3))) (q (q (w 0x141615c830105a5 0x14261b68e6f1a8d 0x260229bc3e51315 0x3524126456f9676) (w 0x1cdc3698da08b03 0x11fc40388050fe6 0x16042b787d288ff 0x16066b582848adf)) (q (w 0xfee1fd838108fd 0x11fe15c82fd1805 0xb4a2c9c8350dfd 0x8122dcc2b905fa) (w 0x3844b445bf8d02 0x1446288896281c3 0x17c649e8bcb12b1 0x2ae2327c5110b7e)))) (q (q (q (w 0xf0c1fd46918576 0x3dc25b8d0719fe 0x193a1fdcd290412 0x1866104874f0c32) (w 0x17c15d8ab907f5 0x212c2f7470d8b0e 0x81c0f281dd1bca 0xc5c2f881dd841a)) (q (w 0x141416980e10a22 0x11f403b80f7013a 0x8842c3870d1c9e 0x1db43cb88371a52) (w 0x1f4c3eb8b41157a 0x63c1d387cf0fa2 0x81e15d86e30d66 0x17be4a0827f0a21))) (q (q (w 0x7400d801f1cfd 0x2af43b683fa803b 0x1f3c3e887d31682 0xea1fdc58700be) (w 0x1d3c1e987470b7e 0x159412886190e62 0x17c60068deb0e12 0x18660c783fb1a91)) (q (w 0x12dc68383c30be1 0x1d0455e820901ee 0x20ec4198adb1682 0x63c2f786191062) (w 0xaec3718a1f185a 0x341a2f7c2070d22 0x37ac41985f1957a 0x2382110c56b0442)))))) (q (q (q (q (q (w 0x98c5e588a904fe 0x3da131c6e3115a 0x1d44834427884e 0x88413185ef00fa) (w 0x1f60c782070d22 0x15941d68d950701 0x23ea103c6d71bd6 0x1d3c32780030846)) (q (w 0x14441578bcd04aa 0x1345d340038dae 0xc35080e11026 0x2841038d470a0a) (w 0xfec04e80ab015e 0x1db441b87091a52 0x2b6c1bc8b41157a 0x1f3c3e887d30fae))) (q (q (w 0x37ac2b5856508c6 0x2f2c50840038dae 0xc6a4420792d2 0xe0c7807d172a) (w 0xa0c23e8cdd074d 0x81c35080e080fb 0x20dc727881303ba 0xe9c3e987d70f2e)) (q (w 0x351c5d3803304fa 0x164359809d0a0a 0x3da02cc18f00fa 0x1f5c3b6883701f6) (w 0x109c12c407d8fa6 0xc02c807d18de 0x14544624003831e 0x14dc2b78003013a)))) (q (q (q (w 0x14542c94059849a 0x3ee13f8ba681c3 0x1c245e386431b1d 0x2af43b68209184e) (w 0x1f3c3e887d31682 0x21620eec6d71a92 0x9541d284d30ef2 0x2f3410487090e16)) (q (w 0x1f3c56d83791682 0x7406a80d11a92 0xf0440982af178a 0x38436b81dd143e) (w 0x148c293818f00b2 0x14dc2b780030a2e 0x9f4695401d849a 0x2b8202cc18f1106))) (q (q (w 0x1645d38e2f0d32 0x145400e88c5013a 0x15bc12685370006 0x760648e8a8007) (w 0x8142df868f17bd 0x8841fd40c98412 0x3863eb8837031e 0x1b8c13983a71c5e)) (q (w 0x30b45d38059031e 0x77615d8e8b013a 0x2e54102c18f1625 0x3820eec1dd040f) (w 0xa03ecd7d00fa 0x15bc126853703ba 0x2ac0c7807c8007 0x2d0425c407d8a4e))))) (q (q (q (q (w 0xd540c783a30f9e 0x88603e81dd86da 0x281c29b824d0006 0x9666b88d068007) (w 0x1342131c1e11b7d 0x1b2c0a943818aae 0x46f88914874b 0x2bc23943ad8006)) (q (w 0x9f413680c88783 0x9f65968c648193 0xfee2b38e590b12 0xeb2211c85f17a1) (w 0x1c141ce84a9074a 0xe742548003000e 0x32dc2d940038e0a 0x1f449c43a58c56))) (q (q (w 0x1d84168891506a6 0xe7438280010576 0x1c1412643ad9be2 0x4fc0db424d873a) (w 0x1640708515001e 0x287c5b9809d1a92 0xe7438280010952 0x38bc2c1400f9be2)) (q (w 0x27454f881280b3 0xeb4126800f05b2 0x7f40e4813081c3 0x2f344bf833301a2) (w 0x3241b482af0cc6 0x1b5c50c8939137a 0x1f4c3cb837915b6 0x35243e78b41184e)))) (q (q (q (w 0x34a41e0805f03ba 0x1f4c3eb876d106e 0x1f400780e11a92 0x37c4001824d031e) (w 0x23c2001c3ad172a 0x245447985091f0a 0x3c1108006801f 0xc1ce87050002)) (q (w 0x3e6f883ad172a 0x1a7402fcae1174d 0xe001800f05a2 0xc18083fb1025) (w 0x9346a88a17049a 0x3e06882948007 0x1c141ce84a90a6d 0x1d3a001ca070006))) (q (q (w 0x147437a407d8316 0x38624d8f028193 0x4c61e283c90b85 0x2e5a08dc3690235) (w 0x2c6a0dbc96b0492 0x29ca0e4c52f0496 0x21440541dd9ec2 0xbc40b585d104ca)) (q (w 0x77435881f10e2a 0x126c0e440858572 0x7262a586fa82d7 0xfa0eecc0707c5) (w 0x2bc458d403f8552 0xd2c65581d883fb 0x2bbc306844a8443 0x62c01a8d2c8497))))))) (q (q (q (q (q (q (w 0x9963b880f0849b 0x2c442483d50495 0x1f62168cb1d0a5a 0xbc664983a302ae) (w 0x204a1d6c155030d 0x109e3d983fb9b9a 0x2b6c225c0d91da1 0x32a23ec7cf08e7)) (q (w 0x221c56d8ed101d6 0x12e628e849d0dea 0x1c2444f87c50895 0x1bd42968b770be6) (w 0x12e4239888718e6 0x324c1d18c7902f6 0x3d62225c6cb08fa 0x12bc1d18c9318f2))) (q (q (w 0x21ec64b82ab03a6 0x1bd2239c491068e 0x2c8c5778ac70956 0x1fc4b5889f112e) (w 0x12be00a88448923 0xea43e8888b0495 0x87c155887a8497 0x22442d086011646)) (q (w 0x9ec6e087f3110e 0x21b4141874f0f3a 0x1bc428e827102f6 0x12e62ae887a843f) (w 0x9fc1d08b5118d1 0x16ac2ca44d18c8e 0x1f445778c730c16 0x14265d3827f0742)))) (q (q (q (w 0x15ea288c8171359 0xc044c545179d82 0x14de23d88b48a47 0x7aa2aec8911c95) (w 0x159619881c5838a 0x35522b5c66d0741 0x22445a08ac305e2 0x14245dc456f910e)) (q (w 0x16ac4fe85d08a13 0x142628480068bdf 0x23da11bc17b046d 0x18063558acf1992) (w 0x260c30cc4ef1709 0x55c0c9462b91f2 0x193e66685b68c87 0x29441f85a30b8d))) (q (q (w 0x3a1444383d507a6 0x2961f38b1b02d6 0x2b6c41f8a930b8d 0x15b405282f10f9e) (w 0x7942f283e70b4a 0x243c45089051206 0x11436580030afa 0xfb4567862b0c32)) (q (w 0x296284898b0006 0x29435486010c9d 0x99458d40a58006 0x112a0b5c1810156) (w 0x28844d589f7118e 0x28a43e689b484cb 0x249422545a594ce 0x112e48f88a51256))))) (q (q (q (q (w 0x16960528b0b0b49 0x224420f860b18e5 0xda41d246198fee 0x45c1d0896304ce) (w 0xe43e686191586 0x38dc254844b04ca 0x5a2132c6cb0936 0x32541718a8d03c2)) (q (w 0x1f3c30a860f15b6 0x9cc08b8ec5049a 0x26dc06c8afd12f2 0x99446e8a0d1456) (w 0x26343e68982849b 0x1694585824d1332 0xed2126c0a50a12 0xe8c13381730c7a))) (q (q (w 0x99624584eb0742 0x11627584690089 0x3a40018509049a 0x2b3c32740a5814a) (w 0x2944c586a90006 0x1aac66440a5974e 0x229c6ff8792849b 0x9345f543a5868e)) (q (w 0x3844db444b8006 0x2b0c6eb87c705e2 0x17cc384889f113a 0x14b428e83a50c2e) (w 0x15f42b78c730542 0xe9658286cb0006 0xe9445a8c4911b9 0x11942318a0a874b)))) (q (q (q (w 0x375c34b446588c2 0xe941e489a7054e 0x1b2c24d84650cce 0x28aa1d2c44b0b6e) (w 0x9344d58c4905d6 0xe944818a2113ee 0x1442175c00307d6 0xbac28443a588c6)) (q (w 0x236423942eb814a 0x1862225c0b114ce 0x11cc01c8bd30e82 0x25e2239c0b10cce) (w 0x112c239834715fa 0x1192225c0b10cce 0x179419544658936 0x112a239c039141a))) (q (q (w 0xb0423986cb08ca 0x324c25c82368897 0x11ce5618b230746 0x2c4514834715fd) (w 0x211411b444b8896 0x324c43d8bd307aa 0x2c8c3a088490746 0x1c2444f88971586)) (q (w 0x1b2c1f585cf0c7e 0x144622586a90162 0x10042b081731389 0x1dac3f781711996) (w 0xf0c0d988491012 0x3a425483c5078e 0x144401c86a90162 0xc58e851508ca)))))) (q (q (q (q (q (w 0x2f020b8c44b0d96 0x11cc408889119f6 0x28844fb88c71452 0x142417580b102e2) (w 0xdfc1da40a5814a 0x103c20b810507c6 0x5c624584eb1a12 0x19fc1da825b0f01)) (q (w 0xa8430585150d12 0x5c212dc48b18e6 0x2b0c132417188d2 0xed42ce88910a0e) (w 0x105c011810504b6 0x13ac684804508d2 0x142405281058916 0x2960038ba70006))) (q (q (w 0x29d212dc1cf1b0d 0x180400142658f9a 0x260c6e6899885d7 0x300418c837f9336) (w 0xf8e2a78fbc8787 0xf0c3548b8f1315 0xbae175800317d6 0x244447c8dcd121d)) (q (w 0x6946a98e968787 0x2dc498854f06de 0x207c56380cf013a 0x1f444bb8adb0f5a) (w 0xa9c1d088a70f9e 0x934277827f136a 0x2db220bc90d14d2 0xd1c4b1444b8a2e)))) (q (q (q (w 0xf8c48f80b70ca6 0x22d44db803f172a 0xd1e001857d135a 0x2e5436b86650e11) (w 0x229c44f89790ca6 0xd1c1538dcd1bae 0x11ce1b78702868f 0x25ec49a85098a9e)) (q (w 0x2b1c58680b71182 0xa9c6af87bd0f5a 0xd1e1a389b914e2 0x105c2258beb049a) (w 0xc052870505d6 0x105e55d859485d7 0x3362175c2eb014a 0x3142288c34b1956))) (q (q (w 0x145e1aa82bb07c6 0x15be49a87631265 0xdb41aa8b950a22 0x340c1108c1c8b3b) (w 0x169637183e30dfa 0x340c13f89d70f65 0x14442b7854f0e06 0x112c2ce85a5172a)) (q (w 0x2b3c4d545118e0a 0x14445158a2d1b9a 0x14463828abb0896 0xc05285951316) (w 0x5cc5fb459d85d6 0x3ef41b785931b12 0x88458c89310a9e 0x1bbc2548a69167e))))) (q (q (q (q (w 0x7644bd459381d2 0x33c43b681cf0fa6 0x246a2d2c0390696 0x194c2d289351e5e) (w 0x153c6c445a587c6 0x349c0b981810ade 0x112c2d28b950552 0x1bbc38284a90b26)) (q (w 0x105c01c80b101d2 0xbac00180a50b3a 0xd544cb42eb95b2 0x181415d8166882f) (w 0x1d8c4bc41678c76 0x37344da459392f6 0x29a4533824d0b3b 0x2dc02445a5921a))) (q (q (w 0x2db42d24049839e 0x169600182eb09d6 0x12a42d281710089 0x5c600182eb09d6) (w 0xf0c18c834706fd 0x342455d86ab0006 0x13ac5b68171199a 0x5c6052800305d6)) (q (w 0xf8c20b801d1315 0x299c3b18a68803b 0xc2758b6d068f 0x114254801d172a) (w 0xc175817101d2 0x1344533401d814a 0x2db4074804514d2 0x740b882eb09d6)))) (q (q (q (w 0x109c681401d8006 0x1d8c4db437f8dfa 0x6041398d0d1372 0xdb45ca856f0b26) (w 0xc8c5d4837f06aa 0x33346678d090d56 0x5c40748045003a 0xe7417584eb16da)) (q (w 0x765d38003014a 0x21ea052cebd150d 0x5ec03e4171854e 0xbae2758ef880fb) (w 0xa7c3de8abd04b9 0xa9c05880d917c2 0xe8410f83a284bb 0x225c5618aef1d36))) (q (q (w 0x1b2c323896b113e 0x974485421f8162 0x32042ad425d854e 0x87e365821f12d6) (w 0x1c240ed863f0bad 0xa7e56d8b4105c6 0xc00e8e7b17d5 0xf0e3318b9486ff)) (q (w 0x77220bc36d183d 0x122c666840f0d32 0x13ac5b641dd89d6 0x134678389b6881f) (w 0x15be1f78e550b29 0x164e44b8abd1781 0x3642c98df701e5 0x130a2c9c89f0e82))))))))) (q (q (q (q (q (q (q (q (w 0x262c261c3171a12 0x742ca80030b4b 0x26e474189108baf 0x4c423283ac8c03) (w 0x2b1c682881f08f6 0x2c8c3e287590746 0x25ac44f889b1586 0x1fa098c6470d96)) (q (w 0x269c10f407f8936 0x11964de89ad116a 0x1b2c4b58c81158d 0xbac74189028c0b) (w 0x2b0c09083a08c33 0x26f4365896b113e 0x48630c88f91356 0x221c1d0867318e5))) (q (q (w 0x1b2c09880b50f9e 0x742eb8121000e 0x1fc30040b58006 0x23845208a1114f6) (w 0x7e4001857d016a 0x2d62b785d7003a 0x241447c86cb0921 0x244448a88a111fe)) (q (w 0x15f405a83210616 0x175c00e81f90006 0x231c4fb821e816b 0x25aa090ca311442) (w 0x1194302859304ba 0x15f409084eb1df2 0x4862da83ed0162 0x13ac77c8f071371)))) (q (q (q (w 0x740018121145a 0x2d605a856f0bae 0x23c447a89090149 0xfc5ca83e30ca6) (w 0x2444450890511f2 0x1f42052c57d0952 0x247c0c083a91c6a 0x10c413d8b9507c6)) (q (w 0x29405889b912c6 0x2ea42eb87291cf6 0xc00e8595016a 0x1ca473d80a51e0e) (w 0x742ca8003016a 0x1fc47c40a58bae 0x245445088ff120a 0x330a03fc0030afa))) (q (q (w 0x182c1e88c7318ba 0x26f424d85ab0b5e 0x1654394807f016b 0x7e42eb80031cf6) (w 0x1ca403f8f07003a 0xc00e81f91cf6 0x16540528abb0bae 0x296225890e80ff)) (q (w 0x486261844b1331 0x294090844b09a1 0xc3828e7b0e52 0x29603f801d0b2a) (w 0xa7c090c8871c95 0x1b2c06c8b6d1d82 0x1fc4cf89991306 0x742ca84c30e52))))) (q (q (q (q (w 0x1342098c37f0006 0xdfc00e872900fe 0x206c05a407f8262 0x16bc1e888490f7a) (w 0x2db476085d503b6 0x1ca4098807f0d52 0xdfc001801d0b2a 0x762ca80a51576)) (q (w 0xbc4385407f942e 0x21d44408b411586 0x1c2433486b6814b 0x1f3c3e98b411676) (w 0x4c63468258816b 0x1c24385864b03d9 0x1b4c36a8130843f 0x1c141ce808484b3))) (q (q (w 0x2672042c3150006 0x2a8a08dc9370236 0x1adc4408ac30ad6 0x1adc43a8b410e12) (w 0x9ec64f8e3e84bb 0x976365825c853f 0xbc6384866f0741 0x221c4488b411586)) (q (w 0x1bcc05a8f0486ff 0x3c2205ac25d06fe 0x18fc121425d8316 0x1b2c05a807e86ff) (w 0x341205ac0071772 0x207c1d18ac7075a 0x220456d8ac31646 0x2ac07843ad90ea)))) (q (q (q (w 0x1a0416f44318302 0x3da403e80eb0897 0x60456a44658746 0x1c2c62c821e8923) (w 0x2cc25782c4843f 0x15ae5a7898a8167 0x1ee2f481f700f5 0x22a413f85e90415)) (q (w 0xb1200dc01b003e 0x29e053801f855a 0x246a2b7c5e9174d 0x2f422c9c93118fa) (w 0x153c60e45d7868a 0x256c024899c8c03 0xe843e98b3b0d6e 0x1ea024c01d04f6))) (q (q (w 0x25844b78969115a 0xd64024897d127a 0x12203dc01d06aa 0x145425a4049969e) (w 0x255434a84b598fa 0x3ac405b80b3058a 0x251c49e8a1b169e 0xe8c00d827f04e2)) (q (w 0x1e6c55e82090742 0x21dc5a08ac31646 0x285c35b88751102 0x1ec371801d0092) (w 0x90c7154049816a 0x3dc42038a2880f7 0x2ce5048a670166 0x2c05980150969)))))) (q (q (q (q (q (w 0x18c50d878b03ae 0x9c4141827b03f2 0x2b0c1d181770742 0xb1415586950596) (w 0xd643f28b23016e 0x1c2431f867100f6 0x2dc162868f12d6 0x1eec10483a10ad6)) (q (w 0x2d045618b23157a 0x220443b887f192a 0xe7450b86b710ea 0x2fac02486e3003a) (w 0x9ec1764049816a 0x17a44aa8cb900c7 0x13ca03dc01d142e 0x1ae44408ba91586))) (q (q (w 0x2ce00e8913121a 0xc247158d4f12d9 0x353c7a8424384ce 0x29f225ac3091512) (w 0x389c12184b50c6a 0x179c2ed830904ce 0x285c03182ed09e7 0x741ce807b0166)) (q (w 0x2552024c049016a 0x24f42a7835b18fa 0xe8413f827b1232 0x1adc4408ac30dc6) (w 0x18e001801d142e 0xd1203dccf91315 0x2ce3718c1d0a9e 0x18e02480630169)))) (q (q (q (w 0x3a921a2cec108d1 0xc44689456b87de 0x1866356865c8c0b 0x30d211fc6ad047d) (w 0x1abc7a9462b8d5e 0x192e3538f648c7b 0x262a327c547140d 0xd9470840bf817e)) (q (w 0x19962a18e948cbb 0x1d92334c6af1e81 0x8449340418082 0x13e0fc804e8043) (w 0x37ea12cc6cb04b1 0x1b74612466d9e0e 0x19ce2978cf68ce3 0x190a265c26b0995))) (q (q (w 0x190e1d183a100f2 0x19fe17f82b91805 0x24f433f866b1d61 0x199c13f827b1286) (w 0x1c2433786b68cff 0x1eb436b8b4110ee 0x9fc33f89430f5e 0x1fc1768667016a)) (q (w 0x19fe3338beb0092 0x1ebc35881f10ef9 0x2dc01f82c514e6 0x1b5c23f899d0552) (w 0x2e544728a4512fa 0x19fc001857d003a 0x2d402483a104f6 0xdfc754403f8cce))))) (q (q (q (q (w 0x11fc4c286d70e12 0x9ec33380b517a2 0x7c635b88751682 0x2c8c0f880b7162d) (w 0x90a0f8c6b71102 0x176c2f384b51752 0x9ec01f81f10487 0x1241ce83a104ce)) (q (w 0x2fac33f8667016a 0x214335899c807f 0x2cec35c8b951486 0x1f443e98b410f5a) (w 0x12433f803f0f9e 0xfe5f58667003a 0x74031856f142d 0x56c3d240498cce))) (q (q (w 0xccc38580a700c7 0x74c1bc8b410f5a 0xaa43e787d10396 0x2d1c4ce8ce70816) (w 0x285452289370dae 0x745ca895b11ca 0xc2be8667016a 0x216024803f17d6)) (q (w 0x2fac333807b0169 0x142c02e407b807e 0x1b5c154870b03a7 0x250c0f8c1930c86) (w 0xa0c138894d1152 0x1ec1d083a319ce 0x12401f80030afa 0x246a024c0851b06)))) (q (q (q (w 0x31b203dc35b06b2 0x216321819302aa 0x9c414183a3115a 0x2d0410480b30742) (w 0x13cc35b8875192a 0x285c2be839d0742 0xc00e8beb0092 0x2d401f8a8700f6)) (q (w 0x7450b8d830cce 0x2ce08d897c80f7 0x46e36b86430e15 0x2f4423f89851162) (w 0xe8413d82710412 0x2d1c5d584b486ff 0x226459d8c1d0d6e 0x99c13d80b306fe))) (q (q (w 0x199c05a801d0742 0xfc5f580030afa 0x7c2059c07b0092 0xe8c5ca88e5148a) (w 0x2594456811a83e3 0x46c490437f8412 0x21208dc209114a 0xc2be83a31172)) (q (w 0x45419940858412 0x1b5c154811595f2 0x46c2a7836f010a 0x32545a08b2306fe) (w 0x1adc43a888106f2 0xe8c0b98a87016a 0xe84141827103e2 0x15f401f807b0166))))))) (q (q (q (q (q (q (w 0x90c00e86670006 0x99c141827103e2 0x2d400e839d0742 0x12401f80030afa) (w 0x2cc543807b17d6 0x2d1c4ce40498cce 0x2d400e86b9126e 0x6fc03140858cce)) (q (w 0x1c2c19883330172 0x1b5c1548af918ea 0x745ca88e5142a 0x2cec35c8063814e) (w 0x2d043d68b3b010a 0x1f3c3e887d306f2 0x2fac01f807b0092 0x12618a8422807f))) (q (q (w 0x12403dcc4312c1 0x199c05a827b01f6 0x29aa024c3a117d6 0x2d400e897d1752) (w 0x127c4b140858cce 0x1adc4408b23158e 0x2dc01f8667016a 0x1c243478cbe8167)) (q (w 0xa8c05b80b30cde 0x12454383a1010a 0x2cec35c807e8093 0x204a024c0490fa6) (w 0x33f403f4085807e 0x1b5c2b28bcc8167 0x1e3c52180fb855e 0x2d0423d82091436)))) (q (q (q (w 0x1fc0958adb06f2 0x3da45ca80b3010a 0x1fc6c180490746 0x312c34782de8093) (w 0x12460e411b82aa 0x7c629a8d948257 0x153c1ad8a870bad 0x199c05a86e30256)) (q (w 0x7450b8d830006 0x64c0e9837e8257 0xa0c13882af0dae 0x25bc4b288ad12c6) (w 0x74e1b783a10746 0x2a1c47a8ba91219 0x2e9a121c667016a 0xeb44b042a38166))) (q (q (w 0x82456d847b12d2 0x310c1b7c8751682 0x90c15182250d6e 0x2a1c50b808503a6) (w 0x15f401f8049183a 0x4ac05a801d0006 0x30c41d6437f8cce 0x2d04104847b0d92)) (q (w 0x102e43a8adb054e 0xe8c141811b0325 0x82456d847b0742 0x1adc43a811b9682) (w 0x742be8049142e 0x27420c9c003010a 0x102c63e8193178e 0x21d45a0836f06fe))))) (q (q (q (q (w 0x21450b854f0d6e 0x74c12182a3044a 0x1240958c1d150e 0x74001857d007e) (w 0xbc20c9c667016a 0xdec08a42f18dae 0x3da408d889f0f5e 0xa9c5ca86d705e2)) (q (w 0x214112819300f6 0x74c12181a50546 0x2d460e854f150e 0xfc001857d0cce) (w 0x267201fc12b0092 0x24dc4ad823900c6 0x2cec35c801d1226 0x1f4c1bc8b410f5a))) (q (q (w 0x4ac01f87cf0fa2 0x199c05a80490166 0x12633380b4807f 0x2b6c5a0877b17c1) (w 0x1ee5bc843080c7 0x3a4254812918a1 0x1241aa82bb007e 0x1bbc12c821e810b)) (q (w 0x1d04001857d0092 0x2d041048877157a 0x2204561825d10ea 0x2f4c654803f0d72) (w 0x21dc55e88810e82 0x2ae4059c03f0d72 0x12415d8355010a 0x124401f408580fe)))) (q (q (q (w 0x2a1c67040b580fe 0x46e2dc8812822b 0x4ae4e186d71ab5 0x82456d84650235) (w 0x16e409580af1682 0x2744408ac3022a 0x12415180b50166 0xfc35c8875010a)) (q (w 0x4542dc853700fe 0x2d415180b3013a 0x21d44408adb1586 0x126024807f0d72) (w 0x6040ec828f0751 0x2d600e899c810b 0x2ca024c0491315 0x124058807f0922))) (q (q (w 0x1e5442d403f807e 0x9542fe80fb0c62 0x2d045e68c670e12 0x1261578adb06f2) (w 0xcd2059cf1f10ed 0x11141c240fb818a 0x46e2708b86822b 0x4ae1f385dd0b91)) (q (w 0x306a03fc07f11a5 0x2fac03f80c316e2 0x2fac382839d0026 0x22ac57a401383f2) (w 0x64c73386c48327 0x1fc00980c309d2 0x2faa009ca1717d6 0x4e0098a170632)))))) (q (q (q (q (q (w 0x20c9c8711565 0x1a645a941d389de 0xe2448f421f8d36 0x1b2c28a85490dea) (w 0x89645a89a7074a 0x64211cce7b0001 0x87c36141918062 0x64a10fc5471a12)) (q (w 0x2c3456388c1013a 0x31ea0c9c2a70a8e 0x3b12121c6bf0d32 0xf742634255955a) (w 0x1a7c37586ed0547 0x247c0fb87f085e3 0x158440b89a7116a 0xe9426480ff0b32))) (q (q (w 0x1afc3f5869b0d8e 0xcd6382839d0002 0x89405dc0bb0241 0x40e98aed066a) (w 0x16544c58705073a 0x8960098beb00fe 0x89457680bb1281 0x2fac03f85951316)) (q (w 0x96c16140bb8026 0x37343de8a7b0f5a 0x2bb44de82a71abe 0x16544c580bb12ba) (w 0x2ee0098beb00fe 0x151c666869b1d25 0x1ef43d68192844b 0x2e9c1fd89b91abe)))) (q (q (q (w 0x2ec2a38aed0486 0x1c141ce800103a6 0x2fac03f85951316 0x9fc12a40bb8026) (w 0x1aa41f582f68327 0x2ec4382819314ea 0xfac5c98c7284b7 0x1b2c6eb88891122)) (q (w 0x29c453d89b90d52 0x16c212dc98b04b6 0x25e431a8ab31ebe 0x3740c8820d039e) (w 0x1e5c40d881f01b6 0x17ac3e787d315b6 0x29c4515827f0742 0x2db451f8a0d136e))) (q (q (w 0x40e9825b044a 0x6461ce898b0e0a 0x7842f98531050d 0x206c3848c730dea) (w 0x15b456d8b411122 0x1b2c40b81211bae 0x90e2a38242841b 0x26dc499820d14ea)) (q (w 0x1afc5b687eb141a 0x40e981910cce 0x6461ce898b0e0a 0x2bb40c88b6d12ad) (w 0x4c5f581d30176 0x165403f839d0e0a 0x1c141ce8beb0472 0x18bc2844013942e))))) (q (q (q (q (w 0x2ee37187e880ff 0x2b6c031877305c5 0x3646f7419181b2 0x83600e899283a7) (w 0x8e61228845189d 0x135212dc01d11a5 0x1b12143c4fd0942 0xbde35584e10a46)) (q (w 0x2db219ac5671b6d 0x3646cb436f89c2 0xe164c1899506ff 0x38a21c4c36f12ad) (w 0xfee1e783a58a92 0x364c77781ff05c5 0x37b45f041d383a6 0x102e18b8d3e83ff))) (q (q (w 0x6040548c0f0745 0x119635586be8847 0xfec498447f89c2 0x127e33689b287f7) (w 0x58225ac72912a5 0x294a0b0c1810152 0x36e226ac01d0326 0x13ce122823d013e)) (q (w 0x1652284cf1f0fa1 0xbde17b850b912a 0x26e2291c1811c01 0x109c5168a710f9a) (w 0xbc43524427974e 0x34bc2d784bd098a 0xfac2e742f18576 0x1f3c5a087090c7e)))) (q (q (q (w 0x64c4bd82730742 0x138435482f10d96 0x24f414f8958897b 0x109c35482f1097a) (w 0x1f2c557429f89c2 0xf9c0c083a90fa6 0x26dc48f80390bca 0x11f41d042f19356)) (q (w 0x604696442784e6 0x28ac49980d90072 0xbc613982f1084e 0x25e44b187cd12d9) (w 0x32540ff42f185e2 0xe8c3e781ff95b6 0x246406c83e70302 0xbc44a589571282))) (q (q (w 0x1afc34d8afd16d2 0xa7e270829f06de 0xa7c213c3230d8d 0xbdc27080e9073a) (w 0xa7e28585950026 0xbde10581db0bdd 0x28b223ec47f0a15 0xbc225ec9b90f9a)) (q (w 0x1afc34d8afd16d2 0x1d8c25e42f189c2 0x12f40c98a70897b 0x17ac17b42f185e2) (w 0xbde13f86a90072 0x2462178c36f05e1 0x2f845b48adb0a46 0xabc27086bf0d36)))))))) (q (q (q (q (q (q (w 0x11f421382f11282 0x3a41ce829f172a 0x142c27085950026 0x7fe06c81fe853f) (w 0xa7e2ca85a5053d 0xbc62ee85df1295 0xbc44ab85eb1455 0xe7423f842688fb)) (q (w 0x142c270801301d2 0x45223fc29f0582 0x2fd40ad8503013e 0xccc6aa8af918e6) (w 0xde45a087ad15de 0xaa436587cf0fa2 0x6040548bf0897b 0x60428483a2898b))) (q (q (w 0x2494495866c8a13 0x1a6c1d24523923e 0x138477c88b70d7e 0xa9c3a18120874b) (w 0x15f42848523074a 0xa7c00984e11df2 0x4862ca850b08fe 0x289c4d987cd14b9)) (q (w 0x1f3c61884bc853f 0xe9626282a90d96 0x4c0908335140d 0x20142404121800e) (w 0x48450b447f8e6e 0x12063d684f28243 0x127628e849d0195 0x12f630a860f1005)))) (q (q (q (w 0x332c1e080a11549 0x131622285328143 0x142663982a11bfe 0x1332291c2b91c19) (w 0x2a9425e45358aa6 0x2a470d4537839a 0x1f4c498876d14b6 0x159613f8ae30752)) (q (w 0x25d22b7c7291361 0x2dac79545a58e7a 0x2a45bf45c989c2 0x25cc2efc1810baf) (w 0xf941f18653125a 0x1c141ce89511326 0x3a428b45e7803a 0x18c600e8a4e8bdf))) (q (q (w 0x190e0c785671de5 0x19ae3828e9d053e 0x364c6cc873b1b59 0x193c0c780d90ace) (w 0x1bfc29f816717ce 0x204c7918e9f0dfa 0x1b8c1aa8631143e 0x9fc2b38eee82cf)) (q (w 0x59c4a58a2d144e 0x18c45af8a1f1026 0x34b20b3c6e306aa 0x2b6401c80d904e6) (w 0x1bf45718ba71182 0x204c0b386671406 0x1b8c1aa8b5f143e 0x17220b3c6310952))))) (q (q (q (q (w 0x15944aa45c98dc6 0x2652337c35b132e 0x20dc2b2867f96ea 0x9fc57183a70fae) (w 0x1a0632189948acb 0x182c13f89ef14b5 0x15ac2b285550e02 0x29a4371866f12aa)) (q (w 0x18c40b385c91452 0x2f8c21189308acb 0x108c788456b86b2 0x15ac37f8bcb17c6) (w 0x15ae2548a030dc6 0x2a46be82691a01 0x15ac5d342698ace 0x18c40b385651316))) (q (q (w 0x159600e8a5282cf 0x29322b5c01d1449 0x159400e89510c86 0x190e00e8a4c8b93) (w 0x3264224808b08cd 0x158404e85990b2e 0x2d043b6870b01ee 0x13841d387cf0fa6)) (q (w 0x1a7c5b4408b8a8e 0xf82337c4e1082e 0x2742cb8c99090e 0x1db438580f70ac2) (w 0x13843e787d31682 0x336460e44878a8e 0x247c3e689328d23 0x6046a186628d4b)))) (q (q (q (w 0x26e449a803901b2 0x3e1449a46c792b2 0x3a9a369c27f1d5e 0x1db41dd86d581b2) (w 0x34b43e787d31682 0x1b5c57186d3074e 0x8144a943bb8072 0x26ac76389288da7)) (q (w 0x292a378c11b0cde 0x9fc3788a271b1a 0xc0415c8cea8de3 0x16642b0858a8e07) (w 0x1b5c13f808b02e6 0x18c4534854709c2 0x296a2c5cba70072 0x1c363e78b411496))) (q (q (w 0x159c5ae471599ce 0x29a438a895308ee 0x121c1d1458b8b16 0x230423944878dae) (w 0x2b0c08b893112ee 0x16642b0870b113e 0x151c24381730302 0x7436b8a4f09c2)) (q (w 0x11ce01c858b0cce 0x11cc511870d0745 0x59c5ca8a29174e 0x234a0b3c1210026) (w 0x29c2239cb5f0a22 0xa7c07c866b0f9a 0xfac3828a1f10a6 0x26aa243c1bb08e6)))))) (q (q (q (q (w 0x159c50f827f1dde 0x11cc2438a2d144e 0x11ce37183550376 0x19dc3238f211331) (w 0x1f543cb87b90856 0x17ac13f83a10fa6 0x147c2ef8f188857 0x182c377842b1336)) (q (w 0x24a42ef896c890f 0x31ec243898d0a3f 0x151c559865316da 0x121e37183e309c2) (w 0x2ea07cc0f91365 0x2a42d2858b9e22 0x1e5c3dc80f705ee 0x73c3e987d50eda))) (q (q (w 0x17ac01c8ad1074e 0x121c3408a2304fe 0x108c23c82188b4b 0x8660c78fa916ba) (w 0x108e4bd83591e2d 0x12a437186ef0432 0x86652088e11422 0x159c10c81cf0845)) (q (w 0x1b8c2d2899b14be 0x2ce44ca4219890e 0x2a459c892e8847 0x1db441b80f70846) (w 0x2b8c1d187d30fae 0x86463d8a030a2a 0x121c25486e30072 0x108e5a0850c8433)))) (q (w 0x263450186530a3d 0x11cc2f384a90432 0x173c21188308433 0x1c144ac8e9d1b5a) (w 0x254c2b3894b07d6 0x847 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139653010686105),(1,123153825833025),(2,2150098839976533167854894152990724),(3,2064508),(7,122512619338119789594256380648257753235460),(9,69827041959960),(11,1139548159443640477),(13,10921229162901490114567),(14,136897721180225),(15,169328347611155),(16,3763460089245669244944),(29,9740205152083120300036),(30,435574390970560118228777566605317358354438),(31,69826572361793),(32,8892303531561723437201),(33,136904700715047),(34,9187564039926101377176),(35,15237582624166152822854),(36,1022576860346006884765422510120),(37,1531277205324406804),(38,6287740115727599337909132443385860),(39,66498742336049359281397801),(40,309519165554800374005033672729),(42,121506505031821),(44,106394807304591931853226016),(45,1711436583582261277),(46,96725650673923516201844767),(47,136905707921448),(48,5131974574335942536392242470117460),(49,1860056472474804249),(55,5172611207969905655086658834776198),(61,25692071991265921446649878),(62,118477608307068424572575750),(63,1139543211976794269),(66,96720412005798554229776409),(68,105015240040582),(69,23112771409780580558807723279432236166936602550280),(71,8154023897059201384501),(77,37782732329132242936193065),(80,67962460569664718479803338910710571014),(81,66524010487827),(82,62642445469470210956024119208540569606),(83,169330495365139),(89,207273310806141),(90,6641399889664517087284),(93,1139536614571597997),(95,86321931657268),(100,1711436586065551445),(101,4612235508165166907412),(111,210015244501051),(112,1540287703718469705),(113,10604445847),(114,2150158270771006118235230364327970),(115,55617303037778584380014728),(124,72544035688067936784736310),(125,959367887982076061),(130,616566985646691307369440190529),(131,129672974350054075671060518),(134,983017480915911197967628943364),(138,3501383072076983180706679829364910098244403218),(139,175926222889001),(140,84631744164045147787673608),(141,1121520016569065653),(143,9335038892430503157908),(144,1135017065783951425),(149,4686022496006085091366),(152,462804624541409830061243905413651257065492),(154,5760788691961624654865603942916122),(155,2251510887994791519974630409420804),(157,6789090952340601839637),(158,1148522920622030982),(160,7969822186296669536391),(162,64079857652130375701569671),(163,855784546460819582),(164,1400689310684733499),(165,56826376431345803499569292),(167,66499000599488434414002316),(168,119997251088368065889673222),(169,4612235510913945837593),(172,427414925790639929659021419506189495140375),(175,1148519072331473055),(176,292764215905853465),(177,419240837358325359305714266051415610802180),(178,9408681751338913300631),(179,75264044887120570655637569),(180,314468810017930061360973086726),(181,37783433251352851240919062),(182,14966522007),(183,9408965512754617909466),(184,1387155418165714969),(188,1121499123163668532),(190,215511124738119),(191,10330361344806667583505),(194,589382020818824303714407374620712511971334),(195,435612938825829275540284432597376827564038),(200,15238051045258186645529),(201,8449180811638711263273),(203,53171270007002193323556708665327460358),(204,13909930495852745277549),(205,1013405584475791494),(207,563016479579480093),(208,828761848849604761),(211,563017031751630940),(212,1878051627853062164),(214,16040943845),(217,1531340431739609141),(219,572024231006445671),(221,139104396026044),(225,572010482949873689),(226,10847144907794861588519),(228,1139548160517742797),(232,563017031751573589),(233,2576168106353267182933206282477590),(236,11806425149668885504025),(238,626472924403031017717413519558),(245,10847144907794660253730),(246,462804623993757532755614960456840637448198),(247,57430765657765662059315344),(248,7059120378777737954406932310155292),(249,66526762410006),(250,1121523314097307816),(251,1072079650509884784176798081030),(254,1445724208050642973),(255,227053849206809),(257,631417430230437543553942134918),(258,572010483352559641),(259,837739356189368345),(260,25636626511),(262,9187433410792929108020),(264,1531292598487195668),(268,42041886253726264930042316637591642137),(271,76473745596118427252727992),(272,34155290679404314486874137),(273,14094150240809358467124),(274,9335174023513430991049),(275,75566534542408513138040986),(276,9335119983065339117739),(280,37783433413482439839727661),(283,119686534126683053747281926),(284,65965413987459128811088709012177338372),(285,1139539913710731452),(286,119988322805682997972582406),(287,140203505017022),(288,1148553159742546110),(289,76473745654667422035804373),(290,119997251088368065554096134),(291,8707786544080223551645),(292,3137913),(293,11419241649460362296378322640699306585317047435270),(294,136904298651801),(298,1031394142045347888),(299,34155733486834876093431840),(300,6896333739189557541592742880313364),(301,136903425777729),(302,1441214007527809041),(304,9408965512754080579751),(305,1582191373794627735529869023584265),(306,76170812696482034059911193),(308,4685909879623765958681),(311,13577312601638340780073),(314,1860038328855224345),(315,37783433377475084706750505),(318,188574767759411),(322,2271823009066154195719340926566406),(323,188022730219590),(324,1085464828586475654),(325,837765198806908986),(326,1085464828318040198),(327,6346436628220253446184),(328,869295894763479206),(329,1926992337962773258603244275417092),(330,1825580282690812405835944039596036),(332,619042866131027395395489865862),(333,563016480385048635),(335,69521499670006186899742745),(336,208915733127260),(337,70730610047153344981147858),(347,69827377963102),(356,1387141124380196884),(360,69288544861289337764097563979617083398),(373,1121520015763759273),(374,8120705072),(375,855785096552431766),(376,900812292034994279),(379,61150492015912774527340467547283988505),(391,1085473625216458918),(404,8744815141316982169778),(405,54405499188271749445918728),(410,572025878662881305),(411,140204444491977),(412,139102986404027),(413,2679079),(414,1121520015763759285),(416,1139513522411446420),(417,1860053722890649650),(418,16711950535),(419,72544035706042195267510313),(421,84627943648315082530856985),(439,136904701649109),(441,118761216090247),(444,3383611),(445,3547451),(447,572010483352526873),(448,9335178527111715979421),(450,67706561323979820337889305),(451,14130642861308592693321),(452,9187491975732778549288),(453,16980418672),(455,1148522920890466438),(466,794795893228024235897945235481),(470,113944136488027611631886342),(474,9187564039927376715936),(475,66524413337620),(477,2776769485511362096157033150875723782341074969),(478,13577880060690558484528),(480,10330559509787811454981),(481,170436785004566),(485,1613958),(486,1531274456545533971),(487,1728646),(491,1459208065542299652),(494,1053968221517553861),(495,116561924391109),(496,125358017413317),(497,139103321940125),(498,9371954912322101698613),(500,179227241021511),(501,1638599),(502,1884359),(509,8412728726289264984092),(511,1720444884832075873),(517,1121523315305259177),(519,136904701649097),(523,1139548159779184797),(527,99140625102983327650226184),(529,609139043142626130315704598560),(530,983017481616946023962465476614),(531,75263602129241704745992344),(532,229254349103124),(533,38218956138434749725054932084538548249),(536,10330559522981749661718),(537,188031454863442),(538,1925254),(540,128657491853447),(542,572010482681421849),(543,1531270608053706772),(545,38388006967750141965828144),(547,31435871654541756551446550),(549,118788399055730829789544452),(551,524947030216845904905967476884),(553,3539065),(555,56825859922511189674983568),(557,8707854109071897624645),(558,4612172457769041264672),(562,16711876791),(563,1080978823225868432),(564,16711876807),(565,139652943790238),(566,1076457628526428294),(570,11843818601702145081398),(573,20804198407),(574,1035937876733206633),(575,2271867584580155762065474714730502),(576,126045163706886332063358982),(584,66524815794201),(585,1008921229187940496),(586,1697253593662491852804),(587,207264116547604),(590,563017029738209300),(591,4543710399780280944555600864780313),(595,14228807835),(599,119988433544700833395154950),(602,1121519464799273000),(604,983017481616946023962197041158),(606,123315045777652445849600045),(609,1121522216397611177),(610,2211045119104011747347490360803356),(613,517249968732870609721648218416342255255558),(616,8486321985119372877849),(617,14794640053176776130566),(618,616566683562859873357600923689),(622,544988885588189201),(633,119997251088368065889640454),(642,1121499673590669460),(644,63140905975317195086882775011005145116),(645,1736904),(648,344407132190587463238359456013353681756185),(649,8191345281055881388189),(651,9335065927773974864024),(653,1585320401255530525),(656,208915598630941),(657,959367338091978909),(665,2150173130585465956269840052797468),(666,7859258844035113263252),(667,170159296017521804134466056760737304461316),(668,9408852907919050186912),(684,14499438098204019703812),(685,1387155418434150425),(686,237509880569981),(687,1148553161084821670),(690,9187559529174681911361),(693,9187433421788045443137),(695,1121512866789883958),(696,12913288357932669026334),(699,123160269373598),(700,139653010940062),(701,9372067517708566831302),(704,519972560624358351501683926580834131378182),(708,1540282755311919129),(709,9335083942722240094236),(710,12544925518279790469140),(713,76473782453557432659836956),(714,228),(718,68915486904895975230808105),(721,255045572327589054522597621764),(723,2515281263158786803703400460992540),(726,132506520682669),(731,1121523314231525544),(732,846777347407683732),(735,65304613033049719708100419187558629380),(738,13208337187768711389231),(740,5050914270235790992675865069363225),(742,193138595101796555179694358532),(747,19647000126294062669209625),(759,9335065927773974863897),(760,1878068670753316884),(764,16040427691),(765,15237510563273177186354),(768,139103322218524),(770,106115020071065),(771,900812293511520361),(774,208915598811243),(779,277331515939624790701357154348),(780,1148547113099509926),(783,1144045712696983726),(785,1080995317913796782),(789,1148520721666203798),(792,1121521665768939585),(798,1148520721598955670),(801,9187487471580643852353),(802,1139534413400612990),(805,1148557009912447166),(807,139103053717600),(814,1148557008569901229),(816,9187491964736656031880),(817,170428262178838),(818,1139536614504374429),(820,140201826934967),(821,326709292092734723502197405155298321637401),(822,314474552452475726196831068185),(823,9335174021313602166941),(824,1148557007496159389),(825,12544348987151830392861),(829,111225344864159682557190192),(831,871577494144206018578187976736),(833,1139539910891774092),(834,1148555360108077215),(840,175932329959449),(843,1945622115810689074),(850,69519949945285684618297369),(867,4868228965831341092576121110093849),(873,67706044576420890956595225),(874,115460680734267067420844055),(888,2821383224246329399980675118116551761263403033),(891,1139532766214004890),(897,9335174014714519134365),(910,66526628192276),(911,140203706269886),(912,8634089657919538003996),(913,14351864145614343290884),(914,14352044320389790793794),(915,986394433817075869),(916,16711606441),(917,14647012050793696116740),(918,14794586003383372529668),(919,14794766178158820032578),(920,14610172612439680614406),(921,1107994371125469286),(922,4464621025928092917792),(924,3121273),(927,3514709),(928,3547417),(932,72544035579970546920333364),(933,1582191373794258791636246970105860),(934,9076622342513851834518),(935,14462598659850004201478),(938,3481929),(939,15089787958356128956422),(940,3481959),(941,1703885825068828578298268649308164),(945,4685981958109330366505),(950,3449113),(959,3547421),(961,1387141124380139545),(963,1130522268021661844),(966,7971828805501675551770195547144212),(967,3252519),(968,2576145813759862172041821817110553),(971,3449129),(972,257507548283359593711190442004),(973,3547433),(977,1582191373794443236556237485244420),(979,170428262178841),(980,14093884496544566927454),(981,12618527819496411611158),(982,3416373),(984,103366442524693),(985,1884262),(986,1121523315909402808),(988,3481969),(989,3514697),(994,3547447),(995,3514711),(996,3416379),(997,3449161),(998,463910897484898329),(1005,3219805),(1006,33249297426078882108686377),(1007,3252549),(1010,22951927815),(1013,1112512817314111641),(1017,14499618272979467206722),(1018,4464440851152175808532),(1020,1062975420973654229),(1021,127006882062505),(1022,14610298737421724516418),(1023,959372835784401053),(1024,163421384845592134983488684036),(1025,15053020595190753755202),(1029,95668115996806),(1030,3449173),(1031,990909030103941254),(1033,1490998),(1037,170427993727014),(1039,170427993726998),(1040,111225344837124887364886567),(1041,990909029164671124),(1046,7969930299079226622021),(1051,3514721),(1052,119697676230353639839383581),(1054,1112493574183149722),(1055,3383655),(1058,14647012061241271173124),(1059,1441205211434975257),(1060,1878047778421514265),(1062,1148520721598988442),(1063,30240126713876),(1064,1445702214193946649),(1065,76776124719558513741570246),(1067,262472608284849956899566780422),(1072,572008833682432038),(1073,12949965645805820968966),(1075,2292179711696774761222180664901661),(1077,1085497267669303441),(1079,554626153516774707917492453380),(1085,1387155418031472665),(1093,2398315446752919101445),(1097,572019281996030025),(1107,292763116193030185),(1118,108203546810446375008616518),(1129,1736788),(1150,136903694753975),(1152,11400524733449293209620),(1157,423385097908404249),(1191,170979561619478),(1203,1387155418165714973),(1205,1720444884832100455),(1208,137455463710854),(1221,1474612),(1224,3023169),(1247,11843318661460032880688),(1259,4685981958109330366512),(1263,1148550411634475184),(1266,8892344075504718520480),(1276,1026913077574344741),(1277,175928370536479),(1279,136905708019895),(1281,139100771557460),(1283,1835104),(1289,76472675527300427052908684),(1291,2031736),(1295,136901815623861),(1307,954858789118541908),(1310,1135009372893569078),(1313,1720444884228038715),(1317,210015244525627),(1344,96722035251743392795787329),(1345,101553901382216658555822096),(1346,135802304004277),(1347,175929444278317),(1348,1080990369707925609),(1349,8449599696438547857609),(1350,1540401503171698710),(1351,1540401503373025311),(1352,1540276157235519513),(1353,170430946533414),(1354,1121531561642467497),(1355,12544222866021097381913),(1356,869295895300423853),(1357,2810137),(1361,563017031751663720),(1362,15089733908562725355524),(1363,1085498367180873873),(1365,3449141),(1368,9335178533710396399797),(1369,1139548160517742805),(1370,815249400431583380),(1371,2150158270771006118228631549427716),(1372,103366241173525),(1373,16980517093),(1374,3416405),(1375,2793793),(1376,77076068507949713904205980),(1377,3547457),(1378,187471095005216),(1379,169328482099220),(1380,92919873732657),(1381,9408740302525538148403),(1383,16711606453),(1386,8120705056),(1388,1638472),(1389,3383607),(1390,2629943),(1391,31132238197548901095252000),(1392,136905707921577),(1393,1008892082800304153),(1395,8892344075504718184593),(1397,1148554808472903833),(1399,3416445),(1403,25569009696),(1404,169328750534676),(1405,17114800312),(1408,1531332180906229780),(1409,9076626847213796245656),(1411,4464580472638108049433),(1412,8154447273364238590130),(1413,16711606324),(1414,1387137825644060713),(1415,12987070831177568092189),(1416,846776247090618516),(1418,959370086871089309),(1420,1026915284315185189),(1421,1711436586065502237),(1422,563000536660877337),(1423,37782068178780597851987990),(1424,1391629878721429524),(1425,3547445),(1426,7969898772232433631384),(1428,1126035161471426738),(1431,1711437685778554909),(1433,9335178530960543547549),(1434,66526628192324),(1436,1585336894333091872),(1437,3449209),(1438,103366375415977),(1440,3383679),(1449,626473226154834541713504747720),(1450,169878908960800),(1451,34156213174242234870399008),(1452,4612235510914550038560),(1455,1139548159779446972),(1456,16711999672),(1457,9335174021313602404500),(1458,140204713017532),(1459,1139548158973935773),(1460,8302007727800892956829),(1462,16711999704),(1463,136905708282069),(1467,2150158270771006118235229424582662),(1469,2029380556482165260308),(1470,122610177507483),(1471,2398315445104255696916),(1472,3137889),(1473,136903694655657),(1475,136903694672053),(1476,20737171488),(1477,140204444131497),(1478,8892199939422498898056),(1480,68009493813736415738118280),(1482,1523770),(1483,206716307120231),(1485,136903493427353),(1487,1121513418693976233),(1488,136902688047257),(1489,8449581680389965529224),(1490,16175161573),(1491,1376296),(1492,16980418733),(1494,2398342471100536193044),(1495,7121222428107295891592),(1496,15369674953),(1499,7121258459103539544200),(1500,1966192),(1501,1572928),(1503,10330613560679719968788),(1504,186922681532436),(1505,68010047216041584393093256),(1508,990912329042010260),(1509,1139548160852983981),(1510,170428262178854),(1511,206716307038249),(1512,1409068),(1513,153933305774087),(1514,3468357198620704030740),(1516,16980418604),(1517,101166412267655),(1520,170427993702425),(1524,1387138925356941332),(1525,1245208),(1526,16711688375),(1529,1878069770600488980),(1530,208915598639163),(1531,3136239258945552908313),(1533,140204713017564),(1534,1148557009375518910),(1535,2398315446753187569689),(1539,139104999809221),(1540,557139516568430222437820596368),(1541,139104396026052),(1542,17114800344),(1544,4464580470439084851220),(1545,5132016670342313305401236894490772),(1546,75263491412734719762284680),(1547,3394583760614417907741),(1548,6862571637125964627993),(1549,1121531562246709432),(1550,1277980),(1553,1139548157631504477),(1554,1139548158973976733),(1555,1720444883153936415),(1556,170427993702407),(1557,8302025743848334500000),(1559,65289853292827638014066824),(1560,227057338966066),(1561,227057674756163),(1565,210015244730465),(1567,68010047053911997807755400),(1568,8301940138067320078360),(1570,66524815949856),(1571,139104395673658),(1575,1391679361644118066),(1577,382836208453230614),(1578,1531276106215890964),(1579,208915598639155),(1580,10330604558978157584404),(1581,68009493651589786521206920),(1583,1080995317913796799),(1584,1148550410090700969),(1587,1414200105942532138),(1589,12101532526851584983057),(1591,175926222659593),(1592,1441187618107891729),(1593,208915733127276),(1594,169328750534692),(1595,1720444884228038753),(1596,1441187617638129681),(1597,1139548160853319900),(1598,9335178527112722612397),(1599,3121463),(1601,21476155457),(1602,1108018015256764614),(1603,16980467941),(1604,423388948212531220),(1605,1139548159443738805),(1606,1139531116543770772),(1608,121506639347867),(1609,175926222905385),(1610,3383639),(1611,1387155418031357977),(1614,37783433354953237272592409),(1616,563012080190840877),(1617,175926222774297),(1618,1396172513025081385),(1619,1387141124380270633),(1620,186922681524244),(1621,2629913),(1622,3514649),(1623,544997681681211424),(1625,2080894),(1630,16980598910),(1631,66524010659860),(1633,12544168821175362166809),(1635,1121531562246471833),(1637,10330505466592283009044),(1638,136905708282057),(1640,136905708085401),(1643,1121531560635859097),(1644,175926222757913),(1645,12987016787981905764384),(1647,292751569643028488),(1651,175929444278313),(1652,136905708183753),(1654,1121531561441042585),(1655,1121531561441239193),(1657,136904701550793),(1658,238051851247657),(1665,139104127590512),(1666,169328482099236),(1668,136904298799288),(1669,176475307655193),(1670,2398342472200047820825),(1671,12544348973407935283220),(1674,869298094457921684),(1675,111225344864155832655814697),(1676,99135754568056224639950865),(1677,8301994210404001357972),(1678,10920940892388331905032),(1680,1112510068736827588),(1681,136903694753961),(1682,154484940881940),(1683,1955580069388444925960),(1686,2398292919958219440136),(1687,102816485318804),(1688,292764215905927200),(1689,292764215704551449),(1691,869298094323605652),(1693,1711436584387567645),(1694,544988886930464797),(1696,3394583760614417907732),(1699,1121499673456353428),(1700,175928370536473),(1701,140203907670214),(1702,3088753),(1704,66526963572761),(1706,210015244755038),(1710,188022193176598),(1711,1396172513025105961),(1713,136905707937961),(1714,66526023950356),(1716,69827377963100),(1718,186923151433748),(1719,5172633493308537641615927313563680),(1721,1878069770264944708),(1722,1697925785170124868),(1724,436895896656298013),(1725,13208364209916567371849),(1726,175928370536477),(1728,8892344075504718553248),(1729,2629753),(1730,66524815925289),(1732,66498742336053757865033852),(1733,1080995318115123391),(1735,3791507817615253956627998588333557120564887568),(1736,170436516528135),(1737,170982581739542),(1738,186923151433795),(1740,1540401503171698713),(1743,594245072691046850945888796688),(1745,229256563884091),(1746,188022797279302),(1748,8782476496976976179004525519249414),(1750,12987016787982039982112),(1751,71330534472372498725060624),(1754,386269332112014665571836854288),(1756,119997251088368065889599494),(1758,1121531561441304760),(1760,517249969199395741771411336494911381028870),(1761,136904701305001),(1762,1540287702913064982),(1765,140204444418232),(1766,4685981958109330333737),(1767,1441205211434917905),(1772,980563363679120083354257047618),(1773,1130524467044843668),(1774,1148554809278111897),(1775,1860056473280585831),(1777,973114565064546966433114931204),(1778,118780098020886115820675078),(1779,136904701427878),(1780,12618036863913096044569),(1784,69827377766485),(1785,106390084249006641368277017),(1786,1139548160450330797),(1788,15973802119),(1790,140204444491989),(1791,208915598762029),(1793,170432557146137),(1795,10883930309550351187974),(1796,208915598770227),(1798,959366238379024541),(1799,619044377214654560521313239220),(1801,4612149939770501816361),(1802,9076883580983415718054),(1803,1148553160010981566),(1804,10330505473189352775685),(1808,1878069769794969629),(1812,990910679573217414),(1814,7822284272946888998961),(1816,1139515171880214682),(1821,16711614590),(1823,1711437685778685997),(1824,9408668240540568248489),(1825,1107986675685277831),(1826,1126035161404309682),(1832,196),(1833,12148170810),(1834,15369568341),(1837,563003285439946777),(1839,16712130686),(1840,208915598770259),(1841,84631744164045148257460246),(1846,4501446951832281038873),(1847,99516339626008),(1848,99516339626068),(1849,17114816570),(1850,12148170806),(1851,16711876734),(1852,8744815141316914987162),(1854,631424986975923723333533032598),(1859,117110539198621),(1860,8080529691580627828893),(1862,103366240927802),(1864,1531274456545304595),(1869,1878069770264682516),(1870,76775645018635406199291944),(1871,139104999809212),(1872,136904701288617),(1875,14094321378694710378550),(1877,170427993727001),(1878,210015244755041),(1879,8855446054062535483441),(1880,8855247895676850700337),(1885,227052842434582),(1887,72543814273084859612110960),(1889,136904298897534),(1891,2398342472200047796249),(1892,8449581680390435315910),(1895,572025880273756189),(1896,1396172513025007638),(1897,11806353092075116109849),(1898,21476286529),(1900,1582191373190164848235603831078916),(1906,14124629646585805067005501169647878150),(1907,77078282130753756113256606),(1908,34156213156227836360917024),(1909,1711436586065584219),(1910,74355948497810652570828952),(1911,3579091724402445123609),(1914,1139540462862295213),(1917,421963096293697819982762478461981328277508),(1918,1711436585461456925),(1919,1711436585461579853),(1923,46732935602201),(1926,1071983718196240550),(1927,9076640358562769715350),(1928,139103053717532),(1930,8154280603887161753628),(1932,1067479014090604588),(1933,139104127590444),(1934,1085493419310841900),(1937,139102516633757),(1938,9224480051020600803506),(1939,1148557007495995549),(1940,22064851788041319155441684),(1941,626473226154857059711641600200),(1942,1139548160047554717),(1944,8892362091001128157228),(1945,11806425167262682292249),(1948,1139527815324213374),(1949,104465954168967),(1950,68010268698602295073677446),(1951,9408924976504311513222),(1953,12102005421855090458632),(1954,1148557008570163405),(1955,1148557008570065101),(1956,128657491853509),(1957,1148555909394112725),(1958,1013427027905683616),(1959,121510330073116),(1963,1148553160681996466),(1965,1148557009711120606),(1972,175929444278319),(1984,4686035998008269864989),(1986,572010483352559645),(1993,1531277205324603421),(1997,175932330221633),(2000,86321931657300),(2001,207268411613249),(2004,1441187617906696224),(2005,4237577169921246848400250581401117624841248774),(2011,210019204194401),(2014,139102986395805),(2022,66526963572765)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1186035 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x294210cc219174d 0x11ce2b2857b0ec6 0x22a23cc3eb0e0a 0x1b1c352827f0302) (w 0x28b2045c6d70072 0x22c4d58a2b1b9a 0x11e408d866f10a6 0x22e28883eb0e0a)) (q (w 0x22a08dc4e10485 0x17242b5408b9576 0x1414429866a8487 0x1c141dd836d018a) (w 0xeee045824307d6 0x70c49a87031371 0x1bc223cca5f1f0a 0x22c12184790776))) (q (q (w 0x1f3c5a086d48487 0x2b8c36b83a319be 0x26cc1398ec68777 0x26aa23cc92f12ea) (w 0x2b6c6198a21009a 0x1f3c01c8033005a 0xdb423c8d490776 0x90c0dd8acf06d6)) (q (w 0xfac239404d8116 0xa8a045c705003a 0x6ee34f86df0dc2 0x151c0dd8d031565) (w 0x10ac515424389c2 0x182c31a82430ec6 0x151c5b681bb1566 0x13455d808b09c2)))) (q (q (q (w 0x22e1028a5e809b 0x31ea121c205140d 0x321425f83dd0dc2 0xa8e3548b6d1816) (w 0x108a026c04d0485 0x254c74e818f0d52 0x18d414743bb8e0a 0x6ec4ab8ab313ae)) (q (w 0xeec270854716da 0x13400e895112b2 0xeec08d86d28777 0x2e54026801d12a2) (w 0x48400981670432 0x59e00e8950809b 0x1f3c20b8cd91259 0x15bc57081ff0d32))) (q (q (w 0x15ac00e8a5107ce 0x13409080131d42 0x3a427a8b828433 0x351a1ddc04d0026) (w 0x8641dd44179ce2 0xeee06c884e8433 0x108e0c080a916f5 0x1f3c5438abb0ac9)) (q (w 0xa9c5f0897315b6 0x264c318856f1752 0x1340908013003a 0x138410f42198432) (w 0x1bfa10fc3170986 0xd061aa83410982 0x2e5450381c31025 0x1ca457086990682))))) (q (q (q (q (w 0x86410f83171706 0x10ae0098121009a 0x1afc34d86991e55 0x11ce10c812109c2) (w 0x26ac4c6843d144d 0x12fe21e89b8890f 0x260c4d98269123d 0x10f4211892e84d3)) (q (w 0xe14134c26901b2 0x130625487291406 0x63c1118b810cfd 0x11d2111c98d132a) (w 0x296c0c78d490f22 0x22c11182690252 0x260a045c6d703f2 0x3a111c9950386))) (q (q (w 0x34c4024866303ce 0x309c3858e190a06 0x1db46c883331d4e 0x2b6c1bc8b411866) (w 0x63c6a487cf0fa6 0xaa41348129140e 0x199c36b84870446 0x13045ca87290116)) (q (w 0x7e4090801308e6 0x3e2158219009a 0x3a4024c3e3018d 0x138435f869b16c6) (w 0x26e409589b68117 0x76c36b88611356 0x119c043808d0426 0x4fc2cc859f0ac2)))) (q (q (q (w 0x18cc0458b9506e2 0x1a6c5af8ab316c6 0x2ea439486bf0376 0x138408d854706de) (w 0x8640908013073a 0x21e026800f0856 0x11a045c7491329 0x289c52e83e70bba)) (q (w 0x31dc6d68a2a808f 0x20dc023818f0ace 0x2a1c3e787d71682 0x644418867e808f) (w 0x26544c1808b031e 0x22e24383eb1336 0x3644ba84230b15 0x214c07c8047087a))) (q (q (w 0x297a023c3eb0e0a 0x1ca40458047097e 0x22e1f381fe808f 0x20dc59c8a5d1366) (w 0x121c1d187cf0fae 0x31ec501851515c6 0x1b8c39480470546 0x2e52023c3eb0952)) (q (w 0x3c04380470486 0x86402681210026 0x3662007ca170856 0x11e6c98be104fa) (w 0x136355801d1361 0x8341a9801d1259 0x25442058a50810f 0x1b2c52984d512d6)))))) (q (q (q (q (q (w 0x2342618044811b 0x295c1d187cf1682 0x4a40c08375003a 0x13ac00980e9073a) (w 0x21c318822d001e 0xd4400e8972810f 0x23405a8992811b 0xd541064087810e)) (q (w 0xc5c0224087810e 0x5245f0408d9a12 0x254418b87b514a2 0xcf44d882af0326) (w 0x743188a5714a6 0x8340468087172a 0x2d600980e9001e 0x294c13d89d714a1))) (q (q (w 0xdac00e897316da 0x2e54106808d016a 0x13ac00980e9010e 0x38fc5364087801e) (w 0xea405ac7d115de 0x3c0468a6904f6 0x6044bb801301d2 0xd4c49883510026)) (q (w 0x9ec05a83a081f3 0x3a4007808d14d2 0x3b1c4da40b58026 0x4c4aa827f170e) (w 0x25dc1b489308237 0x290c533411b8236 0x24c2090c7cf1682 0x1a6c5b4812119b2)))) (q (q (q (w 0x46c18b8a950f6a 0x2e5400784eb0026 0x23453480b501f2 0x2ec400980e9001e) (w 0x2ec400740b5801e 0x21c05a899701f3 0x1d8c14789d6816b 0x60456f411b94ce)) (q (w 0x25644dc893512f6 0x2345ca811b14e2 0x2e1c337835506d6 0x13ac00980e9043e) (w 0x3c05a8cf3044a 0x8944cb411b810e 0x21c00780b50236 0x1f4424087fc810f))) (q (q (w 0x2d630681d90a42 0x2d429984fd0e15 0x31cc150860d0c22 0x4c67a8891113e) (w 0x1b2c5008a3511a2 0x48633689b08237 0x3c08d895105d6 0x280451a80130afa)) (q (w 0x3a08dc087003a 0x295c08d8a53020a 0xc2c0904105803a 0x280452b8d09020a) (w 0x15f40078013146a 0x24c2082c087003a 0x18444bb80b506ae 0x33d44488c731c7e))))) (q (q (q (q (w 0x255450488d91476 0x339c51d83a48237 0x4c08d8b9512aa 0x1145dc808714da) (w 0x2ec4007801301d2 0x19b208dc00f020a 0x28ec090c9b51412 0xbac00980870afa)) (q (w 0x2ec4003800f0236 0x24c2082c00f020a 0x2e9c58c827f17fe 0xd1a08dc35906b6) (w 0x46c5ca8ba70cce 0x4145b68013010e 0x204a08dc00f09d6 0x1a6c5b1809d0776))) (q (q (w 0x18c408d82eb0d7e 0x13ac0828013010e 0x38b41d3411b801e 0x18c5d481810f9e) (w 0x1340308647125a 0x46c1128ccd14a2 0x2db400e8013073a 0x18600784eb020a)) (q (w 0x4c074804514d1 0x294a08dc061001e 0x13ac5b683ed03ba 0x122c0208c088257) (w 0x5261dd89b88083 0x4c074839d0082 0xed40a44041801e 0x2d8c04e8041027e)))) (q (q (q (w 0xfb434d812b0a8e 0x4c08d82eb0d7e 0x4145b68087003a 0x106030800f09d6) (w 0x1041128abb14a5 0x3c00e810500c2 0x18600e8a568083 0x21e009833514b5)) (q (w 0xdfc4de41058082 0x3e40828a6c8237 0x10452d40f984b6 0x281451c849e820b) (w 0xe741f2820c8257 0xd5410341498e0a 0x10400986430292 0x1394232419181f2))) (q (q (w 0x6ee00781910327 0x2e54102847912a5 0x4c1aa836b06da 0x247a0ecc0f90082) (w 0xd6c1bf89630bae 0x4c103818f06b2 0x7741bf894083bb 0x6ec0ec8385020a)) (q (w 0x2ec407c80410026 0x2932082c00f0322 0x740078105173e 0xd545ca82050082) (w 0x9a2082c01301f2 0x296c1028b9506b6 0x4140a483851762 0x10400780130376))))))) (q (q (q (q (q (q (w 0x3e650f804181f2 0x159413f82550c61 0x4c00780e9011a 0x74a082c01d12a2) (w 0x36408286430ace 0x3e400e89511362 0x3e600980610d96 0x25545dc859d14cd)) (q (w 0x6462528e28820b 0x4140ddc3db1649 0x23407c84e507da 0x3a40078041143e) (w 0x10c17141058026 0x1f3c06c8adb00c6 0x9fc00988130742 0x3a4007808d14d2))) (q (q (w 0x287c07c83890026 0x2ec408285b50082 0x38a2021c00f01f2 0x2d6428a8063879e) (w 0x74e0c78567020b 0x4c043811b14c5 0x46e743891e810f 0x3a41f681bb010d)) (q (w 0x13940218b870026 0x3e4679800f01f2 0x15745274043801e 0x3a4022856519ea) (w 0x740098951001e 0x2d41fd406180c2 0x33d44488c730c22 0x282451d88d911b6)))) (q (q (q (w 0x265c4aa8bb90026 0x18402284eb0086 0x2ec4007801301d2 0x29b2043c00f00c2) (w 0x21c00780611762 0x296c46d81d280c3 0x3c36584e50026 0x2ec403080430292)) (q (w 0x3c02180610292 0x13435f4043800e 0x59c2b28a511b9a 0x7400980e9008a) (w 0x11600784eb16da 0x1b8426383d91e91 0x151c5af869f0dbe 0x3c022804d89d6))) (q (q (w 0x25ca022c0430082 0x9cc37185651796 0x70c7778b9504fe 0x287c00e89b10ace) (w 0x11402086430292 0x76009804302ce 0x1bfc327837f1025 0x1040078ce90d32)) (q (w 0x10e009801d0086 0x10a022c4e50375 0x72021c041143e 0x10c213800f0326) (w 0x13941ce801301d2 0x52200ec00f003a 0x36f402082eb143e 0x3c00e86ab0616))))) (q (q (q (q (w 0xc5c5428a948087 0x11e2b3804680c3 0x139400e804100c1 0x4844cb4087801e) (w 0x15f40098a3b14da 0x2ec4021825b010e 0x41205ac00f04b6 0x22dc0c785670d96)) (q (w 0x265207cc9b3137a 0x267a082ca630256 0x41407c8335087a 0x10c00980b5010e) (w 0x21e007825b09ca 0x96c27280610039 0x281a00ec00f0082 0x21c0078041009a))) (q (q (w 0x10c409406184b6 0x2d421e8384816b 0x134021801300c2 0x3c020825b010e) (w 0x364023400f803a 0x3e0078a168027 0x109200ec5c105c5 0x132c39888911646)) (q (w 0xe840bd818b04d6 0x14b430b40418746 0x11e34f89708087 0x2c52026c6e300b1) (w 0x1e8a02cc2b906da 0xb7416f81e903ce 0x21e6b284b280c3 0x2d649e807f1231)))) (q (q (q (w 0x3e648e807f12c1 0x1ae2082c10d0e55 0x2ce00785950166 0x4361548c4f15f1) (w 0x1652059c0b3000d 0x486059803f0716 0x89a07cc0f91335 0x1244007412b8dd6)) (q (w 0xc25485ee8293 0x164c03f8a6882cf 0x2c40d485150176 0x8b41ac814901f2) (w 0x1ae443b8003007e 0x64e0b386e3001e 0x25ec4ac81cf192d 0xf8c60e41d39336))) (q (q (w 0x25a425c873083b3 0x9cc0bd8961115a 0x324c10483a10746 0x2b0c43a8b4118f2) (w 0x3c35c88811646 0x27e20eec19302ce 0x2d42a78c9718f6 0x74c0ee8919127e)) (q (w 0x1b8c0b381930292 0x22045918003007e 0x362205ac00f0d72 0x33641d181730c02) (w 0x12a405a86ef01d2 0x1ae44408ac30006 0x7b438540b5801e 0x5240ec416784b2)))))) (q (q (q (q (q (w 0x198c4dc41938006 0x59c04e80eb0b72 0x1b5c1b6870904a2 0x284447089d5126a) (w 0x1bbc43b8abd15b6 0x1ae443a8b410412 0x1fc60e41d380f2 0x22b436b858080ff)) (q (w 0x1fe104807f12ca 0x7761048ca902cd 0x7b615a821d18cd 0x268c102c36d0b71) (w 0x379422581ed1242 0x7c2103c0af013a 0x3ac103841b0842 0x2b6c03e87db03ba))) (q (q (w 0x1bbc43b8abd06f2 0x74c03f826b0412 0xe8c03c817b0afa 0xc43a8b4103f2) (w 0x2d40a483a1007e 0x1ae44408ac30326 0x274102407f801e 0x11ec5e988a5116a)) (q (w 0x21d456d814900fe 0x3c35c88810e82 0x311c4ea407f816a 0x59c0f68ee4816b) (w 0x262407c807904a2 0xe841d187091162 0x1b5c2ad8ca30412 0x64c03f8149016a)))) (q (q (q (w 0xc2be803f0dde 0x2b0c43a8b4106f2 0x21dc55e88811646 0xfe003800f0d72) (w 0x36ba03fc4af192d 0x14b430582510be6 0x35a463987090a3a 0x2d0443b8aef0d96)) (q (w 0x5ec1d0807910ea 0x1ae44408ac30746 0x32201fc03f001e 0x14b477f40b58d9e) (w 0x1b34220872e8193 0x1bd437c8d731b2a 0x3e657780b5157a 0x5260b5868d163d))) (q (q (w 0x2fca0b3c6150df1 0x397c362416b9572 0x59e29681668327 0x2df20e9c4a70cd1) (w 0x1a9449441dd8a1e 0x7c615d897083db 0x31c2102c7550809 0x18340648b771b82)) (q (w 0x2b0c5778207816a 0x3cfa104c88110ee 0x83638d87190aea 0x7cc40580cf1cf9) (w 0x1abc38d85610aea 0x8662308da483e7 0x66a10ec03f1965 0x87e38f859b0cb6))))) (q (q (q (q (w 0x1ba111cb8b1281 0x1be2ba870f051a 0x57c0da846d10d5 0x57e38f821f0b36) (w 0x122c60e84f91e79 0x1454305806f02be 0x52457786f50de6 0x390435c80cf10ee)) (q (w 0xe7407482fd05e6 0x1acc36486990952 0x1be350803f028e 0x6c4a689470411) (w 0x221a00dc8810f36 0x364590414984ea 0x81a0afc0b102e2 0x92a103c7d3111a))) (q (q (w 0x14b4058818b0506 0x1fc5e04209963a 0x2234591880d10f6 0x281a10fc0b11122) (w 0x396c53042259cb6 0x396c4d94227933a 0xcdc4c642439306 0x2ada12ac5eb0497)) (q (w 0x38c0f74259816a 0x2132034c0690616 0x74e30480e383a6 0x7be168881501c1) (w 0x96e3f28a9b17a5 0x185c0c584cb1759 0x1cfc65680b11b1e 0x2aac44680b50f6e)))) (q (q (q (w 0x118c10c42698ab6 0x4342fa82690433 0x3254058849b04b6 0x14b415487af1862) (w 0x2aac44686f30dea 0x1b243748b950ab6 0x12cc305845a821b 0x21ec34786950de6)) (q (w 0x2c43d68abd15de 0x32fa134cb1d0a2a 0xf9c51842758162 0xa0e1b6864484fb) (w 0x3c92146c34b1355 0xa3e74f86fd0c06 0x90638c86ff0482 0x1a66e180690c45))) (q (q (w 0x986357826105f1 0x2fea151c40f1319 0x9d215ac62d0aae 0x21ac10642eb854e) (w 0x6d40418418841b 0x6d60e784b48107 0xbce2a5863917f5 0x9041ac85f901c5)) (q (w 0x4ca071c64b057a 0x3502099c1810156 0x2d426543358552 0x2d46e0433d82ce) (w 0x15346c043478192 0x1c5c32b8f2506a3 0x37fc1358d9e86af 0xdbe05a827b02ce)))))))) (q (q (q (q (q (q (q (w 0x2bbc1d08ca3068d 0xdd644088771586 0x3794417849d0ae1 0x5ec127807d0eae) (w 0xb8c1d183a10562 0x224456d8ac317c2 0xdfe06c803f110e 0x54c1d1868f1a15)) (q (w 0x2b0c12e4385831e 0x9761c2889106fe 0x11842b8824f10c5 0x3640ff858905c6) (w 0xdfe64a87e515b6 0x5ec0c5818f1026 0x2bbc1d183a1016a 0x21d444088771586))) (q (q (w 0xe2601f8a170d72 0x15c44138de50f19 0x140c0ad85ff038e 0xe261c480068717) (w 0xae435786e912e1 0xae417e8eec874b 0x1c445538720876b 0x2b9c29e83570dca)) (q (w 0xe4c357813d0336 0x390c17e88aa8777 0xae435783bb079f 0xf3e15c83ce8777) (w 0x7cc03383b5174d 0x19e35783cf0572 0x3a4033806f174d 0x15cc3898e4480cf)))) (q (q (q (w 0xae425480670776 0x2cf448c40678d5e 0x9c459e801a80df 0xe8403780671772) (w 0x220456183a302f6 0x27245bb401b8d72 0x365422086cd0da2 0x145459a86f50df2)) (q (w 0x1f9455e84a9009e 0x2bbc05a8875192a 0xe92033c6b910ee 0x9b4033838d028e) (w 0xae401f80e90036 0x62c0bd81730742 0x1ae44408ac30746 0xe2450b8d51140e))) (q (q (w 0xd5c29e8ae68037 0x6e00d800680cf 0x281a037caf70de5 0xcf44b241f39aa2) (w 0x357219ec9c31392 0x132c6c783c501d6 0x2d43f28dff04d6 0x2f4410c818b02f6)) (q (w 0xcf436886f50a5a 0x1f941d183a102f6 0x2b0c3a08abd15de 0x21d44408877192a) (w 0xda41a98a170d72 0x6e00d8007183a 0x2b6c5778e0917c1 0x184c1d087cf0fa2))))) (q (q (q (q (w 0x397c02f433d84f6 0x1f941c5405f807e 0x2af43e383310666 0x1f0c23183c90f92) (w 0xb7c4858e6d0f7a 0xd5e24d80d9055e 0xfc1c4ce5f15c1 0x17e02f801a8717)) (q (w 0x2e541abc6d106ad 0xed619b85b6874b 0xeee15982b1156d 0xaec1a9816b0fa1) (w 0x14413f8b950742 0x1d2a028c9b91366 0x1f343d9416b815e 0xe3c0cd80668793))) (q (q (w 0x19e38b871b0cb6 0x1f0c3e385890ac2 0xf244648a2b1da2 0xe9406c86e90576) (w 0x352c409857d007e 0x397c0748345011a 0x339c5dc419b807e 0x3b4456d87cf074b)) (q (w 0x5aa1e4c0d90f66 0x8641e280f30566 0x7fc3b68be105c6 0x1f3c3e98adb192a) (w 0x337c0bd818b074a 0xe9601c816b81b2 0x2b6c0ff85bf02f9 0x5ac3e7802d0066)))) (q (q (q (w 0x27dc51088c719ce 0x103c2da83a5145a 0x15c2019c19b0792 0xf9c07084d902ba) (w 0x126c4db83371356 0x1834397882b0afa 0x32405a89ad134e 0x1f4464a8aef076a)) (q (w 0xcc4dc8ce70f9e 0x7e401f801b0336 0x2c04209403380be 0x46424d802b01de) (w 0x296c78e8273073e 0x158438d838f091e 0x32b43e387cf0b12 0x1ef43e18adb157a))) (q (q (w 0xa7c1f68a5d1da2 0x235c06c803f1cbe 0xae1a982bb0dd2 0x2240408507029d) (w 0x1c643438577071e 0x1a1427a84090e2e 0xac5b686591a96 0x235c5ca86e906a6)) (q (w 0x12a4074838506ae 0x172a015c03f1cbe 0x26dc03881df1506 0x1c6c31f8659071e) (w 0x1c942b088050e2e 0x11046f98587156e 0x20dc74886f9015e 0x2af45778bf31ae6)))))) (q (q (q (q (q (w 0x1f3c3e887d7107e 0x1a2c36686cf147a 0x14940a983a30d92 0x26b445b89b3031e) (w 0x199c01589a7116a 0x7c2015c03f1cbe 0xd5c46b8b950dd2 0x14401f8e5f070a)) (q (w 0x17c00d80330056 0x2346a581ec8057 0xf02019c0e9068a 0x1ff43f9872b00fa) (w 0x2d415982b103c2 0x2f84171860d0192 0x1f4c56d8aef0eda 0x24d467387cf0fa2))) (q (q (w 0x3641c2892f0066 0x2494452892b123e 0xae02f801b0056 0x11bc6b685150b35) (w 0x1364202856101d6 0x5cc24d83e701c2 0x6c567802a8067 0x352c1328a308037)) (q (w 0x26f40748345011a 0x6c003402b92ba 0xd401780608037 0x17e268899880a3) (w 0x265412182eb14c1 0x15f401f837e80c3 0x2bbc05a83a110ea 0xe8c0c5817b10ee)))) (q (q (q (w 0x204c35c88811586 0x35440304071942e 0x2662030c071044e 0x32540b8898d1bd2) (w 0x1c63e887ad0f9e 0x19a040c15f1315 0xff407b40678dd2 0x1d0442487590b86)) (q (w 0x207440a88190c7e 0x15842c78da50d0e 0xa943498b9500ce 0xfc72f887b0ab6) (w 0x22660683e70162 0x168c2b885c510c5 0x3154069803507fa 0x386407b8bc1087e))) (q (q (w 0x32b439f80e11aba 0x1ebc3db8c95107e 0x2361f3849b0162 0x382044c8b70111) (w 0x23464a8cad18b2 0x99c04487af0f6e 0x26b445a857d007e 0x20a42b840898162)) (q (w 0x315403f808d98b2 0x21243b680e110f6 0x1f4c64a87ad157a 0x2241cf87cf0fa2) (w 0x247c4d589b70162 0x2044c189a7116a 0x1002040c57d007e 0x14b423f84070b76))))) (q (q (q (q (w 0x3c1c4c54089896e 0x16cc3148f24815f 0x21241e889b5174a 0x15842b98da5102a) (w 0xa945ca86e900ce 0xfc72f887b0ab6 0x1b341a14067916e 0x20a441388450fe6)) (q (w 0x15c406983d50b46 0x35745e0843f18aa 0x1edc64a873f01c2 0x126c1f380670f5e) (w 0x247c4d589b70162 0x260c4d388b5135a 0x15f4040817b015e 0xf540444067807e))) (q (q (w 0x79c0f4818b10de 0x1cfc028881b1a4e 0x1ebc3db8adb0f76 0x314c0b880d501a2) (w 0x28e446a80b1054e 0x289c4ca8a5d140a 0x199c0338243070a 0x5ec577834680a3)) (q (w 0x37a41d183a1102a 0x26244c689991336 0x19e038898f1162 0x19a040cf69040d) (w 0x87c41440679e0e 0x14b41d085711b82 0x1f443b58c590a3a 0x2c416881ef163a)))) (q (q (q (w 0x26b44d589b71372 0x19c4c189a7116a 0x202033c03f0afa 0xb4406a8aab0fa2) (w 0x28e446a8c5302e2 0xe145138995140a 0x1440338ebf0486 0x2652028c4a901d2)) (q (w 0x90c1c280899e0e 0x352a028c051066e 0x20843a740af868a 0xb8c1fb83f5068e) (w 0x7fc57787b90896 0x1f5401a802f15b6 0xe8c66f87cf0fa2 0x1b3c12e403581b2))) (q (q (w 0xd1c41781490ae2 0xfc7b483a10eae 0x3ae415857081a3 0x183406480b50e5e) (w 0x1f4464a8aef0b12 0xd40c580d10f9e 0x2d41dd4035807e 0x2bbc5f0860d0192)) (q (w 0x1f3c3e8802f15b6 0xd40bd83a319be 0x26244c6899b01b2 0x3c1c2be898f1162) (w 0xd1c10f8730805f 0xe8c1d0817b04e2 0x26e416882090fa2 0x269c45a89ad1356))))))) (q (q (q (q (q (q (w 0xbe057802f1306 0x76c2af80811d7d 0x2aac56d87d31036 0x314c0b880d50f5e) (w 0x26545028a3911aa 0x12a40748243070a 0xba01ac03f1cbe 0x1840288035066e)) (q (w 0x10c37940358036 0x2d434585a10dea 0x14610f82368087 0x25dc4e886e90531) (w 0x8d42d5893111b6 0x2bbc64b86f30c16 0xaa444088771646 0x9d417686b90d1e))) (q (q (w 0x1ae2030c98b142e 0x26244ce899b06ea 0x8da040c98f1162 0x75c13f826d1482) (w 0x5403f87230f12 0x2f4c04381b306de 0x2bbc0bd818b192e 0xe8c5918741157a)) (q (w 0xaac156888110ee 0x9d417686b91b06 0x18404080b1142e 0x11fa030c4a901d2) (w 0x1fe201840507a6 0x2bbc07080b50ae1 0x1fc3f687ef192a 0x9b43ab882f07ce)))) (q (q (q (w 0xe8c1d08c7902f6 0x263c333857d007e 0x26342f280391162 0x3e4415407f999a) (w 0x35c6658571095a 0x136405a80330806 0x2bbc3b687cb01c2 0x1f443e98c95157a)) (q (w 0x179403f83e70f9e 0xe44c7857d007e 0x266424d8ccd131a 0x87c0214033927e) (w 0x93c2b885cb1052 0xa141f380e104a2 0x1474058825b12ae 0x10e40a8841163a))) (q (q (w 0x17d466183d50471 0x8f43db86f30e7e 0x34c6dc821f0d9a 0x9b4079823716ee) (w 0xfc02080430072 0x1474058825b0936 0x5ec1d08b1d0a5a 0x10e3b583a30316)) (q (w 0x251c2f280390655 0x9b40eb407f941a 0x70439181630f12 0x29c64b887b07aa) (w 0x10402187ad1092 0x14b428e80b104b6 0x62c0bd83a1163a 0xe410240418746))))) (q (q (q (q (w 0x8644a685e51032 0x10422f8461147e 0x434106404180fe 0x1a5c3798acb0c16) (w 0x87c36685a11646 0x9b411b8b771b72 0x27dc5108a2b1296 0x62c13380411192)) (q (w 0x1abc1d183a102f6 0x96c24d86670afa 0x2c74296851d0162 0x1c6c21982608087) (w 0x2e54374838d0103 0x1eb443d855b054a 0x10c3e787d1192a 0x1abc66680330936))) (q (q (w 0x1841a28d4b0e52 0x2e5437482608067 0x10e43d855b054a 0x10a068cd4b0f65) (w 0x3ac2077c87b1596 0x1f207cc3a10e52 0x347410580a103c6 0x3ac412a824b0072)) (q (w 0x1fcc4018729127e 0x1e5c05a80c90c1a 0x1f443e98aef0eda 0x2624458898f01f2) (w 0xbdc4cb407d9336 0x1f543cb87b90546 0x370c49f8ce70fa6 0x1f64cd807d1332)))) (q (q (q (w 0x3b4050cf430b35 0x1fbc07084d90ac2 0xf9c24d8173102a 0x1460288dc081db) (w 0x28fc46e8a7104e2 0x358a07cc17b141a 0xb44076410d8d5e 0x10467382f1129a)) (q (w 0x147429680f904b6 0xfbc03f8b1d0a2a 0x1f439480b10afa 0x252a020c3a10746) (w 0x10419b8a2d19ce 0xd403080330e52 0x97c0b240418036 0x15d403486230086))) (q (q (w 0xe3438c871b03a6 0x1eb42ad8b950dd2 0x12a407480410fa2 0x184019807d0d5e) (w 0x142020c01b006a 0x339c138894d128e 0x1474296825b1772 0xe846e180b1163a)) (q (w 0xcc03e83a302f6 0x14c134404380c2 0x182c2d58b191262 0x1a3c64b8aef0de6) (w 0x202c24487ad10f6 0x1c642ba8f250cbe 0x1c6c70b8147047e 0xa945ca86e9071a)))))) (q (q (q (q (q (w 0x1f443d6887b0ab6 0x1f40208dc30086 0x6c01f80610066 0x1c6a019c0350d5e) (w 0x20dc1c68df30ac2 0x1b2436887d7172a 0x26540c781530746 0x6d479840418d5e)) (q (w 0x1eb44248c9707a2 0x1ba415e80808087 0x2e54028c38d0d5e 0x2e5464a805080a7) (w 0xcc112804080a3 0x1f3a00dc01b006a 0x126c1d18bf700a2 0x6e00d80068067))) (q (q (w 0xfc00d82831839 0x63c13d8d0c806b 0x3c945038bd11ca6 0x3cb468186211026) (w 0x150c1b68e9f0dfa 0xfc72f8cbd002e 0xd400d8a170b2a 0xa3c2bb871680a3)) (q (w 0x9042a1839500c3 0xdb401f8cbd002e 0xd402882b90d5e 0x307401a81f30036) (w 0x18fc6b740359316 0xa9c65f40518cf2 0xd4783881280d3 0x1f4c6a48a0680fb)))) (q (q (q (w 0x1b6c098407f9556 0x13fc2d340818db2 0xd0c19883330bfe 0x10fc0d982190102) (w 0x325439f849b1ada 0xaa43d787b706f2 0x3a41f18b950ab6 0x2c400d86ef0952)) (q (w 0x20660e857d006a 0x38e357838d01c5 0x902076c3950aed 0x1abc1ad838d057a) (w 0x2e5403f855a81f3 0xfc00d8cbd01f2 0x3074040807d006a 0xd60fe83a28037))) (q (q (w 0x1f624d80d9163d 0x1fe1cf8cab0695 0x20650b84910035 0x163207cc62d0391) (w 0x1dac5ca8abd06aa 0x36403d8431055e 0xd42f887d08233 0x88a01ac52f0746)) (q (w 0x1d04146413180fa 0x35b458f881101b2 0xac29781310936 0x397c0558ccd1716) (w 0xd44ae402b807e 0x60405580348263 0x1fc51841478036 0x51c53d833704fe))))) (q (q (q (q (w 0x604015838b0262 0xae040801b0156 0x322470c82930265 0xf9c3a0877f0556) (w 0x35c06983351a82 0x269c4c189ab1022 0x1f402f8d6d163e 0x604297849b04b6)) (q (w 0x3c1c4cf407d8156 0x2bc03e80d3937a 0x20401583370036 0xcdc017806680fb) (w 0xac03e80d30102 0xabc06c807a8057 0x145c5ca8813005f 0x265a033c4a901d2))) (q (q (w 0x2aec4da807b9e0e 0x19e015801b00ce 0x1f601f83890101 0x3d6c38d8d8b0df9) (w 0x2f545ca856106aa 0x2ac0c080d9005e 0x126c01f8cbd1cbe 0x26e413f807e805f)) (q (w 0x1f401789ab1282 0xac033801b0302 0xbe04083370102 0xfc65e80ab0231) (w 0x3a8420785b680fb 0x2582017c081005e 0xe7c4cd8ba904f6 0x6040388f0700f6)))) (q (q (q (w 0x109462a808c80e3 0x1eb455e876d01c2 0x1f3c3e887d3192a 0x2ea44b1827b073e) (w 0x260c4d589b9136a 0x15f401f8071134e 0x2ac0c0825b00be 0xcdc033802b0036)) (q (w 0x3aea02fc081005e 0x10c42ea876903b6 0xf44428407181b2 0x258c13d85af073e) (w 0x260c4dc89b51752 0xfc72f818100e2 0xbc19b805f07d6 0x20400d802b00ce))) (q (q (w 0xac56780808057 0xac3948080805f 0xcd440a805280bf 0x24fc4ae852f0352) (w 0x2ac10840538936 0x29d478c841e80cf 0x1f4c1cf827300ce 0x1dbc3b68abd0eaa)) (q (w 0x6041a580390ed6 0x2c8c07740718cce 0x2c7c03380cf1022 0x14c038898d1462) (w 0x1ca424d801b0156 0xbc0158abb0102 0xfc0408e5f199a 0xd2c077898c80e3))))))))) (q (q (q (q (q (q (q (q (w 0x2044591874100a6 0x2ac58f8067019e 0x1ca424d802f0036 0x20472f8ccd0056) (w 0x14e0388a6d007e 0x1dac3d6855b132d 0x1ee51489550696 0x14c65e80e3172a)) (q (w 0x12a43948ccd00e2 0x20401f8e5f0036 0x19a029c02f0056 0xd2c53d876b157a) (w 0xd451840718442 0x2ac0c0813100e2 0x25641548f2880e3 0x2ac0c082211336))) (q (q (w 0x2365aa855a80ff 0x1fc516898d04fe 0x32f40718b95174e 0xfc254833700e2) (w 0xac040801b0302 0x14e02f8053005e 0xb9c1728e171e49 0x321c5b08f450baa)) (q (w 0x32f40718b9500f6 0x103c057807107d6 0xac01780531b86 0xfc72f801b0952) (w 0x2b1454b402b8102 0x26cc03e8a62805f 0x17e04489b280a7 0x1c67c98abf1a91)))) (q (q (q (w 0x149c1d184290fa1 0x2ac0c0803500a6 0x260a029c02b0036 0x1f4c0d4876d177e) (w 0x17c29383a30fa2 0x6c055818100a6 0x20456780538056 0xd2c021876a80bf)) (q (w 0x2654513895314b6 0x10672d80408087 0x1bec5ca85150669 0x12a465e862f01c6) (w 0x604019899480f7 0x14c56787290036 0x14a019c0810056 0x3b6203ec0811616))) (q (q (w 0x35e406b83c104da 0x8643f2895d1432 0x3dc03a8431102a 0x6a43e8839f0ed6) (w 0x1d60c080ab0a4e 0x38c5ca849b0669 0x10403e8075197a 0x6c055803f0a4e)) (q (w 0xac0298acf0e52 0x39ca020c4a90102 0xa242978685066a 0x102403d89df14c6) (w 0x2dfc6a58b6d12ea 0x254c02180330936 0x2b3c02088d7132a 0x2ac0c0803f0e52))))) (q (q (q (q (w 0xac02980810036 0x298c038899e8067 0x2654757808c8083 0x1c60c08c188087) (w 0x1c4758849b005d 0x1ca40718b950086 0xd402f8041197a 0x12a401580530066)) (q (w 0x20400d80ab0302 0xedc145401b807e 0xae1c68393072a 0x2dea00dc01b0439) (w 0x14f421c402f81b2 0x2b7440f40338a9a 0x3a1c4ce80358746 0x26ec00d80d914aa))) (q (q (w 0x1066308202807f 0x10e4c98dfd1329 0x3b0c029c01b11a5 0x36401a405f8e0a) (w 0x1d600d804300e3 0x1ee4d88ec31365 0x1f64b98ec312e9 0x6c5c5807500f5)) (q (w 0x3a1c19140758e0a 0x1d44a889531836 0x397c00d839d01d2 0x105a01fc705007e) (w 0x3b0c4a9407586a6 0x2061578d3280ff 0x397c60d40899376 0x2044a0408d8e0a)))) (q (q (q (w 0xfc5ca80891716 0x26c403889928103 0x26ca067cdfd0036 0x204067899500e2) (w 0xfe01f8b950112 0x15c2040cec314ad 0x9ac11b40898a02 0x1f3c08280cf8742)) (q (w 0x34140ea816281a7 0x2b43d680d281af 0x213c3de8adb013e 0x35a069c0d91d56) (w 0x2652070cd05039a 0x281451c88d501a6 0x20a4044405f80be 0x1f1c08287ab09b2))) (q (q (w 0x1f0c04f80ad0f5a 0x3aac1f3884f0f7a 0x2bc5128a5101b2 0x28044688705066e) (w 0x17a044ca530036 0x25d202fc01b00ea 0x6c02f89731bfa 0x17e00d870500f6)) (q (w 0x6c4c98ca10111 0x2043828b8b1d86 0x6c03e87050036 0x86c198407d8e0a) (w 0x1ef43d687c901c2 0x1b445c589951d56 0x281451c88d512ea 0x1ec157807d14c6)))))) (q (q (q (q (q (w 0x1c1400d805f172a 0x254a02fc18b02f6 0x397c02f895116de 0x1c1400d803f142e) (w 0x2adc294845c807f 0x2a946ec86cf097a 0x7340ea809f0e56 0x2bbc6828ac71bfe)) (q (w 0x63c42387d10f5a 0x1f63d38b9480bf 0x1f203ac95100ea 0x1f3c56d80751d0e) (w 0x1d600d818f0746 0x73413c826b01ad 0x207c682805f01aa 0x6c51a8a011326))) (q (q (w 0x2b6c23d87d10f5a 0x17e0c783a30f9e 0x3aac4c6808b1331 0x397c67483eb1a96) (w 0xe8c3e78adb0e0a 0xcf44cd407d831e 0x1f3c56d807d1d56 0x17e02f818f0746)) (q (w 0xfc50b8075000e 0x27c082403f97a2 0x1f63fe8075858a 0x14a428c868f0d9a) (w 0x117464e888b0f5a 0x14a403e40818fa2 0x37fc37986f90d1e 0xfc409407d8d9e)))) (q (q (q (w 0x22636e8c7a807f 0x5e00b855511a5 0x2ca2045c60b16ad 0x1bec3108e0f057e) (w 0x3d1c36e87051cbe 0x2f841f3894e815f 0x26344cc849901b2 0x138419b8b6d16a6)) (q (w 0xf8464640d38dba 0x187404e8e0f01af 0x266c0788ce9056a 0x34343e1827b195a) (w 0x26540c780d917c2 0x1bec3828e5f01a6 0x155479180af055e 0x34e00d86dd002e))) (q (q (w 0x28a453384991b89 0x138419b8b6d16a6 0x3aac3e187c714b6 0x38636e855501b2) (w 0x383c017809d01ad 0x397c67482b50c3a 0x155437d8f230e0a 0x35e070818f0dba)) (q (w 0x35c686827b14d1 0x3aaa06bc0e1031e 0x35c06940e195b6 0x15547918b95015e) (w 0x1b7450b801700a6 0x142057c01b007e 0x63c3ea84770f72 0x13944d988471356))))) (q (q (q (q (w 0x26e46068ec304f6 0x26c43828e5f0112 0x1b7437d860b0036 0x4a40578f15136a) (w 0x6c01f8a170dde 0x25d40c7807080a3 0x6c4b987051d86 0x5c028896312c2)) (q (w 0x6c01f86dd142e 0x16141fa803a802f 0x1d0441b84db01ea 0x221c448888f192a) (w 0xec03e86f28077 0x58c39185690e8a 0x2b404f81cd0b9a 0x1ba01dc2c50586))) (q (q (w 0xea01fc18f0d1e 0x9e4135803f1712 0x204423403b831e 0x2d6201dc18f0076) (w 0x91434787fd0a32 0x215c5c4818f0586 0x63c13c826b046a 0x1d201fc6150c1e)) (q (w 0x368c3e84051908a 0x1be1c683a3172a 0x5c50b8729174d 0x24b4761892e802f) (w 0xbe054802e80eb 0x2b84021816100e9 0x1ec3828e5f0036 0x247203dc01b0e0a)))) (q (q (q (w 0x5c48f8b8b00e2 0x2e2c02f407d831e 0xec01f884680bf 0x260c0548e9b0fa2) (w 0x269c45a89ad0446 0x1ec03e852b00be 0x258201dc017142e 0xec4b18b8b02c2)) (q (w 0x5c50b807b00fa 0x2e2c017899e8077 0x63c01d89bd1272 0xee50b801700f6) (w 0x22201fc70500e9 0x24b449a89311e22 0xbc4c9405f8036 0x6c0b0804280eb))) (q (q (w 0x189c3fc80888087 0xa9c6928bbe80f7 0x10c4c5807d8152 0x303403d89b48087) (w 0x6c02189b11372 0x285c00b805f1716 0x34345ca40438076 0xc5c1a08dca80bf)) (q (w 0xd448e40818dba 0x63c06c805f0102 0x246c48f803f04f6 0x285c00b801b125a) (w 0x1d201ac0430076 0x60400d89b11716 0x13840178994807f 0x22c37d40758302))))))) (q (q (q (q (q (q (w 0x336c6b785150c7e 0x1f5c4c6883708ee 0x139403a8f3300fa 0x397c36e827b181a) (w 0x258203ac1810e0a 0x204c0c08075005e 0x10c01a803f1716 0x254a01ac03b142e)) (q (w 0x1f3c73b84e11afa 0x352c4ab83e703fe 0x2564674894b07d6 0x397c4a0801b12a2) (w 0x1fa01dc70512b6 0x1f4457786f90a56 0x254401d8613010a 0x24f4382895b0036))) (q (q (w 0xee00b80351232 0xfe23b83bd1add 0x2564606807b12a9 0x10e4ad801b12a2) (w 0x90429f839100c1 0xd5415d8b5f0dfe 0x18636e87051cbe 0x17c030802f127d)) (q (w 0xec4ae804304f6 0x250448c893d0302 0x6c01a895112b6 0x2e9c50b810d002e) (w 0x137c2a48040802f 0x13fc14a402f8916 0x5e400b4035837e 0x63c6994017942e)))) (q (q (q (w 0x2e2c4c18995055e 0x14c00b8b951bfa 0x5e50b810d142e 0x281a01dcc0d142d) (w 0x1c4409404189c2 0x285c01d8041031e 0x285c086801700a6 0x3ac26b4017974e)) (q (w 0xee49580d909a6 0x1b3c2508eeb09ad 0x5a020cdb501b2 0x398401d404395aa) (w 0x37fc020841d0c2a 0x9ac1d0403b914a 0x1b3c2b884d68083 0x13f426b405f8d1a))) (q (q (w 0x1bd437984bd0942 0x134c3ab882b00be 0x22e44e480d900bf 0x2b0c0208e871386) (w 0x1ae443a8881192a 0x1ce42be8705183a 0x18408d89a280c3 0x10c0c0817b0316)) (q (w 0xabc1184061802e 0xf9c4db40718da2 0x18542998d4b050e 0x2bbc6ff86f50de6) (w 0x26ac43a8877192a 0x247c01786b907d6 0x1c445b89a7135a 0x1843688ad50302))))) (q (q (q (q (w 0xbe00b857d0036 0x246c74387a712c9 0x2b6c56183a30302 0x258c35c88751102) (w 0xbe00b802f00c3 0xea03ac33d13a9 0x2b0c57780411d0e 0x21d44408877192a)) (q (w 0x1c1403880750d72 0x62c0bd81810afa 0x2bbc51e86f28077 0x184c35c88771d0e) (w 0x60401d89b9123e 0x14c017806115aa 0xf1c26c402f802e 0x118c26d403b878a))) (q (q (w 0x30a202fc05f08c2 0x10402f88b1054e 0x32545618aef0076 0x21d4440887715b6) (w 0x5ec0c580d90d72 0xee2be870515aa 0x14602881d50489 0x2b0c5918ad5019e)) (q (w 0x26b44c186b91102 0xee01d89a7116a 0x258435c80e110e9 0x5c017803b12c6) (w 0x137c13e81ea805f 0x158411b85990f1e 0xb8c546826b0562 0x15241d081ff17c2)))) (q (q (q (w 0x2b540b981811272 0x220456d8c951586 0x23a452386b910ea 0x25fc029801701b2) (w 0x273a017c02f137a 0x63c57180711d0e 0x5a01dc0170086 0xec021c9751aa2)) (q (w 0x8da01dc02f00a6 0x26545028a3900a2 0x2b6c6a4847b0746 0x2b0c0208b2310ea) (w 0x10c00b86b91102 0x1c409802f0076 0xf9c2f085c6805f 0x30c27181128077))) (q (q (w 0x14615c8b148087 0x2742029ced31229 0x2ee202fc6f50da2 0x3d2c79240619a96) (w 0x1abc15c85951eae 0x390a038c5530a82 0xae450b89710602 0x1d6038869f0d5e)) (q (w 0x298c4bf805312b9 0x21dc5618aef00be 0x14e4f586b91102 0x180c38c80ed0e2d) (w 0xbfc02986af0b62 0x3c9403a80fb05fa 0xda4038869f0976 0x15042a9805106a6)))))) (q (q (q (q (q (w 0xae428a85550a92 0x11a028c6af0ffe 0x31440786af0572 0x1843d9404780a2) (w 0x2cec3798bcf0c26 0x1b443e887d315de 0x22fc5e88b95022e 0x11c01488eb079e)) (q (w 0x1ffc2918e870d5e 0x1460118bda808f 0x9c6c282151155 0xf2c5dd8bd10046) (w 0xb540d08823142e 0x502029c0c50c0a 0x1ab42ea405f804a 0x1b8c370812680c3))) (q (q (w 0x25c04a834280e3 0x3c407a8009017a 0x331c36e800080eb 0x94c384407d8d32) (w 0x11a4022407f8662 0x2ac5df408189ca 0x2262b98f5a810b 0x3702045c1890751)) (q (w 0x14841d083a302ee 0x22462f8e16812b 0xccc0ad870a8113 0x33e5f685b6815f) (w 0xfa069c56709b5 0x60c7c0403f831e 0x1c1403d8e7681af 0x3ae1f3844681c7)))) (q (q (q (w 0x82a076c6470885 0x64201bc0370502 0x122c2cb857311de 0x18a077c4df0a8e) (w 0x187407780638872 0x137c65e8ab301f2 0x67409140ef8a8e 0x15cc29c86f7018e)) (q (w 0xdac1ac8f3914de 0x32f455986ff0c76 0x2a2c21b842d01de 0x3de2a384df094a) (w 0x25c207cc36b17a1 0x204c65786af079e 0x285c13d8ec70302 0x2e545f58c1d1776))) (q (q (w 0xb346e580f91772 0x1bfc6458355059e 0x32f406180c51966 0x316077854709be) (w 0x1c6409e802b1165 0x3d3424680630c06 0x27426f813f0b3e 0x5b438d402b8d5e)) (q (w 0xac1b88ac10c56 0x120c04140f98d5e 0x180c0318c071856 0x137c38d87190aea) (w 0x10d2041cab30a8e 0x19f207dc39700da 0x29a413d86bd1a9a 0x188407d823f1512))))) (q (q (q (q (w 0x3d34237857500c6 0xdc409f859f0b32 0x182c26f80f90092 0x8b42a386ff1566) (w 0x2eec26f8dcb142e 0xbcc31280628093 0xa9c4b140fb8a8e 0x25f44b080f9197e)) (q (w 0x1bfc04e8dcb0092 0x137c55980fb0a8e 0xac56080828093 0x1bfc35983270d5e) (w 0x137c55980fb0a8e 0x137c606402b8092 0x31a015c02b142e 0x1652015c02b0ce2))) (q (q (w 0x6c47a680630c42 0x1262a384df1566 0x180c38c869d1cf1 0x20c46d838e8107) (w 0x166424681dd0107 0x49404140f98b3e 0x188407c819d035e 0x120c07e84188107)) (q (w 0x20c0318c071856 0xac060804906e2 0x137c55986ff01f6 0x3dc0628cb30a8e) (w 0x1652015ccbd01de 0x137c2a384cf07b6 0x2b746af402b8056 0x18e3538ce88093)))) (q (q (q (w 0x4da041cefd0129 0x319c3848091037a 0x1fc0088663179a 0x6fc0498004812b) (w 0x319c19987090bfa 0x1f0a002c07f0022 0x2cba049c7c1020e 0x316756889715de)) (q (w 0x3be6af8c7f17e9 0x11c42ac80310809 0xc668c8b770e9e 0x3de15486d70685) (w 0x1ff2070c0e11011 0x3e66ff8167016a 0x7a07dc0a704b1 0xf6c68d401f813e))) (q (q (w 0x41e2fa834281fb 0xee0f28a930075 0x41a086c0c11425 0x111443a80fb0956) (w 0xaa443b8aef0dea 0x3ee4408b2315f2 0x1e41008e070389 0xb74198805d049e)) (q (w 0x1f141bd83a10746 0x45203cc2af1586 0x1bd404c84ff025a 0xccc02e83a31546) (w 0x2b0c03c8aef05be 0x220443b8adb06f2 0x1e636882af10ea 0xefa04cc9fb030d)))))))) (q (q (q (q (q (w 0x5d407841138356 0x7846f1411581aa 0x861f480210fc6 0x136434a84a31df5) (w 0x1fd4079802d0042 0x8606c817f022a 0x2b6c07881571519 0x22043a08875192a)) (q (w 0x137c764402d81aa 0x2b0c04140d58916 0x20e43b8aef1102 0xf2020c0411f55) (w 0x1b3c24e403d9b9e 0x4666f88e3a822b 0xb2a07cc10501f1 0x5605c8087002a))) (q (q (w 0x199463e83dd1bb5 0x9fc04540878476 0x4162928bf48117 0x25208dc3651be9) (w 0x335c23e40958dae 0x22621b80888247 0x31d437981cb01f5 0x2bbc4408b230da2)) (q (w 0x29c07c40fb90ee 0x23c2a48a3681f3 0x237c31f8f0c811f 0xa401387a90e0e) (w 0x4b61948438824f 0x22045618d491775 0x4c64738a070d72 0x1bf474f8b090259)))) (q (q (q (w 0xaf4098834f0dfe 0x1ac032806d0516 0x4b645b86ab0d32 0x239c09682b711d5) (w 0x23bc50385670d56 0x194036828b0c7a 0x22dc012802700d6 0x228c1828000825b)) (q (w 0x1b4145863d025a 0x94013806b00ca 0x234a096c8b71e76 0x30743f581318242) (w 0x178c35b888103ee 0xc245dd88b31156 0x64451830505fe 0x18f447788c3119a))) (q (q (w 0x1ac43d98025004e 0x4ce79d86ab11ce 0x3a2419482290871 0x1b41ad8b33067e) (w 0x14cc2d088bc826f 0x23342f083e7050e 0x4f641f8c951186 0x232426f8ba311b5)) (q (w 0x31cc6b48445027a 0x8c094813711d6 0x6c51b857d0052 0x21d4032806d00d6) (w 0x2eec35c887715de 0x4f62488c1c826f 0xaf45dd88e7026e 0x94013863d11de))))) (q (q (q (w 0x4cc35887b30d32 0xe405041378d56 0x21d2050c1ab07ce 0x22ac2f186bb1bbe) (w 0x239c09b8f3b0606 0x1ac43d9812d0d56 0xa2c31e88ef0d96 0x9c035806500da)) (q (w 0x279447188b7004a 0x21fc3dd80a11192 0x22ac2f181330d76 0x1aac4738f3b0606) (w 0x11ac0d586b10f66 0x94013863d0e4e 0x22dc09b83e311d6 0x194036828b025a))) (q (q (w 0xf8c475808f00d6 0x22cc1ce86ab11ce 0xa2c096813705f6 0x3cec035806500da) (w 0x35ec464408f916e 0x13243fe84df0c9a 0x148428a85310d26 0x28dc6b48db9197e)) (q (w 0x233400c86cb0ce6 0x1b403580651186 0x22045918875107e 0x1aec43b8aef157a) (w 0xa18bc6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139653010686105),(1,123153825833025),(2,520003631430196627102848615857486347542534),(3,2064508),(7,8523808833),(9,69825498374169),(10,12545173145333883379717),(11,1148483880039546905),(13,5704785945),(14,11437481281888174137366),(15,169328347652115),(16,31243054494590179717076945435104293165068768673798),(21,1139534415078695038),(22,1697887298169020436),(23,631425589077569216715839307801),(24,2010713477733749756236939298836745119632765311723065458694),(25,1053966022695166087),(26,15453614196507515082059636612289052676),(27,89464680084057713459642385),(29,108210298381827195718262825),(30,435577548130441502155094527714906496712710),(31,500938018321198563979774007841578597875737),(32,517282369375152203173858713549391091965958),(33,68009936495060139323367560),(34,75264081839173659937538200),(35,77078319118813097593380985),(36,1445712108926181417),(37,1531277205324406804),(38,106394807025368205200441376),(39,66498742336049359281397801),(40,12349415559),(41,74961518342867328882155673),(42,121506505031821),(44,1139527815995498653),(45,1711436583582261277),(46,96725650673923516201844767),(47,972878684850651271),(48,140203236311206),(49,140204444393673),(51,1531292598487195673),(52,66524144902164),(55,77076068480896225470062624),(56,139105066533019),(58,562192998731489951296275022288480312172566),(60,62642404902176936962846449503849340934),(61,9408979020804116914389),(62,9335183041705587179673),(63,115464000900499602628034607),(64,9187509990133503164568),(65,933444572722355162153188827142),(66,10330613577174139248665),(67,626466878999102119137745543316),(68,77078356160951372085993691),(69,11806425167262682259485),(70,1148554809278374072),(71,9113547342662441844790),(73,11474338736290906054694),(74,4259869779082362584854504896625700583462051846),(76,435612939211224768873209418580099483213830),(77,37782732329132242936193065),(80,2509119696616365053524067539496359574058016788),(81,66524010487827),(82,62642445469470210956024119208540569606),(83,169330495365139),(87,115464000900499602628034591),(89,16912474177),(90,208915598630997),(93,1139536614571597997),(95,86321931657268),(98,69827377766429),(100,1711436585461522509),(101,4612235508165166907412),(103,1121523314231615656),(104,140203907399782),(105,1540300898059206678),(106,8892362091552025682118),(107,4686035998008269840409),(111,210015244501051),(112,187470423957529),(113,9408979025202968830165),(114,2150158270771006118235230364327970),(115,55617303037778584380014728),(117,31435871668052555433558038),(118,38388006967749042185756720),(119,37782732306599950879727657),(123,15237582615918338859061),(124,63144577091452131050422632925630611460),(125,62642404813038000136627992371365199876),(126,8449622212786611527828),(130,1711436584387780667),(131,15237560103969193869362),(134,626464158657663481803384758412),(137,8301904131263823216797),(138,68725584338964),(139,175926222889001),(140,1121497470674411605),(141,1139548160450371757),(143,9335038892430503157908),(144,8523522113),(145,616568496988356705201083523177),(147,115459167889583840751919198),(149,8670816494189718904986),(150,9113700483191714299958),(152,14228119617),(153,74659471251823266655952920),(154,5760788691961624654865603942916122),(155,74659471260832115446964359),(157,6789090952340601839637),(158,85770027671577),(162,64079857652130375701569671),(165,56826376431345803499569292),(168,119997251088368065889673222),(172,427414925790639929659021419506189495140375),(179,1711436583582408749),(180,314468810017930061360973086726),(183,9408965512754617909466),(184,1387155418165714969),(191,10330361344806667583505),(194,589382020818824303714407374620712511971334),(195,435612938825829275540284432597376827564038),(201,136903694680190),(203,53171270007002193323556708665327460358),(204,13909930495852745277549),(207,563016479579480093),(211,563017031751630940),(214,16040943845),(219,572024231006445671),(221,69218973125754597615665304),(225,572010482949873689),(232,563017031751573589),(236,139103321939996),(245,10847144907794660253730),(250,1121523314097307816),(251,1072079650509884784176798081030),(264,1531292598487195668),(285,1139539913710731452),(286,119988322805682997972582406),(291,8707786544080223551645),(292,3137913),(294,136904298651801),(299,34155733486834876093431840),(305,1582191373794627735529869023584265),(311,13577312601638340780073),(314,544982287713189913),(315,37783433377475084706750505),(323,188022730219590),(325,837765198806908986),(328,869295894763479206),(333,563016480385048635),(336,208915733127260),(356,1387141124380196884),(375,855785096552431766),(391,1085473625216458918),(412,139102986404027),(413,2679079),(417,1860053722890649650),(424,8892344075503711551645),(441,118761216090247),(444,3383611),(448,9335178527111715979421),(451,14130642861308592693321),(470,113944136488027611631886342),(481,170436785004566),(485,1613958),(486,1531274456545533971),(491,1459208065542299652),(495,116561924391109),(496,125358017413317),(500,179227241021511),(511,1720444884832075873),(540,128657491853447),(543,1531270608053706772),(549,118788399055730829789544452),(551,524947030216845904905967476884),(553,3539065),(555,56825859922511189674983568),(565,139652943790238),(584,66524815794201),(585,1008921229187940496),(586,1697253593662491852804),(587,207264116547604),(610,2211045119104011747347490360803356),(622,544988885588189201),(633,119997251088368065889640454),(644,63140905975317195086882775011005145116),(645,1736904),(649,8191345281055881388189),(653,1585320401255530525),(656,208915598630941),(657,959367338091978909),(665,2150173130585465956269840052797468),(666,7859258844035113263252),(667,170159296017521804134466056760737304461316),(685,1387155418434150425),(699,123160269373598),(700,139653010940062),(708,1540282755311919129),(714,228),(721,255045572327589054522597621764),(726,132506520682669),(765,15237510563273177186354),(771,900812293511520361),(774,208915598811243),(779,277331515939624790701357154348),(780,1148547113099509926),(783,1144045712696983726),(785,1080995317913796782),(798,1148520721598955670),(814,1148557008569901229),(816,9187491964736656031880),(818,1139536614504374429),(824,1148557007496159389),(829,111225344864159682557190192),(833,1139539910891774092),(840,175932329959449),(910,66526628192276),(911,140203706269886),(918,14794586003383372529668),(921,1107994371125469286),(922,4464621025928092917792),(928,3547417),(934,9076622342513851834518),(935,14462598659850004201478),(938,3481929),(941,1703885825068828578298268649308164),(959,3547421),(961,1387141124380139545),(963,1130522268021661844),(971,3449129),(972,257507548283359593711190442004),(979,170428262178841),(982,3416373),(984,103366442524693),(985,1884262),(988,3481969),(989,3514697),(998,463910897484898329),(1006,33249297426078882108686377),(1007,3252549),(1018,4464440851152175808532),(1021,127006882062505),(1022,14610298737421724516418),(1024,163421384845592134983488684036),(1037,170427993727014),(1039,170427993726998),(1046,7969930299079226622021),(1051,3514721),(1052,119697676230353639839383581),(1054,1112493574183149722),(1055,3383655),(1059,1441205211434975257),(1067,262472608284849956899566780422),(1075,2292179711696774761222180664901661),(1097,572019281996030025),(1107,292763116193030185),(1129,1736788),(1150,136903694753975),(1152,11400524733449293209620),(1203,1387155418165714973),(1221,1474612),(1224,3023169),(1247,11843318661460032880688),(1266,8892344075504718520480),(1279,136905708019895),(1283,1835104),(1307,954858789118541908),(1313,1720444884228038715),(1317,210015244525627),(1344,96722035251743392795787329),(1347,175929444278317),(1350,1540401503171698710),(1351,1540401503373025311),(1352,1540276157235519513),(1356,869295895300423853),(1361,563017031751663720),(1368,9335178533710396399797),(1369,1139548160517742805),(1370,815249400431583380),(1371,2150158270771006118228631549427716),(1373,16980517093),(1374,3416405),(1377,3547457),(1379,169328482099220),(1380,92919873732657),(1386,8120705056),(1388,1638472),(1389,3383607),(1397,1148554808472903833),(1399,3416445),(1404,169328750534676),(1405,17114800312),(1409,9076626847213796245656),(1411,4464580472638108049433),(1414,1387137825644060713),(1415,12987070831177568092189),(1416,846776247090618516),(1418,959370086871089309),(1421,1711436586065502237),(1425,3547445),(1433,9335178530960543547549),(1434,66526628192324),(1437,3449209),(1440,3383679),(1456,16711999672),(1458,140204713017532),(1459,1139548158973935773),(1462,16711999704),(1467,2150158270771006118235229424582662),(1478,8892199939422498898056),(1480,68009493813736415738118280),(1482,1523770),(1483,206716307120231),(1485,136903493427353),(1488,136902688047257),(1491,1376296),(1495,7121222428107295891592),(1499,7121258459103539544200),(1500,1966192),(1501,1572928),(1503,10330613560679719968788),(1505,68010047216041584393093256),(1508,990912329042010260),(1509,1139548160852983981),(1511,206716307038249),(1512,1409068),(1514,3468357198620704030740),(1516,16980418604),(1520,170427993702425),(1524,1387138925356941332),(1525,1245208),(1530,208915598639163),(1534,1148557009375518910),(1541,139104396026052),(1544,4464580470439084851220),(1545,5132016670342313305401236894490772),(1546,75263491412734719762284680),(1547,3394583760614417907741),(1550,1277980),(1553,1139548157631504477),(1554,1139548158973976733),(1559,65289853292827638014066824),(1565,210015244730465),(1567,68010047053911997807755400),(1568,8301940138067320078360),(1570,66524815949856),(1579,208915598639155),(1581,68009493651589786521206920),(1587,1414200105942532138),(1589,12101532526851584983057),(1591,175926222659593),(1593,208915733127276),(1594,169328750534692),(1601,21476155457),(1603,16980467941),(1604,423388948212531220),(1605,1139548159443738805),(1606,1139531116543770772),(1608,121506639347867),(1609,175926222905385),(1610,3383639),(1618,1396172513025081385),(1619,1387141124380270633),(1623,544997681681211424),(1625,2080894),(1630,16980598910),(1631,66524010659860),(1633,12544168821175362166809),(1640,136905708085401),(1644,175926222757913),(1651,175929444278313),(1652,136905708183753),(1654,1121531561441042585),(1655,1121531561441239193),(1668,136904298799288),(1671,12544348973407935283220),(1674,869298094457921684),(1675,111225344864155832655814697),(1680,1112510068736827588),(1681,136903694753961),(1686,2398292919958219440136),(1687,102816485318804),(1691,869298094323605652),(1693,1711436584387567645),(1694,544988886930464797),(1696,3394583760614417907732),(1700,175928370536473),(1701,140203907670214),(1704,66526963572761),(1706,210015244755038),(1710,188022193176598),(1711,1396172513025105961),(1716,69827377963100),(1718,186923151433748),(1719,5172633493308537641615927313563680),(1722,1697925785170124868),(1724,436895896656298013),(1726,175928370536477),(1730,66524815925289),(1740,1540401503171698713),(1748,8782476496976976179004525519249414),(1750,12987016787982039982112),(1772,980563363679120083354257047618),(1774,1148554809278111897),(1779,136904701427878),(1780,12618036863913096044569),(1784,69827377766485),(1788,15973802119),(1793,170432557146137),(1798,959366238379024541),(1801,4612149939770501816361),(1802,9076883580983415718054),(1808,1878069769794969629),(1816,1139515171880214682),(1821,16711614590),(1825,1107986675685277831),(1832,196),(1833,12148170810),(1834,15369568341),(1839,16712130686),(1841,84631744164045148257460246),(1847,99516339626008),(1848,99516339626068),(1850,12148170806),(1851,16711876734),(1859,117110539198621),(1862,103366240927802),(1871,139104999809212),(1877,170427993727001),(1889,136904298897534),(1895,572025880273756189),(1896,1396172513025007638),(1898,21476286529),(1907,77078282130753756113256606),(1908,34156213156227836360917024),(1914,1139540462862295213),(1918,1711436585461456925),(1927,9076640358562769715350),(1933,139104127590444),(1937,139102516633757),(1939,1148557007495995549),(1942,1139548160047554717),(1949,104465954168967),(1954,1148557008570163405),(1959,121510330073116),(1984,4686035998008269864989),(1997,175932330221633),(2000,86321931657300),(2001,207268411613249),(2004,1441187617906696224),(2011,210019204194401),(2014,139102986395805),(2022,66526963572765)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1186035 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd3c37f8c911079 0x307405480a111d6 0x22ac459808f018e 0x3a409b830305f6) (w 0x23bc79d812d0266 0x194036828b0c7a 0x1a6c012802700d6 0x239c35887b30d32)) (q (w 0x2b52047c8b70d56 0x94271811102e6 0x2faa050c8e70046 0x4c405080c78922) (w 0x4063412d91ce 0x239c4778bbb025a 0xc5b38a36825b 0x2eec036806b00ca))) (q (q (w 0x30740ec835b11de 0x2eec0598699025a 0x1aac047837705d2 0x1b4145863d11de) (w 0x94013806b00ca 0x13146394003916e 0x230c46681291ad2 0x30ec43b8aef0036)) (q (w 0x1c24326870b0ada 0x3c35c88751682 0xbe436583771776 0x9c31e88ef057a) (w 0x31c007408f804a 0x23c2e988de8167 0x1c2431f80b3183a 0x2fac35c88751682)))) (q (q (q (w 0x2eec00786cb0052 0x23bc15e82f906ee 0x23e01280270c7a 0x1ae444081f70149) (w 0xc242be88b31156 0x23c07480010e9a 0x230c46680190d96 0xddc5dd800f1e1e)) (q (w 0x18f447782bd05f2 0x30ba047c025004e 0x22040fb8c1d034a 0x22cc45584e30d72) (w 0x43a683090262 0x8c46188cd0032 0xddc5dd800f1e1e 0x18f447782bd05f2))) (q (q (w 0x28da052c025004e 0x2945f5801b1e46 0x9c17c83771776 0x1b403582bd004a) (w 0x4f404788eb00ca 0x2eec00780a517d6 0x23bc15e82f906ee 0xc01280270c7a)) (q (w 0x1b403580650516 0xc244554003916e 0x2e40d280fb0212 0x32fc35c8c1d013a) (w 0x233400c8025033e 0xaa445b80231186 0x61460e408f8006 0x5cc0d2805d1926))))) (q (q (q (q (w 0x220408583791586 0x32fc35c809d10ea 0x230c4668019004a 0x138c36882a90046) (w 0x22ac18480a0814b 0x23c51b86b3014a 0x22dc012874d1166 0x1ac4758003004e)) (q (w 0x41a047c06500da 0xf46498b77012e 0x230c466801909ba 0xaa41bc805d197e) (w 0xc2476a820e807b 0x111428c803d1156 0x2bbc63a86f30dea 0x220443b8ac31646))) (q (q (w 0x23c50386b910ea 0x22cc00186d10046 0x9c45b80250e9a 0x4ec57c403d91d6) (w 0x945618b230746 0x305451b405d8046 0x9469d8105183a 0x1b403580650046)) (q (w 0x23c02e8890811f 0x239c186824d140e 0x943a688b3007a 0x23ac00188b7004e) (w 0x23e2fb8dd8807b 0x1eb4577833109e6 0x1f3c3e8806f06f2 0x22cc6a4818f002e)))) (q (q (q (w 0x23415282b9140e 0x640128b0305de 0x22dc01388c3119a 0x28dc47580030da2) (w 0x1ac01e8beb0036 0x3c659806500da 0x23c379406f8d66 0x1eb4577833109e6)) (q (w 0x35243e787d106f2 0x1b4446188cd0032 0x36a2047c0030552 0x28646188cd0032) (w 0x28dc359800f1d85 0x194036806b0036 0x22cc5f5808f11ae 0x22dc0378301002e))) (q (q (w 0x32cc01e8beb11d6 0x170a037c6b3001e 0xa1c29985a30be6 0x1ecc46483e70bc2) (w 0x15f446d87fb01fa 0xa446188cd0032 0x1b40358a37116e 0x21d441f8c9500ca)) (q (w 0xc3c18c1d088a 0x211a047c8811646 0x2b40478a071592 0x32fc00f88ab013a) (w 0x9c01182a90142 0x22045618b230036 0x21dc57786f50de6 0x1b444738beb0d72)))))) (q (q (q (q (q (w 0x11c348408f8006 0x22cc73a82f90732 0x1ae44408ac3011e 0x6c51b806f11ce) (w 0x941ce803d17d6 0x1b40358065004e 0x23ac001832f116e 0x39d417d8e42807b)) (q (w 0x16ac46d4047916e 0x2bbc379860b00df 0xc1c47386b910ee 0x23e00186d1116e) (w 0xccc057803518e9 0xde45a08b230662 0x220405480ad013e 0x1ae465f8d6910ea))) (q (q (w 0x1b44461801917d6 0x6c446b40358552 0x2745a081091876 0x9435c8cbf10ea) (w 0x31460e409f8046 0x2860d881a3140e 0x37c40628fa11839 0x1bcc11980e4814b)) (q (w 0x1fc0e385ff0592 0x3dc5918aef0662 0x220443b83791682 0x1b4446188cd10ea) (w 0x178439940b38552 0x32c29680b30d6a 0x2324469849b022a 0x29446b8b9109c6)))) (q (q (q (w 0x2840848111013a 0x9c0118025006a 0x239a01ac6d10052 0xe0c47780350d82) (w 0x9c012808f05de 0x22fc02388b3116e 0xd600188eb007a 0x236a01ec5e3160d)) (q (w 0x2bec473408f9576 0x188404484388143 0x6c7618a368113 0x296032806d00d6) (w 0x17ac01f8991108d 0x20447188c904fe 0x28dc45586dd01c6 0x1b40358beb0036))) (q (q (w 0x29450388db00ca 0x284186830b17d6 0x32cc5dd88b711ce 0x3e8c35e403f806a) (w 0xd445b832d00b2 0x20601f86b31776 0x329c5e88f2d1f35 0x1ae44408ac31646)) (q (w 0x9c012874d1166 0x29601a8003116e 0x181c0dd807b11c5 0x236c05280810bd2) (w 0x1b745dd802903f2 0x1ee01a803f1966 0x22ac1848d5117d5 0xfc5dd88b700f6))))) (q (q (q (q (w 0x236c7968bd080f7 0x30744408b23194e 0x22ac69e86b90103 0x228c3a683091166) (w 0x9403d88d30036 0x2eec00188b7004e 0xfc01a8cb30dba 0x3d1455d808880f7)) (q (w 0x22dc45588db0ff6 0x32cc36e80291566 0x1643484089806a 0x1acc45b8beb065a) (w 0x1af44408ac303f2 0x23245dd80890bda 0x1ec46b80350056 0x3c6c46d4059807e))) (q (q (w 0x1d3445982a9161a 0x1af44408b2300b2 0x2acc46480890bda 0x22dc01380250056) (w 0x235c01f86dd0006 0xae659803500f6 0x32fc35c80b70101 0xc2445988ab0552)) (q (w 0x234c00d88a30e9a 0x22dc01380250056 0x32cc36e8bbb0006 0x114a015c03f006a) (w 0xc00d88a300ba 0x16645b82b91166 0x3c9c45588a7115d 0x99c0c08c1d041e)))) (q (q (q (w 0x1741d083a317d6 0x28dc35c88811586 0xa9415c88b300b2 0x32cc01f802b05ea) (w 0x1940138023004a 0xc45b806d00d6 0x12015cbbb006a 0x319c1d08c75045e)) (q (w 0xde45a08ac31646 0x32fc35c88751102 0x3c36b88c30032 0xa9415c88b3000b) (w 0xac382839905f2 0x1ac01380251776 0xc19788b700da 0x2fac13a88e68057))) (q (q (w 0x238a01fc305060e 0x17643d98a43011e 0x1ebc5a087090c7e 0x1b5c01a80290ab6) (w 0x11c459800311a6 0xe1a02cc0270056 0x35e461d8c1d1846 0x13c450388c90ace)) (q (w 0x9401188fd0cc2 0x4240d18c1c80bb 0x239c65f809d016e 0x8c02c88a300ba) (w 0xbd435086d7006a 0xc15488d3007e 0x9401580471166 0x22da02cc027116e))))))) (q (q (q (q (q (q (w 0x32fa02ec02b13fe 0x27c451407b8152 0x22cc6128c1d00f6 0x9401382f50d42) (w 0x2f4404388da8103 0x2744408b23194e 0x15541548cbf0d72 0x2fac03d8c1d06ce)) (q (w 0x20418183051156 0x22dc02c805d11ce 0x11c45982a9006a 0x16600186d70056) (w 0x49a02ec6390871 0xfc46940818492 0x11c45982a90ce2 0xe0c79d80350006))) (q (q (w 0x22dc02c802b1966 0xd403d8c1c806b 0xc141838beb11ce 0x16465983831e76) (w 0xac02388b30552 0x2faa015c003116e 0xc1445988ab007a 0x1ecc00182fb0606)) (q (w 0xac35588e70d62 0x1ec5f54035916e 0x1aac47380030552 0xaa404f88b70056) (w 0x23bc36b86ab11ce 0xd4001802b0d5e 0x14bc0d3403d916e 0x1aac47380c311a6)))) (q (q (q (w 0xac35788ef0dae 0xf44598003116e 0x5fc3288168808f 0x2d043a08d550e12) (w 0x21d444085310c1e 0x2fac35a81a71546 0x230c00c809d008e 0x1ecc2f180030dae)) (q (w 0x239c35788ef0d62 0x11e45b802b0d56 0xeac35a81991545 0x23bc36b80471a2a) (w 0x9c17780030d5e 0x1aac47385e3004a 0x22bc45b86b10f66 0x22cc015869d1532))) (q (q (w 0x23aa01ac035007a 0x1a6446d80351562 0x307401e88b30056 0x1aac5e788e6806b) (w 0x22dc01586b10f66 0x238c52188991676 0x23bc35887b3006a 0x22dc001802b0d5e)) (q (w 0x6dc18788e2806b 0xf445980351156 0x1aac47386b10f66 0xac35788ef0dae) (w 0x307445b80270006 0x238c0408b96806b 0x281c21c85670c3a 0x1bfc74f854f0a86))))) (q (q (q (q (w 0x1ac43d986990dfa 0x23bc36b86ab11ce 0xc45b802b0d5e 0x239a01ec03506ce) (w 0x22dc01586ab0d72 0x23241f38c6a808f 0x125446d83d107b6 0x2b40e58515099a)) (q (w 0xa8400f8a37013a 0xb1416180af00fe 0x2c8c57787bb007e 0xaa42f183791682) (w 0x21d4440887710fe 0x1ae445988ab17d6 0x19417d8303060a 0x1ecc34d806d00d6))) (q (q (w 0x23ac00186d70d62 0x239c35788ef007a 0x7e45b802b0d56 0x145405980bf009d) (w 0xa84254849b02ce 0x22bc0a58509013a 0xa7414b80571156 0x19446188cd0226)) (q (w 0x2bbc094832f00d6 0x6ac1a8856d10ee 0x35542b08c3b11ae 0xd402388751682) (w 0x1b5c00f81b711c6 0x23ac00186af11de 0x1ecc35588e7007a 0x7e45b802b0d62)))) (q (q (q (w 0x5641a185bd1ab9 0x111428482a90936 0x1bcc15088af1166 0x15b400f836306be) (w 0x2bbc6aa87091876 0x21dc1bc8c951682 0xf4475804710ea 0x230c46680350252)) (q (w 0x23bc36b86b10f66 0xc45b802b0d5e 0x2eec1548004803f 0x1abc4778003003e) (w 0x2f42002c8b70056 0x361451b8c1d0a46 0x2fac455801b19b2 0x1445982ff05fa))) (q (q (w 0x239c03288811586 0xe6479d8bbb0d56 0xac357806b003e 0x22dc0368003065e) (w 0xac35588e70d72 0x37e446f4003916e 0x188429f8438800b 0xd845b286ff1d3e)) (q (w 0x17a00fccbd1966 0x22ca015c0c3062a 0x2b24622403580d2 0x9c0d18bbb064a) (w 0x5cc02f86b305b6 0x8c012809d0216 0x182c09a403d8006 0x14ac41c8569023a)))))) (q (q (q (q (q (w 0x19744758b0f1a76 0x54446d8bd10eee 0xebc1d988ab161a 0x6e4051851b0636) (w 0x233400c803d183a 0x281c03580651186 0x22043bf8b23054e 0x21fc41b887715de)) (q (w 0x17c00188b30d72 0x9404e810b02e6 0x46c21c403d8046 0xf465f403f8a7e) (w 0xf600188b3054e 0x154402a86830871 0x189402e404780ca 0xa023c0471dea))) (q (q (w 0x5cc026404f80d2 0xd3c027809d0216 0x8c0128ecf11d6 0x37c145887f106e) (w 0x1b435c88751682 0x42a026c06b00ca 0x13460e80c10346 0xf447780010ace)) (q (w 0x281c01180251166 0x1367d488ae807b 0x22ac26486a31c1a 0x13e35c88811586) (w 0x384c1458e530255 0x13421c86190f66 0x50c2a0813911d6 0x13c28a85550aa6)))) (q (q (q (w 0x40dc88811586 0xc440b986b91776 0xac02f810b1156 0x8c012803d0186) (w 0x1ac0328029004e 0x238a015c00300da 0xa6c4758caf1796 0xda416b86a11ca6)) (q (w 0x17c18a88ab1776 0x22ac02682c1017e 0x6e405f805f062a 0x234c035806502e6) (w 0x220456182c10056 0xf65038bbb0d72 0x27405f804b1839 0x21dc55e803d0216))) (q (q (w 0x281c01180250d72 0xf6160802b11a6 0x27460e85270e39 0xc44088805f0346) (w 0x281c0118025007a 0x2eea01ec02b11a6 0x149c60e81a315aa 0x5cc01588d3140e)) (q (w 0x170c2fd81968097 0x16b43d988af0b46 0xfc446d88e31a96 0x1044464873507f2) (w 0x2cd42b183d10876 0x68c5dd80010936 0x2e405b846f183a 0xf3424b85830b0e))))) (q (q (q (q (w 0x233400c81730096 0x281c01480231186 0x2b0c43a883f054e 0x20dc43b8abd1102) (w 0xf445986b910fe 0xae001802b11a6 0x18d411582470871 0x2f4411d80bb0cca)) (q (w 0x1b445581cf11b6 0x13604e8ac68097 0x2204591802b0216 0x9401e88b30d72) (w 0x2a32015c0030046 0xc06c80f10afe 0x1d0443a8c9515b6 0x189402b403d9102))) (q (q (w 0x23aa027c4590872 0x2142928c1d1f7a 0x15628a8a070006 0xe8c718837d117d) (w 0x4a4295812511d6 0x15451b80bd1792 0x3d4004872d0ebe 0x15fc65988b30516)) (q (w 0x3aac15882b3055e 0x645f08d990026 0x1b403580651186 0x27400180d90a2a) (w 0x2b6c503803d140e 0x1d045618875192a 0xac5f586b91102 0x15662b8be0807b)))) (q (q (q (w 0x2bbc56d8c8b11d6 0x2c4459801b117e 0x21d443b8abd1ada 0xb7a02bc0030d72) (w 0x166577800318ae 0x150c21c862111b5 0x1644758b650aae 0x159c1af8cb300ae)) (q (w 0x162460e88bf1166 0x21400d8d6d0162 0x21d464a8adb140e 0x21dc55e88810e82) (w 0xc06c803d0d72 0x236a02bc02b17d6 0x394a00fc705003e 0x7c47582d717ea))) (q (q (w 0xf435c887715de 0x1b40358057146e 0x34ec60e401f80ca 0xd841af8b9511d6) (w 0x4c47740578692 0x2bbc5038057003e 0x2fac00186b910ee 0x1704002401f8056)) (q (w 0x22ca002c3ff0c7e 0x2b6c45f801f1d56 0x2fac00186b910ea 0x93c3a7401f8056) (w 0x1dc171844b074e 0x3c407a85870012 0x36400f818f151e 0x281c46188cd0032)))))))) (q (q (q (q (q (q (q (w 0x2b0c43a8c9515b6 0x21fc41b88810e82 0xc0158beb0d72 0x2b1c459401f807a) (w 0x27401a800280b3 0x35b47388c1c806b 0xd404e8003177e 0x2af44408741140e)) (q (w 0xac5f586b910ee 0x70c5ca4035807a 0xc37286eb11de 0x1bb43c3843880bb) (w 0x70c2c4828b146e 0x1b403580650ace 0x23aa034c05d0006 0x1b240348cbd0dea))) (q (q (w 0x2bbc01e8035003e 0x1ae443a8877192a 0x7e503802b17d6 0x34ec1ec85351839) (w 0x1b9c4758b950872 0xae34f86dd0dd2 0x1a543d985c105c1 0x34c31f84d70ba2)) (q (w 0xac47783ff0ace 0x9c34c86c900ba 0xb82015c00301b2 0x135c34a868d000a) (w 0xc06c856701a6 0x9c03088de800b 0x15c69b40358052 0x30440c788b3117e)))) (q (q (q (w 0x1d04004800b01e2 0x1ae443b8aef1102 0x1a545f040098006 0xc35c887515b6) (w 0x302c0178bba8017 0x16b415388b3061e 0x22ac47183db05c2 0x178c2ed85950b76)) (q (w 0xbe00182db004e 0xc46188cd04c5 0xc0f48034807b 0xfa419d81ea806b) (w 0x14ac64588ea80bb 0x161c03a88bf0a2a 0x63463780770ebe 0xbc00484950e5a))) (q (q (w 0xf4455803500ba 0x1a4c15882b31166 0x2f8475582e30d1e 0x20dc56188c30032) (w 0x32cc25483ef10fe 0xac4408741000a 0x2b6c5a0887715de 0x2c26b85691522)) (q (w 0x1acc00f84fb09ee 0x1ae443a8c9501b2 0x26503800317d6 0x21d456d80550005) (w 0x15fc35c887715de 0x63c45f867111d6 0x3d40c18c1d1966 0x36400584d70012))))) (q (q (q (q (w 0x1acc00f800509ee 0x32545a088810e82 0x2fac35c887515b6 0x162002c003140e) (w 0x2745df8c1d1ce2 0x1acc27b84a9000a 0x1d04591801f140e 0xc5f586b91102)) (q (w 0x8c14e8212800b 0x84c3034009804e 0xae65e8c8a8017 0x14061831105b1) (w 0x2cec00586b4805f 0xbc02b83b1111a 0x8c01283110212 0x7c2738a07004e))) (q (q (w 0x14a005c0050186 0x9408481b90286 0x30c03580650046 0x15042a98438805f) (w 0x2e5403c88ea806b 0x62460e835306da 0xc54455803b0746 0x230c4668019005e)) (q (w 0x1400f84e71192 0x2b0c43a883f15b6 0x281c5dd86b91102 0xbe00186b30016) (w 0x182c23b827f0cf9 0x1b745fe870111c6 0xe5c6be88eb1e9e 0x233400c832f00f2)))) (q (q (q (w 0x2b0c036806b1186 0x1ae443e87b91102 0x237c00182db1776 0x22ac303803b1d1a) (w 0x30c00f84e71192 0x20fc56d80050002 0x2c50386b910ea 0xbc588802f0006)) (q (w 0xb0a005c0050186 0x233400c8cbf030e 0x2c8c56182a71186 0x2b6c5dd8a8f1102) (w 0xbe35c8875192a 0x281c001800b1166 0x233400c8536807b 0x352c47140539186))) (q (q (w 0x2adc01d8efd11be 0x230c46680191002 0x21d441f8adb0052 0x1bd43668ecf1966) (w 0x28c29586f900a6 0x4443b8aef0a42 0x2c8c15382c3197e 0x15600186b91102)) (q (w 0x72c455831b0521 0x1be40298bd100aa 0x9c29585210146 0x1427388c9140e) (w 0xf443b8aef003e 0x220459182c30022 0x22cc1538cbf0d72 0x19ea029c0030016)))))) (q (q (q (q (q (w 0x352c2e888e30c7e 0x7ec2b38cb30d5a 0x25c04882e109ae 0xec0e588df0eb6) (w 0x39c18d88ab0c0e 0x440298c1d0346 0x6465f82c3013a 0xa401380231186)) (q (w 0x3a450382db00d6 0x1427388c90952 0x325456d82a7003e 0x22045918875107e) (w 0x22cc35c887d0f72 0x4601e80030016 0xa2c599811f009d 0x23bc0a68a4b00e2))) (q (q (w 0x68c3388555021a 0x1b403580650182 0x323405d83e08077 0x11e023842d0a7e) (w 0x1b7437f8e9f007d 0x11c5ca8a4b1966 0xc6c10a403f86ca 0xfc4578b0d1156)) (q (w 0x281c01380230252 0x2d0400f800509ce 0x44475803d10ea 0x1ae44408b23013a) (w 0x2c45982a7197e 0xd9c01d400b8006 0x44475800b183a 0x1ae443a8b41007a)))) (q (q (q (w 0x10e2005c005140e 0x236c008c381190e 0x22ac653828b023e 0x42422b831b00e2) (w 0x1ac0328023004a 0xd9c00281a300da 0x1ae44408b23183a 0x854025403b915e)) (q (w 0x40c6b68be90a2a 0x9c011803b013a 0x30741b388d3000a 0x2204591800b003e) (w 0xc35c8877157a 0x23bc3718fb6803f 0xd9c332865d0022 0x9c0118bae8023))) (q (q (w 0x281c00888da8077 0x422008c01f183a 0x9445980bf0622 0x4200fc1a30046) (w 0x7c35c8b3b1132 0xb0a008cc1d000a 0x22cc1538cbf0132 0x230c4668019062a)) (q (w 0x2c8c561887515b6 0x281c5dd86b91102 0x8c01281090006 0x3294399403d800a) (w 0xdb416b82a50d3a 0x42401e88ab064a 0xa40138023004a 0x1ae443a8adb000a))))) (q (q (q (q (w 0x320c00182db0d66 0x1ae44408ac3183a 0x132008c0111776 0xf635c88811646) (w 0x4400280bf0006 0xbc0014011983a 0x1405f82d6805f 0xbc45983531ca6)) (q (w 0x234c503829b0516 0x1b400888eb0016 0xbe60e806b00ca 0x1ff401d823d1155) (w 0x3e4366844117a2 0x35d405a86f90586 0x233400c801503a2 0x220459182a71186))) (q (q (w 0x21dc55e83cd15de 0x23ac29280030d72 0xbc00f8a070022 0x2c4698005183a) (w 0xbe2d488da8023 0x281c0088fcd1775 0x149c3d88d6c8077 0xc4455e800b11a6)) (q (w 0x281c01d8057000a 0x1ae4008887715de 0x144b388b2800b 0xc35c88811646) (w 0x1600588d30022 0x1454005c3390785 0x2af403384b111d6 0x2ac43a887715b6)))) (q (q (q (w 0x126c00186b901b2 0xce41cd83b88023 0x1454475802b0e0a 0x1b403584b10422) (w 0x27424d800305b6 0x8c01283110212 0x4445180050362 0x1e143ef83d68023)) (q (w 0xfcc039800d032a 0x12cc21f80f101e6 0x1d041ce857d005a 0x1443b8abd1102) (w 0x325424d80d909b2 0x3600186b910ea 0x181c2f489e511c5 0x19542e9402b9156))) (q (q (w 0x17a401988df11c6 0x34dc455802b0bc6 0xa4013800d013a 0x16242b080050356) (w 0x4460e801f17d6 0x32541608877157a 0x3600186b910ea 0x237c46d81ad0ba5)) (q (w 0xc01480271bd2 0x104c2c884148057 0x2cd41e8802b1192 0xa401185150066) (w 0x2fac43a8c95000a 0x2af40088c1d003e 0xae16086b910ee 0x1eca016c60b005d))))))) (q (q (q (q (q (q (w 0x19d431f8df9003a 0x166c237840d005a 0x238c06c8adb0b32 0x16242b088c913ca) (w 0x13e41f78003192a 0x1584006802b0b32 0x2fac06c858909b2 0x4460e81ab003e)) (q (w 0x21f464a8abd0f72 0x1acc35c887510ee 0x12a416080050006 0x39bc62d400d8936) (w 0x464518023004a 0x238c6ba848b1059 0x4460e80830a5e 0x230c466801909da))) (q (q (w 0x6c45180290046 0x1435c8e550023 0x7600688db1776 0x18744578a8711c5) (w 0x3a7c29d84390c4a 0x1465e86fd0dfe 0x1ae44408ac31776 0x48400e88eb001a)) (q (w 0x83a006c00d1776 0x45c13388ab062a 0x8c1b588af0742 0x1ae44408ac3004e) (w 0x10455a88aa803b 0x2cd437c83d30c2e 0x14bc72986cd013a 0x16c0418b1b0422)))) (q (q (q (w 0x2b0c46188cd0032 0x2bbc05a8abd1102 0x23ac00888c910ee 0x3400d88a3003a) (w 0x22aa008c0050d72 0x4244578315022e 0x307473781a506d2 0x228c4408ac30022)) (q (w 0x8c012801b0d72 0x3072008c00d000a 0x21dc5ca88eb1c42 0x1ae41a4836106be) (w 0x360068011117e 0x10a008cbe117d5 0x4400ec1b10622 0x1b4035800d146e))) (q (q (w 0x2b6c011800500ca 0xc15786b910ea 0xe409780f48023 0xc3c46488ab0fea) (w 0x184c47188db01aa 0x22043a08029004e 0x745f580d90d72 0x1b4035800d146e)) (q (w 0xc011800500ca 0x27476880208057 0x230c46680191a5e 0x1d0443a8c9515b6) (w 0x2fac06c86b91102 0x1ac0068a37003a 0xc002806500da 0x8c0138bb71156))))) (q (q (q (q (w 0x1bd4379802b17a2 0xa2c35c887715de 0x1ac032806d0022 0x21d456d8e03183a) (w 0x28dc00e8beb0d72 0x194036806b001a 0x22fc0018023000a 0x44743828a8023)) (q (w 0x1b4035800d146e 0x21d456d87a700ca 0x22fc00e8beb0d72 0x1b4035800d146e) (w 0xc011800500ca 0xd842a3800a8023 0x2fac06c801111d6 0x1ae443a8adb003a))) (q (q (w 0x140018023117e 0x1b4035800d146e 0x604731400b80ca 0x2c5451b4011983a) (w 0x44032806d00d6 0x21d456d87a71ca6 0x1ae4440874101b2 0x46006800b0006)) (q (w 0xa2c00883530d21 0x194036806b0f4e 0x2204561887515b6 0x46001800b0d72) (w 0x228c27180c31501 0x1ae44408ac30022 0x940068a370016 0x1b403580650046)))) (q (q (q (w 0xe8c5dd400b800a 0x27408581730362 0x1e0c4518cbf09c6 0xa9c0028023004a) (w 0x1ae44408b231586 0x36001800b1166 0x460118025187d 0x2b6c00887a717d5)) (q (w 0x307400186b910ea 0x360028b95001a 0x142718eab17d5 0x22cc35c887515b6) (w 0x3200ec0030016 0x2204591801d009a 0xc00588b30d72 0x2c01e88b2801b))) (q (q (w 0x1974659401d8006 0x236c5e8809511d6 0xc6c4558ca701f6 0x5416188a30212) (w 0x640128171197e 0xa9c01188c3119a 0x21d45a0837915b6 0x21dc55e88811646)) (q (w 0xc00588b30d72 0x6ac00688d3172a 0xe8a00ac01d000a 0x2be40c3881f02aa) (w 0x230c466801918ea 0x2c8c561887515b6 0x2c45986b91102 0x307200ecb950006)))))) (q (q (q (q (q (w 0x7445f801512ce 0x2204591800d11a6 0xc00588b30d72 0x228c2718bc2801b) (w 0x9405b80a9146e 0x1b403580650046 0x138c0084015813a 0x2fac75580028023)) (q (w 0x27400a8c1d0022 0x32fc35c887515b6 0x2c4598003054e 0x1ff2008c8bf000a) (w 0x23ac05a860d0192 0x230c46688e31826 0x2f4422785ad11a6 0x22ac586823d11b6))) (q (q (w 0x228c62081090636 0x444698171014e 0x5460e81ab069a 0x9465f82c3013a) (w 0x1401188c30032 0x2bbc4408b23054e 0x2c45986b910ee 0x1645f800d0006)) (q (w 0x230c46680190759 0xc00588b30d72 0x19646fc4005800a 0x361538c168017) (w 0x1f34455831d1719 0x6c45f800b0f66 0x13ac4698beb1192 0x9c01184e109de)))) (q (q (q (w 0x39dc00288e70006 0x2e00288e70e0a 0x5c45183210429 0x8c0fc80091776) (w 0x4600288e7004e 0x2faa00ac0050141 0x86001801d8f9a 0x18fc38b8ee70e3d)) (q (w 0x15dc15383e70fba 0x1b403583191166 0x1447386a705b6 0x10b400e802b8006) (w 0x352c3d988ab0016 0x5401480030022 0x13c400d8bea802b 0x33a4242837311a6))) (q (q (w 0x1a9c5dd80151192 0x1e6200ac00511ce 0x99c14b88af039e 0x237a00ec003054e) (w 0x9c6f3402d9bce 0xbe00288e70052 0xa401385e50059 0x23ba019c00511ce)) (q (w 0x4401dcbbb001e 0x281a004c0050012 0x8c01286611126 0x46477800511ce) (w 0xc3e68b6d11bd 0x22ba01ec00511ce 0x3bc4598a9904ee 0x11dc4758b950a4a))))) (q (q (q (q (w 0x1a843648cbd0dd2 0x188c278816f1192 0x2d8436187b30246 0x10bc216800300da) (w 0x1a9c38281f911c6 0x281c57588d3063e 0x239c01280230cc2 0x68c066403f800a)) (q (w 0x23ac04d8b948083 0x239c001807d0dd2 0x145dd800f1966 0x397c0b78cb28087) (w 0x144738bbb001e 0x11c0158042808f 0x281c0fa87b30c46 0xa427484ef11a6))) (q (q (w 0x239c00182db00da 0x32cc0fc842f085a 0x17ac0028bbb001e 0x339a015c8e31192) (w 0x63c69640438092 0x332023c00301b2 0x3774088805f034a 0x6c65988a30642)) (q (w 0x239c0118025001e 0x22fa024c8d3000a 0x1447380491a46 0x348422485968097) (w 0xc7404686c308d6 0x13842a2842d00d6 0x852026c00511ce 0x8c00288e7063a)))) (q (q (q (w 0x14e455804f804e 0x1400780171965 0x239c1908050802f 0x5c4518051800a) (w 0x443d940559776 0x1467788e68023 0x9fc4df808a80af 0x400a88e308ee)) (q (w 0x307401980571776 0x348420c80c11192 0x239c01184e9099e 0x114422a860b000a) (w 0x22ac503806f089a 0x18dc5e8405780a2 0x22cc1538b0d11b6 0x19f44348b230006))) (q (q (w 0x1bc305847704fe 0x32cc019801511c6 0x1660028bbb001e 0x16418c8e6f00bd) (w 0xac13f8867183a 0xfbc019801511c6 0x228c037860b11ce 0x145dd800f1966)) (q (w 0x8c2788410802b 0x114400288e70052 0x236a015c06f089a 0x4202cc06f0c52) (w 0x164471803f03ea 0x234c01588c9002a 0x228c02888ab00ae 0x239c00182db0052))))))))) (q (q (q (q (q (q (w 0x237a008ca07000a 0xa40fc87cd03ea 0x14473800305b6 0x22ac010802c802b) (w 0x3a401480270012 0x8600288e70022 0xbc3d987cd00a5 0xb6008802b8006)) (q (w 0x5c13f8039008d 0x238c01580399776 0x238c0168038807f 0x460088a070042) (w 0x8c00884131191 0x1bc22684510052 0x8c27584108023 0x114400288e70052))) (q (q (w 0x86008806f089a 0x2fac010803d1191 0x239c01280230cc2 0x12a016c011000a) (w 0x4401688ab009a 0x2eec00781928073 0xf600288e70072 0x14bc475863311b5)) (q (w 0x6944598c1d001a 0x6c24d88a31bba 0x32cc03788e70006 0x360088005001e) (w 0x12645f580d917a9 0x133c263809d01fe 0x5cc037845108aa 0x3446940478006)))) (q (q (q (w 0x165c2b0803d008e 0x115401c8bbb0b3e 0x36008806f089a 0xc7401cc0151155) (w 0x6c45f800511ce 0x54464403d91a6 0x239c2778beb0042 0x3b200ac011000a)) (q (w 0x85c72f85dd04ce 0xbc36088eb0f66 0x5445588db0c66 0x13bc2708beb007a) (w 0x9c01188e3001a 0x1bc305800511ce 0x3601088c90022 0x54005802d0075))) (q (q (w 0x4400680091156 0x16d430f4009800a 0x3635487b28017 0x1eca008ce150f65) (w 0xbc3d94015819e 0xb600288e68043 0x145dd800f1cee 0x262c0708cc2805f)) (q (w 0x1054189849b07a2 0xa40228d09146e 0x2fac036806b00ca 0x94011802f0cc2) (w 0xee2ca8003005a 0xec56c87cd0029 0x19845f58ba70006 0xb40128023005e))))) (q (q (q (q (w 0x54691802c802b 0x2fac72f8cec805f 0x2eec00b800f0092 0x1400a81f9005e) (w 0x13ac2854015805a 0x56016801509c2 0xb436080131cbd 0x5e0018015140e)) (q (w 0xb1c00381cf17b1 0x165407089011a1e 0xc4c4c582a70162 0x2e9c016849b002e) (w 0x2eec00a8a070006 0x1b40358a370036 0xd9c003401780ca 0xb046a081450a4a))) (q (q (w 0x42404e8015140e 0x28dc01180250936 0x6e032806d00d6 0x262c1b08119000d) (w 0x1ac51b802d0036 0x54503806500da 0x1a9c30d800a8037 0x1b436086890d0e)) (q (w 0x2e0108595005a 0x2c5dc847704ed 0x2e540038bd10da2 0xcc1a4836106ba) (w 0x241f78493140e 0x262a005c01500ca 0xec460e800b1af2 0x54503801b0346)))) (q (q (q (w 0x194036806b146e 0x262c1a48b948017 0x6e00182a7055e 0x5c5f5800b174d) (w 0x2e84016400b8036 0x159c04e8c888037 0x1b0434e8e5f05a6 0xf9c0168015140e)) (q (w 0xb0400f8c1d0a4e 0x43a00fc015140e 0x8c01281110082 0x1d542b18030805f) (w 0x1f0404986490c82 0x2ee440d87dd0396 0xefc133801d0f32 0x233400c809d0202))) (q (q (w 0xf9c00a8a071186 0x79407580db01ba 0x760018033054e 0x4240d18d791839) (w 0x262c153802f003a 0x940058021003e 0x2b645d380030046 0x28dc00b8beb0036)) (q (w 0x281c032806d00d6 0x3c71d400b802a 0x2c01680051776 0xc02180208017) (w 0xc3de8d5e8037 0x2c342d68bd0803b 0x3442ca801d0f5a 0xfbc1ef801b1772)))))) (q (q (q (q (q (w 0x2eec5d380090052 0xa9c18f80150002 0x2c18c898b0006 0x600b8beb005a) (w 0x397c0008cd115b1 0x2c18f8bbb001e 0xb4002801717d6 0x2e0098bea8003)) (q (w 0x30ba009c8930041 0x63c60e8beb09d2 0x8c01281730312 0x5e00a8a07005a) (w 0x95c29488571b59 0x5450388c30032 0x5c1d487d7106e 0x840f2826f006e))) (q (q (w 0x1ee468b867d0be6 0xea43e987d50f2e 0x4001827f002e 0x281c23b8ba70066) (w 0x18fc7744019802a 0x32cc72f8cbd1ade 0x14007827f002e 0x45d38033005a)) (q (w 0x5e00a8a0708ee 0x32cc575802b17d5 0x5c5dd8001005a 0x34677800a8037) (w 0x5c5dd801b1126 0x40168015140e 0x4c503400b8006 0xfc5f54013802a)))) (q (q (q (w 0x2eec0098cb315d6 0x199c00580070032 0x40168015140e 0x2fac2748e768017) (w 0xa465980d10f9a 0x45d38003005a 0x3e02009c00b1772 0x30540888c1d02e6)) (q (w 0x8c01284e9063e 0x545038567005a 0x5e002800f1776 0x35c60e80350a25) (w 0x340088b950872 0x5c5f587cd0386 0x4c38285670af2 0xc0358029004e))) (q (q (w 0x2e9c00a8a070012 0x2c5dc8001005a 0xe45cd8bea8007 0xb4002800f1776) (w 0x38c2ca40098002 0xc00380091966 0x4016800b1772 0xb40318cb28007)) (q (w 0x1e0018ad90002 0x2b6401480450b29 0x2e6c000802d0006 0x3c5dd8001005a) (w 0x152000c005000e 0x4027800103f2 0x41e58e508003 0x0))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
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
  intro h28 h30 h31 h43 h44 h50 h58 h59 h64 h66 h73 h81 h82 h113 h116 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1186035 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3668,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z977,Z4085,Z977,Z977⟩,(R Z1840 u44 44),Z2722⟩,⟨⟨(R u71 Z363 71),Z3864,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1201,Z4166,Z1201,Z1201⟩,Z2035,(R (R Z2907 u116 116) u128 128)⟩,⟨⟨Z585,Z3947,Z585,Z585⟩,Z1424,(R u37 Z2287 37),(R Z3209 u122 122)⟩,⟨⟨Z770,Z4016,Z770,Z770⟩,Z1585,(R (R Z2456 u44 44) u64 64),Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3742,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1046 u5 5),Z4103,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u37 Z1882 37),Z2784⟩,⟨⟨Z444,Z3895,Z444,Z444⟩,Z1228,(R u57 (R u43 Z2076 43) 57),(R u121 Z2941 121)⟩,⟨⟨Z635,Z3964,Z635,Z635⟩,Z1440,Z2339,Z3263⟩,⟨⟨Z795,Z4033,Z795,Z795⟩,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R u57 Z2499 57),Z3524⟩⟩,⟨⟨⟨Z186,Z3786,Z186,Z186⟩,⟨(R Z1123 u82 82),Z4124,(R Z1123 u82 82),(R Z1123 u82 82)⟩,(R u37 Z1911 37),Z2807⟩,⟨⟨Z479,Z3912,Z479,Z479⟩,Z1288,Z2156,(R (R (R Z3100 u116 116) u122 122) u128 128)⟩,⟨⟨Z691,Z3982,Z691,Z691⟩,Z1496,Z2362,Z3339⟩,⟨⟨(R u1 Z819 1),Z4050,(R u1 Z819 1),(R u1 Z819 1)⟩,Z1659,Z2613,Z3577⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3828,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u71 Z1172 71),Z4150,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u37 (R u7 Z1971 7) 37),Z2855⟩,⟨⟨Z525,Z3931,Z525,Z525⟩,(R (R Z1365 u28 28) u59 59),Z2261,(R u121 Z3137 121)⟩,⟨⟨(R u71 Z739 71),Z3999,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1539,Z2382,Z3424⟩,⟨⟨Z922,Z4067,Z922,Z922⟩,(R Z1761 u66 66),Z2655,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3707,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z992 u28 28),(R Z4091 u50 50),(R Z992 u28 28),(R Z992 u28 28)⟩,Z1849,(R u101 Z2742 101)⟩,⟨⟨(R u71 Z368 71),Z3874,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1212,Z2052,(R (R Z2911 u116 116) u128 128)⟩,⟨⟨Z593,Z3951,Z593,Z593⟩,Z1428,(R u101 Z2307 101),(R (R (R Z3233 u31 31) u59 59) u64 64)⟩,⟨⟨Z774,Z4020,Z774,Z774⟩,Z1590,Z2462,Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3753,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z4108 u50 50),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,(R u101 Z1889 101),Z2791⟩,⟨⟨Z452,Z3899,Z452,Z452⟩,(R u57 Z1242 57),Z2117,(R u121 Z3027 121)⟩,⟨⟨Z652,Z3968,Z652,Z652⟩,Z1444,Z2343,Z3321⟩,⟨⟨Z799,Z4037,Z799,Z799⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3531⟩⟩,⟨⟨⟨Z247,Z3792,Z247,Z247⟩,⟨(R Z1128 u82 82),Z4130,(R Z1128 u82 82),(R Z1128 u82 82)⟩,(R u101 Z1932 101),Z2813⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z3916,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R (R Z1313 u30 30) u58 58),(R Z2166 u122 122),Z3105⟩,⟨⟨Z698,Z3986,Z698,Z698⟩,Z1527,Z2368,Z3375⟩,⟨⟨Z865,Z4054,Z865,Z865⟩,(R u37 (R u1 Z1678 1) 37),(R Z2619 u59 59),Z3591⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3832,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1183,(R Z4154 u50 50),Z1183,Z1183⟩,(R u101 (R u71 Z1997 71) 101),Z2860⟩,⟨⟨Z546,Z3935,Z546,Z546⟩,Z1374,Z2265,(R u121 Z3144 121)⟩,⟨⟨(R u71 Z746 71),Z4003,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1543,(R u43 Z2389 43),Z3432⟩,⟨⟨Z935,Z4072,Z935,Z935⟩,Z1788,Z2665,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3715,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1018 u82 82) u116 116),Z4095,(R (R Z1018 u82 82) u116 116),(R (R Z1018 u82 82) u116 116)⟩,Z1866,Z2767⟩,⟨⟨(R u1 Z389 1),Z3879,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1219,Z2057,(R u57 Z2926 57)⟩,⟨⟨Z597,Z3956,Z597,Z597⟩,Z1432,(R u101 Z2320 101),Z3252⟩,⟨⟨Z778,Z4024,Z778,Z778⟩,Z1595,Z2472,Z3503⟩⟩,⟨⟨⟨Z157,Z3758,Z157,Z157⟩,⟨Z1080,Z4112,Z1080,Z1080⟩,(R u101 Z1895 101),Z2795⟩,⟨⟨Z456,Z3903,Z456,Z456⟩,(R u57 Z1250 57),(R (R Z2140 u44 44) u58 58),(R u121 Z3040 121)⟩,⟨⟨Z667,(R Z3974 u50 50),Z667,Z667⟩,(R (R Z1469 u30 30) u31 31),Z2349,Z3325⟩,⟨⟨Z803,Z4041,Z803,Z803⟩,Z1646,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3564⟩⟩,⟨⟨⟨Z287,Z3813,Z287,Z287⟩,⟨(R u7 Z1139 7),Z4135,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u101 Z1937 101),Z2824⟩,⟨⟨Z496,Z3921,Z496,Z496⟩,(R (R Z1336 u82 82) u122 122),(R u43 Z2183 43),(R u57 Z3112 57)⟩,⟨⟨Z704,Z3990,Z704,Z704⟩,Z1531,Z2372,Z3385⟩,⟨⟨Z876,(R Z4059 u50 50),Z876,Z876⟩,Z1712,(R (R Z2642 u113 113) u116 116),Z3615⟩⟩,⟨⟨⟨Z334,Z3841,Z334,Z334⟩,⟨Z1191,Z4158,Z1191,Z1191⟩,Z2022,Z2869⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z3939,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1389,Z2269,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z754,Z4007,Z754,Z754⟩,Z1547,Z2406,Z3437⟩,⟨⟨Z952,Z4076,Z952,Z952⟩,Z1819,Z2700,Z3654⟩⟩⟩,⟨⟨⟨⟨Z88,Z3721,Z88,Z88⟩,⟨(R (R Z1022 u82 82) u116 116),Z4099,(R (R Z1022 u82 82) u116 116),(R (R Z1022 u82 82) u116 116)⟩,(R Z1870 u116 116),(R Z2778 u50 50)⟩,⟨⟨(R u1 Z398 1),Z3883,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1224,Z2064,(R u121 Z2935 121)⟩,⟨⟨Z605,Z3960,Z605,Z605⟩,Z1436,Z2332,(R Z3259 u128 128)⟩,⟨⟨Z787,Z4029,Z787,Z787⟩,Z1603,(R Z2484 u128 128),Z3512⟩⟩,⟨⟨⟨Z161,Z3763,Z161,Z161⟩,⟨(R Z1098 u30 30),Z4118,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u101 (R Z1904 u69 69) 101),Z2799⟩,⟨⟨Z460,Z3907,Z460,Z460⟩,(R u121 Z1265 121),Z2144,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z682,Z3978,Z682,Z682⟩,(R Z1473 u31 31),Z2356,Z3331⟩,⟨⟨Z808,Z4046,Z808,Z808⟩,(R Z1655 u128 128),Z2601,Z3570⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3824,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1163 71),Z4139,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u101 Z1941 101),Z2837⟩,⟨⟨(R u43 Z503 43),(R Z3927 u50 50),(R u43 Z503 43),(R u43 Z503 43)⟩,(R (R Z1340 u82 82) u122 122),(R (R (R u43 Z2194 43) u44 44) u59 59),(R u57 Z3123 57)⟩,⟨⟨(R u7 Z716 7),Z3995,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1535,Z2376,Z3397⟩,⟨⟨(R Z889 u50 50),Z4063,(R Z889 u50 50),(R Z889 u50 50)⟩,Z1749,(R Z2646 u113 113),Z3619⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3860,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1196,Z4162,Z1196,Z1196⟩,Z2029,(R Z2883 u64 64)⟩,⟨⟨Z576,Z3943,Z576,Z576⟩,Z1393,(R Z2273 u107 107),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z762,Z4012,Z762,Z762⟩,Z1581,(R Z2433 u107 107),Z3446⟩,⟨⟨Z970,Z4080,Z970,Z970⟩,Z1830,(R u37 Z2712 37),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3670,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z982,Z4086,Z982,Z982⟩,(R Z1842 u44 44),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z365 71),Z3866,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1202,Z4167,Z1202,Z1202⟩,Z2048,(R Z2908 u116 116)⟩,⟨⟨Z588,Z3948,Z588,Z588⟩,Z1425,(R u37 Z2291 37),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z771,Z4017,Z771,Z771⟩,Z1586,(R (R Z2458 u44 44) u64 64),Z3470⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3743,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1049 u5 5),Z4104,(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R u37 Z1883 37),Z2786⟩,⟨⟨Z446,Z3896,Z446,Z446⟩,Z1229,(R u57 (R u43 Z2080 43) 57),(R u121 Z2944 121)⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z3965,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z1441,Z2340,Z3317⟩,⟨⟨Z796,Z4034,Z796,Z796⟩,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R u57 Z2503 57),Z3525⟩⟩,⟨⟨⟨Z187,Z3787,Z187,Z187⟩,⟨(R Z1124 u82 82),Z4125,(R Z1124 u82 82),(R Z1124 u82 82)⟩,(R u37 Z1912 37),Z2808⟩,⟨⟨Z482,Z3913,Z482,Z482⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2158,(R (R Z3101 u122 122) u128 128)⟩,⟨⟨Z694,Z3983,Z694,Z694⟩,Z1497,Z2365,Z3341⟩,⟨⟨(R u1 Z821 1),Z4051,(R u1 Z821 1),(R u1 Z821 1)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2615 u59 59),Z3578⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3829,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u71 Z1174 71),Z4151,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u37 (R u7 Z1973 7) 37),Z2856⟩,⟨⟨(R (R Z541 u73 73) u107 107),Z3932,(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2262,(R u121 Z3138 121)⟩,⟨⟨(R u71 Z740 71),Z4000,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1540,(R u43 Z2383 43),Z3425⟩,⟨⟨Z924,Z4068,Z924,Z924⟩,(R Z1763 u66 66),Z2656,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3708,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z995 u28 28),(R Z4092 u50 50),(R Z995 u28 28),(R Z995 u28 28)⟩,Z1851,Z2753⟩,⟨⟨(R u71 Z369 71),Z3875,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1213,Z2054,(R u57 Z2923 57)⟩,⟨⟨Z594,Z3953,Z594,Z594⟩,Z1429,(R u101 Z2310 101),(R (R (R Z3234 u31 31) u59 59) u64 64)⟩,⟨⟨Z775,Z4021,Z775,Z775⟩,Z1591,Z2463,Z3495⟩⟩,⟨⟨⟨Z141,Z3754,Z141,Z141⟩,⟨(R (R Z1075 u69 69) u81 81),Z4109,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,(R u101 Z1890 101),Z2792⟩,⟨⟨Z453,Z3900,Z453,Z453⟩,(R u57 Z1244 57),Z2124,(R u121 Z3029 121)⟩,⟨⟨Z653,Z3969,Z653,Z653⟩,Z1445,Z2345,Z3322⟩,⟨⟨Z800,Z4038,Z800,Z800⟩,Z1634,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3534⟩⟩,⟨⟨⟨Z261,Z3794,Z261,Z261⟩,⟨Z1129,Z4131,Z1129,Z1129⟩,(R u101 Z1933 101),Z2815⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z3918,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2167 u122 122),(R u57 Z3106 57)⟩,⟨⟨Z699,Z3987,Z699,Z699⟩,Z1528,Z2369,Z3380⟩,⟨⟨Z866,Z4055,Z866,Z866⟩,(R u101 (R u65 Z1692 65) 101),(R Z2620 u59 59),Z3596⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3833,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1184,(R Z4155 u50 50),Z1184,Z1184⟩,(R u101 (R u71 Z1999 71) 101),Z2862⟩,⟨⟨Z547,Z3936,Z547,Z547⟩,Z1378,Z2266,(R u121 Z3149 121)⟩,⟨⟨(R u71 Z748 71),Z4004,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1544,Z2392,Z3433⟩,⟨⟨Z940,(R Z4073 u50 50),Z940,Z940⟩,(R Z1813 u107 107),Z2666,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3716,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1019 u82 82) u116 116),Z4096,(R (R Z1019 u82 82) u116 116),(R (R Z1019 u82 82) u116 116)⟩,(R Z1867 u116 116),Z2768⟩,⟨⟨(R u1 Z392 1),Z3880,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1221,Z2059,(R u57 Z2927 57)⟩,⟨⟨Z598,Z3957,Z598,Z598⟩,Z1433,Z2325,Z3253⟩,⟨⟨Z780,Z4025,Z780,Z780⟩,Z1597,Z2474,Z3505⟩⟩,⟨⟨⟨Z158,Z3759,Z158,Z158⟩,⟨Z1083,Z4113,Z1083,Z1083⟩,(R u101 Z1898 101),Z2796⟩,⟨⟨Z457,Z3904,Z457,Z457⟩,(R u57 Z1251 57),(R (R Z2141 u44 44) u58 58),Z3052⟩,⟨⟨(R Z675 u30 30),Z3975,(R Z675 u30 30),(R Z675 u30 30)⟩,(R (R Z1470 u30 30) u31 31),Z2351,Z3327⟩,⟨⟨Z804,Z4043,Z804,Z804⟩,Z1649,(R (R (R Z2593 u82 82) u116 116) u122 122),Z3566⟩⟩,⟨⟨⟨Z293,Z3816,Z293,Z293⟩,⟨(R u7 Z1145 7),Z4136,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u101 Z1938 101),Z2829⟩,⟨⟨(R u43 Z497 43),Z3922,(R u43 Z497 43),(R u43 Z497 43)⟩,(R Z1337 u122 122),(R u43 Z2188 43),(R u57 Z3116 57)⟩,⟨⟨(R u7 Z707 7),Z3992,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1532,Z2373,Z3386⟩,⟨⟨Z878,Z4060,Z878,Z878⟩,Z1723,(R (R Z2643 u113 113) u116 116),Z3616⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3854,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1193,Z4159,Z1193,Z1193⟩,Z2025,Z2872⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z3940,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1390,(R Z2270 u107 107),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z758,Z4008,Z758,Z758⟩,Z1551,Z2411,Z3439⟩,⟨⟨Z961,Z4077,Z961,Z961⟩,Z1821,(R u37 Z2703 37),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3722,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1025,Z4100,Z1025,Z1025⟩,(R u37 Z1874 37),Z2780⟩,⟨⟨(R u1 Z401 1),Z3884,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1225,(R u57 (R u43 Z2067 43) 57),(R u121 Z2937 121)⟩,⟨⟨(R Z621 u5 5),Z3961,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1437,Z2333,(R Z3260 u128 128)⟩,⟨⟨Z788,Z4030,Z788,Z788⟩,Z1605,(R Z2485 u128 128),Z3515⟩⟩,⟨⟨⟨Z164,Z3764,Z164,Z164⟩,⟨(R Z1102 u30 30),(R Z4120 u50 50),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u37 Z1906 37),Z2802⟩,⟨⟨Z462,Z3908,Z462,Z462⟩,(R u121 Z1268 121),Z2148,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z685,Z3979,Z685,Z685⟩,Z1487,Z2358,Z3333⟩,⟨⟨Z810,Z4047,Z810,Z810⟩,(R Z1656 u128 128),Z2604,Z3572⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3825,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R Z4147 u50 50),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z1957,Z2841⟩,⟨⟨(R u43 Z509 43),(R Z3928 u50 50),(R u43 Z509 43),(R u43 Z509 43)⟩,Z1341,(R (R (R u43 Z2195 43) u44 44) u59 59),(R u57 Z3124 57)⟩,⟨⟨(R u7 Z720 7),Z3996,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1536,Z2378,Z3412⟩,⟨⟨Z917,Z4064,Z917,Z917⟩,Z1752,Z2652,Z3620⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3861,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1197,Z4163,Z1197,Z1197⟩,Z2030,(R Z2884 u64 64)⟩,⟨⟨Z579,Z3944,Z579,Z579⟩,Z1421,(R Z2274 u107 107),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z764,Z4013,Z764,Z764⟩,Z1582,(R Z2434 u107 107),Z3449⟩,⟨⟨Z971,Z4082,Z971,Z971⟩,Z1831,(R u37 Z2714 37),Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3689,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z986,Z4089,Z986,Z986⟩,(R Z1843 u44 44),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z366 71),Z3868,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1205,Z2049,(R Z2909 u128 128)⟩,⟨⟨Z589,Z3949,Z589,Z589⟩,Z1426,Z2299,Z3211⟩,⟨⟨Z772,Z4018,Z772,Z772⟩,Z1588,(R (R Z2460 u44 44) u64 64),Z3471⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3746,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1051,Z4105,Z1051,Z1051⟩,(R u37 Z1885 37),Z2788⟩,⟨⟨Z447,Z3897,Z447,Z447⟩,Z1235,(R u121 Z2096 121),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z3966,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1442,Z2341,Z3318⟩,⟨⟨Z797,Z4035,Z797,Z797⟩,(R (R (R Z1630 u30 30) u31 31) u64 64),(R u57 Z2506 57),Z3527⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3789,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1126,Z4126,Z1126,Z1126⟩,(R u37 Z1913 37),Z2810⟩,⟨⟨Z485,Z3914,Z485,Z485⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2161,(R (R Z3102 u116 116) u122 122)⟩,⟨⟨Z696,Z3984,Z696,Z696⟩,Z1498,Z2366,Z3351⟩,⟨⟨(R u1 Z823 1),Z4052,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2616 u59 59),Z3579⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3830,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),Z4152,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u37 (R u7 Z1974 7) 37),Z2858⟩,⟨⟨(R (R Z543 u73 73) u107 107),Z3933,(R (R Z543 u73 73) u107 107),(R (R Z543 u73 73) u107 107)⟩,Z1369,Z2263,(R u121 Z3142 121)⟩,⟨⟨(R u71 Z742 71),Z4001,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1541,Z2385,Z3427⟩,⟨⟨Z926,Z4069,Z926,Z926⟩,Z1765,Z2657,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3710,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z996 u28 28),Z4093,(R Z996 u28 28),(R Z996 u28 28)⟩,Z1855,Z2755⟩,⟨⟨(R u71 Z370 71),Z3876,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1215,Z2055,(R u57 Z2924 57)⟩,⟨⟨Z595,(R Z3954 u50 50),Z595,Z595⟩,Z1430,(R u101 Z2311 101),(R (R (R Z3236 u31 31) u59 59) u64 64)⟩,⟨⟨Z776,Z4022,Z776,Z776⟩,Z1592,Z2465,Z3500⟩⟩,⟨⟨⟨Z155,Z3756,Z155,Z155⟩,⟨Z1076,Z4110,Z1076,Z1076⟩,(R u101 Z1891 101),Z2793⟩,⟨⟨Z454,Z3901,Z454,Z454⟩,(R u57 Z1245 57),Z2135,(R u121 Z3036 121)⟩,⟨⟨Z656,Z3971,Z656,Z656⟩,Z1446,Z2346,Z3323⟩,⟨⟨Z801,Z4039,Z801,Z801⟩,Z1637,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3545⟩⟩,⟨⟨⟨Z264,Z3801,Z264,Z264⟩,⟨(R u7 Z1132 7),Z4133,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u101 Z1934 101),Z2817⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z3919,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,Z1320,(R Z2168 u122 122),(R u57 Z3110 57)⟩,⟨⟨Z701,Z3988,Z701,Z701⟩,Z1529,Z2370,Z3382⟩,⟨⟨Z869,Z4056,Z869,Z869⟩,(R u101 (R u65 Z1698 65) 101),Z2639,Z3613⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3835,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1187,(R Z4156 u50 50),Z1187,Z1187⟩,(R u101 (R u71 Z2000 71) 101),Z2863⟩,⟨⟨Z551,Z3937,Z551,Z551⟩,Z1385,Z2267,(R u121 Z3150 121)⟩,⟨⟨(R u71 Z749 71),Z4005,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1545,(R u43 Z2394 43),Z3434⟩,⟨⟨Z943,Z4074,Z943,Z943⟩,(R Z1817 u107 107),Z2667,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3718,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1020 u82 82) u116 116),Z4097,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,(R Z1868 u116 116),Z2773⟩,⟨⟨(R u1 Z395 1),Z3881,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1222,Z2060,(R u57 Z2928 57)⟩,⟨⟨Z599,Z3958,Z599,Z599⟩,Z1434,Z2329,Z3257⟩,⟨⟨Z782,Z4027,Z782,Z782⟩,Z1598,Z2476,Z3506⟩⟩,⟨⟨⟨Z159,Z3760,Z159,Z159⟩,⟨Z1089,Z4114,Z1089,Z1089⟩,(R u101 Z1899 101),Z2797⟩,⟨⟨Z458,Z3905,Z458,Z458⟩,(R u57 Z1253 57),(R Z2142 u58 58),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z676 u30 30),Z3976,(R Z676 u30 30),(R Z676 u30 30)⟩,(R (R Z1471 u30 30) u31 31),Z2353,Z3328⟩,⟨⟨Z805,(R Z4044 u50 50),Z805,Z805⟩,Z1653,Z2594,Z3568⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3820,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u7 Z1148 7),Z4137,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u101 Z1939 101),Z2833⟩,⟨⟨Z499,Z3925,Z499,Z499⟩,(R (R Z1338 u82 82) u122 122),(R (R (R u43 Z2191 43) u44 44) u59 59),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z710 7),(R Z3993 u50 50),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1533,Z2374,Z3388⟩,⟨⟨Z881,Z4061,Z881,Z881⟩,Z1727,(R (R Z2644 u113 113) u116 116),Z3617⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3858,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1194,Z4160,Z1194,Z1194⟩,Z2026,(R Z2880 u64 64)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z3941,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1391,(R Z2271 u107 107),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z759,Z4010,Z759,Z759⟩,Z1552,Z2418,Z3443⟩,⟨⟨(R Z964 u81 81),Z4078,(R Z964 u81 81),(R Z964 u81 81)⟩,Z1825,(R u37 Z2706 37),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3724,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1028,Z4101,Z1028,Z1028⟩,(R u37 Z1875 37),Z2781⟩,⟨⟨Z440,Z3885,Z440,Z440⟩,Z1226,(R u57 Z2070 57),(R u121 Z2938 121)⟩,⟨⟨(R Z625 u5 5),Z3962,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1438,Z2335,(R Z3261 u128 128)⟩,⟨⟨Z791,Z4031,Z791,Z791⟩,Z1606,(R Z2486 u128 128),Z3519⟩⟩,⟨⟨⟨Z184,Z3767,Z184,Z184⟩,⟨Z1105,(R Z4121 u50 50),Z1105,Z1105⟩,(R u37 Z1907 37),Z2803⟩,⟨⟨Z465,Z3909,Z465,Z465⟩,(R u121 Z1274 121),Z2152,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z688,Z3980,Z688,Z688⟩,Z1494,Z2359,Z3335⟩,⟨⟨(R u1 Z814 1),Z4048,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1657 u128 128),Z2606,Z3574⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3826,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),Z4148,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z1958,Z2843⟩,⟨⟨(R u43 Z512 43),Z3929,(R u43 Z512 43),(R u43 Z512 43)⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R u43 Z2196 43) u59 59),(R u121 Z3132 121)⟩,⟨⟨(R u7 Z723 7),Z3997,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1537,Z2380,Z3415⟩,⟨⟨Z919,Z4065,Z919,Z919⟩,Z1755,Z2653,Z3632⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3862,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1199,Z4164,Z1199,Z1199⟩,Z2031,(R Z2885 u64 64)⟩,⟨⟨Z583,Z3945,Z583,Z583⟩,Z1422,(R u37 Z2278 37),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z768,Z4014,Z768,Z768⟩,Z1583,Z2435,Z3452⟩,⟨⟨Z974,Z4083,Z974,Z974⟩,Z1834,(R u37 Z2716 37),Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3690,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,⟨(R Z991 u28 28),Z4090,(R Z991 u28 28),(R Z991 u28 28)⟩,(R Z1844 u44 44),(R u101 Z2740 101)⟩,⟨⟨(R u71 Z367 71),Z3873,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1210,Z2051,(R (R Z2910 u116 116) u128 128)⟩,⟨⟨Z591,Z3950,Z591,Z591⟩,Z1427,(R u101 Z2304 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z773,Z4019,Z773,Z773⟩,Z1589,(R (R Z2461 u44 44) u64 64),Z3475⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3752,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1058,Z4107,Z1058,Z1058⟩,(R u37 (R Z1888 u5 5) 37),Z2790⟩,⟨⟨Z450,Z3898,Z450,Z450⟩,(R u57 Z1239 57),(R (R Z2112 u73 73) u107 107),(R u121 Z3026 121)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z3967,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1443,Z2342,Z3319⟩,⟨⟨Z798,Z4036,Z798,Z798⟩,(R (R (R Z1631 u28 28) u31 31) u64 64),(R Z2511 u50 50),Z3528⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3791,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R Z1127 u82 82),Z4128,(R Z1127 u82 82),(R Z1127 u82 82)⟩,(R u37 Z1915 37),Z2811⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z3915,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R (R Z1312 u28 28) u58 58),(R Z2164 u122 122),(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨Z697,Z3985,Z697,Z697⟩,Z1499,Z2367,Z3353⟩,⟨⟨(R u1 Z830 1),Z4053,(R u1 Z830 1),(R u1 Z830 1)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2618 u59 59),Z3589⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3831,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,(R Z4153 u50 50),Z1182,Z1182⟩,(R u101 (R u71 Z1988 71) 101),Z2859⟩,⟨⟨(R (R Z545 u73 73) u107 107),Z3934,(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,Z1372,Z2264,(R u121 Z3143 121)⟩,⟨⟨(R u71 Z745 71),Z4002,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1542,(R u43 Z2388 43),Z3430⟩,⟨⟨Z932,Z4070,Z932,Z932⟩,(R u43 Z1773 43),Z2664,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3713,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1017 u82 82),Z4094,(R Z1017 u82 82),(R Z1017 u82 82)⟩,(R Z1865 u116 116),Z2762⟩,⟨⟨Z386,Z3878,Z386,Z386⟩,Z1217,Z2056,(R u57 Z2925 57)⟩,⟨⟨Z596,Z3955,Z596,Z596⟩,Z1431,(R u101 Z2317 101),Z3251⟩,⟨⟨Z777,Z4023,Z777,Z777⟩,Z1594,Z2466,Z3501⟩⟩,⟨⟨⟨Z156,Z3757,Z156,Z156⟩,⟨Z1077,Z4111,Z1077,Z1077⟩,(R u101 Z1892 101),Z2794⟩,⟨⟨Z455,Z3902,Z455,Z455⟩,(R u57 Z1248 57),(R (R Z2138 u44 44) u58 58),(R u121 Z3038 121)⟩,⟨⟨Z665,Z3973,Z665,Z665⟩,Z1447,Z2348,Z3324⟩,⟨⟨Z802,Z4040,Z802,Z802⟩,Z1644,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3563⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3811,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u7 Z1135 7),(R Z4134 u50 50),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u101 Z1936 101),Z2821⟩,⟨⟨Z493,Z3920,Z493,Z493⟩,Z1326,(R Z2169 u122 122),(R u57 Z3111 57)⟩,⟨⟨Z702,Z3989,Z702,Z702⟩,Z1530,Z2371,Z3384⟩,⟨⟨Z875,Z4058,Z875,Z875⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2641 u113 113) u116 116),Z3614⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3837,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1189,(R Z4157 u50 50),Z1189,Z1189⟩,Z2011,Z2866⟩,⟨⟨Z557,Z3938,Z557,Z557⟩,Z1388,Z2268,Z3158⟩,⟨⟨(R u71 Z751 71),Z4006,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1546,(R u43 Z2401 43),Z3436⟩,⟨⟨Z948,Z4075,Z948,Z948⟩,Z1818,(R Z2668 u50 50),Z3653⟩⟩⟩,⟨⟨⟨⟨Z61,Z3719,Z61,Z61⟩,⟨(R Z1021 u116 116),Z4098,(R Z1021 u116 116),(R Z1021 u116 116)⟩,(R Z1869 u116 116),(R Z2776 u50 50)⟩,⟨⟨(R u1 Z396 1),Z3882,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1223,Z2061,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z602,Z3959,Z602,Z602⟩,Z1435,Z2330,(R Z3258 u128 128)⟩,⟨⟨Z785,(R Z4028 u50 50),Z785,Z785⟩,Z1600,(R Z2482 u128 128),Z3510⟩⟩,⟨⟨⟨Z160,Z3762,Z160,Z160⟩,⟨(R Z1097 u30 30),Z4115,(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R u101 Z1901 101),Z2798⟩,⟨⟨Z459,Z3906,Z459,Z459⟩,(R u57 Z1254 57),(R (R Z2143 u44 44) u58 58),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z678 u30 30),Z3977,(R Z678 u30 30),(R Z678 u30 30)⟩,(R Z1472 u30 30),Z2354,Z3330⟩,⟨⟨Z807,Z4045,Z807,Z807⟩,(R Z1654 u128 128),Z2600,Z3569⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3823,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u71 Z1161 71),Z4138,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u101 Z1940 101),Z2834⟩,⟨⟨(R u43 Z500 43),Z3926,(R u43 Z500 43),(R u43 Z500 43)⟩,(R (R Z1339 u82 82) u122 122),(R (R (R u43 Z2193 43) u44 44) u59 59),(R u57 Z3118 57)⟩,⟨⟨(R u7 Z714 7),Z3994,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1534,Z2375,Z3390⟩,⟨⟨(R Z887 u50 50),Z4062,(R Z887 u50 50),(R Z887 u50 50)⟩,(R Z1735 u50 50),(R Z2645 u116 116),Z3618⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3859,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1195,Z4161,Z1195,Z1195⟩,Z2028,(R Z2881 u64 64)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z3942,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1392,(R Z2272 u107 107),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z761,(R Z4011 u50 50),Z761,Z761⟩,Z1580,(R Z2430 u107 107),Z3445⟩,⟨⟨(R Z966 u81 81),Z4079,(R Z966 u81 81),(R Z966 u81 81)⟩,Z1828,(R u37 Z2710 37),Z3660⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3733,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1044 u5 5),Z4102,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u37 Z1880 37),Z2783⟩,⟨⟨Z443,Z3886,Z443,Z443⟩,Z1227,(R u57 Z2074 57),(R u121 Z2940 121)⟩,⟨⟨Z628,Z3963,Z628,Z628⟩,Z1439,Z2336,(R Z3262 u128 128)⟩,⟨⟨Z794,Z4032,Z794,Z794⟩,(R (R (R Z1627 u28 28) u30 30) u31 31),(R Z2487 u128 128),Z3521⟩⟩,⟨⟨⟨Z185,Z3784,Z185,Z185⟩,⟨Z1106,Z4122,Z1106,Z1106⟩,(R u37 Z1910 37),Z2806⟩,⟨⟨Z478,Z3910,Z478,Z478⟩,(R (R Z1282 u73 73) u81 81),Z2154,(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨Z690,Z3981,Z690,Z690⟩,Z1495,Z2361,Z3337⟩,⟨⟨(R u1 Z817 1),Z4049,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1658 u128 128),Z2607,Z3575⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3827,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),Z4149,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u37 (R u7 Z1962 7) 37),Z2850⟩,⟨⟨Z514,Z3930,Z514,Z514⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2260,(R u121 Z3136 121)⟩,⟨⟨(R u71 Z736 71),Z3998,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1538,Z2381,Z3417⟩,⟨⟨Z921,Z4066,Z921,Z921⟩,(R Z1760 u66 66),Z2654,Z3635⟩⟩,⟨⟨⟨Z360,Z3863,Z360,Z360⟩,⟨Z1200,Z4165,Z1200,Z1200⟩,Z2034,(R (R Z2906 u116 116) u128 128)⟩,⟨⟨Z584,Z3946,Z584,Z584⟩,Z1423,(R u37 Z2285 37),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z769,Z4015,Z769,Z769⟩,Z1584,Z2439,Z3458⟩,⟨⟨Z976,Z4084,Z976,Z976⟩,(R Z1839 u44 44),(R u37 Z2719 37),Z3666⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
