import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s1652099 : Store4 := (node (node (node (node (node (lf 17314234372) (lf 16040943787) (lf 17314234372) (lf 17314234372)) (node (lf 15100813457) (lf 2089087) (lf 15100813457) (lf 15100813457)) (node (lf 4501284810151336230938) (lf 1409068) (lf 4501284810151336230938) (lf 4501284810151336230938)) (lf 6241755205)) (node (node (lf 1433745) (lf 69826438291503) (lf 1433745) (lf 1433745)) (node (lf 33538393350181) (lf 141304157438144) (lf 33538393350181) (lf 33538393350181)) (node (lf 35738356211743) (lf 138552827412566) (lf 35738356211743) (lf 35738356211743)) (lf 671812)) (node (node (lf 5838921751) (lf 2007269) (lf 5838921751) (lf 5838921751)) (node (lf 7449600047) (lf 3277083) (lf 7449600047) (lf 7449600047)) (lf 140200551866543) (lf 6510321741)) (node (node (lf 6375596055) (lf 16980599019) (lf 6375596055) (lf 6375596055)) (node (lf 1999032) (lf 3342667) (lf 1999032) (lf 1999032)) (lf 6778593349) (lf 140202833862871))) (node (node (node (lf 2483134469) (lf 68726792478765) (lf 2483134469) (lf 2483134469)) (node (lf 15167996070) (lf 69826371108926) (lf 15167996070) (lf 15167996070)) (node (lf 137451504222362) (lf 117659958689846) (lf 137451504222362) (lf 137451504222362)) (lf 53331750395977)) (node (node (lf 2214731785) (lf 1007667) (lf 2214731785) (lf 2214731785)) (node (lf 3984766962290204688396) (lf 3350935) (lf 3984766962290204688396) (lf 3984766962290204688396)) (node (lf 34638576148511) (lf 139653010145376) (lf 34638576148511) (lf 34638576148511)) (lf 51682885648406)) (node (node (lf 3758276616) (lf 16577650871) (lf 3758276616) (lf 3758276616)) (node (lf 12819226791) (lf 3195197) (lf 12819226791) (lf 12819226791)) (lf 1581121) (lf 16980353243)) (node (node (lf 12819095703) (lf 16846250171) (lf 12819095703) (lf 12819095703)) (node (lf 855785096552431766) (lf 3178845) (lf 855785096552431766) (lf 855785096552431766)) (lf 179227241136199) (lf 53332622835744))) (node (node (node (lf 1188989885118226436) (lf 139104127639725) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1515697) (lf 9445881521099197104318) (lf 1515697) (lf 1515697)) (node (lf 68723839311917) (lf 139650191573046) (lf 68723839311917) (lf 68723839311917)) (lf 123709085524113)) (node (node (lf 5436219409) (lf 2023669) (lf 5436219409) (lf 5436219409)) (node (lf 129753983303820) (lf 3162383) (lf 129753983303820) (lf 129753983303820)) (node (lf 106115691405471) (lf 2064508) (lf 106115691405471) (lf 106115691405471)) (lf 9076798001593970114710)) (node (node (lf 1270064574955216914) (lf 8389615707) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 11879702701) (lf 3277119) (lf 11879702701) (lf 11879702701)) (lf 292768064666533936) (lf 69825498701915)) (node (node (lf 53330676293663) (lf 68727664902204) (lf 53330676293663) (lf 53330676293663)) (node (lf 1515577) (lf 3342687) (lf 1515577) (lf 1515577)) (lf 43985364631620) (lf 1892579))) (node (node (node (lf 11611021453) (lf 1135037413930598604) (lf 11611021453) (lf 11611021453)) (node (lf 102816082665643) (lf 141304359002305) (lf 102816082665643) (lf 102816082665643)) (node (lf 35738356244527) (lf 139650460008506) (lf 35738356244527) (lf 35738356244527)) (lf 679955)) (node (node (lf 369322658980085779) (lf 2056439) (lf 369322658980085779) (lf 369322658980085779)) (node (lf 4228259887) (lf 3326223) (lf 4228259887) (lf 4228259887)) (lf 140200686117039) (lf 9224371956933029675162)) (node (node (lf 1269901) (lf 8523833403) (lf 1269901) (lf 1269901)) (node (lf 106114751766673) (lf 3162443) (lf 106114751766673) (lf 106114751766673)) (lf 869299194036617376) (lf 12913153249393756520478)) (node (node (lf 12953329823) (lf 1153060609606975708) (lf 12953329823) (lf 12953329823)) (node (lf 1515703) (lf 3187075) (lf 1515703) (lf 1515703)) (lf 15705260236) (lf 1925227)))) (node (node (node (node (lf 872488965) (lf 1941613) (lf 872488965) (lf 872488965)) (node (lf 15101075617) (lf 69827176546398) (lf 15101075617) (lf 15101075617)) (node (lf 104466155389082) (lf 138550008840236) (lf 104466155389082) (lf 104466155389082)) (lf 7315497029)) (node (node (lf 11678236816) (lf 1648378493627318318) (lf 11678236816) (lf 11678236816)) (node (lf 59927477755949) (lf 3187075) (lf 59927477755949) (lf 59927477755949)) (node (lf 69823350956087) (lf 125359358771296) (lf 69823350956087) (lf 69823350956087)) (lf 753732)) (node (node (lf 10256777044239291965458) (lf 17114783975) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12819243183) (lf 3260715) (lf 12819243183) (lf 12819243183)) (lf 140200551866527) (lf 8389402717)) (node (node (lf 12819112095) (lf 16980599003) (lf 12819112095) (lf 12819112095)) (node (lf 279253966913945638) (lf 3178833) (lf 279253966913945638) (lf 279253966913945638)) (lf 6778626117) (lf 140202699612375))) (node (node (node (lf 1140924421) (lf 68726792429613) (lf 1140924421) (lf 1140924421)) (node (lf 55528357404677) (lf 9445881521099734106334) (lf 55528357404677) (lf 55528357404677)) (node (lf 35738222026797) (lf 123157516910646) (lf 35738222026797) (lf 35738222026797)) (lf 53331750363153)) (node (node (lf 3288473609) (lf 811091) (lf 3288473609) (lf 3288473609)) (node (lf 3984766960640735870988) (lf 3326217) (lf 3984766960640735870988) (lf 3984766960640735870988)) (node (lf 69823216705591) (lf 1867876) (lf 69823216705591) (lf 69823216705591)) (lf 47834259308566)) (node (node (lf 30788473241608) (lf 2056315) (lf 30788473241608) (lf 30788473241608)) (node (lf 35737416622125) (lf 3244349) (lf 35737416622125) (lf 35737416622125)) (lf 35738356260913) (lf 16980386013)) (node (node (lf 14966841503) (lf 16846119099) (lf 14966841503) (lf 14966841503)) (node (lf 1107989974287311014) (lf 3277149) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 127008023060679) (lf 53332488618016))) (node (node (node (lf 13490069641) (lf 139104127590605) (lf 13490069641) (lf 13490069641)) (node (lf 101166882275464) (lf 9445881518900173848766) (lf 101166882275464) (lf 101166882275464)) (node (lf 1423205656064114732) (lf 123157785346106) (lf 1423205656064114732) (lf 1423205656064114732)) (lf 1728595)) (node (node (lf 11879587985) (lf 2056437) (lf 11879587985) (lf 11879587985)) (node (lf 129754184654988) (lf 3211535) (lf 129754184654988) (lf 129754184654988)) (node (lf 140200686117051) (lf 2080894) (lf 140200686117051) (lf 140200686117051)) (lf 123709622509769)) (node (node (lf 12550660251) (lf 8389615675) (lf 12550660251) (lf 12550660251)) (node (lf 12953460911) (lf 3350935) (lf 12953460911) (lf 12953460911)) (lf 292768064666533920) (lf 69825498701911)) (node (node (lf 4362346513) (lf 68727664771132) (lf 4362346513) (lf 4362346513)) (node (lf 4362543159) (lf 3211631) (lf 4362543159) (lf 4362543159)) (lf 14564270279) (lf 1925347))) (node (node (node (lf 13758734477) (lf 1067481769849749676) (lf 13758734477) (lf 13758734477)) (node (lf 12550774955) (lf 141304358772929) (lf 12550774955) (lf 12550774955)) (node (lf 35738356244511) (lf 1572928) (lf 35738356244511) (lf 35738356244511)) (lf 14698602707)) (node (node (lf 1237015) (lf 1126035163149254866) (lf 1237015) (lf 1237015)) (node (lf 7449485359) (lf 3211543) (lf 7449485359) (lf 7449485359)) (lf 140200686117023) (lf 1810525)) (node (node (lf 120957017735308) (lf 8255266875) (lf 120957017735308) (lf 120957017735308)) (node (lf 12953460881) (lf 3195211) (lf 12953460881) (lf 12953460881)) (lf 1153027620231119024) (lf 12913288357932669026334)) (node (node (lf 15100813471) (lf 1153060609606910172) (lf 15100813471) (lf 15100813471)) (node (lf 1581241) (lf 3219847) (lf 1581241) (lf 1581241)) (lf 1679437) (lf 7315742763)))) (node (node (node (node (lf 2483101701) (lf 68726792478821) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454609) (lf 69827176546366) (lf 123708011454609) (lf 123708011454609)) (node (lf 137451705688234) (lf 139649520484396) (lf 137451705688234) (lf 137451705688234)) (lf 15906611405)) (node (node (lf 1187857) (lf 131407344877742) (lf 1187857) (lf 1187857)) (node (lf 3984766962290204688420) (lf 3195139) (lf 3984766962290204688420) (lf 3984766962290204688420)) (node (lf 69823350956079) (lf 1835104) (lf 69823350956079) (lf 69823350956079)) (lf 1761367)) (node (node (lf 14362591383) (lf 17114783959) (lf 14362591383) (lf 14362591383)) (node (lf 12819226795) (lf 3178801) (lf 12819226795) (lf 12819226795)) (lf 9371810785588483047582) (lf 8389369933)) (node (node (lf 10671579287) (lf 16980598971) (lf 10671579287) (lf 10671579287)) (node (lf 279253966913945622) (lf 3211601) (lf 279253966913945622) (lf 279253966913945622)) (lf 11953940561512800755716) (lf 1843297))) (node (node (node (lf 4899020805) (lf 68726792233005) (lf 4899020805) (lf 4899020805)) (node (lf 1368103) (lf 9445881521099734106302) (lf 1368103) (lf 1368103)) (node (lf 68723839311931) (lf 1490998) (lf 68723839311931) (lf 68723839311931)) (lf 1513254010118275088)) (node (node (lf 5435957257) (lf 679987) (lf 5435957257) (lf 5435957257)) (node (lf 96768634470540) (lf 3178765) (lf 96768634470540) (lf 96768634470540)) (node (lf 96114251522628260181950494) (lf 139653278580836) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 9076798002144061571270)) (node (node (lf 3758358536) (lf 8523849851) (lf 3758358536) (lf 3758358536)) (node (lf 35737416605713) (lf 3277117) (lf 35737416605713) (lf 35737416605713)) (lf 35738356260897) (lf 16980353229)) (node (node (lf 1318945) (lf 2072701) (lf 1318945) (lf 1318945)) (node (lf 1107989974287310998) (lf 3211615) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 40136939708425) (lf 6913040483))) (node (node (node (lf 13422952585) (lf 139104127590573) (lf 13422952585) (lf 13422952585)) (node (lf 1400875) (lf 9408965512754617893054) (lf 1400875) (lf 1400875)) (node (lf 1564735) (lf 1523770) (lf 1564735) (lf 1564735)) (lf 712787)) (node (node (lf 7674638256168252833928) (lf 2007267) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1433647) (lf 3244303) (lf 1433647) (lf 1433647)) (node (lf 106115691372719) (lf 139654889193596) (lf 106115691372719) (lf 106115691372719)) (lf 6376104027)) (node (node (lf 14698373275) (lf 8523833451) (lf 14698373275) (lf 14698373275)) (node (lf 12953460909) (lf 3227973) (lf 12953460909) (lf 12953460909)) (lf 292768064398032928) (lf 69825498701855)) (node (node (lf 6510092321) (lf 68726725247036) (lf 6510092321) (lf 6510092321)) (node (lf 466999) (lf 3285391) (lf 466999) (lf 466999)) (lf 181426532859980) (lf 59380406698052))) (node (node (node (lf 148437157003280) (lf 69826438324327) (lf 148437157003280) (lf 148437157003280)) (node (lf 15772000427) (lf 141304291885280) (lf 15772000427) (lf 15772000427)) (node (lf 69823350956091) (lf 1638472) (lf 69823350956091) (lf 69823350956091)) (lf 6174687300)) (node (node (lf 3691175955) (lf 16980549861) (lf 3691175955) (lf 3691175955)) (node (lf 4228243499) (lf 3227927) (lf 4228243499) (lf 4228243499)) (lf 105015911309487) (lf 6510321755)) (node (node (lf 6375612447) (lf 8255135803) (lf 6375612447) (lf 6375612447)) (node (lf 3959873587) (lf 3244363) (lf 3959873587) (lf 3959873587)) (lf 1153027620231119008) (lf 12913288357382577635358)) (node (node (lf 123708011454623) (lf 1139548161054703836) (lf 123708011454623) (lf 123708011454623)) (node (lf 1531963) (lf 100067101294636) (lf 1531963) (lf 1531963)) (lf 5436448837) (lf 16040960235)))) (node (node (node (node (lf 4630585349) (lf 59930565189677) (lf 4630585349) (lf 4630585349)) (node (lf 1400999) (lf 69827176415294) (lf 1400999) (lf 1400999)) (node (lf 137451705688218) (lf 102266795671606) (lf 137451705688218) (lf 137451705688218)) (lf 15906480269)) (node (node (lf 1140957193) (lf 1007699) (lf 1140957193) (lf 1140957193)) (node (lf 3984712917445207425036) (lf 3285391) (lf 3984712917445207425036) (lf 3984712917445207425036)) (node (lf 69823350956063) (lf 138553498501216) (lf 69823350956063) (lf 69823350956063)) (lf 51682885648454)) (node (node (lf 3758358550) (lf 17114783927) (lf 3758358550) (lf 3758358550)) (node (lf 16040452267) (lf 3178813) (lf 16040452267) (lf 16040452267)) (lf 9371806279240076607646) (lf 12839492374438441861196)) (node (node (lf 12819095707) (lf 17114816699) (lf 12819095707) (lf 12819095707)) (node (lf 279253966913847318) (lf 3342673) (lf 279253966913847318) (lf 279253966913847318)) (lf 179227241021511) (lf 53332622934048))) (node (node (node (lf 4899086345) (lf 139104127639781) (lf 4899086345) (lf 4899086345)) (node (lf 1499303) (lf 9445881521099733975230) (lf 1499303) (lf 1499303)) (node (lf 68723570860077) (lf 138550679928886) (lf 68723570860077) (lf 68723570860077)) (lf 1513262256791060496)) (node (node (lf 3288604689) (lf 67076786634802) (lf 3288604689) (lf 3288604689)) (node (lf 129754184655018) (lf 3326221) (lf 129754184655018) (lf 129754184655018)) (node (lf 106115691405487) (lf 1884262) (lf 106115691405487) (lf 106115691405487)) (lf 9076798002144061571222)) (node (node (lf 1269787) (lf 8389615723) (lf 1269787) (lf 1269787)) (node (lf 1369121227842879504) (lf 3326269) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 35738356162593) (lf 1826911)) (node (node (lf 4362346527) (lf 68727664902236) (lf 4362346527) (lf 4362346527)) (node (lf 1107989974220062870) (lf 3277151) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 44535120437257) (lf 7181475939))) (node (node (node (lf 1207006482650996740) (lf 139104127393965) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 1342130966160048171) (lf 141304359002337) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 35738356244535) (lf 138550948364346) (lf 35738356244535) (lf 35738356244535)) (lf 745555)) (node (node (lf 3422740499) (lf 2007251) (lf 3422740499) (lf 3422740499)) (node (lf 3288719399) (lf 3260687) (lf 3288719399) (lf 3288719399)) (lf 106115691372703) (lf 6241869851)) (node (node (lf 119859250970779) (lf 8523833435) (lf 119859250970779) (lf 119859250970779)) (node (lf 11879686289) (lf 3227975) (lf 11879686289) (lf 11879686289)) (lf 292766964886405152) (lf 69825364418591)) (node (node (lf 53330676293649) (lf 1153060609606975724) (lf 53330676293649) (lf 53330676293649)) (node (lf 532537) (lf 3252619) (lf 532537) (lf 532537)) (lf 1794253) (lf 60480052543526))) (node (node (node (lf 1302673) (lf 69826438324271) (lf 1302673) (lf 1302673)) (node (lf 59926672416811) (lf 141304291655872) (lf 59926672416811) (lf 59926672416811)) (node (lf 35738356211759) (lf 1753174) (lf 35738356211759) (lf 35738356211759)) (lf 753746)) (node (node (lf 3691241495) (lf 2072821) (lf 3691241495) (lf 3691241495)) (node (lf 7449468967) (lf 3195163) (lf 7449468967) (lf 7449468967)) (lf 105015911309471) (lf 8389369947)) (node (node (lf 4228112407) (lf 17114833147) (lf 4228112407) (lf 4228112407)) (node (lf 3691405331) (lf 3260747) (lf 3691405331) (lf 3691405331)) (lf 1153027619828400288) (lf 123710025195735)) (node (node (lf 12953329809) (lf 1153060609204256988) (lf 12953329809) (lf 12953329809)) (node (lf 4501284810151336230954) (lf 123156845821996) (lf 4501284810151336230954) (lf 4501284810151336230954)) (lf 6241787981) (lf 15906726059)))))
set_option maxRecDepth 524288 in
private def p1652099 : Prog := (q (q (ReplayFast.packedGroup 6 0xac4021834c801701dc08e8075024a049c13681890016003e015804c801709b403a8077023a049c09280310312070409181570226074416582b504760ac4023804d0316003c014800b03a6010c01b8199045e06840f78164806301dc1368030809703e4161403180ea079c0e981eb057a049c08e8123041e00b4018804b02ae010c089826f0575083e03a8125024e04740c4c0d7059a044c0408156827b02ec0404077853e01d411f80f702a601dc0dd834304f204f4131820f02160c5203bc07501ee05540a9826d03ce07ac0e781d302fa042c065831f00ee0c540c482d904ca05fc0fc82fb04ed05f607b807503d601c40a982b7044e05f4155421384f601320e8c26d055501de03b807503d601c40e882a704250b9615582f101010aae12c825504ae044c15a82e08427063417282e30526007412a834a82ff07240bf416f842609f2008c1a303d6013401682a702de063400882ab05cd09e61328278825708240954197832e0664028430782c6068a15bc2b705090be6113825505e5026e05f836680cf08cc11a809b04460424044806702890bae1268111066d0b560aa82d503d501c60ea8070856f05540f580bb056d0b5605b82b680ef01dc0aa803103d50ade0188080850701dc0cec0cd02a905f60be819c84a3094418742118246047418341d183a20baa0f9c1d304a2070c121814d03cd03be0778087020904fe09f8320837b094c19b41b983ce03ac0de829281830a7c13c407180e2079a010c0c100420a0a0cdc27906e209dc0cd830483670794174416b836605aa0d7c2970661066e0e4821102f105fe0cd81b881d7079c0bf81e881d303ac0d780e88287080c053413f83a604fa098c26504f904ae066833c820703e407040d181ba04aa058c1cd039205e204cc359025e093a00dc1310136006c08182d50066034405880530131040e04d801b0286040a098c1310136006c0bc814305f102660c2805a803704c400d8099056d050e02980d181a20b5204cc09b0262006c00c8179025e050c0f982f904d2019c04c808902890dc613b818504f104ae09580e286df0854131827c82630154135813086db072c1a7827883eb05840fa4361821e0cda060c28701820a0a17cc269021109861358055020d05d60ff8174837301540dc425183860d5a06fc25106c100e606f8038841f083c1804217847a0982107c211042d06c610782f8835f09240224173836205cc0d7424f82b6057406980788457099408340c983760d0a032c111068901160328044811303140648088840b093c102827083eb068411581f483ef02ec05b81f680f301fc03c8022805300b401481e88413093c104827086d7070c0f341ab845a06aa1b4c11102a10ab600e82ad002d0d9e12a8366834f06540d3436784ae0cf21acc07f06b10d96114828486c7048c1434361837e09ca19bc1c304e5036606c83368253037401f812886bf0904070425d84ba05621a5c21f05090d0e11f827885eb09ec17a425d866e04d212dc22704b609740c082e0825304a407242fb85f20caa10bc21702f10be6109817885ef00ec076405f80be011a17ac073009902ce059817885e706d40cf81c78302071a178c0bb05090bae0de81e685d30ccc16dc29706490a9e0bf817d034506060cf81810341071e15382eb038d07660da801d01ae0ba417781d9032a0d040cf8181038d0b5e037811b02a50a6618d829906650b4e17681d880c301bc0308046836b065c0da819e859f06340f442c1832e06f40cf426184c2083c13e41ad824a049c0d6418b837a070417041898316062416042c9835a0a940b342c183a2075419e4039833200f401c42bd8332067a04bc0510582025a02bc05700b50176126824302a60544139805d036a076401782a905e10ade04d817502f106e613581b8856b0b4c16742af85a60aba155c2d305550ac617b82bc854b0bdc16b429385f60d2a000c2fb000109be17d82c8803b0be4158801c835b0ad400e41a9832a01040d440d7835a0072000c2a50001030e0e1826e806700cc06140d181ae0342111c09b020905d61348104804305d411182db05f60bca00fc021003e051a0d6c2f5056d05ae0b581ac826b04dc09a80228523036c1a14239852608e4148435d84e6089c0ce435b84160caa1acc0db02bd0d5e126827285ab026c0564243849a0a1a11dc2f705a907c612181f104750b86170817486ab08c40704353844e067a162c03f007a0b121a8c04101c90ace159801c85bb0b740ba434f84be0cca1a6c075008d0b7e0b0834085b305840d1408f811e03aa153c175054e0b7a059c01b01650a8e00e812d056e0bd4168427f85460b640ba427b805600a40aa413f832a06a209ec27b046609fa04cc0990046014c09f81068133026409e433b85320cea1a5c2db02e904f609e8104828705040a1802286930a5c147c1e1048a0a3a079c0f302ad04c604d8108825f04bc09840d181a2008a1a3c1390276008a1a2c24d041609c2098c1310045030e061806300450d0e0698022868306540d042bf85f60afa06ac0d501f6024a19fc30101aa0c6a161c23f01c10b0616082f505850cf600e817505660bec16d433b84be09da15cc041008d0aa600e82a905710ce603a8152866f006405942c58002007415282fb0565033e0178081803a033c15882f9058901ee040807b0045) (ReplayFast.packedGroup 6 0xacc17781dd03ce06e40dd81f900aa04c417d801103820c1a008c075000a03cc02682c10056035c00e833d01020bbc171820703ba07a40fa818c801f003c0d7828f063d003e12f8267062d00260048005001e0c6408c811b022e0c44002831904a6043407b80df04e60714008802700e6008402e4027804e055a007c115001e091c07c808e802303dc1048010801f003c08b830c801f0c54004c0090222001402f81150012044411183008013002408a80050602017c1114009801e01cc0378005001209a4135817902f6019c08f82b301be08241494009801e053c03a807300de03f408a8005005a037c104802f00620a8c05e802f0412037c0398005008a00241884045820e06940228049061900b6038800f029e01cc08a8005020a0254016831101be0824017800985c20abc0308008805b01c4007814f00ea01cc08a8107005a0c240228049848e03ba016c115020a0254024830b01be082401782e1055e0024105802c809309141308105012a078414a820102f205ec06f820905c20abc024800880e3003c039806f023e037c104833d005f0714017405f84ce005e00d8304801302a40528009002d003e07b800e8063001409081a903b60a4c176402f841a09d2007c02f02ae003c00280cd006203f402f82a280cf092c133827106220186105805d80ce0cb2024c35b00ce0c32018c12101be0824018835d04ea060c0324031819a071419e400f81ee003c017c0b902ad008606f820500420cf2007c05f01fa0014017812d05a2035c0078156805f03cc013c05d009900860e2816306b900460088073067900460328156800b00c400880f7004201ec0a8800502a601bc0f2802f04da0c5412c82850176009a010c26d002203dc00281e500360c04010815102a6032c017806f004f009c0ec82868043099408a812304560414186808701f203a2008c005002200c418a825901ee0474143828504da0794030804b061a034405f8076802300c411f826d009203dc00281e50292072c098801b0602004402982c301f20c34013812306c6018404881b5061a0a040a2802302ea009410d81d902f60082008c23f039604c4132822b021201c4062821b030e0042048c0b503b201cc0ce407785ea0762010c285044202fc10f80e700820082038c269013501760158080809300c400280f704da07940e5805d02160c540388067063e0c340ca8341024606a404880770082018417980470092087c10e807302da0b2202ec30100ba0b0a038c1cb047a099413e80710361008614982d30041026e0ff8108812301040d5835080f708fc0a1405d842e085402e8091016501de1b2835080e3077c0bf40658196019202ec23d00b90196088812a804f09340324003804e000a02ec1c906dd00ee11e80aa80630cc4018803b049a0a1407b800503ca01c40a880bb00b901c61ab81bf038a093407b8243050a05440a981d7017604ac067403182460c3407c8031060204441a2835f0655019e07c835e80cb095412b82270249016e00d830080630474018403b82220434180803180360c52005c06f0015004603d805a800b0014008803100760c9c11f8065058603e404d830a80cb03c4070403b8062004408880f706ae07140df836902a6032c037812a806300440028123061603e401882c3064d00c6032802d820609041914011800a0bfc07b8011005a0c9c0258077061500b600280f700220934142802d0626043416b815102a600bc09e402d800a006c17f4011822a048c18580f901c208c4047400b80e60aca002c00b005a001407b807502a6004403a833901420552008c07502aa013413d801103820aac14381d505c900461a98070800b00b4018812702920a04005802d006203c4091807500760994026800500220a7c064401180ea004201dc0f9061d00c6091811501ee0b0c01d402d8386093401680f100ea00c401680670222048c076812781f20842076c0f900360bf2033c12304da03e4128402d8386093407b8075005a00c60b78070805b0384118807503860a040a4811502460d5c0888067006200b2033c11504220bdc023402d80ce0bf2005c281029203dc0058165022a048c01682eb00770c3c07c8127027e00ec1aa80ec824f03e4124803181da00ec1a6402d82fa070c0f9807503d600b415e8127006105f608e830300360c5a0b2c16502de0cc20b2c07502ca09340e1807082cb01d40be815303820594143815503aa003c172416f82220ce20b2c24d02fa0704155407180e20ada055c1cd02dd002e00580f704da02ac025830b0246026e0b2807300de026c142828703b202fc10f80e3045a0bca04dc229044e0be4071818101360a220b2c30b024603dc1368155019603340268047007e0b140ec800706c6089c0d04125838e0d4a055c00b01ee09b417f804b0616048c03bc01b0626096409480d1050a0a1c05f807700e6076203bc0f7009a09ec0ec40438492011c01bc0f905ed002e07b8077001600dc0e081bb024a049c08a8075047e010c0a580cd009a000c0a1823f04ca041413e8095040602aa021c1bb022a01d411f8165009a009c021416580ea07040dd8125024e045411f804d0006010e021814382060842001c0030559010e11f8265020a09f404a8142806f01dc03a81eb006e00b6016804c806f01d409382bd03ce074c018c123035a)) (q (ReplayFast.packedGroup 5 0xb04020803f058a035c00e8007001a0bbc17181a303ba0704167400f80060014008833503ca003a008c0050006002c0888016800703dc012823f02060014012823f004e000c03a832480070014012800b047e009c0018001061a0c940aa83150216037409480e3016e00a40404003804a012c0088005004a01d40014011803600041868155000a0094005823f004e0004026804704f600fc0208301063e0c9405180cb00220b0415980d7003a0bbc17181dd03ce07a407581b9037606340fc813103ea0bea014c0750002084a012c0250662002c0868314804b006c198800b02220c02010c141020a031c14a400b800a002c199400f85d200aa005c0f7001600a4017802d004a0014007802100de037c102819503020b7c16e8293054a0bb40b381db034d00be120832a805300a418f402d847e0cc2014c00b047e0cc4014800b048206940f0832b001e0cbc016831d004a00040b080df06ba07140a9820500e60b7413f82a505c605a40c78170801f0004007402d846e08c40b5400f83da003c0a8400b81ee002c014c00106720c92005c005006e002a007c1f7001d00860008152801f00040a9815100de01cc00780808017040c0108029061e037400080e501c604a40a98151007a02dc039800b05520afc12d810100a2065c0db819e8053008418680dd04a6000409480e501c6040407f815101be09c401e80b703f6027c04b402180420c52012c00106710086198800102a2054c039806f00b6037c017820901960cf2007c02f01be0192000c001000a0cca004c10b0335000607b802100620002001c23f004e0c92000c0210002045c025830c80030004025802080030004122831e80030c541868021022a00141a7800f029a052c004811f024200b416d81050456014c0278039000608fc10080c7044a07c40118193004a00041594003820a0254130823f052a073c0f381bb04fa080c0ba81790076000c014804c8007007400182c70225000e0e780eb065601340238003058a022c0534037852e00aa000c001009a001c0d0400f801e00c4010402d847e00b41464031800a08fc013811500620c941a68247006d00c601882db061a01d415c4031800a0d3c08a80430062045c18a8343047e09dc0ba80b0806300141a7830b00ea03240f381cf006208e2021c005005500c611f802d868609dc0fe80b0805708fc1b6400f801e0c7a013c29706d9003e010800f022a00141a7802b00ea009a015c115022e010c186402786920c92010c009066100460f1817e801f0024007804b0661003e08a8009001e0cc41868315023e04841158325061a01d4079823f000a0134160802b01ae) (q (ReplayFast.packedGroup 4 0x34418f808d02e6005406a4003800200a411f833104820cac00183328003000418d8013003a00a40078233048208fc1988009062a094c00283470186080c00380d90601001600e801300020c6c014823300120c5411f8331001e0564002833e801304cc0044013804a0cc40368001063601e4006807f01a60dac0e78029046208cc0108013062a031c129802b837a030c0878203015e0c02014c01d01c100960008281003a0c6c14c80790272093a00ec0fb002f000418d4013852a0a2c1a38024801f003c00e801680170a4406d8053001500460098011006a024c02c80870211007609d8347052200740af401781f6056c0ae80170521008e03180c50045006600d825d02b204dc09a8019015a027410c8177030a015a013c1e5053900960f282a0803b0214192401780fa0c92008c1910649003e14d8324801b020c192400b825e041a004c159020e014c148400784060d6c198823f0675001612983608007043c1a2400181ee000c0058005000e0c640868335047e040c00280030016001c18c810d066a0d3c11f81490012042c06081bb065201d4000831101ba04a416a80e280130014001800b000e0c640868335069e08fc0d98008800f00140018011066a08fc081801b000600141888001060a003c1948075050605540658047009a) (ReplayFast.packedGroup 2 0x5c0008333003a00a411f8331049a00140138099049e0d6418a80030066008c0154005805208fc1988241001a000c00d830106b60074119800b02b204bc19581f500220c72001c001005208fc1208237046208d40a48333003a0c540018301067e056408a80890032051c186801f00d201ac07a80dd06a2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1652099 : (runProg 5 (evenMask 217) (s1652099,get4 s1652099 0) p1652099).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h26 h44 h56 h58 h59 h60 h64 h74 h84 h94 h116 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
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
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u78 := (R (R (R Z3976 u14 14) u56 56) u120 120)
  have u90 := (R (R (R Z4030 u26 26) u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u73 := (R u90 (R u78 (R u74 Z472 74) 78) 90)
  have u76 := (R u90 (R u78 (R u74 Z478 74) 78) 90)
  have u66 := (R u90 (R u78 (R u74 Z483 74) 78) 90)
  have u106 := (R u90 (R u78 (R u74 Z485 74) 78) 90)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u12 := (R (R (R Z3956 u56 56) u76 76) u120 120)
  have u42 := (R (R (R Z4136 u56 56) u106 106) u120 120)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z811 81)
  have u82 := (R u90 (R u84 (R u81 Z892 81) 84) 90)
  have u89 := (R u121 (R u90 (R u81 Z1270 81) 90) 121)
  have good : Claims4 f s1652099 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),(R u101 Z2742 101),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33)⟩,⟨(R u78 Z799 78),Z3211,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1470 u157 157),(R (R Z4013 u56 56) u120 120),(R Z1470 u157 157),(R Z1470 u157 157)⟩,(R u37 Z1910 37)⟩,⟨⟨(R u71 Z321 71),Z2824,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1087,(R (R Z3316 u120 120) u124 124),Z1087,Z1087⟩,⟨Z1559,Z4145,Z1559,Z1559⟩,(R (R (R (R u42 (R Z2141 u10 10) 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u12 Z503 12),(R u121 (R u90 Z2981 90) 121),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u7 Z1149 7),Z3446,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z1594,(R u42 Z2340 42)⟩,⟨⟨(R u7 Z723 7),(R u121 Z3136 121),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u90 (R (R Z1336 u82 82) u89 89) 90) u94 94),Z3670,(R (R u90 (R (R Z1336 u82 82) u89 89) 90) u94 94),(R (R u90 (R (R Z1336 u82 82) u89 89) 90) u94 94)⟩,(R u42 Z1726 42),Z2414⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2762,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R u81 Z859 81) u82 82) u89 89),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R (R u81 Z859 81) u82 82) u89 89),(R (R (R u81 Z859 81) u82 82) u89 89)⟩,⟨(R (R Z1498 u89 89) u94 94),Z4042,(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,Z2022⟩,⟨⟨(R u7 Z339 7),(R u57 Z2925 57),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1100 u150 150),Z3328,(R Z1100 u150 150),(R Z1100 u150 150)⟩,⟨Z1565,Z4152,Z1565,Z1565⟩,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R (R (R u12 (R Z570 u10 10) 12) u44 44) u140 140),(R u121 Z3041 121),(R (R (R u12 (R Z570 u10 10) 12) u44 44) u140 140),(R (R (R u12 (R Z570 u10 10) 12) u44 44) u140 140)⟩,⟨(R u71 Z1172 71),Z3599,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z1606,(R u78 Z2365 78)⟩,⟨⟨(R u71 Z748 71),(R u121 Z3149 121),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1388 u89 89),Z3742,(R Z1388 u89 89),(R Z1388 u89 89)⟩,(R (R (R Z1791 u3 3) u33 33) u39 39),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z2788,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z3261,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1515,Z4049,Z1515,Z1515⟩,Z2055⟩,⟨⟨(R u7 Z344 7),(R u121 Z2930 121),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1127 u82 82) u94 94),Z3382,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z1582,(R (R Z4163 u56 56) u120 120),Z1582,Z1582⟩,Z2222⟩,⟨⟨(R (R Z621 u5 5) u14 14),(R u57 Z3111 57),(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,⟨(R u84 Z1209 84),Z3610,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R Z1628 u64 64) u160 160),Z2385⟩,⟨⟨Z768,(R (R (R Z3180 u58 58) u64 64) u190 190),Z768,Z768⟩,⟨Z1394,Z3757,Z1394,Z1394⟩,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u121 (R u81 Z2529 81) 121)⟩⟩,⟨⟨⟨(R u78 Z287 78),(R Z2800 u120 120),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1051,Z3294,Z1051,Z1051⟩,⟨Z1555,Z4064,Z1555,Z1555⟩,(R u57 (R u42 Z2074 42) 57)⟩,⟨⟨(R (R Z410 u10 10) u137 137),(R u121 Z2935 121),(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,⟨(R u7 Z1137 7),Z3390,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z1588,Z2325⟩,⟨⟨(R u78 (R u74 Z683 74) 78),(R u57 Z3118 57),(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨Z1222,Z3661,Z1222,Z1222⟩,(R Z1653 u94 94),(R Z2404 u39 39)⟩,⟨⟨(R u78 Z787 78),(R Z3207 u94 94),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z3866,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2700⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2753,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u78 Z800 78),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R (R Z1494 u89 89) u94 94),Z4015,(R (R Z1494 u89 89) u94 94),(R (R Z1494 u89 89) u94 94)⟩,(R u37 Z1911 37)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z2829 u39 39) u56 56),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z1091,Z3318,Z1091,Z1091⟩,⟨Z1560,Z4147,Z1560,Z1560⟩,(R (R (R (R u42 (R Z2143 u10 10) 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R Z519 u3 3),(R u121 Z3036 121),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u71 Z1163 71),Z3522,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z1595,(R u42 Z2341 42)⟩,⟨⟨(R u71 Z739 71),(R u121 Z3137 121),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1363 u59 59) u155 155),Z3689,(R (R Z1363 u59 59) u155 155),(R (R Z1363 u59 59) u155 155)⟩,(R u42 Z1729 42),Z2420⟩⟩,⟨⟨⟨(R u12 Z152 12),Z2771,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z883,Z3258,Z883,Z883⟩,⟨Z1502,Z4043,Z1502,Z1502⟩,Z2029⟩,⟨⟨(R u7 Z340 7),(R u57 Z2926 57),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1101 u150 150),Z3359,(R Z1101 u150 150),(R Z1101 u150 150)⟩,⟨Z1566,(R (R Z4154 u56 56) u120 120),Z1566,Z1566⟩,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R (R (R u12 Z571 12) u44 44) u140 140),Z3105,(R (R (R u12 Z571 12) u44 44) u140 140),(R (R (R u12 Z571 12) u44 44) u140 140)⟩,⟨Z1184,Z3601,Z1184,Z1184⟩,Z1608,(R u78 Z2371 78)⟩,⟨⟨(R u71 Z751 71),(R u121 Z3150 121),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1389 u89 89),Z3746,(R Z1389 u89 89),(R Z1389 u89 89)⟩,Z1799,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z2796,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 (R Z1017 u82 82) 84),Z3262,(R u84 (R Z1017 u82 82) 84),(R u84 (R Z1017 u82 82) 84)⟩,⟨(R (R Z1525 u14 14) u26 26),Z4058,(R (R Z1525 u14 14) u26 26),(R (R Z1525 u14 14) u26 26)⟩,Z2064⟩,⟨⟨(R u71 Z368 71),(R u121 Z2931 121),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1128 u82 82) u94 94),Z3384,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z1583,(R (R Z4164 u56 56) u120 120),Z1583,Z1583⟩,Z2254⟩,⟨⟨(R u78 Z628 78),(R u57 Z3112 57),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u84 Z1213 84),Z3613,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R Z1629 u64 64) u160 160),Z2388⟩,⟨⟨(R u12 Z775 12),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u60 Z1401 60),Z3820,(R u60 Z1401 60),(R u60 Z1401 60)⟩,(R u116 Z1852 116),(R u121 (R u81 Z2532 81) 121)⟩⟩,⟨⟨⟨(R u78 Z293 78),(R Z2802 u120 120),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u81 Z1054 81),Z3300,(R u81 Z1054 81),(R u81 Z1054 81)⟩,⟨Z1556,(R (R Z4075 u56 56) u120 120),Z1556,Z1556⟩,(R u121 Z2102 121)⟩,⟨⟨Z493,(R u121 (R Z2945 u89 89) 121),Z493,Z493⟩,⟨(R u7 Z1139 7),Z3424,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z1589,Z2329⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R u57 Z3123 57),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u84 Z1225 84),Z3663,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R Z1654 u94 94),(R Z2406 u39 39)⟩,⟨⟨(R u78 Z788 78),(R Z3208 u94 94),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u90 (R u84 Z1431 84) 90),Z3868,(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,Z1905,(R u37 Z2710 37)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z804,(R (R (R Z3233 u59 59) u64 64) u191 191),Z804,Z804⟩,⟨(R (R Z1495 u89 89) u94 94),Z4016,(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,(R u101 Z1939 101)⟩,⟨⟨Z334,(R (R Z2855 u103 103) u120 120),Z334,Z334⟩,⟨(R Z1098 u150 150),Z3319,(R Z1098 u150 150),(R Z1098 u150 150)⟩,⟨Z1562,(R (R Z4149 u56 56) u120 120),Z1562,Z1562⟩,Z2170⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u76 76),(R u121 Z3037 121),(R (R (R Z541 u67 67) u73 73) u76 76),(R (R (R Z541 u67 67) u73 73) u76 76)⟩,⟨(R u71 Z1169 71),Z3545,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z1604,(R u42 Z2346 42)⟩,⟨⟨(R u71 Z742 71),(R u121 Z3138 121),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1364 u59 59) u155 155),Z3690,(R (R Z1364 u59 59) u155 155),(R (R Z1364 u59 59) u155 155)⟩,(R Z1735 u33 33),Z2435⟩⟩,⟨⟨⟨(R u12 Z156 12),Z2773,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z917,Z3259,Z917,Z917⟩,⟨Z1504,(R (R Z4046 u56 56) u120 120),Z1504,Z1504⟩,(R (R Z2034 u39 39) u56 56)⟩,⟨⟨(R u7 Z341 7),(R u57 Z2928 57),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1123 u82 82) u94 94),Z3372,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z1579,Z4157,Z1579,Z1579⟩,Z2217⟩,⟨⟨(R (R (R u12 (R Z572 u10 10) 12) u44 44) u140 140),(R u57 Z3106 57),(R (R (R u12 (R Z572 u10 10) 12) u44 44) u140 140),(R (R (R u12 (R Z572 u10 10) 12) u44 44) u140 140)⟩,⟨Z1196,Z3602,Z1196,Z1196⟩,Z1609,(R u78 Z2375 78)⟩,⟨⟨Z758,Z3158,Z758,Z758⟩,⟨(R Z1390 u89 89),Z3752,(R Z1390 u89 89),(R Z1390 u89 89)⟩,Z1822,(R u57 Z2490 57)⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),Z2797,(R (R (R Z189 u66 66) u67 67) u76 76),(R (R (R Z189 u66 66) u67 67) u76 76)⟩,⟨Z1023,Z3263,Z1023,Z1023⟩,⟨Z1553,(R (R Z4061 u56 56) u120 120),Z1553,Z1553⟩,(R u57 (R u42 Z2067 42) 57)⟩,⟨⟨Z386,(R u121 Z2932 121),Z386,Z386⟩,⟨Z1129,Z3385,Z1129,Z1129⟩,⟨Z1584,Z4167,Z1584,Z1584⟩,(R u37 Z2278 37)⟩,⟨⟨(R u78 Z635 78),(R u57 Z3116 57),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u84 Z1219 84),Z3635,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R (R Z1631 u64 64) u160 160),Z2392⟩,⟨⟨(R u12 Z777 12),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u60 (R u12 Z1404 12) 60),Z3823,(R u60 (R u12 Z1404 12) 60),(R u60 (R u12 Z1404 12) 60)⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z2817,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u81 Z1056 81),(R (R Z3311 u120 120) u124 124),(R u81 Z1056 81),(R u81 Z1056 81)⟩,⟨Z1557,(R (R Z4110 u56 56) u120 120),Z1557,Z1557⟩,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u12 Z496 12),(R u121 Z2977 121),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u7 Z1143 7),Z3425,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z1590,(R u42 Z2330 42)⟩,⟨⟨(R u7 Z714 7),(R u57 Z3124 57),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u57 Z1248 57),Z3665,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z1655 u94 94),(R Z2408 u39 39)⟩,⟨⟨Z794,(R Z3209 u94 94),Z794,Z794⟩,⟨Z1447,Z4000,Z1447,Z1447⟩,(R u37 Z1906 37),(R u101 Z2729 101)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2760,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u81 (R u65 Z849 65) 81),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u81 (R u65 Z849 65) 81),(R u81 (R u65 Z849 65) 81)⟩,⟨(R (R Z1496 u89 89) u94 94),Z4034,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,(R u101 Z1941 101)⟩,⟨⟨(R u7 Z335 7),(R u57 Z2924 57),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1099 u150 150),Z3324,(R Z1099 u150 150),(R Z1099 u150 150)⟩,⟨Z1563,Z4151,Z1563,Z1563⟩,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R (R (R u12 (R Z569 u10 10) 12) u44 44) u140 140),(R u121 Z3038 121),(R (R (R u12 (R Z569 u10 10) 12) u44 44) u140 140),(R (R (R u12 (R Z569 u10 10) 12) u44 44) u140 140)⟩,⟨(R u71 Z1171 71),Z3598,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z1605,(R Z2353 u14 14)⟩,⟨⟨(R u71 Z745 71),(R u121 Z3144 121),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1366 u59 59) u155 155),Z3696,(R (R Z1366 u59 59) u155 155),(R (R Z1366 u59 59) u155 155)⟩,(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z2784,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u84 (R u81 Z945 81) 84),Z3260,(R u84 (R u81 Z945 81) 84),(R u84 (R u81 Z945 81) 84)⟩,⟨Z1509,Z4048,Z1509,Z1509⟩,(R (R Z2035 u39 39) u56 56)⟩,⟨⟨(R u7 Z342 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1124 u82 82) u94 94),Z3380,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z1581,(R (R Z4158 u56 56) u120 120),Z1581,Z1581⟩,Z2219⟩,⟨⟨Z599,(R u57 Z3110 57),Z599,Z599⟩,⟨(R (R Z1205 u20 20) u56 56),Z3604,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,Z1614,Z2382⟩,⟨⟨(R u12 Z764 12),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R Z1393 u89 89),Z3754,(R Z1393 u89 89),(R Z1393 u89 89)⟩,Z1831,(R u57 Z2493 57)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z2799,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,⟨(R (R Z1046 u5 5) u17 17),Z3293,(R (R Z1046 u5 5) u17 17),(R (R Z1046 u5 5) u17 17)⟩,⟨Z1554,Z4063,Z1554,Z1554⟩,(R u57 (R u42 Z2070 42) 57)⟩,⟨⟨(R u1 Z401 1),(R u121 Z2933 121),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1135 7),Z3386,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z1585,(R u37 Z2285 37)⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R u57 Z3117 57),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨(R u84 Z1220 84),Z3645,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R (R Z1632 u64 64) u160 160),Z2401⟩,⟨⟨Z778,(R Z3206 u94 94),Z778,Z778⟩,⟨(R u60 (R u12 Z1413 12) 60),Z3854,(R u60 (R u12 Z1413 12) 60),(R u60 (R u12 Z1413 12) 60)⟩,(R u101 Z1891 101),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z2821,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1080,(R (R Z3315 u120 120) u124 124),Z1080,Z1080⟩,⟨Z1558,(R (R Z4143 u56 56) u120 120),Z1558,Z1558⟩,(R (R (R (R u42 (R Z2140 u10 10) 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u12 Z499 12),(R u121 (R u90 Z2979 90) 121),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u7 Z1148 7),Z3443,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z1591,(R u42 Z2335 42)⟩,⟨⟨(R u7 Z722 7),(R u121 Z3132 121),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u57 Z1251 57),Z3666,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R Z1658 u94 94),Z2409⟩,⟨⟨(R u78 Z798 78),(R Z3210 u94 94),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R Z1469 u157 157),Z4010,(R Z1469 u157 157),(R Z1469 u157 157)⟩,(R u37 Z1907 37),(R u101 Z2736 101)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1652099 ok1652099)
