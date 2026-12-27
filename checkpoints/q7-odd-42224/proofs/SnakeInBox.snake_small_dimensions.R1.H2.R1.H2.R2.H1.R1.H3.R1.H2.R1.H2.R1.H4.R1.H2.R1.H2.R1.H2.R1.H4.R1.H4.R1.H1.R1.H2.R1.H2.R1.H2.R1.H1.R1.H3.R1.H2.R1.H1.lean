import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2264376 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3441009) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29139809902627) (lf 565253) (lf 7315742765)) (node (node (lf 918820095555379332) (lf 10201096216) (lf 918820095555379332) (lf 918820095555379332)) (lf 128104984289447) (lf 101553901283135817486237712) (lf 1007699)) (node (node (lf 47830433718291) (lf 16644472884) (lf 47830433718291) (lf 47830433718291)) (lf 62125695672361) (lf 14967087323) (lf 3547567)) (node (node (lf 121508719730843) (lf 131956428636256) (lf 121508719730843) (lf 121508719730843)) (lf 105015911211163) (lf 843875) (lf 3277119))) (node (node (node (lf 2483200005) (lf 3441021) (lf 2483200005) (lf 2483200005)) (lf 99517413499043) (lf 99135754527527676485877768) (lf 62129856929895)) (node (node (lf 3288473609) (lf 10469531676) (lf 3288473609) (lf 3288473609)) (lf 10994736881380318601250) (lf 5570600981) (lf 1040507)) (node (node (lf 7895918115861830975622) (lf 12482895930) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 132503030833297) (lf 123709890863261) (lf 3358995)) (node (lf 4228112407) (lf 851282596235411612) (lf 1603340847549022244) (lf 3260747))) (node (node (node (lf 1122439) (lf 10470088732) (lf 1122439) (lf 1122439)) (lf 56628540137507) (lf 7315529805) (lf 140203773452463)) (node (node (lf 1812127763) (lf 11274879016) (lf 1812127763) (lf 1812127763)) (lf 103915460010125) (lf 122610110881943) (lf 115457138711704186634747998)) (node (node (lf 119307280507029) (lf 16107044931) (lf 119307280507029) (lf 119307280507029)) (lf 31339638579221) (lf 105785658228184424664121374) (lf 3457315)) (node (lf 18144022470681) (lf 12819292319) (lf 7584161895) (lf 3490135))) (node (node (node (lf 92919001325701) (lf 15033171975) (lf 92919001325701) (lf 92919001325701)) (lf 8486322024707295297670) (lf 647239) (lf 132507192074417)) (node (node (lf 1946329093) (lf 123156845821996) (lf 1946329093) (lf 1946329093)) (lf 4228243495) (lf 6510288921) (lf 1729453183866896480)) (node (node (lf 10404369013426501156891) (lf 15033172047) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 93696104703966975552176150) (lf 106389051217826615441096736) (lf 3309873)) (node (lf 123705863905425) (lf 12752126112) (lf 136355080093864) (lf 3539301)))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 1597573) (lf 1597573)) (lf 3557072931) (lf 56630687899719) (lf 7584194605)) (node (node (lf 9961593105864873607174) (lf 13892780056) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 792726454291169416) (lf 132506252353681) (lf 679987)) (node (node (lf 47832446984211) (lf 12214403126) (lf 47832446984211) (lf 47832446984211)) (lf 11216124826914795126800) (lf 1810525) (lf 3227913)) (node (node (lf 121508719730829) (lf 16644882534) (lf 121508719730829) (lf 121508719730829)) (lf 855787295844155546) (lf 6913024035) (lf 3211591))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (lf 99517413499013) (lf 1679555) (lf 69826572574767)) (node (node (lf 10805715085) (lf 117658213859356) (lf 10805715085) (lf 10805715085)) (lf 129205167038635) (lf 6241689621) (lf 8523833451)) (node (node (lf 31337759301653) (lf 126456320278586) (lf 31337759301653) (lf 31337759301653)) (lf 16174686353) (lf 121510666272924) (lf 3490073)) (node (lf 10805829787) (lf 69823216705591) (lf 108203214782563847118798886) (lf 3244369))) (node (node (node (lf 1122313) (lf 11543830572) (lf 1122313) (lf 1122313)) (lf 100616656707747) (lf 5167947789) (lf 1974385)) (node (node (lf 84672462880915) (lf 123156577386536) (lf 84672462880915) (lf 84672462880915)) (lf 6936768500368374268044) (lf 999917878962077846) (lf 115457138711701987074490430)) (node (node (lf 88520954912905) (lf 17046683715) (lf 88520954912905) (lf 88520954912905)) (lf 1387139475112869908) (lf 123710025162911) (lf 3309863)) (node (lf 53328528744465) (lf 105015911309487) (lf 62129454243881) (lf 3318163))) (node (node (node (lf 1155085) (lf 16107044871) (lf 1155085) (lf 1155085)) (lf 57727112241189) (lf 1695943) (lf 132507057660081)) (node (node (lf 99516071190675) (lf 139649520484396) (lf 99516071190675) (lf 99516071190675)) (lf 12819243183) (lf 123709622509721) (lf 3227907)) (node (node (lf 102815008776339) (lf 16107044943) (lf 102815008776339) (lf 102815008776339)) (lf 104465886920854) (lf 123710025212121) (lf 3473717)) (node (lf 1335331) (lf 680003) (lf 7315742763) (lf 3457383)))) (node (node (node (node (lf 1597587) (lf 3539315) (lf 1597587) (lf 1597587)) (lf 29139809902597) (lf 963883583311200390) (lf 7315497005)) (node (node (lf 1433759) (lf 131951596797976) (lf 1433759) (lf 1433759)) (lf 1044931881915941000) (lf 745555) (lf 8523800679)) (node (node (lf 118207768879251) (lf 123157516910646) (lf 118207768879251) (lf 118207768879251)) (lf 11879702697) (lf 6510321741) (lf 3195149)) (node (node (lf 8117414157133615939724) (lf 17047683198) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12685107373) (lf 7315677221) (lf 3408201))) (node (node (node (lf 11074183301) (lf 3473791) (lf 11074183301) (lf 11074183301)) (lf 810742502000967812) (lf 1925327) (lf 110621361578709332567638062)) (node (node (lf 14026940553) (lf 16644276252) (lf 14026940553) (lf 14026940553)) (lf 11068532859376786292772) (lf 1531274456344330260) (lf 8658051165)) (node (node (lf 48930482233353) (lf 589891) (lf 48930482233353) (lf 48930482233353)) (lf 3557187619) (lf 69825498701915) (lf 3277083)) (node (lf 10671579287) (lf 69823216672799) (lf 128108608413863) (lf 3424597))) (node (node (node (lf 22541666230281) (lf 12214919222) (lf 22541666230281) (lf 22541666230281)) (lf 127005875314855) (lf 15906513101) (lf 111225898279995991999184944)) (node (node (lf 1677893651) (lf 139649252048936) (lf 1677893651) (lf 1677893651)) (lf 8707709974640019669132) (lf 1777753) (lf 17114710206)) (node (node (lf 972861642219094152) (lf 14362001480) (lf 972861642219094152) (lf 972861642219094152)) (lf 12685058213) (lf 8265145767599913156766) (lf 3506473)) (node (lf 10805829785) (lf 140200551833775) (lf 7047028777) (lf 3440993))) (node (node (node (lf 9887797121270329483268) (lf 17046683655) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 89464347826477860678582308) (lf 53331750395977) (lf 1085498367919390896)) (node (node (lf 99516071190661) (lf 13087703092) (lf 99516071190661) (lf 99516071190661)) (lf 16040452267) (lf 123159866687640) (lf 3326211)) (node (node (lf 1286173) (lf 17046683727) (lf 1286173) (lf 1286173)) (lf 104465886920854) (lf 123709890961617) (lf 3408183)) (node (lf 6644097059) (lf 1613893) (lf 16040960235) (lf 3162479)))) (node (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (lf 3020201989) (lf 44535120437257) (lf 131957302050988)) (node (node (lf 1140957193) (lf 94568469331996) (lf 1140957193) (lf 1140957193)) (lf 58826892337187) (lf 5973368901) (lf 7986798647)) (node (node (lf 100615985488019) (lf 139650191573046) (lf 100615985488019) (lf 100615985488019)) (lf 97318390276241) (lf 761933) (lf 3244303)) (node (lf 4228128799) (lf 12685058221) (lf 1603340847951921220) (lf 3539273))) (node (node (node (lf 73735) (lf 3244417) (lf 73735) (lf 73735)) (lf 56627600613411) (lf 1053962173398220994) (lf 140203907735783)) (node (node (lf 7674638256168252833928) (lf 100066832859176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 130304007577771) (lf 103367511432038939215151126) (lf 208915397443676)) (node (node (lf 84628054252200188107210760) (lf 15033172035) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 3691405331) (lf 69825498701855) (lf 3522845)) (node (lf 14966579351) (lf 12819325103) (lf 1071984270166769830) (lf 3359063))) (node (node (node (lf 79791760533807327459983364) (lf 1105992) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 127005875364007) (lf 14832738445) (lf 111225898279994892218925104)) (node (node (lf 1946361877) (lf 11543273516) (lf 1946361877) (lf 1946361877)) (lf 4228259887) (lf 53332287348809) (lf 8658083953)) (node (node (lf 32437673631771) (lf 2031688) (lf 32437673631771) (lf 32437673631771)) (lf 31339772698647) (lf 53332690051153) (lf 3440941)) (node (lf 10805813401) (lf 104466222547104) (lf 136904835915945) (lf 3391845))) (node (node (node (lf 95118293082253) (lf 94568200896536) (lf 95118293082253) (lf 95118293082253)) (lf 89464347826477860678565896) (lf 53331750363153) (lf 974947)) (node (node (lf 810733704834072708) (lf 117659824472116) (lf 810733704834072708) (lf 810733704834072708)) (lf 1450033) (lf 6376104027) (lf 3457285)) (node (node (lf 88521223397525) (lf 131955757547606) (lf 88521223397525) (lf 88521223397525)) (lf 31339638497305) (lf 1013431976714764448) (lf 3522871)) (node (lf 11476983971) (lf 4899512325) (lf 1941613) (lf 3309935))))) (node (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (lf 2751766563) (lf 13691822274) (lf 925805)) (node (node (lf 918828891648401540) (lf 13087473688) (lf 918828891648401540) (lf 918828891648401540)) (lf 128104447402121) (lf 132506252353741) (lf 1007667)) (node (node (lf 30238650343447) (lf 139650057355316) (lf 30238650343447) (lf 30238650343447)) (lf 62125695672337) (lf 14832853147) (lf 3383707)) (node (node (lf 121506840682645) (lf 16644833376) (lf 121506840682645) (lf 121506840682645)) (lf 855787295844155546) (lf 876643) (lf 3326271))) (node (node (node (lf 4630814725) (lf 3473789) (lf 4630814725) (lf 4630814725)) (lf 99517413531813) (lf 99135754527527676485861384) (lf 69826572574827)) (node (node (lf 5435957257) (lf 13087506460) (lf 5435957257) (lf 5435957257)) (lf 102816082665643) (lf 6241853509) (lf 1007723)) (node (node (lf 7896026205551422750854) (lf 13893058618) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11879653521) (lf 123160135155916) (lf 3326231)) (node (lf 6375596055) (lf 1564735) (lf 1603340847951675428) (lf 3293515))) (node (node (node (lf 1237127) (lf 11274616839) (lf 1237127) (lf 1237127)) (lf 56628540203047) (lf 5436448781) (lf 8855513644349823500462)) (node (node (lf 82814444134824463330082835) (lf 11274936360) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 130304812884133) (lf 119311441649815) (lf 115457138711704186634747966)) (node (node (lf 88520954929289) (lf 16107724912) (lf 88520954929289) (lf 88520954929289)) (lf 29140480991253) (lf 123710025195735) (lf 3522851)) (node (lf 53328528793625) (lf 17114325175) (lf 7047274569) (lf 3539287))) (node (node (node (lf 92919001391241) (lf 15033491552) (lf 92919001391241) (lf 92919001391241)) (lf 1384489) (lf 778319) (lf 132507191877809)) (node (node (lf 3557007381) (lf 126455380754476) (lf 3557007381) (lf 3557007381)) (lf 7449468967) (lf 5973286937) (lf 3162371)) (node (node (lf 102815008792731) (lf 15034081376) (lf 102815008792731) (lf 102815008792731)) (lf 93696104730989123407757334) (lf 106390194929471084095537184) (lf 3375413)) (node (lf 15100813465) (lf 12617908384) (lf 136355549880488) (lf 3359079)))) (node (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (lf 29140078370853) (lf 98530627489893313900199942) (lf 893005)) (node (node (lf 1302673) (lf 117657945423896) (lf 1302673) (lf 1302673)) (lf 1044931881915957412) (lf 1008921229322190992) (lf 13651140118577370775602)) (node (node (lf 84023517438318590189256710) (lf 12214460470) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 97318524526761) (lf 6510321755) (lf 3293449)) (node (node (lf 6936696433977169445004) (lf 139653412798566) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103366643761306) (lf 7315726435) (lf 3227975))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (lf 810742502202319010) (lf 1794253) (lf 69826438324327)) (node (node (lf 11879456909) (lf 123155772080156) (lf 11879456909) (lf 11879456909)) (lf 1053937981860438178) (lf 1531274456747098180) (lf 8523833435)) (node (node (lf 31338296188951) (lf 131953878499386) (lf 31338296188951) (lf 31338296188951)) (lf 8855234388183685070992) (lf 123160135041180) (lf 3522841)) (node (lf 10805829783) (lf 69823216705583) (lf 108203214755541699262988326) (lf 3342673))) (node (node (node (lf 22541666164741) (lf 12080021511) (lf 22541666164741) (lf 22541666164741)) (lf 127004935774371) (lf 7315628109) (lf 62129856946257)) (node (node (lf 1220629) (lf 126455112319016) (lf 1220629) (lf 1220629)) (lf 8707709976289488486564) (lf 122060287959190) (lf 115457101795695841518534718)) (node (node (lf 119307817394313) (lf 17047249022) (lf 119307817394313) (lf 119307817394313)) (lf 11363446580124630417428) (lf 140202833862815) (lf 3375401)) (node (lf 10625756950164884652048) (lf 140200551866551) (lf 57731273269289) (lf 3342687))) (node (node (node (lf 24740957921293) (lf 16107233392) (lf 24740957921293) (lf 24740957921293)) (lf 57728185999399) (lf 1827023) (lf 132506789224625)) (node (node (lf 99516339626131) (lf 100067638165556) (lf 99516339626131) (lf 99516339626131)) (lf 16040468655) (lf 136903762043033) (lf 3252619)) (node (node (lf 120409073901723) (lf 16107823216) (lf 120409073901723) (lf 120409073901723)) (lf 12752183462) (lf 123710025212113) (lf 3506485)) (node (lf 2617548835) (lf 811075) (lf 7449960491) (lf 3506535)))) (node (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (lf 3557105701) (lf 1035941177349128326) (lf 132507057873069)) (node (node (lf 1695903) (lf 16644243480) (lf 1695903) (lf 1695903)) (lf 1400875) (lf 679955) (lf 8523800663)) (node (node (lf 100615985504407) (lf 126456051843126) (lf 100615985504407) (lf 100615985504407)) (lf 132503030849705) (lf 794717) (lf 3244301)) (node (lf 8117414157133615890572) (lf 12685107357) (lf 6644342821) (lf 3424585))) (node (node (node (lf 13221798021) (lf 3506559) (lf 13221798021) (lf 13221798021)) (lf 810742502202318980) (lf 1794243) (lf 110621361574202983892762670)) (node (node (lf 11879587985) (lf 139648446742556) (lf 11879587985) (lf 11879587985)) (lf 11068532859376786243596) (lf 1531274456746983444) (lf 1711438235333132380)) (node (node (lf 84628054144109948558278664) (lf 1597512) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 3557187603) (lf 53332690034719) (lf 3326235)) (node (lf 12819095707) (lf 11732412989545260630046) (lf 131407143297191) (lf 3473749))) (node (node (node (lf 40134926016521) (lf 12482723847) (lf 40134926016521) (lf 40134926016521)) (lf 100617059360931) (lf 14027432077) (lf 111225344864161882050265136)) (node (node (lf 1946329107) (lf 98967589650476) (lf 1946329107) (lf 1946329107)) (lf 8707709976289488437388) (lf 6510288983) (lf 17114579134)) (node (node (lf 972865490711134344) (lf 15033172040) (lf 972865490711134344) (lf 972865490711134344)) (lf 103366241058964) (lf 9371954918371161129118) (lf 3522857)) (node (lf 123705863954585) (lf 140200551833759) (lf 62129453998121) (lf 3490145))) (node (node (node (lf 9887797121271134814221) (lf 17046757502) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 89464347790445215167578120) (lf 62127843418185) (lf 1085498367650955440)) (node (node (lf 99516339626117) (lf 12080185396) (lf 99516339626117) (lf 99516339626117)) (lf 12819226791) (lf 136354006220952) (lf 3350935)) (node (node (lf 18143888236557) (lf 17047347326) (lf 18143888236557) (lf 18143888236557)) (lf 31339772813353) (lf 123709890896033) (lf 3424567)) (node (lf 6644129827) (lf 5167980613) (lf 15906726059) (lf 3211631)))) (node (node (node (node (lf 2483101701) (lf 3375485) (lf 2483101701) (lf 2483101701)) (lf 3557072901) (lf 99135754527527676485877828) (lf 130307833036972)) (node (node (lf 3288473613) (lf 98966515908636) (lf 3288473613) (lf 3288473613)) (lf 58827831877675) (lf 5973368853) (lf 7986667575)) (node (node (lf 118209782145171) (lf 12482797626) (lf 118209782145171) (lf 118209782145171)) (lf 132503030833321) (lf 761885) (lf 3260687)) (node (lf 6375612447) (lf 12685058205) (lf 1603340847951921188) (lf 3162443))) (node (node (node (lf 188423) (lf 10200743943) (lf 188423) (lf 188423)) (lf 30239724216359) (lf 1679437) (lf 132507192058031)) (node (node (lf 1204243) (lf 102265856147496) (lf 1204243) (lf 1204243)) (lf 103915460059301) (lf 103367511405016791359471638) (lf 208915800096860)) (node (node (lf 84628054252200188107194376) (lf 15033983072) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 3959840803) (lf 69825364451415) (lf 3522847)) (node (lf 14966841503) (lf 12819325087) (lf 127558852591782) (lf 3408215))) (node (node (node (lf 79791760605864921497911300) (lf 1105999) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 6715398561535624495238) (lf 15906480269) (lf 132507192107241)) (node (node (lf 29138736029701) (lf 11543314476) (lf 29138736029701) (lf 29138736029701)) (lf 7449485359) (lf 53332287348761) (lf 8658083937)) (node (node (lf 32437539397651) (lf 17046683720) (lf 32437539397651) (lf 32437539397651)) (lf 93694038668630720082395158) (lf 53332690051105) (lf 3457325)) (node (lf 10805813393) (lf 12752224432) (lf 136905372803241) (lf 3424613))) (node (node (node (lf 112711552868493) (lf 98966247473176) (lf 112711552868493) (lf 112711552868493)) (lf 92919941079177) (lf 62127843385361) (lf 974931)) (node (node (lf 810733705035423876) (lf 123157382692916) (lf 810733705035423876) (lf 810733705035423876)) (lf 26941189365801) (lf 6241869851) (lf 3482023)) (node (node (lf 88521223397517) (lf 16644751446) (lf 88521223397517) (lf 88521223397517)) (lf 1531963) (lf 1013431976714698912) (lf 3359035)) (node (lf 93469629776035) (lf 4899512325) (lf 7584194667) (lf 3342703))))) (node (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (lf 29140078338083) (lf 13222035588) (lf 7584194637)) (node (node (lf 918828892453707908) (lf 10201137176) (lf 918828892453707908) (lf 918828892453707908)) (lf 128104447385737) (lf 123709085556881) (lf 811091)) (node (node (lf 47832447000599) (lf 102266795671606) (lf 47832447000599) (lf 47832447000599)) (lf 62125695639569) (lf 14967070875) (lf 3178761)) (node (node (lf 103914386137229) (lf 139653010145376) (lf 103914386137229) (lf 103914386137229)) (lf 104466222637226) (lf 811043) (lf 3350935))) (node (node (node (lf 78582687194285503361908741) (lf 3506557) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 95119098552453) (lf 12175328519692063703106) (lf 69826572574823)) (node (node (lf 5436088337) (lf 10469572636) (lf 5436088337) (lf 5436088337)) (lf 102815948431523) (lf 6241853461) (lf 1007707)) (node (node (lf 1253401) (lf 117660227125306) (lf 1253401) (lf 1253401)) (lf 16174686377) (lf 123160135155868) (lf 3375385)) (node (lf 6375858207) (lf 34638576148527) (lf 1892455) (lf 3342667))) (node (node (node (lf 1368199) (lf 11275395112) (lf 1368199) (lf 1368199)) (lf 88858040197222780681601030) (lf 6241755205) (lf 9372026984762365821102)) (node (node (lf 10134659219) (lf 13892911144) (lf 10134659219) (lf 10134659219)) (lf 130303739076749) (lf 122609976533143) (lf 115457138711704186634616894)) (node (node (lf 119307817394327) (lf 2031683) (lf 119307817394327) (lf 119307817394327)) (lf 31339638464533) (lf 140202833862875) (lf 3211559)) (node (lf 18143888220177) (lf 17114325167) (lf 7047274537) (lf 3359067))) (node (node (node (lf 684626317392527492) (lf 15435874311) (lf 684626317392527492) (lf 684626317392527492)) (lf 31338833174565) (lf 909391) (lf 132507057856721)) (node (node (lf 3556941829) (lf 131952938975276) (lf 3556941829) (lf 3556941829)) (lf 7449600047) (lf 53332287234073) (lf 3187075)) (node (node (lf 102814874558611) (lf 15435874383) (lf 102814874558611) (lf 102814874558611)) (lf 93696104730988573316399126) (lf 106390194929471083827036192) (lf 3391797)) (node (lf 15100813457) (lf 565315) (lf 1925227) (lf 3408231)))) (node (node (node (node (lf 1335431) (lf 3473779) (lf 1335431) (lf 1335431)) (lf 24741763391493) (lf 98531217785703672605851654) (lf 892973)) (node (node (lf 1433745) (lf 123155503644696) (lf 1433745) (lf 1433745)) (lf 1044928033423917192) (lf 1080978823360118928) (lf 2039989)) (node (node (lf 87421443301523) (lf 13893025846) (lf 87421443301523) (lf 87421443301523)) (lf 11879702701) (lf 761947) (lf 3326217)) (node (node (lf 8117288054694580748428) (lf 16644964464) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 104466155389082) (lf 7047241797) (lf 3342663))) (node (node (node (lf 10000375941) (lf 3408255) (lf 10000375941) (lf 10000375941)) (lf 774711505958748292) (lf 1925325) (lf 69826438291503)) (node (node (lf 10805715081) (lf 126454307012636) (lf 10805715081) (lf 10805715081)) (lf 1053944579064422562) (lf 1531274456747098132) (lf 8523833403)) (node (node (lf 31338296188949) (lf 16644522042) (lf 31338296188949) (lf 31338296188949)) (lf 3691421747) (lf 1826911) (lf 3195163)) (node (lf 12819112095) (lf 69823216705567) (lf 131407277777095) (lf 3375445))) (node (node (node (lf 40133852209157) (lf 12080701492) (lf 40133852209157) (lf 40133852209157)) (lf 100617059377319) (lf 7315496973) (lf 70926084202577)) (node (node (lf 15944596496403) (lf 131952670539816) (lf 15944596496403) (lf 15944596496403)) (lf 8707655931444491223180) (lf 118761685827734) (lf 140203773386943)) (node (node (lf 720660063086346376) (lf 647240) (lf 720660063086346376) (lf 720660063086346376)) (lf 1387137825643986964) (lf 140202699612375) (lf 3408169)) (node (lf 88521357631641) (lf 140200551866543) (lf 7584161865) (lf 3375457))) (node (node (node (lf 24740957888517) (lf 2031623) (lf 24740957888517) (lf 24740957888517)) (lf 57727112241161) (lf 1958095) (lf 1085498367919587536)) (node (node (lf 86321931657349) (lf 102266661453876) (lf 86321931657349) (lf 86321931657349)) (lf 11745452199) (lf 136904298930329) (lf 3285391)) (node (node (lf 981871590655615122) (lf 2031695) (lf 981871590655615122) (lf 981871590655615122)) (lf 12752183446) (lf 123710025179297) (lf 3522869)) (node (lf 2885984291) (lf 1614019) (lf 7181459499) (lf 3539303)))) (node (node (node (node (lf 873787397950718084) (lf 3449251) (lf 873787397950718084) (lf 873787397950718084)) (lf 2751766533) (lf 44535120453701) (lf 132507057627309)) (node (node (lf 927837191354318982) (lf 139648178307096) (lf 927837191354318982) (lf 927837191354318982)) (lf 32438747504683) (lf 6107619411) (lf 8523800631)) (node (node (lf 118208171548823) (lf 131953610063926) (lf 118208171548823) (lf 118208171548823)) (lf 16174686383) (lf 6510321693) (lf 3162383)) (node (lf 2214846491) (lf 103916399665325) (lf 7046996005) (lf 3457353))) (node (node (node (lf 7231862348606289805445) (lf 3539327) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1368103) (lf 1925315) (lf 132507192090855)) (node (node (lf 14027071633) (lf 94569274638376) (lf 14027071633) (lf 14027071633)) (lf 97318390292645) (lf 1761367) (lf 208915800211564)) (node (node (lf 84628054252200188107210772) (lf 14362001475) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 3959873587) (lf 69825498701911) (lf 3375389)) (node (lf 14966579355) (lf 11732696719070564040734) (lf 130857454854342) (lf 3490133))) (node (node (node (lf 40134926082057) (lf 12483354682) (lf 40134926082057) (lf 40134926082057)) (lf 127005338427555) (lf 15906480325) (lf 111225898279995991998988336)) (node (node (lf 3556941843) (lf 100067101294636) (lf 3556941843) (lf 3556941843)) (lf 1433647) (lf 5973401673) (lf 140203706269886)) (node (node (lf 972865490711117960) (lf 15435874376) (lf 972865490711117960) (lf 972865490711117960)) (lf 1499191) (lf 9371950412022486253726) (lf 3195179)) (node (lf 15100813471) (lf 9371806279240076607646) (lf 136905372803303) (lf 3514795))) (node (node (node (lf 86321394720901) (lf 85772107743256) (lf 86321394720901) (lf 86321394720901)) (lf 89464347826474012186542088) (lf 62128917192781) (lf 1085497268139327664)) (node (node (lf 702645114753925252) (lf 12080242740) (lf 702645114753925252) (lf 702645114753925252)) (lf 16040452263) (lf 136354476007576) (lf 3416479)) (node (node (lf 10478164982626875818004) (lf 123159664394326) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 31339772813337) (lf 123709622460577) (lf 3473719)) (node (lf 87650737709102135901454371) (lf 5167980613) (lf 16040943787) (lf 3244399)))) (node (node (node (node (lf 1409392645) (lf 3391869) (lf 1409392645) (lf 1409392645)) (lf 95119098552483) (lf 99135164195684672269221896) (lf 131957301805228)) (node (node (lf 5435957261) (lf 100066027552796) (lf 5435957261) (lf 5435957261)) (lf 32438747488291) (lf 6241804357) (lf 16712016089)) (node (node (lf 118209782210711) (lf 13087752250) (lf 118209782210711) (lf 118209782210711)) (lf 11879686289) (lf 6241755165) (lf 3293455)) (node (lf 2080595991) (lf 12684992669) (lf 13134568226422138634276) (lf 3195211))) (node (node (node (lf 319495) (lf 10201653272) (lf 319495) (lf 319495)) (lf 56628540153895) (lf 5436448837) (lf 140203907735727)) (node (node (lf 1543675923) (lf 11274838056) (lf 1543675923) (lf 1543675923)) (lf 130303739125925) (lf 103367511432038939215052822) (lf 2089087)) (node (node (lf 88520954929301) (lf 15435874371) (lf 88520954929301) (lf 88520954929301)) (lf 3959840787) (lf 69825364418591) (lf 3178785)) (node (lf 8191210140627843104918) (lf 17114325179) (lf 130857387475110) (lf 3424599))) (node (node (node (lf 84122371432581) (lf 14362001415) (lf 84122371432581) (lf 84122371432581)) (lf 8486285992611741450374) (lf 8707854109071898083468) (lf 132507192107217)) (node (node (lf 1677893637) (lf 13892943916) (lf 1677893637) (lf 1677893637)) (lf 3154468903) (lf 48934106505241) (lf 70927023743073)) (node (node (lf 50031738724379) (lf 14362001487) (lf 50031738724379) (lf 50031738724379)) (lf 93696104730989123407855654) (lf 70925010329633) (lf 3522861)) (node (lf 15100813469) (lf 12752224416) (lf 136355549880550) (lf 3457381))) (node (node (node (lf 95118293049477) (lf 100065759117336) (lf 95118293049477) (lf 95118293049477)) (lf 128104447402149) (lf 62128917192721) (lf 974899)) (node (node (lf 1237015) (lf 126455917625396) (lf 1237015) (lf 1237015)) (lf 62125695688745) (lf 6376087579) (lf 3490053)) (node (node (lf 121506840682651) (lf 139652339056726) (lf 121506840682651) (lf 121506840682651)) (lf 11585104751532957909034) (lf 1013431976446263456) (lf 3391803)) (node (lf 1351717) (lf 630853) (lf 893035) (lf 3375473))))) (node (node (node (node (node (lf 1335429) (lf 3539313) (lf 1335429) (lf 1335429)) (lf 3020202019) (lf 1630279) (lf 7584194605)) (node (node (lf 139271) (lf 10201194520) (lf 139271) (lf 139271)) (lf 128104984289417) (lf 132505178579089) (lf 811059)) (node (node (lf 47830836371475) (lf 13087719478) (lf 47830836371475) (lf 47830836371475)) (lf 11215841098488869093392) (lf 122060556427418) (lf 3211529)) (node (node (lf 121508719730837) (lf 131956831289446) (lf 121508719730837) (lf 121508719730837)) (lf 104466222637210) (lf 7181492323) (lf 3547567))) (node (node (node (lf 9463472261) (lf 3539325) (lf 9463472261) (lf 9463472261)) (lf 99517145063557) (lf 1695949) (lf 62129856897071)) (node (node (lf 5436219409) (lf 13892812828) (lf 5436219409) (lf 5436219409)) (lf 129204227498147) (lf 5973254165) (lf 1007675)) (node (node (lf 13745439023113) (lf 123157785346106) (lf 13745439023113) (lf 13745439023113)) (lf 132503030800529) (lf 1008927827197264028) (lf 3408153)) (node (lf 86441664369572614550798358) (lf 34638576148511) (lf 108203214782563847118798918) (lf 3178833))) (node (node (node (lf 1630343) (lf 11543085063) (lf 1630343) (lf 1630343)) (lf 88859811084653856798556166) (lf 7315497029) (lf 9372022478413690945710)) (node (node (lf 10403111059) (lf 117659019165736) (lf 10403111059) (lf 10403111059)) (lf 130304812884109) (lf 122060287959238) (lf 115457138711704186097745982)) (node (node (lf 119307280507017) (lf 2031811) (lf 119307280507017) (lf 119307280507017)) (lf 1387139475112869924) (lf 140202833862871) (lf 3227943)) (node (lf 53328528777241) (lf 17114325151) (lf 62129454243913) (lf 3211615))) (node (node (node (lf 756683911430455428) (lf 15436144742) (lf 756683911430455428) (lf 756683911430455428)) (lf 22542605918217) (lf 1712335) (lf 132507057856689)) (node (node (lf 86321931657363) (lf 16644407340) (lf 86321931657363) (lf 86321931657363)) (lf 11879702695) (lf 136904298930391) (lf 3195139)) (node (node (lf 120409073885339) (lf 15436734566) (lf 120409073885339) (lf 120409073885339)) (lf 105015642742935) (lf 106390194929469984315408416) (lf 3424565)) (node (lf 8264866511433774596240) (lf 581699) (lf 7449976939) (lf 3424615)))) (node (node (node (node (lf 1335443) (lf 3506547) (lf 1335443) (lf 1335443)) (lf 3020234789) (lf 98531217821735768159698950) (lf 7315497005)) (node (node (lf 1302663) (lf 126454038577176) (lf 1302663) (lf 1302663)) (lf 1044931881915957384) (lf 712787) (lf 2031796)) (node (node (lf 100615582834835) (lf 117659958689846) (lf 100615582834835) (lf 100615582834835)) (lf 132503030849709) (lf 6241869853) (lf 3178765)) (node (node (lf 8117414157133615939732) (lf 139654083887216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12685107381) (lf 7315677253) (lf 3375433))) (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (lf 810740302977712260) (lf 1794255) (lf 110620845065368920025317422)) (node (node (lf 11879456905) (lf 131951865233436) (lf 11879456905) (lf 11879456905)) (lf 1417261) (lf 1531272257321074708) (lf 8255266875)) (node (node (lf 31337759285257) (lf 139650460008506) (lf 31337759285257) (lf 31337759285257)) (lf 3959857203) (lf 53332690034775) (lf 3244315)) (node (lf 14966595743) (lf 69823216672815) (lf 131407277777063) (lf 3391829))) (node (node (node (lf 40134925950981) (lf 12214255623) (lf 40134925950981) (lf 40134925950981)) (lf 127005338443943) (lf 14832771277) (lf 111225898279995991999184976)) (node (node (lf 29138736029715) (lf 16644374568) (lf 29138736029715) (lf 29138736029715)) (lf 8707709976289488486540) (lf 122060220711062) (lf 17114710238)) (node (node (lf 972865490711134356) (lf 1695816) (lf 972865490711134356) (lf 972865490711134356)) (lf 1387139475112755220) (lf 140202699579551) (lf 3457321)) (node (lf 10805829789) (lf 140200551866527) (lf 7584161833) (lf 3408225))) (node (node (node (lf 9887797112474236461060) (lf 2031751) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 31338833158153) (lf 1712209) (lf 1085498367919587504)) (node (node (lf 99516339658901) (lf 12080144436) (lf 99516339658901) (lf 99516339658901)) (lf 12819226795) (lf 136354476007638) (lf 3293443)) (node (node (lf 981886983952621714) (lf 2031823) (lf 981886983952621714) (lf 981886983952621714)) (lf 12282282134) (lf 123710025113761) (lf 3359031)) (node (lf 2886000675) (lf 1630403) (lf 109412288176133265261609002) (lf 3359083)))) (node (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (lf 3557138469) (lf 40136939708425) (lf 131957302051020)) (node (node (lf 1187857) (lf 92369446043676) (lf 1187857) (lf 1187857)) (lf 32438613270563) (lf 5839151123) (lf 7986798679)) (node (node (lf 118209782161559) (lf 16644489270) (lf 118209782161559) (lf 118209782161559)) (lf 11879686313) (lf 6510321693) (lf 3211535)) (node (lf 2214846487) (lf 103916399599773) (lf 7315431461) (lf 3490121))) (node (node (node (lf 1105927) (lf 3211649) (lf 1105927) (lf 1105927)) (lf 30239321546787) (lf 1925339) (lf 140203907735787)) (node (node (lf 14027202705) (lf 98967321215016) (lf 14027202705) (lf 14027202705)) (lf 97318390292621) (lf 103367511432038939215151174) (lf 208915800211548)) (node (node (lf 84628054252196339615170568) (lf 14362894422) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 3691405347) (lf 53332690001951) (lf 3490077)) (node (lf 12819095703) (lf 12819325111) (lf 130857454854310) (lf 3539285))) (node (node (node (lf 79790579942186610048679940) (lf 589831) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 127005875298467) (lf 15906611405) (lf 111225898279995991730552880)) (node (node (lf 29139004497941) (lf 102266124582956) (lf 29139004497941) (lf 29139004497941)) (lf 3288719399) (lf 5973401625) (lf 140203706269886)) (node (node (lf 1269787) (lf 16107044936) (lf 1269787) (lf 1269787)) (lf 34638441930791) (lf 1843297) (lf 3309867)) (node (lf 88521223381137) (lf 12819341489) (lf 132506789404841) (lf 3375461))) (node (node (node (lf 95117487743109) (lf 92369177608216) (lf 95117487743109) (lf 95117487743109)) (lf 89464347826477860678582280) (lf 62128917192777) (lf 1007735)) (node (node (lf 810733705035423890) (lf 13893009460) (lf 810733705035423890) (lf 810733705035423890)) (lf 16040583343) (lf 1794139) (lf 3449251)) (node (node (lf 10478164982626875768844) (lf 126458199326806) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 31339772715033) (lf 1013431976714764496) (lf 3506487)) (node (lf 11208532131) (lf 598085) (lf 130857723322538) (lf 3285391)))) (node (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (lf 99517145063587) (lf 99135754527523827993837576) (lf 1957999)) (node (node (lf 2214731785) (lf 102265050841116) (lf 2214731785) (lf 2214731785)) (lf 10994736874783114616866) (lf 6241804309) (lf 16712007896)) (node (node (lf 6715326495144419672198) (lf 12482838586) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16174686381) (lf 123709890977949) (lf 3326223)) (node (lf 6375596059) (lf 103915996946589) (lf 1603338648525766692) (lf 3244363))) (node (node (node (lf 581639) (lf 10469212167) (lf 581639) (lf 581639)) (lf 30239724199971) (lf 6241787981) (lf 140203773485287)) (node (node (lf 3422724115) (lf 13087604776) (lf 3422724115) (lf 3422724115)) (lf 130304812884139) (lf 122610110881991) (lf 69826438225983)) (node (node (lf 84122774184073) (lf 15436636262) (lf 84122774184073) (lf 84122774184073)) (lf 1482805) (lf 105784551419033653416149022) (lf 3359011)) (node (lf 1318945) (lf 12819292335) (lf 1908841) (lf 3473751))) (node (node (node (lf 92918464454789) (lf 14362402902) (lf 92918464454789) (lf 92918464454789)) (lf 8486322024707362447494) (lf 663631) (lf 132507192107185)) (node (node (lf 3556974613) (lf 117659287601196) (lf 3556974613) (lf 3556974613)) (lf 7449468971) (lf 6510288969) (lf 8657969249)) (node (node (lf 10404368998033204142098) (lf 14362992726) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 93696104730989123407855638) (lf 106390194929471084095537232) (lf 3178801)) (node (lf 10805780625) (lf 104466222547104) (lf 131957033582760) (lf 3506533))) (node (node (node (lf 112711552966797) (lf 102264782405656) (lf 112711552966797) (lf 112711552966797)) (lf 97318121824393) (lf 101553310987325458780586000) (lf 1007715)) (node (node (lf 30238247673875) (lf 131953475846196) (lf 30238247673875) (lf 30238247673875)) (lf 26941055115281) (lf 104576584825608357357961242) (lf 3514795)) (node (node (lf 121506572230805) (lf 126458870415456) (lf 121506572230805) (lf 121506572230805)) (lf 11585104751532957909018) (lf 1013430876934635680) (lf 3440955)) (node (lf 24741763391523) (lf 5167947781) (lf 7315742765) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p2264376 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28fa594cb19164f2a2c35b4b2587360d4a591c6830d0e1ae4590c7dd0b352c7e24784d507ee12bc58eca450b312c6e2c3858913592c6628984ac962f1a042564b15865a0d1a589c10301fe26e2588c21313ab0cb41a547af87ee27523b2c7650f5e2c3e1a58a398d1212b23a7ca390e9d2c3635c8b0b951612b2584c5db0c06263a583c6b5160b282432c4b03820a1a6c1af4b0187760e0e0b1838295ff10242d5475f863a0c3404a4307860e1d7c0444afd8fba166257dc1c70acd294e35987dd94a61f72395c6030d691c06380872a8e2f1c5c0444af993f204ea57bc40915eb16042d34af3936a0d32578c3a307c105be0da816e8df71bec3a74aef84a20daa567c0d9159d2bb608d836e8f3f1e7c2124aeb93ee1eba574c7d90e992b9e24784aa93ab16042cc48098b02123c34b84af13aa1eb4415880895cb045c266455b8ab604d2571c3f70b9a168a570c0e315bf145456d4add8b3e1a142574adb89be2b5a56cc3f7144d2b5e1fb84b295ab045c1b64ad387460daa567c1c7159d2b462718acf80aa04ea566c0df095d050e0a182888f4309241b546ed884a1bb43d04acb84760e941ae4ac985da07e415647298faa1ca237bc7670ed21bdc37d88210fba1ae433f859a958f045c1b74ac58d3208f41ae4ac38b7e16642d18581042e084c47185d911692b06046831d07aa0f824ebc39d07b60f8c1e389d6957f166c33f86b4957b171411e8270957708f42e5827495730f842a58aa6956f037c1a747b990561ee2119c3b7070d08ae115800704652ad60ef832307c11e0638d87f70f012ace0d78ab181660252557c54b0da92ab62a184c69557044c04a49f393e61dea189c31301292aa612885ba954f0ca418a80948f3702cc17580948dcb1b943cd8424954b189429a86c6954711f432c4aa18d421ad254fc32f069a273c35a4a9d902a208254dc48f09712a6620f80a308351b2606f84e306921a2425746c78d9219dc3634a978d5a0df254ac67d0d061b12549c59f152326d41a34a8f84262402546c2f505d60a3a545c8210f6320543d84a89862e29f2543c69507520d7a542c6830d6d1cde1518736950707741f04a818c4a193a3cec79d08491cde1e483848dff1bfc39b43cf879a0f3c04a4a7f8a8e1b4a53ec21d05111c0e381877b06fd291e1dc8a4694f714d43624a5f83520e1c1c581ad14bd29e61e5836c94ef07640a64a758d8a29ce414881a94e30f74537c3c5078e0252536c28f03ee0a42535c6df0a26159a534c3b706d9299e126809494cb27c42574a63854a0b2a530c9f10699297e177809494bb0c6c1484a5b87a60db252cc6a10c1a1ad252bc9c30b55295635386b6946f0acc51b86b494a720144114a51862e088c1484a4f84920dba526c1e309da054a525c3c30da129264da859e948f0eec04a4a458fba20143d94a3d849a28f2521c7d5104929061748a3f835a025251ec3bf06d128ee188824d051d28e637d87688e731c0439c4a3790461d6e402875a946b0c4404a4a338cb2168c518c7ff0fb3207c3ec4a2f85220a3c0fb8230945b0ef41c34a2b8dee1f42514c51702ed289e24784ae944b146c35c472d90321cb23acc767102a1d62505ca0b0f5d288e18b82230511288618b832511c91d5640c8754933724cc42c899a8fb720543ed491d923a215400a4a1f864a0a3a50ec3250ce5286e41487cc943306d40b64a1787521b12313c6270c42285604484250e2e20643ce4a13886e149a508c1b90da5283e1b5836f036e04823e9c7d50fa528362b1881d903a282e40f87ce941327243ff4a0790521ff23f3c8150fcd1de63808778905320ac4144a05820a2542501c52d0d8128064178773902a1dca4ffc4b913fb20bc40a87bc8edb1c043b649fb826e27e63b289f7903e1c9a4fac68b0d6e20244f9c82b103527c64e6876a93df146c35b49ed83fa0a423b7c3c30edd1bd637a895893d7202434549e9864a07441f047058112016c38a88170e09279e0b1838693cb01e4169471f8f1a1bce04486f30e3d278e28b856293c3082c1a349df842e0d1a4eec1f904c1275e0ed8094935307540f280948edf0f1c192876f01291bd64ed89090d9e18e44aa8859129e18f436983a3078e0ef404a891f06521a9c19a868d11e6277446085db0dea0dd4442876f80c626a237ac33512aa1a6442c894f1266104c37a835d06be08d407e828f099e018c4a8810511091bd63b787710e061bd43b1880b0692275c06f888493bb1a641b9823d06ba1dbc381876313b1276e1e186d293b3084c1a349d78d3e1a3427588f312a21604197869713ab123c34549d389d625424e8c32f0d720d244e7c9a71041273637f87b493970cbc1a449c9903e20724e3c4890af5271634c8581041e08f42cd85a913871f5c3f1c82b0fc52706415876e937f0a440588674845b0014007822c937b045c4a849bb82ee05d4036815b02b226e600080890dce206438b471382ee05d4038815b0dd71c4c374c0010dd61ba24dbc59b136b1da44d9c8050fb926c61968348935f207c3d749ad8002109437488130f3d26ae21b852893530a3c14881f704c1269e37b8766934b1a9c35a49a389120c9c33949a1903e1d923afc715102e1d7a4cfc39707020b3a4cec6cd0ce1266e10f8227002926662eb8251051d265e48f899587ee12aa21ac4350029264e12186270b51) (ReplayFast.packedGroup 6 0xd7249bc8c3117a26e2499c1b1018e048a483c4890ce923c631f85f6917f0edc1c883d916c61d7a451c31707b1220e1968811069221ce4d0877090830f2c1c6482b82ce290a198c33106661ba240fc3cb07090e0e1c8830d063a0e0a40cc58313d5205e30188cc8707291c1c18094902b140c1c548138426225a408c32d06bd203e196835c901b1ba4305879e8edf0f143b7480b872e2e72049c6a7153d023e0478092900b1a6c54e401590d60052401c86310091fc641e88028fdf21bc3f847e990a21fba3eac84d0fd11f2642f87d48f8b219c3e447c190821f123d1c8730f811e1642287a28c8721643c243ef808e0fba21cc0450c8510462348410882711a4209440f88c2103a206c4610819102e230840a881f0f9c207440d87ce1032205c3e70815004e00984388013002421c4011802210e200ac9430029201649d80149007220c00a47f1928e00523f7c90700291fa647880148fab24dc00a47c9927e00523e2c8a300291f064a580148f4722fc00a478592660052219c43300290fbe1f78014885310a400a46f18f0a1bc23c1c7850f051cce3c287328e471e14391470d8f0a1c32212c7c9084902263e4808880031f24000470b8f921c2a3a3c8130e8d1e2e409878a8f3b20643ce46e790321b9a388c8190e211bf640b86fc8f0f205c3f841f58f0e07d20d3c787034d1d4e3c387528ebb1e1c3ae4793902a1e4a38ec81f0e391df640f877c8ddf1f5437747978faa1f023cac7d50f2d1c564028714804b20140124743900a200a3a0c8050fd11cfe40287948bdf20ac2f744ff905613fa38cc82b0e31030e41580c28d172034345473b901e1a2a390c8110d151c76405868a8bdf1fbc2f744ff8f8a13fa212c7a3084907d63a181f48e331cfc0fa47158e8207d20d3c73b034d030e39080c281131c7404446fd8e2a022237cc7190111009637c80248ddf1bf401240018dde0002378c6f10001105626c84149697010c5b94b1380762c4a560c08b15812c6e18e8b94959f0fac58d4a5f89be2b3a049c09314bd27162e289c48e0b00e43824a9d89ae2a72552c6dd1549264e34c899294870edc5214a87866a2a1a122c03d0489091e01e82468c631194318448188be1202317c4650c5d18ce23286328a7f118c29f454188c6150202dc03900b5016601c805880af00e402b440f807e103a206c03f0819102e01f840a88ff117c23f410b8076042a559c5d716951b5e1e586d68f3711b43cd49dd88d62aca033c04100cd01960208064891b119c246448b88ce122a090c0430241048e0218122823f010c08f464385da277212fc04504bd0976022825c8aa711b4321425b808a096a130c04504c1100e235855287db0fb4201440587da1012322c46d0c89155623585548aa311ac2a8441187de1042323c46d0c8d104e1f7841285e30bc45a74149808205225f1c62517c316042d44bdf962e1ada5eec3c307c12f6e2a38578953b123c08284b88e371c6c04447818a362a721d9c78107651b9e373800097b3017c1444bd787ee107a5eac23d04e92f4e1bf87630ef720ac3bd4a41816629025e8c8210d712f3e343859a979b046c1b64bcb88a202e2331c6630da927ae41589ea861f0c84187809497930a941c24bc7854e07ea1c0c38105912f160318b5f02aa11640168084978714b42634bc1823a0db25dfc36b049a26a251cca3906912ef622b8459059d2c2e58586b69777045c2644bb9808601141b44bb78c6e1b425dac21310ed2eb622784570ce12e3e1c98bad171d2ece18b83e28a7b14f429d8a1497630fdc5d7cb8309552eb61de839313ce2a9a5d5c6390cdd1cf639e8088882b157c20a84b68e7b1c5440b873c9753023404583d4974f18fc3684a9d81c62a725d2c1150a9213225d1c46b08ce15f23fbc6a10d6d1e063c080888e371fdc38d4ba188ae148a5cfc32d15892e7628183869737249c497853512492e6630a8670972f038c4594b9581160794560839107c52e4e35086c497230e445c7c3bd07bd2e360df83de971705c42944b898c6e184c338410d821a053a5c3c34b170b1d3c1384b838d0a12842cf4b818222132a5bfc48f0959299e1b6836b0226299a5becb7106d52dee126836a8ecf1a843b34b0187262c025bcc1b701292dde28084c696eb03f425c4b7387ba0f8c0db8a3496e30f041df809496df0e4c44e4b6d96461bdc1a34b6b865a27825b4c547098d2abe5378aae96cf038c43a4b65864628d25b1c11306d92d861e883d301292d7e03180b8935710b44d54b5d88da119c3394a4387260e1a3dac7b514861aea5adc6b70d0212aa5acc32301292d5e24784ba96ab11dc32c452b849e19042db45258a5610ac2924b538cfa19ec59c4a9d86921d9e3b38a9d0d6d2d463448341095d2d3e2fa82aa969b0a940fd4b4b849e18ec2db452f865e0d3224ac4950a5e12da5a4c6a10db61b125a3c07903ae064a371c8170dc600025a2c0fd09752d0e07f81368e13204c3844b418c7216d259fc41b096e28ae3dc878e8f7b158c51587bc967b262c34c8918967725f434d8918829302b4014814900c92ce61a48b3793e212b259ac6a71667145c35b47a58f4a1092597c4e101be2cba4fbc2130b9e09e23b2c4e101be144c09d89f70ec92cc62c085c5157a2ba42cd4b2f827627e41a44b2d865a0d82595c479084128fe1b7836d05e6)) (q (ReplayFast.packedGroup 6 0x1f6439f87410b3e107c13385aa9a37169c3f587e70f2e20bc25b8caf8d02335a540c6dd150103ee4f88ada81ef03dc00280fa946b34646578b71039e28d41ed4d1983b6345e19183e29a2b123c25684b71a2726bc3dd4d1193662b0a093c5c3024d343e06f8882824f160424784d5024e0fdc2848d0d8b32342e52284aa8e9f1d3c5fc412789aa102434b848f0b020fdc58f85990fae1f7c3dc8795097612dc20d841f0a5a11bc093857709da21fa684cae3123d2aae06f8aaa9a0f176c4954d0593d61d8a681c48f123e13544cb4d0189621a142cf4cff8f2e1faa67eccdf0d9d33ee353890499f30e341c2839302d933de58c8cf593e20d22679c2f305ea1b42678c67b091e124c2d586e70f12102a677c3f70ba22b6c52285a299db086c1a54cbf82ca0e1a193cb03197e2012189c32706252efe5df83e099d7139c2634ce989ce2da2673c3f70b02138c34b8409163e289c3d687b30fc61cfc2d3864b0835307660e85988d9326844d786c895570de41098aab0d0e1a14532834a988726d455b4aab8426310a29bc7410ee909665b8836b06da096455541a38bfe068a083ca150f3e14dc37481071535339610783010c0e2cc219bc33706721b9a5ccc321090e2e623dec4e10f7a2012503c6c1140e193a671c9b310461aea670caa114121942515c5790afe14b423784b71456108266fc61f0b4d337618f839d07bd336e665860d19b326cc41186b499af1a4c29a86c099ab1ad4504864e99a7180c10986b5139e0d1a61cc6930f7220a425b8c390d81317626f85130d6e20843ed87b110360fdc2e88adb198e330c255860b0bfa1a2433d849317061e9462e82150de1334606c851b194a27ba656ccad199f273c52a4ccd863e0e641f14ccb8c1a309a664c5bb0b6a0bd412d4aeb895e2bac09b4cc787ee1744662c5990d0a12aa2f4c37f01820df41bf85e902be1ccc3d24cc38922143465086b6998318241808b0694e30e645384cbf8f2e1dda65ec8e1073a22aa65dc89b073a234a513c4d7144d32e62708513194a1aca65bc73f0f6532d626b8b7e838305640e081748c4f1964328847d08ea189a3c9c51308ee1acc2118793104132ce18e83e299630f0c1ee4caf96e20f72656c37918dd32ae3d887db0b4616640fe868506a6032c2574ca989c22c62500c33507522b145008c14994f0e9c1d286f8994b20843d884b299470bbc1564ca190421ec425549e5863a279264fc493095d068e2c18c26832f065c0d18562993b1fcc317433d867a124c38e49ef8d4e27ba64dc197026d32662c1859895970cd45654c7d866a040c63e4c978d0a16aa64ac79f0b0a1ba256ec7d9135e100410a8adc8ec30ea436143098ec20c22649c491095532460e181030271323e31186c2991b0f645e0875e99170f0c1b64c8987360e6444c4c87833a0dfa642c45f08c6157a641c3e907ca12aa634c58518d1320601c8c61142931fe31085a698ab0f8c62a83dc92970d744a5835e8097012c10a827898fb0e9c1af4c7b87860daa63cc0d1095d31de29686c498eb0bfc13c4c7380a2071409d4c71846a16a2637c32f17cd31b629688fb11d6151c40288f898d70ec41d7871698d3080c2cd450b8a16158a32bc45f08ca195a21fc43f087a12ca633c79d18cb12b422284ae8e8b1b9c3a24c63892227aa630c3e907ca12ba27cc49109f212b239ec19903361b120e5c73d0395317e1f483eb13d531263568539189131761018585170627aa62dc6ad075618a436143f182ee12cc03483f10069315e4628c5698b308a41a94c578012004c008878498ab0f045534c0181be084c6004c53846a2f82628caa707bd313e31286910d8117ee2fd85830b353136248850b0959312e31185fb0ca131261d686c4988f1a4c4bd4c45940e1942621c59f0fc21f7c3b689cd06961a245664c4185660ac4037829b187f1b943874c3d87c60f741e0875e9803138c6004c3b956e27e45684b4f80122d3a01cc03b007204da61cc4070c3e16d261bc7410ed130d62c085c50b3530ce24086e50f4d30a637887aa94bf036428a8c2914bd30c61fb841f0b3e30be3ec8790985b0fdc615c7b31366167a614c727135e2b6a5f7c8f717dd309e107859a984b03f409b4c2386d60dbc0db8c21818a04823f4c90d0026002400887e8983f1ee43924c1d9462194260dc4e101b214542564c1985e6097260bc6ad14f530563568c0a982703944d64c118d8227f425b4a338602181c23b8a32981f0bac2a94c0d87ee167a53dc69314f5302e34886250d8530262da8c07897e1b3a2adc105091e13843b1876b0f721ca44e6855a980b16042d5455b900a156c2564c038c3e16da600c5d107ee2b7248ec009123929c61f1831d14e12a760048a9c97ff21cc1a54bfd8a6214e450a4bfb80a2072409d4bf980aa174c13c4719852e162438c4bf7809609d24e2c61f1389030e24980ff01852fd617f806b05652fce2738bda97e3124c2564bef8026004400487d497db13f40af4beb8d2a08ec314835d14021b0a5f4c0f301d61fba5f3c0df06912f963038ae297af02243fc862e973b17445eb4b958bd62dce0008757053d2476009801112392d3e00980110f81252e11d894a953f14b43694a9d802600443f74a43852a26e24a5c2371625251e1808658928708dc0ff82748e3f118438f840e927f083c13c493b8d2a) (ReplayFast.packedGroup 6 0x2a8434f8bd78bb6180c4954995846a07f4145464b824e2414196892f032e2e6c34a86a10f02227c0ec864b0a12144c493857f0d3e15e423785bf0bb63614296892b0c06281a325c92f032e2e6c350899509aa192c4924b9b8db2341c34f4995832e26542478925125e1a84325c69f0d6e17642ed881b1a5624aa0cbcd6b09d6249424784ed124e144c49786db1736134409389050d2a1a8442989210f5a1ec43dc882910421f4454d84b716921b043598d83032e10241d7864b0bce11e45eb4d858bb2176c494862512552e6e27584ed1735360e49384d109d62e6c289855e9ad713ac27689251ad6249a6c0c1d9176535fe3f28d7d935e12aa6bdc699047a2aec20b85aa945728ac43f4b8d87462e32515ca2b124a13ac34f85bf0d1a23b410983f71af61f842d1859f0c06160449585d5125135ee093890511da35e61b98d789457049c4828a2b12522b3c34f85d50d1a24ac476860306e6084c57187e11af31db468f4d77959e249c26c848f132e24ac6bac5d50d3d2b3e42a84b5082213442768927091e144c68189970f5a24ac41485d50b6a2d0430f892f0d421b6c66b43f987f20fcc5674a2b9aee10242e58127120a08f434d84b5091e13546ba892703c635e4284851b145615e444f804902aa293407381b9024535e62048127120a1a6c6b94d758812172c0938905047a1a6c6ba4d778812172c0938905047a1a6c27689271aeb144c6b9c5811a0616ac6b8c7410f65049e0938d4699fb14b467e4d6f8786292c2d7836a9adb0c044e34d6b8a26340a4fbc603042627dc3a689a10fb22f3e5e783469a7f19845254c2d83560db2582c1db039e2dc469f49c7960a1aea093c91f138e24ac3018c2d09a20fdc09384eb09ce21fc49380df0dbe265c3408cb8824f271c49585cd0c0630b42688855124a10442478997124e13b443f8d671176049c6a5c5d91551265e1fb85cd0c06144c36f89970f661ec44d988210b322cde33f86b2938f30b4268885510a6246c49089c710fe13ac276891f124a1044493848f0a26265c3d687b30f721f8c39f89b3020e24a42ea8aa9166e22ea083c3f70b86160434b84090f5e167c24a8a990b4e16ac30585fd043608241718106966f0fdc429891b1242084c2e8859f0cfe160462e89290db62d044974a8581be2a1441388210eda1ec451c4a8581be2a1435b8be70d022cda4e3c9c7185a248c42a8d4b11ae18346b586bb1542144c4978ab9124d35ae06f8d6e9a97271c6a580df024a30b44918855063e35ac6b683c3125e1a846b88c3d073a227c28d86b71adf20843d88d699ade35a26b8c6a103ca02d449386750bf232e46b7c3f7123d35b618f80df07c20f6c0f280ad016a249c33a85130bf20b0c35d8291104e22ec3b683791aa935ae18f8b7106da0f841b583db03560e7404a81e705ea15d433949c7923e037c6168d4b138e0fdc6b4c4d1144e12cc492851309ce249a6b3c3f71555352e2ed88bb06f2352a4e3c7ad0f72247c06f8125185a1344491885507ee359c49384e7124a10442478ab9125e1a843498d690a5a271c1b6836b01fa2d5c204892904a222ec2e88aaa938f0f045b88aa703ca122433a89c70bf214245864d698d261a8441487b9097212dc07e840906da24a41d185b50c3e1b2a55cc3c30da615b455c4d678aae1b6c278892f1ac70f0c6afc6d309820db26a5c213156e30063b58769139a26cc600891e9a132da44924c2d8d3e16fc61689251a1224bc1e18a4b14fe0db41b58927022e16bc43f89291abe138449585df0502247c1f081bf1a95342634f8d630baa176449588bb0c061b641098d091acb1f6c4108aa09ac730b4492869f0b7e24a46af892b0c0634ac3eb8d618f5e247a6afc69f0b7e176c45d8855123e104c1fb8ae510fe138c5554d2b90521f8c49486910d421b6431286c11a562f0a616cc2d09aa247a6abc3c314960dac638c61f18e130b634f892310aa355c4938c2d0a12146c44f81dd0afe357c495866b09122dc45414d5f985a142428d889f03ba15fc237848f0d3e16fc3018d591176084c68487df0f2a273448f83f708462b34257804910fe357606581549ab71b645504c2d891e1a7c616892b0c06356445d82131a121f7c4e689969ab3176448f8127824e24a2616c5bf1859355e2df85131aae24ac616c5db0baa22ec494891f1a06084c2c08c2c9aaf144c36f86030f6a144c24789969aab084c1a74a6594ca0d3a6a9c6290c4628526a8c48f1653144c5944a0d941a1ada6a7c02900620a326a6c1c713c532de65b84228f27180c1fb85cd197204bc3c94d4b8c0611dc3d78a6b0fa61f7a6a4c7d3082a12aa57ac5c10d22189457a4be38b822f8a57bc6930c4a2bda6a3c68d11d9351667f84bc9a871c844f5876d0f5a206c1a684b10b2e1ae26a0ccb10786073c69fc75f07b5159623b85649a7b133426381b9018a047a692c7770ee61e5c4178d2493ff0dac1b783a301fa27fc3634d3b8dfa34e6387806e9417282c25546ab8d521aaa69bc48f096d34d620d85a70fc61e3a355c6ab142934ce29a8bfd0e3e0fd420d4d3185f20a22697c6850b4d34b63f3882f0d8134ae49485bf080e2bd2694c10509b62c0c34484b89a4f1a142d04c3b81be30ea61ac2131869349625c868114f534762e185811a39348e29686ce9a43181c3284d1f865a276268ec7bb0f7e))) (q (q (ReplayFast.packedGroup 6 0x355c36f888d16d233a432684091115355e35d86b50a361a9c43a8cff8726041a3e6cc8b19fe224430188850b9a20f43e685d9111e104c2c087af0fae1f6c3f188211aae19dc34b86b511161b7c674888c8f9b180c2e6869f09a20f0c369836b098208d4128888b111e1a5c204864d0f9933fe44285db19160f0c67f4ce3911220f46718e0f112133fe07e869f09a21b4c368836b0982187c31c82351116223c34b840916ae170c2c08cff0b5137d66fa80949c1f176c4ee8d9f1bc60f8c6e380b5015a19cc1478a6d0c720982671c889107a338c4468c2f93ba0f6c61783e296d3221441e84d109aa1a7c44585d916d1382e1a28ae299c722141fb847709be144c3018889107a27741f181bf1c1519361fb85810f5e1f5c42987e30c9a169a5adc51319c61eba3f5c9af13922d6a3e6c6970b021fac2d580fd0fca0db44e483cb0f9a1ad2706c043008a0dba705ca6b1a561f3a40ec1c70a2e159c40e86ba9c1336e442043d1849a0f441b547eb8d2e180c2c085ab0fca1fac4e487970d6a1a0425d4e078c0633646ee4e05851600ac1474e038632017c700c2250521325e64b84ba9bff1b7c35d412989b604a2552caa5161536e60638db882531b6c0944dfd83560f826fdc3b707260db41b5824d195e0c8c04a81b10465065e34886250c0617040cb865107461ff41b587e3046a36ea504c6030a26194450486b2969f09445a74b198a260d1435d8a8b163137d65b089ff94220db20cbc6a10c06065a3e6c6a7020d04a6349853502511ed63018ce08cab187c32a412b81b2146c3da84ac8253123c094812d025637d458c412989b6144c2b187cd0f9e1ee44d78a9b025232d23f3c48f0d2e14d43f38625046a27fa6fcc6031bba1f7c3ed89cd104236826fbc6031aca3772657c3931b060f62552c6891bed1f9e31286931b7632bc3f380fd105e0db41d18aa49bef36bc1a64df59a262a6a6f9c90306ea24626f8c8fb06ea24426f7c6db1b5e14ba6f6c041008a0a3a6f5c251082537a61db83da9bcf222441e8dc713ae346443c83930c1a041c35386b89bcb0f0c1b583e1049a360a6f1c3c51bc318f43684b7587861b4c1b6852d16e9377e28986df19c537763018dd49bb71a5463587171bb314e43624dd78d6620843ed85a1094227d26eac5810b82166a6e9ca6d04c12d9e5b3834c9ba317e433a4dcd8c061a846e64be38d222f8a6e7c90f06ea23e26e6c6b31b7f1a446df411996e204621cfc39f06a5046608c80949b97371c6e4c46d08d61b3a6e3c09514de0f840d786d29b8b24541ba88fe9b8719d433982f51b8317c43234dbf8c4a206c3f18dba995f14d43128dbb0fd61f9c3cb882f195e12e26dec33507520d926ddc5810b8216a208cc11906d92da6268888508262da426f888c8e371c6c3988a1502be1abc1bf4db9836204826dbc5450da536d612b836e9b67019c0a94db1829e00a40a94daf8ed6269c4e6882117bd36b628d8cb49b5723246b3c4e30ba2359a6d4c9850db22602117c005001e08ba6d3c28b015e0a326d2c5d91a370944554869f169f011c1b784c308212cce3508b32914f229c5a74a0b9416157a608c4090d26136429a8d1b0cfe1a146084bd3865e1a9c5e98346956306a45584da385de0bcc0fd4c1d983a0d826d0cb170d65367e1e183da9b3b12bc6cdc6850b3132562c18c949b330c8c1888b71012a0dc608983709b2f2c8452c4d958c6e292a6c9c641078a1b426c8c11302a5363e0aa81ab02a1363616d82d70b51362e10486e89b13084c2d14d8383b6360a6c3c3250515361631a85b69b07073c04a4d77831e062c22c80829ae7028405186589ad707641f14d6987860f741ed8c2d0f35358631c86cf03761b426acc1071259351e33f86b8955f0ca45538661155d34ae4e489af095622ee34086b8824f142435c4107824e241408388bb06ea351a684ca730d8522ee6a38127120a0cb408380df17ce1dac3b489cd136622ec6b4869e9a0f1a8c30086b49a0706fc1f04c4587fa32e2600c51315092776191831114de0f744ee86d2832f17040cb4bd78c062a8245dcc01117616fc2ec8bd71ac224a24fdc4d7020a0cb406f89fb17cd30be1e289a8937308ec11b89b8983b099c09b4c01820e049c48283770d1a23b406f8c0116212e6e0dc811e959f122c33a45378d32041426e8409159e12ec344868506c214dc2d54acf8d321f0c3df87790e820d8434385aa945717545a04a1b8d1212ea4cbc6c51436158a101c5fd040626b2495c699020a10245ab4925905a1f642cc49218c06307243fc0d101ba1b9a42ac0cd0dd1065e60586251889041e48f887f145622ec0838197124e13b434f85db1256248449288550bb2104c5b4892f0db21a845eb86b51a56206a490c197124e13b434f8bd71ab1065e2ab8197125224846bb89249243065c49485d91235065e09389050d32170c0cb891b124a136420485131a0635cc3d683590f722d5a48dc4eb0d3d065e2ed89971255041e43f8a2b1176065c346810711d9214e2cc8c2f0835041e429891b12422e6c49585db0d3e134427584ed1ad6249449387ad0f662b3c3dc87e30e7e26cc0838928973721543018997124e13b434f85d91ab2104c68449978b9a180c1fb851309be1b7c4cb8afd8d761a1457e41978d1a065a325c5db0d3d065e4978197173623b432587b11042) (ReplayFast.packedGroup 6 0x12b430f83a30cf61b0a3a2c32300be0a4216bc6250a261a8436e85c10c0637346fc8a0905ae07ac10d8b19048a124c3a242ad85a60b341c882ac9bdb1e4c7084deb92020dd448b4dc787b60f741888d829b8737044758377116d37061ba837911711e4e27286dd0d421e4a608c5c70c4a1b746084c2f81b22b7a539ca731829301612585b6977f170c60249978a5a265a5aec11b099d2d6612885b695ff170c2c08afe96a30d642d543fb87ea0fec4d64b4f8b02170c1fb892b17e6167a593c36f036e0daa55ccb4f1a95241e2e1858110a512fe35086db0d8104be2ed869f09a20c946f6811f0d1a04bc25f84e7120e37cc6f886db0d42144c55c88f311d60fdc34a8b270d6e1fac41087cf105a1ec456d812d01b2159c44d846f072619cc083861f0ec12c9e4798b5d07c60f6c4d183a305ee187c6c186c3113620b406c8b1b935e2b7a55cc51306ea037c4848b2715b5241e2ed869f097e139c08f812f0d1a13441928885112a21ec43e888d0d2a1b6c350832d0a26241c4d1861f0d6e1a5440d882110521ec43618ae107460ea443a8cff07b5268e337867308a202d424549078a260fdc35086db07c20e8c35b87eb104220b43d886c315b612ac30f83450d0a19bc2fc8dd6897f047c097868d0bb60c946f68b5d0d3e13c420884bf0b6a16ec5598635049626a41f08907012a291c0dd81b3020e268c24185710a0e2fbc3f4800900220dd43f849a387c61a3434f84d10cea15ec2fc850908ae186c157839d1346225443d888b10ea1ab424780e31619268e3468df31b9e1ab42478b0d01be036465d490781162c6c24486750c3610ac22b85550af512fe19284bf05160a3c0158065011a268c24486470be219d225fc3251b8615d424483e105e60984003806514d904be2ed83251bda2d7434f812f09ce2efc2088b711a96241c2448dc306dd04be2ed83251bda2d7434f84f1025e12fc2618907023a352c1f0836b1b86093405a8094920f0c946f68b5d077e2dc41b3828f0b7602c433a87cd9b8219ca25fc36f1bd6133a097c5db064a37b45ae869f098212fc51e836d06de352c1e08b711b86100c0588487016a10dc14883e30c8e19bc161861a823f241c346812f0bb60c946f1869f1bda37246e38b6909e2383c20987cd0cea19cc6b1811f04c20a2c14782c3005608c208fc08b001e29b408f80ad099e1b341f047cd864a02c405a828f14da2f74130412f8d1a241c09787cd1b8a2604435896b12ae23fc1e184e507a20db41b58a4b0da606e4128855307ee02544c385f50be22d4419185c30b021ebc2cf83e10c1a07f405482cd11c9241e346812f0f9a241c6e2886b12d60f0c1e8836b177e2d64140869e920f176c1928de30d3e37b46e489a91b8e134455c84e7185e0f844d18489120e373c1de86cd0c6e15ec2fc848f020e142422b86a7161a186c06f80d9073a226a709c3cb0da13846484837511e5382e25d873b8f2e1cea691c3e307b60f146c14c6d891e146c06c8b0c97e71e5c3ef4bd18c3e348a5bac607042e2bcc6ea4b5987861b4c235856d0a962d645ee4a0d859a0e82097cdc90d1a1f34301812f10b223cc1ba890907a20f0c369836d0a5a06e404a832307c22efc6f281bf12a6229428986df09c22834340812a9093139423b86df103904be6e4868d0f9a138c1fb8849109a04bc4ee83db07c60f0c1e283bd1b0626a4083889b1be21b7c668412f90921f3427186030d1a04bc23b86df0f2620743538cff113504be30184e307ee2dd4346884d0b9a23ec5e8889b03ba0e4c08386a7198a142428c850d17e623e4208812f144e339c58f87ad11fa1a1c33c89c10f7217646a585bb11d631b411a810506ca0e8c369412f8d1a23ec47a884b11de0fdc27185cd025e034406e8e0b0fae1f7c3dc87950846107c23784090af623f46a58c6c9c170fdc2e68ae31932081c4d64cc58d72301e41087b10fb633125e8c4e307ee2dd4157868d02e2036428d83a11a5612cc1de87bb0f661b4c4d98c6d0f5e369447e4b758d1a234c65d839101b2146c08384b30d4e1ec45e8484987ee1f3427185cd0c060dd406f8de710422d4457185991b3a085c33c867f0d0a1eb435a86b90f721b7c28d8849180e2dd46abc89d073a2352424cdc90d1a21225a8c7cd01be0dd46e4868d0fc21f7c3b689cd144e2d4425985130a36355c671884990920f6c1f183c3078a37c442889a890930c5c42489dc9aaf301c671c2170699301e65e883d09ce33a42a3869f008e104c4dfc5ad0d9d20f6454839d11bd1f36443883b107a2204442868d10f60fdc67187cd10fa0cb44df85d90d3e13445b488910b9a180c60385b50c3e337c4468ce911161a6c2478de71042355c70587d70fbe273425584af0a32143435880e501aa32544f54e0b8c0617341fb8ae30b32085c33f88790d720e7428d88749bcf17341fb87b10fb6382c6ce4cdf88ee144c36f864f1a561ffa603c603110a1734268883d080e104427384bf111a1b3c23b86df0c3e214c33f8cd496d32d0431c8c07082126fe44283f7111220f444784130b86160434c8b691122176c1928de31b8e337c3d7859f0bf207f44df4cdf864a20f44448de31b8e176c34f8581110a170c3eb87df0fb61f8c4e6882119be139c446851315c2379c43a4cdf910a222c278840919be268a5b4c8850b86180c3d787db1042)) (q (ReplayFast.packedGroup 6 0x1fa2381c3a31c3e245c710850902fe3734718887d1b82037c428890d171e29bc4828cfb00f20cbc4e5818b0ec6055c3814e3190a2243471483e307ba1a7c4888aa7078e13ac717c919082a243a6e6ce211172214448685bf12120fdc6b3887d07c60f74553831f1b9a0eec46a84d119f618346624e2d9c3e245c71088b902fe243421684370a4624246b3887d09da053c5bc81549c5722e46b389089c5313b434f4e278c1a38961fb8cc49c3f21444868d83039e2a9c0ee89111c3e076443e81bf0a12138406f89171c4e17e46d087270f9e159c2378e291c4a19ca714c0df0bb6242445c8dc115a136864d789c91b41389e0ee8851121a360c0e78aa703b6389c712848b0ce1389e428890d1b06073c553844f0ce2389617b83da9c3f1b6c6f189189c07385c48241838a3e14843f4417f9c3623ac70188d5030605fc0658e1e9c4726bc5874e21864a0f8a70fc50910a2243470b8905070e0eec70ecaa707c5386e34689169c330c9445c4e178c1a085c70ac6a70a5e273c35c4e0f863e0f8a701c31f03060f8a6fdc2a3059137e60b383869bef17cc1c2407583b601d40c94ded84560fb401a4b7980820f8c1ee82e9015e2de26e6c155029e01040db8aa69b7b01042a3857d016229ba6bdc547170135c62c088b911aa171466d42118a36123c26a8b0a8403084410086e8927f174449f4d5186e6084c2c0832d0d3208f41b087710eea1f6437d87411aa2167a6a9c397070d30de2e285810d3208f45888c370b55300e11a8c029a3f13b43254d0f82ce141a678c0630299195e269865699af0fa467849f78b9e27da519c20f14651f9e1ba8d0e8c3b1b646e6443d86e6347a061c0d10185105628986db0d421adc40d882919ae134c3dc848f0d2614d425b88210f6212ac41287d3082a29ec1728a9b0342119401d85630abe029437c878b081a10f437e87a70c4a120230cc619085a187232bc6dd0fcd189e32b8626983b0ddc60e4cdf89be337a678c68519e1252e1bb894a8c9b171c3264d518b9635ea519c5d3146512ee34b84ba96b7170c5ad4b05873a2c126a0c4651aa526e601e89b89a531a6c694453d88c614f2670c6d919c12ff62318bfc97ff0dd45ff412d8d2e04b23dac6d90f692d3e26e8b4e8233002c08c4d3389a6354261dc379187534be1ce8d4099cf171c6734937908624da51fce0d147d34b636c8df695ef170457b49fb86ea27ea495c4d512550f4e1e98c2c96230dcc5884cc38d4a330a38cc33b0e31030e19c80c287eb0ddc1fa4bd986322f623d7c5c30f5d32ee34a8dbc93cb0e744f2471f807e1c7a047c08b011d32266fc88ce9247322465d491d9246247254ec96f1539104e0238412996f0e5c0c9818f00fa05943d1438d92e600241c64c178922124c3788c1698ff07e412e4c178f1a1e942058c7e97ff0cb406f8bff06c12df658187218ef21c82544c2a3070928c62c0848f081213541fb85ab125b35c425744bb89aa102424785810b860fdc2cf87d70fbe1ee43ca89cd0976107c257883581fa01240658150900f27ac3eb45ef9afa1e422cec64b131d1596154838a8a6f1f7435c43f5847a0fd2210c9cf0d750fee04580630246054a1fac5cb0a6d0e364b9801300221e8a16bc5810b86166a15dc077000a00cc01582bb056a0af41c380b908ba05f40b642a7871a06c467c412d8f721f8c69784ba818f37b416b8df9119e383c4b6886d128a04944ac84770b9a04b4296853512f615942d282511b7624b415388e7062e031a153c607042e14e429885cd08ee139436e832f08420fec32786590c520c0c6998bfd0f220a9c1fa87d90b0a16721fdc8070ffe1db43ec834d0b36168c067858507f5108635686070c46160c2fd829b0bde1f5a153c607042e17343cc87910eda1f641a685fb0b46033c1fd40c78a6a25ec09284770b9a14b42b2825115da139432486bd06de031c496832f106a1fbc3d0821d15120e8c1df81fb00920a4c15386450b7a101c210483584a225bc4378bd916f915964b7886f0c92262420985dd14622d7454088e7062e38441248cb70fdd04b64ac86dd025a139441987d30aca071c458896f10de37ec496832f146a139441987d30aca071c458839d106a085c473412d9a5a25642e6847709ca25bc43786dd0c9204b44738317018e24b4356832f189e26241288e0307462dc43638c170c3e25ec5768bd90fde087454485bd03f601242038293084310843c7877b152d380e36e8649018e24b43568c4f15de262239bc3f7095d031e18b896f10de0edc1c883d9035608cc1c28737018e0a9404a87ef1c060dac12885dc825b25642e6847714622624128812d125a36ee1db836a825b181c10b84e50dba36ec09685649b77181c6f387d0825b04b4049483589ca20d4419876d0fa60d3409685649a5b1b74534892d0d5a0dbc11a825113121a443128d2d1b752f661128bd89c233814145821d0fdd383e16b89009bf30de44804df181fa04ca65bce030f252a0651d824d062232dc015828a9463181c5048a311501283e7068a0e8823011c2084cb7811a019451d479396e22f0404a43c9849a0f241b542d78f260b5a5acccb709550b5e16b8b1991820de447942d79bda0b5c4794a09842e181c6ea42d79262215c13183550dba1a8427080df0a26180c16b86b312aa206c41085d904a220a43d88b5906d6) (ReplayFast.packedGroup 6 0x2aba697c4271a5d360e2138d82987b109c61e4a71884e29c212cc42704b10c4e2138312991b109c6464c55884e3152004c4270011004621380108ebf109c3af4383884e0e0a009c427002522fe21388be96e3109c5b84a41884e29025b0c42716c10f3e21383ce94df109c5374b4b884e2d2a5c7c427171d299e2138a66861f109c1874a3f884e28fa553c427154d26a621389a893af109c4eb4a47884e291a3b7c4270edd025621380949cdb26dc1a34e6b8cf619dc289866c9cd306ec0db84ca984f084c6134c3181be30c2732c07f05922ef472ac031032533ae44e869b11512ae619f8ab90d1d2ca6244857e963b138c5f389f111892ae634a8ab9163a1a4c48780df09ce24442688b28974726cc2cc4ab9963a13443498691157225dc273897f01be2ca633d86771cc92ae658e8ba30d262ae42738e551a96231a55ccb1d15722c742688ba30cf619dc46486db01be2ca258ecba30d2a1a4458e891319d622e2732c6db16512c765d186910cf619e473288cb0c96261c301869f12aa16fc2718b1c9ccf11b434f446b88d632a2732cceb174639946ba88cc9ccb2e8c6d28d249cc702c405b828e9a4b192433d86791182138c2e68817163b23141fb8b1c99d7176434f4c3b8bb223023b3c767068d2e8e06f8ba306f230c633c867d0426173c1a587691366309e301859a977727c45f34ba38d222e8c6b389549747259c4a786930baa1a7c4e184e704260de433d867d01be359c1a589530ed6273465449c39ace25424b7c9f10695259e6b3895692bf19e44af49638b9e166a4afc6070b9e309a4a7cd6712b12476574859e921b138c4ac48c587ee2b32236c9890bb6261a234c5351a4910c6356837e885f0764451442792de10c42348963121a257c4a7842f084e180c57b89c30f5d11a6350842f084e253c36f8603123910be217846908da23144b34b8d820a1f9a462c5d90b6910be21788c492e7102425b442f885e25ba4b5c9b906c123de30486b491bb07641ec488989d62eea217c42f11ed19b61fb8603095611ae54586b283f307e412d442f885e19b4234846b08cf13ac263442f885e10c4213895f08ce258c29a84d3091e253c23b83f70a26282a233c4670cdb22246b3894e885f10c436c842792de109c4b1842f1112119e2768ba2885f25ac4b7846d08ce10bc336894f0baa259c2138963121a257c20485db118a19c418f88dd041e16042df805509ba30c2486c46908d633aa213c96b12de11b4233842f0cda176c4628671063e237410785d512ce0be43068427121a30ec47b442792de25ac2368467085e19b42ea89670b0219c418f88dd0bb623142df8b8d084e336c36d89729cc3082c1a74e5f80b21c2437c4e5b847a0d6a6e4c22306a524ee19a893a971b11ac2368e5e94f714d453d8b8d0ac510be217896e9747078c5d14c3b86e62cc2217ce5b12d611a4236842f12ce17542da442f8bf210ba5cfc21306e609d252bc5810812295c3d7442f885e23da48ec51314a61eba217c431085e253a453c5130d6510be61a87db10421a8421786b50db6258a36bc373173d10c66e48972885f1a84233846b186a084c3ed88210d7214242bd81bf114e30ec4444427885e10c4235842708da1a9c350891d0dae25ca72fc3c30da9396e462896b1cb6119c2368a1c96d70dcc5b54e5d867203fc1b048f78d1a23da453c42f0862109c0f181d912c6145c4534e5b8bb625ba72cc213152230d272bc3931a32291c6e34e5589ce1042729c1a1026939461878615059d393e10988fc86c7173c10a84011c590d6e1b1867d06b539363b489a71366208455f4e4b86e6245a724ce49001a0a941cb838307c539261cb800d1b060ee45e44b0f81be144c27086b3104e20843b687b1161d38ce7198e47131d27e64fc81349c8f1b7c6d44e458d2623e257ac7e310522bd462784071785390e4f88b109c83037c4494e3f919a084c47f4e3d8c06263271dc6a114f538e61968b029c6b38d471bc5c50b9e261a71ac8cd0b82232a719c6db1b5138c62e785d112ad38b630185a2965713ac208405380a62caa49dc3a91275284e2168a1295bb037456e4e1f81a22fc26e6c3bd070935c61dc838894670fdc51940839c36245c475890d0106076c4288dcd148e241453789190d5a360c17b82f305de077448881d910fa073c5538e0f122635c42fc86db0d6a209c3b68c6f025e370a6b8c6ad122219c433785db0db6122c6b8807f059d32b62898cac9c3b19cc228866e9c1f17542db4dcd8106214448681cf154e0f6a041ce0f010533ee10b8bd28107020c19483e298a3144c70b44538a2612ca041c851121a020c4828a4718a20e1a041c08307c505fe1978ce2810724344288cfb12321ab46e688d502fe0be41928aa711720f740d981bb032201a4016808308a615ec48886db1c0718341078a369b9b05fc0c78dcd03660f726e6c851121a3872628ca4702c6314267dcd230306073c5534a859c3623aa0bfc91702fe1fe634688ea8d831b1417286c08fd3014409c470381121fe20c1c3e307ba0ca4537417f9c3e05fc2848851121a245c7108e2d1b9a38c443e80df1b82060c48884e10e06235454286db12322e3c70147039c5a060c4888e1f122e14240bf8dcd1c6221f471088b9063e33743f48905195a1c0c36d89188fd321444868a4700f2062c4cf850308ae)))) (q (q (q (ReplayFast.packedGroup 6 0xcfc33d81470b7e17642ea8c2109a213b40a08e751d023b041fb8c270fbe273425585131cdd050627683c31b26292c36985af1b760da40218141028a044c6b483e1012a15443af80ab0a0214140c683a09843051c2ea85d90b7e302454986770cfa346c73a8e811d82364c30183f704263a9c3f087df0fb61db43ca88211842078c21e834d0d7221446758509094a01242bf846f084530865498d1b028e176476082131d023a9c3ed88210fc21db42ea8e750c0619dc21e86b50dbe24420a3cc0915260cfc34f8e2916563a642da861f028e39d474085cd0c060fdc66f8e6e828f1a7c59585bb008a364c71483c31b4a37d412b86d306da022c0ef810f0282051c2a883e1085610cc3af80ab1bd930265498637184230242ec8877176a221475387e10eda35bc21e887c981319ec33b869f09a2139c604888d110a18e428988910dbe19b2610c63715263b141e186790cee19f41b686d3008636e40dc836b16a6364c610809504a2224443b8bb50c06173c2cd87e10fb61db4410834d0d6a1ae407186df0a1221d444681dd17ba02ac0c64d1b9ade1a7a549c6371c662a4c27384eb111a225475588850db6144c7358ead11221ecc2ea89b31a36391e43b8bb51d4d2a4e719869f0b7e17642ea8e471d422a4c48a8695131d2a4e34f85bf1d1a256c48c88d107ee0dcc1098a929d1b1a7c2df86950db23b3c45c4e478c6e225444886d91dad38ce31b867916763a3471984ed16563b4c6a58e4712b623441fb8513042617442cf8eb7948a3ab2723c6770d261b6c42e895d126a254462e88c69c6718dc7468b3b0d3e16fc2ec85d51c1a0964719898f0d2625e2719c6371d1a077c33d86791c66391c36c897d12b6234430183f709aa309c58f8eb90fbd391e31b8e8d03be19ec33c86771da21a4c4ad860309aa2c7c33680cb1d6d38ce7698e471d5e38cc3498e6b12a13b5e31b88951d9e21da529c60314a6309a76ac11714d13b4e4c2869312e93b464be88c71d9f309c6b2c6031ac93b3647386150c262a72765c54d0d9d3b2643e8699111d3b1e00887f09b1f053c0aa811500c60252675c6371d8a032c0718d8f02aa33ac0eb80949d8b21f434d888a9d173a2c4844ec38dbe39aa687c80b1a1d3b0645c869b118d3afe0eb814d1d7b03b407387ee94fb2f6418c8a7d0fdd23c64788a9c9d7738345b08a669d73273406584ab1d6f055428480b10afd3ad61d1861f0a5a1b52759c88b0d2e223a735c4df1cd52a4e33c867d15253ac675389569d5f134c26f89509d5b19ec1fb84df09552cf659e86910d2a244a59dcb3b0d2a1a4c4874eab912a1a5443e4ea98bb2104a753c6790ba23032750cac70b622b92746c8950d26222a61fcca10fed2c7674686910d2625da55cc8950d22223a31bc33f157218dc58e8deb13220f0c7508e9d14fe18dc58e833f1bd6322455c899107861e847508e9d1d46005c4a2896d024a19ec33b898301be13842898ca9161a1edc71e860b0bfa183439c832517ba239c1ed81bf07a60e741c888b103ce35645148175012e01c40ae8c3e9d4b15343694ea3979a1fba750cab90c6e2c744c8833f1bd60f0c5778c88963b18dc33d867d163a256274fc4110b793a764bd869713113a6e14982c89d2f26d42d04e9382ce3a2600880090026200a73dc46f0ce13706240855e99ef004400980090f8933ce31f8a4a984f19e46134b538c72292a507ce4d068d198612b8a0e8c6f2ae4092867b16a633dc31b812f023e263c4ad86031d2d18de0928ab916a633dc1bc8e7b0cf619dc6e088d11c1a358c1e18a4b01be1a7c53f86d306d623242a68cf304ba31fc27085130f2607dc58685f9102e183431b8661116a315c03d82cc99ef2d4c33d867d1d26104c67b8ce9163a3a1267bccf71d1139de73b88ca99ef19ec33e80df09c233da749cab90cf619f458e895a88d7144c36f846a9d23010c02384cc9863104c2634b539572049419f8c310bb2346c5a9811f1be52d4e74d8c310bb21a7c27384d101be2d4c7444e33931e26147198e6b12b53a26748895298633a6c55c8c3106f237044688d6f1a4b358c34f4c319d26349434e8c311d122d02692c69f0baa30c66188d24937f33a42a389be9d372ae40928e9b1d3e047c74e4e9f9d360de455c88d11d32349274dc67b0cfa3a6c6d28be70ed627344628e809d3b369459d4e9b9d263a646928e931d3230c661889669d3317542088b409d272ae4749895a9cf73a3408f8e7a96a7144c5a94b05960a30f274bc98b1d2b1ebc52288c49d27359c4684d699ad2292a748c67b0cfa2c72692cd2511993a3e0d081389d1b262c34b897c9d171a644aa4e89808e2da2743c97f0d322442462c4e3118939de34c88b89ce339c473b4e8592aa3a0e34b89509d03242434d89509cff39fc46085c3119539fe2e885c512a939f64c3869712f139ee4658697118d39e64bf869712e939c634c8e709cef244c34d89769ceb245434d89789ce7245434c89869ce31a5c4874e6f92ea1a6c4884e57842e084c45a4b9b9736131a213c4271cad39262138e489ca3109c7284b79884e2de26dec4271b792d962138b649a47109c6914183884e060a657c427195d2ac62138ab09b33109c6cc4dc7884e371a08cc42702311e4e21387929beb109c6fa4a35884e28d26f2c4271bc92c162138b0493bb109c4ee4aaf884e) (ReplayFast.packedGroup 6 0x3ade30183f70d6a20843d887db1b39141e0ab85069b37366c2584eb390421f6c3d74eb180c6055266fc7e319bd3ab611482210fdd33661fb860319b238b2755c48f09aa25ca753c50d0d6d28c62e18a308f6b18942e087b49d33180c3d7467d8cfa233a746c10f06d9300e4e08829180624ea745c3351ab13a1e5f488b093fb27f454a4e8587ee391e73b86b29b830a4c15847ab87d60f942d0476581be1384289844b0f9e072472387648e1b1bcc5fe87ab1b81106617085a88147138425985670276028c21f84190902016c38687aa9ce7124c4f54e2387fa12ca225c9a11c450fa61f483e5159a2202222c4450896168a1cfc0ef073d10864ef860d084133d606a8cf5193d382e2ec8e7296a310242e185810e3a382c3f28b509d0316044f54ceb8b0233aa73ec9df139e29626b7cd6f115139e648a890f18222422601cc030d8539de41087db0f62349c2554e7583d6091a676c0e5080233b44f884b299db03946764c9f81aa327a739c24b0b7539c61858dfa9cdf1a8462f4e6b870a39ac1c545ef8b9a0fdc2f7841a8217123c249810a97e303545f84e6d8f5a12aa735c1b302d9282e3408a0a98b303c462c456582ca15940084be1847a2f82531c22114c537d610a8df49c8f028c2b34e45847a2bfa719c0e313612e8e3d9867f174537d6200859e9bdb0fdc46d4dbd8f22107a6dcc217069d36de2e1895894bb176c52e4d998bb60c4c1474151808205426bdc6830cfe39b26a2caff09b210246a24d6f915a22bc60888a49ad3237c46d8c1111c9353e08b8a3f1b6a2ae26a4c5810b8a332a51fc11702a2053c0568a3e8a1714c42854d1b843a0a2418583190129342e4c78a0911d124b624783f7125a2bda675c7410d1533a607387c499bf0dbc11a8bbe990f304400a4c7f81da039c40141d7843e089c3e441cd80c203b40eb814d039a02520ebc06303ae053263bc68118ee133a623c62b17f9309e2c083f71a16167a349c51b0d2530661b78c1906d928e64d089af147130861768c7e981314540718b7e97b700ec01f8b5710b92eae20184ce97330fdc3ec89af175e2b6a5a9c08b035a0534590c02b00cd2ae607480f10fdd2ab65958d4a94cb084c1fb8a64952710544634833891e20b441989af0f2e3522478c0e701da1f22349c0e30d421e043448b0a8cfb087c11387ee8bd3321c2f44661801e198233bc95b0d262542329cc47132118de0a08e451205015e20f8a9900ad16ce55c86d28aa70184144454f8012004c763420188de106a0a0c6370282224c54986370282224c43782011322153c6c982808a9f050410089910c6e224c43786770ca6154c27489591306144c7618ead131a1edc3d8863903061db4410854f0d720f0c1eb85f9122e2eac21e85d7119d154e32981410402264431b889310de154c48b85b3131a18e40c18ecb0a9e0e8c1de83c514de0f5c6ac89590cfa233c0318d8f0bae054c1488a6d02222c8233ec1410402264431c833f0cf219dc33e8a8f087a17443b187690ef626cc1be8ccb0b360a4c47385f9173223c22a7c54f07c116ce0a086530402264431b889310de0cfc3018c09077a29bc6ac8b531306151c6bd8bdb1b7a15f428481550d9e1214065863f153a3854556851f151e16cc2d680f91a9e233a604c653028208044c88ba71d4a2a745a989830a8e2f6c227857c96a7050476189588a9f2a9c2a786d48ca7050410089910c6e224c437894512da0cfc33b867d12f61a6c48b83c319e60f741f082f90d8e233c5a9898d1c7a2a3c2e78c270fc21f6c3b6875d104220041a686b90d6a142436f89831b6e2a7421d89590822178c2da861f0ca611bc23d857b0a961d7c07280e30a1a239c4588c41155f0e4c6ac4a5b8226296a363c2511b3116c630489c68403050431b889310de19ec33b867d0d2a1a4c48b897b022e3b545578d590402134427489830db6144c52a8b0b1036032c3bd814d06da0e8c5b8837f00ba055c1b7825701921fba100c1410c6e224c34a89170d2625ec76a8d59022e2abc437886d128a25b433d86770cfa0db40a98db1029e0e8c5b880af0162018c06588cf12b20dbc12b87ef0176039c57284cb116216cc2d8852d0a3619cc4c686d913de206c41388210ef620a43b687b106fe1b1c29784b102ba188c10083f30f3d2c8601887ee9573153c04a4aaf90de077c5b8836c95273a744c486910d3226442a9891694a709446cc828e937f2c8435a455387862b52140c1df03a202520a0c637028226fc5298553050239c453fc41319d10a060f18e2907862f74706836b05022abc2ef455394a618dc0a089bf0aa613ac7388e79078613ac7428e7106da010c0a281131d860f845538e7c8aa7294c31b8141137e1a7c2a98e870a263a2c7618ead1ce61ecc2ed89b31cee084c7534553878638341b68a4b06d61b4c08b811305ea154404a843703be154c69f83e094a718dc0a089bf1d923acc1e18a7f0c6e05047598ec9137e22346b186370d3e144c4428ec31d5a22443d985db1366391a4dfcab9163a2cf4275814788262b920a0ca9318120504275869f137e30240a084eb0d3e17542ec833f028e294c4668e3f13023ac42898eb694a72a4c604814109d61a7c0a383f70bb216fc68d86790c0616643f0876d1d86244421e88c8828f17542df867712a6255c61d85130dbe294a0a0ca931812)) (q (ReplayFast.packedGroup 6 0x11426884ab09661a1424780e312a222a43828b4112f2307630185cd0b311c164be86db084e29546ac46a5838e3b92067c0cf1db10cde76d83368c23123c26a8a6484cf341c30886a50f3d05be282816e826b041406f832d02821eb43db89c10f721db43808e3906c22d5c1a58137026a394c1708c1d0036027c382808908121d241334f1b82820cbc35689ea8eb3082c180834d0eb20aca78cc11109993c5628b86df1e293a361e18e8c8a6f14dc6a44f1787c60f6c0ef8a4694871ab41bf8a9702b2056c5214db39b6236ca5dcc3c317723c0c69f8bdd1bc60a02781cbb90d3e0db40a28113154e0f8275ac1df07c539f678185378c1a14da20bc373082d39d670e89a30ce60f845d4848a817b0eac01083a9150e24ec54b86c3017a07ac5ca4a0f846a203a307c9b51b11112630782b30892168a133c2671ce926fe5078d7b0d0e26fa3b0c6ad0ec1304e247860302820fdc57184d50fae1f843ef8cc513d61db44e685190a1a160c2c2834d193e304a55dc51b0d66209406c89cd096515860e38560923b16041fb85d1123a2aea654c6a713d530ae36d8e7c949307f410b8a21052107c636d81f092d70cd463e896a84ef172c13b47bd8d4e389a2f6c3cf1b5a1b4c0da8386897b30ac765412d820a1ee42f6812d1d6a12f220bcb110ed226cc37d85d10426160461b8abb082e167a234ca490699051e275869f0baa051a0f8c5130d2a1a8429a848f08d204143de880507620ebc0e487c30f761c5c3bc89af195203740f843058fba352217ec30505fa285278ac6090d751a8e35185fd0d652f7e4d789c917bd2e16105832d06e608f45c2834695130ee45444ee1875a0dfc0cf86c49d0b183474246218c423b82789c32f13bd3c465238df69e1f0aa41c182ce9ae30e5c6c182a31ae130062708c0087570eac1be82df0d853c3634389629e1710ac21b861a9e1329147654f078fc620a45f18c0b046a2b4a782c32d0f013c0e2e88cca9e03048c6784e8f8db631725a0c5d716812afe3068abe82a3010c0a8422b8bbe38a2017c22b006200bc1ce818a83330664747470388ca1c0c31842f185e2210277fc6130011369e3538d5899bf369c66f828a9c47180c4244d8b94aa273c4e54c318c1a085c16b49f993f226c2079c21b1b1503ae07980eb0f45279e4f3809495171acc33f89628f17180c545440d89ea30c2080c1010f1610345ab4de18c06173458f867f1d6d36b604a83cf1bc136ae20984ce9517138c1fb85cd1986166433f86850e562a2c6134c6781b236b250dc09516c21904368444d82ee113435c49059b56254a3e3c8e112a61e5e10b8ae28a2314447114777865a0cbc48245ed8d36286a0f9c69b0d4e135c24784b5020a0cd41af832710661dc43bb846307d61df44d7879706fa0dfc5ed81f28a832a7430988e683e713f40cf85ed03e615043e3887f18cd3bf61978b389df728c44ab4ef9892212b20ffc1ff04721c6277bc51502e93b4e11a8a30890f0fdc69388c48643121c1908ed29deb176c6af869e9433118c50c4c1f89ae12d45ed8c1f0071394e0cc8e529de73b2c778cd131c750cde35289ac83e321fc19b81f10e393bbe06f8ed109ae27e608289f89d4f0c4c2ed86749a6f1d8c3dc88049433118469b895c8cf3141450c46118a321842178c2f10da1184630886ba83e319e40f883608d4b1a947534eed992a167a775c33b052e2a5a774c2e30d85080e6498c950b3e080c2cc43319c921f12102c6e9066208141a34c938a1a324a121c00b00061fc2120c35d06be090c1208b1289b71a1c2d04469820a136c29a84689d83026c0bb4d2991c639242b287c493fb2ccc06b8ec0924b1704492446988d22c0c4fe8d289dcf359c47d4ee581ae2be657c834e8c03184430087a49dc7085c6cb43818702062a770c5870b4d17262e488cb0ba625522e4c5c70b92230250dc1051435300e34a8c02943727043dc8a1a9da7185433a4a1b94362c0a6cbc60d1b2d3aae11a89c1101d3a861978d589b3710f443986d68e4316043908ac49a8700fc01e85aa990b182c2cc4c278c06138c33685191da52a5641489c1033e067454a835e8c0b0ff43028d9a8cf7123c33d42bb88560aea5ccc4df1731305e2e18c2694af1a5c52b4be18d322f82604c4d318111c36642870c8cf719ec60b42bb81160aea5a8c69716a12df60a08d4290671a6c5be44d989b220ca0cbc6d9032d31de33d8c76925b13544964c8d977232325f5c3af17d532561f58c949a8b1a5c6a24b53836e2d4a67ac4eb1d41295e2e18a56996f392465b48838282220a199c33319e9073600181cc97c317145f04b338db62cca722c69b1c89346e0068d1a971b1a6c5c64d518b963542518c69714612ffe0a08bfe8fcf05043f34e3b8d2e3aaa57fc69715fd298e1ca8a628acb0e5c2b24dc98db638ea678c1df19e120460a08810901f05044074ba589d22e92176c3991b9107e617681f89dbf018c1444edd8d0a12c276dc0d51db30ccc1a44ed78086047404a4cdf86160252492cc0b0b02249256cc4d5136227c456c4b4588121ee45a28cde9da7138c1fb85cd1b3a166406880dd19293b461968be69d9f032c765c4d515b13b260fe8cd89d8f1c9c09b4ec58b2612c2123c1ef048d3b0e1f283eb0b3109de02a82769d83273c1a74eb9895a1a142d44ea38f423a8a66cc5cd19b1) (ReplayFast.packedGroup 6 0x33dc233882501c61f4c456855f1a5e14b44c58415111225da1a1cdbb076e0e44610838484cf06c448989f910ce2ac44bb841513160f0c55a8a66836326242898091130e1b7c5a08bc111fa219c0d888ad01c62f7c3e7826711c6255423384770d4e29ac49481bf072227f2133c513178223f404889870dbe2d0419681b1115a038c6d78ce28363099c04889870dbe2d040d88393073a24a44718cf70c1220845e088fd1bce25520d8c1d9178223f44fc826706e6232c433818f036206cc5b28d6a836307644fc898910ce0f640d889dd029e262c2758ea484cf2f0447e832d0a2602444c386df168226244fc8d6d1b9a22b407281d904ce2d1c3fb8415103625dc3bd87710ece0764275814f01fa2a1c4948393031e0d0c0c94b4790ce262c5a388e30c121aec413876d1782277c47e4b4783b20e745a38a6f07b9099e2898091130e1b7c4fc89a11392099c3fb8cf71bfe064c4c589290c1234a26e6cdaf136135b60718daf1c6533de2898a5488632f0421888fc9683137c4aa4431919638d472789be8687055c5e088fd042e393c1a188e3119601f403f842f16820e8c2188928977708947384a818df22a0450a41458502051451e41b1831e0f640d88b6484cf2f0447e8965127a21941ce8edb11c608141334ab190ce045c6788a4f147a0a0408c814d00c21f124fcc9f913112a0607985fa947703cc3cf49f993f2218e447886314172f04048898711fa1b7c600417982f235c24fec3e307ba0c7452349e792ee13ac4658bc10d76209c3b6869f0b7e393c59189e693f3255426f8091130e11dc20980cb13f225dc27584c707ee14b436f85131416119a4fcc9550196137c04889870dbe37824f3cbc111fa393c1a644678a26255426f8091130e11dc5ef87cf0abe14b42098d3308ce25da198c0e701da0cc24d1c6091ad9218e4478091130e2f0447e80c706f2262c08f88ca8eb70cbc1a3422f873a291c54489e681231d6c456822f12522f0447e80911196084c4aa80e315c21f364f8852e8eb72f0447e822f12520cbc04888cb0426219c35385130eb60d1c4d3882114aa1ae436d860d1316238c18f839d1a451d6e289822f12521a9c5e088fd0122232c4b2893d10ce21941b9891312aa39fc26f8e8f1c4e262c69788e2845f219c11785f5872617b40ed8d83148e3bb22f6c3dd07c60ca4523422f915a08bc1c888e30c1a145c5e088fd0122232c1098e7f07772c8c37b80e3069908be456822f178223f418f88e310ce2a9c1dd831505f20244465821307ba2ac414081ab0712223c1b6829301ae244c58887690eb61834158422f915a2f0447e80911196084c433822f131637a478b8913111e0dcc4fe422f8122155c1de83df1782219c2f68dcd070e023c6f186d10da602a42fa85050cf21544007822f055633dc169414b864a176c71083db0f9a06b45378a47012a0bdc73a409181220c94324855710ce2624236814b07c2218c48d876f12ee10544c54863931204bc4478bc111fa0244489832d12aa144c06f8bbb15b5052e34f84d112260c9443387cd13f2052c43189a300ca0bd4702414b8d3e052c43149f9837e2f0447e88671b060a0404a88ad111e04bc0d781ab01ae27e46d589768f9b023404580ad1ba636622d9ca6f0b650246324846d064a02441f083bf17ba28ec2ab8a810f9a155c51d832501222f741f083e315022f0447e83b71252219c5b8888f01620a4416188e3159f037c6284a8187820efc4338b71064a19d43378e630c8e0d9c21b840313121a7c6d584f0812328ec19286490aae219c54080911d76268c77a809507a6191c21685f1159d3bd619289a30c922a0404880b50cea17c432383c313121a7c77a84f09d7719242364a8190ce360c2368a8094772554324846d147622b45e088fd1d760edc494832f10ce2dc403183bf05020c943248a49051e0d9c0a680cb1e4f0d343b589cd15c13aee324898908da3c0a674cab51d7528ee324846d064a219c7948a3b14da0a3c7938b7106ce33c40e68ce89e53219c0318b711e4f3c0c4c448dd87260edc46e4f2580f201f45238cbf0f893b966c18d71054605ec1674df989ca01547724d2991c60e5c433807d00f201fc69483cf1bf1251e30489469e4700ac05c4a178d5a285a048c08d0122079a790c15b01851fa60e287e88cc7151c3314f1f89aa389a331c57d091229bc33183e09e133c245f24f1d8d4e1a8449483bd13153bb618a83da95f7145457d4ed987c60f741e08b6497831a344c4440d86da3b5c5e08b6507b207945e682330cf2103260cc00f021e3062752c41512ed38e626f8e269a0f1f6c60e4cf78c2618547528cf693e70dfc4f986b49683059c6944aff872e35c40c84abf93921f641078abe95cf0c943b789e9156a0f8404a81e3155b052c546ca8d1345218e1928a6d051e098454682f313460f822c5c7bb09a205045ed8a190d3a13b420887910fca254c4ba848f0b1625fc57f85c30812305c11a841f03fa0124146458b89a2123c25587b110421ecc4d987b70eda1eb4276886302821a744168771155a16d42dd89110c3e0bd411a832d15ce26045158281064a26141f086a1074627ac35c86cb06ca16442c5860b0a7604241a680e51dd92b9e25587b110421ecc4d989530c06351c60e470589da13444d7870515ce25d2382c9c90fb226bc2ec84110b76))) (q (q (ReplayFast.packedGroup 6 0x21ba174c86f0bb601140208a1e85b7277c4da8a08850f143477c424780aa2f520d8c0cb01c605340ec87c081232cfc5e88d34802f383442840019312005c471809112fe06c443384ed0a4a0e74456851b178223f400b88e310ce02444bf81b109da14941c88929065e0e744568e290b7e000432588cb12aa393c07183f70a5e08ae234876b0d0a27342584001802e238c433809112fe06c42768525072224a43538bc111fa0cbc1ce88ad130e000430186b910421ec4071848f1c2a3b145be4017836202444bf822b09d212d45e088fd002e038c45680cb03c6050443389890002053c331864b0bea051c07e898b119624a4489877707520dcc21e887306bd08ae5e088fd042e005c07188ad01960abc048897f0362078c4bb860d08722624714814f02aa16fc5bc839312520cbc353822b1196091c4898373087a10c43b484a91a21091e5e088fd042e25dc00b80e3115a06c44c480cb087202444bf81e3029e05545bc839312520cbc353822b1c5216fc433811312aa177c55384d51c4e2a0c2848b2916e108ae0d8809112fe262471485bf178223f44b2893d10ca11b46098954802f005c4c38989178223f410b80011e122552000c987012225fc00089770db229fc4c5401783622624048897f09da2f0447e81e310ce192c465841312aa0fdc00b8ecb12ee051c5d28913154e13341b983e101fa0e8c4414017836202444bf89891c520abc5e088fd0f6626cc3068ac2800326240d8809112fe38a42df822b08de0a1c49486a7002e000417c866b130e180c58340178d4e0ba435a89ef115a0e7430688e2800302444bf81b103c60f841d1828712521a9c5e088fd065e11bc1748e290b7e10e449e88651036209c4e0877b0eda0dfc1be82930002238c1ce88ad01c6056c29781fd03da091c5268155018a03e400b802d059a17e4332898719aa2c1c16d8b94848f2f0447e82e908720a1c494881b1382209c3b686a7065e0e8c3bd837d0002238c1ce88ad01c620a40a088670162104c5b88a6f12aa244c4c58211142e2f0c4bb400187462f0447e832f036202444bf81e3028224f44338865052a0a5c29380cb01ca03540a78155000203f4058874916e2244c408836506e6091a293cbc102fe23f2143c2e9036202444bf8e29178223f40f18393072222b4471851b01c60a1c1f08f1d076e1adc4898827065a1db4671428788de16fc17c866b0b62261a115c2e9036202444bf8e290872078c5e088fd0afe15f4284852d0f8a08ac1c988ad1356038c40a83e10a4e0a1c0578863837236ca40acbc111fa05041d18f1d077a1adc53a898a84571f14048897f0362078c21c857f0afa1404296850905d22f0447e814110ce24a452a881b104e2704414876d102a053c07e81b904560f841d18b9313160f0c537891300c620441b988ca845706c4048897f10ce2d94553822a902b24a40d8809112fe078c5e088fd019600a40c3852f01f226ac29483a103fa003c22b8459102a0c5c72788ca902b0f8465182cc8f8b02444bf81b103c610e42bf857d0a020ba45e08867149a05540dc80c5030e03e44d58529006200b422b87c507421d7c1f080b9059a0bbc04a47c5812225fc0d881e308720554065857d149a06e4433852707c202e4523452785d20e44471809112fe06c40f184390afe15f4280850910ce0f5c5b28aa7181e261c30489e7096a1b442aa42e983622f0447e8439012225fc0f1886707c60f74174852511c6149c5b28095154e232c05780b7130e082c0aa857f0afa182406585091c2a279c49484b50a020ef42aa452783c60f741f18e29011606dc5268db1050e019a292c1e307ba0f8c18b875f063a12860db8db2887306c4048897f09da2622218c60d0dee2c8c4f043c987ee34020d8c1b113110d0e35388f684670bdc32341b18362223c048897f178223f443382331196255421c88ad0862146c49483430f6e1ec43b6882117ce3b4455b868312261ae41db83c91352180c10b8a2107c110e611988cb10ce109c49484318466232c44781b1012225fc4aa8bc111fa037c637876b0ed227344d983f7118a3b2c3428977183a139c733434389c62f0447e80df15ad08ce4aa8bc111fa359c44741b1911e2f0447e83791312232c097811f12aa261c4c585cd09c62f0447e80df0db21a8475b409192aa02444c384df046606c42848bc111fa180c6f388211bfd08ce048898704661b7c1a143818d5a02f2119cbc111fa02444c381b10a121b7c119892914aa2084413876d065e180c3ad87db1b161a9c4aa85cd0702164c217c4df19890e0604889870dbe2f0447e81b10a1205044fa84a1183908ce4aa8091130e08cc0d8850911c618246ff88210fb62f043cb88fc8663155c29242338122261c36f8bc111fa282c4478381046607f430189bf0b9a2552119c317072206c42ab886705a60cc416584590a4e0a8c28182810466228c21c8edf148d0e061c88a0b111e06c4048855708ae1f141988a130c2d0cc618b839103b210bc198843107011f160d884570122155c15e8225043a185c40a87c50aca284a2e4c8250fbe2a2a233c9cd162d06c64c481b110c510c672488671e490d0e4c386030861099e29a87b9105212e46e480fd07460db20d8c267119606c448989890a2602444c386df178223f45a08867082625542e484771346238c1a189290d4e) (ReplayFast.packedGroup 6 0x254a5c1c6390da12dfe470832d0ee226844ef4b7187061d7c15b816314e12bd636c8af496d3044c6d9480987ee20225b2c6f7069922ee1fb85d10b461f7c3ed89cd104222ec2584b6189a213ac5bf8974969f123c6758e44968f146c29b4b418a36389a59fc20f17c92cf65778b2983a20a3258ec6390d9d2c16140815295ff09442ea836f0092309257ec1b1070d2bbe3cd83db077e0a02573c96515af018c39e4abd8e7a0f82559c3c319d12ac623d871e941f0e8c5074aa99e361f5c50443f989aa123c356832f02821d8c3b587b913d6273471d84ab17e214ec1fc4889911a0de408f88c88f8f0abc3c6c6030f8d1e2e60e89528daf327c0728c948d5721844b089391aca1e2a2f3c4090d2e2d5c5f987ae888f2394510839d142506ae3dc87e3192d02ce1ee82e7035602cc04a41a1867e38fc466896910d222240d08d670815068646688890b020dcc19f8e3f12d221a422389d5082e1d8c3b489c10df626cc6fa81a0888f233421e8763088e1da20d0c23d06e60cb40a083610dae068455e8b9f05b2028472f4447919a270436b87e317c20b9411e8373065a05041b081a11112160419f8e3f12d221a44a086fb13662af45cf8c350b3e2e0c05085e7088e27ac3558702881708f42c08373065a050406f8bff13aa30dc5c3810502061d8c3b4840b0fc61bec3c68d8d173e01443794aa793fa294c0e8875e95170c8c5af4a6b801e0a947248e6a8c330abc30c407580ea29aa541cee9101d000e0018ed8828b000c0a24179800605e24fec00313f929fe0018b04845f000c11745f5800617d22f6c0030bd9052e001814a8b67000c2d94a7580063b92206c003081929c60018afe8e0b000c3824a6f80063c3a535c0031e21299e0018d7094a7000c78b4a4d800636b2523c00319bd278600189e09483000c7534a3580063662363c0030d8d0a0600182809457000c6c748e38006238a50fc0031ca1109e00184269437000c5b24a138006348a0c1c0030305282e0018cae93f3000c6e34859800621623c9c0030f2527760018dca93af000c51a499f8006379245fc00313b921be0018d2e90d7000c6c1485b800630f23f8c00314e1096600182588627000c189479b800631523afc0030ebd10ce0018432886b000c21a438380060e0a214c00308511e1600188be8e7b000c5b84659800629022d2c00316c10f3e00183ce8a4f000c537446d80062e3a187c00314cd0ba6001830e8577000c3cd428d80062a9a121c00313ad06c60018a4682a3000c32c409580060252096c003072e113c22b807d02c605f43af8e6505a6267c15182bb0129020e44e80831229024629c873d0ac5011e572811709d22eaa022c0d71361010e5cd84cc808318f41e286d4806f146c071800d069a1dac4d389cd1042005e58b86b8801b1a0c3448b0c8017144c36f85cd07ee180c57e85268007002c001800d006e200c02082e90086190c00b87f1008a04b44fc404590de1a740224017801a000c005803710060104174886f008a190c23b80430b0216fc00b869902a2134427587c9182210241fb848f01221e8a022c28d0081010e020886f008e01142ec85ba80830034001800b04861fc43c2800d0006002c321886f02a213ac3e485a5002e010400680030086002c0d88e431d9510e61c78d588487000c006800b08da1e1201bc86f001a002c001824309da1fc432184e70f92123c268801710b600dc21c87d506ea04d4462424390d6090c17449f99d221f22435c00d0016000c4378043008229343f887850c861a346b387d48b4b1a343ea42e985d221aa119c5a50465052e2d2814a881b169420649ef8b4a3062382c5a515cd0006382800093cf16946d549e1943600024d4cc030001268e6ba800093333014000498b9c1600024c4c5a51add261e6da800092ff353c00046c78d8e0002330c661000125de2d28e9c92cb2bbc00049558b4a39fa49ec5a5167924a62d28b1c92272e9c00048fd99e6000247bccf50001238e529800091973a7c00048ad98760002447c5a5184122262d28e3690cf169471a48659c1e000242fcd93000121665b4800090a33694000484d9b0a0002422cd4b000120566b080008ffb28ac00047c5987200023b7ccc90001096612c80008d6b2acc000452b8a560002331caa90001095612a8000849f093c000424b8496000212bc257000118ee31d80008b5f16bc00046418c82000231fc63f000118d631a800084a3094400045df8b4a177a2d6c5ad000119662d2876e8baf175c00045d98bb200022f0c5a50bc1097e2d2825e84bb169412e42618b4a09822dec5bd000116e62dc80008b6f16dc00045bb8b7600022dac5b5000118e631c80008c8f169432345dd8b4a1772209c5a5082517564cc80008b63175400042439d22090c42f412d8b9a1b7c23b84e5024a21bc00b800d0006002c1fa8c11081221143d1811f0259149e1fb84df0dbe144c3368525974612aa146c045008221bc1478317051a0034001868d046104b630185250002005c34d8045008204b43eb87fd1bba07f469886588a4b21bc02380450bb216ea121c00d0016000c43780170082010c526869f048621642ec800119ce2d3c06580df01b207f44268b250f81054643780410006010c005815302a21a340ec80f888db11b442c44a9877a1b42236c86f0d1a359c42644398d1a)) (q (ReplayFast.packedGroup 6 0x22ac16b82af03b232f429383dc86170c2c3b788ab05ae0abc18f83188edf260c08c88c90d1a2e1a355c2d7031629bc749430b86162e3a0c1c31f030518463b7800f00850c2e185888d02322412185c14b06162444719876b139a038c28d81191192260c5b0869f12a6105c2d8430b81c6260c0a581191192051c4a9861112e9052e08c88c905ae0abc4c1868d11f60dcc1bc8911111a052c1858aef028e084c4a98cbd072225d407189270f9a3b2a185c9830d1a23ec08c88c906f2223418581d9115626042eac51b01c6084c30185cf07f32c8c5b2430b823223244c1868d11f626041b9891102962f746d481191192260c34688fb06e624441bc888d05ae1e1449386a7042633644a9414b93060464464868d11f60dcc4888379111a0b5c3af811307820db208cc98302322234355814a8233046445582d7055e0c2c18cc1d9197a0f8a185c31705ad084618c830b012904661088a4505ae0c5c08c8281028628f410e8225021e200a08cc9830d1a23ec1088851148a0b5c4b088610f0a249c2ea81fd043a0894401810f1d1a28f41b78985023209ec6788153019613ac28d852f12a60fe44ba45d585ae260c1088a450baa26042ed8f0315ae29722eac78b1305050e140824d028628f22c5cae70ba908464c18a450d1a23ec10885d90a36038c34f891b12a62d841fb89af0b151e2e34688fb01c6146c3c5860312a60fdc2e684b3198a20263d9867f13663072108c9110d1a23ec522878b0b0208444a9851b01c60fdc25987b3136630744c087058bb61c1434f42118d1a23ec1968a450f1626143508953042236a42ed891b12ea038c4044211948a254c350868d11f61e2c0a58ba31302176c48d897501c608425d1c68d11f6180c5eb8de710412916446814b13061aae097811f12a61aac4c0478b971e13444c180e30a361e2c34f867f0d02176c4a9898107ee12c45228c1c97370fdc258868518391e2e34f85d90bb6254c4c083f70b02180c60e87dd1449052e0a588ab1736249c4c1868d11f6254c5d184d10d3e17642ed85811302038c1fb878b136a272a5d1c95313061a3447d8b9b124e052c455851b01c60fdc25989f113952e7e18b839907b52e6e5c78b9b05ae0e4418b8de897372e6c0a588ab02820b5c1c8831712220cb44c18b9f111a035c4d8876313822e8c04580ad07b60e8c1de835d130a08d43508a351b523c125d1c2d707220c5c0d883da973f0a0416b8a8987222a225cdc2d707222eca0a5c2d7062e0e740a5892707c60b5c724839d10d6299c0b2817b1776200a0a5c2d7073a27e416b839d13ae244419a831707462dfc47d8141173607f43ad8763134e2704410835d046a260c50983e3130a21ac17b814b130221963018d5a8297052c4324b9b973e0b5c1ce8b9b062e0b2403e807907c621ac179806505112e7e16b839d062e0bbc43583e297370b5c1ce8d80817b0cbc353814114aa362c3b3881b13821dec41480bc85af0b5c5c7c8fb16ff1a344c141f58b021834353851b16fe33147138b0d0d7200343f28401104e335c14b820703e92dfe4e489af0a36005a57cc25d06d52b0e10f824b0bae361a556c007001e03d41a94a9f866a32a2470c1df1d61060e0c187c787b6077c293478d80c60a42243ccf10e7a0db216bc9830f8e121c488814111c21e344c08147042e25d420889530c1a13542478a9f130a1ff416b8b450fad2a7e10b860d028e25d44a984d5006e22ac24783f70282258443086a10bea249c1978a9b10a223242e88d891c4e1f5c3f087df0a1a146478d876d139a1b5c0bf4a9b8b02201c16b4889953e38ea3c6ca9b11c2121c48887c712a6085c0a0878d19b21f5c35087b91112261254dc48712221f1c4a98649028236a43c687d70f7222224c5c6b1095522261e1836d15aa1b4c07e89750a5a135454d47c7890e238444689831316254c10b87c7156e260444688890d5726146d486aa8f8f1f1c4c0498b922218344c18217111a254c5c788c9025e214462182d692731cf44b2448791c2121c49c898b130527a60ec83e0931727a44648b6b0ed226cc4c58d490b61262e4f488c916d61d8c1b9898b065a050434f84d1165613ac4ba848f151a22ac2fa89270d4e0ea44f589850b021ff2546c0e30a362ce24f4c98b0746176c34f832513d22ad41f08aad0129262e44683a30c1a085c48283750bb60c9434f83e109a206fc06f803715f222ac0248a8d10d524e619688e1130224e4446837513be1f1e3b489b30f8d24e64c188e1127223245b5876913661e344c0493992722382243c8e1090e0dd41b9888d1192260c4c58939842e2604304832d028224e42c08ddd0fc21f6c4d9876d1042338c07188ab084e249c353868b8d16127c35c49399302182419685d90d3e258449c886109a213ac01b897512a622ac2e6842718261a9c493498b86ea22344c183731192176c10b891b12ea123c34f84d112a61044192832d06aa183401b88ab03b2109c1f089270d4e2d444c586b518fe1ff41ea81b7036607340648802890f23841968b7f13be1da44d9860d042e2b0c24382d712a5121e4c182170c1a0cb440789df0ed226cc3b589cd046a17645ca888d090e254a5c3cb8711192b0e4708b7f065a277c3b489b311923524306898317362b0c1fb89529737203c11a8905111a2e5634f8b2b0b752e3e19f8b879dce) (q (ReplayFast.packedGroup 6 0x19c251dc1d503ca0252516c14d02aa13a41ee83b702452866244802e942f08f402a824704ee250c10682fb05fe2412323cb63051915164da8c3088bb19cc33a85f10c8d1016244854515790ab61ce8a7e80f734fc5ee403380f611742028033000e0ab24e8c6a713a128560ee851f0add27ee177809493e7119436949bb862619ca4dcc3190d3d200e1c889fd07b607940d8474f85ae10422bdc08b16d1156e35385368807141420141cb83ca075440140cd82b603340ba407181ae1d3a00cc019088601c204fc141065e0d243b189c118fa156c581857b13f60e9404f81ca935b123c26a84ac93530cbc0a080e3069a1d8c3b587e31052273460484ad12f21a1431286dd0b5215d4605823515a639e24c2c6470ce100060008a3a8daf000436b4241800209024c1c001150104a60008128866f000419b4135800204d217ec00105f91f3600087cc930300045214975800230ca101c00104051806000860092e700044d641f1800207c24b8c001184d25b60008c94876700041d9467b800219ea183c001060d1c6e000871a92d700046ed4969800226e24b0c0011a7517a600085e892bb000462e49538002329a0e5c0010395252e000894a929b0004635492780022852488c0011881242e0008c80884b000421246e580021b92376c0010dd91e76000879c8f4b00043d246f380021bca38bc0010e2d022600080888dfb000437e479f80021e7a37cc0010df12036000880c920b000458948fb800226ea12ec1f704b923d623185688a7b31842478c650a7923260f2873c91872f9c43a474f86f20c04105874f1cc122ae59e879a911b01e40d8488788ca13a42634861864a0f6a000c00112d9207e0ea809490170f1c24186d48ad715b405a856a8003000434688f48bdf17bc342885290070254146863b0ce50e0634a83808f9b0ddc4b5440b8d2e2d12120c5c5081507c634c8240825304a40f8413586ea04d2390c6990e4110c610584308f2f0de46fc45c98c0617223c5c6a713e50eae35683aa8edf1ab477047618d4e334a123c5cb048d1aae34a8a948aff1a5c4b9457d8c0e1e5a178c3cb05e115ee1ba8eee8af306b4616457783be2a2a2bac6950ec115ce34a8a168ae30dd476845578d222642277c55709dd13d62ab84f48a47155c29144f18aae13c2245c5570915100e2ab84028aa3155c2a8402f8afa00ba2b7c57b005d15b62bc802e8ad715dc01745698afe00ba0f0c1e1005d07960f2802e83a7074c01741d583aa00ba2a1c543005d147e28f802e83c7078c017454b8ada00ba274c4e9005d15262b9802e8a8f15c401745458aea00ba242c485005d1226244802e8a4315bc01744ed8ad600ba273c549005d120e2a5802e88db151401744658a8e00ba231c483005d1186290802e88bf15a4017431989da00ba16bc4e7005d07760ee802e857311b46f1886a800325b400088c305720c6444342b985720b5c4b485b1061625c4714869f005e1054275895c861716c43fe8b2b0d3d0b5e00088c30572050430185cf05ae25c418583731216117c017800b1299117e1e18e290773292c1c1c5af06d50c2e30180011186173c109846108be35ec4a68ae307ee1f843ef87db0eda1e54410834f0836129435c42d788c6119422f86a10db2281a000c2b90bb2050400088870d3e134406f82d7005e139c4a6895d1432344c76542d781be1a7c15c846308ca0504289894d00162b6c4b487ad10b220a425f897080030ae42ec81410d3e246c4a684d109da0fdc50c802f0f76144c00042b9870616044b6814105ae230c2e2821305721f943ec859f07ee253216bc581061625a44a682d707ee1f943ec8c1c8617347c01785db12362534757830a8707221c0a0894d09c60c2a18ccd6712990c2e232846108be16042e183f71a690b5e2c085c30573118423285a6845f059c6a941e7875226a20b4ce531bb1052e1c88aa68233180c2e78213137d00be16b8319124e0ee44c28391077a2f240178803145a05a43af83da805f00bc18c8927077226141de82d70722001408c83890cf21b4a08ccb7f005e22ac47d822f0632249c16b82a30a360ee44c28391061626040a5811911922e44140888d01ee023c0f380ad01520ae40fe8ab70c06173c37b42b9845e0b5c18c892705520e44185803505a6115430b422f8632249c16b83910ebe023c18c892705ae0e444fe402f8632249c16b802f0572279411742b98632249c16b83b9130a0e441de8bc9197e200c03e802f058a0a8c15482bd05721dbc4058ba0858b0e441c182c8857b0e440e7886b0ebe37ea017c319124e0ee44c282d707220ef45e48cbf10060c2c4c081191192258443081fd045223ec2e7802f057a0b1440f81d910d624444468ee70816217a017c2d700620ad4114807d0722046453a8193005e04b435543b98632249c16b878b077222aa15ac2b507051e2e4c1868d11f60c2c4c086d902960464464851b01c61fdc413876d1aa91dbe16b807d0722064c538802902c6059c04a8bcb1d110b1616b8319124e392415e82c5071205940b38803174239521dcc39113fa073c435875f07720f6a18ccb8f0616260418c8da90d4e052c08c88c9065e334a18cc11916fe23ec18c890511190c66185898116fe23ec353814b0632146c07189cb134e208430186b8863322ac16b82af03b20c6465e8cb28633) (ReplayFast.packedGroup 6 0x14b41a686ad09ee1d8c3b5877b105227341bf86cb09660564315862d07e6249a001c14303fa087c04280fd000613440a2897b12ee077a0a2c0850226000c0a2821f14362f7449484d101fa050c0fe818503bf10245ab8bf303af16042e18c0c830b000c0a280850226286c5ee8319021e050c0fe821f12fa075c1fb85810b8623e42cf87df0fb627344108ae1115223746ac86db19ed000e2c5800303be0c3a001c0030e7a1b1a001c003044e050c0aa80cb010a044c50d81fd043e2f740c284bb12f9061669681850a6a25e2113c155010a044c50d8bdd0c96087c065897b132214d4779400382aa02140898a1b021e1b1c1e18367051e000c15a85db091229f42b481871789000e0a180310196021408781fd043e1774001868d01f2061c2b6852d030a3bcc4be41859a5a3bcc4bc4085947a0a0413d8153147a0a0413d814d0196087c113897b010a3b4c1b44085844e25ec1738a3d050209ec0a68c8b1322032c10f8085125a2632042c73d0646050c51e828104f6053401882b5080a2d7c160818501090b9e277822789a209ec113831884f7050c13d80630e7a0da2113c143147a0a046458a691ab2293c0fe821f029a032c0188227064a176c3468231051e0ab411a82e7146222a447c85151bdd089e645836f046a032c5348d59149e087c11382e7946225f2113c21f028600c41eb82e70a2a24a406586ad044e102429a8d1487af2a5447880e7190d0b9e4c488b2844f14540a1803103fa087c3e4897912fa121c2e389a911f1050e10f8ab30286158c11a82490cae0f5c0a9814d01960b9c22c855f106223c44bd88a90632089c58d87e49063195c0a183d702a60b9c2af8459029a032c2688563049208d4559821f1daa1e4c27584e915aa35642ab8991131a3afc2b283a3182a18942e388b1105a20c428a89af0e823ae22afc9d312b1116617381430cae0f5c0a681530ac60924559832507c20a4439e85db019626444ac8ebf116225ec2748adf0f62208459942e78286195c1eb814d0196054c2b18235043e0b9c18c8a3112b1021604284590abd0f5e2b1814300c609fc55e42e785ce12d432b8563046a050c001821f12de1cf41eb806319e2054c14880cb09de176c77d496f86da195e2b1824d0cad158e0a180030ac6286c1eb83708caf044c1b38ab501290b9e559821f0cae06a20a1c2e702851b1e36383e091c7146c30e46c79b22286a2c5c063061f1cf4187457b905a31da113c97917c625f210fc2510d8e087c5738288843f2b9c363858b04a2096404688e312ca121c10f8227158e0f0c2bd48e391c61764347488d81c63c22415c6d9132115ee21a8645119515964c686dd1321158e144814300c62af20e9c1e103a602522afc42b08c615bc0dd8554892f125c08484b888a30c542eb824f05150b9e1888280814b158c052855e858b1cf40f1831907c215ec04a82e706d50af60f183e0856b0c9454083da85530e641768223155a0924527813f0226346a117c85f050108a62c086850cfe1a1c55385d9120626e4289822909a22cac4ad85bb07ee002c12784ab131e0a043db87b11c421db441086b90c1a1644474834d073a2e5a114c5810bb226e42ce81a98016256a0bec60d137d05e636f8b54825b0ddc1078d4915d2091a075c2511b7502e607084011dba37d203ec6f7087901d61c88e49017210b421b82a90aca2c043d1807d058a00c4015807501d604b444a8523145904b672480b9085a10dc2b287a3055201f4162822511a208a44818d6712b503ae0be8a6680eb392405c842d086e15943d182a900fa0b141c88a6f006201d205cc39101d62dc4096817901720e340b38a7102f701e457e40b99c9201fc0c8816502c61e8c0188e6500520b4c151845101720252096c0eb1c920e4465b81d914ce07740d4886b02f622540b2816705460af43d1838d143e08a4112898f1206119c46840eb872204b4533822f08ae0e3428080eb1a1e22340c540eb845e115c1c6882b0a3e04b453385091c92032c0758a95120622542708df31056246419681410722252430b8ced1c42337446883a30362084c04b844b0ee2252a117c12d14ce39241c882b513ca06c44b78389056e062c0758903152a225453a822f071929d61c889e5036225bc18b88d1063e263c23084678dbe119a15ac12d14ce1424724839103fa0ad40d883b700f224640c580cb01d600c448187a301ce22546f989d50ed62734587838d14ea1182587c5090a3e29d656d895a825b059c096838c856b0e4415a8a7507bd04b67248165025a1e8a4b7ce4905a601f465f87a28d07138428980df161e1a0c4b78b1688cf0de4270851301be084c30185c908ce2c3a577c21517ed26fe10b89be95af05045964ad384261a3448147938e7a2dec3c94aa78d1a2642243c0e9021e121a54ac0ed01ce1e8a4c0c46512c30b5c263495f9c2631c46dd478d8dbe04622bcc38f0f3637a42bc828c8d7f11b458e44498f1a02520d1c1d509ce00ba00fc8290ef61a8436c8607041e0c042e78cc119b6380c4af81a318d211242d18ce10d0e1a1404e8c5b003e1dbc6a08961130229fc28786bf09fd0e0e2ef8382811f0f6c1ee808f14352a2e50d83e095031cf40f2800294ff056c0ae897294bb07540f2875f0a4e0f6a522c465098d27ee16982cb015206b44fd4617885610dc30b4a4385d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x239a0f5c8db03d61764185869f11ca002c18c41eb91b6104c0f588df1302246c00585db11c907ae34688d311b637b446c884702da1c14472416d89aa10240a085c30b02002c3018c1d06322c7c52b88530c9a1f5c3f087db097603940f584730fc61db441083450c420cda00fc8651036209c410875d0fb6007a042c6d907ad01961d183a908720f6202fc8cf00ca017c0fa8991006608d410e830f112605b415a8084832f18343d7895882db0e6c458839911ce2644350895909c6170c5a0405f83ea264402f841512f5017e0fa8991032e35643568033119e1e4c04b821d0aae01941248235061e224c43689450db6017c0fe82230cfa239c05d8bcd14b2160430683a31036208441487190fb631245a486c30b4214c4316862b0df2249c1ff86e880bf1b6c3c985130fee206c414805f0fde3a8c1d18b490a5a104c5ae405f8db6144c3fb88250fa620843d8881b10521f8c3bd84e10d5a025c436894500be1d140b685bf01963a1c5858d4d15f61a24342843f0756311c2d441978066233c032824d032e087418783b7071e282c20641f58066233c032824d046a065c10e830f11260f0c13e8283179a3a8c33e87450b7e0f0c1f984e110da2e7c1ed899f11ce0e3c4588d5901b207d2141c9db0a5a233c64580fd032e019412683c307e6087411a897b1a8a256213ec8cf0786065c032824d191637f404a416d90421ec4413873909c22c9445880d9038e0fc207bce0914f100ce467830f043a065c0198064810b263401acdbf10c900ce480824d046a224c019898d006a26440428a3b01ee238c458839d11ce2abc06f803081ef2a041ec4085931a20ac4c88901018e300201ac0331126240406f824d0786263436983e10a5a06fc4358a3b1162138428986df17be1f3c4f140339126240406f8249049a08d404283c317ba0f4c4358a3b012a22c407b84e1016a00d44ac8a3112f62f340198ea2806b07f413e8dd1006d00ce5ee83d3012a02b405480b5147621ac19883c310c200d41f6842b085a11540b6803305e20e82042c9911126240406f824d08b2138428986db06ce0f840df886b082a1fdc5ef8085116203dc4bd882710421f3c0fe8ea30e721ec457d83f108de0a0c22e436793221b6c28986a107460d9c209841516162f7c2bd897a88b3264435080df056a28ec1f0873d076e12246ac8959065e160427185c307ee1164243851b0986239a22cc95907ee170c197845909df374466243f387e6207c1f04065832e08741878893119e01944808e4106d624041db8d59065e256427185810b860fdc23481fd09de0a2a27cc5c31dc513be4ac85bf0bba16041fb848711ce1164289851b056a130e1ce88b0890f085c23444598d4e25642df886d128a16041fb8b7d198a11a424884930bfa182c00043f383ca0f821ebca7306850dc633986750be208ca1b7cf0b0aa90aa61f083db03ba0e820efc4d70c1a31b2032c30f1126019433e8aed12f6135c0fe821d18f6155c1b780fd03be2562032cc7b1322233c0cb830f11260a2c14485bf0d42019415482ed164a239c458831312b10aa65f4802901ea2bb461142518a5a00ba032c8cf032e0c3c0038289051631ec449806504a20aa41cd88b111ce25644c886a10b7e0c4e2718b40855334645564251873234641544197843a233c0cb89911436322c1e08a10832f0c944c682f9032d08764ac830f1126138c4678195043a239c0758d5904a224044b283c313221ab418980cb01b222c4592882b1d910c4e1b887db06250dc61fb85cd0c0e36743d883139042219215fc76b0ed227344d98d9c84a30cbc10b8e4115e615f210ec9390c9225641288893011a2f641b7836b07860c4c57687ef14fa08745e380ad016207ec32285bd098a130c1b882bf16f10dc632489e5116238f4424802e862703ac6ac825106d60f0c4c886ad0746192432988cb0c3e38f44158d09134906564678251131a175c0ca831b1c222bb41b84195919e26342eb8251032a2c9c189828b0cfa2bb42eb83718822198a0cac8e7119e0c3c4808141131a175c128889310da390407583251ab22564147828b1c0a259419784e306de01240fe806507460f0c07e834d012e26443b1876b0d5a1dec4148729139a0dfc1be8133032a0a5414d86f30f961fec31786c30d9614f427c855d0a7d0da660480e314c10c3e00188ce85cf05540588568858318e4465427b8b5a1b3a113c15d02b2249a112c48b0ce1087e36686f483ef018470041858e7a12242b441459a16240a0a1c8a9082a22ca042c6a11549011e1e0837080630cbc5ba40038b16011c001811709d628f45824003808e000c4a8848f028a23cc0a1821f0b0200c4042864303ee087452787a11b76236c11383c312b6247c5548956810b087c2c0848f008e000c0a288f3021e3a3451e8a69010a256c140891f01ce054c78d88a506321eb46044031843e011c0018e83028600c411280850226286c113818512ad089e0898a350bb60d9c78141858006051447988db043e16040a181fd0b82282469687d712b61f8c1e189e907b6257c1d041458006050c243899a810b28f4140814c808f2564001c14303fa087c2098003022e3b5451e827b149e35641408153029a134427584e9019600c44a2886d15723af43f78ea3120222c4645879316ba0e8c1e08141065e14544c88097008e) (ReplayFast.packedGroup 6 0x23bc4258245019603840698155009205143d982f109561f7c340848f0f2a2d0421788f9084604242fe860b1e32131c2d9846f063e100c2a6805d171207a42148bee828b104c2c085d107ee1cfc4d98b9d08461ebc665840908de17e408488f9063e0512122c00b11fe378c32588b7014e21ec14084df0a26104c1fb85c30b0212cc3d9873f13661ebc0eb8ccb0bf2099413781091462108c18f88f908de05161f0899d098d029e26f805514be071c06c8c2f1b861edc64587011be100d643d84d105ae144c47985c3001623fc6f185b3065200d408f80851136071c06c8c2f0f6e1ecc38089b30276075c02489ec810b05c42fa8a1311da1ef4491403586aa22dc6e1812d14be0424121889a8063180c35382630b021704018872b1036208c3f188290e8600d431286910d86316c6a183ad049900d63538e070b82180c2c0872b10421f6c2cc80231d86206c3f1887112060504197820908b227aa018c5c10b02180c35380310db2189477180851b2e1ed401a8cd510960b841d483ad040e029c19c824480630abc2c086030d4e19240a289030fb626cc0a0832f006220843454381917e284a1bdc8b10d1a22c444d837b08320e841578317070210fc4598419083e227421685d90d3e14ac452800b13720b5c1f98875107a0e8c5c6442d88321a9c301832f0282228441f8581085a115436f89a51c0e206c410820904361f8c4f587db0b3211662c083f707fa19ea22ac8a1107e2294209857107ee21d418c816d148a20f2216c6a70c060cbc0a087630ed2269c4f589b31042166424e86b8883f22cc301832f17ba107c4d38821134a1b7c1e88a3a883f22cc001811f11850e0618b82af0c060cbc0a088a1107e098c43286d91036209c41189c10ef620a43b6874307561dbc21f842d049a1d6c1a486250702214444e44198832107c21fc5cd1149106636f86d9116622fc20c83db03ca149a20fc603134a20843ed841f021215f4452441f883e0c5c21688b3023e1f1c20c442d855e180c4d288230e8620843ed881b10521dec353832f0282228441f82630ede316c126861f0c4a188c42885d9113a26641d4857306ea0dfc27e887503ee1f0405d815f0e5e1cc407986ed07fa38b220fc603134a208c3a188270eda206c414877b13821a9c1978141114220fc131817d0eb60d2408481fd083e22cc3b78c5b0702093444e862510a1107e18b841907b60e8c293837d01523a6a20cc3dd07c60f1c50d440d81ae36e202bc73f0e82015a201c4ab07ff124c172c49112e507ae172841880af07ac02b870b0e910b8e2c08d43177e169c1718bfd0c621c0c3f985330f390fc642887f8832b065448b43ed86062a8a1ebce5911810f4e19f8c8911250ec66f5889286cf017c48b4361842e168a1a2c6ad03cd070e4b48360834f070c1d881030d5614e40d341b5836a100a19cc7470df10cde1c0875a86631a1424982f1990a080a126c651049a193a15ac3391ce509f60ee83e283ab0f740ea83da816702cc1ed41d583aa0a32126c0a7060d092650d83f2843b010451d856e83d7169c2d582e30489042610e8109024a239c12488e504fa234c0f588b5025e192c12688d518021b6c47482838786357c278424d91ce0424092824911ca07ac45a812f04fa234c06f821d09c237b422987b70eda26c2124c8db0016087646d824911ce087434f824d116a180c2ec8ea902121a3446980df1d2a1ebc67386810fae237c4c08af511d109f634688e6843b239c16b88df091e236c26882490212211c30181eb116a087446a868d11a6099e09a88c4843b239c16b88df091e236c3a78109108a3a5410e424991ca092447388df05ae192c0f588b4849b239c084868d1ace234a124c8e511ce042442381eb116a0c942ed869f09a2236c2478249049a1a3442888d311aa37b409a8acc849b239c34f84d102121a5c2048b57125603f446a836d080a0f0c1b8424991ce0424092812f0f861eec3b689af18ce22640ee84271c42235c637892283d7239c0f5821d8d1a234a0f5c1091ace236a0d5c3c317ba0a3424186d2821321e40f588b511ce04240d585cf0c0608743468ded11a636243f087db0eda20841248d5b11d1092647383190d1a234c34f81eb116a10f446a83c307710876084887903d6239c0d583190c9207d62ef869e83570924084c87903d6239c47281f50212235418c851309d6237c24784d11bda12ac3d688db16561a3446981411cae305c3fe826711d10426473887903ea13ac46f83190a262cac26888e503d622d4126821c809f172c204823d0d36123c25587ad0f661ee43f181ab0e7e12542d581090836107c2c4858708e2013c4b9424d891e236c6f68d7f1c89087646f848f0a26239c2d887fd1bda23a425586a10db614d43e287ac83eb239443c81eb116a239c34688d31cae268c43c81f511aa1a34469837311b6105c6a88835123907d60a388df0d3e16c425d88da83d7239c0fa81eb11d107d610e88e703ea16042ed88e51d5216fc312824d03c637b430186a10db2248449282f915e1093647286250d22236c23b8d690dba13ac30186a11786281a0fac8e703ea08740f588e90a26236c6f6891b09be237c24785351de212aa124c00b11b5087646d88e70bb207d4289800b11ca0c2c47486db00061a7c48d8b3b1656237c2da85350c3e136425f41f59372)) (q (ReplayFast.packedGroup 6 0x1545ce84090cc223f41fb85cd084611cc23d860311de152c2418bdd13c20be43af808d02120aac59f820f1e1203dc3f087df01ba0364476875d139a324c48842c5911221420e1c27b05ae23e447984d1024a06ac47f884b06aa09bc3b881c3023e370a137c3f7091e26bc3ec8ecb0956324c60e824981ba034428c896c838709ec16b88f911e606ac47f81c312561eec3ec8e98838709ec16b88f9020a1a6c13788f309a206ac47f81c3033622da0e1c5d90da614ac241824883370fdc2e6869b020a123c477884b00aa2bac06e80d101b2226c0ee82c50f5a1edc3d987b90e021cfc4d984b90272108c60e819b08f61a1c0e142c587ee123c25585090a32080c3eb87df0f721e5425c84230a5a11bc2b7427b806a23ca137c3a3077a0d7c19a88ec835709bc325826f003621ec47988b70d3e16c420980351bc6260451d88f903560fd4475426f91e609ec162826f096a13c417088b7064a378c1f942e1858a12d427888f304ca102434b83f710f613441fa8d1d11d638ec0d5852d008228ea162c2c511e509be479826f10f60b1601a831884df0f0c47583bd11da0cd435383a311e60994268826f04f7029c47c426f8b02123c5a8883284cb16c442c4245863e04220f6c319003507ae02a85cd09c62e745588422809f0e44084401b80361a7c4798003006a078c02783c3149606ac1c1404f803623cc01a8003058a1a7c2df89030d4207ac20985df15ca0ca447c82bd09aa013a0f5c6a1000622dc47980350d3e16fc477884b0b6223dc13788ff11f223b436c81eb003e146c08482ad1135006e47988eb07ee00d40f1869f0b7e051447f860303da176445b824504de23b400d87730fb6168c59f810904f6240c5608db301fa32ec1328a8684f71a7c2df88f307ee217c1708cc509aa23e44c0846504f50b86284851b0ada226c241875f0485006e30181e307ee212c41082e11206217c35c85090a1a14642b685690a5a1194241846f11f2025426a80b100363b3c0aa42e1905e208434a83a90db22e4c359852d0a1215b2137c8b711fe180c0f1814b02122cfc3ed8821100209bc48186d90d66251c284846f0ad109be1de885f07c21ae419580b70a1215a2122c60307ee19fc34086a10d4e30744818d590fbe1f6c1de89cd10021b441f089f30c3e0be447c865109aa262a0f6c8ff0c06078c20985df0f5e1f5c3ed882103da1a8435389031ab20ef436983e1042b120c50d41ed8d32160430181ed11da0cd44f5848f11f2260448186d9006107b62138a251135051647980350d3e0fdc32585b1116e07b40a2814b0bea240c084889b0d422d1a0f6c8eb0d3e16c432588b7047a1a642c088f3082616fc1fb88ef109623b43538335042a23e44c084cd120603f41d48cbb0ee21dd43be87d90e3a0cf43a08a970b32075c6fa849117c217ac0f6880c842b1a645a7401b8d36180c2e687ad0f661ee439f89b3092e108c60e85a3003625b20f5c4d5091e0fdc25588090cd9051647981450a5a119424188f90822293424784d50ffa12240f0857f0ad21eec2848d7c828b1b4c1e683cf03a6286208dc08b03a2218a070c5a506d502fe190810881771b9c4a640b981a225ca02ec68d09c600d42098981098e133434f890309ce150c08d85df0d420a3402783e106d60fcc290888f05ea094c67c86710faa0aa430a8efe809f0fdc1df873d147612242b48509048a331415685f913562612021c3a310f6015427185d107ee23bc425835506ee1a54027858108260fd448e88f9042a029c02184cd017603f472d8771135e1f64178404f874621ec477884b0b620174053804f05ee0bcc2db40a7806a0b5a02ec37700aa138c2e883f711de212c47c8411091e04142dd8aeb046a0374068835b0ee226bc3ec84ab0a32080a027c3550746015427185d104c60fdc3088407173a013c04b8e690129013e3c78791138226bc3ec8add0662252c2578687017e0bc201ac00b11fe013c45b864b0bb603840f584f110b200d46b188ea809f029c027887b028a017444d40a791de212c05340858db61a8426f8513041e3a12027c1eb116e002c47f84df0a26378c1858281009e0c7c084820f0a6e1a0460b404f8ba2002c47f84df0a260fdc477884b17ba02141f088eb11360e8c1de804f11da1a9c19a8721158a1dc44d787d901720cc20f5c00b11fe0c9432585db01c221640f3cde302a22ad44ee405d801623fc092805d116e0c9432585db01c2267c2788859006a23aa02ec00b11fe17d447686a709be144c2e8805d010a0c7c14681090a6e205202ec6a711de212c02e8902828b013c52f40e192061b6c350800b11fe137c28983f710960c9432580e103ce21ec09784f106aa21443c985810b861a4404b8245055a226c0e380d9185e33443d687b7028a1f8c38081eb1ca60eca122ce270211079e00588ff0c960384278812f10f6240c36d86a10bb6137c28983f711d61fdc3f5881b10421dc441687b1185e226c2fa88ed0ae6079c543852d01fa279a0a2c6db0d421eb43d8882910421f4436186b30ace187c2fc8e7a81c3240c00588ff0bb6246c20a88f8809f23bc425804f014f240c350805d8db62572027c263001623fc26f851307ee23bc42580a710f60c2c02e869d09d623e402788eb07863c0a02ec00b11fe098c053887b0616104c2c08de30502174426f851307ee) (ReplayFast.packedGroup 6 0x146c25987b70f621db4410822b0a5d047e06f833f10d222bc08f842712ae35641978311122a37141c8809f12f20b5c0e64391821228841ce827c8623109c6ac895710a20ab4084858107ee170c09b411f81be04942138d590622047c4c789570db6144c67b88210f622b6a188c4271ab2037c2898d8b13a21b6c4c7860d088d06ce0d983931ab21a9c34688ff073a04244488003122a0cb44ab81cd09a20c64289860d042e0fdc73b86b8839b1a9c0a0869f0c1a16fc2ec821707ee160454d81370936127c71341b39122076468c89f91ad62d2c0d98311039906ce34688ff03b2109c68c8d6b1ab20c5c50d8a21036606ec6bb80cb18a20c64017856d089e1232100c68d11fd00561008915002a1ec44108390802b0fd400a4391865a038c4a088690f6e1db41a682170212052c6ac86a704570f442c88a248403000c4668213002a038c1fa87b70eda14bc6ac8ed5029625e408484d30343183401b4015931a038c19f83190d3e16fc00a800307fe1edc3d98e3f0eda26cc1a689570d0e303200ac98d122a0c6434f85bf03c6038c11585810342255c1fb801512f23b2c77984d508121ecc296873f040200ba00ac3190d3e3aa448a832d0b7e078c78c8981099a04542348a1b03fa085c1f183e102120e441ea8da305e6154c00a422b865a16fc071833f0bb2233471f895716220fdc28d822a87ff263407183f506321a7c4ab85df1d9623dc4bc43f595c2255a1f8c3170722200c599898f077a0f6a1f4c21702120f446ac83911bd10f463d888210f5a082410d81410d4e0cbc51289eb0bfa182c1ff43cf838e1e5a151c2a302110efe104821b16e50b26164810887671aa4647410b8922042c39187a4875b054c06281548703078c1b7cccd02110c2614083e081130224184435f8e7612da19ec3011a410ce639e83da86630f44052432b8d0a12642498491000211a2135c58104d50c7e2be89b51e2509b64da8db884d71ebc134c1ab0fad04de197848681ff0c7c1c883de80e70c8410a832b01be0cc4135826913aa1da44d9876b139a1ca4195812504da08ec01e84e1189a04ec09b851107d232445fd81c701fe242c38b89690b061c4420085a1004a17fc0394331865609a413580df13aa1dac394832b064209b413585d10662134416b8a05026d0cc619085bf0d3d0cae11a823d064216fc5ca85d111090c862e8895885c32d343f742ab8c6a2a720bdc6a10c1a1ae2008c39103ba147c0b3817b03210026009800900220fba130cccf0eb509263b68c6e842b1a3401841ed8ce638740d1c48b1cc60234058819b94da098205cc6db0a2604e4448812f0c961a3426880310d2602e443a839d07260424083832f084102e60cd80b910e9066e28986a101c61adc41087b115b6221205cc9d70702225436d851310fa02e444881398016221206ec4d314f502e61968881107604bc2fa8421020e042405e839d07022252053c4290866148a052c3f3042a1b4a02ec0311201010e19a83a9152d00d636080a50e2d00c6479819b10f600d402188b7006223fc32585db064a04bc053874f11f2017444d8c670f5a270405c83f10d6a16ec08283f3046a0e8c1ad40b98f72123c271892b081623aa02ec0f71206010c45b8035006223fc32580a711f2123c0cd812f064a21ec271884b02e2109c0ee827d11da0f8449183a30c1a017447583f108161f5c3d7405d891e138c1fb86a1066a2c0c41983270ee214ec4d78d2b04923b2a018c043116e03dc4818035033621ec27183f70d42212c36c86031576226c21388ed00620fc42ec869f014e1d3c47c85bb04de041411a87711975010e07b8903006a066c43d84e307ee1a8442585d100aa017434e80a70e9e23e431b81390a12146c44d81dd008623fc36c826f0fca1e444168af7084616d4237861f140615ba021c03501ee240c09c851b1136077428685190a12017405388f90d3a066c43d88ef109617d447680b907c60f841ce804311d60f04202856f06de19d205cc5d107ee0be418f81090c1a083c2d187e10fbe1d744e682b11d960a6c14b80dd017104e607b890300ba029c47c80350e9e1a740cd887b00aa174427183f70d4223bc425827b03860b14237874d0f2223fc5ce84090b7608d427782f9063e09cc107810880bb066c43d80550ba2098c07b8903006a138c477884b0d3e07b413d81c308de1c9c3c88b9d080e0aac47c81a3099a03f416288ff051a16c402e88eb1b86010c6818138858b0fdc35086d90c0619b435986851a0e2082155c19b10f6138c07b89030d42123c20485b111fe1b6433641c38ba2138c1fb89af0fb22b740e1427b80aa174427183f716b2108c3c889af0fb22b7419841ed80aa174427183f711de212c28485190a36226c0ee856908de108c3c889af0fb22b741988c790405070e19884aa83571a5c20487b90fc633f471d40f781ee21ec0cdc27b03d903de4798035033623e407b88f3035623fc23284e30da6149c0f2856b005e14242378981080e17341fb86030bdd066e07b82ab038623ac47984dd035623fc425869f006a176413788b71b861dc40cd42ab838623ac47984dd035623fc425892b04de1eea0e1c0f711e606ac47f83c30d3e0dac5258603046a295c2d740f7838623ac1e186d3038623ac092827b05ae23cc47c884b035623fc268826f0f220f0c3dd82c5116e))) (q (q (ReplayFast.packedGroup 6 0x176c2d880bf1182366c20541518da20f1c1468a4b017e054446085db03da09920a8c0bf14961b441e3828d1212098c0a8801b04b90546368868d01ee292c05f890902a2221442b824082a30e8c05f830b02a224246cd88c0817f102c05f841103ce084c2e887fd0346090c1348bb9121d09a60eb87df0f2a1f5c3dc83f7081212ec26a848f1c760c6420d8559182d090e12181a3017e079c131812110f9090e05f8d6703cd068e05f841103ce1ff40d182431386222a121c0bf03ce10443fe81a3082e032c6a880fd06e6084c48e80e3009229dc45441a39c8a35e43f640bf84ca104c05f8de30b660ca400d86bd0c9201ec4c040bf864a192c2ed82651bc616cc26884eb05ae34942e1808b025e0fdc05f80df033602c40568a4107c217e41de82bf0eee2f9a0cdc19b051d02fe097864b09a20c9443e80bf020e109c43a8ae113e238ca05fc51307ee022c2e185db0d4e389c66280bf0bf2068c52041e784860c9432585db04ca378c4ee85c307ee09a40f3808b0b8613c4445848904d617e452042699bc60c944ee808b0c96134409280df025e13c40528489077a29046ac85f9057e31ba121c2691172048413488b90786090c69f8f0284d310443fe89550b02231c15c88770486091410b826903ad0ae6421826789ba123c1334243918e10443fe83e9078a13544aa84bd04d6146c3068243112d006e15c830b07d213ac209895507460ef41e2868d003635644c08d9b0d4e144c42188bd11820fdc26f8e270486225c220c0e303990ae61aa868d01ee09942c089550572370c22088571182090610982408883037c1968d6709c60fdc42188bd066626c4234876b057e27342fe860b050e000215cc877176a0ae444242658b62099434f42b986e6105c0eb80e30fc221d43b682b90eb63562205c68d01ed054618585db02a10fa66f1830884bb10443fe407b867e102c1f483690786097452581210c7a3c0c140807a84bb34942d88c8b023b349408e828d17ba367c525863d0cb63b5c43580a907862f34369867906d6223c12e8841141904861e1841114961ff431e8441191627fc0904441801e2be21b4c8d10426256c2e884c30b621a7c26885131ace22540a38f0312fa0edc49786a7065e389c1b484408987256c10984c3112a051c4be8eaf0a26123c60b44c384260de427280550d4a22cc15685f50c1a24bc1978e5887d3102c00183250c9604bc268851305062254438894901be28e43938aff0b02256c56d87b70f661db44d98ab718620fa4220c2ad11650a0e32580030505102e48c8441064a192c2ed82651bc613444ee85131212170c25e890f09d621f409780df0a262b6c3db87b30eda26cc55b89cb1862292408380ad0815110648c88b90426144c715887d061624242e281d709be305c3ef8681139a389c5708d57010508be36d86df131e130c48a8513048e23fc0d984ad1c7e08bc43389db0a5a134c4488015115e11040ec853719621a9c67f44d38b0205042898941095a138406f83791ace2aac22583fd0fca1c9c3e7895f17f635644e88efd1c2e17f4248844112ea1584457422f848e23fc256822f12ce2242117c51311fe12b400a822f115e32c44ab8e3108820e4c26f8da71c4d130e36f824711fe06cc2568e3f087a144c261869f09a21da44d9876b139a12b44ab8e3117622b6a261c76913661dac4e685bf12ae2b6c1fb84df175d0dc61b883e0897f04bc02f44ad83662332069c49301a612b222ccc5f0f5a320a08fc697023d0b46200845881570c4405582d0897b123c2c083f7035639b225cc3f700aa138c3a68751135e1f640e18add0e52324c6348c990a3203444b942e187ee12f20f5c3f703d504261888d5881ff03fc08442af85c20422008c011021107de0fb810885530abc15444b794ba042203ac0750211126e52181088933200c08442ad855a042224ac9fb0211052e0a58108891b3164084448794d60422108c2110211060e0c1810888f72e7c084447393fa0422238ca89021111761578f0a845b0abc1164455948e0422223cead02110e7e1cf810885db0bb4084444190de042221fc85b021110ce66e8108885f1fc4084442d991a0422214c8a3021110863af8108883f2ef408444198f0a0422205cb9102110ba6174810888072e240844243848604221ffca5102110fd6511810887e30abc517407980f2042203bc07702110ade15b8108861b0c3408442c7858e04221e8c2af0c350a961528108862f0c5c08442d185a20422166c2cd02110b3e167810880ff01fc0844231855e08c2165c2cb02110b4e169810887430abc1d0439d8c2604221ccc61502110b0e1618108872b0e5408442218442042218dc31b0211088e1118108863b0c740844397873a04221c8c39702110bfe1cc810884ef06cc466808512ad091e346898c841b014463a4199847a01541238a1704ee250c1068e5b05fe0bec37481990df103460688b428663217c052431194c60422171c4e90ad908ae65286b884030f0c19841b381d6263208fc40909a6123c28983f70b8612ac3d687b30f621ee43f1873f1366208471d8a9908361ebc351844105c503ae0758891036622bc00a820081d708041158d59023e255c27180df07ee146c25987b70f661ec43b689b3104215c41f88915021230c4075422b823e255c27180df128221a41fb81cd8d4e) (ReplayFast.packedGroup 6 0x6c204837108de0fdc3068906823b041401080670172192c192812f0bb61a8410a851b09a2038c5468b0d065a17e408e887c820b019c08286db02021a3401880df0a262b6c3d888210fed04160808105042a049e30683f701be085c08d88c50d121a1474b8ce28237085c30687b70f661db44d984db19c5041608083f7020a1a7c16b84e300ce008400d868d048a041c09080310c6e126406f8d5902363b2c3d687b70f7239bc3b68bdb0a5e31bc0e6812f1025046e42e8935039a22a204fc0df06ea027a082c5b10bb616fc08084e307ee08546b380df117a210c07d82450242126444b81cd1ab103ee06f858107ee085c30684690d123a5203dc1b103ca17b2033c1010042006c44a806700f6006c010889510e2040434f82d70d1a25f40188d6704ce037c4688919064a0414428407b8036192401088950202144c346803100f6037c07d857080cf176c03388d08203006c4ad81010db60084442868d006230040108885025e2c62080c01b12b61a8449888570042221408082d70c961a7c46085bf0b621a342098581099a131c0188b1901fa139c06f8213051a046c452851b08620d3c37b8499020e1dac3b485fd0c1635642348b7d0e521bfc4e6832b0802124c24887e9038225cc4858239053a1c5208dc10105ae192c34f85b1004222143468031163217d40908d590c1a0cbc1eb410192a2123c0808581023604842fa8d59003619dc4ad86a100422214346803101be0cbc682817e8203046c09085f51ab2254400d86771262215c4ad8021110a16c434f868d09a200c424780df065e338c70b87630ed6146428687b91e3627342c18585144e1e943cf840102021bc2090c245072e09f208dc951003619dc4ad86a110ae008444288a50d1a00c406f848f09ae146c633811b03be2c3409a85b1048a17e4484869f023b101433a411b98ce1eb4247858113d6077c083c68d048a12647508030820b170c2c08a31132a0b82033cd670429015e7898d58804f0e3c0334021842a009c2ed801b0042192c192891b09a20c6428986a10db6105435b895110421ec457081431ad60e5c10b8e84804300841968141004e176c00d86490b3a08a44dc891b09a2144c4ad897d07ee123c25587ad0f6e27ac3b686a7020e17d40a5814301c6338a015c60b07fa14646a385a0804f0084013802b1ab2046c00d868d0062015c12283e303b2041208dc2150056356401380210036015c1cb8105820a21c44a4895b1166043e1fb84df0881041636d8cf7104e20843b687b1087a2304570889681f33aac3b14057842e0cd430686a700ae1b6c61583730a26230405fc4df1d09015e00d895b11a20fdc26f85d10a263312015c0270042006c2fa814b00ce0e3c015803112b6234456980571165019e0a88a53065206c2015c38f0062085c01588c1112e015e26f81a080570cb41b98c2a804f0c6401083550036078c34f85b1017e0af40138489175200bc2b485f50a0226ac29482331759009e18c869f017e0af41d181e307c603dc2d884130b7e00841aa81b1012a36cc177805702461a34263816f0a8635643538057066a36cc1aa8581028a366c46083f7004e05540658469026e07f41cb80f9005a043a013c8c100ce04fc013802b020a043e166839d0732315a082cc31074218343ed818d1042049a02bc00500ce0eb2010c0210632078c325869f0b7e16c402b80bf057a0f8c08781050429043e010831903c6192c34f80bf057a03dc02b85b100360234244802f0ad214242808555028e242445c83d50d42160473e814a820b1cf40d88909117235643bb858104260fdc0eb84690fae1f6c0718f1b1042355c24f817a81ef022c25040bf83c60a34335811b005d015e01083190d3e16c4325801b023a256c468868d017e00c2010c0210b62006c34f84eb0d1a00c402b800301ee10541b440f7804216c434f84eb00ae3c0c1db8d5900061a340188105118d015e00d8e2e8043049400d80f7021e35640908919127a242445c86ad0b02170c32584d109d6243c1fb848f0a6a10241348e3b1de60d7c01087bf0676015a090c01b0006051c54988d0821f03dc00d814b02420e3c018810f123224242c0819a821f000c08741219156386452940f7824203dc083814b04c6068c087c3b7029636ec534888f0226043c1468309011a0bd4153842b08ba08920d1c0851211066e36d84f882a30f745948a528243085400d811d017e256a07bc68d006203dc05f8104823b006c48c814712f9041607b84df065e050432485130d4e116408286db00f504160828147109e2572082c85d12b902fe2e580be81ef006c484814712a210544ad40bf842609a200dc0bf02a2006c1948527051a1b4c0dc836d12120c94460824505f218e43468955170a03da00dcde3017e1af400d812111822214325812f020a029410082d707460ef4484895103e63562082c0bf0242221400d88c10d1a03dc06f8de313ba04bc2ed81510c720a0c289819b016202b433a83e10bf20ef44e88d588037098c0a886390c3e378c05f893113ba025c4aa801b12a23a0c08e8909047a2f843f681210ef21d4c4428377020a0d6c72e8aef15ae0e8c3e680f707b60e3c083412182a202fc10f83e8823b0f0c1f481208037054431c80bf00362424645868d0239054605f8a4b0da20e8c1e38527051a24240a884890ce6)) (q (ReplayFast.packedGroup 6 0x9444981e30d4e1dec4e083f7067e25144d3882101f22a3c02f88cf122e042c10b83250099042e28c860b0d7103e64d388210ed226cc3b589cd00360fdc27b886d0056075c35f8033021615b42a1897b091e3b2c26a80f882170fdc43684d109d225ec24780f91d9501364d388210ed627340f1832f0d4e099c1f08397074602941bf88110a36038c5128159096217f408540258ef627041fb84f70282006c4368945024e037c6b384e300be245c1968067014a077400884330a3e0e5c6ac83a30d4e272c63e837f101e0df4199876902ae057c0f781910e5e1ba403480f3009a009213bc63b0cdd09ae00d86750ce2178431d425d80360f4c1bc825c84d3074c2748a2a84cf078c1f142658ec61dec021425d897e37aa129c5830bfe166a113c37d06fe0a54113424d81be135c247800d1671090e25682418016230211fc6d90473233c119c01b095908a614682bc80431a9c3bf882106fa0dfc35c829502ba056401042258d1a233a10fc5131bfd082e06580ef15be0292070c09504a60382101c6bf00650806342858d095d068610b81a083db0fdc1a684690ed61a144e68736817f144c05f40fb81c636e205bc01b002a029407d869f0b7e076418e80af016e183413b81550ad2032c28483f881f713ac07d8318835310943ab41a585b219420b6c04f1ab104ee0ec80a4825f018c1d683fa81f7006c20a897880eb17642da4061834a0932019c0fb154e240c019807506ea22541b988d11322006c4c7832d02822524438831903c626e42df85d91d522c244ad83f704521ebc0b687d712fa27042668f1901fa045450d83e107460d9411a806103fa0a146ae846880c32a9c481803300ea0dcc4688a1b06ea2254144806300c202546d187a280eb264400d898f00ea17344ad407592b601d444a899101f6006c4c78033154e240c0f189b907ee180c09788d10c1e10f2097c3f713222a9c481801b131e00cc19682290bb2307416d87e1062e1db41f18e3302330e5c05240fb92b6264400d800b131d01d64c88aa71206037c00d898f006615c44ad860309c60fdc15f4071839235cc09d4033806601c409781a9095900ce03888d112322a9c481894910e201d44978033003612b44ad8851000617041fb889501f6037c27182ad039a029203ac07111a224645538903000622540a3812712b501c648c8119132201d40388aa712060ab405280e30a3608040f6892f1b760edc02780b314d1080655389030036263c34f85bf0426180c1fc41ed954e240c268831905ae22544be8379091e3bf2038c07100eb04bc36f898e80e32a9c48181ed112a01c405280df025e263c1808aa712060de410580750ed21bec5fc895a83db01c405281dd154e240c1058263025e256c4c7882b063226e42ef8be507ee096447b87df12fa273424784d51e1212ac065850905cd01c6038812f131d01c60388895154e240c1058649154e240c4158609045e26e42df81e680e32a9c481812f131e01c44ad4119932207b448c8aa71206006c4c7820102322252100c0a5055a076455389030036263c3048301041618642e78abf0ffe0cf44a3861f08de080418c85690a12118428f86bb071a209c2fb875d1b81080600d898f1466256a0bcc3010c1205e20f6c9910036263c55385d51205079e28d83ba8347077405241798ba605e20cdcd5904261d6a052c0a5116101ee03d81d48333122424d418d83c610ba078c0f100c205520c2c9c90fb2332c3068b3682df1abc40c4151877a0f72068c05506ee03440cc40a5842a054445280a5112e359c43a4151803622bc30180a51026225c0a8889d087a1da44d98ae3114905460a883c3014a006c45788a5001626e42ef83b882a3006c45780a5102622cc35086d919b2229208cc3790231051600d822f1959029600d88af06f6227c0a288a5028e02942ec868d0d3e00c418c812710e9029600d88af06f6227c0a28147014a22942c0801b115e1a3401886d909f1051e18b8498814b006c4578145114a17341bd889f11660ef4052833113e612a417588a90932181c1354145914a006c00588ae8287180c39587dd12c504fe2cd8963026b1734460412f80362642090c7d9135e2b740688202823f08fc38a411d9a6e15c2083c5690ade150c2794075869e272c1058075125d04161d48d9a8203057c396871681070cb43bb8b6f0105019e06f851b096627c42b840218de6180200dc0210202019c35081050036047416b864b0d3e21dc2d8868d0826160426684c7006203f427382131aa20a340eb887d0fb62084083860d1cfa289428488750bea07740c282a8820f040408280210036047416b869f0b62192c43b868d0062084c0eb87e10eda041c0908b66823b041401088811076019c35081010db602e44ae887680370084082888100ce0404324888b00361b6c278869f023e16c200dc1050042006c43b888b020213542478021020a220441d81010d1a00c41fb85d1042604741228121093221d42208d58823b04041fb8021020a20ec03386a10c1a2d04713836110ea146428687d70fc21f7c2fa876d139a356429780f98dae3c6a00dc021020a222c20880670bb604bc19280b9091e047443a85f503ba048413e8d5907c20e6c1d180310036214443e85bb01f23c4a00dc1050042019c05c864b091e047443a832503ba048426885db0202) (ReplayFast.packedGroup 6 0x4ec1f1436b84262a446c4407d842601f2164c2c906390186312881b10461f8c41487431326313c0308c0a86d308bc600435f89c6015464d8ad0842307f410b84550422093c22442d785ae05ac34f8ea9098d0d6e0b5896083170b8418e417182e20e8207ac17101e902060b88080814b062c0524191832202921a4c46101490cf628f80a4839f073c052407980f202920c4c189014903b607680a4830f061c05241db83b6029219dc39301490cde1cd80a481cf039c05240ef81de029203fc07f0149059e0b380a483030604052416382c602920b2c16501490cc635e83d486571af42aa40338d9e00ca190c6d300650c76368803286231b54019430f890600ca185c63f00650c261e6803285df0f1c01942eb878a00ca174c64100650b9e1de803285c70f0c01942e18c7a00ca16dc63900650b36366803285930f2c01940d189c60342160c377097100d60488034857f1a1433d426f89aa09ba15cc217077d0abe26b8c6c855b0cbc3b041dd865e0b6a022c375008906b628a81dc81ef06b407b42a98b9e0cf2153c4d50bcd0a7e2708afa853b259c256411786f2045a074c22301d10a3e34d8496811f0e3c04742858cb21252141c04f08e509f600d8ecc84bb0cfc12e401981320062003c68d000d08be00d822e81d7006c075426592b2006c4ab425f8a3a113212bc86d003621a212ac46d00650886449801b112108764a2801b128102ce1b580b306d907a610b8b15139e05ea0eec0d9038e05da01dc03b007a2b5c42741d9872202920c6c31b0bae07da0c1c1410d4e0cbc62f416b88ca00ca0a8c32504cd045e06b8e6082030eac080837e8213017448b8deb136103a617f8317059103866048ae10abd02ae0a8856480a7144c353895901fe38e2011c98d011600cc244849b0cea178431c400780a6003c17f8006801f02ac4c64007800e014c4c680e1122e003c07483531c7a07f41118ddd119e1f5c3ed823d0fc620845f18033031a052c6d388a6801f12340708917000e1a64029898d10da251422387ef073e0d4c0f480a5019638f428d85c10b021aec40d88210fc61ec43ed86051baa2e6c2cc80230cf62a7c6ac8117090e0c5c30b8310800f001c55c8053131a0bfc1a981fd0156003c064c14b1ab102ae17f86df105612dc217400f8d4e33644ac400785fe08841a980cb073e029402980071ab21a9c28d8e3d0d7220843d881dd1319001e1108007001e0e5415282af04aa121c1c5816b0c2e02ac04a405380a608841cf80a50192032c17f8381030600cc0848ac303b2233a105c0271ab1076635086db10da25140dac95d12b1042617f818300660e0436d82450212256208bc2a508e2097c0fd41098a362b6c3d987b1136620843d78b350bf20422064c05304420bfc1a940539572038448b886d128a256417f838103060914176848d06a600cc46787ef03fa1a5407f86db0d420fdc28984df1732391c3c887cf105a17f4305809101ba25ec08880c9036a133c2038b9d00a601240a681bf0502142c16a892681c3076407780a50a36032c0708117070200cc4c68865040b20843d881dd8fb604f65cd8958822f0bfc52d8c8b0786108409e83d881c307644ac820b0f6220843d989b30f6e1ce4005898d061e03fc07780a50a362ae40f480cb10da2514599803314b603841748097022e16043d78df50bf2182c1888d590e2606fc2174117930e095c08b82c08327064c05241d983b2096417f831d1d690766187826305fe0d4c4f78446839b18ec17985b8835724ec4398e3283531e6c46481d483430174644840c831f0e3c6fb40ff9c62006c190407b871e01ea07dc3f5062e2b2416440f9865a0cdc4e540db871e0f7202bc37d06fe0a7c0ae81a88083084c31a80410066036c0d88d5900ae033a06dc489065219c2067c2650eb5015e14985f68083006c405805708c6122404a8527008211b45db8a9c80af202c14686bd0036251432486710ce617e42df805707460f0c1de89171ab2036c067843b0732085c0be8b1517a61b843b486f709f620dc4d982530f39033e00d80cf0a81036e2368a15043a029428480e313a1033e00d85f9128a192410b83d102fa2c545e985e50dc21da437b84fb106e26cc222879c80af202c14686730b7e19c42fc801b0daa11b402b8a9d1b2a244c20189170b02085c4db8b1480af006c405828d0ce219cc15e88930b7e17e435e886d128a19241cc821702fa1b8441c80570ed226cc2cd85811705015e067834f01b60812012c2170a8a2c52008c01b004a1d8c00880cb1c82038c05281d90a3e015c2b7848901f235640b3839315f903e67898397048a099a02bc51f0a0a063c1cb839300ad01362a182e280231eb43b1801b12b20fdc4e58ecb1ab225ec0268893024e138c25980110a360292026c543003613a426581171362245a012c01b12b20fdc436894513820094449804d0a12147c28080a501c603e407d8033029635640e684d109aa25ec26580fd022e2a1c48b40fb8036256401288930d7e104c2e18581110e06ac4bd40f981c6183410b80fb02361da425889b31a4d013600d802511261ee40268d5903c603e42fa80a481f3006c32480e301f214b42a1897b091e38ec26a8ad914ca065207cc56f0ada122426881b1034203fa026c32f00360094449804d1e260d2412280e3014a0e5c6b5404d8036)))) (q (q (q (ReplayFast.packedGroup 6 0xba152c48f09aa0762114c0ff079209920ecc60d07ee149471341938fb226bc34284931bea0bc209ac0ff026a12b20c5c309031506461718b7b1475044e455822902e2044c534416782d60e6a009c01b1372177c00985ad06b500fe0b5803e82ab013c19c82e9070102be171838304f5029619285d705e501e60d182e706760f7203bc1d900f201dc05280af02aa0534275893282cb0464169407780f2064c052816702ca148c20f80770731029e09d811907b210840b18389054a0adc052819101da039c0534399854a029a1c9c119072304ec1c2c3e307ba0bbc210438185ce0dbe19083df061e1082174c2e914750ce6173831c863710fc46482a2851b0a3475a4315815e2c82188c33702760f741f182ef05190c36188830f04510bde2b780090ce10bd657e816301290bce16d86730912096a059c2e301650b4e21f81cf03b6108419c42c783b60252151c3db07ba0c3451d428b83ca345a0cac309032909ee171831c84b70b0c0e141f9874a254c42a88fa83a726342e6895880ef01dc22b844f1e460b4a0e5c32907c1070e16d831c837b0b8c1f0419585460e12023c0470451063e2eb884c83030ea4113410d904e20843b687db179d004e0b580328023085c5b64009821a0174009801b0022115c54e827d0a1200244ac8581031e35643538e7d0301063e173818e8303043402e801b0022115c1ce88ce821b004c00d801108ae2a742f8827d021a17e4284821716da25642e185d1062a233a009c01b002209f408685f90a1219244ac801300ba085c0f4823116da17440ca4011821a0604009801100b90606280801b03020e6c48b418180360cf4280810d0bf214240de897b00660c840c083a300ba038c71988830ed6269c07e89cd1042132c2688016837b1404019848f096a0cf4280810d0cba0604170805d065a2a34268802f03a609ea01fc2e70641004e00981bd0702115c22e831a8027002400d8db7040617e4284801b12b21a84712400988ae072c33381f908ae006c54e81cb08ae0f441c082030a12006c08685d70b7e1924280833d0012004c01f83e7080e08844678959099e03640e1805501fa3b1a101c01b0c9224341104013803619244a2886d0442233c4ac81c307ee01546de400988ae0f441c0825b0396175c0c08457058e0f441458013040600242de42c78396199c22b81f9886e0e620eac01b0c9207e20e5c2c70302115c284801b05e619cc0e5824506520a3422e8b8b066e075416181bb005e134435088cf12b203fc71342f388ae19a42a481b706de11745c542c78302115c19281b70ce62e2c2a48437073d06060c084570be20f42145c2ff0351060617982f705fe0752086c10d0cb6197c0c084570be20b1c1c9828b05ea0f44179ca3b06dd0b1e086865d0cbe17c41c8818108ae006c1d88151057a2a7419e895905e615dc1e882c685e7017400d886d128a0bdc0f1865d036202540dd802f09a235640c4c3f708810436086841300360e4417983b10302115c0c48325057a17e42848a9d12b2017419e80e307421a8451288210f6226b44bd84e916ed0e860a882e7058605c424482c70aed0e4e1e8822285e706240c08457073e28ec1c983d105e611ea1cfc3d106dd06261c8818108ae006c21b818907620e761928399971606de0d1833707c5062622b8181086e04341ce81b70cce19940c4831b873205420c4c18108ae142400d8151057a078c5c5818916be08c4161c2ef05d602520dbc181073a10dc08684570a12006c1928151057a078c33984890a8e06c41cc8171030e053c0db809505d608c64ac805d02f61f74618412382aa05342748122821b0b0c1ce84370302175c1c8845700360c6c33485490912151c4cc83e307c206c41cf843507320ec4118817108a2039c0868094873f38141278095036e36c41d8839997160cda18dc5d714390c562eb8033063a13b40dd89ba858706042eb8457062a060422b83d10636175c1c8801b05860a2c127849914760fcc339833107c60dbc2768547036e04641cc84c9128a21b44ac8d5912f601741fb84d508810b0e1c8818100360b0c111815107610e662658410862b080c18a43918302098c00d805e8303006c467839903020dcc02e81bd837a09660f1833703aa0f8c1c8828c837b115c5c5845d000d06060f1801b0bf2142448b818105c61cf43508489037a00bc4ac84d10d7220843d887db198d06f600d818105c61a841db83c111561424280845f04fa0cac51f8537030e25fc0b841819156078c22b8509057a08a412283290226060418786a10a6e09620c0c1bd0302140c5c5439980360e641cf8c89119e0ddc48b81a908ba0bfa1cfc01b11250e6e17183208733006c22b8b8b11260e5e00d8c89119e006c1bb8917072b0cdc0d4439387a20bb40a483f4872303bc5a9835284b717e400d864904b509ee00d864912f6135c110425b92f6088435082ae83f325144368959119e09ec110401385b6004c0fc8bad0ce600cc280852309d907e616d81f880270b6c0098bad03f30a34177831c802716fc16d81f9063a00cc17382eb0a02096c00985f7073a1404291816b003614244ac8d5912f61a9c78f4315801216d213bc31504ed0e2e1d486ad0ef620a40218eeb0d960a6c14a838a871b0ea43bd88290756010c775857505360e2e3738c9c86f7085c0718f2686e3) (ReplayFast.packedGroup 6 0x1a9c157409f81d61a7c30185bf0bb21a3410a85811b9e03641ba8b1f1211021e03a803b02d6004c296808712f6051c08e86a703be004c296816b061e286c01d811d04c60d9c4bd81a307be0cdc04f805c823b25ec13183671ab2023c08e414782d6004c01d8075010e25ec13183670a5a11ec08ec11d00b9021e18780eb1516068c2a5869f0bb2085406c80871ab2051c1368a08810f180c28d89d080eb00ec0b5801305ce0b0c6ac86a7031201d4145808702cf077c19b805d06ea049c484408792f61a346e7407585ce35640c4860d0d4e0b0c04b83a30076004c1878a1b04c601d40b38195128a21b41b38087066a1dc44d0877d13923c4c1be86b900ba0a6c0db851d044d06561738d59074603ac0f98a85063e24220b3c30f143605ac4bd80eb02ce25420c4c2e71ab21a9c161803b02d6004c0c4828b05fe04646f58dcf01d6180c157418985860b9c6ac83a3007605ac296801304c601d4050815506ce0cd4193415585ce356435382c301d6180c145812d855e0462050c97b121e1a34145895100ba0fdc033811880eb00ec0b584d700a3138c4a8403b82d60c3c0098051007601d40508a8b03c6068c4498221110a0bc410a407580260c3c028803b0c1a05ac17382c3059a356435380af02aa0a2c0968893111621f44428411054e01d2096c1e502590556009816b061e014416180af05ce3564353803b14360554110888502cf0c7c2e6805d03b206da0aac1e50c1a286c133812d825e0c644bd8959091e0fdc179851b066e1a3a057c1e509a204bc057888a80a30b8c0c88a8a807704b40d98603068201741878a1b02d6014401d80a11516078c2a588930d3e16fc2ec80e3110a160458f4051868201741878a1b09321ddc6ac812d0366180c0b582c303ca0a2c0288119015e04f4440883b0312221209ec12f06322514436818912b102be0f284d1025e02ba096c30f14360954324827d04420af416182cd033102be26a88848143222c0f18a8a80a30d0402e8263111625ec49a885d00a20e4a01dc1a302320f7a011c3550076203c1388275074e008a043c3a305ce3a2c581403f85fe02ca011c0a10111004e009803f119e146c04380af01b2008c107860d11762562011c013007e233c04380af024a146c17f812d1ab204f42fc86031c7a09140ea802308de0b0c1358a3b07bd04f635380d9024a146c35c88210f621f6c09e898d027f25641018cc6825b0bfc173819514760dba057c51b0682224c107860d03c603fc0578d590d4e1ae406dc8210fb6168c1fb8958815f0b9c06d40878a36233c02e8a8f0baa038c057894f010d02be30680ff03cd021e44981e3131a091404381bd122d021e21e80798ed61da44e689b3045100fe346801300ba00fc3068217003604d40f3403f8026017400d803f00f222f442188b9102e146c07182e302ce0a8c463804f1ab20cbc3538e1500a20abc5da407980ba006c109807906f203641a7876b139a175448a81670a3632d44bc40798036011e2ea8078807f017400d832d008e22f442188170a36038c028887706ea09344e888c7007e3562028c0e30a36006c2568141029626e46ac85bf0d4e385451282090436206c41087e30f621f6c5cd8605115a0afc740404780ba006c023829d06e60d5421e8763138200ec3b489b3042605042e786031bba2db476185fb088a05542878d590f3a2b2c63e871705fa01444fb404780ba006c0238079802a0882023c5d500b9004e0098047067e0cdc0598a84808f004c137805d015e233c48b8047129e224a023c8cf00f23564171860d0282256407f83f7010e36244c687d7061a011c3f182b6815f017413780af025a049c460412d80ba02bc137812386f2006c10b8ab70ed226cc03ec60d042e0a7403e8687027d02be02e801304de04b4091801b10ee02bc45c412d8036088405789148247006c03c8d59010e221448480af815e26e2043c6a7065e0c04306821702820fdc59f87d70fc21f7c3ed81830eda1d744e6882102fe042c35c80e5093e1294286891113d6021c36b401384de068c1aa8013066e1a34467812311260ddc306820f10da25144ac80ff00aa0fdc09684e30582168c13c87df05f20c043ca83df131a108c1d182e705b611bc6ac82f703e605ac4bd4123866e068c0778353036e0f741168b53062a048a009c26f00ba0cb400988cf06e61834174c95901fe0d6a009c05d00260dd400d832d04de01f6306821713be1da44d987ab026a0a7410b89df0ed226cc3068011088a094c1b086fb01be049c286840111821b941068d390eb1004e137860d00ba006c0d1813507020c640098079137235642ef86a70c1a006c10b807d108612b446388ad1e1213541528cd9063e039406a850d0a320a3e4b682e880fb1834196814106e62dac03e836b0ec61424286851907ee100424e84a30f722a7c2b6885712a20a3c4b64381865a21dc442837306b70fdc1b5426f834604641c2402f8b9e25ec26b886d024a2564279805507ee09bc3dd8791100a108c296802e813f050406f8c1f013d092630189a50492209a1acc16510f90d06346800711250a3e296828e86130b6c2eb867285e7328435c41e183c22862178c2171119076628d8b410d020762153c2a706b2295a174c3f7091e050458f8d0d0b320d04358880685a703bc1a942b78c3e314c16d402f88de)) (q (ReplayFast.packedGroup 6 0x6c01b803300ea0de402340758b9e181c10b810d1e2900de00d8125008d005600d80148023009c002826300ba00441e9805d000a009c0088e4b002e049402382db013e0b240b840118026145c30680ff002100ce110837906d1009e002826300ba085c0098027003604f409a8d590066181c180822f0d4e024c66d8a37160e0fac2c2801d08ee11f423a885700de0354375403380ea0992013c167000a014c0094005804a01740028017004e08cc2ec869f0c0e134410b8036804f0d9c1968026800b0014012c8cf0036090c009400580ba004c0128233027a35640028acf0271001600b85d9002604ec5ca891b049600141f08321151609fc0dc814d01da039c0058642800b000c17782c31436018c1f8800501da3c02012c05d042e004c02f83670c1a009404a889307621d8c4e0808f0d05009609d860d042e004c28980331ab20b9c19d802501560f6435d82f91436209c0b1875d1b820e22019c01318a2032c01984ad0167002c4ac4033802e004c2eb82db064a0c2470e866f07c2122c22e82ef19e2238401984c10aa1023e00b80130dbe26342eb82db064a387433783d1031e283c0e1402780260dec4ac40178026009c00b8103011e091c05983051e2902ce0098027002e040c0478247066e02cc70d812d06ee3392096c8930442181c1178d49027a1f6c6ac88211349023e2568225011e04b40a3868d038e17043038581128a21b41b386df1e2a145c35383351036209c4118e070fc61ce43a182070432264c06683ed03f21b9c3c581590e2d051e3468892825b089419b81470646286c16181cf07b9040e00b802700261924110860d02d635243eb87e10ea604b40818d5905ce15e402889c5063904b64e085c5041e192412b821d066e02cc028869906ee08f4598820d1cba2bbc17c812d1ab207fc374815482d7005c112816b011f3564173808e82d7005c1128325028e009c32482210c1a1a9c324802104c9055619a895303e1051e19b80eb87b60f8c0ed82c2804b0c940964017804e004c02e80170b8a00940a380eb02a9051e13183d30a2e10c2012c5c5004a051c0aa4167827a35620aac01b11220de4117817c804b171413183d30c1a05f472c86df065e26346ac833b025a062c19482f4802f01740138013004a005c0758232802f017410b80171125009602e80250466051e3038a090fb6208409e8d59045e269209ec2e706760ce419083dd07b606bc15d4131910a24241ba8b14804b01741b3895900be0ec4012409580ba0d9c02f8094802f0d9c02f83b10c1a2c543b589a7139a208400b412d85ce0cec0c583df064206bc16340179c8213842898016823b01741b38095876239044ea402780260254013868d12b235243ed880102f2263408e8310814b0cdc16940278026025401384ad0143002c3468958804f1924188802704ca145c6ac860d0d4e3acc35c409f81420f6c59483dc812b004c02e812d013e171402e826500ea2634052860d0276025428b8e4b002101d628983f709be18341178074814b26340528c30825b01740968a090fb62084303821f002504be0058908825b099411c8233095a0d9c02e8013065a0c941bd8371067618346188d590fb61a9c41085130d7104760138d590207145c2ad40a185de0a341614095812a028445540eb94121f6c4108f14815f0254170827a812b0b8c14081cb16c60252052c7e10eda2dac48b82e30c8e0f8204bc0fd012d02860c58170813f181c6ef8a08812f08d41b2408781da039c3f74075980e1aea028c9170036245201dc61f05b60aa4123402181b2146c27183f70455004e009803b0641004e009803b07460b9c17782c3143601d404b8d5904c6014402f836710da25141458087013e0bfc30683350d4e036428d80210d721ec440d8827104a1dec790873906fa0dfc0e0829705360a5447d82270e2e05cc1fe86e70966086409886ee813f356419a86a7128a01746f58171028201143b189a713821dec410835d06fa2894085809e810f06dc02e8deb010d027e0f782dd0bfa015a043c09712b2050409283350d4e21b44a28e4109c60fdc63787e70d920ccc3b1876b134e040c3b8877b139a20841ae837d050e042c16e871a80eb0b9c6ac86a70586079400982ef1436098c01d805100be224c133895900ea25ec057848f07ee021c09e851b00ba0bcc30682fe810f25641fb848f04c60d9c34d82e71ab20cd435382ef143621b408c81b70c1a017417982170a1a146454d80a50366074c18f8f0919b2039406a828e80eb004c01d8051058625641738d590d4e0bac274826903c215ac06581b31c7a142435c88210f621f6c5cd405187360c841d182e70586356414586a700a201d434682d701d6180c6e78167025901d616b80750d4e079420880eb0c0602bc445888510fa123c15383f7066a1a342ec82f300ba14246f385b50ade1dfc185848506fe141c2a7407583ca0c64097405185ce0b0c145808700a21a340b8405180ea0b0c16b815500a20282043c07505860a2c1778a1b05ae04640db819500ba049c4a8407585ce3564161828b03ca0bbc50d82d7015e01d410a813d01c6222c4428ad910f901d60758119036e01740ee85d913720c7c442403b80260c3c50d803b032206f201dc03b00260c3c50d816b00ea021c1ed83e10346152c04f897b1bd611ec1c7860d1ab2) (ReplayFast.packedGroup 6 0x296441287d310421ec44138739103620a44118517002a08840e386a10c1a095c10e84e101b204ac01081ad053e142c70f8091001a1444342806d00d612044ba87a90f4e1ba437e82070532047a008c011000a006c01240118026001419b86db0d42183400d8239114e20843ed802315863a1c1a981fd0021008e00d8196802b004c123801b002a009c1b34015802a004c12b821d0046001436d85170d421adc41087db0c1a03fc10785a304a62c8c413875d17ea206c3bd83fd0302082a011c01b0026001411c80150db6145c35086b71036008c5618ab90d2a20843d8860d04ae087413284df017e0fdc17980d303fa08643448353071a10e2011c60d000a1b6c00d8b5b12b10056009833701de0d4c0fe80050db61a8400d80108027001402e80130c1a1a840118233002a088401d811680470014350860d0026008c13180370442068401dc9a71042289201bc005131a01740098023006e1a8401d801900a100ee4558113076e05c201bc5170c1a085c0718cef12b1008e00286a1002601741b38019865a18340718a25139e338a00bc1050009004e02e860d0026098c10b8257000a008c00d80370076005c0918221003226e41328135067623dc1fb8d5912f2362419782a509aa123c3eb87df0a1a14640f68f1b139a1b5a00bc03700361834131805101060dcc5b580170ed226cc4dc807d044100ee011805d002600dc00d82630246088418c81f4806f001404282648047017400286a10c1a004c12b898d0046014401381a30f360cec6ac826501fe0fdc6c487d70fc21f6c3b6882102fe042c35c80d501ca127c286896d1e35009e0028025810a2562011c60d06e60cb41744019800a04ec1ee83e3016e1cf200bc5bf06d60fdc1324013800a004c0d184ad00ba1a84306823306ce0cb411c832500be095c10e801707620f8c1f0833b0746356400c8265004600943eb87e10fb61dec3b68821152e3bac671810b0d720a6c06a80e50a1a25ca012c005034609941fb832507c60cec6ac83e107461a84306832d042e050412b821d0b42160c2c2802501aa0394374872f004e206c08586b90a1a1e7a013c77b07160dfc0cf8bec804b085c1fb860d0b420d842eb8e15023608042848ecb09a225ec2b6814f145613140e6402387ee017410b8141000a160411885c31536127c09b401983460c941f183b100ba032c0c3808719c61dac3b48265139a26cc6188ecb0bae092c4bd884d09d2013447a8a9c802f0014192821d03d2143428c80171ab20cec5298221024e256200bc217065a0d1c3b189c1000a0ea454380cf19f60a6c060819d02be1ccc3d2401380ba08cc10b80050db61a84008c0bf12b10016009800501420042002c0230032005c00880050d1a00fc02883770026297c4ac4023800a00443468023131900660028011006e089200bc0050682004602e8011000a004c00b801906f21e3400880170026001400c8213079e099200cc0d7038e145c01286031c4637fc413876d0e7201140ba815712120b8c42b8019004e356200cc5170c0637fc413876d008a0d9c06b81c70e7228a40ba881b02821a9c0c1852f019a07040ae821b041200ec28b86031bfe208c3a188270e02206c3f18e230dbe071c371870f00b622b434f836d09a203f440e80190265016e2c086271b1a026c183403b8dbe180c2ca8cb8804b049411984ad00be097406b81c70a2e08cc10e825700a204243b589a70dfe20840ba8157004a35641738027809e0e1a012c0d7038e28a428b8175065a1a9c4e8815d04be17f43ce8707021e13845978ced0132016a00bc0050232005c1ee81cf08420f6a00bc119002d008e08c824501d500460128005002601740088893044208bc2ea822102ca04f443e8d5906e60ab2008c05d0022175402e8011002a263402e8011004602bc7254023931a02bc48b805d000a263412280231ab20b9c02783da8047263407f8005087a269c41087690df61d8c3bd89c10026145c1968945042605043538acb0d7217f43058023047a08dc0138056804b00ec02e8013004a014e09c8220804b00140648013000a014c012405996fa0b442cc405380a612b418b80e30dbe180c04981fd0006002c484821f10421f6c3d888270e72206c0c187e313821a9c699855f0412086c19781410a2e01640df81d11dee018c302895910ae1a7c4568a7f057e05ba031c5bf0b82084202cc3e107460b0c0318289012e054a029c6490036087412b810f12b100ee0028119072203ac18b8876806f088c18b82ff08f60f8c17382c3050a02a405680e90be603ea019c119062e0dc200bc2ef084203aa008c393000b004401983010b9e181c107801700261b7c00285171e2a2afc59189c70b92206c41388210e9a1ffc23b847d08ea27343bd875d0fb60aa415882b31d86258c2fd8c6905be01b433f86850c661fd43f987fb0e121d543ce87830542057460d837f09fe0164299827904e60d5c1da40058066004c36f80110602173c303820f000a005c28981850ffe251c1f682a9007611d419c8d590d4e0d0c0a18e03104e20842c1875d0fb60ac41b1829500de18cc3c3870e8067001412380170026004416d83391ab2006c02940278746070a008c011095a001434680b3002500460028225002e0b6c2eb83250ce6096c05a80b107c60d4414840058026017400280270022))) (q (q (ReplayFast.packedGroup 6 0x17e430185fd0c1638f40d489170d2a009c39287350e9600a43bf877315962a1c49d801900e608dc101804b18e62412014c00d0d1a0d044a2800505fe06a448b80270f5a146c06c87d7048a010c14982cb03fa08a2013c335000a0ea434a86ad001a27043bd8acb127608dc02b40238a36008c02e80e3139627443b186030bfa182c3bd8183046600741b34023800a1ab4006868d0682089400f80218042256200fc00d0bf2007a00ec32f000a1ab400683a90356010c16e801c803f088c18b82ff08f60a141f1401d83de015a00cc1c10112071476040158a5e056c15c4013800a01144e78864800701fc54e4001800a000c35086db000208e411288bd108621dc301805d114e138406380df0282206c41388230d0632e423588290e021d0c10d82090b2a0ff4248849302d201c44b9893707660b64625400180060004346823300ba0504301868d000a1b6c35080b9114e138406380df1036209c41088230d0632e423588290e021f6c3a1859507ca0ff42488493007205a40388d41130606943614001816621b400289450006224c1b3812912f6138434a8513001a0c5c36d86a1095a00042eb801300ba0bb456183ff1d0e00a40e380f5018a13d40a484cb00ca265a009c4ad0006224c1b3886d128a390412e801507ee004a00ac5130006224c2708367065a33b400286db001a21b44a280bd0d421e04720833f0d2a017c65c84530bfa182c3d687b70eda069c08e82090b22318c00a40138a2613841968ced000a1a5436d86a1002608242cb8593114e368440d882710421dc439387cf105a0ad40d387b1014603cc37381c90df22534541401389c2001434a85130db61a84341844b0bfa163c3b8882d00260ebc541400190da00144a2800311260d9c094897b00be00342c08959082613d4000805d1a7a0bb2000c3f7000a0d9c34a85130006224c02f886d128a1b6c350833f1c820cb456d8cb90f5a1edc2fe860b056a27ac3b6849100020472009c51309c20cb467680050d2a1b6c35083fd002208242cb88a7103627ac15a82e48023138428986db0d421d9422587270f9e20b40b4870c8007000c12082388007000c0088233002604bc006800700ba0cb42ec8603062e001436d86a10a26002c453881b104e208441288290eda1ec43e9801901c63024070834d12a208440e88115099614b40dd857302da0f6200cc00d062e17640fb800700ba05040028119027610a406e83a30abe254436286c30a5a187c2638b8113320fba009c011046617042c086030006003400286db0d42144c00588a70c3a00f403089088023001436d86a1001a001c02e814110da0d9c289832d0022256426f800b07ee12b40c685d7082a1fdc3f58cc3187e25ec40d88210f221f3c41684930ef61ec40488ae115b6046409d80cb08520e8c5a486c30a5a187c4cc87ef0222053467884cf009206c42038d59083a11e40804011801a001c02e8367065a144c4368945000a1b6c35081410b02256426f83f716b61fdc4fa8cc30bfa182c41084930fb600040eb400d8026085400280190022003436c86a10b9e0c0410786071dc61a1c1f585851542380c6608e4d069a2084221809d003a1f6c2be885708fe0354614401980261a3400680050db21a8400885cf0602083c303805d02823b8c34383eb0b0616145508e0319822afc6708e4d069a209c4108443013a11dc3e7882d0c521d743ed885717fa0ac41b0801f0542144c3aa84a700690046008868d002500460098005001a181c02e86a10db22a84413876d0022085c70380190046009646088511211006610b8e0706aa008c45689b90261004602e800d000a1b6435080130c92090c00880231212000c05c80c706d10046006805d000a1b6435080110046003430380050db22a84413876d065a338c06580130d42085c70385d910421f6c3d588230e86206c414814110ae144c4428415003203540728dd70abe04ec4a8858514561b9c16a824f12d616dc181847d0ca9004e4ac800d000a1a8436c8013041e3362009c00d12b2001435086d900460174005864903a621b44a28607119e0d9c0138b410a360c4c26a8aa119b2004c449897b103620840fe81e3004a1dec3d887db04962e6c0fd80cb05260d4c0218438804f00344ac80050d421b64011805d07ee19240e98607066e009c44984e3195620846ad40278046017476480a48047085c66c4013800a1a54350800d0db21cac40d88290b02381c3da8c0b056a081c10c830301750046006800500ba031c1968c2a801b00441328023000a1a8430680210026003400286a1004609940928203006e0fdc12b821d003618341ca81a3004e0e5c0288225041e03fc02a85a3058224fc4a187d70fc21f7c10682fb0f721c043ca8423173a11bc01d84b5100a13cc128403b881e1c7c3c4887f06bd00de12b821d0c1a170c3d78b410fae1f841ca802713821c043a9805101a20892013c325036d008e00d8893001a004c01182590036089407f820f000a183428d80db02f5008e00682650026054419b801b03c60014350860d07ee146c0bd88210fb61ebc561802512f613540114025957213a40a780f102221fba011c48f05e5005637689730e6205840614011848e004a006c013048e0054008800d0a2e001436d8a5910421f6c3d8801b0c1a04fa006c01b06ce001434a86db0022) (ReplayFast.packedGroup 5 0xc006826306ee322448b82ff0635001e006800700ba21b44a280050d4200641b388cf00be0cb401480e30a36005c6ac8015095a25641fb844109a213544bd80090b02170c5be84690922124c104821b005617f4406402b9d662892004c00d000a078c004831700560f82004c009009a09f2015c5d704ee39a41984015800a0ea419681410db2180c432878b1036209c3bd88290eda010c1d583b30029005e00680168053003400c8033119d0066006800700ba078c0018a8f1c9610646ac816501c6146c2ea80790a5d000e0068019000e017400280030296356419786ad005208cc36c86031ab61e0440d8827006605944e0877b1052060c3b6884301f222e2014c00d00060064011c00700ba0c6400d81e3024a098c0238119003b0f8c15180f70841000e00680190006005e0f1828280070034011800302ca245a001c00d000a008c08c8019000e356400e8a8f00ba0cbc356894503c60ea43ad80cf002e1d8c3b489a7052627043bd89b310422a1c0158865131a09141ef80290d7217e42f48041059e13dc00140299ab2003400c800700ba001400e8a8f0eb6269c4108769136600ac3b189c1150e1dec1d48023065e1ab44a2850d0bd20ba2011c00d0032001c6ac801d151e0174071819b0ed61da44e689b30a361754114401d928a003400c800700ba0d9c467803301c638cc28d876313a21dec2fe860b0039006600680190046068c1414023801a001400c81190346008c00981650d1a00c400d8d590eee00a44ec89a71042219414e822080531a340188005046621dc11f8248804f001435086d90c061acc41388210eda1f6c786834a8047008c48b8019001a046418d40238032068c00682831ab2009c006802904fa002401180190346080c083846f005d009e4498005131a009c36c824900b900a600c81a3001a046412283df0046098c1aa8203005e11bc3388675005217841a4833d055500a600281070ade00a40dd832a805f224c4ac805507ee03fc131886d128a075421185190f321e4438081208053001400682450ade09ac2738330804f091c19a800500461a8436c8beb1402173c131869510da25144498019034625642f1802f07ee138c25a82c50a1a009c0f58c7d0ee226bc3ec819312e1009e00286d914020d143c74023803200860d1800d0232233c009c31707c5003e28d80050d420034467889301b2004c02e807b003e003c25682050d65004e4498013095a080c4ac83f700cd00660068019009e12641518659050500666ac8023003201742ea82211ace099200ccd59000a1ab4006868d06820084006834101b21a344368945000a0bfc6ac851b0046)) (q (ReplayFast.packedGroup 4 0x25e43ce89750ace06fc0078051076e10b2007c94d0476203a005c00100121a34018801b0006011c02980090d1a00c4000813b001e0dcc009800500120004006868d0062084c00d80030a261b6c20c8d5914aa1054413876d0a5e032c005897909d628fa005c001001a002434680310426001420c8d5900061b6c2898a55104e1db429780cb082a002c2af89bd029d004e001812f00a1003e002800902760004006868d0062084c00185130db609846ac80a7083206c403b80cb004e020c3b340098006001435086db128a000443681b4800f000c00286db0d42182c62240018002000e004800d000e1a34018800500061a8400782330db2180c00980e30a36289440d88210f621f6c5cd888506ea2424783802480271a3408c81a302ca004c6e18876801f002400680070d1a00c400d800306e60de4023835880130034003868d006200140a58d59065e1ab44dc85bf02820024119860310ca206c41087e303061ec43ed800f01c6146c0f38b9b041222b42c08d4300b1003e003800d0632078c08c8033003900260068023000f001c0018005001a1a840048367119e017c18b83b105fe007c176822301960054007851b1ab21ae440d88270ef61ce4021829301d20b2c034845b005a05dc04081bf011a022c19883d8802b0084004c0071126) (q (ReplayFast.packedGroup 1 0x1b6c28980010012006c34680310282084c005814509c2119c06f83791ace1d943418d590896087412b80070bfa013c3b887cf105a004436085350a62) (ReplayFast.packedGroup 0 0x14001800d0d42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2264376 : (runProg 6 (evenMask 217) (s2264376,get4 s2264376 0) p2264376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h30 h32 h42 h50 h60 h62 h92 h96 h100 h122 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2264376 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3828,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z866,(R u50 (R u42 Z1732 42) 50),(R u62 Z2762 62)⟩,⟨⟨(R Z295 u69 69),Z3946,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1003,Z2034,(R u57 Z2924 57)⟩,⟨⟨Z497,(R Z4031 u60 60),Z497,Z497⟩,Z1195,(R u101 Z2304 101),Z3339⟩,⟨⟨Z688,Z4149,Z688,Z688⟩,Z1487,(R u57 (R u50 Z2490 50) 57),Z3610⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3876,(R u1 Z43 1),(R u1 Z43 1)⟩,Z895,Z1843,Z2807⟩,⟨⟨(R u7 Z340 7),Z3966,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1049 u5 5),(R u42 Z2126 42),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z541,Z4054,Z541,Z541⟩,Z1224,Z2370,Z3401⟩,⟨(R u7 Z722 7),(R Z1551 u126 126),(R (R u50 Z2566 50) u58 58),Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3898,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z932,(R u37 Z1908 37),Z2850⟩,⟨⟨(R u1 Z398 1),(R Z3987 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1119,Z2203,Z3232⟩,⟨⟨Z576,Z4095,Z576,Z576⟩,Z1291,Z2406,Z3483⟩,⟨Z759,(R u96 Z1585 96),(R u50 Z2648 50),Z3722⟩⟩,⟨⟨⟨Z181,Z3925,Z181,Z181⟩,Z969,(R u37 (R u7 Z1971 7) 37),Z2892⟩,⟨⟨(R u42 Z458 42),Z4010,(R u42 Z458 42),(R u42 Z458 42)⟩,(R u7 Z1146 7),(R u42 Z2236 42),(R (R Z3289 u32 32) u60 60)⟩,⟨⟨(R Z623 u5 5),Z4118,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1365,Z2457,Z3550⟩,⟨Z802,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R Z2697 u100 100) u114 114),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u50 Z873 50),Z1773,(R u62 Z2768 62)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3950,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1017 u92 92),Z2057,(R u57 Z2928 57)⟩,⟨⟨Z509,(R Z4038 u100 100),Z509,Z509⟩,(R Z1206 u32 32),Z2329,Z3353⟩,⟨⟨Z698,(R Z4159 u60 60),Z698,Z698⟩,(R Z1497 u125 125),(R u57 Z2503 57),Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,Z907,(R u101 Z1890 101),Z2815⟩,⟨⟨(R u71 Z362 71),Z3972,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1058,(R u42 Z2135 42),(R u57 Z3116 57)⟩,⟨⟨Z549,Z4060,Z549,Z549⟩,(R u96 Z1228 96),(R (R Z2380 u106 106) u126 126),Z3437⟩,⟨(R u71 Z733 71),Z1566,Z2616,Z3691⟩⟩,⟨⟨⟨Z141,Z3902,Z141,Z141⟩,Z945,(R u37 Z1912 37),Z2859⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3992,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1123,(R Z2218 u105 105),Z3236⟩,⟨⟨Z583,Z4101,Z583,Z583⟩,(R (R Z1311 u30 30) u58 58),Z2415,Z3505⟩,⟨Z776,Z1590,Z2654,Z3756⟩⟩,⟨⟨⟨Z247,Z3931,Z247,Z247⟩,Z974,(R u101 (R u71 Z1997 71) 101),Z2901⟩,⟨⟨Z469,Z4016,Z469,Z469⟩,(R u71 Z1163 71),Z2256,Z3321⟩,⟨⟨Z637,Z4124,Z637,Z637⟩,(R (R Z1388 u89 89) u92 92),Z2462,Z3568⟩,⟨Z811,(R u37 (R u1 Z1677 1) 37),(R u37 Z2710 37),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3841,(R u65 Z32 65),(R u65 Z32 65)⟩,Z878,(R Z1813 u100 100),(R u62 Z2773 62)⟩,⟨⟨(R u71 Z330 71),Z3956,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1022 u92 92),(R u57 (R u42 Z2070 42) 57),(R u57 Z3010 57)⟩,⟨⟨Z523,Z4043,Z523,Z523⟩,(R u96 Z1213 96),(R u42 Z2340 42),Z3373⟩,⟨⟨Z702,(R Z4166 u60 60),Z702,Z702⟩,(R u96 Z1528 96),(R u50 Z2548 50),Z3653⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3884,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z915 u114 114),(R u101 Z1896 101),Z2830⟩,⟨⟨(R u71 Z367 71),(R Z3977 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1098 u30 30),(R (R u42 Z2142 42) u58 58),(R u62 Z3161 62)⟩,⟨⟨Z564,(R Z4079 u100 100),Z564,Z564⟩,(R u57 Z1244 57),Z2385,Z3446⟩,⟨(R u71 Z742 71),Z1572,Z2630,Z3710⟩⟩,⟨⟨⟨Z158,Z3906,Z158,Z158⟩,Z952,(R u101 Z1934 101),Z2881⟩,⟨⟨(R u42 Z444 42),Z3998,(R u42 Z444 42),(R u42 Z444 42)⟩,Z1127,Z2223,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z596 u92 92),(R Z4106 u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,(R u122 Z1332 122),Z2430,Z3514⟩,⟨(R u96 Z790 96),Z1597,(R u50 Z2663 50),Z3760⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3937,(R Z270 u5 5),(R Z270 u5 5)⟩,Z992,Z2022,(R Z2909 u128 128)⟩,⟨⟨Z480,Z4021,Z480,Z480⟩,(R u71 Z1171 71),(R (R Z2271 u100 100) u106 106),Z3327⟩,⟨⟨Z652,Z4130,Z652,Z652⟩,(R (R Z1392 u92 92) u123 123),Z2472,Z3574⟩,⟨(R u1 Z827 1),Z1712,(R u101 Z2729 101),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u50 Z883 50),Z1831,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R u7 Z335 7),Z3961,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1030,(R u42 Z2119 42),(R u57 Z3014 57)⟩,⟨⟨Z531,Z4049,Z531,Z531⟩,Z1220,(R u62 (R u42 Z2346 42) 62),Z3385⟩,⟨(R u7 Z713 7),(R u96 Z1537 96),(R (R u50 Z2562 50) u58 58),Z3660⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3889,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z921,(R u101 (R Z1904 u69 69) 101),Z2837⟩,⟨⟨Z386,Z3982,Z386,Z386⟩,Z1106,Z2193,(R u62 (R (R Z3183 u30 30) u58 58) 62)⟩,⟨⟨Z571,Z4089,Z571,Z571⟩,(R u57 Z1251 57),Z2392,Z3458⟩,⟨(R u71 Z749 71),(R u96 Z1581 96),(R Z2643 u113 113),Z3716⟩⟩,⟨⟨⟨Z163,(R Z3916 u100 100),Z163,Z163⟩,Z961,(R u101 Z1940 101),Z2885⟩,⟨⟨(R u42 Z453 42),Z4003,(R u42 Z453 42),(R u42 Z453 42)⟩,(R u7 Z1137 7),Z2228,(R u62 Z3266 62)⟩,⟨⟨Z602,(R (R Z4111 u60 60) u100 100),Z602,Z602⟩,Z1349,Z2437,Z3530⟩,⟨(R u96 Z796 96),(R u96 (R Z1653 u92 92) 96),Z2682,Z3776⟩⟩,⟨⟨⟨Z287,Z3941,Z287,Z287⟩,Z996,Z2029,(R u57 Z2920 57)⟩,⟨⟨(R Z491 u106 106),Z4026,(R Z491 u106 106),(R Z491 u106 106)⟩,Z1182,(R u37 Z2278 37),Z3334⟩,⟨⟨Z679,Z4143,Z679,Z679⟩,Z1408,(R Z2484 u128 128),Z3579⟩,⟨(R u65 Z849 65),(R u42 Z1727 42),Z2753,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u50 Z868 50),(R (R (R Z1759 u100 100) u106 106) u114 114),(R u62 (R u50 Z2764 50) 62)⟩,⟨⟨(R Z296 u69 69),Z3947,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1006,Z2051,(R u57 Z2925 57)⟩,⟨⟨Z499,Z4033,Z499,Z499⟩,Z1198,(R u101 Z2311 101),Z3341⟩,⟨⟨Z691,(R Z4150 u60 60),Z691,Z691⟩,(R Z1494 u89 89),(R u57 (R u50 Z2493 50) 57),Z3612⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3877,(R u1 Z45 1),(R u1 Z45 1)⟩,Z901,Z1844,Z2808⟩,⟨⟨(R u7 Z341 7),Z3967,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1051,(R u42 Z2128 42),(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨Z545,Z4055,Z545,Z545⟩,(R u96 Z1225 96),(R (R Z2376 u106 106) u126 126),Z3430⟩,⟨(R u7 Z723 7),Z1553,(R (R u50 Z2567 50) u58 58),Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3899,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z935,(R u37 Z1909 37),Z2855⟩,⟨⟨Z410,Z3988,Z410,Z410⟩,Z1120,Z2205,Z3233⟩,⟨⟨Z577,Z4096,Z577,Z577⟩,Z1296,Z2409,Z3486⟩,⟨Z765,(R u96 Z1586 96),(R u50 Z2650 50),Z3724⟩⟩,⟨⟨⟨Z184,Z3926,Z184,Z184⟩,Z970,(R u37 (R u7 Z1973 7) 37),Z2895⟩,⟨⟨(R u42 Z459 42),Z4012,(R u42 Z459 42),(R u42 Z459 42)⟩,(R u7 Z1148 7),(R u42 Z2238 42),Z3317⟩,⟨⟨Z628,Z4119,Z628,Z628⟩,Z1366,Z2458,Z3563⟩,⟨(R u96 Z803 96),(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R Z2699 u100 100) u114 114),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,Z875,Z1787,(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨(R u71 Z320 71),Z3952,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1018 u92 92),(R Z2059 u100 100),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z515,Z4039,Z515,Z515⟩,Z1209,(R u42 Z2330 42),Z3357⟩,⟨⟨Z699,Z4161,Z699,Z699⟩,(R (R Z1498 u89 89) u125 125),(R u50 Z2542 50),Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z912 u114 114),(R u101 Z1891 101),Z2817⟩,⟨⟨(R u71 Z363 71),Z3973,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1072 u69 69),(R (R u42 Z2138 42) u58 58),(R u57 Z3117 57)⟩,⟨⟨Z552,Z4061,Z552,Z552⟩,Z1231,(R (R Z2381 u106 106) u126 126),Z3439⟩,⟨(R u71 Z736 71),Z1568,Z2618,Z3696⟩⟩,⟨⟨⟨Z155,Z3903,Z155,Z155⟩,Z947,(R u37 Z1913 37),Z2862⟩,⟨⟨Z440,Z3994,Z440,Z440⟩,Z1124,(R (R Z2219 u105 105) u123 123),Z3237⟩,⟨⟨Z590,Z4102,Z590,Z590⟩,(R Z1312 u58 58),Z2418,Z3508⟩,⟨(R Z782 u32 32),Z1592,Z2657,Z3757⟩⟩,⟨⟨⟨Z261,Z3932,Z261,Z261⟩,Z979,(R u101 (R u71 Z1999 71) 101),Z2904⟩,⟨⟨Z472,Z4017,Z472,Z472⟩,(R u71 Z1165 71),Z2259,Z3322⟩,⟨⟨Z641,Z4125,Z641,Z641⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2463,Z3569⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1678 1) 37),(R u37 Z2716 37),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u50 Z879 50),(R Z1814 u100 100),Z2783⟩,⟨⟨(R u71 Z331 71),(R Z3957 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1023,(R u57 (R u42 Z2074 42) 57),(R u57 Z3011 57)⟩,⟨⟨Z525,Z4045,Z525,Z525⟩,Z1215,(R u62 (R u42 Z2341 42) 62),Z3375⟩,⟨Z704,(R u96 Z1529 96),(R u50 Z2551 50),Z3654⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z916 u114 114),(R u101 Z1898 101),Z2832⟩,⟨⟨(R u71 Z368 71),Z3979,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1102 u30 30),(R (R u42 Z2143 42) u58 58),(R u62 (R Z3179 u58 58) 62)⟩,⟨⟨Z568,(R Z4080 u100 100),Z568,Z568⟩,(R u57 Z1245 57),Z2386,Z3449⟩,⟨(R u71 Z745 71),(R Z1574 u32 32),Z2639,Z3712⟩⟩,⟨⟨⟨Z160,Z3907,Z160,Z160⟩,Z954,(R u101 Z1935 101),Z2882⟩,⟨⟨(R u42 Z447 42),Z3999,(R u42 Z447 42),(R u42 Z447 42)⟩,Z1128,(R u42 Z2224 42),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z597 u92 92),(R Z4107 u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1335 u89 89) u92 92),Z2432,Z3515⟩,⟨Z791,Z1598,Z2666,Z3762⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3938,(R Z271 u5 5),(R Z271 u5 5)⟩,Z993,Z2023,(R Z2910 u128 128)⟩,⟨⟨Z483,(R Z4022 u100 100),Z483,Z483⟩,(R u71 Z1172 71),(R (R Z2273 u100 100) u106 106),Z3328⟩,⟨⟨Z654,Z4131,Z654,Z654⟩,Z1396,Z2476,Z3575⟩,⟨(R u1 Z830 1),(R u42 Z1723 42),(R u101 Z2736 101),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3873,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u50 Z884 50),Z1839,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u7 Z337 7),Z3962,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1032,(R u42 Z2121 42),(R u57 Z3015 57)⟩,⟨⟨Z535,Z4051,Z535,Z535⟩,Z1221,(R u62 (R u42 Z2348 42) 62),Z3386⟩,⟨(R u7 Z714 7),(R u96 Z1538 96),(R (R u50 Z2563 50) u58 58),Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3895,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z922,Z1905,Z2839⟩,⟨⟨Z387,Z3983,Z387,Z387⟩,Z1107,Z2194,(R u62 (R (R Z3184 u30 30) u58 58) 62)⟩,⟨⟨Z572,Z4090,Z572,Z572⟩,(R u57 Z1253 57),Z2394,Z3467⟩,⟨(R u71 Z751 71),(R u96 Z1582 96),(R (R Z2644 u113 113) u123 123),Z3718⟩⟩,⟨⟨⟨Z164,Z3919,Z164,Z164⟩,Z964,(R u101 Z1941 101),Z2886⟩,⟨⟨Z454,(R Z4005 u100 100),Z454,Z454⟩,(R u7 Z1139 7),Z2230,(R u62 Z3267 62)⟩,⟨⟨Z605,(R Z4113 u100 100),Z605,Z605⟩,Z1362,Z2439,Z3531⟩,⟨(R u96 Z798 96),(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2691,Z3778⟩⟩,⟨⟨⟨Z289,Z3942,Z289,Z289⟩,Z999,Z2030,(R u57 Z2921 57)⟩,⟨⟨(R Z492 u106 106),Z4027,(R Z492 u106 106),(R Z492 u106 106)⟩,Z1183,(R u37 Z2285 37),Z3335⟩,⟨⟨Z680,(R Z4144 u60 60),Z680,Z680⟩,Z1447,(R Z2485 u128 128),Z3589⟩,⟨(R (R Z859 u89 89) u113 113),(R u50 Z1728 50),(R u50 Z2754 50),Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,Z869,(R (R (R Z1762 u100 100) u106 106) u114 114),(R u50 Z2765 50)⟩,⟨⟨(R Z298 u69 69),(R Z3948 u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1012,Z2052,(R u57 Z2926 57)⟩,⟨⟨Z503,Z4034,Z503,Z503⟩,Z1201,(R u101 Z2317 101),Z3351⟩,⟨⟨Z695,Z4152,Z695,Z695⟩,(R (R Z1495 u89 89) u125 125),(R u57 (R u50 Z2497 50) 57),Z3613⟩⟩,⟨⟨⟨Z61,Z3878,Z61,Z61⟩,Z902,(R u37 (R Z1888 u5 5) 37),Z2811⟩,⟨⟨(R u7 Z343 7),(R Z3968 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1054,(R u42 Z2130 42),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z546,Z4057,Z546,Z546⟩,(R u96 Z1226 96),(R (R Z2378 u106 106) u126 126),Z3432⟩,⟨(R u7 Z725 7),Z1564,Z2594,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3900,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z938,(R u37 Z1910 37),Z2856⟩,⟨⟨(R u65 Z415 65),Z3989,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1121,Z2214,Z3234⟩,⟨⟨Z579,(R Z4097 u60 60),Z579,Z579⟩,Z1302,Z2411,Z3500⟩,⟨Z769,(R u96 Z1588 96),(R u50 Z2651 50),Z3733⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3929,(R Z189 u100 100),(R Z189 u100 100)⟩,Z972,(R u37 (R u7 Z1974 7) 37),Z2897⟩,⟨⟨(R u42 Z460 42),Z4013,(R u42 Z460 42),(R u42 Z460 42)⟩,(R u7 Z1149 7),Z2241,Z3318⟩,⟨⟨Z631,Z4122,Z631,Z631⟩,Z1367,Z2460,Z3564⟩,⟨(R u96 Z804 96),(R u37 (R u1 Z1666 1) 37),Z2700,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3839,(R u65 Z26 65),(R u65 Z26 65)⟩,Z876,Z1788,(R u62 (R u50 Z2771 50) 62)⟩,⟨⟨(R u71 Z321 71),Z3953,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1020 u92 92),(R Z2060 u100 100),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z520,Z4040,Z520,Z520⟩,(R u96 Z1210 96),(R u62 (R u42 Z2335 42) 62),Z3359⟩,⟨⟨Z700,(R Z4162 u60 60),Z700,Z700⟩,(R (R Z1499 u89 89) u125 125),(R u50 Z2544 50),Z3651⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z913 u114 114),(R u101 Z1892 101),Z2824⟩,⟨⟨(R u71 Z365 71),Z3975,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1075 u69 69),(R (R u42 Z2140 42) u58 58),(R u57 Z3118 57)⟩,⟨⟨Z558,(R Z4062 u60 60),Z558,Z558⟩,(R u57 Z1239 57),Z2382,Z3443⟩,⟨(R u71 Z739 71),Z1569,Z2626,Z3707⟩⟩,⟨⟨⟨Z156,Z3904,Z156,Z156⟩,Z948,(R u37 Z1915 37),Z2867⟩,⟨⟨Z441,Z3995,Z441,Z441⟩,Z1125,(R (R Z2220 u105 105) u123 123),Z3257⟩,⟨⟨(R Z593 u92 92),(R Z4103 u100 100),(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R Z1313 u30 30) u58 58),Z2420,Z3509⟩,⟨Z785,Z1594,(R u50 Z2659 50),Z3758⟩⟩,⟨⟨⟨Z264,(R Z3933 u60 60),Z264,Z264⟩,Z980,(R u101 (R u71 Z2000 71) 101),(R Z2906 u128 128)⟩,⟨⟨Z477,Z4018,Z477,Z477⟩,(R u71 Z1167 71),Z2268,Z3324⟩,⟨⟨(R Z647 u69 69),(R Z4126 u60 60),(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2468,Z3570⟩,⟨(R u1 Z817 1),(R u101 (R u65 Z1692 65) 101),(R u37 Z2719 37),Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3861,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u50 Z880 50),Z1819,Z2795⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3959,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1025,(R u57 Z2076 57),(R u57 Z3012 57)⟩,⟨⟨Z526,Z4046,Z526,Z526⟩,(R u96 Z1217 96),(R u42 Z2342 42),Z3382⟩,⟨(R u7 Z707 7),Z1531,(R u50 Z2557 50),Z3656⟩⟩,⟨⟨⟨Z87,Z3886,Z87,Z87⟩,Z917,(R u101 Z1899 101),Z2833⟩,⟨⟨(R u71 Z369 71),Z3980,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1103,Z2170,(R u62 (R (R Z3180 u30 30) u58 58) 62)⟩,⟨⟨Z569,Z4087,Z569,Z569⟩,(R u57 Z1248 57),Z2388,Z3451⟩,⟨(R u71 Z746 71),(R Z1578 u32 32),(R (R Z2641 u113 113) u123 123),Z3713⟩⟩,⟨⟨⟨Z161,Z3908,Z161,Z161⟩,Z956,(R u101 Z1937 101),Z2883⟩,⟨⟨(R u42 Z450 42),Z4000,(R u42 Z450 42),(R u42 Z450 42)⟩,Z1129,(R u42 Z2225 42),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R Z598 u92 92),(R Z4109 u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,Z1341,Z2434,Z3519⟩,⟨(R u96 Z794 96),Z1605,Z2678,Z3763⟩⟩,⟨⟨⟨Z284,Z3939,Z284,Z284⟩,Z994,Z2025,(R Z2911 u128 128)⟩,⟨⟨(R Z488 u106 106),Z4023,(R Z488 u106 106),(R Z488 u106 106)⟩,(R u71 Z1174 71),(R (R Z2275 u100 100) u106 106),Z3331⟩,⟨⟨(R Z675 u30 30),Z4140,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1397,Z2479,Z3577⟩,⟨Z833,(R u50 Z1724 50),(R u101 Z2742 101),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3874,(R u1 Z40 1),(R u1 Z40 1)⟩,Z891,Z1840,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u7 Z338 7),Z3963,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1034,(R u42 Z2122 42),(R u122 Z3092 122)⟩,⟨⟨Z538,Z4052,Z538,Z538⟩,(R u96 Z1222 96),(R u62 Z2349 62),Z3388⟩,⟨(R u7 Z716 7),(R u96 Z1540 96),(R u50 Z2564 50),Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3896,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z926,(R u37 Z1906 37),Z2841⟩,⟨⟨(R u1 Z389 1),Z3985,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1109,Z2195,Z3211⟩,⟨⟨Z573,Z4093,Z573,Z573⟩,(R u57 Z1254 57),Z2401,Z3469⟩,⟨Z754,(R u96 Z1583 96),(R (R Z2646 u113 113) u123 123),Z3719⟩⟩,⟨⟨⟨Z178,Z3923,Z178,Z178⟩,Z966,Z1957,Z2888⟩,⟨⟨(R u42 Z455 42),Z4007,(R u42 Z455 42),(R u42 Z455 42)⟩,(R u7 Z1141 7),Z2232,Z3272⟩,⟨⟨Z609,Z4116,Z609,Z609⟩,Z1363,Z2445,Z3534⟩,⟨(R u96 Z800 96),(R (R u96 (R Z1655 u92 92) 96) u128 128),(R (R Z2694 u100 100) u114 114),Z3780⟩⟩,⟨⟨⟨Z290,Z3943,Z290,Z290⟩,Z1000,Z2031,(R u57 Z2922 57)⟩,⟨⟨Z493,Z4029,Z493,Z493⟩,Z1189,(R u37 Z2291 37),Z3336⟩,⟨⟨Z682,Z4146,Z682,Z682⟩,(R Z1469 u30 30),(R Z2486 u128 128),Z3591⟩,⟨Z864,(R u50 (R u42 Z1729 42) 50),(R u62 (R u50 Z2758 50) 62),Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3832,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u50 Z871 50),Z1765,(R u50 Z2766 50)⟩,⟨⟨(R u7 Z303 7),Z3949,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1015,Z2053,(R u57 Z2927 57)⟩,⟨⟨Z506,Z4037,Z506,Z506⟩,(R Z1203 u32 32),(R (R Z2325 u105 105) u125 125),Z3352⟩,⟨⟨Z697,Z4158,Z697,Z697⟩,(R (R Z1496 u89 89) u125 125),(R u57 Z2499 57),Z3620⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R u65 Z62 65),(R u65 Z62 65)⟩,Z904,(R u101 Z1889 101),Z2813⟩,⟨⟨(R u7 Z344 7),Z3970,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1056,(R u42 Z2132 42),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z548,Z4058,Z548,Z548⟩,Z1227,(R Z2379 u126 126),Z3433⟩,⟨Z728,Z1565,Z2615,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3901,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z940,(R u37 Z1911 37),Z2858⟩,⟨⟨(R u65 Z424 65),Z3991,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1122,(R (R Z2217 u105 105) u123 123),Z3235⟩,⟨⟨Z581,(R Z4098 u60 60),Z581,Z581⟩,(R (R Z1310 u30 30) u58 58),Z2414,Z3501⟩,⟨Z771,(R u96 Z1589 96),Z2653,Z3752⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3930,(R Z190 u100 100),(R Z190 u100 100)⟩,Z973,(R u101 (R u71 Z1988 71) 101),Z2898⟩,⟨⟨Z467,(R Z4014 u60 60),Z467,Z467⟩,(R u71 Z1161 71),Z2255,Z3319⟩,⟨⟨Z635,Z4123,Z635,Z635⟩,Z1384,Z2461,Z3566⟩,⟨Z806,(R u37 (R u1 Z1672 1) 37),(R u37 Z2703 37),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3840,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u50 Z877 50),Z1791,(R u50 Z2772 50)⟩,⟨⟨(R u71 Z327 71),Z3955,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1021 u92 92),(R u57 (R u42 Z2067 42) 57),(R (R u122 (R (R Z2998 u106 106) u114 114) 122) u126 126)⟩,⟨⟨Z522,Z4042,Z522,Z522⟩,Z1212,(R u62 Z2339 62),Z3372⟩,⟨⟨Z701,Z4164,Z701,Z701⟩,(R u96 Z1527 96),(R u50 Z2547 50),Z3652⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z914 u114 114),(R u101 Z1895 101),Z2829⟩,⟨⟨(R u71 Z366 71),Z3976,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1076,(R (R u42 Z2141 42) u58 58),(R u57 Z3123 57)⟩,⟨⟨Z560,Z4064,Z560,Z560⟩,(R u57 Z1242 57),Z2383,Z3445⟩,⟨(R u71 Z740 71),Z1571,Z2627,Z3708⟩⟩,⟨⟨⟨Z157,Z3905,Z157,Z157⟩,Z950,(R u101 Z1933 101),Z2880⟩,⟨⟨Z443,(R Z3996 u60 60),Z443,Z443⟩,Z1126,(R (R Z2222 u105 105) u123 123),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z595 u92 92),(R Z4104 u100 100),(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R Z1314 u30 30) u58 58),Z2427,Z3512⟩,⟨(R u96 Z787 96),Z1595,(R u50 Z2660 50),Z3759⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z3934 u60 60),(R Z269 u5 5),(R Z269 u5 5)⟩,Z984,Z2011,(R Z2907 u128 128)⟩,⟨⟨Z478,Z4020,Z478,Z478⟩,(R u71 Z1169 71),(R (R Z2270 u100 100) u106 106),Z3325⟩,⟨⟨(R Z651 u69 69),(R Z4127 u60 60),(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2470,Z3572⟩,⟨(R u1 Z823 1),(R u101 (R u65 Z1698 65) 101),Z2722,Z3801⟩⟩⟩,⟨⟨⟨⟨Z35,Z3866,Z35,Z35⟩,(R u50 Z882 50),Z1822,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z334,Z3960,Z334,Z334⟩,Z1028,(R u57 Z2080 57),(R u57 Z3013 57)⟩,⟨⟨Z529,(R Z4047 u60 60),Z529,Z529⟩,(R u96 Z1219 96),(R u62 Z2345 62),Z3384⟩,⟨(R u7 Z710 7),Z1534,(R u50 Z2560 50),Z3658⟩⟩,⟨⟨⟨Z88,Z3888,Z88,Z88⟩,Z919,(R u101 Z1901 101),Z2834⟩,⟨⟨(R u71 Z370 71),Z3981,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1105,Z2191,(R u62 (R (R Z3181 u30 30) u58 58) 62)⟩,⟨⟨Z570,Z4088,Z570,Z570⟩,(R u57 Z1250 57),Z2389,Z3456⟩,⟨(R u71 Z748 71),(R u96 Z1580 96),(R (R Z2642 u113 113) u123 123),Z3715⟩⟩,⟨⟨⟨Z162,(R Z3915 u100 100),Z162,Z162⟩,Z958,(R u101 Z1939 101),Z2884⟩,⟨⟨Z452,Z4001,Z452,Z452⟩,(R u7 Z1135 7),(R u42 Z2227 42),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z599,(R Z4110 u100 100),Z599,Z599⟩,Z1346,Z2435,Z3524⟩,⟨Z795,(R u96 Z1634 96),Z2680,Z3775⟩⟩,⟨⟨⟨Z285,Z3940,Z285,Z285⟩,Z995,Z2028,(R u57 Z2919 57)⟩,⟨⟨(R Z489 u106 106),Z4024,(R Z489 u106 106),(R Z489 u106 106)⟩,(R u71 Z1175 71),Z2276,Z3333⟩,⟨⟨(R Z678 u30 30),Z4142,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1402,(R Z2482 u128 128),Z3578⟩,⟨(R u65 Z840 65),(R u50 (R u42 Z1726 42) 50),(R (R Z2748 u113 113) u125 125),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,Z892,Z1842,Z2806⟩,⟨⟨(R u7 Z339 7),Z3964,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1046 u5 5),(R u42 Z2124 42),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z540,(R Z4053 u100 100),Z540,Z540⟩,(R u96 Z1223 96),Z2359,Z3390⟩,⟨(R u7 Z720 7),Z1543,(R (R u50 Z2565 50) u58 58),Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3897,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z928,(R u37 Z1907 37),Z2843⟩,⟨⟨(R u1 Z395 1),Z3986,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1111,Z2201,Z3231⟩,⟨⟨Z574,Z4094,Z574,Z574⟩,Z1288,Z2404,Z3477⟩,⟨Z758,(R u96 Z1584 96),Z2647,Z3721⟩⟩,⟨⟨⟨Z179,Z3924,Z179,Z179⟩,Z968,(R u37 (R u7 Z1962 7) 37),Z2889⟩,⟨⟨(R u42 Z456 42),Z4009,(R u42 Z456 42),(R u42 Z456 42)⟩,(R u7 Z1145 7),(R u42 Z2234 42),(R u62 Z3278 62)⟩,⟨⟨(R Z621 u5 5),Z4117,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1364,Z2456,Z3545⟩,⟨(R u96 Z801 96),(R (R u96 Z1656 96) u128 128),(R (R Z2696 u100 100) u114 114),Z3782⟩⟩,⟨⟨⟨Z293,Z3944,Z293,Z293⟩,Z1002,Z2033,(R u57 Z2923 57)⟩,⟨⟨Z496,Z4030,Z496,Z496⟩,Z1194,Z2299,Z3337⟩,⟨⟨Z685,Z4148,Z685,Z685⟩,(R Z1470 u30 30),(R Z2487 u128 128),Z3593⟩,⟨Z865,(R u50 Z1731 50),(R u50 Z2760 50),Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2264376 ok2264376)
