import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2296096 : Store4 := (node (node (node (node (node (lf 141841429315590) (lf 136901614297241) (lf 130857387475110) (lf 3408241)) (node (lf 10470228117) (lf 1614019) (lf 1666398938913718322) (lf 85772107743256)) (node (lf 12819095707) (lf 62128917192721) (lf 140203773386943) (lf 139650191573046)) (node (lf 3288719403) (lf 68725718605853) (lf 3424567) (lf 139654620758136))) (node (node (lf 110512261177481) (lf 106115557187757) (lf 8389533805) (lf 3539321)) (node (lf 18143619768329) (lf 1646665) (lf 3080313) (lf 11544002588)) (node (lf 53330676293657) (lf 1744981) (lf 3514795) (lf 138551351017536)) (node (lf 62126769446929) (lf 123709890928797) (lf 3227975) (lf 62126769446929))) (node (node (lf 927837191354318982) (lf 106115691372703) (lf 69826572574767) (lf 10201653272)) (node (lf 7969822190145161560200) (lf 1794243) (lf 8523833403) (lf 1597608)) (node (lf 123708011454617) (lf 6375923735) (lf 3211543) (lf 16913031292)) (node (lf 1466419) (lf 1008928926708908190) (lf 3539285) (lf 1466419))) (node (node (lf 1812111379) (lf 21475368992) (lf 62129856716849) (lf 13422878792)) (node (lf 121506840682637) (lf 15906480269) (lf 208915598884956) (lf 15033794656)) (node (lf 828759099802173576) (lf 1008925627771322520) (lf 3326241) (lf 16912449615)) (node (lf 135802505339063) (lf 1013430876934635680) (lf 3440993) (lf 135802505339063)))) (node (node (node (lf 188423) (lf 136901614182553) (lf 7315742819) (lf 3359091)) (node (lf 30238247673875) (lf 46734412161093) (lf 2056403) (lf 102264782405656)) (node (lf 18144022470681) (lf 132506252353737) (lf 1148555359906676926) (lf 12482895930)) (node (lf 7449468967) (lf 68725987057741) (lf 3359035) (lf 7449468967))) (node (node (lf 112711552966797) (lf 139100906021037) (lf 139104396091627) (lf 3391869)) (node (lf 1261025489527685128) (lf 1477224663142154308) (lf 16712122584) (lf 13087506460)) (node (lf 106113677910173) (lf 1531274456545771588) (lf 3227913) (lf 1695939)) (node (lf 106114751783085) (lf 139103053717709) (lf 3457353) (lf 106114751783085))) (node (node (lf 3288604689) (lf 105015911309487) (lf 110621361578709332567638062) (lf 1376391)) (node (lf 10404369013426501148690) (lf 6241787981) (lf 16980599019) (lf 15033761888)) (node (lf 56628540203047) (lf 188022797156374) (lf 3375385) (lf 123158724870216)) (node (lf 3959873587) (lf 1585320401457348688) (lf 3473751) (lf 3959873587))) (node (node (lf 82814444134824463330082835) (lf 106115691421873) (lf 1657386792527724592) (lf 14228185172)) (node (lf 1302559) (lf 778319) (lf 139105000063164) (lf 102266795671606)) (node (lf 828759099802173576) (lf 6241869851) (lf 3309867) (lf 138552693194836)) (node (lf 135801968320663) (lf 893027) (lf 3424613) (lf 135801968320663)))) (node (node (node (lf 1237127) (lf 1414197357163462682) (lf 7181459499) (lf 3539315)) (node (lf 3691192343) (lf 117111747322053) (lf 17114800375) (lf 10201194520)) (node (lf 53330676293663) (lf 1728595) (lf 3195139) (lf 126456320278586)) (node (lf 12819226795) (lf 68725718556701) (lf 3375425) (lf 12819226795))) (node (node (lf 385055) (lf 139101174472861) (lf 132507057627309) (lf 3539325)) (node (lf 119307817394327) (lf 972891882211819716) (lf 16711876792) (lf 123155772080156)) (node (lf 123708011454623) (lf 1531274456545656852) (lf 3211535) (lf 15033983072)) (node (lf 106114751766697) (lf 8523620447) (lf 3260747) (lf 106114751766697))) (node (node (lf 10805715081) (lf 140200551866527) (lf 140203907735727) (lf 12214919222)) (node (lf 119857371906203) (lf 7315628109) (lf 17114816731) (lf 17047027838)) (node (lf 127005338443943) (lf 136903762026697) (lf 3522841) (lf 138551887888456)) (node (lf 417813) (lf 123710025212065) (lf 3195229) (lf 417813))) (node (node (lf 1946329107) (lf 869299194305052832) (lf 132507124760752) (lf 15436144742)) (node (lf 2080595991) (lf 1827023) (lf 2089087) (lf 109963377180726)) (node (lf 102816082665643) (lf 14832853147) (lf 3375413) (lf 136354475212896)) (node (lf 9076626847213796245654) (lf 61029808365607) (lf 3424615) (lf 9076626847213796245654)))) (node (node (node (lf 40133852274697) (lf 9224227824150620029098) (lf 1941613) (lf 3424633)) (node (lf 100615985504407) (lf 6912811079) (lf 17114783927) (lf 136349643374616)) (node (lf 35736342732817) (lf 745555) (lf 3293443) (lf 13087801408)) (node (lf 16040583343) (lf 139103322218715) (lf 3547567) (lf 16040583343))) (node (node (lf 1433745) (lf 106115691405487) (lf 1957999) (lf 3441023)) (node (lf 7969714099905612644488) (lf 972891882211803272) (lf 8389615707) (lf 1409192)) (node (lf 106113677893777) (lf 972894631594852500) (lf 3326223) (lf 16107724912)) (node (lf 106114751733905) (lf 8523603999) (lf 3391829) (lf 106114751733905))) (node (node (lf 14027071633) (lf 9371806279240076607646) (lf 9372022478413690945710) (lf 1597447)) (node (lf 51129505521685) (lf 15906480325) (lf 2072701) (lf 1409091)) (node (lf 1035927981531652230) (lf 123709622395033) (lf 3522845) (lf 15033172047)) (node (lf 170427993702438) (lf 1013431976714764496) (lf 3318163) (lf 170427993702438))) (node (node (lf 5704458261) (lf 565315) (lf 1007667) (lf 16644104312)) (node (lf 10805829783) (lf 53331750395921) (lf 210015244730462) (lf 126456051843126)) (node (lf 130304812884109) (lf 1810525) (lf 3506485) (lf 138553901154406)) (node (lf 106115288719513) (lf 1612345298024710182) (lf 3285391) (lf 106115288719513))))) (node (node (node (node (lf 1589382) (lf 106115288604825) (lf 135255433986214) (lf 3441009)) (node (lf 14228324501) (lf 1630403) (lf 2056439) (lf 11275534360)) (node (lf 14966579355) (lf 101553901283135817486237712) (lf 1148555360443678942) (lf 12482797626)) (node (lf 3288719399) (lf 53332555767885) (lf 3473719) (lf 139654889193596))) (node (node (lf 110512261243017) (lf 106115557187741) (lf 7584194637) (lf 3187075)) (node (lf 18143619751945) (lf 44535120453701) (lf 3080313) (lf 100066027552796)) (node (lf 53330676293649) (lf 51132995624981) (lf 3547567) (lf 13422362691)) (node (lf 1369129474381430800) (lf 139103322218701) (lf 3375433) (lf 1369129474381430800))) (node (node (lf 1187857) (lf 140200686117047) (lf 69826438324327) (lf 10469212167)) (node (lf 1269787) (lf 1925315) (lf 8255266875) (lf 13423149128)) (node (lf 123708011454609) (lf 188022797254726) (lf 3227927) (lf 17047249022)) (node (lf 450611) (lf 1843297) (lf 3359063) (lf 450611))) (node (node (lf 5570207763) (lf 175926222913568) (lf 1657386792662171728) (lf 1105999)) (node (lf 8117414157133615939732) (lf 8707854109071898083468) (lf 1711436586065690716) (lf 15436447846)) (node (lf 101166882300070) (lf 1117015867454554264) (lf 3227943) (lf 126458065109076)) (node (lf 105015642841255) (lf 843875) (lf 3490145) (lf 105015642841255)))) (node (node (node (lf 319495) (lf 1116994424628641944) (lf 7315742763) (lf 3391859)) (node (lf 1677910035) (lf 5704851525) (lf 2056371) (lf 10201096216)) (node (lf 35736342749213) (lf 132505178546321) (lf 1148553160883421374) (lf 13893058618)) (node (lf 12819243183) (lf 68725987057693) (lf 3391803) (lf 12819243183))) (node (node (lf 112160656195725) (lf 139100906021021) (lf 139104127639725) (lf 3416479)) (node (lf 1261025489527668744) (lf 1477220814650114056) (lf 16712122552) (lf 109961632350236)) (node (lf 123705863954589) (lf 1531274456545771540) (lf 3293449) (lf 14227767363)) (node (lf 106114751783081) (lf 139103053717661) (lf 3490121) (lf 106114751783081))) (node (node (lf 5436088337) (lf 105015911309471) (lf 110621361574202983892762670) (lf 1409031)) (node (lf 102815008792731) (lf 7315529805) (lf 16980599003) (lf 15436415078)) (node (lf 1324087980348203014) (lf 123709622493385) (lf 3408153) (lf 126457259802696)) (node (lf 3691405331) (lf 1585320401457348640) (lf 3490135) (lf 3691405331))) (node (node (lf 1220629) (lf 7121298999747529801888) (lf 132507124990160) (lf 15033171975)) (node (lf 2214846491) (lf 909391) (lf 139104999932092) (lf 105565330604086)) (node (lf 101166882300040) (lf 6376087579) (lf 3326251) (lf 139652204838996)) (node (lf 7010591510958326464662) (lf 892997) (lf 3457381) (lf 7010591510958326464662)))) (node (node (node (lf 1368199) (lf 105015911211163) (lf 16040960235) (lf 3252619)) (node (lf 3691175955) (lf 112163609419970) (lf 16712130791) (lf 116558433779736)) (node (lf 18143888220177) (lf 696403) (lf 3227907) (lf 131953878499386)) (node (lf 16040452267) (lf 68725718491165) (lf 3408193) (lf 16040452267))) (node (node (lf 9961593105864873607174) (lf 139100905906333) (lf 139104127393965) (lf 3359103)) (node (lf 119309428007061) (lf 936859236700815496) (lf 2056315) (lf 126454307012636)) (node (lf 88521223381137) (lf 121510330671253) (lf 3244303) (lf 15435874371)) (node (lf 132503030833321) (lf 6510338079) (lf 3342667) (lf 132503030833321))) (node (node (lf 11879456905) (lf 140200551833775) (lf 140203773485287) (lf 12482723847)) (node (lf 119859250970779) (lf 14027432133) (lf 17114816699) (lf 12215222326)) (node (lf 127005875314855) (lf 119311307448473) (lf 3195163) (lf 139651399532616)) (node (lf 20669939732) (lf 123710025179345) (lf 3277149) (lf 20669939732))) (node (node (lf 5704425491) (lf 869299194036617376) (lf 132506990543024) (lf 16107044871)) (node (lf 6375596059) (lf 1958095) (lf 69827243663455) (lf 12214460470)) (node (lf 129205167038635) (lf 14967070875) (lf 3391797) (lf 138553498501216)) (node (lf 9076653869361651826838) (lf 61029808136231) (lf 3457383) (lf 9076653869361651826838)))) (node (node (node (lf 1188963496839159814) (lf 9224227824150620029082) (lf 7584194667) (lf 3449251)) (node (lf 86871620378758) (lf 98531217785703672605851654) (lf 16577781943) (lf 138548666662936)) (node (lf 53330676293661) (lf 679955) (lf 3326211) (lf 109964048269376)) (node (lf 8781505959783715651750) (lf 123709890977949) (lf 3195205) (lf 8781505959783715651750))) (node (node (lf 1302663) (lf 106115691405471) (lf 69826572574827) (lf 3506559)) (node (lf 7969822190145161576596) (lf 12175328519692063703106) (lf 8389615675) (lf 12215189558)) (node (lf 123705863938193) (lf 990909030104334484) (lf 3490067) (lf 16643981379)) (node (lf 132504104607913) (lf 105785658228184424664121374) (lf 3424597) (lf 132504104607913))) (node (node (lf 14027202705) (lf 1581121) (lf 1974385) (lf 1105987)) (node (lf 10478164982626875818004) (lf 13758931085) (lf 68727732019293) (lf 1597612)) (node (lf 97318121824393) (lf 136904298930329) (lf 3178785) (lf 15435874383)) (node (lf 170427993702422) (lf 1013431976714764448) (lf 3342687) (lf 170427993702422))) (node (node (lf 5704491029) (lf 581699) (lf 811091) (lf 16912449543)) (node (lf 12819112095) (lf 62128917192777) (lf 210015244632158) (lf 131953610063926)) (node (lf 846773498580123788) (lf 53332555817045) (lf 3522869) (lf 136355548954736)) (node (lf 136902151184567) (lf 13208364209366475784230) (lf 3309935) (lf 136902151184567))))) (node (node (node (node (lf 1105927) (lf 136902151184553) (lf 1108016365720617126) (lf 3457393)) (node (lf 1237015) (lf 1728707) (lf 2023635) (lf 11543969816)) (node (lf 12819095703) (lf 132506252353741) (lf 1148555360443678910) (lf 13087752250)) (node (lf 7449485359) (lf 68725987057749) (lf 3506487) (lf 7449485359))) (node (node (lf 756688309946753158) (lf 139101174472891) (lf 68727060930637) (lf 3219847)) (node (lf 1261025489527685140) (lf 44535120453641) (lf 3080313) (lf 102265050841116)) (node (lf 87046200935750735069642768) (lf 46734814781461) (lf 3178761) (lf 13423370312)) (node (lf 1369155862660497424) (lf 123709890863261) (lf 3408201) (lf 1369155862660497424))) (node (node (lf 3288473609) (lf 140200686117039) (lf 69826438291503) (lf 10470088732)) (node (lf 10404368998033204142098) (lf 1053962173398220994) (lf 8255135803) (lf 1376335)) (node (lf 8264866511433774596240) (lf 188022797254678) (lf 3277079) (lf 13422420040)) (node (lf 483379) (lf 53332690051105) (lf 3408215) (lf 483379))) (node (node (lf 1812127763) (lf 175926222913568) (lf 1657386792662171696) (lf 1695879)) (node (lf 8117414157133615939724) (lf 663631) (lf 208915598770268) (lf 16107536496)) (node (lf 96768366002312) (lf 6376104027) (lf 3309863) (lf 131955623329876)) (node (lf 105015642742935) (lf 876643) (lf 3514795) (lf 105015642742935)))) (node (node (node (lf 581639) (lf 1531963) (lf 7449960547) (lf 3424627)) (node (lf 30238650343447) (lf 5704884293) (lf 1728691) (lf 13087473688)) (node (lf 35736342749209) (lf 132506252353681) (lf 9408965512754617893054) (lf 116560715481146)) (node (lf 16040468655) (lf 68725718556749) (lf 3522875) (lf 16040468655))) (node (node (lf 253969) (lf 106115557073053) (lf 139104396091597) (lf 3441021)) (node (lf 84122774184073) (lf 1477224663142154248) (lf 136905708208312) (lf 10469629980)) (node (lf 106113677910169) (lf 1531270608053633044) (lf 3326217) (lf 14228676692)) (node (lf 132503030849705) (lf 1826911) (lf 3195211) (lf 132503030849705))) (node (node (lf 5436219409) (lf 140200551866551) (lf 140203907735787) (lf 1409159)) (node (lf 120409073885339) (lf 6241755205) (lf 16980598971) (lf 16644374648)) (node (lf 1324114368627269638) (lf 136904298930389) (lf 3424537) (lf 131954818023496)) (node (lf 12550856883) (lf 1585320401457250336) (lf 3539287) (lf 12550856883))) (node (node (lf 1677893651) (lf 869299194305118384) (lf 132507124990128) (lf 15033491552)) (node (lf 2214846487) (lf 1712335) (lf 1139548160517701820) (lf 12214362166)) (node (lf 1400875) (lf 14967087323) (lf 3178801) (lf 126458870415456)) (node (lf 9076653869361651925158) (lf 195720318304324) (lf 3359079) (lf 9076653869361651925158)))) (node (node (node (lf 1630343) (lf 138001528610971) (lf 15906726059) (lf 3375481)) (node (lf 3691241495) (lf 116561924366530) (lf 16712130743) (lf 126454038577176)) (node (lf 35736342732825) (lf 6107603027) (lf 3252619) (lf 138550948364346)) (node (lf 12819226791) (lf 105180088500219139439820828) (lf 3440961) (lf 12819226791))) (node (node (lf 1187975) (lf 1135012671898730652) (lf 1135039063399416012) (lf 3383707)) (node (lf 119307817394313) (lf 972888033719779464) (lf 8523849851) (lf 131951865233436)) (node (lf 106113677893785) (lf 990910679573217476) (lf 3260687) (lf 15436636262)) (node (lf 106114751766673) (lf 69825498701855) (lf 3342673) (lf 106114751766673))) (node (node (lf 14026940553) (lf 140200551833759) (lf 140203773452463) (lf 12483354682)) (node (lf 1286173) (lf 15906513101) (lf 16846250171) (lf 12483657786)) (node (lf 127005875364007) (lf 136903762026649) (lf 3244315) (lf 14227767375)) (node (lf 1499191) (lf 123710025179297) (lf 3211615) (lf 1499191))) (node (node (lf 1946361877) (lf 869298094524989600) (lf 1007715) (lf 16107233392)) (node (lf 6375596055) (lf 1712209) (lf 1720444884832075870) (lf 116560447045686)) (node (lf 128654538801323) (lf 14698569883) (lf 3424565) (lf 131956831289446)) (node (lf 9076653868811560468630) (lf 1612349146651181126) (lf 3506535) (lf 9076653868811560468630)))) (node (node (node (lf 1188989885118226438) (lf 9224227824150619963546) (lf 68727060930667) (lf 3473785)) (node (lf 100066162565254) (lf 927851487757353094) (lf 2039929) (lf 139648178307096)) (node (lf 35736342700049) (lf 14698586323) (lf 3350935) (lf 131954281152576)) (node (lf 1450033) (lf 139103053766869) (lf 3227973) (lf 1450033))) (node (node (lf 1433735) (lf 140200686117051) (lf 69826572574823) (lf 3539327)) (node (lf 7969822186296669536392) (lf 1679555) (lf 8523833451) (lf 12483625018)) (node (lf 123708011454621) (lf 990910679573102740) (lf 3178773) (lf 16644595832)) (node (lf 132503030800529) (lf 140202833862875) (lf 3473749) (lf 132503030800529))) (node (node (lf 7674638256168252833928) (lf 175926222913568) (lf 62129856946257) (lf 1597575)) (node (lf 88521223397517) (lf 15906611405) (lf 1711436586065690716) (lf 13423181896)) (node (lf 101716168335497) (lf 136903761928345) (lf 3211553) (lf 16107044943)) (node (lf 1396146124410372118) (lf 1013431976714698912) (lf 3375457) (lf 1396146124410372118))) (node (node (lf 10182981046451145187346) (lf 680003) (lf 811059) (lf 16912539772)) (node (lf 14966595743) (lf 53331750363153) (lf 140204578693311) (lf 136351656640566)) (node (lf 1062952877965025450) (lf 68725987057755) (lf 3359031) (lf 138554572243056)) (node (lf 101717107875993) (lf 135255904018630) (lf 3342703) (lf 101717107875993))))) (node (node (node (node (lf 73735) (lf 136902151184537) (lf 7449976939) (lf 3482023)) (node (lf 17044108140563) (lf 1613893) (lf 2023603) (lf 100065759117336)) (node (lf 1318945) (lf 123709085556881) (lf 1148555360443547838) (lf 109963645616186)) (node (lf 7449468971) (lf 53332555767837) (lf 3522871) (lf 7449468971))) (node (node (lf 95118293082253) (lf 103916399599773) (lf 8389501005) (lf 3375485)) (node (lf 1261021641035644936) (lf 44535120437257) (lf 3080313) (lf 10469531676)) (node (lf 88521357631641) (lf 51132995510293) (lf 3211529) (lf 1597519)) (node (lf 97318524526761) (lf 139103322218653) (lf 3424585) (lf 97318524526761))) (node (node (lf 5435957257) (lf 140200686117023) (lf 110620845065368920025317422) (lf 1376263)) (node (lf 10404369013426501156891) (lf 5436448837) (lf 17114833147) (lf 14228455508)) (node (lf 1368103) (lf 188021991850006) (lf 3326231) (lf 116561655005256)) (node (lf 417811) (lf 53332689952801) (lf 3424599) (lf 417811))) (node (node (lf 3422740499) (lf 106115691421881) (lf 1657386792661942320) (lf 14227767303)) (node (lf 8117414157133615890572) (lf 647239) (lf 139105000063196) (lf 16644407416)) (node (lf 101166412513416) (lf 6241869907) (lf 3195179) (lf 136353669906516)) (node (lf 135802505322663) (lf 7181492323) (lf 3391845) (lf 135802505322663)))) (node (node (node (lf 1122439) (lf 1414197357163462698) (lf 7449960491) (lf 3473779)) (node (lf 2080579607) (lf 11953868503918762827842) (lf 137455463973042) (lf 109961363914776)) (node (lf 53328528793625) (lf 8265082710607389065360) (lf 3162371) (lf 123157785346106)) (node (lf 11745452199) (lf 51132995575837) (lf 3350935) (lf 11745452199))) (node (node (lf 385041) (lf 139101174472877) (lf 139104396091565) (lf 3473789)) (node (lf 88520954929289) (lf 1477224663142137864) (lf 136905708208312) (lf 116558702215196)) (node (lf 123705863954585) (lf 12544200348022960848916) (lf 3162383) (lf 15033172035)) (node (lf 132504104607919) (lf 69825498701915) (lf 3244363) (lf 132504104607919))) (node (node (lf 14026940557) (lf 140200551866543) (lf 140203907735783) (lf 12214255623)) (node (lf 102265185861787) (lf 7315497029) (lf 17114816747) (lf 16912810108)) (node (lf 100617059377319) (lf 123709622493337) (lf 3490073) (lf 136352864600136)) (node (lf 12483739827) (lf 1585320401323032608) (lf 3178845) (lf 12483739827))) (node (node (lf 46730922074131) (lf 869299194305118368) (lf 1085498367919390896) (lf 15435874311)) (node (lf 6375612447) (lf 1695943) (lf 139104060407996) (lf 13087719478)) (node (lf 163834346455083) (lf 16846135515) (lf 3260721) (lf 131956428636256)) (node (lf 9076653869361651925142) (lf 1892455) (lf 3408231) (lf 9076653869361651925142)))) (node (node (node (lf 1122313) (lf 7010609527555859234970) (lf 16040943787) (lf 3408249)) (node (lf 84022336846697872777953286) (lf 1630279) (lf 17114783975) (lf 131951596797976)) (node (lf 53328528777241) (lf 5704933395) (lf 3285391) (lf 139650460008506)) (node (lf 16040452263) (lf 105181121531399715726917660) (lf 3522881) (lf 16040452263))) (node (node (lf 1302673) (lf 106115691405495) (lf 1135037413930401964) (lf 3408255)) (node (lf 6789122479188201341064) (lf 972891882211819656) (lf 8389615723) (lf 138548935098396)) (node (lf 123705863938201) (lf 990910679573217428) (lf 3293455) (lf 16107044931)) (node (lf 132504104607917) (lf 8523604059) (lf 3375445) (lf 132504104607917))) (node (node (lf 11879587985) (lf 9371810785588751483038) (lf 8855513644349823500462) (lf 12886007872)) (node (lf 51129237069845) (lf 14832738501) (lf 16846119099) (lf 12886310976)) (node (lf 1035923583082487942) (lf 136904298930377) (lf 3326235) (lf 14228774996)) (node (lf 30239992635415) (lf 123710025113761) (lf 3244383) (lf 30239992635415))) (node (node (lf 46731190542357) (lf 1597507) (lf 1007699) (lf 16643981319)) (node (lf 10805829787) (lf 62128917192781) (lf 210015244730478) (lf 123157516910646)) (node (lf 97318390292621) (lf 9224371956933029675162) (lf 3473717) (lf 136354877866086)) (node (lf 106115288719529) (lf 1612349146651181094) (lf 3211631) (lf 106115288719529)))) (node (node (node (lf 92919001391241) (lf 9224227823600260169882) (lf 8389501035) (lf 3506553)) (node (lf 1253401) (lf 1035941177349128326) (lf 3080313) (lf 11275567132)) (node (lf 53328528744465) (lf 119860996235458) (lf 3449251) (lf 136352327729216)) (node (lf 62126769446959) (lf 139103322218709) (lf 3211591) (lf 62126769446959))) (node (node (lf 1433759) (lf 106115691372719) (lf 62129856897071) (lf 10200743943)) (node (lf 7969822190145161576584) (lf 1925325) (lf 8523833435) (lf 1376323)) (node (lf 106113677861009) (lf 6376022039) (lf 3227925) (lf 16912449603)) (node (lf 132504104607889) (lf 140202833862815) (lf 3490133) (lf 132504104607889))) (node (node (lf 1543675923) (lf 21475369008) (lf 62129856946225) (lf 13422362631)) (node (lf 121506572230805) (lf 14832738445) (lf 208915598884972) (lf 14228488276)) (node (lf 101716705222793) (lf 1117015867454554312) (lf 3277089) (lf 16643981391)) (node (lf 170427993604118) (lf 1013431976446263456) (lf 3408225) (lf 170427993604118))) (node (node (lf 117108525703317) (lf 811075) (lf 679987) (lf 17046757502)) (node (lf 10671579287) (lf 62127843385361) (lf 140204310257855) (lf 138550679928886)) (node (lf 1062952877965025420) (lf 68725718605909) (lf 3408183) (lf 138555109113976)) (node (lf 136901614297257) (lf 135255904018598) (lf 3375473) (lf 136901614297257))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xecc1a2847f03b5 0x10fc1fb43b3812a 0x54c0b4443f8292 0x4ec09580408f0b) (w 0x14bc311856c8257 0x1e1e01981a50277 0x185c3c4c62b0ae5 0x1e3631586168f17)) (q (w 0x1e46250878f8c52 0x147428d479389be 0x12ec26f451b8002 0x1e5e28f85748f2b) (w 0x16ba3ccc39f09cd 0x415d85130c26 0x1e7631585b88f37 0x148c2cb479f8b26))) (q (q (w 0x1e8e0e181d28f43 0x17aa3d2c19d02c9 0x145428947a78c0e 0x14c228ac0010a27) (w 0x401985110c4a 0x186430d85948f53 0x12943d6c2610f57 0x198439280028f5f)) (q (w 0x1ec631a857c8e4b 0x18d42f647b38b22 0x1ed600f816a8bdb 0x1ec430a47b78d1e) (w 0x1eee18683dc8f73 0x8043dec3550959 0x1f0631586288f7f 0x98427087c38b26)))) (q (q (q (w 0x7140e947c58242 0x148629085be8f8f 0x74c2dfc7970c59 0x12023e4c1c509c6) (w 0x124425547cb8626 0x1f3e10284aa8f9b 0x1f4625285230c41 0x147429c47d38af6)) (q (w 0x9c0bf45398066 0x14bc31185248fab 0x1202292c033003a 0x81c25547d78c12) (w 0x1f6e1c884e08fb3 0x189a3eec5210af1 0x120427086090c6a 0x1f86315854a8fbf))) (q (q (w 0x148c2bd45738ae6 0x1f9631a85908fc7 0x1f9e31c861b0b8d 0x16023f4c1530805) (w 0x1fae31c85818c36 0xf2a3f6c3ab09d9 0x17b430a47ef8762 0x18623f9c3f70fe3)) (q (w 0x186c31c47f58c36 0x18d431947f78be2 0x161e29185868ff3 0x12ba2f8c61b0be1) (w 0x1f9431947fb892a 0x17fe3fc85fe8fcb 0x177a3fec7c10c01 0xf2c31487ff8c56))))) (q (q (q (q (w 0x178e2f285e28c53 0xcda400c4930955 0xeac2754803873e 0x200e1a68802900b) (w 0x16b2403c4930951 0xcc15d85310c4a 0x15f431a85489013 0x1fe42ee480b814a)) (q (w 0xfc61f884f6901b 0x203e38286550005 0x1022f4c61b0bd1 0x12c23abc6690eae) (w 0x204e1aa8811840e 0x12c240ac309056d 0x1924001481786ba 0x1e7430b46c18d82))) (q (q (w 0x80c0d881609033 0x159e31285669037 0x1b9240ec7890b25 0x1c7236bc6d70376) (w 0x1b5e36b81b10366 0xa38ec7ff0b71 0xa39ec6790e7a 0x6ec39cc6750e72)) (q (w 0x154e31285528fff 0x1c6632b87190005 0x165a40fc39109c5 0xc4c19645978fa2) (w 0x20860a080b88fa3 0x13a228fc51f0bc1 0x7240ec4823885e 0x209e31585e6904b)))) (q (q (q (w 0x1b6c00146018c02 0x6ac02046db8c9a 0x179e3c685e69053 0x5a22acc5230ab1) (w 0x4c0b3478d829e 0x20b611f81ea9057 0x7ca417c0fb0081 0x20b411f8831890e)) (q (w 0x181c2de482d829e 0x8ec02048338bd6 0x5f4170802a8477 0xa0c15a402b82f6) (w 0x1412170c0030502 0x5aa41ac2430932 0xd6c05f4837802e 0x1a3400148398282))) (q (q (w 0x181c317468d8c82 0x20f6241821a9077 0x124c14f483f83de 0x210e25d84e09083) (w 0x139a422c4d3043d 0x54c0b34847898e 0xb6416b84e69093 0x21360d9816a9097)) (q (w 0x213e0d9842f08e5 0x12a2428c42f09dd 0x6b40b448538922 0x19a6334800290ab) (w 0x215e1aa807f0179 0x7ba42cc14f0081 0x91c020485b846e 0x1fe4313485d848a)))))) (q (q (q (q (q (w 0x1916322800290bf 0x1912430c3a709d5 0x1cb433446458d52 0x13aa354c3530cd3) (w 0x218e1d5872d8462 0x1cc633687310005 0x82440b4865826e 0x53c12481ea90cf)) (q (w 0x21ae12681ee90d3 0x12c2436c22b09d5 0xec427c486f8412 0x8ee11c823a90e3) (w 0xaec28ec51d0b65 0x1c1400145478a8e 0x32c125883e8e0b 0x4dc05c483f839a))) (q (q (w 0x1bbe3778002826f 0xa3c6c1a70f19 0x94402047298e52 0x92410c4873849e) (w 0x21de2d682ba90eb 0x21d243cc19502d1 0x92c10d487582e2 0x21d4020887b8196)) (q (w 0x21fe23c84e090fb 0x18b42ddc61b0b75 0x65c0c681689103 0x221623c84f89107) (w 0xcb2443c4c1041d 0x222603c81d308fe 0x222e15580470551 0xfb2446c3130689)))) (q (q (q (w 0x18b2206c407081a 0x16fc26f488f8c36 0x224e25a84de9123 0x22560d0830108d1) (w 0x1ea244bc6250a21 0x76c0ec80930292 0x15c0c680409133 0x6fc0d780409137)) (q (w 0x227e011816a913b 0xcea0d6c1ad0081 0x188c29e48a1863a 0x14f6000807d0a1e) (w 0x1e4a02bc0570081 0x80c13948a38842 0x86a452c13f0372 0x170a453c1cd046e))) (q (q (w 0xe7445045c38c6a 0x2400581dc9143 0x127c3c581d29153 0x9ca455c1c30f17) (w 0x96601c81b504b2 0x187c2a7c5e50a9d 0xa456c4a7014a 0x16c23a1c7430cfe)) (q (w 0x174c28bc2bb0a2e 0x2be05781608b63 0xcb2457c4c70e85 0xd6c25648b180f2) (w 0xd5c25448b38402 0x22de1458330916b 0x22da45cc28b0fa1 0x182245dc07b070e))))) (q (q (q (q (w 0xcb43e585b70c6a 0x5fa3e5c3e30626 0xf8c1f642df85be 0x1f863f085b8917b) (w 0xcaa2d7c5af0575 0x22fe18984a51032 0x7b2460c4830955 0x1ee425248c382a6)) (q (w 0x40e08180d28f73 0x1ef2462c06b0f15 0xd5425447bd8412 0x23261f183f4918f) (w 0x14c401948cb8532 0x148e29185508a63 0x137a2a6c61b0a99 0x20ec2f545518842))) (q (q (w 0xca41dc3ed0bd7 0x10209dc1a30276 0xfe20d1c1b50352 0x2440ed48cd8532) (w 0x137c3fe8468919f 0x234e440832a91a3 0x11fc19548d589c6 0x22f614588bc91af)) (q (w 0x1ea246cc14703e1 0xcaa46dc08d0112 0xd5c25848dd88ee 0x23863d988ce91bf) (w 0xfb2471c3e70f35 0xc4c145832d1066 0x239e03c80aa91cb 0x7c40f78195105d)))) (q (q (q (w 0xdde1ce8376905f 0xcd2474c3ab066d 0x70c0ee48eb890a 0x23be10284b091db) (w 0x74a478c41909d9 0xaea479c0ab0ae6 0xe2c27045b38b66 0x1e2a47bc4bb11eb)) (q (w 0x18ac2dc807b11ae 0x12ba47cc4a30c2e 0x1f7419548fb8926 0x9b247fc1d311fb) (w 0x125425549018362 0x20b60fb882c9207 0x171a216c42d09cd 0x113c1fe44e78a3e))) (q (q (w 0x2064194451f892e 0x14a630985288b8f 0x180a40cc085068d 0x1672301c6190c36) (w 0x143c000459d8c26 0x4cc073450f8c46 0x12d427c4905804e 0x24260108168920f)) (q (w 0x21fa485c41702e9 0x223c270490d8f22 0x24343c545758aea 0x195632a8040911f) (w 0x1382486c47f0f15 0x244625a890f8f22 0xffa2bac57503a5 0xbec2344913889e))))))) (q (q (q (q (q (q (w 0x245e1898346922b 0x139248cc02302cd 0x11dc194491b8f22 0x18ac31685b909c2) (w 0x247630c86170c36 0x11c248fc7911085 0x1422490c2f305da 0x172284c50b0906)) (q (w 0x170c30a405d803e 0x248e03581d28a17 0x94e12982550081 0xac212ac1b91051) (w 0x102414c2810506 0xd12492c241047e 0x10e427b4927810a 0xb7420982c49253))) (q (q (w 0x2162495c47108e6 0x21660f781ed0132 0x1bba39ac7350005 0xc4c19546ef8ca2) (w 0x13941f5891c925b 0x128430c861b0c5a 0xc4c2e384a2925f 0x24c610182748b8f)) (q (w 0xa52160c2c10005 0x20a449542958502 0x19fc11d87169053 0xdc410d492b920e) (w 0x122c10b437186de 0xfac26e4217843a 0x876195833108ee 0x24ba29ac5f90a69)))) (q (q (q (w 0x12d4270492f86f2 0x210c48887169267 0x128c30c861b0c5a 0x51c21c84008e2f) (w 0x15d603d8574926b 0x5ea229c4530a09 0x188c2ad42138426 0xa8c1a149378a5e)) (q (w 0x24dc01942a38792 0x24e60a383fe926f 0x24ee1dc83b71011 0x18d40b68589041d) (w 0x24fe11e8742927b 0x138a49ec93d02f9 0x8c42649418f1e 0x12d44a084a0909b))) (q (q (w 0x30601180c09283 0x138232ac70b0ca9 0x12640fa470b91a6 0x234e00880130cfe) (w 0x74a4a1c07b111d 0x15ec2dc88d791ae 0x188430b85990c56 0xdbc1b685068b73)) (q (w 0x2516245850686df 0x5bc15d851d0ad5 0x15bc2fc855e8a3b 0x89c10980e48abf) (w 0x1fe430a4213804e 0x16b431285f68ad7 0x155215dc2bb088e 0x314289c0010a26))))) (q (q (q (q (w 0x84403280f10aab 0x18d42be858903b6 0xdfc25d81c30c2a 0x862032c4a3123e) (w 0x18d43eb40f189aa 0x15be04180e689ab 0x120426f84090f35 0x18d430d86090c5a)) (q (w 0x71425186150c32 0x1e2c03983230976 0xc8e1c6837f038a 0x2442204c43108e5) (w 0x84c11d43238646 0x10c631a85888427 0x2ce13a80b307b5 0x9c07282c101a5))) (q (q (w 0x84c116803701a7 0x17e611689308b5b 0x15c2304c3850e2d 0x163230cc7c7127a) (w 0x1c5e108858d8b32 0x1cbc37b80650e1d 0x84c06a86090cd6 0x24bc38c85ad10ba)) (q (w 0x1af425d87928c13 0x17e62fc82130832 0x1882387c1c50f15 0x38c25180c30e2e) (w 0x2cc071471780d6 0x5f40c880410202 0x18cc49583ad045a 0x17e425086150c6a)))) (q (q (q (w 0x1862059c5ad10ba 0x12ec38b84bb038a 0x18242fc80b3038a 0x9c438c822d125e) (w 0x2492059c719045a 0x9ac11b824101a6 0x8b449780b303f2 0x38a059c7290e32)) (q (w 0x18ac31b40d380d6 0x9c2b741018b16 0x24bc10982708323 0x1a2a109c719045a) (w 0x1963e3806500f2 0x1c12288c5110001 0x15f42bd88a900ca 0x185431086350b32))) (q (q (w 0x70c05980d50946 0x30c07240658426 0x162442e8211004e 0x1c042b8863504e2) (w 0x71425d83230f8e 0x1bb434386e900f2 0x84c032864f0de6 0x2cc38c822d125e)) (q (w 0x64449240658e52 0x1e43e34191845a 0x2cc0c882708427 0x1c641168321125e) (w 0x15d2032c72900ca 0x225c2a040b38722 0x14d401941918002 0xc4c04883448647)))))) (q (q (q (q (q (w 0x19603286448a6b 0x1942b7c3911285 0x10f41f183f680cb 0x15ee0c9890a8aeb) (w 0xa7222cc2f308b1 0xa0c14f429d8506 0xbc617883c0853f 0xc7a149c2810525)) (q (w 0x4c0ac431f850a 0xf06179845682b3 0x2720abc01302ad 0x4404d409d8022) (w 0xbb6176830e8137 0x2102012c00f0049 0xbcc44d430f8506 0x115e10288c085e7))) (q (q (w 0x6a14dc00d0535 0x1c00e401b800e 0xa3e13c828e803b 0x112a1ddc2e90775) (w 0xbac223444b85d6 0xc0e1728302888f 0x532224c2eb0891 0x2404b414d8016)) (q (w 0x52e005814a812f 0x76a2bec2071071 0x73443445898392 0x16b60e688748b33) (w 0x205a1bbc31d06ed 0x7fc48145f9840e 0x149600385248c13 0xaea30cc27f11c5)))) (q (q (q (w 0x73443e42bb85d6 0x96601b82588c67 0x20a231ac00911b5 0x7f442c47059242) (w 0x628c80008e2f 0xca28cc5330065 0x14dc019452f8a5e 0x1a629d80688067)) (q (w 0x1202299c60b0901 0x184424045378c1a 0x120630784808a77 0x17ca2d4c6070b51) (w 0x181c30245f38c0e 0x16ae2f285aa8c0b 0x1a22e5c5e50b95 0x18ac2c540698bca))) (q (q (w 0x14ce31585328b17 0x14da2d3c61b0b4d 0x188c29745378c36 0x166e312859a8a5f) (w 0x14422e8c6250ba1 0x189443b45118c4a 0x168630985a08bcb 0x150a29fc6130a7d)) (q (w 0x184c2b145438c26 0x14ae2ec852a8ac7 0xca000c5d90001 0x163c29640338bb2) (w 0x155e2c785568a5b 0xa2b0c58f0ac1 0xaf400142818502 0xa161428002857b))))) (q (q (q (q (w 0xa161c2c30005 0xa0c001427784ee 0x163e32c80028507 0xa2ecc7270005) (w 0x197416240038e82 0xb9c13d829a858b 0x181e33287288537 0xa7a14ec2ef0539)) (q (w 0xbbc187429f85de 0x9de32d827685df 0x163a141c0150505 0x198c2ec430f800a) (w 0xb1633282c48b1f 0x1cd21bbc4cb06ed 0x19f400145d98ce2 0x182e11386328007))) (q (q (w 0x16ba306c49b0fd1 0x102307c515084e 0xa0419d46118c0e 0x76230dc48d0c27) (w 0x70c0ed46238386 0x18ae246833a8c4b 0x8ec02080cb042d 0x1966243883c8c67)) (q (w 0x8840d481b50c65 0x19760e385148c67 0x19960e6824d1089 0x74c393c7890afd) (w 0x9aa394c1c30c4a 0x176a39ac1b10406 0x89c3ea45db8a72 0x2e40ae80ba8e83)))) (q (q (q (w 0x2e60a381dd010a 0x5760cf841d1011 0x1cbc3ac866b0f51 0x1f56244833683bb) (w 0x15523ebc48309d5 0x724467481786d6 0x42b4816e9053 0x20e61ee87308003)) (q (w 0x111a41ec2f71011 0x34a420c0330bf6 0x1e40e940d38186 0x188c21c8938908b) (w 0x1fac27b485989ee 0x21a618b832a90bb 0xfe243ac22f10a1 0x10f427b487787c6))) (q (q (w 0x225e142848e90fb 0x130412f87e510f9 0xdec1c185b29137 0x6360c683c09183) (w 0xd0a46dc1fb0955 0x21f2471c4f50fce 0x1304438490b8982 0x1dc1c3832a923f)) (q (w 0x24ae3ce83309243 0x248249cc5c30a91 0x207413049218f3a 0x2400380a6927b) (w 0x251e21787389287 0x1e449ec93d0f8d 0x125446d4949901e 0x9bc12081a29297)))))))) (q (q (q (q (q (q (q (w 0x253e0fd894d84ea 0x1192171c28705c5 0xf324a8c43b0836 0x10f427a495385ea) (w 0x255e1ab84ae92ab 0x1f9648f87e504c1 0x18e24a6c22f1299 0x17cc1fa49598a6e)) (q (w 0x130422084f692b7 0x13041da84f892bb 0x9f413f84d4876b 0xbac17484f492bf) (w 0x258e07784f892c3 0xcaa4b2c7e30425 0x2924b3c31506ca 0x98a4b4c10d01ea))) (q (q (w 0x434130496b823a 0x9f413c832c92db 0xcac166839692df 0x14bc2e783130fa2) (w 0x174c1cb452f92ce 0xb3419645178a2e 0xe0c1e442cd8656 0xb342f242f785ee)) (q (w 0xb9417483cc8b9f 0x17843fa84a68ba7 0xb2416383308bc3 0x25ce090826092e3) (w 0x25d625186210f42 0x25de4af81c90dd9 0xcac4bcc2cd0a2d 0x46c130497b92ce)))) (q (q (q (w 0x25fe32e85ae92fb 0xcb24c0c30507b9 0x16cc28d831700de 0x260e211841b07d6) (w 0x22b2225c5f70895 0x1792043c06f010e 0x103c0b745f78846 0x261608e851882df)) (q (w 0x261e4a1896f1011 0xca24c4c8a90c9d 0xe524c5c27d04f2 0x10ec27b43958b62) (w 0x43c04680a88b63 0x263e0db8064931b 0x8424c8c44307e9 0x12ec3ed40eb81d6))) (q (q (w 0x3ae07582609327 0xcb24cac56b09f1 0x16ec1944997862e 0xe1448849998c5a) (w 0x26762b584a29337 0xe44488499f920e 0x1f161c287c49343 0x247c3f5c7eb119d)) (q (w 0x16a42de49a38392 0x269e24888b4934b 0x16124d4c5ff08cd 0x266427049ab8b96) (w 0x16ca4ccc31506fe 0x84420580c50aae 0xd5c1f040c5841e 0x1ff4231440b8612))))) (q (q (q (q (w 0xec427a455789be 0x26b621c83f48ffb 0x149a2ffc5ff08c5 0x1442293c28f0b36) (w 0xc6c3cd41cb8396 0x11e427b431b8632 0x26be03a81d28b37 0x16ba2c1c5f30b05)) (q (w 0x73442d45a18b42 0x1e243ce888890b7 0xfd422e82a89363 0x16dc2de85ed0b52) (w 0xf8c14c88e50fa2 0x7ec25649b38516 0x6f40d649b5892a 0x26de03d8728835b))) (q (q (w 0x26ae46789ab0a69 0x14124dcc18f02e9 0x9820cac195032e 0x14dc31641978222) (w 0x26f624683369377 0xa4a4d6c9ad0a05 0xb5c14949bf9096 0xe7c27549c1866e)) (q (w 0x27162e585f49387 0x12b24e3c1170149 0x13542b849c9869a 0x1f863f080a49397) (w 0xca24e6c1150656 0x1e439448339066 0x27463ce85c4939f 0x274e189832b0686)))) (q (q (q (w 0x9d24eac4c909d1 0x276609c89d78372 0x18e41a184770ff9 0xfd42fa85f10b96) (w 0x2776090826293b7 0x13aa4efc79d0655 0x74a4f0c4cb073a 0x7fc25549e3903a)) (q (w 0x279e10484aa93cb 0x27a61a2847710e1 0x25cc2c885c30ff2 0x27b62f683f493d7) (w 0xcda180c3011079 0x12fc404439d873a 0x27be0cf8262907b 0xaa41fa85ed0b45))) (q (q (w 0x27c618983428b47 0x236241ec4bd1079 0x1c7419448d98382 0xa261c1828905ee) (w 0x11040cf89a909f5 0x26a604e80be85ef 0x27a238ec71d0795 0x16142c085cb0c72)) (q (w 0x21f423a83f493d3 0xf1e1e3846693e7 0x25ca16bc2d70529 0x202c31249e393c6) (w 0x27d617d83cc9017 0xd224fbc1a304d9 0x25140f749c5938a 0x125410084ae928b)))))) (q (q (q (q (q (w 0x232e21e88ca93f3 0xca2464c43d1191 0xab2151c5e30546 0x17c04b49fb8532) (w 0x217e42f889293fb 0x177a468c42111a1 0x269415745df93be 0x277e3fc8906934b)) (q (w 0x2022314c62909c1 0x12ba4ffc4410876 0x12dc26f4a0186a2 0x67c0ae88091407) (w 0x107620e8a0282bb 0x1384422847711f9 0x235a47ec07910fe 0x18c431687e30b76))) (q (q (w 0x200247ec07911fa 0x24944fb4a0383fe 0x25124fbc1390252 0x74a4a2c0f901fa) (w 0x1464288865d00da 0xde419b4a058a62 0x12543df4a0780d6 0x282623a83ec8f7f)) (q (w 0x16f24d6c3ad1359 0x41c05b4a0b8be6 0xb441be85ae941b 0x1382507c4e109be) (w 0x21743114a118972 0x100c1fe81470872 0x284e037851090bb 0x2a250ac82707d9)))) (q (q (q (w 0xa6448b4a178122 0x11fc1a34a198122 0xf7c1b687049437 0x9402880530816) (w 0x14e1ab8309056e 0xdb60e98a0709c1 0xd9416884070729 0x224c270890709ee)) (q (w 0x160403a87c10c72 0x24446787290afe 0x11b22c0c1c3096a 0x18542524a078366) (w 0x9b44a282f2943b 0x2516121849904de 0x11a250fc1351261 0x2752022c045008e))) (q (q (w 0x4a402049d58852 0x1c40e94a218272 0xfda511c65d0a22 0x1e12512c1850306) (w 0x7f44244a2783fa 0x28a61c388f89093 0x28423c7c78f1125 0x1d444743818702)) (q (w 0x144c0644a118716 0x10404c81f28193 0x80c0dc81ab124a 0x3261b580c88083) (w 0xf220f9c3e50f35 0xc54196451385f6 0xfb24c1c3eb1306 0x28b61968a2b88f6))))) (q (q (q (q (w 0x28be25b841f09bd 0x73e16281cf112d 0x128a02bc0f700ad 0x11ec47140f7932a) (w 0xa641d889db08ea 0xd0c23b84f4932b 0x17c431c85f50b96 0x7ae41881ea8be3)) (q (w 0x23d22fac2830fd1 0xe2c31447e9896a 0x1ec03a86929063 0x276e1c8892c91eb) (w 0x13461de84d10a0d 0x1e0207fc0ff0135 0x1ea2518c4990762 0x606091820f0302))) (q (q (w 0xf2a519c02102d5 0xeb449345df8bbe 0x28d62288504924f 0x11ca51bc23704d9) (w 0xa0419a4a398616 0x28f616c82949477 0x256251fc37909d5 0x2566260891f0392)) (q (w 0x203a520c7cd0e85 0xe1c2ef4a438976 0xb6423945df8236 0x111427b4a45852a) (w 0x28ce0dc8a32948f 0x1992524c0ff03dd 0x4c0f84a4b81fe 0x270419c4a4d8022)))) (q (q (q (w 0xfb42f584e49383 0xce419b828706f2 0x290e52184de866f 0xa6404889c507e9) (w 0xbec4d288b6938b 0x1dc46a49a58516 0x13d246ac3130722 0x4140f64a4f896a)) (q (w 0x11dc1a1410583e2 0x283a528c3b110e2 0xf8c4664a53945e 0xbf409183ce919b) (w 0x29563e084e485fb 0x288252bc43d1329 0x2966136826f0356 0x203a480c22f1201))) (q (q (w 0x29244534a5b8982 0x9240f64a49839a 0xa7252ec1cd029e 0x17fc27d429d802a) (w 0x297e1c288fc8bff 0x26a2530c4910e85 0x271a01bc037003e 0x10ac27449a98122)) (q (w 0x282e505832c94c7 0xc4c14c828b07f2 0x20cc45e4a6587c6 0x13a4275841906f2) (w 0x2732419c28b0906 0x161c29d49cd8722 0xa7a533c8cf0a77 0x54177429f802a))))))) (q (q (q (q (q (q (w 0x28c624a8a3085df 0x255a4a3c9470db5 0x124c20249578926 0x29a6104889e880b) (w 0x2662535c1c5135d 0x293441749998972 0xc6e13e831a905f 0xc0249dc2e91275)) (q (w 0xbac4ff430185ca 0x27de11689f693ff 0x25ea4f5c3b113d5 0xba4297497b85d2) (w 0x5760d0815c8a5f 0x189c536c7f910e1 0xe1425a84e114df 0x29ce269880e94e3))) (q (q (w 0x12a253ac49b0be9 0x1dc4e642ef85de 0x25ee4b7897a939b 0x21ba53bca610951) (w 0xc4c47f4a7986b6 0x49253dc38700f6 0xe242724937926e 0x277c2c84a7d884e)) (q (w 0x105407849df92e6 0x135c066821a81e3 0x29fe0b8817a89af 0x2a0610281bb04e9) (w 0x28b22fdc0330bf5 0xb542364a838516 0x8e410b42d588e2 0x1be03788688473)))) (q (q (q (w 0x260a542c0790655 0x21fc0e9498380f2 0x13aa543c7890f82 0xa7216ec4e905ba) (w 0x21c437b4a8986ba 0x2a360e188ce9517 0x1fe4547c4b510e1 0x2a4e26688049523)) (q (w 0x27f23c7c78f0941 0x2920c8c0730322 0x18dc27b45738ae6 0x2a5e14586f0952b) (w 0x1e8a54cc7b103bd 0x297c3b7481d903a 0xa723b7c7650d2e 0x280414e4a9b86ae))) (q (q (w 0x276411d8a58953b 0xd3453b49d98446 0x7243dc81d894b3 0x39e07386448f73) (w 0x56254fc1ff02c5 0x1f4c535415987de 0x2a861c589108fa7 0x1912551c19d04bd)) (q (w 0x220426e4aa580fe 0x220614584210652 0x342553c47712a9 0x3fc0f540d181aa) (w 0x109621284e481ff 0x273a554c2990685 0x4d439a4aab8122 0x2ab60d082648e6b))))) (q (q (q (q (w 0x18042314aaf8246 0x7fc3fd4601917a 0x27a61d889e89563 0x22c23dec4930f79) (w 0x7340f84ab38516 0x2ade1d58644956b 0xb261e582c90799 0x5a255cc08510b5)) (q (w 0x100a02ac05500b6 0x106c404405b953a 0x2aee3d383ec953b 0x2a4a4dfc9bf0669) (w 0x28bc3074a938456 0x2afe1628896957b 0x4aa560c4d30e85 0x181c11d412b8c0e))) (q (q (w 0x182e303860a8477 0x20ba44ec6071139 0x181c38b482f8c0e 0x21ce30388728e2f) (w 0x2492129c60704a5 0x181c31949258c0e 0x68e30381a28c67 0x6b24a6c6071299)) (q (w 0x181c4a741ad8c0e 0x28863038a20929f 0x1024fbc60713ed 0x181c02b40418c0e) (w 0x956303825480af 0xcf2303c60713b1 0xe7c4df49d986f2 0x17640a9805a9587)))) (q (q (q (w 0x276614389d880b7 0x2012562c7dd1565 0x27dc4a74ac7915e 0x27de00981ea929f) (w 0x27da0abc19502ad 0x251441a41958022 0x134c0e6848e906b 0x2a604280a8891f)) (q (w 0x21aa4a2c2f50559 0xb14140486b839a 0x2b261c888fe93ef 0x86a565ca6b101d) (w 0x9344074acd8456 0x2b460a78610959f 0x7d2569cab70005 0x5d256ac24d039a))) (q (q (w 0x131c41a41758866 0x2b5e1ad8ab0906b 0xce20c0c1110301 0x94c38b4ad98502) (w 0x131c2824253949a 0x1e663cc87308e2f 0x184256dc22909d1 0x67c12f4add8266)) (q (w 0x1c8c3a287a895bf 0xde43964ae18cbe 0x4fc09686108e5b 0x54c020816895c7) (w 0x114e267845295cb 0x2122573c0610301 0x222c00d48498046 0x4cc4174ae98556)))))) (q (q (q (q (q (w 0x2cc23f870a95d7 0x20c2059c07b096a 0x133444b4831896a 0x2c60588aea95db) (w 0x184410a815503d9 0x126c0e68a4d0c16 0x172c15141558196 0xc4c31b863b0f3a)) (q (w 0x85653886c683db 0xa151c11b1061 0x60412f460b9336 0x1c3e387880e8303) (w 0x19a24cdc45b128d 0xb6c1494aeb80fe 0x18543fc891e85b7 0x2a3c3674aef894e))) (q (q (w 0x128c548861495e3 0x2bce48f87149523 0x128c30a87f915e1 0x129c3d5897c95e3) (w 0xa6c16385a08f57 0x171c1e484bd097e 0x170c1d8887114a2 0x187c2f186150ff2)) (q (w 0xf260068916858f 0x9ec52845a18012 0x27c257ac7f90b86 0x19c3c54af78762) (w 0x1462033c9fd012e 0x2b1a04bc10b0232 0x29d43604ac78466 0xe1c03d892c95f3)))) (q (q (q (w 0x1e844be864495f7 0x86257ec4a30c42 0x63e12481eb031e 0x98422281230645) (w 0x19c2a2819709f6 0x1e8430a87f9032e 0x27f2124c4a30c42 0x20f419182cd0a8a)) (q (w 0x1516124888c8647 0x1fe457fc91f101d 0x21b2580c4a30c2a 0x341a44b03899a) (w 0xa643554b058012 0x2a4c5804b078d66 0x92612483449603 0x9ec13e83b10685))) (q (q (w 0x2c2e10089029613 0x235e3c4879d11ad 0x2ca56dc4cd15b5 0x14cc54a40b38722) (w 0x1dfa54ac3e70886 0xf141304b0d94e2 0x1c4426080f6961f 0xc841af4b118eee)) (q (w 0x2c5651486b29627 0x2c5e23a84f307ed 0x2dc0358aed0e1d 0x922058ca4d0162) (w 0x92625186150b86 0xe1c1d886430d5a 0x7540838a4d8796 0x2c661d883130bc2))))) (q (q (q (q (w 0x2dc03585df0c89 0x2c541d883131632 0x8c0fe809f0162 0x95c0c581688163) (w 0x78e0e681e30317 0x177e0ca8ad103d5 0x7f4099812703c6 0x1c3a0f1c6c10046)) (q (w 0x7f40f180b700d6 0x78e0e686c10046 0xe1c568c5e10795 0x78c1d886450236) (w 0x1cf43608af90162 0xc4c12440b19626 0x184400286630762 0x62c0f1c1d50b32))) (q (q (w 0x4cc09385df03ce 0x2c4c01181fd013e 0x1f5a093c0b10d82 0x121c0f38acd01be) (w 0x2c40b3822b0906 0x2c4c0118127016e 0x1ac38786c103fa 0x8c0fe8127016e)) (q (w 0x21b206fc6c11626 0x128c1638b1106f2 0x37c399875b0762 0x120c58982a115f2) (w 0x1ac50640b18162 0xec42f08a4c81bf 0x111419141278626 0x1e741a284f909f6)))) (q (q (q (w 0x185430b85c30ff2 0x1a9c32186ad0946 0x49c08881230236 0x2c458a83130762) (w 0x1cf457c81d5013e 0x18542e1888c8163 0x128a093c4a30762 0x79e446818b8a16)) (q (w 0x1cf40588085024d 0x2c4586860b0163 0x7c09980b68163 0xc8e14286128493) (w 0x170c392829914a1 0x142e25186150ff2 0x1e84549897d0d65 0x1d8c58884a30c42))) (q (q (w 0x17860588af90a16 0x8441308ae704bd 0x185431084310f42 0x1782309c1c50982) (w 0x178605886a90762 0x1fe427c84770689 0x1aa625186150b86 0x11dc27c486d8762)) (q (w 0x21b6042886c941b 0x87c11382c31371 0x7bc065883f0906 0x9240ca81eb0bbe) (w 0x19f20f7c1cd03fa 0x92c308821f933e 0x1fc124859903de 0x110c2a341ef83fa))))))))) (q (q (q (q (q (q (q (q (w 0x19c168837d12c2 0x224c49984b5149e 0x1f045848af3032e 0x185c2e187f90f42) (w 0x2c4425186150c42 0xa8c35940678d52 0x19c0f7850b0ef2 0xd7c1d881d5013e)) (q (w 0x19e2f086c115f2 0x2024091895308d5 0x10e422187650832 0x255452381971126) (w 0x1e843e085e3149e 0x187c1c4837d0ff2 0x244430a86210c2e 0x1da41d884b50946))) (q (q (w 0x1d8c3aa86670e56 0x21b403341ef86a6 0x2c457c85e103de 0xd0a033c7190e7a) (w 0x2c63fc85c3141a 0x1cc20f7c1ad02c1 0x172c57b406780ce 0x92e48f82990c76)) (q (w 0x1202033cb0b00cd 0xa8e1f188cb0be6 0xc4c1458a0b1195 0x19e033874286bf) (w 0x19a2235c23302f9 0x46c35b44819526 0x18543fc890704c2 0x2bb2285c6210f42)))) (q (q (q (w 0x1443084547839a 0x73405e80bb031e 0x1f8c30987c68bc3 0x182c33446138c42) (w 0xc7e1ba831e8c17 0x8cc1d587d509d5 0xc2c15b437580fe 0x199e52b87248757)) (q (w 0x1d3c3b3824b101d 0xa6405886148497 0x170c2a246a98946 0x185438486530e1a) (w 0x15161d884a315de 0xf40ca8ab504ad 0x1c2600880130076 0x2c1a170c02305c1))) (q (q (w 0x1fe43d08a5112fa 0x128c30a86210b86 0x151c57f470d8e7a 0x151e25186150ff2) (w 0x1b9c308842f0e81 0x8ac3bd887b035a 0x295c0e68a5d099a 0x151c3bb874f0496)) (q (w 0x2c0437341ad83fa 0x1c240d6806706ea 0x6b638686c103fa 0xb821bac7f1093d) (w 0x1b040fe81ad0e12 0x63c56e41ad80ce 0x120c243887b017e 0xd2414c87468a8f))))) (q (q (q (q (w 0x78c3ab46e7911a 0x27c115887b031e 0x2fc0998483090e 0x63e36081fd00ce) (w 0x166404283b10dcd 0x7f4115887b0c22 0x7c0078483090e 0x166603f88e883c7)) (q (w 0xa6438381e3031d 0x1b9c48f80b1010a 0x18543fc85c30762 0x2f20f1c6c10946) (w 0x20fc03585e1001e 0x1c443e880850456 0x1d2c309828b024e 0x78c337875b0ec6))) (q (q (w 0x185c2e1879d1612 0x120c03384a30c2a 0x1f5a0f1c6c103fa 0x8ac2db832906f2) (w 0x92c14583130162 0x1d3c3b38a310532 0x1d920f1c1e30eee 0xd1423b895503de)) (q (w 0x21400881e9111a 0x7f4115818f10f6 0x1b040118483090e 0x15141d887f90b86) (w 0x18540f181d5013e 0x19c42a3418f8946 0x49c38880850456 0x19bc3ad87630c26)))) (q (q (q (w 0x18542e18b09031e 0x8c0fe80670946 0x166439e86c103c6 0x2bf40d6848500ce) (w 0x1c643608a750e7a 0x20bc2468ad8824f 0x1fc0fe80bb0492 0x19c384860b10da)) (q (w 0x2ee09386c103fa 0xa020c7c1270c15 0xce40fe80bd0022 0xa0205ec48500fe) (w 0x1fc19c80bd001e 0x19c05d8485031e 0x142c251407f8d82 0x1cf4093807f0762))) (q (q (w 0xd1203fc7310e32 0x1fec03f40bb954e 0x19e03386c103fa 0x1fe41fb847512a9) (w 0x19c3a1407f8bda 0x2f614586dc80cf 0x12f44c482eb1081 0x49e07b888509f6)) (q (w 0xb1c2cf83830bc9 0xb9c14d84bd097e 0x1fe457a8af710e2 0x63e25186150b86) (w 0x6b62de84751575 0x24da0f1c4b310b9 0x1334407404b8096 0x244f488a883d3)))))) (q (q (q (q (q (w 0x92626684ea83df 0x77a125c0670ddd 0x1e8a14dc0090016 0x207413042c780f6) (w 0x13a21fbc07b0673 0x1f9c27d450b928e 0x151617382eb15ee 0xca22a3c23310a1)) (q (w 0x1cc43445998b6e 0x11dc144883c8b3f 0x16f627d84f90882 0x27fc17b8a9d0bfd) (w 0x17860a3862285ef 0x21622ffc9e90c49 0x1fa305c57f0c6e 0x1884253407f887a))) (q (q (w 0x17f417c85388c27 0xfcc18084470576 0xd0c27d83cd0312 0x1fe42f181d90766) (w 0x12f425f87b10b86 0x185430f847908ee 0xaee1d884a301ee 0x18943d180930a79)) (q (w 0x144a17cc6470d7e 0x69c53f43018762 0xbac17484fa834f 0x111e0398996879b) (w 0x13ec44283f303b1 0x1ec41d8818f15ee 0x128c30a87f90b86 0x6242de8126831f)))) (q (q (q (w 0x2bdc27d81230532 0xec415d818f0766 0xf343d8829b0b86 0x2bd425186150ff2) (w 0x128c30a87b10c46 0x982033c24b00ce 0x1cf2093c4c10302 0x19e334871900ce)) (q (w 0xa6421c84050dc5 0x170c3fc8af709f6 0x28fc19441818762 0x17840c0418f8b6e) (w 0x1b7405e818f0f62 0x10142ec40bd8626 0x13ec0a3843907e6 0x170c3fc862315ee))) (q (q (w 0x6061d88a890f62 0x27d41bd812305ed 0x1ce417d82890602 0x6042ee82770e4a) (w 0x2a241ae80bd1046 0xc4c26681c303de 0x17fc04a83b10a8a 0x1e842c68126817b)) (q (w 0x2564049863d04fe 0xc4c2ff891f0a8a 0x2f440781278762 0x19a05ec1c303de) (w 0x19c05e86c110de 0x7bc09340678496 0x8a435040bd8386 0x2f440781278456))))) (q (q (q (q (w 0xfda033c0670496 0x1c6412580670236 0x8cc36f40678cd2 0x19c5388002817b) (w 0x288c28c40678cd2 0x17c29e411b8a62 0x2bd43d0862512fa 0x1e2c30a86210f62)) (q (w 0x1cf40e181ef0946 0x92c0338321013e 0x6041aa886e8303 0x19e38c80670d82) (w 0x24da0c0c31d0739 0x19c398418f80f6 0x74c075818e80cf 0x1e843f1858d04c2))) (q (q (w 0x226c31e81a1033e 0x27ca0f7c4c11216 0x92e21e85ed0ff2 0x2b7c024810b0235) (w 0x188a15dc25f04c2 0x1ec43fc84d507e2 0xdfc30742f78386 0x1e8c449893300e6)) (q (w 0x2a5417b85710c4e 0x241a18ec4b50386 0x1fe417b8625067e 0x1d0a17bc4b50f62) (w 0x60c3d4406780ce 0x97c13086230092 0x1a2a19fc62500be 0x9f413c872b1162)))) (q (q (q (w 0xfc6033868c873b 0xfde23b84bd12f5 0x10162c887f91109 0x2a7a289c43309d9) (w 0xa34198453982a6 0x164423c8a6c8a7b 0x48403c826113c6 0xfc6334873107e2)) (q (w 0x25fa2a2c0910bfd 0x1e2454381d306fe 0xfc61f887188b1b 0xc0c00e852d0b69) (w 0x2ac0238971054e 0x13aa023c331079e 0x1e7446e41e983d2 0x54e0a985d8854f))) (q (q (w 0x2372181c1210fc9 0x6cc23943cf92f2 0x16d62f185d28a5b 0xfc22dec0890aa9) (w 0x174e278825b0642 0x230a2eec1850f0d 0xdfc27045e18936 0x17fe1898aa88bfb)) (q (w 0x21f2279c4f307e9 0x18342ec46e3933a 0x24140aa80e28c1b 0x21dc46c84d482ab) (w 0x2c2373c5ed07c6 0x2c623a85ed09e6 0x28b2279ca2b065d 0x137c31685bb0bd2))))))) (q (q (q (q (q (q (w 0x1162384c4210516 0x10a623884730852 0x7ba14ac84b0529 0x1f0c3ed41ef838a) (w 0x1f0420e858c8e1b 0x23f41c680790b1b 0x1cae076833e8e23 0x996132858d0b25)) (q (w 0x1f042c6c4211125 0x3bc0d089368e83 0x241c12f82610882 0x18c43fc87a109ee) (w 0xfb23aac4b50c4e 0x97a3bbc27904fe 0x89c0aa477b88be 0x1ea6086898482ab))) (q (q (w 0x102a3eac0ef126d 0x9840ce81070e0a 0x1c16184835704be 0x1c14083839b0815) (w 0xbbc029440b84c2 0x1254459405386ae 0xbac17488e28e0b 0x102a3ebc31305ce)) (q (w 0x4743c347db8f42 0x1f9e0e3860e8fcb 0x18b44228893145e 0x1fc62e085bb0fc6) (w 0x1a043fdc3a71605 0xe9c11984ee903b 0x20f63ce88b8905f 0x20fe40787fb0d55)))) (q (q (q (w 0x232a420c3130a65 0x233a3fbc87d0fee 0x28c157484b8b0e 0x13da051c28b0e12) (w 0x12d444986270ff2 0x1d52157c43d0842 0x1fe44b085a10166 0xf0c44986270b86)) (q (w 0x2ce21084b50ba6 0xaee3d087e30575 0x2024146838f065d 0x9840d0819f0216) (w 0x74c3cb859504be 0x11e423b84bd097e 0xaec2e0863d10fa 0x2cc001432f80f6))) (q (q (w 0x28143d48aac8167 0x19bc39988450cba 0x1c260e18844871f 0xe3c4ab8a030de2) (w 0x110423080ef0146 0x13dc483825f04c2 0x1e843f185a712c2 0x189c318862d0ff2)) (q (w 0x12d436085d31126 0x28e05982af0842 0x1e43d1864f1409 0x11040d0810d0eee) (w 0x258427b825f04c2 0x1fe43d087e30bd2 0x224c31386310c5a 0x28c0ff8421096a))))) (q (q (q (q (w 0x2ac2051c0b30d82 0x26cc3a8438f86ae 0x21f23aac079071e 0xfda428c1c30fd6) (w 0x233c4db857f0f3a 0xfde0e180790122 0x21664d585d30786 0x1d5437f81c310a2)) (q (w 0x25ea3aac6c10ba6 0x26dc2bf88518f3a 0x10ec1898091119e 0x174c1e184f709f2) (w 0x70c3f581c300f2 0x280c37f81c310b2 0x2cc05187550ef2 0x2b5c34b40a38d82))) (q (q (w 0xc72059c6c10ba6 0x1cdc3ae86730626 0x10ec05986fa8877 0xd6c10488fb0eea) (w 0x2ce36085d30d2e 0x1e9c3168abd1179 0x222422385770f2e 0x1d3414589990fe2)) (q (w 0x19cc36085d3071e 0x1bea21dc7370eba 0x182a21dc43b1556 0x280c37d87a30f12) (w 0x1e421d87750926 0x28c3be84b50166 0xfdc4d540a38d82 0xa7442e40b38386)))) (q (q (q (w 0xc7434a8493116a 0x12d430486870626 0x29e4348868b0c7e 0x1b9a18ec5d30d82) (w 0xfde14c85c31032 0x291221dc6090d81 0xc24158881502be 0x22e41fb85b68aef)) (q (w 0x272c109460b8626 0x70c3764673838a 0x22e43e5800b0fe2 0x1e425a828b14ca) (w 0x1bc2373c8fd06fe 0x1f5c37387559556 0x15dc46f46e7896a 0xc8414f86e706ae))) (q (q (w 0xfbc18e86c10ba6 0x1fc43e8443b8876 0x1d2c14589990aef 0x237c3ad866f0e66) (w 0x1b9e03c81ff1406 0x1f5c03c86ed0aed 0x15de47e837f096a 0x13dc0c2808d0fc9)) (q (w 0x15dc12f862504c2 0x15fc2e286370b42 0x1f5c14589b10b26 0x201c37c4577896a) (w 0x1e9e3aa8aab06ae 0xc74373845b0aee 0x28c21d85d30d82 0x182c05885b68147)))))) (q (q (q (q (q (w 0x1d4414c8ab30163 0xc4c24a81ff11be 0xc7653c869b00f2 0x1bfc0e180b314cd) (w 0x1a6c1e183e3063a 0x174c360831314f2 0x15fc1f28850863b 0x233c4d58a67136e)) (q (w 0x1bfc0e180b30122 0x1e418e87791406 0xf0c051869b0626 0x28e2e986c114f2) (w 0x174c3608a790d19 0xac424182948167 0xa561ab8309116a 0x22e218ec357100d))) (q (q (w 0xf9608a80770fc2 0x7bc407832f1039 0x1a5c31f868b0d22 0x1ec1af443b8786) (w 0x1fec11486a10dca 0x1ec11986b486bf 0x71415187cb0dca 0x20cc1af880f0982)) (q (w 0xd6c10484ad0626 0xa2c2e986c10876 0xa6405888b88547 0x1e4360849503fe) (w 0x1802058c0a30546 0x2ac56d82a50832 0x10f446481150da6 0x1fec03c86fb0d46)))) (q (q (q (w 0x17bc37d890b101e 0xa2c4d886370a96 0x26c42e280b11432 0x174c051828b0546) (w 0x1fec19786aa8163 0x1c8c32f87450ba6 0x203c26086728547 0x1d3434783130546)) (q (w 0x174c360838f0e0a 0xcbc41f42a387c6 0x1d1432f872303de 0xf0c21d88670e9a) (w 0x7bc55586ee83df 0x2c42e986c10546 0xaec35940b18146 0x1f8c109880f0ff6))) (q (q (w 0x1dd403c88b90b82 0x1a543ad866f0e66 0x1a1a0f7c7051406 0x170445c42a394f2) (w 0x1a0447a82a58576 0xc8431f868b0d22 0x1acc03d82a4865f 0x23ec3ad866f0e66)) (q (w 0xa96197835b0412 0x1dd434b82091001 0x21841198684865f 0x29e434a849303c6) (w 0x174c360829d054a 0x7bc151832f0542 0x23920f1c5d30d82 0x11f412f84f708be))))) (q (q (q (q (w 0x17043f1884508f2 0x164c03c86fb1172 0x2aac14589b10c6e 0x174c36081ef03c6) (w 0xe3c501874a83c7 0x1a5418e868e83df 0x219c47d874a8547 0x1be2152c35b0412)) (q (w 0x1e9c151432f9556 0xa8e2e986c1054a 0x174c05881e303de 0x168a058c0a30d82) (w 0x213c23682f50872 0xa64342842f0366 0x24ea0f1c28b07c6 0xaa422184450596))) (q (q (w 0x23942ff83f51116 0xa2c1f186ed0532 0x17142d28a190b42 0x78c03c89b10bde) (w 0x1d5434741e38516 0xfbc14f81e3052a 0x2c43048a790642 0x78e2e980a30d82)) (q (w 0x7be3d187dd1171 0x1b4c14ac42f15b5 0x17043f18213101e 0x7bc152c0791172) (w 0x78c15180b300f2 0x28c36080b10c12 0xf3a058c73d0147 0x110429740b388ee)))) (q (q (q (w 0x2ca0f1c4f709f2 0x1762151c4bd097e 0x1dec3c942f58936 0x13dc25086210f42) (w 0x12d425086150ff2 0xf3e08e8aac86bf 0xd7e39c835f0161 0x92c23c834103b5)) (q (w 0xd7c001424b89f6 0x67c0c781d28683 0x98423c80ef0342 0x1f8c27b84fb04be) (w 0x185431087f90f42 0x174c1e1843d0942 0x98439587a2831f 0x1ec43d087e30c4a))) (q (q (w 0x2921afc6150c42 0x76a21dc11500ee 0x4543d741cb8396 0x13e44b481e2888b) (w 0x14be0e381d283c7 0x17842ec457780e6 0x1ddc15d45a383fa 0x11e427b845f0b42)) (q (w 0xf3412f807b03a6 0x1fe43d087e3104e 0x185431086170b86 0x182e051873d0942) (w 0x14541f6828d0b5d 0x12fc27d857708be 0x258c0778475097a 0x6840cf86bf126e)))))))) (q (q (q (q (q (q (q (w 0x1e841e1825f04c2 0xf3430b88270fc6 0x188432386150ff2 0x174c051873d0942) (w 0x2a6c17740ef8c16 0x117e217800285df 0x114a339c1cd0ddd 0x12644354453892e)) (q (w 0x1a1624c8ad48d03 0x1cc2348c4910e2d 0x12642474695873e 0x17d624385f4891f) (w 0xeaa34bc4cd1599 0x73443d43ab8042 0x94e0fe82528d43 0x12a0f9c27f03e5))) (q (q (w 0x7dc572404b85ca 0xa8e25a82a285cb 0x1602359c29b1131 0x131c43145819556) (w 0x94e24c82528d6b 0x1f52172c49b05c9 0x1b96130825f0092 0x3aa373c0f3102d)) (q (w 0x13040e284f90202 0x2c5a075c9370dca 0x21f40c784fb0016 0x1fe41e685ed087a) (w 0x2232080c4a10c2a 0x63e372893701da 0x67c0d082610c96 0x248c482471784be)))) (q (q (q (w 0x19c43728611110a 0x1c92395c3cd0cde 0x21240aa806b1172 0x1a8438b85ad0e56) (w 0xf340808645074e 0x170c3fc87e30f3a 0x128430a86210c2e 0x97c130819f020e)) (q (w 0x1cf426681fd0786 0x174c051868d01de 0x116c1a0860b024e 0x3be051873d0b2e) (w 0x40626086e509f1 0x203c33b875f01d5 0x192c08040eb84c2 0x1a92093c3cd0daa))) (q (q (w 0x4061e686430202 0xf0c1308653031d 0x8420aac3cd0ba6 0x13040e287c701a6) (w 0x4041d3823302aa 0x170c3fc87e3024e 0x128430a86210862 0x3ac13081070682)) (q (w 0x3bc12f81a1033e 0x116c2e983c30c16 0x1b9c10840d38146 0x1cec26081c509f2) (w 0x15dc051880f0cee 0x1fe43c487f50946 0x16442c985950862 0x182c07780d301d7))))) (q (q (q (q (w 0x10f4125887c81a7 0x108c27940ef8f62 0x3bc0a64101851a 0x1ec431187f901df) (w 0x1e8c04b85710ac6 0x28c37e86770ebe 0x25e0cf807b01a6 0x1e8c376864f0575)) (q (w 0x34c25086210fc6 0x25c4ce83cd00f6 0x2c204bc25f04c2 0x25c2ca87f50946) (w 0x34e06986ee812f 0x3b44b1847903b5 0x3b4025846881db 0x185430e87b10c0a))) (q (q (w 0x12fc2fb404b8942 0xcc2b280ee824f 0x53604b864481df 0x12a077c7f901dd) (w 0x8ac1d384cd11e2 0x1fe406987b10536 0xd0439e84a10c2a 0x174c1e180970146)) (q (w 0xe5c4c5404b88b6 0x12fc16585d10b66 0x119c2ae8561097a 0x110409284f708ca) (w 0x98c076804b005e 0x185c3ce87b109b2 0x1fe41e6861d0c0a 0x34c0a684a10c2a)))) (q (q (q (w 0xf0c04b80a30e7a 0x12e22d83410ba6 0x1894311809501dd 0xf3402581a1033e) (w 0x18543d887f90536 0x34c051873d0942 0x12e051873d0b2e 0x9840d080ed126d)) (q (w 0xf343d8829b04be 0x1cf425086150ff2 0x34c05183c3012e 0x254409340d38ba6) (w 0x1c0c27b84650aba 0x25744f78441024a 0x34c0178031033e 0x18743fc8605079a))) (q (q (w 0x12c39e84a10c2a 0x28c2e983c3012e 0xbe04b804b01d6 0x233a025c45b0681) (w 0x25e3d887f90b36 0x12c26c82a303c5 0x1e7429185d30786 0x18543fc83cd0c2e)) (q (w 0x128c31087a1079e 0x148c4a1896f005e 0x128c30b879d0c42 0x13044bb404b805e) (w 0x111402540d38e06 0xbe01780790162 0x12e006800b07f1 0x312075c9a10005)))))) (q (q (q (q (q (w 0x2c433440c585a2 0x3b61ad80668163 0x3be2428483137d 0x364188853b05f1) (w 0x1e8c130893306da 0xbdc2b885910c4e 0xf8c3df86bb0386 0x13c412d832101da)) (q (w 0x49e34680b1096a 0x3b409388070d95 0x49e34684f104b6 0x13c412d8a7900cd) (w 0x27e2093c68d024e 0x3bc256414d81da 0x824001839f11be 0x96c03380ed0d82))) (q (q (w 0x49c34680b109e2 0x10bc41740b18e7a 0x25c49a81de81db 0x19a204bc0910f62) (w 0x67c3d440ef8146 0xd9418c8342824f 0x63e1d889de82ab 0x1cc20f1c34d100d)) (q (w 0x27aa125c0b1031e 0xe8451d42638122 0x233a15dc285051b 0x125425442cb9436) (w 0xc462c086f685f3 0x7fc4e44319831e 0xd9624a86470683 0xdb60f186090d95)))) (q (q (q (w 0xbac17485f107e9 0x12541a086be872f 0x68417f88d08683 0x3400382ac85ff) (w 0x110423083b9140a 0x13dc27c825f0eee 0x1f8c2d385e9079a 0x18c431687f90f42)) (q (w 0x108417f88930c4e 0xe043f34007896a 0x1f040e98893145e 0x1d413085930f12) (w 0xaec34f42ad822a 0xab41a686090c92 0xe5c058834106ca 0xbfe1b683e30532))) (q (q (w 0xd3417f8ab10d85 0x182436442ff81de 0x16d21a0c0b1031e 0x25843ac863b0242) (w 0xbfc1a04365896a 0xa4c169840885ff 0x6cc2548485066a 0xe8435142d3869a)) (q (w 0x1b4c37d82ad05a6 0xf0c2c086bb0c9e 0x1bb40e18a6685a7 0x212a1a0c27d04fe) (w 0x2584379863d0386 0x12d4003834105a6 0x1c8c2c086f0800f 0x1e1e180070e8a))))) (q (q (q (q (w 0x12d41b283410631 0x3bc05882ff000e 0x1d419c40078006 0x1d439442d3822a) (w 0x1ec42e182ca85ff 0x1b406242cb8122 0x224c42180f306d6 0x1f0410889070f8e)) (q (w 0x164c21887f90f12 0x3160e284b50b22 0xc6608a80751279 0x1a8c35386ad0b01) (w 0xd06242828c8673 0x12d42c8895f0189 0x1cf2062c319038a 0xc543854007800e))) (q (q (w 0xb441ca436586fe 0xe5e30486f486db 0x1d44be840513c5 0x28c3b243b98762) (w 0x10160518746879b 0x1ce2204c4f107e1 0x2443944441805e 0x119e03a839708c3)) (q (w 0x124c501885d0de9 0x11a626087f70ec6 0x1b7c0d9842f08d5 0x15fc2c5888702da) (w 0x11a41e68397119e 0x1abc3fd880f038a 0x28c20480b108ce 0x1d4405439784b6)))) (q (q (q (w 0xa741cb43cd822a 0xe5e20286c1000e 0x2b0a202c9a30ddd 0xd3425484850906) (w 0x232a204c397000e 0xee4351442f8b06 0xf3435843b98dee 0xee61dc80910a8a)) (q (w 0xf3619086090902 0x13e41b585bd0b11 0x26241088a8b076a 0x1ec421887f915ea) (w 0x35439889730b22 0x182426081c50772 0x2c420483cd101e 0x1cf41cb86c1000e))) (q (q (w 0xc4c5628212800f 0xed63e08550872f 0x1ae208dc1a10235 0x1afc156869f044e) (w 0x13da1e6c6c50c8e 0x159c0b7c88702de 0x67c29884310ff2 0x25b412f83cf0c4e)) (q (w 0x1b1432380c50aa2 0x12d41e6880f038a 0x14c39c86cf0162 0x14e00380b1013e) (w 0xf3636986d90b01 0xb4c376864f0559 0xf361e682270672 0x12d44b083b50c6d))))))) (q (q (q (q (q (q (w 0x5ba204c3cd076b 0x154431384310ff2 0xca0b7c1c5096a 0x189c2b487b11312) (w 0xf3c0cf855102de 0x714062896d04be 0xf0c1da8409101e 0x1c029838f0162)) (q (w 0xf0c1e64033896a 0x1c029838f0162 0x1e8420586ac82df 0x1bcc3ae863d05a6) (w 0xe3c058816f12c2 0xcc25a800700a6 0x1cdc2c086fa82df 0x1c1e180c50816))) (q (q (w 0x1f6c31e40c58162 0x8d406289610eba 0x12d4019816f101e 0x1c029838f04b6) (w 0x8a440740338006 0x2f435786df0632 0x14e01980a30162 0x200c03584610ddd)) (q (w 0x1b041c784a9090a 0xd5c01980b100a6 0x28c3b44033800e 0x28e13186fe80a7) (w 0x2f635382270db1 0xcc364818f0161 0xc2c01240c58d9e 0xcc1254025856a)))) (q (q (q (w 0x1cbc3ac831082df 0xd4455880a2831f 0x3140b7877300a6 0x14e01980070162) (w 0x28e278825b07e1 0xd4417c40c58066 0x1ac2062c007018a 0x1e8c03a86e10466)) (q (w 0x5bc393862482df 0xee20b7c6f70122 0x5bc181880f0456 0x14c01980b1018a) (w 0x14e1428a3a8067 0x27da062c62906f2 0x132426583350522 0xd5c1cf89c30912))) (q (q (w 0x28041c780a282df 0x1c360849503fe 0x8d615780028147 0x1de439985810df1) (w 0x28c1e182350eb6 0xd0419c42358162 0x193c37682ad116a 0x2c437f86510de6)) (q (w 0x92e1e1800706a2 0x1df439b875d0b01 0x64c146802a84c7 0x11c42098459086e) (w 0x3c0af829108e6 0x20541d582b1090a 0x98c18488df116a 0x2c427882350496))))) (q (q (q (q (w 0xd4414f86c10066 0x28c07783c3000e 0xec425a80c48057 0x1bdc37f86510242) (w 0x57e0c78772818b 0xac0af85450189 0x3bc1a880a30162 0x5bc398402b800e)) (q (w 0x13aa0c7c0070066 0x63c01542358d2a 0x28c377402b81de 0x2c40158545031f) (w 0x1a8c32882ba8057 0x193c37980b1055a 0x3bc1a880a30dda 0x2c437f80c5000e))) (q (q (w 0x1c07783510146 0x15140f1815e818b 0x28c01580ef018a 0x1514398402b8162) (w 0xcc0b780b1031e 0x1cf400380ef0056 0x76c0a48634800f 0x27b430a402b83b2)) (q (w 0x19c2e986928067 0xcb2051c4f104b6 0x185c3ce80b1921a 0x1a062c28b0942) (w 0x157c09240eb81d6 0x6140248963034a 0x12d427b825f04c2 0x1fe43d08003005e)))) (q (q (q (w 0xf0c25186150c42 0x3ae07580070146 0x15b409280310349 0x984024850f0ab6) (w 0x251c237403184be 0xf7c1d684fb0872 0x97c130819d020e 0x171a077c30906b2)) (q (w 0x36614588b901b2 0x49635580ed0db9 0x3bc27b818515c1 0x31423c81190216) (w 0x74c12f82610aee 0x316003802f00f6 0x42e32586d90061 0x3b435386430061))) (q (q (w 0xa2c22383c30216 0x3bc0924031805e 0x11040628031005e 0x1fe43d087e30f3a) (w 0x128c30a86210c2e 0x1a3407580070146 0x1e7406c82608063 0x128431086170f42)) (q (w 0x3161af84a28147 0x2a2018c0310cd1 0x25a42ee40a9802e 0x1a06cc4f709f2) (w 0x1fec32240eb888a 0x42e2e980eb01df 0x1c4c35280ed0da9 0xbc08580eb0426)))))) (q (q (q (q (q (w 0x128c31087e30ba6 0x12d43b040eb800e 0x1e44c3410b92c2 0xdfc1c68185080e) (w 0x12d4488889309ee 0x185c3e0879d0a46 0x18543fc80eb0216 0x984086825f0092)) (q (w 0x1c25186210f42 0x1e415180d88233 0x45408c867b0e7e 0xbc12f82610092) (w 0x148c3d085d30786 0x42c30b879d0c42 0x128c30a87f901d6 0x12e42fe402f800e))) (q (q (w 0x3661c684248093 0x123a075ca61112d 0x62c4f8410b863e 0x20240ae896a8233) (w 0x496024841d01b2 0x1d0a0afc2e713e1 0x2442b9416f805e 0x4920c5c0790e12)) (q (w 0x992092c5950c5a 0xe3403c811d0342 0x1974422418f91fa 0x1cc20d0c6310fc6) (w 0x297c3b841a594be 0x92e52f86f683c7 0x177a131c0490f35 0x99601c81ff0136)))) (q (q (q (w 0x105c085c10b0cc9 0x1c442e285fe851b 0x168449c89428523 0x57e174815e8547) (w 0x137c196841905c5 0x1f04422847908fe 0xde403c87890f3a 0x1e43c542ad91fa)) (q (w 0xad64958616855f 0xf0215dc3150655 0x2afa169c4170326 0xdbc16e84e90826) (w 0xf02171c50509d6 0x7d2132ca0304ca 0xaba0abc49902ae 0x70c37742f98386))) (q (q (w 0x15ec08543038f16 0x1a440e682e30452 0x12942f38a828217 0x45403b80da8623) (w 0xc7e0e288fe8633 0xcb606c804902b9 0x113455f83a51301 0x11e447043398a06)) (q (w 0xd0609087c504c2 0xb9c1dd81830bb5 0x244165853503be 0x77e2e185a10f62) (w 0xeec2ea8a130b9d 0xb9e1b580f30822 0xdae25381070f59 0xce619c839b0f75))))) (q (q (q (q (w 0x83c10885a105cd 0x9fc2c5879d0b96 0x299c2bf858505d2 0x2440e481db1356) (w 0xce2173c4bb0626 0x141c22888730256 0x64015412b8a06 0xce655586fc85d3)) (q (w 0xdbe12582f90ee1 0x18541e1802f03bd 0x185c3e0804904be 0x1e84130811d021a) (w 0x1cf437784a30c42 0x78c4ba836e83bf 0x134c09541df83be 0x172421c895a8257))) (q (q (w 0xeb41e989f108e2 0x70423e880f0256 0xbc53088450426 0x176a0f1c8530532) (w 0x6430c83bb144a 0x2ac16689670116 0x153c29085ff122e 0x15c42bc85c30bda)) (q (w 0x6614c831300f2 0x17fa0f1c65103c5 0x642e1854f12d2 0x6740f185710af2) (w 0x1bcc32783c3005e 0x175c1dd401980f2 0x21144b3865d12d2 0x1e243ce854d0bfe)))) (q (q (q (w 0x16442c985950b86 0x1be403c801904ba 0x1bb432786a30de2 0x661e1802f0316) (w 0xeb44f8883d0b89 0x84c0e0880f0256 0x19440178a61108a 0x12dc26a412b80f2)) (q (w 0x175c2ea865d0bca 0x259c1dd808b0c32 0x14842ff8917059a 0x4ac2b885790b86) (w 0x1be403c83130532 0x193c37986a30de2 0x640868aab0dda 0x77200cc02f0786))) (q (q (w 0x188c4798149023a 0x2242b887b105d2 0x70c4e78709011a 0x1db4397875900f2) (w 0x6412583410e92 0x22656f81248033 0xeec0ae81a10bad 0x25a41bf838d04be)) (q (w 0xa4447e85930a96 0x1be437d80790e22 0x1bb432786f30de2 0x49601783c31556) (w 0x2343cb85930111 0x19ac4e787090e22 0x92c1a0872f0eb2 0x27c00c81250ede)))))))))) (q (q (q (q (w 0x2aac12540198642 0x147a00cc019134e 0x68428c412b85de 0x97c086819f065a) (w 0x1c440c7859304c2 0x1bb432786f30df6 0x1dba0a4c12b1556 0x188c0a389130112)) (q (w 0x15c43cb87b10b2a 0x19ac4e78709011a 0x92c1a0872f0eb2 0xbc5308321013e) (w 0x660ef80190292 0x137a044c1a10f51 0x1e743e080b107d6 0xabc25184790c2e))) (q (q (w 0xfea058c0790e7a 0xa640c2818307c6 0x1e415186cb0f0e 0x474086825f0bde) (w 0x1e74559411d84c2 0x4763628313023a 0x55a0c2c45b0d86 0x9340c5c507124e)) (q (w 0x84c0e0880f09a6 0x164c2e18789108a 0x22d418981850b22 0xbbc28f86090932) (w 0x134c0ab41858162 0x211410981c1101e 0x63e28f85d882af 0xeb4050894507b9)))) (q (q (w 0x17142d285ff068e 0x28614c8313020e 0x67c044c08902b9 0x1ccc3ad866f0eea) (w 0x12644f2415d821a 0x1b1438880a08343 0xe340ae82a3023a 0x1afc47e837906fe)) (w 0x97c130860900f2 0x143 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3911007006493484662790),(1,2064508),(3,8523808833),(12,77075736178272127192104985),(13,145137145610249),(14,145140366835721),(18,596752388641456837677311918232),(21,767553957074780190452727619600),(23,69824693149721),(24,116556755902488),(25,1697917539571220550),(27,65288783480757152201777297),(32,609124836751509062139663032454),(34,1657386792527208457),(35,58492928527081815477556544474936713236),(36,208915598630997),(37,196819494387719),(41,120960776315014),(42,941353488532947089),(43,797232802361991302),(45,75264709028462819206832230),(46,62870636635070971071570060),(50,435807185773713844141019537472),(51,139653010686105),(52,129660319644891343849947155),(55,1531274456545304595),(63,15237582624166085640230),(67,4464494889400304607251),(68,93546427648140679167041388725197367633884861689962502),(75,15238051045258186645529),(77,10604445847),(78,12215107735),(80,435602806748517864042965229831764780261401),(81,544982289055490077),(84,1261090917985812505),(87,55617081717386495095152791),(88,136347831148569),(89,462804624541409830061243905413651257065492),(92,6288081818312266927601168893272114),(93,115465033918162785513750550),(94,103916398731292),(96,65289410679062857581273236),(98,4464463382896892633094),(100,28714423447290445434077190),(104,119857371897885),(105,1860088912900251715),(108,1711436585461522509),(111,6789090952340601839637),(115,8117414157133011845148),(117,1126036807986757758),(118,1139543211976794269),(119,139103321939996),(120,8744815141316982169778),(123,69827176636510),(127,7010591510957521068184),(128,107606942240629460176576532),(129,122610177753243),(130,9076626847213796245663),(133,5172640922158105672990748128534711),(140,66526762410054),(141,51177569943143069548394873380598423558),(146,4868347825303929047350026166607897),(147,980482666146410127409010647046),(149,1148554810352263393),(155,68010047053911997807755400),(157,23576414886428376251367430),(164,5172631012894508014785310342258713),(165,161631833538599),(166,1144051207436165273),(169,100616656707686),(170,188022730219590),(171,6247613576864995249356239977226265),(172,100067236438119),(175,22951927887),(183,139643681513497),(186,9335119983065339117739),(192,1139531116745236628),(194,631422266118034782232617951257),(197,56829669453298461809550353972724039762),(198,1080995317913796785),(199,140203907399782),(200,210469755946921769259369668614),(202,104465954168967),(203,175928370536479),(208,140204444147881),(209,869292046472691846),(210,123153691615257),(211,6936818041063988338828),(214,187474987810884),(229,14500536994107767308294),(231,75566940577960761782386870),(243,66526762410006),(244,139102986403898),(245,855785096552431766),(246,14130642861308592693321),(247,46734143578132),(249,3652860693447008468998),(265,169330495414297),(266,954855488503128161),(267,855787295844155546),(270,14021056788618216644628),(271,1134981331656056926),(282,1139548158973935712),(284,7121289991997915218074),(285,869299743993495686),(292,139102986404027),(297,9408663734191557648528),(298,869292046204256390),(300,628931877490787143324993323153),(305,7707625166437126623771440829317126),(306,5050914274770074572079952265724056),(315,67),(320,1613958),(321,199),(322,1728646),(324,34155733495848673559027785),(326,9408915967109657747639),(327,1459212463857270853),(329,13691846853),(330,139104395681965),(333,20804198407),(334,1638599),(335,1884359),(337,46730922065927),(338,76473450240970689629044761),(339,1878068670753316884),(342,126038191463674652450791449),(343,66526158143513),(346,1697907642758365204),(349,1531274456948449300),(350,1679494),(352,1794182),(353,1925254),(354,128657491853447),(355,169330495381533),(356,1585320401457225760),(357,227053849206809),(358,1531270608053706772),(361,131957436235947),(362,132507124736176),(363,14832795845),(365,13423386765),(366,139104999809212),(367,8707858611021116997805),(368,972888031773270150),(369,77078356178969066445701298),(370,69822587350208937536323718),(371,38085775436271543822770201),(374,1008921229187940496),(376,123160269373598),(377,1076457628526428294),(378,16577388646),(379,1860056473481830455),(380,66526158184473),(382,12986944727637813633041),(383,30238516125718),(384,12987079847173117673545),(385,12214804500),(391,7),(392,12544330965056739680276),(396,85837127776389938362400793),(397,477427195468939270),(398,136904701649097),(399,414377900465676308),(401,120960574455942),(407,1035927976699142169),(411,65289853518002669700874338),(412,1116992771199770649),(415,6491138619569380216900770798411782),(431,13909196348636183060486),(434,563017029738209300),(437,10805518401),(438,2211045119104011747347490360803356),(440,8154447273364238590130),(442,2941049),(443,1139532766214004890),(448,208915598630941),(458,2150173130585465956269840052797468),(459,46734143610905),(462,186931205046339),(473,1540401503373025311),(480,1080995317913796782),(483,111225344864155834132070433),(484,188022192783367),(498,3136275291039496085526),(507,1022612828176856451694967013449),(514,819724957679837209),(518,195720519704644),(526,208915598811243),(532,76776124683524217620529326),(534,1139548160853246157),(535,1400689310684733513),(536,3383611),(541,10330559522981749661718),(543,13208377720165357772847),(546,66524815794201),(547,186922681532435),(548,13503584177088541573166),(549,14462814868371346866222),(553,140203505017022),(555,138005420974249),(556,1144045712696983726),(559,132507057365116),(583,140201826934967),(616,1148553160010981566),(618,1860053722890649650),(619,8080529691580627828893),(627,2892119),(644,140203706269886),(645,139104999669872),(648,216058464190470),(649,9335178522163913654445),(650,218257487446022),(651,2515281263158786803703400460992540),(652,14610172612439680614406),(653,224854557212678),(654,32039854985043497655320619),(656,3514709),(657,3547417),(658,2878016359962641563657),(659,1193500085842411589),(660,3252489),(661,3318025),(662,1085497266528428201),(663,20669693971),(664,14462598659850004201478),(665,1878068121400131634),(667,1896082519909613618),(668,1121523313090625705),(670,1531274456545730580),(671,3252501),(673,3252503),(674,69825498374169),(675,1139543211641249949),(680,208915598884977),(681,3219739),(682,27203266046670269887692806),(683,4612235519711716933712),(684,3547421),(693,3137913),(695,68727597604893),(698,1612358493171146790),(699,20670226451),(702,9187491964736656031880),(707,3547447),(708,170428262178838),(709,3416379),(710,208915733127281),(711,79),(716,1855533629716447300),(718,3252549),(719,186923151433747),(720,22951927815),(721,7010587004609315938406),(724,3481929),(725,3514697),(727,14610298737421724516418),(728,1720444884832100459),(732,207264116547604),(733,3449173),(735,3121461),(737,3383639),(745,123153825833025),(748,1884262),(751,57430765657765662059315344),(752,8523251547150365376681),(753,3514721),(754,14499618272979467206722),(756,3449189),(757,3121509),(758,3383655),(761,3481959),(762,127005875396777),(764,136902688120985),(765,13540261456164526620678),(767,1540287703718469705),(768,34156213174254880596557897),(769,3088753),(770,3481969),(771,7121285486748617646214),(772,16711606441),(774,108863933456486),(775,309517956961044677848062902278),(776,95668115996806),(777,3539065),(781,990909028023566470),(785,20804198438),(786,20804198422),(789,990909029164671124),(793,58337570675921678262050950),(794,23576488700426268518309904),(802,1277980),(810,837765198806908986),(812,1112493574183149722),(819,900789752046608481),(820,1736788),(825,12550823990),(832,1148520721666203798),(834,1148520721598955670),(838,1245208),(842,139103053717600),(843,9334908288042517373082),(852,572023680042516553),(857,767553957074780190452727660560),(858,1148557007496159389),(864,168),(875,97318121373760),(877,172),(881,572024231006445671),(882,6490608786370943529358109058465798),(887,1490998),(898,136904298651801),(900,169330495381529),(901,4612235508165166907412),(902,1445724208050642973),(903,12483239956),(908,1572928),(910,1535780805556273184),(914,1638472),(918,1139548157631504477),(920,1835104),(922,58337681405925716353327257),(924,1966192),(926,2031736),(928,229256698241137),(929,2080894),(939,954858789118541908),(955,23891640387),(962,8523224525002375504008),(963,33852800861986788103815174),(964,3416373),(965,8120582164),(966,6789226074075802443912),(967,69827377963116),(968,3121273),(969,68727665008748),(970,208915598770235),(971,3449141),(972,1139548160517644384),(973,32039854985043497655091206),(974,3416405),(975,2793793),(976,3547457),(977,20669980692),(978,92919873732657),(981,66526963572765),(983,8120705056),(984,3383607),(985,2629943),(986,828759099802067089),(987,60453080175277036731432984),(988,66524413354022),(990,1121523315103834265),(991,136903493345433),(992,3416445),(993,3121473),(995,20670013460),(996,4612235516961729503252),(998,17114800312),(999,136905708019881),(1000,186922681532436),(1001,66524413141017),(1004,136905708019865),(1007,4612235511464171552818),(1009,3547445),(1012,1711437685778554909),(1014,9335178530960543547549),(1015,1585336894333091872),(1017,1697917539571220518),(1020,3383679),(1021,139103321940125),(1022,1720444884832075873),(1023,106114751733872),(1024,16711999672),(1026,1139548158973935773),(1027,16711999704),(1029,247715573369323540),(1030,3137889),(1031,1523770),(1032,136903694753945),(1033,136903493427353),(1034,8892344072204908544136),(1037,7121222428107295891592),(1039,14020088513050138288157),(1040,68010047216041584393093256),(1041,1139548160852983981),(1042,170428262178854),(1043,3416421),(1044,170428262178841),(1045,101166412267655),(1046,869295345141883030),(1048,4686035998008269864989),(1049,76473671628931068318072905),(1050,77078355922232001445683334),(1051,101166882299913),(1052,999920077515260000),(1053,209464213651524),(1056,1878068121400156210),(1057,208915598639163),(1058,169330495340569),(1059,140204713017564),(1062,8892235968219786322073),(1063,1139543210835943593),(1065,17114800344),(1066,8892159402078050238600),(1067,75263491412734719762284680),(1069,9076667381809868628118),(1071,210565000568940),(1073,1139548158973976733),(1074,88521223381088),(1075,136902687924377),(1080,210015244730465),(1081,1148522920890466438),(1082,1139543211641413805),(1084,7047484995257253568648),(1086,1720444884832100455),(1087,208915598639155),(1088,37783433377468487972831305),(1089,1076461477756739720),(1090,210015244501043),(1091,1414200105942532138),(1093,1477220814650114065),(1094,188022797279254),(1095,68727597662228),(1096,169882936098924),(1097,208915733127276),(1098,13577312604388260847633),(1102,1085473624947933318),(1103,905324691983769753),(1104,1139531116543770772),(1105,68727665008753),(1106,869299193029795985),(1107,9224241334949502181530),(1108,170427993702407),(1109,8120623124),(1110,544953148775776276),(1111,16980598910),(1114,136905708282057),(1115,1531274456545697812),(1116,186922681573396),(1117,1531277205324767261),(1118,1603340847884705865),(1119,66526628192276),(1120,123314344747336099095494722),(1122,10000212018),(1123,136905708183705),(1126,196819494182950),(1129,855784546460819582),(1130,4612235516961259495449),(1131,229254349103124),(1133,136905708019895),(1139,1261054627055607816),(1141,1112510068736827588),(1142,170427993604118),(1143,136903694753961),(1146,116558433329173),(1147,1711436584387567645),(1148,66526628192285),(1150,68725651447833),(1152,9334921800491069710505),(1153,16711614647),(1154,66497856833785376866992273),(1155,210015244755038),(1156,7416419876731041923217),(1157,1720444884228038715),(1159,68727665008732),(1160,69827377963100),(1162,13577312604388260913200),(1163,188022193176598),(1164,905324691513983129),(1165,68727597793372),(1166,1697925785170124868),(1167,210015244525627),(1168,15385021453372368330777),(1170,869299743725060230),(1172,210022760964218),(1174,186923151433748),(1175,121504424468565),(1176,7121289985950198530201),(1177,208915733127260),(1183,106115691405438),(1184,572025880273846364),(1185,153933305774087),(1188,837716264297431065),(1189,16711688375),(1190,76471679362600695548346502),(1191,616552477171720317420596076678),(1199,227057338966066),(1202,238049972150297),(1207,186922681524244),(1209,175928370536473),(1214,175928370536477),(1217,841833382890235757127981539334),(1220,170436516528135),(1221,186923151433795),(1222,10330613560679854186504),(1223,4888538611627161988944775149690944),(1224,13208440772759500111942),(1225,1711436583582261277),(1226,572017632728588361),(1229,16980517101),(1234,34155733486841473699840008),(1235,140204444491977),(1236,10330613560679719968788),(1238,886442146373812688432195690566),(1239,169328146358297),(1240,229253879201817),(1241,508963388446547988),(1242,136903694753975),(1245,1715938534814793778),(1246,990910679572963476),(1248,972894631594885268),(1250,33249260510085931900264473),(1251,10330613546385800347668),(1254,37782068178780597851987990),(1256,2810197),(1257,423388948212531220),(1258,139104396075196),(1259,7121289990348245041297),(1260,972894627433259077),(1261,1531292598487195668),(1262,1441205211434975257),(1264,139102919499964),(1267,136905707823257),(1271,1441214007527989280),(1274,12987016787982039982112),(1277,1477237307995660296),(1278,10256632915856673923093),(1279,2576145827663652890332513010057222),(1281,136904701305001),(1283,1085498367919104169),(1284,195721325019204),(1287,980563363679120083354257047618),(1288,563016480384589849),(1290,229255422951492),(1291,1261038134381191176),(1292,12618036863913096044569),(1294,3375225),(1295,7121289985950198505625),(1296,869290396399935622),(1299,8523220017553987543176),(1300,66526963736605),(1303,25502392427),(1305,905329640322965649),(1306,9408965512754818957487),(1307,7121289991998519304368),(1308,1085497266058690705),(1309,990910679573217414),(1310,15906537669),(1311,139104999669853),(1312,16711614590),(1313,208919692550252),(1316,5071211525749927419015477132189848),(1317,9408681751338913300631),(1321,119697676230361337695944770),(1322,229256563884124),(1323,572019281996030025),(1324,136904298897534),(1325,12483289211),(1326,9076640358562769789097),(1328,16712130686),(1329,1139548160450330797),(1330,463917495762599956),(1332,1121506819946389657),(1333,169328750338073),(1335,209465488916577),(1336,69827377766485),(1337,17114816570),(1339,16711876734),(1341,53332018610205),(1342,208915598680141),(1344,9187564022333042925728),(1346,1531274456545771545),(1348,136903761911961),(1350,20804198425),(1351,210015244755041),(1352,69827377963105),(1353,139102516633757),(1355,900819986737045558),(1356,227052842434582),(1360,572025880273756189),(1361,21476286529),(1362,117108257234972),(1365,5704704025),(1367,1441214009675620369),(1370,9076640358562769715350),(1371,139103053717532),(1372,9076667381809868627991),(1375,9224480051020600803506),(1376,16845856894),(1379,1139527815324213374),(1380,4612068869479046815764),(1381,169337273163801),(1383,140200551833658),(1384,544988887534764064),(1385,121510330073116),(1393,869290396399902854),(1396,12102253102791964262424),(1397,86321931657300),(1399,69827109331003),(1400,1134999473597915233),(1402,227057674756163),(1405,186923486978077),(1409,139102986395805),(1410,22952001543),(1415,1441205213448609857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2296096,get4 s2296096 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2296096 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x182405089a70d85 0x28600c80b1030a 0xf040ab81931495 0x141c14683bf04ca) (w 0x203c269824d0a0a 0x2842c987890426 0x61424c8321013e 0x222050c0190162)) (q (w 0x1ce40cf86c50d7e 0x23f41bf838d0546 0x43412f8a0300f2 0x226058818504c2) (w 0x1ae434f80290559 0x2afc22a8611060e 0x234c2298505077e 0x134c126850709a2))) (q (q (w 0x211410981c1101e 0x280c04485930f12 0x126401780b10142 0x7340c540198032) (w 0x203c126849909a6 0x6600c81a48113 0xa010c0210565 0x71437440198032)) (q (w 0xe0c29e40a18386 0x2aac54b87d08163 0x128c19c89a700f2 0x15e43c485210c2e) (w 0x4363fd80a1108a 0x165408ec9730e61 0x28442281578f2e 0x4720aec10d1606)))) (q (q (q (w 0x43403c88d70b26 0x64322815d06f2 0x130c26280b2821b 0x10441b485168167) (w 0x2cc26a820f0422 0x24b4166839d02be 0x10c42e185210626 0x84c0e285710af2)) (q (w 0xc8404f87fb101e 0xf0c03c801909b2 0x93408540b38c8a 0x734171410b8932) (w 0x47624c822b049a 0x47440781570425 0x4340178019115e 0x98200cc6450166))) (q (q (w 0x2444e640b38e1a 0x111400c410d8626 0xa9c2c9411d8e7a 0x2ce1c882610166) (w 0x32418c41578d9e 0xc7c14c855913a6 0x1bc42e0808f0116 0xcbc49689cd0dda)) (q (w 0xe4418982a3021a 0x2aac37f408b80ee 0x64095808b0193 0x492045c11d134e) (w 0x32408e89a70292 0xa94378408b8116 0x47453088b51556 0x1bea045c02f0116))))) (q (q (q (q (w 0xcbc55586f11366 0x269c045801900ee 0x51c54c40c9823a 0x24421d84030a92) (w 0x9740cf811a821b 0x23c2e087a10fc6 0x1bc437d83e51172 0x434376864f0de6)) (q (w 0xbc5308077022a 0x22c4d380c9053a 0x222045c11d0032 0xe4446b831f0b8a) (w 0x276a044c3130d9e 0x1dc044408f80ee 0x47404586090032 0x203c1cb86c28113))) (q (q (w 0x224064c8af0216 0x29841908609116a 0x226045811d005e 0x32403b811502ad) (w 0x22c0448a03063a 0x47401780190642 0x22e55586f68113 0x32657d879f12e5)) (q (w 0xe1c13088d70b25 0x6403b81150116 0x3243b9408b8112 0x42c08a89488193) (w 0x22c05980c9115e 0x1dc08a83210112 0x66017811d0032 0xbe30888731469)))) (q (q (q (w 0x5ba044c18304bd 0x26c430b40198032 0x202a045c28b094a 0x1ecc31240b38122) (w 0x6433440c984c2 0x32604880c88217 0x2ca086c7b11519 0x16fc3e340b380ea)) (q (w 0x1f0c4be41159086 0x4761b485548237 0x1cc2092c8530e79 0x324377412b869a) (w 0x1cf4092812b0242 0x1b0439e81a10216 0x9ec13e83468193 0x128c08686148217))) (q (q (w 0xbac2fd84488243 0x5261ba88cc824b 0x1c820abc0f50c49 0x93411b8783000e) (w 0x57e007882a82bb 0x5be107818709ed 0x1c3b580190d39 0x61e03b89a8830b)) (q (w 0x89c51081710471 0x84407984f88317 0x64e1d8834881e7 0x6863ce87c10439) (w 0x20c20d2c83b09b9 0x24842a541dd822e 0x26a20efc313030e 0x1fe405d41e380ea)))))) (q (q (q (q (q (w 0x121455f40bb8b86 0x14e1628052843b 0x211cc09105fd 0x84427b840f00c2) (w 0x208a000c16f110e 0x1f043f44061845e 0x8ea125ca8f0c6e 0x97613a826d027e)) (q (w 0x1352132c5f50bc1 0x16da13ec1c50982 0xdcc081410d821a 0xfa41b384d48207) (w 0x28bc26f82d1072a 0x185425d81c51086 0x71442286170f82 0x98a146c6210fc6))) (q (q (w 0x1b429742638aee 0x984093825e8523 0x1f8c3d082910a2a 0xa8e1b38532824f) (w 0xc84152c0190061 0x89c0c580e4854f 0x9bc12082548317 0x6bc13642ad84ea)) (q (w 0xace09e8274835f 0x29604681090149 0x42625c837d09b9 0x287a166c225146d) (w 0x6fc11d42e38462 0xbae065869685d3 0xba613782e904e9 0x4e4510823b035d)))) (q (q (q (w 0x13aa0d7c22305d2 0xd92174c4cd044a 0x7ec4a742ef8972 0x9bc0da823a85ff) (w 0x27fc27d430784ea 0xe242f2844a8633 0x42420e889309ca 0xe1421084e4863b)) (q (w 0xc7e24f86170f82 0x298a196c3851085 0x1304000432f845e 0xd060cc84588673) (w 0xb121a3c5eb0aa1 0x25cc38c434981e2 0x1cc425186210f42 0xdc41a443658cf2))) (q (q (w 0x89427584e905ba 0xf432a81cd06ca 0x1254241803b006a 0x125433c821f0ca2) (w 0x1a1433f87310762 0xec01a803d0caa 0x87e32880110026 0x87c32081f900cd)) (q (w 0xd401e86550d0a 0x65400880130076 0x7f4324421f8ca2 0x6541b2c6410693) (w 0x3c40ba82c486cf 0x8ac3f6821909ae 0xf9c4c840f1807a 0x198c14c8155072a))))) (q (q (q (q (w 0x5d62f685c30cb6 0xd2c40a81270ce9 0x244416881750cc2 0x354078867d1126) (w 0x3c32d8663000a 0x643ab83c3002a 0x185401a803d0076 0x128c30b87c10c42)) (q (w 0x111432240f18e32 0x1c6433c80f1024f 0x4c342867f039a 0x126c2ec84830022) (w 0x1922078c49506ce 0x87c078817583ee 0xd401e8655032a 0x19a2078c6510076))) (q (q (w 0xdac05f421f854a 0x19e40078011069e 0xb46222868c858b 0x19e4162c21f058a) (w 0xd9c03382d086cf 0xd9e33c867f0e32 0xd42e988050ead 0x19fc38c803d0076)) (q (w 0xd9c32280ef0456 0x110c1b640ef8906 0x13e427b8893076e 0x185430b87f90f82) (w 0x198c15384a31222 0x3541e184b50cb6 0xd9c162864486cf 0xb1633c867d0bb2)))) (q (q (q (w 0x19f41628a910e61 0x8dc0f0871901de 0x126c24a867901e2 0xf432a86850cfe) (w 0x44009803b006a 0xdb444940ef8ca2 0x196c33180d51222 0x21c430b87c10032)) (q (w 0x13dc22184f9076e 0x1c25186150ff2 0x7d425a82370e32 0x4c342867f039a) (w 0xb4400340f18022 0x3c4200867083c3 0x13dc21c81e10c8a 0x1a3425186150ff2))) (q (q (w 0x1c6400384b5002a 0x19fc0e681f5046e 0xd2400880130d0a 0x560088013156a) (w 0x4400983491569 0x64549875681e3 0x8dc38c80f10d1a 0x734008801303ea)) (q (w 0x19f401a803d0076 0x3c43468127002a 0x7d411b8719000e 0x4c342867f039a) (w 0xd432a80ef0022 0x56328803d0076 0x19240fe8aa302c1 0x3c25186210f42))))))) (q (q (q (q (q (q (w 0x1f1a077c0130ca2 0x1e843f1826101be 0x1d5a06fc00f0022 0x23dc196864510ae) (w 0xec01a800f0022 0x37c31840f1807a 0x804382873101e2 0x5432880ef0cf2)) (q (w 0x32434640df8cfa 0x1274003874301be 0x198c1e1828c81df 0x1f8c00a8a6b0cb6) (w 0x1e944ee40f18c42 0x3c32480f10e62 0x128c31087a10026 0x37c07786790d1a))) (q (q (w 0x5d432840df8cfa 0x844079811c81df 0x1d403684310ff2 0x128c3c589110c2a) (w 0x12ec32d80050d1a 0x504336406d838a 0x1ac3fc80b710e2 0x44251878b0c2a)) (q (w 0x92c32240f1801e 0x3ce0a081350e62 0x29c41258aeb0c89 0x5bc208851c823b) (w 0x10c43fc827d041e 0x12ec32d86630c2a 0x1c2c1c6849f038a 0xd3c334831305de)))) (q (q (q (w 0x2fc035811d0cda 0x4403680f3016e 0x19e2036c4bb001e 0x90c33f806d0956) (w 0x4c00880ef03d6 0x19f406f86570ca2 0x1824324406d802a 0x3ce535864481bf)) (q (w 0x19e208ec8230db5 0x7fc32441278f9a 0x1d0c3288679024e 0x19a400c8364824f) (w 0x1914563864c82df 0x1a340e2878b00ea 0x54328864903fa 0x19440b7812700da))) (q (q (w 0x584324416f8e32 0x18843d0825f033a 0x3c093816f0946 0x2093c7190026) (w 0x128c30a84310ff2 0x130432d80050f16 0x7d40e08001800e 0x1c6409384f104ae)) (q (w 0xf401d80130022 0x49e00a820d0ca2 0x7ec34682af0cf1 0x37c33c416f83f2) (w 0x71433480790f16 0x7b206fc651002a 0x29ec43886450e5a 0xd7439886610762))))) (q (q (q (q (w 0x4400789b50afa 0x4d609a864483c3 0x1e2c035807b016e 0x37c32081e10cf2) (w 0x122c260806d001e 0x714334816f03e2 0x19440088127002a 0x8c432240df8026)) (q (w 0x49c46d865083c3 0x7d603a878a83db 0x19140fa80f10c81 0x4c0f8848b10c6) (w 0x7b433c81750022 0x714036865101be 0x37e00a84c1024e 0x71435a816f0cd1))) (q (q (w 0x90c0ca806d002a 0x194406f81270e86 0x1b40fa864480db 0x7e40fd868d0cf2) (w 0x37c3a18243032a 0x543288127038a 0x37e3e9868c80db 0x125433c801503f2)) (q (w 0x52093c65100da 0x1b424a867901be 0x19e40e280f10ca2 0x126433f84c1092a) (w 0x1944093801500da 0x128c33c40df8c8a 0x3c6328806d092a 0x19b415981b70c99)))) (q (q (q (w 0x3c430a87f910e2 0x3bc371867501be 0x5424c867f0982 0x126c2ec84950cf2) (w 0x1932077c65100da 0x37e06f80ef045a 0x37c38c81c50001 0x1b424c867f002a)) (q (w 0x33432240018ca2 0x1b61018648802b 0x22b2066c06b0f45 0x1b6a046c08d021e) (w 0x3be07180df845a 0x1ec4078ca8d0001 0x49e34684a30c2a 0x198c002833f0f15))) (q (q (w 0x18843d081c30cb6 0x170c3d887190766 0x1cc400084a30c2a 0x4c007881a82df) (w 0x5bc32681270c92 0x18843f180cc824f 0x1f8c16340cd8946 0x4da0b7c4a30c42)) (q (w 0x2da09bc00f0022 0x1b6384864100da 0x1d5c320834f1041 0x3c008807b00ea) (w 0x1ac01e803b006a 0xee1a78136806b 0x191401d80f10d19 0x18543d8806b006a)))))) (q (q (q (q (q (w 0x40e1878b0946 0x19a201dc657024e 0x191409e803b00da 0x443c5806b006a) (w 0x1f8c0e18127001e 0x195c00084a30c42 0x9bc0d8820a8023 0x141af403584e2)) (q (w 0x4251865b0cc6 0x135430a40018022 0xd7400c868c800b 0x8140b340118cd2) (w 0x4c00780010cf2 0x461a88010801f 0x4e00380c90e85 0x8240af403b8002))) (q (q (w 0xec32080010cf2 0x6b419440018e32 0xee14583851102 0xf603c810d1171) (w 0x1762036c8010bb1 0xfbc14f40c98f0a 0x49e22785d881e3 0x176209bc3fd0bb1)) (q (w 0x10042ec415f87fe 0x5d624985d882cf 0x17620cac4970bb1 0x201c2ec415182a2) (w 0x7b650185d8835b 0x17620fac7bd0bb1 0x17d42ec41ff85ca 0x83629c85d88403)))) (q (q (q (w 0x1762125c3ef0851 0x289c2ec4097812e 0x99613285d884af 0x63213ec3ef05a5) (w 0xfbc1a0418d87de 0xa7e21c8166851b 0x1b02157c0070e85 0x6360800f0002)) (q (w 0xec23b847b0349 0x3e1c2828b0842 0x138421381550729 0x3b400184b51126) (w 0x110c22286450db6 0x9dc14c83e307ea 0x170c1e180190b1e 0x185c3e086150bda))) (q (q (w 0xc2c010403b8946 0x1d456983228043 0x1912076c00100d6 0x1c6400c86691526) (w 0x696247830282ab 0x1c3c38c844502a9 0x1c6400c866901da 0x1a5402940ed89b2)) (q (w 0x1cf20aac3c3069e 0xe8451d834d118a 0xace00081c1050a 0x202162c4bb1145) (w 0x692040c0830566 0x4407806b050a 0x3ae00080ea8107 0x29cc07580830e79))))) (q (q (q (q (w 0x1832040c0810e86 0x228c39c86c10076 0x25cc398834b0e4a 0x2444377837900a6) (w 0xb041618283151a 0x1ec400c8669057a 0x12d431087a10c2a 0x96c07680030002)) (q (w 0x20e12d80ec8077 0x139425b84b90c1d 0x1f8c3e0829109c2 0xde425186210c2e) (w 0x163c18782770646 0x20c00180190cd2 0x20439840eb8002 0x27c03587c712e6))) (q (q (w 0x18843d087e30646 0x6433484a30076 0xee009800106f2 0x4c447806b01d5) (w 0x1274009403b8076 0x4c041873c8027 0xc2009c03b0006 0xaf416082c302aa)) (q (w 0x4c34684f100ce 0x271a01dc00104b6 0xe1448d406780ea 0x20e00086108103) (w 0x2272075c0010475 0x417940ed8002 0x69600082c082ab 0x249211dc00110e5)))) (q (q (q (w 0x403242918002 0xace00082bc80cb 0xa1215ec0010c65 0x416142858002) (w 0xa0600082808583 0x68a161c0010c35 0x44a641a38002 0xb4e0008a3a85a3)) (q (w 0x15a020c0010081 0x412a40578002 0xb96000860684ab 0x2b8a0ffc00103fd) (w 0x441a42ef8002 0xb8600082e085e7 0x972017c001005d 0x40c5425d8002))) (q (q (w 0x6be00081ae8317 0xc1a17fc00105fd 0x415643038002 0x6000898e855b) (w 0xc1e14b83f302cd 0x1720eec3b103b9 0x4b40d1405d8372 0x7ca12ec30304ba)) (q (w 0x81403641f3888e 0x7f40a989188617 0xcb604c81ea8647 0x9bc13a81bf0521) (w 0xa4413941bf83f2 0x99400f8290867f 0x8fc17741ff83fe 0x2ba132c1bf04da)))))))) (q (q (q (q (q (q (q (w 0x80c177882d029e 0x8a61148234815f 0x58a1a0c7b50521 0x44c31a416382a6) (w 0x922055c0ab014e 0x6ac02b41138d2a 0xb3411b88a704de 0x15e0fb84cd044a)) (q (w 0x3b6132812d01d9 0x68c0bb80cb0315 0x29843e7412d857a 0x62e10487cc82ef) (w 0x63a132c07b1591 0x5b40cd42bd87c6 0x7240ec820f028e 0x9720b6c4310f62))) (q (q (w 0x4c38c419b8442 0x11e443841c98d1a 0x18543fc80750f16 0xabc38c420f8946) (w 0xde414282d284bb 0xb96172880e859b 0x1cc21a4c3570e61 0xd2c398434d94b2)) (q (w 0x4f609e87308697 0x1cc21abc35b0e61 0xe9c398434f869e 0xd761d0873086b7) (w 0x1cc21afc3a30e61 0xc143984365874a 0xd9e1de8730860b 0x1cc21b4c3bf0e61)))) (q (q (q (w 0xc24398436b87a2 0xdb61eb87308613 0x1cc2186c30d0e61 0xf54398435986b2) (w 0x5060a0873086df 0x1cc21b8c3990e61 0x4bc39841318262 0x50e0a18730825f)) (q (w 0x1cc21b9c3e10e61 0xf6c398437f87b2 0xbc61e182f08707 0xd82176c3c305d9) (w 0xf0c0a243618786 0xd8e1e18362828b 0x172156c1f70559 0x7e4076405d827e))) (q (q (w 0x612d800081db 0xe3e1ac814106e5 0x12c21cac30908e5 0xd24258439786ae) (w 0xb861ac82e08693 0x1eda1ccc1310105 0x68a1cdc1b91466 0xe7e13782750482)) (q (w 0x1c62076c0ed037d 0x1c38c41bf8076 0xe8e0a182908743 0x1492182c30506e5) (w 0x163c35943a58b1e 0xeae2c78634874f 0x16ba1d9c58f0a31 0x163c29843b58b1e))))) (q (q (q (q (w 0xee62c785e4876f 0x283a18dc58f0635 0x163c46043bb8b1e 0xefe2c78a52877b) (w 0x260a09dc58f0275 0x163c3c343c18b1e 0xf362c786e48787 0x1e6a015c58f0055)) (q (w 0x163c13143cf8b1e 0xc762c7831c84c7 0x2aa0f9c58f03e5 0x163c06240ab8b1e) (w 0x76293801c818b 0xa3e147859d0769 0xf465308357095d 0x71c26a806303a5))) (q (q (w 0x2a02031c51507d2 0xbb402c82590442 0x6c4102847105aa 0x9b40a180ea80b3) (w 0x23da12cc2210606 0x12ec3e443038f22 0xbfe11682fe87a7 0x13d215bc309056d)) (q (w 0x50c04143d58ad6 0xdc427543d78262 0xa440a182ac86e3 0xf6e12a827287b3) (w 0xca015c0430055 0xf3a019c4a50532 0x247427284b7059e 0x185c3e08049121e)))) (q (q (q (w 0x128c31087e30aee 0x5460a888548093 0x49215cc3090571 0x3d40c4840d08ba) (w 0xfd445e888b0552 0x16ac2ff8917119a 0x187c2e185ed104e 0xf8c14586150c2e)) (q (w 0xf6413640f58532 0x9b2092c1f70376 0xab41ec813104aa 0x50413942a983ee) (w 0xa7e0a3829e87b3 0x7641a18147060d 0x13ec44284770872 0x1ec42e187f910e2))) (q (q (w 0x1b6a183ca1d0762 0xa0c09b417182e2 0x6ae0d582ee8687 0xdca060c3590181) (w 0xf0a1eec34b0612 0xc445743c38306 0x122018c0190642 0x18c1dd43df870a)) (q (w 0x185c20f87e30f82 0x12843c986150c42 0x2bc00f833e8777 0x7fa0b0c1fd02c2) (w 0x2bc13941ff83fa 0xf8600f829103fa 0x121c1f0815b0081 0x6c60d886da8083)))))) (q (q (q (q (q (w 0x1060fe804102d6 0xf863a685750ea5 0x10412982431149 0x7f404f839a8083) (w 0x7fc020878114ae 0x2be0d580ae84a7 0x18543a183b100fd 0x51c39e807f893e)) (q (w 0x954134809903d6 0xab402081ff03fa 0x1fc12941ab815e 0x58413981470522) (w 0x1040ff81fd0356 0x9ca03fc609015e 0x229404141ab8682 0xcb204cc09903ca))) (q (q (w 0x7f40b0825504d2 0x6aa0b0c0af055a 0x6ae05781fd0ffe 0x2660b0814f0131) (w 0x2fa03fc07f0355 0xcfa0d5c02306b2 0x2bc0fe801f02b6 0xdd41f0415b82c2)) (q (w 0x6ec3348a650e9e 0x796035814704e6 0x94e24f84750fe5 0xd3c0f2826902d5) (w 0x7fc03f81ab06ae 0x2fc0b082ad0082 0x2640fe815b016e 0xd1c1f64041815e)))) (q (q (q (w 0x1fe1f184210976 0x2660118359056d 0x2422057c2d909d9 0x7dc120829104aa) (w 0x11cc209828c816f 0x3fc32c40bf88e2 0x56e0a1827281ff 0x56e0ad839904e5)) (q (w 0x20420b0c1750fb1 0xc241bf41e586ae 0xeb41d886950696 0xfe40c4814a83ff) (w 0x13409d414b87ea 0x2de0a980b6809b 0x136232804d08c5 0x4ee25b84b90769))) (q (q (w 0x13aa120c4bb0775 0x1442115c22b06b6 0x209c50442698b3e 0x127c21086170f26) (w 0xfa415183b4855b 0x1f8c3e0893300c6 0x188430b841f084e 0x287425a84a10f1e)) (q (w 0x12e41be890e8547 0x116c36b846c856f 0x1e7403c831085b3 0xc461e084a50c2e) (w 0x52c574852b0ac9 0xc5c18a83ce8297 0x1eba196c329062b 0x48c1db433f8222))))) (q (q (q (q (w 0x17cc0a541238222 0xbcc3a143418b52 0x2adc27542f383ee 0xdd609584ac868f) (w 0x13a41bfc22f0db5 0x93c10c43998832 0x88611086da8737 0x1b6a1f0c3a90859)) (q (w 0x26b42ff43e5836e 0xf9e14c85c30bda 0x1b6a1f7c38509b9 0x180c48a42d185a2) (w 0xd6c32243f1893e 0x12c21f9c00306b7 0x10e402c43f58256 0x16627889950db6))) (q (q (w 0xbb402a803902b1 0xfe623882d500ab 0x1c7457d43fb8872 0x162417286b687fb) (w 0x17342918587030e 0x1da40bb83b1111a 0x12c434d83510122 0x81448186ff10ce)) (q (w 0x27c1b084b0830f 0xb961908187040a 0x127a1b0c309071d 0x1e4c003438f87aa) (w 0xa4413643d5896a 0x97c0cf83b28523 0x100655783ff832e 0xfe01c803f0289)))) (q (q (q (w 0x8bc0db82df10e9 0x51c0b341b78866 0xb7e1778272845f 0x3da201c4bd0b61) (w 0x1b6a07bc3af097e 0x624311417b82f6 0xe1c1d883fc875f 0x101e02086ee87fb)) (q (w 0x135420f84270629 0x16dc25d81c5103e 0x207a18ac5bb0c5a 0x16ec316831507d2) (w 0xc5625d83910662 0x22fa116c22d0e69 0x89c36d440980ee 0x6d60da86da844f))) (q (q (w 0x1b6a0d9c1b30db5 0x5f436d417f82fe 0x102e21986da82fb 0x1b6a014c0290db5) (w 0x10ac36d42338466 0x5e60bc86da881b 0x1b6a0b9c1730db5 0x9c36d41a98352)) (q (w 0x103e42786da804f 0x1b6a208c9050db5 0x21d436d406580ca 0x68e0d186da8827) (w 0x1b6a20bc9010db5 0x151c36d442588be 0x69e0d386da8853 0x1b6a030c0610db5))))))) (q (q (q (q (q (q (w 0x281c36d4035806a 0x600086da8857 0x1b6a197c32f0db5 0x66c36d439f873e) (w 0x8a611486da8337 0x1b6a096c12d0db5 0xbfc36d4295852a 0x10b629686da85ff)) (q (w 0x1b6a12cc2590db5 0x213436d44338a26 0x10ee3c686da886f 0x1b6a0dbc1b70db5) (w 0x1274157422d845a 0x612220c719055f 0x203a0c2c007069a 0x1324197434d9326))) (q (q (w 0x110e14289c0865f 0xf8c14583e70b31 0x75c34343e78626 0xfdc26a8917119a) (w 0xca42db85c30bda 0xa64189828b07c6 0xca6009868c83af 0x9ca16bc33305ad)) (q (w 0x28f401040bf817e 0x81c16f40219472 0xc5603d831485bf 0x1244199c7cf0d81) (w 0x5660ac816887ef 0xca4278835714ed 0x722222c3f70e32 0x4438c444987ee)))) (q (q (q (w 0x6b2008c85307ee 0x19a20d6c18f1512 0xfde2248491118e 0x1b02225c18b0891) (w 0xe143ef444d93ce 0x1b3a227c1c50976 0xaf422784490316 0x11141fb8313053a)) (q (w 0xf9c361418b8022 0x134c24886cf070a 0xfdc222818b101e 0x112c008829d031e) (w 0x63e0d684488317 0xde41c384290d3d 0x63c263849107ce 0x62c22580110d86))) (q (q (w 0x66a008c3f7088a 0x4412e418b840e 0xdfc367418f893a 0x3b43df86d1042a) (w 0x17220d6c0110082 0xec414c85ff0682 0x23bc1aa86690516 0x1c0437886bb07c6)) (q (w 0x440c785f9035a 0x442208161013e 0x1c0a68700835b 0x2044008849d0e32) (w 0xaba0a6c1ad06ae 0xa2c18a41ad8022 0x76e04a81da842b 0x7540cc83f902c1))))) (q (q (q (q (w 0x6ec2fc8209029a 0x58636088ef06ae 0x2d40a8888307f1 0x5340ea816104e6) (w 0xd5c0dd85f90412 0xb5205ac6c111de 0x7c17682bf051a 0xbbc0dd8159017e)) (q (w 0x2d4185835705be 0x1c642fc88ef0376 0x1b041048743000e 0x4424e814d03aa) (w 0xefc53e813a816b 0x54605a868c829b 0x1c6403084570d81 0xb943674161835a))) (q (q (w 0x5440d6871902c2 0x1d441fd89c482c3 0x18240c383b10dfe 0x54452086cf0376) (w 0x6b438c806d07c6 0x2fc01f824a830f 0xd4443183e100aa 0x23bc0dd84570c12)) (q (w 0x1c6403680b50022 0x61c33486c1035a 0xf437f403f82c2 0x19a405a80558d36) (w 0xf435140bf8256 0x12ac18988330462 0x6b438c812b0cd2 0x2fc05a803f0d1a)))) (q (q (q (w 0xf60368903007e 0x6b438c845700c1 0x22e44e88a1880c3 0x1b403b80610d76) (w 0xf448180550d1a 0xfc05a812b0cd2 0xfc1a487250962 0xfe2a286ee807b)) (q (w 0x19a41a48a710079 0x290439284b106a2 0x186189826480ab 0x203c45c89650b81) (w 0x1c641f2825900f2 0x19a205fc055035a 0x64a05fc0bf07ea 0xa6404887ef09ce))) (q (q (w 0x1014407412b8d76 0x290405f81af05fe 0x5620b0c1ad0e32 0x3ec0a280510072) (w 0x9d405a816104da 0x1c6403680bf07ca 0xe2c0954187835a 0x41c0b081870d3e)) (q (w 0x290405f83e504ea 0x1c640368055007a 0x77434f412b835a 0x290401e812b0c12) (w 0x162095c161017e 0x584150869f0c12 0x2fc03681ad0e32 0x45202ac0551482)))))) (q (q (q (q (q (w 0x203c02a838b00ea 0x1c6405f812b0442 0xf60a8803d035a 0x127410281850e31) (w 0x1b0401e80b50022 0x1540fd803e80ab 0x1d0c05a868d007a 0x1cf4008c18f0022)) (q (w 0xfe0d88258807b 0x9b202ac3570951 0xb44177823f0352 0x27ba02cc1f906fe) (w 0x24a205ac19f078e 0x60c31140bf896a 0x9c208ac3af08ca 0x20a438a412b8346))) (q (q (w 0x4f432241518d36 0x5860fd8374827b 0x11fc23b889103a5 0x61e1ae8644830b) (w 0xcb202dc1f700b5 0x63e20d8423077a 0x225408a81970765 0x111c28a851b031e)) (q (w 0x1e743d086150f62 0x188430e86050c2e 0x114473418f893e 0xe940534193823e) (w 0xf0408a81930756 0x148c0f140a78622 0xe920ccc4a30c42 0x29408a80ab008a)))) (q (q (q (w 0x6b6102803e8157 0x19120d7c20907a1 0x4439c40df81be 0x6c41bf827483bb) (w 0x92e4328644847f 0x96625a8a6f07dd 0x7a41bc81d10655 0x14dc32281c50466)) (q (w 0x18e43ce831315f6 0x7461f1887d0c6e 0x183212ec2a50e31 0xe14272426587c6) (w 0xa960ee86cc851b 0xb4a003c0070e3d 0x462157c35d069e 0xc1c377411984f6))) (q (q (w 0xc3c13b80c4857b 0x1c6411e822c857f 0x1bbc1838743057e 0x4b4032422d839a) (w 0x1b02032c25b125e 0x113439e412d845a 0x152096c487025a 0xba02ac12d090e)) (q (w 0xde420880e30196 0x1e2c024806b044e 0x122c24381c10e72 0x1cf4432830f04ee) (w 0x1234157866900aa 0x1074131402f825a 0x185c3f187c101b2 0x9dc01784a30c42))))) (q (q (q (q (w 0x19a402a873d061e 0xbe096848d055e 0x122c017822b0005 0xfcc581402f825a) (w 0x192024c0d50006 0x1234157866910ca 0x15439e812d0092 0x19a4017874304ba)) (q (w 0xbe246812d055e 0x262024c3e30065 0x15619486c10506 0xfcc33488f90e79) (w 0x26626c806586f2 0x211a06cc7d30d79 0x1364008879900ca 0x14a032c99b098e))) (q (q (w 0x1b02029c695069e 0x5bc32240e38082 0x10417186690dde 0x1dc45b412d80a6) (w 0xde41f986950cd2 0xe5439284d909de 0x3cc407422b8376 0x1e7411582250462)) (q (w 0x129431086170fc6 0x6ec4cd812d0d1a 0xd7c20940f38d82 0x3ce008873d01e6) (w 0x1292096c1411261 0xdfc4ea4005800a 0x1943a181bf01e6 0x8141ed4065834a)))) (q (q (q (w 0x5c41eb803481e7 0x8960328750834b 0x1852077c0ef0c89 0x4b204bc4a3012e) (w 0x12d4002412d8376 0x8ae4dd84de800b 0x8b625d81c512bd 0x1912118c1710735)) (q (w 0x60c0914227844e 0xf7a0c1c8a903b2 0x15040c189fd0792 0x98412f83b90222) (w 0x1e840d08279059e 0x11e425b87b10b86 0x18543108617123a 0x128c48782b70102))) (q (q (w 0x20633483850032 0x446041823b05d5 0x191401882330239 0x1ce4001811d9452) (w 0x27f408541838cd2 0x168420085430a2a 0x18542e1801903aa 0x15dc3d081970f8e)) (q (w 0x42e25186210fc6 0x14544c583c50f5d 0x60c08589890802 0x18543d881c50aee) (w 0x1e7431087e30f42 0x42e33484a30c2e 0x19a20c1c2a70e85 0xebc05a411d823a))))))))) (q (q (q (q (q (q (q (q (w 0x31c0498068816b 0x9a418b807306f6 0xecc1db85150aa6 0xfac44a40698386) (w 0x28a40c780b500d2 0x185c3ce86210f42 0x55c30e86050c3e 0x19a425186150f62)) (q (w 0x8c4208811080d3 0x1c0c017806b06f2 0x1a4345896f1316 0x8cc37781c31312) (w 0x191400c811d0e72 0x1e7430a87b11452 0x20408584a30c2e 0xbe33481830062))) (q (q (w 0xbc24c8acf0a0d 0xeb433480310306 0x20400180810216 0xc60408002805f) (w 0x1a340fe8681101d 0x1a633481830032 0x6403481910f8d 0x19a425186210fc6)) (q (w 0x79c08c808503aa 0x128c30a85c3160a 0xbc360833f0cd2 0x10a40c7873880d3) (w 0x28a43228379064e 0x46433440738cd2 0x262403987a28103 0x18543d886ef0386)))) (q (q (q (w 0x20425186210fc6 0x1ce017803100d2 0x1e8413480890245 0x128c31086170f3a) (w 0x1ec40e189890c46 0x187c2f183cb0c2a 0x20403986ef0946 0xbe0348669005e)) (q (w 0x2400588ed0c9d 0x71419c87c68013 0xf3a034c7f90862 0xea4219407180e2) (w 0x2061b3874280e7 0x21627582350131 0xf42044c0650e71 0x8241cb4093840e))) (q (q (w 0x2d625a84f68133 0xa3a063c37f068d 0xa6c0e5410b84f2 0x860de80208223) (w 0x1d0a08cc4990e85 0x6543a1411d899e 0x60e12687428247 0x1d0a0c7c5010e85)) (q (w 0x11443a14127824e 0x65627e87428323 0x1d0a0d0c4ff0e85 0x9143a141bd8486) (w 0x76612387428397 0x1d0a0f3c2510e85 0xda43a14209849e 0x8ee28487428463))))) (q (q (q (q (w 0x1d0a11ec5050e85 0x14343a142438a0e 0x37606e8644848b 0x1912065c0cb0c89) (w 0x88c32240298052 0x4ce09986448447 0x191209cc1390c89 0x9c32240e181c2)) (q (w 0x4a60948644804f 0x1912123c3650c89 0x39432242338466 0x33e06a80ce81cb) (w 0x2aa06ac0d50289 0x12409340ab80ea 0x64411e40498872 0x9360c185a2828b))) (q (q (w 0x91205dc0bb0a91 0x5fa122cac10306 0x862127c17b082a 0x9160c1824504fa) (w 0x94655281870679 0xa4a12dc1830479 0x9c07240af815e 0x59e093816681cb)) (q (w 0x103c0bf804f05d9 0x1b040f081bb1336 0x129430b879d1176 0x19400881b70e7a) (w 0x9d2027c7250cd2 0x1a320dbc203026a 0x22aa12ec20f01da 0x1a3407686ef0672)))) (q (q (q (w 0x185410784310ff2 0x714252830f04ee 0x104c1bf8ad3101e 0x13c03284d9052a) (w 0x7fc1c7404f807a 0x12cc14181370872 0x4de01e84eb0906 0x1920ffc20f0d19)) (q (w 0x19415e803d04ba 0x13c09b8ab7007a 0xd8c01282b0826f 0xc1c37780ed0c1a) (w 0x4dc02780650022 0x4414182810e7a 0x48c1a1402586fe 0x3b6012804f824e))) (q (q (w 0x4de08c81bd0485 0x1c62107c1910475 0xb5c15c425d843e 0x3061ac80230182) (w 0x9860ec81cb0105 0x984186817900b9 0xde448d405d825a 0xdac10783d6825b)) (q (w 0x83e08c825a82f3 0xc01e84190259 0x72c0bc412d80ca 0x434542417987ae) (w 0x4b4239410d8626 0x98e16d80e684b7 0xa01dc03b0005 0x98c1284269837e)))))) (q (q (q (q (q (w 0x1fe4218833884c7 0x53c07f8a5c84ef 0x19c55c871481ff 0x1040fb869b14d6) (w 0x53e0b8821880cf 0x2b4213ec1bd04e5 0x9c0414283822e 0x188c1e1825e851f)) (q (w 0x18843d086150f62 0x89c065821a84bf 0x2b04104814e8197 0x2b040f380ca829f) (w 0x6e60dc826083cf 0xf5a14ac14313ad 0x6a6136826f0352 0xa4214dc1390105))) (q (q (w 0xe7c09481390346 0xe7c1d181a88523 0xa9e51f8a848353 0xabe4508353015d) (w 0x33e1c1812f019d 0x61c1a78aa504c5 0x6c40fb826a825f 0x9bc0ec81a284c7)) (q (w 0x85c06e817a8563 0x4e4094808302e2 0x37c0fd829081bb 0x91406582f0856f) (w 0x89c56081cd0306 0xf7418282928197 0xa4e1028374848b 0x73412642bf94c2)))) (q (q (q (w 0x8c14082b8849b 0xf5c04d882c8503 0xd2215cc0410262 0x3041b042cf840a) (w 0x98c07f83d68183 0x7dc02082370442 0x2b04104814481ff 0x8ac1928184828b)) (q (w 0x7141f1842100fe 0xa3c073407f8976 0x83a073c1e7029e 0x92c12241859582) (w 0x61e1a78251030e 0xa1c0c382ad0e71 0x246a104c34f04a2 0x224001420f8842))) (q (q (w 0x8ae14283368113 0x8de1c984271235 0x1e2a114cac10451 0x28bc1e78071038e) (w 0x8dc30b87c10702 0x49c21540718942 0x71e0408242824f 0x33e34a834f019d)) (q (w 0x4ea122c0990e79 0x246c3c98515071a 0x15dc30b88270eee 0x94625086210fc6) (w 0x89c0f3814f0105 0x79e2108250829f 0x106409380f50e49 0x1540f3873904a2))))) (q (q (q (q (w 0x170c2d081e70e72 0xc12284a30c2a 0x19a400c868d0cd2 0x1cf202ac6c10e32) (w 0x2740d540f5835e 0x3d607a86c0813b 0x1a32093c1dd0e79 0x2120d5c019048a)) (q (w 0x6be04c88af0466 0x6bc05182e10e49 0x1540d580190d1a 0x6636087190cd2) (w 0xdda02ac0f50391 0x14e0298081019e 0x28e02a82090031 0xab410780cd13b1))) (q (q (w 0x1c8c445825e819b 0x76c038827b04f2 0x187c3d885ab0012 0x70c0ea84a10c2a) (w 0x6ae1a78280819f 0x28c0668739019e 0x1c6400c834f0d82 0x31402a40a380aa)) (q (w 0x28c38c873f0cf6 0xde4462833c8147 0x228c107828708f2 0x52c39140cd855a) (w 0x12c038827b04f2 0x185430f85ed0b56 0x1bba067c3e30942 0xa74067816702a6)))) (q (q (q (w 0x6be327807082cf 0x1ce40c381ab02cd 0xd3c02a86c1019a 0x1a3405180030032) (w 0x8d202ac7190026 0x14a051c8af0466 0x1e64205840d0452 0x1540518329115e)) (q (w 0xa4200cc7190032 0x37c138405383f2 0x1f045214055827a 0x28e21084a10c2e) (w 0x336186825b1071 0x30c06b837901dd 0x1f1c10884e300d6 0x12ec3c4858b0f82))) (q (q (w 0x1bf40f2868680d7 0x9cc101869881af 0x562077c25501e6 0x7e12a8203003e) (w 0x57c00f868b074d 0x188c3128147012a 0x10c05080190462 0x50c035857f01ae)) (q (w 0x6840c7880f0142 0x6449f82610396 0x1a4a00fc7390842 0x1a1c15f81c300c2) (w 0x15407781410d32 0x641188255003e 0x8543a7401f807a 0xd5c3b3873b0cee))))))) (q (q (q (q (q (q (w 0xde04e8037069e 0x7c0de82b901dd 0x7e00c86c10462 0xafc33482e70ddd) (w 0x1cf401ec93f101e 0x7e00c801f0d82 0x814079836f0961 0x34410b40438462)) (q (w 0x1cf2030c221034a 0x64360801f0086 0x4f41118270803f 0x7dc15c827c8087) (w 0x641188255003e 0x7bc343401f8d82 0xdc47a86930d1e 0x76416782bf01be))) (q (q (w 0x81413082950286 0xde01e893f101e 0x1a4c347839103ad 0xf446a8668807b) (w 0x2640c68273027a 0x90c259811d0616 0x298400880370476 0x77421082cf057e)) (q (w 0x4740c64037840a 0x4dc0f6823b04e6 0x81401b81bd0572 0x1b0400f873d0022) (w 0x4c40aa401f8032 0x1a3201bc26f04da 0x40c072403d8406 0x91c12781ce80d7)))) (q (q (q (w 0x95449f802700d6 0x204130814303b2 0x99c0de81950342 0x26ba035c0190d82) (w 0x129431087e30142 0x1b0449f803d00d6 0xf600f8019037a 0x1b0401e80df0529)) (q (w 0x1a3201ec01904c2 0x984186846f00ba 0x1ce202ec1d904aa 0x24fc02e806b8146) (w 0x8e4377405d8032 0x63c0de801f00ba 0xf601e80190d82 0x6449f806b003d))) (q (q (w 0x1b040ec8255019a 0xf400c82610286 0x1760d88054807b 0x4c424381c700c1) (w 0x8840d280350432 0x1274030c2031582 0x64051803f00ba 0x17601e801f0d82)) (q (w 0x12740dd80610085 0x96c1b9403f807e 0x1a3a021c30d0376 0x82024cacb0092) (w 0x10c23880490696 0x80c0dd8083061a 0x8c400c804f01e2 0x10e0b686868043))))) (q (q (q (q (w 0x203c01081911596 0x1f8c30a820300aa 0x640dd84a50c42 0xc2409688388043) (w 0x8411d8049072a 0x18843f180550406 0x12ec00c81bb094a 0x8600c803f101e)) (q (w 0x41c34680b30ddd 0x80c0dd80550042 0x17439c803d0032 0x10a010c01f0d82) (w 0x8f2021c6890976 0x19a447583350912 0xfb41438043011e 0x185430b879d104e))) (q (q (w 0x11bc20c83e3094a 0x5e411d836f06da 0xf641398191027a 0x13c01f802102b6) (w 0x6402e87390376 0x7e01e801f0d82 0x7dc15c81b104f9 0xc3608019003e)) (q (w 0xcbc16e81ce803f 0x22bc1058a6106e2 0x7c07a8267127e 0x127404240218032) (w 0xcbc0e7403d915e 0x84133803c807f 0x212010c019003e 0x7c457801906fe)))) (q (q (q (w 0x10e00c8093007b 0x126118836b0255 0x298439e84090cd1 0xde41ad80490486) (w 0x1a341bf823509d6 0x6445780210086 0x7ec01e4021803e 0x1d9a010c0190042)) (q (w 0x21201ec6fd021a 0x84457837f040a 0x9d2010c01f0032 0x9840a18021036a) (w 0xdac27540438032 0x22bc13780370476 0x8400f80190086 0xde04d81ea8043))) (q (q (w 0x7c00c837f0041 0x7e099814e8033 0x1e5200ac0150435 0x39a010c14d00c6) (w 0x8cc285401f803e 0x560c180148087 0x532021c8af0085 0x12ec010404980c6)) (q (w 0x13e26d83ba8043 0x2402ac51507fd 0x5406585a280bb 0x17408c8183039a) (w 0x7241138ac108b6 0x1e8431387b10aee 0x17a43bb86310fc6 0x18bc30288950c5a)))))) (q (q (q (q (q (w 0x562108669051a 0x2432f83230c7d 0x3c2bb807f00aa 0x1f8c3d086270f62) (w 0x18b42f487770c62 0xa343178605112a 0x19a400a880f0842 0xa3431887a112fa)) (q (w 0x8aa007c4210cd2 0x1cf40fa835507c6 0x2a944de801e802b 0x543604055844e) (w 0x640078aa50842 0x3e34686c10e32 0x3c1c5811b09c9 0x3e00c87190842))) (q (q (w 0x118c00d89fb0639 0xfc417d8aaf033e 0x1e843e085ab0c0a 0x187c30e810b0a52) (w 0x12dc09d86210c2e 0x12841c4837d04f2 0xc7c10782ad0f26 0x1c6400c800f0842)) (q (w 0x560188126801f 0x1f402f8b0f0689 0x18542e183b50a7e 0x209c3bb86210f42) (w 0x129c30b87c10212 0x11e43c584770712 0xc8452a8a2f0f26 0x6e25386170f82)))) (q (q (q (w 0x1f0400d838b09c9 0x97a00dc4a70c2e 0x18543d881971152 0xc625386210f42) (w 0x5fc0138673029d 0xa640b1405d844e 0x2ba402e86e903fa 0x93202fc1b30a52)) (q (w 0x9ec37687030296 0xfac018805f029a 0x210c487887f08ea 0x1f0430a85ed0e72) (w 0xbf420c85ab0c2e 0x17e253861f0bc6 0x70c454895f009d 0x2ba2030c4db0f62))) (q (q (w 0x13c294800d07d6 0x16ac30b87c1029a 0x322006c4a70c3e 0xaac0a581fd002e) (w 0x9ec13c827f0dda 0x6cc02f8061001a 0x16ac30a85ed0e72 0x1eac00d84a70c3e)) (q (w 0x1a24018805c80bf 0x13c120887f05fa 0x187c2f186170f82 0x1a2c3d58419094e) (w 0x6cc00d805f0c7e 0x42c50a401b8e72 0xe241be8475096e 0x128448d87930c2e))))) (q (q (q (q (w 0x22a406240318642 0x1f0443f86150f62 0x2e2027c4a10c2e 0x5fc02a816501c2) (w 0x1c0c05e83530046 0x2a940d9804f0e46 0x21fc42186150f62 0x106425086170f82)) (q (w 0x7f421b40558062 0x15402e86e90e0e 0x185c3e081b31086 0x15601884190942) (w 0x70c454895f0091 0x12c19140498f62 0xfa403180090cbe 0x17e2f687b1029a))) (q (q (w 0x1c8c37681fd113d 0x15426d804900be 0x188430b87e30f82 0xc40d984a10c2a) (w 0x1ce4093801b0f56 0x1a24027805c8093 0x53403184bb09b6 0x188430b87e30f82)) (q (w 0x1a2c20c84a10c2a 0xc402487ab0c7e 0x49c39c81b30036 0xb0c00f4015802a) (w 0x6400780148037 0x4c00187190d82 0x234053400f8e32 0x148c30a87b100f2)))) (q (q (q (w 0x181430b879d0c42 0x6a00ac49f0c3a 0xabc0c0401b954a 0x1cc552801b039e) (w 0x22bc55b84ed081a 0x279c0e4401b8466 0x87419d401f94c2 0x2ba018c8a10c56)) (q (w 0xf8c091801b0646 0x1034018828707da 0x185c27688270832 0x128c55b8073154a) (w 0x8cc4578019005e 0x1b0400f873d0652 0x279a007c719001e 0x1a3400dc73d14c2))) (q (q (w 0x6400787ab0026 0x1b02007c7190d82 0x56200dc68d0036 0x6e40db401f90f2) (w 0x4d410181e104de 0xc62fc873c805f 0x9c412180fd0535 0x2b0449f8223028a)) (q (w 0x13e08883b68093 0x9b413a813904c1 0x80c10386cc80ab 0x1dfc008877c80bb) (w 0x1cf410280548023 0x3c06f86c10362 0x3c01786c080c3 0x1ddc00a868c805f)))))))) (q (q (q (q (q (q (q (w 0x209c45780158732 0x18542f6804b0c2e 0x10e02183e3094a 0x10c3438313054d) (w 0x129430b879d115e 0x1b0433480df05e6 0x10e00c802f001e 0x209c377830f0029)) (q (w 0x3b439c84a50c2e 0x19a406f82f3115e 0x6401780430d82 0x24fc01f4015801e) (w 0x37c0d881b6805f 0x10e06f8052807f 0xa015c02b04c1 0x98200ac061002a))) (q (q (w 0x12e11f8417027e 0x14e007805d0d82 0x1b1a025c2030095 0x3c02580191452) (w 0x1a62029c01500a6 0xe74015406b82ee 0x15e43d8852100d6 0xae0e182c70ae2)) (q (w 0x105c102803d0d31 0x1b0437783870056 0xdfc360866905e6 0x48c3e7873c8057) (w 0x5400c802b0d82 0x16e2015c053001e 0x641c384a511ea 0xbcc0cc86f4807b)))) (q (q (q (w 0xdfc01e86c70d26 0x540298019001e 0x20dc4d2402b8056 0x1ec0d888670ea2) (w 0x443678207070e 0x22ac37f40118efe 0x4403d86cf0082 0x1a6c08686fe8023)) (q (w 0xe1c007877f1296 0x19a01ec7690032 0x46430987e30a46 0x3c36781df0dfe) (w 0x4434d803d0032 0x6400a802b0ed2 0x12c3604011801e 0xbc20b4015801e))) (q (q (w 0xdfc45782f3040a 0x278403986c114c2 0x1bba015c8af06fe 0xa0c1d681370332) (w 0x54346802b0e7a 0xdfc27580c706f2 0xc0078019115e 0x4d415840118022)) (q (w 0x6c4341401580aa 0x5606f801500aa 0xae00782030d81 0xd42438139029d) (w 0xbe49f80df0092 0xd649f80df01b9 0x9aa015c02b0d19 0xd606f893f006a))))) (q (q (q (q (w 0x56007802b0029 0x80c35f864700e1 0x1a2c31f8070807b 0x66c181880e8093) (w 0x124008800f0032 0x4400a801b0056 0x37c1f28054802b 0xae0fd873c8037)) (q (w 0x12632381f70011 0x1ba2010c22d0041 0x9c449f81bd0242 0x203a025c3e501be) (w 0xf9424e809f005e 0x7dc0c286bc805f 0x4e40418191005e 0x124010804b0252))) (q (q (w 0x1f8c30a87b10e72 0x128c30b87c10c42 0xbe1d5804e8043 0xbc08f8045142d) (w 0x74156402f8f62 0x43c4c682c913ea 0x454017802d02ae 0x148c30a87b10dd2)) (q (w 0x181430f85e30c42 0x1ddc18f82c50c3a 0x128c30b8421104e 0x1ec408a802e803b) (w 0x181431085230c2a 0x3a437784a30c3a 0xa41608434805b 0x20c0b881a702fa)))) (q (q (q (w 0x116c06f84d9005a 0x185c21088270eee 0x4400e81b10946 0x10d2014c019001e) (w 0x5fc0bd81730566 0x6c400e8029004e 0x37c04f84d90416 0x1ec4024845b093a)) (q (w 0x3c01084a30c2a 0x64008801500c2 0x840fb86c08043 0xebc0174021801e) (w 0x68c23286bb01d2 0x1ec4004819d0362 0x1ec4004801d006a 0x181431085230c2a))) (q (q (w 0x1ce421087770c3a 0x128c30b88270036 0x177c054843a803b 0x41c09481390106) (w 0x148c06f86bd04c6 0x9e16284a30c42 0x6f40138ac11491 0x27c39c801d0232)) (q (w 0x184010801b01be 0x54008800f0032 0x7650881268037 0x86a010c2050d75) (w 0x704560893f0442 0x30c1e981d3101e 0x18c43f1855901b6 0xe2c00e842109ca)))))) (q (q (q (q (q (w 0x4400d8075022e 0x3e00a8019001e 0x4e4075401184d2 0x11a00ac27504da) (w 0x187c291879d0bc6 0xe1c25186210c2e 0x3a00cc077022e 0xc438c401b860e)) (q (w 0x860158020803b 0x9e21e885f0ff9 0xc02014c8410c6d 0x25a016c871101a) (w 0x228a017c2cb052e 0x8c00f4031896a 0x6c4534873c803f 0xd6007821f0e32))) (q (q (w 0x1d440e8818b14b5 0x1c6409380350e9e 0x1d1a01ac00f043e 0x72022c76710ce) (w 0x1d3a00ec00f043e 0x11401a801d00da 0x3c10f871900ba 0x1b342fc86c2803b)) (q (w 0x3c10f8719003a 0x74425984e8803b 0x1064001800f06fe 0x77417d843d0c02) (w 0x3c10f87190e7a 0x279a01ac669003a 0xd601a873d02ea 0xdec3ce81f30a65)))) (q (q (q (w 0x247c01682890c6e 0x28426083130762 0xa2c0c58059101e 0x1b3432386cf0d8e) (w 0x1c6400e8035054a 0x3a00ec00f043e 0x774334842104b2 0x239a00ec01d0e7a)) (q (w 0x148c0b5868d002e 0x54407890b0c7a 0x41c1bf800f0362 0x56200ac205047e) (w 0x8fc02880390362 0x235c31b4017840a 0xe1c02b880f1216 0x5447a80d5002e))) (q (q (w 0x81420b823f01f6 0x19a4007821f0e32 0x5e2a2800e802b 0xa400784c10ff9) (w 0x10f41f184c1038a 0x3e414d4029801e 0x57452e885b04c6 0x1bfc24a8029101e)) (q (w 0x1c6406f8205002e 0x45c1fe40298d36 0x543b4869b0052 0x3c0ee821f003a) (w 0x41401b40158e7a 0xc2a014c0b70402 0x3c10f8719002a 0x3a00ac6c10e7a))))) (q (q (q (q (w 0x5c349402d94e2 0xd600e8015005a 0x3c25a843d0aad 0x9a01bc2fb0842) (w 0x9e210800f096a 0x1d1c01381530051 0x9e24a802d040a 0x1bd401380370419)) (q (w 0x1cf40ee802d006a 0x3c10f87190362 0x763608015003a 0x94c1c7401b8036) (w 0x95c0b48439028e 0x8c0fe83b105b2 0x1c8438d86eb1336 0x7c20b4023801e))) (q (q (w 0x10437f86f1004a 0x7e00780230406 0x37c37781f70521 0x1c6434680190047) (w 0x1b5c00e8739003e 0x6600d800f043e 0x1e7445d80230e31 0x6c00c84a50c2e)) (q (w 0x1b0400e800f043e 0x2b2c06f40198cd2 0x484377812501fe 0x1a3425186210fc6) (w 0x6e0ee873d0e72 0x1420f800b0635 0x101c11b878f0f72 0x3c01f880f07c6)))) (q (q (q (w 0x80c0cd80410142 0x7637681ae800b 0x209405f829d045d 0x7450e87b10ff2) (w 0x66c4078041000a 0x16007803f0406 0x7610181410181 0x6c00e80050e79)) (q (w 0x1639c808903ba 0x1e841e6401b8392 0xcc310800b0312 0x129435480cf0292) (w 0x75404f800f0e4a 0x7c405684428017 0xbd412b81530402 0xa7413287190016))) (q (q (w 0x1c39c81b30112 0xd3c0ee800f000a 0x7f421b801b03fa 0x4ba005c01b0e72) (w 0x89c050401d8496 0x193c03882a3003a 0xbdc00ec00f0dda 0x7e00784a10c2a)) (q (w 0x1fe4311829f0169 0x7c00e8a1d0f62 0x1c044800f053a 0x6c0ee800f000a) (w 0x1ce400d81ab0016 0xc400740058d82 0x582005c005000f 0x1a200dc73d092a))))))) (q (q (q (q (w 0x24007880f01a6 0x6b439e401d8f62 0x189c31887e3003a 0x6c002800f0b1a) (w 0x1e2a005c00b0e32 0x7a405080d304ee 0xaa434a800905d2 0x1ec4007800306fe)) (q (w 0x1c64004c49f0c2a 0x44c3bf401d8016 0x54200fc1ad0442 0x1d4437f830b085e) (w 0x7e00f800f0efe 0x8d424182930e79 0x1c6400d801f06fe 0xca4002800b003a))) (q (q (w 0x1400380088017 0x2c04c80098e7a 0x3c1ea87188017 0x1400580110842) (w 0x2c16780088017 0x2502008c0110013 0x3c210834b059a 0xe8400580050022)) (q (w 0x16360800f0012 0x1cf2004c2250e99 0x1412e400b9026 0x100c1e74011801e) (w 0x13200ec0870037 0x3c1f1843d087e 0x6e00d800e803f 0x1aec37f8203047d)))) (q (q (q (w 0xb4436740238282 0x960a0804103f2 0x44012816f0045 0x1f040cd834c8047) (w 0x4401e84a10c2e 0xdfc0f440238046 0x1a3400887510fa6 0x250c18840258046)) (q (w 0x148c3ce896f004a 0x1dc24f86210c2e 0x22012c0230d1a 0x1a341bc80250116) (w 0x197c00d40258046 0xcc415d81010516 0x1e74413806f12de 0x127c30a86170ff2))) (q (q (w 0x94011868d00ee 0xa2c15a84a4804f 0x1dc01280270012 0xba004c0230d1a) (w 0x1410f80a5003e 0x187430286150bda 0x106431085231286 0x3c24f837909de)) (w 0x1f80ee 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8892199926225406206037),(1,2064508),(2,1744992),(3,8389599345),(4,7379256142364511215645),(5,117110941622392),(6,309521583849215519622043287576),(7,126),(8,1572960),(9,532505),(10,116556555026529),(11,6510010393),(12,116556554960993),(13,115456585142723496877637638),(14,4259615216468610428159726350042014937358999558),(15,42040648759319096198282483814895951897),(16,1121502422503456822),(17,689117269884313629),(21,106115288719480),(29,8523841601),(32,106115154387097),(33,106115154255900),(43,1139516821147672745),(44,139101174423705),(45,75264709028467767009157222),(47,562209614730590753049475567198391455252546),(49,124836238977180750427209734),(50,16980516960),(55,1531274456545304595),(85,61150776046363840310444631020498296857),(88,1531277205324800020),(93,10367642188706764013590),(108,837761897788055577),(111,12953559068),(113,12953510041),(123,69827109331035),(127,869297544702009440),(128,107606942240629460176576532),(147,983152),(158,106113677393948),(186,16712130662),(201,911208497890863509118117945361),(212,869298094525046880),(214,1121502422638076000),(216,12953460905),(223,16980115583),(238,2039920),(241,1261061225668911129),(242,136902150922336),(255,684616970469646365),(265,169330495414297),(271,14228119617),(287,1139516820946231456),(292,139102986404027),(340,869298094457823328),(347,136902151168028),(349,1531274456948449300),(350,100064081944673),(359,1121506821087240288),(380,66526158184473),(387,69827109330999),(388,132505178546272),(396,63473212944552258649313757467404009478),(409,16712122561),(447,16980123837),(462,186931205046339),(464,12885942392),(474,1783483732595408962),(480,102762864122343231265644550),(489,563009333223710740),(530,16175177852),(534,132506990543017),(656,3514709),(657,3547417),(695,68727597604893),(720,22951927815),(737,3383639),(770,3481969),(819,900789752046608481),(820,1736788),(838,1245208),(864,168),(887,1490998),(908,1572928),(924,1966192),(926,2031736),(928,229256698241137),(967,69827377963116),(974,3416405),(984,3383607),(992,3416445),(1009,3547445),(1020,3383679),(1031,1523770),(1033,136903493427353),(1043,3416421),(1116,186922681573396),(1155,210015244755038),(1177,208915733127260),(1185,153933305774087),(1207,186922681524244),(1336,69827377766485),(1352,69827377963105),(1360,572025880273756189),(1365,5704704025),(1381,169337273163801),(1399,69827109331003),(1400,1134999473597915233),(1402,227057674756163)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2296096 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x1bbc154824901b1 0x7e1bc8011003e 0xf0407f80ab0dfd 0xa8400886cf1596) (w 0x1f8c30a87b10012 0x1e744b7861d0c0a 0x148c03b89430c2e 0x8c346849f0c42)) (q (w 0x941bf801e804b 0x46011868d0022 0xc2436784250859 0x4400fc73900ca) (w 0x1fe400d40118012 0x185c3ce806f0c2a 0x18842918943093e 0x209c08082bb12de))) (q (q (w 0x1dc24f86170f3a 0x7c00880230d1a 0x1bba004c56f0012 0x2433440118352) (w 0xbe43774009800a 0x8fc001401b8d1a 0x2409e801b0406 0x1b0400480df0552)) (q (w 0x1ce2003c0070037 0x2409e80070002 0x1410f87190036 0x1e741e04001801e) (w 0x19a2003c4a10c2e 0x42000c0050002 0x2aac1bf873d0042 0xb3c45c87508013)))) (q (q (q (w 0x4603b86cf0efe 0x87c00080090e31 0x1484008800f000a 0x1c6434682130af2) (w 0x3c002821f0002 0xf4c21081268013 0x4004839100f6 0x439e4009901e)) (q (w 0x1cf40d686c08023 0x1410f80010e32 0x9d2000c009001e 0x4436081b1040a) (w 0x1c64000813d01be 0x60078005043e 0x1c6400081e50021 0x19a40078005043e))) (q (q (w 0x3c5388001800a 0x41908015000b 0x400783070013 0x1c6434680e30dde) (w 0x460078321043e 0xc6200ac0570d81 0x3dc30a87f90762 0x4004800f093e)) (q (w 0x1fe4087801c8037 0x2c407b80110c2a 0x424f86170f3a 0x64c00d800f0012) (w 0x148c03c80070162 0x181430b879d0c42 0x24008849f0c3a 0x18542e185a10002))))) (q (q (q (q (w 0x27c1ce8009093e 0x185c3ce80110642 0x1400c8009093e 0x19a2002c0010642) (w 0x1e34680050016 0x2600082bd001d 0x10c3464007800e 0x5c0004007800e)) (q (w 0x2003c6ef000e 0xed2005c00f1522 0x3c25a841f00c6 0x46000838906fa) (w 0x3a005c00b0005 0x3c48380010762 0x5c3a08636802f 0x2c39e800f03ba))) (q (q (w 0x125402d40038006 0x1c00a880e8017 0x3c0008aef0006 0x1c15b873c8007) (w 0xec39040038006 0xc38c4007801e 0x3402f8646802b 0x1f8c3e089330022)) (q (w 0x128430a86210c2e 0x4c007868d096a 0xc00380150002 0xc00780070f1e) (w 0x1e001800f037e 0x1c2518af50c29 0x400780030742 0x40ff800e8007)))) (q (q (q (w 0x2bc400740078006 0x1c02c80410002 0xea003c7190012 0x400780031542) (w 0x2639e8007800e 0x3c00383330741 0x2ea006c00902ea 0xc1d881e30122)) (q (w 0x774346800f0002 0x3c00383a11026 0x19a4377800d0012 0x2c3604003800a) (w 0x3c00383a10e7a 0x12b41a886668013 0x1254004800f0002 0xe8439e802b03ba))) (w 0x19a40018007001e 0xa 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h18 h26 h28 h30 h31 h43 h44 h50 h52 h58 h59 h64 h66 h73 h81 h82 h113 h116 h122 h128
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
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
  have u17 := (R u50 (R u26 (R u18 Z873 18) 26) 50)
  have u20 := (R u50 (R u26 (R u18 Z879 18) 26) 50)
  have u22 := (R u50 (R u26 (R u18 Z882 18) 26) 50)
  have u2 := (R u50 (R u26 (R u18 Z884 18) 26) 50)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296096 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17),Z1430,(R (R Z2643 u113 113) u116 116),Z3827⟩,⟨(R (R (R Z487 u66 66) u73 73) u90 90),(R u101 (R u65 Z1692 65) 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3939⟩,⟨(R u71 Z745 71),Z2031,Z3257,Z4049⟩,⟨(R u7 Z1132 7),Z2339,Z3575,Z4166⟩⟩,⟨⟨Z186,Z1528,(R u50 Z2764 50),Z3864⟩,⟨Z551,Z1818,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z3961 u22 22)⟩,⟨Z777,Z2117,Z3337,Z4077⟩,⟨Z1202,Z2368,Z3645,Z1202⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1585,Z2815,Z3896⟩,⟨Z598,(R u101 Z1898 101),(R u57 Z3118 57),(R Z3986 u20 20)⟩,⟨Z803,(R u43 Z2188 43),Z3424,Z4100⟩,⟨Z1235,(R Z2430 u107 107),Z3715,Z1235⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z2869,Z3916⟩,⟨Z693,(R u101 Z1941 101),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z4010 u22 22)⟩,⟨(R Z1017 u82 82),(R Z2271 u107 107),Z3475,Z4128⟩,⟨Z1374,(R Z2487 u128 128),Z3760,Z1374⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1440,(R u37 Z2706 37),Z3833⟩,⟨Z496,Z1723,(R u121 Z2940 121),Z3944⟩,⟨Z759,Z2054,(R Z3261 u128 128),Z4054⟩,⟨(R u7 Z1148 7),Z2343,Z3589,(R u7 Z1148 7)⟩⟩,⟨⟨Z293,Z1535,Z2781,Z3874⟩,⟨(R (R Z571 u28 28) u44 44),(R (R Z1839 u44 44) u52 52),(R (R (R Z3099 u116 116) u122 122) u128 128),Z3967⟩,⟨Z787,(R (R Z2138 u44 44) u58 58),Z3353,Z4084⟩,⟨Z1210,Z2372,Z3656,Z1210⟩⟩,⟨⟨(R u7 Z342 7),Z1590,Z2830,(R Z3900 u20 20)⟩,⟨(R Z625 u5 5),(R u37 Z1907 37),(R u121 Z3136 121),(R Z3992 u20 20)⟩,⟨Z935,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3432,Z4107⟩,⟨(R u57 Z1248 57),(R (R Z2456 u44 44) u64 64),Z3721,(R u57 Z1248 57)⟩⟩,⟨⟨Z410,Z1634,(R (R Z2885 u52 52) u64 64),Z3922⟩,⟨Z705,(R u37 (R u7 Z1973 7) 37),(R (R Z3206 u122 122) u128 128),Z4034⟩,⟨(R Z1021 u116 116),(R u37 Z2285 37),Z3524,Z4138⟩,⟨Z1387,(R u50 (R u18 Z2548 18) 50),Z3778,Z1387⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1470 u30 30) u31 31),(R u37 Z2719 37),Z3841⟩,⟨(R u43 Z503 43),Z1749,(R u121 Z3026 121),Z3949⟩,⟨Z768,Z2064,Z3319,Z4060⟩,⟨(R u71 Z1169 71),Z2348,Z3614,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z314 7),Z1542,Z2795,Z3879⟩,⟨Z579,(R Z1865 u116 116),(R (R (R Z3104 u116 116) u122 122) u128 128),Z3973⟩,⟨Z794,(R (R Z2143 u44 44) u58 58),Z3384,Z4090⟩,⟨Z1219,(R u43 Z2388 43),Z3666,Z1219⟩⟩,⟨⟨(R u71 Z365 71),Z1595,Z2841,Z3906⟩,⟨(R (R Z647 u69 69) u73 73),(R u37 Z1913 37),(R u121 Z3143 121),(R Z3998 u20 20)⟩,⟨Z950,Z2263,Z3439,Z4112⟩,⟨(R u26 (R u18 Z1296 18) 26),Z2465,Z3743,(R u26 (R u18 Z1296 18) 26)⟩⟩,⟨⟨(R u26 Z446 26),(R Z1656 u128 128),(R (R Z2910 u116 116) u128 128),Z3930⟩,⟨(R u7 Z716 7),(R u101 (R u71 Z1999 71) 101),Z3211,Z4038⟩,⟨Z1051,(R u101 Z2311 101),Z3563,Z4150⟩,⟨Z1391,Z2607,Z3787,Z1391⟩⟩⟩,⟨⟨⟨Z159,Z1495,Z2753,Z3860⟩,⟨Z525,(R u43 Z1773 43),(R u121 Z3038 121),Z3957⟩,⟨Z772,(R u57 (R u43 Z2076 43) 57),Z3325,Z4066⟩,⟨(R u71 Z1175 71),Z2358,Z3620,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1581,Z2806,Z3883⟩,⟨Z594,(R Z1870 u116 116),(R u57 Z3111 57),(R (R Z3980 u20 20) u22 22)⟩,⟨Z798,(R Z2167 u122 122),Z3390,Z4096⟩,⟨Z1225,(R u43 Z2401 43),Z3708,Z1225⟩⟩,⟨⟨(R u71 Z369 71),Z1605,Z2858,Z3912⟩,⟨Z665,(R u101 Z1937 101),Z3158,(R Z4003 u22 22)⟩,⟨(R Z969 u81 81),Z2267,Z3458,Z4118⟩,⟨(R (R (R Z1363 u28 28) u31 31) u59 59),(R Z2482 u128 128),Z3756,(R (R (R Z1363 u28 28) u31 31) u59 59)⟩⟩,⟨⟨(R u26 Z456 26),(R u37 (R u1 Z1666 1) 37),(R u57 Z2925 57),Z3934⟩,⟨(R u71 Z736 71),Z2026,(R (R (R Z3234 u31 31) u59 59) u64 64),Z4045⟩,⟨Z1122,Z2329,Z3569,Z4160⟩,⟨Z1426,(R (R Z2618 u52 52) u59 59),Z3823,Z1426⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z1437,(R (R Z2644 u113 113) u116 116),Z3828⟩,⟨(R (R (R Z490 u66 66) u73 73) u90 90),(R u101 (R u65 Z1698 65) 101),(R u121 Z2935 121),(R Z3940 u20 20)⟩,⟨(R u71 Z746 71),Z2034,(R Z3258 u128 128),Z4051⟩,⟨(R u7 Z1135 7),Z2340,Z3577,Z4167⟩⟩,⟨⟨Z187,Z1529,(R u50 Z2765 50),Z3866⟩,⟨Z557,Z1819,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3963⟩,⟨Z778,Z2124,Z3339,Z4079⟩,⟨(R (R Z1203 u20 20) u22 22),Z2369,Z3652,(R (R Z1203 u20 20) u22 22)⟩⟩,⟨⟨Z334,Z1586,Z2817,Z3897⟩,⟨Z599,(R u101 Z1899 101),(R u57 Z3123 57),(R Z3987 u20 20)⟩,⟨Z804,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3425,Z4102⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2435,Z3716,(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R Z2880 u52 52) u64 64),Z3919⟩,⟨Z701,Z1957,(R (R Z3183 u30 30) u58 58),(R Z4012 u22 22)⟩,⟨(R (R Z1018 u82 82) u116 116),(R Z2272 u107 107),Z3501,Z4135⟩,⟨Z1378,(R u57 (R u50 Z2490 50) 57),Z3762,Z1378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1444 u90 90),(R u37 Z2710 37),Z3835⟩,⟨(R u43 Z497 43),(R u50 Z1726 50),(R u121 Z2941 121),Z3946⟩,⟨Z761,Z2056,(R Z3262 u128 128),Z4055⟩,⟨(R u71 Z1163 71),Z2345,Z3591,(R u71 Z1163 71)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1536,Z2788,Z3875⟩,⟨(R (R Z572 u28 28) u44 44),(R (R Z1842 u44 44) u52 52),(R (R (R Z3100 u116 116) u122 122) u128 128),Z3968⟩,⟨Z788,(R (R Z2140 u44 44) u58 58),Z3357,Z4085⟩,⟨Z1213,Z2374,Z3658,Z1213⟩⟩,⟨⟨(R u7 Z343 7),Z1591,Z2832,(R Z3901 u22 22)⟩,⟨Z628,(R u37 Z1908 37),(R u121 Z3137 121),(R Z3994 u20 20)⟩,⟨(R (R Z938 u17 17) u20 20),Z2260,Z3433,Z4109⟩,⟨(R u57 Z1251 57),(R (R Z2458 u44 44) u64 64),Z3722,(R u57 Z1251 57)⟩⟩,⟨⟨Z440,Z1653,(R (R Z2906 u116 116) u128 128),Z3925⟩,⟨(R u7 Z707 7),(R u37 (R u7 Z1974 7) 37),(R (R Z3207 u122 122) u128 128),Z4035⟩,⟨(R (R Z1022 u82 82) u116 116),(R u37 Z2291 37),Z3525,Z4139⟩,⟨Z1388,(R u50 (R u18 Z2560 18) 50),Z3780,Z1388⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1487,(R u101 Z2729 101),Z3854⟩,⟨(R u43 Z509 43),(R (R Z1761 u66 66) u114 114),(R u121 Z3027 121),Z3951⟩,⟨Z769,(R u57 (R u43 Z2067 43) 57),Z3321,Z4061⟩,⟨(R u71 Z1171 71),Z2349,Z3615,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1546,Z2799,Z3880⟩,⟨Z588,(R Z1867 u116 116),Z3105,Z3975⟩,⟨Z795,Z2161,Z3385,Z4093⟩,⟨Z1221,(R u43 Z2389 43),Z3670,Z1221⟩⟩,⟨⟨(R u71 Z366 71),Z1597,Z2843,Z3907⟩,⟨(R (R Z651 u69 69) u73 73),(R u101 Z1932 101),(R u121 Z3144 121),(R Z4000 u22 22)⟩,⟨Z952,Z2264,Z3443,Z4113⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2466,Z3746,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u26 Z450 26),(R Z1657 u128 128),(R (R Z2911 u116 116) u128 128),Z3931⟩,⟨(R u7 Z720 7),(R u101 (R u71 Z2000 71) 101),Z3225,Z4039⟩,⟨Z1058,(R u101 Z2317 101),Z3564,Z4151⟩,⟨Z1392,Z2613,Z3789,Z1392⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u20 20),Z1496,(R u50 Z2754 50),Z3861⟩,⟨(R (R Z541 u73 73) u107 107),Z1788,(R u121 Z3040 121),Z3958⟩,⟨Z774,(R u57 (R u43 Z2080 43) 57),Z3327,Z4067⟩,⟨Z1177,Z2359,Z3633,Z1177⟩⟩,⟨⟨(R u71 Z327 71),Z1582,Z2808,Z3885⟩,⟨Z595,(R u37 (R Z1888 u5 5) 37),(R u57 Z3112 57),(R Z3982 u20 20)⟩,⟨Z799,(R Z2168 u122 122),Z3408,Z4097⟩,⟨Z1226,Z2406,Z3710,Z1226⟩⟩,⟨⟨(R u71 Z370 71),Z1606,Z2859,Z3913⟩,⟨(R Z675 u30 30),(R u101 Z1938 101),Z3166,(R Z4004 u22 22)⟩,⟨Z1002,Z2268,Z3469,Z4122⟩,⟨(R (R (R Z1364 u28 28) u31 31) u59 59),(R Z2484 u128 128),Z3757,(R (R (R Z1364 u28 28) u31 31) u59 59)⟩⟩,⟨⟨(R u26 Z459 26),(R u37 (R u1 Z1672 1) 37),(R u57 Z2926 57),Z3935⟩,⟨(R u71 Z739 71),Z2028,(R (R (R Z3236 u31 31) u59 59) u64 64),Z4046⟩,⟨(R Z1123 u82 82),Z2330,Z3570,Z4162⟩,⟨Z1427,(R Z2620 u59 59),Z3824,Z1427⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z1438,(R Z2645 u116 116),Z3829⟩,⟨Z493,(R u101 (R u65 Z1703 65) 101),(R u121 Z2937 121),(R Z3941 u22 22)⟩,⟨(R u71 Z748 71),Z2051,(R Z3259 u128 128),Z4052⟩,⟨(R u7 Z1139 7),Z2341,Z3578,(R u7 Z1139 7)⟩⟩,⟨⟨(R Z188 u66 66),Z1530,Z2767,Z3868⟩,⟨(R (R Z569 u28 28) u44 44),Z1825,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3964⟩,⟨Z780,Z2126,Z3351,Z4080⟩,⟨(R (R Z1205 u20 20) u22 22),Z2370,Z3653,(R (R Z1205 u20 20) u22 22)⟩⟩,⟨⟨(R u7 Z340 7),Z1588,Z2824,Z3898⟩,⟨(R Z621 u5 5),(R u101 (R Z1904 u69 69) 101),(R u57 Z3124 57),(R Z3988 u20 20)⟩,⟨Z806,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3427,Z4103⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2439,Z3718,(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z2881 u52 52) u64 64),Z3920⟩,⟨Z702,(R u37 (R u7 Z1962 7) 37),(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z4013 u22 22)⟩,⟨(R (R Z1019 u82 82) u116 116),(R u37 Z2278 37),Z3505,Z4136⟩,⟨Z1384,(R u57 (R u50 Z2493 50) 57),Z3763,Z1384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1447,(R u37 Z2712 37),Z3837⟩,⟨Z499,(R u50 Z1729 50),(R u121 Z2944 121),Z3947⟩,⟨Z764,Z2057,Z3263,Z4056⟩,⟨(R u71 Z1165 71),Z2346,Z3596,(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z304 7),Z1540,Z2793,Z3876⟩,⟨Z574,(R (R Z1843 u44 44) u52 52),(R (R Z3101 u122 122) u128 128),Z3969⟩,⟨Z790,(R (R Z2141 u44 44) u58 58),Z3359,Z4086⟩,⟨Z1215,Z2382,Z3663,Z1215⟩⟩,⟨⟨(R u7 Z344 7),Z1592,Z2834,(R Z3902 u22 22)⟩,⟨Z635,(R u37 Z1910 37),(R u121 Z3138 121),(R Z3996 u20 20)⟩,⟨(R (R Z940 u17 17) u20 20),Z2261,Z3434,Z4110⟩,⟨(R u121 Z1274 121),(R (R Z2460 u44 44) u64 64),Z3724,(R u121 Z1274 121)⟩⟩,⟨⟨(R u26 Z443 26),(R Z1654 u128 128),(R (R Z2907 u116 116) u128 128),Z3926⟩,⟨(R u7 Z710 7),(R u101 (R u71 Z1988 71) 101),(R Z3209 u122 122),Z4036⟩,⟨Z1023,(R u101 Z2304 101),Z3545,Z4148⟩,⟨Z1389,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3784,Z1389⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z1489,(R u101 Z2736 101),Z3858⟩,⟨(R u43 Z512 43),(R (R Z1763 u66 66) u114 114),(R u121 Z3029 121),Z3955⟩,⟨Z770,(R u57 Z2070 57),Z3322,Z4063⟩,⟨(R u71 Z1172 71),Z2351,Z3616,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z319 71),(R Z1549 u90 90),(R Z2800 u114 114),Z3881⟩,⟨Z590,(R Z1868 u116 116),(R u57 Z3106 57),Z3976⟩,⟨Z796,(R Z2164 u122 122),Z3386,Z4094⟩,⟨Z1222,Z2392,Z3696,Z1222⟩⟩,⟨⟨(R u71 Z367 71),Z1598,Z2850,Z3908⟩,⟨Z652,(R u101 Z1934 101),(R u121 Z3149 121),(R Z4001 u22 22)⟩,⟨Z961,Z2265,Z3445,Z4114⟩,⟨Z1341,Z2468,Z3752,Z1341⟩⟩,⟨⟨(R u26 Z452 26),(R Z1658 u128 128),(R u57 Z2923 57),Z3932⟩,⟨(R u7 Z723 7),Z2011,(R (R Z3232 u59 59) u64 64),Z4041⟩,⟨(R (R Z1072 u69 69) u81 81),(R u101 Z2320 101),Z3566,Z4158⟩,⟨Z1393,(R (R Z2615 u52 52) u59 59),Z3791,Z1393⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u20 20),Z1497,Z2755,Z3862⟩,⟨(R (R Z545 u73 73) u107 107),(R Z1813 u107 107),Z3052,Z3959⟩,⟨Z775,(R u121 Z2096 121),Z3328,Z4075⟩,⟨Z1182,Z2361,Z3635,Z1182⟩⟩,⟨⟨(R u71 Z328 71),Z1583,Z2811,Z3886⟩,⟨Z596,(R u101 Z1890 101),(R u57 Z3116 57),(R Z3983 u20 20)⟩,⟨Z800,(R Z2169 u122 122),Z3412,Z4098⟩,⟨Z1227,Z2411,Z3712,Z1227⟩⟩,⟨⟨Z386,(R (R (R Z1627 u28 28) u30 30) u31 31),Z2862,Z3914⟩,⟨Z680,(R u101 Z1939 101),(R (R Z3179 u58 58) u64 64),(R Z4005 u22 22)⟩,⟨Z1004,Z2269,Z3470,Z4124⟩,⟨(R (R Z1365 u28 28) u59 59),(R Z2485 u128 128),Z3758,(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨(R Z462 u2 2),(R u37 (R u1 Z1677 1) 37),(R u57 Z2927 57),Z3936⟩,⟨(R u71 Z740 71),Z2029,Z3253,Z4047⟩,⟨(R Z1124 u82 82),Z2332,Z3572,Z4163⟩,⟨Z1428,(R (R Z2641 u113 113) u116 116),Z3825,Z1428⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1439,(R u37 Z2703 37),Z3830⟩,⟨Z494,Z1712,(R u121 Z2938 121),Z3943⟩,⟨Z758,Z2052,(R Z3260 u128 128),Z4053⟩,⟨(R u7 Z1145 7),Z2342,Z3579,(R u7 Z1145 7)⟩⟩,⟨⟨Z287,Z1534,(R u50 Z2770 50),Z3873⟩,⟨(R (R Z570 u28 28) u44 44),Z1831,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3966⟩,⟨Z785,Z2135,Z3352,Z4083⟩,⟨Z1209,Z2371,Z3654,Z1209⟩⟩,⟨⟨(R u7 Z341 7),Z1589,Z2829,(R Z3899 u20 20)⟩,⟨(R Z623 u5 5),(R u37 Z1906 37),(R u121 Z3132 121),(R Z3990 u20 20)⟩,⟨Z917,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3430,Z4105⟩,⟨(R u57 (R u26 Z1245 26) 57),Z2444,Z3719,(R u57 (R u26 Z1245 26) 57)⟩⟩,⟨⟨(R u1 Z401 1),Z1633,(R (R Z2884 u52 52) u64 64),Z3921⟩,⟨Z704,(R u37 (R u7 Z1971 7) 37),(R (R Z3205 u122 122) u128 128),(R Z4014 u22 22)⟩,⟨(R (R Z1020 u82 82) u116 116),(R u37 Z2281 37),Z3519,Z4137⟩,⟨Z1385,(R u57 Z2499 57),Z3776,Z1385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1469 u30 30) u31 31),(R u37 Z2716 37),Z3839⟩,⟨(R u43 Z500 43),(R Z1734 u2 2),(R (R u121 (R Z2945 u113 113) 121) u122 122),Z3948⟩,⟨Z765,Z2059,Z3317,Z4058⟩,⟨(R u71 Z1167 71),Z2347,Z3613,(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 Z305 7),Z1541,Z2794,Z3877⟩,⟨Z577,(R (R Z1844 u44 44) u52 52),(R (R Z3102 u116 116) u122 122),Z3971⟩,⟨Z791,(R Z2142 u58 58),Z3382,Z4089⟩,⟨Z1217,Z2385,Z3665,Z1217⟩⟩,⟨⟨(R u71 Z364 71),Z1594,Z2837,Z3905⟩,⟨(R (R Z646 u69 69) u73 73),(R u37 Z1911 37),(R u121 Z3142 121),(R Z3997 u20 20)⟩,⟨Z948,Z2262,Z3437,Z4111⟩,⟨(R (R (R Z1282 u73 73) u81 81) u90 90),(R (R Z2461 u44 44) u64 64),Z3742,(R (R (R Z1282 u73 73) u81 81) u90 90)⟩⟩,⟨⟨Z444,(R Z1655 u128 128),(R Z2909 u128 128),Z3929⟩,⟨(R u7 Z714 7),(R u101 (R u71 Z1997 71) 101),(R (R Z3210 u122 122) u128 128),Z4037⟩,⟨(R (R (R Z1046 u5 5) u17 17) u22 22),(R u101 Z2310 101),Z3548,Z4149⟩,⟨Z1390,Z2594,Z3786,Z1390⟩⟩⟩,⟨⟨⟨Z141,Z1494,(R u101 Z2742 101),Z3859⟩,⟨Z514,Z1765,(R u121 Z3036 121),Z3956⟩,⟨Z771,(R u57 Z2074 57),Z3324,Z4064⟩,⟨(R u71 Z1174 71),Z2353,Z3619,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z320 71),Z1580,(R Z2804 u114 114),Z3882⟩,⟨Z593,(R Z1869 u116 116),(R u57 Z3110 57),Z3978⟩,⟨Z797,(R Z2166 u122 122),Z3388,Z4095⟩,⟨Z1223,(R u43 Z2394 43),Z3707,Z1223⟩⟩,⟨⟨(R u71 Z368 71),Z1603,Z2855,Z3910⟩,⟨Z659,(R u101 Z1936 101),(R u121 Z3150 121),(R Z4002 u22 22)⟩,⟨(R Z966 u81 81),Z2266,Z3449,Z4115⟩,⟨Z1355,Z2470,Z3753,Z1355⟩⟩,⟨⟨Z453,Z1659,(R u57 Z2924 57),Z3933⟩,⟨(R u71 Z733 71),Z2025,(R (R (R Z3233 u31 31) u59 59) u64 64),Z4043⟩,⟨Z1105,Z2325,Z3568,Z4159⟩,⟨Z1425,(R (R Z2616 u52 52) u59 59),Z3820,Z1425⟩⟩⟩,⟨⟨⟨Z184,Z1499,(R u50 Z2758 50),Z3863⟩,⟨Z546,(R Z1817 u107 107),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z3960 u20 20)⟩,⟨Z776,(R (R Z2112 u73 73) u107 107),Z3333,Z4076⟩,⟨Z1191,Z2367,Z3644,Z1191⟩⟩,⟨⟨(R u71 Z330 71),Z1584,Z2813,Z3895⟩,⟨Z597,(R u101 Z1892 101),(R u57 Z3117 57),(R Z3985 u20 20)⟩,⟨Z801,(R u43 Z2183 43),Z3415,Z4099⟩,⟨Z1228,Z2418,Z3713,Z1228⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z2863,Z3915⟩,⟨Z685,(R u101 Z1940 101),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z4008 u22 22)⟩,⟨Z1013,(R Z2270 u107 107),Z3472,Z4126⟩,⟨(R (R (R Z1366 u28 28) u31 31) u59 59),(R Z2486 u128 128),Z3759,(R (R (R Z1366 u28 28) u31 31) u59 59)⟩⟩,⟨⟨Z479,(R u37 (R u1 Z1678 1) 37),(R u57 Z2928 57),Z3938⟩,⟨(R u71 Z742 71),Z2030,Z3256,Z4048⟩,⟨(R Z1128 u82 82),Z2335,Z3574,Z4165⟩,⟨Z1429,(R (R Z2642 u113 113) u116 116),Z3826,Z1429⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
