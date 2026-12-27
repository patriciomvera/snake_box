import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s1724140 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 11543085096) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11068532859376786292748) (lf 6376104027) (lf 115457138711704186634616894)) (node (node (lf 1433759) (lf 17046683712) (lf 1433759) (lf 1433759)) (lf 1466535) (lf 1843297) (lf 3408169)) (node (lf 10478164982626875817996) (lf 97926090784102505085681668) (lf 57731273498697) (lf 3539287)) (node (lf 15235063971) (lf 13758931085) (lf 9372022478413690945710) (lf 10469212167))) (node (node (node (lf 4630814725) (lf 102266124582956) (lf 4630814725) (lf 4630814725)) (lf 3288719403) (lf 51133398294557) (lf 3252619)) (node (node (lf 14027202705) (lf 13422420040) (lf 14027202705) (lf 14027202705)) (lf 103916399599773) (lf 1013431976714764496) (lf 3506485)) (node (lf 6375612447) (lf 927851487757353094) (lf 7315742763) (lf 3342691)) (node (lf 55528894341157) (lf 53331750363153) (lf 974931) (lf 1695751))) (node (node (node (lf 1368199) (lf 1597492) (lf 1368199) (lf 1368199)) (lf 1450033) (lf 123709890977949) (lf 3211535)) (node (node (lf 116558232961156) (lf 16913129596) (lf 116558232961156) (lf 116558232961156)) (lf 12819325103) (lf 15772475619) (lf 3195205)) (node (lf 35736342749213) (lf 119310502125765) (lf 68726792429645) (lf 3309933)) (node (lf 1035923583015338118) (lf 14698586323) (lf 1908953) (lf 327704))) (node (node (node (lf 9887797112474236461060) (lf 116560715481146) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3557187603) (lf 6510338139) (lf 3244315)) (node (node (lf 32437673631771) (lf 139653412798566) (lf 32437673631771) (lf 32437673631771)) (lf 565315) (lf 1062977070777794724) (lf 3342667)) (node (lf 123705863954589) (lf 1925315) (lf 139104127590605) (lf 3375485)) (node (lf 32438613270563) (lf 990910679573217428) (lf 1711438235534573660) (lf 10469310492)))) (node (node (node (node (lf 1597573) (lf 548904) (lf 1597573) (lf 1597573)) (lf 130304007577771) (lf 14967087323) (lf 17114710206)) (node (node (lf 1140957193) (lf 14227767363) (lf 1140957193) (lf 1140957193)) (lf 1531963) (lf 70925010329633) (lf 3522857)) (node (lf 103914654638229) (lf 125907571875973) (lf 1621353597059760200) (lf 3277149)) (node (lf 1351717) (lf 1695823) (lf 16040927441) (lf 11543085063))) (node (node (node (lf 10000375941) (lf 109962706092076) (lf 10000375941) (lf 10000375941)) (lf 3154468903) (lf 53332555767837) (lf 3350935)) (node (node (lf 10109185075051814371347) (lf 125357748158536) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 103916332482716) (lf 1013430876934635680) (lf 3211583)) (node (lf 6375596055) (lf 44535120453701) (lf 8255266859) (lf 3457381)) (node (lf 125905692565637) (lf 15101206733) (lf 1007667) (lf 14228185172))) (node (node (node (lf 40133852209157) (lf 14227767348) (lf 40133852209157) (lf 40133852209157)) (lf 35737416605737) (lf 123709890928845) (lf 3326223)) (node (node (lf 1677910035) (lf 125358553464916) (lf 1677910035) (lf 1677910035)) (lf 140200551866527) (lf 57731139264581) (lf 3227975)) (node (lf 18143888220177) (lf 8560226109437932765320) (lf 13429788191944845393964) (lf 3285391)) (node (lf 57727649128487) (lf 1744981) (lf 8389615707) (lf 524312))) (node (node (node (lf 112710479126669) (lf 138550948364346) (lf 112710479126669) (lf 112710479126669)) (lf 1532083) (lf 69825498701855) (lf 3490077)) (node (lf 10404368998033204142098) (lf 1614019) (lf 65427854647335) (lf 3342673)) (node (lf 123156108132496) (lf 5436448837) (lf 9298226494919463764140) (lf 3473789)) (node (lf 10994520702001000833058) (lf 6376022039) (lf 16980476124) (lf 10469507100)))) (node (node (node (node (lf 1597587) (lf 1695784) (lf 1597587) (lf 1597587)) (lf 97318390243469) (lf 14967070875) (lf 70927023841377)) (node (node (lf 5435957257) (lf 15301640259) (lf 5435957257) (lf 5435957257)) (lf 11585104749883086422042) (lf 12987084341976450695200) (lf 3440941)) (node (lf 8117414157133615939732) (lf 125908377182341) (lf 15638257865) (lf 3342687)) (node (lf 55528894275619) (lf 909391) (lf 130857723298000) (lf 12482723847))) (node (node (node (lf 13221798021) (lf 123156845821996) (lf 13221798021) (lf 13221798021)) (lf 7449468967) (lf 68725718556749) (lf 3514795)) (node (node (lf 14161191059) (lf 14227767375) (lf 14161191059) (lf 14161191059)) (lf 35738356244527) (lf 6778806307) (lf 3350935)) (node (lf 14966595743) (lf 44535120437257) (lf 15906726059) (lf 3408231)) (node (lf 125355869642884) (lf 15101206673) (lf 13651140118577370775602) (lf 15301927012))) (node (node (node (lf 40134926082057) (lf 16912449588) (lf 40134926082057) (lf 40134926082057)) (lf 11215841098488869093392) (lf 123709890863261) (lf 3277079)) (node (node (lf 86871553228934) (lf 125359358771296) (lf 86871553228934) (lf 86871553228934)) (lf 70922862583857) (lf 13134550210374361710628) (lf 3457353)) (node (lf 53328528777233) (lf 12175328519692063703106) (lf 139104127639781) (lf 3359091)) (node (lf 57727649128457) (lf 186922681647172) (lf 8523833403) (lf 647192))) (node (node (node (lf 385041) (lf 13422362688) (lf 385041) (lf 385041)) (lf 12550824083) (lf 105785658228184424664121374) (lf 3359011)) (node (lf 120409073885339) (lf 1613893) (lf 108203214782563847118569510) (lf 3473749)) (node (lf 2885984291) (lf 7315497029) (lf 13503516619794991923246) (lf 3383707)) (node (lf 129205167038635) (lf 1540295950055653398) (lf 139104060407996) (lf 10469629980)))) (node (node (node (node (lf 872488965) (lf 15435874344) (lf 872488965) (lf 872488965)) (lf 8707655931444491223180) (lf 53332555817045) (lf 3162371)) (node (node (lf 10805715085) (lf 16912449603) (lf 10805715085) (lf 10805715085)) (lf 855787295844221082) (lf 123710025212065) (lf 3375413)) (node (lf 1302559) (lf 8412670172895966150788) (lf 1908937) (lf 3473761)) (node (lf 29139809902597) (lf 1958095) (lf 130857454665904) (lf 1105987))) (node (node (node (lf 319495) (lf 139649520484396) (lf 319495) (lf 319495)) (lf 11745452199) (lf 105180088500219139439820828) (lf 3195149)) (node (node (lf 117108525670547) (lf 15302516836) (lf 117108525670547) (lf 117108525670547)) (lf 69823350956063) (lf 106993846205060452603936802) (lf 3506497)) (node (lf 14966579351) (lf 12101532526851584983048) (lf 1941613) (lf 3539303)) (node (lf 10846892702916925472774) (lf 6107603027) (lf 15168323762) (lf 16912539772))) (node (node (node (lf 24740957921293) (lf 13087752250) (lf 24740957921293) (lf 24740957921293)) (lf 97318457409680) (lf 139103053717661) (lf 3473689)) (node (node (lf 153933305790472) (lf 126459138850916) (lf 153933305790472) (lf 153933305790472)) (lf 1441222253865320496) (lf 1062977070778040516) (lf 3195211)) (node (lf 53330676293657) (lf 1925325) (lf 15906676909) (lf 3252619)) (node (lf 10920940892388331929608) (lf 119311307530389) (lf 70926889607261) (lf 15301640216))) (node (node (node (lf 1433745) (lf 15033172032) (lf 1433745) (lf 1433745)) (lf 169328347856932) (lf 140202699612319) (lf 3211559)) (node (lf 981886983952621714) (lf 46734143692805) (lf 1071984270166999206) (lf 3408215)) (node (lf 6644097059) (lf 14832771277) (lf 17114718439) (lf 3506559)) (node (lf 1417261) (lf 14564368585) (lf 70927023595583) (lf 125354795368476))))) (node (node (node (node (node (lf 1106053) (lf 426024) (lf 1106053) (lf 1106053)) (lf 11068532859376786243596) (lf 6241869907) (lf 115457101795695841518534718)) (node (node (lf 1695919) (lf 13422362691) (lf 1695919) (lf 1695919)) (lf 1564839) (lf 53332690051153) (lf 3424553)) (node (lf 1279072873855819788) (lf 97926681079912863791333380) (lf 57731273498665) (lf 3359067)) (node (lf 11476983971) (lf 15906611405) (lf 16040960233) (lf 10470088732))) (node (node (node (lf 10000343173) (lf 11543248940) (lf 10000343173) (lf 10000343173)) (lf 3288719399) (lf 68725718605853) (lf 3285391)) (node (node (lf 7674638256168252833928) (lf 13893173320) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 139100906021037) (lf 1013431976714764448) (lf 3522869)) (node (lf 2080595991) (lf 8486430125394151096454) (lf 7449960547) (lf 3375461)) (node (lf 55528894275589) (lf 12396576851988690042896) (lf 974899) (lf 1105999))) (node (node (node (lf 1630343) (lf 13422362676) (lf 1630343) (lf 1630343)) (lf 26941189365801) (lf 139103053766869) (lf 3244303)) (node (node (lf 116558702747780) (lf 17046683727) (lf 116558702747780) (lf 116558702747780)) (lf 12819325087) (lf 15504007331) (lf 3227973)) (node (lf 35736342749209) (lf 119311039013063) (lf 68726792429613) (lf 3162479)) (node (lf 26940786663461) (lf 14295916691) (lf 1900760) (lf 11543085080))) (node (node (node (lf 9887797121270329483268) (lf 123157785346106) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3959840803) (lf 69825498701915) (lf 3277083)) (node (node (lf 32437539397651) (lf 139654889193596) (lf 32437539397651) (lf 32437539397651)) (lf 581699) (lf 1892455) (lf 3178833)) (node (lf 123705863938193) (lf 1925339) (lf 139104127590573) (lf 3391869)) (node (lf 58827831877675) (lf 972894631594852500) (lf 1711436586065690716) (lf 94568469331996)))) (node (node (node (node (lf 1204359) (lf 1597480) (lf 1204359) (lf 1204359)) (lf 103915460059301) (lf 14832853203) (lf 17114579134)) (node (node (lf 5435957261) (lf 14228676692) (lf 5435957261) (lf 5435957261)) (lf 11585104751532957909034) (lf 70925010313297) (lf 3195179)) (node (lf 121508719730837) (lf 125908377247941) (lf 15638257893) (lf 3342685)) (node (lf 24741763391523) (lf 663631) (lf 16040927409) (lf 11543830572))) (node (node (node (lf 13221601413) (lf 11543371820) (lf 13221601413) (lf 13221601413)) (lf 4228243499) (lf 68725987057741) (lf 3416479)) (node (node (lf 10134659219) (lf 126457259802696) (lf 10134659219) (lf 10134659219)) (lf 138551150198940) (lf 1859683) (lf 3244351)) (node (lf 6375858207) (lf 57729259987013) (lf 109412288176133265261609002) (lf 3506533)) (node (lf 94569074278532) (lf 14027432081) (lf 811091) (lf 15033171975))) (node (node (node (lf 22541666230281) (lf 15033172020) (lf 22541666230281) (lf 22541666230281)) (lf 26941055115281) (lf 139103322218709) (lf 3490067)) (node (node (lf 2080579607) (lf 126458065109076) (lf 2080579607) (lf 2080579607)) (lf 17114325167) (lf 59930162274341) (lf 3375433)) (node (lf 35736342732825) (lf 8560262142083443769480) (lf 15906726117) (lf 3309935)) (node (lf 26940786647049) (lf 51132995625029) (lf 8389615675) (lf 548888))) (node (node (node (lf 112711552868493) (lf 139650460008506) (lf 112711552868493) (lf 112711552868493)) (lf 1466531) (lf 8523604059) (lf 3522845)) (node (lf 10404369013426501148690) (lf 1630403) (lf 108203214782563847118798918) (lf 3375445)) (node (lf 123156108116112) (lf 6241787981) (lf 1957999) (lf 3506557)) (node (lf 10994736874783114616866) (lf 6375923735) (lf 16980476092) (lf 10469531676)))) (node (node (node (node (lf 1597603) (lf 14227767336) (lf 1597603) (lf 1597603)) (lf 130304812916909) (lf 14698569883) (lf 70927023841345)) (node (node (lf 3288604689) (lf 15302418532) (lf 3288604689) (lf 3288604689)) (lf 105016045559979) (lf 12987084341976450596896) (lf 3457325)) (node (lf 8117414157133615939724) (lf 7822338331541218279556) (lf 15638257865) (lf 3375457)) (node (lf 29140078370853) (lf 1712335) (lf 130857723297968) (lf 12483354682))) (node (node (node (lf 1105927) (lf 125355869110316) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 51132995575837) (lf 3547567)) (node (node (lf 10403111059) (lf 14228774996) (lf 10403111059) (lf 10403111059)) (lf 35738356244511) (lf 7181492323) (lf 3375425)) (node (lf 10671579287) (lf 57729259970569) (lf 16040943787) (lf 3424615)) (node (lf 1368103) (lf 8265082710607389065360) (lf 1859795) (lf 15435874311))) (node (node (node (lf 79791760605864921497911300) (lf 17046683700) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11215908654132681342992) (lf 139103322218653) (lf 3375385)) (node (node (lf 18143619768329) (lf 126458870415456) (lf 18143619768329) (lf 18143619768329)) (lf 70922862583841) (lf 13134568224772871192612) (lf 3490121)) (node (lf 53330676293661) (lf 1695949) (lf 139104127639725) (lf 3391859)) (node (lf 10920688686960707141640) (lf 186923151433796) (lf 8255266875) (lf 1695768))) (node (node (node (lf 9961593105864873607174) (lf 647232) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 169328347856932) (lf 140202833862875) (lf 3391779)) (node (lf 102815008776339) (lf 46734412161093) (lf 108203214782563297027211302) (lf 3490133)) (node (lf 3422855203) (lf 5167947789) (lf 13503584176538449985582) (lf 3408255)) (node (lf 1053937981860438178) (lf 1540295949250248726) (lf 2089087) (lf 13892812828)))) (node (node (node (node (lf 2483101701) (lf 16912449576) (lf 2483101701) (lf 2483101701)) (lf 8707709976289488486540) (lf 68725987057755) (lf 3187075)) (node (node (lf 10805715081) (lf 16913031292) (lf 10805715081) (lf 10805715081)) (lf 855787295844155546) (lf 123710025179345) (lf 3391797)) (node (lf 2214846491) (lf 1630279) (lf 1925227) (lf 3490145)) (node (lf 55528894308389) (lf 1712209) (lf 129757943038128) (lf 1597575))) (node (node (node (lf 581639) (lf 12482723892) (lf 581639) (lf 581639)) (lf 16040452267) (lf 105181121531399715726917660) (lf 3244301)) (node (node (lf 117108525670533) (lf 15435874383) (lf 117108525670533) (lf 117108525670533)) (lf 69823216705583) (lf 15504023779) (lf 3522881)) (node (lf 14966841503) (lf 12101532530700077023240) (lf 68726792478821) (lf 3228009)) (node (lf 10847144907794593103878) (lf 5704933395) (lf 8523800679) (lf 17046683655))) (node (node (node (lf 42333143965709) (lf 109963645616186) (lf 42333143965709) (lf 42333143965709)) (lf 1466419) (lf 139103053652125) (lf 3490073)) (node (node (lf 1261025489527685128) (lf 138553766936676) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1441222253865320480) (lf 1062977070778040484) (lf 3244363)) (node (lf 53330676293649) (lf 1794255) (lf 16980484301) (lf 3449251)) (node (lf 10920940892388331913224) (lf 121510599237829) (lf 70926889492573) (lf 15435874328))) (node (node (node (lf 1695889) (lf 15301640256) (lf 1695889) (lf 1695889)) (lf 169328347856932) (lf 1008928926708908190) (lf 3227943)) (node (lf 1286173) (lf 55530236715013) (lf 1044962122311188646) (lf 3424599)) (node (lf 6644129827) (lf 15906513101) (lf 16040911023) (lf 3539327)) (node (lf 59926672416805) (lf 15101272265) (lf 69826438225983) (lf 126454307012636))))) (node (node (node (node (node (lf 1204357) (lf 12482723880) (lf 1204357) (lf 1204357)) (lf 97318390292645) (lf 6241869851) (lf 140203773386943)) (node (node (lf 927837191354318982) (lf 13423370312) (lf 927837191354318982) (lf 927837191354318982)) (lf 1368215) (lf 70925010329693) (lf 3457321)) (node (lf 103914654638235) (lf 97926681115943859833552900) (lf 57731273269289) (lf 3195229)) (node (lf 15235080355) (lf 14832738445) (lf 16040960209) (lf 327687))) (node (node (node (lf 11074084997) (lf 11543273516) (lf 11074084997) (lf 11074084997)) (lf 4228259887) (lf 53332555767885) (lf 3293443)) (node (node (lf 1812127763) (lf 116561655005256) (lf 1812127763) (lf 1812127763)) (lf 139100906021021) (lf 1013431976714698912) (lf 3359035)) (node (lf 4228112411) (lf 1035941177349128326) (lf 7449960491) (lf 3391845)) (node (lf 88255274378863047984037892) (lf 12396644407632502292496) (lf 1007715) (lf 1695879))) (node (node (node (lf 1122313) (lf 647220) (lf 1122313) (lf 1122313)) (lf 35737416622125) (lf 121510733455517) (lf 3260687)) (node (node (lf 1237015) (lf 17047347326) (lf 1237015) (lf 1237015)) (lf 17114325179) (lf 8634112179769926238370) (lf 3342661)) (node (lf 53328528793625) (lf 119311039013061) (lf 68726792233005) (lf 3211631)) (node (lf 22542605918217) (lf 14698569875) (lf 8523849851) (lf 426008))) (node (node (node (lf 95117487743109) (lf 125356808634426) (lf 95117487743109) (lf 95117487743109)) (lf 3959840787) (lf 8523620447) (lf 3326235)) (node (lf 50031738724379) (lf 680003) (lf 57731273482279) (lf 3211601)) (node (lf 88521290514576) (lf 1053962173398220994) (lf 130307497500845) (lf 3416479)) (node (lf 58827831894059) (lf 990909030104334484) (lf 1711438235534458972) (lf 10469408796)))) (node (node (node (node (lf 1335431) (lf 13422362664) (lf 1335431) (lf 1335431)) (lf 130303739125925) (lf 14832853147) (lf 140203706269886)) (node (node (lf 2214731785) (lf 15033172035) (lf 2214731785) (lf 2214731785)) (lf 11585104751532957909018) (lf 70925010313249) (lf 3244331)) (node (lf 6936696433977169445004) (lf 117111747289221) (lf 15638257893) (lf 3244383)) (node (lf 29139809902627) (lf 647239) (lf 15906709713) (lf 425991))) (node (node (node (lf 11074183301) (lf 13892943916) (lf 11074183301) (lf 11074183301)) (lf 7449468971) (lf 53332555702301) (lf 3449251)) (node (node (lf 10403094675) (lf 138551887888456) (lf 10403094675) (lf 10403094675)) (lf 138551150084252) (lf 6913040483) (lf 3277119)) (node (lf 86441664369572614550798358) (lf 40136939708425) (lf 16040960235) (lf 3539301)) (node (lf 125355869642914) (lf 15101206729) (lf 811059) (lf 15033491552))) (node (node (node (lf 40133852274697) (lf 15301640244) (lf 40133852274697) (lf 40133852274697)) (lf 35737416605713) (lf 123709890928797) (lf 3211543)) (node (node (lf 10256524826167014998022) (lf 138552693194836) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 17114325151) (lf 13134568226422340206660) (lf 3408201)) (node (lf 53328528777241) (lf 8560262142083443753096) (lf 16980484331) (lf 3342703)) (node (lf 57727649128485) (lf 1531274456545771588) (lf 8523833451) (lf 1597464))) (node (node (node (lf 95118293049477) (lf 548928) (lf 95118293049477) (lf 95118293049477)) (lf 1466515) (lf 6376087583) (lf 3440927)) (node (lf 102815008792731) (lf 1728707) (lf 108203214782563847118798886) (lf 3391829)) (node (lf 1335331) (lf 7315529805) (lf 69826438324327) (lf 3539325)) (node (lf 102816082665643) (lf 1540295950055653446) (lf 16980345020) (lf 13087506460)))) (node (node (node (node (lf 873787397950718084) (lf 15033172008) (lf 873787397950718084) (lf 873787397950718084)) (lf 6936768500368374268044) (lf 999920078253867162) (lf 70927023611969)) (node (node (lf 5436088337) (lf 15435874371) (lf 5436088337) (lf 5436088337)) (lf 103916399648939) (lf 12987084341976316379168) (lf 3309873)) (node (lf 8117414155484147122316) (lf 8412634141899923931268) (lf 1908965) (lf 3408225)) (node (lf 24741763391493) (lf 1695943) (lf 1071986469257216176) (lf 524295))) (node (node (node (lf 73735) (lf 126455380754476) (lf 73735) (lf 73735)) (lf 12819243183) (lf 68725718556701) (lf 3178761)) (node (node (lf 14161240211) (lf 15033172047) (lf 14161240211) (lf 14161240211)) (lf 69823350956091) (lf 6913024035) (lf 3408193)) (node (lf 12819095707) (lf 12101532530700077023300) (lf 15772442795) (lf 3457383)) (node (lf 56627600613411) (lf 1728595) (lf 1859763) (lf 15436144742))) (node (node (node (lf 79174032212100) (lf 12482773050) (lf 79174032212100) (lf 79174032212100)) (lf 11879702701) (lf 139103053717709) (lf 3408153)) (node (node (lf 1261025489527685128) (lf 138553498501216) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 70922862469153) (lf 13134568226422339960868) (lf 3539273)) (node (lf 35736342700049) (lf 1679555) (lf 16980484325) (lf 3424627)) (node (lf 10920940892388331929636) (lf 121510599237843) (lf 8255135803) (lf 14227767320))) (node (node (node (lf 1187975) (lf 1695808) (lf 1187975) (lf 1187975)) (lf 169328347856932) (lf 123710025195679) (lf 3457315)) (node (lf 120407194820755) (lf 55530505183301) (lf 131407143526567) (lf 3539285)) (node (lf 2886000675) (lf 7315628109) (lf 16040943847) (lf 3441023)) (node (lf 1053944579064430763) (lf 1540295950055555094) (lf 70927023824959) (lf 116558702215196)))) (node (node (node (node (lf 4630585349) (lf 17046683688) (lf 4630585349) (lf 4630585349)) (lf 8707709976289488437388) (lf 53332555816989) (lf 3195139)) (node (node (lf 11879456905) (lf 17046683715) (lf 11879456905) (lf 11879456905)) (lf 846779546229620890) (lf 123710025179297) (lf 3424565)) (node (lf 2214846487) (lf 6912811079) (lf 7449976939) (lf 3514795)) (node (lf 55528088969221) (lf 53331750395977) (lf 1007735) (lf 13422362631))) (node (node (node (lf 1122439) (lf 524340) (lf 1122439) (lf 1122439)) (lf 12819226791) (lf 123709890978005) (lf 3326221)) (node (node (lf 85771907383428) (lf 15436734566) (lf 85771907383428) (lf 85771907383428)) (lf 69823216705567) (lf 15772459235) (lf 3547567)) (node (lf 8191210140627843104918) (lf 12101532530700077006856) (lf 59930565189677) (lf 3359083)) (node (lf 15503515811) (lf 745555) (lf 1040503) (lf 17046757502))) (node (node (node (lf 24740957888517) (lf 12482895930) (lf 24740957888517) (lf 24740957888517)) (lf 3959857203) (lf 8265136760400524181660) (lf 3522841)) (node (node (lf 153933775577096) (lf 139653278580836) (lf 153933775577096) (lf 153933775577096)) (lf 11806492703664705503264) (lf 1044961022799544484) (lf 3260747)) (node (lf 87046200935750735069642768) (lf 1925327) (lf 16980484269) (lf 3187075)) (node (lf 1400875) (lf 119311307415701) (lf 14020102025499227553884) (lf 16912449560))) (node (node (node (lf 1302663) (lf 15435874368) (lf 1302663) (lf 1302663)) (lf 20669964324) (lf 1144037465621381278) (lf 3309863)) (node (lf 1279039888305635340) (lf 55531042086981) (lf 1071984270166769830) (lf 3473751)) (node (lf 87650737709102135901454371) (lf 14832738501) (lf 17114718383) (lf 196615)) (node (lf 11068262641749675245580) (lf 123159866671304) (lf 115457138711704186634747998) (lf 138548935098396))))) (node (node (node (node (node (lf 1335429) (lf 524328) (lf 1335429) (lf 1335429)) (lf 103915728511147) (lf 104576584825608357357961242) (lf 17114710238)) (node (node (lf 1187857) (lf 1695811) (lf 1187857) (lf 1187857)) (lf 104465551376534) (lf 70925010329681) (lf 3506473)) (node (lf 121506840682651) (lf 125907840344261) (lf 57731139051561) (lf 3244381)) (node (lf 15235113123) (lf 8707854109071898083468) (lf 16040960177) (lf 1105960))) (node (node (node (lf 13221568645) (lf 13087637548) (lf 13221568645) (lf 13221568645)) (lf 7449485359) (lf 68725987057749) (lf 3326211)) (node (node (lf 5570256915) (lf 123158724870216) (lf 5570256915) (lf 5570256915)) (lf 139100905906333) (lf 1013431976446263456) (lf 3522875)) (node (lf 4228112407) (lf 1646665) (lf 7181459499) (lf 3424613)) (node (lf 125905692565667) (lf 14027432137) (lf 1007699) (lf 14227767303))) (node (node (node (lf 22541666164741) (lf 1695796) (lf 22541666164741) (lf 22541666164741)) (lf 35737416622121) (lf 139103053766813) (lf 3293455)) (node (node (lf 17044108140563) (lf 123159530176596) (lf 17044108140563) (lf 17044108140563)) (lf 140200551866543) (lf 1876069) (lf 3162439)) (node (lf 53330676293663) (lf 8560262142083443769540) (lf 13429720636300764741676) (lf 3244399)) (node (lf 26940786663433) (lf 981901281160872082) (lf 8389615723) (lf 12482723864))) (node (node (node (lf 95118293082253) (lf 126456320278586) (lf 95118293082253) (lf 95118293082253)) (lf 11289668610479358230546) (lf 6510338079) (lf 3391773)) (node (lf 32437673615379) (lf 811075) (lf 57731273252903) (lf 3244369)) (node (lf 123156108132508) (lf 1679437) (lf 139104127393965) (lf 3441021)) (node (lf 58827831861283) (lf 990910679573102740) (lf 139104127525053) (lf 102265050841116)))) (node (node (node (node (lf 1335443) (lf 647208) (lf 1335443) (lf 1335443)) (lf 103915728511141) (lf 14967070931) (lf 140203706269886)) (node (node (lf 3288473609) (lf 15033983072) (lf 3288473609) (lf 3288473609)) (lf 11585104751532957843482) (lf 12987084341976450695248) (lf 3391789)) (node (lf 8117288054694580748428) (lf 125907840311429) (lf 1908967) (lf 3318163)) (node (lf 55528088969251) (lf 778319) (lf 15638077617) (lf 1105972))) (node (node (node (lf 13221666949) (lf 116559775957036) (lf 13221666949) (lf 13221666949)) (lf 4228243495) (lf 68725987057693) (lf 3482023)) (node (node (lf 12013707411) (lf 139651399532616) (lf 12013707411) (lf 12013707411)) (lf 1564735) (lf 7181475939) (lf 3309887)) (node (lf 10805829783) (lf 44535120453641) (lf 15906726115) (lf 3359079)) (node (lf 125355399856260) (lf 14027399313) (lf 679987) (lf 15301640199))) (node (node (node (lf 40134926016521) (lf 15435874356) (lf 40134926016521) (lf 40134926016521)) (lf 35737416572945) (lf 139103322218701) (lf 3227927)) (node (node (lf 10671546515) (lf 139652204838996) (lf 10671546515) (lf 10671546515)) (lf 35738356162593) (lf 13134568226422340206628) (lf 3424585)) (node (lf 35736342732817) (lf 876611) (lf 15906726061) (lf 3482023)) (node (lf 57727112224777) (lf 186923151433810) (lf 8523833435) (lf 13422362648))) (node (node (node (lf 112711552966797) (lf 1597504) (lf 112711552966797) (lf 112711552966797)) (lf 12550824099) (lf 8523603999) (lf 3178785)) (node (lf 102814874558611) (lf 1859779) (lf 108203214755541699262988326) (lf 3424597)) (node (lf 2617548835) (lf 6241755205) (lf 69826438291503) (lf 3359103)) (node (lf 102815948431523) (lf 1540282755110715414) (lf 139104060407996) (lf 109961632350236)))) (node (node (node (node (lf 1089541) (lf 15301640232) (lf 1089541) (lf 1089541)) (lf 8707709976289488486564) (lf 1810525) (lf 70926889394241)) (node (node (lf 5436219409) (lf 15436636262) (lf 5436219409) (lf 5436219409)) (lf 855787295844221098) (lf 123710025212121) (lf 3195187)) (node (lf 8117414157133615890572) (lf 8412670170696942895236) (lf 15638241481) (lf 3440993)) (node (lf 55528357437477) (lf 1827023) (lf 130857723101360) (lf 1105984))) (node (node (node (lf 188423) (lf 138550008840236) (lf 188423) (lf 188423)) (lf 16040468655) (lf 68725718491165) (lf 3178765)) (node (node (lf 7748434236364146507923) (lf 15301640271) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 69823350956079) (lf 7181459491) (lf 3440961)) (node (lf 14966579355) (lf 12101424440460528091144) (lf 1071986469458690218) (lf 3506535)) (node (lf 56628003282983) (lf 696403) (lf 1728691) (lf 16912449543))) (node (node (node (lf 109960357789828) (lf 12482797626) (lf 109960357789828) (lf 109960357789828)) (lf 11879686289) (lf 121510330736797) (lf 3424537)) (node (node (lf 153933775577110) (lf 139653010145376) (lf 153933775577110) (lf 153933775577110)) (lf 1441187619047604256) (lf 130307497681093) (lf 3162443)) (node (lf 53328528744465) (lf 1794253) (lf 15906676941) (lf 3539315)) (node (lf 10920940888539839889416) (lf 119311307530437) (lf 2072701) (lf 15033171992))) (node (node (node (lf 1302673) (lf 14227767360) (lf 1302673) (lf 1302673)) (lf 20669964338) (lf 140202833862815) (lf 3178789)) (node (lf 981871590655615122) (lf 55531042054213) (lf 1071984270166999238) (lf 3359063)) (node (lf 3422871587) (lf 14027432133) (lf 17114718443) (lf 3473791)) (node (lf 1053944579064422562) (lf 15101272277) (lf 70927023792191) (lf 123155772080156)))) (node (node (node (node (lf 4630618117) (lf 11543150636) (lf 4630618117) (lf 4630618117)) (lf 1433647) (lf 68725718605909) (lf 3227907)) (node (node (lf 14027071633) (lf 17047249022) (lf 14027071633) (lf 14027071633)) (lf 855786745484361882) (lf 123709890961617) (lf 3473717)) (node (lf 4228128799) (lf 98531217785703672605851654) (lf 7315742819) (lf 3539297)) (node (lf 29140078338053) (lf 44535388905489) (lf 974947) (lf 13422878792))) (node (node (node (lf 1237127) (lf 548916) (lf 1237127) (lf 1237127)) (lf 16040452263) (lf 139103322218715) (lf 3162383)) (node (node (lf 116558702747794) (lf 16912449615) (lf 116558702747794) (lf 116558702747794)) (lf 11732696719070832476190) (lf 15369789603) (lf 3178821)) (node (lf 1318945) (lf 114912455614661) (lf 68726792478765) (lf 3506539)) (node (lf 15503581351) (lf 679955) (lf 974951) (lf 10469212184))) (node (node (node (lf 42334217805837) (lf 13893058618) (lf 42334217805837) (lf 42334217805837)) (lf 3557187619) (lf 1826911) (lf 3195163)) (node (node (lf 1269787) (lf 138553901154406) (lf 1269787) (lf 1269787)) (lf 1441222253865205792) (lf 1062975421309026468) (lf 3293515)) (node (lf 87046201075363972919820304) (lf 1794243) (lf 15906480301) (lf 3219847)) (node (lf 32438747504683) (lf 990910679573217476) (lf 1711438235534573676) (lf 17046683672))) (node (node (node (lf 1433735) (lf 16912449600) (lf 1433735) (lf 1433735)) (lf 1564851) (lf 1144036915530023070) (lf 3375401)) (node (lf 1279072873855819802) (lf 55531042021381) (lf 1908841) (lf 3490135)) (node (lf 12013838499) (lf 15906480325) (lf 140203773452463) (lf 1105944)) (node (lf 11068532859376786292772) (lf 1794139) (lf 115457138711704186634747966) (lf 139648446742556))))))
set_option maxRecDepth 524288 in
private def p1724140 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe5c23e42eb85d60c92190c2eb064116061cc858086470bac1914057807a015a11dc23b146129be4f785e08c8b19140394a3b886a28ea536c26104be0664310461d8c3a000223ac475027929ae48284d48d3b1a7429c875b0ece177a353c6bd0d4d29a614682750d321a963b886a48c6b1dc431a4a6784ae0954042466183de0a5a30fc0e90002187c33046d986a215c436c875f0e892996204860a92ef25dc13b4a63807e0104143497f92fe178251cc85f1471298613482a114b9297e1348a5d83e20a5a52dc5770c1129663e0819b0fb1295e1788a1a94ab11bc235895e8cdf19bc0394329891e0ca41f6466f8c7e1d743374a538ad6164a3a4c5c50bc119163a4864494a3066c419440d881a0a62527c86308ca21aa086c067021929262e286009487290c524431985d20c62526c5110af21662525c5770a9e165a0b5c5c502d529262cc859b070614b41b24a47818a0fc2522c1a10326205a49cc80b12721f82521c2e905d60d1a520c2cb059a02124bcc39907261662379c6f312f2179251fc3b707e528f62d185a1144528ee0b58276945312ec5144a398f2602120b5c69d02d6178251bc2c50c1528d6178834c946712ec25e8580946314cc0f94a2f8a2213e2516c3bd08c20fb2515c5c50c22180230cc75d0c320002361c7590d8528a62bc84f6944f09fc30446fb83621b2a316c4910c5a1bea512c72f0cfd288e13b8a21926a0f3a50fc42f0bc11b863708350943b09dc34d80d4943715642704a198a32285e1fd85c2942b06cc1434a1381b6274416f4a11882e17b2507c0dd141b1a6c13b4a0b87420cea504c2af050d281e2d485ad0bc6281632e84ce940712cc25a88f09403109c1e749ef8b4e0f3a4d5c2f713dd25de2d783ce8d0b25dc342497f93560f3a394c31d09dd19764bf87288caf1d6c32b46338c661972320c64100e527fe12e819b04e709cc4fec69b01b927ee178833893f3144c2e1462f8c5e1a124fbc3a300e61b8c3ae863e93eb24440ed46838eb61a0a4f9c50b09b52446488868293e3244436746db8db60d4249bc6850e9e1962376c9370dd927be25684cc93db056406b49eb89a216ac1e849e9885223e24f3c3a90951279617b897293c710a44f0c2f707a5277e0a689d893bb0fec4edc5170b85276602880dc93af159c2f849d5832a076a36ec7090c470d4431186dc93a701bc10e465b8e3a196a479c4bd11e617a24e8c9110cad273e12e8930939b13fc26a81a1033620024e5c4cf0b4a177a4a3c5a90b46251a48cc61702b224642ef46f788960fdc1f341b18ee21bda0d6c1ad000e06c2356c073057e19143a486ac93930f041f249c78aee15342c849c58aea130427b49c388e6181a3b7c76f0ee21a624e0c4bd09b11b5e1d780848c37186c36b8350937f12b426749bd8b8a177a4ddc25d04f6248c2ef416b8eb61d9a0b3c16700ee05aa291c51d0a4613324dcc3b707e1024619c8091066926de13b89b58b5e0f424d9c5d1051526c62d185a90c0126be2d285a909a226b6483827493571d9c377c75b0ddd26a62d485e0934f18c404289a581da0b0c14c463183da18c2334c6d906a118c616082968c5718c433442c98c561bb41e842c7858e0b2404249a38aaa21ea4d0c1ef0539267e2328600933b0a942f6499b8a32170a4ccc93507a1265e4b582de932b12ec26c46678eca199a4c9c2df132325ac13e498f8a72105c2f4498d83ba14da0b2c4a1095204c40b2498b86fe0df42f449898af218224c3c5c50a86177a4c2c91309dd260e2e585e093031c54249497f8e9e1da24bec90709a125ee394874f0de125e638e876a92ef18bc34f466b8c6619aa349c74f0d251c963b2872492eb15742f5462d8c5a1c5a4b9c3b707a1197e3af865e8d1f1d9434746918d3a1d6c34849718ac617aa4b7c2d712db09cc4b5c8e90d691a2e3af868a9117222c00a49698f5222cc04249678d221c9e3ad872690b321643c98014928f251c16c49658a1a170a4b1c4bf09b9258609b80f692bf01cc1a886410ebe1b624aec50f0b85256e25f85b892b311341f0495787ee255628a85c292a30fdc4a8495388b217b24a8c44b07c1246648c82de929f12444a6c6b90e371c7438d494b89221d8e3b187650e29252635a82de928f17fc49dc93b0edd1cce3ad8732928b1dc43b749438e661d6c3ba494188ca124249fc7750eb61bea49ec3c10b7124ee3b886b29273114422083648d4718cc351469b8d3624de3b286548ea316c42f087510ee21d8249ac9210d4118d63a885b080a701cc029863f0eba18d2324c067043918a603986290c9124ce21784909263064c13a492f834209d2494c515125124b617883d09257185c49249298ab2136a493c25d033609d2492c15905b5248e4768766924318c4379491f84ba09da48ec91905b5246e0ac82db0bc2246635a89178eca1d8a48ac3b10949244e391872f8ee21cba488c75b0d6d243e00080730c3a1d7c320490d8d6a0b5a485c25d058a216a310c0010c3f188430f4909899e241e34f89058e9e1ca2481c8fd04ed240612e827491ff1bd416b86bb8c661aea47ec6a111f718c437988f9876e0f3a47bc2c5055123d63b286ec91e710fc227836491e300041a8861f0eb21b6a477c44b0bd123b6316869c91d7172c2ef48e98eca1a6a473c16302c202121b0c3610029239620e84610921) (q (ReplayFast.packedGroup 6 0x20ac53d851514a209f4350869f12422414569824910661464548882895a71454528827d11d21ad434f862f09fe2b640ea82d9028605540a5822f15a52b8628c885a95a7294413e869f0c5e13fc0ed80510bd214e428c8a5104fa1a7c34986a112422b4a568c85b159709f434d89d89137247c15a8aca90572a74568824f0492091c53d882114a220cc412882b0f12097448f86a10d3e170c32d8921120a2a4441483fb1062056450789ed008e074406580c90c8218742f484b1113526fe00489be95a32a7456c8159028605540a58ad110ca218c0cd85c307f609f442d869f00a2141c56fc62f03b52b4648f86a10d3e23a4490862f0d261ad416c82af056a0ac42f485390aba29442e18adf07f61eac45a88310c82080c1db8ad095bf14e45288ad300a22b7c0ed4a518326294256fc5050a0e23644c488dc95bb0ea42cd4adb806e00d406c4ad9932e21940cd899295af1a140ed4ad581921882569c79d114220a432083b70326080c568c639159f0f4400f837300c12b362b185e8932f265c48f4acb92d60b6a564c31b0ad613da563c19313252b1615b82b90c492ade53c883b156e20f2561c4d10e561a5c560c31d06712ade1db8ab709fe146428a850f10862134427805105ee0c7455fc33905930b243664abb83860b7a55bc847108a20fc3c785c3153a213453d881f0492065c55b832707f6212c0ac82df0d661ad435c89450d1e1c9438d8ab110a617a429c854d0ab607fc54081e307fe2aec2bc884f157b12b428184ce9577181c304845f148212442498087084a2ae61d1861b0dc52ade1db884300a2141c17b81db05921a0255ac33909a22ace39286cc950f15745434ab18ba20ad44cf4a81908e2a02557c197099d2ab606280d8815702ac0684aab82b2052c3fb4aa9876e27b4553c3f1154b06c43294aa388520f3a4f9c4bb13e52a861a084d894f31f1c3e28a9d0fb229643e489010d3e241453c87db0a0612b42678a9f8a7217a253cc25d153e29ec53c4a9f855e0ad44c487de953b15542f4493f8bfa24fc1f64a9b89fe146425687cf15330bdc2684a97883210943704a95873612924cfc5bd133d1b2631286c9063d2a4e25684ee9523141c17b89ea951f06042dc4a8d8d9e1dd2518c00914612a2e231846912bd2a26025815701b9092e125805904052a1e416855b148700245214a8580221c3a541c76f0bfd2a06009801100121cd253fc0130022002439d4a7d8d121b5253dc55d0bd129e63e18a7794661ad4474893094eb15e43034729895a1ca2539c6730cb117c615385f094e319cc19c45f18aba17c252ec58d0951290e00880130dfd28ce12482d89463004c0088858937f004c008871c8eb7004c3ad49bb88be182a4d3c197137d227e2c685e8913714e426748978a1a12ec449c4dd09b60dfc02a488f93a20372445c95d0fb522160cb81da90df0ec425448418762166a324c2a10c91209e3148710901709c452e80108fdb09c407782988f9b12f42dc47a984d20b1414f47a584e209bc1af479b84be0984310478b87060dfc1f24783895e18d23bfc4b10c691dc6137829c8ecb16dc1f2475f8fc2066c3fc475d916607bc0f880090eb700443a1475985d20f923abc6190c4219dc36d85410349085610d82150a9e15640098009035d1d5643a81f1001221d40f781f100221cea3a9c2a1134d1d3e2e589ba802b1eb400a473f8f721cfa39ec77f0e791cee3cb873a8e6b1e3c39a47438f52222a390c7b50e411c763c1871c8e1f1ec438747058f7a1c12381c7870e051bfe3c586fe8d631e7c35843658f4a0d92175c39505d50c861ca832086470e54191431f871a0b8c18f43658f360d92009c01306c900260048364802300441b24015911e005239fc89b00291cf63e680148e7721bc00a473590820052390c89700291c763f680148e1f224c00a4705913e0052381c80b00291bfe41380148d63221400a435f86be0052176c2ed00290d561aa801485d30ba400a42ef85de0052313c6b10c4d199635886648c7b1ac431e43518e1e0d42039c70f00e5000638780008dbf1d6439d467b8eb219ea327c7590c9d1b263ac86c884cf1d7c13346698ebe19a230ec75f0c391b4e3af87048d831d7c36046398ebe18e231fc75d0c7d1b1e3ae87428d7b1d7436346898d7a1a22338c75b0ce11b3e3ad86ce8cdb1d9433646438eca190a054c71d01511b4638e86fe8d2f1c7436946478e9e191a33ac74f0e6919ce3a786d08c971dc432544078ee2101a0bec77102f916c63ab85b08ce31d542d8466d8ea616c2295c73f0a55192e39e852a89731c8425c44078e06101a1a8c6df06a1099e34b826682fb19c40be46478cea05f2321c67302f904b6336812c8153192c05440738c8e01ca31fc63f00e5189632180728003189400046278c4e0002501c9791485269e13489a68db30e4436c493985ce280a029c03500a523ce17788f28c63204449c460f84d218c20ddc039037506e601c81b8819b00dc06644b985ce12e22b9c3910ae50e8e1c583a286070b841814571872215c2238c38f08e10c16170830486030b84180431f80760c7a1d2c38b074913161cc8a3286270b14307405585d20c4a01ec03d00a90ece1c983b281a300fc06841c1808207021e3c2ed078d0c561748314862f0ba418b447f85de131223ec39708fd11ee1cb847a864b) (ReplayFast.packedGroup 6 0x11f25c6c8650bd62e3450b885a9723052c1e786ed01ad2e365c687c6971f18d434c4b8d85ee0edc5c687e712e61bd43198b3d10092e36153883b104206845c14b8b8a1e219a5c2c18917092e2649a827c970f23bc430885f11e6145426d84d903120bc41db8b8590762e0e4cc827c97030fc455280d696e3217c2218b7096ff15542f54b7d86fa13825bdc6d10e6d2de628a886496ef1adc16b4b758a9a28c249bc1db126e036a38cc6730e312d365a6860696e724440ec49f593ea0b7a5b7cb6f10c52dc622a8a3096df293c2484b6d828e0b6a5b5c93504ed2da60ac8a0e96cf0b6c11fc96b123d08f611e823f0c11278617b850713c225ec26a401b93260b7c00d888e96c308e45b046398c72037432a88e911ea09e401083d096cb068c13c46398036007431c4b638fda1cfc330c26f0cc12d860c181f28647170c28785190645249630a892496bf23a447a89b68e8306643a04b5d83362d742d685ab0c73266413c406381fe040c09280630c7219025aec19b03910d361d6834c96b700bc18a49e78892279a5acc43d08e6128a5abc04701b92cc629e8b3096ab0ef41df88f096a70fcc1fa83bf0c4211b636d846d0c49243e06580c9121d2d4625184a908be0e6c1f686fb8df60cea5a7c505063a16fc19c833b05e20e6c26c859109562d362b584ea96972d142a18769920a1da42ef4aa189762a845144b498b7a11942fe4ac98b7a06c44a283ed159217f25a3c91f1246260a5a2c543155d2d0e2de85bf10a628a44274b4187a21bb406c4b3f875a0fec2544b3d82962762599c3b9083e2ccc2f04abf85c60b941708abe967719cc378491b884e246a59cc18905e22cde50d8820966b15ac2c84b338ece1bbc1e64b1d916a2c72591cb1b16452cc62578aae82370acc08d82da965f0e6c2544b2d8462089c0ea411b82360a32595c2270db12ca60dd81d6964f15dc3034b258db612c43104b239642257c0a182b905b52c8612382b705b11a2e345864093d71c9447a82ff033a27aa58fc24f12bd1d06320818d0c39094e039869504a5151e2a3835186a21d0258ec7ab111a257a58dc24f02aa0b7a58cc05106711b7636e8438962f014419d4b1587160e3c2474b1395b62b4c4af49d5808e2752588c1550c492c3e06380da961b12fc1774b0b808e06740ed4b098b4e174c2ea836f0dc105be0ed816f03b12c1e29281ea960b01bc1c340c7818e0762581c3bb07a12c0646080130012004439f424b9166092a542c55515092bfe2ad8a7e95fb0ea425241498096052406e4a859172156c009800915092bee2aa884c95f315544194af78aaa1fe257ac79b0db52bc612f826103322bc2579c2af14292bc63108ac495df012c0aa80dc95db054c16d4aeb86de188a574c2b514652b9e01b803501b52b9636183028eff0bb417785b88c371b8430d86270d7e098c3bf830295c70e2c1c7849286df0f3c1b783d08c47188c384843a880f0ee4072842114f6101a569c2e505c20f42566c14305660b6a55bc24705620b62094c1430252035a53dc3b908020f3a0afc66f02bd29e61c8838f0bf912e617282e70c69017e02f84b91035191e40886468eef1ddc33a84ea8973201440188130f82201c48f86a1124212e44068a790b8614544f2881694f3204c3e084b9101a247c350892110221b4c40a83b707a20bc417b88170a2a155447984d88da712041fe46478012004c00887028973247c47486b50d42248432d825d101e0c9c28c85c307f620541db815913da0f444cb8a0f05b6032c00e808f0562014a02fc05f119a1f7443488510f72230445f88990f6e097443f891f0d321a8434f88e90d4a196c490862f120a1ad432388ad00a227644da80d902b2050c0aa814b11b6235428a85c3076e03241e883cf05e60be425c88e30da6090412488370ab2166c420849b1482182a369c25d05b20ac432086d30c3a10ec0c685d5080a074c0ba82908973251435285d1056a16f42ff828b051a0b6431a82270a4a05ec20289390c5212e2323c5190b860c9c48f86a11242196c34f825d117e22643db83fb11aa0edc0ac875b13da2a241e883cf132e037406580c9084a091c02381c703961904360861d0cd20c0c25881e70c8d26d60cd8a90905719ec0dd475b877210641e7472b899e075425581b309f1017e02f887710c2212412e87d5153a2324395819b12d91cae4598a7b105e092451982df055e0ad40ac88cf118e17a4305854d0ab611cc125c0090eb502a61c0810e80bf29e455b882b159a02a402f41c989a21cb439586a3124226d413c40a990aa208c4e781930a321454350869f10e22b4c43d405f959a208c54e81c880bb064c13e869f0d261a84125820303fe017c02e80a88393064c13e869f120a1a4c35089210cb61e54436887310aa21ec54885c310e20fec43c8a89076e2a8c1e883cf05fe0bf420c8a9f15b2090c0e484cf095e12c436d86e10c4218a4064814501ad07261218a8904ba064c0e881c9099227fc06c81450192189431081e10c8d2b6610181ff00c2078c30d8636959b2b3428a885510f609740cd851904f221c4350869f15a724844828a90818f06cc0628286815309740f081df03c61b6c37086210c520eec07180c7015129fe43a8a7e959b2b342f682a710aa21ec3f4825d0336170c13b86a10d3e24844828a9110e20fec4f488789057))) (q (ReplayFast.packedGroup 6 0x120e117886114ea216c42a810910d2185c2f98051142e091c1278b3909fe143c28a886710ca066c25681590f222174241831d0b7e032c356862905b61d3435986b50e5e1c942758487099d2ce642a822f10c229d442d8051142e093c1238159021221a430b85f30f261e4442e832115c22624433848301961ab459bc99105b52b863c8885710ba066c0c6819910ca243c514848310cd29d61fc899a942f215408488690c2e056444782de936f217c1fb89e716b2296c51849b58c4a25463cd8276904312b45a5422f8f8e2b8408488690f22215c42e895110aa28842138a1710c621941fd885b076e2014028822f05e225cc5af8b410dea1ad439886a31636144c13e8277104206240c685a30b5a15645e38bb4845f26dc028810910d22884218841f136a1e4442b885d14ea1a64350869f11da1cbc32d86970c5e1adc4ec8aef02862cdc59c85390ab2177c41085c70492257c0e9822f05b12ce65a784d90976219a59bc18903262cda53ac9b5179126de4da876d0ece1a8c377851304fa2ce44db4a2194421db43b386a30dde25da510c9a90bc209dc2d38a20942f26d408488690f22215c42e841f0862285c42d82f712e61bd437786a30ece09f413b81a30b521e6c2ef853b0db525465bc885b021221a43c989b514ea25cc17b886510aa184c402886b12a2219c1908a2892a326d453a8b7910b60424434879110ae2174282895110ca215430b8613076e23e44b9831d06de107c2ec82f105f22f1434c8bc984fa144c0c48b36978b16fc1db81b1147e0fb406580c908e224e4386879b0c6929d637a86a30dd606c45bc885b021221a43c988550c2609f413b886b0b4616b42d7825f064229d422f83ed063a219c5148865134e201253ac72f10be1e4c5e28a41179229d44334bc9810e1cbc0d8879110ae217418e8a3f100a2f1e18e8505033213ac2778231121d2f16306856b0af2219c18e88050a0a13aa5bccae1021221a41fd88630c2e2152570c9b50b85285e0848869084e285c43149b5900a2de40cd827d0d421a7c4908905136a2b825e1c19b09aa26bc3b44bc1856e0ae44af4b238b8a1c4c38f8715128a1aec48b8b23169129b613e8a6d04ed2efe2e286530caa195c4a289170d6e17f4591c9bd0a3a2c8a5dec3b71401252e4a585e0977725145154bb98d4609d24e8c2db13a2036a5b7c10910d221ac2e28b6f0ec71d8c2f04bb7829a24ca5c6cb8d0e292ed64f988669287250c278464f8c9e0332243c51d0ae5120e0288505063a16fc3c8885710ba056406d86530caa19640d8872f122e19cc51683f307ea0cec2d385ab090e119c241839d074213ac4af81090a3a17744344bb388ca119c3564bb18d022ebe474827c92c714544b14bad84d606f41434bab96f60fd25cbcb97124925364a68492973b2e7426c4ba990c61f1c5278159092518de31f863700c1173e17884d88b9b17342e74ba7876e0fb25d2c2fb0f35173e2e7895e96e30fb4568c5ab09d529ae26085b88b03110c1f041c5855e0b5a084c8550212218c3e381590f222174402883b0b022b4442d85190b860fe443081c5153a17a443285390aba066c410827d04921a8434f88ed0cb61a4c35b89ed15de07fc16b8a3d8196073e11586ac838b2154084886302b21e4442b885d082e23e451e86eb0dea1cbc35d86a30c6609f413b89ed01ba2bbc0cd818d033216b40e581cf038a243c43282d7046629ac276886695a31604435883b100a215408488630f8e05643c9832715a2219c5b88ba38a2a2e864328b8583362b2a5b8c5c30a0a0c9c08483fd0b7e0c745c2856b0aee2dc454e8ba110ca1c8c2568b9f8e5e13aa5c2c8550212218c3e381590c12181c157813b08f6110c2f48ba10aba1cb441086bb04920b5a568c50f0af21824141832109f9160641d880510aa042443187c702b22e8c433850f12ba1604432855514d612ec4f984d905e22b441fc8861076e2e122c0c8550212218c30a85f30f8e05640cd8a4f173e264a1bbc51509b20ddc11bc59b0b2208dc2c04ba390762e8c40244c58b36164411b84c49747215408488630c2a17cc3e38159149e2e7c16f86b50d721c9438d8491082e2e8654e85e910ca14e455ec19b15792e7e42a810910c61f1c0ac8249104215742f4841709221c7c351863304fa072c06e4b9d806201525c5c501095a2e2a506ca0d01ad2e6e18e84ea9733117c30346278606189c3624b9792d609da5cac3f913f12e3647a83ce8d3709f434d89de97171be437e87250ce619d42688339038a13ba061c4eb0e6e1ccc368877507da169c5a440bf817e00140614b87876e0f3c5bac3ed11ea1be2535c189032627cc2b1882083931b4435041098212072443089cd87ee170a0e4c1090b860fec42d88051076072443289a78a0e254617b8b5c839315540e4456792f60f32084c1c90aaa0422289c19304f904260e4855d0212218443281c90a722084289872d0d4620ec0d0827c8a27208427f856705ee216c2898805134e219a2b3c9cd1075042622585ed100a219441d819b0896170427f81c90a72217c08485670aa628c41e083df04fa0bc4535869e8213112c2e081c905522e1c52e81c910be04244a883c116e92e1e225837f06f61bdc08484a883930724477886083932e1c4328855171a20ec5c58805095a13fc0cd851910b60bdc0e44b938262) (q (ReplayFast.packedGroup 6 0x177a617c04f141526a64748917135209da4d0c2a101e21e944d04c2d88a617b21bdc59906f6164a4cfc5c50c22267a615c19f0f3530962138c24925f09744974c298a2a131426c4a6984ba29a2119c601046617f2613c0730e9523f647e827c984b150c0d08bce9847152c26d4bcf8b96240449185e2977703c414c45318a620a5a459c4470bd921862a685ea8ebb24945dd86b280cb01943ae41258d4609f2032c19b098e185c0ac888911621e9c2d485cb0b8e172413a88610d4223b431586b70ece293c58d8241048e0924417806512be04662a0842b0bc901961578119024a09a445987f50542298414b829901e2092c032855f13a501960f78bcf00ca1d0a459c42f01fd01960f6896903e20194125475d8336185c1578889116622c43d38baf0d6a293c58d8241048e09244178c2111da1d9c5df85df0bc214e42a0842f08361fd44af81190566218413482a114c60a643a987ed052e03c432481ef0eba01943a14c21833609f2032c3ab00c9307e2e28bbf137a178460ec5410836257a0c6c199031a1882337c5570a962c020aec66f02b9306e077845100de044a5bbc68316ed2216283888498330a8414c4c178dea0f4260ac55f0a9e2c02609c0f1022914de0f8854f0aea14da608c4291205303e0788414981b16cc26c4c0b888617a21bbc55706ed3026020804309f927de1ca839909f90ca621386110b8a17843b08945169206c41db85bd08ca1d9c37783cd0ed61c6c194899f046626e40938391006e1244247809506d227da30dc2e10c352e8e5718ba297e70b845f94bf18b7a2fc25d9c38f176511861c784609237185c48d490f806e243a236c38f08d929561c78a54880f1754203493f8b7a24fa545c38f15152b462df8ad097530b845d44b6385422d8a5aac2e516a92a862858aa08137185c04d40278a32009a191c04306452cce2e48b32935714044d54ab18c2a2ac25a8c55516a12be62ae8af8948720b45214a3190be28c2175c04305d5083646280090419301e0c181c0972310d45c846858d0a09d253eca7d0675301639c868903a929ce53980da853b07c414e4c0385f6068c268420d918a004c00887048417185c102c4271441041e2568501099d01960328005006200941058205041a0a640518387020e03da568c1b10e5e2b441f94c01813e0e1a496c4ab0b5624b426e4bff89f60c86021832097fb06cc27d4a938a022a4a5fdc3a102b612525fcc3a109252fde15080ef02291ca6280872897eb2efc4024bf385ea0bec4784bf188ca2f6c2d383ec97df171430885fc9227244c2754bed858a182213dc83d0fd209ec0d082a710452fae1e385b897330fd42b58b9897d32c9431a4be7827611ea5bdc3ed16f613aa5f2c3e307c20df418a413383ce192a059c0b302652f8e2dd82b70ade17fa5c6c15308522e325f0c5cb02110dfe1bf831897bf15f43044a4788be291a5c6cb8d09212f761cc83970c0d2f6e30a899e97b31914331895f01d2174c1464bd782b22762099c13301a12f5602480dc83cb1b6c0f2862497a711cc305408b8116080a537c6a111da24843b38a6e97a310d447c4bcf800a003c0d74bcd885e252a5e5c5c5143d26fe474891704ea16a42f147f38fe626fa5e4ca9d082e288a3bac7330eea1cdc36885bd07da169c2fe40c3863a16f423280c30b4a16ac49f4bc78022002405e4bc58336098413c4bbf8b8e14ec2ef44cd87a216ac266441d883a118c2484b25895e2c925daca05130d215e21188569753186435f830092fb0f7c178897d04f92e8e11284950922025c095862481fb03f4081840501d52e86113822309d928260628a0896f309d42d684d096df06443104b598aba0aa25a8c50b13292d360cd84d49673116c2ad85ee964715d426084f88daf293457086d6803b00741824a298a1628a2570c5790c0e04ec3044ab38d662492553c5c70a7e177a527c1590c2e0b7a501c5e1149217fc20083750a3a1b72253c56d12bd119e0a28467154e036a1a5c41b085619a21a3c6570d6e2c6a04dc159084e124201ec57909f9009e1fd83ad068e0d2c013803d0136027459f84a70812280a50bc159133e036c319877a936f107c4af4865922e1a0242ec4cd15660cd2241c5c9145a120c2f0485b8836215e2e485e0900b17842ef837508361b6a3c9c53913e51e46127815b05bd120e48b86f888c3119c230895e8213042441d422f88be2d32084c805021221a442a848310d6184c2e2822f10c21f1c3c8885710ba1e4c28785c307ee218c0ac8b6f083610ac5918ba90736216c29c859b0b2209042b582df12762d2242dc6130b8a24644de82410ec216644a2856b16911e4e11788610f8e29d442d8051021221a442a848310d6184c3c8885710ba219c2dd879310c605645b78a4f083610ac5df80dc8f27120c43588670b7608bc4308a7510b614143e3805110aa0fdc2e1851510ca066c18e89fd0fce11345d1813f0f260ed45a84793827e052c4f387e7089a25641ef80bb0629120e3c9813f100a08bc43087c7090629d428a8ba110b51e4e40284830b82120c28a8865033608bc43087c714ea216c028885510be1e4c4fe87e7170a056443189b7089a21bc52049fd82961d364fe827c890708bc43087c714ea216c0288855021221a43c985c307ee0c8443186170906056450b82af048e093c16d8ae11321) (ReplayFast.packedGroup 6 0x1442d18a0e92a725745f28a7512aa170c4a9813509fe167c2ce85a3178e066c13a86990d421a7c47686610d4a196c31789050d6e1d9c29c84d10bc20bc420b83df0b6616dc1e087a100a22f5c34281d717ba06cc4fb813f059e279c43784a90b1218241628a4102120d944c6828a93ef168c16d8a0914391e862df88aa8f2716740ac89190f261e824a9c13513ee254c2e083f707f20c8460e8a1f178e2f945ee81590b46066c13a86a10cb616fc4ec88aa987f30ec4068501103130ee2838503115530762e08bff953a155422a844307b6138426c81810b6a12f4008836500121dfa4a9c13513ee170c5ff851512ba254c304860705962f7422588ef08e617b42c6854d0aba156c254836511ce23da5ffc13513ee12044aa8a7512a6182430382cd08f62ff622183c110e92f962df881897bb16fc4694bc78b7e2362542c3c10c8d27de53a89f70b820c842df88df143f26242bc828309f927de2e1850f0a6d25e62df883492a7170c53a85770b0617a4605845508b200445ad800900260d941768be48a6f16fc46f4273854e254a10dca4514a2200209ac5bd0b4604d441c821b11ae20740c9893104e61a7c471862f120a2204124853709fe170c1fb8bad07f6233c45785bf12f2014447088dd03a612ec5fe45378b3e2d140ed88dd00a2277445742738b7a086c46b81351072168c49886a10d3e24844828273119e25e429b88dc92f316f44fb45378a6e105c54e42738b3e23bc1fb844b0a72170c27f8aaf153a237210dc5bd103a16f410d88e3026a20e42d1893111da1adc0ee8880843716f409a8839118622742d085a3103a064c49886a10d3e196c49086930436233c511836f0eb62a8c54484170ffe17b42f482a50a722204084824902b209cc56c421b8b7a04d441c85bd1102168c2de881d12621a8432d8a750435173e0288a0e826b16f4440881d0b4625e447181350ffe09dc4768767143e173c46b4a1f8b3a185c50f41358b7a220409a85cf8b9e26124fbc9a7143222ba2e7c5bd0b42168c4ae85c107ee0fec46788af04ee269c35088dd124212ec1e885590b9d04d62de89850b7a235c10588cf0c2e2e544fb8109150a237425d850d026a0a045ff49f78b7a235c10588cf172a22bc02881590c2e1ef446187bb051209a43a9808713ee04d625d850d12ca16e41eb8559181901ee03d813496b701ec5e346d780f61b5a004c07b0011004603d8010802701ec0094a4180f62902163c07b058d299e03d8a6691e701ec479475380f61d4a042c07b0109239e03d88e6950b05642de88c3113a1eec2ce85a3033624045d787a10d3223b435a8247049e1a943b3811b0bbe17845df8c1c93ef23740cd8baf0f421ad432a824705b6036c09386ac92f316f4440881d12f226162df88e092f316f44ba82a70ffe052c4ae85a304ee1a8449085bd0b42283c02888af172a0fec4678aa311ad24264848274861f159418749678aca231249ac0bb061a0f9a462c1a9061f0c3c27048c180f61034008800906ca1dfa405c07b14be202c004877e917b0bc41f348b9926a0e52451c2a512a5221e1ef802f07c121d61ef83e113162d6a42fc55d100114de2d083ce84a7036406e811d0126094a0b5c16b04e9130626085368f2706243c9484791b620b60cd85a10b46269c13c88ad114e1a844908a009023052c50747f3943222aa342c5a30d0a076a3e9caf90ab220da3d0c5a312da0b7a139c5a3008e09ca3b4c49106d6124a3a3c8cd0ffa115c2228b008a17116422184550fe50e6615a82da872b0bdc1e84393863a0fb21c4c36b12bd0c4e1db8465171901ee3e98313117201ec44387a107120e4c1cc85910b2e13fc28785190482204445e88a3095a01442df831d108e066c0ed867f0d021a1c0d8872f11d21c9434b84ef09d62f1455e84d118060cec0db81b50c4214741b68b5517e61d1c1f6846b0ae50d761db8b8b07d90d6e06283f4862701ec1c983990a2a1642104c79b0c4907761248a4e80f701ec45c8559041101ee408853903ba20b403d84ff0a1e146445188bd032e211c55e872d0d1221d412481db00a21f4a109c1c1050d077640881dd0a720e541ad83990aba3054109835d062622f428784f713ee16d443a88470506066c4d082970eda217c1cbc6a312010c4e29c831286a712b418e898513550c4e423831306b9084e1ad8c150a72084c1a9835d97ba23121a9c3930732166428788bd108e0c4e2e28abd0e4e1d9c2ef861310e907d6126895e83bb0d6c1ae81dd03ea15745438a8500f6204429c850f117a21d44238abd12ce020a0fac35d06a607d42b482098a2a01ea041c249032607fa03dc08300f609644bc41f5918215640fa82090a720e5c1cc8313118a21d42e288b90c26204442387691579082645e850b06ba0d4c2b482090a1e25e2285c35d0ab2142c5b089f683eb020c1ae81f703ea060c2ac88b910be14e461d88bd108e204461ec25d135b066c4d68abc9877143c4fb4bad87f60c824e5c12701ad268630989bc8ee323640cd884e8cc31a7c47689050ece272a10ac00f01a22eb20f7c727099d04d61508661001a08540f7813514cd086e457881d17ae1f7a0f7c1ef05421dc210ac21b03de003400389a10542085210dc00d00ce1d4a10ac21b0abe085261cc90704f930de5908c1e986b052c4c94c338bd60e0c2f64c318b3a)))) (q (q (ReplayFast.packedGroup 6 0x183622f860c8b4700f42cec5bf0fb50d06287803d0f92314c27c8341007a16742d185c3143e1f5c3ee8a5906420d0c30b82750d3a144227cc579097613e414186088b4314e46184341807a16842d185c30fa21f2c3eb85791312287c5708c090c0e0b14165832106860d04042847b02121b5c1fc851116a2021c1ff824104ae1f5429c87d914b21f0c60882750d421a7c490869312e60dbc17f8ad8863f0c0c18f86bd0d7d2bce16c8af303a531560a9889a98a700f46294b2b977e2caa629c5bd0fbd31460a189b4989f002c0018720989b002c001800d0f72082c39d4c4b829a1fa2623c45517c931161628269050d310e0888115025e02640b44c41854a0a62618c2f113291586227856097cb0044004801300292f7600481aa97930e8c247431186220c2c1b2801100260ba25e3c011002600243904b2388aa15862b085e895ff0c2c2b284e0926b115c49a4ad38cc209d2550c39b067514462bc85110b212a7e00986b0947b09a42dc4985981e191a4bdc54d15fd254e2be80848f271e4c45748478c1603c4076847a905b236c4d388cc8f4326ac4bd83948f27207446e89a7119d1a1646384530fe918ee456859f92ea20a229bc5bd130913a609380da826b1fd44178061854e25d201ec03d17ca00f450e803d00c2311c09a8a3d041618ec6224135807a01846238a3d026a0fec6224135947a04d431d88d1134e229a09ac5a1147a168c13b86a112420f4417888ed0d6e1a7c482865b1446105c2e0813502b22da45eb84e91156211c4548a9f135913a602282eb06922f1c2cf850303a2237c16b85e9055e1614304403d80c2311c2e0803d026a16842d184e9100e204c40b82770d4223b449086b7072a20341fd881502b2287c2bc898906860abc2cc824105ad13a60308c470b8204d42d085a309d209dc51186a10d3e105c32d89210d262b4c1e8836f0a6e21cc43d89a703360bfc43883fb10f23044500875b15121fa443f85e90bda14e415382a5104604245508ad88a6f13a462385a10b4609dc47686b70d3e18bc34c81b1144601842e081350d0a175c2138a1f0af20c6c0218bad144e23440cd882d068616442cc82410a6e181c22f83ef018a034c0e981b316460a1c166847b14ce0d5c2b44685988e170409a89530b42168c2748c471446105c13b869f0d42196c577892107a20dbc569869300c2170409a868511a2235445a819b05fe17a42f689890aba15e457086070a720b1441888f708f6042412480fb07fe2b62342c5a304ee23b435b8159143e1a141a183208d0b15e42cc82410a6f0b5c157860889d3168c030803d1192066c13a88ed0d6e21dc62385c1026a287c4c48043175a0abc16588c702b20ff416b82410dad01860308be500c2311c50e85c1026a16842d18a3d04ee288c34c86a10d3e1a9432d89210c5e1a4c56d8aef15a60f441b782f10a6e109c21a841f0c761e4c3d0805113b20be406c814317921a14120824912f2156450d81a909b2166c42081810736126c274860b0e42002c5204bc98312064c50d89788d0b0314028859d0b461a140e98505036622ec0648bc909b216d414382af058a04245ec822905152f2629c855912f2020c10182290c6d1e4e46988a70a0a01443c988310ab2286c0c4868509d209041cd859a8a6f168c51e85a11446105c54e8536947b00f462144e98a0a168c13a86a10d3e1a5c317833b09d2075a3c9c19304921a1231dc3fb17b9018662385c1007a04d42d085a300c2204c13b86a112420f441788a1f16a22eb440d8a011029018625d8c470b8204d42d085a30f2609dc350892107a20bc426e84d903120184500863b12a621e231dc5a304ee23b43b3853918621a8449085a114021a7c317865b0976170431d8a3d00a2276416a8c4a947b17044538953975a287a31dc539098e0c9c1fd88b50ab220c4124895280c312ec2e085a10b4609dc350892107a20bc426c84c700c2268c43f4061897617042d085a304ee1a8449083d105e2136429c84dd03120dbc34f86930c5e196c27184c715de28f43e9824903fe080c00f8bc900a22cf40e98061045205d4415863a979316842d18bc9115928f62d182770d42196c57785390b4224841b783d10d3e1a4c51184c7064e0fec3e982490406007c18186c50c7a254c56784291169254e2d182770d42196c57785a112420dbc1e88ad315b61a7c3498a230b7a07fc101801f06061b1431e8acf029610844b780d700ba28f23c9cc470b8200f409a887712a6263443b85c107f6231c30b87931543287c2bc8241068616624a9c4bb0b8200f409a85a31542229402889531882064c49882490d3e18bc625c1d3036631262bc84f8954300f446681350aaa2a82623c5c3007a16842d18c47102609dc35089210a2a205c1ca85191019311e2e1803d0a1e14546218519188b1e844d38bc6988716fc465459f8b3e2f1c0cd84cf0a7217a429b4c41919a20bc3fa8971854e25c24a9c5a3102100f64a981350b4631042e083f9064221c44038a1d00a2310c43d8507033609d434f862f03ae06cc01e4c43943a0fe41908a289883254c4ae8a1c983b115453f4a1d8b7e21f2504c44b10e9254e09a89530b820fdc1fc898d17ba05642d18be50b9e1e824c6c321143d254e4aa85c309fe254c4ae8a7517ca2f1c3d0819b00a21a1416a898c93ef16fc3fd498d8f42) (q (ReplayFast.packedGroup 6 0x6cc0ea85090a061b24639450984d2031428484e317f10ca63eb83290fb917d647489a904ee107c57a440d881a1f5446381590c2a24ec463861502b2218415185f490c318540ac89750beb20bc5638812881b21843eb840d0bea018415187f71556218c48f85d1056a097434c88ed0d4a1adc4d9828d05ae0384071881504421f5c48f86a10cb61eac44688b5049e18940c680d716ae0edc487817b191517d63eb87ab111a22d44188b390fee2aac62a82b7102a064c5638acb04fa17d434c86a10cb624845ab80d715de0edc47c8973121e0324562836f0842097c3618be997d20c0a62acb6b102930ae54e8c6b16a12dae124819313220b5a59cc7d701f60a94431891f0ba20ad412e86990d4223b4352865b12421adc4d9828d03be175c3d588b5167220521dcc3b9077603a2206c861081a25d4418440d96fe1f5c5b58aab18560abc15a810904d217b4619840c985723440d0827d11da1adc16b824910292dae07d8c8710c60ad412e85d10fae23440d0827d0d321a9414689b303be20540d0827d11da1adc35089210cb61eac45a85d71673092457782d7028618a438583b711f2290e1b784050875284665287f6928309dc615827c90c3185462a81591136042443082a3054a0c4c3f18ac70fc1218662a861502b228444bb87151281202e134880b188203c459c886114851036206845c90172dac03d826914c23104078880a96cb056430a82db172e1acc2d48b6498ab315415a81090c2a331415182a519861f0a662c9750c2a1f0c6368cc38f7e054c56387c098ab330c66282a705461efc3e3861518a9331e22d84470dad33164ba8cc38f86185464787c098db2ce42f685eb088e153436b4b6b88b6275a4d8c6b3128a26c22a4c2610a910436086811700da1cf2586c2e505c20f44444451782b218544a043098a2e138426d830916192c0e5b58b028b030f042c0466581d2199454b4b65928a2f6a4ccc2ff13322d92234c46918d90b760ad82dd012e1252660c9010ede2ac2189c615062532fe4748512926b01ec15085b707820f0c1768297126a07c40044cbd8ebe2402630c61518c10d461b68350994f0a9465385ec99770a942f68c330bd6111c2a6824a997332cc4ba881e996f25d44194cb592ba213a659c2a7103d32c659c85ed0bd6111c2a68a80995f1534543429d84e203bc14e80108d2b03c400445498776288a128c0730d2a09421a8c3510a91311e2218c46923b24743a44cad81da0442655c02b062932a61ba84011649329e2f5844712f5329603088308ac7158c34e464d81261932651c52515150d2e1a5864099431b3419c4c9f8b96322a3a0cab70e81316e30a87e518b6214264ec7f7193710d4632876d0e91322e12e8c8a921316a42d2890899330ed41f64bab8e520c745d54c978546207a64ac2db0d661ad44a288e9136209d260ec4431839324e09383f08827104c1e34bcb8c2a2f2c648c76d18cb1aec3518c64991f064c4c88a32991b2ac441d4c778c2a233463b876d179531de35186bb11621e9c4448c6594da05025f8c26104ed0506590814105b631dc16f4a53885e26a2472c76911ca257a33cc4ad0a062d12328c2a70bdd193e30a8c75164217143a485df0856106c2a3895f02b61a2a326c097092510b61208a52830709a40c141b98ef60546351891e820331941cc40eb8c3a19e40dc40cd928a06c45158c8d1159016e0a98465063a185402d877b0ef21aec368871b05b631d41fa83ed02a2193a02dc15308ca0c7430a8c8f07ea28b41f68bf10b4e0efc15c82b7169203342b6864d0ca2197c334864501d610b402d8769020219ac38f4c8f82a6119430a870103621aec38982db18ea10740a88769056e257c2e6856d1691323618e8bf08eb30bb43ac4567895a0bdc2b384d0947710d451d4c8b971e2402644c2a312e9321e15285eb0bda30cc2a6844717c93216424884d19070bdc5c5448f8b8a119430a87491296120c3b5814702b61c6c4af839d091d24ee0848ab112760e624bbc8e911ea25da603c9750fc508e611c8c0682bb0b6416d824f02b9193e1df864f1589320617182e508ca0fb2046c08d02b931fe22d820c8307060c5fc4c7d8ff60c743f74c7b806e00ec1fa410d801603bc086808498f3156c5404183850e060c14b4bf9850e0a5c11c81c0979b054c5e6468b84920b7a0f5c6a50c6a0a3414884af05621a2c0f5415182a22fe263bc24f158905060a0814f0c4931d615c8b6c98e711945d346c9871a1b22638c037007628fa635c37d18d529ae221845507aa29ac2dc83650012004c00882ee98df2ac44344c6d828e1242635cb510aaa015401889f298d3197426a4b8383360bdc5c14c5b82a6316a36cc6d916422444596423384661b642fe4c678ef61dcc351872516f131964b5890098c700c40d54c6195da317e49d8ab098bb054c30a8ac698b717145e64c5983261a6413e4c578326141c5a5cb4b0a8616b45694ac784922b1a51dc5c5147616bc4bf4c53832624044b58ae8837b130c0de4c31807a16f44294c0988aa1b5e00480130dad202e1b2880a95b30ebc5264a05940a177a4c6c5bd11c51b5e008873c8d7b002400880130e1d1a7615185ea814316440508592867f28a42aa8b5106420cfc28841bd837a13ea1a0c96b05ad00f601e859d18a60d042d1c50f143226321a0c3410b45) (ReplayFast.packedGroup 6 0x184c28382f716660edc3c6884500a220fc2e282891682032c06482670d7605dc58d8b210ce212bc4bf843112bd099e36a877b06720fac52441778d761a2458d8b210c82099c0b9817703ad19c62e286130cda1d4433886b50ee610c43b382d9165617fa088c78f055e0ad40848269054229845dd8a810abe0ea4228806f0b360e1c533831701da058401781108f4b029450c87c50f4a210c28a80a5109e0c740288505108a1e342e28613003e1f9446286bb10c228cc16c881f048215642cd8593073615ac19d8a8d0bfd218628a8845107e17cc15782b5056e04241348861103e15641508a61046e2eec1d48a8090c31a2412489d510c1231636a87390eda2d3c29c89bc90c31aec3198689163605bc48780d88f4b1f1442187a5109d0e2602886130d661b2c3b08b1b159a2c8419e8749177e0e223d2c84d05ee014428184ad108a20fc2e2861307920edc18e8c85067228fc36586d50d9a1cbc4a286350d7627ac3948be302ee2c6c487401f8c26007a3b1c143162110ee38086f5076e0fb41b7846b0875149635d8524803f052c21a801f16791b7e3b0876d128a1aec0908a488acb01ec3c78269037e0a0c4738bbb14c22a04228806f0aca231436f8113015a1cd2374c8e702251b7e03d8117022201b407787348d8b01440ec469597762c0221dc43b11f119960aa8b1b00961adc32b8683161d17d6010879a87770c0c1878c8f04fa06642fa82db16422c6c62843038b8a0ad415b82b9021209a431b8431083e199412782cf158a2f0436184b3077609f456586a10cb624844b98b570605199631b841f08620ae415b85c50cca05545628bc109661a541ddc199031a1e6c4da83bb171d1a562e2827d0d421a7c47686a30cb618bc35b83b70b621e6c0238667955a2bca332c2b9056e0b7c4c986b50d6e0664474865715de26d231bc5c50bc226a43b686b50a4b1a8c58d827715e209f2090cb2105b604840ae448d889e17a2242c3a900a90b261db8a5505920242231c9870a86065c634440d876e0e4a1e2c41f0bc10dce2568503155d0c4e0aa8640816f03bc6218bf7016e01bc1e2829c814b17cc1e48065014a212a17ec71b15c50af62ac851509c2274c10e802b00a902962f983c901490aee08482b5124a1acc4a28c6e814b019405287c50576214421385c50c2a1d8a15dc85108ca026a13ccaeb13dd006600c8636840b0b9c17084d31121040e1248884814b019440180651096029413c8204803f195432b866711ea1adc08183d305be0b6c5908b1b003e0dcc124806284f318541528cb302120ad451986b3128a3232052c06510960294102c3130fc90296658806580ca21e443b80a510fe1844102419f81e21e9414c41238c522a2c3748bc8814b019443c88770f92048c032880700ca02942eb887910ee1f243ca886d10e60bf43f4819f10aa174412e82bb057a09e434c86a10cb62484544875b0c521b1447c8417084a017c24689d901ae037402383b712e603245f442fd885223f20cfc065194d029603288790f9221dc0528123833e105c21487e9133a215448f86a10cb6048a0cfc9770caa048e40381890336064c43d89a310462dfc28a82a709c2136c2e187e9098a277c1a28870814b019443b87c910f221b4439819f04fa1a6435086a5128a196c490875b11fa105c2468429090a035c3f4899d10aa174412e89b3051a180c2928123014a19920cfc0650f9221e443b827d0d321a843528945100e196c3ca886d151223ec20b8429084a1fa44ce88550ba209744d986010bfe08b46514065881a0bf43ea88c7119a067c231881303120ad408482af119a31dc03281930fea232441782a10ab227cc2848517807e060a231c7d5118e23340cf8463102507d655381f488c723342e28615116222243d3806504fa1a6447689450d6e1d9c4d0864f0a3a2d220cfc5c50c2a22c444487a7124a1d7435986b508c6251447489170bfe26843a4851d06ea1b6c13e8695033e145a34ac6db0a8e068c28bc79b172d0ca60cd81930a8d0bf6206832905fa235428b82b502121a5436f88148f0726a432a46df8312184c3d687ab111a22d40cd819311a220c42ac850919391a56309827d11da1adc34a8b1b10291a5630988ed0ece1d2421a87f7083e26841ba8699056a042415b82b9055e17143d5888d116a2b1458e8aa70a3e20c403d82a1076e18d43cd80170fda005228bc517102917d62e286130d661ad44a28917135217fc4d0841f086215b42a381a30be9145e28b86130f5a1eac44688b5191e0c3c4188649923e09f40848189033623442e6c5590a11145e30987f7155610d448e45098ea6095c324430f8b8a184c34c88ed128a1adc3b385ff05b62c8458d89a10e92050c32083750a3a107c33442fd881a0ca41058c4d16ca206c10582fd06261ff217ec20b0c2a05645638837056e0ae4157889b021222fc3db889905420c3c1278ac50c521b0c4308b6904ee011c02881d10d321a84490871b0a122d7428b82fd07962a5c2e687828a1311944b9876906050c3e157861502b2226c084820b14be09a428481890336236c28a8b6305320c3c34a45098c2a056444d81090a12021c3a9450984160adc15c82af0c2a056444d810900f622fc3db8ac50dbe1424430c7b711321e6c00b8b628a1309a413c86990d421a7c0d8865b0c5e27b45eb80c5050e))) (q (ReplayFast.packedGroup 6 0x1c9433983d1080e133419e85af06a21484145430f85ee141c04687e5167a195447a872507a6263c2664303889e275a0bbc3c90be6029400f87c5059205dc3e742c996fe14542aa88f30642136c26c803100aa0d641d483770b36083c0de81aa82ef1f443e5877d014a1f6452c850705ee319c4d7827d0d321a8434f89210c5e24145a684d1095616b42d584ad0fb625742878bad16060f344cc84fb09ee32a40d9856b159207541688602824317ac2f68c330a9a10fc35e408d88a6267200fc0a51432023400f87dd10360f24456882d0a2a01444d38321024212ec27d81b302ee09f4350869f124218bc4b981d305e209243e9899482ef06240c98929106d048646f831d0a0a0f24416851500a222fc44c87b7024205dc11b8189032620dc50d82f1051f2d7c650423780a209f4565869f05aa2b7a0bbc3c9105a145402889a7076e1ee445f88990f6e323c41b87d302ba247c13e81090312173450d87fd05e2319460b415d8d321a843978697169d048628a82b5021209a409082d30bf22764552840c824301444d381770a4a1f4c36a8739169d0236428801f814a007c04681211432184c510841714761f8405285f30792057428a85c3064208dc25d82c909ee13ec351857b0aea010448f827d051e239c08481890aae225c26e8647005e00ac078810e846f02940ae85150b86184c4068a210862105c51d87e110121e142e285f3103208dc18189bd0a720a3c34c88ed128a1adc2ff842d05b10a3e28a891f04fa04240c4828f09b50c0e3b0876d0362251435d840d17c617fc16d856d02aa295211bc819014a057428a85c30c262034510841714761f842f983c9056a04241348237137a14e414784db09b200c402a835906ed0a3e2d984bd098a0ea424d8984846f0abc18e87610eda06c439786a3081a28fc13b85fb018a16b450a84f282bb184c4068a21083e203c4048785102e279430986f50dde1a8c3b3827704fa26f44c38bbf04be09840d1875682431f04046c08d14320292046c01f0c260234090850f02ba2284441879d051e22a411b82c98dea1db44b985a113790a3e309819b04fa23b418786b70ece0adc15c863716362efc21889b682bb04842e28613014a288420b815d051e01444d3850f07920b8c17282e111222c345af84bb0dd619543668ac913b20cdc22f813f15290a3e090850f0b8a184c190828f097613dc27d856b05020b242ff877b0ee61aec351863316be0b6c590827715b60be43cd8762859312ec30982630312064c4f989290a721e244d085250ed90a3e3098a21083e10c44d385c5014a1ebc1db828f061e09dc53686db059226f428e85ff128e1dec12386bb0ec60b6a164c6130ec21db44a286bb14922c6c590846f0c490a3e4d3861314761fe43d78a21082e0abc15a852502121bd43b6826907a226f4178853904c6086c1508a6117761af41d48b0484c7014413e8acb0d421a7c47682cf0cb618bc35b86668243048445088830f3a22ac131879f0c26220c3ce88a119361fbc4548303061e323c48f827d1052099e084826583121732131c6131442107c218819b187e09f4350830f0cc2196c49082b7057214ec5778b12846f1aec351852505b62c840c5ca6d0ec504860c585c50c260574090418b80a222542828abe82bb0edc08841218c2628ec4d380a5024205743d987fb076e062c1878c8f123e09f441a8109031201ec62785cc8317184c51d87fb0f6614542e18a21082e17cc15a852502121bd43b683d1137a0bc429c84d9181a30a427084bd097e0ec41d4849b189e1d4c6078bdc82bb14544d386130776014456d86331189048630988d90f5e0eea046c08d003d044e2e2816b0bc216b43b3872709a102363e78321011904461c68391071e24fa046c5c50c260294240877d0f961f4464d83b70f7e044428781bd031612ec27b84fb0ad615ec2ba8041050a239c04685ff0ef61de435d86d105b62c84090815d023a0fc2046c6130fa21df43e58c9b0f7e120415782b5021209a404687c3054224a45dd81a90dae306c39e40ef81de044a046c2b9056e184c64d8249032632fc35a86810d160234579418b97061f62088c6130fa21df43e58c9b0f7e171405284810fb6141418e8111098e062c36f89bd0e9210c420f8c8f0a8e15b425987770bfd062e28a87db014a17cc15782b5021209a40bb87c30542156452f8bbb046e0ea436b41778492064c0bb81b118b105de157831d0a0a0edc20683f30bf6031414381b3180a13c2088c31d0a0a0edc3e5877d0b8a184c52c87d90ace0bdc64184311786319c206853b17c60b2200fc803014a28643e287a50a1e0c840de88430b8a184c05283c9022212ec27b84fb0ad6007c2ff877b0ee61aec48b8a3305b226f440f82410a7224a42cd89950352121200fc50f050a0a040d9878d108a007c3f2883f056a04240bb881f054215920bbc3b700a2171430981f9049205dc17882630192062c3b689bd0a72318c4f9418b84921aec3448b1b15e62b140ca818b0c41098e0288b4082ef12ec4ca84dd0a7206242ef886503a504461db83210f1a2114421801f0fca014441f850f09c6171430980a50792213428382f708c62ccc40f811102ee20ec1c486a5128a29242ff846f0ad613f427b81b3095619c41328263045a06744f5868103ad08b6310861f0d1a0a3c1168b0682ef) (q (ReplayFast.packedGroup 6 0x23242f980650902159a2fcc03d04fa1e6c5c745678c26066c28384bd00a227f420185350a7600f418e85670dba10041f681250e01159e283819b022600f40b5874904be09843b08bf3036211ac1f645359342197455e44038b5e2b4c0b5853b08061b7225ec50705ea15045e1443b88ca10ea237c543176910ce25e8c2281d71404075414f8b8a184c01e8c650eda1dec4d085e110ae17fc1ba851d0db629b447686b71466151a027c507056e0ae43098c65084610dc3b68bbf163e215c4af804f029e27d2185c3a916690b762fd84ea82d317442374147928617fa091c46f076a25f2075c25d095a00f43b087670d4a1cbc4a286350e4e0a2c1bb8be3077e300c0ba80ea822b066c2e28613007a31943b6877b1342215c2ff8541177e1b62086c5351091016e3e087c5061604343ee895512ba296409187d70c2a00f400f87d50fa21f2c3be87db022a11643df8153020229d402d87ce8247255401e801f0faa112c44581158fb229642f4853918722af2086c30b0f8a045408689f90f9d04364b2810d007a007c0a387d4822b043401e801f0faa045409189db0f9d048e01e801f0faa043408a84c70fb61f5c0918505064e184c2eb803d0fa21f2c3be8465018603342b686b30ec2193a091c7d70fa21f2c3be848e822b1f6c3be87cb0fa21f5c5e587bf0b8a184c3ec8a590a0612b42b387c3028e04540b4841708ae11140b585e10dae281c3b0876d0ed6146c2a089450d761c6c16e843317c6048a0b4c97d076a00d43e3899f00f6319c30f88bc822b0abc15a87c704d204540b4410d92aa00f400f87d50bf2171430987d10f961df43ec8a5914321f3c4ae850718ae1f6c3e184ad12fa0ed41e180350f8e180c3df82a100f6183c39e861f0006239c08645178542145c49a46038a0e1714309803d18ca1cb43b685b1099e300c42b8bbf0a822bd22fcc5c50c261f443e5877d082e11342f08c910f7d0c2e3e2803d003e1f541fb83f90fae1f3c30a85c106161f742fc840715621efc3bd86bb15d21f0c1538c6c8bf300f43e887cb0efa1f1c13488a30f7e016c3ed8a6b0bda0a8c62e87c2861700f400f87d507ee1f5c23286150fa21f2c3be85f9007a007c3ea83f707f21f3c0a384c70fae1df43e587d117961efc2e2861506420abc15a87c7091e1f6c25d84f70ad62d243bd87730d76245c2ef864f0a7214fc4ca87c3061605a2247c2b70c2a141418e80c30c0615b4215848e828f1f5c3be87cb0fa22f2c3df85c508ca185401e87d914b2315c66087c30f8e09a408a814702d309a41508a6117761b5a08ac07b0c3e0a842af845700de02dc08a81170e7a03b41868c0102d1187e05c80bb0e79180e30a831d0186120c2b68bc1185e27c43c845f994561dec35d86a30f220fc4590815b94da18920a3c2af145632543bd877302b6051c35d8917186d168605b8457088a0a722cfc503095a134432e85e08acf140c410403b807600e42774535803e17cc61844138a6a061c23f40b5816a104a2b2c00900261dfa2a9c2a505461f8a0fac24503e914be3088c1e899b185450b410d80f6043201ac03d193d006601a801886a716fc1a9448f8b7a123a091cb150245131657188e4821b0a8408644838836120a0f6c2a103d912160d08b4a88df00f464544678196119a044c2a510150066044801888d30b9c59244638b7e2eaa21dc61717990d4e280835288671854234442d8c2e2bb2206c8a31975101e15a8c6087e3185463a43eb807a2d0a1e9c5bf08190eee01d86c8871309a44d243778b7e1ca214ec2a105390c8e2258c468627131c3e9430f8aba3052181c5550cdd09e65d68322846f0e0465540df81be0a6210bc14b01ad07b610b89d303da07c41b288e6821b32b408641e78b4e09e20bbc52f08fd038612e8b8f123d02960a18312803f02942f983c9003e0384090ca190591038607080a5003e205c40181210d42248450c89e51019048648f827d0212086c072c2a30d3a0c0c2a985ed087e191a070c0a514320382071c4ad03750386052801f0be60f241648121003e0c3c0bb8237021203843f780e310520a9c2cf40e3814a22a40cd827d0d321a942e882b504ba0a2c14686a30f3a22842eb848116d6077c0a181550c52191438586630772322c25686c9087503861878177024222a40cd827d0d321a9411b81090ba20ad412e828b051a1a84490865b0f3a220c450814b01c60394070896f048e093c32088f916ae10cc30e81e7162508de09080a5003e05dc2eb808d0fde052c11b863b054620a211bc12102ee0c3c454819b04fa1a7c31786a10cb61a640d8879d04922dac56382b7057217e411b84e315de1b245d34237856e066c44188a1115630fc58581db03aa012c0da83b7121e0fc2090c0a5003e0c3c0bb85f30792269c02882c90242042412e8a0f02961fe422985f102ee029400f830f00a2269c1e485f305920484084825d141e175c0a587f908a6017c16a85d1056a247c34c86a505161a7c31788b70f5e086c419823703a6077c0f0850510561d8a090c08d02421fe4151821b13f90c3e052801f0be60f241648177061e210a1a8c01100122a7a187c01f109a02941878109056a1744422883f0bae0ddc65c881f0fca0d444ba437780a209240cb88850d0223d43928a9086a30bdc283805101f62cf415486530caa19640fc86a511ea) (ReplayFast.packedGroup 6 0x184c01e8505063a07ac172c5c50c260c74282819900a200f416d89d10d661ad435b80cb128a23a448b86cf0bfe18045f189b513420cec2b6846b073e0ca20f6c8910f5e22dc0a787f9089a0fdc454866700a2184c01e8505063a05a40f5c13f094612a422f839b14922a3419d41698c262cda089c3f700b601443d888b711221ebc30982af056a04240898199043602dc3fc814b01ba283c0a0c6570f361adc0a0411387ee01443d889fd0ff202dc4198249022613fc2e141139762076a05bc9350cc900e619081ef0c26016c027819b03d600e445088830f3a229c5d786b516362c841f882e68073066c02d8039016e264449240b78072016c028819b13fa141c30984bd0b8a0f243d5888d116a07b42b384030226143c0de80b7021205a448084ab095e1a6436e8401159102de3fb834f0f56223408984170c26171462b88310f5a141c25e826906160a8405b82c305820054042806d010e045c09f82e4869f02e405d801485cb066c30982db13ea325435a824714aa245c5df403980b601440cd89fd0a0e184c25e85c5007a0f2415782b505720adc084803909c60c2c0ac89f5049e11944a5841b09621334242807305c60b941a7874b0ae224fa266cae7154a31ea258c38b071a1972242c19b0c2612c45e0430b84d2184c2e28c570f5622343d688310fee044c53082a100f6105c5dd8be500de157c0d7c30b035e00c41c383ab0ea50c2e2af85088073141c2e28613007a07b40ac84651296106c01c8485061622ea01cc2e305c200e444a44858c26141c0cd805102b227d412782b7057212f424287b312be12c613e853b0cc11216232803709990b9e13e89230a5d07b63d5888d116a159c46941eb83de066c2e2861300b6013c1e485f309020fdc0f5879f1142220c21b8c3b115612142568535105215040f686df0fde100c226803512fa04241e082a10c7507b645585350a76150430985c518761214414879d110622840cd805b055e0ad408481ed0fde145c36441ed8c2630d4632824f0eda215c5e041eb809e07bc338843700b6184c0cd86df0a0e171462b84bd07ee120401e83c90cfa11342e181ed021209740808123120205ac0a181550b560b9c25784b1095a1a6408886dd0f6610140f541ed889a0f2424085070c26171462b819b0be61b241da83c102221b64150807b0712183c23e84a30942239c2c6858f000606bc0f646d98c26171462b86d88dbf052c59b467180b60fdc15a8109086e0abc28386130b8a315c240819b079219c433e86c9076a145c08886d9904a1e242b388348d9311344ac897d110e02e4256872100f620d233ec7810fd61fc42b387fa8ce301440cd89fc8cdf09244fa41ef90a207bc4264667886e2362332c07b09951336028846502b216f42e286130a060c74061856d0ade19741ce83a10c5a2f044af80cb099918b6516841b0c5919762498719067518ee1c4860f0ea618de23e88e71229132e2268959091f0f7c44380b905d1118e21b884e83df200c0f7884288772234125c5c5087507be125804f08c620fc02d85bd0642141c0288613108a1f9442781ef0312065c0ce818f103e143c4e2843710960564232875d055e0ad415b810904d20a845dd8a810abe274c1208a130cca243a0f7c8450f1a16f428380510b8a184c21b884b02b211944fa875d1296091c12782b90856106c2978bc10ece14ec25781ee88c703ec42784371096119462d443787ee2572125c84300b6013c12586130a0616ec21b830b10960c74232875d006e118c247443780a216ec3098503095a17141e4848107ee1e3441f8845063a18ec3f2844d0c6e177c2f084cb0a820ce421b86ca8c6f0c7428187670c6e1b3c09f8b2f067518ee18e818f033a052c31b85df177e215c26585410db62d545c5862101920fca31bc7610eda1cbc35d8abb06ed092e125884300a2184c2e285030b760c2c18e884b02b21194061848313ea1d744a5856d085600dc1278bc108c70b8401ccb8b190100de01b803908c5180e2dd848f0b3f11943ae430b8722030c45a424b87ee210c0288845107e1e342408503095a184c1e485f3063a092c3f2844d06160dac21b86cb0ec20cec5df839b0dba12a425083ff02c211f221bc5bb03621cbc21184eb0ada1b721b5c2f50a820dac42e442388020ef41f6430b863a140c25685bb0b8a184c2cf874905e20bd43b0876d07be06c44a286bb076a2f8c58d83ed08d60c2a125c31d00a2140c2568613029627d4123824f0496108c21b830b0ca619fc5ab80db03ae13060da890e861716ec309872f128a13ac2b68a5517822922125c14b00a21714309859f0e920bec3b0876d0e5e1aec31983770282036c0da8ad4809f043401e801f119a013c01e801f102504562a08402809f00f400f88c903362294283805b00a2222445887a70c06232c28781130496013c08a424b8c2612f40cd85c518ae20bc44488b1007a17cc03284810496146c26086dd0212101415a8a68849700f42f98065090222c444486130336141c25e84030b8a315c41786371786319c29c853b0dba0ffc200824b061617f231bc7f5082e222445887a709020bc417d861f0c6e0ffc12546378dba10e425785f90e0d187e1d4855f1609044e283819b0c2605ac089874904be098417d876d00021aec344867d16422ca2301c03d003e1e9c4588889114a))))) (q (q (q (ReplayFast.packedGroup 6 0xf2408a8111022504562e2884b02b204545ed88430ef618cc4ec4115856e0ae442581590be614dc309816b08ca133441f8843109e014408a40b7821a00c401b805b016e042415a814700e6200a0a3c2b50642171430981470a1a12ec27b856b031600f40dc85fe83170ad4425816998be24920a3c2b50be614dc2cf82b50226212a08ac465063a1414316865d01860e741d084a6816f0c842e28613022a00f40b580b700e6044c28684bb09ee15ac2ff877b0d761a8c4928b2105b61eac446818a8227044c01e816b0b8a184c3d5888d114e234c18e850502d206bc2b781b7028d06be0aa814300a21d8c31f86e314da1a8447686970ece0ce419d89a106e20e920b4c2e502d102de0d7803d02d60c841e485c50c260ae415b81110a1a12ec27b856b016e1e14404881502b211945a4894b0ef61dcc3bc842b08361aec48b871b046502de190850d097613dc2ba856b007a05ac2e2861303d6056423284cd16921dec3bc80b70da232020f5c03d02d6171430987ab111a1fdc05b876d0ef626843a485fd0a72105c22f899507ae303c1884111856e0ae401e816b0b8a184c26381eb0f0a2024406881510320564232831d1296120c215824b0ada17f43bd87730ef21aec48b871b149e2a9c088424b8db6257c361804d0742124c38f87170c661b3c5ea8305066d07ae01e81af02d6171430984c70496056423284cd129610ac20d81eb110622ac05b876d0ef626845a4856d0652264432741eb8c2617140ac84651296106c215803d099a01440f582e305c2320444a86fd0a0a29c20f5c465007a171430980b70c061db43bd81ea849700f40b586130f56223445388d3016e0144282831d0daa1c0439c876d067226843a4837108461b740f7c51d096613aa0d7c03d02d6184c21d824b0f56229c40a8051009d045619081150a1a12ec27b856b0b8a184c425884310062d243bd814f8c662f5a08ac5f30a6e04542cf884a822b17cc29b816b0c26212c0ac878d107e210c401884f00a21414232831d018618b432e856d073a04520a0c14b11350436018810192ae00da018c5f3006203be0868055807a0192018c03700b600c4084810d007a007c4528813007a007c15a85c50c26314c417855904f2145402a88cb097627cc27b81890ad62a0c480405580a2057448f4031821a00f400f8481102600c401e801f111222c43d385c50c26131c0a787f500aa1db43bd8a031341015601e801f0c261aec3518a3305b220bc12082a104fa062415e4031807a007c452881300a2222445887a70b8a184c13c8515009e1fd405b876d118a26842f088cb0a72105c25d81bd13e6265427d803100aa01040df81ab06aa01bc47382a101dd02de3098524809f052c4fe8a0f01ba06640a04037806e206c0f7803711b622b402d804f033602dc46a81590c2a04040d7810885bb123c1f041af91aa119446d819b0c2a056464a805111b6066c4fe861502b2141c15782690ffa1ee41e489f5049220dc03d82a114c22eec3a38695061e01bc0d740b787ee141c02d8051033627f43fe844d05ba02dc1fb819b0212174421b88df058312b409140b7889a1ee405b807b05420b0c16084cb11ce02141e180670e7e02ec08b42dd833620dc1248bb1110900e609f89e6806f00e401b88168467293c0fa81118c9a0942075c55f0b3500de01c81ef01d6203402d8037034601cc02d803d02d62024088416b8b8a184c53c88b50ef2056417e4111856e0ae42e28613007a20540ac8465099a252c215841b02222efc29d876d0ed62464351871b0c9a26d2088c6db17821e6c0268a0e806f016c01b80738226205201bc05b0c2617140398809006d01ce01e8a7902221dec2d78bb8806f00f401b881502b21194266807302aa184c5d784650742260201bc16b0f56119401b416b902a140418e8613007a05645d784650186120c38a8769092615b408ac3a1178103ae01c81ef009e2034309803d022a05ac0f684ad063a1404119805b034606440f6831d095a20243c281a109021714309803d07920b74173810904ba03ac4d085e1177e15045aa86dd0cda1be421142e787ee1e1c400875f016e113416182c111ce21bc04242dd8322068c0d0861302960b6c35a88e9122e09dc4d08bbf10ae09843ab416b8322068c0d0805b07ee0abc15a81090f0a07b440484ad063a14043c38801016e1d7c0a582dd101e01340b542dd807a037450786530b5e06c439782dd07d905ae15b890f158a1e6c506411587ee1714309805b0be607b4256850108de045436f82e702120974091841702d50b9e0f684e307ee1e1c40087e1089a02dc36482c305820f0431b8084822b016c40482b50212184c01e878503da12b418e8501022a08ce1c8838f0eea13aa0f6c437103101ce15b82b90b8a184c01e807304fa1d2c34c88ed128a1d9c4d08bbf0a8215c452a85fc822b0abc1fb84810c260f24256850108de04544fe8787100202dc3f041158c261404256846f056e0ae42e28049009a09445628c3504fa17e408a8660822700f42cf403983de1714309805b007a013c01c87af112222dc454811311a2056430184650eba252c15c82b70856106c0f6827d033226d43c883a1129907b623285c50c2600f434c88ed128a1d9c0f5cb49046614744d041139152016c45b88910f5e0fdc089814f0ff211340f6866700a2) (q (ReplayFast.packedGroup 6 0x9c42142e78f1e0aec07d845102c62cfc42183d30df21bf4392867305ce14e42ab89ab10990b9e3048579109e0c743c782bb17a615dc54087e500d211441d8838710060bc42828b18835f1db43b386a30dde09dc0d7897285cb047c0938b808593155c28a8b4e8583239c2288914857b0e345d342bb8c16182423b8952857319cc19d42b79376252a15ac3a908fa129214ec5b9081e0f1a12ac41112c1092e5dd87ed0c120a5c1e3823b030e16e2119c0c50c16117c4dc422184761822108c1b9177e257c21885410bc907ae1a38aee837317241e241af8bea09f20c5c4530be105d6047825082d7084412a86e882d32b740a3cb9d09b5044e00580030e7903be218854681130b6c16c814302aa09140fa86250eda1a8c4a0401f811229d400f4089811203ba088c83500f60a7439040ef8be603ba086c3f913b5033601a81088113286400f405b8fca0a8440f404f809a243a024c3b71172247a01bc90f16a500c646888c7134e212a00fc0370062016c0278049021217cc618801f011204440b480cc81cb25745a883db153903362aa851512aa17a419183db138102262f989570591012602485bd003e204c1348a9d12aa115422183d50f9a191a024c049079203940668843114e185420685630fde022441440cd81ca0f24028840d0ac62aac06686151096030c41840cd9556044a061c1930e9902260c986de809f00dc018805b0be6013c08485d11862007c044880d108622a4452819b1982229c1fb844b086e22ac61f82c0811317cc618801f0186204c044810c8187014406180cd0c2a212c468819b030227f41248a10819b03340ac8aab109601846298830819b03341cc86b30d6a2514474892715622342066c84b080e03340a041118be6019442440c380a217cc618801f0ba2013c088814707ee112c21b80c3027e052c16a89e70952128c1cd845f02ea060446c816b0ff2141418e80bb06760c5436583df036232620c0c19b0a0e2b5c4934175909a32d40a08507063a29f444240c38ba217cc618801f028e0144061825d141d05ae1fb86f70b02262c477854d0d79059602889fe8187112c42685ed018632cc154855d11dd051e0288849119222c4444825d0336141c49386990d421a7c352865b0c5e0a2c0ed81d70442093c16a817517aa243c06d4111890201442f98c31003e1744027811107ee112c089813f0296128c22f86010ef61aec3518ae9028232f4493883315f219420a0ccb90fc9044e44782da8223175c42481410d0a017a086c1691029030e1248b771109013e02783c9021a1034061880d108622a445387ef0336185436f40c3809e04341e4840d1556030c30a881510962e1446840c3809e04341e4840d1556044408980c30fc2119457689b1172d044e1e4840d022617ac2f689750a9a294436f850a8227014415182db14a21adc36f86830ff2040c2a94111822230cc2f585ed0a9a110c5404111819a325a086c3f7089602344778a0907860f042ad854d06ca2d6c00480130eb1013e2f98c31003e204c424804f114903962258a9c8093012401e85bb1856213a01bc05b00620ad408480370be630c402482690a2a25542aa8a9d0ac6115422183db07aa138426c87cd03022f72024c01f0be621241648064806f17cc01b86150bee007c02488a5114e228c1fb844b11de170c43a858d07820594250807708f9012601b85f705a61854024811101ca01443a6819b021a2942027c8c90336013a088c0370c2a17dc024801f05a629140278acb01872054044c3f7089623bc43a855b0a9a2a12027c5f310260194028808d13fa1fd2024c01f10062134422878d1092212c13480c308c500de157803700923224414404980920224027410d854632da027c04f19122002027c04f0aa6301a072c81501ca2002027c05113fa066c3d78891116e013a024c81f192e25d201bc1f90be630c400f82af006e203442188a5049229440898c350fdd00de15781f90be630c40868113056e0ae401b815908ca13340668a450222205c40788090fc230d44fe827d049a0124350869f0cb61c6c48280d70ed2124c20e84c5019211a4198853d09a50446028824913fa27d428387f8819b200c426850700a2033201bc2af03f217cc618810d0226044401b88d1102a141c0288aab0199044e1348459054a31042f78297016614c45b08286806f17cc618810d04d20fdc225808d11de170c27f80370ff21f8402880cd027e297201bca4502962b1c13e88170d3200dc0f6411190062134425850700a20334046814b0fc9043600f85f3102621243d388b1111201440278065011a1fd2080c5450a7e1b82063c6330d12031c06c40cd832e19ba061c2b705720abc18e80510a0e00dc329867f0d960ce419d82f5016e093c0aa8b0e816f18fc37183a4806f0abc18e84ad03621cbc1bb84eb036617ec1ad8286806300c440d805b006202dc46a8037057617cc4c6801f119a235406188df097614344b28269019a265449e8302819b0f5c2dc40c388ca17cc4c688ad00a218540ac87b7113222fc18e85050cba030c1cd839d074215ac2b6851504d204040668ab2820305641578bc107fe28b418187010b2a18cc3448241161d02de01880b70202233205bc5f3131a007a039c55709b100c60868031006e016c05b83c912ca044c401811100e5045649e83108227) (ReplayFast.packedGroup 6 0x4e415187a901a2003c11d42038792018c15780c70c16117c1db8317007a0b9418a8b81018a032407e81090562247c12e86990d421a7c5118639141e06c44908693082e0fb415e897306de17b42f4832d0a72014c101855d1061080e304852d17a62a1a029c1f9055203ec00c80530402080c0f081a10c4d014e047824900a503f6305860904d2311411e82110546087c11d84f50615016615f86ad0d561aa402c89410cbe1a8431580fc84db1c542484263832620520a4c8410575031e063825b00c600841e482770d4209a4490814905a623e40f5c41700bd05261db8063018e096c13b86a10cb60abc01080d704d609b439f801704d221a415882c912421a6444c88bf0f6e00f4304881b0af22bbc46f8629121e2c2425a8634818f0abc0108149027e052c0ac82cf0ffa23545e9860b0c12117c2bb85791602237c2288b3f115a206c1e9850500a2031c380414980c60abc1db83c9007a182c304845f0af22e04062821e80c70edc157860b08be098c42581591312018c42780c50b7e2e02031c29d03d60f24131880310960564157860b0c1226242bb821f04d609b413487351076005c15880630aba156c1548a81081217b2031c2af10961f94214878d108a0edc1e485eb0bd20aa4532845d03f20d9c03186f51545018e319866b0292018a14ec1eb10060abc305845f053a182465c89890aee09944278a810b7e111c4dc85e90df214e457d872506e50a760f583c9018a200c157860b0c1220fc422878f197226242be857719620924427821f054a096c135826d10761cd4158801704ca2a0422384790bd2021457d8087095a140c0cb890f036a07840ea86430d0109962ad845b0bd1098e157860b08be098a10fc60b043e0a1a131cbd30c120f244c48a190aee213c421880315020f4c02882fc847b18242f68a65186617ac296805b86ca016a10fc23d038208460078185053907d60c2800f17d507ae01088508203156c246405b80221592010c01f00421eec4618853113a00f410588d70202172c15882b3123e0974350865b12420edc47c80e106de107c02d82d30c72035c064846911ba073c40e405b923e23b43b386b704ba172c02d85df0a3e07d2080c01f00420edc429820b11ae0f2440e810105a6073c46e87931842066c1fd83ad0a321a843a68921008a28d41e841cf93ba145445789d9159619540c4819316be295c41c4101803e0084429820b11ae21ac134881d007a0edc187889d0f7a230c3dd83c9144207ac20b84350d5a1ffc10f82250456239c0808b3f107222bc3c9826504c5016e108815505be023c507402180420abc1db805b007a082c45a87ab061e073c2e582b1123e097407086990d42288c0d88921083e10c44b9860b0c12117c2bc89b9174e234c064831d0966186c58e81550c71073e010805b0416218c01e83b7055e182c304845f0af2073c1698b81018a311411c87a903fb04dc208847a839f008402d820b055e0edc43188150c1609a401e830f0f5622343d688b5003e28840f584350d5a1fdc112822b020220c43a982a100ee2eec23d4101944210d420f81eb0326073c080827d0c7a1a8434f89210d262b3c0fe405b80420abc42581590c2e109c02d85cb056d016e41d80211096185c1db82af0c16182422f857901362e3442787130e3e16fc0d886bb13720314401818303ba016a0e7c01f158e020c0a18155039d0c0e286896683930b2435640eb8756095c07540318a2a146401888a68107064c041869104f903e640c89d90fe5008615780f917a60b4c181803d0792182c304845f076e2e040628021043e0ac40848269188a298c2bc857708ee021411c81c10f52003c0c2801304aa114447381c880430abc18180f90c16117c01e82d3076e2e0406483c9062e0c3c18a801f063e0af438086f90d4623d413e8277123e00841e8431f855e0c0c07c860b08be00f416983b717020324062830f062a11dc00f83310b96247c12e80e10d321a845078a230c7206c4490841f086211a45d383d112720cb418f4331855e04243568269188a021c531823d01090ca61c782bc83eb247c476876703721a84490865b1626151c0aa81f5132d072603481c914790c5e01e82e316ea2c32010c25f057e008400086ae862b31c45528ada861f04ac172430b8f5202d451e42c9823e272a0e4c0b5078e02c408740f986060abc5e9860b0c12117c23b857d0af215dc17583b7144210d401381c901f21f843fd87ef00a22e0c1e987f905921bf20e4c0090022004c068872103821ac41e98c450e02054408440f9855e0c0c51084170c1215e417580270afa182c23b8bd307920ea40e4880d0f3e0aec4738069061603e44548387184230ec0cd85390cc10c2e3cf85150aae166c1c38a6705e220a44b981931711072615786090af2182c22f83030616298c3da825b07a6072413b430b87520abc1818a21082e18242bc82eb004e15f4305847708be2f4c1e482bb11ce01a418580f90c3e0e1c10d853904fa1d3c34c8109036209a41e98263103103e618b8005000e00bc06881c1021e311407c430b9442105c28a85570b360e1c53382f116be25cc37c86f507a61a8c40c851310690c1605980ab021d0c0e15782e685fb0c742df86fd190a0b26339867505910b9e5e9860b0c12117c2bc8577109e0bac54085bf05ce1f9421a8b87063a))) (q (ReplayFast.packedGroup 6 0x5c02f87ef0f3e22ac4068149008e23a413e891f184206240c9810911521734414404785aa28644068279025222ac1db86f90caa1a0402380d9018a05cc350869f124224141e883cf05e2176c55e88a90a2a05e40ed81d30366139462280cc82f306240c98a1b105105ce13b890b02e5011e0a18a190f3e0edc01e8481003e034c02389b908be05e4350869f124224141e883cf06de29ec2ed8471157a2b94386417984ee247c12d80530211052645088830f3e006416b8b6b1052018c32a88e904fa247c6108189021217344544063848e093c01e8315076e037406b8b570396032c487862504be12d451185d90bf1017e50c82790252022400b803d062a0edc0dc805f134e018c16a80830ff6236428a814911d22d7c13e82f10312064c50d8834829309e4094803d062a0b5404188bb02aa050c09f8051076e006437c86550d02036406280c9029205e41628109123e09742e580e10d321a8451186a51242107c218828b07a205ec0f282f90c4105e64d382790252236428a88bb00a200f418a83b717a605cc34c86a112420f441e7836f05f2107c2ed85d902f2117c1f6832b02de07640ed88f1046208a40c4892d0c9505e60108b27178d05ce1e4827704b6087a0a4c2d5007a1d8c33d8a6d031a1a8435181d3124206ec1e7825f02f217642d8408382aa0144282831d004a0e2c37d832880c7014401e801905ae2b2c4ec8b6b141e091c0b981990ca6195432d85a90b5a09741308621036223d44bb81090d1a0ca41b7841f0bb60b140f486db0c1215ac295405f876e00f413c8129101e20643f08787063a017c09f806308be11cc5c383d30bb61c0437c87a10d462d7c40b827d05e214540c484e10866155c32340638f0e1f840108b270c62191c48a8a4117a5017e01e83150902006400f82d70482020c01e827d123e018c0c481090a2a0b1410d86090b06142200bc48100321f943c788450f1a210c401884f05ce01441db8505063a16fc16582c51482239c04383b1002e009416b805f0d661adc0db81b10d9e0fcc06580de804b0c7428280510902007c0a1802511ea03bc0db81d90cfe1a1c0d8869700b903be18e80df0c521b2c38881b107a629ec23840258a0a1a0436681d9036e037a00bc0870b7e210c18e83b7100620fc42283c90482091c124881f00ce292c0518057004a001c00b81f7043214e42ac884d190a0d4c26083f2811309e40948a19079203bc01e83b701121acc35a81b111d209dc48f825b02120b14063c60b148e087a044ca210862107c01e8315076e120400c82db05b2050c0aa824101121e7c44188a111562034123876312be29b40d785c7177e12cc35185b10bbe22a448585390a2a0522044c03d037202241c5838d11760ca440785050dfa014415c408980320b6c0aa814305b22884218841f007a0c541db8089018e23a447a8b5f17e209f413b839505f205cc30c89b50cee091c0d241b9912a20242828051157d031e32a801905b605540a182d9144210c420f803d062a0edc00f8089018e014412380d90ec6257c0648a6d035e171c0c686a10bbe248428f83d102670be42fc40c78df21cc4510841f007a0c5440c8251063a0f4c113822308e213cc38681af018d03be40180ef109d04a62878a1e81df286442180510a0a03bc35986b50d6e06c447a86570d9e01744ec40ef9432210c28280510f1a21142408019003e0b6c16c8b1b0286091c3148711063a037c36586cd0362245c1e981b908e1037e19c833b05e602da063c1b90b4a12b425985e101de177a041c6990d42020c0d8865b02520f4a041c31d076e1a6435081b10e5e196c49083d3147e2f5406e897306de29ec064804d066624e42388ba1104d018e2e1831d04ee247c12d85ad0212014c22f849b174e166438086f90dfa15ac3198b5f0cea13ac19980dc80bf2dcc16b405d827e0c741e9833b08be0e6c47c84170949014e303860b0afa0b1c473805280b329cc19c405380a6110448a40538c0e15dc02d802188a22bf200cc01901f6007c010806311c6014c02f805905122d6202cc05f003e018c00c8853076e30c418780530a720084471886b054620e406382d1103a052c00f8063113a230c3dd808300ba08ac210854900b1031e0a58ac71039017e031801f10a600641db802111c60abc2f68417079e288c37a825b04ba19ac43580df018d014e00f83b70042018c47185e9082e214c1e78a230dea0974351886b04fa1a7441c819310390066031801f0ffe04cc29c83b70042238c44e88c30f760abc4298c31061e072415282a70bce21ac41c82b1123e0974350869f0cb6248434983d106de017c16982d1141e18e406b80190192080402981e1009d017e01083c900bd07262f68c33082e111c511820d04b60974298886a82670edc00f802100c6238c2f585e9054a105c429886b01ff097451140c7829603fa02ec01f00c6227446187bb03260174041827d13fa08ac350804b0cb60722031c2af0792018c01e80c70c12182c2b5845f076e0c54172831703d6056455480c901fa0424158891f04ba1a64350869f144618e450781b112421a4c20b842508320fb415e89730bda17a4196853900a604cc025885e826718a4487895f07762c2425a813283d70edc15780c700c600841e4820305a603f4084825d03d6288a07ec60b0c1209a407e823d0166) (q (ReplayFast.packedGroup 6 0x177c0a8876c804b1ad448c88e90b5209da010c1a316dd00662c484a0802f005c00f80190042235c0ac881d076e214c1058b6b11c620e42ae869d0bd205244354021802e007c42983c9143209e440e88af0f2614544aa81cf027e052c3ff802511c212ec4e284f709f615ec1408283050a00842dc4063841e05aa010c7bd00c6021404489150042102c1064089881e11f2031c0b5027a11d424b820d078e155c05880a909b100960aa814300a2120400f88c30f76141418e8025048e037c59d80ee80bf21bc046404982de07640db890e806302141638bde802f03e400b814b003201243d6884b102a00c40318b6b025225744188343149a2b845334049879203e400b842900be012404480fd02820422044c019029610a44bb86b505ae195406e808f042e00f437c832918e2206c44c8c1101962d5c12382088093012428c80f900be005c0a58019100621441db81730f1e0904124881f0aba17a42c9859b0aee0de41d78a8114822992024c0f90792017c00b842907fa026c4aa80fd076e042407f80491085018e07c80170296006444688b51096234c40a83b701122dac418817d11aa10d40318977121905f61e4855d01fa17a40848149882e03fa031c14b17a21bb4031409b88522144456881b12ee19544ef405f8416017a018c3c91096229c40a814900622cf404d865482f3253c16d417391fe2a8a07cc5a3076e005c1e48a1902fa03e407e8109009222ac40688a9108630f44c780fe8093012459e865511d223d448f89e5109901264018049102d03e60be8a19079203e440d88ad105a214207cca19076e005c0a58b9117a2031437a86a30c6603e42df8179167a05cc421417d94320f2428a818d0aaa15840be418d8a2a0bac1f583b7002e05e40c68843115a2e445e880c50dea1a8c0b9418d8296006459e80510ca6195432c86570e5e23d433986b705ae09245e888df06262d3a0bcc3b70792200c40d843512ee03fc37c817882fb23cc0a340c7810a29042bf8608811b290415d406189ae0dfc0038176802f031c00b808d00c22aac00c87e116d61f8c4ba855d0aa617a43f38417028309744814061802e05ec04680c70bae042403083c9123e1a844908b0d0d3206c401e832918e223b435b865b0d4a097400c814102b227b45b4875b05ae023c1db80c901960dbc5ec8245048e20020a0c3c9123e1a844908b0d0cb61a643528019106220545778b6b028605020bdc2a5058a09a411e414991a2229c4d3881481fb0b1407e408d811a031c00b83c914321f843f789a715ee1fe447985610a2a051a0a0c25d02920a2c14681df0c8a198c38483b91486288a046c017185a0a9c22980c70032050434c86a10d3e2484482808d021209740d886a508a617a429c8c2d054e120401e85d7153a086c1db88f9040a0dbc19481490c6a0a2c1468527080a188a0a4c5d30baa079a0a0c27d153a086a099c609050628ba063c0c7109605643f2801704ca050465882a5107604cc22380e1150104ce401801904920b5c35b865716ae1ad4392868f0d6606c441f88450f1e17a429c8afb032e0dcc0ff884f03c2077c4c4857902522904303831b076e021c22f890f07dd03862bb8b2717ce1822063c0170fca114c2f4878f04ca153454084730c0e15f4041c58511ce129200bc0170ffa214404188d502b200f444c88bf0f6e006440d8b6b106e0edc06386990d4223b432d89210d6e27b406e8aef16ae1d6c1b782d70196072c0e382470c4a243c589879b096e05f42948634818f1ee413e891f1842062408485cd11b502261db803d00320f2416d8b67018e1aca041c08310a1017634c86a103621a5c490805c810700f43db801904f2286409488ad1036237c044824901062daa044c3c9103620b428a80510f7220dc189815d04fa247c1334017802e017c10587f700be082c3d6881501121ad4474827d123e30840c48263021223442e6883081130f2402f820b102a00c42e187ab111a00f400c801f011203842bc8129063604cc4538343076e166428882410a720b5c0a184f911a230840cd86990d421a7c0d889210c5e24145d388f912e61cac53d84710bb20bfc26485f90e1904ce40a80310b860c9c1fe40e180be082c40a83c90062022401e88d3076e03840a18155026623442568c21033600d434c80c7821206c4063413384160edc099827d0d42248447c85d911d2082c13e86a1124225cc17888f9083e0edc469803d07921be432a814902f30424063c2c5018d052613e86a112420dbc34c86a5041622d400c825d006a0a2c25584b309b22c4c2ac81df1061031e13480c682671eb401e818904c620c42e68929021212ac06940e184161eb445a888d00320b5c5b5806310621954474864881a7172c070409b91d22d7c13e82f10312098c50d88308113082c3d687ab116a223400c8a2116360b6c16c841f0862050c12082470ec6257c05b8a6d0a36171c34c86a111da1cbc34b87670bbe14e428f851d0b36164c2bc857d11a6022445383af074e29040428be508f2182a044c03d00a21414276833d03860f2c099405f8032212c0ac861712360b6c2e586b902121c6c16289bb0135011e18e83b7027e1be436683d307e6117c0698aa10949005e1e48279143204a400b803d008e1acc35a81b111d209dc48f825b02120b14119821e808f286413c81290112) (ReplayFast.packedGroup 6 0xa40168007030e21dc1fb80bb086e1f2443e8501100e066c028827d0d421a7c32d862f120a075c0ed8abd0cf206cc12085391046087410c82ab052a0a4c0f8828708fe031449e80d500721d520c6c3fb0319061e4d388068217023443c802f005a061c085883c831b14641a6410b9432201c438819b134e09f443b869f11de10dc4828539157a21f2046c08d10fe20f401e802d005e061c2638481031a03ec05d810b10ee01544bd855d088e208c2f6899d034209f434c81b102de04a42bc831b0c0e117c5d3418d8fd220f43e480bf029a0612085c5eb021617a20c3c87b13461454270408d805e00b40468877017620f43f487c9029a048c43d818594ea201c5c28870824705fc4118a7510e2201c0c98aca811b12041e4883d00aa06140918823084e00bc01688070326023443d843309c2137429c85570b662f3c00480bf10aa03c40b5408d89020f2441e8055030a208c0038c2510aa0b1405f88470119048e41184270a2a1464403887b024621c42a189e080ab01544404185805a00bc0bf887b107a201c0cd83b714021bd4351827d107905fe28a8a1a825f12fc49441158a2a09a409784bb138a0452093c98703421db43b386a30e4e09d42d68127100d05f6118846082f7171c29d85dc82eb177c2f0837503de151a0b9c2c5147a182c30484bf08be15f41fa81c1018a31120b8c443181105be42a887d10f620f412e827b0d3e24142f48539157a201a0b5c2690f520b1451e8299030e0a8404641218f5208e462240e58e721b5426389a30a2a2d3c072887c80cb0f2401e8881024201920a8c01f119e005c3ef414982a221ec086814910e1054626381ad100e20f40c4827d0d3e18bc350865b03f21e5443987c914ea21c42838051023e075c11182528293201c3e4814912ae21e20a4c83d031209f4350865b005a277c3f480b90e7605fc4aa83d9151d050e1ab83630ad105065538804825f145425d89950a96155c49e8a7e824f141c5a240ef817203ba091c87b1046065c403408181020b340978212823f066c0ed40ff823e13a206bc391184e15ca05ac00f030e095414f408d84421ea2027c01700360094409855d0bd223bc605845501c2191a012c803103602d4084804f0fc2247c47686b70d42196c34c872f0296097401e8785101e023400d81f914ea20341908129141e009406b8819009a185c06280cb063a20541fb85c312aa13fc40b84ad06ee13ac0d9856b0462289c12881c5050d013e40d80b50212200c0278815003607e440786170f0a0564012405387ae3032027c0fb1006206c05a81090b961e14404808d003607e41fb85c3089a13fc07f8817009e07b453a84ad101a048c0d1819100a60c7412e803d0b96247c0698a0d0d321a8c1df83bd01960fa4352822d0235014e09f878700bd013e07f8817011a0fdc2e184ff089a02d4084880304ba206c2e58809101e0ac402982d303da29d4256880d0246068c0c88a0d009e283a029c0ff102e023422680fb016a042415982b1011a0fdc2e184ff0902206c401803d0b961e14404880f003607e400b81ed14ea12b44068123063a068c5a3802501a60dac0aa83bf00a503fe4ab808c816b023405a8817100600f41628a750c161824406845f0ad615e42be8819187e0c7425684eb0e6e1b441fa83ed018a0ed46228a3d030a070205ac2c51036023400d880301fe02d43f0411b8e021ce45b840b58296145430589cd08be205430b80b481ff0b14134807b05420e2453087ed17761c0c06886470606060a07cc26900f60a8453082dd08ae2302077c2a104e2168206fc445182500960128b66816b10bc4d4826c80a709742e5803d0c521904385861d087212d41de8405006a16c40b886a70521009615982b104ba265c0ba8a0e8037023400d87e10296009440d8803016a086c13e86990d421a7c397865b120a200c40b821b14ea014c40683210a7204a42f580d7103223dc15480c506ee09a450a40b5953a2c8c22584430c8e15442f588f705521824305853308f604dc3d440258be6023400d87e110021e14404880f1006009405a83f7102902d64008955102e086c2a18c3900a5023600b881280e70c4403940258296185c2178025135202344a440a997fe170a04dcc7d07e9006e00b801b02f60424409880308b209742f48539153a205c10d82750d3e2414029ca75101a041c40c83210251006e40085f31036203c3c2801b102e150c401821b0152200c00d88170a86005c40989cd09fe242422683f7007a1e1c53a81ed101a12b4083897d02461c8c18e85b7076a04240d883ed08be014a00dc01710261e14404880f0be602d429f854514ea145440689cd10062054190803d02b2185c0948819063a120c36d808d149e006c35a88e912a102360ac809b011902d63c2880f002e204c2f98515139a200c054c815004b0224012409b8a8a14fc12e85cb0c2e093412281fb08c224044a5869911da106c35286b70236257a047c6db0b922012046c5450a7e185c0ac803d049a09140fd846104fa1a6435088ed0362196c38d86b70926124416d841b0d5a19a409386e507ea036c19783a2804b02340128a4e811b185c0ac803d049a091404682770d3223b40d886b70ece0b6c2ef8bb30d5a169c649408d8c2e056401e85a90b5e177c3b0876d03621aec16d8bb319261ab2044c5cb0c2e)))) (q (q (ReplayFast.packedGroup 6 0x21f409489c509fa13ec440856b095616cc23284d117de0bc443f8c1d07c900de3e48a7510e200f440380550002215412e82750d321a7c4828507007221e43ca887310da257401b887c8073001c1fb843710fa12b426882f10dee0f8c43f83b50b9618d2000c80700aa1e5443980010fd200e443f87c904fa011c35088710cb624844ef887900e621ec4d38877086e00b443e407392aa0fdc5e8887680ab066c43d8515012a008c25d887c808f14640568a750b86031c1fd80548073201c0398039153a17a443d853912f609a413e869f120a2af443e895d018e03044388507008e133c43b84ab127901ce0cd819310f6158c411403980021fa401c8519015a170c5ca80fd018100e64038871007221ec28a85c3004621f45a883db185500e640387c9134e09f443b86a10896196c4ef887880030004653887e8003201c003879704d200e400085c1004621f406380c10642271453f8073097604542dc84f700aa051c205840f0af6020a039c0f110e221ec4d3887707ee0f0422283e5181e08dc1928131021d00063e48807000e170c27f85150a1e146443d887d10e2269c43b8051095a066c01e879510e621b418e80bf036e06d455a82f105f60f8c1f383b5082e113443c803708ce2f144da8001185e1d2c06940398f92201c00380390b8613fc28a850f0a3221ec43e88710336269c256805110ee115c1f382f1158500e640380070f2e1704011887d018e033c060832110e201cc27b84fd06f616cc25d81bf04b221ec050878b0071030650c83f900a901ce40385c1004621f42bd80c70f2e033c411888106ae21c406a808500e60a0c190847d09f60b0425d887910f618440934073900e1704011887d0af61e5c06a80cf06b209a407180730b7213d4059828680e70d6440385c1004621f406380c10f2e033c06a80e310e2208c440835704d216cc19081bd03e60a5c08282b510f201543088073024e21ea071c269053e08540f940d58f2e033c1ac8269058603b414f81f3064206f2067c0eb0ea5031e2bc8bec8183114422b8054817f14141bb8a2503ad02a628a80a8808f0bdc26a8507100d00be02388710a3202c447488f5005d011e240883d064e0f244d3804710f500be24083c9107a2ef4017887e8163008c43e86f90792120441e80550af22fb442a891f0d4224841e4883d00aa15e401e85c30f2e2b8430380c708be0ff41db83ed12e62b641d7831b05e202741a44023804620f2040c5050d89008e011819b10f602542da81890326208c0bf82f1086604bc2ac84e30b861e5c05880bf10e20fe41848345060e01542cd8a7f04ae299c5208081019e11e407a813c817f170c0118189033621ec0c9882302fe0bc405880950956156401e83270a0a0c7405f887715fe1f2402883390d961cbc275856b0b26164412b83b2817f0c9c2e180230312066c43d8193104605fc17880b107920ff2058c3fb07ee21c43e488770a0a0c74028828e8047138c2e180ad10e202c41fb87c9004621da058c87909c602b443885c30f2a21cc43687c907fa02c443d827d006f12b4028831d0a0a00f434c86a10d3e06c43978697120a2a4c2758c2f0676041c60181b5036e14741ce80368163138c05688710b86014418e803d000e02bc43f80b110aa030413e869911da057405f81b10ece14e41ea85e302e6171444040d3807a1b2c36681b10e5e26fc1f684ef09d611940db84868183014420b827d017f0c7428286a102ba1a5c2a58557067229fc17889c881630c74282825d0b9609d435088ed02ba1a5c3b385390676178c24585de815f014409280e4815b170c1fc83fb10ee21e402a827d0d4224845de88f913d221fc20b80fd0bda2a740b740958312064c4948822811b0a64103829e80bb0b1c018860b026e0a62014c03d095a140c4898abc800f00a443885190b8600a44388519000e0fe41fd883d018202fc02a800f016202bc056805d08be023437a86a3123e05ac42a402f80aa03f4017408d907a015443b803d076e21e45de83cf10fe105c2f885b90bd22a744ce8823134605dc42a8a1f125e0c6c031c69903622e9a02ec05510ee0edc43c8b2700ba2ef41e7887f082e099420a8a7e80bb1bd43518a37005f247c42a4029805221e4017887b00ba0524003895507ba1f244b1883d0e7602e4625812280bb00a4017887b064e011e1fe8954805f00bc01cc83d030e21da017c7c9100e0144283802910f2001c3ca887310da20f40cd818504fa05140a681570d421a7c3f4865b0c5e241405c80d9023e075c39d822302da1894487867b01c6300a014c02f10ee00a443d8187107900be3e4802910f612043ca8873086e21f441e8807005b0c74028819b007a1404256874d04fa1a64350869f0e5e196c34b862f09d6036419c833b01960bd404a8b2d016d00a628a8029139a21da014c83d100e0f2428a8327000e1e5c06080bf001e02b4014802d112e12ec0d5855902d2051c2288062805b1f24403802310f900a641e82790a2a0fac1db83c90326208c0c5887f031214543cb889309561734069885480471414028827d00ba2b2a003c02d004600bc0468879031a21c4003887b0a2a10cc27084dd02fe155c25d88230012255443e8a1d07ee1f2443b88070a0a014441e80bf03261d34220827d11d2011a003c83d021621fc2638023005e023443c818d10e2) (q (ReplayFast.packedGroup 6 0x24a417884ab0672038c01c86ca8117212c48089fd10c6022c3fb402d909603b445388d1102a22d43d5802d0fad03b653a80de81170b14134801b183207f4305401b909620c43eb888d0f56098c07685c10036205443c801f002e092446b88c7021a229c190805100de141418e81db0cfe1a04343872f0d1e23a434b8b4f12820ce419d85390dce0da404583a480371f5c00d8a75118e005c43c401b8fae205445388d1003601441908879003e092446b8885016e03be34087250cf103b600d89550b8623440058519102a19e4453872d00a21a24442824910f1039e00f88d68037006c42540e5804e181a071c6090142030a00dc01b01bf231c43c80170fad006e00d801f10f1006e46a88d70fae037c084801b04e629d443c804f1556038c0b288a68037235c46a87d701be042441888790036092453a88a70046038e05488d081bf21e446b87d7009e322453a80a91062229c46882490a260144283869f0c5e047a026c0df01c500c60268a0a8007000c01840e3800603e2070c0030b99037e001893481b3000c17640d580060d52061c003148102f600182c6810b000c533403780061d4a012c0030109005600180170e86005439f82ed05de0ba41af8361003e1c140278735147a2164061832308b2056405e83e307f21ac40288acb13fe06240c9870f195e137a00ac7350006175c00b874305da0bbc1aa835f06c2007c3828025006e0fdc1fc80150d6205640288a0f04ba035201bc003002e1d0c17682ef06aa0ba41af836107c600dc05e8417089a005430b8b4701ab28f451840c380060d541af83610e6a1cec00b804f0e8600dc3ac83f907ee02f4358801504e601440ac80c30dfd031e2718412808f031c02340d389c60482067cc49008d01862718060818304cc02340b78252011a04dc4e3013502c621b8046815f138c0c140ad89c61672052c4e312f1025627189f6812714440234083867e011a03fca1f008d01f64c4804680eb2e54023407395c2011a037ca29008d01764f98046808725740234041949a011a01fc4c3008d00ce27181c0804f15e4023401989c611fa006c4e305d5002e287804680070034001800b0e76007c013800d0006002c382873b006600fc03f807d00ea1e3c0898787002e25a400c801502b201043d8892711da1adc16d868b055e1bfc304855d0aee17a4605845506c9010603a807f00fa00340898017015225a200cc07500fe01f400b8969001a000c005870500322732019c00d0016000c0198743001a044c00b87968067009c0068003001600cc3d683f70b861cec00f87050033112c2f483f7020200642a68364806700340898027007e010c001800b0e76185438280a914ea04a43c387b10f3e011c3c7802f00a2066c37f89fd04e61c72013c79700ea01fc03e800d0226005c4b487b900861e8c01980410c2e1eb41fb8027086e25543c3879f008e1ec4016878e80830034001800b003e1c1408987b9007e00943c7823f007e172c006811300ba1db42ef85e106ea1b5402087ad00ea01fc03e801712d2273427f8acd16362adc3d6800d0226010c3d18033016e009c21b879f008e0c7458b405d8f321e8c01986bb0d462b3458d8ab702b5010601f807500fe01f400b896900ba014453a879e807f01fc03e807500820034001803f001628e462287bd003e1cea02fc6090c16017c11d8297053609c412a405f801e09bc12a8298803310f400c404790321f6c02388d3109e21f400b88cb07ee017c22687fb029629d4037405f80be04fc02388d30fb621f400b88cb07ee213c175802700df255445587711595017e3ed887d002e232c02388d3003e0fdc47087b500bd01b6213898280cb0acc158834b1305011e43e884f008e1fec0a98065119629d4455881900da236405488df0fb6185c21780510f060372036c0651196206453a88ab008e1fec0a9884f03362b2c3ed40678f221d02023c067109e206453a88ab008e219c12e87db02b2173a02ec25d16d1011e240801f11c2019c40c884f1146237c30b88bb112a1ecc3ed8047106a077435a88e9122e24c453685a90281011e3da81f900f60a8407780470e4202ec06f805d01c22f1a02ec0bb0542115c2af830d022e1d941c3809f00b9019e4658065802e1f6a02ac48108f5012e0ad8250808f20d415087b500da019c0378111058e067a00cc9c308e60062010c02104f900ae0158381063100e62b58b9e806f0d94009800900220ba417683de805f09240118017125e1a7c482862f0d321cbc47681a104ba00f42568503135a134401d811f16622c2c0ea837105c2012c0db81b517520c0435f86c10d861b1c2b984eb071a18fc052890f08da0acc073812c804701440c0400795a624242d68a04800320f440380550002215412e800710f614542e1802310fa12ec017887714ea0fdc43887c910f20c84057812909ee21fc440856b0b96184413a876f169100be003887b100e1454011887d0976170c000885504ba01543ca887304ea1a8434f88e90f92196c490862f016221e41fd82790b4621c427d806500a22b2c0d988f912e621fc06c811d03a610d41788093132a057c2ac82431045001e403800710ee269c0178871143221e2003c80700aa000442a825d04ea1a7c482862f0d3225143e4803d000e29d443880510a0e075c0d9803910f200dc2e080230642) (ReplayFast.packedGroup 6 0xabc4954081806205244aa884d0a0e1f1402880bf00d6010c41e81590c2e021c077802d002e212420d842f0fca013441d8617107e1e34065808101ad0136162804c810f0c7404340d781ae0592040c247036e020455b40d78c2e0564028853b177e1db43b386330e4e036c0248106819705640288acd0d6e195c06580da817f035c3e2403180621f12050c17f005900c641e85c1002e013c42480d702020fe405b88430a0a0c74050861700621b5435d8b1a814320f430b8159009e005c42480b70a0a0c7402880bf014215ac41f81030b7e1e34094845f02b6166c1cd833b0d961b3c397871709d613c401c80ed896603b20adc085029f0b343054129863a14140a7811a81431644050839b0186183432e40bf907e040c028831d0a0a056430b878d0ab2213425680870252012405f8ab5036a06dc17d816680930144282818f033a059c02481b7031904a62df80db0ca606c45cc8ad0809303243108048810f021c1d080c313761972024c0cb02b6091c024410380a20c7428281590c2e00b40ee82490d6e284c4fa86830d9e0654018804880d71f140358101032101ae40187c502fa052402885071092170c02184ad063a16fc41e80ef005a040c0cb809f1502045408b813d02e6047c304856b0afa13ac012873700d61a5c4fd8386813f0474094809f0186182a0cbc57703320572081c5830c0e04742af854f150103be077810281af21440cb84c701ae05f4424810114ea067c5fe854d18f1035e06b884302920fe40c84197909a02a40c840d79006035c0c8c84902fb005c41e40d7907a02dc25680510a0e21442f9878d02b205f40c88c0b0a72157401685bf063a092408181970cfe1a043438683126e02fc397868f0d2e1adc06581b709d607fc01882d701ae055a0c8c0e7150105f622a855b0bd105ce099815d023e181408e8a810abe061a0aec54f03210556075802c829b15f42cc82350c1105264cd884282770c740a483f5077a032c0b2403b895a00ec549817d09d5039e2bb80e7164d04b601380e2821b04b408640f1901a26b445440e78c1204ec02a40d58b8e17240ae40af84d6256a052c22500a2093c07f815680eb0b14057402d829a20bc40f87c301ce032c4008a751052014403a8837014a20943c48823003e056430b8839016e03544198515005a14e407889190bbe091c1278923009503c63e185a9141d039e40087c314ea20a40288075106e00f4052882501ce208c00f81590c2e20e406d80b70ca6195418e850503621cbc48b848307e6169c0b940e79052035605287c300a2066c41181590e9901d60a680f1103e1f0c4118801029a20bc02880a9043627f43f1845900ea17a205bc00b016d033e05c80bb01a902963e188251046053441788010202170c27f80cf098e03c40058051095a029418e881f043627f405f8ab50fc606dc0da82f105f6043c1ef83b504fa1d3434c81550362059c1f940cf829a20bc08080e680eb20040dc81af0d3e18bc4828a511046007c41c88330a721f0c0a6882f00ea20a42838051099e075c25581b3019d06e64198539157a1cb435181af94a209f20d6c4ad0a022a620d5c40900a903661e180d8834b07e415441a38202238c0828327098e068c44f85c2811f001c29d88e90e4a245c13a8b79174a023a0d1c101020a21d4098813307822e4a0bbc457088a08320bac1770bd211640ba41778a9a20740d188530be220e40bb87de8347111c63f419f820a17a20ccc6090246030a0c8c577164e047c0c3410d821a0092040c9110101035e0f180d6831b28941bb418b85662db20c3c0850b2d061647489ce83071a8c08d4029863a00a20c0c0f5064105de0ba8193079202a453a88dd115e01444408249004621ac20689fd0ffd05d60a8888081db06dc230408f81da023a016c0ed0059012e076804a80cb03b4032406781da019a0b9c0ed02e905be0768ab8809303b4024416d81da2fd20b4c0ed1009059e076890e82cb03b44af416381da1b820b0c0ed0c51057e076864082bb03b436d415b81da18920abc0ed0d59003e002800f0355033e00580ce829b1f0c00b882281db03b4422414b8202255209ec117022a04ca04fc13d013e04ca04dc24b00bd025604a809a823716fc08d41498b7e0e4a0a2c48108b9050624081668037129400d413d8946006a099c4a1003504c6254801a825b058400d412b887e006a094c43d0035049e24e801a824b127c00d41238762006a090c4990035047e23b801a823b11cc00d41178752006a08ac4490035044e228801a8223113c00d410f889a006a086c1630035042e24b801a820b112c00d410187ee006a07cc38316f903b6076800b01da1f4443980171162007c46180b7816e01fa058c0b1003503d61fd801a81db03b44588873002e1f42076c80f01da29d445040ed807a1f441c7838d07160144282833b0d9606c439780ed0b560fb2078c82f14ea20a2076c38d072213aa073c9551065037e46d8869124e206a05bc0750641025e24a8491012e1182045c19b0a06001a01cc39d08561252016c0510a0a0c7430b815902ba29b40168791149e24ac12082250b3618941cd812b0cb900b635986b70e5e1b3c5a7401b81be006c03a832110f202dc073401b805a037c086802d0a2a16fc00d8559102a229c282831d0fae01440ae8879003e235c045818902fe))) (q (q (ReplayFast.packedGroup 6 0x6e13482c50136182c0318411081e05aa007c07714ea00140008039001e01543028411081e02040188c3d021209a451e80c7053d003e0008081006230f451b8108801700e40408543011500160388001006202fc0058005058a030c1658109024609740078955003600e43ec88a900a2013440887f8809b043c0868130805b064c124802983b60614340401b817e002c00282c5021200c400085f3187a006c017804d0a861f7200dc001006202fc0058005059a0b1408480c30246003c00d8c3d0a72050c0168605013e04f4004401b924e1a7c48286990e5e30f429c819b095a00f42f98075035a1f54017802d0ad6017a007c0bf001600140618123058a0424166827f006200042e08101001e006c39c86a300fe249c04281650071006e03a803d003600e42568c3d00be14e42b580e2803701d4157803d02ce02642b585770c0a017c02d84ab0b72051c205801b027e056c01482d68133181c071811d0a960022007c0bf0016000408080750b8200c400282c502120974061827f007a055403f8739001e017c2b580e30a72155c4d68038801f0d5c25584ad0b7200e41e38557001e136a03fc193072d017e2828b9a8017002c021818100fd00160028a5b017e00c400086090c1615ac2be845f023a047c004802500be1704080815500d201d63e78017114901a6282803d063a046c35189310b5a16bc5bd405f822e02fc4aa87d9007222a402881150a0a0c7408d81310c6604fc06e400594b602fc018803d095a140c304860b0ad6047408f80c9000a042449380cd0d3100160008a5b0c16047400486090afa047c012826900ae00142e08101024e042c0aa80fd00c601a4182828703ea00ca02bc269053202cc03a400594b600c405f86090c1609a4002811d023e03242be8025024615ac281819b00be04c404c810d01da156c02b405f84d2296c30584c7022600642dc405780c6017a00cc0b50031001608e811f019215f401281230ad600c405f85030336016c2e1858b0b0602640908115070a028c1e3800500ad0266256803d026202641c382f109a21c8c066c72f173503262be8025024602fc2818031033612b400087cf06a2005c4528101022a170c098897d0b0604341da83c3020e03dc06888ad01a6033205fc081000101c607a899a80270d8c07340098026002201dc5bf007500e605f88c880231f7401c87be801300440048015802a1cf2024c31d095a16fc19c8059156a1b2c36680c9031e0674024872f0e4a187403884eb0e8a148c2b940bf817e21ea0a2ca7502a100b60c3802c82870574016408d811a00b2007c1f9001d017e0fc805e826707e40a1412f825e00b2096cc890059026e0fc809a81c30384016412b92ea00b203dc07b00590216042802c825329840164037806e00b2092c1f904b104460fc81f2820b153c01640ed8abe00b2075c55d0059032e0d4802c8123083c0164083854200b2031c1f9055900ee18e83b7084e0bdc28083cd0dd61bc437781b10e5e19cc482876707a6024419a89ab02f60db401d4027804e1f043e4801f0fbe02dc005807f008e03943e287d501060c6c3e3845f007a1f640318926805325ac4e740278f921f1407587d9003e1f7c3e0802717da15ac2bb80cb14ea05c43e785e90a7200a2065c01f01fa1f7a013c0eb0fb21f0400f87df009a1f1c61e85390bd617a401382a9088e039c6634027803e1f7c01386090aee05c406587d481d7007c3ef8b7f0a2a15540548a9d01c61f542bb8cc701fa1f1c15480cb809a0a9c06587c4815b241c497404d809a01be3ef801f0f910136056804d00de271c09285c2809b2a743ec85e90ab6153436b811d01ca12b429c80eb026603d408087cf0faa14044d5804d0e4503ae2ad854d0dae04742c28606815b02b42f4855b0a9a160c36b811d0c0d02b6082806f0faa14643e7851500162c9c3ec87c1015a0c7422f82f706b9021e30b806c804f030c12b82cd0aba021c091819f032e061c3ea802701d62a74037c12b00dd03ae06181230b360b143e387d90f8a1f0452c89270d3e241454d4087810e1f642ae80c304ae0b143e3897500d617a415387c114b21efc49386a10d3e248448280eb0a321f3c4f187d502e2302c07340eb825a166c07184ad0a060ebc2bb84d10f9e05c417b87d4810f0b143e380c3153a25c43df8515015203ac3ea8087028901be08886d680731f2430b842f02a6007c3ef877d0f9604a453a85150f9e0c8403780ad063a1f042828149007212544998bfb0736059c16f86b50d6e245c2f285390b2215ac39984f101da13aa0b3c241049205962cd815b8ab200b20a4c505063a1c4c38f87150e2e1cbc35d89170d9e0b7c2f282410a72164c5a7856b038e13c2094c7c10faa1f2430b842f02a61df43e587c5135229bc53686b50e2a0b7c5d1842c810f01ac043812b1539041e22a85e8803b0cec00e8334820729d445740db91ba007c43d40d7834e00b2065c0870f7d02fe00b87d8814b185c01e85cb09720192043c25d1821020602787c080d700c4429801f107901362df831d03621cbc11783d2806300c44aa80bf109a01ac0a487c510060144021883d01de00b4026842b0101013641e80171092185c0ac85f30f1a021c08482c5009a182c3f2845f176e05e438f86bb0c66029452740878c2e05642e5894b0bc2117c3b6860b0d76) (ReplayFast.packedGroup 6 0x4c00780030002036c00f8151103a29d4457805101dd004e00080118006052c0a8400f800601ba006c1930d35002e0b6811901a9001606b812e80070004002800f0016212440987d502b2000c03a80510e9a0014007800b1092204c001819b004a00e2005c001002e003c3ea87cb00160004002800d00e2185c00180750da6255401d80388017001400780030015003e05b800f021200040068003000a00c404080110efa1f3c3e587dd123e185c01e869911da1cbc35b876703162adc3c8898311d60584215841b02c61474259805e802300040188081001e042412e800d000a00440c9801312da0772009c001016e09240c98003115a01442828028802300040188081016e003c084800d00060014008851502b6004c456805117ae194c32c872f0ce62d3a009c25d007a0f242e58013097208fc30b815903162c6c5278ab705b6059c00d82af07361c5c4dd84928027185c26381590ca61a6435986cb0ec22b9c4808bf103162c6c5278ab71306057c0338167039a10ac36082e311060e6c00e4011800a00040ac80310102003c084825d000602dc006801108be181c2b580190025006e32b88ed15ce012a009c03d115a236c06f84ad0d321cbc02f4011801a00c4002800102b20204007810904ba00f405b80030be6004c00d88ad0f6e226446d80df0022014428289ad00921a6412782470a3a0bd40d8813a803700140008003001e042405b808102b2097400cc5cf0035004e01881090026006400dc61702b209743ce8883115203c40cd89270a762ebc47686b50ece2c6c03282da80330564018825d0b9d004e45680df0a0a0c740c14011915a008c46d400f801a000c0028001058a2fb4023826914b6182c2b5845f001e0044009801b003228f449e83c300aa095409c80d280370b1404180568027013c018801300d222b2009c61702b22b1c0274011800a00040078159058a182c22f8bed0ad6011c006800312aa14540278031002209240c980130c2e2b1a009c8ad00a2141418e81db0d12046a008c2c5008e015c0ac860b08be2fb42be826902b6020c02980af0066311406280b3027202340d580ab0b360f941cd82f1002222b40288505063a0162008c1590c2e124c38987150362294c04a400f858a182c22f8bed0ad6011c0068003000a00043e787c1001e0044018805700d2020a007c7dd17da15ac3ec84ad0f82141430b87cb0efa00c401e8a59097a023c398805e801b000400681090026003c054801b07820d8c05b82c504d228f400c860a8037000400780270036156c004402781ce0012009c2a5081a005c636400f801e00e4000800300ea0034084812d000a00c40d08013009e009a009c02702b22b2a007c003004a0012006c003000a00042f98027002e003c03a800d1026014400980258da62552009c017109200e40cd802f13fa04d2007c001004e020401880050026006c00080b70152000c007401b9816041c004400f84ba14e407580f10a0a0144016400d80060014005c6d30085000e0008003074e0ebc0618a5b0c12182c004857d08f20092001c001000a29d400680710c2e003c00181090102002c35a88e9122e273c0368848801707743ea801b0061000e00580bd000601f43058139026e034a007c00b0002003c08280ed005602f4001860b08f20022015c10900620034007853914ea0014000808900e1003e28c859b010a29d4006800b000a0904018800100e2030c00787d500360424134808d006e182c07982548037109c30b8b46801f185c0ac8017149e1ad452987f5006e265c084400d8016146453a80050002271c0a6802500e60034007812d01d604ac01881090b3617a404880810186009c53281590012262c07c8349007201144ff400f801614640a68025138e003c092859a801f00042ad800908f2053a005c51914ea001400080770026003c02d80390016006c02685390ab6002401f8041001a12b41a482f10056028c0a088b3054a00c408481a1015a134a01fc001000a004c005804d0ab6002428c8077003629d402d8039001e01e412085870102182430382af0822103c03080c1007e04443d48027021200c40ac8341124d0186006834900c209fc2dc404d8a3201dc005801b001e00140098a750002024c2cd85e9001a09041a4837d00c5006e04280eb0b35002e53a805b0072003c00080770a32001403886170016021401880410b36003429c834901160bc4027804c801700040028a7500e2016c03b80310036015400080050c2e002c07240718fba005c466401b8062000453a805b0a320014099859b0102090400d405b801e001400980770a3229d4000805b0126166c0068241010a0d2418380638012000404080050062006c2f580fd0bd2111c0d2401b803604244e788ed0d6e1d9c0318017149e2332031c7dd010e1f5202dc00f00020014009851914ea14e42ab815b0aaa0024018803d00b61f743ea804d0c2e109c17885e506921d8418d800d03622e9c22f80e480b729d40008519000a005c02788cd02ce006c5f08918809b1f743ea8617084e0edc37983cc801f000400280130a3229d4022809d008216642cd8539001e155c0ad8555001202040b385bf0062064c00d810904ba273c34c869f11da06c431786b703a6076c273804d08be182c1578a7709120b5a026c3ed174e169c3ea89191199)) (q (ReplayFast.packedGroup 4 0x2445789df00a22b2c32c8189033619cc06d815b0142017417885051581002600181450001001e0018001003e00143ff87df00d6003c0a8800d020500160018001003e207400286b5122e23a40018001003e05d4471806b001e185c44e87bb14da001c4988aa70b5205a2003c00300d6001435a88e9123e042400380db01c2062413e40058006000400f817511c601ac01e800f0c2e03ec3ef8159113a1eec49582df055e089400581dd16360014084825d0b962b34025815f0d3223b432f86a50ece216c05288eb0a42147c1488635014e03a2002c003000e036c002800102a2007c134812901c2020c5dd800902ee032c18880cf01b20f92005c001003e000c40e4007801e0004001801f02ea001a004c12901062eec00440078002007c47186170fbe056444e87bb103a01ac0cd80110492091c00586b50caa1c54127892b000e03fc00d81570ece2efc0324007833601440e880070a8214ec04b841b08c205bc249400b91d22f1400540118c2e05644c9400b8c2e23a448b80210015003e009806b001e000c000801f02a2004440e88dd020202c453a8503033612b4457805103460c744fe8ab50ffe0bc408783e707be02ec05c83b5002a00d403d81088027000c00980170002036c00f81510346040a00bc0170162000c0a88000802f) (ReplayFast.packedGroup 0 0x30002007c40e80030002007c00287ff001e1f7c0ac806b000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724140 : (runProg 6 (evenMask 217) (s1724140,get4 s1724140 0) p1724140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h10 h27 h28 h30 h43 h44 h58 h91 h92 h120 h122 h123 h124 h125 h128
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u124 (R u92 (R u91 Z1424 91) 92) 124)
  have u96 := (R u124 (R u92 (R u91 Z1427 91) 92) 124)
  have u84 := (R u124 (R u92 (R u91 Z1429 91) 92) 124)
  have u76 := (R u124 (R u92 (R u91 Z1430 91) 92) 124)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1724140 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3980 u84 84),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1100 u30 30),(R u37 Z2278 37),Z3234⟩,⟨⟨(R u71 Z330 71),(R Z4078 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u92 (R u91 Z1369 91) 92),Z2435,Z3509⟩,⟨(R Z676 u30 30),Z1734,Z2650,Z3724⟩,⟨(R u65 Z847 65),(R u101 Z1938 101),Z2858,Z3897⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4001,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1132 7),Z2336,Z3322⟩,⟨⟨(R u71 Z370 71),Z4103,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1534,(R Z2482 u128 128),Z3569⟩,⟨(R u7 Z714 7),(R Z1813 u107 107),(R u37 Z2710 37),Z3774⟩,⟨Z882,Z2029,(R u57 Z2921 57),Z3918⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4021 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1182,Z2359,Z3384⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4129,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R u91 Z1590 91),(R u121 Z2525 121),Z3633⟩,⟨Z761,Z1846,Z2770,Z3816⟩,⟨(R Z966 u84 84),(R u121 Z2096 121),(R u124 (R u92 Z3098 92) 124),(R (R Z3940 u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4056,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u57 Z1245 57),(R u43 Z2383 43),Z3445⟩,⟨⟨Z602,Z4161,Z602,Z602⟩,(R u37 (R u1 Z1666 1) 37),(R Z2593 u122 122),Z3670⟩,⟨Z788,(R u101 Z1899 101),Z2796,Z3873⟩,⟨Z1028,(R Z2166 u122 122),(R (R Z3181 u30 30) u58 58),(R Z3960 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3985 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1106,(R u101 Z2304 101),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z335 7),Z4085,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1447,Z2445,Z3515⟩,⟨Z690,Z1754,(R (R Z2668 u56 56) u60 60),Z3746⟩,⟨Z864,Z1958,(R u120 Z2891 120),Z3901⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4005,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1141 7),Z2342,Z3328⟩,⟨⟨(R Z410 u10 10),Z4108,(R Z410 u10 10),(R Z410 u10 10)⟩,(R (R Z1547 u90 90) u96 96),(R Z2487 u128 128),Z3608⟩,⟨(R u7 Z723 7),Z1819,(R u37 Z2720 37),Z3780⟩,⟨Z909,(R u120 Z2051 120),(R u57 Z2925 57),Z3922⟩⟩,⟨⟨⟨Z156,(R Z4025 u90 90),Z156,Z156⟩,Z1193,Z2366,Z3390⟩,⟨⟨(R u43 Z497 43),Z4134,(R u43 Z497 43),(R u43 Z497 43)⟩,Z1595,Z2544,Z3645⟩,⟨Z769,Z1867,(R Z2777 u56 56),Z3823⟩,⟨Z977,Z2117,(R u57 Z3111 57),(R (R Z3945 u76 76) u96 96)⟩⟩,⟨⟨⟨Z288,Z4063,Z288,Z288⟩,(R u121 (R u91 Z1274 91) 121),Z2392,Z3456⟩,⟨(R Z621 u5 5),(R u101 (R u65 Z1692 65) 101),Z2614,Z3696⟩,⟨(R (R Z809 u76 76) u96 96),(R u37 Z1906 37),Z2804,Z3877⟩,⟨(R Z1044 u5 5),(R u43 Z2183 43),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z3965 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3989 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1114,(R u101 Z2317 101),Z3267⟩,⟨⟨(R u7 Z341 7),Z4091,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1472 u30 30),(R Z2458 u44 44),Z3530⟩,⟨Z701,Z1758,(R u120 Z2679 120),Z3757⟩,⟨Z873,(R u37 (R u7 Z1974 7) 37),(R (R u120 Z2906 120) u128 128),Z3907⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4010,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1148 7),Z2346,Z3337⟩,⟨⟨(R u65 Z422 65),Z4114,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1555,(R u57 Z2497 57),Z3613⟩,⟨(R u71 Z740 71),Z1831,(R u101 Z2736 101),Z3786⟩,⟨(R (R Z916 u84 84) u90 90),(R u120 Z2057 120),(R (R u57 Z2929 57) u58 58),Z3928⟩⟩,⟨⟨⟨Z161,(R Z4032 u90 90),Z161,Z161⟩,(R Z1205 u56 56),Z2370,Z3427⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4147,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,Z1615,(R Z2565 u58 58),Z3656⟩,⟨Z773,(R u37 (R Z1888 u5 5) 37),Z2784,Z3833⟩,⟨Z989,(R (R (R Z2141 u10 10) u44 44) u58 58),(R u57 Z3118 57),(R Z3949 u76 76)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4067 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u121 Z1280 121),Z2406,Z3477⟩,⟨Z635,Z1712,Z2619,Z3712⟩,⟨(R u1 Z817 1),(R u37 Z1911 37),(R Z2829 u56 56),Z3881⟩,⟨Z1058,(R (R u43 Z2193 43) u44 44),(R (R Z3210 u122 122) u128 128),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3994 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1125,Z2330,Z3317⟩,⟨⟨(R u71 Z362 71),Z4099,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1496 u125 125),Z2465,Z3563⟩,⟨Z705,Z1763,(R u124 (R u120 Z2690 120) 124),Z3761⟩,⟨Z878,(R u101 (R u71 Z2000 71) 101),(R (R u120 Z2910 120) u128 128),Z3913⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4016,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1167 71),Z2351,Z3373⟩,⟨⟨Z473,Z4121,Z473,Z473⟩,Z1563,Z2511,Z3618⟩,⟨(R u71 Z749 71),(R Z1842 u44 44),Z2753,Z3792⟩,⟨(R Z938 u27 27),(R u57 Z2070 57),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3936⟩⟩,⟨⟨⟨Z261,Z4052,Z261,Z261⟩,(R (R Z1229 u84 84) u96 96),Z2374,Z3436⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4153,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,(R (R Z1628 u28 28) u30 30),(R Z2588 u122 122),Z3663⟩,⟨Z777,(R u101 Z1892 101),(R u120 Z2792 120),Z3854⟩,⟨(R Z995 u28 28),Z2147,Z3161,(R Z3954 u76 76)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4072 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2424,Z3500⟩,⟨(R Z651 u69 69),Z1727,(R Z2642 u123 123),Z3718⟩,⟨(R u1 Z827 1),(R u101 Z1933 101),(R u120 Z2837 120),Z3885⟩,⟨Z1076,(R u124 Z2263 124),Z3221,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3981 u84 84) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1102 u30 30),(R u37 Z2281 37),Z3237⟩,⟨⟨(R u71 Z332 71),Z4079,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u92 (R u91 Z1372 91) 92),Z2437,Z3510⟩,⟨(R (R Z678 u10 10) u30 30),Z1735,Z2651,Z3733⟩,⟨(R u65 Z849 65),(R u101 Z1939 101),(R u120 Z2886 120),Z3898⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4002 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1135 7),Z2339,Z3324⟩,⟨⟨Z386,Z4104,Z386,Z386⟩,Z1535,(R Z2484 u128 128),Z3570⟩,⟨(R u7 Z716 7),Z1814,(R u37 Z2712 37),Z3775⟩,⟨Z884,(R Z2034 u56 56),(R u57 Z2922 57),Z3919⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4022 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1183,Z2361,Z3385⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4130,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,(R u91 Z1591 91),(R u121 Z2529 121),Z3635⟩,⟨Z764,Z1849,Z2771,Z3818⟩,⟨Z971,(R u121 Z2100 121),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R Z3941 u76 76)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4058,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u57 Z1253 57),Z2385,Z3446⟩,⟨⟨Z605,Z4167,Z605,Z605⟩,(R u37 (R u1 Z1672 1) 37),Z2594,Z3689⟩,⟨Z799,(R u101 Z1901 101),Z2797,Z3874⟩,⟨Z1032,(R Z2167 u122 122),(R (R Z3183 u30 30) u58 58),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3986 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1107,(R u101 Z2307 101),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z338 7),Z4086,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1469 u30 30),Z2449,Z3519⟩,⟨Z697,Z1755,(R u120 Z2674 120),Z3749⟩,⟨Z865,(R u37 (R u7 Z1962 7) 37),(R u120 Z2892 120),Z3902⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4006,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1143 7),Z2343,Z3331⟩,⟨⟨(R u65 Z415 65),Z4109,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1549 u90 90) u96 96),Z2488,Z3609⟩,⟨(R u7 Z725 7),Z1821,Z2722,Z3782⟩,⟨(R (R Z911 u84 84) u90 90),(R u120 Z2053 120),(R u57 Z2926 57),Z3925⟩⟩,⟨⟨⟨Z158,(R Z4027 u90 90),Z158,Z158⟩,Z1194,Z2367,Z3408⟩,⟨⟨(R u43 Z500 43),Z4135,(R u43 Z500 43),(R u43 Z500 43)⟩,(R u91 Z1597 91),Z2560,Z3652⟩,⟨Z770,Z1869,(R u120 Z2780 120),Z3824⟩,⟨Z982,Z2122,(R u57 Z3112 57),(R Z3946 u76 76)⟩⟩,⟨⟨⟨Z289,Z4064,Z289,Z289⟩,(R u121 (R u91 Z1276 91) 121),(R u43 Z2394 43),Z3458⟩,⟨(R Z625 u5 5),(R u101 (R u65 Z1698 65) 101),Z2615,Z3707⟩,⟨(R (R Z810 u76 76) u96 96),(R u37 Z1907 37),Z2806,Z3878⟩,⟨(R Z1046 u5 5),(R u43 Z2188 43),(R (R (R Z3206 u122 122) u125 125) u128 128),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3990 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1117,(R u101 Z2320 101),Z3268⟩,⟨⟨(R u7 Z342 7),Z4092,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1475,(R Z2460 u44 44),Z3531⟩,⟨Z702,Z1760,(R u124 Z2681 124),Z3758⟩,⟨Z875,(R u101 (R u71 Z1988 71) 101),(R (R u120 Z2907 120) u128 128),Z3908⟩⟩,⟨⟨⟨Z88,Z4011,Z88,Z88⟩,(R u7 Z1149 7),Z2347,Z3339⟩,⟨⟨(R u65 Z424 65),Z4115,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1556,(R u57 Z2499 57),Z3614⟩,⟨(R u71 Z742 71),Z1834,(R u101 Z2742 101),Z3787⟩,⟨Z917,Z2059,(R u121 Z2942 121),Z3929⟩⟩,⟨⟨⟨Z164,(R Z4033 u90 90),Z164,Z164⟩,(R Z1206 u56 56),Z2371,Z3432⟩,⟨⟨Z551,Z4148,Z551,Z551⟩,Z1616,(R Z2566 u58 58),Z3658⟩,⟨Z774,(R u101 Z1889 101),Z2788,Z3835⟩,⟨(R Z991 u28 28),(R (R (R Z2143 u10 10) u44 44) u58 58),(R u57 Z3123 57),(R Z3950 u76 76)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4068 u96 96),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R (R Z1309 u10 10) u28 28) u30 30),Z2411,Z3479⟩,⟨Z637,Z1723,Z2620,Z3713⟩,⟨(R u1 Z819 1),(R u37 Z1912 37),(R Z2830 u56 56),Z3882⟩,⟨(R Z1072 u69 69),(R (R u43 Z2194 43) u44 44),Z3211,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3997 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1126,Z2332,Z3318⟩,⟨⟨(R u71 Z365 71),Z4100,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1497 u125 125),Z2466,Z3564⟩,⟨(R u7 Z707 7),Z1765,Z2700,Z3762⟩,⟨Z879,Z2011,(R (R u120 Z2911 120) u128 128),Z3914⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4018 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1171 71),Z2353,Z3375⟩,⟨⟨Z484,Z4122,Z484,Z484⟩,Z1568,(R u121 Z2516 121),Z3619⟩,⟨(R u71 Z751 71),(R Z1843 u44 44),Z2758,Z3795⟩,⟨(R Z943 u27 27),(R u57 Z2074 57),(R u57 Z3010 57),Z3937⟩⟩,⟨⟨⟨Z262,Z4053,Z262,Z262⟩,Z1235,Z2375,Z3437⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4156,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R (R Z1629 u28 28) u30 30),(R Z2589 u122 122),Z3665⟩,⟨Z778,(R u101 Z1895 101),(R u120 Z2793 120),Z3861⟩,⟨(R Z996 u28 28),Z2154,Z3172,(R Z3955 u76 76)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4073 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R Z1313 u10 10) u30 30) u58 58),(R Z2430 u107 107),Z3501⟩,⟨Z652,Z1728,(R Z2644 u123 123),Z3719⟩,⟨(R u1 Z830 1),(R u101 Z1934 101),(R u120 Z2839 120),Z3886⟩,⟨Z1089,(R u124 Z2266 124),Z3231,Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3983 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1103,(R u37 Z2285 37),Z3257⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4080,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u92 (R u91 Z1375 91) 92),Z2438,Z3512⟩,⟨Z681,Z1737,Z2657,Z3743⟩,⟨(R u65 Z853 65),(R u101 Z1940 101),(R u120 Z2888 120),(R Z3899 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4003,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1137 7),Z2340,Z3325⟩,⟨⟨(R u1 Z398 1),Z4105,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1536,(R Z2485 u128 128),Z3589⟩,⟨(R u7 Z719 7),(R Z1817 u107 107),(R u37 Z2716 37),Z3776⟩,⟨Z887,(R Z2035 u56 56),(R u57 Z2923 57),Z3920⟩⟩,⟨⟨⟨Z141,(R Z4023 u90 90),Z141,Z141⟩,Z1184,Z2362,Z3386⟩,⟨⟨Z493,Z4131,Z493,Z493⟩,(R u91 Z1592 91),Z2537,Z3641⟩,⟨Z765,Z1855,Z2773,Z3820⟩,⟨Z973,(R u121 Z2109 121),(R u57 Z3106 57),(R (R Z3942 u76 76) u90 90)⟩⟩,⟨⟨⟨Z285,Z4059,Z285,Z285⟩,(R u57 Z1254 57),(R u43 Z2388 43),Z3449⟩,⟨Z609,(R u37 (R u1 Z1677 1) 37),Z2598,Z3690⟩,⟨(R (R Z805 u76 76) u96 96),(R u101 (R Z1904 u69 69) 101),Z2798,Z3875⟩,⟨Z1038,(R Z2168 u122 122),(R (R Z3184 u30 30) u58 58),(R Z3962 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3987 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1109,(R u101 Z2311 101),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u7 Z339 7),Z4089,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1470 u30 30),Z2451,Z3521⟩,⟨Z699,Z1756,(R u124 Z2675 124),Z3753⟩,⟨Z866,(R u37 (R u7 Z1971 7) 37),(R u120 Z2897 120),(R Z3903 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4007,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1145 7),Z2344,Z3333⟩,⟨⟨(R u65 Z418 65),Z4112,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1552 u90 90) u96 96),(R u57 Z2490 57),Z3610⟩,⟨Z728,Z1822,(R u101 Z2729 101),Z3783⟩,⟨(R (R Z912 u84 84) u90 90),(R u120 Z2054 120),(R u57 Z2927 57),Z3926⟩⟩,⟨⟨⟨Z159,(R Z4028 u90 90),Z159,Z159⟩,Z1196,Z2368,Z3424⟩,⟨⟨(R Z514 u27 27),Z4138,(R Z514 u27 27),(R Z514 u27 27)⟩,(R u91 Z1598 91),(R Z2562 u58 58),Z3653⟩,⟨Z771,Z1870,(R u120 Z2781 120),Z3825⟩,⟨Z983,(R (R Z2138 u44 44) u58 58),(R u57 Z3116 57),(R Z3947 u76 76)⟩⟩,⟨⟨⟨Z290,(R Z4065 u96 96),Z290,Z290⟩,(R u121 (R u91 Z1277 91) 121),(R u43 Z2395 43),Z3463⟩,⟨Z628,(R u101 (R u65 Z1703 65) 101),Z2616,Z3708⟩,⟨Z811,(R u37 Z1908 37),Z2817,Z3879⟩,⟨Z1051,(R (R u43 Z2191 43) u44 44),(R (R (R Z3207 u122 122) u125 125) u128 128),Z3967⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3992 u84 84),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1123,(R Z2325 u125 125),Z3274⟩,⟨⟨(R u7 Z343 7),Z4093,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1478,(R Z2461 u44 44),Z3550⟩,⟨Z703,Z1761,(R u124 (R u120 Z2684 120) 124),Z3759⟩,⟨Z876,(R u101 (R u71 Z1997 71) 101),(R u120 Z2908 120),(R Z3909 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4012,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1163 71),Z2348,Z3351⟩,⟨⟨(R u65 Z431 65),Z4118,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1557,(R u57 Z2503 57),Z3615⟩,⟨(R u71 Z745 71),(R Z1839 u44 44),(R u101 Z2745 101),Z3789⟩,⟨Z921,Z2064,(R u121 Z2943 121),Z3930⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4050 u96 96),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R u120 Z1212 120),Z2372,Z3433⟩,⟨⟨(R (R Z567 u10 10) u28 28),Z4151,(R (R Z567 u10 10) u28 28),(R (R Z567 u10 10) u28 28)⟩,Z1626,(R Z2567 u58 58),Z3660⟩,⟨Z775,(R u101 Z1890 101),(R u120 Z2790 120),Z3837⟩,⟨(R Z992 u28 28),Z2144,(R u57 Z3124 57),(R Z3951 u76 76)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4069 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2412,Z3483⟩,⟨Z638,Z1724,Z2633,Z3715⟩,⟨(R u1 Z823 1),(R u37 Z1913 37),(R u120 Z2833 120),Z3883⟩,⟨(R Z1073 u69 69),(R (R u43 Z2195 43) u44 44),Z3215,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3998 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1128,Z2333,Z3319⟩,⟨⟨(R u71 Z366 71),Z4101,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1498 u125 125),Z2468,Z3566⟩,⟨(R u7 Z710 7),(R u43 Z1773 43),(R u37 Z2703 37),Z3763⟩,⟨Z880,Z2022,(R u57 Z2919 57),Z3915⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4019 u90 90) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1172 71),Z2356,Z3380⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4123,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,Z1569,(R u121 Z2519 121),Z3620⟩,⟨Z754,(R Z1844 u44 44),Z2760,Z3801⟩,⟨(R u91 Z958 91),(R u57 (R u43 Z2076 43) 57),(R u57 (R u43 Z3011 43) 57),Z3938⟩⟩,⟨⟨⟨Z264,Z4054,Z264,Z264⟩,(R u57 Z1242 57),Z2377,Z3439⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z4157,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,(R Z1631 u28 28),(R Z2591 u122 122),Z3666⟩,⟨Z780,(R u101 Z1896 101),(R u120 Z2794 120),Z3866⟩,⟨Z1023,Z2158,(R Z3179 u58 58),(R Z3958 u76 76)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4074 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R Z2433 u107 107),Z3505⟩,⟨(R (R Z673 u10 10) u30 30),Z1729,(R Z2645 u123 123),Z3721⟩,⟨Z833,(R u101 Z1936 101),(R u120 Z2841 120),(R Z3895 u76 76)⟩,⟨(R Z1097 u30 30),(R (R Z2271 u76 76) u107 107),Z3232,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3984 u84 84) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1104,Z2299,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z334,Z4082,Z334,Z334⟩,(R (R u91 Z1393 91) u123 123),Z2443,Z3514⟩,⟨Z682,Z1750,Z2663,Z3745⟩,⟨(R u65 Z856 65),Z1957,(R u120 Z2889 120),(R Z3900 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4004,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1139 7),Z2341,Z3327⟩,⟨⟨(R u1 Z405 1),Z4107,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1546,(R Z2486 u128 128),Z3596⟩,⟨(R u7 Z722 7),Z1818,(R u37 Z2719 37),Z3778⟩,⟨Z897,(R u120 Z2049 120),(R u57 Z2924 57),Z3921⟩⟩,⟨⟨⟨Z155,(R Z4024 u90 90),Z155,Z155⟩,Z1187,Z2365,Z3388⟩,⟨⟨Z494,Z4133,Z494,Z494⟩,Z1594,Z2541,Z3642⟩,⟨Z768,Z1865,(R Z2776 u56 56),Z3821⟩,⟨Z976,(R Z2112 u107 107),(R u57 Z3110 57),(R Z3944 u76 76)⟩⟩,⟨⟨⟨Z287,Z4060,Z287,Z287⟩,(R Z1256 u27 27),(R u43 Z2389 43),Z3452⟩,⟨Z611,(R u37 (R u1 Z1678 1) 37),Z2604,Z3691⟩,⟨(R (R Z807 u76 76) u96 96),Z1905,Z2799,Z3876⟩,⟨Z1041,(R Z2169 u122 122),Z3204,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3988 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1113,(R u101 Z2313 101),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z340 7),Z4090,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1471 u30 30),(R Z2456 u44 44),Z3528⟩,⟨Z700,Z1757,(R u124 (R u120 Z2678 120) 124),Z3756⟩,⟨Z868,(R u37 (R u7 Z1973 7) 37),(R u120 Z2904 120),(R Z3904 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4008,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1146 7),Z2345,Z3335⟩,⟨⟨(R u65 Z421 65),Z4113,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1553,(R u57 Z2493 57),Z3611⟩,⟨(R u71 Z736 71),Z1825,(R u101 Z2732 101),Z3784⟩,⟨(R (R Z914 u84 84) u90 90),(R u120 Z2056 120),(R u57 Z2928 57),Z3927⟩⟩,⟨⟨⟨Z160,(R Z4029 u90 90),Z160,Z160⟩,Z1199,Z2369,Z3425⟩,⟨⟨(R u91 Z531 91),Z4139,(R u91 Z531 91),(R u91 Z531 91)⟩,Z1614,(R Z2563 u58 58),Z3654⟩,⟨Z772,(R u37 Z1883 37),(R u120 Z2783 120),Z3830⟩,⟨Z986,(R (R (R Z2140 u10 10) u44 44) u58 58),(R u57 Z3117 57),(R Z3948 u76 76)⟩⟩,⟨⟨⟨Z293,(R Z4066 u96 96),Z293,Z293⟩,(R u121 Z1279 121),(R u43 Z2401 43),Z3469⟩,⟨Z631,(R u101 (R u65 Z1704 65) 101),Z2618,Z3710⟩,⟨(R u1 Z814 1),(R u37 Z1910 37),Z2824,Z3880⟩,⟨Z1054,(R (R u43 Z2192 43) u44 44),(R (R Z3209 u122 122) u125 125),Z3968⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3993 u84 84),Z35,Z35⟩,Z1124,Z2329,Z3280⟩,⟨⟨(R u7 Z344 7),Z4094,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1495 u125 125),Z2462,Z3555⟩,⟨Z704,Z1762,(R u124 Z2687 124),Z3760⟩,⟨Z877,(R u101 (R u71 Z1999 71) 101),(R (R u120 Z2909 120) u128 128),(R Z3910 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4015,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1165 71),Z2349,Z3372⟩,⟨⟨Z436,Z4120,Z436,Z436⟩,Z1562,(R u57 Z2506 57),Z3616⟩,⟨(R u71 Z746 71),(R Z1840 u44 44),(R Z2748 u125 125),Z3791⟩,⟨Z924,(R u57 (R u43 Z2067 43) 57),(R u121 Z2944 121),Z3935⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4051,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,(R u120 Z1224 120),Z2373,Z3434⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4152,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,(R (R Z1627 u28 28) u30 30),Z2573,Z3661⟩,⟨Z776,(R u101 Z1891 101),(R u120 Z2791 120),Z3841⟩,⟨(R Z994 u28 28),Z2145,Z3158,(R Z3953 u76 76)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4070 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z2418,Z3488⟩,⟨(R Z647 u69 69),Z1726,(R Z2641 u123 123),Z3716⟩,⟨(R u1 Z825 1),(R u101 Z1932 101),(R u120 Z2834 120),Z3884⟩,⟨(R Z1075 u69 69),(R u124 Z2261 124),Z3218,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z3999 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1129,Z2335,Z3321⟩,⟨⟨(R u71 Z369 71),Z4102,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1499 u125 125),Z2472,Z3568⟩,⟨(R u7 Z713 7),Z1788,(R u37 Z2706 37),Z3764⟩,⟨Z881,Z2024,(R u57 Z2920 57),Z3916⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4020 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1174 71),Z2358,Z3382⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4128,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R Z1579 u27 27),(R u121 Z2523 121),Z3632⟩,⟨Z758,Z1845,Z2762,Z3808⟩,⟨(R u91 Z961 91),(R u57 (R u43 Z2080 43) 57),(R u57 (R u43 Z3013 43) 57),(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z267,Z4055,Z267,Z267⟩,(R u57 Z1244 57),Z2382,Z3443⟩,⟨⟨Z599,Z4160,Z599,Z599⟩,(R (R Z1632 u28 28) u30 30),(R Z2592 u122 122),Z3668⟩,⟨Z782,(R u101 Z1898 101),(R u120 Z2795 120),Z3868⟩,⟨Z1025,(R Z2164 u122 122),(R (R Z3180 u30 30) u58 58),(R Z3959 u76 76)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4077 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u92 (R u91 Z1368 91) 92),(R Z2434 u107 107),Z3508⟩,⟨(R (R Z675 u10 10) u30 30),Z1732,Z2647,Z3722⟩,⟨(R u65 Z845 65),(R u101 Z1937 101),Z2850,(R Z3896 u76 76)⟩,⟨(R Z1098 u30 30),Z2276,Z3233,Z3979⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724140 ok1724140)
