import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 15436734566) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 128654538801323) (lf 5973401685) (lf 3293455)) (node (lf 5704491029) (lf 4094107685) (lf 6510338079) (lf 3490121)) (node (lf 88521223397517) (lf 1564735) (lf 9076870068535266394310) (lf 3187075)) (node (lf 55528088969251) (lf 12249052440094493409292) (lf 2023635) (lf 13892911144))) (node (node (node (lf 1122313) (lf 16644866148) (lf 1122313) (lf 1122313)) (lf 8707709976289488437388) (lf 123709622493337) (lf 3522847)) (node (lf 84023517546408279781031942) (lf 93696104703966975552176150) (lf 12986944728738600517712) (lf 3539285)) (node (lf 6375596059) (lf 12953575601) (lf 860201) (lf 10200743943)) (node (lf 56628003282983) (lf 1712209) (lf 16712130791) (lf 126455380754476))) (node (node (lf 139271) (lf 16040452267) (lf 14698569883) (lf 3326251)) (node (lf 84628054144109948558278664) (lf 3825541145) (lf 6778806307) (lf 3490145)) (node (lf 53328528793625) (lf 125908377247941) (lf 130307900350637) (lf 94568200896536)) (node (lf 22542605918217) (lf 14430150867) (lf 25502122044) (lf 13893058618))) (node (node (lf 5436219409) (lf 97318390276241) (lf 123709890978005) (lf 3522871)) (node (lf 32437673631771) (lf 9224227823600260169882) (lf 130307766132933) (lf 3359083)) (node (lf 106113677893777) (lf 12101532535098593296392) (lf 7449944113) (lf 102265050841116)) (node (lf 1044928033423917192) (lf 990909030104334484) (lf 3252619) (lf 1695811)))) (node (node (node (node (lf 1613961) (lf 123159530176596) (lf 1613961) (lf 1613961)) (lf 11068316686594672508964) (lf 5973401625) (lf 3211543)) (node (lf 14295441557) (lf 1387141674337452068) (lf 123710025195735) (lf 3244363)) (node (lf 8117288054694580748428) (lf 4228309039) (lf 9076870068535266164902) (lf 3416479)) (node (lf 55528357437477) (lf 15906480325) (lf 2056371) (lf 125355600674856))) (node (node (lf 2751668233) (lf 7449485359) (lf 1008925627905638552) (lf 3178789)) (node (lf 118209782210711) (lf 100617327796375) (lf 12986944727638820388896) (lf 3473751)) (node (lf 86441664369572614550798358) (lf 12953460897) (lf 136904835899561) (lf 12214255623)) (node (lf 88858040197222780681601030) (lf 6510223377) (lf 16577781943) (lf 12214362166))) (node (node (lf 1433745) (lf 8781505959783715651750) (lf 53332555817045) (lf 3178801)) (node (lf 84628054252200188107194376) (lf 11584834534455804051482) (lf 15504023779) (lf 3375461)) (node (lf 10625473221738958618640) (lf 1630279) (lf 130307833036972) (lf 10201096216)) (node (lf 89464347826477860678582308) (lf 46734814781461) (lf 7449862207) (lf 125356808634426))) (node (node (lf 1543675923) (lf 1466419) (lf 123709890928797) (lf 3244351)) (node (lf 10404369013426501156891) (lf 499771) (lf 1044961022799544484) (lf 3408241)) (node (lf 123705863905425) (lf 1695949) (lf 202317522141232) (lf 116558702215196)) (node (lf 32438613270563) (lf 103367511432038939215151126) (lf 3326211) (lf 15301640259)))) (node (node (node (node (lf 1351829) (lf 123159664394326) (lf 1351829) (lf 1351829)) (lf 130304007577771) (lf 6510288921) (lf 3424537)) (node (lf 30238247673875) (lf 1387141674337337364) (lf 1843297) (lf 3490125)) (node (lf 8117414157133615890572) (lf 106115691405487) (lf 7047274597) (lf 3539325)) (node (lf 11611218085) (lf 663631) (lf 1126035161941164210) (lf 102266124582956))) (node (node (lf 92919001391241) (lf 4228243495) (lf 6376087635) (lf 3375401)) (node (lf 1253401) (lf 1107989974220161190) (lf 123709890961617) (lf 3490139)) (node (lf 10671579287) (lf 680003) (lf 1925227) (lf 14227767303)) (node (lf 127005338443943) (lf 123159329751244) (lf 16712016089) (lf 117659958689846))) (node (node (lf 113261375897744) (lf 3288703017) (lf 53332555767885) (lf 3473717)) (node (lf 119307817394327) (lf 105015911211163) (lf 55531981545509) (lf 3506533)) (node (lf 106113677910173) (lf 15436726471) (lf 909419) (lf 117657945423896)) (node (lf 89464347826477860678565896) (lf 12544200349672429731860) (lf 210014103650366) (lf 1572943))) (node (node (lf 1220629) (lf 417811) (lf 1008927827197329564) (lf 3227973)) (node (lf 120409073885339) (lf 4094009373) (lf 61029808365639) (lf 3506545)) (node (lf 2617548835) (lf 1925327) (lf 974931) (lf 126454307012636)) (node (lf 10994736874783114616866) (lf 9076798002144061571270) (lf 3514795) (lf 14228774996)))) (node (node (node (node (lf 73735) (lf 125359358771296) (lf 73735) (lf 73735)) (lf 8707709976289488486564) (lf 136904298930391) (lf 3162395)) (node (lf 47832447000599) (lf 34638307581975) (lf 53332690018385) (lf 3391829)) (node (lf 4228128799) (lf 105015911309487) (lf 7047274537) (lf 3441023)) (node (lf 1368103) (lf 1712335) (lf 974903) (lf 116559775957036))) (node (node (lf 11611021453) (lf 12819243183) (lf 14832853203) (lf 3506473)) (node (lf 31338296188949) (lf 9076653868811560468630) (lf 8302034753247350751392) (lf 3375457)) (node (lf 14966841503) (lf 6778626117) (lf 15906726059) (lf 15435874311)) (node (lf 126455515512999) (lf 5704933395) (lf 3113052) (lf 16644489270))) (node (node (lf 3288473609) (lf 97318524526761) (lf 6510321693) (lf 3408183)) (node (lf 972861642219094152) (lf 9224227824150620029098) (lf 13134550210374361710628) (lf 3424615)) (node (lf 123708011454623) (lf 12101532535098593296452) (lf 7449960551) (lf 16644243480)) (node (lf 128104984289447) (lf 117112149942421) (lf 3162371) (lf 15033958496))) (node (node (lf 5704425491) (lf 3959840803) (lf 53332690034775) (lf 3375433)) (node (lf 85837127663781805736280084) (lf 106115557187741) (lf 108203214755541699262988326) (lf 3424627)) (node (lf 87650737709102135901454371) (lf 5436448837) (lf 679987) (lf 102265856147496)) (node (lf 129204361732267) (lf 9076798002144061472918) (lf 3162383) (lf 15034081376))))) (node (node (node (node (node (lf 1155209) (lf 2031695) (lf 1155209) (lf 1155209)) (lf 128655344107691) (lf 48934106603545) (lf 3326223)) (node (lf 10182981046451145187346) (lf 4094107669) (lf 6376087639) (lf 3539273)) (node (lf 121506840682651) (lf 4228341815) (lf 9076870068535266394278) (lf 3219847)) (node (lf 3020202019) (lf 14832771277) (lf 2023603) (lf 116559507521576))) (node (node (node (lf 22541666230281) (lf 16644882534) (lf 22541666230281) (lf 22541666230281)) (lf 1433647) (lf 136903762026649) (lf 3178785)) (node (lf 100615985504407) (lf 93696104730988573316399126) (lf 12986944728738600517664) (lf 3359063)) (node (lf 4228112407) (lf 12953575585) (lf 136904835916005) (lf 10469212167)) (node (lf 56628540153895) (lf 663629) (lf 16712130775) (lf 16644407340))) (node (node (lf 385031) (lf 12819226791) (lf 16846119067) (lf 3440941)) (node (lf 84628054252200188107210772) (lf 1405154423445192728) (lf 7181492323) (lf 3514795)) (node (lf 53328528777241) (lf 14295867589) (lf 130307497500845) (lf 100065759117336)) (node (lf 31339370061863) (lf 14698586323) (lf 25502122044) (lf 116560715481146))) (node (node (lf 9731940489) (lf 106114751766673) (lf 123709890977949) (lf 3211577)) (node (lf 32437539397651) (lf 1548349) (lf 1062977070778040516) (lf 3457387)) (node (lf 123705863938193) (lf 12101532535098593280008) (lf 7449747505) (lf 12886179868)) (node (lf 1044931881915957384) (lf 990910679573102740) (lf 3260675) (lf 14227767363)))) (node (node (node (node (lf 1220749) (lf 125358553464916) (lf 1220749) (lf 1220749)) (lf 11068316686594672459788) (lf 6510288981) (lf 3277079)) (node (lf 14295474325) (lf 1387141674337452052) (lf 1008928926708973774) (lf 3260747)) (node (lf 8117414157133615939732) (lf 4228309023) (lf 9076870067985174806694) (lf 3441021)) (node (lf 6778331173) (lf 15906611405) (lf 1859795) (lf 126455112319016))) (node (node (lf 10268844169) (lf 3154468903) (lf 1794139) (lf 3211559)) (node (lf 100066162573463) (lf 105015642742935) (lf 15101321437) (lf 3490135)) (node (lf 10805829787) (lf 869299194305052832) (lf 136355080093924) (lf 12482723847)) (node (lf 88859811084653856798556166) (lf 663569) (lf 16577650871) (lf 12214460470))) (node (node (lf 1433759) (lf 1450033) (lf 6510321755) (lf 3375413)) (node (lf 88520954929301) (lf 11584825526706189451290) (lf 15772459235) (lf 3391845)) (node (lf 10625756950164884652048) (lf 6912925767) (lf 130307430383788) (lf 10201194520)) (node (lf 89464347790445215167578120) (lf 51133264076869) (lf 210014640652382) (lf 126456320278586))) (node (node (lf 1812111379) (lf 450611) (lf 123709890863261) (lf 3277119)) (node (lf 10404369013426501148690) (lf 33539064438813) (lf 1062975421309026468) (lf 3441009)) (node (lf 123708011454617) (lf 1794253) (lf 1657385142991847472) (lf 117658213859356)) (node (lf 58827831877675) (lf 103367511405016791359471638) (lf 3350935) (lf 15435874371)))) (node (node (node (node (lf 1613973) (lf 125358687682646) (lf 1613973) (lf 1613973)) (lf 130304812884139) (lf 123709622509781) (lf 3473689)) (node (lf 47830433718291) (lf 1499191) (lf 53332690051161) (lf 3227987)) (node (lf 1302559) (lf 106115691405471) (lf 57731273498665) (lf 3359103)) (node (lf 125905692598437) (lf 647239) (lf 2023543) (lf 12886310956))) (node (node (lf 1155085) (lf 7449468967) (lf 6376087579) (lf 3408169)) (node (lf 18143619768341) (lf 1107989974220161174) (lf 15101305049) (lf 3277151)) (node (lf 12819095707) (lf 811075) (lf 7449960491) (lf 14362001415)) (node (lf 127005875314855) (lf 1728595) (lf 136905708339416) (lf 123157516910646))) (node (node (lf 1187857) (lf 3288702993) (lf 6510321749) (lf 3506485)) (node (lf 119307280507017) (lf 138001528610987) (lf 57731139018789) (lf 3539301)) (node (lf 123705863954589) (lf 5436399685) (lf 909415) (lf 123155503644696)) (node (lf 97318121824421) (lf 12544182333624451366932) (lf 16711950529) (lf 1695936))) (node (node (lf 1677893651) (lf 3959873587) (lf 1008927827197264028) (lf 3211591)) (node (lf 119857371906203) (lf 499757) (lf 61029808136231) (lf 3539313)) (node (lf 2885984291) (lf 1925339) (lf 974899) (lf 16644276252)) (node (lf 10994736881380318609451) (lf 8191327264458147414166) (lf 3547567) (lf 14362001487)))) (node (node (node (node (lf 188423) (lf 126458870415456) (lf 188423) (lf 188423)) (lf 8707655931444491223180) (lf 123709622509721) (lf 3244315)) (node (lf 47832446984211) (lf 65425170161703) (lf 53332689952801) (lf 3424597)) (node (lf 6375612447) (lf 105015911309471) (lf 860261) (lf 3473791)) (node (lf 30239321546787) (lf 1695943) (lf 7986798679) (lf 117659287601196))) (node (node (lf 95118293082253) (lf 16040468655) (lf 14832853147) (lf 3522857)) (node (lf 31337759285257) (lf 3825655849) (lf 1859683) (lf 3408225)) (node (lf 8191210140627843104918) (lf 6778691653) (lf 16040943843) (lf 2031623)) (node (lf 126456052433063) (lf 6107619411) (lf 3113020) (lf 12886425658))) (node (node (lf 5435957257) (lf 106114751783085) (lf 6241820749) (lf 3424567)) (node (lf 972865490711134344) (lf 9224227824150620029082) (lf 1603336999258325028) (lf 3457383)) (node (lf 88521223381137) (lf 12101460473105837752328) (lf 131407411994799) (lf 92369446043676)) (node (lf 128104447385737) (lf 990910679573217476) (lf 3187075) (lf 15302393956))) (node (node (lf 1946361877) (lf 12550856883) (lf 6510338139) (lf 3408201)) (node (lf 85837127663780156267462668) (lf 103916399599773) (lf 108203214782563847118569510) (lf 3506547)) (node (lf 1351717) (lf 6241755205) (lf 1666396739890462770) (lf 12886278184)) (node (lf 129205167038635) (lf 9076798001593970114710) (lf 3211535) (lf 15301640271))))) (node (node (node (node (node (lf 1220745) (lf 2031823) (lf 1220745) (lf 1220745)) (lf 128655344124075) (lf 6510288983) (lf 3358995)) (node (lf 10537345173) (lf 3825508373) (lf 6376054815) (lf 3162443)) (node (lf 121506840682637) (lf 4228341807) (lf 8781695141208057757862) (lf 3375485)) (node (lf 6778298403) (lf 15906513101) (lf 2056419) (lf 117659019165736))) (node (node (lf 1677860873) (lf 3288719399) (lf 136904298930329) (lf 3277089)) (node (lf 118208171548823) (lf 105015642841255) (lf 12986944728738600452128) (lf 3408215)) (node (lf 6375596055) (lf 12953559217) (lf 128108608659625) (lf 11274616839)) (node (lf 56628540137507) (lf 6510223437) (lf 16712130743) (lf 102266795671606))) (node (node (lf 9961593105864873607174) (lf 16040452263) (lf 9224371956933029675162) (lf 3457325)) (node (lf 84628054252196339615170568) (lf 1531963) (lf 6913024035) (lf 3539297)) (node (lf 53328528777233) (lf 15369609413) (lf 130307833233612) (lf 102264782405656)) (node (lf 26940786647049) (lf 14698602707) (lf 7986864223) (lf 117660227125306))) (node (node (lf 11879587985) (lf 106114751733905) (lf 121510733455517) (lf 3359035)) (node (lf 50031738724379) (lf 4094124077) (lf 1062977070778040484) (lf 3285391)) (node (lf 123708011454621) (lf 745549) (lf 202317522337872) (lf 10469531676)) (node (lf 1044931881915941000) (lf 1761367) (lf 3285391) (lf 14362001475)))) (node (node (node (node (lf 1351821) (lf 126458065109076) (lf 1351821) (lf 1351821)) (lf 97318390292645) (lf 53332287332377) (lf 3375385)) (node (lf 116558702772373) (lf 1387139474911428628) (lf 1008928926708908190) (lf 3293515)) (node (lf 8117414157133615939724) (lf 11732412989545260630046) (lf 1908841) (lf 3473789)) (node (lf 6778363941) (lf 14832738445) (lf 1859763) (lf 16644374568))) (node (node (lf 11342585993) (lf 4228243499) (lf 6376104027) (lf 3309863)) (node (lf 117658348617879) (lf 135802505322663) (lf 15101321433) (lf 3539287)) (node (lf 10805829783) (lf 565315) (lf 128108541542568) (lf 1572871)) (node (lf 88859811120685952352403462) (lf 6510223377) (lf 16712130793) (lf 13893025846))) (node (node (lf 1695903) (lf 3288719405) (lf 6241869909) (lf 3391797)) (node (lf 119307280507029) (lf 105015911276715) (lf 15772475619) (lf 3424613)) (node (lf 10625756950164884619280) (lf 98531217821735768159698950) (lf 1957999) (lf 13892780056)) (node (lf 89464347826474012186542088) (lf 51132995510293) (lf 210014640652350) (lf 16644522042))) (node (node (lf 1812127763) (lf 483379) (lf 121510330736797) (lf 3350935)) (node (lf 102815008792731) (lf 4094124077) (lf 1062977070777794724) (lf 3457393)) (node (lf 123708011454609) (lf 1925325) (lf 202317119488048) (lf 123155772080156)) (node (lf 32438747488291) (lf 103367511432038939215052822) (lf 3449251) (lf 2031683)))) (node (node (node (node (lf 1613989) (lf 126458199326806) (lf 1613989) (lf 1613989)) (lf 130303739125901) (lf 136903762043093) (lf 3490073)) (node (lf 30238650343447) (lf 34638441930791) (lf 53332690051153) (lf 3277139)) (node (lf 2214846491) (lf 106115691372719) (lf 860263) (lf 3383707)) (node (lf 15369314469) (lf 778319) (lf 974951) (lf 11543273516))) (node (node (lf 42334217805837) (lf 7449600047) (lf 12765570287955625000986) (lf 3424553)) (node (lf 13745439023113) (lf 1107986125593821334) (lf 15101305041) (lf 3318163)) (node (lf 12819095703) (lf 1613893) (lf 1630363545429098538) (lf 15033171975)) (node (lf 127005875364007) (lf 5839167571) (lf 16846250171) (lf 125356540198966))) (node (node (lf 5435957261) (lf 3288670225) (lf 53332555767837) (lf 3522869)) (node (lf 720660063086346376) (lf 138001260044443) (lf 1603338648727339076) (lf 3359079)) (node (lf 106113677910169) (lf 5973352519) (lf 7449927727) (lf 125354526933016)) (node (lf 92919941079177) (lf 12544200348022960848916) (lf 2031840) (lf 14228652116))) (node (node (lf 46730922074131) (lf 3691405347) (lf 1008927826794610844) (lf 3227975)) (node (lf 119859250970779) (lf 499741) (lf 108203214782563847118798918) (lf 3359091)) (node (lf 2886000675) (lf 128657491869900) (lf 811091) (lf 94569274638376)) (node (lf 10994736881380318601250) (lf 9076798002144061571222) (lf 3178765) (lf 14362992726)))) (node (node (node (node (lf 319495) (lf 16644833376) (lf 319495) (lf 319495)) (lf 8707709976289488486540) (lf 136903762043033) (lf 3277083)) (node (lf 47832447049751) (lf 93696104730989123407855654) (lf 53332555800657) (lf 3473749)) (node (lf 2080595991) (lf 864796144299262110) (lf 7047258153) (lf 3506559)) (node (lf 56627600613411) (lf 1827023) (lf 7986798647) (lf 123156845821996))) (node (node (lf 11611119757) (lf 11745452199) (lf 14967070931) (lf 3244331)) (node (lf 48929945329673) (lf 3825655833) (lf 6913040483) (lf 3440993)) (node (lf 1318945) (lf 55531042086981) (lf 16040943787) (lf 85772107743256)) (node (lf 1384489) (lf 5839151123) (lf 25502122044) (lf 12482797626))) (node (node (lf 3288604689) (lf 106114751783081) (lf 6241820701) (lf 3473719)) (node (lf 972865490711117960) (lf 9224227824150619963546) (lf 1603338648727093284) (lf 3506535)) (node (lf 106113677893785) (lf 12101532530699875680264) (lf 131407344877774) (lf 94568469331996)) (node (lf 792726454291169416) (lf 990910679573217428) (lf 3195139) (lf 15436611686))) (node (node (lf 46731190542357) (lf 3825623061) (lf 6510338135) (lf 3424585)) (node (lf 85837127663781805736230924) (lf 106115557073053) (lf 131407277777095) (lf 3252619)) (node (lf 24741763391523) (lf 5167947789) (lf 2056439) (lf 11274838056)) (node (lf 129205167055019) (lf 1777753) (lf 3244303) (lf 15302516836))))) (node (node (node (node (node (lf 1351817) (lf 117661971955796) (lf 1351817) (lf 1351817)) (lf 1417261) (lf 53332287348761) (lf 3178773)) (node (lf 117108525703317) (lf 4093943829) (lf 105784551419033653416149022) (lf 3195211)) (node (lf 6936696433977169445004) (lf 4228341791) (lf 9076843046387410583718) (lf 3391869)) (node (lf 3020234789) (lf 14832738501) (lf 2056403) (lf 123156577386536))) (node (node (lf 2751602697) (lf 4228259887) (lf 1117015867454570708) (lf 3359011)) (node (lf 118209782161559) (lf 105015642841239) (lf 12986944728738332016672) (lf 3424599)) (node (lf 6375858207) (lf 12953559201) (lf 136904835915945) (lf 11543085063)) (node (lf 56628540203047) (lf 794705) (lf 16577781975) (lf 12886392886))) (node (node (lf 1302673) (lf 16040583343) (lf 1810525) (lf 3522861)) (node (lf 84628054252200188107210760) (lf 11584834534455804051498) (lf 106993846205060452603936802) (lf 3342691)) (node (lf 53328528744465) (lf 15369674949) (lf 130307833233580) (lf 12886147096)) (node (lf 31339370061833) (lf 1744981) (lf 7986864191) (lf 123157785346106))) (node (node (lf 7674638256168252833928) (lf 864788446912544912) (lf 123709890928845) (lf 3522875)) (node (lf 10404368998033204142098) (lf 4094124061) (lf 8707908163813707907236) (lf 3375473)) (node (lf 106113677861009) (lf 12175328519692063703106) (lf 202317522337840) (lf 13892812828)) (node (lf 32438747504683) (lf 103367511432038939215151174) (lf 3293443) (lf 15033172035)))) (node (node (node (node (lf 1613965) (lf 16644735060) (lf 1613965) (lf 1613965)) (lf 97318390292621) (lf 5973385241) (lf 3408153)) (node (lf 1237015) (lf 1387141673934684180) (lf 1008928926440472734) (lf 3342667)) (node (lf 8117414155484147122316) (lf 106115691405495) (lf 7047274597) (lf 3506557)) (node (lf 10773348923201055662114) (lf 1695823) (lf 1728691) (lf 100067101294636))) (node (node (lf 11342651529) (lf 7449468971) (lf 6241869851) (lf 3326247)) (node (lf 117659959279767) (lf 855784546461073558) (lf 15101321377) (lf 3359067)) (node (lf 12819112095) (lf 581699) (lf 136355080077480) (lf 1695751)) (node (lf 100617059377319) (lf 123709085556881) (lf 16712130777) (lf 116560447045686))) (node (node (lf 1695919) (lf 3288719401) (lf 6241869853) (lf 3424565)) (node (lf 88520954929289) (lf 105015911276699) (lf 1876069) (lf 3457381)) (node (lf 88521357631641) (lf 14362984647) (lf 7449960551) (lf 116558433779736)) (node (lf 89464347826477860678582280) (lf 12544200349672429731908) (lf 210014640521278) (lf 1572931))) (node (node (lf 82814444134824463330082835) (lf 417827) (lf 1008927827197329612) (lf 3547567)) (node (lf 120407194837147) (lf 4094124061) (lf 1892455) (lf 3482023)) (node (lf 8264866511433774596240) (lf 1794255) (lf 974947) (lf 125354795368476)) (node (lf 10994520702001000833058) (lf 119311441649815) (lf 3482023) (lf 14227767375)))) (node (node (node (node (lf 882795696851353736) (lf 16644751446) (lf 882795696851353736) (lf 882795696851353736)) (lf 6936768500368374268044) (lf 119311441764505) (lf 3522841)) (node (lf 47830836387863) (lf 34638441930775) (lf 53332690051105) (lf 3375445)) (node (lf 2214846487) (lf 106115691372703) (lf 7047274537) (lf 3408255)) (node (lf 15369347237) (lf 909391) (lf 974935) (lf 13892943916))) (node (node (lf 1207006483456327693) (lf 11879702695) (lf 14967087323) (lf 3457321)) (node (lf 18143619751945) (lf 1107989974220062870) (lf 15101272273) (lf 3342687)) (node (lf 14966579351) (lf 5704884293) (lf 16040960235) (lf 15301640199)) (node (lf 100067236446375) (lf 6107603027) (lf 16846119099) (lf 126456051843126))) (node (node (lf 2214731785) (lf 11215841098488869093392) (lf 6510321741) (lf 3359031)) (node (lf 972865490711134356) (lf 7010609527555859234970) (lf 1603338648727339044) (lf 3408231)) (node (lf 123705863954585) (lf 5436383241) (lf 909359) (lf 126454038577176)) (node (lf 97318121824393) (lf 12544200349672429617172) (lf 1835200) (lf 14362869846))) (node (node (lf 1946329107) (lf 3691405331) (lf 1826911) (lf 3342663)) (node (lf 1286173) (lf 106115557187757) (lf 108203214782563847118798886) (lf 3391859)) (node (lf 6644129827) (lf 1679437) (lf 811059) (lf 100066832859176)) (node (lf 102816082665643) (lf 9076770979996205891734) (lf 3293453) (lf 15033172047)))) (node (node (node (node (lf 581639) (lf 126459138850916) (lf 581639) (lf 581639)) (lf 8707709974640019669132) (lf 136904298930389) (lf 3522845)) (node (lf 84023517438318590189256710) (lf 93696104730989123407855638) (lf 53332555735073) (lf 3490133)) (node (lf 4228112411) (lf 860289795624386718) (lf 7047258153) (lf 3539327)) (node (lf 30239724216359) (lf 1958095) (lf 7986667575) (lf 125355869110316))) (node (node (lf 112711552966797) (lf 12819226795) (lf 16846151899) (lf 3309867)) (node (lf 31338296188937) (lf 31339772715033) (lf 7181475939) (lf 3473761)) (node (lf 18144022470681) (lf 11953940565911115702338) (lf 9224444023324234498218) (lf 92369177608216)) (node (lf 26940786663461) (lf 102157552558725185994768402) (lf 25502122044) (lf 12482895930))) (node (node (lf 5436088337) (lf 106114751766697) (lf 6241755165) (lf 3506487)) (node (lf 1269787) (lf 9224218816401005428890) (lf 128108474425541) (lf 3539303)) (node (lf 123705863938201) (lf 12101532535097922191368) (lf 131407344681134) (lf 100066027552796)) (node (lf 1044931881915957412) (lf 972894631594852500) (lf 3227907) (lf 2031808))) (node (node (lf 5704458261) (lf 4094058517) (lf 53332690001951) (lf 3457353)) (node (lf 88521223397525) (lf 103916332482716) (lf 128108608413863) (lf 3449251)) (node (lf 2751766563) (lf 6241755149) (lf 2023651) (lf 11274936360)) (node (lf 102266259734699) (lf 53332287348821) (lf 3260687) (lf 15435874383))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2766168821693af11dc1f849d58b5602a415948b191620a2a4e9c38b071a08724e8c0a707e5273e49080d6939709ec17d89ca939b09ec4e5c5b503f60b624e4c2f505d21d824e3c485090622524e1c9c30089271633686b686a712841a983e6829301140a489c38bf21c0431149c1832613b218fc049008e0c7a4dfc5530f9526f617a8081109124160d183f98aa613ea1f9c3f30b020fe22ffc539042d1626482804485bb1b942ff42d785ba162416b49bb8a9a14224dcc18b0f3d26de1c5846e936b09ac48b49b38f8e11f43e248758e2a21d24d8c28d0c6e0722273c1930992139a4d7c3b507a126b61cf839b0a11234e15982b10146234a4d5c0a701ad26a60d782b0934f0c5415849a582ba05ac23849a3860215342e649a1887210dc1f8499f811e0fa24cec317062a01424cdc18d030e1e224ccc26b10a522be13288ae932f00c4033499584f60be416d4993876a0faa4c8c37308dd263e1d3856c88eb1324280447188ea0dac238498d8ae615c44be427d8af209f41e9498b8a7a08024c4c26d05d20a3a4c3c3bb08f20f9a4c2c03b02b60442338c6fd0ce122a604880c48d4f22a4353498387ee0fe41e2848c93032104382497f908218c24bec28b10ba0f424bdc4590b791a3e347836692f3062c28e81d092ef0324326828a92eb09ac15043a987520d824b9c9610d3616f24b8c5b5121525be17485bc92db162c285496b8b1e0f7a4b4c5770b82259e36784d692cb22f426a41a58a2a258c27c84f5034a153c418496389861314418496188a60f424afc02112a1257604a80911079256e0c5895984d60a32423c2e9108d24e619d893892af0a34458c57907a118de458863692ab17044a9c69b07a125460cc81ce929f16ec4a6c8810ad9252e04c859f053d252629484e8928f0d2c27c494584c6096c028482b84ae20ac02249438d9e1352461c143095122e62dc86cf91861b3a30bc41110c1185645c86148c231bfc30845f38be6185a2fdc5fb008925061a5893f897a13d22f7c5ef0c6d24f60d982b08c6b1bfc31a493b811e0c041594861874e12a2344c68906cd1a664308698927312f426a4937814e0fda49ac33b0a361372499c41d0b6524c60408455125b102c496492f8676229a496c33b07ad24ae05382b292530cd41eb4927881e00a406449258a4a1392345c07f07a5033e06781dc8bcb0d9c2f2868a924708f41024921826203d248fc6c30c2924760ca81e1001213a248dc521074e0d8248cc0a70569245e2ce81a30539236e181859911b616ea48ac50d09aa137425e818d03161e842938774922714940ef491185b20b5c2db813101e5243e0d185190399243603f82908d471c54351490b84f60c3c16d490985e60a22483c43b01e524162ff86e50cd5181e294819503c1020e00080830bb21c04303490386820f6a480c195068e13a247fc489078a0fc247ec0a300a1217e42f86648e271c4c38a864a91f702241ef46858366140a2edc5db0d0a0d9a47cc55308fa174247bc7030bb923d613682e9051e23ce34f85ba91e30ed41f448ef8ae6173a476c18b104123ae0ae815f0fb123a62be85b291cf091411d81e28d371c2c327c6ff0d3517b632785ed0e1616f2472c59906060a7a18dc8df00a203b418d82da91bf07dc46f48e384ba0cac12181e291c3154c2b246878d0e0d9a46fc31905b12376076813a917f0c4445f48cd88fa173a16fc12b05b60b7c09788cc885f10cc21784a491b7173c46cc8790e09226e22984a88dab226c36a48d784d209ac13687430e8a169446ac30f0565234e0d7805091a321741e948cf8b4a16ca466c23f00a1232e26484e2919306cc0f048c7856623162be82da8c8b082c32285ba91871bbc38648c19072136245fc31300a122f636786ef0d3922d60d788b5062a22ee2c182b691731b0c38748b7847204bc02848b5862a0aba459c25d035e078a458c5ef0ca1187e2f9861e8c8b1c343778644915f097402848ad8dd21b2e38486ca91570f0c1ee48a98bda1af2453c3b507a5229617a885a910b221434c46cd8dfe1b32451c5cb114321e435c489f8542227641f863091371c5437348998606173a44bc0c30caf195c38a860c912b01141b385fb0e061a1a449c37308e5224615882b5026a02b2447c33507bd223620f888b88d20f72360c6c30d81222621185b2910f128c383c707110b1c2435d488387820fda440c8450dd121fe2e5887d90f21b9a36cc6ff0db119862f9866090f71b2443cc7150e2521de36c86ff0e3121d636a84f690e71324292850290e3154c2b3486f88ee172a436c7190cb71bfc32d486b8e3221a637f86a690cf0f0c2c84865834613da32ac5f30ca9218e1e083f08c9b1934430c7090c1d1bd62bd85bd0dea217e38a870490bb17c4329485b88ba16f242cc6f50af5215e2ce84f70aee0a8242ac03b0441180e33b85eb808a17ac3014853830e0a22428c2f3109f0634144484d866a0f4a425c18b051121262e0828b0d3f20bc38545f18be21a7a423c26d05152116384870690871b24420c7150da920fe38a8656907b000402285dd0e0617ea2f0c0010bbf17842ef483b89ae20e632888378dde1b3a41ac26b051520ce3848698906300041b385df0dfa1a22417c5ed0c9d20b6384864c905717e4380864890531f243e1833b079d209e0d3855509ed20961f48579053d) (q (ReplayFast.packedGroup 6 0x21b61818273119a21b44a54a55874e14842dc870b0e1a1c3c33e86910d82246c2b685650942093c12a855314a92ad622983a7156716e41b1867d0e152ac61608a72955f10344b04aad84e60c0c48b8aab90da2852554c2f30f212a9e385864f07ad2a96385864f079d2a8e05a82a090ab098c42a4aa187720f4a54fc4bf1451049608b812509452a760a080c690b70bbc42d4a9b822e031254cc4bf09a92a5e2ba84f8952b1a2426085e094b719bc5388a5b11292a4e18185cc95230edc1e74a8f828202540634a8d8aa21732545c32b13aa2512544c45b0b712a1e02f856c950b0e441ca84a095070e441cb856494df1304537417d8bc205f40cd81c895030a744f7829e94ff07440b881ce94fb06b40e74a7b88ee173a53cc7f106e929de0cc84f694eb023c1594a7384da27fa538c30b061217ea537c18109ad29b60bd8a08828b05142544a6b94be09cc3d44a6987220e5c2b54a67849e15b2532c3a508a212821d8c3b1076e10b41e84609876a0ee430480a094c7046408d85ce9387270c0a54a61872e0e542e54a5f86620ccc42c4a418902290252ec30514b7155c2e64a598f020dd252bc54d0a052956240860294a7154c4354a19828611541d38a1894a32854180832a949f14844c74a4d88ee292e2a985950b95174625385630ba1292625f84d6948f023c0614a45876e11241e84a438aa2159a520c3070b9d28fe43e8566947b0eb42534a3b89b21b4c36886550be20a342bc868a94730c0450a4a378fa60dd251ac7d908321f5a4dcc187137128ce00d8019018928c60c38a08941f283c2e54a2394460fda517c3490a9a1402516c4bd0a26135a515c6cb0cf528a60c484d6944f0fa4512c6a30c191bc636584d6879b0e9c2b586f30dd61bc42f983cc915b22b42b34a23815212341f84a19943215aa510c2510f25287e12181b8943b132429184e49437140428382450abd21ae2e5886b07cd286637886c10951285e348856c919b165c4664a158b2a154c2e64a138cfa1baa508c1990399243e03f82bf051a19442f78029121e01fc15f828d0ca6194448f86810bde0afc2068a0b0052148449381cd123605040cf8602941f246c33e87188df71bec1464a0d88f6120444a4a0b8046051c0644a09805214840e8496d92da0fea037c3b9012201ba503c3b907a1281631d868293fb27f40644a0393fa246a500c599033e155c14e886d0b9927fe03f828a93fb19fc30949fb874a22524fcc53303e3000431f81f0879b19f4360840d005214841d3892706c60f3425449f790f217324fac34913e700a448d49f18052104448d49ef833e27ba0f3c1e7107927be0cd895c93db197c34983ea93d709442b649e98ada271631a86ea8c070e4c301834c932b16842d1881492c7166414e48f78efe1df441e48e5826202ba462c2fb0076085a38ac58707b91c263f387f70e6a20f237fc30f05ee1c0c195825b128a028c37f470384be0caa380c347002a151411046ff84f60abc15985a903711bf613586af05161bee4168658888b16dc22246f985ee0b44190821c8def0fcc1fa85a706a11bbe07885b711c90e261c5838907c11bb601680668dcb0bdc12d82630db51b8e2c188c48dc311ec23e868f0bca17f42f484c110b11b6e45f805101da0b5a363c58707bd1b0e06e80d5082e02ba35ac58f07c11ac63ad818b0edd1abe135829e8d5709ac14e45058a0a15fc28446958fa607ec1ba41a58b3a069218dc2fb06351a1e2cf88f68cdb091c4b1434f87360d3a1a8c39b06a10d361c9832f069917a633685e88c5f19b431743678d6a0d9a022c6b50089000635a80008bef1ad42fb45e38dca178a1dfc6fd077d19d637e86748cdf1c0c34345dd8e0617722fcc7010bf118663808618825319bc094463b8cde18ea323c66f0c8d189e37f86268cfb1bfc33e46218e121882300c6c30c010e0636183808d271b0c35546818d861a02302c6ef0c091a4637786ec8d1b1bbc36d467f8dde19fa29ac7150a6910d638a843482f31c540bc406f8e2a01ba2bdc6fb0af5189e37c857a8c431bdc2bd45358dc214d2302c6e30a69121e3638486886b1abc21a46018d6210d21dfc693077d17f634a83be87031a441c043678d1a0d9a0bcc62702f104a6310812880df181403740458c0201122fcc5f90089179e2fe80448003179c00045e38bc600022f4c5e90001258e29b855e834b0cdc0d24353880a0d4a4aec01b12b90c6e13d831a85bf0ccc4b1404d809a0b7a47bc40311ed231e13d88c6904f167441348e5861e2652273c52509cd237e13d88de898f09cc47241ad803a06b20d4c01d035106ae00e81aa877f0cc41df44878666131a1d8c395090d0cfe196833e869b007c1a640a18036028204fc01b013d0e661cc83b0931708f40dd448d873a12322aec39f0ab9157e1cf855e891f0e74247448b873a122a120c241131519061ca81f1090e271432049e78aa6279625e84f691ef0ed404c83e885bb0b740224609800223dc30449bd88ba26f24f1c27104de17824f0c5cd0ace093c2e58567024e09542c4c5890619277e04c87c48bbb177400049dd805a077245bc1a30399199e2b2856d0aa2095444a46658e220b2433786668c531c54332406580ca22da2ecc57709ad063e000818f0bb21c0431448598e2a21624edc001098e17a433686c68bbf039c00085df0c35) (ReplayFast.packedGroup 6 0x15841f28b3f0b4a0ac418087bb062a165c29088f90f96141c2848b69899a157a5b1c005002207824d3c5a5134e12442b083e5145e26cc5b4871b0d1a0d3c448858d0a0e1f2c48e851512821f224d3c9a70ac102fe2b08a2f0e8a1eec2e987c705821de405f89a78a5214ee5b387c8817f2cfc3dd85d30f8e28bc3a2856107ca26cc5b185a505821de45b4871d0d821a041a783a7165a02fc5a787cb0d0a141c29d858d134e157a5b4c5970b4a173c56c83010a9a154c15887cb0b1a149c2814b678b2e143429387cb097a0e9c588c34b16212d96294819303bd2d8e3dd85d30f8e1584517874505821de45b0c1b30f962d7e2a98ad916bb1c6c5adc69116b30e9c5abc51511c121fe0c8803d0442085c29c82048d0b149c284431d848e0c722b0c6850f8615843dd85d30f8e28bc3a28b3f0e561ef43df887f0ef214845a8487f967e28bc3a287bb0ba61f1c55a87c910fe2d5c28a87cb099206cc48e4b578e561ef43df8b51874e114c2dc870b0e1a1c3c32786910d82159455e84a90aae154405c8141159d2ad619d851b154e02ec55a487f8a522d5c3e446858f8a1eec2e987c70b4a10542d9850d074e1a1429387cb06a2154c2ca886311c211dc43f46858f8a1eec2e987c7082a28bc3a28b3f0ef200a43bc87c507821cac52a844708b20f7404587608ac31eec2e987c708a616e451787450f76174c3e3856105c62d5c3e4868504960e9c2298b3f0e0a1c3c5a888790d821de42548529027a0cac1808a150f9606cc0ef819315512d5e19d807f154d1a163dd85d30f8e0e9c22986850f92146c4a685b88d0b1eec2e987c7074e114c5178745167e16942dc870d16a21a443bc856d0ad214a43424b538a52097c0c981e5001213b22b0c7bb0ba61f1c2298a2f0e8a2cfc2d285bd0e1a1a445a887790ac20e9c4c687c90a5226343e4894f0ad21a1628a854d0f961324342498d8a36253a49cc50f1271158659f8a2f0e8a1eec2e987c708a616f438786c1157a1c2c33e87110caa1c1443c82930e561ef43df83a7095212840a0847b131a0b74335830d16a628542a885610c0622545aac33706b12d4e2e6857313fd26362ab82270b9a01fc4c64b518ba61f1c229872b00522952517caff145d284e01383ab169e284c2b54877942a21dc27d4b2f928226064c085ba945f2cfc2d287c7165e10742d884230f8a1f0c22983b51366165c1d384a111461ae435d855310661f2c58284c9145d2d3e28a834b06c12d363e283b50f8e114c4d985970b7a1c14385870f0d46193c3608353079d2cbe2d285b3169a1eec05385a50f8204e459784ff056e0c8c4ce802b01b52d363e38b3f074e2d2e3dd89b316961c1e2dc870709412d2e223845908a61d843e18b49810e05741f18b47801203725a2c7c7074e1f1439587bd0f7e16ec56b894f0e0a1c34387822910f21a4436089b3119a2cb4250811908ae112c33346a78d4e0f9a5a1c44708b20f740438760927f143c2ca8553127d279e28789e69283165c2a98940967f1eec2e987c7167e1d141fe840b080a1f0c3e28b418782029c58f4b3f8f76174c20887c6967b11dc4314b3b80e20f7259cc4470b792cde36785c2966b062c26b4b338d762cc642285bc965f10742d287c10ba60d4409c4b2d874e129a44bc8970d5d02ae1fb83f1026e02aa4c1c65b0e32233209cc3f307ee260c2c7813913a92cae50e85f9802a138a2fac5f90bea00da594c51b09921f22228c451066e2994593c885079d2c961e083da964711f4506860306720d6247cc5530f8e1f144d988f906961c7438d86930d1a0f9c590c57509e92c7e04483df163b002406c49fb875a27ea58dc24b0ad52c66203894b0af20fa2516c18b14592c5e1a483ec962b0d2c27a4b13874e14842b5484b84d6212a588c553161f238436a84f4961b154c4514b0b8a1a1ef43df85230f92256c0c580290822194c328891f0bde031450589ef0399195e150865701892c2641986a4960f094450446fd80fe1bf231bc6371411234603f88d0960b0ed41e3840110512c0e28b81a30aa60a8457784f696031f1c57fc5d30f752bf634986dc8d7f19fc35f4afb8992141a57cc08f08ee1bda57bc58f07b916fe2df88810ad12bd617082d905f203ca2f1c6270e15027e150829d0bc6048c305809e92a701f422e895310b52bce17487ba95e3168c20a8862958b12cc2384a3b847a0802343c94b158a1a1a46ac27b11a92346160818b147615dc2ba88d1051928ee0c58a3a95df1a3432e4aed87b62bae00983dc91fb267415882b3036a23f2574c097012620f213ac27504ee1772573c58b07bd2b962e5887d0ac92b8e39585d30f8e1034229802915720e9c3e485230f96154c2ca88a308fa2952570c5bb1102159a56fc6110d792b765148adb906e1c342dd4ad98b2e11f42e54ad78b762b56440856495a7062c568c5bb0d3e0a22517c5970d4621e41f38a2f0b952b3e20583d7148a0cdc44a4acb8816114c2de870b0d9a193c5654ab185d22ac4566c69f12dd09162d085070a0209140db46998d320312565c33b0a3e2b2626a8575079d2a961db844d154a16f2563c251129d2b16349865e9147228c2504ac38f3a0bf43b64ac18ba6206a453c403114d2a9e2068453154e16e255fc403135d2af620683ad028e226a55dc0e1027e03e255cc40d0a3a00a455bc33b1569))) (q (q (ReplayFast.packedGroup 6 0xeec2a88b6b13f6115c2504ab98f8a1eec04d872b0ba61f1c5a18029157210543e1845314a92ae604d83f90f961f1401487bb0ba61f1c5a185a1017e1e9415f872b10ee16cc3e48ab90f8629541e0844707ba01c45854b438822026a581c17b09d128be05f87a50b3a174c5b846dd817e09ac3d243f9817e1e9404d82bf0346146401486dd0c62073c0e68255049e28bc13583f8945f05fc5a243f9813602fc3d282bf07f221be2ce8b028dbb0fe405f87a5034614642ce884109e3154c27b43f987f202fc3d2809b057e068c28c86a90f8a00a427783510b3a15dc27886dd10de073c318883f10f22d0a437c0bf0f4a026c27783510a320afc0d186a90f8a15dc1fc84f10dba13142d1859d04aa093c5a282a10cb61c6451787c310de218a517c0bf0f4a15dc0d1809b057e1674150865b0e321314014872b0f7a1efc2078657145e29c450a4b45813602fc3d287bd0f7e25725a1c2a1011e21bc1f946dd898a15dc05f87a501360afc0d185190d521f14014859d0f7a1efc20a84190f861f1c36e86590c661aec1508917039e2af4113895c8dbb114c5ba43f9817e1e940d185190b3a0fe405f87a504d6146404d80bf0f4a0afc0d186df0dba1a0433086a90f8a168c27783510b3a0a840478b4307fa103c44187c29687026c01487bb06c20e9c23c46a98b3a0264204834b0d520fac2bc857505422bbc27c46a98b3a1ab435486610d1a0a842bb84f8963302fc3d2809b0132167c1f287c71366233438f871d0cc21a4c58c4b3f8be61c7a450c5cf1142128a588c3c1082a168c0554b0d886e123251fca3f0b99294e38b86cb09a928be03a85dc84eb09d41504745942a154c51f4639908a18ca04dc745013618e43bc48d990f2285231cc6391601234646c8a148c7328bc3e5852714a61f1431c88d110ed18e62d086390b65294e51787cb1267149c2d08932945f28bc2948b3f145e02fc3d2859d09221f142028a530f86108c5718581074e2d0c4d98b0c94a71f141a58405017e1e942ce8491076a1f144d98a52945f1f2451787c916221f1459fc5a312652c461d38511097a02fc3d2859d162128be5178b670f8928be1d38511083a28bc4404a2b89aa28ac1ac4ae38a5216ca468c0bf07fa107421284230f8a1f1c3e18453169a0ed41718ae311a20f3c29483350f760bcc4e4879102ba097c0c9870316ca13a41218b05899206ea571c4230f8610943e384530ac126fe29389be930f057404380d691a3107421284230f8a1f1c46887c286bb06fc144409b8e8a026c57f87c70f8a168c20e85b3145e2b8c1ae87c9017e1e9415d898686bb1f2428681bd017e1e9439587bd0f7e0b8c3dd852d0b320e9c27785b90e0a1c2c386870f10f219f436686910d8215b42b2824b04aa093c2a88b0509022834301833906ba071426e4b058b9e1294180813d06552b8e04d87c5083a2bfc3e38a2f0b4616cc28685230f960e9c440c5b911022382517c4530f860f045a1498784d62b4a04dcaff0f8e026c3e580bf037a0f941a782450c720e9c2028b4a8c731f241fe842508461f1c3e183b50c71091629184c9048921de2d085230b65026e04d87ba8d4f154c43b409b869602fc3d2859f07ca1a9c04d87c30ba61f1c20289b3130e2d0c1d98a52930f174c3e38405017e1e942cf83e513660e9c586494d908213ea04dc09b08f3174c3e3409b88020ed41a58519017e1e942cf83e50922114c04d83cf066e11e2353c3fd084a1f1c21187c3076a146405f87a50b3e0d2c229809b079e0cdc1f2847988f21aa44d983e688f31f1c1a58519017e1e940d1859f0e561ef43df867f0d1a13e427d84c306960e9c48d8555004e069435384a0834b11fc23c889481370ed43e3834b017e1e942cf872b0f7a1efc34b869d0d46210433f83eb130e026c1d381a506b119c6128867091a3114c58248b18bf6179c2ee89e300e60a2a414c5d9051119c64a685c28c73133c1e384531052158632785098e1616e21d2c07f0b7a1c4438586550c9e22c21b3c3fd114e0f5c3e2845308321f1a19fc33b11a107ce28e818b039102fe05f8b0082f30eec24185970aa60d2c43540bf96f20e94517874515c602fc03f87c2817f158424883e5167e2d843bc8521168a2d843bc8521145e1d1401483a7078e0e943df87bd16e60d9c31f86890ce22b8c2848199017e2cfc3958b6d0aae0bcc03989e3050e07cc2f081cd0c6218e40bc868109820cfc1b14b738aa22db45b943a5892215841f28b3f08ae0e942dc870f0d8226cc2504b798896158423c8b3f16ef0e9c3834b75908a16e2571cae316e71de45b0c56116c214225b8c9b316df154c2e54ae3892215841f28a2f0e8a16943dd8b6f0f862b8c21485b296df1efc3de8b6d0aa21a243388509033202fc5178745167e1cac1e38029074e14845b786130bde19fc0e6836303160cfa5b7ca0b019205045b54b6d8ac211f42cb83a70a422b925b5c5570aa22252507c9e30515269e3608b2c92e70ed4229897291f30ed403f8960910f221c2de45098a12269c3bc84910ac20f945178745167e169428689b30b2e0d3c01483a711f21f2c29187c915ca153428584bb0b1a2cd415886c9060221e42e748f98b2e0f9447c4509934e1de42b083e5145e1d1459f85a5069e00a4284858d0a0e1f2c2cd88f9869612444d98553141d14264d387790922) (ReplayFast.packedGroup 6 0xc7e03b85dc833f062c26e405b82c20544028405980b2016c2b6413f80b6015c25340bf8f9a026e05f87a501360af40cf8779027e143429385ad0b621f2c3dd819f0ef2026c05880bf0ba61f1c29d83a70f8a220423f84530f8504fe05f87a5027e00840cf87790ab21eec35e82f30f2209ac12f81e30332064c3e485d30f8e2d0c2cc809b01621b7441f831f054211fc05a87c306762a9a36ec0bf0f4a04fc010819f0ef215643dd86bd04d605ec2e987c71686026c058864b0d720a3405b807f0f8611fc4d98b2c8d7b067c3bc87bb03ca097c5544615882a16ca2acc7bb033e1de409f80210ab2092c0f2817b0b761c4432a8705013602c405f85d30f8e2d0c18f847f0c2a1f0a18fc7c7013602fc3d287c51366026418f4615921a026a2acc5bb0e1a1a44382887901361eec2e987c7168615641b387c289e705c41444479878210541ee413f827e1eea18fc599107e1a8c43c83e907da2b642bc83490a9a0a840cc84f30a0a1f2a09fc479027e0b8c2dd87110be6026c05f87a516862a3c18f436788a60e9218fcb43027e0b8c2dd87110caa1c1441f80bf0f4a166404d872b0f7a1efc18f8367028e050c3b082fd0f2209ac14582890166060c357830911610d9e38786c110c10c7e5a1813f05c616ec38686910e2217cc0cf877906ce026c05880bf0f4a1cac3de87bf08a6112c22b87c30c2211fc4ef80c6827f067c3bc809b016202fc3d287c10e561ef43df813f04ba099402881130b32174c3e38b43063e1f0c23f87c51366026430a86e70de61ba435188790be621141f48ad9018e16e41dd8551028e115c52d4615817e1e9404d80b1033e1de42e9831f0f8611fc3e280990f8e2d0c09f87c104ca0974028811306ce1cac3de87bf0ab21c7c38b88450b72112c22b888d0c23051c24f8b6b0ad1156605f809b0162067c3bc85d308fe1f143e38a2f15b21f2c2a689bf0b420d3c1d38501165215b218fc5d30f8e2d0c0cf8779027e1f0405f87a50b32099412e805102260d9c04d872b0f7a1efc22985b90e0a1c44385870d0e1e21e42f9864f0d221b0455e831f00fe0324522849b0b9629945b5449b8b92126c2b4431f833e1de409f809b0ba61f1c3e084530b721c3c3608abd0e16193c3828879168602fc3d2859904ca097402881130e561ef43df831f0b9e173423d85570aa227ec44d80b3159d0c7e05f87a50e0a20fc357413f817e026c058819f0ef2174c18f87c308fe1f1409f87a50132167c3e385590e561ef43df847d16320c04184832b027a031c30686110d4621e435e83e915b2129c1dd855113f50c7e2e987c70ab20d9c04d8453063e0cac09e807f019218542dc431f817e1e942cc87c708a615640cf877901361f0418083230dba0c7c471805102661ab40cc8a6703ca05ec135807f0df61aaa533c09b000a000c08389c90749238e18086dd0646067c3bc824311c6289e00381de9377143c3a246dd817e1e942cc819f0ef214344df8a3e8ab32d0c23c4367813615643dd85d30f8e10342ac87bb0ba61f1c22985610f76174c3e3855906ce1f2404d807f08a624b21b3c6dd05e61e4404d855900fe02fc3d2826b033e1de43dd824b0a522d940c981990b32195c04c87c50b46174c57187c706ce114c19a83a70b7213a438684c90d222d5c3e546dd9602156404d865f88a610341d245598f861564580456380e617722acc19f0ef2026c05880bf0f7611fc2ac82e301361f1420380bf0f4a0264248824b13662c64180832b027a031c306861110f21af456c8563094d156605f809b0162067c3bc847f0496124404d87c5080e02fc3d280990b3e197c0cf87790e561ef43df89b31632089c2ac87cb0a4e2c2c36e83e90af20a840cc86ad83be001c0f14559880e0d2c1f686ad0d4a21a42f988450e32031c2de8ad9028e112c22b8559112922362f980c68dbb1a94343c8450b7514ee0cf877915c614ec2d9447f8b46105423f465f95fe1f1c32f83fd027e1f1420a87c3017e1e9404d80950282031c30886bd08a6218232fc09b15fe1f1c09f87c50b46067c3bc8ae30f92197c3e1840d0b66143455b465f8b46067c3bc809b016202fc23fc5b30a4e0d4458843f9906e184a09fc09b137602fc3d2813f0af2167c04d80951602050423f8a27018d04fe05f87a50b3e026c04a83f90c1a1b744a5865f0d26299c06280c700e2050409f811b0f8e1d8434383e90f860ecc4464a67813626ee2038b008dbb02fc18587a487f302fc3d2809b107e0c2c4a5419f8f7611e44dd809b15721024014850d017e1e9404c859f0dba0afc39587bd0f7e0e9c5a28b4b02820fe432e870d0542067c2fd847d15ca16e42a8844b08ae19ba1fcc09b0f7e1cac05f87a50dba2ae44dd850d07f21f2c29187c91696050415f8099005210241d38b450f7a20dc3488a6f14ce17ec2ee83bd16c2183403980c496c302642cf86a3169b11f41f44b4b857e02640148409074e031c30686130c2220fc34886bd129615942e48b2c968b051c12a80c70ada1a4430949bb817e1e9404d8ab90132167c1f286dd07f21f2c2d087bb057e174c4d987c7168a0a840cc83a70a420d3c4dd8ae4968b02fc3d2809b057e1eec2e98ab916320c2c18487c707ca26cc04c859f0e561ef43df8029161520f60cf819b10792c2e203865f0cb6247c34986c10e32031c1f48ad9028e)) (q (ReplayFast.packedGroup 6 0x2f0a0f0c2c101721694058850d0a2a146c49487890fb6207c0d981e1069e22420f0c5a50ffa091c36d809b05d206cc2d98615101607844b849298172169428685b30a2a0b04208849101622864554878b099210a430a878300fe114c59583ef11aa026c5c1896f02f61c2c274864f12512cae2648501143614dc5954429899210a41a78501143614dc1a384e29433145428680b90b4a2f1c5e481b3099228625e4c0b10172169428685b30922104428a8bc708520e9c40a880108fa1c1c22c8b990ee12f1e30a8bc7036606bc3ee8801101a01fc5e4819509d22f2e19a8aa6979316344ea8195148927564ce89d500a12f1e2d28bc50fba065448e81df0b1a0c841584bc58992247218cc27b035e0c641584bc38a4e06cc448c5070b1a22425e0c08b07c12efe1d38a55177711f43834bb3868e0f6a5d3c44715d92e561588b538b1e0fc25a5c18d16d907860bd81e103be0fbc19082ae948b099401681e492c3169430a83c1082a149c1a88af1144610dc3d4c4790cdb004c1ed46118db6026a05cc0b909370af43dc411b828e225205ccbbb08220af43d587290f5202e45d3851516be2d2c30a8b5116f902e60588bb90172114c3088b7d0b2e11fc5a540b98b72046c18080b116522eec15e83a708221c44385870d0e1e195432786910d821284254847d027a02e45a5861516fa2edc1e883d70f6a15e419a84c909d2126c0bd824b051e0b8c1954611857a1ea439487ab01622ecc5948bbb074e10445dc845308ae112c5be847f16960d3c23e86110e0a1c3c43c86c115b2129c0a0814716d5184623e82bd0822184459686b90d7621e43658ad90a9a140425d84c90f6a146c26b82810b75184623e844b08ae1ea439487ab0282051c3088b6b1729046e15e80b117662ca45dd83a708222ee408d8b7d08fe2d2c1a7859716be11f44668ba70e2e1c7438d88450d821a4425084a70c231eac3d484570e52051c225814116d604f41d38ae50b76184428d82e305e6092c3da878f065613245a9866d0a01046e15e87a90e521eac1d3841100fe114c2dc8aa70e0a1c2c387833710f2193c3608961148a2af444d85710b9e046c5b585cc977b114c440c3a70a2a22025ddcbb9016214a42938ba716be2d2c15e87b508fe2edc5be4bb9857a0b043bb4bb788222ad25dac78905761ed25d9c5a10b462e9c5af8b4a960b00145b1801303ca13a411b8b0481770cec1d3851b0cfa193c3668363017623f25d8c6870e2d18562d1861483c316940d989df03c12ebe19a84e8945f169451785b2928f144425e8946975b0ce44184135856a04d41584bab908613d25d4c2e30b752e9e15e87b68af70fac349857a974b00240ee4ba38d261b42564c5c10e16193c3668ac897430bcc0c6828e973f146c19d864f0d9a23f41428934973324041a38b99099611b42328374973b0f7c1ee8335088e2cdc26a4b33874e10440a18459166612a25cdc19103c92e66480808b0b160f8254bca9707d52e165c2895492e309b44b84b97854a0c840f1497180fe114c5c046db84f60c3c17c82b3056206bc5c3825f04ca014436d813112e208024ddc5950aa6143c4dd856706021b9c158884103322c625cac87d15b12e4e0ca81e49723114c2844b8f8a1e2b825c6c30311992e2e03e845d12a92e2656d8b6c970f0be402d832a970b15e45c04b83959a26225c0c5ed051d2c26206847d11f22c244784b7f860628525bec2bd0f5d2dee15e87b296f3166453885fb16e712042e74b718b721c2c36684db07921bd25b6c4bd0a1e135a5b3c59708fa1a8c43c88f1052e23325b0cb750e2d279e2ca89e696970af43d84b458b722c9e2ca8b2696870af43d64b2996021e9a593c5530e0a210458c4b1f84e60c0c1514b19897a143c27b4b01857a1d1a57fc13101591276249849d15c9126638686910e0a21e4287855311c212642e5432795fe0ff419385b30f192bfe2d1878c864f1dec58083fd15fe1e342e9878708160c9c3c14b0b810e11e2193c3c10ba62c2c052832715e2123421b808908f10c9e2e9835110ee1e2404483dd07be111c1c383350012003c2dc86c30e160c9c194815d0d9a11cc48a83730e012c2e1e08b1e96031cfc3c684110ba61e1a57fcaff014e0ff43c082b5157204e42e9878c95ff029c2d583fd0b1e0fd458f878308161e1c2578acf81ae001406d4ab989fe0d4255bc6cd0bb20a3a554c77b152b0b043a34a678ef6299615d87a6867f117455f4267881e147c19f42478366149c13382470562163450c431d810201ec3a742478a4e0c740d9824716d228661a78506863b06cc1a7868484cf149c2d98a2f036628640f081e311ce06cc5b4850707de0ad4157827b06420c740c8804704cd28be0d985270d0a140c1f7858d0569286629385b30832107420a83fd036626b44ef83ef056a0abc2c685030a9a2474003802d03be267412587d90ec61f6c3a387d50a3628624efc1b30a4e26b434285070b1a0ad41588135048e00b402847678ece0dd24dfcb27094122ee2d085270b650abe45d82ae936700a420880c892cf062c1388073051923f61e9857509a9238e0cc81dc911b0e9c2504861897e2a5215bc26504ba267402880a3056d1f3605385ab082e220a3c8c9670b751cae17a85ba8df716a447e46dd8146036a35ec0dd025a03622acc229044a13da29dc1850bc1) (ReplayFast.packedGroup 6 0x15dc3d680bf09ee06645f8456386d20dbc1b8876705ea14740c588f30e562fd414443f9867615841e743cd8f5a0c2c18480290f5a166413583fd0fc21cbc1cd838f073e0f3404c8c171002168423a87fd0a42062c44e81990336142c2b184bb07f1305e04c826b07fa305c0d187f100fe195a1e6c59904d60ff43f0872f07360e3c1ce87f515e21fc403f890f04ce05fc3fe84751002154c0d1865712ba09540a383cc8c9b0314326895a913b0a8444e81cc853b0a744a587f488eb148c23a4c1d811e0fb260dc187052124ae2d5892a92db06445e649638322002c110491784e6258a14ec39b073a0e7c48b829d053e20040cc808f12d9306604783fa982f108c513874c982b013c0db854a9827062c15d81cc936b0aec4da4c1180d20a8223ac39b073e168423a4c0f87e61fd24ccc2bb1331303613b8091054125b62d3896c981718541a74135826a0c640284c0988320d3a603c9350a361b343758bfa980b048c06148ad915a2db2601c80b00fe1d52600c18b103d2ffe15d87b897fb0e640334bfb874e15925fcc07f08a610342dc87110e161954327895697ef193406149c5938a159a5fac70b0aee1b3426b4bf3888e22e25f8c5a5133d2fbe4208879127e292c1a489d6847708ec2af4bed80fe1d625f5c55315c12fa650483a713d12f9e290851b0f112f96135894a97c72f8c28e8517103d2f8e3c4850f0f152f8620e834e97bf009c1d44563978e03142b185fa92c70c0c4b1499186da2642449c36d11252f7603f83d097b701d45034bd984aa093c50641ad8bba18ac0d64bd7874e2b1a5eac31105ad22b62a988ac9563114c5584bd388a60f5a5e8c26d17412f3e0c48644979b00f41104bc98b9e08d42e54bc7828e008c0634bb786762b225d9c2f3031a17b44c44b5183ee085a305c5b701e20b6a050c2dd0c160282433c27b0b560f045788a230b6e219c21b8b50975b11741da840112a92cae0bf85e094af066452b4a8381e2111252fc03101a91b8652f86e094b7166452d44998b2a1262509c5a116551c0612a8a128dfb0d0c3804609857a1bf2198c3310c1128be2938a2e90970aec425406f80ea01ba123c5a9048d152e1cd839f0a090d4e22985bd0e0a0ffc35183b50b2e11f4385864f079e1c3c36083528a8f151c1b6854a8dc30e5437049e194c2278252dca6114b5199e5418666879b14841e6417d857e05f2540c2bf1501243e135890e942714845094701801e1c025cbc32d17592d9e1ff8b6696d70e5c5b549fb872227ea44bc2bd112d06961ca81a4904b167c412483d803a20f2228c40b08a12ba600d8ae8938f0e544e3486b8b2e21aa506c39514190fae2cd83ea96a3162c576497387fe25ca304c01b0c11288e2d58a2291ef1c9447b49678582259a591c2ef12f52506287894091f3103447c495b8576256a037c27700dd25c61308970963f166458f4b2181622ca249bc5ab126d1a162d0868490ab0bf442a4603803e180a026c04700992c6e160878c8c0f20141ba4237805e181c0f2823703752bee35e80ae911f01c44474a27857e289a57ac34b080a0e9c28a835887f30fe426b4a278346289a522c047006202bc06d4a278a321aa250cc80f0782205a170c2e102622bd24fbc51506960faa02fc05f00ba15a21f5c6a310822c841f540b9836616a405c49df805a07824eec26513b90f4e03f833b07a5267e187827b056125c60c889dc83c312442ea411b8b562bfa05cc52515f500b605c84910162169420882c1005a1dfc392877d023607844b8878b0a4621dc214861516a21e0a4b8c11b0b4a12442778b5f06a21e145de8783082a18461e08af10c2210dc5114611882a0f045d9411b874e1e2428d86110f121df4392877f0236111c459c51b074e10442dc87070e161c3438784810cfa1a443608565095215442ab81471645046e3c4811b074e10444cf8971094211f44598784935b2dd433d499f8f12146c0588aa90822169435c86bb0d461b2c42288b30f0a165c23e85bb05020ba426b809b0aea267c46a49718f12046c28d877d0e4a1dfc1d3841111661e142cb847d094e05040a3896188ae112c5b58ae4916710543d4c3c10f51046e5db8782805b00b405c84910a2a046c4b8896109de2ef4459411b8a2a154c08d83a70172169429486ad049615ac4d683010562163448e49ad8aa616544fb86e6925312442eb48e786421ab2426c4bb0aea213427448b3874e203440585150c21046e45980b9074e12440f0811b005a25843088bbd101522ce05c84110a52078408d802d0c2a22cc1c7872f0fc22d443f848b38b4a0e9c2ca855303660d4429484910bae06bc0ca8a4513aa163c15483fb08ee2b9205dc8b3035e0974513402d805a046c05c849112c220345db881f0a522f1a016c11b03c202e42d284ef0a4e06cc4d68a2f178e16cc016850713be239c5b4402d8a9a16941f782b5055e02ec5cb802d133902ee30a83a708221f6c3ea80bb0dd62c6c356411b817202c408d834f1251046e0f080b902361f5c5af87dc92e30e9c5af88130c23154c4708ad70dd20a043658b6c82370e9c2d2811b0aa62d7c3fa8ad705ea0ba4308876a823716941d384110fd61ce43ff88151002165c23e88870ee21b6c04d82e915ca1c1c2dd85510aae115c22587050e1e21e43608a4102362cb2443c14308b20bd444349298b4a)))) (q (q (ReplayFast.packedGroup 6 0x2fc3b987a3061e09ec37789cb0c0e0b54125831b103a00a415c431b805a00fc0b2846b021a03b44a242b980fe0b042b88593081a2abc35085f30c76031404782b90a42254216ac5990f720c6c03f857105aa20741c2c561155d0b56016830f13961bbc303803f02ca11ac088810d0022001416a431b805a0c3c4e586ef0c0e00fc2238453103a0594088810d01da0044002894505ab085c11082d5070a019c18d43bd8ae60b0447989fe877715cc59d828a873f01c403f839a873b15c403f840f0d322f721cdc81508f220321c7c27b05690dc6345828d066a2c0a1b7c5270b4222221b4c5510c0905161d6814486cf17a433b420182ba1c0a016c02d1009020e1da83f8805b1f4c0168766809f210c49c402d805a1e041cd839d15e21fc45de802d88a21f4c3f0872f07360e3c1ce880108ea168429387fd0b66174c3fc802d0fea2bc420e87f10e9a114c459402d8fa611441cf85270b420e6c28085d30ff20da43d685990b6611d43fe84bb0d0a06643f0872f071e11f401685b908ae114c22587f108461d3415e80990a360e9c13582a115ca19642a886cb0c421a2426b83bd0a7500b622887d30a4e0e7c2d0839b0a02174c3fc847d06d21eb42cc85b307fa16342c284bb005a0b8c3f0872f009e0dc4382870f10f21b042e78ad917920c0418583030aa21f0416c820104d6097c42c832b077604f44fd84a6805b11443e987e10e5e0e6c1c7839d073e00b4041880108ea0da434285a10a4e14043fe87ad0332162c13585b30ba60ff42cc85bb0ff21c14388870f107e195436089170d560a8441a885105121f04180808f00d21e5c0c282f707f6177412f832b0fea29c409e847d1479020e22880830ffa16ec382887914960d9c3a6836f0ff211f43fa889d883a168c57143678fa616ec38288790aa60d9c2d187f515b21d9a1b3c4510fa6020c3fe85bb0e0a21e4525802d07360e7457183fd0ba61fe423e87f515e20d9c3f8460981321822041c50f097a020c397838f0b7616542a98b8917d61c1456b818d108221e4030855914962854093882a8a97146c26b402d805a152c400865d97622852016c7d30ece197414a87ad0a962004016874d182e1e065af87f48cbb152c40087d30cba1d3401687668cbb1f4c32e87678ba61fe232ec45107360e745af87f515e210742d187f115c6114c5a287fc8a9711443e983690b42149c3d685b30ba616ec3fc87050a961fd45b387f108462d0c3a6456394760b622a5c7d308a216841cd85270ba61fe42d983fd08ea1ff41ce8af1083a1fc455a874c88a3020c3c043cd86960f9a1b4c0830f0206cc293854a8107020c402429d88be170a08dc2b102360aba04bc15d0655020e3e983cd100206f404b8c1508ea1ff40c585b10a1a0dbc3fc87ad04d60aec1b4859908a2020c44e82a1004200a432c874d105a057406e807112b5020e04b87ad053a0c2c0de83cd1002168413584750ffa16641b787f9182a0e9c0c585b10a1a0da407b87e10e5e0e6c1c7839d073e06640cd850b0976162c26b83f10d921b4c36886cd0fea216432a86c10e162e4423e8405077a256c25385b912c2051c0414451874e0e6c1ce808f07e61fd423e8099080a1c1c3a68453130e1fc214ec0970f5a16641e68801037a30542d8826b05760da422886af053a023c3a6815d010a035a228c0970f5a16641b787f9079a20040de8c15074e11d43fe818b0a1a1f8439786590cba196c36588450d221c6426e8a490b7215b42e7837b17b10f3604b87ad079a112655589b4879b112437387d306d2025c3d682bb155a02fc17c85530346167428b836f0ff209ac3f0872f06120c2c1e682a110de196c2618719149611ec4fd88e0879b0c043e9836f0ff2025c3d682bb07360e7404784510e9a0f3404c8c0e88a30dbc3fc836902ba0cac1258b128893154c04b87ad034616741b787f904d60aec1cd839d107e21e446c82a115b2023c3fa83f3083a0f343a640978892025c60b874d05820e6c1ce8af10fe201fc2d2840d0fa62ac422980bf11aa04fe0478b750c1e00a406240978fea112423e8597027e1d34203845105821f84397838f0a420e9c5af880108ea1ff40c5844b08ae2b942ab85510cde025c36286f30e3e129c5318666812f00a4203872f071e17cc31d8a0904aa17ec04b8a9c88a3112409f874d08fa101c5bb44498ff20dbe2e987d2827f16941b783fd0b62108c21287f10ff20ed41d385210fc21cbc1cd838f073e165c5af847d1002114423a85010ffa12ec0c5833b09b226fc36486d108921a8c34086c1180e0fa41b184a70aae154408b813f11290dbe1b4872f06de0b8c17987d30f2e174c0ae87f9010a00f406e81110042111c2028bbe86df16943e983690ba61fe41a987f1130e16cc04785630ffa062c1b7456388ea2d7c400436f8a1a11f42cb85bb0e0a1c2c35186cd09ae10142ba83e886d30dbc1b883690ece0bd43e985d30ff211cc22c85bd0e0a1c4438588790caa1b342b182c105761d343d685a5182e1fd456c8553100211d43fe818b18420d4c28e84dd00e21fc419a842307c530864b987f1084616cc2868c1f92d20a3a60bc39b073a2fd620e89d08ac71f4c1b4836f06e21d9c17a85d30ff211642de87110caa1c1443c884107360e742b187fd08ea200428b85530b2a2b643fa8af10fe202044de8835108e) (q (ReplayFast.packedGroup 6 0x222e49c88bd07a5219e0388849866a1ff241dc4c9032613a2402c08f1003066418082ae87a7103c1e947fd888e0f8a3fcc08f110504d64cd89b90ee902de05b835a805b00b409a47f5805a22ba3f8c02d170d0ade01682b68db700b436d47e1805a27523e9c02d173104e6016813880b700b402d46fb805a1bea3e0c02d15150dd601683748f5b00b44a246e5805a1b9237fc02d0dfd1ea6016899c80cb00b40324797805a234a3c0c02d117d014601680508ecf0ba405f436786ce0d323a6c5710e5f114c1fc46ef820e044421d80f48d330bcc3c945738a8615ca340c08b06860f8a2b9c197068a13b215cc2f50ec5045e2cc82b90f72165441181170f1a06cc2b8856f0ae619dc410868100fe103c1e9833b0d421a7432a883717421e8c3ef825f0d5a143426a46818b260ae42cc87b90b2a208c08b878d03661bbc2cb88170d0219dc410856f0ae6203c50c84130d321f7c2dd87110caa0a3c5d0817b0f46097c35681dd0a1a00145ce46ef85d21f7c4cf80be8d3301c403d888b0ee51a0615c85d48cef14945e2466d805a22bc19080a9055d0ae62cc866d0572165c3d884150f5e01fc20c87b30ae20e12336c2b907fa045c2cb85950cda1e2c40a84150832203440d807f005a16542b8859308a6255417a82e90fba1dc436d80be8cdb0ae408b85970162164c336841918122f0c3c2466d8cda19dc0d985270572164c3408a2f0366175c05d8b690a0e0fbc47382ae8d0301fc15c83fd0b2e15c4408845312aa1f5c1748bf1017d19b633b82b9016206cc29385970b2619b42eb880710122fc451780bf0a9a2f1417483a71016146c56b4677805a0ae41fe81170b2e15c43c28787082a1e0c03f845312aa0b8c17a82e905e61dec3ad87790eea09ec5f8830f036a016c545466d882a302c448438588a60e1215cc66d0572174c2ca87dc85731654336881b0572203420681170b260e742b8856f0b66143433b466d822e19b445d86988cdb045c45d878705721e0c20685710ade19b428684890cef0f4c19d89648cdb164c2d942b98b2a16642cb8117057219dc33685950b2e045c15c83c10d020d4457884370956288a340c11711761a0434cc5d30ef51a0645d8595022e165c15c866d0d02111c08b85950efe1df439288b30f0d1a0624486148cef1edc3bb85270c2919b62ca8597022e1ea415c45c7878219b22e2c411074e28aa244c5270a461e221cec78b15c6207a15cc7851176205208bc2b9073a20844768597022e0f1c50c85990f721f7c160856f0ae614742448ad300e201ec26b82e905e61dcc36680bf0f461bbc385830f0b72272c223860706860f821ddc573073f17b4144439d85720b040de85970b2a15bc1ce8c01103e2f8c244839f17e6135a1cec5c70582045c15c81bd0b3215bc5f383bb0f6a062c1ce43bb837a0b0408b82b90b2e0eec2e38be70052174c34086150ff61cdc3f48819068202fc17485c48ba30ba456945c78b2e0b0408b82b9077616643d888130a3a00a434043bb8ade1f5c3ed818b0a3a0e76244807109ae2fcc23c4341882a2fc427f886685730e742238341017e0ba42ca82b90e761fb408b82c10b2e15cc4b787110e16195433e8847051201ec039817f0ee617742348673103a10441a689f2873b0b0415c81170b2e0f1c50c8341017e0ba440b839d103a104c47983ba8b8b0e9c20880290b2e295456b85bb129e115c22585c50b8e15442ab87050e1e095444a88790d8205042e8442986460aca1cec491057217521b8c13d134d0d062ca82b9104613242cb8117078e28642cc87b9102e0b042b9859304f616442da85b70c0e0d04223846d0ee60bd403d884886830d0416083db07c20ff42098071103a00a41b8808b0ee50dc62b982f5028625da15cc1170b2e16541b887dd05721f5a1b8c117078e165c2ca80b10b260dc42e9839d102a206c1e0841506a210445788a2308ee10dc443839b01161dc21cec52310ee185421443718b2a16642cb81170f6e1ec415cc5230c29045e2cc85950572045c1b887b7101a0e745604371822e0ae41b886770ba6202233bc117057216641b887af058200a4290867710161a060c5856f0ae62b4c26b82e90da602fc31d8a1117e119de1b882b90b2e201c2cc87af022e10442c9852310ee284c1f7834911aa27cc05f84518cf60ba434343718582114415c84c90a4619dc206837113ea284a1b8c07f0ae215cc1b846778572045c2e985930b320ae408b84510a46284c1a7807f05821ecc43b83ef11aa181605f8561908e11d617488f288a3114423a44898ade15cc0c5851d10760a3223ac267022e0ae42e9881888a301fc08b82c10b3215cc228828d03161ed41cec0290582164c2298ab10739114603f857108a1045e15c85970b2a1f743eb87d5022e099c3ed41178faa01fc39687d1058215cc264852308ea1f645098029081e14841a489bd0912194c328891f0d0217bc49380c506be0d8408b83350756270c274824f14d9122601685730faa26f43b1828b051a2bcc179817b0f2628742a0854306ea122423183c5150511d629184c90faa01fc16085710ae6103450980290692246c1b8c6830cf619544198370873b0e7405f808f11a9114632985f1155d0ae615c880e85ab15bc16a43bd827a030a18dc51d09ad0b5628e8a28857316643dc87df077a0b8c17482f505e6) (ReplayFast.packedGroup 6 0xcfa627c81904ce1e1a626c79d1032312e0c6893498930edc1e84c05823230125fbc09917ed17e653687a28b5314dc29e821a84f311342d441e984f207a416344e58bf21392548c44d1521136e2bb84da94d325ec03d8a6894a7143c5294c47889a0edc4aa4c45831a1e4251dc27b14760aca4ecc9d9020d18462d28610988716dc2c84c41898613d261fc5150a421e2a61ec5a31105295e2cc8a5694772bfc51d4983822e260a61dc19913cd30e60458110986f007c00c8360978300545e04af990f220fc57c84c6986b003c1f146398c7216ea619c41507822bc4511843715d530c62088409102130be1a3808907c530b62a9851509e9137e1ed84df0b2130ae04489fa98532d7c3a84c258b4a309227cc01f003a13e2597c2d114d7004446247bd94d61ef230cc40f07f2116c30c48ef810a308208ec879107e048408e88ef053d16a61db86008ae309442b843bb8b520eea11bc195046d00b613d802c926716ac49948ad8a2a2cba353c5950d4d15c628988ac87f715c41fd4a018612280257ec59b15f92146179885093730bd44dc4861866621824fbc59b13ed2c160ca8b049613165c5844897822e225a2c9c5a90b252d0620e8b408c13167c304439d8b4a0e721e6c59b0799251e2cd89469077149441d4a5f82ce297a357c1170d5d1aae08b86aa984f00c40ee4c258b52208a138c2710515308e054805094a7285425e8a52984300f408849198b562462311c4e50a8615041ba4619881e0cec28d88fd09aa01d443040e781ce18643114c1d84d627fa497c401125d2abe31981cc947709ec1588a3d05ae16d45578a3a94fb29fc53e41ab93d225e20bac1750355305e196833309a9302643b8c0913e5305601481ce94d31a7c148487d94c221f45344c0f800a07725f1c51b17c5301e19d85bb0e16193c36688fc98030e8c4e34bf3806203725f1c33b15b613721e6c3b508020f325c7c553171d2bf6200834b13262bf427d48ad831222b249ec5a91279295e41f8879122e295c2e640a180360282512c993144a03125eec333065a136c3f4422d846213da0f7c22d03dd0efe4f183bf10b12f161dc8858930702644c14bc38a4e06cc0ef46b7899613922f4c5e90d6d186e23d85ce81d7186c07548518bda214211bc529046d2efe479885094f729ec3b54b9996be1ec2575caeb16492a860b881aa80f301e45504b8784b22d425bbc51d0b721b3c0cf4b698d3e20d25aac5a308f20d4457883f7026e2c325a9c47d080a223257ccaf90b9d1a0617d858f0b0e0f0c16c868103f60dd25a1c68d09f5260e4c186ae9677180c5aa4b3596d61732503c079140d2c2e1a782449607160c5a94ac1810220d255cc01507bd2ad65ef81a4955f07dc0dc4aab90f2292a464c525032a232254ec4c3138d056e3518c1d02b529ee5af87708273029c09c4a1f96be1e6a508c0ed1421200622c8b3087cf177431581a882b721e4351884107ce15d42e7880109f1053e017808502b603540a7805082b700c40ad80d487f70ecc53d83fa937311744dc438f84f60e3c50f82b295171dcc21187689507205c2118806947b09ec16c82b1142708f40dc4a11829e041a377c6ef0266041a4fac5070a0a133411d49f38a46284a4eac3c3150526fe20e87de937302044de857912a9269e2cb8806933b0d443e6491b87422b5a47dc58d03662752457c1b3055d1d361a388fa8bab0be405f459383660ada1ddc1b3056e078a1a0c16702aa034402881b5055d07161a3815f832e13aa08bc117038a1d640af85990b2e1ee440b80a70682106c0b58ace868307142ea41c782ce055402841c582be045c2c985d3038a269c4da89b91421071608b815f0ba607140e383bb083a10541a043bb937e26742118597100e1d3440941c7838e057a1a0c75512361d4a0e3c1c7038a174c2c985b30a1a149c1a083bb13e622bc2cc87b2915f22bc1dd49f38ba6029c09c8ab9055e0c8c56743bb822e1d541dd873e8683174c08b81c70b260ba404d83410ea6166449987b28683045c0e281c705d2026c2c985b30a4e14341a08933115f166445748b981ba00241ef48af8f6a27d43bb88b9115d24ce05388d48683174c49987550682246e3a6874e838f071c0e2891a933b165c408491b8b2616cc45d850d0b2e1e1440983bb95b622ba0e3c117137e27cc17482f3013609ec37d81670dfe165c3cd41c5822e174c2c9852310ee0ff44ce841d0c2a24cc509874f06920fbc4a888d50e7e026c17487530a42114c51e83a70cfe246c50b81c7038a0eea4cec8770a4626744df4a6d8a8615043034a5581ae0374052803100a128f638685b89457056c04280d48e9b102c3a64a298816101440349fb805603720afc15f13f528462ca85990f6d27ee2cc87a693eb111c22984590f5e2c2c3af49f38b32165c3d849338b321d0a0afc15f12661f7a4eac5251239272e0178acf01b2019400881dc9267045c3a385950b2e1f7449987d692cb149c1a8415f8fbe175c4b284250ef616542cb87dd0fae21dc05387db0a4222bc366870b0b760ae40af8ace937f165c3a849b9883a029c1a88138936b16542cb8814934f16543ab499d97c2284a4b2c1170e8d25460d98676928b0d3c28547c585d21f12473c2e90f85234e40b859b104522fe0d986ac907320e426d48af8ade2cd2448c3630d0e19ea340c46d0d01))) (q (q (ReplayFast.packedGroup 6 0x11941ba85390a821b9440f8217002a208c045808d088e2adc1ef83c10d022054180830f13061eda1b3c08d0ae61f7417182e90f960bcc3d082f50ee200f4058844709220f1c4db8823087622645ea8367020d15ce04687dd05c60ba43e582f30f420bd43b8803d0922319444c87ff0ae60da4237843b17aa041c0af8a3d05b5057e2c6801302bd15ce04687dd05e61e8417a877105d21f2c632880d1046265440a82e3007a02c4248873906d60e1c4e0878b06a228f42b985850b0e13ac271817b0b62243c51187b6947b0c840cb82208ae70d444e08a3d032e15cc27585b10b1602aa3ffc08d088e1ffc3f5873916a12246187827b05b1131e1d682550ad90e6e38785b8811b131c3ab808d0ffe1fac39c87dd07360b8c17a82e905e61dc43e587a111222034229803d130a2d46459881e930b0444194805b032e2d42448cc81007a0c8c194805b03ee085c00a8bc10d6a2f921cdc4c70eae3214411808d18fa197c1cd87eb0e7216ec382887915b21c3c360847d16a62cb422b844b028e05045b544c78fba208c263880d011a108c1ee85810766163c1cd8c85022e261444883e912771c142dd43e988fa1a8c43c83e912762332448c08d1046131c406842307ba16044c288890a1a0f8c19a8479190a036401083a71121131e26387b7011a1f74411898508a632141a883a7190e1c3c36084a108ee0d4c5fa881499132fc446a830f04f61bfc17b8a1302ba2442263c08d0fba208c4c284c705761e2c6428c870e16249444e8b9f103d261617182f505d20bcc3b887cb0f4205744c2810b0f0203b43d6832a898f114c3ee8823011a32243b88c8b06a6205432c815d083a035c04780dd098e1f2c17c80030221322e2298b30991317b45604c8788a616f2642c823011a102c202839a990706445c34a758bce29d444a4c8185f618fa068c1c701a222d2046c08d104529d629d8a4892e72dac2e5489994ea2032046c899101a02344b98b2385ea2c8a4b9c07108a6102c1d38b310d76128423b835112e6255440a8995076610741f84b23810a1dc24abc2f30ce1023644c880d00e21d5c0468c7d08a631543e58a7506cf14244ca87570fba103463e80710fd61ce4417867d0c9e0f5c4ab8a070676207c1b3878b0db614a4582436782fe0d9c4f84a759722193c47c489994ea1f2c1748c8114ea1f2c1368071113231f463f489994ea1f2c40a8823132a01c40438771111211645918c550e0a21e444c878b057626743db4899902a10544ca8117133a25943db886308ee2262640ca750f9601c42dd87110e1e1954360884718fa021c3b8845916a531fe479828a98fb277c3ab4ae991e620d253ac08b0ee201c404480130eae050c17a8459104624bc40a84070fba277c5988ae90c1e1edc061830f04f6169453a4c6585fa11b42328375007a3192639c26d05d20a22534c2f514d131a617c830f012d2e4e0178b929873016c5ea81f702020872610c3c1082e0f72604c26d05950efe08b83be97cb161c16c4bb7889616e25d7c00700cd251e1e784bb175d22f645e89349037206c4a38822956f1ffc3f58739084622cc3ab49f98a362eda4c9c2ed0b75251e2e987dc924b0d4c40a48ff8d9a07d242fc2c910be16ea31fc03d187117de17a87908baf0bec5ea810c86d316dc2da837486c700841b141f58a36135201bc1bd0e5a1f3c0c3825105e616ec32287110e161c342eb86470d9a1a4410483690fb6147455b8c69149229bc5508c73158e155c162805503ea18f431f85e10bee01dc01b436998121f7461f887084e301cc13842a18ece1a6404282fb184108c6264892483d723fc2eb41c183d60da2022c09900fe09ac08b86970d4220fc35186550be62f941508993051a03140618c050462015c022834b0c5a07020f3c11704da2162070c2c9058e038407181e69173021c0ae88b88a67251c4218b6c82e708bc16382c90b9a14cc0b9806b03e101a61178303098e245c16385cd00d205c44fc4c7b897a2302550c20b06fa13720e0c1c115412b4614388b08f232b442bb87908aab15540d084fa98f3009c63bc255039d31d62a18541146d07260c381c88c2318445884c7398e61f5428e87bb04da1d9c0c581bd0e5a1f442dd8ad311ea1c2c3878a67155201c45a086cd08461f5c52484dd14de135c19a857507c6111c2eb84690ec601dc5cb80e509061802639c76718e3062c5f14c6f88ba16e4387807d0be20f5a063c025028e031a636c2f3177d305628c8c149757045c25e8513175628b2460c8c1051d250e4a185b898d716d42c84c698a3a2b82633c307059204842e74c418a9e3102632c1fb0dca08725eac2fb00b607dc5ea49c18a522702518c793144228c2631c5cd024e172a55bc5bb11e62adc385422f860a0b1c11785cc98bf0bcc62f4c618b4a222262fc8f305212e562bb831a925f105459248bd917a24ba49fc84110f2279c49f8a15149606641a4830108ee2e5242bc841107e154c28b81a310ad2bee13589bc81b32bec06c4c5d825a02b262dc169038e175a0e8c18b03a131660d9893d0b1a141a37ec2fb007a005c37e81fb042d315e1a383de8d6f150435b4c5592de1a7c4234c5387161522628c809082a20425fbc46d08ca0dd2574cbf710692a9633c835e94ff29fc0e781a115d11a6e207833b0a362a9426a85750b761a6c30c433f80fa) (ReplayFast.packedGroup 6 0x103c03c84d5012615d438583f90c9e113430c4079881e0cec637876d0e6a1fdc3f3869b0d921b4c36886cd10f219542f8870b15222a2408b807f189e0bcc17483d300f2229c05f85751022168c36d87b316f625640c2853b106218f42a8853503de1732049c40f0b7216ec2268a8906761cd43f387f70a3624e449a84d5153205ec2ba866f0d12186433986a10d3a17cc33f892506be0d3403f82810a76024c0624925804200a43c3852703ca097c626469b95b61a6a35fc6170d7e27c21d4c0250751244e17a897a92171a8c4208a9684cb09944cb488785ea01ec5b4897a8dfb11f4443404d8f020144026832a85d7022c1a380150012151c3d686fc81c30bac07048fb814e2b3a469c2bb1069232e264852309d123261788c1a917f028c21180d68947120453184a2917716c439548b984a2159a45bc07b115f0bd441a489988ba0204277c2f5170911c6229851b067611c42ba8942846313bc64440678462019a449cc5900cd21de2778a3a90e7295c0334853927a019a05cc0b900cd213e5e18066907713bc53d423789de08da411c9f500cd0e3e277838e903f2324033481b9616019a40ac9f300cd091612280668b27164c033480d89de234a3ffc87300cd1fae47d80668fbb254403347cb917e019a3dbc4ef13691e86457806686830d04033478b9076019a1ddc3bb00cd1dc64a2806686df0dbc03344898912019a3abc4ef14251ce645d80668cef19dc033472f945e019a123c24700cd1cae50d80668df7232c03346858d0a019a37ac87700cd193637d80668bdb287403344e789ce019a2ecc91300cd06d60da8066836306c403344ff89fe019a2adc55b00cd06ce0d980668a5b13bc29644fd89fa019a291c52300cd169e2d380668b43168403345258a4a019a293c52700cd06e627781b8837713bc0dd450b8a16019a282c50500cd140e28180668a0f141c03345018a02019a2aec4ef0ab91336266806689931324033452b89de14aa1a8c4ef06a111c6205872e88770afc32643c9889a31221cec3ab0ad50e3601488b686cf31044e342838c5221e432a808d8792211a041c2f30b75019e40d806718fa019c04187b705761e2c411808d088e0a0c4068367103e227440a8b5316ce1ae21b3c40b00ce02342238b9f0a110a0e1a882831046108c0468491102a26545788883014a2c32141c3a7011a111c2028bba8107208c0468083083a205422382830d762d4a141c08d0106108c406841d102a0ed41fe8067088e20cc42283d1050616f2041c367073a0e3421d87dd010611c435d877109a32114395447186ce045c2d2839d071a10ec4ce8815080a242c45c86b90b1e0ecc1f4443b874e019c046844709222034238840b173e1c2c375896f0ada1f2c3ee824b18d10e362d2838c86cf16941b3838d8a1a16ca1b3c3a706a21f740de85a5011a111c24889570f4232243e582e912de1c3c3608083101a04e4492408386a20234223838c80cf023422383670eae020c3c5882309a2019c3db8c25187e0e9c4ab87a119121f72033c7dd04d6019c04684470bda020c03388230f160d9c3ab808d088e1244429828905161e840bd80710876108c2de870f0d822d4c40a83c116a910ee26882f706ce1d5c046849108e2269401e8107142210ec3d689b704411346041878b00ce023422381170fd61ce43e5826d12de31543828711107e18a443c865510a60a2403487cb011a111c4b7870f0d820d9c3ab87b709a20d441c6c7cd071913461b387571046019c3e5808d088e3154038880d0fba26941a98815083a26aa245c32b04961eb405180d512be0aba1e4c17305110da6427818d0bb1020e04183c91019020e04183690f960234223896f0e1e1b041b387570922208c44e8893086e122a1e4c08306d21f2c046844712de1c4432a8c7302f61c2c327826d00ce0d9c3ab81170816208c44e8529102a0ed44a386f48107023422383670eae207c41183c907fa108c20e880d010620521e4c08d088e0da43e5896f0e16207c388865500ce09b463986cd18aa146c1e484d111321ffc406489988162b223ffc08d06ce1d5c22383690f963154038896f10460e9c1a8870f0d8200bc06e813d094a12a423b84050ffd0f26038808d088e045c37a81f507660f2419a83df10190da61d383691132023422380670f42170c38786c10e161b341b387571046262c406840b1896128440f889d08fa20524c5c8230fba242e211808d08ca12444498987026e123244cc08d088e019c2e1870f0d820d9c3ab849108e2208c211889306a210dc2468137187a122a449c08d088e0d44578838d96a620521b4c7dd00ce0d9c3ab889306d205ec0c9881f0a361e421b4c25f05ee02342488221113208641c6847303ee0da421d81c712161c0c4c58c270f01224e17b83670eae0234248838b06d2064444c8473112610ec2a2890b046e208a44cc25f05ee05741008085007a2762033c3670eae1f74591808d05ea1dc4171815d05d21f2c17987a1007a041c21d84911422019c4db86ff0f5a0e2c1ba81fb042e001c36140678f5a00f4046849118ca0874110846f03ee001c1c1806700a115ce02b84a886cf10442b9880d06ce023422388230b7a1c3c360808d088e0d444468b5308ee1ffe57888148ae7197c1b3c08d0fba0b8c17a82e905e61dc43e587a1007a15cc1c58367101a)) (q (ReplayFast.packedGroup 6 0x207417a82850afa22740d488110d362022067c1c7035e033c45a4285903a15f4142836f1012250c40c842988ba0bd421489f8850b1ecc2be8285046e2062142c00105ea0a1234dc08117590a16135895f050a2e222bec0010ea62dec3a980f7017220742d282470fb20d4417a825f0a2a154c2be88090d3620643cbcc33115a204234dc11701722b8c5b28c5103320d2c316c98109f515f62a9851501721f6412f82f5022e10a43fb87e70e6a117434d8b8b166220642ba86d714ee2d92214c81d085220241fe80010e720d442be8753186230cc5bd457d87fa10a4404873905ea110440883c10b46227440c85bb17de1c12220c7390a2a0bd408b834b088222b440c444180021ce40d487b30b76154c42a8705052a2532214c3fd103a10a420088108853020422e82f50b462b8c40c82838b860806385864f0d9a03ca0b7c25f0fb103ce19d83d50aea07d2000c0010eda03cc3e382ef017206f410387e70e6a09b44de880902de1c14388812b108219541818305108e31cc3d9807b00ee1d4c1008819030a0f9c4f3836f1039080640e81a98a5231820b7c0f313161f1a095c26d022e1c14141871081e71f6405c82f7000206a4079830f04f60804095816f00a21e5c2be88de825704b409588c684031f64000876d05ea059c3a9807b103a1f64187827b10a604f42d28bf10852066404785bb0e0a1c4442085f313ce030c40c83fd15c503ce0d480010eda0bd43d980f30ea601ec57440f380021db417a87d901720bdc0aa81c7064607dc16b88f301721f6417b826b00021db417a8ac1106a0a24404807102f62e1c00780f3120e11041f041a9903a1f6405c82f700021db412f832b061e1e043d98afb101206a4038807b0ea6108c0e541a985ea2ba2000c0b90fb2097c07b82fd00021f1c0d482cd065506a605c82fd00b62f540808c828003000431487051315000613682e904021d4c3f3873513161c14388883f108221e432a89ff04e2211c63988090fa620640c280010c5a20740c2817b04da0ba408b80b90fb2097c0de82070fce1cd452e806903521ecc4f3884e8fa720743cec5290fa5080605c87d905fa03dc12f88eb04020b343e383690ccb01c42b0436984da0ba418080b905fa081c3f3873506d200ec3d487b30c72111c08580df10bd18e613682e9022e25bc62a839f0e0a20fc314887900d10da613682e90222041c22380df0cca25ba1b3c085007a1bba1abc1fb0a82087a140cc25133d05f60be81cf0046179a0efc3010cb9072e0b38bf28393059c32640b9903a02e446287b30b4a1e7417981170fce1cd40e4881903960ff45f0841d102a056c40841cb85e616cc57186f50a1a24f20e4c79d118a1ecc05c851b031a16941798b890b762f8c385870d10121b34348888906de2d0448a8787069e27ac1ab81ca817323143d9879d05e6207405c81df103206340e488190ea60b043c38b890e71077e3d9881d0b4a1d4c0ef82c115c61e1a0efc81d0ea60bcc0ef85290f0e09f60c382510c7228220efc81d119e1eca0e4c18d05e61e4428e850f0f0e06cc3ec8bf1177e09b43e340b9903a16c41fe879d118a20743a987b305e602e440c818d0a120724404828100fe0cec48686d1174217c413e41c98b4a1d4c1798415069e2b6c28d818d05e62d2c26b836909760b0428381b30f0d02e640e879d118a1d4c3d981df099216941b383e5069e02e428085070f0e15340cc82c104a214844e281c886cf13242d282f31022314403f87d90b76205438883ef0caa23543e38989030e1e1c0d9891c83bf20741fe879d118a1d4c3d982f3022e1f9c39a851506ce05ec0c387870b76154c5f5815b0e0a1c2c1258c511082193c0ef807f109a29da1b3c81d0a2a0ff42d2875305e60d9c628807f113223d43ec876d0f8e2fac36d82510f0d0d9e17981170fce1cd40adc34b0a2a16ec2a98beb0e0a2b5c12682531082056c1d1836692fb020422e897c918b09ac3ce82f3118a1d4c15e881d13222efc40c49918ea60af413582f3132223cc48449918ea60af413582f3030e1e1c29485bb0e22195414589ff00f620243e9876c918b20743ce82f3118a1e1c4798998918b1e7414988c5103208dc4a1c6f517c22052462c18d05e62e24179894290ab14a42dd870510f2173450a854d0b421ce42648be10a011426417870b01050b4e4228082859b1db43c0816105f200ec2eb82cd020e0b4446289d3000e2ff2166c5d7088e1db43c0830f0f660c04042808b0ea6264413582bd103a29ac16682d30a1221541c589b70a8a16e421c8705107e21e44a58a15132a13242c84509857a09ac038817b051a20bc28445d78eda1e0401d816105f2044459785d6935f1b943d6820f01da175a4d5c2f5027226965d6881093471c140df894c933b028c56749258a2e0bcc492498b85d216ea4afc5bb0e0a1c4442088790caa0a2c50a829513cd254659b84dc928f0ff420e89af1021251637a8be10489250e1b78be3101114d628b82510aa628fa0e5c2510d0e2b8456e86330a9a12ec29a81ca927b1e1c492c25117d51d362c7874c914f00545d2467f8062036a18ac5810b1e071c0b383150f2d18f61a887cc8c331e0416d45358332142a0e4c2510391135619087f501460aba1afc0a300a10a0610384cf189907be4d182b0812706c402840798676146c39a87e70fee) (ReplayFast.packedGroup 6 0x200c3e88519072e0e4c08b8a610e3e1c6c32a868d09f606640d187ab17e21efc174828510f90bae16680010e960e541cb83930722045c175877f082214640148361062f19e443c85ca85d7045c401800106820bac18b87ee86830e5c1c983910a1a14a43fd84bd161d0c5e30a8b5f0fe50bae0008411072a0e5c1c8811708a6228a166c8030ba61f42142c3970726045c14284fb0aee0d72142c393072e13d2130c26904da16442db80be841b1a0457641b98dd6159209dc30310e502e66028b7280f317342e58309138d00063ec813b017206e417182f505d21db43e3808b000226bc2eb89af0c7e054402d8c3905d607dc35a8be507c1000605c81b905d21f1c17a876d02761f645fb81fb0dca0b8c01e8217000e16d444887b3088e00043c3820d1032147404580790fee1f9c39a85b90e0a1c44385883f0caa18ec3668a6f04b61d4c0ae8a110d85096e135818b022e259c50485dd04aa29c4540420d827602e41068bf703f615040cb86e5043106e603c80010f0e08440dc8818842314740c58790837306e405c813b099220742d085230422302c3954211832e1ada106c13b0172022c17b803d130906e640e820d0fb206e43e3821100021e1c28b81170aa6088c40c862d02760f1c1a4834b10223144308420d80021e1c10688190447062c5c4420d8fb204ec2a981b90f8e084400087870a2e045c10684470b7a1c144208879149611dc27d834915e20d2c408421180021e1c0cc81a317e21eca106c13b084630ba0dcc8f30371073e2048b4e83732074000878700f231cc0bd813b04da2b4c40c81b90992211c03880b90b42148c35b88890ea601ec3b68bf708f20d3c39541b980021e1c03c8c7302fe211c08b851703721a1c03b86e90e2e154c52e8a15060e1c2412a839c837320743b680010f0e145c03c884700e209b408b87d9027602e41068223049e068402d81b90f5a08443188c15039e1d4c01084230d7908463148879045d083603c80b9040e1f9c39a820d060e04ae09585ba841b01e40008787041a2ab43d9420d80f2211c038813b00021e1c639876d0fb202e43fb87e70e6a08343a9815d117e1eb40dc420d8a2e05fc568825517d506e605c82070fb22b0c3b6807906d20caa09dc1b90f8e02e43ec82f704220a143b682610276083461c832a841b0834372413b83721f1c40487d9050a02e43b68211103a0bdc000825b0f5a1b9419480ed041e041c0428753027617b4627413b850a1db405c81b90f8e20243ec832905ee1b9410787ad01da041c042875300e2044c1258261103a01e400087870fee1f9c39a85170eae2fc43d9826b1402068c4d8817f02750a1640e811710121f640dc87c700f2000414287868423207408b88090fb206e43e3807900021e1c108876d050b11744de82f501022bec45285770af22cc43d987110e161b5c5f886550c9e066414883d502f6062c19a88191196145c27842118fb206e43e380b9050a0844372428583721f1c05c803d10121f6407b826105ee000419587f111d607dc3a98217032e313a130c0b906420b3212dc0b905ee2f3209dc25b0046073c31888571556023c23b813a84b7270c4ae88570c1a249a0dcc81d03721d4c40487d900f200043c380b9040e1f9c39a826d05d217444de88190eda2b0c0ae894313161484556871102561ecc32a863b0602211c038848a8373202403c813985d211d45394079903a00043c382bb0f6616943ec82c10ea602e403c88eb02ce071c3b687a9027220240dc87c717e208c40da413980021e1c160875300f223ac3b682f508ba020409c8819031614740b7c969170104e60008787103a0aec3d987d905821d4c03c81670f5204e41a086f482732074000878705761ecc160875300f223ac3b6808105ea0d444d285a5083a04e203cc079103a00043c382bb0f6616943ec82c10ea602e410386ff0f8e05bc1958ac30372202442d845d01021c4438586550c9e26244a3818b10321bd41a889aa8373207417480010f0e0aec3d985a505821d4c08b88890a1a06e440c852306a2154c3e688110696096c15881990c59096e0008787103a0b043a984230e9906e628682e904da045c00087870172081c3fb87e70e6a062c2dd88f313121c1438580770c5221e4366822f09ba292453781f1172e0394604416f903a00043c382bb0f661f64160875301721bfc3e382e904da169408b87e70e6a0c043d4805302de222428681b91032062c2dd87050e162d0431488790d9a204411785cf09ba292419c89c6837300043c3881d05821d4c15d87b30b4a222417481df0a4505be0008787103a1f6415d87b305821d4c05c86ff0f8e0ba4404816f1032077c4a1416f80021e1c3ec82bb0f660b043a980b90dfe1f1c1748c7080f32074000878705761ecc3ec82c10ea602e43d6825b02aa028c18b86ff055e1f1c17481b9159e108c5f0880900021e1c40a8c711031000640e816f04c21d4c00080b916f61f6412f8bf116ca1f1c40c807905d2202414285270f950a1640c83510f2d05be05c881d02de09843a982850eda000405c820716f61f640d781b30b4a2b0c02d86db06561f1c1b3c30105d21972130c2850eda02e410382610fb223ac561832b059a0d9a130c16f01710966130825900a10a1634d881901ee0a1440e824706a215f42148809084630cc22088108d37))))) (q (q (q (ReplayFast.packedGroup 6 0x16945718ab916be201c238881283ab076c0ec81d502d5076e00380ce83b31fdc06741d58556205a068c0d101ab033c0ea80310f520aba068c8b5038e034406a41cb96be201a068c011019f03440ec8199035e072c06781c703b60a9403882ad050a0e64042877305ea2eb2156c0d103b206640d781cb019e071c0ed82a505572d7c02442a58092205c04285a5050a2b8c3b5881308b22d120edc0a70cfe0b520e5c1c703960d7c06b41d989aa076a069c73b0fda10040ad40d187fa01241a881d901a20c043d4830f064200c405f81dd03ca0aac15685b11456297c3b9807101120e6422a842705ce0ad44aa871707f5034606880cf009224ac1528199056e023c05180d307fa1fd40f2850d0b62203440b834b12161c145d4832a856f033c49581d900920acc2d28b5f102d076606883fd00920c5c20d83410f6e205c407834b0a2a154c0c4869703b20a940cc81af15fa023c15b8071005e035215bc80f076a0f4422e814f0ee50a9626a82af01a607720ecc04906021ea419086a70062238a067c02f03b207740f280cf05520a9419580db01aa16c415b83998112203a15bc07105c6078420d8085102e2eb43b942b588ba2cc20ecc7f502aa00bc05180d50dba160c15b81d90b1a0124044801309d216542c182b70332097c0248553056a0e6438b8821083a0c5c56c88128733211413d87f2856b01242a98b190dae1b2c5a589390f3101260d985930092076e01781dc8093164c02481db0f95033647a80be809306cc0668919184a0ad43f7816700920eec293881f02f6164c14080150022003437680dd075e157c1b68373073224841a084190212208440b880f0ee6020445e43af82ce03741dd8527036630943b883af07320fb21d7c58b07060ebc1f08426819b1fbc0b380cd014e1fea066c7ef02ce033415387fb80220352066c0150fde059c1dd85270b261e840068997019a1fde00880dc819b03341f6842707320e0c35a47ef8776149c40f817b0b2606cc612864d0f5216342c787a1002a029c3b8854d0fde0cac1718821002203740f08be30682203a3f9c98b0f911fbe05383bb0a4e05ac0ae80cb01a20f7c08b8a290ee6203c40b847d08aa0e9c451415782d2055c02847e7965615f23f0c08b0e791f66085800b02191f4e0cc8299162e141202bc0c300ae03123e8cadf16590a060d982808f8f0bcc32f45c9831a1e42227c11712e90fae0118c7685ab16ac3d489a90fc106262a9884107d6236440284fa82c7058c02840e18f020b6202ac8790c520bb40c482510a3a2b1c56e8bcf05aa2a7c5378aa115c215dc2ba805514ba319c5b585f501c21efc22785c908691efe07180e50dc91ece1a785008f5716ac49f479786d60dcc2a2415982b205b4028478786ba03723bfc26b022e227c609476d85ca06344c6864507460eac2fa439f85ea11641cf475385d60d3a27acc2509e912e603d84b88e9b282450289f08e9717842be405780ae197239ac3b508020f4212dc2bf1559070e0e1825a82fb070c0be472b838629d2022c1c3008903860e180e08e13070c53f46e5838620c2050c1c301411b0e0e188608b13070c2c441498386052235ec1c310551a6e0e18b968d1f070c459468d83862582344c1c316f11a060e1883c8cdf070c45845f5838617d232ec1c3138518de0e18a808c5b070c5384611838622522edc1c30bb517960e185e48bf7070c33745eb83861a3a2f3c1c30bd50b760e182dc8baf070c2fd45d3838627ba2c8c1c30d1115f60e185e685bf070c16f45558386257229acbed101d13d60d987fe89730b0412881870c6e2322221c44301e910f605287f48387070c40143db886e10f41ed44b787822baa034c59900d101e62cc8078896b166457c4045857a0112259c51b180d12c61608a30895f145443844ad85ea25f21c6c51907190f9e00e83e689570bcc622411d8b320472248c5950a690ea620883a8891f145c2aa448d8a4231e2063c411018d122e2ca8c2c84cb059c13244738b322a4a237c2bd183911ae23289d488d3012462d4467858a2722213c491084d118e248847288c31244237439989220e62220c491091910a6248848e800312e4000416982d200020b6c16d0001054e0a9800082af055c000415982b20002212c46300011086230800082d705ac00044138826000220dc41b0001107e25a8000883312c400043af875e00021f6c4b700010f562578000873b12ac000439788ce00021cac46b00010e4e234800082c7058c0004391895a00021aec4b300010d062108000862f109400042eb88320002166c41f000105960b2800080cf064c03341c3822e070c3a582cd00020bac3bf8395072e0c5c1c989f083870bac3bf81c3022e250c3fd851d072a0e5c1c88ae485d7070c08b83410e960b3400082eb0fde10341ae42eb859a149c2d083950726302c30a87f318620bac1f6808f01321eac0d982b506d3163428342eb90d20baa1aec2cd0002114c54286b910f229821a0c1c306de1fbc08b82cd0002114c5b08a608387070c1a087fa85d71c6453042858ba600020e1c2851006070c3a587d10ba6277c00041c38fa20a141cb8393022e0bac3bf851714c221f438d81c316850bae401889d06ba1fca142c80305d60a143bf83410ff622743f987d106bb174c5af800086830e5c1c98391022e12f42878b0e850b) (q (ReplayFast.packedGroup 6 0x1e54393879f026a084417480bf04d2183c31981cd03322fc43c78a8f0d0201cc2e9843a84d3148441686cb108a259c537819f14922edc34d42138346113a0eac5230df5056602283d2819b153c57040218f46033401087990e821e8c0ac879f031f2ef44a14159804211c43cc40218e82063c3d1815900421e4a0e0c5bb03572d6c3864021850a00840e08285084616b41a88a1f10c6220c610813713421102010c11708461dd42d086f511121e7c09a850d074e07543c782bb04d608442fb82e30eba05744c380dd011e00840ef883f053e0c04195824b0355077e3648705033e21242dc41d58b42222421186f50f3e045c5a0879b08fa1014383844707ba0f8c2c783b3066a0fa43648914831f021c3ae82f500e21e8c21181590eea1e4c142845912f61c1438888790caa234c3c785a5111214340c786f50f3e04d460f418f8aa618f456c879a82b305643d1818f0a521e7c4b2850d0f260a142a98595074e287c2d1841d08e21e6459e8ae4831f1e8c0798159031e11c43cc81c18c2a287a0c7c79f02b21e8c44e8a1f01e505663d1815912861e7a0acc7a306de1e6423880f38f460336142879280ab0bb42dd87050e221c2c32386cd00a903063c681d5019a0ab43ef80c101e606bc0cc815882e3163c2c083c118ba0aca0acc1170eb205c418787f10ee60bd40ac82f70f4616ec382880f0e761fb41a883151666205c50c85ab0826275c5554159865607840ac4171822e02fc17485bb0e0a0d4428a8553101e210455584fb08ee0d2c40b8a1903c216ac20983f082132c9c2dd40f3835e06643ac81e102b2034c079840f00fe1cec3f68c4702121dcc17e87a30baa154c03f835f13260c1418388f50e0a1c2c386818310f2193c3488a4b02e2116c0c7861104a614542b3418f898607020b8cabf17b617a41d841098aa6045c15a8b8b0dae15d428a84f681e7034c0ef832a81a70b8c174832b061e02fa060c2ad0fbe075406680f3101e030416a8759055e0ac404785ab102e100c1da80d3071202fc58482e902120bf44a9877282130cac0b28b8b0ee5034e15885ab102e1e8c179811701a5030607981d50a6a203c3c687df055a03343ac858d04f61ab4453850d081e09a43d482af073214ac0ca81dd09d60084002800302e2081c04780bf13161c442f980c1027a0cac17f8109026203d41b583730a9105c63c682ad0fbe229c06680f3101e075429a827b017e1ab43ac840f0a1a09a43d483990a5616340ca84eb03ba000c0028021099e0abc04781170e761fb43d182e905ca2e0c2e089550e1e1c142ba83b50772247c4208817031e03046118171027a13dc195854d04260922172c45308ba1dcc0b282fd022109a613d80bf04d20d9c4b889dd10421e8c0bd84bd06760b944604399888e1d644078535081e0d4445386ad04f602fc2c1858d0e761fb4157808f05d214ac0ca81dd09d600845c185c112aa1c4438583b5076e0ee42f9864f102e03041eb813d066e0cac1cc87a318a6060c29886e4873329b417e8ac513410d9e0ca89dc81e71e343ef82ad019a075407982d5861e078e1b380be81e70b543d181e30562163c0c881dd000a002407983df03c20d720f1c2d50f460e2405f82e904da0abc08b87590b0216ac40b839905fa1dcc03d83af07760fec1ae83df066a078c19a80210eb210241f643fb87761d643b9807b102e0e2405f826d022e2bb41f0833503c600841fe83ed8a2a0d2c0c48aa483c707740f1817b0326143463d88208777064460743af880e1bf21cccc5d06550e2613d82f7133e046e08d86e286bf23444c942d5856e208416a82f3022e205c3ac873b0fda0c56204815a85ab081c2d583c1133e065405f81dd13161c1443c8a39055e0ac40548005068e27742c6805109d60f8462985390a6e092215bc18d05e62e22156c24b019a1e343ef825f0f4614541798bea819b03343ef40f38d6a004460740cd8f1a075407987a30fba0a043ac80bf05ca20840c6826d127621e431480bf05ca208408b851b0e7603344798ba1045e319c129807b0ed90aae266853e819b208405f826d022e1cec3f682ab0b760334260870500e618a443c85e1045e319c2be41db8ca619442f8883711f903ce14080bf03661d6412f81db0a4a208415687a910a609a42c7819103ba0024002800301e6088417182b681e70ab43d4885304be06cc0c881dd000600140ed80090a4a2084157858f04d20a0405f87590f2e0ba449080f3056f0bf43b9807b16660ba44c587110e16195414582b7101e0f7c1ae83e0856f103c5cf40f3842e14e44c583750e160e2c1c4864f0d9a043c407853501e611743b942ad836625c2155c82109ae1b3c4c542a58b52157a0edc25f0f9507662838505099a157a0eac78d00921f7a0b4c0850ed104be0d9877081b700c40b480da81ab035402489bf01aa029c01780db03aa272c09781af08d201420eac0a712561e842c78351126d035602487d681a300bc5cd40cf838e0c8c12440cb86a61daa051c16b06820372024c0cf0092029c45a80d5038e1fea024c0cb01a2033c0ca8821102e028c3fa817b009214ac35681990a65032e06781950196012418b8b5f0196034405187f5062e033c0bd80491506204c19d84bd0a22136436886cd0be21c2c498876b18d21f1464340cb81a2033c02481db03b205ac18a80cb03aa) (ReplayFast.packedGroup 6 0x27e13b809e845316ac27b414d8ada08a42b2412985ba18940a640e1802a1ad41f0858701c1049643c84810616049408e8a6302510db61da80991296100c4f6432188ea31ca183c26b18d90bde135839e856f14244844275959a31ca139c403144909062d187d68303147404c87e5057e0fac2aa8181005207320f7c25117d1064e0c9802080bf114c1e3811703de1cf4120805f0ea20ffc1da835305e600840c98b910c9e0f441e7827f066a189c25d894883df114c1e3831d05ea16f4385864f03de24b43aa41ef88a60bd42de870d0d221c2c32783530ea2168c1e3831d15c60ff41d38b8507ae05ec19a8b571195017e08b85a30e9e114c3a3872101ee090457183fd074e1c1c5de85b908ee120423d814f102a1c14385870d0e1e00841f7862910f2193c34886c111ae07bc503889b0e8609cc05f82750ad2017c126814884eb04f407b854d0aae1ffc0a481b100a61e0446e805084e70bcc3a48721060607a42ef885e848311c43aa423d92ca185211dc1b500a107be27a8c2503661fac0f7420388ae16e20ffc27306060b1a0cec4c5033a13c20ebc453135a27c20e9c477174e228a0bec5370a0102de20780b717a5053e294825f0f16064c00481e4826f114c2dc41338b320c2c316868104e904c619d83f90b7215d447f870a81eb0bdc01040ef85320fac2aa402b80561932034c05b0852110421b84b680b7055409b8ace80671b9c2d183c117dd005e2a985170346167412884910ace0c2418586e70de620fc31d8c0d02f900360de84bd0a1e0adc00684670b761c14386884110f21a442a985950b9a297427c830705d9003607b82b700d2008417e84cf0a0a0b1407a820300420ba4293800d002e01240d986ad16c60c84194866d020e2bfc15740178a0a080c16280f500420ba42a38133001a264c3888655006606c402d826d174201c437781110656111c00b40338b42149c356882316c61fd412e823b181605442818107022212ec0988447029e0ba4010811704da06345d9885116e22df43a740178a0a1fd40a881d303ae2ecc03881070222005c077838706e900362938033000600340f2824b031a1912099c2e90042168429382c5099a07fc099854d0ab609040198003001a0794125899305d2008438886470479090602d8285058a264c388865504821bbc088832b088e092c1d385be826713341b9836d0b42149c16285010a0614fc60581b111d2016c3a9846113261c4432a86470fb2110c099832b049608f40198111048301c45e8423d831a082a0ffc24103fe08f428140f584be00f40c8852f01e9080e10182b70042097c01e81910a5f17fc4b64203858a157407a802105d2080c1af8b8f02120c0412581990656092402d40f584be00f40c8896d10fe085c3cb85450096248c1c580f503ba0014087452b8aa60bb2288c4710ed114163b9876f00d3146c4c5870b0d9a01a428280211696091c3af82bd0e7a0dbc62587688a0b01a412f820713161c34348870510f218a4174826d022e1c8c0de8c6714ba0bb42a982470a4e1d7c15e80d10e7901a64c5870d0d221c4432a870510f218a441f82e904da045c3b28723037a1724639828b18ce297403482ed0ebe154c12344f78826218a253c7850e7e1f343c1422d845a12a2216c47b0b9508b621684a682c708d4116415382a6058a279cb1b0eb1136624d875889ab146c213446981821ee2213c18d09b910661d5856c87f7116446143ed878202ba1f3c3c108260f721edc56504521af21ddc0250aa90e660348c7284ef09dc60842ed8ace0bb42b2405d80ba2a1a1b3c277178904b60968050862b14bc3d9430593c2159c2b2822705db018435e429f90a630ec158426f833227940d941d188262c9209ac27107ce09bc27940f3899a31aa054c01507c50086054878f01e6008415e8793026a221c3ae413f8a2e241209ac0a9004203cc05887a3026a1dd409f879903a2287c1a88b1083a302a43c78021057a04fc3cc81d10f3e146c3d180f3074e045c2d087390a4e1054605879b08fa260c4368ae5060202fc2a682f90a0214142c2858d099a158a0e8c79d0f4504fe3d180a90f1e008415e80f308a601fc238879f17f22a9c440817b066a232a09ac7a3037a04d409f85a305d904d6054878f00420af40de80f30e4e1e7c09a851d00520a7c13482550c660742172c1a3145a210c4f3413f8f4602a43c7826b00420af4500813f0f3206f4079841100520bb420a83c105ca01c462b42ff826e1102176c0a901e61e8c50f881a85cb0af41358117082a1bd40d183510ff2195a09fc0a90f1e008415e80f30f2a1c9c206807f055a0e9c487817f027e155415aca0b15be2af209fc0290a420af41358117018a195c30981bf142d02a607980210f46169415a80a90f321e4c206845305d2277c03f82f5017e1d7436d88d5027e1dd2054c0f300421e8c15a869913be169417a875d05d202fc36d877517e21c9c054879f026a09a40cc830f0dae18cc4f381f3036a092c3f842b5856a1e6407980210f46277c1d380a90f3e146c108898d0f222b5c3ba824b02f6154c42740a98f46169407982e5143e0d4420a83c111062bc4054844107b6004c62b42e58b4a148c16ac4c90dea302c45d85010a6e0d1c37d42b581e600844ef865e855b103402288f8853f00841608521005206f407984110f46))) (q (q (ReplayFast.packedGroup 6 0x1bd41a88af108ee016c52584410e2e26844228b49122600ca1b1c92901b20d8c21d8239847211fc249c459006511fe043815d168d10ee2dc83e98e1e1b045a943638f0a204c37a836316ba292a1b1c6f50a2e154c1b185b90e1a1a445fd436388b208e424a849300660cd4470808702ba1bac06e867d06c5036606c83e8847b08f457843e98b7206ac1b740d98092111c22c8033010e11e401780d8878f12f45ac86e90d9621140fa85b9066a08e6223845907c60836043803282a70e4c17d820d011600f42a283e302a6005411c43c585fa00ca04fc7050e2220fc32a809e85df051c02c80c885870e4c01942a7862e1ce2134c57918fd085e386869103bf0944527416582ca00ca0ebc2ef0b7500ce019877283a7085c2b38225044e1aaa0e1c16b07fd052630189f1029102de3a988148067074c3b7876300661d6c35880b703860a4c118821103be2f8c3b441c383a61dbc3b180b700661d6c3af82bb04220a144e482e3078e11c43b48a8b0a92111c61083e315ee1c540238b1c816f075c019875b03a61dbc28e86b10e7a0b04134875f038602dc3b4426980661d6c0e9876f058208444e487630a3a1ac43918bf103320a140148269155d075e0e9876f0ec600cc358875b17120b9417189c90ebe169415341d380661d6c3b2872303ae074c3b182c30ed6168c20e8351050a0b54047839f014e1d7a1cfc553022e0aec1358857042621bc37387050cb6130c58982030e322f642e542d587ee0fcc1e2805b08810b0e0eb83e50ec620ec14241d38ec6074c14242a9849e19720e9c1d705521da42a9873d022e0d4441d83a70822168c20a88630782074a154cbbd03ad0a9e5f8830f04f623543ab891083af00cc3ad8523054e250c39e876301960a141a48c0b03ae1da2153c9430e7a1d8c29185a1054e0b543b442a7850a00cc3ad82c1048f05ec5fc41d182fe15520e1c73d0ec600cc3ad82670ede09141a481d7050902de019875b005209ac3b28723016e0b3412386590c6628240e6825503360a9c22381d1033e070c36941d180521d9419a81d107c6174c3b58071081210ea153c5b90e22070e32a81c2848f20b43658845051a067c43385b8816f09ac5008029074e1044134868f0c1e1ba42258457151e199a019c763050a02dc28287610ede00cc3af85a5048e0c3c13d829f009b1b545ac4033816e1dbc2388769009a1cf4545836f107600cc5ac404d852602dc282876f08e21da408b87610eca1c8c05889df0392097c07a804d08fe1daa026c51b074e0f945af847d13060d3c2d085270d1e2b94185854d0d1a1a142808053036216142c6804c816f1d8c1428763054e1da405b82f3029e0a9c5de8768854f14a40ca8615181620ec065c5a109921bd445d817d0bd902de0ca8453019616f444e870b0e1e1cf41d3867d0c9e1b0430b8bbd102a232c1a48335016d07264ef830682cf2b2c2908a29066615bc2bb8731100e16ec1d3847d0e0a253c383862910f2095422b844b18ce25ca04bc5bb0d9e0c6a015c5a10b66143404b87110e16195436684d7005615dc47a8ba1017e04661ff827b0391025e4c580bf04f619340b389fa805716842d9850d050a012426e84d7066a12ec08c815d01ae0374053834f058600ac153827b0552026c28582e90a9a2b84125825105fa025a161c78508e20e9c23e84050f061ff438341198b4216cc28684d7098215dc2678bdd05260a1402480b102321c943ad8077073e177433182c2823316842d9850d09ae13042b784dd066a133c5ee8a4905260a1411882110b760fa4382870d0e1e116403b808110f21a4436083a7131e0ce40a682550a221cc42f0869b17b215f430d8119094914461ef858f0c9a059c61543e983be1442118c2f505e627243af8bf107fe08c40da81c6878f02243b48471050908c60de82e50ebe169411841df81121dcc3b182bb0ebe147414285a5078e2a2c08b81df0a92111c57b8c2107ba1dac1d9840507d115265bb839b066a1b041ef83c116a61daa2a3c18b04d1136e03f845d05ea0f5c42e846e87a70cec03f818d09b60f4c2bc857510722e8226dc18d0d421a7432a883709b62e8213bc5191629056620483b502b108fe30b8adf136508e611f8239015d008613b8020829f053c01040d181a200821c4c38900410a961528020838b0714010435786ae008212cc2590041019e033802089cf139c010415f82be0082118c2310041151631f80208a87270401044b198ea0082103c207096115065c380208a7f1adc01045398c460082299c8ef004114be10386988a13258c01044f792e2008227acb65004113c63e080208923081c51044758d2a0082233c7030041110e3d6802088531be401043ff8dfe00821fcc9cd004100ee01d8020807300e401041f983f2008210ac2150041083e107802083f707ec01043ef840e15221e8c541004100f601e802084bf097c010421f843e008210dc21b0041087610e8020807f00fc01043cf8a86008210cc219004108861108020832306440104197832e0082131c26300410bf617e802085f70bec010407580ea22a2144c301119908d63c0832a82ab012c0aa8a5483ef07dc0104233830a07c210bc233046a1aaa057c2170041011e47280af008e1862106c20d0041027e135809f02fe0a22106c3930419027e135809f106909de0048ae70389) (ReplayFast.packedGroup 6 0x23643c862904da0ba408b808c854b006c00e844f0e510a8617d803284ff07ec15542598bc616ea11cc019003a073211bc003104108c63dc849b1069087e1e1834108420f720f5c60b0065055e229844708ba055c0194111822200ca0f3c91705d220fc49d41df87a207120e5c187056d06de13d8c4281bb11940194009811230ac06e864d001225aa0d4c2f31331063e13582e90732211a0b3c84702ce192a0bcc3971205059e18184b482c701c403d82c307cd055e17d88eb0a65054e40380990f5d04b615882b3036a04b208fc1570836295206cc25d0655035e12c8191015d03563c484710f05034e0c8854080d32ccc1424037844e159a001c03700d211c40014037850a000c0348037062e1cb406985bb0e0a1c2c38686cd0d22035c3d380d50ef6062c49a40d590f201a408b8003054e035425e850f0aa6292c50a83b503ce121418240d780d216ec388865510961dec385831700d2000c36689390e71034e15c88eb0542021422380dd005e0cec5bb877a806f01a4179818d17120a1401b82a70ef5033e475803280d3000c03483fd083a0c5c0c78813074e11f403cc4530e0d01a603c806912861f6a034c069050901e60348079010f0a143ed407986a2000c03c8401050a09043eb8ae30ef600dc069877b0f4e299c06b4079850a000c067845d006623ac223851506a2165415080d915c61dec01b807911f61f5c1a58189127501e63bd872d0f9e1e9c5338079155a021c3eb40d98a2a154c12083b5069621ac23b891b0001033e1a88003019e169414287cf0e5a09043d38079046e1dea03cc34b0aa61c0403c40cf850a2b8c001877b006e033c3eb80d30f4e299406bcafb155a00cc043c0870f75034e05389d107aa2b3a067c77b0e5a1f3c28a85530b2a0ed41a581790e0201e43d381890d2e1c145038735151216f413f82df0af61d9c047838e80f30ed42a9859504d604fc36b86d9108a188438c8a89098601e2043c2fb11d607ac2588085032e00f410f8111072a11d2034c00300d2250c39c87370fd22f9c3c480870aae102c1d384530b721c1c385870d090211f423d867d0d22199c2638b3a810f0e9c2298ad50b7101a65de800280572d7c3c240038006108c20e8be1062e1f5454189a7074e11f45af85a11286202c28d8ae50a9a00ac3c185270a0212ec255804784be0342015c00308461f5418b83fd083a2a0c5af894308fa0e9c383845900660574223880b0fc61cc401582e305e614ca015c18b0b76025c0158167017d000e00180470faa01a41c9808711d60a841f18335019e30bc3ed40cf8b761c14385870d108221e43668691019e14740cf4069822e1cb43e78033057201a43ed85bb0e0a1c44385870d108221e432a86cd0d22033c0c5851d0422212c18d84dd14de29942bb8575066a2d0414787d7067201c403b83e30d8617842238483086a19a42e78bc901ca047c18640cf822e1cb43bd836f0aa612f42878a4b142a2d2c0b180a5824e0bb2034c2b9022e1cb43e780690ef606a41b78ae30f4e154c1208515069616ec56b870507560e8c4208879188201e2034c037185e0e5c210805b946e12c426581c480971d9c0a982b8808f000c142400d96be0902001c929000600340238943113a072a023c0490f5e06f4398880b00961c14385870d108221e436686910e72154c28784bd14962d2c413848105d900364948003001a02fc02387830fc61cc437a880b0056012e2dd89130b720b8c1798033088e0574299402b874e14740c581170e0a1c2c386870f10f21b3434886c11492067c0ef898f067203d41258bd90b9e0c04195813d02ba124c252400d800624a4015804b001a2d7c405889d100d012e39c802b80061e0c015880b0dea011e00187830fc61cc4494835116be201c2d182d5011e029c1cf87ae80570ba400189290422062c47982bb038226243d780710055001e06982f30885000e02d892901b208e405883c70b72168438788890d821434001829316820d3c003818b005601c4043823102dd001e5a984a6800724a406c83c70b42222428682390b721c2c3668c170e1e1b0438686910e221954001813d02ba00cc17a8b53074e263c56b84a50952120423d80a5064e1e12001c92901b20f1c2d088890a1a08e42dc870f0d821c34348870b0d9a19f4388865500d21c1402580cf05d20bd417980bf0066021c4c38b4908d611b406e8003033e0cd41ef86c70b1e0f04023400394b2263c003800303f6092c05740cf822e305c43c8b53074e263c56b814d04960cac18085cf0c36120405287250f0a033c57883270d7a0d242b98360814b212c0cf82550e520ce45b5404b925203641e385a11112143411c85b90e1e1b0438686910e161b34382887905c60c940db83c10096029406b807102dd06de17181b70316067c447816e836f0b8c08b88790e4a2d4c1d3898f0f0a053406780f505fa02fc0198a410d7a0c9c0a240cf874e2b5c2a88b530f0a1c9460b842704a60c9c19c8a0d1119012e17183c70b160f041f6834f009602940b7807101ba001c00181b70a1615341528ad911721e12052c4cf1336062c07a87770ef22e343c2405b86c624a430a850d0782036411c805b0f121cdc3f480690a5a1bdc57883a71682029427f84fd0f6a2ed44ab8639088602fc07a80cf065630ac3c040cf838e07dc067405b8b46)) (q (ReplayFast.packedGroup 6 0x1f540ac811500f60e8c01a82130b020f7400682c2842705640028ae30fb5079e1d185170ce100d622f803507021c3c2dd4115805a1f5408a82f50115045603880fd01f71dec28b83a301f503f600287db02b214a446787a704d616ec38886550516000c58040fb8aa62b5a075c20d05860f8a03dc38f000a1f6c0ac80b100f62c8455485a515c501ee1be837b06ca1f3c39681e705ea01ec62a80eb0e22084a075c07b0caa187c138828b01f603f44f1811501d5084e17a829c83cf0cd40f38159005a1f5404583e283cf0cd40ac802d0faa0b0c05283df07821f5c203837906f62eea052c02d01161f52025c5530e0a1c3442088790d22209c52580a5142900162678159005a1f54002877b0a5a088c025800d0b65001600281a90f4e09ac25e850f022e056401687d503ce2e741d9825883cf1e9c13581e68353056401681a90fa9079e038811704b2000c5948268800b06f425e850f022e056401687d50e5a00142c7827b15da1eec579844713162e745c487050e221c34038808b01120634420861f0d221d1c55d84af0ab214aa002c159005a1f5400281a99252012a002c159005a1f5425e850f000a2e741e088ad0fad001600885a5000a26ec084824b11c5056e17a8b3282b300b43ea89290599049e43c811708fa101c093854d0b95049e351883f013211f44c1829b089d041e0a1823e80f30bfc1fb402d805a01e406fc003155101e61c7815906a2037c2c5857f097600b43bd81170f9e1cb403f8029081e01e42a989b9024e0ba40ad4079874e114c207807f022e01e423b8b75081e00a41a887cf0e5a183c08380c518321f5a0adc15b0fae0bac1fb83f1011e11dc0628b3f0b95056e2a9829f081e00a428b834b144e09dc380827302b60aca083c40b0d4a19ec1e68af5066e0aaa06fc159177a00b43bd815906a20aa43d38a65072a1f5c1cc82eb04820e4c41681a9108a068c1358517020e1f6c08b87cf0e5a154c22481e714020c2c544868706021eec17182fb0986084c047839107ee0fcc38f871d0b1e161c23b863b05b6123406f82790c21084e22483010616154c0d181170f9e1cb410988570cb618c438c848d0b96296c23b842b07e22c0c258858705b211d40cb834509d50e6608b86df0db2198438c8213011e0e421cac393108a09ac0ac802d0ef6045c3e7872d076a0d2c200855314021c044358a89153a18821c9c159005a1dec1a881170cb21b5c38b8213011e0e443eb834b027d0e4617583f308ee2dba159c97f0e110aa649482a885570d2c28b86d70cf631042478ab485530a4c016877b02b2145c08b87cf0e5a000c3a38aa90aa601fc014840f1372049c3b382e9053e056c15480c5011e0aac1808744855709ec2d282b28553183430988790d22278214fc1a10c1a21e463141a1881e00a454d892682b7093c12a85890cba285459f8926824f103c4dc807f0aa6045c49d8687188e0e9443c860f0c661ba422d85cb0b9a249c093815b04aa0aa20adc517182a03342b581a1075618420acc1070fb6043e37a8929016d041e1c7802d04ce1dea055c5550d5e301402b404f8616015a016c0030e8e02ac3ed847101561f6c02784bd005a168c19d82eb03ea222c36483b317dd013e01685a301561f6c293847105d616ca016c02d01561f6c39687d702b20e3a016c7a7071e169405587db009e0c04207807f06760f4c52984b303661d9c27b802c809f01fc20785a501561f6c259876704f6214c027829e811b1c143888655011902ae08389290a5e1d9c17a80030e8e056c15585290a2a103c05588cf05d60e441ae87d7076a0d2c0c486970d160cd427484ed0b1612c4078844481570d4429787470f4e2ca408784bb0afe162c1c987d705d602aa1c9c26b081e045c1da8099069615ea083c5bb1252000c3a3807f02b60aac29487050e221c2c42086550c9e11bc3d388cf07fa0bac42681070fad043e2748539066a003c009810e82b70e3c0ad85a5032605ec03f8b2118bd056e0c9817b055614a408b87cf0e5a14bc001874700fe103c62f8bbd165216cc0ad8a3485570aac1c7c0030e8d043e3d3840f09b601fc574840f00fe0b8c3b380f1021e00cc2238389027a0f5c44286168557132429486f50fba02dc590865f17f2114c17182f305ea1d9c0bd8b75055614e435d800f01e2004c30b813d00650d7e181835e820f0d2c24540f781ee118a019c107006504360868032821f043c019410b821600ca1c6c39500650e26212803282a30544019403b807600ca082c105006500f601e8032810b0214019408b811600ca07fc0ff006505860b0803282bb057401942f985f200ca01fc03f00650a5e236803281e303c40194103820600ca076c0ed0065040608080328293052432e40ef852e03ba04fc2bb013d04962cc8124802f0afc00b41898b2e062202bca3300ad0a6e14d87d284670634119436d85ea20021b1c33313b5012e297804a86c3167c1b6432785761dfa192c5af117501162018044862f09b42e84305857a22da096cc25025909de2cd82768197148c06542fd8a36263a0cec59503390bee2ce886485ab0c3c1c4413f8b2a04fa15cc2f30b910ac615f838c84ff3094449411d86160472115c5b504fd084e15d821283bf132c0ef4175845605d2155c1931291027e08b809e854f162c1ec84ea838f071c20b808914a9) (ReplayFast.packedGroup 6 0x1243d7406b80d610d20bec47100e905ce23484d90a6a25620b8c08f03320a8a0b6c03d044105661ed856c815b02b415740458e76205c3dc8045101d04160b683411489021e28d807580ea021c17a823716661d52079c2f508ba103c1d24075820a01d40ac80870fb601240794075810e05640de810500ea0bcc410823701061d54382870d0cbe21e4348880b16b2122430a8c0b04fe0a244094159810e01d43c48217010504163da8105010e1ed403a815902e208dc3aa882101061c1443c81730aa6292c56c8477034905ce0de873909121054093881282e301d404382f31016197c0c9415984d6072c3c44105857a064a03ac08700ea208400180f393be1d5203ac0750fb6021c07987c902b205740b0815100a204140b988210fb60c8c0b8417381e619943e441718eaa11e4409886d0f6a16940b883dd0b62302c5af812d036a0da2082c7db02b205840a88051065203cc08287c882b3208407987c90cca01d43ed83c5022a05e403a87db00061d5407987c905d209b41e28087022e1fa439b844701ba25bc62a827506ea1c14388870f00e614c431488790caa1b04633817314ba0c04233878902fe02940f883ad028e0b2c21785de81e701d43ed83c5010e03cc09e815d06460ca40b081510eaa01440fb82d70206040407f80af01520ff40f084790b6216bc40980ad08fa23545af8b2d02b21ed2079c08703c201d43ed83c502fa037414b83750b6a07ec44887b5011601d40be87db078a01d408a80dd06ea07ec07982d701da06a6221832a81e701d43ed80030eaa021c180831301e6260c2208789034b08f4409410580ea0f1422380dd052e041413a837502f607e40574159824e1ae2079c7db078a01d408a8087060205643c084491306037401d85a110260dd401983c1059e03ca0c9c2370ea901d6043880b08a61f6c1e28821046e1d5460189df18aa02fc03a8323065205840a8805103ee0b5c0808247015d01d611b875510160f14043819300ea169413d88d509e2023c584881280eb064c043880b046e1d544ef8c03078a1fa439b87b50656097c2218789022601d420682b480eb09ac50082ad081a2ef401480750c06280a01cc03b022200cc078803908c1064e11b8c030eaa202c04387e90e6e0c043c0811708a610340d28053032506960a084811141064e229838516ea2a9c1db8717066e2cd203ac40d0052068448780750fcd05f6045817c82b30f140ac8780802703b4009417d854205e601e811080cb0b0c1a0820d00c9056601d808b0221021e0438820828b03c4016810d0f02085416b404580fe011455f406382d61ea41878063006604441c4835d139d046e30886e501222f1a08ac297007e0442087c16100a103f6472803281f7146c410403980720e2c1c18baf044103de2808537064903ae01e80850221037e13d81af02360c62066c3bd0655029608b822f18ce19ba044c2c30826059461a811080cb03ac0078110806b1c4438586550d9a20a2016c03b0219004e086820f05ad00363ef8005800a00340d480130022232c3ed80cd01bd004e01687d5001a05641ef83c1069e0f0c57383e3000a16840098089072e28dc03281590352001401a821100062a52044c02d0faa00340ac83df07821f5c1e183e3088e06a400287cf0e5a03dc1d3840506ee0e2c0ea87db0a362ccc2e187470e161c34387836f0d9a1a44360877b029a0514250818b14920692032c7db0a4605f40ea4013805a1f54006815907be0f8c16183c10fae111c0d483e90b8500360328335005a1f5400687db0a36004c2238387146e037417a80a4802701940ac802d0faa004c1a188ab146d01960068005099a0cd40ac802d0faa1f6c044844700ca12dc007851b002a03ec2a6853d0a6e2b842dd824b0e16086c36684d481f70d3c00285a10a02149c06fc77b01be0842052c5c3000a056438586cd033e00d2032c335014a056401687d505c60bd43b3852f03f62bb4007808b002a163c08880af00ca0b62044c3350111033600281590e7102263ed800502b20222052c00502b200b43ea8587001a1f6c576844701132ddc01ac7390ef500360878005806a003400287db02b200b43ea808907c60f7c5738447078628dc1cb838b09c6143429483a70ef6255c0e24089800a1f6c01683470fa900d600287db005a1f540448347001a00d40ac802d0faa2ce41f140898e2218ec00180890e8e1dec00287db005a1f5410381de811300b43ea80050fb6132c294890080f723cc182400d800602243bd851500f610ac0388035001a1f3c3968aa911e6045c148828b141e15dc2c885bb019a153c38281bf10e90226038803501f901ee01687d5011600143ed807b099600b43ea8011068e00143ed84eb129212c43bd84b9071d01ee01687d5002201c400287db02b228dc1a380a500f612c4153854302f2022422c877b0e8e2aa4083407b814a00b43ea801100f602243a3407b806a00143ed8159005a1f5425c8b330ef605e42c5894880b70e9c4ab4035805a1f5417a808b0a5e0bd400287db02b200b43ea803503be28dc1a3829707c5003600287db02b200b43ea8377022a003417a852f00b600d606e88aa801b04541bb80050fb6056401687d5006a03ec29481930a7e28dc4558421001a2b8a01ac0350ef6061c24881e706fe082c00186430e8e18d41034035805a)))) (q (q (q (ReplayFast.packedGroup 6 0x2b942a685010976162c045807500920e9c383844707c20cd400781f502220dc436840d781ba0f82013c027011b1cec0018720804f0124013808d00c201d43a787590ea21f84064c415078211e41ef8447066a2dda013c04900de1014013409d8092023600181e080df1ee40018742804f012403a82bb04d611f408b851d14020e9c3838ae50896115c2a885fb004e07e4308862d0e3e1c7404e86610d262092013c0750a3a012412a84c7004e1bcc31d8978804718ac2eb802304aa29f2030c07508e2012202cc1e1009301240068059050a203a02cc00d050a018402c806f01821362037c0610eb201640de8b1a80c3018417a845d01020a0c03a4061805e0184234826b0f1a045c006816b00b201d41e28467060201ac05f82e910be262c46d87050e1610cc090862910f207fc1178a8d173e2f8c20081850c8101ae0b5878d078a119c06083110f02021408f803b01fa297a030c02f001a05ac02c8bff07fe02fc17488ed17c601d202cc059000600bc02c807500c201ac0ab833b16ed01ae0178059001a01840e187b904d603d40b5878d08ce1e044de803b04ca021420f817880c302fc03088ed0641018639d87ed005e11a4181808d131501660ef805880bb01d42dc87110e1619543668b950519016602c84690eb2099c03a4013878a004c22140598fda1d6402e807500fe018428e895b0c96194c328882f107e247c41b86910e16067c53785b907960162030c04900ba03243ac807f058a0a4c39d87ed00ea03ec19d840f00d604c40ed844d08b605cc03086970d9223f2030c075030a166403784bf15320d9c36686eb00c101be37280e9023a01ba064c759015704e405f407d807600b416880d680bb0034142875900fa117403a82010b7101660e980ab00b20174064406180ea06142ee86e50aa22a34521856500c218b2032c6e50bba2a3452182550c590126006802f01c605ac02483c500c90126071816b0682012417a800311da01d45c4821100122ffa072c2f51095007e2a986c90d9a2eac43c86eb003e2782071c0e305d202fc072802f011605941e282c30222042c01d80ed0f0206a2072c2f501c701d402481bd04220a1427940cf84aa106205cc03b0f510126024877b00920a143c6408981ea035203dc2f500f5012604480030fbe022400180fb00ea02e408b87ed0e7611a413582f50b761c14385862910f21b3402480bf060607fc52e885f151a038c0728233036a1b0c26b4049805e05ac02480f508ce0c443c081c70209022600680cf01120a1426c4089805e022417182f50586059406ac08b02f10226067802f00ea16ec38287111082195406a828501ea11a43ac8835060a01c4161816502220454044810b0076205c07880ed0f0201444a081b10c0d035641f82a510f218a408b802f017e1ef40c7828508d1033e14280c08187171c57b40b9805e01e61e280cf00c900e64d0803780f20fc201ac075007200d43be87250f061cfc09b840d13be01fc08b87050e221c345fc8aa7070a21e42f98691030a134c19e83b7077202e417786e511ee2a341138a42806b00e4006802f00ea097c0f080370e9e277c06187af0a360354140884f017e239c0bd8035131503561d380750a36045c017855316b22b5c37388e7108209bc16a40c383c200bc01c800d006e1d3c4ef87e30e6201d412f851b074e0344293868f0896115c06180730d8603342a885910a76135c3648127077d03362b28ad70dd20a1c37840c38e6201d43f1868f08ae112c208851b019a0f9406185570aa217ac2fd8673069a009431685e70282025444b4025882200940a389fd0751030e20883a700ea146c08b8ae50aca125c37386f310f219542f985cd12b2030c0648309030a0eea068c411074e01d428d826b022e00bc25e855316b2012c5728ad70dce1bcc37485b9176e120442088590be61b2c24b882716da0a1c0d740cd852600bc0a98807075e260c09383c5060218340664037822e01d402f8137081a277c03f87050e221c2c3868bf9154e0e1443c85f30d9a1a44269832d067a0edc1dc8a3301720bbc5b5872b006e1732035c07f0e2e20cc36588fc80ab01440fb82d680730354017800d04be078401c852701a100e603a800d005e097c25e850f02fa1cc40c9804b122616ec1e2815d11ce119c3c08169007100be006802f050a01d402a851d05e62f5a02ac02f001a0a140178075031a0bcc5c485a10006015428d83a7057212ac56b89df097615343a1873f0e5e04ba02ac075031a0bcc2dd870b0d9a2f740df87210a3601aa017c73b0fda01d40178055017e09442b881bd01f60034179821109562b845ff84f3097615346128933062900be103878d08d2030403a81f1001a0724179826b11e62e84038802f014506c612e81b103fa156c124420788d203ec39d87ed00d70e9c03a818d05e612ac13585bb11e626342ba84bf09821c143858ba1049a094c43c86cd0d12137419c8a0d0bf61774225806a83e301d40f8880e83f3166431685ce83e306341798be283cf205c49980be83bf0a1400641c980ea136418341bf839201d20dac45f06722542074c5e50dca1874074806e81bf037c08741598282051c24f8158835f032406180250132024416e85fc834b040416b403d85821b9c374883f054a151a019c3c5088603b401e8032821f054408741938f06) (ReplayFast.packedGroup 6 0xb9c39d80190316045c02489130e0a1c44386862910f21954348822f14820a3c03b851d012e1304263874a804f009403a8019003b062c0038049058229a200cc02f022e001c02480750032154c287845905ea244c5c781090e0a1c34387801d044a126443c86910d82128c1764019801a030400180190e7e001c0ad8048804b018401280070f5e012401a82bb00810096003804900ea0094013806f13be0bd41088075000e012417a80ad1225009e0128027000e0aec024804180ea062c17b402780ea143c02484bd000e00bc013808d0096244a013c07b000d0096003804900ea009403789df004e062c53440278f7201bc00380490eee149c30a83af0f61009603a80070092116448987110e1e195436080e5060a016402480030e7e149c5a986150ea1008e308811b03360faa003c00d000e007e3f6807500061d24199832d065e012404385c480331694074400780ea009400385130b2a00641498027058228b418b801e800f001c012804900ea00641498027022e0b040c582750a3a0e6c02e85b916ea1b04039870b0c661ba438b86cd0472278453785570bba06b401181cd017a128a003c0410092009401380750582062c003871f0e2e18ec11c8546800f01d4012818b022e010402480070aa229242e586cd092a06e2003c01900ea009401382c100920c5c05f830f04f6084408b845708960a4c2f2866b0086173c5e4830d0226027400340438092115c22585910cea006403a8025004e0b0418b80bf061e09ec0c58041005e0f1423e8495069a010c5f8819900fa092c195809d82c204b203ec9e903e5010e024873b17b21d32020c521004b045c01280490b721c3c360870d0d221c2c33e870510f2009c043841109460e9c024802f095205342b68147186e1af2012c0750032012408b8027004a143c2a9849d0aa601d428784bd0092045c020402580ea00640248117004e021c2088025097e1544020c041074e2b92020c0490182277c03a85a5092a125c2b28ad7019a1bcc17480a8804b01240138019018210440438457089602c42ed80250c920102012c0490896115c2ed86490182021c223802f13be1694012871f0e2e1c7438d85f3108a1a4c34885bb131601f40ac80bf050e0272020c049005e0104021872504ae01941d3809b05d2253a012c0490896115c2ed86490b22021c2238075004a01cc29d86c300fa2e8c26b40258092115c22585e50cd6277c08b80250b9e2f242b08293061a05043e88c04804b164433a80c10092021c4ef81170b4a11f42408495092e0d3405a80250c2102d60a68a5d0de602a605f85f3013b291c46a407d8182012401a8087005e277c03a81170b4a1e4417480bf0502235404783a700fa1b4c36685f30dd6031c17e814d04ad01f603a80490a9613742ba8335125e2d343c24065878a0c3c06f8466807b0f143c0831300f9006603a802f004e019400c8117078a012401e87b90eee277c04e80a90f4a0ba44c580ad82122e3c38882250caa04d2054c02f04be0f1404580a900a305440b0832300a207dc16b810101a502a601783c5016a0cac223830111a216e204ec0750092168439c852707fa105460583a70a3603743d8403d804e006408b803d00ea12f415e850f013a0a9457784f8813b0af4024806101a100f6013802f00ca006415e811700b200f404d898b0e0a1c4441f862910f21954152818e807b009c15e8049005e0f1401e813d02a20584221878100a207dc16b80ff0202040c057847901520ff406987250f0a11f44c180990616012403a80870d1e0e9c596868d0d8a17cc063403d811601d401382bd009200bc1e280b5088e16e4382883f054a1a3a00cc01900ea144c2ca84bd0092009c160818b013a1ca401e83170aa60c6c43d89e0813b0b9403a4019804e019400c805880370f140a8816108861e0402881f7034a087200cc027058200bc1e28075062e02fc00c87290116006c22380b502a2058422180510f0207dc16b810101c202ba00dc0750d1e012200cc04900ea147401e84c703160b041358a01013a112c22b80ad12b601c406480e30036006400e832681c701d44b38049058209ac50081170a8e1964319863702660a640c040ad8c9602b441f82a4816b00bc0bc409d80ea14740c582c1013a2dd4319823880cb018402480750e621ebc01a8599057e062c28e826b007a2804263809d0896115c056854712b6259c32c86330e2e019431b8133033602d460940ad809201d4325865110f220dc3448a490bf5027615f826b140201d428e818b0b3201742dc8b7500e61c2c32c86330d9a18dc0998a6f01dd009e0568027013a0124030874f00ea1d645af8b590ea21b9c20a87aa815b009c056809d0e86012403a8721097a00bc3ac82e50a1e012c2dc84470fc211e461440ad80c21ebc024807505ca00d2013c02701c602746128759015a1cfc074c1b30a4e02ec60581d8815b1f843ac802f078a01d4064875101d205440b08323047602b2074c049074e00bc23e84050e0e111c0bc40e3804e0a4c01783c500c21d3c0c9815d023201843e1804900ea1cc408b818b11ce147c1d385bb012e2b5c4a787050e1612fc2ab824b04aa21e4366832b1482137418085d70672186c2fd4027805e009c08b83c5009201d401a809d0eb21cfc2d085270e72185460583fd0ea20e9c28d80dd88fa)) (q (ReplayFast.packedGroup 6 0x56004800f022e1ebc3a7826b057a0bcc1d3841103960adc2dd878302f61c14388870b00ee032c41f86550cfa0cd41a480b5106a0d6c0cc8aa28027003c00280e3017a0d2400980150e7e1484229840b074e038403b8335135a0d6200ac00f00fe03845e5807680270024007800501c602f41a483c500fa02a43f187af0e9e1e0c15e8521074e104401489f10cf21a0c41f862910f2195401380e1011a018402184470029003e3ef801305e6003c06081870012203c01f803b010211745c18bad03cd00ee01d8013007e05ac00782f30182061c08b8009101e1fb439d802d102e094429084010b7619145638ae10e0a0e8c1d585570aa21a8c43c85f5138e173c09188f0807f0bcc00780c1030e06f4004880f0eb213cc48686510bde035a01dc00f0182004c004880f08a6007e290805a80271f7c0f08009001e203c0098119017e0ba400f8081001e05ac004880f005a2eb440b402d814e106c567401f801e0f1400f87a9007602140b580630f0e044200fc00f078a05ac19580eb08860d744ce4013801e03043ac80290012203c20781bd09e614d40f0829300260c0418787a9017e014c13682e914e625dc32586530c52247c2f882c70592068406283c900da007c256833f014207b4198401f81ce052a009c00f01821d64004880f081e06f427989b90012203c3ac800f018206f427981e1015600460b283c500320fe406f8607071a00fc00981790022088200cc27b061e0be40f5400f8f721fb439d826b001e1e3415d801f00321ee43c682bb04d61f7c004880f03c2072c4de80f501be05940168045071a181c019c1fb010a00cc0708218808b03d4075402d83c21f7c3dc878d05760024407826b137a059400c81cb01be28042cc80a90eb214d4207802d088e0e341ae839d008a181c115854d053e01bc5ba84fd0c1e0fcc0478056805b03d4068832b0f0200ec214802c80331ee43c682bb04d61fb439d8019003f02fc1748303039604aa00cc7b90f1a0aec13587df0012203c0f085b7039626f407a808b02ca0e2402080f1021600ec04e8618801f1f7c3dc8009101e1fb439d80ad003e003c05f82e9019e006442d869f00b1006618182e9037a09ac2cc80471326236c42f87050866048441f862910f207fc0f48a8d0bbe01b41b38b1f009618bc0ba400f815a1ee41358009101e16643ef873b03c2019c0b5800f05e616ec388870b0caa191c327805905f2029405b8447071a181c2988085023e205c1da840104b2281c00c818302ee082412580c880b302b43dc826b0012203c0f08081175a0a3c40b817b0836024c02c8154812702b43fa81e5012e00c404940a583c21f7c042816b05f202dc08f80a4801f03d406f800e80cf1ee4004880f0eb2019c17985bb0d3e11ba033c0df00cd007e05687df01520dac1b9801f01a602fc17480cf01b2011c3ef40cf8f720c0c004880f01521d6426c846f0c12192c0678816803f1ee4004880f03c20e2421c843701020bd457d8bad09b2205c2d3841b07ea10f400f40d386e60dac05680a901a603661f7806e81a702b43dc8009101e097c07a800f002a2bec06484d881a3098c3c08012808f02b402340cf8b4e04ea05bc31101b1029617c810b01da23943fa8a5f0469022e17c83890029010e0218335156501562d383e5074e148420582bb15f6114c2de893b0d0e027c388867b0d761ba40cc8125113602a42838503069215345ef8b13049e0522013c2a50f5e063c3e1400f8322097c00780dc803f02b4064401581e205140b081510f020152007c00f0441002600a80030fbe005401381e1068205ac0044015803e00542d0807d0152302c07b85b2802b007c046801501a1012629081ee803f1fb40138759003e0bcc1498469058209f200fc027052611a4290875905821cec61280a9016e037c1e1801f04c202fc174898b0e0a1c44386862910f219543488c73019e05fc0524027801a009c05487b903c2022c5ff8048811709ac045807905ea034c03888f3115d034e054821f01be034a074c66102e1035e0c38b06804f136401387b904d6022e05481cb00931e34056804880830be4078810c804f03843dc875900f6022c01380b701be01041e180d6816f02a406940278152009c0214007816e001a00cc01906c5032e06580068043008400340e589ea001a071c14f000d03860cb800681bf17e400340dd89ce001a033c067000d034e0e2800681a3075400340cd86ae001a064cb93000d031e4a28006817b091400340b58cee001a056c525000d02a62648006813b057c00340978bb2001a046c5ed000d021e40d800680fb148c00340779196001a03ac53f000d01be272800680c314e4003405d89be001a02ccb05000d012e00c848680932404003404389d2001a020c4e1000d00d60ca8006805f0f3c0034027868e001a012c529000d007e1e181b6803b1f740034019899e001e00f800700ea006402480410069001e01780610032045c03a8049006a062c28e8731004a0034003845905ea244c00e839b012e25a4382874f02de15d425f84c1023201dc05f81b50d861b843df86008033009c03a8025003201060c5800700ea0bd45c4401d803a01d2013c0250082021c00180750032062c0038049004e116417a8b7502de1aec0388b5301921d42020c02f001a009403a8007004e1d6408c80bf04da) (ReplayFast.packedGroup 5 0x11ca009c0050322097c0b580f508ce0c043c08a150062036c38f80e903b9003e00287b902d6154c28a800f01060bcc1af8705017e2b8443c82f904962942007c00502d60f14009878d08ce01ac0f14009800a05ac1a082c30a2a000403c40078eb2001c06082c103c2002c004880f0a6a03cc0078604801300142a98759018200a428c81170fda1cec1a8800909a21b5c33d87170b9611dc11488170696102401981ce80172494002400982ca0f140044007800a1ee43ac87ed0e760784003878d144e205c01a807b002a002a01ac75902c614d2003c7b90eb20784003807b02c9001e00281e10a2a154c3dc826b09b21d64003881706961aa404c8409034e27dc306864b0e0a0c1404183c50012203c29a804f06c1002616180d4800f078426c87b90eb201ec01a8535001202fc17c803b04be0644003803d02da0e2406f403b81060bcc38886550461001e00281e106a2001c1c68389073a0d743038b0307e616d40fd82e0801300240084007878a097c0bc800701be142201ac07b02c6104c1e0803502ce02fa01ac0050a2a0b0c000808880671c04620848f1801009e1aa84fa800300142a982f3002e16ec1d08705000221e4526401f86da1aec1fd401d8dd22d64002401785e62b5a009c3c502ca1ee45ff8013017e01141c683890c0e037c0194015802e0012009caad000900465bf8004801f0c3c008400b8eb21ee400281a304d6145c16083c502ca112412d8301017e0cac125844301a226c4076838d071205ec16b8607041e0332004c713108d001e07882f90082002c0854005801e001400785a100fa02a42d9801f001e01f42d080150b660ff4003801d0026002418e802708aa003c48984ef0e1605ec3278077066a2f4a013c01300120c743a7878308b2277c0834015801e0a1400a8027006a005401d403580260bc4007800900d21d3a013c015001e004c07180bd06920a14013800f00fa038c0438285002a0bd401a87430e7e1d243908054806b2ee432f4027802600243a7878308b2050c35f4013801e168403e80a90b66004c00fcbe10a020c9429b806e8027003c0028013050a007401a803f08a6009c00f873e807f00243a7878313be061c0244035801e0014009803f01c2003c03e828508a616842d983fd003a01dc19a85b90e16193c5e9807f0e7e0e9c2908034807f003c0028013050a002400e8783074e14840708035801e01f42d085b307fa02a403b80cb00c20cd41a4801906b2114404d4013801e001400a80130509005600785a100fa16cc0638be1006a032a009c013002a00ee007807d05e60d4c01387430e921c8402f875100aa1cfa013c9df0f8d))) (q (q (ReplayFast.packedGroup 4 0xd445888b9904d62d7c28a87510fca1ccc20889df00161f14008800f00561124500839f0616024400980070c1a18c450587e70561001e00285531082001c26182fa802700140d58202800f045c0034011800a00045af800b0f8a1ccc28a85531732045c0398287001e00ac15886310c66210443c884505f610b410182de801f00141e2825f00a2039419582430375002e0e080048013024408b80b3000e183431886b9045a008a003c0050aa6210443c819d085a1b92000c1e1000e0004060800b000a154c0608519022e0d440e180bf05d2003c3e68009102e0d2c008807103ae2b844d188f480230d0410f80a301be0082007c00501821464407800f102e0d2c20081891275003e0b5802c80030784003816b0f72003c008800505e214542a980b1022e1cec04180170e0a1c2c57083ab0746210443c864f049a28542e5830b02520b743598001101e2bec0408bad07620a540134001800a1cec041870510f22854316830b022e154c2e587110c3e1c2c178826b0fda0d040008447072e1084303853114b610c4219862701f2131418f4011800a003c3dc80b10fda1cec17a80110346134436b813f0696027c2dd401185ea09ac08b878d002a203c22e8081175a16f440b8705083621e40098011017d0056002878d0aa60d0400980bf1762) (ReplayFast.packedGroup 3 0x1d4087820508ce02e40574007800a277c20880010a2a0e9c2a9801f001e006c5de80050026002420885150fc61cc43d7839f04d6280404880070c1a18c450581d10561002600284110a2a0e9c2a9807f0fc61cc43d7839f04d6280404a80090986013417d401b800a2ef43c1400f801e026c1748ad6802b00bc00d401189e20072005c011000a0d44000800b002a16942a98b5f074e14543a88411003e0f140118021003b0074002402380ca00863e28ad6803b0c3c43b40158b4a2bc41e084150c2a00dc01c843f01860172005c00b00230b4c00e400b800a00041a88b1100162d7c1d387510822007a005c0050002)) (q (ReplayFast.packedGroup 2 0x41428005074e145400380050aa6005a003c0050016001c5de874e800f0014000800b000e16944ef84110a2a0e9c5af801f078a002400d800f00fe114c558823f013604f413d830f0021003e002801f0aa6201c00788e715ad003e1e2827b061e00641fc84f1002a29e2004c3c5004a019412f81910176) (ReplayFast.packedGroup 0 0x1a00140018000800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  intro h26 h32 h36 h54 h56 h58 h60 h62 h63 h66 h92 h100 h122 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4123,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R (R Z1072 u69 69) u81 81),(R u36 Z2225 36),Z3388⟩,⟨(R u26 Z459 26),(R u26 Z1299 26),(R u63 Z2392 63),Z3658⟩,⟨Z680,Z1553,Z2641,Z3866⟩,⟨Z868,(R Z1931 u54 54),(R u121 Z2937 121),Z3989⟩⟩,⟨⟨⟨Z141,(R Z4155 u60 60),Z141,Z141⟩,Z1128,Z2262,Z3467⟩,⟨Z519,Z1365,(R Z2456 u64 64),Z3715⟩,⟨(R u7 Z720 7),(R u128 Z1641 128),(R u56 (R u36 Z2666 36) 56),Z3895⟩,⟨Z924,Z2011,(R u121 Z3027 121),Z4012⟩⟩,⟨⟨(R u7 Z303 7),(R u71 Z1171 71),(R u101 Z2320 101),Z3525⟩,⟨Z568,(R u26 Z1408 26),(R u57 Z2497 57),Z3762⟩,⟨Z765,Z1755,Z2786,Z3941⟩,⟨Z973,(R u121 Z2093 121),(R u62 (R (R (R Z3183 u54 54) u58 58) u61 61) 62),Z4055⟩⟩,⟨⟨(R u7 Z344 7),Z1220,Z2356,Z3579⟩,⟨Z602,Z1499,Z2579,Z3801⟩,⟨Z798,(R u36 Z1843 36),(R u56 Z2866 56),Z3964⟩,⟨(R Z1020 u92 92),(R Z2168 u122 122),Z3322,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z4133,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,(R Z1098 u54 54),(R u36 Z2232 36),Z3424⟩,⟨(R u66 Z481 66),(R (R u26 Z1310 26) u58 58),Z2409,Z3665⟩,⟨Z700,(R u63 Z1571 63),Z2645,Z3875⟩,⟨Z877,(R u101 Z1937 101),(R u121 Z2941 121),Z3993⟩⟩,⟨⟨(R u36 Z161 36),(R u7 Z1139 7),(R Z2271 u100 100),Z3488⟩,⟨Z538,Z1381,(R Z2461 u64 64),Z3721⟩,⟨Z728,(R u128 Z1652 128),Z2688,Z3905⟩,⟨Z938,(R u36 Z2029 36),(R u121 Z3040 121),Z4036⟩⟩,⟨⟨(R u71 Z321 71),Z1177,Z2330,Z3545⟩,⟨Z572,(R Z1470 u61 61),(R u121 Z2516 121),Z3775⟩,⟨(R Z779 u32 32),Z1765,(R (R Z2803 u120 120) u126 126),Z3946⟩,⟨Z992,Z2126,(R u63 Z3231 63),Z4059⟩⟩,⟨⟨(R u1 Z389 1),Z1235,Z2368,Z3609⟩,⟨(R Z623 u5 5),(R u62 (R u26 Z1507 26) 62),(R Z2591 u122 122),Z3827⟩,⟨Z802,(R u101 Z1889 101),(R (R u56 (R Z2883 u54 54) 56) u64 64),Z3971⟩,⟨Z1028,Z2193,Z3327,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z4140,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,Z1106,(R u36 Z2241 36),Z3434⟩,⟨Z496,(R (R u26 Z1314 26) u58 58),Z2435,Z3677⟩,⟨Z704,Z1581,(R u36 Z2650 36),Z3879⟩,⟨(R u66 Z902 66),(R u37 (R u7 Z1962 7) 37),(R (R u121 Z2945 121) u122 122),Z4001⟩⟩,⟨⟨Z184,(R u7 Z1146 7),(R u37 Z2287 37),Z3508⟩,⟨Z546,(R Z1389 u92 92),Z2472,Z3739⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1677 1) 37),Z2700,Z3921⟩,⟨Z950,(R (R Z2058 u100 100) u120 120),(R u128 Z3095 128),Z4042⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u56 Z1195 56),Z2340,Z3568⟩,⟨Z579,Z1487,Z2551,Z3782⟩,⟨Z787,(R (R (R Z1814 u67 67) u97 97) u100 100),(R u63 (R u56 Z2808 56) 63),Z3952⟩,⟨Z996,(R Z2140 u58 58),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4068 u32 32)⟩⟩,⟨⟨Z440,(R u57 (R u26 Z1245 26) 57),(R Z2378 u126 126),Z3635⟩,⟨Z635,(R u26 Z1517 26),Z2606,Z3831⟩,⟨(R u1 Z814 1),(R u101 Z1896 101),(R u57 Z2921 57),Z3975⟩,⟨(R Z1046 u5 5),Z2217,Z3337,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4147,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1124,Z2255,Z3441⟩,⟨Z503,Z1358,Z2440,Z3708⟩,⟨(R u7 Z713 7),Z1590,(R u36 Z2657 36),Z3883⟩,⟨Z917,(R u101 (R u71 Z1988 71) 101),(R u63 (R u57 Z3012 57) 63),Z4008⟩⟩,⟨⟨(R u66 Z285 66),(R u71 Z1163 71),(R u101 Z2307 101),Z3514⟩,⟨Z558,Z1393,Z2483,Z3758⟩,⟨(R u71 Z751 71),(R u36 Z1724 36),(R u101 Z2736 101),Z3929⟩,⟨(R (R Z966 u67 67) u81 81),(R u57 Z2074 57),(R (R u62 (R (R (R Z3179 u54 54) u58 58) u61 61) 62) u64 64),(R Z4047 u60 60)⟩⟩,⟨⟨(R u7 Z340 7),Z1209,(R u62 Z2345 62),Z3574⟩,⟨(R Z596 u92 92),Z1495,(R Z2565 u58 58),Z3787⟩,⟨Z794,(R u36 Z1839 36),(R u63 Z2817 63),(R Z3957 u60 60)⟩,⟨Z1003,Z2152,Z3317,(R Z4072 u32 32)⟩⟩,⟨⟨(R u26 Z450 26),(R u57 Z1253 57),Z2383,Z3652⟩,⟨Z675,Z1529,Z2618,Z3837⟩,⟨Z833,(R u37 Z1906 37),(R u57 Z2928 57),Z3983⟩,⟨Z1053,Z2221,Z3382,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R Z4126 u60 60),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,(R (R Z1074 u69 69) u81 81),Z2227,Z3390⟩,⟨(R Z462 u2 2),(R u26 Z1300 26),(R u63 Z2394 63),Z3660⟩,⟨Z682,(R u63 Z1566 63),Z2642,Z3868⟩,⟨(R u26 Z869 26),(R u101 Z1933 101),(R u121 Z2938 121),Z3990⟩⟩,⟨⟨⟨Z158,(R Z4159 u60 60),Z158,Z158⟩,Z1129,Z2265,Z3469⟩,⟨Z525,Z1367,(R Z2458 u64 64),Z3716⟩,⟨(R u7 Z722 7),(R u128 Z1642 128),Z2675,Z3897⟩,⟨Z926,(R u56 (R u36 Z2023 36) 56),(R u121 Z3028 121),(R Z4014 u60 60)⟩⟩,⟨⟨(R u7 Z312 7),(R u71 Z1172 71),(R u101 Z2322 101),Z3530⟩,⟨Z569,(R (R Z1419 u32 32) u60 60),(R u57 Z2499 57),Z3763⟩,⟨Z771,(R u66 Z1756 66),Z2798,Z3943⟩,⟨Z975,(R u121 Z2096 121),(R (R u62 (R (R Z3184 u54 54) u58 58) 62) u64 64),Z4056⟩⟩,⟨⟨(R u71 Z361 71),Z1222,Z2359,Z3582⟩,⟨Z605,Z1500,(R Z2588 u122 122),Z3806⟩,⟨Z799,(R u36 Z1844 36),(R u56 Z2869 56),(R Z3965 u32 32)⟩,⟨(R Z1021 u92 92),(R Z2169 u122 122),Z3323,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z4134,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,(R Z1102 u54 54),(R u36 Z2234 36),Z3427⟩,⟨(R u66 Z484 66),(R (R u26 Z1311 26) u58 58),(R Z2429 u127 127),Z3666⟩,⟨Z701,(R u63 Z1572 63),Z2646,Z3876⟩,⟨(R u26 Z879 26),(R u101 Z1939 101),(R u121 Z2942 121),Z3994⟩⟩,⟨⟨(R u66 Z178 66),(R u7 Z1141 7),Z2276,Z3500⟩,⟨(R (R Z540 u67 67) u73 73),Z1384,(R u128 Z2464 128),Z3722⟩,⟨(R u71 Z733 71),(R Z1653 u92 92),(R (R Z2694 u100 100) u120 120),Z3907⟩,⟨Z940,(R u56 (R u36 Z2030 36) 56),(R u121 Z3041 121),Z4039⟩⟩,⟨⟨(R u71 Z330 71),Z1182,(R u62 Z2332 62),Z3563⟩,⟨Z573,(R Z1472 u61 61),(R u121 Z2519 121),Z3776⟩,⟨(R Z782 u32 32),(R u36 Z1773 36),(R (R Z2805 u120 120) u126 126),Z3949⟩,⟨Z993,Z2128,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4060⟩⟩,⟨⟨(R u1 Z392 1),(R u57 (R u26 Z1239 26) 57),Z2370,Z3610⟩,⟨(R Z625 u5 5),Z1508,(R Z2592 u122 122),Z3828⟩,⟨Z803,(R u101 Z1891 101),(R (R u56 Z2884 56) u64 64),Z3972⟩,⟨Z1032,Z2194,Z3328,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z4141,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,Z1111,Z2250,Z3436⟩,⟨Z497,Z1341,Z2436,Z3701⟩,⟨Z705,Z1582,Z2651,Z3880⟩,⟨Z903,(R u37 (R u7 Z1971 7) 37),Z2999,(R Z4002 u32 32)⟩⟩,⟨⟨Z247,(R u7 Z1148 7),(R u37 Z2291 37),Z3509⟩,⟨Z547,(R Z1390 u92 92),(R u128 Z2473 128),Z3754⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1678 1) 37),(R u37 Z2716 37),Z3923⟩,⟨Z952,Z2064,(R (R Z3102 u92 92) u122 122),Z4043⟩⟩,⟨⟨Z334,(R u56 Z1198 56),(R u62 Z2341 62),Z3569⟩,⟨Z581,Z1488,Z2557,Z3783⟩,⟨Z788,(R u36 Z1819 36),(R u63 (R u56 Z2811 56) 63),Z3953⟩,⟨Z997,(R Z2141 u58 58),(R u128 Z3309 128),(R Z4069 u32 32)⟩⟩,⟨⟨(R u26 Z443 26),(R u57 Z1248 57),(R Z2379 u126 126),Z3644⟩,⟨(R (R Z647 u69 69) u73 73),(R u62 (R u26 Z1518 26) 62),Z2613,Z3832⟩,⟨(R u1 Z817 1),(R u101 Z1901 101),(R u57 Z2922 57),(R Z3977 u60 60)⟩,⟨(R Z1047 u5 5),Z2218,Z3339,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4148,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1125,Z2256,Z3445⟩,⟨Z509,Z1359,Z2444,Z3710⟩,⟨(R u7 Z714 7),Z1591,(R u56 (R u36 Z2659 36) 56),Z3884⟩,⟨Z919,(R u101 (R u71 Z1997 71) 101),(R u57 Z3013 57),Z4009⟩⟩,⟨⟨Z287,(R u71 Z1165 71),(R u101 Z2311 101),Z3515⟩,⟨Z560,(R u26 Z1396 26),Z2488,Z3759⟩,⟨Z754,(R u36 Z1726 36),(R u101 Z2738 101),(R Z3933 u60 60)⟩,⟨(R (R Z969 u67 67) u81 81),(R u57 Z2076 57),(R (R u62 (R (R (R Z3180 u54 54) u58 58) u61 61) 62) u64 64),(R Z4050 u32 32)⟩⟩,⟨⟨(R u7 Z341 7),Z1210,(R u62 Z2346 62),Z3575⟩,⟨(R Z597 u92 92),Z1496,(R (R Z2566 u54 54) u58 58),Z3789⟩,⟨Z795,(R u36 Z1840 36),Z2845,Z3960⟩,⟨Z1012,(R Z2164 u122 122),Z3318,(R Z4073 u32 32)⟩⟩,⟨⟨(R u26 Z452 26),(R u121 Z1274 121),(R u63 Z2385 63),Z3653⟩,⟨Z677,Z1534,Z2619,Z3840⟩,⟨Z864,(R u37 Z1910 37),(R (R (R u57 Z2929 57) u58 58) u61 61),(R Z3984 u32 32)⟩,⟨Z1058,Z2222,Z3384,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R Z4127 u60 60),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,(R (R Z1075 u69 69) u81 81),(R u36 Z2228 36),Z3401⟩,⟨(R u66 Z477 66),(R u26 Z1302 26),(R u63 Z2401 63),Z3661⟩,⟨Z693,(R u63 Z1568 63),Z2643,Z3873⟩,⟨(R u26 Z873 26),(R u101 Z1934 101),(R u121 Z2939 121),Z3991⟩⟩,⟨⟨(R u36 Z159 36),(R u7 Z1135 7),Z2268,Z3472⟩,⟨Z526,Z1378,(R Z2459 u64 64),Z3718⟩,⟨(R u7 Z723 7),(R u128 Z1647 128),Z2677,Z3899⟩,⟨Z932,(R u56 Z2025 56),(R u121 Z3029 121),Z4034⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1174 71),Z2325,Z3531⟩,⟨Z570,Z1447,(R u57 Z2503 57),Z3764⟩,⟨Z773,(R u66 Z1757 66),(R (R Z2800 u120 120) u126 126),Z3944⟩,⟨Z982,(R u121 Z2102 121),(R u63 Z3228 63),Z4057⟩⟩,⟨⟨(R u71 Z368 71),Z1225,Z2362,Z3589⟩,⟨Z609,(R u26 Z1505 26),(R Z2589 u122 122),Z3823⟩,⟨Z800,(R u37 Z1875 37),(R (R u56 (R Z2880 u54 54) 56) u64 64),Z3966⟩,⟨(R Z1022 u92 92),Z2170,Z3324,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z4135,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,Z1103,Z2236,Z3432⟩,⟨(R (R Z489 u73 73) u90 90),(R (R u26 Z1312 26) u58 58),(R Z2432 u127 127),Z3668⟩,⟨Z702,(R Z1574 u32 32),Z2647,Z3877⟩,⟨(R u26 Z882 26),(R u101 Z1940 101),(R u121 Z2943 121),(R Z3996 u60 60)⟩⟩,⟨⟨(R u66 Z179 66),(R u7 Z1143 7),(R u37 Z2278 37),Z3505⟩,⟨(R (R Z541 u67 67) u73 73),Z1385,(R u128 Z2467 128),Z3724⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1666 1) 37),(R (R Z2696 u100 100) u120 120),(R Z3909 u32 32)⟩,⟨Z943,(R u56 Z2031 56),(R u128 Z3083 128),Z4040⟩⟩,⟨⟨(R u71 Z331 71),(R u56 Z1186 56),(R u62 Z2335 62),Z3564⟩,⟨Z576,Z1484,(R u121 Z2525 121),Z3778⟩,⟨(R Z783 u32 32),Z1791,Z2806,Z3950⟩,⟨Z994,Z2135,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4062 u60 60)⟩⟩,⟨⟨(R u1 Z398 1),(R u57 (R u26 Z1242 26) 57),Z2373,Z3613⟩,⟨Z628,(R u62 Z1509 62),(R Z2593 u122 122),Z3829⟩,⟨Z804,(R u101 Z1892 101),(R (R u56 (R Z2885 u54 54) 56) u64 64),Z3973⟩,⟨Z1034,Z2195,Z3333,(R Z4097 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z4142,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,Z1112,Z2252,Z3437⟩,⟨Z499,Z1346,Z2437,Z3703⟩,⟨(R u7 Z707 7),Z1584,(R u56 (R u36 Z2653 36) 56),Z3881⟩,⟨(R u66 Z906 66),(R u37 (R u7 Z1973 7) 37),(R u63 (R u57 Z3010 57) 63),Z4003⟩⟩,⟨⟨Z267,(R u7 Z1149 7),(R Z2299 u61 61),Z3510⟩,⟨Z548,(R Z1391 u92 92),(R u128 Z2475 128),Z3756⟩,⟨(R u71 Z748 71),Z1712,(R (R Z2722 u54 54) u61 61),Z3925⟩,⟨Z961,(R u57 Z2067 57),(R u121 Z3149 121),Z4044⟩⟩,⟨⟨(R u7 Z338 7),(R u56 Z1201 56),Z2342,Z3570⟩,⟨(R Z593 u92 92),Z1493,(R (R Z2562 u54 54) u58 58),Z3784⟩,⟨Z790,(R u36 Z1823 36),(R u56 Z2813 56),Z3954⟩,⟨Z999,(R Z2142 u58 58),(R u128 (R (R (R Z3311 u120 120) u126 126) u127 127) 128),(R Z4070 u32 32)⟩⟩,⟨⟨Z444,(R u57 Z1250 57),(R Z2381 u126 126),Z3645⟩,⟨(R (R Z651 u69 69) u73 73),(R u62 (R u26 Z1519 26) 62),Z2615,Z3833⟩,⟨(R u1 Z823 1),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z2926 57),Z3980⟩,⟨(R Z1049 u5 5),Z2219,Z3372,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4150 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1126,Z2259,Z3446⟩,⟨Z512,Z1363,Z2446,Z3712⟩,⟨(R u7 Z716 7),(R Z1603 u127 127),(R u56 Z2660 56),Z3885⟩,⟨Z921,(R u101 (R u71 Z1999 71) 101),(R u57 Z3014 57),Z4010⟩⟩,⟨⟨(R u66 Z290 66),(R u71 Z1167 71),(R u101 Z2313 101),Z3521⟩,⟨Z561,(R u26 Z1397 26),(R u57 Z2490 57),Z3760⟩,⟨Z758,Z1729,(R u101 Z2742 101),Z3939⟩,⟨Z970,(R u57 Z2080 57),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z4051⟩⟩,⟨⟨(R u7 Z342 7),Z1213,(R u62 Z2348 62),Z3577⟩,⟨(R Z598 u92 92),Z1497,(R (R Z2567 u54 54) u58 58),Z3791⟩,⟨Z796,(R u36 Z1841 36),(R (R Z2853 u120 120) u127 127),Z3961⟩,⟨(R Z1017 u92 92),(R Z2166 u122 122),Z3319,(R Z4074 u32 32)⟩⟩,⟨⟨Z453,(R u26 Z1291 26),(R u63 Z2388 63),Z3654⟩,⟨Z678,Z1540,Z2626,Z3854⟩,⟨Z865,(R u37 Z1912 37),(R u121 Z2935 121),Z3985⟩,⟨Z1064,Z2223,Z3385,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z4132,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,Z1076,Z2230,Z3412⟩,⟨Z479,(R u26 Z1305 26),Z2404,Z3663⟩,⟨Z699,(R u63 Z1569 63),Z2644,Z3874⟩,⟨(R u26 Z875 26),(R u101 Z1936 101),(R u121 Z2940 121),Z3992⟩⟩,⟨⟨(R u36 Z160 36),(R u7 Z1137 7),(R Z2270 u100 100),Z3477⟩,⟨Z529,Z1379,(R Z2460 u64 64),Z3719⟩,⟨(R u7 Z725 7),(R u128 Z1648 128),Z2682,Z3901⟩,⟨Z935,(R u56 (R u36 Z2028 36) 56),(R u121 Z3039 121),(R Z4035 u32 32)⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1175 71),Z2329,Z3534⟩,⟨Z571,(R Z1469 u61 61),Z2511,Z3774⟩,⟨Z776,(R u66 Z1758 66),(R (R Z2801 u120 120) u126 126),(R Z3945 u32 32)⟩,⟨Z987,Z2117,(R u63 Z3229 63),Z4058⟩⟩,⟨⟨Z386,(R Z1232 u120 120),Z2366,Z3596⟩,⟨(R Z621 u5 5),(R u26 Z1506 26),Z2590,Z3826⟩,⟨Z801,(R u37 (R Z1888 u5 5) 37),(R (R u56 (R Z2881 u54 54) 56) u64 64),Z3970⟩,⟨Z1025,Z2191,Z3325,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R Z4137 u60 60),(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,Z1105,(R u36 Z2238 36),Z3433⟩,⟨Z493,(R (R u26 Z1313 26) u58 58),(R Z2433 u127 127),Z3670⟩,⟨Z703,Z1580,(R u56 Z2648 56),Z3878⟩,⟨(R Z887 u2 2),Z1958,(R u121 Z2944 121),Z4000⟩⟩,⟨⟨(R u66 Z181 66),(R u7 Z1145 7),(R u37 Z2285 37),Z3506⟩,⟨(R (R Z545 u67 67) u73 73),(R Z1388 u92 92),(R u128 Z2471 128),Z3733⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1672 1) 37),(R (R Z2699 u100 100) u120 120),Z3918⟩,⟨Z948,Z2052,(R u128 Z3084 128),Z4041⟩⟩,⟨⟨(R u71 Z332 71),(R u56 Z1189 56),(R u62 Z2339 62),Z3566⟩,⟨Z577,Z1485,Z2541,Z3780⟩,⟨Z785,(R (R (R Z1813 u67 67) u97 97) u100 100),(R u56 Z2807 56),Z3951⟩,⟨Z995,(R Z2138 u58 58),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4065 u32 32)⟩⟩,⟨⟨Z410,(R u57 (R u26 Z1244 26) 57),(R Z2376 u126 126),Z3620⟩,⟨Z629,(R u62 Z1510 62),Z2594,Z3830⟩,⟨Z806,(R u101 Z1895 101),(R u57 Z2920 57),Z3974⟩,⟨(R Z1044 u5 5),Z2205,Z3335,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),(R Z4144 u60 60),(R u66 Z87 66),(R u66 Z87 66)⟩,Z1123,Z2253,Z3439⟩,⟨Z500,Z1347,Z2439,Z3707⟩,⟨(R u7 Z710 7),Z1585,(R u56 Z2654 56),Z3882⟩,⟨(R u66 Z909 66),(R u37 (R u7 Z1974 7) 37),(R u63 (R u57 Z3011 57) 63),Z4007⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),(R u71 Z1161 71),(R u101 Z2304 101),Z3512⟩,⟨Z557,(R Z1392 u92 92),(R u128 Z2478 128),Z3757⟩,⟨(R u71 Z749 71),(R u36 Z1723 36),(R u101 Z2729 101),Z3927⟩,⟨(R (R Z964 u67 67) u81 81),(R u57 Z2070 57),(R u121 Z3150 121),Z4045⟩⟩,⟨⟨(R u7 Z339 7),(R Z1203 u32 32),(R u62 Z2343 62),Z3572⟩,⟨(R Z595 u92 92),Z1494,(R (R Z2563 u54 54) u58 58),Z3786⟩,⟨Z791,(R u36 Z1831 36),(R u63 (R u56 Z2815 56) 63),Z3955⟩,⟨Z1002,(R Z2143 u58 58),(R u128 (R (R (R Z3314 u120 120) u126 126) u127 127) 128),(R Z4071 u32 32)⟩⟩,⟨⟨(R u26 Z446 26),(R u57 Z1251 57),Z2382,Z3651⟩,⟨Z652,Z1528,Z2616,Z3835⟩,⟨(R u1 Z830 1),Z1905,(R u57 Z2927 57),Z3982⟩,⟨Z1051,Z2220,Z3378,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4153,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1127,Z2261,Z3458⟩,⟨Z515,Z1364,Z2450,Z3713⟩,⟨(R u7 Z719 7),(R Z1605 u127 127),(R u36 Z2663 36),Z3886⟩,⟨Z922,(R u101 (R u71 Z2000 71) 101),(R u57 Z3015 57),Z4011⟩⟩,⟨⟨Z293,(R u71 Z1169 71),(R u101 Z2316 101),Z3524⟩,⟨Z563,Z1402,(R u57 Z2493 57),Z3761⟩,⟨Z759,(R Z1737 u2 2),Z2748,Z3940⟩,⟨Z971,Z2086,(R (R u62 (R (R Z3182 u54 54) u61 61) 62) u64 64),Z4054⟩⟩,⟨⟨(R u7 Z343 7),Z1219,(R u62 Z2349 62),Z3578⟩,⟨Z599,Z1498,Z2570,Z3792⟩,⟨Z797,(R u36 Z1842 36),(R (R Z2856 u120 120) u127 127),Z3963⟩,⟨(R Z1018 u92 92),(R Z2167 u122 122),Z3321,(R (R Z4076 u32 32) u60 60)⟩⟩,⟨⟨(R u26 Z456 26),(R u26 Z1294 26),Z2389,Z3656⟩,⟨Z679,(R (R Z1551 u90 90) u126 126),Z2630,Z3861⟩,⟨(R u26 Z866 26),(R u37 Z1914 37),(R u121 Z2936 121),Z3988⟩,⟨(R (R Z1070 u69 69) u81 81),Z2224,Z3386,Z4122⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
