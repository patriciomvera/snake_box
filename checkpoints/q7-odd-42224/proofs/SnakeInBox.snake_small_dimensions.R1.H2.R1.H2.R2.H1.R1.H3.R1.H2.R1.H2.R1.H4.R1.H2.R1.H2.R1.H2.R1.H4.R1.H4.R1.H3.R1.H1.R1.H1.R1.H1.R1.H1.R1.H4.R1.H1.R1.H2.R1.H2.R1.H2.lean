import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s1138941 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 4228341791) (lf 3539297) (lf 141839281831940)) (node (lf 204823) (lf 1777865) (lf 204823) (lf 204823)) (node (lf 123708011454617) (lf 1941613) (lf 123708011454617) (lf 123708011454617)) (node (lf 1062946280693858444) (lf 3383707) (lf 1062946280693858444) (lf 1062946280693858444))) (node (node (lf 92919001325701) (lf 13758963909) (lf 3375485) (lf 92919001325701)) (node (lf 10404368998033204142098) (lf 14832853149) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 55528894308389) (lf 7449976881) (lf 55528894308389) (lf 55528894308389)) (node (lf 26941055115281) (lf 3178785) (lf 26941055115281) (lf 26941055115281))) (node (node (lf 1433745) (lf 1925339) (lf 123155772080156) (lf 1433745)) (node (lf 990878240020267148) (lf 53332690051105) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125906229436549) (lf 8389615675) (lf 125906229436549) (lf 125906229436549)) (node (lf 417827) (lf 3359031) (lf 417827) (lf 417827))) (node (node (lf 29139004465157) (lf 123159329734800) (lf 1523770) (lf 29139004465157)) (node (lf 53328528777241) (lf 129757943210148) (lf 53328528777241) (lf 53328528777241)) (node (lf 32438613270563) (lf 210014103650366) (lf 32438613270563) (lf 32438613270563)) (node (lf 11585104751532957909018) (lf 3490121) (lf 11585104751532957909018) (lf 11585104751532957909018)))) (node (node (node (lf 2483200005) (lf 1581121) (lf 3457381) (lf 2483200005)) (node (lf 1253401) (lf 14564270233) (lf 1253401) (lf 1253401)) (node (lf 2617548835) (lf 8389501005) (lf 2617548835) (lf 2617548835)) (node (lf 7449600047) (lf 3260687) (lf 7449600047) (lf 7449600047))) (node (node (lf 900803498022609028) (lf 15369543813) (lf 3473789) (lf 900803498022609028)) (node (lf 837756402579759250) (lf 16980353229) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 95119098552483) (lf 1657385143260479536) (lf 95119098552483) (lf 95119098552483)) (node (lf 4362477609) (lf 3424553) (lf 4362477609) (lf 4362477609))) (node (node (lf 11879456905) (lf 14027432133) (lf 123156577386536) (lf 11879456905)) (node (lf 10805829787) (lf 12986944728738332016672) (lf 10805829787) (lf 10805829787)) (node (lf 1324083581899038754) (lf 2072701) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1387137825643986964) (lf 3522871) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 10537312403) (lf 14765719700) (lf 1638472) (lf 10537312403)) (node (lf 35736342700049) (lf 1908841) (lf 35736342700049) (lf 35736342700049)) (node (lf 102816082665643) (lf 17248821441) (lf 102816082665643) (lf 102816082665643)) (node (lf 104466155389082) (lf 3260747) (lf 104466155389082) (lf 104466155389082)))) (node (node (node (lf 13221666949) (lf 175926222913568) (lf 3408241) (lf 13221666949)) (node (lf 10330573015638421454856) (lf 122060556427418) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 11476983971) (lf 139104127639725) (lf 11476983971) (lf 11476983971)) (node (lf 12819226795) (lf 3358995) (lf 12819226795) (lf 12819226795))) (node (node (lf 24740957888517) (lf 99135754527527676485861384) (lf 3383707) (lf 24740957888517)) (node (lf 10478164982626875768844) (lf 1826911) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 125905692565667) (lf 1007667) (lf 125905692565667) (lf 125905692565667)) (node (lf 106114751766697) (lf 3391789) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 1543675923) (lf 15906611405) (lf 1409068) (lf 1543675923)) (node (lf 12819095703) (lf 9445746397715736690848) (lf 12819095703) (lf 12819095703)) (node (lf 10920940892388331929608) (lf 1711436586065690716) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 12148048020) (lf 3408193) (lf 12148048020) (lf 12148048020))) (node (node (lf 10537345173) (lf 1540282755513466902) (lf 138553498501216) (lf 10537345173)) (node (lf 87046200935750735069642768) (lf 7047028777) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 129205167022243) (lf 3195139) (lf 129205167022243) (lf 129205167022243)) (node (lf 4362592315) (lf 3490135) (lf 4362592315) (lf 4362592315)))) (node (node (node (lf 40134925950981) (lf 140750441922720) (lf 3252619) (lf 40134925950981)) (node (lf 972865490711134344) (lf 53332555702301) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 55528894275619) (lf 1135037413930598572) (lf 55528894275619) (lf 55528894275619)) (node (lf 35737416622121) (lf 3522841) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 112711552966797) (lf 1044953874766045320) (lf 3539327) (lf 112711552966797)) (node (lf 121506572230797) (lf 778331) (lf 121506572230797) (lf 121506572230797)) (node (lf 99517145063557) (lf 2105561) (lf 99517145063557) (lf 99517145063557)) (node (lf 3959857203) (lf 3424565) (lf 3959857203) (lf 3959857203))) (node (node (lf 29138736029715) (lf 5436448785) (lf 123157382692916) (lf 29138736029715)) (node (lf 35736342749209) (lf 13134568226422340206628) (lf 35736342749209) (lf 35736342749209)) (node (lf 1044931881915957412) (lf 17181941980) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 170428463464470) (lf 3522881) (lf 170428463464470) (lf 170428463464470))) (node (node (lf 12147990677) (lf 6510288921) (lf 12147990677) (lf 12147990677)) (node (lf 106113677893785) (lf 7449976939) (lf 106113677893785) (lf 106113677893785)) (node (lf 792728653582860428) (lf 3350935) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 4362592287) (lf 3408225) (lf 4362592287) (lf 4362592287))))) (node (node (node (node (lf 1204357) (lf 106115691405487) (lf 3375461) (lf 1204357)) (node (lf 188435) (lf 1777817) (lf 188435) (lf 188435)) (node (lf 123708011454609) (lf 8389501035) (lf 123708011454609) (lf 123708011454609)) (node (lf 7449485359) (lf 3162383) (lf 7449485359) (lf 7449485359))) (node (node (lf 92919001391241) (lf 15369576645) (lf 3391869) (lf 92919001391241)) (node (lf 102815008792731) (lf 15101305037) (lf 102815008792731) (lf 102815008792731)) (node (lf 55528088969221) (lf 7449747505) (lf 55528088969221) (lf 55528088969221)) (node (lf 3288703017) (lf 3227943) (lf 3288703017) (lf 3288703017))) (node (node (lf 1433759) (lf 15705260236) (lf 1277980) (lf 1433759)) (node (lf 990879889489035404) (lf 12986944728738600517712) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1368103) (lf 1007723) (lf 1368103) (lf 1368103)) (node (lf 417811) (lf 3408183) (lf 417811) (lf 417811))) (node (node (lf 10182728842672787832836) (lf 745555) (lf 138550948364346) (lf 10182728842672787832836)) (node (lf 35736342732817) (lf 127558718357668) (lf 35736342732817) (lf 35736342732817)) (node (lf 58827831877675) (lf 17249050849) (lf 58827831877675) (lf 58827831877675)) (node (lf 105015911211163) (lf 3162443) (lf 105015911211163) (lf 105015911211163)))) (node (node (node (lf 10000343173) (lf 175926223028272) (lf 3539301) (lf 10000343173)) (node (lf 18143619768341) (lf 6376104027) (lf 18143619768341) (lf 18143619768341)) (node (lf 2886000675) (lf 8389500973) (lf 2886000675) (lf 2886000675)) (node (lf 12819243183) (lf 3293455) (lf 12819243183) (lf 12819243183))) (node (node (lf 900812294115631236) (lf 1026932878649892996) (lf 3506557) (lf 900812294115631236)) (node (lf 981871590655615122) (lf 14832738461) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 99517145063587) (lf 1657384043480219696) (lf 99517145063587) (lf 99517145063587)) (node (lf 3288670225) (lf 3457321) (lf 3288670225) (lf 3288670225))) (node (node (lf 14026940553) (lf 14832738501) (lf 1376296) (lf 14026940553)) (node (lf 10805829783) (lf 12986944727638820388896) (lf 10805829783) (lf 10805829783)) (node (lf 11678310562) (lf 1711436586065690716) (lf 11678310562) (lf 11678310562)) (node (lf 169328347742228) (lf 3359035) (lf 169328347742228) (lf 169328347742228))) (node (node (lf 12147925139) (lf 14497120404) (lf 138551887888456) (lf 12147925139)) (node (lf 53328528744465) (lf 7047258185) (lf 53328528744465) (lf 53328528744465)) (node (lf 102815948431523) (lf 141304157438144) (lf 102815948431523) (lf 102815948431523)) (node (lf 12550750362) (lf 3342667) (lf 12550750362) (lf 12550750362)))) (node (node (node (lf 13221798021) (lf 141300197630113) (lf 3441009) (lf 13221798021)) (node (lf 10330573015638421438472) (lf 1810525) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 93469629776035) (lf 139104127590573) (lf 93469629776035) (lf 93469629776035)) (node (lf 12819226791) (lf 3178773) (lf 12819226791) (lf 12819226791))) (node (node (lf 42334217805837) (lf 128107132035209) (lf 3408255) (lf 42334217805837)) (node (lf 88521223397517) (lf 6510338139) (lf 88521223397517) (lf 88521223397517)) (node (lf 125906229436579) (lf 811059) (lf 125906229436579) (lf 125906229436579)) (node (lf 106114751766673) (lf 3522861) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 82814444134824463330082835) (lf 8707854109071898083468) (lf 138550008840236) (lf 82814444134824463330082835)) (node (lf 14966841503) (lf 9445746396616225063072) (lf 14966841503) (lf 14966841503)) (node (lf 10920940892388331913224) (lf 208915598770268) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12148048020) (lf 3440961) (lf 12148048020) (lf 12148048020))) (node (node (lf 10268876933) (lf 1540282755513368598) (lf 1867876) (lf 10268876933)) (node (lf 106113677910173) (lf 15638241481) (lf 106113677910173) (lf 106113677910173)) (node (lf 11068532859376786292772) (lf 3227907) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 4362592303) (lf 3277149) (lf 4362592303) (lf 4362592303)))) (node (node (node (lf 40133852274697) (lf 140750441808032) (lf 3449251) (lf 40133852274697)) (node (lf 972865490711117960) (lf 68725987057693) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 29140078370853) (lf 1135037413527748780) (lf 29140078370853) (lf 29140078370853)) (node (lf 3288719401) (lf 3195163) (lf 3288719401) (lf 3288719401))) (node (node (lf 774704907479523460) (lf 876635) (lf 1245208) (lf 774704907479523460)) (node (lf 720662262378037388) (lf 778271) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125906229469349) (lf 17181769944) (lf 125906229469349) (lf 125906229469349)) (node (lf 3557187619) (lf 3473717) (lf 3557187619) (lf 3557187619))) (node (node (lf 29139004465171) (lf 6510223433) (lf 125356405981236) (lf 29139004465171)) (node (lf 53328528793625) (lf 13134550210374361710628) (lf 53328528793625) (lf 53328528793625)) (node (lf 1044931881915957384) (lf 210014909087838) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 170427658059798) (lf 3547567) (lf 170427658059798) (lf 170427658059798))) (node (node (lf 12147925125) (lf 5973286937) (lf 12147925125) (lf 12147925125)) (node (lf 106113677893777) (lf 109412288176133265261609002) (lf 106113677893777) (lf 106113677893777)) (node (lf 1062946280693907620) (lf 3449251) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 4228341807) (lf 3440993) (lf 4228341807) (lf 4228341807))))) (node (node (node (node (lf 1335429) (lf 106115691405471) (lf 3391845) (lf 1335429)) (node (lf 253975) (lf 15101272265) (lf 253975) (lf 253975)) (node (lf 8264866511433774596240) (lf 8389501029) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 4228243495) (lf 3211535) (lf 4228243495) (lf 4228243495))) (node (node (lf 110512261243017) (lf 13490495621) (lf 3416479) (lf 110512261243017)) (node (lf 102814874558611) (lf 16980386013) (lf 102814874558611) (lf 102814874558611)) (node (lf 55528894341157) (lf 7315529777) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362477613) (lf 3375401) (lf 4362477613) (lf 4362477613))) (node (node (lf 11678236816) (lf 6241787981) (lf 138548935098396) (lf 11678236816)) (node (lf 6375612447) (lf 12986944728738600517664) (lf 6375612447) (lf 6375612447)) (node (lf 2751782947) (lf 1007707) (lf 2751782947) (lf 2751782947)) (node (lf 169328347856932) (lf 3424567) (lf 169328347856932) (lf 169328347856932))) (node (node (lf 86321931657363) (lf 6107586579) (lf 1572928) (lf 86321931657363)) (node (lf 53328528777233) (lf 129757741613220) (lf 53328528777233) (lf 53328528777233)) (node (lf 58827831861283) (lf 17249050817) (lf 58827831861283) (lf 58827831861283)) (node (lf 12752216234) (lf 3195211) (lf 12752216234) (lf 12752216234)))) (node (node (node (lf 11074084997) (lf 175926223028256) (lf 3359083) (lf 11074084997)) (node (lf 10330573015638421454868) (lf 14967087323) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11208532131) (lf 68726792429613) (lf 11208532131) (lf 11208532131)) (node (lf 16040468655) (lf 3326223) (lf 16040468655) (lf 16040468655))) (node (node (lf 15944059559941) (lf 21878079559) (lf 3539325) (lf 15944059559941)) (node (lf 1286173) (lf 16980353181) (lf 1286173) (lf 1286173)) (node (lf 125905424130211) (lf 1007715) (lf 125905424130211) (lf 125905424130211)) (node (lf 4362477585) (lf 3195179) (lf 4362477585) (lf 4362477585))) (node (node (lf 11879587985) (lf 15906480325) (lf 138549740404776) (lf 11879587985)) (node (lf 12819112095) (lf 141302345474257) (lf 12819112095) (lf 12819112095)) (node (lf 1384489) (lf 208915598884972) (lf 1384489) (lf 1384489)) (node (lf 1482916) (lf 3522875) (lf 1482916) (lf 1482916))) (node (node (lf 86321931657349) (lf 120960776175764) (lf 125359358771296) (lf 86321931657349)) (node (lf 53330676293657) (lf 7047258153) (lf 53330676293657) (lf 53330676293657)) (node (lf 129205167038635) (lf 3162371) (lf 129205167038635) (lf 129205167038635)) (node (lf 1564735) (lf 3359063) (lf 1564735) (lf 1564735)))) (node (node (node (lf 22541129293829) (lf 106115624206496) (lf 3457393) (lf 22541129293829)) (node (lf 972865490711134356) (lf 68725987057755) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1351717) (lf 130307497500845) (lf 1351717) (lf 1351717)) (node (lf 1450033) (lf 3408153) (lf 1450033) (lf 1450033))) (node (node (lf 95118293082253) (lf 1044953874766045380) (lf 3441023) (lf 95118293082253)) (node (lf 86322065875085) (lf 794719) (lf 86322065875085) (lf 86322065875085)) (node (lf 95119098552453) (lf 679987) (lf 95119098552453) (lf 95119098552453)) (node (lf 797232803100295312) (lf 3375413) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 10403094675) (lf 6510223437) (lf 102266661453876) (lf 10403094675)) (node (lf 1318945) (lf 7181459491) (lf 1318945) (lf 1318945)) (node (lf 128104984289417) (lf 140754468831452) (lf 128104984289417) (lf 128104984289417)) (node (lf 12148048020) (lf 3473729) (lf 12148048020) (lf 12148048020))) (node (node (lf 12147957909) (lf 1777753) (lf 138553766936676) (lf 12147957909)) (node (lf 106113677910169) (lf 15638241449) (lf 106113677910169) (lf 106113677910169)) (node (lf 11068532859376786243596) (lf 3252619) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 532543) (lf 3318163) (lf 532543) (lf 532543)))) (node (node (node (lf 40134926016521) (lf 1613893) (lf 3187075) (lf 40134926016521)) (node (lf 32437673631771) (lf 12839366271999406604316) (lf 32437673631771) (lf 32437673631771)) (node (lf 55528357437477) (lf 909419) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362477615) (lf 3277083) (lf 4362477615) (lf 4362477615))) (node (node (lf 148437157003280) (lf 181426532859980) (lf 92369446043676) (lf 148437157003280)) (node (lf 990879889489084564) (lf 14967062686) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 99517413499013) (lf 1024123) (lf 99517413499013) (lf 99517413499013)) (node (lf 3557187603) (lf 3506485) (lf 3557187603) (lf 3557187603))) (node (node (lf 29139004497941) (lf 6510223377) (lf 1474612) (lf 29139004497941)) (node (lf 53330676293663) (lf 13134568226422339960868) (lf 53330676293663) (lf 53330676293663)) (node (lf 1044931881915941000) (lf 210014909087806) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 34638576050203) (lf 3178821) (lf 34638576050203) (lf 34638576050203))) (node (node (lf 1677910035) (lf 53332287234073) (lf 1677910035) (lf 1677910035)) (node (lf 123708011454621) (lf 15906726059) (lf 123708011454621) (lf 123708011454621)) (node (lf 1062946280693907596) (lf 3482023) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 4228341791) (lf 3490145) (lf 4228341791) (lf 4228341791))))) (node (node (node (node (lf 10872832132) (lf 105565935485086) (lf 3424613) (lf 10872832132)) (node (lf 10604437650) (lf 15101272217) (lf 10604437650) (lf 10604437650)) (node (lf 1335331) (lf 7315693645) (lf 1335331) (lf 1335331)) (node (lf 7449468967) (lf 3244303) (lf 7449468967) (lf 7449468967))) (node (node (lf 756688309946753156) (lf 15369609413) (lf 3441021) (lf 756688309946753156)) (node (lf 120409073885339) (lf 15101304989) (lf 120409073885339) (lf 120409073885339)) (node (lf 55528894275589) (lf 1657385143260479568) (lf 55528894275589) (lf 55528894275589)) (node (lf 35737416572945) (lf 3408169) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 82209907429036952849055752) (lf 7315628109) (lf 98967321215016) (lf 82209907429036952849055752)) (node (lf 6375858207) (lf 12986944728738600452128) (lf 6375858207) (lf 6375858207)) (node (lf 3154452519) (lf 1007675) (lf 3154452519) (lf 3154452519)) (node (lf 169328347856916) (lf 3506487) (lf 169328347856916) (lf 169328347856916))) (node (node (lf 10268876947) (lf 14765719748) (lf 123158724870216) (lf 10268876947)) (node (lf 53330676293661) (lf 1062977070777794724) (lf 53330676293661) (lf 53330676293661)) (node (lf 10994736874783114616866) (lf 141304224555201) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 12752216218) (lf 3244363) (lf 12752216218) (lf 12752216218)))) (node (node (node (lf 13221568645) (lf 1441187619047604256) (lf 3285391) (lf 13221568645)) (node (lf 10330573011789929414664) (lf 14832853147) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11476967587) (lf 130307900350637) (lf 11476967587) (lf 11476967587)) (node (lf 11745452199) (lf 3457297) (lf 11745452199) (lf 11745452199))) (node (node (lf 24740957921293) (lf 1646665) (lf 3359103) (lf 24740957921293)) (node (lf 10478164982626875818004) (lf 9298167940976811278492) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 99517413499043) (lf 1007699) (lf 99517413499043) (lf 99517413499043)) (node (lf 106114751783085) (lf 3309867) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 14027202705) (lf 13758931085) (lf 98967589650476) (lf 14027202705)) (node (lf 12819095707) (lf 141302345474209) (lf 12819095707) (lf 12819095707)) (node (lf 26940786663461) (lf 208915598884956) (lf 26940786663461) (lf 26940786663461)) (node (lf 1482900) (lf 3375425) (lf 1482900) (lf 1482900))) (node (node (lf 99516339658901) (lf 1540282755513466950) (lf 1835104) (lf 99516339658901)) (node (lf 53330676293649) (lf 57731139051561) (lf 53330676293649) (lf 53330676293649)) (node (lf 102816082649251) (lf 3187075) (lf 102816082649251) (lf 102816082649251)) (node (lf 35738356244527) (lf 3424599) (lf 35738356244527) (lf 35738356244527)))) (node (node (node (lf 22541666164741) (lf 140750441922736) (lf 3482023) (lf 22541666164741)) (node (lf 972861642219094152) (lf 68725987057741) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 29139809902627) (lf 1135037413930598604) (lf 29139809902627) (lf 29139809902627)) (node (lf 26941189365801) (lf 3490073) (lf 26941189365801) (lf 26941189365801))) (node (node (lf 95118293049477) (lf 1044953874296242312) (lf 3506559) (lf 95118293049477)) (node (lf 121506572230805) (lf 6510338079) (lf 121506572230805) (lf 121506572230805)) (node (lf 125905692598437) (lf 2105577) (lf 125905692598437) (lf 125905692598437)) (node (lf 434227) (lf 3391797) (lf 434227) (lf 434227))) (node (node (lf 1220629) (lf 53331750395921) (lf 109963242962996) (lf 1220629)) (node (lf 35736342749213) (lf 1876069) (lf 35736342749213) (lf 35736342749213)) (node (lf 792726454291169416) (lf 17181941996) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 170428463464486) (lf 3506497) (lf 170428463464486) (lf 170428463464486))) (node (node (lf 10537312389) (lf 6510288969) (lf 2064508) (lf 10537312389)) (node (lf 123708011454623) (lf 15638012073) (lf 123708011454623) (lf 123708011454623)) (node (lf 130303739125925) (lf 3285391) (lf 130303739125925) (lf 130303739125925)) (node (lf 4362592303) (lf 3375457) (lf 4362592303) (lf 4362592303)))) (node (node (node (lf 40134926082057) (lf 1459208065542299652) (lf 3219847) (lf 40134926082057)) (node (lf 32437539397651) (lf 16980353243) (lf 32437539397651) (lf 32437539397651)) (node (lf 29139809902597) (lf 909359) (lf 29139809902597) (lf 29139809902597)) (node (lf 35737416605737) (lf 3522845) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 1302673) (lf 1925325) (lf 98966515908636) (lf 1302673)) (node (lf 990879889489084556) (lf 1843297) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125906229502117) (lf 8389615723) (lf 125906229502117) (lf 125906229502117)) (node (lf 483379) (lf 3522869) (lf 483379) (lf 483379))) (node (node (lf 29138736029701) (lf 123709085556937) (lf 138550545711156) (lf 29138736029701)) (node (lf 35736342732825) (lf 130307766132933) (lf 35736342732825) (lf 35736342732825)) (node (lf 32438747504683) (lf 210014908956734) (lf 32438747504683) (lf 32438747504683)) (node (lf 11585104751532957909034) (lf 3227975) (lf 11585104751532957909034) (lf 11585104751532957909034))) (node (node (lf 2080579607) (lf 1843417) (lf 2080579607) (lf 2080579607)) (node (lf 106113677861009) (lf 130857723322538) (lf 106113677861009) (lf 106113677861009)) (node (lf 1062944631225090188) (lf 3547567) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 516155) (lf 3514795) (lf 516155) (lf 516155))))))
set_option maxRecDepth 524288 in
private def p1138941 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x32e16584bc812f026c06580968233046409381af0002016e02d81c685f3071419982da81e703ec079804485170c7412e4253860a1352123c1b7067a020425c825307860efc02e80b1086a13541a783ef06ba0a2c12382f906dd133e1b4833a8493051c0a2837481fb0a9c25180fd04ce0b4c03b82490455123e0e3848f069d130e03c84a2893b06dc1ec83950792082c0eb814f03890b0619e81b7093a075c0a781c5076a11f421784270581127619e83c3077e02c421a82c1869e0b041f7449b867a0c140d4834d090e136a247c057052609a2244c385070e00040d78059038d0cfe203842709a90b9e181833f0699060618f831d0781057624d834e82b310bc1f7402985ea04dc0ac400f85ea06c409b815d03020b9c007802888830d2c218c4230585104e03a83fb827e07421fac2bf06d50f1e14d83b8871f13540fa848882c3096c16440dd87a60fec2098435041e0d8426380dd01de0c7c18e83450782058412e824705850cbe1e383bf071e10d4197406f80de073a19ac07304d6003c04b425d84ba0fd2138c08104f212e419a8270883f09e415b83cf015610bc197c271065e131a20ec49d041d10660db848e882f03b41074415854a0d62208c13b03a10ffe152836306b10fa606e820c87b702940f343b3836e07d40ec43a1802208aa198c33106b90de60e081c300010c9e1a68411064d07f61828121069a12340e241f785e6137a0d1c30b034613720d9c1ff07fd06060d9818080ff06fc03f81fc833306640fb820a86df0fa414e412383ae0e840ec40e981d20e1a00bc0170246054a194c153021205420fec1fd03b10ade076820c82c30cac0b0825d07090956073820c83df06640f7820a847b0d1c15b823c82c30cac194825502c1099615a835a847b08041af421f86de087a116c1f1041907ee261848a83bb07dc0fc838683430d1c0f884c682c703b406f844082c30c741d9407d870e0f6c1164053803e0bc40a9403383fa07ec1bc8387037e05d40b98033006207740b08163047a0dcc03e826500a500be0d0802f02e910361e184b887ff06fc1a384b9077e10d426343f584aa0f021f8c347098d067e0cf820a8743051c1d042a383f60a8a1d0c14500f902be057820a854706fc0a381d6842b06c410a425f8742090a129c1b707ca071c23d83c28377088412f82a304a506be0dd81bd06e5028e0d781b3096a011405181e8851f0a3c0f543e5836e07621f0c1b703ad0f7e15a83ee807b0fd401e43a388320e8a1edc41907bd0ece20f83e48003107c000439187b60eca1c7c3ff07e10e2e1ff83e0808f105c0234389882e105217dc43105f5014e218805285f7103417d40538722014a023c38f008d00f61c5803c870f0e1c01e418f837e133a088c18f0221015605b805486e30e2401e400186e20002207c32706560c740d583c0879b0f6c1e643cb88620f2a066c04d01990f760b581e483c7078c0bc43a182da07921c1c03d070610741d043b9867a0d3a1b7c36f07b90e26207838885670cf41dc84d3069d09be094816b02f1098e13182b304dd0fbe19e835e811f0204047437b86f60fba1f5c34105360d3a11ec3eb0479024e049838d038d1386156826885970b2c16c428985120bdc0128236815f02bc25c44df850a0cea1d5c1b7038901f603f807d06e9072609081b703910df61be83aa89bb0d34208832a897302040ec4409836606bc02242cb8972102213ec27d05950e66182834c86ff0dfc1cc4385870a00f2262c079039d106e06a81ed04310ea620d83a88597096c16543e787ce08f21f4c3f306ef08f41bb83e8872f0ffc1cb43ed868207fc262834c8727121c105436d85b20cb41a640ab88620fb202ac055051e02aa031c00100c60db420e839289b707d410544d9891a13521f1c07304d50dbe1b783e30479135e0dc81c489ab0cf41a644d38836109a268c33106bd133e0ff81d8899b0cc41a743e587ca08f2265c143022513260b581ea896b080c25a44c7856a0d7a257c2f7095d13161af842f084104360ad810d02b9130e2588210898309341258354897f04ec0e644ab850e12aa25ec33d061a0d3225dc341069d12e620b842885c7088c17144b782020a1c04c44b5840a0112066c18b019a01121bec37d0775109614484a8873f0dfc1cf4405884a1012259c12f03990dee1bd83fa8737107c1cd43b1884a0ec2258c47b07a10eb620f83ac895f0a2419d44ad850a12ae1b1833a89530d9419d44078836101a253c075039d12960ff835e878300f411e8385083e0f92120c241055d0e061e08381079e0832251c2a704d1127e13f849e89430ab41ac449f854a09a224ec3d707fb0ffc1fe449b858a108e211842507f110460588410893301ac0e743c986fe0f2224bc2f505c110be218842e892b0ad416243c5886a0efe20d83c4876f10d420d83ee872b0dfc1df438d876e10941ca406780ce09a20e9c07903a5060601a818086f300f41bc838c892700d40224491824a0712088c1110295040e07b81030089123e09081c4891b11f4213448b8372071a244c20d090f0f44058c425084502be1e7809f88620f0204ec0b1015e00c404f809d06eb000401e8371083e0e121b9c00106ea0dca242c4170811120e0db81c687b30dfc1ec4481800208f41b9841907cd11fe152835488fb0dec1dc447b884a0eda23cc22304cd) (ReplayFast.packedGroup 6 0x82c10681ad033a010206bc20708ed033e06c80e8819b077c0858148818b0cf4210842d085e0f641ae83ef0416083418f80c5035a03c2056c3b709a102861bc8122812f0604132406f81020f8a031c32d068a0b6c16c8307043d0146111826a803b00741244003800611ba020c0d70081000e232801300a207d423b83dd005a0a0c1b58443067601c400182f5032501460098051050600b422e806180ea074409d835680a3004c01681f500a2110c073825507020f3c1e883d7013e10bc23d83fd07660ad4263808306860d1409c8483021201840de82450901014614181a0805b0a0c01282f7051208e4110802c80830e141c38119035d00f61498014805b0984020804f021a056a009c46f0026119200ac2b504ee049a009c01303ea0054226802d07ba10f2016c01303ea00542268089015a0f7c21c8395079201bc22381b7038a0ecc11384830212020c0314013802a00b400981f5007a0f3c21783df08ed00f60fa8255094e10fa009c01503ea11dc00980cf079d004e1418015005a07d423b833d015a067c009846103de082c0fc81a7098a06fc0fa8199056a0e1421c83bb07360eb41e483cd028a063c0ef81e101060282009c33d00de113c1ef843301620014038826904d60a4c15582a1065e0d2c0b68301071a001c01b801302fd00b60fa8015005a022402883cf07a2027c23d83b3044e0514071803c80a3095404b8444805b07d405680150506022401683cf07a2027c23d83b3044e051401ec1b7038a120c08f8382805b06dc056819f012e00b415a846106b60d1c1dd81ef045a082c0fc8439028a053c077839507920f340e58371007a0ecc0ef81e100a20e741d780a1814208ec0b3409784160b04106402d805a001403880ad04d209ac15582a1067208740b6838d000e0cfc19a8037002611d4235817902fe048413b82ef032a0c0404b840705b900b60cf820b041a0b042294015802a0a0c01684a7088d00b615a81f5034210f4073825507020f3c1e883d7013e10bc23d83fd0766131c1b08083010a0d0c1a281870756120c084800906e60dd41f3829904ae0b1a00ac28306be129c15a81f50342033421f83cf07aa0f5c073809f085e0ff426884c706c2075c0ec8343068a0c7c0d481450106021412e82c7053206041f38373005a00521afc283034207d422180e704aa0e0424e83cf07a2051c2008439013e11ec1d9848300ae09a414982b506be0b1c1a18345010a0972066c43f01ce033410743dd81ce0f721f1c32b07c90f7610683d1078b02c41e343bb868e092c1e2835e874307d424e843907dd0e3605284bd0485011e19881d6802b0054023436f826605040034211856a06a420e816083bb096c20741bd84ee11a20d0c07109c104e610683cf07a210bc23d84d10389038e23b80e3027106660d08454827310b41e340e3872a0f64071805b86de06f402d40e38332038c10681dd0421018e0048062825704ac09c80068707014403141dd834e0772071c0d701c60e1a1b7c117035d07e60fc83e8835f06bc0e2435b8342118a17cc43908660e5420282f886af074409c8192867f08a41f140f581fe03d402241f383e60674105412f825e0712118c21d04610b2613d846882a3132c0a8400b801609b2008c267002209a2162c26704d213041d0415b8096013c0ad4245858a09141644339888a0cbe15582a104850cae15a832e86370d941ab431981f20852188c10903b5096612c832a84df0c2c1a641af835e072a126c417079e027c0558270849706fc18c4227836e07d40eb420789b6121c26a41d381da0e3a096c12d092d0726239812108b904be1dd847d090a109c1b6408d871a0232089c4270666101c16c40cf885e0f7a066c1a9088d012606780cd03160114024809a816f06a422440b5836e12e2053c1a90635001605a816b000a079413f8283067207b425080a6816b04bc0e940a788de0ad423b845d07de06dc21c83c906dd00160b580a7000a0d6c12183dd03d6033c1138207016a044c0be8115062209bc05a817d060202dc10e822b08ee11cc19f82dc81730b74201840b085e0e540e484c708b102d605c80b504d1081e0c582068457112c1768472822705ac0898179040f028c10340b784ce02dc1354227844608aa002c16b014e0f740028131022608ac1138243061e07ac0bf80cf092508ae098826705ca0aac1878242800b0f740b58005032608ac13380b703d508ae0b5800504560934125824f02fa03340c580a3017e033c103435b84420aac1334335844a01dc135431b841612c420c431983fe075a120c47b016213340e3423f847e09020d7c061035d029e05384c884070a0423c41e9840607a20c4c35f03120d6a15ec2870675079e05381e6856f0bf40f24159856e05641e74117823e045c1b940f1870603c209ec12f027a001a146c0a70181037618c823f0635025e15a80dc810f0ad420f407385a20a3415e40038506000c0398021066a025c04344d385e60b8a25ec16d03d510d6188835687030e041f043c3872a1002192c3fd02c10c8e058829306a5064e1358269049608aa0c8c30b09a9052e17b8285099d0436086814a81330cf415a809904ca0c8c1908440813310cc21b80b107fa0d2c19282c2812b0254005809882bb0cf414d815c822706440c98112877f04cc0e6436f897210ea093c25b0585)) (q (ReplayFast.packedGroup 6 0x54234405388ee01461ac836501210136008802508b9008604880210886015c026847706ca0d62026c01100ce117201bc42d072a120a010c07700d2005a002c00500420aac1508007048600dc0314043800a02f404e810880770f6c003403381e600cc0b480b302f900be141833a802300440484019868e1292008c01108e60efc24c836f01c500460e68115002211bc021845105ae00ec01781ed021a0284225822b08ee006402883330819004601d8011005d010e24c813d0966038a01dc4a7087500be0e7810d0896126405680d500ae01ec03c8075000e110c21d8107077e12cc0e6847308a2045408781e508c2028c10b8195009a00ec0218477061a018402d846f0526040c07b80dd031a02a417f802f00a611a40dd824305220ac41f64043809a028408280430369028e0538107014502b610c810d089602c408383bf0966073c0e684c508e6114402b8075021e110c21d81e5015a1182058c499000e01ec0e740ad86ca11dc051c0610145029e1b2847681470da423740a186ce1052030c11d00c1027601b80ca8123002c232408d806602fa00ec33d0772007421040518162101408e8050801306dc241800901160c42044c21b042e03fc25a408788de11dc221808387be0f1421940098012122200dc01b01d6024203fc4d90905019e241847d00cd00460f6801080d703840ae4067884e0f1a01cc2b504e500d601c8035096a079c12f406382da028c0be403381e605a40f4403182e20792017c3a5074e027c1d882a300fe00bc0ba8385006600c4050406181c20a6c02dc30d06820d44216839f072200bc04e815f032e05ca028c30d06d9012e150828c808f12341cc4001870a0f04000834105ce0c0c16a816505f61082020c4bb004f12342454025890602040464017800a001a009c29304f21252008c08104f20042005c1f5002e002c009802708b9005e00b83ff08dd005e0098017001600940fa806108be009e040827907c50096238804108b1005e00982bf001611dc020845c801704340054011856a02b2005c06b002602240058011004a00340fa822b08de01ac11780130352105c1e783d107a610bc20283a9098e07242398343002e018a005c0110026002c012c0670891002e03582810016042c009808900d600340088163004a07d40d48417008e11ca012c1f5016e11b4023820e80230ffc005c00b08ed003614082f3044608dc11a804b004e0034171400b80a2002c00980870105002e009806b011211dc008828505e6088c0fb8237046a012c01382cd00150046028801108960094239404785da0f3c1e983d5013e10bc078804707520e2425c831d002e070426881c306e60ae415d838707ce0c1c12c405180260224035828100b60bcc1118237046a012c028807b004d016e23b81190895004622f845b067a004c1cc8421085a027c1e583d9014e05340fa801103e6016c0668460814f029c22d40ad865612e4056827080d7033c0fa801300d602bc06b80d880d70ffc03540d9815e036206bc0d708dd033e08680ce81c7075403d800681bf0bf40f540cf83ea01ac00980cf0895036622b806f08cd033e1ff80d907fe033a06cc46703520ad412640d781da020415a832b04e20dec0b040cf815e112c23780ed042102ee0f180ba80d701ac23b40af84f609e4233406b80d6004c0fa806108dd01ae03582bf0082004a042c44b05e211a2035c08500d612fc22e401183ea136c10681a501be113c008843e80d7004c0358461089607c40df81a9015d01ae042801308ba112c0d480cf08d2114400f82f1027e0fec26d807b00d60f4c00383a902d60542067c1a901b102160428476819701dc0614085810a021c00940c585d6026e26a8113025d021e0fa8061048d021623b808508e50046002827f054e128c0088069000d0216009808500260c140e9846e810b117413f8305071e037c261844281071164033c1f50102021a030c2b502b1016e1828207071e0674067404183ea091a00cc30d0195004e00982090876026c020801905ea000c255845d08ee07d4033809f01c60f842288143026e00a417081950602081a00cc041002610ec225820908ba000c02d836300c211a40fa81a909b60bc41e783d3013e0ea41f083e50106021400c815302361144189847e80b7117423b820900060afc19e81a901ae07d41d084db06060c2424e82b907a20f9c1bb842d08f60fcc1a7805b053901861528202808311cc020843b0412000c04d806108ee0d8c15280c480c3004c22e80610895007621781888033006400e404188e6004c21d845d0412000c15f8040818b031416240a78936111a012c1210049026e143800280cf06dc19e83b50842123a030c1f5014d009619e82ed03fa0c1419982cb09a9008615582a10719004e21d80130412000c03a80210822112a010c44b050601d4134802101360b3c2578060804300940108192802710ec104814d00ce004c03a849f08ed019e21d8075050604640fa81d1082606a40a0813308a2082c003830b07a20c8c0334119893611ca086c1cd039e01ac095410b80f21382084c0a5000d03c604f842f066212e2066c3a3037e0d1c066824a808f10bc04f831f028e011a077c2f103b903a61b482bc8047008c0ab40e3834a0e4c0c840d98616035a062c2f70959010618284d5085a07d406283d9072a) (ReplayFast.packedGroup 5 0x4230806500a5000604880650876004422e80630002110c02e80e10099000602f805108ee0004010800f08a20c2c02c80410062012c01d405f80ca10ec008845d00c607b403740318082079c12780310485016602884770042000400784510616030406180a501f603cc25a80410096001c0b781e480970c2c008845d044a08a42348473024a0312020c0650876014423b802100c609b4140846900861352019c02708e5003e01a808d0186032407d8409096a085a000c05108ee0cf4008845d00ca10ec031800f0896009c0008473001a00cc2348461003e06e4020848b01260a5c14a83b501d6036c2178096801f014423b80650876018c0338021056a01ac221833d001e0d340218469050209a2021c33d084210bc132842b07fa0ad400a8161052e0a5407580db0301003e1808305061611cc2288203001d0006032843b0022117402c805f00a211dc15a8063029a009c239800d006611a4042846104b6007c021830906060004025829508620ee2025c3e70902045c194837d09ad000618482b5067a066c0d5809906420a541328001086e036c192404384b60cf41a684dd064e1104210842903060a5c14a842f071208f40774027860a009a019c05108ee019421d806300ce008415a806b0886053419e800d08d2021412d81a308a2010c01a82130066012c18783150485019e02883f480cb0084141826880c709d40108268804f0b5c008845d089608ac0e4809a802f019403680168043009c0318067004e0084230807104ea0afc005833708ca07fc254808680cf009c13a802108c2004422e806704ee11a4257844b04ce11e415a8019043a11cc11581c905f1019e013806384f210ea030c3650005009e048802108c2009c029c1b30875009e0138469050200842308057057e00440388443005a112c1a3805308ee10941b282e905e611cc0e4826706aa08740ff83010171014e15a834705360fac041815d003a1084215820101ca02ac21783fd00fa099416182630515009e010846100ae004422e805308e6018423b8341004e0e62030c01108ba008423081b900ae071c1da83bd085e0ff4005846506ca0ad41f8841b02c1014e12d802108c2015c030843b00c6110c03b8069000e014c117801108ba06e41a081c7077a11f41c58427069a09bc1808451025a04c4225808505ca007c11840638876038415a816107ee10bc00c40618042118402b801108ba01c422180610896018c23281a901ce07ea031c283056a018c23b84a906ca0d5416f826680c70a6c1f58423024d0186141800b05ea1194254847703fe020a010c01108ba0084228805108ee0c2c02b807e80b7))) (q (q (ReplayFast.packedGroup 4 0x10ec003847700020a7c1548243001211cc14982bf00221174030802d086a11a42288015036e0f0c2484009800e11dc002843b057e018417a802e800f0afc000800508760a4c0038461097600b4234842b07fa00f40004007800e0004149845106160d4c21583fd000a10ec0008293057e00b402d4007800a10ec15f800300221174002843b00020a4c0038009022a04dc239830506a610b41ca83aa801306c40bd816901ea085408880230969001e0d8800508760d2400082bf04a2001c00482af047e0c5c0148111051d00260d880f90632005c01a80ba800f000412882bf02ee04dc09a8129062e0a3c003838d047d0016048827900020a4c002800908ee0ee4210842b01560ff400780eb01b6022c009822f056a00e400e807c80270004149805a801f004c0004005800a0004149801108ba0d9423b803707710026008845d00ba0022002c279000a110c070801108ba01740124009855a110a002c00508ee0ab400040058122004422e80010526003c234800508860174070824107f209f2002c00f08d20afc057800105260014228830b00860d4a002c25b002211740008293036e02040028421085a10ac04f839506fe0ff405a81db038a006c13e82c3018e06140044005852612ec1a9846106020012007c28106760bdc17980328003) (ReplayFast.packedGroup 3 0x11a400f8483077a0e5c21d82c9011d001e000846f06d20242002c43b0022117402b800108de017422182a704fe09a2001c091000202842374001800a10ec15f8003002211740db8009000a10ec00082bf000e018418d808904a20a7c1418243056e037c10280550091001e000829308ee0acc23b8007004e11cc008845d00020a4c0e2811509a611a41dc842b07fa0052004c0070022117423081b9001211dc0008293097610b41ca81c5022a10ac1fe802708e6134c02d400988c2001421d801108ba0afc03081b900020a4c154829f005e090c21a82b508a2006421c8437072a0ff4248801508e60bcc2344007800a)) (q (ReplayFast.packedGroup 2 0xb4425b809502aa08cc01540058506000e21d801108ba000c23b80050896002c232800908860174008845d000211bc13f84cf05ea120c19e804708e50026002844b00161194000846f0296001c13f84cf05ea03f2002c01108ba000c23b8005090611f42138009029a0034129847280130014008845d0876) (ReplayFast.packedGroup 1 0xc0058465000e0014000846f0202086c10c818b00120114027807305a500260808219043603a401f80d301a2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1138941 : (runProg 5 (evenMask 217) (s1138941,get4 s1138941 0) p1138941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h28 h30 h43 h51 h56 h58 h60 h63 h64 h92 h94 h106 h122 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u107 := (R u43 Z2170 43)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3929 u51 51) u115 115)
  have u67 := (R (R Z3930 u51 51) u115 115)
  have u27 := (R (R (R Z4045 u51 51) u91 91) u115 115)
  have u33 := (R (R Z4093 u51 51) u115 115)
  have u97 := (R (R Z4094 u51 51) u115 115)
  have u39 := (R (R Z4122 u51 51) u115 115)
  have u103 := (R (R Z4123 u51 51) u115 115)
  have u99 := (R (R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107) u115 115)
  have good : Claims4 f s1138941 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u63 Z1569 63),Z3764,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u43 (R u27 Z503 27) 43),(R u124 (R u106 Z2263 106) 124),(R u43 (R u27 Z503 27) 43),(R u43 (R u27 Z503 27) 43)⟩,⟨Z803,Z2753,Z803,Z803⟩,⟨(R Z1128 u94 94),Z3341,(R Z1128 u94 94),(R Z1128 u94 94)⟩⟩,⟨⟨Z181,(R u106 Z1749 106),Z3873,Z181⟩,⟨(R Z621 u5 5),(R u106 Z2362 106),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z879,(R u56 Z2863 56),Z879,Z879⟩,⟨Z1194,Z3469,Z1194,Z1194⟩⟩,⟨⟨(R u71 Z321 71),(R u101 Z1901 101),Z3973,(R u71 Z321 71)⟩,⟨(R Z703 u94 94),Z2439,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z910,(R u57 Z3112 57),Z910,Z910⟩,⟨(R u57 (R u27 Z1250 27) 57),Z3572,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩⟩,⟨⟨Z457,(R (R Z2061 u103 103) u120 120),(R (R Z4060 u51 51) u115 115),Z457⟩,⟨Z771,(R (R Z2589 u113 113) u122 122),Z771,Z771⟩,⟨Z1028,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z1028,Z1028⟩,⟨(R Z1470 u30 30),Z3658,(R Z1470 u30 30),(R Z1470 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1606,Z3780,(R u1 Z43 1)⟩,⟨Z546,(R u124 Z2269 124),Z546,Z546⟩,⟨(R u1 Z814 1),(R u56 Z2767 56),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1149 7),Z3386,(R u7 Z1149 7),(R u7 Z1149 7)⟩⟩,⟨⟨(R Z189 u67 67),(R u106 Z1758 106),Z3877,(R Z189 u67 67)⟩,⟨(R Z646 u69 69),(R u106 Z2372 106),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z891,(R (R u56 Z2881 56) u64 64),Z891,Z891⟩,⟨(R u56 Z1200 56),Z3510,(R u56 Z1200 56),(R u56 Z1200 56)⟩⟩,⟨⟨(R u71 Z366 71),(R u101 Z1932 101),Z3992,(R u71 Z366 71)⟩,⟨(R u71 Z733 71),(R Z2460 u64 64),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z940 u3 3) u51 51),Z3158,(R (R Z940 u3 3) u51 51),(R (R Z940 u3 3) u51 51)⟩,⟨(R (R Z1312 u28 28) u58 58),Z3579,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u106 Z473 106),(R (R u106 (R Z2166 u105 105) 106) u122 122),(R (R Z4109 u51 51) u115 115),(R u106 Z473 106)⟩,⟨Z775,Z2647,Z775,Z775⟩,⟨Z1051,(R u124 Z3309 124),Z1051,Z1051⟩,⟨(R (R Z1497 u94 94) u125 125),Z3666,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3827,(R u65 Z70 65)⟩,⟨(R Z571 u28 28),(R (R Z2325 u105 105) u125 125),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u65 Z849 65),Z2788,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z1169 71),Z3401,(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨Z264,Z1844,Z3881,Z264⟩,⟨(R Z678 u30 30),Z2382,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z897,(R u57 Z2925 57),Z897,Z897⟩,⟨Z1219,Z3528,Z1219,Z1219⟩⟩,⟨⟨(R u1 Z389 1),(R u101 Z1939 101),(R (R Z4012 u51 51) u115 115),(R u1 Z389 1)⟩,⟨(R u71 Z748 71),Z2486,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z995 u28 28),(R (R Z3183 u30 30) u58 58),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z3615,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u106 Z479 106),(R (R u43 Z2193 43) u59 59),Z4151,(R u106 Z479 106)⟩,⟨Z780,(R u56 Z2666 56),Z780,Z780⟩,⟨Z1067,Z3319,Z1067,Z1067⟩,⟨(R u63 Z1557 63),Z3722,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩⟩,⟨⟨⟨Z157,(R (R Z1655 u92 92) u94 94),Z3854,Z157⟩,⟨(R Z597 u92 92),Z2344,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z873,(R Z2801 u120 120),Z873,Z873⟩,⟨Z1187,Z3439,Z1187,Z1187⟩⟩,⟨⟨Z293,(R Z1869 u99 99),Z3886,Z293⟩,⟨Z687,(R u63 (R u43 Z2394 43) 63),Z687,Z687⟩,⟨Z904,(R u124 (R u123 Z3084 123) 124),Z904,Z904⟩,⟨(R u57 Z1242 57),Z3566,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z443,(R u56 Z2027 56),Z4027,Z443⟩,⟨Z764,(R Z2563 u58 58),Z764,Z764⟩,⟨(R Z1018 u92 92),(R (R (R Z3207 u94 94) u122 122) u125 125),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z3619,(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩⟩,⟨⟨(R u106 Z485 106),(R u43 Z2230 43),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z796,(R u37 Z2703 37),Z796,Z796⟩,⟨(R Z1123 u94 94),Z3328,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u63 Z1563 63),Z3759,(R u63 Z1563 63),(R u63 Z1563 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1581,Z3775,(R u65 Z21 65)⟩,⟨(R u43 (R u27 Z509 27) 43),(R u124 (R u106 Z2265 106) 124),(R u43 (R u27 Z509 27) 43),(R u43 (R u27 Z509 27) 43)⟩,⟨Z804,(R u56 Z2755 56),Z804,Z804⟩,⟨(R u7 Z1139 7),Z3382,(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩,⟨⟨Z184,(R u106 Z1752 106),Z3874,Z184⟩,⟨Z628,(R u106 Z2366 106),Z628,Z628⟩,⟨Z880,(R u56 Z2869 56),Z880,Z880⟩,⟨(R u56 Z1195 56),Z3501,(R u56 Z1195 56),(R u56 Z1195 56)⟩⟩,⟨⟨(R u71 Z330 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R Z3975 u51 51) u115 115),(R u71 Z330 71)⟩,⟨(R Z704 u94 94),(R Z2456 u64 64),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z917,(R u63 (R u57 Z3116 57) 63),Z917,Z917⟩,⟨(R u57 (R u27 Z1251 27) 57),Z3574,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R Z462 u42 42),(R u57 (R u43 Z2076 43) 57),Z4063,(R Z462 u42 42)⟩,⟨Z772,(R (R Z2591 u113 113) u122 122),Z772,Z772⟩,⟨Z1032,(R u124 Z3302 124),Z1032,Z1032⟩,⟨Z1487,Z3661,Z1487,Z1487⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z1628 u28 28) u30 30) u64 64),Z3783,(R u65 Z63 65)⟩,⟨Z547,(R u37 Z2278 37),Z547,Z547⟩,⟨(R u1 Z823 1),(R u56 Z2768 56),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z1163 71),Z3388,(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩,⟨⟨(R Z190 u67 67),(R Z1761 u97 97),Z3878,(R Z190 u67 67)⟩,⟨(R Z647 u69 69),(R u106 Z2373 106),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z892,(R (R u56 Z2885 56) u64 64),Z892,Z892⟩,⟨(R u56 Z1201 56),Z3512,(R u56 Z1201 56),(R u56 Z1201 56)⟩⟩,⟨⟨(R u71 Z367 71),(R u101 Z1936 101),(R (R Z3994 u51 51) u115 115),(R u71 Z367 71)⟩,⟨(R u71 Z736 71),(R Z2461 u64 64),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z969 u67 67) u91 91) u115 115),(R (R Z3179 u58 58) u64 64),(R (R (R Z969 u67 67) u91 91) u115 115),(R (R (R Z969 u67 67) u91 91) u115 115)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z3589,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u106 Z476 106),(R (R u106 (R Z2167 u105 105) 106) u122 122),Z4112,(R u106 Z476 106)⟩,⟨Z776,(R u56 Z2659 56),Z776,Z776⟩,⟨Z1054,(R (R Z3314 u120 120) u127 127),Z1054,Z1054⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z3670,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1652,Z3828,(R u65 Z71 65)⟩,⟨(R Z572 u28 28),Z2329,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z859 u89 89) u113 113),Z2797,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u71 Z1172 71),Z3412,(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨Z267,Z1863,Z3882,Z267⟩,⟨Z680,(R u43 Z2383 43),Z680,Z680⟩,⟨Z899,(R u57 Z2927 57),Z899,Z899⟩,⟨Z1222,Z3534,Z1222,Z1222⟩⟩,⟨⟨Z410,Z1957,Z4015,Z410⟩,⟨(R u71 Z751 71),Z2487,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z996 u28 28),(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),Z3616,(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z1339 u89 89) u94 94) u122 122)⟩⟩,⟨⟨(R u106 Z481 106),(R (R u43 Z2195 43) u59 59),(R (R Z4153 u51 51) u115 115),(R u106 Z481 106)⟩,⟨Z787,(R u124 Z2687 124),Z787,Z787⟩,⟨(R Z1098 u30 30),Z3321,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u27 Z1558 27),Z3746,(R u27 Z1558 27),(R u27 Z1558 27)⟩⟩⟩,⟨⟨⟨Z159,(R (R Z1658 u92 92) u94 94),Z3861,Z159⟩,⟨(R Z598 u92 92),Z2345,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z875,(R Z2805 u120 120),Z875,Z875⟩,⟨(R u56 Z1189 56),Z3443,(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩,⟨⟨(R Z294 u69 69),(R u37 Z1885 37),(R (R Z3955 u51 51) u115 115),(R Z294 u69 69)⟩,⟨(R Z699 u94 94),(R u63 (R u43 Z2401 43) 63),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z905,(R u124 (R (R Z3104 u92 92) u122 122) 124),Z905,Z905⟩,⟨(R u57 Z1244 57),Z3568,(R u57 Z1244 57),(R u57 Z1244 57)⟩⟩,⟨⟨Z446,(R u56 Z2028 56),Z4028,Z446⟩,⟨Z765,(R Z2565 u58 58),Z765,Z765⟩,⟨(R Z1021 u92 92),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z3620,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩,⟨⟨(R u106 Z486 106),(R u43 Z2232 43),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z798,Z2722,Z798,Z798⟩,⟨(R Z1124 u94 94),Z3333,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u27 Z1564 27),Z3760,(R u27 Z1564 27),(R u27 Z1564 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1582,Z3776,(R u65 Z22 65)⟩,⟨(R u43 (R u27 Z512 27) 43),(R u124 Z2266 124),(R u43 (R u27 Z512 27) 43),(R u43 (R u27 Z512 27) 43)⟩,⟨Z806,(R u56 Z2764 56),Z806,Z806⟩,⟨(R u7 Z1146 7),Z3384,(R u7 Z1146 7),(R u7 Z1146 7)⟩⟩,⟨⟨Z187,(R u106 Z1753 106),Z3875,Z187⟩,⟨Z631,(R u106 Z2367 106),Z631,Z631⟩,⟨Z882,(R u56 Z2875 56),Z882,Z882⟩,⟨(R u56 Z1197 56),Z3508,(R u56 Z1197 56),(R u56 Z1197 56)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u37 Z1907 37),Z3978,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u7 Z714 7),(R Z2458 u64 64),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u27 Z919 27),(R u63 (R u57 Z3117 57) 63),(R u27 Z919 27),(R u27 Z919 27)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z3575,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z467,(R u57 Z2083 57),(R (R Z4074 u51 51) u115 115),Z467⟩,⟨Z773,(R (R Z2592 u113 113) u122 122),Z773,Z773⟩,⟨Z1041,(R u124 Z3303 124),Z1041,Z1041⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z3663,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z1629 u28 28) u30 30) u64 64),Z3801,(R u65 Z64 65)⟩,⟨(R Z569 u28 28),(R u101 Z2304 101),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u65 Z840 65),Z2771,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z1165 71),Z3390,(R u71 Z1165 71),(R u71 Z1165 71)⟩⟩,⟨⟨Z258,(R (R (R (R Z1788 u3 3) u33 33) u39 39) u51 51),Z3879,Z258⟩,⟨Z652,(R u106 Z2374 106),Z652,Z652⟩,⟨Z894,(R u57 Z2923 57),Z894,Z894⟩,⟨(R u56 Z1202 56),Z3519,(R u56 Z1202 56),(R u56 Z1202 56)⟩⟩,⟨⟨(R u71 Z368 71),(R u101 Z1937 101),Z3997,(R u71 Z368 71)⟩,⟨(R u71 Z739 71),Z2475,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z970,(R (R (R Z3180 u30 30) u58 58) u64 64),Z970,Z970⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z3596,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122)⟩⟩,⟨⟨Z477,(R (R u106 Z2169 106) u122 122),Z4147,Z477⟩,⟨Z777,(R u56 Z2660 56),Z777,Z777⟩,⟨Z1058,Z3317,Z1058,Z1058⟩,⟨Z1553,Z3716,Z1553,Z1553⟩⟩⟩,⟨⟨⟨Z153,(R (R Z1653 u92 92) u94 94),Z3829,Z153⟩,⟨(R Z595 u92 92),Z2332,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z864,Z2798,Z864,Z864⟩,⟨Z1182,Z3433,Z1182,Z1182⟩⟩,⟨⟨Z287,(R Z1865 u99 99),Z3883,Z287⟩,⟨Z683,(R u63 (R u43 Z2388 43) 63),Z683,Z683⟩,⟨Z902,(R u57 Z2928 57),Z902,Z902⟩,⟨(R Z1231 u120 120),Z3563,(R Z1231 u120 120),(R Z1231 u120 120)⟩⟩,⟨⟨(R u65 Z418 65),(R u56 Z2025 56),Z4018,(R u65 Z418 65)⟩,⟨Z758,(R u57 Z2506 57),Z758,Z758⟩,⟨Z1015,(R (R Z3205 u122 122) u125 125),Z1015,Z1015⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z3617,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩⟩,⟨⟨(R u106 Z482 106),Z2223,Z4156,(R u106 Z482 106)⟩,⟨Z790,(R u124 Z2688 124),Z790,Z790⟩,⟨(R Z1102 u30 30),Z3322,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u63 (R u27 Z1560 27) 63),Z3756,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩⟩⟩,⟨⟨⟨Z160,Z1712,Z3866,Z160⟩,⟨Z602,(R Z2351 u42 42),Z602,Z602⟩,⟨Z877,(R u63 (R u56 Z2808 56) 63),Z877,Z877⟩,⟨(R u56 Z1191 56),Z3446,(R u56 Z1191 56),(R u56 Z1191 56)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3960,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R Z701 u94 94),(R (R (R Z2434 u103 103) u107 107) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z907,(R u63 (R u57 Z3106 57) 63),Z907,Z907⟩,⟨(R u57 Z1245 57),Z3569,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨Z452,(R u56 Z2031 56),(R (R Z4029 u51 51) u115 115),Z452⟩,⟨Z768,(R Z2567 u58 58),Z768,Z768⟩,⟨(R Z1022 u92 92),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1461,Z3632,Z1461,Z1461⟩⟩,⟨⟨(R u27 Z496 27),Z2241,(R u27 Z496 27),(R u27 Z496 27)⟩,⟨Z800,(R u101 Z2736 101),Z800,Z800⟩,⟨(R Z1126 u94 94),Z3335,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u27 Z1565 27),Z3762,(R u27 Z1565 27),(R u27 Z1565 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z1604 u91 91) u127 127),Z3778,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R u124 Z2268 124),(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨Z811,(R u56 Z2765 56),Z811,Z811⟩,⟨(R u7 Z1148 7),Z3385,(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩,⟨⟨(R Z188 u67 67),(R u106 Z1755 106),Z3876,(R Z188 u67 67)⟩,⟨Z635,(R u106 Z2368 106),Z635,Z635⟩,⟨Z884,(R (R u56 Z2880 56) u64 64),Z884,Z884⟩,⟨Z1199,Z3509,Z1199,Z1199⟩⟩,⟨⟨Z360,(R u37 Z1913 37),Z3981,Z360⟩,⟨(R u7 Z725 7),(R Z2459 u64 64),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u27 Z922 27),(R u63 (R u57 Z3118 57) 63),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z3578,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u106 Z470 106),(R (R u106 (R Z2164 u105 105) 106) u122 122),Z4107,(R u106 Z470 106)⟩,⟨Z774,(R Z2593 u122 122),Z774,Z774⟩,⟨(R Z1046 u5 5),Z3306,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z3665,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1631 u28 28) u64 64),Z3823,(R u65 Z65 65)⟩,⟨(R Z570 u28 28),(R u101 Z2311 101),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u65 Z843 65),Z2786,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z1167 71),Z3395,(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨Z261,Z1818,Z3880,Z261⟩,⟨(R Z675 u30 30),Z2379,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z895,(R u57 Z2924 57),Z895,Z895⟩,⟨Z1210,Z3524,Z1210,Z1210⟩⟩,⟨⟨(R u71 Z370 71),(R u101 Z1938 101),Z3999,(R u71 Z370 71)⟩,⟨(R u71 Z745 71),Z2477,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z971,(R (R (R Z3181 u30 30) u58 58) u64 64),Z971,Z971⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z3614,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩⟩,⟨⟨Z478,(R (R u43 Z2191 43) u59 59),(R (R Z4148 u51 51) u115 115),Z478⟩,⟨Z778,Z2663,Z778,Z778⟩,⟨Z1060,Z3318,Z1060,Z1060⟩,⟨Z1555,Z3719,Z1555,Z1555⟩⟩⟩,⟨⟨⟨Z155,(R (R Z1654 u92 92) u94 94),Z3830,Z155⟩,⟨(R Z596 u92 92),Z2343,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z866,(R Z2800 u120 120),Z866,Z866⟩,⟨Z1183,Z3437,Z1183,Z1183⟩⟩,⟨⟨Z290,(R Z1868 u99 99),Z3885,Z290⟩,⟨Z685,(R u63 Z2392 63),Z685,Z685⟩,⟨Z903,(R u124 (R u123 Z3083 123) 124),Z903,Z903⟩,⟨(R u57 (R u27 Z1239 27) 57),Z3564,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z440,Z2026,Z4022,Z440⟩,⟨Z761,Z2541,Z761,Z761⟩,⟨(R Z1017 u92 92),(R (R (R Z3206 u94 94) u122 122) u125 125),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z3618,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩,⟨⟨(R u106 Z484 106),(R u43 Z2228 43),(R (R Z4160 u51 51) u115 115),(R u106 Z484 106)⟩,⟨Z794,(R u124 Z2693 124),Z794,Z794⟩,⟨Z1109,Z3324,Z1109,Z1109⟩,⟨(R u63 Z1562 63),Z3758,(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩⟩,⟨⟨⟨Z161,(R (R Z1734 u33 33) u42 42),Z3868,Z161⟩,⟨Z605,(R u106 Z2361 106),Z605,Z605⟩,⟨Z878,(R u63 (R u56 Z2815 56) 63),Z878,Z878⟩,⟨Z1193,Z3458,Z1193,Z1193⟩⟩,⟨⟨(R u71 Z320 71),(R u101 Z1892 101),Z3962,(R u71 Z320 71)⟩,⟨(R Z702 u94 94),Z2435,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z908,(R u57 Z3110 57),Z908,Z908⟩,⟨(R u57 (R u27 Z1248 27) 57),Z3570,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z454,Z2048,Z4032,Z454⟩,⟨Z770,Z2579,Z770,Z770⟩,⟨Z1025,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z1025,Z1025⟩,⟨(R Z1469 u30 30),Z3645,(R Z1469 u30 30),(R Z1469 u30 30)⟩⟩,⟨⟨(R u27 Z499 27),(R u124 (R u106 Z2261 106) 124),(R u27 Z499 27),(R u27 Z499 27)⟩,⟨Z801,(R (R Z2748 u113 113) u125 125),Z801,Z801⟩,⟨(R Z1127 u94 94),Z3339,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z3763,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1138941 ok1138941)
