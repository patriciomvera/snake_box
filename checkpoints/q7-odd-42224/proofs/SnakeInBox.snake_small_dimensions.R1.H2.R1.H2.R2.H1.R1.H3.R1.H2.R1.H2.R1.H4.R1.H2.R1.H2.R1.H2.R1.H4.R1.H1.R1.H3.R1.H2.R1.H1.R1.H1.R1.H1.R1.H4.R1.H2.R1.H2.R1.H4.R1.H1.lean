import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s2189392 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 8560118005452542083208) (lf 101553901283135817486237712) (lf 3277083)) (node (lf 11879456909) (lf 106114751783081) (lf 4501428942933745877018) (lf 12885426183)) (node (lf 7969822186296669536392) (lf 4362559517) (lf 7382818886) (lf 17047027752)) (node (lf 88521223381137) (lf 1035945575865442438) (lf 8892402629997261095088) (lf 14228774996))) (node (node (lf 1368199) (lf 3288703013) (lf 51132995510293) (lf 3244351)) (node (lf 46732801122323) (lf 8855301943827363070096) (lf 123709890978005) (lf 16643981319)) (node (lf 121506840682651) (lf 1564735) (lf 16040943787) (lf 105565196386356)) (node (lf 1351843) (lf 7969930299079227113608) (lf 1007709) (lf 136353804124246))) (node (node (lf 95118293082253) (lf 4228243499) (lf 122060287959238) (lf 3211601)) (node (lf 116560313385109) (lf 4228276263) (lf 12913153249393756454942) (lf 131951596797976)) (node (lf 6375612447) (lf 1144019321196232862) (lf 132507057627309) (lf 116560715481146)) (node (lf 3557072901) (lf 128657491869900) (lf 139654621561024) (lf 3557072901))) (node (node (lf 1695889) (lf 35737416622121) (lf 123709622493337) (lf 3342703)) (node (lf 13745439023113) (lf 864792845361676440) (lf 53332622835744) (lf 131951865233436)) (node (lf 53330676293663) (lf 5704851525) (lf 8855513644349823500462) (lf 136352327729216)) (node (lf 127005338427555) (lf 8707854109071898083468) (lf 3227913) (lf 127005338427555)))) (node (node (node (lf 2483101701) (lf 32438747488291) (lf 132505178546321) (lf 3326245)) (node (lf 7674638256168252833928) (lf 97318390276241) (lf 122060556427418) (lf 1105999)) (node (lf 10404224882845128286226) (lf 483357) (lf 132506789404873) (lf 11543273516)) (node (lf 123705863938193) (lf 44535120453641) (lf 8187953202) (lf 15435874383))) (node (node (lf 40133852209157) (lf 95119232770189) (lf 50583239688212) (lf 3195205)) (node (lf 29138736029701) (lf 417827) (lf 123709890928797) (lf 85772107743256)) (node (lf 88521223348365) (lf 4228341807) (lf 7584194667) (lf 116560312827956)) (node (lf 24741763391523) (lf 8560262142083443753096) (lf 140203706269886) (lf 136354475212896))) (node (node (lf 112160656195725) (lf 7449600047) (lf 122060220711062) (lf 3227987)) (node (lf 1677910035) (lf 3355754518) (lf 140202833862871) (lf 94568469331996)) (node (lf 6375858207) (lf 4362477601) (lf 130307833036972) (lf 131953878499386)) (node (lf 99517413499043) (lf 7315529805) (lf 3187075) (lf 99517413499043))) (node (node (lf 1695903) (lf 26941055115281) (lf 136904298930377) (lf 10200743943)) (node (lf 13745371906056) (lf 1116998273120665752) (lf 8302034753247350751392) (lf 98967321215016)) (node (lf 53330676293661) (lf 97926090784102505085681668) (lf 62129856716849) (lf 15435874371)) (node (lf 22542605918217) (lf 909391) (lf 3244303) (lf 22542605918217)))) (node (node (node (lf 4630814725) (lf 102816082665643) (lf 6107603027) (lf 3309873)) (node (lf 5570207763) (lf 132503030833297) (lf 6241869909) (lf 14362001415)) (node (lf 120409073885339) (lf 4362444829) (lf 136905372803273) (lf 116559775957036)) (node (lf 8265006124671624773776) (lf 43985364631560) (lf 136904768684216) (lf 16644694136))) (node (node (lf 79790579942186610048679940) (lf 1062946280693907596) (lf 118761551593620) (lf 3342663)) (node (lf 46732801122309) (lf 1482805) (lf 1008927827197329564) (lf 102264782405656)) (node (lf 990879889489084564) (lf 106115691405471) (lf 7584194637) (lf 131953475846196)) (node (lf 3557072931) (lf 876623) (lf 17114734817) (lf 136355548954736))) (node (node (lf 647185) (lf 12819226795) (lf 119311441764505) (lf 3277151)) (node (lf 5838659603) (lf 136902151184565) (lf 8265145767599913156766) (lf 10469531676)) (node (lf 14966595743) (lf 12953575585) (lf 62129856929839) (lf 109964048269376)) (node (lf 25841275035683) (lf 14832771277) (lf 3252619) (lf 25841275035683))) (node (node (lf 2214731785) (lf 62126769446953) (lf 9150593986187843240136) (lf 11274616839)) (node (lf 119307280507017) (lf 105015911211163) (lf 15705358498) (lf 109962437656616)) (node (lf 53330676293649) (lf 14228750533) (lf 62129789599792) (lf 13893173320)) (node (lf 22542538801160) (lf 1958095) (lf 3178773) (lf 22542538801160)))) (node (node (node (lf 319495) (lf 129205167022243) (lf 102157552558725185994768402) (lf 3277117)) (node (lf 15944596496403) (lf 132504104607889) (lf 6510321741) (lf 15435874311)) (node (lf 2214830101) (lf 434221) (lf 1925227) (lf 131952938975276)) (node (lf 3422904355) (lf 114912455614601) (lf 8255266875) (lf 126458065109076))) (node (node (lf 110511187435657) (lf 3288719403) (lf 51682885648454) (lf 3260747)) (node (lf 117108525703317) (lf 12349513892) (lf 1826911) (lf 13892780056)) (node (lf 1302559) (lf 140200551866543) (lf 893005) (lf 12482797626)) (node (lf 3557105701) (lf 1925325) (lf 16712081601) (lf 3557105701))) (node (node (lf 9961593105864873607174) (lf 8781505959783715651750) (lf 119311441666201) (lf 3244399)) (node (lf 86871620378758) (lf 106115288604825) (lf 53332690051105) (lf 116558702215196)) (node (lf 14966579351) (lf 581699) (lf 140203907735787) (lf 117660629778496)) (node (lf 6912532515) (lf 13758931085) (lf 3326211) (lf 6912532515))) (node (node (lf 5436088337) (lf 91882494649641645491191824) (lf 9150593986187708924056) (lf 12080021511)) (node (lf 119309428072601) (lf 104466155389082) (lf 557092) (lf 123156577386536)) (node (lf 88521357631641) (lf 98531217785703672605851654) (lf 16175194289) (lf 131954818023496)) (node (lf 128105521160329) (lf 62128917192777) (lf 3227927) (lf 128105521160329))))) (node (node (node (node (lf 1335431) (lf 8560118009301034123400) (lf 123709085556881) (lf 3178785)) (node (lf 14026940557) (lf 132503030849705) (lf 14967087323) (lf 12886007872)) (node (lf 7969822190145161576584) (lf 532539) (lf 7382818854) (lf 98967589650476)) (node (lf 106113677893785) (lf 1646665) (lf 1007699) (lf 14362992726))) (node (node (lf 1630343) (lf 7315234853) (lf 50583239802948) (lf 3277119)) (node (lf 15944596496389) (lf 434227) (lf 123709890977949) (lf 16644104312)) (node (lf 86322065875085) (lf 4362592315) (lf 1925291) (lf 12080144436)) (node (lf 11476983971) (lf 8560226109437932765320) (lf 893021) (lf 17047404630))) (node (node (lf 112710479126669) (lf 7449468971) (lf 999917878962077846) (lf 3244369)) (node (lf 116560313417877) (lf 4228177943) (lf 12913153249393488019486) (lf 136349643374616)) (node (lf 4228112411) (lf 1581121) (lf 131957302051020) (lf 117660227125306)) (node (lf 88253503491431971867082756) (lf 1679437) (lf 139654084690112) (lf 88253503491431971867082756))) (node (node (lf 1302663) (lf 62125695688745) (lf 136903762026697) (lf 3252619)) (node (lf 18143619768329) (lf 1116998273120764072) (lf 53332488618016) (lf 136349911810076)) (node (lf 18143888220177) (lf 4899512325) (lf 1974385) (lf 17047224384)) (node (lf 783718705347707014) (lf 663631) (lf 3326217) (lf 783718705347707014)))) (node (node (node (lf 4630585349) (lf 10994520702001000833058) (lf 8855446076609906966728) (lf 3326247)) (node (lf 1543675923) (lf 132503030833321) (lf 1810525) (lf 1695879)) (node (lf 10404369013426501156891) (lf 4362510381) (lf 132506789404841) (lf 109962706092076)) (node (lf 123708011454621) (lf 44535120437257) (lf 2039929) (lf 15436734566))) (node (node (lf 22541666230281) (lf 130303739125901) (lf 120960776315076) (lf 3227973)) (node (lf 46730922074117) (lf 417811) (lf 123709890863261) (lf 92369177608216)) (node (lf 121506840682645) (lf 4228341791) (lf 893035) (lf 117659824472116)) (node (lf 29139809902627) (lf 647245) (lf 17114800369) (lf 17047486560))) (node (node (lf 112161729937549) (lf 12819243183) (lf 123709622509781) (lf 3277139)) (node (lf 2080579607) (lf 4161060886) (lf 140202833862815) (lf 98966515908636)) (node (lf 10805829787) (lf 35738289045536) (lf 131957301805228) (lf 136351925076026)) (node (lf 99517413531813) (lf 6241755205) (lf 3195139) (lf 99517413531813))) (node (node (lf 1695919) (lf 62125695672361) (lf 123709622395033) (lf 10201653272)) (node (lf 17593863946248) (lf 1531963) (lf 1925351) (lf 102265856147496)) (node (lf 35736342700049) (lf 117111747322053) (lf 62129722499121) (lf 16107044931)) (node (lf 26940786663433) (lf 1712335) (lf 3260687) (lf 26940786663433)))) (node (node (node (lf 1105927) (lf 102815948431523) (lf 5704933395) (lf 3178813)) (node (lf 5570224147) (lf 106114751733905) (lf 53332555767885) (lf 14362402902)) (node (lf 119857371906203) (lf 532525) (lf 132506789159081) (lf 117659287601196)) (node (lf 8265006124671624741008) (lf 43985364615176) (lf 1007723) (lf 2080847))) (node (node (lf 79791760533807327459983364) (lf 1062944631225090188) (lf 120960574849172) (lf 3162443)) (node (lf 83417800140907063963435012) (lf 3557072917) (lf 1008927827197264028) (lf 105563317338136)) (node (lf 990879889489084556) (lf 140200686117051) (lf 7584194605) (lf 136351522422836)) (node (lf 24741763391493) (lf 12175328519692063703106) (lf 17114734785) (lf 17047617648))) (node (node (lf 385055) (lf 16040452267) (lf 123709622509769) (lf 3318163)) (node (lf 5838725143) (lf 101716973658265) (lf 9371954918371161129118) (lf 109961632350236)) (node (lf 10671579287) (lf 12953526449) (lf 62129856897071) (lf 12885549120)) (node (lf 2751782947) (lf 15906513101) (lf 3260675) (lf 2751782947))) (node (node (lf 3288473609) (lf 62125695639569) (lf 9150593986187843240088) (lf 11275395112)) (node (lf 101715094446217) (lf 104466155389082) (lf 7315431461) (lf 11274936360)) (node (lf 87045020344130017658339344) (lf 1630279) (lf 62129655382064) (lf 116561655005256)) (node (lf 26391030841352) (lf 1712209) (lf 3227925) (lf 26391030841352)))) (node (node (node (lf 581639) (lf 1053937981860438178) (lf 1744981) (lf 3309885)) (node (lf 29138736029715) (lf 8855301943827497320616) (lf 6510321693) (lf 15436144742)) (node (lf 6241394717) (lf 434205) (lf 7449976939) (lf 136350985551916)) (node (lf 225203073663139875) (lf 128107668906181) (lf 8255135803) (lf 131955623329876))) (node (node (lf 110512261177481) (lf 3288719399) (lf 51682885648406) (lf 3293515)) (node (lf 117110136316053) (lf 12349513876) (lf 53332690034775) (lf 116558433779736)) (node (lf 2214846491) (lf 140200551866527) (lf 892973) (lf 109963645616186)) (node (lf 2751766533) (lf 1794255) (lf 16711950529) (lf 2751766533))) (node (node (lf 1187975) (lf 1450033) (lf 136903762043033) (lf 3260783)) (node (lf 117658348609670) (lf 136902151184553) (lf 53332555735073) (lf 117658213859356)) (node (lf 1318945) (lf 680003) (lf 140203907735783) (lf 123158187999296)) (node (lf 6912598055) (lf 15906611405) (lf 3350935) (lf 6912598055))) (node (node (lf 5436219409) (lf 97318524526761) (lf 1794139) (lf 12080701492)) (node (lf 6789122479188201341064) (lf 12550750362) (lf 7248314404) (lf 126455112319016)) (node (lf 106113677910173) (lf 98531217821735768159698950) (lf 16175177961) (lf 136352864600136)) (node (lf 6789194545579406164104) (lf 53331750363153) (lf 3277079) (lf 6789194545579406164104))))) (node (node (node (node (lf 1327238) (lf 8560118009301034107016) (lf 132505178579089) (lf 3211553)) (node (lf 11879587985) (lf 132504104607919) (lf 14832853147) (lf 1105987)) (node (lf 7969822190145161560200) (lf 483381) (lf 6912786470) (lf 102266124582956)) (node (lf 123705863938201) (lf 44535120453701) (lf 1007667) (lf 15033172047))) (node (node (lf 1122313) (lf 97318390292621) (lf 50583239802900) (lf 3350935)) (node (lf 29139004497941) (lf 3557187603) (lf 121510733455517) (lf 2080775)) (node (lf 121506572230805) (lf 4362592303) (lf 1941613) (lf 109963242962996)) (node (lf 1400995) (lf 8560262138234951729288) (lf 8188166236) (lf 126458870415456))) (node (node (lf 112711552868493) (lf 4228243495) (lf 122060287959190) (lf 3293521)) (node (lf 1237015) (lf 4161159206) (lf 12913148743045081579550) (lf 17046896664)) (node (lf 4228112407) (lf 4362592305) (lf 131957302050988) (lf 123157785346106)) (node (lf 95119098552483) (lf 5436448837) (lf 136355549806784) (lf 95119098552483))) (node (node (lf 1433735) (lf 62126769446959) (lf 119311307448473) (lf 3187075)) (node (lf 18143619751945) (lf 1116998273120764056) (lf 15101321377) (lf 17046929436)) (node (lf 35736342732825) (lf 5704884293) (lf 62129856946257) (lf 14227767363)) (node (lf 1035923583015338118) (lf 647239) (lf 3162383) (lf 1035923583015338118)))) (node (node (node (lf 2483200005) (lf 10994736881380318609451) (lf 8855446076609906966672) (lf 3309867)) (node (lf 1812111379) (lf 106114751766673) (lf 53332555817045) (lf 14227767303)) (node (lf 102815008792731) (lf 4362510365) (lf 136904835915977) (lf 11543371820)) (node (lf 106113677861009) (lf 43985364631620) (lf 16712016057) (lf 16107044943))) (node (node (lf 40133852274697) (lf 792728653582860428) (lf 990910679573102740) (lf 3211591)) (node (lf 46732801155093) (lf 3959840803) (lf 121510330736797) (lf 94568200896536)) (node (lf 121506572181645) (lf 11732417495893935505438) (lf 7315742765) (lf 123157382692916)) (node (lf 2751766563) (lf 876621) (lf 17114800353) (lf 131956831289446))) (node (node (lf 253969) (lf 16040468655) (lf 119311441764553) (lf 3211615)) (node (lf 5838675991) (lf 106115288703145) (lf 140202699612375) (lf 102265050841116)) (node (lf 10805829783) (lf 12953575609) (lf 1957999) (lf 17047175226)) (node (lf 94569275629730) (lf 7315497029) (lf 3219847) (lf 94569275629730))) (node (node (lf 927837191354318982) (lf 62125695672337) (lf 136904298930329) (lf 10469212167)) (node (lf 17593863929864) (lf 4228341787) (lf 1892515) (lf 105564391079976)) (node (lf 53328528744465) (lf 13691846853) (lf 62129789829200) (lf 16643981379)) (node (lf 26940786647049) (lf 1695943) (lf 3293455) (lf 26940786647049)))) (node (node (node (lf 73735) (lf 129205167038635) (lf 6107619411) (lf 3195197)) (node (lf 3025491222364862709779) (lf 132504104607913) (lf 6510321749) (lf 15033171975)) (node (lf 119859250970779) (lf 532509) (lf 136904835670185) (lf 123156845821996)) (node (lf 1335331) (lf 114912455614661) (lf 1007707) (lf 2080975))) (node (node (lf 79791760605864921497911300) (lf 1062946280693858444) (lf 1761367) (lf 3195211)) (node (lf 83418980840616371454885892) (lf 29140413874196) (lf 995415378645057692) (lf 10201096216)) (node (lf 990878240020267148) (lf 140200686117039) (lf 7584194637) (lf 17047126068)) (node (lf 3020234789) (lf 1695949) (lf 17114603713) (lf 17047683192))) (node (node (lf 647199) (lf 12819226791) (lf 123709622509721) (lf 3342687)) (node (lf 84023517438318590189256710) (lf 136901614280873) (lf 1843297) (lf 10469629980)) (node (lf 12819095707) (lf 869299194036617376) (lf 13503521126143666798638) (lf 13893107776)) (node (lf 3154452519) (lf 14832738501) (lf 3285391) (lf 3154452519))) (node (node (lf 5435957257) (lf 62126769446929) (lf 9150562459341049888920) (lf 11543085063)) (node (lf 119309428007061) (lf 12752216234) (lf 884804) (lf 13892911144)) (node (lf 87046200935750735069642768) (lf 56630687899719) (lf 16175194349) (lf 123158724870216)) (node (lf 26391030824968) (lf 53331750395977) (lf 3277077) (lf 26391030824968)))) (node (node (node (lf 1122439) (lf 1053944579064422562) (lf 51132995625029) (lf 3326269)) (node (lf 46730922074131) (lf 8855301943827497320592) (lf 6241820749) (lf 16107044871)) (node (lf 6241361941) (lf 368669) (lf 8255299691) (lf 17047060524)) (node (lf 11208532131) (lf 128107132035209) (lf 8255283293) (lf 136353669906516))) (node (node (lf 110512261243017) (lf 4228259887) (lf 47834259308566) (lf 3342667)) (node (lf 117110136348821) (lf 101167217803412) (lf 53332690034719) (lf 123155503644696)) (node (lf 2214846487) (lf 864796144299262110) (lf 7315497005) (lf 12482895930)) (node (lf 3557138469) (lf 1925327) (lf 16175079617) (lf 3557138469))) (node (node (lf 1302673) (lf 26941189365801) (lf 123709622493385) (lf 3285391)) (node (lf 1253401) (lf 136902151184537) (lf 53332622934096) (lf 123155772080156)) (node (lf 35736342749209) (lf 1613893) (lf 132507192058031) (lf 126456722931776)) (node (lf 88859811084653856798556166) (lf 14832738445) (lf 3178761) (lf 88859811084653856798556166))) (node (node (lf 9731940489) (lf 106114751783085) (lf 6376104027) (lf 12482723847)) (node (lf 7969714099905612644488) (lf 104466155389082) (lf 1892455) (lf 131952670539816)) (node (lf 123705863954589) (lf 127008023060679) (lf 16175177937) (lf 17047289928)) (node (lf 8560118009301034123428) (lf 62128917192721) (lf 3326231) (lf 8560118009301034123428))))) (node (node (node (node (lf 1409359877) (lf 1400875) (lf 123709085524113) (lf 3309861)) (node (lf 14027202705) (lf 106114751766697) (lf 14967070875) (lf 13422878792)) (node (lf 1269787) (lf 483373) (lf 1071984270166769830) (lf 105564659515436)) (node (lf 106113677893777) (lf 40136939708425) (lf 679987) (lf 15034081376))) (node (node (lf 22541666164741) (lf 130304007577771) (lf 46734747664404) (lf 3178821)) (node (lf 46731190542357) (lf 483379) (lf 123709890928845) (lf 2080903)) (node (lf 121506572230797) (lf 4362592287) (lf 7584194667) (lf 13893009460)) (node (lf 1351717) (lf 8560262142083443769480) (lf 17114587327) (lf 131956428636256))) (node (node (lf 112711552966797) (lf 7449468967) (lf 118761685827734) (lf 3342673)) (node (lf 17044108140563) (lf 4161159190) (lf 123710025195735) (lf 92369446043676)) (node (lf 6375596055) (lf 4362592289) (lf 1080994218401956012) (lf 126456320278586)) (node (lf 99517145063587) (lf 6241787981) (lf 3162371) (lf 99517145063587))) (node (node (lf 1433759) (lf 35737416605737) (lf 136903762026649) (lf 3219847)) (node (lf 17593863946260) (lf 1116994424494424216) (lf 15101272225) (lf 94569274638376)) (node (lf 53328528777241) (lf 5704818693) (lf 62129856946225) (lf 15033172035)) (node (lf 1384489) (lf 778319) (lf 3211535) (lf 1384489)))) (node (node (node (lf 4630683653) (lf 96218878664867) (lf 5839167571) (lf 3178801)) (node (lf 3422724115) (lf 132504104607917) (lf 6510321755) (lf 14228185172)) (node (lf 120407194837147) (lf 532533) (lf 128108608430249) (lf 13892943916)) (node (lf 123708011454617) (lf 40136872591368) (lf 16711884985) (lf 16107823216))) (node (node (lf 40134926082057) (lf 1062946280693907620) (lf 120960776315028) (lf 3227975)) (node (lf 46732801187861) (lf 3959840787) (lf 1008927827197329612) (lf 98966247473176)) (node (lf 720662262378037388) (lf 106115691405487) (lf 925805) (lf 126455917625396)) (node (lf 3020202019) (lf 745551) (lf 17114800321) (lf 17047535718))) (node (node (lf 385041) (lf 11745452199) (lf 136903762043093) (lf 3244383)) (node (lf 2080563219) (lf 106115288703129) (lf 122610245099679) (lf 105563585773596)) (node (lf 12819112095) (lf 12953575601) (lf 62129856929895) (lf 12885450816)) (node (lf 1368103) (lf 14027432133) (lf 3227907) (lf 1368103))) (node (node (lf 1187857) (lf 35737416572945) (lf 136903761928345) (lf 10470088732)) (node (lf 101715094462613) (lf 4501284809600976371738) (lf 1925283) (lf 11274838056)) (node (lf 53330676293657) (lf 14228717765) (lf 62129789829168) (lf 2080835)) (node (lf 26391030841380) (lf 1827023) (lf 3326223) (lf 26391030841380)))) (node (node (node (lf 188423) (lf 102816082649251) (lf 5839151123) (lf 3244349)) (node (lf 1220629) (lf 132503030800529) (lf 53332555767837) (lf 15033491552)) (node (lf 1286173) (lf 3557138461) (lf 1117024664621465800) (lf 126455380754476)) (node (lf 2617548835) (lf 110514274869385) (lf 1007675) (lf 123159530176596))) (node (node (lf 92919001391241) (lf 1433647) (lf 52232641470535) (lf 3244363)) (node (lf 99516339658901) (lf 101167217803412) (lf 1008927826794610844) (lf 109961363914776)) (node (lf 990879889489035404) (lf 140200686117023) (lf 7584194605) (lf 105565599039546)) (node (lf 29139809902597) (lf 1794253) (lf 16712081633) (lf 29139809902597))) (node (node (lf 647215) (lf 16040452263) (lf 136903762043081) (lf 3211631)) (node (lf 118208171548823) (lf 136901614280857) (lf 53332690051153) (lf 13892812828)) (node (lf 14966579355) (lf 565315) (lf 13503516619794991923246) (lf 116561118134336)) (node (lf 6912548903) (lf 15906480325) (lf 3293443) (lf 6912548903))) (node (node (lf 3288604689) (lf 91880723694654925561987088) (lf 9150593986187843141784) (lf 11543830572)) (node (lf 101715631349897) (lf 12752216218) (lf 884772) (lf 116559507521576)) (node (lf 87046201075363972919820304) (lf 98530627489893313900199942) (lf 16175194321) (lf 126457259802696)) (node (lf 101716168335497) (lf 62128917192781) (lf 3211543) (lf 101716168335497)))) (node (node (node (lf 1237127) (lf 1417261) (lf 46734814781461) (lf 3211583)) (node (lf 46731190509587) (lf 8855301943827497287824) (lf 6241820701) (lf 16107233392)) (node (lf 88521223397525) (lf 11658630516849915559964) (lf 549499634927362090) (lf 102266661453876)) (node (lf 11476967587) (lf 8560262142083443769540) (lf 1007725) (lf 17047388244))) (node (node (lf 900812294115631238) (lf 7449485359) (lf 51682885550102) (lf 3178833)) (node (lf 116558702772373) (lf 12148048020) (lf 53332690001951) (lf 126454038577176)) (node (lf 4228128799) (lf 1144019871287591070) (lf 132507057873069) (lf 13893058618)) (node (lf 3020201989) (lf 1925339) (lf 139654621692128) (lf 3020201989))) (node (node (lf 1433745) (lf 62125695688749) (lf 136904298930389) (lf 3309935)) (node (lf 18143619768341) (lf 136901614182553) (lf 53332622934048) (lf 126454307012636)) (node (lf 53328528793625) (lf 5167980613) (lf 140203907735727) (lf 131954281152576)) (node (lf 96218610196643) (lf 15906480269) (lf 3211529) (lf 96218610196643))) (node (node (lf 10805715085) (lf 132503030849709) (lf 6376087635) (lf 12483354682)) (node (lf 7969822190145161576596) (lf 4362559541) (lf 61029808136231) (lf 136350717116456)) (node (lf 106113677910169) (lf 1035941177416278150) (lf 16175145137) (lf 14227767375)) (node (lf 8560081976655523119240) (lf 101553310987325458780586000) (lf 3195163) (lf 8560081976655523119240))))))
set_option maxRecDepth 524288 in
private def p2189392 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc1449e4381883616f42588923051e1f9449f8459060a24f41aa85b301ea1a9c2458305083612c43f283810af60f542aec8f90e890f5649f84b1128212bc1ee812f10f608c21c0c41b0e9a24fc2588941095e0f441ea87e50aba0e041d1455d8a820f742c0812f0aba21ca4a0c48505ed24fe1da83bb095d24f649c83330cfe215a3f2c4090fc90a6614a851305b20a6249dc66f10821b3249cc6a710821d32494c08907ba010425a4881803e0074337886d0cd50b8e49486ed0562162c17183190e0e1d5424588dd012e02bc05686cf0d6623e43ad88810956128c23583c101fe031415182c7060a0c8439b8937842a0bd249ac31b0d9d24a6182873712520c643838933126e02bc05686cf0d6612ac01e8934926f0c1439b875510860c6c0d386cf0956128c1e082150466049e09382fa926b0a8c3aa8097015e1b3c251886d0782031410a82c706420bd2499c48b0eb623e615188f91263210c214842509e624be2c185a491f30acc49588f9125b167c2c4492b883e13e2494c525091616942c184f705661092493c3f107da141a492c69b00090a6610180210531248e0c1818f0961030e06181049243120c220491f87aa0f441cf491d84320bea48dc3211135246601080230a0d245e05788c485030a4c1404915806e0222489c333060a1baa488c1bd09ed243e2c18422921b103c21e44b787f215ca258c4b7076e12c2485c01f00461122484c67f00d9241e290821a920b0d8427c4903800a24060e28213045923fe0208181026d171e33285c7000118ae331862a91fb033407448fb819203a22f0c6630bc123e647188f7856613da47ac0cd087523ce16682b691e30c543b148ef8c7a0eca476c2a3059123ae226842e91d315ec2df48e7815a03b2472c0ed056a00940d381fa91c7125421248e18b06109246fc0cb0192174246ec1b91085236e1b084f491b30ad42c3842491af12e422448d5819a0b1a179c10d05e5234e1ba85048fa30a3413e806c84ef09dc3e8805891a3059c27148cf817a1b922f3c5e700b1233605e82ba9197055c08a48c9808e08ca463c0590c7e19942f245cd81da039c01585cc918b103c21248c3812e1092460c2cd057122fe05388aa87270fe41c948bd87f2138a31bc637076522ee20784229173136407348b7839e07ba45ac16f01cd22ce05788b1892e22b2457c53309ed22b61b084289157059c454c02f01d9229e02381368c7306cc0fa45d58766175431c48a5808e08d22e6c2a70192032c00085cb0b9a179c02c88a383aa0ca416248a183ae141244fc02f01d122761fc83909137075c1624899802e0064164489783ae07ba44ac1d703e11726242811282eb01e40f781f5048a01642f285c90c0618fc0ba802f07fd224e2f5865d0c450a0e141806c900713b40024299807a200a142c299050a01b2448c37d0881223e042824d00d918ce2e48633076522361fe857291170bdc24385a8911301cc038834a910f146c27a488582ae121c2694883881e10ea1c6c38f00ea0e32440c183030a1d6a438c28710e121b6235886c90ff0c54363487d84260bd243dc21110e50e9e16683a690f30bcc0bd821100d918d631a83b290371a0c40d487786261c5243ac339067601b2439c10d00d921c60e281fa90df084c17d486d830a03f2435c4470d252106197884090d31fac17a425182960942433c3210695094617b82fb029e0942432c27b00d9218e05b82ba90c3001410b82f490bf1fbc036485d86720bd242dc465017203f242cc7c9057d215e19a833700d90676101819d0409215624a84e290a7119c05c810090a3084c117484f89de0f02128c25100d921360e482be9097072415c484983960a2c10248478012002c27c42fd84260bf2422c37d088d0e961d283ce9007080c4018204874f0a1c0e58204874b0e9c1d2836b0819210e15182b4809308b411783df00912106198806c907f092c0a7806c907b0fac1f683a685030a04036483b838e0ae241cc33305ed206e3e4881a906f11bc28a8590906b11bc2c843cf874e0e941e783709067103c2134831833e07322ffc6670bfd20be34f8004905b1a0c3e4482b8d460012414c28703960b340fd482783960af2412c825050e0a2c3af48258e0e0a5438c48238cf60012410c6770009207e0e28004903b125c214481b85a60ae240cc2d305b21c8240bc68f0f0201b240ac6830009204e33f8004902302ec2328100901f0b3c16986ec901b1e5c3cf85ad0f39202e0ab811290130f541b64807800a20160d082b89007067400248018aa6153c3ffc0590766179c33386348ffb02ec15d47fb88c210ba3fcc49702d2137a3fbc15301b11fd608884888fe712ac25183c08fe3016401a85e50cca17723f7c10d05ed1fb605e82be8fd7084c00247e9808208d22f7c6310bb701642ed85ee8fcf126c26f47e5808202220f2c1a303c91f8e04b82ba8fc314ec27b47df846a08c40cf821c8fbb06d427b47db834213c22e8c00100b2172c33385e68b9f00042e885ce8fb3112406282c68faf025c15f47d580020ecc2e786630c6d1f4e00085db0bb11f462f286650c1d1f3e0e582b88f9b0bc411847cb831205f403647c9838e00123e3c36108451f160cf80048f87179c3e0c5cd0b96074c00047bf83ae140a3dec0cd08791eee0ed85530a051ee606984bf064e1ede21d8587058d) (ReplayFast.packedGroup 6 0x89405680e71086069c13f875f029608cc10887cb0eb6089e24a888111c5052e04286830eaa089c17c814b00da09ec0dc86ec84ff032c066815b015a1a0c3aa87530e9e1a04145827f0dda1f2c3ad849507aa137a4a3c2b1127d251635980ad0d061d54061841b0562210c0d381e50a4a08ac116893f04221f2c497c75b11cb125449788e2829f1a0c3aa80c308360ac4472824b029e01b40208085127f030409b48e586421acc49f815b015a0a8c16288e71086073c0f488e50dd924fe35980ad0d061d540618843034e242402088750ec51f963f2893e844b089417a4941852209fc036493f85c61a0c434493b8d060684002422b84560bd23f2c7e501860b8c12586830eaa053c036828911fe253c376414f829e0554099822505f51f9617186830eaa162c3f28185030221d42e047e58d061d5406187630fca21d2491c40709d11f9602088ff1212025c3f2490982660bc4116490387b60f74118485f8e7e24223f9c03d02091fae18287448c7b176405683050e7219f439e86eb11c6160c2d285350a52248a2ecc3050d610bf6182874885c70c1439b40c38632030c383885f05c5049e00085d90c4a18f41d980f388221622061c7eb05c6030c18d830501e61dc4343873b0da60bf43b887f3042a049c4818937845a1494499c1a709ed03ce3f582e30b6a0c143a6831b01e61a2c33787f3042a1a9c498c33305e903ce18d80f30b6a1b92491c8d9084a06dc0d5841308221f52079c5b501e61e5417e47c38f86016217ec28d04fa01b442082fc81e716d43ca80f312071fcc10a8127046103ce245852501e616923f5c2e30186122c3aa875106361b3c3f983050e6e085409387eb046621ae29288da8fd7069c46c8361070324ac21142e38632122c17183808f8f0dcc223467f8a9a16a2171c2e31291180e2a6856c850b0a1402c43d591b210940db81ab0826104400084c50bb2189432a42e392660f54245895d08360a3413e84b1127e0b8c4b043d5818624cc20d858b0c0611e41ea801f00461a5c33580ad11c6103c43543d5883612c44ad858b05620b8c1ea818700820d5448182e68c0724cc301848b12b9180e20d84b112460b8c4a28941008212bc1ed8005042608c2171c41b127e2534420417380b205cc142c5e50cca180a0f2c7eb045d03ce2c187c681870c6424582e301e6079406182850e3224c4356428589160a1418d86a912621b82142c285050e255c143893b096a0a3413e806d1082043417c82150fe50a1624582850d1619ac3f980ad060a19fc46c8215084a069c117858312b10a160c5858b05620a1417383550b6a24ec49b886100be01741a0493b8d72255437a493783162104020848b12b604bc178822d034e236405686c4850b122c20d8937050a12d249bc78f0d7224c60568929884a22062c18878850b128c0c5888110820a120fcc1f907412206203803b1251030e061885f8b6a1c72061c85f069e030c25a455d8b6a1d321a7c5b50f29030e061827d051a0d3c06e8961022e1572061c0c310bd21ce18d83050d99217e2da831b0dc9030e06184b48abb22043f98125042a0be225ac5b512a50a66182873e8187030c2da8795050b24dc3f940c38562106c061830506360a1449d83b5077612d2142c41b08d6248c4ad832105460b1c1a680c501fd030e2358923080e00e40448041069a030a0f2c31905c6122c142829910e607942458305083612c449f893104fa257442f855c926321cc0f2848b12ba24c20f2c41b0962162c1588187051a01044a381e490e7106c49f8873129b106c258805f030e0a34020895b025e121425783b907b61f343ef428586320a144a6487b818a009407e48798a5e1692142c2e310f20a1443d827d12bd258617e806c92bf122c4ae848b060a106c49f84b100da157417ec10d05f921ee245887b12bb23e434b494b84c609cc449c32d112601622f5c65d0bd521ee20d82e310f20a14491894a90f30a1443d487186661a9a142c41b0962248c14680390082079604483d1095e1214097841b12b612c20cec2d9038a0674438822d0a1e0792079c48b0b16106c15885bd096203cc14c828f050a007443c895d128f061c01d894385ce0d5243cc48b0b7a03cc14c8285003a106c49f8947091616f40798299083612c41478187008216cc4a9895b025e12144a187cc853321e435642858b7a03cc20d893f09620a6414285b30d4e25761478931883612c4245830512b60f543588879815a24c21eac4b1127e0f54090887892b7122c04b812d11b210940d38583046a256629285a4850b0a3c142894712af19ac3398955815a23724a3c84110c3215c4a942858a260a14010866b03fe02b43f2c1a710850a6614781870fc90a161908841060a1ac405682a3058a210c0e781a703fd03ce20d85bd127e12c414c801d007221ec4a383050e0a03cc3f7828481e7106c25883050e0a00744a084af07ba00e4491893f06aa03cc097810d10c201b24a3c5bd0532007401c887b0836248c245828f128a251a4a9c3050e990a662de82991299254609783dd00952536245838191f21c5214cc41b0b7a0a644918381129a007c33980fd129f025c46e494d8836248c14784b10fca21ec4a5c9451293122c4a3c3050ab9251625883d5024a0bf617e800487ab25041ea894387b612ba49ec2a3113521ee20d893f10e7)) (q (ReplayFast.packedGroup 6 0xc0c06383070d1a1c4404b87648eff057c06580ea8ecb2134347468d8eae1a343cb85b50f3d1a36297877f0eca1a342cb896d1366169424c848f11f6277c0af84db0ffe098c2b949df81da009c4ef48fb936625b43bf87650d1a25f40dd89df02be136c2b68573135207b447d49df8efe1d9434685cc93bb12744edc5350b49276603c85728c0b0f8c1f384dc82770d6c1ab8422818f031c18485970a5e169424a8491093a276430289b312ea262c09d40c78b2e14bc2d284950922127406389d987c60fa42b640c7818e181621084f4818f26cc4d1898b018d05de49982be827704ec1318273050a04f44ec80e8827727242b9856f00f205dc09e813b113e0ffc32185cf055e104c04a417782ee0a1430285510c51031e45480e701da009c01580c713b307b427b40c78ae615bc1ff86430c8218fc2e78629018e15442f249d792ea262c3ff470d8e1a19d438487fe93ab069411649d393a2173c31cc0270c7127460d481d303dd273e162893f058d273631789cb86ee14124e4c027037607d24e3c1f5032e07ca4e2c34305d1166e2ed85d70b9e06b449584f90b32166c1b288ee938715442b749c181960a9c19582c6937f02743ea48c78ade15cc12388c707fd26f6015816301d926ee3c783c0937309ac1388706936f06e427b49b58fa626ce0d684f69363051407349af832a204a4cdc02b133526b608b80be935707bc00481f293530f542e785e70aa218da4d3c2a70b11269601781f093030a9c4c0448d891a137a4d1c017002a03aa4d0c4bd09bd267e0d382be933b1004271499b82d603b24ccc3e307d215c24cbc3c7078a10a24cac16f1321264e47787d3055a16224c8c3e307ce13824c7c3cd08510f2e21283cb084d263608d842493170d6c1ab84269313096c0f7426f84de05ac1a5498782ba051c0734985882211f42124983855e0672142c28502ed26061ad858892570ab40d6892b0b1114c6298863692ff0c841aa497d8a4e13da4bdc411091a1092033c06700ba0a7a4bcc5a902de219a4bbc755078125d600b801501d118ce20086330c7d25ce0b781650db925c605384970849124e246849311dd25be2eb862f06f125b6015816d01d925ae01781f492d303b4073802b0f99259e01381f092cb104c064809492c7104c212495b804e256a4b0c2e30e850e4e017839292bf212c417495d90961fda046c08d0192039a4adc0ab01d925661fb87fe92af069c15c495592921c624a9c84b1025253e4258666929b212c415494b8dba1b844a4c16f128f09c41a54945805e227249fc1d503a61f3249ac5330fb9244e13585729213074c0d481f08bdf0f942f7837a920f054c06d48ff84ca14a43ff48f98c8a194c2e848f58b4e13a246fc28705b20d5246cc3d9086509f613e828d05e5223e29786fc85e72104179806c890b121417d4885820a03ec22880da91030a8c16348618422084c312806c907f08c429f83c0903f084c40a4175827e05d2128c06304a11fde34b80048fe319ac002468f8d1e0012337c6930009199e33780048ccb1a9c00246638ce6001232ec6870009196e34583c08ca71a24002464b80260012324c02300091916342800486ff0fb41bf46258d1600121bdc3e506f50de61f2837886ef0f941bb437b86b20dea1bcc35906f10dde1ac83768c3b189430e460b8c4a182a304c6250c1117f631285fc8bc718942f143b38ca60eca02cc65300b1000632980008c77194c32245d38cba174a31ac65d0cb5106633184188bf3198c2fc45f38cc617ca317c6630c5d18a6333863487ab199c1ea46158cce18a22f6c6670c29179633285e48833192420c45e98c9610621d9c63b076501662f680588bcb179402c45d78bd20162000c5d70001174e2e9800082eb0f8c0ba47e584e2252a3e6c01711bd094603482508f8700543f8463d88ae21120eec01903b910661ad84188aab0fa42aa440187c610022abc3e90aad13161f384c489830f9c260436986ae0da201ac015006900ce00a803280630054018437b80360dea1bcc01b06f10dde00d837687ff0f8c1ff44c387ce130a06ac01701a917ae1f8888e807f007401f440d87d61032205c3eb0815036e00f80da81b3007c06c456187e215820f1c02103c5134e1f784d289a30fbc26845cb84a6241a2bec3ef110912d600f87f6869f125431e42e3881e23d20f2c5eb00b1053e0ea87c28297053c0a5831b0dca16d417186dc833b104c2c4414f833a052c0a786b9015a0c1439f884303ca08961a7878683cb069c471858304fe14940f2414f829e089425a814a87ab172c000414f833a052c061814e844b06740a580c3029e0c143588745015a125413d88e30852160c279827e829f162c20d82b1029e0d54173841b0562207c112414f829e21020cec14b033a0d3c1718786833b052c0ce83d50b6a21a44a943d587aa0b8c3f543d5833a21a21a0c4b90b5109fe24a85a4833b052c061827f033a218217cc2a305890b961db83bf0a850b8e24a88f8833b09fc02f805d008223fc1a08133012e04541db83bf0fbe00140ce82e30b6a1faa171c27b0372244a0cec05f122a00dc0ce857d0b6a102a13fc841008204cc3e68525008224cc484427b892a2362115c085107d08960f2822b127d053e020893e829724d42c582b10fca0b9417186b30186106c0a78945044a251c0ad87550d06) (ReplayFast.packedGroup 6 0x72433242dd83ae0b72541c79507812a0641d866494ff0cbc17d819f04350816149820484bf14cc12f856e94fb007c011844694f70ee41b64a7986be0d8c3ea4809901210c253bc3090d9d29d604b8a73834e0af2538c305060e1c0a537c097057929b60e387f094d720b415c4a698572299e0e3882094cb071c3324a63838e20ba530c1c70fed0f5e1eb837094bb29743b185ab0ebd16de2db85bb0ebd16e640a85b9105d297e29784f694bb16bc2dc87b294b71d6c2dc87a6840b00ec1024a59817211942164a578dae0f0252ac50f06fa141a529c74d06121b920f4c1e90591294647085a4854b06e4152809b0569293e50b842a943b287427c49118a662442313c62706d129360e781fe829b04140a68100949706e427d41fd852a0b340fe4a41851622924a8c951026128be03980750ae5285603a807109c1038607086eb142a28ba519c5d50ca21312518c8db0e7523fe13a853511fd28be39b8a2d92a60b544ff4a27819604fc0754a138c9a13023e3c16d01d507a60f480e881c3038451345918592141406287c685c30b4415c42dd819a0dd421e8587059103863a681e7145e0b7406e834314261cec070874108c616ac3a482710b220b8439f8a33085e10c41b583150d9a12941e082bf09d6069c44b874681c319f439e8a41064e0c9451885db0c621ce416e8a130e9a16b43a285e7149629340708a2c949b033416481d706f22432070c2710cfa1cf45208327064a28c42ed86310e720b74509873b0e9a16b43a2816f0bce292c3a1837708ae293407088b5018a0b0c42285050e8d03860708a34949b26d416e4a3185ba1d342d68745146221543a44a4b8b0e0aa451a88e2949303344864a4185ba29043a64a4786ba291629784f4948705bc51f4a418b5a16ac3a289490e9128fe24a84de947327dc2f34a13942609c451c4a33817a28ca51ec44f01b128ee29581ad0fa928e65188748946f14bc2b74a1385ba00bc0f981d714261d1a51ac09d01560f524dac9b501d528ce18a86cc946316ac3a64a2f8b1a254a516c5ab0e9128ae0dc8896944b060c05c80fe85bb1ac451282dd05ae27fc39b4a2983ae22541c38504944f285439b4a258e9a16bc4a98736944712fc25d87fe944314bc4db4a1f8a5e15ca50ec35d0865286e0b387e6906b0b5c41a451d8a3a162250cc0bb0579285e1ae84f4942b16bc3a64a1389da204a508c3f909c114c6062888081b3111c220815901b1149e293853092b30ff44ac4a0f8b0e273a506c49707f205a42714a0b82de22a2504c1d70591281e3dd87cc940b059c0734a0386ea2282404c809085d2806232843093ff0c3c181871e92a70c0c4a9429785aa1f3a0e0c1c105690a0e14b828293fb009c05180ec93f7105420b87d493f306d4135889693ef0aa415583d493eb0da430a85de93e702ec15f49f18b4a164c2ca88ee93df14bc46d4953861e0c4c38f89530e0927b60e487f690ab0ff40b68854900315cc2b783fd07ee20024f5c1c9105d27a619583290bad03860e980e10591279e29d87dc93cb14bc13f4961897225824f1c2e9056d2586264896093c304f40a384de9393009c07449c3848e08fc0f749bf8aae15c2451c2a7114526be13189c284130ab40d681d10412066a47dc1a709f1157633686d10ffd0d3e4cf84f8824f0dcc22440c7818e1d04093871f061e1cdc4d78749069e1572093c0c70d621d0447d8126936b0b0c0f948fb91f614bc3a489af8b661d3247dc73d0e7219f44d989af0b4a160c47d49af892a15762ae8744824f049c06387370e82162c18985a30e0a14ac29c89af012e0ba415b81c9102526be39e87390cfa10944e38411082623bc4d787d2824f031c3a086b10e7a1ce433e89b3024e160c2d088fb8b26165427a8425001e0d944df4127824e1d242d284950e8a16c43a641278d621cdc13885730e7a1ce433e81270b0616842c985950846109400783c5013a26d447741278e6e162c2b185c509aa1ac439e87390cfa16944ee849105d209c42b785731366049c04b8421056e069c27d412784e227244cd812711de18a43e986410192227c1ff4127933625f42a887cd12d203a41a381e90595031e06386bb11f6049a4e3c367037613e247dc8fb0d8216cc36248fb8a5e165c2d284950d7a16d4362412786061aca063c0c7024e1d961828728824f049c182810f0c0b1cc42d98734824f14bc182810f0b2e169424a872d0b6a1cd2087c303060a1c82063c0c7021e1e6c09385b30f3d0f36153889a824f0c0c3ab410f821e1d942d189e1079a1814055809d0b2e14e4093878d8b7a166a093c78d024d18163b285a313c20f34055809d0c0a23ea4d3c61104f123ee2d185970a72049c2d9892b02761a942e786370822269a093c13b0d3a0a9c4958126879b04ec21483cd138e181447d49e18a561d924e3c9c70b7a16d43d949c78f4e166e2d987aa821f0c0c3af830706121c1c36787650b4614ac29c810f0eb616c43b1410f8d061d54340874f0ea623ec04b809d015604dc0988041008e043c03682370b3600ac0b684e300f6271c0fa87d309e623bc4efc4110845166e47d80ab013a166c0af84df09c6051c25e80eb0c5200bc3208400821f043c4bb84ef102923ee4bd88c512da22b431486410c9a100427184dd02be13123b2c5970b4a13d420e89a68d1b1a943b787fe818f))) (q (q (ReplayFast.packedGroup 6 0xc8431242258af60eec03481130f060bd40fb868b00d201843c587ed0f020afc04b88610e1e14dc528849504491e2e03583bd0f151e0e3c182f48f17067c2a4821a8f071d54304884e8af71ae40fb81e70ac601ac030832105e215ec3aa829f03ee09c41dd83bd076a0c4c1a5870f02ca295c2a482bf024608b23b8c70f0a9208ba2bdc34d057215242bd46ef877601a41de82cf10c60ae4089854914fe0bda2e0c2cf0ff916f60c183548aff04644c6421d8afe08743aa457f8dde08743aa884f043a1d540fb827100c2079c2b1806b053e162c3458069077a0ed42a183030e96246c2c687710f16225c0d388b687d706840e6421d8b5e1e520f1c1a303c507de3c781f70b561e520fbc78307e20fac0fb878f0afe16042de821d0f0e1ae412d83ef07e20a3c3aa89790b810876427821d0ea916f63c785bd0eaa213c0fb878f07d60fc42bf8581051616f43aa8783061e1c9c174891a8f070fc41f581f70f1e15fc2c08783109e1d541a9870f07760ef41da83190e4e0c744318a568f071e3c2bf81f707d60fc42c0828f0eaa0c3c393828f0eaa0a2c37a825b07760ef41da831514ae02dc4cf889710dd0fb646a83ed0f05249e51c862590fa18922e8c0330bc2175a2bfc5d10afe1bba48dc84b0c4915fe2e881f70f1e15fc1dd83bd076a0c4c181870f14721524345806900c222de430822e8fb3075c16545d18eaa08743c7457b93ce1c3a1f6c3ed07de1f622a4c1c90c4907de3c7857b0f1e07dc10ec5b30f2907de0fb81e7043a14943c7806b0f2a17442a4878a8ba31d5427b81a707760ef41da85d10b0a165c51c891b05e917462e885b10f0d21be3c588b7124d1dc60358549924e13b40f143d7837207c20fbc52509ee087437a878f0a920a2c0d3822d03ee0eec03083bd076a15ec024886f0e4e07f43aa830314720bec09182be83ef1bd43c78549043a21bc393857b051614941dd83bd076a072c0fb873f0b2e1694184830314ae1d542de88f30f0e02f424a878083ef072c030822d0092072c29283ed07d61fb43c083d705f6048c15b81f70746236c3b8486f8f1e1e542d9830f0ea9219604582c8909f0c4c3874549877a0ed42a4483f88d2189210ec06b077a08743bbc1a504350876304821c8de70aac06482c88ddf0c3c3934609842618922e8c27f0f020eec1de83b5061e0c5439387ed14ad087603583bd034a0872234c2cd107509f6043800300da04344a8424b85aa20ea043c4ed00cf000c1098a9500ce09f449b4067909e000c1098a9510fa2a6c1158067038a2194119810d1531019e001887d152a084c4278067153608ac43786f70dda021c2a082330392030618786e8810f1bb454d824b0786084c10f8195111e1c0414f8087034208cc1ed8137061e1ba405b82b905d21bbc37984f709ea236c00886f1038611a430486f9092a27c2033c067018221f2033c067109e084c54a8231045a15040e4833f95421d7a060c06703ce213c0018213152a096c11580c1067e08cc1ed8541026e1eb405b8aa7112d0cfe12d8067034e20fc55a40c1800608ac12d8067109e21bc1098a95067e08cc0d381c901822ad4097810d12810cfe12d83210a821d7c3d686c103ae2ab203fc5ad0f4d019e0f3884f10de000c1098a95032a158c03f81c9045a08cc12d80670a4a0f6c1e982bf05720bd417d8097023e02dc19f887505d201bc2e887570b5a24ba2e8c4f70ba21e6427a83610eee11a447287a48ba306ec190834b03ae13d41ab889b05961efc3dd82ab002e04f41f485d080ff29e40dc87350006084c54a8a791562079c138819505ea21d4037807e94f32a8c138830f1565213e53c884e956b225c3d64ab3912e1cba558c1a7045a09f40dc8720955f02dc15b4aad86962aae16580e303e52aa60dd836715212a7e04b8a5088d311a447a4a9987b604ca298c53101f52a5e256813690df13b4437887c90cb000c480828910c924de49b823090df2a541098a99152e000c1098a951526065412d824b04fa21bc0aa883f00da01bc0d082330a4a2a7c27b4a97952a000c480828904962a5c4374a9f954e01fe54f8321037219e439187210e5e0d2c44d87bf0f76075c155854f059604f403f4aa78dfa06e43984aa58a5e1ec2551ca210e412a861878730907f084c17a82fb02aa2a540018a79128220fa54fc6e9061e1bb254ec2a311a92a6e1098a99834208b254aca7915292a5e0aa806c952b011c427483f8462150441f4a9383921fb219fc24b04fa0cfa548c52f09f52a3e1b584ad085504d63da87a90b621ec203fc3e90bce01641ea865f135609c42aa404b826204d403f804a94f304444374a5b813a258a514c4950851288e16782ba941f00ac07549fb80b2197a4ccc11105ed25960db81ab0b9d231e51484f88a970064463454580561f1a150c09d12c90a6e2a283b90a95017e14d805f0541264e1ab8992918f26644634801933220024d4c3e91351053600a814c92b30d5c53c43e387c625621f3c3e71445053e00c814e91f30d6c507483d8c9623e21d2c83d07491e4e1ad89fa8d1b1e4c346455d8daa1572520c5411481259615589648bdf006c2f7425180ba09422dbc5b714b52a3605e868e951702dc3f84a898e1e0f0251cc73f07810dfe011837e8e9703843a5414d8056009c51c40db829a036a543c21505f528160668a04950b) (ReplayFast.packedGroup 6 0x12d4244452d8a7a14b4477429f834e0a7a59ec24f08651ff61898711062a1ff436c4b3b810e2a32077c0ef088d2bf657e86b096730c0c366401b803600642824b378a7213d2278c523034a13c248ec91d00092cd63c183a0965f0b4c5974b3393ee1622598c41109012cbe41d8666961f1c5c2768820907f079c58740c783ce031a338c01b107d0f6605b882286db0b3c557424f87b20db20f1c24f03c5005600a80190ce209c40f94b2d8a4a15ba595c9f7058d2ca655d8588964f0c543c547cf85a6218c3e786c8964b0c0c35848a78956229a033c0670e8d2be657c871e964729fc3754b2186261c6418a86e106062adc3a44af5893a2bd2583c15d160d2c7e125882e963b0b541898a6896370dbc1f0406780ce1b7a58cc35709e92be657c8702962f00bc0f94b1596020ae24f5c9eb0e312c4e1898b0096230c5436f4b0f834e2c044578a62961b260c3ea4b0b857a2c065808a678396299a580cb010dcd2c26415871a95af2b5c37c4b0782d6179a582c1a5045d07ae0f582ca96071c0c43e882294df29bc2144b018392198a534c7cf14d12bfe55c86e095fb021c3f84afb862a2be655a86ca95ef14ac2d24af58a721692579c3030e952bc612987de95df07540a64a7f94fe1b1a576c24b052e2082575c9f7139d191e01a877e8bc71874477438b8852138c0768075132e0e2c20080350bc6191a50aca1501d52ba642086dc95cf21f43334ae587aa177c01a4ae38fa61952542ca8505712b6e56d871c84fb09f438e4ae18ec60c0c3a6831315bf1c7418a83ba925b24b44d94add85a62a0256dc87d0cc926fe32b89be95b30a8c2c44827862a1b74187872d05a602dc413887695af092c3fb4ad5861e2b4e18a86cb128227fa3e4c2d30f912b3e1698ace95a30c4c38d4acf83962aba566c3130d9129e6155858705521094211836714f12b2e0b8834b00f6138a535c81914d61c82564c3150dba2b1e18987150606213a562c84d0fed2b0e18180e082270bd408982fa953302ec54c43b5862a0ed43714ac186061c1255fc31b09f61b3a55ec2d7100f1a0c4034abb881e104c06a49638142258a089c1550225253e4a786c881af035c2214ab98e322ade043882e906b143441a4ab5810e208a559c0b7153113ee27d810e90a307244284ab186261c4a49cc9390e950ed6189871b06060ed23fec3030ffa1d02556c1f3135600ca553c31310412a8e38b884d12492a86425800495370c5436e4a9985ae0aea54ac01700320b2a547c5a309ed29fe36b86e689f713ec1e341c383860de2456c3610f9622b421181ad0376104c53cc5d30bea02ca4f8c3c50845249e03b8926931b0b1416380d1029d20ae0e4882a869f0d841a74951890610ba3e4c7c9007a25423e4c0bb02020af400f87c892f30644081496f803a04024a8c0bb1011250641180870fa1019e38b8067124924e614c871a926f0bdc497c5c9085d249e03d84e08afb15f426984830261246e20b808b0879245e46b87f8921b071c34748b7861e1b2a43ac3150dc921be43186dc90c312fc21f4783803a1e0a180c3011025215e24b89168217042c04a484f8e8a210604387f6907f0f944b74691802e006c48686908ffb021c34747d1861e0c4c38147cb86c20e0445645f18b8e17c23cac0870cdd1e4641d882a8f171e2c38d478f899a16a23c5c2990dc505fe0c6817f00d900e601c810480ff16ac03f478780b600123c1c03900d91e063ae84ed1029043e158810f061e1cda112c2250f491dde08883c08ee30dac1e04755889a2a3a39fc1a703e11c9e39b870f89f61c1a37ac1bd03721b9a377c4e308fa131236bc0870cc509f6043866480c3018413e408780c2021a033c06100cd0a0603082808507018414146b980c21f42179c06105e50f0603083c084570184115468b80c221d2312c06110ad182603089388c0f01844a0457b80c22102036c06100d9152603087ca8a8f0184043800489f70184043881487e30c3c40a43ef86321c721e3c30f06321c1a1dec31b061e1b3a1ddc0610dca021c33243b585321d2a178c4a30fe90a6603080871055089627687f683d707ac07541f789be0f1c27041c38fa618c2034c18311bd01863ca80610eaa08940308755060a01a4393406b850e052a034c83f00d500060008607038501860fb8563077a0ed42a18303061e0c4c18a873f0e4e1c3c36b806b03961a2c0348061057e218417d821d824608ca035c06b0de904561ba843880d70874387806b0eaa04541dd83bd076a0c0c1f88a38843b01ac189875480d70ef410e806b0eee0a6210ec21d0d1601a403088610533087408a82fa843b0a64393821d0f2207dc08a81e707760ef41da873f0b2e0c1c184870f14ae152429785a509161fb43c0827f07de1e1a14cc29905e2045417b43f18c120bea1f7c18b018e02dc098429f86ba13ea08ac3bb00d204540894225877a0eec1da8a3907de0fc419985a8822b0ef41dd83b5022a28e41128727053e0c3c3aa82f186661e5214fc2250e4e0c6438783bd07760ed408a8926844b15ec0fb8225016e0ef41dd83b5022a28e42b182f1057e1bbc2a4854703ee079c2b1806b00c21d5414f83130ee115ee11280b7077a0eec1da811514720afc3c582f4822b0eec03482eb022908961dd8069044a04521f6c14f0591089611287270d720c6438782a307da)) (q (ReplayFast.packedGroup 6 0x1d140b7812586961f5c092420b8606082c386805108ae056c0ae816b06920a6a1a2c57311b613d44cb8344853713540e5858b0836037415f80970b621d242978a510ae6122c24e83f311ea13043a18475019a0e0c14d44c188a628c222bc1cb060601441a589610e7a1ce415f8813012e065407380ed018a033444487430b621d2413287cd005215e439d420b860625842d485b10a9a1d241058349146d082e0e5805106960c0c39e87390cfa087c15f8813012e065407380ed019603344448743099216a42d8854d1642099402c87cd0c1a002c105830b085223fc24e85a10a3e275a201c05104de273a041c30f01050e162248692868b152c1b383ff058a27dc320429b8a960b2a092c49509c610a452880ed001615ac1c540839282020c092870d0b160d0c06e829b169e049414d8087043e045c02880970fee29fc329896d092a271c405429b810e072c15f80050fee192400f816f092a115c129c8d7147d0496129829b024a0afa14dc87702de20ac0288097154e0d141c2834b116a03b44bd825b00e6032c012829b0b0e0b140d2823b05ea0bec2ed868b0246047c32a808907e6138406684c48537238c43b4083822e020c12980870ca61c3410f8a7f0b1601441a180dd05d20aec15c8097034e271c4cd88f9151e1092129c82b0e1a162c1a180dd000a0ba4402412583ce2c4a041c2531056020c25584a307822164092891c84a71354028808703960afc3258645000a025c129879508ae033417188d51066124407489870981094e00f808716b5020e415800509de20ac386841b04a62ac42d888a70d160ce42a480dd0b16169c041840705361fd41e042f18556000214dc043026e025c419835d05360f82041c475080613a4041813316821dda129c4c905e2094c2a485990fdd094e19c82f504a616a2178c4c905e216c4290868b1686100e20180431075148626482f50b52094c29085cb09da158241dc29b1635130615582a900162b8c260482b80062a9a405c8f908491c363868ad48fdf01b434587ee8fbf1334222470d90161c34181874b076a2c74189831514fe0c54028894b0fbe01444208949156d1f7e18987de901716b41da47e9891629423efc05112aa21da386c5ab07691a46542871c8c7b06b40cd459988a6248a141c7030d96165c141457988a611122bac2ab05521f522afc83b105d15662cc85888a23029c24b88c4896b0ff427143cf834e22ba1d8c2bf168e0aea14cc2990b510ebe29082530ac10eae2088424870b26543c243458d2a05bc4d142c3827e26c2141cab50e3d01460288ad480af2ccc2f3405180a2015c030c3030e99015e181806100ae162c02883430e8a05bc24a84e314860c5416182830b890b0e1f9858b083603742398743081e033445d87bd01d60d741c28373004a0e8439d42838d9a2b0425c83270e7219f419084350b5215d42bc854d0ab6157c2ac87470fbe011c51c850308f60b0c0ec84c5116a28d4326406186060a0c02883210e860b8c25c85b10cfe0182141c321099216c42d4854d060601860288749068a28da02bc05115e501561418b5080a3018419083b1075e0eac02b805500a20c4c386887d0ca50a66243880a80c30c4c1908adb00c20c8418a869080c30c844f1806109aa0c4c1a383430532162c51f84b9079d115e04b8456879f0bd4108821510fa0bdc08689990b5215342e2855b0aea15e449287bf16021fa4452865b00d90a6619082f705ea278c108821510fa04344cc806106260c5414c82bf045220ac15d84d506860374002805b0cb6064c09b86490b5616342c7882f123e27bc32e429995da037425a8495012e0a64002801d143e0f3c22bc8c50cdd0f3e324809708360f3c505865c879f115c31e83cf0a22158250fc5a90972290a4f1c321114f0bd418981a510410186189832100c22b6a3c5c87d0fed018618a806106421a4618984e795ce1b22030c32100c21a4443e87f706420bdc030811f01ba0c4c25a84e7019a1a4417a8211042a21f42078999064e0c9418a8347068a0d0c3c585490b16220c00986850cb6039c07580ab16ba00ac03a89e31602290450f882e8d230bdc08682f510ee06245538003042e01b2273c2f50d2221f410887f70a92008c33784c909ce110a348c8770e2613242d482530b96000c2a4406186420c9c192834716b2018443e87f706420bd41a38325064e2d640308211042a0334207843505ee04344cc88830d2210f40738359012e02ac5ae806f00da229c32d4b5d83ca179c32889f7098216542c4478b8b5a1e2a030c0cd05ee041c17a83130cea1c2415080e7012e02ac5538195042e01842e7806f0bad2d6617b810d1332037425a810705ea0c4c1508b5910fa1fdc3378b5b899219242244b59934621dc3848713099216a412985210b962a240018195095601b403784030bae179c27485cf146a114c07680290e152bb65768a7e966316542488b3095db2bb43c549e39602278a5abc6e516ab1b745a9c5b10dc12d4601d8088969f0ba415d4b4d951213bc4104b4b96020afa51dc30b09f228ec27a4ac186262b0257fc4ef0781212616985131091277e1e284f4861712444ef42ff85fe0c341858aff0e91212601e884896930b1416381db03b21f325a3c1cb05d12d160d0892496870f045a0c4ef00092cfe549800485bb1b6c16e86de8a7b) (q (ReplayFast.packedGroup 6 0xc33280ad00521a0c04e80ab0d12004c2f682c7059209142d9869f10aa015c44945ed8d0a1a24009858505520a9c2d285cf0fa614b4221c617063d015e05586850d12004c194859700ad103600187f701de1fc453e8693081a025c245842f092a1a3a206c48b00ca018c02d8003019a28140a0840d01d2039c333881700e2136421d87b70b0e105c1648245085e2a3433d88430012065c41e440d85c6033445c41218196057c07340ef80061fdc090868f092a048400e801f081a03f404b810300061a3c01188c501de1a4a206c00302421a3c3fb8023003a007c0ad840d09be138c25c83f308861a4c45d835d07420d84343440d8006048434784950fed0dc61b8840d07410486032806300b60074001801f0bda02ec1a280fd059e20540c8842f095a1294090882b0cb60c0c543885e8bdb19ec00185ed0636199a2f6c01d003e02e407e81830b31042e18a866681371a14009832d0c42187c2e785ff0136032408541438b6a1a9a033c14300ce1cba2bac3fd04e615ca27dc9c112da228c2f78944869b14bc47b822685e31dfc151854501d20b24054809b029d012e088804a85ab0c84163414382861d7416a82f116210b560a1875d06262a8a0a1c1430f5a16cc3d7414389f60b3c35f85ed0f4a0b3437d834d0f121da434c82d50e2e0c7429b86df02860c1c13f87470f320bd441887ec82871b5c1fb83fd04d618e429b856f0b0a164c4e78249028512062ca848f0b490b562f687a50e1e0b5427d85ed0f4a0b3437d87890ed21a6424081d504c626ac29785730ade0fdc12485750589120616a85ed09f60b3c35f87a5059a1bec3c487690d321204330c3e30e1a14d43148475137d0b562f687a50b2614a42d2827f09360b543cc448189f60d3416786bf0d3627044348746828714dc13589d10ade18e42ab87cd0cb2195c3308b2b13a618a42ed82c3028602442ca848f097a1202387c595091e21e2386c56d0ae6155c13986570cc218a42ed849902be138a36bc5371225195646c84028c77044441c41418196039c16181410f6d183e0b18a0e8bdb16d43d745e386ce173a27dcb4505710bc605e80b70f3200a435f406786320c6c182806685ab1a6c59f86de838f071c3f6423989ee13d400882f1169107460e882d50eae08e439b82ad8b2e09fa11cc2d50eae12540e884fb022e1d4c3a782eb04fe160c2c985950846279c1b285e3063d07460e8853b0e0d074616a8757092a13ec34087530e9e074411c86b3138e167c52d86548473125408b80dd11590746297852b047214e40e8423985aa271c3ab41d183a2205427d8721016e21320e8c4fb043e0b543ab81170d021d4c3a786b3092a296c51d84f30daa074411c827903ea0ab420086330c7e25ec2f280e513410ab6271815f0dad08e630786110bca18ec0af899c83a3125436a8a5b00a6074411c823b03e21b5c20086430c82173c2f6819b055a0c7a36bc4dd09c603944bd88c51465074636a8a5b03de07d40e887d50b9e25ec32180e513391b560b6802b09c601ec0fa465595ea0d8451d42d589f61c8416a84c30e0d0b560f3821f05aa1f82329c4ad06d62962077c0f501dd192e24388ca8c93098c13981e488b7116c223464586361cc2300c417082a1e4c4ac8b36873f0b24162814501a907e60fc839e8b972afc39045a78ee210c22ccc6830af30c3c33d456b90e60c24365454b88560dac57f454984e607ca29ec02d0f8d02960528a0487db0a9c4e083ec8a431c3c367451f82ae0bda0a6c1d70fb21efc16482490299130e54988148983092c40a447584e6098c3ff44578b262bda0cfc45709fa0d0c16b85ad15660ae40d38475033e001400f801d00b6018c0c8810308de120e482868688eb0b5c15c8ab302260efc3ed445788ae1aec16b82b903421a3a22bc0610b561e6c138880d02de219c27e85ab06261c4417a82f710fa08441d785a902ae1e1c40b44398d5a2bf43544403817a04da1e6c7ed0d510ed63cf80290d890d6e12288928387103c441843901a2070a047c0e701d6001c05a8091011e1622092c16f09be05244c889a303ca19442eb85f30bc218bc2f384e3062a00a4262830f019a039c0758125000e27dc05a82c9082e1ef41c4837903ae00d206dc0db02010d1600f896e85ab1c1c14dc1b50dd90a5e19183cc84df2b0438383070e6d0996241843284170d1c0b941eb828e22020b5c3e913f61552092c35906b610f2030caf3024a018436b887e824b0c3c092415d899a14f43ef4125876a28b41da8061052e2bea084c8d71421020e50b843080c3018418a8acc80c32b443e8802906261b9c16a82b9119a2432014c02900c200a443a8029062609f2014c0830052014618a8b388053020c1a183bd062a0c4c36486cb00a204240f381cb005225cc09286dc82131b5436880510d8e09bc4e3840305560aa4084815d0692053c555410984de0d2c13087cd03d500a618a83130d921b2c0e587d7062a00a45a9834902d6057418a84d50cda1b44028852f068900a618a86cb06261b240e582eb0fae0c54028834b09aa1b5433686d101da039c44480c50196032406686db09922d5c13281e50ca218042618109166223fc10580290af21b4a105c6d503ce236c3e1408381062b0410589fe824f049c1c7420b8e1a162c1a180dd04160ba44a9420b860601440f381cb0416) (ReplayFast.packedGroup 6 0x1fdc3f8808f0d26008c00f81a7089212e450d8667017a28720eec0030fee023c34981c18046007c0cbc48b024b235c26f411d805e225206fc0bd032d026e00187f100ae1fdc2c5815b02ce199c04d80e3024a19ec06f8479017a04742528197967a100a08ec58b02b6000c3f887f702de1a0c0b3866700ae11e40a6811d0ce6196c3f681a7112a13ac34d414d817a12b432a40df824a19ec00187f10136038c06f80c90fee05bc341815f02da023c34980570d0a1a24226868f029a19cc0cb89c7035a053c4e787cd047a07ca0cbc6850d1207c44e3893e829b008400e82cd029a07ec1018513107d053600e8021105219dc166897b04b60a5434f814d079e08020a6c6850026143c03385331001049600187f10136037c3fb816f0d06049434786a70b66089c34f4125811e1a4c011801f0892023c3498057089a1a1c00187f10136037c42181a701c603243fb81670cce05bc341815f02da008400e812505f20534339819703fe096c14a82870d3e19dc1fc82230ae5065e17c81970d0a1a2400981c116921f4c34d86310a160dec44e869e829b1a1434481b7127d0496047869300061a0c032806300b6053411e83290492199442f84cd063220844988843034e085432d88dd0ce60a1c52088a5165a1a7a04dc0030fee1fc416382c90136162c047824500ae11e4092867b02de057c0b6814d8d12004c1828892824b1a4c20d868700061fdc0b3866702de1a0c0af816d02b6018c011801f151a047433981d70bde2514224869f0b6615f208ec00308362a3416682ba8137000c3fb87f1011e1a4c02b844d0d1e05b4344815f002609142f3816f0d06008400e86850006125452d809b060a0c1c33d8821105219cc0e9814f146a272204dc15f0d1205b4009824502de224a047c0030fe2015c3fb858b0d12004c21a80cd08e6106c0478097140a0504073866702da05bc546867b05462a74164830506b5023e00187f70fe2162c02b843508ee19941c18473019a0194031805b0d0a1a2404d87bd087612fc04780eb02b605b40b7816709b21a0c333811d0ce60bc433d8125054e0afc2f6885f0c7624c432d821b04522a5a092c0cd11aa0b2412281d70ce1047600181670cce05bc341816d097612fc06686890026053408e82c9048a04942cb8892823b0a8c08e414d953a047633d80a5859a2332047c0030fee1fc4066858b00ae10d423b8473013610ec25d84bf0f7a199420d86850026029446a8a9d0596161415482ab029a19cc08e8847107a174c0b6808e823b0e0c0118021048e076c34d83790a1e18b431785070c2a04720a6c6850d122bba052c0030fee1fc4066858b00ae10d423b8473013610ec25d84b90f7a199420d83830642029434d83790c5a18bc2d486150a9a04762ad869f07061a143448527108e13d42b683c506d1029600187f70fe203342c58057086a11dc239809b087612fc25c87bd0cca106c34286890026053442380a50592140c2c282a305520aac15389f7049220f42e98699160e023e03a85f501ce138c08e808e814b19cc19083830d12091416084ff0f8616240b6807300ea138c2b8869f0a2602941ae859d09e90296011801d074615dc2d4409b80061fdc3328383019a10d42c38583082e105446a82c90642029425c84bf086e07740b680eb00e601d404d80670cfe140204dc057013615342ad85710d3d077612286850d12004c2f285dd024a039c0758007029e00d2092c689048a004c0f286230bb6000c3328021003a1a140b784d90d060cb42d283050a5a19ec41088290b6619cc34f81d70a521982052c58711aa03341648245082a105c00187f70cca0e0c21a843f014a075c0ec812503ba20f442380e904cb003400784f883bb1a1400982c3144e001c572412582da2852077c4f7002213d2052c24506420e0c02b80030fee1a14344869b06f218c4317860b0136156c34f80a503ba065c29384f6814b18bc31882450d0a1a24009854503a6175c3e98027144d026e03185a9123213441cd826480af015c206800301de1fc43fb809b014a1a4c01180d8814b025c0018a05118a2a34333409b812e000c07787f10fee1a24009867b0546210c53e8693019a050454e82c901d2039c122819700e200240b78893107a0bb420b809480af015c53e869280af103400180ef0fe21fdc34286890026033402b816f0f72039c07584df09c6001c25d807501360b2c595834b0476179a04dc3250249015e00180ef0fe2033420687f70d06144433d82a3153a0b24122805700ce076405283050136105c34c814902be137a34cc6850d12004c449832d02da188407380eb000e173a04dc0cd05460b240ec8a9d048a10ec25f84bb013617fe05481c080af000c3fb80ef0fe2103434185110cf6199454e80cd05460b24122832100b601940318057102e10d43428689002617fc2ad869f0d32160c21d84bf09760c142c9889307c605b42714699800603bc3f8840d0a2219ec332843500b601940318057102e2a7419085ff0ab621e434f45ff80c616a44a884d08a231a9c02d806500c6015c40b800301de1fc4066840d0a22199c21784ad094a196c2f6c4eb00ce0aec15f82cd034e19cc0eb82c903de140c2d985850d3e159c2d2451180ca018c02d81170612217c199893680af000c07787f1019a10343fb8511118a0b8c20784bf0976))))) (q (q (q (ReplayFast.packedGroup 6 0x111c00986a30a1a019c1db812500261a8c237806300b6007400f865303221634081414d80261a8c032806300b6008c00e8029102e0dac23183a107a210aa085c0130d46000c08488150cca008c00f8687021600bc0a6805b00ca018c014881700261a8c001845f089e1fdc0a18692829b111c34981430b5a1a5a0a1c0cd02de03aa085c00300260424332808f0d46018c02d801d003e19ac08581430b5a0b5c0818345151606420a1c003021215e440a410b8d3e042c34341258b32000c40a806309a2004c351866500ca16a40cf833c8217000c00986a308da1fdc233868f0b32004c3518003102a2acc506866682131a9c07ac0130b5e1a8a047c08f0d4d02ae347846f00521fc2047c0130b561a8a009c0130af2023a04dc4910755004e009806500c6016c00e8003003e026c40b808f015619ac23080bb01fa0614333830100b60194031809b102e004c055866b08c202ec00e801f01fa061407a8003011e199c1888821150e042425084a70cb5042602d806500c6026c40b80ab0cd602ec3fd801281eb018c49740ab8b16026c0478003021603741a18003151a0ec4415408f811e1a0a04dc003011e205401483150cce2a2c009809b069e1a1a04dc0290006042c335801d0006007c545886c811f050c00940578b9e110a009c00301361a3c3fb8013011e015c055867b10ae1a4c22c88b30d0d02ae00187f701361a3c0098497011e015c0558097118a1a4c22c88b10d0d02ae0558a23011d02ae34480f50006026c34787f70026125c2c58815011e1fe425c8109084a003c0b484e3078a015c186867b012e018c08b805b0322007400f80fb05a619cc48586930976027c238838301ba1a1415f81a70156115c31b41098046007c207838481eb000c04d868f0fee004c24b8023003e03d440a88bb122e1a4a07ac00301361a3c3fb8013011e207404b80af144619ea009c003011e0194031805b0cce0494084830510be21c4001808f0cce049408487f701361a3c24a8057002622ec2148693056611642414013824a023c00186670212026c3478319104201a433982a301ea0534009859501e50536001809b06ca1a3a07ac003011e199c09281090632208403187f701361a3c24a82a30306015c011801f0b26169429485890d3e103c147869306aa16cc07a857d0891004e001809b0d1e023c333812502121fdc24a89630546037402b858b0d0a1a2400985d50c6e17ec4b2884301621f540e9839f086a11c41c180aa824b000c04d868f102a023c0a681970fee049420f81dd064e0c9424a866701ba015c342868900261664187882b068e070456784e309be19cc1e28457115a24b434384590d2612ec3ea86370c520f8c48d862f0cae15540ffc7bf06f1049600187f701361a3c24a8023003e231409241dd80061fdc04d868f092a07fa0cbc0030fee026c34784950046007c45d81258d260d1c092414d80061fdc40a809b0d1e125404780dd159605340e082c7058a065c4f081dd03ff003c0ff4197832e000c3fb809b0d1e1254047805711761a4c22c87cb0d0d07fe1b3842883bb19ec00186670d0a1a240ff88e3082607720ffc67b0006199c3428689011607760a78673159e20aa0e0c685002629e20cbc0030cce053433d808f07b2267a0a6c00307e104260c1801d0006007c33d83d9059e03ea06fc1ef00e607c2055c685002617842e781d303de07c403980328137037c04d867b00ae023c228869308ca1a1c001806500c6016c00e831b060a0c64333885f104202e40c1888505b219cc501869b09d602ac09b8131008e044432d40df8b32026e047806300b6007400f80bb0136037c16980fb10c6064206fc09b0006205404780bb00ae114434984650d0e0194031805b0ce6280c34d84eb01be217c15d80f9021602ac09b81310222196c023882a81bf000c181881481571294256865a81371704047c0030fee0194031805b0046007c3f8808f0d26026c2c382a3054e19ec42f86650156238c40b84490972133450d86670fda037c49881dd0a46056c0a6865a81bf018c02d806501360a8c33d80030fee1fc42c380ab11c6205c40a816f01bd02ae031805b00ca026c153885f0006199404786930fe2015c3fb8109089a1a3c014868312621a1400982ab055202ac2e786170b0e25c401482a3054e000c03285230436087c18f41098136000c047869305460aac15487f100ae1fdc2c580230d0a004c00f84790836112425c82650ba617d450d80b48137000c3fb81090d1e026c04786930046007c1294109832e026c0ff80030fee19ec18d8667011e1a4c02b844d0d0e0194031805b0b320c1418c885f10420704111822902121a7c2a082950cb50426011801f021108a6343869300061fdc011801f0a7e042434f422380061fdc047869300ae1134343806300b6019442f81c10452168c14a82230d0e096c14784b70d3d0a56031805b00ca217c3fa84cd0c122662114c1c109be22f425c869f0fea0a3c111c8a5045e085432d41c18916129425688bd0cb61a7c29f8215051e08ba0cbc09b0006023c34981ff0fee008c00f81970cf6069c421809708660d7447d40df80c6016c0c9808f0d26015c22680030fe21fdc011801f0382112425c8a1b01be199a0ffc08f0d26026c00187f103ba000c3fb8023003e112425c8a1b0fda199a0eec1dd0006) (ReplayFast.packedGroup 6 0x209458243f1816e0fac1f48815010e1cdc2cb81e7032a1d3c34082b109ee13d44c1801100010fae05b83e9005202dc3f8808716490fa635680290e0d0dbe10d836e87cb094c0e589210ee10a060c780fe80a7014c09241e383c6080a105c1cb0b4d017609f820a80070d0c001405580ba01520c6c18d05010f8e175856a87b313542e143d189aa16fa0c8c4d50321064e26a8192879f135425943b989aa12ba1d7c4d50b890eae26a840a874f135426943a589aa13421d1c4d50961004e274801282fb05f4009439b898e004a1c2c4a30025063e0c7801286ff112c009437d88aa004a1bdc45300250dc62358012867b101c009432789ca004a115c4cb002508962648012840b12ac00941fd8b62004a0efc4a9002506160c280128313062400941c588c2004a0d1c5bb0025062e2da801282eb117c00940ab8316004a03fc5ad002501f622e801280a70f941f4850080930fd424c84e28027004c03f872d158a014c3a2807f0e5a012405e807c80a72b24029875a80ff004c182874506362ba2024c01300921d14574807f062a1d6a03fc0490e8a014e3d5801306661e2a024c1a300260c0c3ad83090dba012416789ed155d012602987a700fe1ea43cb80490df21e143b386950d7a165c4ee82eb0a5e2aa44d985a50916031c0ad85cd013a108451d4053838a05d436e80530e5a077c16780aa83bf2b1c3ad405382ea014c36e41c58f561e5c35e80290b661d6a0bac3150b361d6a055c95d002501f618486dc809305d436e804906121d12024c1750dba004c055875b050e1fdc11581c5042624c4117804900fa077c18d872d11d20e9a0efc07f0e5a05d418d86dc82eb004c08b81750679068e182872c82eb004c055875b060a1cb4166895c815702ac41386bc8157004c19380290f2e2a6c3f6872d00a71fac42080138e2a004c189875a80270dc439680530f2e004c38a8175059a0dec29d8745063a236c27b86dd0fee1dd40d38513040a07f40d181df015505d637c89e70e2902964e981f30056175a029c3710e5a089436e87ed06e21cb411286dd014a0faa009c7f706e21cb43d387150a6e014c3ba80130df2298411286dd0fda236c3cb40138e2a004c35e826b036a25aa029c7a70e2a14dc49983830f4e08941be86f900261af41b8872d0dba1d9c3c287150fda1e5c13585370ade1b5c31c81950d2a0afc04b8997013605d44b480e7009e014c06489a882eb18e403c83ff0c8619044e98aeb13ee03240f4817486fb0dc4396887711821d6a009c37d06e21cb438a8307063a21dc3a286dd0eb60db4009893086fb0dc43968ae1059e1c5418e886e86f70c1c38a437984921552188c355062204c21b8c3190e29012e1db84a5009501fe03f86bd05ae1fdc559884b0dba089618e871480ff2b5c03f879700521d6c2db89350e2a0b444ae407f8f5601fc112858b0b5e1d6c1b586f913f21c543ad87f715262a6a1b5c1e700c106860d0800486b70c0417a434f889a099206cc25301b1040e01b8102868b03b407481630f990cf642786dc864f07143fb432586aa0bdc188c10d021101fe03f87aa861b079c2c582db05be1d7c03086c085e7157c398429d860a1cc2149c1d705460b2449e8145112e0f5c11e80730ba10a06149891484570a1c480422383e208840f9417f8426021c08941698e6220bc18d83190dc2021c38c414d8e3201ae43e80048007000c0354055800601520a5c0030a8d050e0018aa0824b000c14e410b800605fa084c003050103d600186b88157000c179408f8006052a036c00304550196001868a80c7000c312405b8006181a011c0030bd50086001857a803b000c036401380061f12002c0050007000c009801d03ce00843f8814d0215008600e801305be000c01085150cba0c34092806500c6016c33280f502d227bc40b40218006008407a86648043007404781e700062054010814d0fe100760018013003a197409286630cca0c342d785ab102a02ac138858d044628ac44b89571045007e18d8822803b000c009810b003a0d0c00181250fee004c01183150b32199c55987f1147a050c337401d8006004c032806300b6205c084865d064a205401487f1062219bc207801f003a163c15d8598803f000c09287f7092a230a00ec013003a007c08082d70b310c46001881500520c443f843258006004c1a189ef0b71042600180130212042e08588148213016c0328063102e049400981090046007400180290cca1fc42d5846f06e10c460098023003e116a009c0130d450c36047869e860313f427842f189fa0eba033c83500cd0b7627e82dc85832244033429d9006019a14aca5500cd0996422806683c30784033425386fa019a114c4ed00cd088e28680668437142403342038a0e019a100c55b00cd077627e87da839713ac03341c189fa145a0cbc4fd06fd050e0018815029a00bc0a1410b8b5e1992084c0130d46000c047869f021619cc0928109102a053433582df00421454343816913de1a3a0b4c0130d46018c02d801d003e119c42989788043004c35182df00ca016c010801d0406080414e81cb0b31053600980608157004c351805b0046007400183a508c602aa092c00300261a8c2d686648217023c00986a300060424332810b0b5a004c3518003102a0534335846f0772019402d8023003a007c1d2850d0ac2)) (q (ReplayFast.packedGroup 6 0x5de27b852f0e32033c2d9871c82572cdc1ef4007800e00340f840d185562192067c0850dce010c3848675019e108424e84f5138e16740ce83de819f021437387070e1219d418180cf0616108c20989c70331033e014804305620c5404b87090cea05dc04ac41f001e167c0ce858901660aa42f84085808602141f482d303ce025c58540578e1219d415382a900ad021616687e30087073c472804280f3127c52840438086062c38e406d8ade0a142b6404380861c1c18a83e90e0e1f3c3e8405f8b660f1a021c1cf14a2125424b804b0dce073c384867514a2125424f86c900861ab41f48029015601b4175805f135e021418f86190c2601e406582c301d20b1c01382a90556171a03cc3f503ca15cc517807901d9021615180a9010a06ac0f4812b024601dc4ec405f839e294424f849d01361c24156861b00be168414a405f85d600a418f4043839e1b9c528849f0d92125424e848b01361c2433a818511b62aa452289b713661c2c20e870306e202dc021813307a6109c02f870506061c1c167813101fe041c062809480bf1c24156865f026618bc3648703016e1c2c33a8131020e043404a80c5019e034407e83f106ee1e0c2b788a1046e155a021c0b70dce158c28c859312fa16240d382a7026e04c41b68705021a044402f89b9151215bc021871d0a9a153c410801d00ca078410b8258852b0a8c3848675077e04ca0e7c52f0a56073a0cec2ab0339073e24b84950e3a1c6424487090cea026c2418a2911c62314099836106ce161c20987130bf21c2c2e7839f039e074c0ec86e704020a5224bc71d03fa1c62213c58705520aac2f1842689270db436444898e3a12242978718891303742d983e8890712744c743bf856a06744b243a78326189a033c44d00cd0a1603d827683430c540d086c884cb1c44105c703034306843f6415980fa10ba033c25304ca0564220404b8e36019c06e84830e320e9c38e85af0e0e0fa41b582850e221b9c1df86c9017a1224181870b0e96118c3f6804b034e225c10543bf8e361c742d783150e0d0e9e38183c7092e1c6a0acc159074d0a9629782a51366292c4be8481077d1226033836b0dce09c4249852f096d067e234882080cf1c6c244871b00ce125c38340678d5a120c1a183d90e321284388871b13de0c0c385874b0fa2067c03344a18d5a1c6c38e85af09421c1a241c4830e35128e05c86c901760c6c38144a195321f4224bc5af0e39124e38d848980fe1c72241c5ab0e390a060e282808127024c066841888f31bfc166879080ab102402a447786fe110222ac4550e390f2e1e5898508eb08b4509447388d2199a238c3710fe511be20b80d1087511b62b183d083a30744367446b879a1aea230c6c7119a1bda22fc2cf0b79117640786b3059a1aaa1ddc3bb09bd09e60f68279036624241ea43ef807a119408241c7838e00121ddc07909b9088e0f9822304f10b160e2842e814b039c05280e8848301c41d941b7860a0c6c1f783bb0e9902a60db80a91085083606680cb139a04b20cdc9f716560b1406487c08333115c1988539055a04cc1e9860d033606640e9820d04820b120cdc5cf035a0aa40e9819a8663115c4d984f5138e0d941e942fb85ea0bec19885c888b706ec4b3445585ae2a12229ca9300091126015854887af0a8c1eb887b0591110e2218343089105d60ba842e889311243cf88f10dca29943f6444b86fe10ba224cadd0d8a00a4221c763059a2a0221fca7309ed10ae4ab84f687ff0d8c27c411587fe0f9c08a441582720422207c1a71521103657882308817094c490440783ae00bc08e8b17121206cc12e826902450da61b4862b026500d64fa8034880702ec426428584e20182052c0710509014e02980a4868b014c1a2429380a60a4a11cc05304710ffe029860087eb014c32443f180a611d202ec05300b90fb602983ec87d7014c31943df80a628ea1e9c0530fa90f06029898c82e7014c0b9427780a609da1dfc05312b10ede0298492829f014c0a743b380a6224a1cdc053140d0e1602989e8850b014c142432780a6273a180c0530ffd0ae60298992855b014c1d9422f80a61752116c0530c51087602988ee841f014c2ed41e580a60792102c0530bcd016602980588327014c2f2415180a624fa099c0530c6d04b602985d68257014c4b4412980a61f92091c0530f99047e02987c2810b02b415a4023816e0fa41f5881503920fc415c8815010e1cdc091859704fe20540e48097016e021c3768123004602140368761023e04b404384ef07820f7c1e981330c96163c009411f840a13bc4bb406d88361fa406340238dda07440948815039205f40c4801d041e08b403680230ec60c9c2d44085902a072405b822f0eb20874095811f010a0e6c2444085823e04a4095848902a2064c04289d4843b08bc0918815010e1cdc20d82ad0dda205404380b7070a08742b18a5d018e1d8210ec75907360e141df83b7102a072411483010912150c10e422f902a021c39b86ed016e1acc15380cd141208a2091c815010e1cdc0ca809702461d64117847b00a6103c3a786810b2e14ac29c842706ce2c32117c525102a072409641238a4a20540e4852f0ebe048c096c229060213bc46483c0824720540e48229060208bc119805b024604b4267848887e30fac05b83e907e2149429788150392) (q (ReplayFast.packedGroup 6 0xa9c1c2830108321472132c1d10f7e075c0ad816d01c6016410281f303e21844132876b04f1099612d81e70b16153c13585690ace00b426e848b018e09142298942848b120424c855c833f075c2248a11041903ce15381d711360a5c079819f048a0c2415382c9018a0c140c587210eae1b3c05b81c5030a03f40fe8025000a1d7c0f98a9313710916190823f04830c24120419f81e6165c4c082a71136075c16482450d8a08fc3c6819f0f6509160eb82a705920a5c122818b0d65091606280cd03161d5c3ac837f044a1112079c597054e226c19588a3052e079c2c58309048a099418289dd060e03cc0c582e90d9e1c8401182ba81e71efc2a781d70d8a1124079868c84cb099411f878d0f6509960c581fd0ebd096635480cd0db50916122818b0f7e0a9c14b889b0656165c4c0824501ba075c16481fd0ebe153c4ee858908222aec2fe821c848b0c24153889b0642075c11f82418dca082c1828734847f0c8c3b142378372001c14942198dde138210bc1ef01be08f40ff420b86da117c0d3898883ff01644d3411b85ee0bd4178888b023616a2035c06b005907b61b2890f15e9076e1d8802c83b30c0c18a843883a715cc11f856c839f113406c414b829600b2070c0e1005906860eb8124833f075c22d84490a5e26cc09182630aa615ba0bfc005042612141e783db07ba08ca070c0e102fe2b0a030c0610d5503860bf819f01c105fe0028213090a05fa0cfc171098629da0cdc373114105de55e86b282e30b440a140b3918a22ec00780b282c312644ed4157819e1cd208cc361138e06ac21140d3851e00b2067c5af01532b4c39040a38b4a165419840a1892a296c240833081331b541f5408587c60b34183894e80bf1474116405d89c611f4270405782c205c4102404b8036141428082470aaa05ac32b84bd0459010e136888c80631f74374402d810a028402b870b03360fe40218711010a017c02e870700621ab433a804b0a5e034c25b856d11ee08fc09080ed005a09da042c0cf00bf02a4364805d0e0e0c6c381808500ba1c1c18d87030b821ab402b870b0e12017c04c89bd0c1e025c066871306fe202204cc70900ae1c2c18d870300ba1c1c2e086ad00be00bc04c80e9018a0334389837f088a089438e4099805e025c0518119057e03ac0d381511349017e017805e80af017438387090cea0e0c0bb871300861c440cd8057033e025c0ab86ad019a06843738545039e1b241848a1b0132028c25f814f05960b241d9858713ee092421e862d03fd073e02b80430e220ac410541a183ce2c04479419f80ae0ac40bb87130336010c38881570d5a281410586c880af066c0bb871300861c4402e87070cea1c0c538831b00ae1b2438c80310d5a2a7406688ed048a14bc47b812101ce0904074419b8e3a01740c5870682ef0174383871d02ee1b24184870512620694002417780ba1c1c38e80430e22082c1828705066626643aa8a8905ea0864410416f893623420abc05d0b821c1a0a2c1d70f7e228437983770c5a066c1ea89f7049206b416480df041904a6243811b82ae0e9202ec04300ba1c42057c171096902a602187108097079c37a804b060a1c1415182b10b161c24021871100621ab417380a912d602bc12d80ab06aa0c84010806f064d00c601880b9085e12942568b4c8063060c23284510e1600c425284ad151204a40a2871d060a1c1408d83330649051622884650e1600c425284ad151204a4466870282530b6408dc7130dce280c0e540d382de1c1c0af816d0cea034c057871d03ce16cc38c852f07f212dc08ac56d047e09da069c1670d92033e02182648187057c4d040b188ae169429c821c815f19d437386f5054a028602b8718813b0b345344085833e1b9a02fc167093622ac05180eb09c6025c1fd82bf02a21cfa02ec1a10fa100c60428719094600c40e28a47085900c602f8713010a1c6425180dd148a0d7c1b1852f07f215b425b823f0cea13dc0d38031013a284426e892700ba0d2408d80d302e502763848675086e027413a827300ee1c1c37384e311e6168456c8702813b12fc1f382050b262cca02ec3f90cea284421d84dd124e046c2c3805d058d00c61fc856d047e0e4451781ed006217740c980d310c1021602b87030176017c38987090cea021458788d306ea076c0ec850108660d7427c84f5071e0e34443853900120452042c0bb0589015e02b871c80bf1144251842e80af0ac402f40438e3a010c38c805700bf017c38140438e3a015c3818043056619d402b8703010a1b9c182809d03ae010c02b870301421c240588675010a1b9c0258305013a074c2e7865903aa025c05686ad015e1b2418787070306030c0988107019e0eb424e89dd0a6a155c2c189f10ad9033e38486750b9e1884182830f0e0e0a8c0f0812911020cb40a480ce82531c2433a85cf03c20f542fb8b29028e033e59883d30a5209fc0c5409d85f223b40f781450251021602580570e06010c05786c9015a1ab404b83050e0a0f1c3e8818306660b64061831080af033c1a180850dce0ac402180970e1219d40bb81a7001a06b40e7841f06ca02742e782b7059e1ab405381e100ae16220f0c5930b2a04ca04ec09d013e124c35641cf808605dc00681a7010a1b9c06787090cea06ac211849d093e0f7c364809d06da1ab20d5c4130255) (ReplayFast.packedGroup 6 0x3840a182d100461d5c16b858b135a1b6411b8af2804701440a182d705a2008c07040518226014403f858b0102036405e85af12761b3c0bf80e281b305c40ff811a810303840898a9900a201fc04b80bd02ba16bc00281770d9e092c0b386ed11521d445028759010203620aec0bd00a201fc231815d14ba05dc367875107f205ba0aec5af022708fc089411b80a22052089c05100fe0b8452e856307b101460288005042a21d2070c1ff0009014609280e103ba02ec00280510103113c51e819702ba152a028c12500fe03840ee8005034a05a405e85ab00a2046c089806505ca00dc04081a883bb10bc21984630b1e0af453d81dc834702ec3f840bf834208d40f1407f80fe02fa0bac1c9000902fe0d181750ec5008e01180be82eb05d420d8455076905d63cf817510e90996184825d80461b3a120c30314ed08fe0b4800482eb077c05e8174805b114c016417f82fe00b20b8c171005908de59d802c846b10340164233880600b20a1c1430059087e10f826e846321240164223929a00b210bc21f078d021e043802c842b2a4c016421390fa00b2108c21f1371083e40f802c841b237c01640f581ea00b2105c9030059023e047802c80b7016c01641ff909a00b2020c041005907ae148802c839b085401641c9842600b20e3c287005906ce10f81cc835308cc01641a1846200b2023c04700590116022802c833f08d401641938a7e00b20b5c541005905a60e4802c82970a24016412d851600b208ec28d005901a6034811d16421d7a08ec6c1020b000c37e89e701590406590875f0d820b3c24a80f30a7602b6056802c81e72a7c21f40f181be29d451440df892a0e0451440ad859e257a029c1d70de60b2415480f1146a27241ea402783ae1bcc3df80ad00a607c406f89c3004e08343ec82c913ee03c2029c1d70de606cc0d483d50c5a014c1658505019a0dda029c1a903ae1bcc0d983d5049203c416480cb024609a402940f18492187c3168029054e14141bb82e302920cb2056c1d7005e04742038b17121206cc3ec826904ba173c513812c80d31ecc3cd80690dc200a43af80ad031603c4065849514b6000c37e80290ed61a744e381ed01420f7c29d84f30daa053c10b832681e3000c37e81a1059102b600186fd054e1d244f38ab880d31e6c24f80a70136296c2148309063a000c37e876b0d3a0d9c0cc400380061b8432280030dc205ac18a875e806f21440164003806e000c3984037863200da031c0ad04f612544738009071500de0a582fc8007157c01b8003059a03cc39840378e92000c166829c80071d7c17f873100061b0401481c70f35000e00182d305b20cfa001c003016e1cc408087b105fe1d7c0c180b903261e6a001c1690ebe060c08281010f62067c39881eb005a01a41908531000603c401b879b00c60f4414041eb833e06f618c8730833f05a43af8a6306d9064e18c80030059041617981050f360bfc3af8a25018a22041908069063200b2082c19301fe0414062803d0ef20bcc17f875f120a06f4412897f1101064e0c1875f02d30bfc3988a63056d0406186858b02021d2c2af816882d711a44174101963e0a72079c3191571038e184874a81270844016407b848e092417c4075829207aa027c04f009a131432786510c5e18d41bb85550a0101c6151889903ae08dc46e4059854e1efc0eb82971146226c44c8321065603cc01580dd00b20c24038807500f6024c10583050b2e125413f84e30aca16cc39840938b2e125413f84e30aca16cc370407b81e600ac02c830900ea075c153889b06421efc071820b0eca04040b58a030126114403d416b860a1c92080c0b903ae0a9c164889b0642082c0c182971146226419580dd00e209d4062885b004a07cc080846507ad04062cb85b30e6209cc10740e383ae0a9c16480c50db20c1436582cf0176038c36d8a030da620440128a7303e1038e2288447020210c41cb81968127075c153889b0642082c03d81d7054e164203dc3050e5501d618480f3052e0742039c8c512f6109455d85fb0bf2079432784c507750166153889b047e00ac0eb8321048100ae0eb827501e60a9c44d832b11320b2445182970f7e01cc36286f30b2e01640c9805f09ae01d42d2851b02d600ac03d89b480bf033410c84e300ba193c3268499092a024c02f405983ae162c0b680e300b208140f981f10c2211b413c407583ae11241fc820c80e70c240eb80f3054e226c195889911460a5c3df826500e2067c03981ef034e0a9c44c88a30b2e07fc35d849504fe138c28d856500ea05aa0ffc2230d5101ce0cf81d7052e228c153889911360cac184826500e209d407987bf00e6165c107830703fd083e0f286510a9e15a40b0821907ce13820cfc1d7052e228c153889911360cac184826500e21acc13a80f305921efc0f9819f070a083c2fc826b0d762aec28e816b076e15a4271426b861209940eb81f10d52069c111c3050fda1aba0cfc2730b661b02038c17300e201dc0f9419383ae0cac27081f704da067c02c81930c2218fc200802f04450996153889b06421efc2a6834101e6075c379830904ea0a9c44d832b0642226416488a3052e0bac0e885b304ca137c24a826a84eb0d64282426b854e226c079826d03ee137c0eb82c9019a1bcc44c88a30f7e123c135426d8056249c4da426b8656)))) (q (q (ReplayFast.packedGroup 6 0x1ecc3628a450132110c38080630efa00bc3d9852f13661dbc1b180a3012e02f444f88a9000a032c0648163068a098c02e40a3933e297a04cc4430e02013c362808593ce028a031c08508861c044f38763013202d4051879f08861c043b786a50d8a013c3d9852f0142018c13e8005093e02ae040802080c7018c22187010e9a031c18480ab000902d604c86650836110c38083830ede085411980050d8a013c3d9852f016a01f452740b58a5e126c0b78167148a120422b83f713fa0da204cc48b0132294c17d81c90cc9026613e874d0b2e026402786c501470b3c348409990f21eca042c08506062b7c3a64095862a00b60168004810b110c4f3870080c71ed4011806306261d8a031c7b505a2201433240218a5e127c051400f86860b6440786e8800b001437280210d8e003c0c540218042030c365400f816a1b8429780630aea003a031c1bb14bd003e00280b50dc224d4372800f00c61b32007c6d1000a0084365866d016a1b840078935129e0b3c354808502a2075429784810b2e0a9c4e083ed0b4a09140f2897d0ab207a420b80e2810b001401086cb0cda02d43708935129e0b3c354852f13660d0c36886f308b611242e78617063e0bac1c28098804302d4370802114421b1a010c0b5017e001400786d9010a1b3406786a906320084106818f021602541e8409d84ae07ea010c321066600841a8888107a2031404e40cf800a021436680e501aa033a072c3330dc9033e0028085019d035606a86e50316001206ac0b50dc21b94297831900f6035447b812081ab02d437080050a5e079c1a1866d00da153414c407b80f615bc11d823d05f1033e17b86cc818711cc00240b58dca16cc002409d838a0b640814095812624c2031c33309cd001600283130d9d001604e80950a5e1b842928063129e02fc367830305d21b34096803700090256031894f017e1b3c15881250da219b427b8303034e1b3404a86a9000a0654372821305d20c8403281e700de08e204ec063001e1b6409280bb012a2cbc0d386c709f2231c1ae8a010da50256031800f13e61b62031c8b70d9d014e04b8421081e0ada028c06302b6023a022c16b03d61014022858106de0f82007c00f024900ce0eb89ab03e6226c4fb85f70bbe0aac3ec80290696222409e803314060352013c4bb0919003e01386cf061e014c01386cf00521aa4368866d0d96025424a8313048209fc2c1859514a2108c00780f305a601443634095804e1b3c01486a90dca1b2c04a82d30d8e075c3df80530da219b427a80ef13660d9404e85950b26168447080d107a5027602986d10cda16940ce849107a6153c5aa409580a610ac3654053804e1b3c01486a906260c3c36587cf0d8e0904368866d0b46167c4e3819d033204ac04a809a80570c7c30e821c804f00ac01386e50316125405a86cb0b66040429780f28057009c372818b092a02d4365802b0a7603ca015c02b0d8e02d404e86ca80571b940c586d10cda02c4370852f0141009e05f86e30dca062c24a80b50d961b4433682cd059e1b1c354802b0f7e009c366854d01620ccc41c89310dc2041c0e688550a9e154c029878f0b52295c25c83c309be2cc40af830080a71efc35486d10cda0b7412c80530fb102fe05f86c701ca055c4f38022817f162c05f82df05b61aa41b586ce817f02fc367858b0dca0dac35480c308ce03943e480ce81cb02fc1de40c3817e1b3c2c5836b0d521b6406188370da5030e08d89ef0dc102fe2d786e4816b0c6c439831909ce21cc19981b680d7042c197806a816316cc02740998d9a1b44153832680cf0c6c390404f809e0264380404f816a013c0af816d02ce1b940db87350ede1a940588595090214ec13e874d00ce1e7c04d830b01ca24ac27981f1146a07d411d820480cf059c03340b1836e1cd44f3876f0d4a09f43a68597005a1e7c24a89c714b62bd422b80b10fa6082434640b5809e0264380815d005205943cf86e5016a1cd44f3802c816b1b94182874d063209f204cc443011706dc39a405d8ede110c380814f03e5013e02e804f02b2126427183c913bd01760db873500ba1e7c0ac852b09ea115c1ae848b0936233c219405d82b2125422b404f8ac606dc39a815908861c043b786a500ba013c4ad849509c6296c1e98495023206b404c404f8ac606dc0ac816900ba022c066804e81171cd43cf876f08861c042a280eb005e0fac0b780678dca0854332404f836e1cd422187010f3e1dbc2b1815900ba08bc32881330be6019c04b804f005e03ac04580bf0fce02d400683fe817f051c262404f8f461dbc2b1877d089a23ac218848b07ca138c26f804f07d5019e117865112da22a407383eb0432051c270405d88f605640db873508861c043b7848f0902017406184df0a4a12e425d847f0f46019c01788a907f603ac04580c5024e13cc007814f1349019e3d1816902b206dc39a84430e021dbc352877d028a086c033825303961e7c541802912e21d8c37280d304fa011c05f4145828a075c22d41698a7606dc39a84430fba1c020acc78d0ec621d40db873508861c040b481df017a112c3d180cd01d600bc0ac877c82d31e7c014815d8f1a1d8a08dc56314ba0c4c011830f02ad044e35b80290ee5038e04885e881b3000c37e40818826027c212407f83fe288c40a40518332075c068402380a2) (ReplayFast.packedGroup 6 0x1d6406682e30282058c06180a4802704cc1bd80650026056c0be818901da0074012882d013902fe031831d007a008403186b3026e03243a78681026a000c29d8151043e02142458491148a0d741b38421017e1d6406682e30282029423a80c38aa2097a05fc75103ce04cc1bd8065002607e40ad819701ce03b43dd80cb0169019609983f3067a15b42a68065009d02160a8853b14b613d427b84570b4a0d9c0d7859507a500f605f802100c603a406b8435007a0c5c06d8720807b00f40e280850186022c07e89070261035e07480bf0042018c3ac81330356035c0e28085018605e407240e9817e018c010819101af0c5c3908819017e00844168a18813b0614027824d013902fe09b802100c60c740648751017e03a2064c53b11b5018e031802100fa299c06b81c30d660554000c52f05621d3c34083090e6e205400082130556032416a41c38042079c0d4c80f1431018e010807d14ce018c06b407d8e420c6c03e410386c229ba06bc13701ae127c0108135000606a4010810314d506a6359819d814e24a2081c31b01af04dc0108135000627bc3a8852f026e1d3c340807d056202fc359802b0922148439b8597054e291420e855902060a8406482ed058d031e05b880f056d02fe0f380c3016e203c238407d8e420c1405f4021804201f43764021804201f618a807c804301f401080670112027e1748806804301f40338021017604d4051875e804301f43a78681026e04d43af8a5f0a5e27bc14d87510042031c1f9833d0a5e127c3a7868106121cdc04984f50b4a115c2b9801d06ca165409c83f08043127c462809f0041031e3ac875106e2127c3a783090e6e024c27a85a506ba0d940f0862f06ee228412980d7166901f606386ed00fa1aac18786e900c2040405e8b4e818f279c03e80c7033a04dc01681b6833b00a4083c3030871031e09a807d020e1d7c5108721018e04dc04280df817a037a063c7210a5e1d3c20d802b0916297c0d380c702fa062400e80930e6e099415f40c78a42031a083c07d020e04640d4819d026e021405e8023057e10cc552829e833b046401486c3004606a208cc0890ec101f603e8313023204dc0ccc1c501ca06641ae8135148a0cfa08cc135083604640ce807d036f0c3c0d6c823010e27fa0cec0b70145063e049818f003901f637689e700f9064606181ac80fb1bb455f807d02ab04d43af407d81861c8403e813713de05520c3c12701a3024c0c780d082ab14bc39080b713662aa43a78681018600ac2458491093a16840938131008205543df819d0a9e0f4a0aac75106e206443a883710e9e1a043ac8907038603f425c801307e60e741cc856d0a9a013c101815504aa0072015c4f50b4a115c1b285950b2e00aa0bcc395002505d60c0817902e905ee0c3817b02eb024c00e411184a6102c48f83b8800b0104093800502220ee40ba820a821b060c0868354835b02140e2808b036d043608680f482d315340b4407d817a0664042843300fa06b20e6c64b0261011e0ca8047024d063e0bf810d821a0bda068c0410039001e0eb80d1000e272c316863113ee17f41cf40d786fa063c06b41c9816e0ada0dbc1ad01c906ce1e2814681b701f416980bb007a036a0ccc0bd033106b61278126835704cc23b41a9861e03c20bbc54d00521aac0b4c7bf02d105c60bb8171003906461298190834b0c6c0e84199810a10ba072c08b010a10b2044c0e50b9500ee01d833d00820222072c78101ca130437640e58046046c0f380e503ae0a6c0f7419786e6094c5248758832304cc2204117822e0642097c117074500160978004826304c4002417d82fa00120c4c189000905e60bc800482f705ec0024041808200120c3c187000906060c080048307060c00240b7816e0012023c04700090656256800482230444002410d821a0012027c5a9009d063e115804e8317062c02741858672013a0bfc33b009d05de19b804e82e30cd4027416b8666013a0b4c201009d05962d9804e82c7262c1e540a592ea02920aec02303b5056654a8b2a82a312740f6414786ae0da201ac00b006905160118b088257008c09541378ffa1d5a00cc341009d005e00b801911d900060f3819509ee03bc00040938126013a032c065009d024e049885c826b07f40274133844a013a095c223059e04ac3a58b270ec104ae11182cf06061d82093c1370009047e002830512710466034833e8217129400241078236158c09a410386ca0d9c15c41018dda00a437b40f182ae1cca074c3190e41039613382110ebd038e0e886ec81bf10cc15f835d081d02f605e8004819f013c06f86ed019e038c37580df0dda0c24002859701ca09fc37b82150cc503962d9888e81c724c40e48662819f0c7400280e30dee12542d980d90a6e294404b80ce81c702f42d980d9019f033c15f40df938a018606f82d700c1037e01180df06261bb206fc80505c206cc01140618b160b4403086ec81ab16bc02740cf834e22bc58040c3830a001205fc727000902e6245849b085a022e05c8004809f013c04540b5945e047a04cc11f01d1021e0438004810b077c00240638fda0012027c4430e02013c3b183030e9a279c56f405d892a037c21181bb0355013e031877d00ba1e7c1b080850a5e1ecc02786c5059e03c43c6408580c61df446d879e80bb110c38080850132)) (q (ReplayFast.packedGroup 6 0x5ac0bd8354803303642978029060a060c06c8045005a1bac0b5801906aa1bc412d84b6808b1bdc3a0816b041900a60c186e90e520834045802902e2011c1d580410319003e001800f0d5e010e1828438801f000c00082d9001e0c14591403d823a063a016c1c70306022c0148355008e0eac0b880411229009600180010686004c24a816501b20d3429787230055006e01d816b00d60832005c8c700e1001606280cd069e1caa001c12513ce0c74009803d00020014016816501b214cc3f08307034e06bc0df80430026036400080031632006c0058025019e1182001c3430d56117400186bb017a29b4479403d805a00044f380d508f100b60028001002600f418c86790e461abc29d87e1060e069c0da81af037e1ba40b280d90086009606c84f50026162c00083430f760e6c00580390272057c3bf8109005a00941c1838703822934282403987660564102402d804203ac24c8034801727bc005400593ce00cc06c8533000a0c740164005800a000400980450a66244439284b7060e24d418e825b0e3e003c0c18038808b279c018403d863203c201cc16b06a900c60b280d8800b00c429987dd063a00140188533005b00041a1802c8063001400081650209001600280390a6624440184039806606f201bc16501aa1ec2002c01300020c74002403382ca0002002c2d903ce0d0c0c1816501b214cc0148005005b24cc063400592220014394402981160fba002c9110e4619e429989e509ee0c1c2ca871f044205ac400841506a90006002831d0001002e3dd839b001628d42ef86470409002e090809880130e9c27a400580020c4c00280010026002410b8721007a04dc35984950e9e1a040424009800a206c2e54001800200240148063026d0026000800500a60762001c49501e5000600280130006002c000807d14ce209420d80dd0e9e015424d81670612286c0b784570e6e0afc40a8097045200dc0768525005a13dc0048020805b01241fd83890095000600980050006002c06e807d00020152008c52f090213d427b84570022051c01083f702da057c013c1150ae5002e009800503ce04dc013802d02ce029c24a80ed0716002c514402d83ce046409b882500a21c84533825d057d009e24a834d033a14bc3a7802a8007079c3598027026e000c53381a880071c8418d802d0e421acc0138137021e20940018015032a042c4bb820f032603440d0401581160052016c6b3004e04dc03387210a5e1acc182873701161a040198751096e00b403b82a300f605cc09f813d058d00ce0458465010500b645e848b0029009e0f38495004e000c0168a67101e08c40818750805b1c8418d8027104a0464390808f02ea043a013c4950a5e0d34390881901e500560ba8186800b004c00280dd002a1bb4080830f0dd2033c15d83150179005600a8315000a0054014813713ce00b44f381b6804312042718457036613d200ec0bd028a0afa00ac00501ba004c04480e30636027c39040078936059c2718457014e22fc0328151013626f41f54005800a0054355800701760afc0d387e101762d2a003c007002a030200cc08b08ca05d401c818e802b001c002801513ce025200ac00713fe0c544f38087061e208a003c0050026038c35986ed06361c844f380bb00fd001600280070d561bb418983030dd60c540ba4007803a00140ad81370026125418980190b162b5400a806902a204ec181845709c60fcc01086b10cd20ba40bb803300ba03cc03781eb06c214941f581130b02009c4bd8007043500860ad849509c60fcc181813b06260084019867d00ba0d741b0873b12a603e407b83a90742066c10d4033831e094408b4021862a060200cc30f004203c2002c079003a004c02283af013a04dc0098313092a0ac40b4830302760c540028b250cfa02dc02e836706c200cc19083470032137a019c73b0cfa2b2c02b874300b600cc3ec800704c22784039405b88b2086c08881cd0581011609b811b00c20054034401d826e004c340874f0112038c37683af093e04bc0b4856313ce0c2439b815100ba02044e3845706c21d4400e87bf03ae02a41bc83210cb2195c17a85cf13ee081c31e401d812600740bf851f009d007602d801d0812011405240a9893e020444d85870552238c2bf83d3004e001a052c74f0d02072c10d89770b0211ec29289b307a5027618983030dd60c540024057952a1ee41e082a9055617c40594005831e021c0f58005016e1fc200ac271092a27bc2978151002a04ec22b827f090202bc2b781e1045a178455682470602015c26f8149128d01e60548013061e069437640138316004a032c49f033900ee18d871e8043008c09586c28027004c010803b0626018e18a830f01ba01540d6402180260c4c00980630076008403286af14ce0c541e640658636018c083801280c7004c18a81990075015605e815c807700ec18980128077004c0108055026e0c5401d40558042004c029c3150f9e06da01dc029061e1abc533803b00060c0c09686b1031e06240208055033e21ac089403b805214bc18188db0d62044c0c78189029600ea009c063063a018c009802106321c8401ec0bd105a0afa009c063007a1acc09b853b0026029c03c401380c614ec05f8021007a1acc09b80c90ea204d4183831900061cdc39080f30916014c522841d0026) (q (ReplayFast.packedGroup 5 0x4001800500262c5416680ce80170004001800500260034007800b0d6a19a418486b102d6084c0b286c10a5e009427b86bb034e068c15f400b82ca002c167895714bd003e001800500020d0c22e8142801b004c001800500020d0c006852f001e0054245849501be1aea00ac6b50a5e0ac452f81a7005611aa007c2cf12660722006c003000a00040b2800b815a1b02003cb190055001600080130016003c39180050936059c00689fd000e02c4398852f002322f4010400d80260014007800b0cf2000c000834300661cc40b3849b117a067400840058026003c00580030002001400640098a5e165c2d281610aea12044d980a114be06ec00a800904c626bc2b783d304860924157808d05dd00560b684db03a60022002c0f10c0a19e4391852f090226cc00a859700b20a9c45189c1000a058425b839307f2251413983f106c615b42f78559135210dc237401583ce03740ab82e7005a1c7a002c72501e219e4391852f01421ca4240859700b20a9c45189c102c2001452f8545059206ec0f48301029e02442ac400d80260004001800b001e18141a18af90a5e1c8c33c8597054e27042d28015001a12dc1fc81d30ada017c29e8276801b19e429789c10b2e169400a89e50e52058415384810e4a297c00b8005058e039c0758329001a02d200bc7bb01de13d4036854f028d00560b684db004d003e18d800b000600040098015002e06e41828a5f02ca1d240078028802f059400b80d8802b002c00c8001002a2884009800b003200040018015002f005c1a1852f16320d3418282a300f617fc27b81b10036013403a815f0efe07dc50880351489006e036801b02da0ff4517805f01d5006e0918038802b162c06e803103ce0b9a007c11d01a6063c3a4400b80060004009800f0016007c357801506121c7c0b58b02802b079c00d81830916125400a87290082022c0b8813106aa03d40a980ff01f6119401f401b82ca006c398401f86360c1400f86b1005b00f4014401f83720c1452f81650e9205ac086400b8006002c357831b0085002e001800100160c2401d816b0426007a012c49b0155002e00980010006060c00580330e6214bc00d848b092a00543948041011605c409884f506ba02e423284510e4a04a41fc8603009d006e29782830b4900562458495024e022c394400b801e06e452f800f003600040dc83050306000c1a182a3056a025c005816506a61d24047879b008e072c00a810b1375002e0dc800a803703c418d80198006000406a811e801f003c00c800300020c6c37483090035006618d86ae801f000c0008013004a003c0b280190d5e1aac0e385d90053) (ReplayFast.packedGroup 3 0x260004001800b001a001424d816713fa001c29780650021001e18480b10e9205ac0a640058016004c003800d0006001400780a30a5e2c6404b80bd024225d4113868f010e1d0402c8009005e23f427d400f8016000400280b100d202f415f80030002002c05889eb0009001e009800b000e003c00180050046003400a801701c2059c06e809711521dec502879d039e1e8200bc001000e0c243a5816b06b5005629780230d421db40504007801e000400180050046004c00a80070f390056001801d0009001e1a182b10a5e1254003400f806e0002006c00b01ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2189392 : (runProg 6 (evenMask 217) (s2189392,get4 s2189392 0) p2189392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h30 h44 h50 h52 h58 h59 h62 h63 h64 h66 h73 h113 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2189392 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1020,Z2034,Z3446⟩,⟨(R u71 Z363 71),Z1213,(R Z2299 u173 173),Z3909⟩,⟨Z596,(R u30 Z1503 30),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),(R Z3998 u63 63)⟩,⟨Z795,(R Z1817 u97 97),Z2908,Z4115⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u30 Z1087 30),Z2135,Z3609⟩,⟨Z450,Z1234,Z2356,Z3933⟩,⟨Z682,Z1553,(R u101 Z2742 101),Z4019⟩,⟨(R u113 (R u65 Z847 65) 113),Z1866,(R u62 (R u30 Z3168 30) 62),Z4144⟩⟩,⟨⟨Z287,(R u7 Z1143 7),(R (R Z2217 u105 105) u123 123),Z3690⟩,⟨(R (R Z490 u66 66) u73 73),(R u27 Z1352 27),(R Z2406 u63 63),Z3956⟩,⟨(R u7 Z714 7),(R Z1605 u91 91),Z2795,Z4056⟩,⟨(R u50 Z884 50),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u128 (R Z3313 u126 126) 128),(R u50 Z884 50)⟩⟩,⟨⟨(R u71 Z322 71),Z1187,Z2262,Z3825⟩,⟨Z548,(R Z1441 u91 91),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3976⟩,⟨Z768,(R u50 Z1726 50),Z2855,Z4076⟩,⟨Z956,Z1957,Z3353,Z956⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1034,Z2056,Z3496⟩,⟨Z386,Z1220,(R (R Z2325 u105 105) u125 125),Z3919⟩,⟨(R Z620 u5 5),(R u62 (R u30 Z1510 30) 62),Z2679,Z4003⟩,⟨Z799,Z1825,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185),Z4122⟩⟩,⟨⟨Z156,Z1108,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3633⟩,⟨Z454,(R u57 (R u27 Z1250 27) 57),Z2368,Z3939⟩,⟨Z689,(R u27 Z1564 27),(R u62 Z2755 62),Z4025⟩,⟨Z865,Z1870,(R (R Z3263 u123 123) u125 125),Z4150⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u7 Z1149 7),(R (R Z2222 u105 105) u123 123),Z3701⟩,⟨(R u27 Z496 27),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2414,Z3961⟩,⟨(R u7 Z725 7),(R u30 Z1620 30),(R (R Z2804 u114 114) u126 126),Z4061⟩,⟨Z895,(R u37 Z1908 37),Z3318,Z895⟩⟩,⟨⟨(R u71 Z331 71),Z1194,Z2266,Z3895⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z1445 u91 91),Z2483,Z3981⟩,⟨Z774,Z1734,Z2869,Z4093⟩,⟨Z973,(R u37 (R u7 Z1974 7) 37),Z3385,Z973⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1051,(R u57 Z2070 57),Z3550⟩,⟨(R u1 Z396 1),Z1224,(R u62 Z2335 62),Z3923⟩,⟨Z635,(R u30 Z1514 30),Z2690,Z4008⟩,⟨Z808,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R Z3102 u122 122) u123 123),Z4127⟩⟩,⟨⟨Z162,(R Z1126 u94 94),(R (R Z2167 u105 105) u122 122),Z3651⟩,⟨Z460,Z1288,(R Z2378 u126 126),Z3944⟩,⟨(R Z701 u94 94),Z1582,(R u50 Z2765 50),Z4030⟩,⟨(R u50 Z873 50),(R u37 Z1880 37),(R u128 Z3298 128),Z4162⟩⟩,⟨⟨(R u7 Z306 7),(R u71 Z1169 71),Z2253,Z3754⟩,⟨(R u27 Z509 27),Z1433,Z2430,Z3966⟩,⟨(R u71 Z740 71),(R u128 Z1642 128),Z2810,Z4067⟩,⟨Z918,(R u101 Z1933 101),Z3322,Z918⟩⟩,⟨⟨(R u7 Z339 7),Z1200,Z2270,Z3899⟩,⟨Z581,Z1487,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3987⟩,⟨Z778,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4104⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 (R u71 Z2000 71) 101),Z3412,(R (R (R Z994 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1067,Z2086,Z3602⟩,⟨Z441,Z1228,(R u62 Z2343 62),Z3929⟩,⟨(R u30 Z664 30),(R u62 (R u30 Z1518 30) 62),Z2700,Z4013⟩,⟨(R u1 Z828 1),Z1851,(R u57 Z3123 57),Z4135⟩⟩,⟨⟨Z185,(R u7 Z1132 7),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3666⟩,⟨Z479,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2382,Z3950⟩,⟨Z705,Z1594,(R u62 (R u50 Z2770 50) 62),Z4051⟩,⟨(R u50 Z879 50),(R u101 Z1892 101),(R u128 Z3308 128),(R u50 Z879 50)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1177,Z2258,Z3821⟩,⟨(R (R Z540 u73 73) u91 91),Z1437,Z2439,Z3971⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1672 1) 37),Z2834,Z4071⟩,⟨(R u27 Z932 27),(R u101 Z1938 101),Z3327,(R u27 Z932 27)⟩⟩,⟨⟨(R u7 Z343 7),Z1206,Z2275,Z3903⟩,⟨Z591,(R (R Z1497 u94 94) u125 125),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3992⟩,⟨Z785,Z1788,(R u128 Z2894 128),Z4110⟩,⟨Z1016,Z2028,Z3425,Z1016⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1021,Z2052,Z3469⟩,⟨(R u71 Z364 71),Z1215,(R u101 Z2304 101),Z3910⟩,⟨Z597,(R u62 (R u30 Z1504 30) 62),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3999⟩,⟨Z796,Z1818,(R u57 Z2924 57),Z4117⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u30 Z1094 30),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3610⟩,⟨Z451,(R u57 (R u27 Z1239 27) 57),Z2359,Z3934⟩,⟨Z683,(R u27 Z1554 27),(R u113 (R u101 Z2745 101) 113),Z4020⟩,⟨(R u65 Z849 65),Z1867,(R u62 (R u30 Z3178 30) 62),(R Z4146 u63 63)⟩⟩,⟨⟨Z288,(R u7 Z1145 7),(R Z2218 u105 105),Z3691⟩,⟨(R (R Z491 u66 66) u73 73),(R u27 Z1358 27),(R Z2407 u63 63),Z3957⟩,⟨(R u7 Z719 7),Z1606,(R (R Z2800 u114 114) u126 126),Z4057⟩,⟨Z885,Z1905,(R u128 (R Z3314 u126 126) 128),Z885⟩⟩,⟨⟨(R u71 Z327 71),Z1189,Z2263,Z3854⟩,⟨Z551,(R Z1442 u91 91),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3977⟩,⟨Z769,(R u50 Z1728 50),Z2859,(R Z4078 u63 63)⟩,⟨(R Z964 u91 91),(R u37 (R u7 Z1962 7) 37),Z3359,(R Z964 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1044 u5 5),Z2058,Z3506⟩,⟨(R u1 Z389 1),Z1221,Z2329,Z3920⟩,⟨(R Z623 u5 5),(R u30 Z1511 30),Z2680,Z4005⟩,⟨Z800,Z1831,Z3052,Z4123⟩⟩,⟨⟨Z158,Z1112,(R (R Z2164 u105 105) u122 122),Z3635⟩,⟨Z455,(R u57 (R u27 Z1251 27) 57),Z2370,Z3940⟩,⟨Z691,(R u27 Z1565 27),(R u62 (R u50 Z2758 50) 62),Z4026⟩,⟨Z866,(R u37 Z1873 37),(R u128 Z3295 128),(R Z4152 u63 63)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u71 Z1163 71),Z2250,Z3703⟩,⟨(R u27 Z499 27),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2418,Z3962⟩,⟨(R u71 Z733 71),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2805 u114 114) u126 126),Z4062⟩,⟨Z901,(R u37 Z1910 37),Z3319,Z901⟩⟩,⟨⟨(R u71 Z332 71),Z1195,Z2267,Z3896⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1447,(R u121 (R u113 Z2525 113) 121),Z3983⟩,⟨Z775,Z1749,Z2875,Z4095⟩,⟨Z976,(R u101 (R u71 Z1988 71) 101),Z3386,Z976⟩⟩⟩,⟨⟨⟨Z88,Z1054,(R u57 Z2074 57),Z3598⟩,⟨(R u1 Z402 1),Z1225,Z2340,Z3924⟩,⟨(R (R Z647 u69 69) u73 73),(R u62 (R u30 Z1515 30) 62),Z2692,Z4009⟩,⟨Z809,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u62 (R u57 Z3110 57) 62),(R Z4130 u63 63)⟩⟩,⟨⟨Z163,(R Z1127 u94 94),(R (R Z2168 u105 105) u122 122),Z3661⟩,⟨Z461,(R u30 Z1305 30),(R Z2379 u126 126),Z3945⟩,⟨(R Z702 u94 94),Z1583,(R u50 Z2766 50),Z4031⟩,⟨Z876,(R u37 (R Z1888 u5 5) 37),(R u128 Z3299 128),(R Z4164 u63 63)⟩⟩,⟨⟨(R u7 Z314 7),(R u71 Z1171 71),Z2254,Z3756⟩,⟨(R u27 Z512 27),Z1434,Z2432,Z3968⟩,⟨(R u71 Z742 71),(R u128 Z1650 128),Z2813,Z4068⟩,⟨(R u27 Z919 27),(R u101 Z1934 101),Z3323,(R u27 Z919 27)⟩⟩,⟨⟨(R u7 Z340 7),Z1201,Z2272,Z3900⟩,⟨Z586,(R (R Z1494 u89 89) u94 94),(R u50 Z2560 50),Z3988⟩,⟨Z779,Z1765,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4105⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),Z2011,Z3415,(R (R (R Z995 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1072 u69 69),Z2117,Z3603⟩,⟨Z443,Z1230,(R u62 Z2345 62),Z3930⟩,⟨(R u30 Z668 30),(R u62 (R u30 Z1519 30) 62),(R u37 Z2703 37),Z4014⟩,⟨(R (R Z833 u49 49) u145 145),Z1858,(R u57 Z3124 57),Z4136⟩⟩,⟨⟨Z186,(R u7 Z1135 7),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3668⟩,⟨Z482,(R (R (R Z1337 u89 89) u94 94) u122 122),Z2383,Z3951⟩,⟨(R u7 Z707 7),Z1595,(R u62 (R u50 Z2771 50) 62),Z4053⟩,⟨(R u50 Z880 50),(R u101 Z1895 101),(R u128 Z3309 128),(R u50 Z880 50)⟩⟩,⟨⟨(R u71 Z319 71),Z1182,Z2259,Z3822⟩,⟨(R (R Z545 u73 73) u91 91),Z1438,Z2450,Z3972⟩,⟨Z758,(R u37 (R u1 Z1677 1) 37),Z2837,Z4072⟩,⟨(R u27 Z935 27),(R u101 Z1939 101),Z3328,(R u27 Z935 27)⟩⟩,⟨⟨(R u7 Z344 7),Z1209,Z2276,Z3904⟩,⟨Z593,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3994⟩,⟨Z787,Z1791,(R u128 Z2896 128),Z4111⟩,⟨Z1017,Z2029,Z3427,Z1017⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1022,Z2053,Z3470⟩,⟨(R u71 Z368 71),Z1217,(R u101 Z2311 101),Z3913⟩,⟨Z598,(R u62 (R u30 Z1507 30) 62),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z4001⟩,⟨Z797,Z1819,(R u57 Z2925 57),Z4118⟩⟩,⟨⟨Z141,Z1105,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3613⟩,⟨Z452,(R u57 Z1245 57),Z2362,(R Z3937 u63 63)⟩,⟨Z685,(R u27 Z1558 27),Z2753,Z4022⟩,⟨(R u113 (R u65 Z856 65) 113),Z1868,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z4148⟩⟩,⟨⟨Z289,(R u7 Z1146 7),(R (R Z2219 u105 105) u123 123),Z3694⟩,⟨Z493,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R Z2408 u63 63),(R Z3959 u63 63)⟩,⟨(R u7 Z722 7),(R u30 Z1608 30),(R (R Z2801 u114 114) u126 126),Z4058⟩,⟨Z891,(R u37 Z1906 37),(R u128 (R Z3316 u126 126) 128),Z891⟩⟩,⟨⟨(R u71 Z328 71),Z1191,Z2264,Z3866⟩,⟨Z557,(R Z1443 u91 91),(R u128 Z2471 128),(R Z3979 u63 63)⟩,⟨Z770,(R u50 Z1729 50),Z2862,Z4085⟩,⟨(R Z969 u91 91),(R u37 (R u7 Z1971 7) 37),Z3382,(R Z969 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1047 u5 5),Z2061,Z3524⟩,⟨(R u1 Z392 1),Z1222,Z2330,Z3921⟩,⟨Z628,(R u30 Z1512 30),Z2681,Z4006⟩,⟨Z801,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u128 Z3096 128),Z4124⟩⟩,⟨⟨Z159,(R Z1123 u94 94),(R Z2165 u105 105),Z3644⟩,⟨Z456,(R u57 Z1253 57),Z2373,Z3941⟩,⟨Z696,(R Z1577 u63 63),(R u62 Z2762 62),Z4027⟩,⟨(R u50 Z868 50),(R u37 Z1876 37),(R u128 Z3296 128),Z4158⟩⟩,⟨⟨(R u7 Z304 7),(R u71 Z1165 71),Z2251,Z3752⟩,⟨(R u27 Z503 27),Z1431,Z2420,Z3964⟩,⟨(R u71 Z736 71),(R u128 Z1639 128),Z2806,(R Z4064 u63 63)⟩,⟨(R (R Z913 u66 66) u114 114),(R u37 Z1911 37),Z3320,(R (R Z913 u66 66) u114 114)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1198,Z2268,Z3897⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u30 Z1450 30),(R u121 (R u113 Z2529 113) 121),Z3984⟩,⟨Z776,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4097⟩,⟨Z982,(R u101 (R u71 Z1997 71) 101),Z3388,Z982⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1058,(R u57 Z2076 57),Z3599⟩,⟨(R Z410 u137 137),Z1226,(R u62 Z2341 62),Z3925⟩,⟨(R (R Z651 u69 69) u73 73),(R u62 (R u30 Z1516 30) 62),Z2693,Z4010⟩,⟨Z811,Z1845,(R u62 (R u57 Z3111 57) 62),(R Z4131 u63 63)⟩⟩,⟨⟨Z164,(R Z1128 u94 94),Z2170,Z3663⟩,⟨Z465,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2380 u126 126),Z3946⟩,⟨(R Z703 u94 94),Z1588,(R u62 Z2767 62),(R Z4033 u63 63)⟩,⟨(R u50 Z877 50),(R u101 Z1889 101),(R u128 Z3300 128),(R Z4166 u63 63)⟩⟩,⟨⟨(R u7 Z315 7),(R u71 Z1172 71),Z2256,Z3757⟩,⟨Z515,Z1435,Z2435,Z3969⟩,⟨(R u71 Z745 71),(R Z1653 u94 94),(R Z2830 u63 63),Z4069⟩,⟨(R u27 Z922 27),(R u101 Z1936 101),Z3324,(R u27 Z922 27)⟩⟩,⟨⟨(R u7 Z341 7),Z1202,Z2273,Z3901⟩,⟨Z588,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3989⟩,⟨Z780,Z1773,(R u128 Z2887 128),Z4107⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z2022,Z3417,(R (R (R Z996 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1075 u69 69),Z2122,Z3604⟩,⟨Z444,Z1232,(R u62 Z2346 62),Z3931⟩,⟨(R u30 Z671 30),(R u62 (R u30 Z1520 30) 62),(R u37 Z2714 37),(R Z4016 u63 63)⟩,⟨(R u65 Z840 65),Z1863,(R u62 Z3166 62),Z4137⟩⟩,⟨⟨Z187,(R u7 Z1137 7),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3670⟩,⟨Z485,(R (R Z1338 u89 89) u122 122),Z2386,Z3953⟩,⟨(R u7 Z710 7),(R Z1600 u91 91),(R u62 Z2773 62),Z4054⟩,⟨(R u50 Z882 50),(R u101 Z1896 101),(R u128 Z3310 128),(R u50 Z882 50)⟩⟩,⟨⟨(R u71 Z320 71),Z1183,Z2260,Z3823⟩,⟨Z546,Z1439,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3973⟩,⟨Z764,Z1712,Z2839,Z4074⟩,⟨Z940,(R u101 Z1940 101),Z3351,Z940⟩⟩,⟨⟨(R u71 Z361 71),Z1210,(R u37 Z2278 37),Z3907⟩,⟨Z594,(R (R Z1499 u89 89) u125 125),Z2594,Z3995⟩,⟨Z788,Z1799,(R u128 Z2899 128),(R Z4113 u63 63)⟩,⟨Z1018,Z2031,Z3430,Z1018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z1023,Z2055,Z3495⟩,⟨(R u71 Z370 71),Z1219,(R u101 Z2317 101),Z3916⟩,⟨Z599,(R u62 (R u30 Z1509 30) 62),(R Z2645 u123 123),Z4002⟩,⟨Z798,Z1822,(R u57 Z2928 57),Z4119⟩⟩,⟨⟨Z155,Z1106,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3632⟩,⟨Z453,(R u57 (R u27 Z1248 27) 57),Z2366,(R Z3938 u63 63)⟩,⟨Z687,(R u27 Z1559 27),(R u50 Z2754 50),Z4024⟩,⟨Z864,Z1869,(R u128 Z3247 128),Z4149⟩⟩,⟨⟨Z293,(R u7 Z1148 7),(R (R Z2220 u105 105) u123 123),Z3696⟩,⟨Z494,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2409,Z3960⟩,⟨(R u7 Z723 7),(R u30 Z1609 30),(R Z2803 u126 126),Z4060⟩,⟨Z892,(R u37 Z1907 37),Z3317,Z892⟩⟩,⟨⟨(R u71 Z330 71),Z1193,Z2265,Z3868⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z1444 u91 91),(R u128 Z2480 128),Z3980⟩,⟨Z771,(R u50 Z1732 50),Z2863,Z4089⟩,⟨Z970,(R u37 (R u7 Z1973 7) 37),Z3384,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1050,(R u57 Z2067 57),Z3545⟩,⟨(R u1 Z395 1),Z1223,(R u62 Z2332 62),Z3922⟩,⟨Z629,(R u62 (R u30 Z1513 30) 62),Z2683,Z4007⟩,⟨Z803,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u128 Z3097 128),Z4125⟩⟩,⟨⟨Z161,(R Z1124 u94 94),(R (R Z2166 u105 105) u122 122),Z3645⟩,⟨Z459,(R u57 Z1254 57),(R Z2376 u126 126),Z3942⟩,⟨(R Z699 u94 94),Z1581,(R u62 (R u50 Z2764 50) 62),Z4029⟩,⟨(R u50 Z871 50),(R u37 Z1879 37),(R u128 Z3297 128),(R Z4161 u63 63)⟩⟩,⟨⟨(R u7 Z305 7),(R u71 Z1167 71),Z2252,Z3753⟩,⟨(R u27 Z505 27),Z1432,Z2421,Z3965⟩,⟨(R u71 Z739 71),(R u128 Z1641 128),Z2807,Z4065⟩,⟨Z917,(R u101 Z1932 101),Z3321,Z917⟩⟩,⟨⟨Z334,Z1199,Z2269,Z3898⟩,⟨Z575,(R Z1473 u157 157),(R u121 (R u113 Z2532 113) 121),Z3985⟩,⟨Z777,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4101 u63 63)⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 (R u71 Z1999 71) 101),Z3390,(R (R (R Z992 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1060,(R u57 Z2080 57),Z3601⟩,⟨Z440,Z1227,Z2342,Z3926⟩,⟨Z652,(R u30 Z1517 30),(R Z2694 u114 114),Z4012⟩,⟨(R u1 Z814 1),Z1848,(R u62 (R u57 Z3112 57) 62),Z4133⟩⟩,⟨⟨Z184,Z1129,Z2181,Z3665⟩,⟨Z478,(R (R Z1335 u89 89) u94 94),(R Z2381 u126 126),Z3948⟩,⟨(R Z704 u94 94),Z1589,(R u62 Z2768 62),Z4050⟩,⟨Z878,(R u101 Z1891 101),(R u128 Z3307 128),Z878⟩⟩,⟨⟨(R u7 Z316 7),(R u71 Z1174 71),Z2257,Z3820⟩,⟨Z526,Z1436,Z2437,Z3970⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1666 1) 37),(R Z2832 u63 63),Z4070⟩,⟨(R u27 Z926 27),(R u101 Z1937 101),Z3325,(R u27 Z926 27)⟩⟩,⟨⟨(R u7 Z342 7),Z1203,Z2274,Z3902⟩,⟨Z589,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3990⟩,⟨Z782,Z1787,(R u128 Z2893 128),Z4109⟩,⟨Z1004,Z2025,Z3424,Z1004⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1076,Z2126,Z3608⟩,⟨Z447,Z1233,(R u62 Z2348 62),Z3932⟩,⟨Z679,(R u30 Z1521 30),(R (R Z2722 u49 49) u181 181),Z4018⟩,⟨(R u65 Z843 65),Z1865,(R u62 (R u30 Z3167 30) 62),(R Z4139 u63 63)⟩⟩,⟨⟨(R Z190 u66 66),(R u7 Z1139 7),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3689⟩,⟨(R (R Z488 u66 66) u73 73),(R (R (R Z1339 u89 89) u94 94) u122 122),Z2389,Z3955⟩,⟨(R u7 Z713 7),(R Z1604 u91 91),Z2783,Z4055⟩,⟨(R u50 Z883 50),(R u101 Z1901 101),(R u128 (R Z3311 u126 126) 128),(R u50 Z883 50)⟩⟩,⟨⟨(R u71 Z321 71),Z1186,Z2261,Z3824⟩,⟨Z547,Z1440,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3975⟩,⟨Z765,(R u50 Z1724 50),Z2841,Z4075⟩,⟨Z944,(R u101 Z1941 101),Z3352,Z944⟩⟩,⟨⟨(R u71 Z362 71),Z1212,(R u37 Z2287 37),Z3908⟩,⟨Z595,(R u30 Z1501 30),Z2613,Z3996⟩,⟨Z790,(R Z1814 u97 97),(R u128 Z2903 128),Z4114⟩,⟨Z1019,Z2033,Z3443,Z1019⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2189392 ok2189392)
