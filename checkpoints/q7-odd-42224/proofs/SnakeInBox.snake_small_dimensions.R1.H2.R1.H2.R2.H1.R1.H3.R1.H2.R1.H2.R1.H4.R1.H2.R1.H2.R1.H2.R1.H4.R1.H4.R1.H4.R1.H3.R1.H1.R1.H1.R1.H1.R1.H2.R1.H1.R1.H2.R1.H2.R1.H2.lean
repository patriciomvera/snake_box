import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2486094 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14228185172) (lf 155653) (lf 155653)) (lf 303109) (lf 1794243) (lf 15638241481)) (node (node (lf 1433745) (lf 12482895930) (lf 1433745) (lf 1433745)) (lf 16040583343) (lf 8043744303020015894674) (lf 8855513644349823500462)) (node (node (lf 1237015) (lf 15034081376) (lf 1237015) (lf 1237015)) (lf 139100906021021) (lf 53332555816989) (lf 141304224653501)) (node (lf 6375858207) (lf 46734143692805) (lf 15772459235) (lf 3326223))) (node (node (node (lf 1409359877) (lf 10201194520) (lf 1409359877) (lf 1409359877)) (lf 8486322024707295297670) (lf 14027432077) (lf 15772442795)) (node (node (lf 5436088337) (lf 116561118134336) (lf 5436088337) (lf 5436088337)) (lf 132504104607889) (lf 1761367) (lf 8892402629997261095088)) (node (node (lf 144128933447761928) (lf 126458065109076) (lf 144128933447761928) (lf 144128933447761928)) (lf 106115691405487) (lf 1826911) (lf 1153061708850118878)) (node (lf 18143888220177) (lf 7822338331541218279556) (lf 130307766132933) (lf 3277119))) (node (node (node (lf 7231862348606289805445) (lf 109961632350236) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 129205167055019) (lf 62128917192777) (lf 7315693645)) (node (node (lf 5570207763) (lf 14362001475) (lf 5570207763) (lf 5570207763)) (lf 3355738132) (lf 119311441764553) (lf 1728691)) (node (node (lf 120407060603027) (lf 138553498501216) (lf 120407060603027) (lf 120407060603027)) (lf 9371806279240076607646) (lf 140202833862815) (lf 141304224751841)) (node (lf 123708011454623) (lf 57729796874309) (lf 9076870068535266394310) (lf 3293521))) (node (node (node (lf 7379382255801213173892) (lf 13423263816) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1433647) (lf 8265082710607389065360) (lf 69826572574823)) (node (node (lf 46731190542357) (lf 13422420040) (lf 46731190542357) (lf 46731190542357)) (lf 279255615845777434) (lf 136903761928345) (lf 1153058410315186392)) (node (node (lf 86322065875085) (lf 139654889193596) (lf 86322065875085) (lf 86322065875085)) (lf 17248559265) (lf 141302345490649) (lf 3260675)) (node (lf 2886000675) (lf 8560262142083443769480) (lf 66528037642313) (lf 3285391)))) (node (node (node (node (lf 1161964990027153412) (lf 15436144742) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 15369281669) (lf 1679437) (lf 16712016073)) (node (node (lf 1433759) (lf 123157785346106) (lf 1433759) (lf 1433759)) (lf 7583703087) (lf 50583239802948) (lf 62129856946225)) (node (node (lf 1252047977422446610) (lf 15436734566) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 138551351550108) (lf 53332555767885) (lf 16980476092)) (node (lf 14966595743) (lf 97926681079912863791333380) (lf 15772442787) (lf 3326231))) (node (node (node (lf 2483200005) (lf 123155503644696) (lf 2483200005) (lf 2483200005)) (lf 1908903) (lf 1695823) (lf 68727060930667)) (node (node (lf 10805715085) (lf 126456722931776) (lf 10805715085) (lf 10805715085)) (lf 417827) (lf 51682885550102) (lf 1007715)) (node (node (lf 17593863929864) (lf 139652204838996) (lf 17593863929864) (lf 17593863929864)) (lf 140200686117039) (lf 69825498701911) (lf 1148553160883421374)) (node (lf 53328528777233) (lf 56630687899719) (lf 1044961022799544484) (lf 3342661))) (node (node (node (lf 1630343) (lf 117658213859356) (lf 1630343) (lf 1630343)) (lf 128655344124075) (lf 101553310987325458780586000) (lf 139104127639781)) (node (node (lf 10403094675) (lf 15301640259) (lf 10403094675) (lf 10403094675)) (lf 9076653868811560468630) (lf 136904298930391) (lf 16712130775)) (node (node (lf 837756402579759250) (lf 136354743648356) (lf 837756402579759250) (lf 837756402579759250)) (lf 4362584112) (lf 9371954918371161129118) (lf 141304224555201)) (node (lf 106113677893777) (lf 468414498119122952) (lf 9076870068535266164902) (lf 3178845))) (node (node (node (lf 86321394720901) (lf 14362787926) (lf 86321394720901) (lf 86321394720901)) (lf 7449485359) (lf 5839167571) (lf 69826438291503)) (node (node (lf 5704491029) (lf 123158724870216) (lf 5704491029) (lf 5704491029)) (lf 549471593488007194) (lf 6376104027) (lf 8389615675)) (node (lf 846764701413228692) (lf 565315) (lf 1013431976446263456) (lf 3178761)) (node (lf 11476967587) (lf 745551) (lf 15638257893) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 17046757502) (lf 1597573) (lf 1597573)) (lf 11745419427) (lf 5436448781) (lf 7315742763)) (node (node (lf 1187857) (lf 136351925076026) (lf 1187857) (lf 1187857)) (lf 7583703057) (lf 119311307530437) (lf 508967238012370992)) (node (node (lf 118209782145171) (lf 16644694136) (lf 118209782145171) (lf 118209782145171)) (lf 69823350956091) (lf 53332555702301) (lf 69826438225983)) (node (lf 12819095703) (lf 112713432342661) (lf 57731139018789) (lf 3178785))) (node (node (node (lf 11074084997) (lf 136349643374616) (lf 11074084997) (lf 11074084997)) (lf 1044931881714614408) (lf 909391) (lf 8389501035)) (node (node (lf 11879587985) (lf 139650862661696) (lf 11879587985) (lf 11879587985)) (lf 12282388627) (lf 122609976533143) (lf 811059)) (node (node (lf 14563942553) (lf 131955757547606) (lf 14563942553) (lf 14563942553)) (lf 140200551866551) (lf 69825364418591) (lf 141304359002305)) (node (lf 53330676293657) (lf 127008023060679) (lf 495453140528414790) (lf 3162443))) (node (node (node (lf 1188963496839159812) (lf 131951865233436) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 7315218469) (lf 114912724066449) (lf 139104127590605)) (node (node (lf 12013756563) (lf 16107044931) (lf 12013756563) (lf 12013756563)) (lf 1499289) (lf 136903762043033) (lf 17114783927)) (node (node (lf 18143888236565) (lf 136354877866086) (lf 18143888236565) (lf 18143888236565)) (lf 4362469408) (lf 53332690051105) (lf 9482770506747171569856)) (node (lf 123708011454617) (lf 119310502125765) (lf 66527500755045) (lf 3342685))) (node (node (node (lf 253969) (lf 16107618416) (lf 253969) (lf 253969)) (lf 7449468967) (lf 5839151123) (lf 140203907735787)) (node (node (lf 117108257235091) (lf 136352864600136) (lf 117108257235091) (lf 117108257235091)) (lf 105015911211163) (lf 6376087635) (lf 8255266875)) (node (lf 1302559) (lf 1614019) (lf 1153045214162190496) (lf 3326217)) (node (lf 12013854883) (lf 876635) (lf 136904835915977) (lf 1491079)))) (node (node (node (node (lf 1597587) (lf 105563317338136) (lf 1597587) (lf 1597587)) (lf 15503581351) (lf 6241755149) (lf 15906726115)) (node (node (lf 2214731785) (lf 13087801408) (lf 2214731785) (lf 2214731785)) (lf 132504104607919) (lf 118761551708308) (lf 132507057660081)) (node (node (lf 18143619768341) (lf 17047347326) (lf 18143619768341) (lf 18143619768341)) (lf 69823216705567) (lf 68725718491165) (lf 69826371108926)) (node (lf 18144022470681) (lf 125908377247941) (lf 468429893160960036) (lf 3195179))) (node (node (node (lf 13221601413) (lf 102265050841116) (lf 13221601413) (lf 13221601413)) (lf 7181131819) (lf 1958095) (lf 8389533805)) (node (node (lf 1204243) (lf 1695811) (lf 1204243) (lf 1204243)) (lf 3422855189) (lf 9076770979996205891734) (lf 2023635)) (node (node (lf 10404369013426501148690) (lf 125359358771296) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 140200551833759) (lf 123710025195735) (lf 141304358904033)) (node (lf 88521357631641) (lf 1646665) (lf 495452590436827174) (lf 3342667))) (node (node (node (lf 110511187370117) (lf 12483739706) (lf 110511187370117) (lf 110511187370117)) (lf 59376849469476) (lf 123709085524113) (lf 1135039063399366860)) (node (node (lf 1677893651) (lf 16912449603) (lf 1677893651) (lf 1677893651)) (lf 2040001) (lf 136903762026697) (lf 2039929)) (node (node (lf 414348759850500108) (lf 138554572243056) (lf 414348759850500108) (lf 414348759850500108)) (lf 17248559295) (lf 53332622934048) (lf 3187075)) (node (lf 1335331) (lf 8560262142083443769540) (lf 66527500755017) (lf 3318163))) (node (node (node (lf 647215) (lf 105565599039546) (lf 647215) (lf 647215)) (lf 11745452199) (lf 14295916691) (lf 140203907735727)) (node (node (lf 117108257235077) (lf 14228774996) (lf 117108257235077) (lf 117108257235077)) (lf 846779546229620890) (lf 14698569883) (lf 8389607532)) (node (lf 4228112411) (lf 1613893) (lf 6778806307) (lf 3211535)) (node (lf 1351717) (lf 1794253) (lf 132506789388489) (lf 1597575))))) (node (node (node (node (node (lf 286725) (lf 14362402902) (lf 286725) (lf 286725)) (lf 827429) (lf 1925315) (lf 136905372803273)) (node (node (lf 1695889) (lf 13893058618) (lf 1695889) (lf 1695889)) (lf 8781505959783715651750) (lf 1744981) (lf 9372026984762365821102)) (node (node (lf 47830433718291) (lf 15301640271) (lf 47830433718291) (lf 47830433718291)) (lf 139101174472861) (lf 68725718605909) (lf 17181941996)) (node (lf 10805829787) (lf 55530236715013) (lf 15369789603) (lf 3178773))) (node (node (node (lf 2483101701) (lf 13892780056) (lf 2483101701) (lf 2483101701)) (lf 1368229) (lf 15906480325) (lf 1071986469458690218)) (node (node (lf 5436219409) (lf 117660629778496) (lf 5436219409) (lf 5436219409)) (lf 1080969475564880016) (lf 51682885648454) (lf 9445818464107209818288)) (node (node (lf 17593863946260) (lf 131955623329876) (lf 17593863946260) (lf 17593863946260)) (lf 106115691405471) (lf 53332690034775) (lf 1153061708850118846)) (node (lf 35736342732825) (lf 8412634141899923931268) (lf 130307497435301) (lf 3350935))) (node (node (node (lf 1122439) (lf 10469629980) (lf 1122439) (lf 1122439)) (lf 129205167022243) (lf 53331750363153) (lf 8389501005)) (node (node (lf 3422740499) (lf 14362894422) (lf 3422740499) (lf 3422740499)) (lf 294932) (lf 136903762043093) (lf 135255098540210)) (node (node (lf 120409073885339) (lf 139653010145376) (lf 120409073885339) (lf 120409073885339)) (lf 1581121) (lf 140202699612375) (lf 141304224751809)) (node (lf 88521223381137) (lf 44535120437257) (lf 9076870068535266394278) (lf 3342673))) (node (node (node (lf 1155085) (lf 1491023) (lf 1155085) (lf 1155085)) (lf 3288719403) (lf 8855378520966094717072) (lf 62129856897071)) (node (node (lf 1677893637) (lf 13893173320) (lf 1677893637) (lf 1677893637)) (lf 549473243359494186) (lf 9150562459341049888920) (lf 8523849851)) (node (lf 103914386186389) (lf 141300197630113) (lf 123710025179297) (lf 3285391)) (node (lf 3422871587) (lf 8560262142083443753096) (lf 132506789404901) (lf 3309935)))) (node (node (node (node (lf 1106053) (lf 16107233392) (lf 1106053) (lf 1106053)) (lf 125355399856260) (lf 5436448837) (lf 1925227)) (node (node (lf 1695903) (lf 125356808634426) (lf 1695903) (lf 1695903)) (lf 62126769446959) (lf 50583239802900) (lf 508967238281003088)) (node (node (lf 118207768879251) (lf 16107044943) (lf 118207768879251) (lf 118207768879251)) (lf 1564735) (lf 68725987057749) (lf 140754468831420)) (node (lf 10671579287) (lf 97926681115943859833552900) (lf 8634112179769926238370) (lf 3195163))) (node (node (node (lf 4630683653) (lf 125354526933016) (lf 4630683653) (lf 4630683653)) (lf 1351817) (lf 663631) (lf 7584194667)) (node (node (lf 11879456909) (lf 131954281152576) (lf 11879456909) (lf 11879456909)) (lf 417811) (lf 119311441649815) (lf 1007699)) (node (node (lf 88520954912905) (lf 123159664394326) (lf 88520954912905) (lf 88520954912905)) (lf 140200686117023) (lf 53332690001951) (lf 141304359002361)) (node (lf 53330676293661) (lf 12027664488512367419458) (lf 1062975421309026468) (lf 3211591))) (node (node (node (lf 1122313) (lf 123155772080156) (lf 1122313) (lf 1122313)) (lf 3288686629) (lf 101553901283135817486237712) (lf 139104396091621)) (node (node (lf 12013707411) (lf 15302418532) (lf 12013707411) (lf 12013707411)) (lf 1581239) (lf 123709622509721) (lf 16712130743)) (node (node (lf 981871590655615122) (lf 138553766936676) (lf 981871590655615122) (lf 981871590655615122)) (lf 4362584096) (lf 9371954918370892693662) (lf 141303956250849)) (node (lf 123705863938193) (lf 468418346611163144) (lf 9076870067985174806694) (lf 3195229))) (node (node (node (lf 112710479126669) (lf 15033876576) (lf 112710479126669) (lf 112710479126669)) (lf 4228243499) (lf 6107603027) (lf 110620845065368920025317422)) (node (node (lf 5704425477) (lf 125357748158536) (lf 5704425477) (lf 5704425477)) (lf 105016045559963) (lf 6241869907) (lf 8523833451)) (node (lf 846764701413228684) (lf 581699) (lf 1153045214564909216) (lf 3211529)) (node (lf 12013838499) (lf 876623) (lf 136905372803303) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 85772107743256) (lf 1204359) (lf 1204359)) (lf 12282290339) (lf 6241755205) (lf 7449960547)) (node (node (lf 2214731789) (lf 138550948364346) (lf 2214731789) (lf 2214731789)) (lf 62126769446929) (lf 117112149942421) (lf 508966138500743216)) (node (node (lf 6715326495144419672198) (lf 16912449615) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 69823350956079) (lf 68725987057693) (lf 69827176546398)) (node (lf 14966579351) (lf 125908377215173) (lf 59930162274341) (lf 3211559))) (node (node (node (lf 13221568645) (lf 138548666662936) (lf 13221568645) (lf 13221568645)) (lf 1400875) (lf 1712335) (lf 68727060930661)) (node (node (lf 14027071633) (lf 13422362691) (lf 14027071633) (lf 14027071633)) (lf 12550824099) (lf 9076798002144061571270) (lf 679987)) (node (node (lf 7969714099905612644488) (lf 136353804124246) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 140200551866543) (lf 105784551419033653416149022) (lf 141304358969585)) (node (lf 53330676293649) (lf 7896134315035445444742) (lf 495453140528414758) (lf 3195211))) (node (node (node (lf 1188989885118226436) (lf 136349911810076) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 3288637453) (lf 132506252353741) (lf 1135039063399416036)) (node (node (lf 14161240211) (lf 16107724912) (lf 14161240211) (lf 14161240211)) (lf 2039991) (lf 123709622493385) (lf 16577781975)) (node (node (lf 18143888187405) (lf 138553901154406) (lf 18143888187405) (lf 18143888187405)) (lf 12953575613) (lf 53332689952801) (lf 9482770504547611443392)) (node (lf 123708011454609) (lf 110514274869385) (lf 57731273498697) (lf 3211615))) (node (node (node (lf 385041) (lf 16644489336) (lf 385041) (lf 385041)) (lf 7449600047) (lf 102157552558725185994768402) (lf 132507192090799)) (node (node (lf 117108525670547) (lf 138551887888456) (lf 117108525670547) (lf 117108525670547)) (lf 855787295844221098) (lf 8255168603) (lf 8255135803)) (node (lf 2214846491) (lf 1630403) (lf 1859683) (lf 3178765)) (node (lf 15235080355) (lf 12175328519692063703106) (lf 16712016103) (lf 12483354682)))) (node (node (node (node (lf 1597603) (lf 10201096216) (lf 1597603) (lf 1597603)) (lf 15503646887) (lf 7315496973) (lf 15906726059)) (node (node (lf 3288473609) (lf 109964048269376) (lf 3288473609) (lf 3288473609)) (lf 12953460881) (lf 972894631594852500) (lf 141303419314353)) (node (node (lf 13745439023113) (lf 117661971955796) (lf 13745439023113) (lf 13745439023113)) (lf 11732417495893935505438) (lf 105180088500219139439820828) (lf 141304358953183)) (node (lf 35736342749213) (lf 117111747289221) (lf 486444291670442020) (lf 3326251))) (node (node (node (lf 11074183301) (lf 105563585773596) (lf 11074183301) (lf 11074183301)) (lf 10994736881380318601250) (lf 1712209) (lf 7584194637)) (node (node (lf 1543675923) (lf 1597519) (lf 1543675923) (lf 1543675923)) (lf 409636) (lf 9076798002144061472918) (lf 2023603)) (node (node (lf 102815008792731) (lf 126458870415456) (lf 102815008792731) (lf 102815008792731)) (lf 7084410014100092207262) (lf 140202833862875) (lf 141304358904001)) (node (lf 106113677910173) (lf 44535120453701) (lf 131407277777095) (lf 3178833))) (node (node (node (lf 13490004101) (lf 12886392896) (lf 13490004101) (lf 13490004101)) (lf 486415150853947404) (lf 132505178546321) (lf 1957999)) (node (node (lf 1946329107) (lf 16913031292) (lf 1946329107) (lf 1946329107)) (lf 2039961) (lf 119311307448473) (lf 17249018103)) (node (node (lf 414348759850450956) (lf 139654083887216) (lf 414348759850450956) (lf 414348759850450956)) (lf 141300197744801) (lf 53332622835744) (lf 3195139)) (node (lf 2617548835) (lf 7969930299079227113608) (lf 66528037642341) (lf 3342687))) (node (node (node (lf 1216014783430770704) (lf 12482797626) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 12819226795) (lf 14698602707) (lf 140203773485287)) (node (node (lf 117108525670533) (lf 14362001487) (lf 117108525670533) (lf 117108525670533)) (lf 855786745484361882) (lf 122060489244826) (lf 8389607516)) (node (lf 6375596059) (lf 55530505183301) (lf 7181492323) (lf 3244303)) (node (lf 303139) (lf 1925325) (lf 16175145189) (lf 13422878792))))) (node (node (node (node (node (lf 548869) (lf 15033491552) (lf 548869) (lf 548869)) (lf 6778298373) (lf 1925339) (lf 16712081641)) (node (node (lf 1302663) (lf 116560715481146) (lf 1302663) (lf 1302663)) (lf 1450033) (lf 46734814781461) (lf 9372022478413690945710)) (node (node (lf 47830836387863) (lf 15302516836) (lf 47830836387863) (lf 47830836387863)) (lf 105565801365660) (lf 51133398294557) (lf 140754468831420)) (node (lf 10805829783) (lf 55531042021381) (lf 15772475619) (lf 3211543))) (node (node (node (lf 4630585349) (lf 116558433779736) (lf 4630585349) (lf 4630585349)) (lf 1450151) (lf 13758931085) (lf 1941613)) (node (node (lf 2951695242168969035784) (lf 123158187999296) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1466419) (lf 51682885648406) (lf 9445818464106941382832)) (node (node (lf 13745371906056) (lf 136353669906516) (lf 13745371906056) (lf 13745371906056)) (lf 140200686117051) (lf 69825498701915) (lf 1153061708849987774)) (node (lf 53328528777241) (lf 8412670172895966150788) (lf 1062977070778040516) (lf 3178821))) (node (node (node (lf 1237127) (lf 13892812828) (lf 1237127) (lf 1237127)) (lf 102266259726498) (lf 62127843385361) (lf 132507057873125)) (node (node (lf 5570224147) (lf 15033172035) (lf 5570224147) (lf 5570224147)) (lf 12819292339) (lf 119311441764505) (lf 17114800375)) (node (node (lf 120409073901723) (lf 126459138850916) (lf 120409073901723) (lf 120409073901723)) (lf 35738356162593) (lf 140202699579551) (lf 141304224686305)) (node (lf 106113677893785) (lf 468418346611163204) (lf 8781695141208057757862) (lf 3227987))) (node (node (node (lf 1946296333) (lf 1695926) (lf 1946296333) (lf 1946296333)) (lf 3288719399) (lf 8855446076609906966672) (lf 69826572574767)) (node (node (lf 5704458261) (lf 116561655005256) (lf 5704458261) (lf 5704458261)) (lf 549473243359494170) (lf 9150593986187843141784) (lf 8389615723)) (node (lf 103914654638229) (lf 9445602264933595480224) (lf 141302345441441) (lf 3326211)) (node (lf 3422904355) (lf 647245) (lf 136904835916005) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 16644104312) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 6241787981) (lf 7449976939)) (node (node (lf 1695919) (lf 126456320278586) (lf 1695919) (lf 1695919)) (lf 4362477585) (lf 46734747664404) (lf 508967238281003056)) (node (node (lf 118208171548823) (lf 16107823216) (lf 118208171548823) (lf 118208171548823)) (lf 35738356244527) (lf 53332555767837) (lf 2089087)) (node (lf 12819095707) (lf 117111747322053) (lf 1876069) (lf 3244315))) (node (node (node (lf 4630814725) (lf 126454038577176) (lf 4630814725) (lf 4630814725)) (lf 1450121) (lf 647239) (lf 68726792478821)) (node (node (lf 14026940557) (lf 136352327729216) (lf 14026940557) (lf 14026940557)) (lf 12550856883) (lf 122609976631495) (lf 1007667)) (node (node (lf 10805780629) (lf 125358687682646) (lf 10805780629) (lf 10805780629)) (lf 105015911309487) (lf 69825498701855) (lf 141304359002353)) (node (lf 35736342700049) (lf 12027736546106405347394) (lf 1062977070777794724) (lf 3227975))) (node (node (node (lf 40133852209157) (lf 125354795368476) (lf 40133852209157) (lf 40133852209157)) (lf 7315267627) (lf 101553901350691461298487312) (lf 132507057823949)) (node (node (lf 10403111059) (lf 15435874371) (lf 10403111059) (lf 10403111059)) (lf 12953510041) (lf 136903762043081) (lf 17114783975)) (node (node (lf 981886983952621714) (lf 139653278580836) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738289045536) (lf 9371950412022486253726) (lf 141303419248833)) (node (lf 123708011454621) (lf 468418346611146760) (lf 1908841) (lf 3244381))) (node (node (node (lf 112710479093893) (lf 15302312036) (lf 112710479093893) (lf 112710479093893)) (lf 7449468971) (lf 5704933395) (lf 110621361578709332567638062)) (node (node (lf 83418980732527781374738436) (lf 126457259802696) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103916399648923) (lf 8255152219) (lf 8523833435)) (node (lf 846763051944411276) (lf 680003) (lf 1153045214564843680) (lf 3227913)) (node (lf 15235063971) (lf 745539) (lf 132506789404873) (lf 10201653272)))) (node (node (node (node (lf 1335431) (lf 12215058456) (lf 1335431) (lf 1335431)) (lf 15503515811) (lf 7315497029) (lf 8255299691)) (node (node (lf 3288473613) (lf 139650460008506) (lf 3288473613) (lf 3288473613)) (lf 12953460911) (lf 119311307415701) (lf 132507192107217)) (node (node (lf 7895918115861830975622) (lf 16913129596) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 69823350956063) (lf 68725718556749) (lf 69827176546366)) (node (lf 14966841503) (lf 117111478853765) (lf 486445941139456068) (lf 3227943))) (node (node (node (lf 10000375941) (lf 139648178307096) (lf 10000375941) (lf 10000375941)) (lf 3154468899) (lf 1695943) (lf 7584194661)) (node (node (lf 14027202705) (lf 13423370312) (lf 14027202705) (lf 14027202705)) (lf 12550824083) (lf 8191327264458147414166) (lf 67076786634802)) (node (node (lf 1269787) (lf 138552827412566) (lf 1269787) (lf 1269787)) (lf 140200551866527) (lf 105785658228184424664121374) (lf 141304358969569)) (node (lf 87045020344130017658339344) (lf 8486430125394151096454) (lf 468430992672604198) (lf 3244363))) (node (node (node (lf 110510650499205) (lf 138548935098396) (lf 110510650499205) (lf 110510650499205)) (lf 7315267621) (lf 132505178579089) (lf 1080994218402152652)) (node (node (lf 7748434236364146507923) (lf 16643981379) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16711606425) (lf 136904298930389) (lf 16577781943)) (node (node (lf 51129505521685) (lf 139653412798566) (lf 51129505521685) (lf 51129505521685)) (lf 106115691421857) (lf 53332555735073) (lf 9482761497348356702400)) (node (lf 7084274890716363292816) (lf 128107668906183) (lf 66528037642343) (lf 3244383))) (node (node (node (lf 647185) (lf 16912924796) (lf 647185) (lf 647185)) (lf 12819243183) (lf 14430150867) (lf 140203907735783)) (node (node (lf 86321931657349) (lf 139651399532616) (lf 86321931657349) (lf 86321931657349)) (lf 855787295844221082) (lf 14967070931) (lf 2072701)) (node (lf 4228128799) (lf 1728707) (lf 6913040483) (lf 3244301)) (node (lf 15235113123) (lf 1695949) (lf 15638257865) (lf 12886007872)))) (node (node (node (node (lf 873787397950718084) (lf 13087473688) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875298467) (lf 14027432133) (lf 16040943843)) (node (node (lf 5435957257) (lf 12885549120) (lf 5435957257) (lf 5435957257)) (lf 16174817457) (lf 117112082825364) (lf 9445818464107210014928)) (node (node (lf 18143619768329) (lf 123159530176596) (lf 18143619768329) (lf 18143619768329)) (lf 11732696719070832476190) (lf 105181121531399715726917660) (lf 141304358887647)) (node (lf 35736342749209) (lf 125907840311429) (lf 486445941139210276) (lf 3211583))) (node (node (node (lf 13221666949) (lf 10469531676) (lf 13221666949) (lf 13221666949)) (lf 102816082649251) (lf 62127843418185) (lf 68726792429645)) (node (node (lf 1812111379) (lf 14227767363) (lf 1812111379) (lf 1812111379)) (lf 409620) (lf 9076798001593970114710) (lf 1859795)) (node (node (lf 120407194837147) (lf 131956428636256) (lf 120407194837147) (lf 120407194837147)) (lf 9371810785588751483038) (lf 123710025195679) (lf 141304358772929)) (node (lf 123705863954589) (lf 40136939708425) (lf 131407143526599) (lf 3211601))) (node (node (node (lf 13490069641) (lf 1491011) (lf 13490069641) (lf 13490069641)) (lf 59376849469452) (lf 132506252353681) (lf 62129856929895)) (node (node (lf 5704425491) (lf 17046683715) (lf 5704425491) (lf 5704425491)) (lf 136352328237208) (lf 136904298930377) (lf 17249018089)) (node (node (lf 88521223397525) (lf 138555109113976) (lf 88521223397525) (lf 88521223397525)) (lf 12953559201) (lf 53332488618016) (lf 3227907)) (node (lf 2885984291) (lf 8560226109437932765320) (lf 62129454227529) (lf 3211631))) (node (node (node (lf 1187975) (lf 13087752250) (lf 1187975) (lf 1187975)) (lf 16040452267) (lf 14430134419) (lf 140203773485231)) (node (node (lf 702645114753925252) (lf 14362992726) (lf 702645114753925252) (lf 702645114753925252)) (lf 106115557187741) (lf 53332555817045) (lf 68727664902236)) (node (lf 4228112407) (lf 42336097181701) (lf 6913024035) (lf 3260687)) (node (lf 6778298403) (lf 1794255) (lf 136904835899593) (lf 1105999))))) (node (node (node (node (node (lf 548899) (lf 15301927012) (lf 548899) (lf 548899)) (lf 15369281699) (lf 1053962173398220994) (lf 16175145161)) (node (node (lf 1433735) (lf 117660227125306) (lf 1433735) (lf 1433735)) (lf 4362477615) (lf 51132995510293) (lf 1974385)) (node (node (lf 1252017190694215698) (lf 15435874383) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 138551351550138) (lf 68725718605853) (lf 17181941948)) (node (lf 12819112095) (lf 97926090784102505085681668) (lf 15504007331) (lf 3277079))) (node (node (node (lf 2483134469) (lf 117657945423896) (lf 2483134469) (lf 2483134469)) (lf 1368201) (lf 15906480269) (lf 62129722712165)) (node (node (lf 9731940489) (lf 125357211287616) (lf 9731940489) (lf 9731940489)) (lf 483379) (lf 47834259308566) (lf 9445818463007429755056)) (node (node (lf 17593863946248) (lf 138552693194836) (lf 17593863946248) (lf 17593863946248)) (lf 140200686117047) (lf 53332690034719) (lf 1153061708313116862)) (node (lf 35736342732817) (lf 1630279) (lf 1062977070778040484) (lf 3227973))) (node (node (node (lf 1368199) (lf 116558702215196) (lf 1368199) (lf 1368199)) (lf 128654538793122) (lf 62128917192721) (lf 139104396091627)) (node (node (lf 10134659219) (lf 15033983072) (lf 10134659219) (lf 10134659219)) (lf 16577454263) (lf 123709622509769) (lf 16712130791)) (node (node (lf 120409073868947) (lf 131956697071716) (lf 120409073868947) (lf 120409073868947)) (lf 35738289045536) (lf 8265145767599913156766) (lf 141304224686273)) (node (lf 123705863938201) (lf 360328107062231048) (lf 9076843046387410583718) (lf 3293523))) (node (node (node (lf 9887797112474236461060) (lf 14228570196) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 4228259887) (lf 1728595) (lf 69826438324327)) (node (node (lf 1946329093) (lf 117661166649416) (lf 1946329093) (lf 1946329093)) (lf 549473243359428634) (lf 1794139) (lf 8389615707)) (node (lf 720662262378037388) (lf 1597507) (lf 1153045214564909264) (lf 3350935)) (node (lf 11208532131) (lf 630851) (lf 128108608659657) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 16912539772) (lf 1335429) (lf 1335429)) (lf 161631296610338) (lf 7315529805) (lf 7315742819)) (node (node (lf 927837191354318982) (lf 131953878499386) (lf 927837191354318982) (lf 927837191354318982)) (lf 7583834161) (lf 50583239688212) (lf 508967238280806448)) (node (node (lf 118209782161559) (lf 16643981391) (lf 118209782161559) (lf 118209782161559)) (lf 35738356244511) (lf 68725987057741) (lf 69827243663423)) (node (lf 14966579355) (lf 125907840344261) (lf 59930162520101) (lf 3277083))) (node (node (node (lf 10000343173) (lf 131951596797976) (lf 10000343173) (lf 10000343173)) (lf 1908913) (lf 778319) (lf 7315742821)) (node (node (lf 10805715081) (lf 138551351017536) (lf 10805715081) (lf 10805715081)) (lf 12282388643) (lf 118211661586583) (lf 811091)) (node (node (lf 10268876937) (lf 126458199326806) (lf 10268876937) (lf 10268876937)) (lf 105015911309471) (lf 69825364451415) (lf 141304359002337)) (node (lf 53328528744465) (lf 12027736550504854511682) (lf 1892455) (lf 3342663))) (node (node (node (lf 40133852274697) (lf 126454307012636) (lf 40133852274697) (lf 40133852274697)) (lf 2885984269) (lf 123709085556937) (lf 139104396091597)) (node (node (lf 14161207443) (lf 15436636262) (lf 14161207443) (lf 14161207443)) (lf 16711688375) (lf 119311441666201) (lf 17114783959)) (node (node (lf 1286173) (lf 131956831289446) (lf 1286173) (lf 1286173)) (lf 35738289045536) (lf 1843297) (lf 9482770506747171700928)) (node (lf 123705863905425) (lf 114912455614661) (lf 62129454243941) (lf 3277149))) (node (node (node (lf 112159850864772) (lf 15436529766) (lf 112159850864772) (lf 112159850864772)) (lf 4228243495) (lf 6107619411) (lf 132507192090855)) (node (node (lf 86321931657363) (lf 131954818023496) (lf 86321931657363) (lf 86321931657363)) (lf 105015911276699) (lf 6241869851) (lf 8523833403)) (node (lf 846764701413179532) (lf 811075) (lf 9445746397715736690848) (lf 3293449)) (node (lf 11476983971) (lf 876611) (lf 16175145191) (lf 10470088732)))) (node (node (node (node (lf 1335443) (lf 102264782405656) (lf 1335443) (lf 1335443)) (lf 12282355879) (lf 7315628109) (lf 16040960235)) (node (node (lf 5435957261) (lf 12885450816) (lf 5435957261) (lf 5435957261)) (lf 16174686383) (lf 118761551708356) (lf 141303419347177)) (node (node (lf 1253401) (lf 17046683727) (lf 1253401) (lf 1253401)) (lf 69823216705583) (lf 68725718556701) (lf 69827176415294)) (node (lf 1318945) (lf 125907571875973) (lf 486445941139456036) (lf 3309863))) (node (node (node (lf 11074117765) (lf 12215091228) (lf 11074117765) (lf 11074117765)) (lf 3959775267) (lf 1827023) (lf 68727060930637)) (node (node (lf 7674638256168252833928) (lf 647235) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 837769598262853778) (lf 9076798002144061571222) (lf 2023651)) (node (node (lf 10404368998033204142098) (lf 139652339056726) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 140200551833775) (lf 105785658223678075989245982) (lf 141304358969537)) (node (lf 87046200935750735069642768) (lf 8486466157489704943750) (lf 495453140528185382) (lf 3260747))) (node (node (node (lf 10268778629) (lf 139648446742556) (lf 10268778629) (lf 10268778629)) (lf 26391097933836) (lf 132506252353737) (lf 1135039063399416012)) (node (node (lf 1220629) (lf 16644595832) (lf 1220629) (lf 1220629)) (lf 1581209) (lf 123709622493337) (lf 16577650871)) (node (node (lf 144131132739452940) (lf 136355548954736) (lf 144131132739452940) (lf 144131132739452940)) (lf 12953575585) (lf 53332622934096) (lf 3162371)) (node (lf 8265006124671624741008) (lf 119311039013061) (lf 62129454243913) (lf 3277151))) (node (node (node (lf 647199) (lf 17047142526) (lf 647199) (lf 647199)) (lf 16040468655) (lf 14698586323) (lf 132507192058031)) (node (node (lf 117108525703317) (lf 14227767375) (lf 117108525703317) (lf 117108525703317)) (lf 855787295844155546) (lf 14967070875) (lf 68727664902236)) (node (lf 6375612447) (lf 1859779) (lf 7181475939) (lf 3162383)) (node (lf 8338730055520019054755) (lf 1679555) (lf 136905372803301) (lf 1105987)))) (node (node (node (node (lf 1089541) (lf 109961363914776) (lf 1089541) (lf 1089541)) (lf 127005875364007) (lf 15906513101) (lf 16040943787)) (node (node (lf 3288604689) (lf 13893107776) (lf 3288604689) (lf 3288604689)) (lf 16174686353) (lf 118761551593620) (lf 9445818464107210014896)) (node (node (lf 18143619751945) (lf 125358553464916) (lf 18143619751945) (lf 18143619751945)) (lf 106115691405495) (lf 105181121517887267174711324) (lf 140203773386943)) (node (lf 53330676293663) (lf 125908377182341) (lf 130307497681093) (lf 3244351))) (node (node (node (lf 13221798021) (lf 13087506460) (lf 13221798021) (lf 13221798021)) (lf 129204361715875) (lf 62128917192781) (lf 8389501029)) (node (node (lf 3422724115) (lf 14228676692) (lf 3422724115) (lf 3422724115)) (lf 3355738132) (lf 123709622509781) (lf 1859763)) (node (node (lf 102814874558611) (lf 136354475212896) (lf 102814874558611) (lf 102814874558611)) (lf 9371810785588483047582) (lf 140202833862871) (lf 141304224751857)) (node (lf 123705863954585) (lf 57729259986953) (lf 131407143297191) (lf 3244369))) (node (node (node (lf 13490135177) (lf 1597622) (lf 13490135177) (lf 13490135177)) (lf 59376849420300) (lf 8855446076609906966728) (lf 69826572574827)) (node (node (lf 1946361877) (lf 17047249022) (lf 1946361877) (lf 1946361877)) (lf 1531963) (lf 123709622395033) (lf 17249018073)) (node (node (lf 103914654638235) (lf 139654620758136) (lf 103914654638235) (lf 103914654638235)) (lf 141300197728433) (lf 123710025179345) (lf 3252619)) (node (lf 3422855203) (lf 8560262138234951729288) (lf 66527500738633) (lf 3244399))) (node (node (node (lf 1302673) (lf 109963645616186) (lf 1302673) (lf 1302673)) (lf 16040452263) (lf 14698569875) (lf 140203773452463)) (node (node (lf 954846693886673028) (lf 15033172047) (lf 954846693886673028) (lf 954846693886673028)) (lf 139101174472891) (lf 68725987057755) (lf 8389492828)) (node (lf 6375596055) (lf 55531042054213) (lf 15504023779) (lf 3293455)) (node (lf 6778298403) (lf 1925327) (lf 16712016101) (lf 1695879))))))
set_option maxRecDepth 524288 in
private def p2486094 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14fc22b84c70acd2ca609f82f48ebb04dc004875d0f191ece22c856887e70fcc33587b30fd61f72593c045008e204436882c8964b043c25a47f391061fca58ec6710e452c5617e8b1d162907c60f886c2964717ec3534b2181d22b9a58fc5310a5e26ea242c48509112c7619282fd05321cec526813b05ee0bd435d82b315c21c8a58dc73b0cea1a7a3c8c79100f52c663678728836b01ec0da87918eee1fa43c84341810201fc1a044bb886e10cc2b744b5896a1ae425d4b178da60ec425d47a18f4201ea3bec7e10ef90e961b883a4962b0c941b24133808a010c3f781330fd92c4e2f686750d492c4602e80b6961f11a424444858d5e12142cc4b0d821612da585c5fb0b592c2632d8714960f04042524b0585fa20da581c2cb10310a5614d829496030cdc19c808e95ff11642b74afd840620aa57dc5fb15f319142c085a695ef18e437f4af58df61aac2444af38c7e18e44a34af188821a4a577c2190cfe170a576c5f90b492bae37186fa95d315fc56c47f38fe6023a573ca2705792b9643c88b110b61b44198872495c715fc2c0868495c3187c1234adf8412169a56ec46f0a46128a56dc6e30e2d1d5e3f4875700111e9e3f387a68edb1f9c3b644e189c2182402f83e295b31b3433a85c095af1b342c386c295ab193c3814ad381d22ace55982bc95a3127424f847509c92b3e3748acd8a261bea3dcc7b907e52b2e31287089593039415e4ac781be0af2562c47509821262561c4d3093d2b060728128957f0dfc2464abd80be0f7a55dc57b0afa25e255cc50b09152ade355848a952f0dfc54b4ab588820f32559c6b309152ac62ff85a8955f0ea42da4aad851e0d423bcc77900f52aae1478aa295530ea4553c5750b6129d653a849c954b03240a645f18be21b82551c1ab06a12a86234848a953f10942d54a9d8bc6169a54dc4410ab91ed63da83f29533068c1a54a978aea165254ac37f0bba1672549c0e50362048a4e9c9d30b312a461bf89d6951f0dfc2474a8d92be2a2e1698876951313742fe86e0950f080c4c04a8581ca1232541c2cb10ed2a0607482bc94ff0b4443b4a7d884e05ba53dc203057d29e64c6889494ef0a9c53ac0d705791ede3e7876387e61d8c3db4a73872e16a252dc57f0bd2296a4cbc1bf132d29c62bf86d30762179c2e34a6f8b2e1aa437c414b8d860bec23b818b029529b607282c294d701ec18e87a18efa1f843d047838c661be2076c00901da1d5c3f4878294d30e6424b4a6788ee1272532c57f0726179c2d44a6384120e7c2d44a618cde16142e04a5f8a7211ec2594a5d88ee125a52dc2070b4d296614b808e94af19142c085a494ab03e424d4a538b0e08542e3405980b20e541ef4a518cea086c2e14a4f8c0e1a9a526c2a10532023a3d8c45b011d1d663ac87b107e5292e08783b1097129262ba8596948f1fac3ad4a45888e1a4a521c3b70bea0eca520c6e30df128fe30b8683050209f41794a3d83b6083a51dc60d0c26165251cc18f09ee152251bc469094928d61e4809d078928ce0728a31857a28be359848c945b1bbc1714a2b8cf20a5c352413389be04ca514c6670e25289e35686fa865f04ec19782f4944b0e4c2d24a2381e61272510c6610d15287e16c8818943b1ecc1f94a1b8e561c1a19ac333066a023a50cc72f142f14fc3678724942b03dc23a84988267071c09949e186422782509c5290e2d28460c18a0385ea0be40c38a028c230c04383416385e6058c17d423b84ae097c308823a8c07180c3704a0f8d7a1262506c44f0ae1282e18187069413071c22b84df0ae1281e194832b011d281601082c2940709ec0474a018afe16924ffc57f0b5127f632585a693f7026c1a849f98ace15c40c481d493ef108c38149f58cea1c8a4f9c3b10da612e24f8c6e30c7e1be24f7c6e90df527b635586fa93d70e4c2d449e98aea17442cc49e7864e1b4439149e5803a278e1b8837307bd2786191808e93bf09d40c3808e93bb081c2d44295852a023a4edc32505e9276623b8498883b0f841ef841d0749271635e8583138a126a4ebc469091927561d885c68f171fac3c549d38d5e12324e8c50d091d1e663f58798939f14f427d48bf917e00724e6c45707c1272e1c985a50d7a125a4e4c80111f2023a4e3c4570ae12716078801c938711e406a487d90fa1fcc00e49c18e5e22924d8c9b111d526fe36385e50dc126f60c7814a937701ec1f987790fd61eca4dcc6bd092216a24dbc5f70dc126d626a8498936711d425c49b18bf623ba4d7c5ff0b4d26b628681ab0ab126ae23c86c2935315fc2f485c2934f062c0668112934b14a42ac49a383460d424d0c4770d85267e0c684fa933b11d4259499b81e211e424c499985a221824cbc1cf011d265628b848a8f031ebc3b3c07b0ece1e024c9c5130ab126460fc82ba931f080c15d498d854e0af24c5c1b10695262622e856c930f06ac1a5498588fe1b0a4c1c00900f61d6c3f587788ebf00243aec75f0eb9260615382ba92ff0b4c430497d864e0cc4182497b80fe020419d497980120fcc3ae87e70f6925de31286f892eb117414f86a48ecb00243b3876492e71ba437c4971839606f40474403880600724b7c43f0a2215724b6c5010a4615624b5c86f0baa21c24b4c393092d259e4b389450baa251a4b3c5db0ba2253a4b2c86d0bb621c24b1c28f0691) (q (ReplayFast.packedGroup 6 0xb92606c26907e5302e33385b098131abc2da4c078f6a15e43af4c058daa161c10e85c2980706b41a84c01928e24e439c894c8cbf197c38a47b78f6e146a5ffc42b085e155a5fec36d06d212225fdc42b08621a2a5fccbcd13752fde48188c913752fd6368872497e7068c5564bf1809e04a25f7c1ad0ec1106e2c185aa84b3096412b841b00cd2fb648a801b0022006441f48bf91f222fa5f5c64b0e052df65f38b7c97d32dec32788aa97cf192c328890d0036004400c801c96fb251c482864f003600445be4be590a2192c4264be383620d425f0ca430f692f7e0be812297bb0a9c1724bdb93ae1f225ecc7310e92250a4e0c9c111612f5e5ea895b0e8a250a5eac72f0e5a24f25e9c42b08621a42205c40d0816123a5e8c37506ee1b0a5e7c42b085e156a5e1c9170e62227221fc43f0a12155a4ebc48b082612323e4c7630f9e1472299cbc30eee1df43e487d70a6611a44eb848b082614725e6c36d06d212325e5c19d061e0d2a5e4c8ff0e8a242a5e3cbc711621cb44554bc78e621d1c4ad4bc5833a05fc0914bc388d613a42454bc18a520422523ca4702112efe0ba81770e2d2ef6218842f0e252eee1b6836f0d692ebe377852d175d2ee637783170cca1c525dbc3110e2d2e3e1888b8e976b003c07f4bb38cc21c4a3e0c7c10f2d189e31385770b2d2ec623584fd09152ebe18c871695db0e3c5764bad871e179c2d24bab8c921c225d4c23304b922fe00888be974f1a34185865b0e452a960b78aa502d52dee44f8b7a96df00445b74ba58d8a1b2c43b4ba3874e196c2e04ba18a5a04225cfc313062a1d825cec44b0eb21eea5cdc6ef0622284a5ccc6170d012e5e0638114972b06c40d1884a9727219400d801100321ffa5c8c57f0bca169a5c7c6ef17052e36509886884ff17042e3827f0d052e2e181816e97130c441a44b878afe1a4c34886250cb616942e08379170b0e9c1e24b838cc21c525c0c7610f5a0eb25bfc5750b692dc60088b7096d700445b54b7d80321f62236c46d09152dee00d801900221faa5bbc4b509721c745bb4b79899a1b825bbc6bd0b812dd621f89ba96e71b1c2f84b718036006443e4b6f803600643f048bf803622fa5b6c7d70a652dae00d801910011e062168781075d2da6147869296cf1b1c39f85eb8bd61b825b2c6cd0cf61702097c12f04612d8e46288ff13052d8622e87390ae12d7e145862913752d7622e87390d4d2d6e3718adb06960d2437d817709d214cc04f87670fb52d6623c849696af051c29c84fa96ab16043614b15855a0cc417d4abb856a0acc2004a4385520aac3af4a3f884a127250ec4230939273e46182f491bf0ab419882f291b711dc0a289ce91af1aec17a48d3856a270a467c9e1011e04ec17b48cb8dfe1be428385190dca1ed2463c2b305f11726360849c8b8b171435b85c89187051c20048bf80321fba45dc6c1056622d61b8849c91331cec58a408b810a022a00ec80b0039217e40288b4907f203c44c481d8fda2072400c80d10bd1ffe3f8883e8fd71fd43f547ef900222fa3f4c8030fd11f9e40487e68fc31fbc3f047d9900e1f623e5c8110f951f1e3fd87c68ff310d452144078ffe101a3d1c7fd0f450dce024837286cf1fdc1b343b7886a0eda1d9c43507650ed621a83b4875f10b41d743ad885a0eb21d5c42d07550ebe1b583ae875b0dac1d643ab86d60eaa203c7f9080d006e00d84068023004420340198032101a00ec8d3003922d6463801c9133236c00e481d903a007242fc8d7003920fe42f801c8fd7226400e47e9918600723f3c8cf00391f8641f801c8fb3232c00e47cb91be00723e3c8b500391e8e45d801c8803100400e437386e600721b3c36700390dd61ba801c87ef0fdc00e437186e200721bbc37700391e6e3d1879a8f131e8c3c447718f461dc2239c7d908e501ee3ec807a8f831f643e0476f8fb21dba004c7e100111dee3f3877a8f2b1f9c3ca47ad8fce1eb23e2c7eb14391d6e3f5875a8eff1fac3e547778fd21dda239c7c708e51dee3e2847280f71dfc03d47778eee01ea3b0c77b00f500263b0800887e710c41f94a1186de2aea4f1c439147d022e0458a10938b0ddc4e2441d93c61072577c6cd15dd2d4e23b84fa80b3136c02c4b518ba22922521c373148511ce1b684728cdb10c4336444b8856112a1c4c369071119ae218866a8a6f10bc29b4533885e14ca29ac42f0a690e2e1b4838a870f0da41c3444988561122226c42b08992b8e21c8ae2969f0cc43d043a186e20e82030c04300c1118e219846288c310cc23044658866119222fc43308bd0456022811482270114089468188721a02110c0470441152621b854889030dd424043a386e20e8a341c4390d05162e1bb858a8a9b10dc2a64547886e151a2a5c4370a950ede1b983b687670dcc1d9468588721a121dac37307692b8613e8ae0947310dc51c49a7808a269a5a1c43708662d0a5a6c459011d2d2e36983b10b812af61d88abc8efb1df403d4a478012291c3c247a18da21ca218dc7a1063527fe2f489fe969303944c64b478afe169a141c21905051d6e3ad8008968b1b8c59e4b438ad224025a0c65b0b652cfe2908728967b142c37b4b3b86fe0f1259cc2250591277e05889de966f160c0fb4b358d62165a599c98d10f12cc6168885a965f165c596c6b1057d2c8628b8b209657) (ReplayFast.packedGroup 6 0x224665b88909abf0d241a8830d03661d826abc9190022355a6aec6b70bfa27aa0b1c6bb02c5018603082309ab711042eb83c49ab30e0c10285989aaf246400d80190f9535564758cf91259354e2ba85d30b2d09ee19082f903d2091a0a3c147056a005c0068405139e09ec17c4d518bae0ea4632cc65094d353e10d86d51891353607d8800957f039455f4d4b8bea170a6a4c6010b4931262f48c489a8f08241cf85ac98bb15fc2e0827f07f6185c62e43b380920eca6a2c3010e11350e24b8499007a031c1bb4d4186061c2a687c2030c6a343a67cc5d70cc233e269fc587042a170a5bfc5d316fd34f623c849c9a77110c0d9855c9a73110c2ad4aaf8ba615d45574d378c5a327a69ac52914261aac2514d338dc61c4a698c3310e4534be0d8834c9a570e7c6954d2d8a261bfa695ca6301f634a635e849c981330242534d2783f61d7a0c5c63914810336066818a9a4b0c4c334871488cb107c2324d23874a108c3534d218cb61a3a4cac0e11329347e21183a49a3b0a3c4504d1b851e22a268cc28f114d345e1d883de84f709ec1234d158652344e33c8722960f14845834d118a5a1c5a687c5750b9e165a686c5750b9e16ca685c1b3068a0b8c0ee82631305062e0c5811487ab170c1ea85ca9a1303dc26d849e9a0f038c02681289a0b12fc24c4d038a761c92019c03307493406157837299ff03a406f882499fb1b8c5664cfb8afe082410383730b8d2dbe4228b6e99f30ea429485b10d521c4a61bc475097e30da67bc9110c9219445b54cf59222193c3238b6a99df006c6774cf388fe032427d4cf18032004407e4cef8032004420382b717a1271e26989c699db2adc37b462d8dca18b437c4ceb8c7e33761018c8c99b712343578594980f140429285588aef15dc6034cd9821e1b5c26289b2812b025443c82cb10b1335e28980df15cd328e2838ca299ab080c31f8b2d85762b4e35686f88c4f19c44f34387892e12641bc80d7165a1662132c7570f4a0e1a090c50d15a5025666b80df057a336404a888d03460d2c1a882850616037c31385f503f20a9442c821b0daa0b2411881010096048204accd9040a07fc31383b919b632dc448887b1102174466e8cd5102e037c0d182bd06a20aac52182650eb61e343b5809500a6323c0be812099bb33741a44ce9813629aa66cccd90585339e168881699c3126466fc0d70585189e6708203196e224443f85df19b621ec15d82c30b32165c15482ab01ae03a406f80e706f20dec3af8885102e1894356887b1102337c44481ab0696338c2898501093e224c3da84c50c1a189c443888f183e2254672c72d0e05338e133855d0ab2028c0c0876099c3080c65b889110fe177c66d8aa311120b0c2cc80d701d2037c1bc8885102e337e26b849e812b01c40d3809502ae056c277813899bb0d2c0cd81a704ca1d843af8a43199d099613482650b652b662f78ad899b71ac415e8cd981be335e40b8cd585a22162669c72d13eb1b344fa4cd183fe0814521875b199f036c15e4ccd85761ac42cc4ccb83fe1d7a664c5e31401331e3278708998307246604cc58cde16145a54cc38cde16142e14cc18376023a3d8cb1319761ec265fc02507152ba62f18ae89933326437c4cbd8a7e1ce43904cbb8cea1b3439081950e4532e604e80990ab532de1698858996b07ec6474cb383b60aea658c47509861262657c6e50c621be2656c6c50e6a1b82655c63314812ae62858c8a93db142c4f68ab880c302040304b5f852618dc5af45358fa614d20c8cc950579044e29f84b3096a11f408981910e492dde1d88b76995311d426186c9194f31dc24c4c1d8e963072652c4ff19471b9c37d4ca18a1e18dc37f4c9f8df61be420b8c9d89fe1ed22f5c6c70bd5326e0d983508a4714ac29189ba99331aa42ca4c9781be0b0a64ac0d70931324e16182bb1923038c521460389b2180a647c7790ec21d6c52180d90579323659a82ba9917289c5644c8983f20b0a643c52f176532161898315137532063148c8099070a2c5af89bb19031b9437c4a218882175c5104c7f834a264a63ec0bb020d31ee2eb83a9079531e62e78661154d2aa63308aa898ef12e42598193018e044a63acb830d5216c262ecb9118ba1692639c7770ee6019a638c4410ab531be149835098cf1bac6334c6d88d2128a635c31305160d3a634c475092d319e37689ba98cb1abc2d84c638b0a1b0a630c6ed0e252dd61ca8a54888f111c5ba4c5f8d4e1a7413b8ae298bb00fc1d04c5b875216c22f8c6c709b217c262cc3370d012de63648b7898af0a043404c5584060b0a629c741183931460d28122989f192c3824c4d8e561c8a625c7410e0d31262bf85c6988f1b0424c4c45893a168c38449fd8bf627f2621c4db0935310642c86e910e930fe0cf834a987b09e461e4b29856a2ca261ec1ef048d296614f8a5898770b4c43a4c3988ae0f8a61bc497186b1264619c03d07452d362b585710a822d32618c46f08e225e2617c24303ed30b615782b106e130ae0828103130530a61c98c230b51309e29f899c984b1ce419886d11639308e35e849a984319f43914c1f8a521c4a5d1c4a317461c4a60ec6c909921b8260dc74b08ae13742b84c198a061bea60bc11108fa27ca309c6130d69305628b8aea9827142c37d4c118cb61c4a607c26b04b905ce187834b02e6))) (q (q (ReplayFast.packedGroup 6 0x3fe185834301fe0ed44768d191272341469784b309a220aa07fc015001e005c30484e101fe05bc0eb89df1ad523b64768661051e173c34648ed924223b41018a948dbb1c341a182d305b61b7436f808b08ea0edc1ec8d051a1e21ba682c9451aaa24e2045c2b3001e005c07f848102de05b404581d71472269c05784b507c60ed266dc3010566003c00b801b02860be41ab81f513420b6c07f4b8d98760b4c1808a1b10ed2cf626a8d04935f081c4d74b238d0e161c36382150be6170c16988750602286c18082b313c52c2e0a1835693c7278c38444c989ba13241d94b098a161bfa54fcbfd01ba1d6a4f6c7570ed1273e249816e919f1b8c509460b971a21aa22ac8770e6a21aa210c95f127e1ce44ab435782d205b4054806e8683039c52142f189b225a2177c0e509150a865d587090ca22e4a13dc32505e501a619082f6806b00d41ab806882bb260442c4069806a0d8403481cd038a21943f881bb149a330442c886b02ba0944383887484a318944b9415d90b20a9c40a886310ba1c2c43a8c4104a21a7c32d86790cee21dc4378aeb18260af427f850f01c603645088c1f195e1ad43bd87b480d31fc44328035198201a446b8cc910ee0bdc11e81c9039a21ac1b0815c84a3173467585fb10d905763f8886514062ca415287ff0e0e21d437182bd1826035c433816d016f00e42e4406985b202dc01a83610e1621d40dd81cd0fe22194660814304a221dc0e2815d00d1094633c8d7a80d31b8c43587f11826219c66a886d03de0e641cf806883df1274568816b8bf2358205bc03502861fc44328cc10376293405b8b930c9a193c20f886d10ea0b64439836119d617342e886a50cee21ba05bc6251af2191c35d88751992290443b4069917607ba01ac03510ee01a40b488650fe2226442c80b710ea310409a8226816f21dc39d8706806b00d4034816f00d605a4150870d016e21d43a38d8906ca2e4c0a18340816f00d405b803500d205a40b7806b10d61b8c09a8d770fe2304c433822710b222ec0b581ee844f0a9c17482bb04a21be20f7c1431afe2e4a0b5c70d06160d040a182f1044d02de150874d13120d94290830b15b501a66ba887501ae218c42e842110ee1b8c034874d10d60af41618caf03dd01a66ba8875084221dc01a82a106ca0c2c1a0806902d603240a182f105de02dc22a822797261b8c4f886f910da18942c08b090c4507be64f81618402290a05bc0d7054202dc62a802f10da1ffc2c18207044e07da034c421006a0a841b2834101ae1fc4035806902c2029c0568c5510da2c8c3228b93028e2aec3ff827b05f207bc2fd82308843035c3f88865113207a64c68858827b177c1bf8cda806b00d442c8a77027900d609e80d70fe2219444c89e110ee35d443a86e3046e21b401a83650e9a21ac0f484210c1603cc4f688668c171ffc01d803d161510863f886250c8a193459e8b9310ce03ec4e741e9801e07a4322864d00de2e4c14cc14302d507a615987f110ca07a409d8421011d07a62c1800f02d60bdc03781e9153d00d652682990276233c0b5803500de0fec2128427048e160c0f485aa846f035c62a413d827a05bc03681690fe2219411b89e1027604fc04787ff0566108611e82f2846f04f40b78427084208dc43a44218e8e350211bc85902de04f42108427084a0fe40b48237031a362c37484090d0e217439d874d10ee21ac3058c130d7a119c433847510d22bac29484ff0946307c6c289f1195e0fcc43683a915da218211bc8590dd21fc44328a4d011e0534069823706ca1d34305886a846f0d6414086a2827b05a409a816f0fe22194037813d149a08dc1b2830b140e278443b88590dde2f7211bc16f007205a43a3873b0e9a21d443b886b0dc608dc5c984f90c17304c24e8866846f1cec43b874710ea1b8c3a6886b10ca1fc4047816f007200340b48405029a278412082f30b92304c433413d803e05a409a886310ba063c09d813d031a21645c9860b1b0e21dc3778d8b0e8e1d3443a886b05ae205415382bd15d6036428784ff0f6a0ba411b875e9b170a741b24d898c8e1c2a6c3c73b0ce21c9a6c2c71704e61c4a6c1c07b0fc53606190824105e535fe59482f304861ffa6bec14305e935ee66487270d9e151a6bcc61b05e535de0e4806902dd35d63a387069ae7191c5c94b0d88fa2c326b8c77d0f0e04226b7c50f0dfd35b6371862d14821bec31e84ff1375324616182bb192234da3c8c64d0c8a2fb20dbc791036d329e23a8ca69ad702bc1184d69828605b26b3c6050dc1359630d82fa9ac7050c27d4d618d7a1692682cba50dc131763638c5c94971b5c52541478026051a671c4751a0930be2c48c2e8cb310d421c85c48ca7194c1fd865899070a4c6414533885e14ca5a6cbcf19c5111e21584468a4710bc2914b1f885e2c7a25dc4bb1699350e35e8d4284cb0da41324b778d9a2dda643c6ed190d30c61b68c30919f0bf44674a4b899e292a67dc5e919f52aa62e78aa89a2b1b9c60c4a97854e2b1a4e7cabb139d22ee15a88ba8ba7174c54b4cc98e76345265ec6cf19792a762bf8a9c985f0acc6174bad8afe2eb2576c64d15d92d5e23e8b56811701fc0454cc58bda33125f3c64b19912f663248be693832f644e04b658b0a2d925b8c88316e12dae4888b6a8ff301243fc43b780920eda1dac0490769) (ReplayFast.packedGroup 6 0x10a4219843709a610d42b389050e5e176c48c831310ca10e44848b510cc207fc686868d041e0a4c3ca8b9e83bf134444186dd113e05cc48a808303da238c2f083ff120a077c38387090c4a0a3c34686930882240439789190cc219620efc1ed02e624541808845051e0d4455181970346077a1ffc1ed0c6a0ffa268c13706161b7444f831109a10ffe0f688e30bc233721fac58d03da1a1c1ff83f50ca922e61d48d5a887317d44d741df9046240426b8b4281071b7444f81ed11f2020c4b1830b09a205cc48a81ed117210a41888313062a220c1808845051e03a41a882bd0586069c0ef82ab0402260a041c8f90dba227c04188fd026e0c2c21c891906260c5443282d1104603940f688b9085224465648a6d0d66077c246802d191e1e2e1498c02887310dc21c8b1881071b7444f81ed0106258a09bc6dd113e258c0f6408391f211a409b88830dba227c04189d7091a07b40b98915117210a421b8439051e0af4161835110ca077c155802d04062d3c3ab875f12321e943848b9f0712189405085e10d25020e09b888301d2020c42244d192321344432408d836631ba041c0d706160fd436e889f011a020c1ff8865055a0bcc3c58351032e091c0b7800f00dd1e2e14781ec826f1b7444f8981054e263401480d701d20374432813706160c442688918826f21140b98915086610dc1a4834b032e04dc480856d02d21cbc09a89190dde0b9209bc1ed05160a4c45c8429033e1de4685878b0eb61bcc09b81dd05c123b63b287ae8f4303640718764886b10d42198601171905ce47681ed1222220c37481730f0624120b9c1730cb324242f4865882e7273c48888830dd210dc21c86f90df605cc18587a110c92e3e1d484a282e7244444182a70dd207b40b988b908520b941a484ef16bd273e488888303da2e3c48c4911939e246469783150626219448c8d051212290448c81ed0c6e18a448886e303da22e42148bb306a21bec2748b5e922324641a188b90852065c4888901036626ec27f8aea9223336c16989109a5f273c48c86e303da2e0c48488651a0b07b421a821b0daa3124655890499b71bd40f68687086610dc36c874f0ad9273e21c843719b5243631b86a38a321bfa34dc6390df10d061a082c289a310dc21c87a087fb11e41ba435f820212a20f6c1ed06be208c21c843309a2243434d86a10d4624041fe828517c51a8e1af88230d46245421c843309a2243434d869d0d420a1445c84290e9a1ce444f89190dc634bc5758351034606b40ce8349148232bc18988650c8626ec3b385030fa21f942a788f90a36341426983f109d613a447e88e30e26128c1d4866a86bf1a8c48a843908661344486869b0d3a1a84488835f0e9a1ce444f89191af6135c26584df11fa238c47c84390866134448686a1050a1b8c45c842915d60d4428a8503177e0d24657831310ca26ec04c80a1139e24241d485d9079535ee44f82851a5f10cc21b8351032e15a21afc6a3087210cc268890d0d361a74350835f10c90ff614e889e86bf10dc21c83fd06be1d445a7830687fb35ec48a8d2f12020a141fe83ff086e0fd421c829d113e1d445a7888306a2089c0cb81ab026a05a45b74d7b920224541fe83ff07ea035c57385130a162dbc07b88f88d471a6c268890d086610e4350869d0e8e1d14480889f050a1a8c5f188228d470b44432469b9af635fc48a8d910866134421c890d0e8a1a6c3514d9786021c2a6cac2290591364e1538baf1302263418886ef05ca00a41a4834b017a342a6c8cd7b121a24042e688b908520ff41ff843707ea10e443285fb120a080c15d82c313021ab43588b3516e21664320862f169e00ac48c8a430f6a149438b8d8f973e326e1468c9a9aff243466a8d7e9b1b038c09480230585341621a8437097e341234dc433086e0a1434d8351032e15b26c3c1b30ecd35fe2fd89049af71734268890d086610e444f85fb053a2414351874719d624526bbc4c5133935ae1ac82f482271b3c0894d5588ce1272697c3fd07fe10dc1fa84390dd21b8c5b88b4f1231341636b899c89a313440f689110c4a0ff41ff8d05122a2df4432821b04062d444844d1f851a26ea463c6251481134646384d09a0b18941fe83ff086e0fd421c8a410df224643748b7119b72d3c4324b8d87260f62463c90d118e24241fe83ff16fa1384591c6250db7080c5a844d18c4a10dc21c89150db621945a784d08cb3196410d8864939f17bc4d7c21b0cb11b6e36d891491db1b7444f48c78bde196236ec2cb10c91b6e128888289c307b448844d194822462045c08b08bf0b4c16c885a811730ec5918b8d01160c0436d870681170c04045870883e7160c4d7408b8602312c04581ed87fa0ffc1fa82d3172503fe103865481170acc1808687068603fc66d824305e6231c09d85890d861014386800f002e189432481ed0902347c0f982d3067e0204232886d11da182427084cd011507ce3868343001e07ca0f6c34301fe336c32482430602231c09d82b305e6162436184050e1a003c38381ed03e701bc04082d3067d07b623a83b70d0e07b4232845f00ba02cc30484d9139e0f7a0f6c475076e0d0c00786dd0746273c248860907c20b6c02e81d681ff1c3418082b307f21c1c3a087090c4a19442138423083e1b7436181f303da07d417982f9027628e407f86df092d)) (q (ReplayFast.packedGroup 6 0x12646f380d718aa21b20acc55d169a028c1a0877d0f1e04e412981589c970b44439886310ba326c08b84c509b621a44308d930a5221646f0860b062631f43848de70c4a21b4710c5df19b931f6431885d060220dc66781a90ef21d841a0820103f61d6a305cde110d214a4431860b0e320d2435582691c0212943be8c7c99370b4464d8866947328e417d4c9b99360b447104e498bba18d42208b689c8f160c4fe4aa78ba22a9a6edc52d1bb53916218842f0e31390e0fd820101d9389e1808e2699370b6c64d4e418412390264dc2d110ce0b4442d886310ba048441b8d9310b237841808a9f0626379c436820305760b0c15482ab01d61d6c64d87789c83081c3ff4a9f9bc20d241a58287051a1d843bc8a9f0a1215446338716953f2acc0758a9f1c7f290c71ec1fb057538ee15a86c29c7323643718bba9c6f108c32a4e358b0e38ce15986c288db037423649ed93da01424c2c2b5130938c632388be9c5f1cfc3834e2d8e7e313a714c50b1c51361e0cf8d869c5700e41d14e29915e23b61808de6875b23b41d64b17856a2c5a713c14302d1389605081b69c03027c7004e2390ce388662e88749c3f0c4442c4e1d86fe27a258bc47d162d386e1018ccc9c3311ac29b4e1780be38561c9860107bd0e8656f83a10b49384e07b84989c17181c7054e1181f22002707c6ad0575383623384a29c17116c1f04e0982fa1292703c4f9090131f63c38c7c9c0b0e4c2fc83d8945314a42524415882a09924b6c1ab0a520d446f0834b0ab607b44b68a289c071b8c2948aeb0a1e13fc6928d331bc2199c4dd81b306a23806051855a9bff1f743364dfd88e202ec2534dfb963e2eca6fcc3a911dd37de1a58349013e0a1c0db4df58eb61e4c1074df384021d7a514c3130146319c51489ba9be30ea41e448b586ea22d26e4c1b91b9137be1d585b6976f1bbc5db4ded973622426f5c98d112137a61b5836d118214a42514de78e121c1c32587529bcb0a341a84151854e1bbc18881df131a05441724095812a222a0d4c1a91a711f463e887e50a3e0fc43354de38336069c3b04ccf8556333a6f0c315187d31f663e810701860af26efc52918d92e062168b8086830d0415d4ddd8c1a26ec04683f281df03dc0774a8f80da05ba242c37f090a2a3a6edc19f0ab131763718c1287e736141f987128bcb179462e40ef81de03d43f7439d88ee358a020c39d008137166e2832f011d371636a821f065a0b2234ec5871b8912d629f810f099612d4024872f1b7a285c140869d11f9372e168886e962f04fc06a4a4b879228d40284055899e01522a2c0110036372a02ac10f0762292c60b85e714e22c5c5b2847b008e087c10e854506ea023c02a801098671cb46194dd988760f126ebc4e106e529561cf8a549bab116c589438f8bce0ec41c783de9ba7150c3944dd18bd216a26e7c5430e412dde2a1843487ff17a426783b100be29c45bb83df042a042c1ff4dcd898a28526e5c019103937260e1808e8e6b1ccc39a893c9b8f004400c801b0fb11a7644f8afe816b1a7405a869e98672ba43258be707660f3c6194dc5843a171a6e1cb551a19370616888309b7f17cc30483b4981b18346064113898e044a6dec72f0e4136ee08b82dc8ff3172c3fc85c29b7317bc33a85c49a9b03cc6a64db79ac62e4a6dac2cb115936ce165886e9b6319242d54daf8c9a2daa6d6c2cb10d536ae2ef8cea9b530b2c4394da789320f4424e4d9b8bd215fc5318d9b0d85369610582309b471cb43834d9d9b3a251c2ef88ee9b43104c1e24d9f86620ab41644d9d8bc2176c4754d9b843634046244d9986f2299a6c8cd0d0b51275618082f482e705cc4ea4d01856234026bfc3af078935ee25f8d0d18d1350e2698a0c8adf131c2b741138762044a697c0110032006c3f44d178032004400d885e806329c402383b10bce15fc23d847d06ea22fc1cb8bad083e16a401883dc9a1b0e7c1cc8d0b880e341600c801b06e133c639d867513cd1f9e00c801b00221f9a677c6510e05336e3988a0a9983160c3614cbd8cea32f2637c72f0e722562619c6750bda1a725f4c395093d2e3600d87c696870ab43614b19872a03ec24f4b019156191c5f44ad78e5a2faa52cc045009212e2526c679011d281e42284ba940705f409349e184ce323a4efc3790799273e33a85c2935f14846384997856a217a4c1c7db0a6d25c61c98d6105e110de1008cb4852b11d421b408381060a5248cc08319e124560418cee8f63020c3d8490981063302482c08314b1004604180108033020c00c401b8106006a480c08313bd23f60418b00866b020c19a48f98106281a44cc0831131238e0418a4c913f020c4cb48838106280a432c08313c1023e041808e908b020c4b8482380b60e4468b445185662b5a02ac055072211441f146dd8b3619661bc849e8bef15fc36144e1892e00f424c44d1892e12644fb8c328873032c15987fe886f13044b4443588f6358a219c5f718390ffe1cb837087eb0e4c24f41ed8ab210342ad41df86220d2a0b9c5870d7a13044f98137808a350a041c4e10106077c26888830dba227c0b9891503da04dc3848301108a0a3c1a881970356068c1ff8b42826f189409b890103be020c36e889f03da0fd4482843509b6208c214c1b115590ffe26d8822826f077c09b80830dba227c0f68173122a) (ReplayFast.packedGroup 6 0xd3c54c843384b61c5c5e28432983b244c46c8313062a2446072891098072ae45e0c83316b70b4443a4ab98316242c4688aeb0a2a2d6c07282bd0d660b0c542802d15712d6e0c58b47905e2a7e168887094671b8c38a89d10a9e28cc1a48a9184d22d6a519caeb0a0614543718adb0e2a0d242988269178126fe1168873045a37024cac5e9168d1996168881a8bcb20b454f882a89930b44439434f835a0a4c1a7425b8dd61bb412d44338e2a1c5c332853284b71aac12d422d93a208b42f28e2913a208b42f2874b05a617fc21986c70afe26fc2648c4904462a4443a443385a610cc43745e5886608b44e8870d090626543a082d3183a0ee42f2886e932b30ec169855f831621c2219c22d13a228cc71482db05a6205443a89d114661d2c11682d3086621a42348995106e17fc60186b70dc2157c72a4c0381ca17fc6448a908abf2744519874b045a0b4c2ff870d0d7a16042af88c718bd157e229855f1b6d2a4646385a694672744519874105a60b6c40a887116920a3c65b8611134620da519ce4b05a621c443a886310ba300a116ce4f13a208b4729860505a6314c5198c1d1c9603945488868946727441168e530c0a314c16982db090616bc1db8a3310c200ce3028741006528ce1bf8a331029394e1168e591ca60b4c60ec9d10e82218426e8c1c9cb30b4c72bcd0f10e1394e6918e4a995713745b9403389ba115c4e683d913ee00ca116c22d1c9d0e0655c8381146508b6655822d13a2392c1698d2310c213743a58c1d96e621ba116c60513a2307416985af1c9618144e8874b09060edc72984dd0459394e729886101ca2a4272acb49196d394e4738d2386fe28ca116c45707b22734116805b1a45300e6018e4c995732ac728c2d310e132ae6558e4f85a621b2726c6e3170532ae6558c3a9c970b6c2364b8d803200445c645e58bca26fa723c177036d2fbe0ce8bee8bcb13242f24c038dc60c546018c191c8e320a601cc031c8f14546454c0398061b8c60c8c81190938be0168a429c531d145f54aff89be2bfa68fc62516a1273630389cc964b132c5924c3986d60dbc2d84bdb88d22e3a017c02f007a30e255bc287178109363718a2d049a1be24e8c70d0686120c1c2425b97b62ada11ac23504b51dae0378298813b14344e88129004a02721c2c38517c2182c1c288a1103203945998385114a22843058d1f10321dac286883b1c52384e10188a69c0709bc2d94ddd8c2220ea68fc3851142182c536881899f32f84456440b8ca21c2204ec48f0aba04a404e840b0786112c02987710f852f86169885a978332bc68f477b94861dec35a4385870a377255cccaf17810e161c28ab91b1d2f0657382bd0a062f8255cc38519f22f0455c8c3a9bbf0b4c4334cf999f2377643382d3070936c6564816114d933e667c83851b1f0b4c4354cf9870a2a4c5a48cb719f20c040728ab30a1a317267cc38519f20b4c64d4cf988522a4a64dce2f10e1317616988369783182c2364a938c160e14236c2d310290e16305846d070a209448e88bd11ee249c0d883511bc2262c520825515250e16236860b070a20a447f88c51282039415e8c8b0d66140c28a82c3150a00b45218caf0f690e165e08ab901ca23641c2850915652f0662e8832953f1b5410d89a88ed70394559446d8c1611b441488ff118a24740728b4911120af416186b3150a00b4521876b172a0d2c1a8812901362e7a3b5c3011bce080c49c446d8c1631f46f0846d0ed6209447b81b11316364c1a88313110a2a4c54f884701be0af409482a91743026c0118c8e953f0c046f38203123d2a4e0d882bb0586324c15482ab01c62e7c3ad809b1c021e145e081268ed7182c0908509070a2a7c409438583622b045648a93070a1daa54fc60b1042364c40b83011bce20ac101860b10420aec16182a9055603ac54f446d8c1631f45ff8de108da20940d8898b06a215741898b4d014610de21b8c9288db182c63e8bff156611b40758c9b17413346185834a993707ec54fc75f153d2e863058ab318fa2ffc07582bb14862a7e6c78a9e957f290c15d476b8d660aa41558a85004a1d6c3ab87850f4a0e241e183bd0ab6377c5d043858d660aa41558abf150a0e143ad876b0f0a014c0388bc1197131f61b68369117a2a1440d460b8c1629fa63ac0f91389294e2f98a52986b198463a4be9842a0dca5c4c28f17112e8e2c08db08c17182c51dc2d110d5182e168860b10b51df62ef8a3a8c171df4168860b19360b443be8ba310ea11d467e8e13106d2e8e262860b822e2174431887510d21b8c575860b0a52380c28784ff062a0c4c60f8ddd14811df616d877c970321bc50ac87110d233e4430496d986a31a23becc9b05a2045c725877d12da21a43058529062a0c4c70f8c7d0602218441b81ab142a03e45f44a158fe2218c42e8351051a0a3c3b0878f10e20d0443681f913fa0e4c4e2496d942a20dc0d5847510c621741a58351062a0c4c146828f0ec21e3c438849909c20d0443680f10ffe07e4723477d85a2326c725886310ba045c66888690c1614a418583150626387c72681ab12da1df41a8886f0d7a119c35c8ba31c022e042514ba38a5207b4431885d035231c463388710bde2e8a726c8371c261c1c38486c108ee1d4c3278d79172533461688c9b1c9611d43be478f8ef21d8466883408efb)))) (q (q (q (ReplayFast.packedGroup 6 0x2d9e03284c9119e391c01384d50e822d9c73786050d721b825b3c4d505a61d0473786b90dc217cc126c86d1cae21ba0ffc61b05f1058e386838480cb009c2648117062222440ff85ff00ca1b247238475049a058a52cc6c312ff0ad41b94065876608b46ef82d310c207cc43580650e7e2faa032c3b30bfe2e042bf8a6300c907ce38687410e0607cc5f5862510de21c42eb8661051e1a32126c47509861b2415686c30afe09320ffc11712fe1b2472384c308ea39bc169886d194e21ac1da8b671c6a21c452c883710ba218c64b820503fe02345cf875f0172375a71bc203192d25fe4bf830b022e39cc1808c4b1cda21a464d886b036238da739c2d310da39c61018c97106d38de2948c7094b311d452c83011cb21c2471b8c689cdf1d042684e379c66162471b4e6d8d9639ae156830113aa1c2417980cd1af210de61e82c8804f009c21b88729cd312f44d384fa9ccb1b8c1a58349033a06b41438e618ece236c37c4c0d94822bac20b84e9181934e62d68c8b89ce34323bbc98b127d10de01384c90eee243c46a834b069206740d68287086e1d823bbc777004e2574478890f11aa13241888891055a34e425086d7191624942fb893f06260c5473081b117c604a4093828d1cc939861898315009e1d9c7304e63996a324a730ca4115d638ee27f88da9917243c46a8c8b099134e601388f1099224cc48788d51a7135ee15482bc9a730c4c69c8d7b035a2fbc649820103f6398a6bdcd0706260d44093828d173e38fc6154d39809a013c5cf8e3f1cc5322e6458515070303941c04b919b622e7a529ca4115d632bc4dbc4170f6d236e32186310f7117de25f84750bee35ea235c50308d6122a3ddc95d13e225223bbc0271292009c4f8895c8bd71ddc3dd844c804f009c61d41f38bfe1b1c2bf85eb189209fc2e082231721009e73384c91c8e009c0f988910622233e169874b931621aa0f9c5ff022e0b4c0f984750d92058e65483b50afe298c0b186c283e70b4c730886b03e6233c43441f3876617fc18a831310c221744348cfd106e34ac0f9886f0afe01920f9c6e3036214a437d84ff0a1e07cc3338c1e8d0b19342d2424d8d9611d452c82ad076a32c44d980c718d21384361858306e107ce69c89ba80c315ec2d840279c8e399c26481170e1a13542ff82d3004e1b1c2bf85eb14c609344488e1f152e1a1423a8a59106e39641a481f3042a34fc14282070c2e018434146858bfe15fc53186c709aa0b4c1d9883714a631243ff804708f23962126c5ff0afe298c36382d300ca0ecc7348163856a0acc1b940658d8e294c71d87fe804f399c72382d30992062c01388911c3e0a9c1268348804f0b4c0138a99106e135416987f110e226dc35c8e59118e07ca013c4d50bfe0b4c386830b0fe221c43a589b70d72009c72c8499092e07cc0b18645047a343434288db12ea023a013c8370346037c41b885d10c60c2c1a1830911ae04d4013806502ad009e0138b9e9cd311d43614d7b88ea297c5aa8d7a9c7711e471d4e679876393e4f88e4e9ccb03646b84e63862a0c4c6474e618dc62ef272fc3131856048a72ec0f301f6217a72dc49909c203cc00e4e598932125c27080f306e139567008be28bd713542f54e5389d211bc2514e4b85162fba723c22d1bbd38460788e1098eb0e4c30089eb18ea30a2715cc2f1a1938961cf80f9093d382e33085d70b61338635c8ce08bef17dc1da403f807e0dc2703c1fb12f1132672584c89723185c5c84dcf8e822a2435c82f09ae7193c6b945eb8e9617aa6dfc47519c61b246298dbf18ed26de3a589b698d703cc07d881c8a0b27643a28cf50e050e5e3658396886717642e888ea869f2d244484091812210cc28280e5069d141618a83130a091e3636a821b059114160488117090631f4564815b122110ce04881a3069602440708bcd034631ac18a8911057a056e3568bbc82730c5465b80e1034636c43c68b9f00ca055c0ad850502710d3e5e68091069e39144e8854f1b9e1bd42194dd383ea162a069c0d31c0d2f46008801b17a137466be840b17562daa6e7c68715712c5e0888b169b8b18945d44dc186960d2404f8e4681231a1c0488962806311d401842278dd2089a55ec5f515790566133815884b71b8c12d4db7855a37126cfc42b1c4915de1b785769b371b546cd4ce78e8a1c1a25ac6d109692af62678abc904717d44114aff839e2bfa14cc30105310cbe156832e96eb136c5ba497180ba382a2fec5fd12e131363688b4294a71b1c5294a2f8e5e33ba4f1c6cf1ba526fe3678dce8d8b1b14626496b8da2367a34ec6d50d3910e615684388f23192c3c8476b884a38aa2f2c6ad05790e5e36a895081232ae44e8854f06160c441898315137e28bc2f2881510b2218c41b81c706022ca414789e306a217844b2896b036e2184720840b0afe374404882a1072e1daa4f1c28f06a2389456586928bcb0c446738a2f137e2ae43868db70baa176c16882ad1026179418089e29b6f0c5418989d10a9e0b44410828f06a2389434886930cb6198431a85e4996f03745e2c2ab057928be5178c1d01d20af442e8863173e05841a04a2f85a230744108b9f103603a415e8bc5145d13262648830983b0a4c601c1a706a12f161a08e2f0579009e1a082bd02ae009c5214ab993a2153c55c88d91226256460180e5183a) (ReplayFast.packedGroup 6 0x1d7a0b1c4cd09b221b40b184d9102a024426488710be220dc310850503ea2182310c87510ba218c51941f5804e177c0fa44d985a2058c264854f104220ac26c82031bee0d2c15d86ad177d17f62e982551c3917de009800b1039058e0b184cd845a219a0b1c16309920244266886d1c3e21c43a285f10c2220da2f8c0e918a9162e3a283011afa365c6c48b7c899b0b4426645058e8a2822266c09102c60c4418584c91056205c41782ad099a204c26cccff18a913363a283011b2e35f43278d890a89132638683431525058e0b182f082d70b44436416382c605aa232c2d110cd058e168816285e321b4168882a845b0b4441241f586fe386a0b5c9f11065009e019887305e2009c0fa822d052a00cc264802702d607d41168293127e0e4c4998b9b11220c0442986010852255c32585ad072f07e464b42f180660d0c013816b03ea08b4149870d1bcd0a4e1c984d307be25a423b8cf71a9108b601982f1127e13240d8816b0526214c3868343045a077c44882ad0c221c243a98cf519a235f2116c033127e13240d8816b060208b2178c16b004e00cc0fa82931292214c1788ce712ae1324269880d022e1c341478d0f171225441cb8891065e0d440cb846508f211dc23a81150a9a1ecc6db44659c6a3962178c02703ea134c0b58033060222445c489570a0a1d140b289c6852700cc5c084c883eb00cc492809112ae07d40b58e2913a108ae3128d4882d71194019822b004e0a4c1c9816b10a618044b482f1093d05ae019816b12ba33f449f446580662574149816b127e08ac0138cfd10a610d61c9880d0c0234ac21a82071a9a34f445a4435872626e44f5849d0b0635321efc4d30d7a25a2178cd4d0d7a27720b5c22b004e0a4c1c9803312ba134c0c58a4112ae18940b58968852700cc3dd422b80662574492822b099200cc46a890f0dc63064732422b899208ac126c1ad1bc908ae2648033121e23545c841f58066252449284c90117039462a4033804e00cc72382950992009c08b80330d92391c1698435045632a41d383b110da21bc63c88708067009c12686c71c8e00cc532822319f611e4178403383ea00cc62582d3099221ac436898b05a6009c12686c71c8e07d411588710066312c435885d10c6136437a84c90616387c14988371652022c58c87fe85270c4c18a8be305261e3a0fac24d004e391c26c82d303ea0e4c5328b591c810936013860900660edc72384d9086a312c12683931c5a38541ec805d08ca17f2126c033086a0b4c1268c9a83eb21b40b1c9f110e9031e2708497071a342a032c479003900ce01384c9022e1c341a1803303ea019436484cd0c120b4c5bc870102c617f46588c6908ea32a406b8395076237ac18080fd002e0ad406480c70d8612dc2c584050c4215240ca82fa84571cfc301406583ea00cc01384c905a608ac032886b10d22e6c448886d060239c2032c4d90c12019438085fc83eb07d461d422d83be22420fac027045a07d4727422d806608ae1a1816280cb17c41c986e1076e0f7c1158d5c8067009c116843500ca00cc6e78e29124500ce032802709ba10d43a08b73045a18241698c530dc20edc35c8033136a17dc0b28c1b10e117de01384c9022e0d0c43884ab88ae25c44fc403389ba1d045b9860918a60edc019892280cb009c21a87410956373c0328a888957009c26e84350e822dcc126c2d30d0e093221acc3b1cce009c72381f5948218942fe40658d9608b4433402789920194013889106221ddc400874b19c6035c6f5802780ca132408b80270e9617dc40084350e1a0d0c6f380650992045c013874b0bee200421a893f03621c341a1887319a211d415686d70d860bcc0fa862115c21c1c2c58c3d0e121d4c1648697026e12ac2e2443588ea12fc6718709092e13842118c3719ee14e45ab843501f920062fb8065004e1c341a18925070a024467389568bef132403285f711220c443bb8065004e200471489570bee2d9a400c065119e17de26480650bee24fc4c580650bee24fc65384c9004e1d2c52c84750e1a0c2c43986d7055a366c3618b55076a160c21489570bf6192c51c81111a8e200251cc2ad0dae0b2425e8c3d147117de65384c900ca009c180874b14b211d408b84bf19c6138407e82b50bee1b5c4394ca780ca1324013830110a62e0606f8aa998aa252252cc4c900ca24941a78065004e1c341a18385124a02444ab84c90602214c71b8e2912911d2e0328933155222445cd893f0e9601940138a5915522d9e5c4889095531d2c032870d004e0d0c5548de700ca2aa449f84c911e224cc48788d5004e0c0442989870a5206a406f81b1058608040fd8e5e955301940138aa919ce255c4b18065004e1d2c5548ce712ae13241858873055a37445f988529553019426480270602214c3a58bf314b338a44ab474b80ca24cc3a5893f1bda01943a5893f099206c41a58065129221cc18584c9022e009c3a5870d06860e142728203192e214c6708e6a8e9701943a588cf92922a1c448474b80ca21cc0328949004e1d2c673895712c60ab403288f11292009c499874b19ce255c264811706160bd4066878d155225423a5c027099201941808e3710a507ce71a8a5880cb132408b80271c8e07cc46782d300ca1d2a467c4c305a636fa0f9c0650992233c5b38e47004e0ecc16981f310c1)) (q (ReplayFast.packedGroup 6 0x162e2c5861f80e6258a2c5c06b0c22162a30ec1cb1311182615388588b2711ec2a18e688b23345c323893c8adf2f645be8647128d14ce0c3833a80d701cc28a885500d6262c4a0406b90ea01ac169895c80d72364489807300d6256428ec34905160d2c0ce891080d7045c56487390d0e0a9c449833100d6285c49a451580e62b241a486ad14da137612a86f888d31ce459543bf8e72115c29f856e870313743048cac869f1c7c4ba426185162442112c0730695085e039898a81170a3c2104073842e098431280e5013e022c46e838112c2245c15e8ab314621ddc112859108261efc5f78bd7068a01ca130c0e5013e0e040458961122e0af41538591112a1c240d18260844b027c045891704490c76080878c84c30c0442b42258362164210bc08b013e245c10b81a30b21085e04f808b01ca0e044b088570c2229e2045c21705a6085c36c834f013e085c5d2830b0a2a1cac3928521011618444d688368117085c169809f042e2e9418585150e5621ac6818225172628bc045886c844b1b1439586170e05085e04f851501ca0e041858483022e0efc250846913ba164c0d181b10c3a1b4410b82bd054a1ac41538ab314da31f451889d703f20de43bb879f0f9a0c7428e826104e609bc2748a3702020b2410d8225111214cc44684378baa16ca112c1a3044a1cbc5ca8301086d08963688723044a1a0430f8ba311be259c18085b3109d085e30e86d10b2606c40d183bf0a2a0c2c429893f0e5e1c943918541069e128408b83011652045410b461d8b260d140d881ad034603941df846913ba145404f8873057a0a9c431885d106e21ac42c8a6b0e5e365c51889d70c3a18943bb87bf00e5164e2c983be844b1b443918725055a25ac593822509ee2a4a112c96b044a1b441568d950e461c945428a890a8e063c549c3c116292a265ae8932950b0ab433886d10c9e1e7230ec515061621ac4388cd310de38a43818b2310d9164e2c88229885a10bc6364217901a12842418a0912d608a410b822507822c5406984f7031e023c2a385930d0218746264787955a255a2c9ccf516b910de46f896b055a1b441978d7d07821ca4391872f0a8d0efe28a80e50616045c2c981a3077e1cbc50c8849057a21a415282a70da2221c391830105e60bd430f80cd086d0efe1858515013e164c1a281b1035a06740728b95118a23fc15e86b10d660a9c15482ab150a275c4448a6b14da00b43bb830104e609bc00487650f7e1e1c3d78109024a0efc49d8cd3127a2b2c03945938b2623ec2c845938b262f3c2c845938616145450c88ff0b23039404f8a928a2b14541c08c3a8a2b0e044ae85150b2221542c980e508d227740d183811226027c15e89a3054e099c54445918702257428a814f0b2603941c0846913ba2364185809f057a2acc35882a705520aac4498a6d1462275c01687770eae1e7c3e687a5063a09cc137826706a206c428e84e9146e040450489530b662f6c2c883888b270e0448980e5013e164c4a081b115270af41a882a704ce2004544cce91581164e1c089350da2236448980e50616153c50b853f18de1ca415e865b0d660aa41558a8513ae29b44008777005a24443df875b0eae099c03987850f4a164c0848389024a17841e1869094fb03842868aa094b329f43844a4d8c3e09f43404a398c8e1c0a3cec4070f3901ae4ac86d10db2203c2508483126631bc03f81cb08ba1c8c681867100d62fb23cec01917a1145643a838181ca027c2418117057a2b9c35682a705520aac28a8a6d100231f451886f9005a164c3ad87570f3a1e9418e838900f20e02519c42f13692826156878c93bb060470449bd8c3e187458a80d3189920060ba8bde80d701ac4008b60877f16e42d983bf0755112647d8448908b21144c449b5885a25c663688fa92671ce439287230a822932467c6e90d351ece2a7842112ae1c943918d030a821eca400c4e30f77241458847b3901a19e43388845011e2dac0358aa48f3706c45e7450389ee26f2224c8c1137504e628a81388783187c61e407380e609cc347868d0782112209cc6430dfd027e3cd83490696067404f82870f75027e3cd834b033a0d2404f81390e961b8c5758a410e2a140c28a82690c1a1eca3cdc31506261e6c3ddc1390e9623640728a6d159228c4154802d0eee323c5f7835101362b023cdc313062a04e43a58aeb0a061454657879b035a1ece0728bf88f3729041a8825514d91dde7178a6c8e972ef437189128aef15dc2cc413993a2024409c858b969214ce4478a6d040638a444541398dea27442a78483022e04e42c58e4506920d2c04f819d050e039463e85328b1704e44e8809106161d2c5368ac904060a94714858b10991d2e189809111a2242c6d8815b973e2fbc6f2413985be03845e681a306962b240ad81388a67096c29987168e7f08440fb46e180061a5c04886e1153d000e001887505a21a5a001c0030dc62ef4264854f0dc630541a4834b051a0a1c5df81b680071a5c5ad869700061b26168886280071a5c18983150622000c168885c8d2f1a5c0b180910d9220ba370c1630d9338a426446c79302205a34bc821103620cc51988331042206c18883150626000a310c1f50a0b03ac26cc2010585000e57585030a2a2adc65b8a41195e0d4446d89bb0f6a1e6c04981f50006080411d41f59c7e) (ReplayFast.packedGroup 6 0x340a0d4c2ff0e0900ce41983b90a9e208440d84c9040620ac6c9881708c20c2c40a82ad006620b46a78d9b0f1a12bc1d94033806620c4101882b0bb206a450f882e88c3258c4c3882f1026192c6a241a990660ee42a781f90e1a27f432585fb0d6e1af435f85830b5a08040fd81a90e8e0a7462f869f13ee11840408ae283531b642a7870d0fda208440d8819070a364c6e1839f102e230c27d8de7103a148418080b910261d7c4c381a9173d287e2208a210cc2095434840338db200cc50f4a37995e28c637f850f0f69018632e8060942f1b346a54a038a7636f24facd290b55187629d861d0a3924661c984d30e0625a424f86490ca211dc48c43178c662cb2136c31705c609b438a49d38bde273e36689ce935b07e466f49ab87f2101432a4989897e31a2499c6b9092d2446389871904ce319a46ac0fb01e61faa422cd6109391efe6578c9e8f671b442f78a50890b06c42898aeb17c6099c5678c7f0aba2f3c0c080a314d502a61bf85df13a6037407580a909091e1e37187150692262c5484777875217642da473582ea280a1bec04d06fa0f32399c41904b91a162188d830cd9181604586d9068636ea261c4c30402324a28ac28706910f7e36784fd08d232f41da42618e1a01ac47b88bd124e09841ef891d084306c41a8828d050e262c65784210ec229ac26180e3131910860d88181100207b42ac842101c6036427f8e0687bf01ac45e88f70e1a0d0c2a787391246347431c89a3155a1e2c4b1819d195e1be437f86e70dd21edc5358419181d09860358927117a23dc130851507be247228ac06b19aa247c65786d1117a23dc1a1854f0c0a221419885150e46248c32d8d1d0c721a3c4d186f90e661bfa302ccaf0dd2089c4f78a970df213bc32187b68a2b17ec36883310e4a1c8c68185410a2917fe32686a6844b1afc1588a630801085e02780a482e30edc255408b81160b4c10b408b842e05c4045822510a601ac492834301be115449f86050da21c1c4be83050e4a1c8c66986710e062fac67a847709ee31346e98b1488ab1b44381870712fa340c67b8aa8811705c442981a30e1a257422a8cd701160d4222ac95d02e2214c0d1821719ae24fc3c3885301be11522ebcd0d0d09115622a8aa8890f086c6dc44558da217ec24383311bd50a4e2898ae6844b1cbc3968605127d085e1128873052638dc10b886c844b05c44398225085220dc386806b10ce21ac22a8b3d0bfe38dc436422590ea21cc1128cd7052720dc0b8c29305a605c2183c36b06d222cc6ad88cc852705c418382931292114449f82030bae0c046d186058852255a228c2030e5e18442eb429380d6249456b8957052610a449f44358da20c04156833108162eac6be8b2917a10a4e56b86d10e5e1c0c21a829319ee19241d9853b1a06353c62c8dbc860f0c1c22889488baf2604448445199aa2572183c171060e243c46a895d07bf0f7c2288be28a131ed43738c9e8987290c30244518c8618c412a84218576324c35687b509fe1bea1efcad3057a038c22886f8869f11dc0a18c4d09862c52183c95d0e1a0c1c210808b0c720d3c4b98890869f25740358925127e10d4368870d06920b7c31c893f00d624944878351033a06b453582730e6a34ac2eb83df13d6081c2844307927e25741a1834f11220c1c37487770d36255a3cfc30d01c632d23bbc80d0da21c34343851d0bf61ecc0e589750e3e262221ac6d108ea12fc29f82951b360ed44ce434f927e257403589250da20cc450b87230cb60d3c4ab8639051e0d440cb8735086a175e47883b31a9e25442eb868c8e6b173434647338dce180e20687b6869f17ec1a7417182e221cc39586111122085c543886c842f1cac03588670e1a2b5c2ff8871167a0a3c5f1886a82e3085c0d8887302e20d2a228c6e7195e1be437f86ad0a1e1cd20b8c87500d6219c3868ba5061605c4436863f040610a443887330c0621844fa8d5310dd05c603588670bfe34ac2288171085221c239ac7b50c0b181415e417190d201ac433870d174a153c399860310c20ecc574886f07522b745f1887510c621743f8806b10ce0a341438171112231041878e608c0b03640fa417186161c345d282df14d61c8c39281710a8e050c55d89a105f6130e2c18ae088a321d403588670fe2045c261860510e218e437c8451188118163868ba50e66359a228c2950d9e11d424c8e5918ee11441da421790e621d4035870d10ce11544358217167a18e42ff886d0df2080c707458b8c7e15de1018d528a2b19e433889c9117e0a7c3268b5c8a1320346a688b5117626aa27ec4bf184d10d64068435140e28341ef8a250cfa195a1a7c80d0b16121c1a78334890f20343918d03126619c414f8daf16b909860358866844b1cd4386806b042f219c43588710c0a2cf2102c205199502a628484fd090e15da04fc21503ed01ce0b680a902d101ae04f806b042e039428a896111ba245c0398a99057a0d241128857054e067444a861104c22f5a362c331066e0ce44c687f28b17203439c87210e4a19e42c583348c3f023c19a8d128b172034422445b88b6293a28ec6d111fa24ca035c06b03460892035c07300d6162c397861f131601cc46288ff0a39187e4c58bd48b1701cc2c5861f172a0d2a30fc58b00d618445a482171111162e30f858b00d629b4381820317c9))) (q (q (ReplayFast.packedGroup 6 0x25461678951129e25144b38ae2859f1b64167882c864f1b4419387310e492b8e4c782030c6a2cd2567c31f055a0bca561c203165d2b0616b860a956718d452742c1871600ac01682c09553092c3494aa589b6385a549c9fb16152a460fa813895130bfc38349e78e62279a4fbc63915a60af21f9cdcb07e6253c4168429126736cc45442cf93ee0b3c43743f390de0fcc16588a891db11d426284988f7f0a9c17444d989861efa25cc0e309b10fce1f98951004e24ca1f9c6d90686153c48388cd1512364c386888d0c1620b431e898b0972213c4a283f311da254a1f9ca89119a241c1f94a89920e23344aa8dcb105a278406f884f152222344c08a890842254a548c82d12aa241c466842112a61cb43084a898e5a2fac542c2031289278615e82a9058606c4091812906960d440be809b0046278253dc513199e328c0ac4a798bf2289237bc6e709fe1bda528c45709a6381250dc1810949283635b87248dc301ac3704a09890a261a4fbc9f71151281e1c98d0894071d0c3a08a1b0c1527ee5d5839f14ce0042301c0f71715155631c8c810df21bfc34986e70aaa180a4fbc027011625524eac6450c9a0042499c95505b61b64045882c92331bec71d86f8922301ac1a18907119a346c1a486390852130c55686f90dfe1f345f786e704d61ccc28d479f92aa241c4668ad7129e1e2c4b18429155a24ec0ce872f0c2222344c0879f13191f4648388cd01be068c31e8a99057a0d4440082a704ce33a4094463d8346037c54c82bd06a20c5418982a905862e8409445bb919a0c741898a410b760c4c48388cd1926056a2ddc9070b762fbc12a83508b77233426144b9862222341898315089e01ac48388cd0b1e253c362884f0b7624ec2e789530dc62904575862d0c7a1edc27487130cd612e43ef45bb919a241c18a83130d8a213c2c7894f10de0c4444682ad0616113c40485bb125e1b5c3e8895313aa0c0409f81430e12331c3238bd08fa31b8c69b820519211b1606f81a30f1e27ec09445cf8e8a18422ddc06b0a5237840d8898b06a207b44d283131c0224446b687670f1e1f422c7c78b089e116425cc205192511665cf834b1c960d221d6c4a50946040c1d64455871a3422228c3931585113e06c8bc4884b0a9c56486e9054e27bc31686f9082e1edc2c784eb0d690f6e2ef8cf8827332bc09c8d150f690e964d6849c870311ec2598a5f0a86182a1aac039084a0e9219bc2a70dde1ad2085c47d021612e2099cc81194624344dd8c83180504ae1ca838d1a09027e63a86011c2e298c1038372805f134c017812b0932127c36086b9071a282404f872f0e061c1c30b872306aa04cc1c0887282670c9c4be8337029e281c3fa808b02650d562698a0f09321ae423c849f07260e541c686c114121cbc381861707b61c8c38384d3093e0e4c4ec837906a90f6e2e6896716ca2fa42e14355861618943978387100e15bc4b188a706520d5425d43878406167204fc4d30256127c1c98379005e256c4a6809f0e061d044af85db1c35027e269812b141e1264360849f06f20e4c1c68a09005e256c1ca84790f96189430d894d013e25542ba85cf0b29027e1ed895f070e07e404f43db8e8232aa1c3c5db0b3904ae269802f070e04ac06b8c55129a25a435e835d0c9219440b8435d872632242d5412b89a61cbc381870706ba03dc4cd82d7060a11440b889f7141a113c4998c69039e04ac1ed83e300920edc2dd83350e451146397812d0c3615c42b584590a062c5422887f10669114630b87230d7635921aec72f0e061c1c2288cdb12320bfc26980d706ba350c0b8861713ce1154415860914f51156304898f109a2a5c44544518e5e1c0c06b86c507020b7467b894908a21152362c72f0e061c1c36c82dd0da21b144be8a02949f176c66e4a038e5e1c0c26987250e46150430b817113ee283422781d5010202bc5cc83e30b760f6a362c6d101ae134c0b285711a8611640b886170d8a1c8a063c6bd0b12031a1c3c4d30a9e11dc4b48a0317ae1d04397895f129a176c1018386943f1ac415e4a0389a611dc4b4840507f200bc32a8702805f134c3a2870315aa191c0b8802f13b105c6203801b002200641b88375092d00be269874508ae159c29d887709a61d1438184570ace38a429c87070ae22b543238a0309a61d1430382cb05a200bc0b84a0993b227e424c4a0382ca12644ec86c113f31ae43ce49c78052323a38cc2bb05860a9c06f8879060220ea382c0fb073e127a36ec6751a611a5e15d82c3054e037c6ee88788d132d2443c44ab870a22c21fec2c30576035c35886dc863b1b8c56d8715069229043448c0c82e715fc532896914c6081c1fe4033902a12ac019882906321b542fa821b02e6171c2e288270d7e196c2948c1f0e321aac185831d094912ae01988291042206c1d383b1104e14a46c98817095234d4080830b14122052019c5af1052206c410803307e72bac27f850f0dc637840c58caf156e0fcc2a8835080671c3401386d91052206c4108d93102e12ac409881f068620cc1808de70e1220ac31280330b7f177c64644ab9052206c410881f035633f44c3835100660a341a08b9e82e71b540b9402f88ae00bc3a280fd138e27e42558017016202bc4ba85bf1b490c6634b882485cb0c64172817b0e2d132634686930cc6367a230ca0318ae) (ReplayFast.packedGroup 6 0xa7a1ffc3ff053d015602a829e871f0e3c14f47f793520a7a089c113053d1fd66ea829e806300c414f47f39b360a7a3f8cc33053d1fb665e829e8fcf33c414f469d8d3a0a7a3e8cabd053d1ec63fc829e8f3f208c14f43d587aa0a7a3c3cc49053d1b5667d829e8da71ec414f46cd96960a7a13fc27f053d1b2e500829e8d8b331414f468199860a7a33fca9d053d19ee669829e8cef2f9c14f467599760a7a337cae9053d187660b829e8bef2eb414f45f596360a7a2f9cc05053d17be5b2829e8bdb2e1c14f428385060a7a2f4caef053d179e589829e8bcb296c14f45e394ca0a7a2e7ca71053d172e4f9829e843f087c14f421984320a7a10ac215053d087610e829e87630ec414f45c78cee0a7a2e2c67f053d170e33d829e8b8319bc14f45bd8b7a0a7a2c3c587053d086e10d829e8b271b3414f458f8da60a7a2c2c5ef053d15fe2f4829e8a3b17cc14f45038bea0a7a228c6d5053d10962f3829e880f17b414f43b78b5e1a02110c5af04410ed62e5829e863f171414f42df8b860a7a167c5c7053d0b362e0829e83af19d414f40878b0a0a7a042c57f053d01f62d783b6809316bc1da40478bc60a7a022c02701161f2a021c72f0c2100564ed8cdb0a05004e367859280170e4c24e40038fe2000c368881103ae0054009800b0a3a1fac1538042800714740eb82df0fe2021c0428047002a002c02280130fd6000c386833d05920a94021c311145a0d241258980800701f44028003002a002c00987cb0e5e012438181d70fe2260410188071a9e28bc714804280fb0054009800b0fd6075c3f887f70ffa0b442fb82a7057a06c4071835117960d2c4c0830d03f60a3464740438c920b3c2034003800614743fa40038006203c166831f03ae1ba44068803002a17dc009800b0df61be45e5807d010e021403589c90fe2011c02187f70ffa0a9c15e844f1302035c07181f9084a217c6c9898b17c613fc185828516be2c9c118880b0d82181c2728190884b075c54b841700fa021c04289c90fe201243fb87fd0a9e10944038d4f08a20a7c3fd83a90bb2394c3db8a110c1a16c218fc2d30fe10b3616887f08007075c40786e90fe2012400a800b00260c7c3f782cd0fd601ac3f680030f96304c402853f16490b363f8858f059a1fb22c7c0150026002c18f87ef1692075a18fc1d70dd21fc402487f70ffa00540058045002626cc66c84bf0bee136442f41d78fe2021c042807d008e01143f982ad12d620442c782c906160c7c2e781d7101e0054009800b0fd616ec25080490ffa005466c87870bed075e2e78045008e25ac00a801300160ab4164831f0fd60c2c043808500fa012416885f700d627244d98475097e12f40eb854907f201bc14c85e48b9f011402380150026002c15682c9063e1fac18582d10bee173c2f2ca990fc1173e00a801300160ab4022804705920c7c3f582d10bee0c2c2e7898b10bd173e2f2880f002a004c00582ad008a011c164831f0fd60c2c2e78963101517961688045008e25ac40880150026002c15682c9063e1fac401830b0fee17dc2f287e1063a0114023896b10220ab4164830b0dc60054009800b063e1fac38a86670e2e14bc509806b0fee1ff40a78aeb136e29022c7c7f1058e163a2f2c015153217da2ddc6e10fdd163e3f8808500fa021c3f985bb05961b5c40186cb0bca1b5414f8045008e25ac40882ad002a004c00587eb101a1fdc3fe858f0c7a1f822c7c0150026002c3f5807d010e021403589c90a9e012402187f70ffa053c30e880f14822bac20b86c50ff6134c4e68e151016163c40346c58fee1ff42ec83a91ca61edc2bd8c0a8c3b021c00a83010e120bcc6bc82468bcb0b443f645bb8fe20114023808500fa021c3f9896b0b761fb4166860a8b7716ec3f886b9008a011c042807d010e1fcc4b582cb10220054005801310be1fdc3fe87eb070a126406b89e08b77045c3f886d710061b2c00a800b0026217c0228047010a01f404387f312d6204436a829f055a1fdc3fe84e5077214743f581b10b762ab431e880b0fc20c043848cc71afa35e420345bb802a004c00587eb036214a43fb87fd101e1b8c6998bb3134a156c0f6866709fe39545ce451d85961fc2230c2bd01d6037454843f38e461c941f98ae105e60bdc15a850287e7005c159850305e90f7e6678de31be60d0214fc86f05a20a7a167c40508c10a7e1f9893b1b6622a414f89530f3e1cbc3a28955129e259c28e83df109e0a7c4a982cf1b6622a43cf83f312761d144a782dd06020ab42058bab0fce258c1858d7c8a3b0a7c4a983f3127636cc454879f0e8a25144a7872f12aa20b448388cd0b1d0f7e6d988a90fa220b214fc93312422334483882d1b6622a414f884f0a3a25142dd892f07e624ec488894f07be18f44aa45bb81be268c15e8a9904ce1acc4ee86c48a3b20b414f884f01be24444a78db311520b3c16e85e512a10a7e488894f1b6622a416782dd105a0fcc49d880919aa25142fd85bb12a2255437487390a3a223430e829f16ba309432687e6922336cc37a8910926720b40358932922322a44a98d1b105a268c4884951905a0fcc49d88090bf616ec4aa851d053e25dc5ae479f87e624ec416879f12a22234308884f1c52037c62a894492a30fcc49d89811c522a123cfc82d129e25443e8884f0f3e18444b3cb891119)) (q (ReplayFast.packedGroup 6 0x190c3da84e915b636140ad8152801717ec41486d910d6026437a88ff118a1b446d688a504c2100c44482ad1096232c06b899512a211dc005834e932b17ec322858116aa2be42d28479040e00fa1a7c33108ee0d3c24c89e309c9232e22782bd05861ab415481f904021be43b28af90c4a34e446d484b8132231426188ff10962e5406f88cb06a20954161494584e619b2480c39300be24045528207041201f4454847501e2126a256c099127a259c49c86390dea23fc46280850afe178c4078a630b52108c32b8a410a2a185c4a188890b2617bc4a28b550e5212b41d9496784060c5a4aac58306ed1b4e14e873b19921b4a404c047010a20224a8cd171a1a19340f74941872630a44dc849c9277021436149338762042a495c64b0cfd23a60eb87208b230fe45494411893a2b443008d60834f15e4132415385962292081c5850e8e0a7432385c10d3d027e26d809e813302644a840ff8da234c204ccd8f127e0d0c4a0809901fe054c42581a71286182c41481030c4a192c36d8938834f1a1c5ea8ad70c2224e4543888882a70d0c0a9860b0e1a069c49c82030ba2339412fc6251919054e41480df02a6069c62a8938834f2b5c4a141539052231447f863c81ff250404c8d8f127624fc07f834319ca250c305803302071c2446288ff0c7a100c4258301111103fe1a188c511fe1894325893901fe212c08189430c1618f4019410384061a1c1a18bd50cf619d46d188e3060a0cd43fa85bf11d103fe3258939040603fc4c0888881ff193c343859108ee192c30883010286051c1ce872d17ae03fc3fd858f11ae06542a540ff8602011472e8a671ad20e543b54099868624ec6c7893f1282026407f884b0206184418087530e12164c495893917561042081c93f013224f444482a7057607e44358451043624cc2f1880f0fee23a4312865b051e178434640ff927a03fc44482a7183a258c0a982bb131a0c3410081fb034d03fe04c893f0686097c3a980ff020624ce49589388207021c2c986490afe203c36585e515be17bc01f847903e503fe2c980ff125624e42bf80850d96298c0818d0c92572acc49e40ff8b26097c49e870101fe10445718938882319442bf808514c6345c081c945134103fe49e85cd0bc2176c47489390bc619440428a6301fe345c0a3810284bf053c49e83430e0618941478351172a20a4305859312aa17342f085db11d224e40cdc4db0005026612f870304be24fc1a180990ea5054e187819b0695026649e85d515c60a3c4b1893906a205d40a9820103f610444258709060222241868933035a02640508829140e37344748c7b125524ce46288ff191e06da208c1a31265069e06d8b6282a705d446288ff13020b0c15d888905520aac43584351096039c0d381530eb61de4135825684bf24fc49e85d5118a23fc3128ae3051e258c49c83510d1a1a4c0ba86490ca2197413980a11a2e139c23b89bb087a1044474825d04be25a426d81dd0402323c4144955851e2e9c4b1427591c61fd205ac1d70b0a1c8c390869f016a065419a827511320cea3f4c7e905e9254e3248702927724ec4a8cdad1149253e10180d7165d25161598996927724740358933947620a201dc03b01f91cfe159823d0e7d24be1ac82f292431144164491188ea163c36147c785660ad400e41738f8e21c2001c00302e504ae001812a9213000c6e4403f800600fa04fc003013d10d600184348c3f000c30f422580060892483c00317a124160018e588f77000c3dd4901800631d245ac00311690ffe00183fe8da7000c36948fd8006242247cc003185912ee00184ba91c7000c48248c38006230a466c003157522ee00188ba86e3000c1b8437780060dda200c003080122a600189e486eb000c1ba43f780060fda44fc0031201226600188fc866b000c19a488d800623e2441c003113121be00188e290cb000c44f485f8006220a3f4c00310c91f6600189c4811f000c04740838006020a3e3c2cb115516ee10a831e8807093420145158dd21be44f7822709de236a201c2a7057607ec15e8bcb138e0c3428a403590b620dc01a887086fb1304259436781be3142081c003008a040a077c00309061f8407788b4808b000c1a18043103a1c3430583f70802100c1b385ba80870114001806b0fde010c081c8b501ae26340814043808620fc001806b0fde0ddc1b88a410c4a22d406b82c303f216ac1be87d880870d0c021410380061f2c20183f708022dc41ba837702050d9e26b817080871fac03587ef10de010c4c6887c8087000c3f5837506ee1e8c1b380430c7a1f2c081cc4d0ffd010e00187eb00d61fbc1ba83770f460d9c1b887e11cb2184445a888d10be1d144c4804309a600743f487cb0f8e17843ff84390d86040c228488d8fd601ac3f7886f0f460d9c4f0486f8006035c45a484f8b0a114410d82ce86fb000c03587ef046e22d2081c3a9186a19846438e0b00c20c4c6a885b70afa040c10787930f8a1d6c21e837c905b1b8c26c48238cf20ca439345af8d5a1bf214fc5af149905ce0b9829e8dbb1b7414f481195b20a7a407c995053d00ce019829e901b285c14f47b38f660a7a405c9d3053d20264e7829e860f16bc1834487890e0a7a0f9c1f3053d201e530829e8f1b1e3414f48059a7e0a7a401cd4f053d1ff64ff829e8ff738d414f47f998c6) (ReplayFast.packedGroup 6 0x23ec10d8487169e12c44b54155979e065c217842b0aae245c28888f7085a05544218251113a1e6c410846911f6128c23384aa84a300942c2829d19b6220c2fa891304a22202288c3bf121e10b42158511120616e62ef8b3a8a230efc48780250afe13f44898085086210ac33b85a5121618942f0868a89fb142c5ff44ab885e10ac2ab8bcf02aa127407b884288d313146344411885e10b4215841100162ef42ab8bcf0d5a1aac0aa84a31086373447d4411885e10b426b898911f6383424b43bf85b6208436c82d9077d0096012890f05b6009448782d9104200941dfc89d004e022c48b422b894607be357841082ab055415e4025916e0f94217842d085607bc35886af0aea15f448184ab122e0efc005822b11c217645c788fb078a0f2c012846912262b5c48584fd07161e943d387570f9a0fa41f2842f0856155c667851e88d30de4217842b0aae142c47b847514e908ae1df800b085e10ac11588f708d2244c285855688d308ac47b84fd08d2242a27ec3bf001612ac218842b0baa2ffc348868b0a1618944898703051e2f0a115c1ef0aea240c3548573086210ac1c984fd12161754115868a89ff313444044fd94f2189432586f912250efe0f785751206144448584fd077e13fa2dbc4db12010efe0f785751206144448584fd0d622b241df882089fb07bc25589170afa1abc35888b700ea10bc216842b009223842ec8b8f11f61b3c27e88f705760af45648cb7079600a44f64511886210ac2ea8511113a0a3c34845118baa07bc2be86b1086210b416b88210b6e22dc03c82bb089e13661008df4895707bc3548bbc88d307bc2ba89030d6215cc4c889fc87c300fc2d241ef83de240c2e8841083df07bc48585d5082107be20885d911c207bc386874b07c20efc56043e190420f8444e8511042d0f86325874709b2313a0f7c91703de12ac47b8469146507be36c800b0d9220843cd889d122e1cec410800b085e10ac5ff855b032e06945f588431226220c285888111ee26344b9839301ae18940f743bf8bf6137c480805f08ae0f8403e83bf122e15ec16b889c8af71b8447b43bf88ae1ce45158865077d144603584ff895623da26cc1a90606220454b88428957294414a807c882310b421885b0870b2f3c5a6850f19390c6e0d8835113160c6c2618b4c863706c45e7850f09861422174cd1d12450ae6468890b09b1093e3168a30842f00cc10b80271519085e67c80338c16002c0198819116212ac27f88af112e227436c844f00460e1406b80e305720aec0fc831b10f22ebc377826d040607ec4538c8f042e10442c0864913fa1d4c3814217835e225c2738a670eba0e4c174889b0496093c221821688232dec686865108210c6e305800b0066206445882b9057613fc457889d112e008c41d86d906350ae61c280d709fe00cc45784ab0c16206436c86b105721a5c38c87531bce1c2434388a70c4a2c046cc859a870b13fc01988af0016182c44e88191162225c011883b0db20af416182a710f20c6e1808de71c25008e2278367152e037c0d282bd02520b0c35682a90046077c5238529142632e46c2831a83bf20046884033801600cc0d88bcf03be0e1442b88dd01be27821c2c1df001600cc0d88bcf1bc2262c1a8844f04ce0e1441e8de906ce037c2508129013635c21c2c00b0066056e0d883511316099c6f08bcf02b5077e005803303622f3c27f81df12c223646f0898b06a2099c0adc15902b5077e01981df11ba002c0d88bcf0db210a4201895b0696225418583011bce1c24663894d0c8e355c4c782a51af9077e005803303622f3c1c281df0a2210a46f0898b06a20c2c133815b02b237a443d88d110ba11d436b8301198e0ab43fc8d7d0f3914460058033029e13fc0d88bcf00d637844c5835104ce0a340ad87790f2a1dfc0ac836b000e0dbc1f383ed041e147c2dc87110ab105660d88351051a2f3c4f080e31cc500ce00584ff0c161b6440d8833104220d40198d93102e056440983010e12379c31286db10550566305800b1036208441a8d9313a200cc0d58c07199e261c5518de102b2099c288828d13761d8463386670af60d0460f82010ef513fe30587f50fb220d4410881b001620a4575835109fe143c2a881b315b632bc64248299042206c005880b95d613fc2878de1156d1f663fa806b0fb20e1449447d98016182c3fa81b106a2262c13387d90dea1b64405836d06de0f9c1f683ef11ba0cdc6f48e39062a290443d8475054a217431286d708520a3466a825511a22fdc16185fb01ae10446958b1719820dc2405c00b0fea06c45e7882d00161fd4210c1b1179e10823fac60b116222740058897105a20623ecc60b00161f6442b883d0016204c421882c8fb3335c67e88348cd30e4c26d87d88a63005c00780fc88b7116c68f87f480e701cc42f8168895b145c676434f8b0e085440540998c0229ca000c52f0bb232bc52086430f6a1e9c46d87890ee214c41d48099020e00040a9c38b149502661d48c65094e19a43598b1f058228d2005ca3b001621ac169893e801720a4435809911fe2314005893d0c72113c2618139148232bc37c86ff12e624744a186ad0dce222419882bb0f6a0b2c0fc820103f61034452876516d21754256400b8132002c66a8938801720a4435809911fe2314261800b12861b8c5758a41195e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6400d8011008903f60a780fc80f30c2c5c1407789ea1b0a03ac4f90d8500be33182890d21009600187d50fa61eb43e283ab00c1000e01283bf121e01d4481843100ea240c1df890f000623dc216842b005e16e4470402f80ee000c47b802f122613f422b4077805e01dc470862d02aa179c33a88e280ef01d448183bf121e000c2fa88f680eb175c21283eb07d20f9403c807700ea07bc224858f0762173c10a8137098e187448b85ef097612cc23d847d06ea1e7c1c841ef800608a447b4155805e04dc0aa838f0c5905561f5807500f20f941f48077077e243c09b8223121607bc5fb815511c2000c47b802f113a1d3c03588210452112401283fe844700bc25a862c826f00bc489800309fa23da001c57b0bae13fc1ca8003026e23ec11186bf005e244c217842d004a161c04387a30256128c4108cd7108603cc0a0835f1385128e26d899a826f130411186bd004a161c09b85ca8447128c4818223086307bc4854223804a00bc489842f086234cc111891689ff1a7441084ff17fe000a34ec4a3120607bc48580250c3a245c001879b113a1f9c43144ff800600bc489851309fd128e0178913085e10c42518d33122d13fe68488428947055447080250bc607e4042842f085a0a5447d84a31302218c23384fe8007000c30e8917096a1a720f7c02f122610c421586330bb61a2a001c02f03de0554012800311c2242c22b86c50bce18b2362c02f11c6135c31643d988ae066c29c83b10d8a04ac1ec472f89ea125a0f7c5d70d3a07bc364c4570a7d0b3e23a896c8457117444641ef8d3a00bc16784bf0336243c47d88e1076607bc481822b0e96245c24388628457177c11541ef83de021442788628d3b242c001c3eb07d20f9403c807700ea0efc0aa8025121e23840cd869d17f6176c0018bf68d3b05544708025005e244c1f583e907ca01e403b80750c4a18cc5fb8697884a0214512462d8e96245a30ec02f0e9502ce2a080b30a7d182e29f84570c961a5426886b90e4108ae217842d0455180e22b86a683df176421781ef171d17d6216842b0b71175e0aa88e084a3161c10a82508af70efc4874571811e21bc2b6c5c70d49074626f81d10a7909b6377826c85cb1bbc17240a982aa02a22b5c3f90bad000e2bf80028ad30714301407f80fe1eea267c4cf1265159e39d882282271d1c089454f8a9e1d42272c54f09c915962a787528ac7153c3aa45498a9e15222a3c54f0a8d152e2a7854a801715a400545618ada002a2a0c56b001514fe2b3800a8a7b15c400541cf839e002a0e9c1d3001506f60de800a837f06fc00541c18382002a29cc539001507460e8800a8a77158c00544bf897e002a288c5650015132e265800a898f131c00544df89be002a22ec45d0015115e22b800a89af150400544d58a7a002a269c53b001512ee29f800a88a7114c00544b58e72002a0e3c1c70015072e0e5800a8963158400544ab8e9a002a234c4d7001510763a2800a88231cbc005438f8e7a002a167c4d5001507360e6800a84ff1d0400542178e92002a0cdc4d30015044e3968745042d01563248a24805f05544708025022600bc01980550722066c47b84770fe6218a0cdc02f004a0554470811300aa0214281819b00161d24544870711020c0c1538a811085066e217842d17fe31b428688fb1086163c1d883030e0e1cc43a3827e80ab0214281842f085619245d58a250e060c0c47b87491086002c2868556806719442fb402f82aa23841df890f113a00bc005879b1042017c01980250b26044c281842f085a066c47b812118da210c47d83b100aa133c1ff838f070217bc30889148337140c0cd402f804a044c0aa88e10a0600bc39789170af6134c001402f804a044c0aa88e10a060b3c0178917000615ea017c113004a0b3c042815511c2140c38685e9005e23dc035882110ca12ea1c8c01b003200443d142cf82aa2384217842d098e134c47d8c6d11ed044e43182cb0226002c44e879b05a22082089c02502aa2384281842f085a044c5de88630d561bbc228821b0946220447d82ad0762131c128861d14be1a7404387a30f3e241a128c58f07620b3a089c15511c200bc47b842f085a044c4b8815511c200bc47b889d00d6208402f84df122e1cbc01285930a060ec43e8853f143212d41c085ef083a0e4457f83351229044e0aa88e1005e23dc48b872f004a10bc16b89b50596044a0aac1550c4a0efc487825108210556234889d077e243c20885e102aa002c5fd863912261d243814469877e243c20885e1051e2f4a208c15500160ee4012890b0b0a104448b81d70e7225d43f683b3063e086433a808e8823242c0aa874b17920efc487815500161d2c217842d08562fac48185df07960f141bc837f11ee10444c4882111f6128c25482030d66046c15f4155877e243c2a781550e1a085c234890b053a1d2c5de8e45179e1d1c377830b032e0d9417f888088d30944312874b177a1bbc44082ff0e1105561df890f085a10ac0aa837908d2242c2f083c488d3245c1df890f004a12ac2ef8469120512ae0aa8379085a10ac1e24469810a088e3d9886282ab245c1df890f004a0554481857f010a16a4365862504a2242c111880884a317845fd4155877e243c218842b0bbe055448586350d15055648b8155004a075c217842d0d660a9c251888110c6) (ReplayFast.packedGroup 6 0xae2287c42110e21ab4435892300ca2344300839305a220bc39e86f901ae189442244218576054e21081f910d6248c0a988ef0c020e4c4bb85ac82a707e43a0885110d6248c2c6806511a21bec28786f90c4a203c2ec889d105e03dc47689310c1e0ea425187a70eda08040a9489d85720192210c6e300ca23442108b468e830194468851303561bec1a889870dd21d040c089928afb37c44984065918a22dc4358923113a2144468857d00ca1be452086ad0dce1b944ad82bd05761bfc06b81f907fe103420987c311de01241e283a9126212fc23a86cf09651f0e300894080cb17342ec8d2b11de066c4b480650d7a1ebe10387ba8afb231445b886b124618942be85cd0bb223bc0cd89ca8afb18944358923118a22dc44e8851153e20bc22788cb057a0aec06b88db0afa190c3d7457d83b215f40ed80650b6a066c25f88ef075224c23d7ca9f105e21ac44e88b7118a113c46582bd01c60aec2c688d10f421d7c3d787a90f861a7412a82c10dce0d441a486fb035a179c08c811f09d613a4226827304de12941e68dee91971894491885111a20a9c1548a2710e2223c20b88cb0c620ffc27388db11c2081c1098e2b0835238600e8065162e066c4988df91ca5236e104839f13e9232e31288d101ae03ec07982c3003a07e4109841b185e0e6400d82010c62139c316406580ca241245bc86b113a22dc462ccd5128d22de42886f5124623442bf80851a5622943128a410dfe1be44b9895b0d5a1b9c372888f05760ffc3e381f9081224442f18657076617ba452c5e5003a11e43f9887089bb0b0c15e86ad09b9227654f882f01be0af435682c3034613741a8488d858632bc100862c9113073c0df808e8c4311e41ba41398c4204e23d6c50b0f59220e168882e910329643ce486b80d62d1a432c9810ec607ec3af885f09e9218e24186e090bf0a341438228909715842a0845709c5210e0cd84570a7920b62558d8a905311e436a482388d2266a410c14505ed202e1d38e0d1b4d16ee042857f14c616ec200409984120262404c0850b4d1fd628f8558812f192c38440938126025c2ad47ed8a5238023f3c7091b8a0bca3ecc3e916d902b605680a707b91f4608987d08fab16042fd83a08fa31c0c325894d0e0e0c0454388948257276409547c9822615923e2c2d110691eee30089ea8c1f1b9437c860d8c1e18343c747b9893a066c1d147b784e21a123dac3e51bfd00b6016802b0585188665b86208f5b289c23047a3855e0ac43e541dd854e0b8c1a4834b13022634227826303ba179c014875e8f3f219c3cdc2d104c220923c7c5d918b5133644288bd080613323a7c74f06911e060f788668ef7072c04745558aaa0d423bcc4d304f51d9e1658866867b171c0eb833c8ec70c3c61f47618672135c39244b3897612ca3acc4c70a7d074e0e081d3011d1d5645e863c8ea7193c718475188221c1a3a6c4d3117d180e30386028cb31b3c25d87248b23022c16d882480bb017411841ef88a207ba039c14300e515e620e8bea8ae313dc2a4452d88ae12ac0e981c10ae1101e57c8d9087b311dc4b4437d88ea163c1d8837d080e0f6213dc59311d107a61ab8a3f02d903265d5840b003101561c9805514ce006200ac0d7022e2174214885b03d214b417f814f0a62008c15e8877054a276c398827b064a032457080150e4d14b606b81e90852216c11a8837141603ec1818bab08162e4c0a18303087235aa11ac74d0d0e259443683ad046a2cba1d6c20310d908d608b80d70db2217421480df10b620dc66d830310ee08d410181fb10da1e842058bab0f5e1c245c9862514ce27641bc839310c213942f08441144212846bf42358852216c06f88370606035c11a8d0f10da102c5d58b930b22057211ac0df106e10a442d8cdb10ee035c3438235094214a414488610ea221b44b2874d075a106632c859c8513045c06b86d9077217842208c7109ca047c4ef849e846b037c41b842910b6336c43b84830dea036407180d710ba21a423a8ac5093a21841bc85e108820f141e683af009e047c3d58a9b18e21dfc3ad84e90a5a147c3c08419082e0a2411a43ad822e1a1c4b2886d0e9a1b6442e84a109ca0ee43a988750852080c06f80e310b6165c41b8cdb0d5e15e443b852907591d4e4b3886c8ea302142f18393084a00cc02a8b93135a299a3a7c35102ea18e4346855504e604ca3a6c63510d91d2e67789530f39093e32d82cc8007000c127450980061422011c00300451d26001880a8003000c0004461800611823a2c003123118f6001863c88b3000c22c43df80060f7a3a0c00314f5145600185148807000c20145558006155239ec00313c11ce60018a368273000c09c4133800604ca362c0030f911a7600188da8c5b000c4bc461d8006294a2f5c0030bd517d60018c848bcf000c5f7425b8006096a2ebc0031b81172e001878e8b73000c6fb457b8006319a27fc0031b0d06d600181b489fb000c6c944f98006378a0dbc003036d13d60018d5e8947000c64f447d8006323a224c00318e510c60018c30885f000c615442d80062e7a215c00313750ffe00187b687d7000c3ac43e980061d8a1f2c0030f890efe00187b88757000c3b3439180061de203dc00300f50d7e00187b48453000c3b04223800629aa0f7c21b0fed055610b870a826f0b646d4404596f6)) (q (ReplayFast.packedGroup 6 0x1eac3e680a7094211d453a8379078a0f341d7804f023e00bc54d855b08fa13a428f818102f618ec55482e0814f035c45685e1088220641dc88a309ca0a244ec8499093e14a435c8379116206541e283a9101d01be15383b9029e045c6e688a307662f84037898f114d01be45688970de622ac22085e1057a0aec0fc802903f603b405d80c11bfa28a41d488b10b26203c12787fc803b12742a3849e8027004c0ff801d0e120b5c1dc8a0b0e8606ec0a689fb06ae2eac0648d0d028222d44ec84770b4616843a384e504fe05bc03780ab014e0b9419fc6d712150b963128cdb046208540b98a2110ed09fe1b08a0a819327ec5d58a67093a032400d83748377108c2138a1d093e15a42a3414d8772282c3a389ab0e8619540a6849d093e11d416b84e4829b185c30d83b914161d0c66d876b074605bc0b68569001a06ec47e835b06c615c40a68d81159e1aec3608c47134e139425e80490505007600982d901e603ec07b80d70026336c0ff83b904fe0dd43e58377120a13944c6887d1202351400e8625144210e4488427f81ee004c0ff827f14ee1c24383874702e60b9415982c7129233dc1ac8d7c85cb2244163c2cb002b005440a427f81ae09fc54382031122177c59786250c6a1c2c3a3888e84ff035c4808d4502e618942ee8ac28427175c439401383fe004c06b88d503d2229c1ed8203150e21e46a28625165d07a6383824b0b062f8423b87c9131a21e46b1871b1c65004e0ff827f06f20b1c24c87090e0e189421181130dbe22ac45687c9088217841e283cd0d261a2c1d3804b050a196c1c38d19175634344fd8c450b42167c0f48231123205041d487eb1146084c2628012858f0de423b87090496189445383db070d09fe533849d093e1af435c84750e121c1c3128b010dbe110445685e10d16196c12588a704062d443d8821b10b5092e2058bab16f507fe2b387090ea21c1c13f841d115a22ac2f0824b1756229c3128203150e15dc2cb859d10f21ac41bc82bf01ae12742e486b91af207fc15c818d0436086419f424b8e0e1074455827f115a178438486250496102c288894f114d092e3838751116209fc456841d11561c24312865516f611dc12589d9120a035c4d68583131a21e41598e331ac61cfc6be84d5058e0cfa125c4770bc2225c23484b110320e7427d8879026a1bbc15382e517720aec15e87bf005207ec125847d088a1a4a288c423084e127c288816e827b039409e454788ea1392190c32105e9063e27b818f0a8d250e31286fe8a5b1d1c2968842928307e43e146338c66176c64c493f9112002a30ac475097e12621ecc19b07b1184e30a8612927b01ac0b140a3814617aa49cce2701ea23322b8c18f0ae1241e3748977120d24ce2088cee923b160c719424f8c4a16842cf824f0d1524662c982cc832b1894380868b0cb61c8439181950a8d245e37289138dce0d7a487c4ab0c05242e1578cc08acf085c38341d38e76159c0e98560920f26044c681f901ae27d2313c73b0c4d240e20887029203044c30848ff91ee19b247dc4bf18d123de1398269069123a62d888e90b6923be3ad85b10b6a1e4c474c271041d23862fd86b908ee35844ca8d0c919711d436b84bf0d86160c48248c58c92351245bc44f1bea0aa465947bb802e160c1038213185e31343dd873f12d611d41d981151006064c1db8b4e8de7044c5f544158576333464682a9055600b420a426397960a9c15e80d901c62a640ee86f306960d240d6847d0eba098a364c5210a52066c20e86c884a3140c12848a58b061eea3fcc4510ff1227625a8658910703cc07d83f68a6b0ea472984a7171e0f940828534898311dc26843e387c6130403e4111822212fc4d9486b89aa1582422c07509f5175e16888311b6a009c045895e85cf134c2b0426384c60b8617086ad05cd13f61dd855684db0a9c18886ef09fa1c5c13685d68af71bbc1888bdc881f19844b1828f06260c5434883510d1a103c050862b0af637ea3e3c6e111c915362a6800a8f6f09c4336474198121edc632472f8d5216ca2bec3a90bb23022287c8db11690996708892482a71a0c3d84021968e00844688402804321c4015802112b2223c28782650e062f5c0a9885111a218f4441450f911e054c428802b10d6248c4688469105e037c31e89a315321366143828d08432004111426580422564435892304ca251c2b783d908ee2764477849709c2035c2cf87c70d8621c44688451189a1b5c4ad8931057a1ab435882a9055634943bb84d905850ae6043861712221ec2132c86b12460566312820307f9054e4358923005600844ac83010e1218940a9856f17b2080c0ac819b1b3a32320acc20310d60ff44914153805600844ac886b12461844180870907f2101423b8d630caa12c439784e11cb6167c3e38e3310e20b1c6be40658dde0c440ee402b968e00844ac802b11a206c41a5873d06a2099c06f885100ca056442f40659bc21d8c4ad888f086a21c2015c9470042256443583430db2080c543898f111e0a9435882a9055621c40158851060218446a285650c4a0cc4646859b1af2177c016865508120992015c94710e2315406f888280432314032886b124623440a984210d5a0aa4155850f11de1bec28982c30df2035c31288db114a176415c882f01da23b401580210af90ae603284210d5a) (ReplayFast.packedGroup 6 0x15d42ef85990752177c51a8aaf0752177c2ba85b104e207f400181570c6a16520abc3a90aea177c2d88595078a1df43208431047217aa0a6c41d0e05029605285fd06a1029600185750772024c1a8834b051e0a340528157126223040a6893713e20c4449a8887083a184431e8848829b0c2c001814d096a1c9439184d30ce234bc56a858b1269055e185828f00060ee402481570d9e12ec0bc81e3897e26720abc28d051e000c1dc8157125236ac0f141578aea024c00183b9085a27c40f188bd02ad078e0248021097e11d40f2841d03c5079623a84bf0b1a13440f1c8750dae26cc0808c950245029602481e3102a0c2c052886909961b3c25d899d02f3227449140a5814a05e443b41e3814a0b444128827017e1b5c4ce84bb106a05e6216815784062afa05fc825097e209a052c66510b9024e2ef8d588007000c4c381e5050e000c0d585df03fe0e0c1bd83691c9215d404981e31bc206040bc855b07762dfc2d880a516a218bc1f287dd128902960fe8253041e37d40ab8793017e030430983e48127177c2ba8235014a024a0f1c1ff06d20794143828d04521e540f4837b03c610aa0f4c5750bbe0794146828707561f6c00181ab03fe2dfc55785b30776092c2ad87110a6d0796551800281270eec2d840038bbe000c143857503d1000e0ff837b06fe0da42ba85df012616c42d983bb00061e4c061855d046a079428f87cf07d2078e31781e316a1079631f8a6f03c707f410740038bbe07fc2ba80930b620eec2d9800307060dec1bf836903ca08ec3cb82910d6a078c155875a846b08d42ae4291852211cc0608c548477177c2ba81ff06d20dfc1bd8003012616c41dd81e50b6608ec35a829107ca18bc2bb41e58efe07941f286e50dd6147c2ae8557033e13fc4c1429189e213ac2ab423b83c6083a0f2c4f309da155a0f0c52518c1024e72481ff06f60e0c04983f10496067c0d980c30d0a11243cc85250dda1c5c1a28311040615d411d825703ca078435a8b7f09d613f2125c1ff1c920d2c052c5df04960fc42ba82890f2a029434287110e1e15642ad84eb07761ad45bf81e311d102962ef85750a4e02942ac855b09da13ac1dd86b503c62dfa144c7df085a19b2125cd3b088608d6274855a814b0604052855a8187067c0d98390812739240ff836906f6030c1bf82350c5e39242ef857503fe0da41bf837b018608d4333800316a207f4049877f0a3e0a240cf824b0ab10a2669d8667075608a43ed87950a6e155c052c3bb11d1024e3c987d3051214dc1c88093051a06cc2218cb901490a260cf88e90776156c125c181069508d61f283e9046a1f743e7828d0cda147c6ed842a818718fc4f886f7195e1ed2001c1ff06d215d42ef83a915ba030c31f8b51000607f43ca88e88187177c5578575075216c41388add03fe0e0c1bd837f06d2030c146824b03b62d4431783e9077e148c3e784ff0fe9092e1d485b104e223a46fa879708e201ec11cc4a702fe2e3a061c5df155e15d41d485b104e22b740ff838306f60dfc1b48e49046a18bc5a881fd1bea11c430980c3094d08d61f283e9077e1f743e784ff0cda147c1a68d3b0be907fe2ba85df040616620f4c349037b09cc70141a791d2292c3b78796829b1b443678868816b19d42c981d70b0a02d4041869e81931ce437c81f50d5a080415d406f837a1dea00ac01300de005418180c91135036655988aa81930c0c180887914ee03245038a87114d032640c8a870e32250445340158026005444d82cb10c1005638380d9023e01bc00a8567083a1c2445580c9114e19542ed86250336080c20c82030c4a235442d8b51055e114410e82b88193159c1ec824a802b036408f86d900de005408987c9029a0e4c06480d703d223520a6c8ab00de0364384811f0caa186430b861b114e1c24312885b11be1b440a681fe802b036408f806f0e8e069c00a87090caa05cc384861b0c2e18643128cdb04721b0435c892f158a336c0ff894d10da222c49686ef0a52202c5d9821b076907fe11a8d0f06f2342424f81ff04360f5213fc291148908e6562849d09320de41ca84db03fe2b3c47c86c308a208d44a6888b125a19843778c1e846b176c1c341ff846a205200ac1a70e8e03dc0b980150e8e05cc38486250caa186c567814d81ae26340a6888a834f1d1c0b98393034e03220ddc2071149069e50382c681b3047c037801308aa06ec40c87070812044c45587090816189445385db029a080c1c380d901c6069c2cb41bb88aa159c1c68a0b0e8e06ec165801502e506ee1fd83f9093a172435c8361110105362ed8ac2823f117c1094013802601be3b388a08027004c180830310f201bc08f881901ee11a44ec814d11562c040cac1130e05053640c846901ee127c4ec8dcd1146208c1538897029e2a1c45387051a1a03bc32481d90e060af415d89c10052179433080ed0176354208fc01306062f840378303060221e415388970772053c4568a87114e1bcc45585e1057607e40fd8201057a113c06b87a10f52185445183b3029a05ec08f83a91006216a0bdc2a707e208e437887bf05c605e43ae414d914e0de41608ba314ce10245bd411f878a0f2421e811b014f10c4253406f86060c0443c82a7112e053c37a806f10322f844568a87114e1bcc45584410bc20af415d80e301b207e40fd875b0ebe))) (q (q (ReplayFast.packedGroup 6 0xd021dfc6d10ec10eee1688836876f20dc0ab883b00d60ebe168881282b3101424087f880fb056403e81b1075d01f603e894d076e33544b0407d90ee01f41dac2cb116101f60ac81a310ae0e9c4af8877076a24a403e83b712c21a1c2fd8d2b077e07e410382c30c42241406b84bf093a0de41dd43bf90ee17ec0ac81a310ae0ed44948d2b0f4601f41db8961074e257c34383bf0b521af42c18a2306ed0efe0d1885706f2232c1ddc19d035a23d449b83b3100617641d4860f079204743a043b9840e085411843b782b21f4442b81a3075d05fe0bf853682b305641db8961089e363465288dd01910e1665781f507090ede0ac88dd0fa2215c06f8a830e7a22c2064c0c9195e07d419384a282b3056449483b580d60eba1acc5c704321fda0cac4530bfd05661d78195129a056447a83a712be237408b835108060a3414388950696341c1118801076a21dc45b80d70c4a192c326864512c2010c37c861508ee1aa41ac87770fe50ed61d3895f11ba05f44008877116e035c15688e10c2a24dc2be87f2832b05641d3895f11ea177c1018ceb191a25843128194875f2a0c458415980fa25340cd83af12c2044c0ac8702875f01f466a894c80fb066c22b85f9072638141ec829514ae355c03e864d0bed0e9e16c83a397c20d8e1b186d9004e2a2a1d0c3430c122c1401a439585a221a21b1c2db06c50e3602183a10a8628321c1c33106ad0d8e16c8be10db2022c2364361906601ac493435b903e01ac4724359926a1b8c49b40438036010a1abc85b10ce01ac40a404380320044021881c869b108c24b417382e639440108956864f190c0fa891686332bac15e8ccf0a0e1464169c2a911190a0614083b685731ba44b986fb0c62190c11384ef07fd08fe01088aa84231624108823f03ed09d6262847518d2266c270837080bf18042db40598b1e133c1d8805f0a06094402c88a883271bac32f40dd86d60dbc2da40db915e2c0438140c18d7a2dd433440bb88221d2a052c1071031014602882d31061014658180a5105e0c640288817020e20d405d8435102502ee052882f15560002052c107106a014440b872d014a2fac41540a5820e20d419887230cb61c9436e80a50ba215d440f85b3041a25ac0c988e30c3e181c22d81f900b9014615380011036014441282bd01ba03ac4324051820e260415c882f0632000406d8275020e260415c882f011a0a9c15e881b09060c9c0ec802901da02ec06081f90ec6242c23a828f104e0d4427a84a7094a22943b683a70aa6207c0288c7b10050c9e4098c6b020e00044c082b9105e0a9c15e8981005207e440d8203051e219441580b90f86143c40f862515e10ae641a872d17d62bf206dc2a70002206c15e80e701b6219213ac275105e17542f085db0436207c41585e310521fca13ac107106a1cb415c882b014a174440f867b0cea09d444c42b9820e2b5c41a40018572104410b883500022062172c4d31ac50ae615c832705ca20bc236883112a60c62193c819020e20d4172882f0e06189419385450683134c1478aad12c6065c18585610e4e10ec690432788da20c4172882f0ca20c66559882a85cb02d441a800110320ae61658814816b1074383814d0c9e191c2a284d3016a107417388150da21c84392867900de25f205ac64f0c8e1514269841d0d2a1c843688814800717440018203082902961728833014a02d415c800310310b9605a85d919d5029605282c199aa20ca052cce50572206405a86d10c8e193c2a284d30e42196c34a8561032e02941d48aa6857302d4193862713ce196c15c85450a86209c56b83a9154e20aa15cc64f19c909b632d878e816b1b4436e881704da20cc3748977016909b61dc826d0766121a136c1d7137e02d4323864f0a89041e40d810702a2205a083c1071066000401386d90e1a0d0c3e4861110260ae441586f305810646323864f0089041e000881b018b02fc37187490e8a13fc1a840bf8dc63494189831c800320541368817055a0b9441980271482190c312818b105e27c44158caf0dc61bec18c8483103623842fd8323103e064425f80bf0766200c00083a915b62e3c2548e53062a031408387890d39064624b84990322035c15582a9058607e41008af9191618b2191c19b12d109b640d815182a209b2172c2e5105615e441783231036258c55683130622205c6a2881307be13e40fd83408647009c18c82e5105615e441783430c4a19243288045051e258c23b83d90622207c40a88170bc20ab4346866108a224ea172c2e3105e10743818625004e0c641018c8d07fa177c0cd881e85c72acc0134135826a15ea099ca411c9a18dc3148313062a04cc5d98aeb09d20ffa170c6d703c50b1e23a84790c420ecc36a88a4858320bc160818b10650b0601386d90e1a0d0c2b2881b0582204c308826d102d0b06013814f05210ae641a81ab10360d446f0834b06260a342e540978e0e025c2b24291804209e614784291546204a134c8b112b610a441a42538d2609a4345424b86462082122c3cb197e0f1211dc5930da5074622b81d084731a042e0858f07660c7a11ac01b002200641b9420f904e01ac48d41ff8a5638220fec349051a32bc2dc83ab19461a7435183be83d3115c25a853e83cb2264392417995c2091413c82de82af0b2c41b4095952e0252049c5750126) (ReplayFast.packedGroup 6 0x5cc04b828f066a2ea417b41b9860208bc38481c303720902141caad02e5090612086550d761cb430f4241845e071c0dc80f50d82045c03e8163093213142a5839d00220e6c2e4422f92120c2418b822f0d761afc10c858505bd08be11783171212090435f83090c461aec10c87f70ca508be48482410d7e0c2431186470c920c5c0e181c50d76045c0b982190f620b7c6e6851d045e01f40b1830d1566229a117c335045e0a0a18bc90904821afc18486230c4a070c15686bb063601f419a8c2106f61cac3248316872f343c453437b921209040e1831b00fa0cd40e386bb0612308435f8623038a0ab416d8625080a158c4ea8317862e21ca18dc90904821afc18486230c4a10140e381c5022e0b6c18d837b076a27540b18396876b0c341bd8625072e2ae449383af924622f40a54397915e2d14450437b8c92191c0b188a71a1e22aa18dc4050372071c386854905b6242412086bf0612188c0e282ad0d821aec5ba80491aee0c343128405142a275418bc6db10d90c2648481c50ce619f403e8309055a0c3e42d8867012221c2186c02711590c2636082b30262241216ac41f0ca90b1e1d48c0885231de403e427980fa1634241893d166109a60e3800e84c7144c24f80f781ee003a12fc00f0c422412102c25f0e05027e1c9809f01e211e4621410985aa175a03ec87714fe20d403e8109059609a20b0c8030afe086c04284510fe6298c163410994fe20d403e817302c221dc08483b511ba100c55688950346093a084ca7f106a01f40b98161040a21dc4e0878b02121e8c13c8263001d09e641a88dd0806258c44a830b060223146be840b0085098e06f8a971532268c4008267044504260b08205138229fc41a806b1252007c131800f01be35ec084426384120e7c5d180fb14ce236c02187010a21081643b87c5129a2a2c102895e849f1844007420580fa06d6559817282132374227875b0f0a01f40b980df150622c40d1878b15320d44091880104ce10bc084416191ba2584545895f14fe20d403e8173036a23d42278c8102c2253418b86330f0608141bd891282c3258446e8161027224a20b0c161001e06d443b824f010a15fc4018a6307661e8c465424f82c229fc41a807d02e62584545895f036a320447a85e1049e120c22788dd01ae038c30a89370752028437d83270dfd093e03e817313ee25820b0ca7f106a01f40b989611902237406f8ca3121a0af4161816106bd06d653f883500fa05cc545895f12c221dc0da83b5001e20d44b3894d11ba01ac49483970296178a0dac96114fe20d403e817312ce25343008a83116201ac4948d2b06461af43d7862082ef05dc0da41cd839a003a0abc379170a093a007c157001d07f610b870282a71a1c33787770f6e1e3a00bc44f09720322007c1fd002e21340a9885718ba214c4f88855001e343c36d88510c4a05320fec017109a317442983b71076000c007415398ba214c00b884d001e1b6c00b884d0c6a214400b884d0c4a18fc67288548297175405dc28f0e9d028672983ff081a368200bc83d1076028400b88510de62154657831b02a5028600b88510de60c2441d883d029602841a4830b02a6130c0d685e7085a0c3405d41b7836e07ce26182288297005c42886f3061220ec41e834b06a2052c42f84c302a70eec409414b86160c3c18a80bb907220dc42b84b50da20fca050c83b002e21443798855107a0d1441b8029033a0eba014c28710be130c0fe401798ba214c41d83b7108e003c41e85d5051e258c1a8874f032e05d442a8017005218ec31580bb0e12240c18288570cc2103c41b869110920ab405084750dae23ec2fa84e71b8502ee41d83bb04f100a60078c5d10a620ec1478351032e258c0ba883d0baa0edc3a78855002e211c346866110ae240c13c8af100be210200bcc5d10a6175441e86250c921944346869316de1984331865d0876139c42b844708220b9a007c83b076e211c62e8853107a003c00b81f9040207ec101884d101e15fc04285e30c4a298c42087e101721d7c014828f12c617841a886930d1a05d40508273045100a641d800f002e07ec41e82010406213404283b7108e15fc53187e101721d940fc880f10a22f942038855061214540a38838802f317442982bb05861ac406b802910aa005c4268ab310a2044c381884d076e211c312864f0c8e166c6cc8b6e802f3174429802910aa0aec15582a9054a0b0c00b83b7108e20f449d84770c42007c1cf8a4301da19dc08b885105221e2c22c80bb10ad00a615d86ad054a005c1db884719aa1be442686250c72021442886c3008e19fc23c83e0802f114441b400f9076003c4288017107226044c6802903b220f441b82d110262f2c3c58263061a11f200bc83b001e052c42b859310a2085400b83b7108e0acc0a984750ff5054e41d8963061620dc4b582d1019a045413c82f5077e1044184414b90a208542c38017076e211c41e870d00ca20e41598963061620dc49084510296244411e824302a501960328150801f161c2c2834f10ae20dc42785f30cb6003c25083b303e61ab4371898f10aa1bcc42641f3876e211c41e8c1f0e261b24297861d10a9003e41d88370b0e213c228834f10ae003c1db8847107a21241688475102601940f9883880f71b8c05f8aeb062a17d403d84e90fc619ac38943418c4a)) (q (ReplayFast.packedGroup 6 0x3200ac4d5133d0046006841d00222fac00a81d108d2130200ac41d17d60034000856705fe282c04a800e801b004420e801917d600340008469098227640968842801b005403e8037083a00345f5885d10da263c0578608806f107400c800d074e2fac00a807d061a040c4538203040a0f6c44d8457108604c405a4019801a10745f5801500fa216c49e8866801b10740088beb002a01f40068019006e058c49e84cd117a0ab431e800f060208dc039403781660034450801500fa10741d3801117d60064040830d020609e4271814d08ae189466e85cd0262174435284510436033426a853b011e01fc02e8355015a00dc2de8d0100ed033600a807d083a0e9c5f5800d00320c344508279016605343128cdd0206020427184570262212c03785f1001d0036040841d17d61c0c0cd8625001a229c44d83db19b9003600a807d010211a40008011083a1c0c3128477074e2fac186800d01b62edc290813509f50036008841d17d602cc040800d021e04f43c6400d88d211dc1fc80cd001a13545a9413d810211a4000841d002202cc0cd83b30e060c2c1a581970346003c308858504360c7c34a886b0679043e059808103360ecc35f884e801b11a45cb8115001a1ee206dc6db1192222c057c63d049d020620e83a700222fac00a807d061a040c20280db022e043c23b87030e0e130452e89d909c2189422b884306f223e429f819702ca135427b83050a6207541058081015e091c17d830b0696229c1018cdd13d2173410d8230821f036c00a807d083a2fac0a68625021e003c09e8755114104f62f88018821f005403e841d074e2fac00c80db061a040c08784570a7a01bc66e81318b9a17442b6410f8032043c71088e4821f006449e813d1135036e0088001002a10745f580db08ae14f4087812d13b1043e098807c81b701f45f584c1026102ce008853908f61b5c0598001021e132c25b40b3802a0e9c20e8beb0166051425f80da828b004429c847b09f610742a0815f0e0d036e263807d00320c340aa862501b624f4691889a8167045c008853908f613ec00a807d074e0c3420e8beb0e061c1c3128305028a02cc26381548167150405981d482ab01f425f8019040616fc3e3889a8207107400881030e061a642b084d511c504c600c816304f22282081c41d0206238c0c4853f0d321c0a081c0110a76040c471889f0306061427d86c10d722ce2081c197050a0d4442d40118022005403e81b9008a193c0a640db914203d445e81630c7a365c0074019914e24f448f4011874e004467a81fc8023006420e868717d600442ec85d10ade036c4754011802200642e681030a5a07f4343864f02aa2df2008c131020600440988103053a00642e6841d01b61a9c2bc84531b8e05562ef8b8c82630a7400c85cd083a1a1c2ec85d10ade036c35388eb08a62e3432383fb0fa9036e14e86028033107451c801880370e9c1094019883a00646a0800f02aa0bfc20e8beb05ae0254000401981b600466b9864f0022006c00c837306ee213a06dc68716fa18941018a48812711a40b84015874e1a1c0dc801519ca189406d84d319ea2df40498cdc81b7005420e81d30456061a049c64f0d0e2df42ef85d104762e3200acce50126005420e83a719ea134c30581e90166249406d88f0812704c410180930c4a2d44098c64f0c9600540dc841d1b8e134c30581e90166247c47580db8262070a049c64f0372107413d84d30036004400c837706e6204200ac1b9083a0e9c34380150976134c5f58ce50c9e2c0400d8011003234bc021837706e6137c2348b8d0ea6024c4084015883a005422e84570262036c2348999030e0cd407a81c3883a2fac13d87030c4a174c436409396d6024c6e341878e4e1a5438141318da2079206dc3a705b9005620e8561002a107439287270cf21b441d380b591120b7200ac41d0dea1a1c00a8081038615840e7806f016a228406d8187026102d62418383001e02d454b88788387005420e81c300d6071400041c3802a10740e181c5839e15820e1cce5002a020420e81b90c9e010c173806f02620cc443381878e0e0bac5a94131860a1c1a00ac1b9083a0cd409880f50e0e240c23485610c9e061c0ea815f002a2d4c0214131883a070c0358001026215820e1c89910b506e620e8a3882df0d6c44d409386fe024a07ac4cd114102de10788a280db206c09c883280af03942d782bc80830ad41598041055a1ffa020c0f500da02dc07a804100ad01b6156806d054a217443a846110cd025e2fd85a880db03d4020830102de0c0407a8041055a24e45478011054a00dc01c8ba3131e21b202bc16f05da059a020c097055a010443682ad19aa21d2020c1c5012e08bc0e381970d7e01b414181c7012e1afc15681c5045e03d402b82090082004404c89090d821aec1ac85fb0092169c69581310c4a0e046b1852110ce2c244798bdb126901b607a80570412010444b88af00da17ec69587ad114101b64578209115618e432b85ab073e2c24450404180da010204bc22f1212071c0e281970d821afc18086110e12189404b80150226280c45585650372102c04c8011113626bc6b141b9914e0e5c1018a950b8a0864406889a812f0c040cb8097198e0a0a04bc301045e1c2431281c3038e071407a86bf0022050c0b68063006e00e40dc89fd1562) (ReplayFast.packedGroup 6 0x21943ab835710b21dcc0af8301008205cc21f8963051e0234033830b0fcd01c6055800b01460024090800f0a0a32dc15d82c302ba0a9415480d710ba0c04039875b01621ef4038819f155a07b42ad844b054202a443640ab8156028a058c2bb0552290c3ad877510be0d441a481b3018609ac12c40a38016028c05840098146033c005806b02b203d400440ab801603fc0ac40098016056438680a3028a05540b181731566258c5568505051e32dc04681810aa615445fe822300121d9413987d70f521a4434780ab0bc218ec1c44163801605140908113001e184442c415f801e21641808113189e0eb20acc86300f905561548e3c828b002c3708cb70a0a01f406780ff10ba219207fc06b01eb1b441688050819f002c058c06b178102ae5878e190911028e00580778a162bd41b487ac8017002c43340759a4e217a005c22d00ea05cc214800a80eb028c03a807d15ae1e6a005c0a300ea01f426688670da20cc400585fb096a2c741df872511c6134c0ca88be801705144928077124e0ebc005407780ea01f426680a310ce0cc4368841119de03fc32c8725137a1d32018c593076212ca005c0a300ea01f4018800b02e61fc44938077110a1ba44c081f9015d01de03a807d0146002c0b980cf010a2bb42c980ab117e26140428099069e1fba005c0a3019e1094042807500fa164c04c8077015622fc005880502aa1fba055c0a300ea01f42e1878080ef028c067807500fa00cc3cf400b80ea01f42c980a301ea1e1c2e180cf010a026421285e90d0e0d0c1fc8159119a1b0c03b847f0daa1fbc40785a907a20f4c1e7865707720a8c05580b10532002c555800e82b301d403e8593014603d43c385c3019e021404c84250bd2055436a87ef10ce34041248b3682ab028c042807500fa164c23f86c30562219a07ac21b10cd00c605180cf084a021403a807d0b260d0c1d885ef013209443f780310d860ad407a40cf90ce028c2bf815511ca021403a807d028a24941a187b303de200c16881730cb6170c1d985e105d2033c4b1868d082233bc1858625071905560a2892511ca01d403e8593014615fc0aa81730882178414785ec82ab028c042807500fa1ecc433414580ea01f436c85908147028c49280750b2201f2051c867014605cc48f807500fa1b44168882504c2004439684cd00061b72067c927051e22f43a7407580ea22f4067815b028901d645e80bf00e905160aa88bd019e054445e8145019d055612680ce82a705140a8c4c3085905161a58a99024f06740db407580ea033e2328106814f17542074075804e249c053801102e601d4051cab3123d01d609388670616009c49380a700220d0c17481730146221438680750baa19841a881a3001e1a341808aca80eb0ab4228878d100624ec25780cf02b201d42404127924e029c06ec01112c605ca053c9270146221401386d90e1a0d0c05383010f921c1a053c00f01ba058c0538aa281bb1d5400740a7924e0d0c37982e880eb02140f784510d0601d413e832d05f5028e05188bd02a1028e18886ef117a077204dc4b500f901ee2be860d0752076c0534029813606b41a1823f029a02041d9802b005219bc03e807b148100a60ce802b014600a41a440a381be0204015806b057204640ce81ad0146176426181b7085a09bc03e82c7110e17640ce81ad005606dc47b826f037a1cbc16385730df221a46268625055a2382051c30b023206b4040814d01ae239c261842d00fa218425a86d1163a1c9429084d3094a34346aa409b868608fc0a680810766038c01583510696099c0518127013607cc18a818100fa19bc2618caf051222dc06e85d911ce014c25287710d5611bc34e86f881bb16cc39786b10df2095415d40a386960d44133802b02fa0a340f9402b99aa01ac1b5836d06d20f9c45e88c900560514468814d1166037404088c1094e041408c811b06a20d2c1e382670145037603588bd19aa2324015814511a2053445983e706d20dac15e82c30d5a07e405785d9146a30e406e83c511ee28f43e0844c829b0f640cd839308ae17e47028a57046a15ac35e8a68828b05145f9800e828b00ac66a88c900d622f41f683e706de001c1b5814f0c72062c37f807d0a3618143e681610f2a1754474413d8dd20a9c5dd402b827a10a4015413d931606c41a8826719aa232403588bd06da04f44608de903fe05141c98907051a088a0a2c07d11820fbc1b7836906d622cc1d981530cde1f942ec8a35075504f60d88351050a262c242800f19aa232403588bd06de0da41b6836b0db21bd41a18475052a22cc09e807d0a9e38e45208337054a189442e887b0dae2d542fd86a70876156c1e285210bb2358c68686ca827b06c41a8828513160c2c66a88c9027a17640eb81ef0c0904f61b4836b022e0f1421d85fb027a278c35086450c9a010a09ec65b1872075a09ac4bb00f904c6373869a825b2324201410f92e6105c1ff405989b60162009c0df01ca004c00741038822153206dc47708d21262066cd7d001d02d61f183dc807707ac6a680cb007502ce2b7879112b102be4bb867e80f70c74321863100f5024e38186510c92024a056c1ef10c1025610f82de8103035c30a407f86c222ba01bc45d039614f200cc5390eb1004600882cb001900460088867083a00640078beb0be221b200cc41d1416)))) (q (q (q (ReplayFast.packedGroup 6 0x25a01bc379001a007c015803700d6002c0b08874806f00ac00f8029004201ac005800d006e053447980310bb2014c49a83a900960f22029c475097e241419f8874809700ac00f8029004201ac005800d006e0534479804f0972113c2ec88d90096047408d810505860af403a81fb0d620d1c0de847c809700ac00f8029004201ac005800d006e053447984b90bb223641638c6504e222da01bc031003e00ac46c8029004201ac005800d0db2045c0d8815b06a2100c03e828d050e224c1a5873d0bf6035c43a822302c21b44156873503022654025855b087600dc1c98d0d13b22ddc2724037893a127c05a85468063007c01588d9001e18f4061402b80520084379800c8053258c214806b0016003408b830b155a065c0d18029005600c4040805300fa0c4401b40538852003408b84111266240c4a98341008500de006806b001621ec443803700fa387c0538160806f10a400684111266240c4a9834116e100c608b806b001a0c2c5568197034600a4015800b097206743c582bd131a1ac4154860910f611f40b0827304de10da015c00b001e0c04462840b0086389c6be80fb087100a625c842900d6002c55681a3001e0d140cb830b003e003446c8403112600ac03380290c2a0e7c38288db1a5624d424e819b0c4a17342bf84670d7223cc346840f171e196c59f807c8057076400f88d9089e1e2c343800d00d6002c08b875f08b201f43dd8874805322ec30a89350c4222d4191813f11e6035417d8167020208cc031825704ba07e410086250c7601ec407401f803e113c652802b0e7a038c064401f805601ac005800d003e00c40108029057a263416186ad0d6207e405785d9006e0d441a481ad033a06f40a98222806f01ac005800d006200a426e4031803e00c42f0802b00d60a3c2aa4031889e00ac06f81a315320af41a88d0710020aa43af885e803f00c4035800b0056003400f80df0052003c0988c81006e014c43f810f13dd014e23b82e5031601f201bc03100560034035800b003e00a4640813101be045c31c86f90dfe1ab41ff82bb081207e402180370c2e052c05640378296203a00fc031005601ac005800d0b1a0af416186ad03f21be4312803700a6125420d85ad0b56160400f8b8d1106003c05589b0803f0b0c0fc800d057a1ab437c862500d6002c01b8053092a16b420d803115ce105c154844f0056163427380a90802007c3168629136102a6035800b19e603cc26980cf001d014e035800b001a0b0c0fc82bd0d5a1be43128037015200c425f88e710c2263443f86b3054a00ac24e8053073e1adc2c18dc306e2230c4698b0709f502a635e84910b5500de15e86ad0df218940188861058607e44c6887f0d6201ac005800d006e283c24f849913b2169c1cc839f171a17343108243185e188c1068b41043900de035800b001a00c44c6887f057a1ab437c862510c20b0c0fc82a5005600dc270849700a61adc2c18dc3120a0dc40078cf30c7a028e269807c80a701ac2c685a7189a1b0c03e8451026626c201bc6bd092616aa018c06b001600340cd896907ea1af406b835d057a1894569400d8062263c3588c5501ae0d0c5598021006e0034035800b040633540298935097e127c1bc859913d2177c1be88f280a700c462a80e319aa0d0c5598021006e003446c898f1486014c1a4834b033a217a029c03118aa038c66a83431566008401b800d11b2263c52182a90d6621d4185805306a206b408c842d094a01f429084b517e9014e146828710be10bc50d403780622acc0108cd50146003c543803711b2240443d40378062263c1548c5501c606c4227834b06a20a3410180a301621d5c39a81810ed2014c2ad85df0786386a018c0a3001e2324096888b006206c42148351128e0d2c227873d01c60e14480894a806304b444580a3001e01ac0058117068600c40cd84bf006e252c00683010e12251c6ce87510c4a0a3c4b1868d00fa0c2c436866116520ab419781150f1900de018806b0016066c46480a3098632bc0548687006e01f405f86e315d618742f384e906a20d2c389828d051102a646489471b3a02ea01bc70d119200c426187df195e01ac00584bf125a066c475812d1116028c34384b511fe00dc2c986dd10d900de219878f07521aa405086fa8063028c007812d111600c434380a900fa300401b86048153031c054828d11920542063c0a9050e0a3446480a3024e0d2a054c349006204b444588c90146003c261868706a206b4216807d180221b401bc3bf006e1b4430f40318146003c096888b1192251c147803109422ab43c5819712c60c2c054894b0602184438489ab10da0ab41978d7905aa040a054c19d15e606dc26186f90dfe09ac39989168063251c147812d1192028c007806b001624b4054894b0e9e36740c5803100f902a6496847511160c044828709069a26ac16780c70151033e31e807c814738dc46480a30187068c06f83511532100c26c40a39c6e232431e4031801611d446480a30062052c4a340ab8346037c1a8878b0c7a2a6415e828b054e1082054c92d10da222c23a86d71685028e25d81e8811b0e9c418408b804e022c03e4073801601ac0008009106101c6208807c80cf03ec079883e807707ac2418265007501061fd856a8013002405180ab00e221740058cb703f61414090800f0686) (ReplayFast.packedGroup 6 0xa101c7fd000507fe33f800283fb370c001404b8096000a0f9ce25000507c6720800283df295400141ed9a1a000a0f5c295000507a6150800283cb358400141e399ee000a0eec6d50005076e627800283b32eac00141d797d6000a0eaca630005074e322800283a3192400141cf8b52000a0e4c207000506e61048002836b17e400141af82120e2a0d5c64d000506763288002831f167c00141898732000a0c1c5a3000505ee1cf800282d3169400141618b4e000a0afc5ad0005054e2c18002827f17ec00141378c96000a095c393000504a63008002824f0584001411f88ee2d0a089c0a308ee2112081c003010a040a023c00300f602140238041015e201c0b341038b520e640bd40b5816a040a084c58d0005035667e80d481bb1c1c089811a81b303ec079881c814f1ab415482ab170609bc6fa4027804e33e204ec0f301f61ffa046c0a5001a216a027c767005500c602781af0251000e0c78003156600c2001c003004e047a01ac0e1034a0272018c169006a000c018802902e600440b64035806a023467e8002811b000c018803502e60234053815f01ab23640118832814f225c01180a4806b05a40b98003006200d40018031031e22bc0898152806b0b2c01a408d85ae023201ac875026200d2046c00300622cc2043c0750182043a040c07b010e038c16f406d8102025c4ae400380da063c0018cd502d901b6036818f0006057c0da408b853a029c05a813301160d9435d88d7027e0bcc093808f047a2b82045c0a7016a04cc06a8365021e06240d5406d826e000e001818f00da022c71b881881172cc4001c06d0116063c5558003011a0672001c1730116006c0048483031e01b404f80dd0616000c0c1406d80da04ac084818f01b2027c0a9c24f02a504ae036812b031e04240da809f049e003410186c682572cc4036818f036a01b4084808b001203dc0c7809f0e061894327864703920de409589990bbe0e1a095c0f709b604aa084c18f037204240ceccd50339072e006881480db01b467c41c3838620520e4ca670b9227e424e418380f6060a0e1c06f00a1065e05480cc820703d408181970385022e04581c905960b640088173031e2acc43941c981160b2c0b48874832301d40c841c78c122b1a0e2c47713b233cc0a184fa820703d409981ad021e1aec08141c3839a04cc1b2410580f6038c082408b831e022c0e180110369070e0e1800d031e0b04084c18f011b33545ad408b838601b6084808b011901ae015806b00d9042608482db10e5070e0c781c300e2335445741c399f2063c0dc80110e0605cc3128a4e837322bc0b4ccd5031d02c605881688293000441940d581aa05220dbc0e7019106c607f856082d70a742c2816a835b073405a8133105905ae07a816a831f063c453800d05e1063e165886c815b02b42b0410382060bcc087829f00f5049e081810500ea063a047c7e9024e023a0b5c0af0d4a11740b541ab827e023a0d1c1a50ab105ae03d80c702d506760068832832f03fc0414191826a043a0c3c0c109c9060e057810482fb0034451417b810a01ec404865701c60b340b483b282d702bc0538104820f20cc02cc16d001a22ba018c031001a2f02018c059020e05ac013834305c608fc089817b049e0d0c018811304060034052802703061c0c0898625032213042628c8d0bbe239a0bdc3430406003405282d102b905ae1a1816b004d0166013834300b205ae008823f1566041e1a1800d02d6029202cc059001a041a02cc03102fa05ac013817b0906000c02c417b804e0d0c36c84db02f60e540c1c1ab09420d446f48de1130e1fb418985ca82f703dc4ec813b02f61c220bec2d100cb216442e806482f71c1c0c8811a81bb261c06e416d859621d2005c10700d6002a0b4c13500ea04520aac13500ea078a067c06f02a9031e06780c7011d059e04d829100f6059a021c04316f5059e11a82cc82bf0b5c165815f1aea04c417f8609057a057406f8afc811310140448247049505962c381f08283101409681470fd20be409f8247176a05020b1c1310e0d057e3a38bea82b703dc4764151814605420acc0f301f61faa0aac0a90209054e543887881a71b0c06982f481d70b0c15d80eb055218b20a8c1150502043a0a7c521026a2f6c45140c38186216a0a4c0b3020905160a783048287053c0a4400f82da003a0a0c169001d03ee07d800e827f0724007413b8602003a099c2fd001d04c6181800e81e703cc007412d8286003a093c13b001d04760a0800e82371c342b241198e1a1a0a03ec72900f90456390807c821f1c9403e41058e4601f2081c72700f903fe26b807c81eb0e3c03e40e38b8601f206ac33300f9033e195807c818f0ca403e40c3867201f2060c54300f902fe2e2807c816b0c9403e40b38cf201f2058c67100f902be0eb807c815b1c7c03e40ab8e3a01f2054c33100f9029e39d807c813f1cb403e40978e6201f2040c73700f901ee2c9807c80eb1b3c03e406f8da201f2033c3ef02f5018e1d3884a8047003401140538bc22ad2025c2af044900de14e890e806324f4005402b80162282014c8af002205ca010c0c1013d0036006808a803f01bc007400d806e01ac005801f00520084006858d005612742e4847701662382015c037006200ac0148021003e01ac005800d01ae019c161858303f2)) (q (ReplayFast.packedGroup 6 0xac072889700ca1bd40078451010a01ec014898d10f20ab409d824700aa119c273847b05de275c06986c50616064a03dc03100560394032898d10f204ec06e4065801e0b44018801500fe00c40158c7d0271013604c8d00807b114404280bf01290056165800f801e0194049804d00e202bc03d8011010a00f405d80ab067625ec29980ff022a038c48a80150ac2150423f846301320f5c20081c9040502ee038824f006200440b9802b015e01ec42d80e9051e0d2415e830b054a043c08280a30f3902be0ce8702815701c403d810f020a028c48a4093801e0194026803100220c3a026c2d7001e0194000c0770002037c02640879512216203bc21702c501b6564881b08c10196018886710ba04e443a40418b1e11ec123400f90e6003c0188038801f003c020803110ce0484023c09702c50106018886700ee21d201ec07b017e02ba007c031001e00e6004885a801f0b5c023806d03a206740188065102a2e4c0728121131a04c442c812d00820a9446682bf03f2080c01e8039001d01b60238065024200ea032c03110cd011e0188e22808305040968320807f005c43a403180620b6c0938873024e01040188085007e01ec023846900e2024c07d80a3027a06fc0e2826880ab1c240ec819d0f39011e043803f008201b404f823f008e0ecc03d8031010a08b40ea820b059a08540718621048e01540f6821d033a019448a4055807e01ec0208085045a0754023806d0766082c10a8621048e0a94166865b010e027c11f8031022e120c4668401017203445a980ab00aa1c1c312885b028a0a3c15e815d0d1a07ec10085e1116603b2023c0310082056c042803f00f6011c04f84c508ea07bc4888087047e01940a28c6903b207b2032c2b3056a03bc55587ea808f11d426280c1027a056c4cd80bb16a500fe043804100ca03cc06583b3006211a40f98011104602141168047008a087c107803f02d1011e116803108d210144ec8401047a08540e48046819700c4020882308d202142c784751222056c13a82b3028a1c24022853909f602ee25b810d028501160ce81d100890196020808704a2046c05d824f00ca216a05dc23f1556216a02ac7030081011e08c8277025d0106093887500aa01040438873008e05cc01880210906217443080bb10b502be10c822a808f1614023404190e601540438875019604fc020823f0c72044a020c07b00620214057858500820b3416f83b3098a11d4488816502f20adc0788b0d0936030411d89150306188a065c15700f6021411681d50196062407181c90c421b0c46682b503da0fdc32b816882af01ec05785850197021416680310042075440280cb076504fe018812b09b6090c1318942827b11dc4c2824b03de1002089c97310b1040e09e887a81f7028c2a040cb92fe2442043c2d70061015601882d100a901b6010803080ab21740f34031874e00c2023c14d008d00ee09887088063049c018401d82f603ec00e403190ba040c042803100f601544ae81ff00da058c11681d502261c0c01d824703c6028c4668156807700c403d80550206257401d81ff00da021411681d50226091c38181e30e0e04c406580fd13b213941a98086819703440658b53030e2762089c085045a075423b862103c6083a01dc12b048608240f1847714ce00ec1234055806201ec0428055027e000403887070e0606740e8800d10b62a2409889150146044c0abc10f16a6063411c413f902a04fc03d815702ce0b0c43081f900a711042f0805282cf0034009886082af021411681d5041206ec0fc862105760a94123413f82e6027e04f81d680ab040c43a4053845a02140ab403190e6073c01880f30002014c02a40f3848609040cd803303a205c202ac0010412072c430801310b6013615e856705fe1822018c1cf0062013440a805383f2072c43080130585013640a8033045a02140f88055004603ca018c815039e080c116808502c218941bc822f02e608240068861002617842208053057a00c4129804d0d5a0aa40ef847c8207217437a81e70466040c0e5881510b607e4161815d01be02d2058c13f02e5011e0428041015e026c023816701620eca081c2dd0466079c07a8209045a05ac081423981a2050a119c815002f329400b41ff90620034456411d8c42276420084e5023a030427d41e790ea073c12c825d03fe079c07881f083cf009c06d81e7031608fa0f3c469010a1614020814d172608cc11c817b03ce266c3ff41ff90b6009c241820910c202ec0ff823e8177178405d425d84b2031442d41cf84b202320c4c22d010a087c0e786170312195a12cc2d704b221d20abc21f02ae073a12cc25903f2097464b881484bb157c34383a10575051e099814683ff231c0ff42599482189410f400392aa000a020c0410005024e0498002829b0534001415782ae000a122cafb000500860108002832b065400141098212091212bc323000509463798002849b242c001424b923a000a0ddc1bb0005091e49d800284871a5c001424187b2000a11ec5bb000508ee2038002846f1f0c001405580aa000a04cc0990005017e02f80028467295c00140338066000a117c92b000508b62bf800284571fdc00142259006000a10fc80f000502160428002843b1b2c001420f8bca000a105c787000508262f18002840f0fd400142058b9e) (ReplayFast.packedGroup 6 0x2c04d845700821a9c0ca86a503a6010c05980a30032007c03140418136010201ac00f000222ac40c800b004e026c0a6804911360554451885b006a00040078be1115a037c54b82bd008e21e201ac001004e216c000800b00de22ac05880350356074c0218477009609343618159031e127201ac001001e053444d804902aa228c1d48be1115a176404d803506f20f1421d86a700830a5c471801f036100d60f283a502bd009e000800b006a009c4574035800222ac5e381d6804f000400b88188017000402080a500160004013823f17e6000400780270cc2225c06f82bd0d6210dc1618201014d002e000800f004e01040b986d9014a062c02c80350056002c44b80e5131a21e409d870706ae1c2408d82ad008a096c03c80cc806b00040208173014a0034000818b00b2225c227804d006a004c1618201057a000400780270baa198435686b105522e0c21b81bd1be9013600081bb02b20052020c0010d0e0294020802b0016225c02681390051013600b804c808300040528041009b094402c4041800202940268041001a00040078027029a00d42ec86870162120c44b8a4115d632bc321805d02fa0ea4729806501410176007814d00921b5c23a82e1097e185408884e10a7226b4001823a809b0004052800d002f000444b80168083000404640358002003444d4023801e10140a8400185b236a416b82cb004600040a4803501ea010454b8859151221d2020c023000201dc43a40018596003c0208001004600d4024804d16422434640876702aa218440a800f01be217443482bd15ce1acc29a404d808200d44678859004602d2023c6b104da033a020c2cb001e008c01a8001009201740208b21008e05544334047801e176440a885d10d2113c06f83a9057a0b0c35882a9040223ba020c0b102e60734020829d01ea011a020c00f07420aec0fd820103f205cc0d681030bb203d405886f5032221a440a885918820ea42278b4900ce1d6c05087930dfa01044744047818e117405686a4806b0b5c01a8023008e01a400780010cc205b4026807680d3062c023c035008e05ca032c0df00a1011e011801101620a741658875095600043718a4115d632bc31286430d3e196c389852f10ba011c09c83fe809b0b2c023c00f102a218406f8a1f0f1d00d616b800f006a17543308023008e062c0a480df057a1ab43588b83086e06f461c82c3040222da023c077031605b201fc1a117e100d616b802302e612ac0088035118224d4058829d008d00d60b9803501620a741658023002221d45908867004612fc00786e30956000401f85d9008e0dac1b48dd9009900fe40f88b301be0c6201ac02302e6073425580b1007e0a7405884ab002231f40238833124e0b2c01a40478dc61bec5208caf082e189434f865b0e261c5427481810fb100fe25f847509c2150412f853902a600ee0e4823a80470b2c0114037902e005c449402385ae008c01d8097008e00dc40a403b85ae00ec40a800f00020c1c01f403b85ae0b2c01d802302e6025c09b81a902c6071c40a403b85ae0b2c01d887519ae014e2898ca5199e2b9c40d81b6807705cc011887507420aec15e8201011600c66528103002e032440b80bd044d008e109802300620004165800f0cc207842ea8c3910c2110451086910c7618ac65b825501d500c6011803b024200c201dc2d70596014c01d405d8002218201dc023090631f409c8121106600d61d08ac88067007412f402385960b5c0198035001e000401d8307004500ee1288172806b00cc09880350066003c000803b0c4a2884430403390ce0b5c019405b87520422019c03300a7062c43a403381aa02c41d08e39007e000471c8833057629040fc820103f60af431280ed02c202e400e800280030b6416b8000806304c401a4001859600c400080310066070c16580310066011c04b8037952e021a019c2cb006500d66ba8172806700dc01a8873001e19842ea8c390066008e011881480672054018813110ce03944c68859006607a201ac173006e00c43a381db0262205401a8866806f07ac16588151bd2008c0dd809d002900c60b682d7006e00c4590876680a3333c16982bc809b12ac29f853d0a4207044378c110d4900de01b80310336095c10386bd08f2026407e403785ae00da020c5730c4a058201bc16d00620b2c66b881480630b5c0b68031059600dc02086390df21ab40364041874201b201bc1cd006e05cc31c8a410df202d435686e9057a221406b8014806f053401b8457095618940e981ab0ac222fc52080a280630b5c018403d89b603dc1034033828e00cc0e481b9080100ce007812d028e1014094813300660224200808300b608c41108c3d00d100ce0968405025204cc0a9873f0566023c14d805d187a0be2018c2cb10ea205442e8016802b06ec0958237093a06e4310400f801e0e8c16c800f801e175c00782d100620194007845100e6014400a802b01ca00cc54b8879055a091c233848d06f229b40fc82028067003c228806500a200c401580e5006605bc128817300f6086c116822501020ecc01e8071032202bc1628041046900f66448052806701940078451010a140c019807b007a01fc10d82250132020402682350492091c23f837503ba07da03fc50308a200c404282ad015204ec06982f30d9a0f04102407b8062))) (q (q (ReplayFast.packedGroup 5 0x35c14980f6800f00042418897002e228c1f587a500390016002800b001e32946508c810baa120c00c8007060e0fac3d28999003b003c220805a8033002c16888ed10d1001e010800a800b0004005800501ee001c59840178002002c007805f113500160098005000f2b3455186ad057609546964005802e084c005800d001e32bc0b9803d090602c400e801f0bb2008c00c83a9004a1424002800706d20dbc0d340258f4e1db4012802d035d009600683c91496080450240238c8635ba00fc99900150076007800b007a012403a8475098a07bc08589d90936000c01d837080330e5400540178016004c67e815b1bd20312009c0011662002a006c117001700040098363001601cc035400b801a002c00c881b199e328c65780170a3201441af80e703e9005e66786fb15ce1bfc0738326801b0074009800d0291002e000800f003a120c00b80130016003440d814b047e0534024881f02aa176441383a9195e02845138ae7057637f4721401d800200740838013002e002c04f823f0852070a00ec013003a2824029401d801e000400b80130032206c241814b047e0d8c00580b1003e008c00e84e50066054c0e481cb047601bc08f40238dea00dc4c0898d040200c200ec475001601d412580d908ea002c03a824b093a007445d811d03f9007e0dd80d9002900660068012802f0004009836303fd004e0008013002e006434388190016037c4fb88af138202bc381885b03a201bc01180428027000400b80191032225c0058013005604e445789c1049e1a22009c00f00022f8445685d5112e120c02680491136055445183a900c2028400f89c1049e004c599401f80022bdc45740178002003c5f088ad0032175440c88970016009c0158017034a038453e896f0a1a2a6c5d88123004a05fc0d140178002009c01588190016000400b80e5003e22ba013c0011032006400580270002003c5f088ad0baa06944b7889701be2a5c1b3844f057a0b0c43c885b02020a9435882a9040201bc05482c9041a16cc32d865d00fa18b429085010345009e00088190016000400b8059009a226c009801f857a263442d82a510f201bc09d819700a90066000800f11562f844568819112e002c01a802b004e00a400c80e10a2e007c0b780490bb22a8405b84ad00ea04d401f848f08d6122c321863108ce1abc1f284bd0202049409183bd033216c42da82710721007e0008457036a00ac28b800b0136206400f86a70c4a015a00fc00108ae002c04d802b11c603fc0618561030a2a0442d82a500de2ce200cc0011156009c01a80b1001e0004005809b0056206400c816f029e2d2457240198002) (ReplayFast.packedGroup 4 0xa3c4b1835102ea00240038c1d001b263415e82230d62003a004c0130002002c4b1828f06a2000c0ba828f0022003431c88748007000c004400f837a003a006c00d0992003a00bc00d1b3d00160488004802b198c007400b8baa003a003c0e90009000600582d10006000400a800702e50056008887510ba04e4002401185a2002a003c03900210016027800380060e9c2eb83a710e6000e000800b001e004c00380d7000a000c008823f058603dc60e85d5057a1ac44c6805f003e0a3c4b1820106a206f40ba84f90446290c1b58e0a8007002c5ad8003000e035c4fb400380162d6c00580b1000e03c407c800301ae0af435686f9058618940fc8160800f003c00385d5001e002c02f801f000a036c234899b03e6185424f8499188e22d41ca837903da119c0e483a9078a2e3c108843b0a4224fa003c00b000a11a400381c90372188424c4007800208fc058800b000a036c2348245047607b46114005874e084c00380051556004a003c00b090603dc003800502b60054005800f0baa0a3c1a881b3033e007c1ca844115e20ea4017863b004a08a2002c001047e094400583a7000a2d6a003c00b0002003c00683a7000a005c45785d902b6228c12883a91156110456e8061117200bc003863b082609fc2ae81770aad0016109800b000a)) (q (ReplayFast.packedGroup 1 0x141478003183a0d241a88175000e0032001c01300020a3c0018005001201c400587030c4a0d241a8868d0d2605d400a80168013004c000800b000a) (ReplayFast.packedGroup 0 0x6c000800b0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486094 : (runProg 6 (evenMask 217) (s2486094,get4 s2486094 0) p2486094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h3 h22 h26 h27 h30 h44 h58 h59 h64 h84 h92 h110 h122 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u86 := (R u22 Z1076 22)
  have u90 := (R u26 Z1288 26)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2486094 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3922,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u26 (R u22 Z881 22) 26),(R u101 Z1898 101),(R u84 Z2689 84)⟩,⟨⟨(R u71 Z321 71),Z4054,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1175 71),Z2112,Z2855⟩,⟨⟨Z493,Z4119,Z493,Z493⟩,Z1536,Z2333,Z3199⟩,⟨(R u7 Z725 7),Z1727,(R u121 Z2519 121),Z3390⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3949,(R u1 Z37 1),(R u1 Z37 1)⟩,Z969,(R u101 Z1935 101),(R u101 Z2745 101)⟩,⟨⟨(R u7 Z343 7),Z4070,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1228,Z2170,Z2908⟩,⟨⟨(R (R Z567 u28 28) u140 140),Z4135,(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,Z1581,Z2382,(R Z3258 u125 125)⟩,⟨Z769,Z1760,Z2579,Z3610⟩⟩,⟨⟨⟨Z87,Z3968,Z87,Z87⟩,Z1064,Z2028,(R u22 Z2772 22)⟩,⟨⟨(R u1 Z396 1),Z4087,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2251,(R u121 Z2944 121)⟩,⟨⟨Z632,Z4151,Z632,Z632⟩,Z1605,Z2418,Z3302⟩,⟨Z794,Z1830,Z2641,Z3694⟩⟩,⟨⟨⟨Z189,(R Z4038 u27 27),Z189,Z189⟩,Z1129,Z2059,Z2811⟩,⟨⟨Z453,Z4103,Z453,Z453⟩,(R (R Z1468 u30 30) u157 157),Z2269,(R Z3099 u122 122)⟩,⟨⟨Z683,Z4167,Z683,Z683⟩,(R u92 Z1651 92),Z2467,Z3323⟩,⟨(R u1 Z823 1),Z1869,Z2664,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3930,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u84 Z906 84),Z1905,(R u84 Z2693 84)⟩,⟨⟨(R u71 Z330 71),Z4058,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u22 Z1186 22),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2863⟩,⟨⟨(R (R Z519 u3 3) u27 27),Z4123,(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,(R (R Z1552 u86 86) u90 90),Z2340,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨(R u71 Z740 71),Z1735,(R u121 Z2532 121),Z3430⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3953,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u92 (R u84 Z1005 84) 92),Z1958,Z2755⟩,⟨⟨(R u71 Z362 71),Z4074,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 (R u26 Z1244 26) 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z2923 57)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4139,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,Z1588,Z2388,(R Z3263 u125 125)⟩,⟨Z773,Z1773,(R Z2591 u122 122),Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3972,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1073 u69 69) u86 86),Z2033,Z2784⟩,⟨⟨(R u65 Z418 65),Z4091,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1393,Z2255,(R u121 Z3028 121)⟩,⟨⟨(R Z646 u69 69),Z4155,(R Z646 u69 69),(R Z646 u69 69)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2432,Z3306⟩,⟨Z798,(R (R Z1842 u44 44) u164 164),Z2645,Z3742⟩⟩,⟨⟨⟨Z284,(R Z4042 u27 27),Z284,Z284⟩,(R u7 Z1139 7),(R u57 Z2067 57),Z2824⟩,⟨⟨(R u26 Z459 26),Z4107,(R u26 Z459 26),(R u26 Z459 26)⟩,(R (R Z1472 u30 30) u157 157),(R u37 Z2278 37),(R u57 Z3112 57)⟩,⟨(R Z701 u110 110),(R u37 (R u1 Z1666 1) 37),(R Z2483 u110 110),Z3351⟩,⟨(R u65 Z843 65),(R u37 Z1879 37),(R u84 Z2677 84),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3938,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z944 84),(R u37 Z1909 37),(R u37 Z2710 37)⟩,⟨⟨Z334,Z4062,Z334,Z334⟩,(R u22 Z1198 22),Z2145,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z535,Z4127,Z535,Z535⟩,Z1557,Z2344,Z3231⟩,⟨(R u71 Z748 71),Z1751,Z2557,Z3469⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3957,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z1019 84),(R u37 (R u7 Z1974 7) 37),(R u22 Z2762 22)⟩,⟨⟨(R u71 Z368 71),Z4078,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1277 121),Z2214,(R u57 Z2927 57)⟩,⟨⟨(R u92 Z591 92),Z4143,(R u92 Z591 92),(R u92 Z591 92)⟩,Z1592,Z2401,Z3294⟩,⟨Z777,Z1799,(R (R Z2615 u59 59) u179 179),Z3661⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3976,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u22 Z1083 22),Z2050,Z2796⟩,⟨⟨(R u65 Z430 65),Z4095,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u92 (R u84 Z1428 84) 92),Z2259,(R u121 Z3038 121)⟩,⟨⟨Z653,Z4159,Z653,Z653⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2439,Z3313⟩,⟨Z803,Z1846,Z2649,Z3749⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4046 u27 27),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1148 7),(R u57 Z2080 57),Z2834⟩,⟨⟨Z470,Z4111,Z470,Z470⟩,Z1487,(R u37 Z2287 37),(R u57 Z3123 57)⟩,⟨Z705,(R u101 (R u65 Z1692 65) 101),(R Z2487 u110 110),Z3359⟩,⟨(R u65 Z851 65),(R u37 Z1885 37),Z2681,(R Z3906 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3945,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z950 84),(R u37 Z1914 37),(R u101 Z2732 101)⟩,⟨⟨(R u7 Z339 7),Z4066,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1217,(R (R Z2166 u110 110) u122 122),Z2901⟩,⟨⟨Z547,Z4131,Z547,Z547⟩,Z1569,Z2349,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z759,Z1755,(R (R Z2565 u58 58) u178 178),Z3519⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3964,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u22 Z1032 22),(R u101 (R u71 Z2000 71) 101),(R u22 Z2768 22)⟩,⟨⟨Z387,Z4082,Z387,Z387⟩,(R u26 Z1296 26),Z2220,(R u121 Z2937 121)⟩,⟨⟨(R Z625 u5 5),Z4147,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1598,Z2409,Z3298⟩,⟨Z785,Z1818,(R (R Z2620 u59 59) u179 179),Z3670⟩⟩,⟨⟨⟨Z182,(R Z4034 u27 27),Z182,Z182⟩,(R (R (R u22 Z1098 22) u30 30) u150 150),Z2055,(R Z2805 u86 86)⟩,⟨⟨(R u26 Z443 26),Z4099,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u92 (R u84 Z1438 84) 92),Z2263,Z3052⟩,⟨⟨(R (R Z676 u30 30) u142 142),Z4163,(R (R Z676 u30 30) u142 142),(R (R Z676 u30 30) u142 142)⟩,(R u92 Z1639 92),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3318⟩,⟨Z811,Z1865,Z2655,Z3756⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4050,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1167 71),(R u121 Z2100 121),Z2841⟩,⟨⟨Z481,Z4115,Z481,Z481⟩,(R Z1498 u125 125),(R u101 Z2320 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z719 7),Z1712,(R u57 Z2497 57),Z3384⟩,⟨Z864,(R u101 Z1891 101),Z2685,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3924,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u26 (R u22 Z882 22) 26),(R u101 Z1899 101),Z2690⟩,⟨⟨(R u71 Z322 71),Z4055,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1177,Z2117,Z2856⟩,⟨⟨Z497,Z4120,Z497,Z497⟩,Z1542,Z2335,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨(R u71 Z733 71),Z1728,(R u121 Z2523 121),Z3412⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3950,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u92 (R u84 Z998 84) 92),(R u101 Z1937 101),(R Z2748 u125 125)⟩,⟨⟨(R u7 Z344 7),Z4071,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1232 u86 86),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2909⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4136,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1582,Z2383,(R Z3259 u125 125)⟩,⟨Z770,Z1761,Z2586,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3969,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1067,Z2029,(R u22 Z2773 22)⟩,⟨⟨(R u1 Z401 1),Z4088,(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2252,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z635,Z4152,Z635,Z635⟩,Z1606,Z2420,Z3303⟩,⟨Z795,Z1831,Z2642,Z3696⟩⟩,⟨⟨⟨Z247,(R Z4039 u27 27),Z247,Z247⟩,(R u7 Z1132 7),Z2060,Z2813⟩,⟨⟨(R u26 Z454 26),Z4104,(R u26 Z454 26),(R u26 Z454 26)⟩,(R (R Z1469 u30 30) u157 157),Z2273,(R u57 Z3106 57)⟩,⟨Z684,Z1652,Z2468,Z3324⟩,⟨(R u1 Z825 1),Z1870,Z2674,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3932,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z915 u86 86) u90 90),(R u37 Z1906 37),Z2700⟩,⟨⟨(R u71 Z331 71),Z4059,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1191,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z523,Z4124,Z523,Z523⟩,Z1553,Z2341,(R (R Z3210 u110 110) u122 122)⟩,⟨(R u71 Z742 71),Z1737,Z2537,Z3443⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3954,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u92 (R u84 Z1010 84) 92),(R u37 (R u7 Z1962 7) 37),(R u22 Z2757 22)⟩,⟨⟨(R u71 Z363 71),Z4075,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u57 (R u26 Z1245 26) 57),Z2205,(R u57 Z2924 57)⟩,⟨⟨Z583,Z4140,Z583,Z583⟩,Z1589,Z2389,Z3291⟩,⟨Z774,(R Z1787 u3 3),(R Z2592 u122 122),Z3644⟩⟩,⟨⟨⟨Z141,Z3973,Z141,Z141⟩,(R u22 Z1077 22),Z2034,Z2790⟩,⟨⟨(R u65 Z421 65),Z4092,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u92 (R u84 Z1425 84) 92),Z2256,(R u121 Z3029 121)⟩,⟨⟨(R Z647 u69 69),Z4156,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2433,Z3307⟩,⟨Z799,(R (R Z1843 u44 44) u164 164),Z2646,Z3743⟩⟩,⟨⟨⟨Z288,(R Z4043 u27 27),Z288,Z288⟩,(R u7 Z1143 7),(R u57 Z2070 57),Z2829⟩,⟨⟨(R u26 Z460 26),Z4108,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1476,(R u37 Z2281 37),(R u57 Z3116 57)⟩,⟨(R Z702 u110 110),(R u37 (R u1 Z1672 1) 37),(R Z2484 u110 110),Z3352⟩,⟨(R u65 Z845 65),(R u37 Z1880 37),Z2678,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3939,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z945 84),(R u37 Z1910 37),(R u37 Z2712 37)⟩,⟨⟨(R u7 Z336 7),Z4063,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1202,Z2152,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z540,Z4128,Z540,Z540⟩,Z1562,Z2345,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z749 71),Z1752,Z2560,Z3500⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3958,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1023,(R u101 (R u71 Z1988 71) 101),Z2764⟩,⟨⟨(R u71 Z369 71),Z4079,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1279 121),Z2217,(R u57 Z2928 57)⟩,⟨⟨Z594,Z4144,Z594,Z594⟩,Z1594,Z2404,Z3295⟩,⟨Z778,Z1813,(R (R Z2616 u59 59) u179 179),Z3663⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3977,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u22 Z1088 22),Z2051,(R Z2801 u86 86)⟩,⟨⟨(R u65 Z431 65),Z4096,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u92 (R u84 Z1429 84) 92),Z2260,(R u121 Z3039 121)⟩,⟨⟨Z663,Z4160,Z663,Z663⟩,(R u92 Z1633 92),Z2444,Z3315⟩,⟨Z804,Z1848,Z2650,Z3752⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4047 u27 27),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1149 7),Z2086,Z2836⟩,⟨⟨Z473,Z4112,Z473,Z473⟩,(R Z1495 u125 125),(R u37 Z2290 37),(R u57 Z3124 57)⟩,⟨(R u7 Z707 7),(R u101 (R u65 Z1698 65) 101),Z2488,Z3372⟩,⟨(R u65 Z853 65),(R u37 (R Z1888 u5 5) 37),(R u84 Z2682 84),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3946,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z952 84),(R u37 Z1915 37),(R u101 Z2736 101)⟩,⟨⟨(R u7 Z340 7),Z4067,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u84 Z1225 84),(R Z2167 u122 122),Z2903⟩,⟨⟨Z548,Z4132,Z548,Z548⟩,(R Z1574 u27 27),Z2351,Z3243⟩,⟨Z761,Z1756,(R (R Z2566 u58 58) u178 178),Z3525⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3965,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1049 u5 5),Z2011,(R u22 Z2769 22)⟩,⟨⟨(R u1 Z389 1),Z4083,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2221,(R u121 Z2938 121)⟩,⟨⟨Z628,Z4148,Z628,Z628⟩,Z1600,Z2411,Z3299⟩,⟨Z787,Z1819,Z2626,Z3689⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4035 u27 27),(R u84 Z183 84),(R u84 Z183 84)⟩,(R (R u22 Z1099 22) u150 150),Z2056,Z2806⟩,⟨⟨(R u26 Z446 26),Z4100,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u92 (R u84 Z1440 84) 92),Z2264,(R u92 Z3085 92)⟩,⟨⟨(R (R Z678 u30 30) u142 142),Z4164,(R (R Z678 u30 30) u142 142),(R (R Z678 u30 30) u142 142)⟩,Z1642,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3319⟩,⟨(R u1 Z814 1),Z1866,Z2658,Z3757⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4051,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u71 Z1169 71),(R u121 Z2102 121),Z2843⟩,⟨⟨Z484,Z4116,Z484,Z484⟩,(R Z1499 u125 125),(R (R Z2325 u110 110) u125 125),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z720 7),Z1724,(R u57 Z2499 57),Z3385⟩,⟨(R u26 (R u22 Z869 22) 26),(R u101 Z1892 101),(R u84 Z2686 84),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3926,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u26 Z884 26),(R u101 Z1901 101),(R u84 Z2691 84)⟩,⟨⟨(R u71 Z327 71),Z4056,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1182,Z2126,Z2858⟩,⟨⟨Z500,Z4121,Z500,Z500⟩,(R (R Z1547 u86 86) u90 90),Z2336,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u71 Z736 71),Z1732,(R u121 Z2525 121),Z3424⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3951,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 (R u84 Z1001 84) 92),(R u101 Z1938 101),Z2753⟩,⟨⟨(R Z360 u136 136),Z4072,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1235,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2910⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4137,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1583,Z2385,(R Z3260 u125 125)⟩,⟨Z771,Z1763,(R Z2588 u122 122),Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3970,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1070 u69 69) u86 86),Z2030,Z2780⟩,⟨⟨(R u1 Z402 1),Z4089,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u92 Z1368 92),Z2253,(R u121 Z3026 121)⟩,⟨⟨Z641,Z4153,Z641,Z641⟩,Z1614,Z2427,Z3304⟩,⟨Z796,(R (R Z1839 u44 44) u164 164),Z2643,Z3701⟩⟩,⟨⟨⟨(R u22 Z261 22),(R Z4040 u27 27),(R u22 Z261 22),(R u22 Z261 22)⟩,(R u7 Z1135 7),Z2061,Z2815⟩,⟨⟨(R u26 Z456 26),Z4105,(R u26 Z456 26),(R u26 Z456 26)⟩,(R (R Z1470 u30 30) u157 157),Z2274,(R u57 Z3110 57)⟩,⟨Z690,Z1656,Z2480,Z3327⟩,⟨(R u1 Z828 1),(R u37 Z1873 37),Z2675,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3934,(R u65 Z21 65),(R u65 Z21 65)⟩,Z917,(R u37 Z1907 37),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z332 71),Z4060,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u22 Z1196 22),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z526,Z4125,Z526,Z526⟩,Z1555,Z2342,Z3211⟩,⟨(R u71 Z745 71),Z1749,Z2541,Z3445⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3955,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u92 (R u84 Z1013 84) 92),(R u37 (R u7 Z1971 7) 37),Z2758⟩,⟨⟨(R u71 Z364 71),Z4076,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u121 Z1274 121),Z2207,(R u57 Z2925 57)⟩,⟨⟨(R u92 Z584 92),Z4141,(R u92 Z584 92),(R u92 Z584 92)⟩,Z1590,Z2392,Z3292⟩,⟨Z775,(R Z1788 u3 3),(R Z2593 u122 122),Z3645⟩⟩,⟨⟨⟨Z156,Z3974,Z156,Z156⟩,(R u22 Z1080 22),Z2035,Z2791⟩,⟨⟨(R u65 Z424 65),Z4093,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u92 Z1426 92),Z2257,(R u121 Z3036 121)⟩,⟨⟨(R Z651 u69 69),Z4157,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2434,Z3310⟩,⟨Z800,(R (R Z1844 u44 44) u164 164),Z2647,Z3745⟩⟩,⟨⟨⟨Z291,(R Z4044 u27 27),Z291,Z291⟩,(R u7 Z1145 7),(R u57 Z2074 57),Z2830⟩,⟨⟨Z462,Z4109,Z462,Z462⟩,Z1479,(R u37 Z2284 37),(R u57 Z3117 57)⟩,⟨(R Z703 u110 110),(R u37 (R u1 Z1677 1) 37),(R Z2485 u110 110),Z3353⟩,⟨(R u65 Z847 65),(R u37 Z1882 37),Z2679,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3943 u27 27),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z947 84),(R u37 Z1911 37),(R u37 Z2714 37)⟩,⟨⟨(R u7 Z337 7),Z4064,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u84 Z1213 84),Z2158,Z2888⟩,⟨⟨Z541,Z4129,Z541,Z541⟩,Z1563,Z2346,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z751 71),Z1753,(R (R Z2562 u58 58) u178 178),Z3501⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3959,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u22 Z1024 22),(R u101 (R u71 Z1997 71) 101),(R u22 Z2766 22)⟩,⟨⟨(R u71 Z370 71),Z4080,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1280 121),Z2218,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z599,Z4145,Z599,Z599⟩,Z1595,Z2406,Z3296⟩,⟨Z779,Z1814,(R (R Z2618 u59 59) u179 179),Z3665⟩⟩,⟨⟨⟨Z180,Z3978,Z180,Z180⟩,(R u22 Z1089 22),Z2053,(R Z2802 u86 86)⟩,⟨⟨Z436,Z4097,Z436,Z436⟩,(R u92 Z1430 92),Z2261,(R u121 Z3040 121)⟩,⟨⟨Z665,Z4161,Z665,Z665⟩,Z1635,Z2450,Z3316⟩,⟨Z805,Z1852,Z2652,Z3753⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4048 u27 27),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1163 71),(R u121 Z2093 121),Z2837⟩,⟨⟨Z477,Z4113,Z477,Z477⟩,(R Z1496 u125 125),(R u101 Z2313 101),Z3158⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1703 65) 101),(R u57 Z2490 57),Z3375⟩,⟨(R u65 Z856 65),(R u101 Z1889 101),(R u84 Z2683 84),Z3910⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3947,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z958,(R u101 Z1932 101),(R u101 Z2738 101)⟩,⟨⟨(R u7 Z341 7),Z4068,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u84 Z1226 84),(R (R Z2168 u110 110) u122 122),Z2906⟩,⟨⟨Z551,Z4133,Z551,Z551⟩,(R Z1579 u27 27),Z2353,Z3245⟩,⟨Z764,Z1757,(R (R Z2567 u58 58) u178 178),Z3608⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3966,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1060,Z2023,Z2770⟩,⟨⟨(R u1 Z392 1),Z4085,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2222,(R u121 Z2942 121)⟩,⟨⟨Z629,Z4149,Z629,Z629⟩,Z1603,Z2412,Z3300⟩,⟨Z788,Z1822,Z2632,Z3690⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4036 u27 27),(R u84 Z186 84),(R u84 Z186 84)⟩,(R (R (R u22 Z1100 22) u30 30) u150 150),Z2057,Z2807⟩,⟨⟨(R u26 Z450 26),Z4101,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u92 (R Z1443 u90 90) 92),Z2266,(R u92 Z3096 92)⟩,⟨⟨Z679,Z4165,Z679,Z679⟩,(R u92 Z1644 92),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3321⟩,⟨(R u1 Z817 1),Z1867,Z2659,Z3820⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4052,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1171 71),(R u121 Z2106 121),Z2847⟩,⟨⟨(R Z487 u90 90),Z4117,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1529,Z2330,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u7 Z722 7),Z1725,(R u57 Z2503 57),Z3386⟩,⟨(R u22 Z871 22),(R u101 Z1895 101),Z2687,Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3928,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u84 Z894 84),(R u101 (R Z1904 u69 69) 101),(R u84 Z2692 84)⟩,⟨⟨(R u71 Z328 71),Z4057,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u22 Z1184 22),Z2135,Z2859⟩,⟨⟨(R (R Z514 u3 3) u27 27),Z4122,(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,(R (R Z1548 u86 86) u90 90),Z2339,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨(R u71 Z739 71),Z1734,(R u121 Z2529 121),Z3427⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3952,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u92 (R u84 Z1004 84) 92),(R u101 Z1941 101),Z2754⟩,⟨⟨(R u71 Z361 71),Z4073,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u57 (R u26 Z1242 26) 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2911⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4138,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1586,Z2386,(R Z3261 u125 125)⟩,⟨Z772,Z1765,(R Z2589 u122 122),Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3971,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1072 u69 69) u86 86),Z2031,Z2781⟩,⟨⟨(R u65 Z415 65),Z4090,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u92 Z1374 92),Z2254,(R u121 Z3027 121)⟩,⟨⟨Z644,Z4154,Z644,Z644⟩,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2430,Z3305⟩,⟨Z797,(R (R Z1840 u44 44) u164 164),Z2644,Z3704⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4041 u27 27),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1137 7),Z2064,Z2817⟩,⟨⟨(R u26 Z457 26),Z4106,(R u26 Z457 26),(R u26 Z457 26)⟩,(R (R Z1471 u30 30) u157 157),Z2276,(R u57 Z3111 57)⟩,⟨(R Z700 u110 110),Z1659,(R Z2482 u110 110),Z3328⟩,⟨(R u65 Z840 65),(R u37 Z1874 37),Z2676,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3936,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z938 u3 3) u20 20) u27 27),(R u37 Z1908 37),(R u37 Z2706 37)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4061,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u22 Z1197 22),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z529,Z4126,Z529,Z529⟩,Z1556,Z2343,Z3226⟩,⟨(R u71 Z746 71),Z1750,Z2548,Z3446⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3956,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u92 (R u84 Z1014 84) 92),(R u37 (R u7 Z1973 7) 37),(R u22 Z2760 22)⟩,⟨⟨(R u71 Z365 71),Z4077,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 Z1276 121),Z2211,(R u57 Z2926 57)⟩,⟨⟨(R u92 Z586 92),Z4142,(R u92 Z586 92),(R u92 Z586 92)⟩,Z1591,Z2394,Z3293⟩,⟨Z776,(R Z1791 u3 3),Z2594,Z3651⟩⟩,⟨⟨⟨Z159,Z3975,Z159,Z159⟩,(R u22 Z1082 22),Z2048,Z2793⟩,⟨⟨(R u65 Z428 65),Z4094,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u92 Z1427 92),Z2258,(R u121 Z3037 121)⟩,⟨⟨Z652,Z4158,Z652,Z652⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2435,Z3312⟩,⟨Z802,Z1845,Z2648,Z3746⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u86 86),(R Z4045 u27 27),(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,(R u7 Z1146 7),(R u57 Z2076 57),Z2833⟩,⟨⟨Z467,Z4110,Z467,Z467⟩,Z1485,(R u37 Z2285 37),(R u57 Z3118 57)⟩,⟨(R Z704 u110 110),(R u37 (R u1 Z1678 1) 37),Z2486,Z3357⟩,⟨(R u65 Z849 65),(R u37 Z1883 37),(R u84 Z2680 84),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3944,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z948 84),(R u37 Z1913 37),(R u101 Z2729 101)⟩,⟨⟨(R u7 Z338 7),Z4065,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u84 Z1215 84),(R (R Z2164 u110 110) u122 122),Z2896⟩,⟨⟨Z546,Z4130,Z546,Z546⟩,Z1568,Z2348,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z758,Z1754,(R (R Z2563 u58 58) u178 178),Z3505⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3963 u27 27),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u22 Z1028 22),(R u101 (R u71 Z1999 71) 101),Z2767⟩,⟨⟨Z386,Z4081,Z386,Z386⟩,(R Z1282 u90 90),Z2219,(R u121 Z2936 121)⟩,⟨⟨(R Z621 u5 5),Z4146,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1597,Z2408,Z3297⟩,⟨Z780,Z1817,(R (R Z2619 u59 59) u179 179),Z3666⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3979,(R u84 Z181 84),(R u84 Z181 84)⟩,(R (R (R u22 Z1097 22) u30 30) u150 150),Z2054,(R Z2803 u86 86)⟩,⟨⟨Z440,Z4098,Z440,Z440⟩,(R u92 (R u84 Z1437 84) 92),Z2262,(R u121 Z3041 121)⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z4162,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,(R u92 Z1638 92),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3317⟩,⟨Z809,Z1855,Z2653,Z3754⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4049 u27 27),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1165 71),(R u121 Z2096 121),Z2839⟩,⟨⟨Z479,Z4114,Z479,Z479⟩,(R Z1497 u125 125),(R u101 Z2317 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1704 65) 101),(R u57 Z2493 57),Z3382⟩,⟨Z859,(R u101 Z1890 101),Z2684,Z3913⟩⟩⟩,⟨⟨⟨⟨Z35,Z3948,Z35,Z35⟩,Z961,(R u101 Z1934 101),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z342 7),Z4069,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 Z1227 84),(R (R Z2169 u110 110) u122 122),Z2907⟩,⟨⟨Z557,Z4134,Z557,Z557⟩,Z1580,Z2354,Z3257⟩,⟨Z768,Z1758,Z2573,Z3609⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3967,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1062,Z2025,(R u22 Z2771 22)⟩,⟨⟨(R u1 Z395 1),Z4086,(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2250,(R u121 Z2943 121)⟩,⟨⟨Z631,Z4150,Z631,Z631⟩,Z1604,Z2414,Z3301⟩,⟨Z791,Z1828,Z2639,Z3691⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4037 u27 27),(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R (R u22 Z1102 22) u30 30) u150 150),Z2058,Z2808⟩,⟨⟨(R u26 Z452 26),Z4102,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1447,Z2267,(R u92 Z3097 92)⟩,⟨⟨Z681,Z4166,Z681,Z681⟩,Z1647,Z2466,Z3322⟩,⟨(R u1 Z819 1),Z1868,Z2661,Z3821⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4053,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1174 71),(R u121 Z2109 121),Z2850⟩,⟨⟨(R Z490 u90 90),Z4118,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1530,Z2332,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z723 7),Z1726,(R u121 Z2516 121),Z3388⟩,⟨(R u26 Z873 26),(R u101 Z1896 101),(R u84 Z2688 84),Z3920⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486094 ok2486094)
