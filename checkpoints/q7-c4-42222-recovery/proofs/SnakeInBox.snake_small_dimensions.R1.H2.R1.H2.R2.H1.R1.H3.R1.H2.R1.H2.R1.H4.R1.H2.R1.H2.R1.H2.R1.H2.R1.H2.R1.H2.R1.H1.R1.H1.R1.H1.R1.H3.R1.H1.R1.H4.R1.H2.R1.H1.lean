import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15033983072) (lf 155653) (lf 155653)) (lf 99517145063557) (lf 1679555) (lf 1728691)) (node (lf 1187975) (lf 1062946280693858444) (lf 117112149942421) (lf 3326269)) (node (lf 17044108140563) (lf 12148056213) (lf 139103053652125) (lf 15301927012)) (node (lf 53330676293663) (lf 12953575585) (lf 1071984270166999206) (lf 105564659515436))) (node (node (node (lf 1089541) (lf 136352864600136) (lf 1089541) (lf 1089541)) (lf 6912532515) (lf 14832738445) (lf 2072796)) (node (lf 9731940489) (lf 1450033) (lf 123709622509781) (lf 3342667)) (node (lf 17593863946260) (lf 16644473000) (lf 53332488618016) (lf 1597464)) (node (lf 123708011454609) (lf 55530236715013) (lf 7315742819) (lf 105565196386356))) (node (node (node (lf 188423) (lf 125358553464916) (lf 188423) (lf 188423)) (lf 11342766245) (lf 101553310987325458780586000) (lf 3285391)) (node (lf 10403094675) (lf 91882494582086001678942224) (lf 1794139) (lf 3309935)) (node (lf 981871590655615122) (lf 3959857197) (lf 15504007331) (lf 105563585773596)) (node (lf 15235080355) (lf 7822338331541218279556) (lf 139104127393965) (lf 12482797626))) (node (node (node (lf 79790579942186610048679940) (lf 15301738596) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 102266259734699) (lf 14295916691) (lf 3227927)) (node (lf 46730922074117) (lf 483379) (lf 12839366271999406604316) (lf 12483354682)) (node (lf 2214846487) (lf 11732417495893935505438) (lf 1044961022799544484) (lf 98967321215016)) (node (lf 55528088969221) (lf 43985364631620) (lf 62129789829168) (lf 13893107776)))) (node (node (node (node (lf 548899) (lf 1597552) (lf 548899) (lf 548899)) (lf 125906229502117) (lf 5436448837) (lf 991351)) (node (lf 1433735) (lf 7449485359) (lf 990909030104334484) (lf 3350935)) (node (lf 47830836387863) (lf 34088216215574) (lf 53332690001951) (lf 16644104312)) (node (lf 53328528777233) (lf 581699) (lf 136904835916005) (lf 11543371820))) (node (node (node (lf 2483200005) (lf 14228774996) (lf 2483200005) (lf 2483200005)) (lf 127005338443943) (lf 778319) (lf 2089198)) (node (lf 11879456905) (lf 62125695688745) (lf 136904298930391) (lf 3342673)) (node (lf 1269787) (lf 4228341803) (lf 123709823778976) (lf 14362001432)) (node (lf 1008911880453062800) (lf 97926681079912863791333380) (lf 7449960491) (lf 12080242740))) (node (node (node (lf 1237127) (lf 17047388244) (lf 1237127) (lf 1237127)) (lf 15637749925) (lf 123709085524113) (lf 3178761)) (node (lf 12013756563) (lf 106114751783081) (lf 14832853203) (lf 3219847)) (node (lf 6241394717) (lf 4362510365) (lf 59930162274341) (lf 10469629980)) (node (lf 1351717) (lf 1630279) (lf 1957999) (lf 13893058618))) (node (node (node (lf 110512261111941) (lf 136354877866086) (lf 110512261111941) (lf 110512261111941)) (lf 7315267629) (lf 8043744303020015894674) (lf 3178789)) (node (lf 46732801122309) (lf 3959840787) (lf 139103053766869) (lf 1105987)) (node (lf 6375596055) (lf 140200686117039) (lf 61029808365607) (lf 11274936360)) (node (lf 55528894275589) (lf 119310502125765) (lf 974947) (lf 125357211287616)))) (node (node (node (node (lf 1335429) (lf 2064579) (lf 1335429) (lf 1335429)) (lf 8412526037914533249156) (lf 7315497029) (lf 2039929)) (node (lf 1140957193) (lf 7449600047) (lf 531476438915366934) (lf 3342661)) (node (lf 5838725143) (lf 64875347099670) (lf 53332690051153) (lf 2080903)) (node (lf 53330676293657) (lf 1630403) (lf 136904835915945) (lf 123156845821996))) (node (node (node (lf 11074084997) (lf 1695856) (lf 11074084997) (lf 11074084997)) (lf 26940786663461) (lf 1958095) (lf 17114710206)) (node (lf 14027202705) (lf 62125695672361) (lf 136903762026697) (lf 3244383)) (node (lf 10404369013426501156891) (lf 102816351084699) (lf 6913040483) (lf 917528)) (node (lf 2886000675) (lf 112713432342661) (lf 62129722712109) (lf 123157382692916))) (node (node (node (lf 22541129293829) (lf 136353804124246) (lf 22541129293829) (lf 22541129293829)) (lf 58827831877675) (lf 1728595) (lf 3162383)) (node (lf 29138736029715) (lf 106114751733905) (lf 1810525) (lf 10469212167)) (node (lf 88521223397517) (lf 1423169371576303644) (lf 59380406452260) (lf 123155772080156)) (node (lf 29140078338083) (lf 98531217821735768159698950) (lf 13503516619794991923246) (lf 125356808634426))) (node (node (node (lf 900812293645844612) (lf 2064496) (lf 900812293645844612) (lf 900812293645844612)) (lf 130304007577771) (lf 46734814781461) (lf 3326247)) (node (lf 117110136283283) (lf 12550824099) (lf 139103322218709) (lf 1105999)) (node (lf 12819112095) (lf 864796144299262110) (lf 531481387455791142) (lf 123156577386536)) (node (lf 99517145063587) (lf 7969930299079227113608) (lf 1007699) (lf 16913006656)))) (node (node (node (node (lf 1335443) (lf 117661166649416) (lf 1335443) (lf 1335443)) (lf 3154452519) (lf 14832738501) (lf 8255135803)) (node (lf 3288604689) (lf 16040452267) (lf 118761685926038) (lf 3162443)) (node (lf 18143619768341) (lf 16711688361) (lf 53332622934096) (lf 12080021528)) (node (lf 123705863954589) (lf 46734412161093) (lf 128108474212521) (lf 136350985551916))) (node (node (node (lf 13221798021) (lf 2080847) (lf 13221798021) (lf 13221798021)) (lf 26391030841380) (lf 62128917192777) (lf 3219847)) (node (lf 3422724115) (lf 62126769446953) (lf 1117015867454570708) (lf 3228003)) (node (lf 102814874558611) (lf 102816283967642) (lf 6913024035) (lf 92369446043676)) (node (lf 11476967587) (lf 125908377247941) (lf 62129722466349) (lf 136351522422836))) (node (node (node (lf 22541666230281) (lf 15033303136) (lf 22541666230281) (lf 22541666230281)) (lf 102816082665643) (lf 6107619411) (lf 3293455)) (node (lf 15944596496389) (lf 434227) (lf 53332555767885) (lf 11543830572)) (node (lf 990879889489084564) (lf 4362592303) (lf 130307497435301) (lf 136349911810076)) (node (lf 24741763391493) (lf 8486466157489704943750) (lf 62129856946225) (lf 17047175226))) (node (node (node (lf 95118293049477) (lf 2081020) (lf 95118293049477) (lf 95118293049477)) (lf 792728653582860428) (lf 46734747664404) (lf 3178813)) (node (lf 117110136283269) (lf 3557072917) (lf 139103322218653) (lf 14362402902)) (node (lf 1318945) (lf 35738356162593) (lf 131407143526599) (lf 16912810024)) (node (lf 125906229436579) (lf 8560262142083443753096) (lf 679987) (lf 14227767363))))) (node (node (node (node (node (lf 286725) (lf 15301640259) (lf 286725) (lf 286725)) (lf 125906229469349) (lf 1794253) (lf 15168323762)) (node (lf 1302673) (lf 1433647) (lf 990910679573217476) (lf 3211583)) (node (lf 1677910035) (lf 99517749035156) (lf 8265136760400524181660) (lf 15436144742)) (node (lf 18143888220177) (lf 106115624206496) (lf 1044962122311188646) (lf 11543273516))) (node (node (node (lf 1409359877) (lf 16913072200) (lf 1409359877) (lf 1409359877)) (lf 6912598055) (lf 8707854109071898083468) (lf 16980476124)) (node (lf 10805715085) (lf 26941189365801) (lf 119311441764553) (lf 3178833)) (node (lf 13745371906056) (lf 16644571304) (lf 123709823844560) (lf 13422362648)) (node (lf 864779649745649808) (lf 55531042086981) (lf 8255283307) (lf 12080144436))) (node (node (node (lf 319495) (lf 14227996756) (lf 319495) (lf 319495)) (lf 92919941079177) (lf 101553901283135817486237712) (lf 3293443)) (node (lf 12013707411) (lf 91882494649641645491191824) (lf 6376104027) (lf 3342703)) (node (lf 981886983952621714) (lf 3959857181) (lf 1876069) (lf 10469531676)) (node (lf 12013887651) (lf 8412634141899923931268) (lf 138554371768524) (lf 13087752250))) (node (node (node (lf 79791760533807327459983364) (lf 136354743648356) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 102266259726498) (lf 14698602707) (lf 3195163)) (node (lf 46732801155093) (lf 417827) (lf 123709890978005) (lf 12885426183)) (node (lf 4228128799) (lf 106115691405487) (lf 1062975421309026468) (lf 102265856147496)) (node (lf 29140078338053) (lf 40136872591368) (lf 508967238280806448) (lf 116561118134336)))) (node (node (node (node (lf 9518817198302440767492) (lf 16643981379) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692565637) (lf 6241787981) (lf 7986798679)) (node (lf 1695903) (lf 4228243499) (lf 990910679573102740) (lf 3178821)) (node (lf 5838675991) (lf 64875347197990) (lf 12913153249393756454942) (lf 2064391)) (node (lf 53330676293661) (lf 680003) (lf 128108608659657) (lf 13892943916))) (node (node (node (lf 4630683653) (lf 15033172047) (lf 4630683653) (lf 4630683653)) (lf 783718705347707014) (lf 909391) (lf 17114710206)) (node (lf 14026940553) (lf 62126769446959) (lf 136903762043081) (lf 3277149)) (node (lf 32437539397651) (lf 4228341787) (lf 123709555343520) (lf 15033171992)) (node (lf 1335331) (lf 97926681115943859833552900) (lf 4501501009324950700074) (lf 13893009460))) (node (node (node (lf 1368199) (lf 123159664394326) (lf 1368199) (lf 1368199)) (lf 15637815465) (lf 1008921229322191048) (lf 3211529)) (node (lf 7748434236364146507923) (lf 106114751766697) (lf 14832853147) (lf 3277179)) (node (lf 6241361941) (lf 4362444829) (lf 59380406698052) (lf 13892812828)) (node (lf 24741763391523) (lf 56630687899719) (lf 62129856929895) (lf 116560715481146))) (node (node (node (lf 110512261177481) (lf 16913317990) (lf 110512261177481) (lf 110512261177481)) (lf 7315234853) (lf 1744981) (lf 3309861)) (node (lf 83418980840616371454885892) (lf 12550840499) (lf 121510733455517) (lf 1597575)) (node (lf 6375858207) (lf 140200686117023) (lf 61029808136231) (lf 13892911144)) (node (lf 88253503491431971867082756) (lf 110514274869385) (lf 974931) (lf 126456722931776)))) (node (node (node (node (lf 1597573) (lf 2080835) (lf 1597573) (lf 1597573)) (lf 1368103) (lf 14027432133) (lf 16712016089)) (node (lf 2214731785) (lf 11879702695) (lf 531472590289027094) (lf 3211591)) (node (lf 84023517438318590189256710) (lf 12953493673) (lf 53332690051105) (lf 10469212184)) (node (lf 53330676293649) (lf 1728707) (lf 128108608430249) (lf 125355869110316))) (node (node (node (lf 13221601413) (lf 16644694136) (lf 13221601413) (lf 13221601413)) (lf 22542605918217) (lf 1712209) (lf 3162371)) (node (lf 7674638256168252833928) (lf 62126769446957) (lf 136904298930377) (lf 3277151)) (node (lf 10404369013426501148690) (lf 104466155454634) (lf 7181475939) (lf 16643981336)) (node (lf 6644097059) (lf 125908377215173) (lf 59930565189677) (lf 125356405981236))) (node (node (node (lf 22541666164741) (lf 16913186902) (lf 22541666164741) (lf 22541666164741)) (lf 58827831861283) (lf 5839167571) (lf 3211535)) (node (lf 46730922074131) (lf 797232803100295312) (lf 53332555817045) (lf 10470088732)) (node (lf 121506840682651) (lf 1423172670111186972) (lf 130307766132963) (lf 125354795368476)) (node (lf 55528357404707) (lf 127008023060679) (lf 140203773452463) (lf 12483166266))) (node (node (node (lf 1155085) (lf 2080880) (lf 1155085) (lf 1155085)) (lf 130303739125925) (lf 51132995510293) (lf 3309867)) (node (lf 99516339626117) (lf 12550824083) (lf 123709890928797) (lf 1695879)) (node (lf 10671579287) (lf 1581121) (lf 531485236082032678) (lf 125355600674856)) (node (lf 125905424130211) (lf 8560226109437932765320) (lf 1007667) (lf 17047224384)))) (node (node (node (node (lf 1597587) (lf 123158724870216) (lf 1597587) (lf 1597587)) (lf 56628003282983) (lf 15906480325) (lf 1702428286225432634)) (node (lf 5436088337) (lf 12819226791) (lf 972895731106496662) (lf 3195211)) (node (lf 13745439023113) (lf 12886376616) (lf 436900847076114464) (lf 12482723864)) (node (lf 106113677893777) (lf 55530505183301) (lf 136904835670185) (lf 16912842796))) (node (node (node (lf 7231862348606289805445) (lf 2080975) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 22542538801160) (lf 53331750363153) (lf 3227907)) (node (lf 5570207763) (lf 62125695639569) (lf 1117012018962530504) (lf 3162479)) (node (lf 120407060603027) (lf 4362559541) (lf 106993846205060452603936802) (lf 94568469331996)) (node (lf 12013838499) (lf 117111747289221) (lf 139104127590605) (lf 16912908340))) (node (node (node (lf 40133852274697) (lf 136354475212896) (lf 40133852274697) (lf 40133852274697)) (lf 102815948431523) (lf 5839151123) (lf 3326223)) (node (lf 29139004497941) (lf 3959857203) (lf 53332555767837) (lf 12080021511)) (node (lf 990879889489084556) (lf 4362592287) (lf 1062977070778040516) (lf 16912711708)) (node (lf 55528357437477) (lf 1646665) (lf 62129856716849) (lf 12885450816))) (node (node (lf 112711552966797) (lf 1062946280693907620) (lf 414377900465750036) (lf 3244349)) (node (lf 954848892909928580) (lf 29140413874196) (lf 139103053717709) (lf 15033171975)) (node (lf 18144022470681) (lf 4362477601) (lf 131407143526567) (lf 17047027752)) (node (lf 99517413531813) (lf 876621) (lf 549504032302579762) (lf 14228676692))))) (node (node (node (node (node (lf 286727) (lf 15302418532) (lf 286727) (lf 286727)) (lf 125905424130181) (lf 1794243) (lf 8121147495)) (node (lf 1433745) (lf 3288719399) (lf 990910679573217428) (lf 3244351)) (node (lf 47830433718291) (lf 4228276247) (lf 53332690034775) (lf 917511)) (node (lf 35736342732825) (lf 1597507) (lf 1071984270166769830) (lf 13087637548))) (node (node (node (lf 2483101701) (lf 17047289928) (lf 2483101701) (lf 2483101701)) (lf 88859811084653856798556166) (lf 663631) (lf 16980476124)) (node (lf 14026940557) (lf 35737416622125) (lf 136903762043093) (lf 3211601)) (node (lf 17593863946248) (lf 136352328220840) (lf 1013430876934635680) (lf 647192)) (node (lf 1008911880453079196) (lf 55531042021381) (lf 7449960547) (lf 13087703092))) (node (node (node (lf 581639) (lf 136353669906516) (lf 581639) (lf 581639)) (lf 11879653543) (lf 123709085556937) (lf 3326211)) (node (lf 14161191059) (lf 97318524526761) (lf 8255168603) (lf 3252619)) (node (lf 1286173) (lf 3959791645) (lf 59930162520133) (lf 13087506460)) (node (lf 15235113123) (lf 8412670170696942895236) (lf 130307430383788) (lf 109963645616186))) (node (node (node (lf 79791760605864921497911300) (lf 16913301604) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1417261) (lf 14430134419) (lf 3277083)) (node (lf 46731190509573) (lf 417811) (lf 139103322218715) (lf 12886007872)) (node (lf 6375612447) (lf 106115691405471) (lf 1062977070777794724) (lf 105564391079976)) (node (lf 55528894341157) (lf 43985364631560) (lf 62129789599792) (lf 117660629778496)))) (node (node (node (node (lf 1106053) (lf 16644595832) (lf 1106053) (lf 1106053)) (lf 125906229436549) (lf 7315529805) (lf 974951)) (node (lf 927837191354318982) (lf 4228243495) (lf 1761367) (lf 3195205)) (node (lf 2080563219) (lf 64875347197974) (lf 12913148743045081579550) (lf 2064519)) (node (lf 35736342700049) (lf 811075) (lf 128108608659625) (lf 116559775957036))) (node (node (node (lf 4630814725) (lf 15301640271) (lf 4630814725) (lf 4630814725)) (lf 1035923583015338118) (lf 1712335) (lf 2089150)) (node (lf 11879587985) (lf 35737416605737) (lf 123709622493385) (lf 3162463)) (node (lf 50031738724379) (lf 4501284809600976371738) (lf 1013430876934635680) (lf 15301640216)) (node (lf 2617548835) (lf 117111747322053) (lf 1941613) (lf 116560312827956))) (node (node (node (lf 1630343) (lf 125358687682646) (lf 1630343) (lf 1630343)) (lf 8560081976655523119240) (lf 941365585509941392) (lf 3227913)) (node (lf 1220629) (lf 97318390276241) (lf 14698569883) (lf 196615)) (node (lf 3394345040695296950284) (lf 3557138461) (lf 59380406698020) (lf 116558702215196)) (node (lf 29139809902627) (lf 98530627489893313900199942) (lf 62129856929839) (lf 117660227125306))) (node (node (node (lf 756683911430455428) (lf 17047535718) (lf 756683911430455428) (lf 756683911430455428)) (lf 97318390292645) (lf 51132995625029) (lf 3211559)) (node (lf 99516339626131) (lf 12148170915) (lf 139103053766813) (lf 13422362631)) (node (lf 10805829787) (lf 140200551866543) (lf 531485236082262086) (lf 116559507521576)) (node (lf 88255274414894044026257412) (lf 128107668906183) (lf 974899) (lf 12885819456)))) (node (node (node (node (lf 1204359) (lf 2080963) (lf 1204359) (lf 1204359)) (lf 25841275035683) (lf 14832771277) (lf 16712007896)) (node (lf 3288473609) (lf 12819243183) (lf 531476438915268630) (lf 3227975)) (node (lf 86871553228934) (lf 16711688373) (lf 53332689952801) (lf 11274616856)) (node (lf 87046201075363972919820304) (lf 1859779) (lf 136904835899593) (lf 126455380754476))) (node (node (node (lf 11074183301) (lf 2064463) (lf 11074183301) (lf 11074183301)) (lf 26940786663433) (lf 62127843418185) (lf 3187075)) (node (lf 1204243) (lf 62125695672337) (lf 9150593986187843240136) (lf 3318163)) (node (lf 102815008792731) (lf 104466155454618) (lf 6778806307) (lf 2064408)) (node (lf 3615787041520735256611) (lf 117111478853765) (lf 62129722662989) (lf 126455917625396))) (node (node (node (lf 40133852209157) (lf 17047404630) (lf 40133852209157) (lf 40133852209157)) (lf 10994520702001000833058) (lf 6107603027) (lf 3244303)) (node (lf 46731190509587) (lf 864788446912512144) (lf 53332555816989) (lf 11275395112)) (node (lf 86322065875085) (lf 1564735) (lf 130307497681093) (lf 126454307012636)) (node (lf 55528894275619) (lf 7896134315035445444742) (lf 131407076245678) (lf 136351925076026))) (node (node (node (lf 95117487743109) (lf 16913465464) (lf 95117487743109) (lf 95117487743109)) (lf 130303739125901) (lf 50583239802948) (lf 3178801)) (node (lf 117108525670533) (lf 837768498751226002) (lf 139103322218701) (lf 14227767303)) (node (lf 12819095707) (lf 4362592305) (lf 131407277777123) (lf 11275206696)) (node (lf 99517413499043) (lf 8560262138234951729288) (lf 811091) (lf 13423370312)))) (node (node (node (node (lf 1597603) (lf 125357748158536) (lf 1597603) (lf 1597603)) (lf 6912548903) (lf 13758931085) (lf 16980476124)) (node (lf 5436219409) (lf 16040452263) (lf 118761685827734) (lf 3244363)) (node (lf 18143619768329) (lf 136352328220840) (lf 53332622934048) (lf 12885426200)) (node (lf 123705863938193) (lf 55531042054213) (lf 1049465172316979368) (lf 17047060524))) (node (node (node (lf 1105927) (lf 117661971955796) (lf 1105927) (lf 1105927)) (lf 26391030841352) (lf 62127843385361) (lf 3252619)) (node (lf 3025491222364862709779) (lf 62126769446929) (lf 1117015867454570696) (lf 3244399)) (node (lf 120409073885339) (lf 4362559533) (lf 15504023779) (lf 98966515908636)) (node (lf 15235063971) (lf 125907840311429) (lf 139104127590573) (lf 17047126068))) (node (node (node (lf 40134926016521) (lf 16913268832) (lf 40134926016521) (lf 40134926016521)) (lf 102816082649251) (lf 14430150867) (lf 3277077)) (node (lf 46731190542357) (lf 3557187619) (lf 53332555702301) (lf 12080701492)) (node (lf 990878240020267148) (lf 4228341807) (lf 1062977070778040484) (lf 17046929436)) (node (lf 29139809902597) (lf 44535120453701) (lf 62129722499121) (lf 13087801408))) (node (node (lf 918828891648401540) (lf 1062946280693907596) (lf 50583239688212) (lf 3277117)) (node (lf 954862087049461892) (lf 12148170917) (lf 121510330736797) (lf 15033491552)) (node (lf 35736342749209) (lf 35738289045536) (lf 131407143297191) (lf 98967589650476)) (node (lf 95119098552453) (lf 876635) (lf 1859795) (lf 14362894422))))) (node (node (node (node (node (lf 286739) (lf 917571) (lf 286739) (lf 286739)) (lf 99517413499013) (lf 119860593524930) (lf 8121147479)) (node (lf 1302663) (lf 4228259887) (lf 972894631594852500) (lf 3277119)) (node (lf 2080579607) (lf 4228177943) (lf 53332690034719) (lf 1106032)) (node (lf 53328528777241) (lf 565315) (lf 1071983720075411622) (lf 109962706092076))) (node (node (node (lf 4630585349) (lf 14227767375) (lf 4630585349) (lf 4630585349)) (lf 127004935774371) (lf 647239) (lf 16980476124)) (node (lf 10805715081) (lf 62125695688749) (lf 123709622509769) (lf 3244369)) (node (lf 17593863929864) (lf 1531963) (lf 123709823844512) (lf 14227767320)) (node (lf 1008911880453079184) (lf 97926090784102505085681668) (lf 8255299691) (lf 109963242962996))) (node (node (node (lf 1122439) (lf 16913170516) (lf 1122439) (lf 1122439)) (lf 11342749833) (lf 123709085556881) (lf 3350935)) (node (lf 10403111059) (lf 106114751783085) (lf 4501428942933745877018) (lf 3187075)) (node (lf 51129505521691) (lf 4362510381) (lf 55531981545509) (lf 109961632350236)) (node (lf 8338730055520019054755) (lf 8412670172895966150788) (lf 138554371571884) (lf 12482895930))) (node (node (node (lf 92918464454789) (lf 17047519332) (lf 92918464454789) (lf 92918464454789)) (lf 3288703013) (lf 14698569875) (lf 3178785)) (node (lf 46732801187861) (lf 3959840803) (lf 123709890977949) (lf 1597447)) (node (lf 4228112407) (lf 140200686117051) (lf 1892455) (lf 13087604776)) (node (lf 55528357404677) (lf 43985364615176) (lf 62129655382064) (lf 123158187999296)))) (node (node (node (node (lf 1204357) (lf 2064451) (lf 1204357) (lf 1204357)) (lf 8412490009117514285188) (lf 6241755205) (lf 974935)) (node (lf 1187857) (lf 7449468967) (lf 531476438915366982) (lf 3227973)) (node (lf 5838659603) (lf 64874541793302) (lf 1843297) (lf 2080775)) (node (lf 53328528744465) (lf 1614019) (lf 136904835915977) (lf 117659287601196))) (node (node (node (lf 10000343173) (lf 917583) (lf 10000343173) (lf 10000343173)) (lf 1384489) (lf 1695943) (lf 17114710206)) (node (lf 14027071633) (lf 26941055115281) (lf 136904298930389) (lf 3211615)) (node (lf 10404368998033204142098) (lf 105015911211163) (lf 1859683) (lf 15435874328)) (node (lf 6644080675) (lf 125907840344261) (lf 62129722712165) (lf 117659824472116))) (node (node (node (lf 1122313) (lf 14362214486) (lf 1122313) (lf 1122313)) (lf 1400875) (lf 1008921229322190992) (lf 3326217)) (node (lf 15944596496403) (lf 106114751766673) (lf 120960977617050) (lf 1105944)) (node (lf 88521223397525) (lf 1423172670513840156) (lf 55531914428452) (lf 117658213859356)) (node (lf 55528088969251) (lf 98531217785703672605851654) (lf 62129856897071) (lf 123157785346106))) (node (node (node (lf 900799099506311300) (lf 16643981424) (lf 900799099506311300) (lf 900799099506311300)) (lf 97318390292621) (lf 51132995624981) (lf 3309863)) (node (lf 117108525670547) (lf 12148170899) (lf 123709890928845) (lf 13422878792)) (node (lf 10805829783) (lf 140200551866527) (lf 531485236082262054) (lf 117659019165736)) (node (lf 95119098552483) (lf 8560262142083443769540) (lf 1007715) (lf 136352327729216)))) (node (node (node (node (lf 1335431) (lf 116561655005256) (lf 1335431) (lf 1335431)) (lf 2751782947) (lf 15906513101) (lf 8255266875)) (node (lf 5435957257) (lf 12819226795) (lf 118761685926086) (lf 3342663)) (node (lf 117658348609670) (lf 16711590057) (lf 53332555735073) (lf 11543085080)) (node (lf 106113677910173) (lf 1613893) (lf 136904835899561) (lf 11543642156))) (node (node (node (lf 13221666949) (lf 2064591) (lf 13221666949) (lf 13221666949)) (lf 26940786647049) (lf 62128917192781) (lf 3195139)) (node (lf 1543675923) (lf 35737416572945) (lf 1008925627905638600) (lf 3342687)) (node (lf 120407194837147) (lf 104466155389082) (lf 7181492323) (lf 2080792)) (node (lf 11208532131) (lf 125907571875973) (lf 62129722662957) (lf 12080513076))) (node (node (node (lf 40134925950981) (lf 125359358771296) (lf 40134925950981) (lf 40134925950981)) (lf 10994736874783114616866) (lf 5704933395) (lf 3260687)) (node (lf 46732801122323) (lf 1466419) (lf 51133398294557) (lf 11543085063)) (node (lf 720662262378037388) (lf 4362592315) (lf 130307766132933) (lf 10469900316)) (node (lf 29140078370853) (lf 8486430125394151096454) (lf 139654017433774) (lf 16912957498))) (node (node (node (lf 95118293082253) (lf 17047683192) (lf 95118293082253) (lf 95118293082253)) (lf 130304007577765) (lf 50583239802900) (lf 3309873)) (node (lf 117110136348821) (lf 1482805) (lf 123709890863261) (lf 14228185172)) (node (lf 12819095703) (lf 4362592289) (lf 131407277777095) (lf 136350717116456)) (node (lf 125905692565667) (lf 8560262142083443769480) (lf 811059) (lf 1597519)))) (node (node (node (node (lf 873787397950718084) (lf 13422690376) (lf 873787397950718084) (lf 873787397950718084)) (lf 3154436131) (lf 15906611405) (lf 2072812)) (node (lf 2951695242168969035784) (lf 16040583343) (lf 118211594469526) (lf 3260747)) (node (lf 18143619751945) (lf 16644571316) (lf 53332622835744) (lf 548888)) (node (lf 123708011454621) (lf 46734143692805) (lf 1117020816129196200) (lf 102266661453876))) (node (node (node (lf 73735) (lf 123159530176596) (lf 73735) (lf 73735)) (lf 26391030824968) (lf 62128917192721) (lf 3260675)) (node (lf 10134659219) (lf 91880723694654925561987088) (lf 1117015867454554312) (lf 3285391)) (node (lf 837756402579759250) (lf 4362559517) (lf 15369789603) (lf 102265050841116)) (node (lf 12013854883) (lf 125908377182341) (lf 130307497500845) (lf 105565599039546))) (node (node (node (lf 40134926082057) (lf 17047486560) (lf 40134926082057) (lf 40134926082057)) (lf 95669055742114) (lf 14698586323) (lf 3211543)) (node (lf 29138736029701) (lf 3557187603) (lf 51132995575837) (lf 12482723847)) (node (lf 990879889489035404) (lf 4228341791) (lf 8707908163813707907236) (lf 94569274638376)) (node (lf 55528894308389) (lf 44535120437257) (lf 62129789829200) (lf 109964048269376))) (node (node (lf 9961593105864873607174) (lf 1062944631225090188) (lf 119311307530437) (lf 3309885)) (node (lf 1237015) (lf 12148170901) (lf 139103053717661) (lf 15301640199)) (node (lf 53328528793625) (lf 12953575601) (lf 1071984270166999238) (lf 102266124582956)) (node (lf 125905692598437) (lf 12175328519692063703106) (lf 1859763) (lf 15033172035))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x147243dc3b30905 0x148243ec4d50a0a 0xc3226ec43709ba 0xd6c43fc4910bf2) (w 0x15ba440c1110a12 0x101a441c2230b9e 0x124a442c4ed0a02 0x222630788878216)) (q (w 0x232445c39d08e9 0x19d2446c19d0332 0x187233ac6510d8e 0x1b1434e488f89e2) (w 0x224600583ff0c76 0xdc2449c0cd0605 0x101a44ac083010a 0xc3244bc4e509ea))) (q (q (w 0x101a44cc49f01fe 0x127a44dc4e909f6 0x18f431d489d88c6 0x1b24329463b8016) (w 0x18f6005807f0c6e 0x83e0078019041d 0xa0413e81b904c5 0x227e02780b28373)) (q (w 0x191e03f86470cb5 0x1dc140465b8d2e 0x15bc2fb830e9143 0x3dc18148a38c1a) (w 0x19443638648914b 0x17ea453c07f00ca 0x117424b48a988a2 0x22b610e856e9157)))) (q (q (q (w 0x180a457c5ad0c3d 0x13fc31248b188be 0x5cc06381149167 0x14f42c68580818f) (w 0x136c0c5851c82e7 0x22de22e849a916b 0x188245cc3550c59 0x226c31048bb89fe)) (q (w 0x22f629f86029137 0x22fe2fe847f0ac1 0x1a6a460c41f0b8d 0x1fc1ff86530d92) (w 0x23162e785cb1187 0xc3a0dec1bd0c05 0x162430a48c781fe 0x1f0c370801e9193))) (q (q (w 0x1bdc414808c8f87 0x1fee3fd801e9197 0x187a466c5bd0c49 0x1b2433148cf8b7a) (w 0x234626d847c8cc7 0x11e2469c4d10c45 0x104c1e348d588a6 0x18b246bc3f707ea)) (q (w 0xd9c19a48d986ce 0xb26164808c91b7 0x2376216842f07ed 0x237e14a81710119) (w 0xc2a1b2c3650119 0xe441fa48e185b2 0x14c42a748e3871e 0x239e16c82fa91cb))))) (q (q (q (q (w 0xfdc1fa83ad089d 0x23ae1d9856091d3 0x126a474c8e911ad 0xebc22748ed87a6) (w 0x23be46e83f507ee 0x23c620d84190c39 0x1582469c5ad11a5 0x16f42ae48f38a7a)) (q (w 0x23de0fa830291eb 0x23247cc53d0ab5 0xd1c3cd48fb852e 0xda41b5808c91fb) (w 0xd1c19d877e91ff 0x226e44d875a9203 0x1882481c4f90c41 0xb14046490589a2))) (q (q (w 0xce40b888fa920f 0x24260b688fb866a 0x12121b2c36306c9 0xce2485c4ff08ba) (w 0x4d419c490d84b6 0xdb41b7808c921f 0x244e19e87d69223 0x127a34dc69b07fd)) (q (w 0x16b4312491587a6 0x24661d9855a922f 0x218a48dc25b0665 0x124248ec7b903be) (w 0x24c1be491f88a6 0x20c0d44921812a 0xa6419941a5834a 0xf520d4c5d7053e)))) (q (q (q (w 0x179a1ecc3d90b26 0x249615e8923887e 0xffa493c5310a99 0x14a231ac6350d32) (w 0x15f412646998892 0x8141df85608afb 0x24ae2c585609253 0x1222496c53d0766)) (q (w 0x1afc343492f88be 0x13a449746878cae 0x24c610e823a925f 0xc3a499c21d0471) (w 0xc2a49ac0410086 0x160a49bc60d043a 0x24e629e83d30b16 0x158249dc43907c9))) (q (q (w 0x17c091493d876e 0x8641ae830a927f 0x18e4329807f1283 0x41c304800b0c6e) (w 0xa0231cc2e10206 0x190434f494380f6 0x76411f464187fe 0x251607184788d3f)) (q (w 0x49a4a3c58d0ab9 0x165430a494980be 0x25360c389489297 0x23524a7c39d08f9) (w 0x17d423c4951873a 0x15324aac54f12a7 0x253a4abc5310b6e 0x644090495989b6)))))) (q (q (q (q (q (w 0x25761ce855092b7 0xa024afc5130241 0x14c42a549618842 0x1a7634e83fe92c7) (w 0xf9a4b2c4390a41 0x3744a649678872 0x25ae104830292d3 0x18e24b6c45308ed)) (q (w 0x25be093812100b2 0x1fc35186c70ca1 0x25ce03d827e92e3 0x50a4bac58f0c29) (w 0x194c03f49778182 0x25e60c385208ca7 0xafc33ac67500fd 0xb3c163808c857f))) (q (q (w 0x25f60cd836492f7 0x25fe085860f0619 0x127a4c0c2130479 0x17e423b498381fe) (w 0xe744b1498585f6 0x261e0ef88e692c7 0x262608381030c79 0x26024c5c5f108ed)) (q (w 0x38c0934981809e 0x263e0668126931b 0x18824c8c8bb10f1 0x20ec19f875d110a) (w 0x10ec1f24885902a 0x20ec44b86209327 0xb641874897902a 0x265e4828476932b)))) (q (q (q (w 0xc0a4ccc1df047d 0x1a841ff499b85d6 0x1a86159887287ff 0x19324cec5410c05) (w 0x40c091464d8d8a 0x26860858122933f 0x2a347c6c50d1d 0x9e2319c6c70c66)) (q (w 0x25524d1c1ef04b6 0x1b8404649a5873a 0x269e21c85e68dc3 0x18b24d4c4530925) (w 0xb4416449ab91fe 0x18bc1aa89368593 0x26b6264849685a3 0x157e0ff853d0abd))) (q (q (w 0x153a4d7c1ff11e5 0x11d24d8c5f508e2 0xb1c1c149b388a6 0xe0a4dac8ff011a) (w 0xd9c1c149b782f2 0x26ee1aa83829373 0xcd21e3c38f078d 0xaec2f249bd8996)) (q (w 0x1afc32b49bf887e 0xd84343807e8caf 0x270616583208d0f 0x270e1b3883b06c9) (w 0x101a4e2c3d30939 0x1792375c6eb0de6 0x199a379c4330b92 0x1be2333c6510d8e))))) (q (q (q (q (w 0xf7424749c7893a 0x199c03f49c98a32 0x272e2e486308ccf 0x26c423a49cd8bca) (w 0x274646c875c939f 0x180a4e9c3670c5d 0x38c4c249d5837e 0x1c540ef872c93af)) (q (w 0x1b863e486e093b3 0x276e20f842104f9 0xcd24eec1c911cd 0xb3404649df8272) (w 0x278e17b831e93c3 0x15344f2c5f705f5 0x237e05688de93cf 0x9e24f4c5c90add))) (q (q (w 0x18dc00549eb84c6 0x27b601a89ea8c6f 0x124232bc65700fd 0x15fa4f7c4530216) (w 0x14c42b749f187a6 0x18bc379852893e7 0x12406346f391fe 0x27d614c825e818f)) (q (w 0xf5a038c04700e1 0xe441ea43d78722 0x175e21885d687ab 0xf0a1e2c38f0789) (w 0xe4c23443c3871e 0x8b6025822c88d3 0x1752115c04b0455 0x12408b45d58862)))) (q (q (q (w 0x4560248114822f 0x113a225c42d0895 0x10b4226444f885a 0x1be023806e885b) (w 0xf02036c04700d9 0x10408943c1871e 0x110621284408227 0xf3a1e6c0450799)) (q (w 0x1141e843cf808a 0x18601f806087a3 0x192031c03f00c5 0xe1c1d34065807e) (w 0xeae1c383aa874f 0x1432226c4290a15 0x10ac2e8450b8852 0xea61c383a88a1b))) (q (q (w 0x14ea221c4250885 0x10c112453b871a 0x174617688f6844b 0x157a1ecc39107b1) (w 0x1834441455f8b1a 0x229e01f88a69107 0x242246bc8e311ad 0x10c40d4408b8116)) (q (w 0x23de07189a48353 0x226a440c60f1101 0x1044c4489b8e8a 0x238e47188e89213) (w 0x2a322c6450015 0x190c005463f8c7e 0x190e32a807e8017 0x1fa328c65100fd))))))) (q (q (q (q (q (q (w 0x1ae429d407f8cb2 0x186e365861a8a77 0x1aea32ac6c70d59 0x1b1c32846598d8e) (w 0x1a36364868c8ca3 0x1a6a31bc6c90c6d 0x1b1434a469b8d92 0x198636286608d2b)) (q (w 0x18fa29dc6c50a75 0x1ad4005463f8d7e 0x1fe35a807e8017 0x19c2327c6890c9d) (w 0x1a2434046718d12 0x191634486448d03 0x7a1cac395003d 0x100400f438f871e))) (q (q (w 0xe4e1c9801e8803 0x7a1c2c385003d 0x101400f43918722 0x1a26373801e880b) (w 0x7a356c7f7003d 0x1e1400f46b58fea 0x1aee3b3801e8d73 0x7a35fc815003d)) (q (w 0x1d1400f46c5900a 0x1b263fe801e8d8f 0x7a365c7a5003d 0x203400f46e78fba) (w 0x1c86390801e8e8b 0x7a3b3c811003d 0x202400f47859002 0x6e00d8406803f)))) (q (q (q (w 0x101a009c013080d 0xe241e6401d803a 0xf3e1c483ce879b 0xf321e8c38907a1) (w 0x109c1e743cd884e 0xf4621383d0879f 0xf521ebc42f07ad 0x1ba41c243d5885e)) (q (w 0xe460268390870b 0x1ab2203c03d0d11 0x10bc1ec46898de2 0x10be37786b487b3) (w 0x1aea356c6d90d71 0x1c4435f46b58daa 0x1aee38086c48d73 0x1b2235fc6d30d8d))) (q (q (w 0x1bdc3fd46c58df2 0x1b2636e86ca8d8f 0x1d12365c6e50dcd 0x1b3c39046d38e12) (w 0x1b9e38687668db3 0x7a37bc6fd0f09 0x183c4f7401f8e0e 0x22e043808a8e43)) (q (w 0x238a3a2c74b1135 0x10431c476791de 0x1e1600d86c68c73 0x12223d2c2d90619) (w 0x4d419b47dd8c02 0x17ea3fac365011a 0x14cc2fd47f78a6a 0xb1c16787f48ff7))))) (q (q (q (q (w 0xb7416f863a858f 0xbcc17884048feb 0xe42e182808ffb 0x1a2431e4801877e) (w 0x1bec31e4805870a 0x1dfa404c7ff1056 0xf02406c33f0696 0x15842ae88118836)) (q (w 0x226e2c4853d102b 0x203439d833d0e7d 0x238e15985e6901b 0xf42474c1db12ad) (w 0x8ea32dc4270cb6 0x8f2477c2170396 0x262648482190546 0x1eea4f7c3150fe5))) (q (q (w 0x85c48449f7862a 0x7400d86d293f3 0x27f645c897e93f7 0x1e124fcc21913f1) (w 0x17c49d4785803a 0x21ac2c7882293ff 0x1afa500c6150c42 0x1f0a501c01d0036)) (q (w 0xfc2502c01d0036 0x743564a0787a6 0xf2424e4a098036 0x283621b88c29417) (w 0x1b9a507c39f07cd 0x149c42e4a1185da 0x2194438839d12ce 0x2804435805f1192)))) (q (q (q (w 0xd5c1708735126e 0x162410488f29403 0x23ce1cb839d10ca 0x21c4509c05f12cd) (w 0x12a4411885d11e6 0x24dc429886b0956 0xb8439a8a0112fe 0x1852479c84706ae)) (q (w 0x28562c78a018956 0x1e6a50bc5b712b9 0x1f5c3dd88f3067a 0xcec3eb48f38c42) (w 0x23ce47986211433 0x286e07980ed0da5 0x23ce47983730645 0x1b2a50ec0ff0939))) (q (q (w 0x287e00e801b0026 0x7400d80130d91 0x288e0ef82fa9443 0x2822512c45708ed) (w 0x12a42934a098026 0x115c08180bc944f 0x28ae029823a9453 0x49c09080591211)) (q (w 0x28be02f823e945b 0x28c602c818f024d 0x199412b812f0659 0x95e03f86570ce6) (w 0x28124fdc01313f5 0x27dc3f84a058026 0x208c1cb8a129467 0x232429e84ab0ac2)))))) (q (q (q (q (q (w 0x12ac4a54a358b12 0x28e607182fa946f 0x219451c81c91469 0x24dc429886b1446) (w 0x15c2511c0e312fe 0x22e45114a358a62 0x288e39a884705c2 0x28d6306821d1469)) (q (w 0x288e3eb8a2310e1 0x28ee3218695079d 0x162425983d50b05 0x87443588c90a7a) (w 0x77c432830f0426 0x214c307810b05f6 0x21e4511885d144e 0x21d41708a3301c6))) (q (q (w 0x211c39a87d70e1a 0xf82479c8f30c42 0x15fc1cb8a238792 0x17942d685c90ab6) (w 0x14a2513c53d0bce 0x17242f04a3d8866 0xffa520c5ad147f 0x153a521c4d309b2)) (q (w 0x16dc4d34a45873a 0xa742eb4a478562 0xf4c29e89390afe 0x6400880fa8baf) (w 0x292e106893c9493 0x293629e85890ab9 0x293e06e84db08ed 0xdf2528c4390bc9)))) (q (q (q (w 0x295615c8a538322 0x295e0c881850ea1 0x153252cc5c90c51 0x1eac5104a5b83b6) (w 0x48a510c5bb0f57 0x280a52ec041007e 0x245c2a64a038026 0x1f863f08a1e94bf)) (q (w 0x287e1aa862d1091 0x1e12530c33b0f59 0x29843e547858026 0xebc2c5855a94c3) (w 0x1154269847694c7 0x16bc299854c94cb 0x3f606080fc94cf 0x21e2534c4b31295))) (q (q (w 0x6c35a4a6b8c5a 0x1a72536c013003a 0x1dac5364a6f8b6a 0x23cc31087788ed7) (w 0x29b61d1869a91e7 0x11e2538ca670aa2 0x18dc22b85fb0a8e 0x2552539c1cf03c2)) (q (w 0x29b65398a6714da 0xba423c83a50c6d 0x29b653685f905ce 0x73c29a89b10bf5) (w 0x10fc04f4a7385ce 0x17ea04fc0590576 0x1a6a53ac38b071a 0x199c0ca4a778a6e))))) (q (q (q (q (w 0x11e420783a8832b 0x1a2c31b845708ee 0xd4a333c6510ca6 0x63c04f4a798396) (w 0x29b65328a6c813f 0x34c0708a730c6d 0x130c23b4a7394da 0x5a40904a7b88aa)) (q (w 0x6341be4a7d82fa 0x29dc2fd4a7f856e 0x115c082839907a2 0x24fc21c83e707ca) (w 0x199c31b869500be 0x29d452e86530c86 0x162c2eb439994ca 0xe2c1c384788baf))) (q (q (w 0x135c53d84c694eb 0x1382096c455025a 0x11e2263c6410d56 0xe62207c477081e) (w 0x1386003800105d2 0x1784355c2b106a5 0x103c34d85a50b42 0x299453a8a4f0bf6)) (q (w 0x10dc26c851894ef 0x29e410b81b49503 0x25a41d488d09507 0x29d431b82531506) (w 0xac411e4a8394ba 0x2a161968353060e 0x4bc542825106a5 0x14c0918127030e)))) (q (q (q (w 0x142c540869b1506 0x299453b85f508a6 0x297453a8a6d0cc6 0x14c355823e84a3) (w 0x11e45278637005a 0x138412885f905ce 0x1a2c33c8a7514da 0x195c35986530ca2)) (q (w 0x103c34d425194ba 0x194c12885f10c2e 0x94652e8a6514ea 0xa3c29d85470471) (w 0xea2270c2a90b9e 0x17942f084390a8a 0x18d434e868b09c2 0x16842f044e18552))) (q (q (w 0x17ec270c4e10b4a 0xaa4003800105d2 0x8540d782388003 0x14c016823e835f) (w 0xaa40d784e085d3 0x10e42d783a8835f 0x1a2c2e685e50bc2 0xb9c31d86330d3a)) (q (w 0x417481af0bf6 0x299453a8479081e 0x29e2000c2a914ba 0x17c0e783a911a2) (w 0x191410a823d0472 0x8f20d7c68114ea 0x1a2c0d742158432 0x299453a83ff0c6a)))))))) (q (q (q (q (q (q (q (w 0x142c10a8a8100a6 0x2994000845308ae 0x6be35782a914ba 0xa3c11c81db06a5) (w 0xea41ff8681149e 0x1a2c23c82a905d2 0x299453a840f0c6a 0x17842db835289c3)) (q (w 0xba452783a909c2 0xffc34082a908f2 0x29d420786350d16 0xa3c2f2435394ca) (w 0xaa402f8439047a 0x6bc2f8835289c3 0x104423e41af89c2 0xd4e21b84d90bce))) (q (q (w 0x14ee21284290a3d 0x17822a2c00b0cfd 0xa3414882390a92 0xe5430145a18552) (w 0xae41be46798726 0x1a062de88608cff 0x11f2355c6c10a19 0x179c536c40b0812)) (q (w 0x109421585e494ef 0x2a06283851c94f3 0x2a0e020803f0249 0x215a542c5390ae1) (w 0x1a72543c7910412 0x18dc31d86530b9a 0x8e4012823c9513 0x131e20784c69517)))) (q (q (q (w 0x2a360fa89430039 0x1482547c1c90471 0x73c2a641898312 0xc3c08d823c9523) (w 0x1e02549c21705c6 0x179a54ac2b10572 0x181c48f4a97947a 0x2a6e25385269533)) (q (w 0x74009801b003d 0x2a762dd88319062 0x49a54fc5c11061 0x2182550c0590306) (w 0x20a43c24aa3953a 0x20a603b88fe8f0b 0x74009801b0dcd 0xa3c3294aa5906e))) (q (q (w 0x1102553c5e114e2 0x17842f3828f12e2 0x115c069847892e3 0x16bc2a483ff0c8a) (w 0x145c4b74aa98b6a 0x2a2422b80d308ee 0x1c2c2f085e7086e 0x179c21f8835101e)) (q (w 0x1c2c0f081cf1552 0x194a555c835101e 0x2a9c2da869b0432 0x299c11c823f00b2) (w 0x20d4407870b1556 0x34c0808120954f 0x29c42da869a8203 0xd7c1864a7194ce))))) (q (q (q (q (w 0x28c430482509557 0xe5c29e892a955b 0x17ac302847910d6 0x25ec450808c9257) (w 0x11442d684cf026e 0x185c2e680010bc2 0xa0c3868837106a 0x1a2c32a850a826f)) (q (w 0xba41d4851d0cab 0x114c46884db030e 0x185c09b80010eb6 0x4de1a984e1106a) (w 0x15ba0d7c69b035d 0x158c29e886b0436 0x2a942fa85ad075e 0x173409b80010bc2))) (q (q (w 0x24ac1a981af0c2e 0x203c55684e11046 0x643287f1106a 0x25c22dcc5b914ed) (w 0x17bc1d1865314e6 0x154414780590bd2 0x28bc11c823f0a9a 0xac42db81db0bc2)) (q (w 0x18e410c830e8bdf 0x18e617086090c86 0x191c1cc861707fd 0xebc03d84228733) (w 0x179455285ad0866 0x21942e681370bc2 0x4de270882314ca 0x1a2c22b83a91289)))) (q (q (q (w 0x4dc1ff86350c8a 0x8f209bc39909c2 0xffa1ccc23f035a 0x17c430b8619081e) (w 0x14c0f0823e89c3 0x24ae30883229143 0x14fc2b14a7386e6 0x2abe53988f294ef)) (q (w 0x16c43cd82090001 0x21940d785cd0bc2 0x203c17b8aa7155a 0x65328353106a) (w 0x7340ef81370eb5 0x1e6c1a181c903ba 0x1eec16d834105f6 0xd4c5328a310002))) (q (q (w 0x1fc441a880f0e16 0xc2c45089f88003 0xe0c1aa82e1061a 0x1e6c379808f059e) (w 0x20d4407870b0bde 0x208a09bc70d106e 0x196c02982e907c6 0x84c10c89f91272)) (q (w 0xc34185885310d6 0xd54170897f126e 0x1bcc04782cf0706 0x20dc41a880f0e16) (w 0x115434d41af8e1a 0x179c1d485b108f2 0x2524093844100a6 0x16c454b43538b72)))))) (q (q (q (q (q (w 0xd4c0ca812d0d36 0x191c34786a309c2 0x16e432186530ca2 0x20dc04786f286a7) (w 0x25041a944e18e1a 0x6bc3cd82e109c2 0x20d4407870b108e 0x219442e87f10e6a)) (q (w 0x1fc439a8847026e 0x1824000885d10e2 0x211c39a887110f2 0x208c2198a0e8003) (w 0x27e429384a70a52 0x25fc186823510a6 0x21741aa82e10616 0x203c17b82510706))) (q (q (w 0xa843f88609106a 0x419082bb0552 0x21c439a88470c22 0x58c170830c8003) (w 0x182400081070242 0x1bcc42e40018e6a 0x18ec31c808f013e 0x20d4407870b1526)) (q (w 0x21c4304870d106e 0x57c03980e101a6 0x1ce06e875b019a 0xac41c188290f35) (w 0x27e38688370542 0x1cc09bc1071555 0x1d6c0af82e1013e 0x182400080cd01ba)))) (q (q (q (w 0x1fc439a884710f2 0x19a40f6400190e2 0xc2c4fc830c80e7 0x72c10b8238813f) (w 0x8d6029869e835f 0x2128c1af0c76 0x23cc31087d7155e 0xd4e2e5856c8003)) (q (w 0x1d82270c4630c05 0x230a2dcc7630676 0x15722e6ca5d14ea 0x2a422f7c53d0b16) (w 0x10ac2ef46398a6a 0xe1c23a469f884a 0x46c11d46f38716 0x20de22886029053))) (q (q (w 0x1d4407680f30ded 0x856154821491e7 0x283e0bf81070249 0x297617782ed0d8d) (w 0x7a548c099024d 0x2a4e18182ef05da 0x2552161c6770585 0x8f233bc3a503c2)) (q (w 0x14d431d4a97860e 0x38431d4aa78d3a 0x3b40798688955b 0x8fc3198072955f) (w 0x4de170813680e7 0x152a4a0c2e11281 0xa844dd4ab18a66 0xa3c14482389377))))) (q (q (q (q (w 0xb9e17387f69567 0x1fde07980ed0d8d 0x2ad60b081690a39 0x296a55bc3d107c9) (w 0x115c23c4ab98a66 0x119c17786029577 0xd7c1ae8642957b 0x2b060668478957f)) (q (w 0x178421f84371189 0x16942fd48c58bce 0x2b0e07683028b4b 0x6dc52688110ac1) (w 0x15fc2e9822b0022 0x20462c4853d0b06 0x2b1606e81851291 0x2b1e2a585f508e9))) (q (q (w 0x12a430a4ac9873a 0xa7614e822a9597 0x8f2566c5830afe 0xc543cf4acf843a) (w 0xe9c346864a95a3 0xb8c172863695a7 0x16ce2d98ab895ab 0x2ae602980d9024d)) (q (w 0x161c2c981bf0455 0x45256bc5ff0afe 0x253c4114ad982de 0x231c24c4adb8b36) (w 0x25b422885f910a6 0x21ac306821d149e 0x1de44b488230b1e 0x217426d861315b6)))) (q (q (q (w 0x25a43bc48c781ba 0x21942ca85971046 0x1fc2463c85d118e 0x77c2a74adb8692) (w 0xf3434a869c95bb 0x135c2b785710b96 0x87423e88d509be 0x203c29880dd0c1a)) (q (w 0x296443c4adf906a 0x24ca570c60d0ade 0x220c5164ae38572 0x203c0c28ae3039e) (w 0xe9429880dd106a 0x27da56fc3db15be 0x167456f87f1130e 0x8bc43880dd0ace))) (q (q (w 0x279456e49f78a86 0x2b1451949e583be 0x2b76554854a9467 0x28ca56fc3150fe1) (w 0x163c411839d13ca 0x27de06e89f710d6 0x28f2519c4a90939 0xf2c4b683e509a2)) (q (w 0x28f45198852947b 0x2524091817901fe 0x208c1eb805f01ba 0x21942c4859510d6) (w 0x27de463870d13ee 0x119431681770229 0x12a4519c497093a 0x25444298879147b))))))) (q (q (q (q (q (q (w 0x165c41183d710ca 0x27dc3bc859b0b22 0x231e38680dd118e 0x277a4a8c4a51155) (w 0xbc448d49df85e6 0x27de4ef86e71237 0xf32572c1e905f5 0x15c4573c6370d26)) (q (w 0x2ba62f5845308ae 0x2812575c4f10c41 0x18042424aed89f6 0x2bb62748aec95df) (w 0x2812578c53d0b05 0xae45174af38f92 0x2bde0c3812095eb 0x2422576c7c915d9))) (q (q (w 0x2bb43104af99106 0x10e40c5852095db 0x12cc30a4afb89b6 0x279607189e495fb) (w 0x1f2427a84e51409 0xa7c2ea4aff8c42 0x1f64580c62d0c52 0x2c161ce89e49607)) (q (w 0x24fa583c2b1145d 0x38c4c3493f8216 0x2c2e18c87629613 0xd3a586c10b061d) (w 0x2c3e0e681dd0a8a 0x1dfa4ddc9bb0479 0x261c0eb87d1119e 0x242a588c2d905f6)))) (q (q (q (w 0x38c39f87cb094a 0x242e58880cd01b6 0x1f2427685011409 0x242c56847c98c42) (w 0x256606e89589217 0x1752485c90b1615 0x2816316862906d2 0x25b2485c90b0e35)) (q (w 0x1e7c568c0e3120a 0x1c6c48587cd062a 0x1cfa485caed0f96 0x2bfc3e78afb0f92) (w 0x1882485c90b0f7e 0x187c2e28b0b883e 0x114c527871a9623 0x2c0a589ca010f9a))) (q (q (w 0x1f2439f8b130b1e 0x2bfc3e7890b0f8a 0x1f2625889748f8b 0x1f14485caed0f95) (w 0x2bfe2db85e08f8b 0x2c0e2fc85eb013d 0x1f4a589c0db1299 0x17e424847c58f8a)) (q (w 0x283258ac10b12fe 0x13a42424a0d887e 0x29be2d78a6e962f 0x123a58cc1ff1499) (w 0x16f458c4b1b88a6 0x2c760eb823e9633 0x147a58fc5150bc9 0x115456e4b218872))))) (q (q (q (q (w 0x23dc0ea89450bea 0x64409248f7873a 0x7f403c89ea95bb 0x2c961cb84889647) (w 0x2c9e28485051185 0x8f2594c6130939 0x2b541874b2b80be 0x2a5e54b8124965b)) (q (w 0x18da597c0d30245 0x48c598c0d301c2 0x2cd656a86529667 0x2cde17682ef0f85) (w 0xf2c24985f9061d 0x126a59cc60d0216 0xc3c2b880ff0792 0x2cf60e485609677))) (q (q (w 0x2cfe31785c91145 0x18f25a0c2330245 0x4925a1c219042e 0x3444c34b45831e) (w 0x4940b1897e968f 0x5fc0924b498216 0x165e2cb86149697 0xf5a3e2c7c50fad)) (q (w 0x28f430a85910b36 0x12942424b4d8952 0x17dc2b74b4f88ba 0x147a5a8c937043a) (w 0x4825a9c0970126 0x40c5148477028e 0x179a0a3c0dd08ae 0x1945aac095012e)))) (q (q (q (w 0x135c0938aa916af 0x5320a4c0dd0292 0x19408380910266 0x177a048c1270242) (w 0x60c0bd84411512 0xe8c2a48091030e 0x52423b847d08aa 0x18fc32486a30cca)) (q (w 0x2b9447b81470c66 0x37447381d505b2 0x1b7c3e087c70fa6 0x27f2048caed0f96) (w 0xc4c3cf413385b2 0x24e414e89f0828f 0x108403e41498a7a 0x23203ec15902ae))) (q (q (w 0xd544db414d832e 0x532210c30d024a 0x75431d414d8336 0x174c1b4862a8ccb) (w 0x1f0634583a68dbf 0x39c4c247c78c66 0x23de0ef87d71216 0x77c2fb814b05f5)) (q (w 0x1f5c47b84d114be 0x2a9a47bc76303be 0x24438d45338a66 0x2463eb88f7045e) (w 0x11e247bc5f70a99 0x242e2a48aa908aa 0x11e44dbc5f50a95 0x2a9e5a0830e94bf)))))) (q (q (q (q (q (w 0x18a2576c0e712d9 0xbd433c4b418862 0x7400d80130dd6 0xe44024889c96b3) (w 0x71a44ec4050d8a 0x161214dc2970536 0x27ea5adc59307a6 0x280a5aec8330b76)) (q (w 0xbac19a474b8e96 0x278614a89e09407 0x2d7e07380db0e4d 0x2d8650685db0b55) (w 0xe3a5b1c2ef0d95 0x2d96242848301e2 0x2d9e3f182b30f19 0x2da63f282b30f1d))) (q (q (w 0xf0a5b5c41b078d 0x2db624384850832 0x2dbe27e84eb0025 0x2dc60f882010725) (w 0x18a25b9ca590bbd 0x1341eb8b758aee 0x2de62ea862896ef 0xe6e1cd83a11121)) (q (w 0x14825bdc13902b9 0x16025bec43b0326 0x255a5bfc541044e 0x1404311495783ca) (w 0xf5602683d49703 0x2bc2485c1d51215 0xa9c2f04af18b1a 0x54c0a042a78b6e)))) (q (q (q (w 0x9cc19a80b30846 0x3c01c803104da 0x17745b0403180ea 0x7400d86b884db) (w 0x87459c4b619076 0x2e160858af69707 0x1ef25c3c0ab00d9 0x14c59a4b89932a)) (q (w 0xf341a94b3580b2 0x115c322869707fe 0x4c5b0435388aa 0x4e435c4b619076) (w 0x2e2e0af815900f2 0xf5a3eac7c50fa9 0x1341ec43d7809a 0x2cde1758b3687b3))) (q (q (w 0x2822419c83313f5 0x1a043cb478b8f16 0x1fde07b87f68d03 0x1e5a045c0830115) (w 0x11432d49fb953e 0x282629e8a628cb7 0x28a2531c2ef1585 0x162c0a44a2985ca)) (q (w 0x611780008293 0x1f1a561c0111645 0x23743b347c7870e 0x201620388048ecf) (w 0x2d42096c6190259 0x183c58a48dd8c1a 0x2c0e1c58b02962b 0x21fa591c0431685))))) (q (q (q (q (w 0x10a4593487f8c1e 0x28362128a0c964f 0x2cd21cdc3870735 0xcc400403f807e) (w 0x26ae5a089aa9003 0x2a2259ac2d91471 0x17d45744a898856 0x231653c88c495d3)) (q (w 0x9b24b8ca7912e1 0x29d4333426d884a 0x28a60698a288ccf 0x2ba2400c3bb1001) (w 0x2142ea4a798716 0x25c60218970810b 0x572574c13d099d 0x8741874b41827a))) (q (q (w 0x2db25a1c2d90c1a 0x2b825a8c48516de 0x21ac3bc821d0a62 0x29a42c7859b10ca) (w 0x2dbe4bf885295c3 0x2e36170873506ae 0x3344cd81c9047d 0x2044432839d08f2)) (q (w 0x2e0c438886b0572 0x114c18b877900be 0x1f5442983d51046 0x2e36308846b171a) (w 0x2b862598ae10c29 0x28ca567cacf10d5 0x17c15c8acf16ea 0x2d34254877910e2)))) (q (q (q (w 0x2b844118b8d1596 0x21e2519cadf0e1a 0x29441aa85c90c62 0x2b3e43882b914aa) (w 0x28ce1178a330635 0x21e2570c10b07a1 0x2b3c42e83731466 0x1b7c1154a339046)) (q (w 0x8ae2c2857f0a82 0x2b3e0ee81cd0c75 0x9e25c6c13d0669 0x1640924b8f84b2) (w 0xc0a5c9c18f1723 0x4f40ad4b9583f2 0x2e661ce8a5e972f 0x1c25cdc29704f1))) (q (q (w 0xefc3ee4b9d805e 0x104e209848a973f 0xcca1b1c363066d 0x34c5124ba186ce) (w 0x19de07086769747 0xbea5d2c0e308ed 0x242e0718ae51216 0x26d60ad80771369)) (q (w 0x243609e87fd1219 0x187a02ec05d1325 0x13f42414ba79616 0x28bc3b24ba9875a) (w 0x25ca5d5c71d0fbe 0x441e1841b037a 0x720dec25b05e2 0x2ebe2418bad89fa))))))))) (q (q (q (q (q (q (q (q (w 0x5c008890d037a 0x2ebc1dc801c837b 0x5c008890d037a 0x6f45d4801c837b) (w 0x2ea600b8011121a 0x22925d7c5bf0039 0x105c2254bb183ea 0x2ed62e0801c9767)) (q (w 0x4448684ff0c4a 0x2ecc0594bb7802e 0xe041b2807704fa 0x2ec412d80170636) (w 0xd96008807105e2 0x268c5d9c07b0039 0x4448683651773 0x24345dc4365802e))) (q (q (w 0x2eca5dcc0170022 0x2ece00b8011121a 0x6a42c3845d07a9 0x64439a41a98c06) (w 0x2ef616c897e9777 0x444868bad02b5 0x2eec1be4bad802e 0x2efe4d388229777)) (q (w 0x2efc3988bbd0f6d 0x11742528ba8977f 0x1f9c5df87e49783 0x2f0e5dd885c977f) (w 0x2edc1788bb1177e 0xb1c15083551782 0x5c2d6836504b6 0xd545db8bc2977f)))) (q (q (q (w 0x7245d583650542 0x2341668bbf04fe 0xa541638bad02ea 0x2ecc1b282a111be) (w 0xd9648d825b002e 0x21aa5d5c59d0c29 0x12bc5d54bb79266 0x9e40db81a89757)) (q (w 0x2320d4c25b05e2 0x237c14a85250162 0xce40ba80170352 0x6a6178825b0666) (w 0x9fa292c3670635 0x2eaa5dfc1f7175e 0x17f427985250352 0xccc5d98bbf1762))) (q (q (w 0xbc41b284af037a 0x5c008890d04b6 0xb3414d808c8353 0x5d40d481ef1346) (w 0x17f419983391766 0x5c1b284af037a 0x71a0d4c25b05e2 0xbc40f789a3048a)) (q (w 0x42c5c441bd84b6 0x1cdc436860f043a 0xbc45d88bc110aa 0x2ecc2fe81bd0ef6) (w 0x14940d484b11752 0x2ecc2fe81bd1762 0x6a42588ba90666 0x6a43e4825b05e2))))) (q (q (q (q (w 0x6f633f88708353 0x5e41aa87790fe2 0x5c46f8bb912fa 0xd9627e84228537) (w 0xbc45d881a90641 0x6a44f089a28353 0x22ec14d8bad02ea 0x15320d4cbb3002e)) (q (w 0x9f413c85ad0392 0x268c16689068537 0x6a448d4423802e 0x14965da88788353) (w 0x149413f48df84fa 0x44486825b1766 0x5845914525802e 0x1e940b0c0e901ae))) (q (q (w 0x2e0400e490791ce 0x2434292827710f2 0x2ecc46f80170022 0x5c008890d04b6) (w 0x8fc219889e8a4b 0x9e42d681c90bce 0x14bc0e3489f84fa 0x237e11c854d0426)) (q (w 0x21ac1098541038d 0x18ec17289370616 0x77c0f083510cf6 0x6ac2d6827711be) (w 0x96c13282f1064e 0x1eea46fc80f0e16 0x7240fa8239120e 0x5e444f88df04fe)))) (q (q (q (w 0x1de415c860906fa 0x211c41a880f0fe2 0xc7244fc08f04b6 0x227c5da827f03ea) (w 0x6a4008890d028a 0x108c1aa8ba10c22 0xccc4888bb306de 0x5c29282f104b6)) (q (w 0xdf40b088e6913f 0x7d43d987a511c2 0xae4304827f0392 0x200c3f48841176a) (w 0x227c4328773105a 0xdbc4888423011e 0x14945d0833306aa 0x96c5d98bbf05e2))) (q (q (w 0x6a400b8011121a 0x7d4308831c82c3 0x9f4163827f03de 0xc7612d80171766) (w 0x58418e8bb510e1 0x58600b8011121a 0xc7637980d70c6d 0x72292c4ab140d)) (q (w 0x5c008890d0a02 0x2c2439a489f8c46 0x6a4423877911bf 0x2434483cbbf10ca) (w 0x7d43dd80170022 0x96c13f81ef113e 0xd5448d427f9766 0x71c2a08bb6913f)))))) (q (q (q (q (q (w 0x77c4bec2390426 0xc2a4f0c25b05e2 0x8e2503c5f70bd2 0x19ec1a84b818426) (w 0x1c2c18582e50c76 0x114c4434b89901e 0x2ea642983c9110f 0xb54058852507e6)) (q (w 0x15042c781c70526 0xc9c0d58b888a4b 0xbc4150897d03c2 0xf4c2c788d692fb) (w 0x1834429886b0956 0x2a42924b898c1e 0x15040e3829305aa 0x21ac10e897c8527))) (q (q (w 0x28cc178822f0526 0x2a403642938fe2 0x28cc44f82931712 0x51411789e10e6a) (w 0x211c12d82650022 0x1b63f882a110ca 0x1b43bc890f0845 0x21d417882c704ee)) (q (w 0x9fc5b58161176a 0x96c5d98bbf0352 0x1b60088017121a 0x241a054c8df108d) (w 0x9e40fa87bb1346 0x9fc5da8bb300da 0x96c00b8011121a 0xc442f6830880db)))) (q (q (q (w 0x9de0b3812082c3 0x211a13fc4390bbd 0x2e9c5b0429388ba 0x10c4314883a8613) (w 0x1404276801c8623 0x10c62fe849e8847 0x14961728103061d 0x8ea41dc0b7061d)) (q (w 0x8740b0489f83be 0x241e104899a91bf 0xe4a486c5350369 0x243e0fc820d08c2) (w 0x18a4bec1df13cd 0x18cc21c843f0c92 0x268e0d785e7047e 0x7aa4f0cb23061d))) (q (q (w 0x1912335c00b0cd6 0x127a519c0d101be 0x191434b4b6b822a 0x62621f81889713) (w 0x25125d5c0970bc9 0x2d3c4234bad873a 0x13ec3a54bb390a6 0x2a925dbc4ff09d2)) (q (w 0x2ee63ad84fd09d6 0x102c28f4bbf908e 0x1a04438440b8a3a 0x2f0e1a4874e9783) (w 0x188427a84e51065 0x2ba62318ae8978b 0x33417d4bc789ce 0x2f2e2f58ba49793))))) (q (q (q (q (w 0x2f3627484fb1065 0x2f3e24180370909 0x2f465d384ed16c1 0x1d2a5e9c6210eba) (w 0x2e9c4818bd589ca 0x2cd44244bd78c42 0x219c5b081df09d2 0x2c243a94bd98ef6)) (q (w 0x13a427687390e9a 0x23643ea8b590686 0x188430888cf17b2 0xc4417b831b174e) (w 0x22ec5e5884897b3 0x13443ce834d0eba 0xbdc18d88d90c42 0x13b45ac4bcb97b2))) (q (q (w 0x1f541a083430e76 0x18845d38bd91796 0x2f2e188861105ee 0x159256dcadb0eb5) (w 0xeec24543bd877a 0x23f43f84bd981ea 0x2f76307885297b7 0x26d25efc60f0e9d)) (q (w 0x21e25f0c311029a 0xc6c5e58a6b06ce 0xd40af4be385ee 0x276e03d827913b6) (w 0x8442c48acb0895 0x1dc1318a1504f2 0x180c582829297cb 0xa4e0fb81bb10ca)))) (q (q (q (w 0x9e40e184e10039 0x70e18885410526 0x28540388be50165 0x132c0a1407180ee) (w 0x27b4149c15702be 0xbdc0e18071001e 0x53450a88230ef2 0xc4403b870d0dbe)) (q (w 0x57c4bb8be0801f 0x3c20181b9083e 0xdfc1b588ff00ee 0x1c3436f814d14d6) (w 0xbdc18d887917ba 0x1d6c188860d10d6 0x18445f187d50686 0x23643ea400f9796))) (q (q (w 0x21e4308879b0682 0xbdc5e5831b001e 0x1c61a48bd2801f 0x3c18c87f310f2) (w 0x13b45d287848373 0x188426885eb1176 0x25de30787e48387 0x1d324f6cbdf0692)) (q (w 0x29ae3a98747175a 0x1fa43ef8bad0fc5 0x18542528a6b0692 0x29ae2f58591142a) (w 0x1faa5e5c60d0ea9 0x29ac5e583490c1a 0x2e9c46781c313da 0xef62df83bc8387))))))) (q (q (q (q (q (q (w 0x14f43f5cbad10c9 0x29ae17984650c06 0x15f424f4bad8bd6 0x244408a82cd00ce) (w 0x118c316862906de 0x2eb437381fd154a 0x15f6188870d00da 0x17ac0368a6b0dcd)) (q (w 0xef43f54a6b8622 0x211c2be8a6b03fa 0x280425285eb1046 0x16445ee8adb0c2a) (w 0x6e40e1860d10d6 0x1fc20dcc00f0632 0x70c0dc87d50676 0x6e600783190c22))) (q (q (w 0x1cec0e1c4ed0f15 0x18845d383470692 0x1d0427687e0877b 0x18841de8781069a) (w 0x6e41decbdb174e 0x2d82007c00f0632 0x15f627a81b989ca 0x2323f5c3111119)) (q (w 0xc4447d408d8622 0x23ee18888fe911b 0x7247fc3111221 0xc44163401d8622) (w 0x2446188897a858f 0x4a00dc3110035 0xc4454640138622 0x536188814c92f7)))) (q (q (q (w 0x6a2535c31116b1 0xc4403641a98622 0x26d618889b480db 0x2ed2546c311175d) (w 0xc441644b598622 0x2d461888b508593 0x142a188c3110845 0x142a211c5210986)) (q (w 0x743624bad8d6e 0x2ed6457854c975f 0x1e325e5c4fb0fc1 0x4925e9c847119e) (w 0x13b43b54bdb82ce 0x2f86467879c97bf 0x2e9c31084ed0f09 0x211a5f2c74d17c7))) (q (q (w 0x149a5f3c865160a 0x2140464be98fd6 0x2fae2518496810b 0x21a25f6c01d085d) (w 0x13b441948698c1a 0x2fc63ac8bef8a02 0x18825f9c8bb0e89 0x2fd60078bcd979a)) (q (w 0xbea5ecc4fd17b1 0x2fd443a491d923a 0x2fde007884517eb 0x1e64276834d0eb1) (w 0x188430f88cf16ba 0x17b448e800f10ea 0x2fdc071800f05ee 0x2e9c2748b608bdb))))) (q (q (q (q (w 0x17b25fbc621123b 0x2efc24445ed8c12 0x2fee2dd861c97f3 0xe5c5fc4bfd89f6) (w 0x741c74bf98a9e 0xefc1dc86eb0036 0x4c00e86f697ff 0x6c5d74c018036)) (q (w 0xd0c3ad4baf8026 0x301630488769807 0x104c2964c07801e 0x17b430487768827) (w 0x13b4310452d801e 0x5bc05181a68bdb 0x6a604c15902ba 0x303627e8c0b89d6))) (q (q (w 0x303e2358bb7177d 0x2fd2608c4fb1801 0x1a5c55b4bf5801e 0x2fd63048bf4956f) (w 0x282a609c5c11065 0x3c4f14a0b81fe 0x26d407e815e93c7 0x5345f78ac300ee)) (q (w 0xd0c1a087590f32 0xd9c47d82c90faa 0x1c2417b862d06d6 0x301c5fa89e30dbe) (w 0x3c43a800f0a5a 0x1fc2007c00f10d2 0x1824007452d9432 0x161c1ec8580801f)))) (q (q (q (w 0x17a62f48a4487b3 0x21a62c8859b07ad 0x2942445c5eb1115 0x16f42b149b58572) (w 0x286617b831a93c7 0x1884276860f175d 0x27b65ee89ed174e 0x2a7a522cbdf0e71)) (q (w 0x2f763ab879709da 0x2f7e286800b0d81 0x1aea5facba714d5 0x301e009801b003a) (w 0x1cd260ac5911401 0xef600783bd1632 0x1cb4391888b0e4d 0x185431084a509a2))) (q (q (w 0x30541de8735001e 0x28642c8800f13da 0x222e3078728877b 0x1cba4f6c01b0db1) (w 0x3c1de872f8c1a 0x23d60ff88f4877b 0xef600783bd0e65 0x1f1258cc00f0e6d)) (q (w 0x16b45b947c58686 0x10e41f083970ab6 0x204439883c90a7a 0x2b2c25287230e56) (w 0x232418c888b146e 0x156e58c800f0b12 0x1c9a408c00f1115 0x185425285e98bd2)))))) (q (q (q (q (q (w 0xd9c3e2488b801e 0x22ec2bb87130c56 0x17a4309800f1156 0x2c6450a87231116) (w 0xc644ec88110e5a 0x3c39a800f0ab6 0xef61de800f0e5e 0x156e1df820b0ac5)) (q (w 0x1d642f4cbef0c41 0xef400787328e5f 0xef65d3878a801f 0x187a3e2c5010025) (w 0x14043f048118d02 0x27663a0888b89da 0x27b6009801d13d9 0x19e2007c609001d))) (q (q (w 0x1eea58cc0f101f2 0x273c4a74b738a5a 0xcf43be494f873a 0x1eea480c9010f3e) (w 0x109c51d48fd91fa 0x28ee04887d0939f 0x2fbe0fc820d0d95 0x55e149817502ad)) (q (w 0x1f12149c3490e75 0x13b460047c589da 0x305e2808c00982b 0x1eba60cc33f0fa9) (w 0xea423a4bc39786 0x307621985209837 0x147a60fc3b50075 0x10443e34c21813a)))) (q (q (q (w 0x2f2e2748bca9847 0x30961d9859907e9 0x1e1a5f7cbef0605 0x153a613c793073a) (w 0x2646104c29874a 0x440db889a9843 0x226e29e8acd0b06 0x30ae00d8013085d)) (q (w 0xa72616c2eb0c05 0x6de2c1857f036e 0x226a14ecb89079d 0xcc1e1489b8b12) (w 0x10402181609713 0x30462748c10985f 0xc0a618c28f0615 0x7846144c33840e))) (q (q (w 0x30d610e89f29853 0x8742b98a0b1145 0x1f163e288cc9417 0x50261bc3d51135) (w 0x35c512414182ea 0x114c22b811282eb 0xccc0a08338944b 0xe4c5ec80128283)) (q (w 0x6a60d4845f08c2 0x2aea5c7c2c5171d 0x3a45724abb81ae 0xdf404e852097b3) (w 0x10e44714c398326 0x16342b04c3b8b6e 0x2c5e22f8b16987b 0x7be0f782270499))))) (q (q (q (q (w 0x140461fc5c10c45 0x121a621cb611883 0x243e1d9892d121e 0xe1c3fc89450e3d) (w 0x191435b438b8716 0x18dc3258064928b 0x140427689ec988b 0x136421b8520988f)) (q (w 0x312e1d1847c9893 0x140a160c6750581 0x13b45cb4675937a 0x31362688984972f) (w 0x19d63108ba70ce9 0x492627c053024d 0x2e343c24b5396a6 0x314e21b8a8898a3))) (q (q (w 0xd3a62ac3a50fe9 0x193c3544c578cf6 0x29b41ef844300ca 0x11f42908127012e) (w 0x31662e087e08d53 0xcca574c4ed15d1 0x2b5404f4c5b85d6 0x317e15e837c98bb)) (q (w 0xe12630c0f3003d 0x318e3a180ed01e6 0x7a630c0ed18c1 0x262a632c20103e2) (w 0x86401f44c7898e 0x2fee2808bfa98cf 0x286a634c0f30dcd 0x3846274a1b80da)))) (q (q (q (w 0x1e6450d8758989f 0x31ae01983c09437 0x11f2634cc690eb5 0x119c00d4c6d805a) (w 0x30245bd80cb00f6 0x1b447940cb8272 0x6343294467828a 0x81c0fa86b491e7)) (q (w 0x80435641f58ebe 0x7d60fa81fb03e2 0x30261c4838d0ad9 0x31be0fc820d003d) (w 0x2bfa638c1f10dcd 0x26dc23d4c738566 0x139c27b801a936f 0x31de03b888c98eb))) (q (q (w 0x56216ac25905a9 0x152a63cc13918ea 0x31a263dc387071a 0x6a634c75b01da) (w 0x266a63ecb7b00f6 0x13943d54c7f840e 0x2322640c621174e 0x1e2a641cc370952)) (q (w 0x2e9c272874b0696 0xd245eb4c858c42 0x322627a8c3e990f 0x3224645cbd50c41) (w 0x2d646154c8d901a 0x4c5f64c2b8f0e 0x240c6424bed8036 0x323e2dd878a990b)))))))) (q (q (q (q (q (q (q (w 0x23ca648c2650b89 0x16fc3d548f382fa 0x325626889b29927 0x317a263c5f1098d) (w 0xe5c64a4c97831a 0x61406e8120992b 0x326e56a830c9933 0x17842f2840d0881)) (q (w 0x11ee2fa847a881b 0x2e2247ac53d11e9 0xbb45d84b89883a 0x2f062a18bc09763) (w 0x2dca278c4f11821 0x3c4704b7386e6 0x1e9600787a491c3 0x26ba608c4ed1199))) (q (q (w 0x1144e749af8b1a 0x30f629e8c3c939f 0x104a4cac00f1329 0x107c522441389de) (w 0x2e2e0368b8a948b 0x3212299c38d0a65 0x4245a54c85919e 0xc604180308213)) (q (w 0x188a041c5eb06a5 0x30d21a9c415082e 0x64c62f45eb8c1a 0xc76074831c9697) (w 0xc2505c60d1415 0x114c04140318806 0x23d62c688f48107 0x26da61ac25b0281)))) (q (q (q (w 0x19aa4dbc3a30b6a 0x23d43a9466b835a 0x4c00e867898bf 0x327625383d68cf3) (w 0x286c64fc1fb1335 0x19340324a1b8f32 0x129c4e24ca18d62 0x1140218570938b)) (q (w 0x31c61008c709947 0x329607c80f10db1 0xe3a065cc0d0195 0x1b43fb40398072) (w 0xe861d083e2994f 0x57a5b2cbcf16c9 0x14dc2b64ca981ea 0x229617588a49957))) (q (q (w 0x133a656c4c117fd 0x1eaa063c49f018e 0x2e0c3aa4caf89d2 0xb844bf4cb18e9e) (w 0x16462c886149967 0x32d62fe854116c9 0x188265bc53f1631 0x7ec1914cb989e2)) (q (w 0x88c11089089977 0x1b6265ec30b061a 0x297a65fc015001a 0xd243dd4cc185f2) (w 0x107620e8c6a9987 0x31ae009801b01f5 0x31e2489c9130f35 0x540768b7b18ee))))) (q (q (q (q (w 0x14cc2a74b7b85d6 0x27d40e2860298ef 0x277c315833308d2 0xa643184469971a) (w 0x3cc61949f58666 0x2c6e3038b1a971b 0x2a0a13bc16304ed 0x14ea619c6fb0322)) (q (w 0x9b2662c82b0322 0x9c23c85f10bea 0x142c28f8b21114e 0x1acc532812714ea) (w 0xc032426d8cae 0x9b428582551642 0x190c326812714ca 0x1fc33986570d66))) (q (q (w 0x1d6c27b885c84ab 0x19ce00d86788be3 0x19ca33cc45508ed 0xa642ea46738dd6) (w 0x33265d38672998f 0xc0a665cba70f55 0x11445274ccd9976 0x332e2f68cca999f)) (q (w 0x216a668c43f0a41 0x136c4b64bc5978a 0x166c5004cd381ba 0x23c42dd88f899ab) (w 0x22e444b887891e3 0x19d409e8308912f 0x1ef233ac2eb1406 0x11ac44b867500e2)))) (q (q (q (w 0xd5c3ec887906aa 0x15f442f40719172 0x111e22386728afb 0x21233ac4e70ce5) (w 0xdb4314804d0aee 0x18b45658a3d06de 0x277c1b687ea810b 0x2e3436280ed18f2)) (q (w 0x225e17586f900da 0xc0c63cc1c9145d 0x21941ce8479019a 0x208c5c1886b1906) (w 0x114c3bc82b908d6 0x4e463a8b7a9907 0x1b45c686e716f7 0x219443588e90f36))) (q (q (w 0x320c57e8a690b1e 0x1de4175808510a6 0x21aa534c31710e2 0x2b2c51e893716ea) (w 0x15465e4c758ef2 0x166c18d4cd780b6 0x11f266cc4b30c2a 0x336e1ce8b9911a6)) (q (w 0xdc2645cba71915 0x105c2164cdd82e2 0x31a66fc529112a 0x13b43d540c788c6) (w 0x18b454d8cde99c3 0x18a414f83709537 0x5c63168a9b02e2 0x1baa1b8c4d91895)))))) (q (q (q (q (q (w 0x540068017113a 0x185c30c84c69537 0x312e60a8620898f 0x1c422885f91131) (w 0x335e66b812699bf 0x114466f8c9d0931 0x335e3048cd6993b 0x293a66fc451093d)) (q (w 0x73c4864ce38bf2 0x28f45ba8aca921b 0x2064562876e947b 0x2b2e0858c98958b) (w 0x2b2c4274b759096 0x339e0858a9899cb 0x6e2674c5670ba9 0xdf20dcc6211912))) (q (q (w 0x7f401d4ceb80e2 0x29543ab406780ce 0x1d42677c07119db 0xaac4534ced99da) (w 0xc5c57e8c8299e3 0x2143ad8853118e 0x216175887114d2 0x217418b8a550ef1)) (q (w 0x2164388071010a 0x1c463a8a5510b9 0x2dbc463c8710ef2 0x2143ea82e1062e) (w 0x1262042c87500e2 0x2ef44294a5588c6 0x29a63dd870d169a 0x119429e83d7093d)))) (q (q (q (w 0x239c5ec866495fb 0x41c16c82ab0c86 0x38c03887a50206 0x2bf44328bbb169b) (w 0xbcc232808f0c06 0x20d44fb86e711fe 0x1b4385870d101e 0x23f45b98cc30eb6)) (q (w 0x21743dd87a501fe 0x23824fbc07114d2 0xaf448488e7035a 0x1e9440788350556) (w 0x845dd80e300e2 0x29a442e87bb13ee 0x42c4298cd500e2 0x1eec43880710f4a))) (q (q (w 0x231e16c88c693ef 0x231c4298bbd0f75 0x21443a87bb13ee 0x242c52f408580e2) (w 0xacc52948c781c6 0x240c50d885b10de 0x1ee40428071028a 0x2564467886293ef)) (q (w 0x1d641a58799178a 0x27de042882113ee 0x27dc3ea833f0e5d 0x17a404249f7810a) (w 0x27dc1a487590bd3 0x15d42bd824c93ef 0x20cc27086291602 0xb34035861f0b82))))) (q (q (q (q (w 0xbac384862d11fe 0x1f541a5879903f6 0x21422bdc759067e 0x2f1406e857b170a) (w 0x2143dc85e90eb2 0x2ef4428457b93ee 0x1c4620883315d2 0xd1c3cc83490eb2)) (q (w 0x2142bd833b0faa 0x15ec18b8cca8af7 0x25643d949f7810a 0x1cf41a5877d119e) (w 0xc5c64087b10f4e 0x1eba534ccd51437 0x33643d8873d19a6 0x29a41b98a1b062e))) (q (q (w 0x27de042857b13ee 0x30ac3c58965153d 0x13b41a384d10c3e 0x2eba50dc1910c42) (w 0x300450d8cd5177a 0x18845d3807109da 0x25943a34a1b990e 0x1d5c5de8bc319aa)) (q (w 0x321c50d875114ae 0x13444fb82f70692 0x214038857b0c42 0x61433f886e8af7) (w 0x1c43bb85e90eb2 0xbac33945e98af6 0x21431084ed174e 0x18842768ba70f56)))) (q (q (q (w 0x19fc4fd49f7810a 0xcf45228c010322 0x15ec03889f70faa 0x240c0a2861f174e) (w 0x2864042862109da 0x2c024fbc57b06e6 0x2e740594a19947a 0x9cc138844b1336)) (q (w 0x71447f825f04ea 0x132c27083391536 0x123450c81a50a06 0xbac30f8621174e) (w 0x2b2c562444b86da 0x27dc316844b17ae 0x11ac042857b0bd2 0x15d42ce4a1986e6))) (q (q (w 0x18543148c2d0aa6 0x286428184b70992 0x15ec23583730896 0x27dc30f8621174e) (w 0x112e04285e90c5a 0x19ca25bca151601 0xbac3108ba709ca 0x16765ba87508aa7)) (q (w 0x27dc2bd8cef0e71 0x19fc565876e9433 0x295c2ce8a1919ca 0x1c422584b70aa6) (w 0x27dc04285e90af6 0x112e2bd83730636 0xcfc6458ced0e71 0x2142bd80710faa))))))) (q (q (q (q (q (q (w 0x14a2042c44b13ee 0x1c343f588ff088e 0x18b41b68bc705d6 0x112e1b68be8888f) (w 0x23fc22586990975 0x11a4386836d0fd6 0xbac042861108d6 0x9c4a2844c8897)) (q (w 0x235453d82e505c6 0x339c4bf812314fa 0x318c06684070216 0x2e3444b899b16f6) (w 0x111c225806d03f6 0x143c175814500e2 0x13dc33a4447810a 0x20da223c2eb088e))) (q (q (w 0xe5c1e284790a7e 0xdb44fa43c588d6 0x113653980848897 0xa944844447888e) (w 0x29d423c80270f36 0x33141be895b024e 0x11a642e819100e2 0x10cc28f810b0a15)) (q (w 0x5540a786b70166 0xccc19c864711fe 0x180c18581c5050a 0x13c23484510bf2) (w 0x29941508095020e 0x33141be895b024e 0x31a40d586091866 0xbac0a28071019a)))) (q (q (q (w 0x21740c8870d010a 0x574051815882ab 0xce41b6825e8147 0x31c40e2c13913be) (w 0x554181846983e2 0x1b9a0aac44d05d6 0x1b40fd844d94c6 0xdcc19182eb171a)) (q (w 0x111c0aa80850c22 0x18441b9831e82ab 0x1a920aac155010a 0xe94220830b15aa) (w 0x127c362444792e2 0x1c453f809e896f 0x2b0c14c827889ef 0x2e6c561429980f2))) (q (q (w 0x2a342b1455380f2 0x297c53684468af7 0x111e2f386091732 0x55e03c80f302ad) (w 0x9c1e689530ad9 0x18ec112812719ae 0x40c185897f1662 0x167634a8609061a)) (q (w 0x15a42fd845504ad 0x8942ce84c70b96 0xc34081830b1662 0x19bc321865305c2) (w 0x95e304813700fe 0x1b9c0d58871192e 0x20d4132814514c6 0x8bc287870b101e))))) (q (q (q (q (w 0x1f5c170830b050a 0xa8431685530c12 0x7ec042807106fa 0x17a60aa891316e6) (w 0xf8c23c83c919bd 0xf1453b8865073a 0x88c32843c587b6 0x10344e286a310d6)) (q (w 0x143c38588351046 0x1b9c17683c4881b 0x14fc2708a8c878b 0x203c2d6844710ca) (w 0x15a445446758e16 0x2714253886b0932 0x19d2206c823081a 0x55c37383c505da))) (q (q (w 0x182418680ff14c6 0x21c420687d705c2 0x46408e84c70c5a 0x17a40bc818d06f6) (w 0xc2c186885301fe 0x514038813712fe 0x214304880f106a 0x7ec28787d705c2)) (q (w 0x55e0aa8b731226 0x426882e908f9 0x14c093817906f6 0x20d423584f701c2) (w 0xb840428609101e 0x5540ab87790fae 0x4bc30b832c8003 0x18ec331869b0362)))) (q (q (q (w 0x142c07086b10d5e 0x308426c84d3024e 0x1c41be8c391242 0x16a42ce412f8322) (w 0x299413688c304a6 0x19bc321865312fe 0xc2c142813700fe 0x55e624860905c2)) (q (w 0x11342a982990c55 0xb040ab8b310356 0x203c132822f03f6 0x4dc32982a110ba) (w 0xc2c142870b106a 0x6c630487d705c2 0x6c43bc8c4f09ed 0xc341be8103025e))) (q (q (w 0x64409b897f0616 0x1824170800110ba 0x20d4407870b0fae 0x2dcc0a2808500e2) (w 0x31da000c1551226 0x55626c84d308e6 0x9320d8c1bd0ef1 0x32f4109886b0b1a)) (q (w 0x203c41a8ad50616 0x271464e41bd8e16 0x154013882308f2 0x2192129c60901ba) (w 0x6f418581ad134a 0x94c56a8637114e 0x42c027865310a6 0xaac07f81070206)))))) (q (q (q (q (q (w 0xdf464c81270542 0x20d40388871192e 0x3740c2870b101e 0x7ec11780850c12) (w 0x1eec3ad834b0f36 0x6f61b9800115b6 0x9c1ef8cf10d51 0x234461c8521020e)) (q (w 0x136c1be8c99024e 0x1c411781bd10ba 0x1d6c06e8185106a 0x61403881b10002) (w 0x2a8a000c0010eb6 0x134422186251732 0x142c28e851f0816 0x195c32886b30d46))) (q (q (w 0x9a41528ae914ca 0x42c3cb884f10b2 0x49c0908921020e 0x240c0388c33198a) (w 0x71463241b18002 0x6c4066830303e2 0x6c6038837d05d6 0xb940dec2e31559)) (q (w 0x195c083830d12b6 0xd4433d867d0c12 0x1e4436b87830f12 0x1c415982ab057a) (w 0xc9c042807106fa 0x448182f7028a 0x7140d88322838b 0x6c6042861106e6)))) (q (q (q (w 0x195a0e2ccbb1335 0xdf44ad82ab020e 0x119c6308407192e 0x71406680ed155e) (w 0x1b45c683510cfa 0x1c41b981b104ca 0x51419380850c22 0x448182eb05ee)) (q (w 0xc340de895a8363 0x19f432b81070202 0x1e8c3d883510cf6 0x331430480711506) (w 0x6b4012863c8203 0x239c1c581070206 0x38c3d2898d11c2 0x1c42358cc50202))) (q (q (w 0x6c418f41019506 0x6c6042861106e6 0x111c42b8bfb1801 0x305c37d87ff122e) (w 0x23da0dec5ed10b2 0x72410188570b6e 0x33408c8303061a 0xbac3c8892b037a)) (q (w 0x7120dec8590c12 0x184448181bd08ce 0x94e4818000837b 0x2164136c90b088d) (w 0x2ba46008bfb10ae 0x38c5de82d91096 0x1ec43ff882b0df6 0x6441bd81bd04a6))))) (q (q (q (q (w 0xdcc0d8817d031a 0x6c6000808500e2 0x27ec0dec34b0ead 0xa6663581c484a7) (w 0xa641be82b30f15 0x187c5d384e504a6 0x1c423583730c42 0x40d880850c22)) (q (w 0x9c58186a884a7 0x49c527847d1872 0x1e2426d80dd0533 0x6f403887910e76) (w 0x216426d8298837b 0x7140668757105e 0x18440388373037a 0x6f612981b1010a))) (q (q (w 0x95214cc2b306f9 0xaac64c8b85020e 0x1e2406e8b4b06fa 0x19fc36b87910e76) (w 0x1892152c0710532 0x8b2174c5c112c2 0xf4c1f6824d0382 0x2954225849f097e)) (q (w 0xba460084e108c6 0x3fc085804f1096 0x1dc40fd8c99024e 0x19fc175846b0ea2) (w 0xa940e280cd00e2 0xc9c0d88253037a 0xdcc04286110002 0x41c08582548383)))) (q (q (q (w 0x19fc6198cc50242 0x8b615e82ab00e2 0x1c414c82a10382 0x6f415281c5019a) (w 0x184419381b104a6 0x1c41be8373010a 0xd2c1a3873c837b 0x704149877c8383)) (q (w 0x9561a4875684a7 0xa4e0d881bd0f6e 0x3204310834917a9 0x6c400082531912) (w 0x13dc35442a5837a 0x325c0e0810085d3 0xc7e038837d0556 0x3741a4822d0f61))) (q (q (w 0xa94149837d063e 0x21403881bd0382 0x23da0dec1b1064e 0x464181830d0392) (w 0x1d5c2d68447019a 0x1b443a182eb0c3e 0x9b43ab41c18c12 0x70439e80e305b2)) (q (w 0x1b443a48c850ea6 0x6441bd8a570e86 0x6f40c2817d031a 0x404280710362) (w 0xb0462789f88363 0xc2c0818285025e 0xb8409b897f061a 0xdf43e98807067a)))))))))) (q (q (q (w 0x21643048a83198a 0x5140d8808500e2 0xb9a097c0011206 0x6f653889b10c32) (w 0x24e41cb83e30f0d 0x6f43c98203187a 0x32f40d683d10f2a 0x38408d8b310d2a)) (q (w 0xa140ab86530c86 0xdf464b8b690426 0x4dc4bf830d0616 0x1d7c3bf860905c2) (w 0x1e4436b87830f12 0x1c414c867f06e6 0x1c414c822c8383 0x33453a815704db))) (q (q (w 0x19fc3088373199a 0x1c41be8a83192e 0x1bda149c1c10a76 0x7ec0d58a630aa6) (w 0x1ffc415877104ae 0x95e54181450f9e 0xc8c2a98391096d 0x18244bf830d01fe)) (q (w 0xbbc0fa82a10c22 0xa4c16b860105da 0xa84155862d04ae 0xa640e0837d192e) (w 0x1c41b9812f0cfe 0x448181b1010a 0x25f 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1148556449149362201),(5,14942159955973048942596),(7,974901),(9,14631403653),(13,14631403667),(14,14631403683),(15,89070240825456),(24,34564086254850300066267488124841107589),(28,887299847174111366),(31,193138595286318047908881178633),(46,436889300727308305),(48,9740061028098951421956),(49,9740205143287027277828),(50,9740205152083120300036),(51,59243748495756043683463301),(54,102815948365981),(55,109960827576452),(56,5704785983),(57,136123913954144765874656359839850557390852),(62,51989713908682455394680964),(63,14942214005766452543494),(65,1260132316336918792846868206885571883733925892),(66,1148483881381928985),(69,102816283893919),(70,95668115996806),(72,837725059920863261),(79,2393517471826589274457704316928004),(81,990878240020267153),(84,1135023661108338729),(99,120960977658054),(101,4543787171710048972482911038242963),(126,954862087452139652),(128,2497928485645910469558593274692563283749314576),(132,436896994691325960),(137,10256777031044749778962),(138,10604437650),(139,14362591383),(150,409874299294556180),(151,77075699428899167848890393),(153,140193571446809),(155,64875145715737),(160,8043622687135627444370),(163,869296994005762100),(164,8523427204579470934178),(166,869290396399935622),(170,16783471070798656966043445651969196036),(171,741812407279121188333277914577299162891657328962304081926),(176,4161060886),(184,77077765770554425082380474),(185,1071983720276500646),(186,50583239565331),(196,508960090381066257),(202,1947304459941199242945950717706246),(210,123158188531868),(212,65289853522527713026613382),(215,26391299301411),(216,1148520715021459481),(219,8560329705973257404581),(220,139654957113517),(222,534943489204815466866676274914829850140693),(225,9335047908976412041260),(226,9150449854504878055572),(247,70126220726139199461548168),(263,1026915284316102803),(266,62125561421832),(274,10847144907794660253730),(277,77077802695573816066187432),(278,304911778074205526207963572054054544810004),(282,216197523877076997),(296,982944340239705695252302151686),(297,98967590502465),(298,85769423691829),(310,37220676034448916773433053228449341460),(315,34636696854548),(319,508967238280945737),(333,6494033130149181694050),(334,252561531298705554139634515972),(339,508967237810774061),(351,1582186420220897410657437207363590),(353,122105640140007374858846224),(355,58337570675921678262050950),(356,869292046204256390),(360,1148548753775804457),(362,58035339221018021035573392),(372,10779823549091372948121706904028427969865606922244),(388,17047724250),(392,139103053308061),(398,118780356360881986638880774),(425,16980254925),(433,869297544165146778),(434,71334482607099957166186636),(440,454916894383251476),(450,89070240825411),(455,887298196832829572),(456,109412279795844),(457,950348591616016516),(458,1022406185653944452),(460,26391030816776),(461,2150185509078721673959301611405318),(464,454903699236519941),(467,11953868503918762827780),(468,11953940561512800755716),(469,11953940565911115702276),(478,139102852055084),(480,954875284611965060),(481,1026932878649892996),(483,1026937276964839556),(486,179226167279687),(487,179227241021511),(488,179227241136199),(490,14362935495),(491,15436677319),(492,8781690634858845773990),(511,15053020595190753755202),(512,923326993851793540),(514,986377388634980484),(515,89070240825351),(519,46734747738132),(521,8302007727800557240468),(526,116561655931021),(528,58337164581772048940056584),(529,105784588312519601408966686),(534,114912656949392),(535,900808995714924616),(536,124808999780502),(544,12396644407632368042000),(547,11053866271437436259736855801375047384699456585734),(551,123159329734800),(564,5172638427234936379838998026428573),(573,445906946349367316),(622,508960089374457885),(624,124259512541362),(632,139103053717600),(645,1576312102422495262),(646,1648378493627318318),(658,64873736380435),(662,138551351525429),(665,250093812170447533423001124868),(674,11695532999000167858180),(685,8707894651364685750405),(687,8707903660212067082409),(701,69219342083151319486726307),(702,139654957080672),(712,136904701575337),(715,136904567357609),(720,4169419062158102487081),(722,4501537039771236974642),(729,58830650449961),(732,837768498012233768),(742,17614096571487847502423012084151386128),(744,99517413482644),(746,16040902830),(747,1144041314314805449),(757,60480052568105),(758,16980336797),(759,1062976521022021796),(760,1135028615890337820),(781,1801507478027583546),(793,14351864145614343290884),(794,14352044320389790793794),(795,14499438098204019703812),(796,59380406231075),(797,14647012050793696116740),(799,14794586003383372529668),(800,14794766178158820032578),(801,14610172612439680614406),(802,15089733908562725355524),(803,15089787958356128956422),(806,3252489),(807,3350793),(808,14351918195407746891782),(809,14462598659850004201478),(810,1463722111738232862),(811,14794640053176776130566),(812,3187055),(813,3763523139640452431888),(816,3252503),(817,3219739),(818,982954919004746136508650536964),(819,136127071398036826470888273034426607255556),(821,1338767792904755858476653420265476),(824,3350823),(825,14631403698),(827,454910294360268805),(828,50583642480660),(831,508942496181854240),(832,1139541005369638956),(835,193137991266184144307630505990),(836,89070240825423),(838,3219781),(839,3252549),(842,3252551),(845,14499618272979467206722),(846,14610298737421724516418),(847,7584186447),(848,139642339205165),(853,1819515279467397166),(854,774708206148550700),(858,756693807639068712),(860,139648849559684),(861,1026909785281298532),(863,729668911339962396),(866,963859390498111574),(867,954852191243370580),(868,810737003167514676),(869,864780198695960640),(873,1116981777828708472),(876,89070240825368),(879,140203236270255),(880,837765198806908986),(883,138549337931908),(885,14631403655),(889,6174711875),(891,1008895386771816544),(912,51682885672985),(919,139104864895004),(930,14295466012),(933,119860458913820),(947,574471886044213639015920894084),(949,119860459012136),(962,119860996178004),(965,119860459044908),(978,4161183766),(981,119860459110452),(992,14315051745353585434628),(993,837758600931737658),(994,1139536611417235589),(995,207996898847158477818741964804),(996,136904701550793),(1002,12483231802),(1006,990909029164671124),(1008,119860459208768),(1018,14647012061241271173124),(1019,815240603533221972),(1021,4501537037571811065906),(1022,986391134744920196),(1024,9298118388183951843461),(1026,3286111874179291240596150509764612),(1028,554626153516774707917492453380),(1030,102266125385793),(1032,139095737925676),(1034,70126147164364328548991108),(1044,1512804170622910521365),(1048,14631403632),(1049,136354073247864),(1053,531452246370721811),(1076,136904835653801),(1085,8449599696438547857609),(1086,436899197472735261),(1087,51682885484566),(1088,53332152950815),(1089,62129319985199),(1090,139654955802683),(1091,531472590490353689),(1092,47834259308569),(1093,1139532214645792832),(1094,6899884012822066233478),(1095,139104060448981),(1096,2150158270771006118228631549427716),(1097,99517749035029),(1098,105565935583377),(1100,7933045816476425502770),(1101,75264155698213596262088872),(1102,986377388634964054),(1103,454892702174330888),(1104,454889953395154949),(1105,60480052051990),(1106,959369537115160733),(1107,193140408490553001469529890820),(1109,118761685950662),(1110,531485236082262057),(1111,2072685),(1112,124259512524978),(1113,139104060350621),(1114,436900846606229533),(1115,972895731307823254),(1116,2089023),(1117,16980287645),(1118,125908175700131),(1119,8560320693827207323812),(1120,138554371711148),(1121,2150158270771006118235229424582662),(1122,2292179711394543328832672076382214),(1123,18777394174305288764530686140916899846),(1124,136904701681880),(1125,954858789118541908),(1126,139103590645933),(1127,16980418733),(1128,436895897662758932),(1129,16979435613),(1130,47834460618772),(1131,574473094970082794893887996036),(1132,17114341563),(1133,1148524020402372762),(1134,60480052248617),(1135,56629009915926),(1136,4161183782),(1137,508966136890007597),(1138,56631627382820),(1139,3557064724),(1140,508963389520060457),(1141,8560320698775009566884),(1142,8523368657784919367830),(1143,24741763375112),(1144,1139538264577581261),(1145,118477608307068424572575750),(1146,1139537714687090857),(1147,59380406312996),(1148,1062977070912282820),(1149,1148524020670529670),(1150,138550546104385),(1151,1148522920890466438),(1152,102266662387777),(1153,16980385949),(1154,2072669),(1155,1031427131153162388),(1156,193138595101796555179694358532),(1157,18777556473198315224145453590945931270),(1158,3726467505963193909283),(1159,571997517122971441599870042246),(1160,869292046472691846),(1161,138550948757569),(1162,1040449725517078678),(1164,8707908163813708046537),(1165,104466155413667),(1166,139654957080789),(1167,531476438915391510),(1169,508966138030718993),(1170,508966138030858257),(1171,59380540940324),(1172,8560320698775009304709),(1173,12886278265),(1174,1040457422299799716),(1175,1139531116543770772),(1176,56627600588808),(1177,56628070391844),(1178,7919255559),(1179,56629009989673),(1180,1040457422434017446),(1181,508960089106333704),(1182,8560320698774203957381),(1183,391853302507315220),(1184,64875145846825),(1185,8707786537483153735837),(1187,8707903660214080315556),(1188,328785314934104084),(1189,136904567357641),(1190,3578997135614385790996),(1191,454914145604149284),(1192,136903627808966),(1194,454910296172298260),(1195,508963389520125997),(1196,3726679198787327729689),(1198,486444290798067748),(1199,3579096243393221804052),(1201,486445391383535689),(1202,508960090381426720),(1203,508960089106317320),(1204,3579051196402905620505),(1205,1031423832416952468),(1206,50583374045204),(1207,164709626901478242404424218744664832917508),(1209,8707786535833684967581),(1210,136904701575369),(1211,117660630048832),(1212,436899746758762521),(1213,71334666952927559860641949),(1214,486444288650321940),(1215,47832916967449),(1216,91818415226921),(1217,118211594469399),(1218,414377898519330836),(1219,55528894308372),(1220,12961311709363767050886573694671454212),(1221,67626139820052),(1222,382835107532316680),(1223,81915763957768),(1224,17047396509),(1225,436889300727111688),(1226,3557081110),(1227,139093925838868),(1228,454892702644117512),(1229,102816485245076),(1230,127007687327907),(1231,13745237680136),(1232,47830433693704),(1233,1260139121817718259694775929104011868086779908),(1235,508966138030923824),(1236,531472590490353686),(1237,140200685731974),(1238,995415928669397190),(1239,1040457421158719657),(1240,454910297178931221),(1241,50583374045252),(1242,4169459609948582846505),(1243,4169419074803962847252),(1244,1148524020402356384),(1245,7121163823029634252808),(1246,995415926924337330),(1247,508967237542289425),(1248,1116998822541009069),(1249,869299743993495686),(1251,972886381230612566),(1252,292183169190877664491053064261),(1253,17114316911),(1254,1148522366168072240),(1255,3763460089245669244944),(1256,106115422715932),(1257,140203706032315),(1258,124258908168355),(1259,414377898519330841),(1260,1139532214645030940),(1261,61963942288379895728021637),(1262,11073396756),(1264,19607695129199792226807735304943960068),(1265,9335083949869669654692),(1266,3726625146244608368665),(1267,486444288650280980),(1268,1076425189040603174),(1269,56221544649715656311455884),(1270,14631403544),(1271,139654688317504),(1272,8781695141208057897161),(1273,531485236082286630),(1276,193138594917351632440735694852),(1277,1139541012483276844),(1278,140193571422233),(1279,4169401049959085973529),(1280,136904768676041),(1281,104466155479194),(1282,17114644673),(1283,6644285478),(1284,1062976521022054601),(1285,972895724394831913),(1286,2292174757820739162940200003551238),(1287,53328394526728),(1288,1135006623913361540),(1289,4169401049958951755801),(1290,136904701567177),(1291,4169419070954866581540),(1294,118761685827607),(1295,14227767359),(1296,9335119980317432512564),(1297,109406776270916),(1298,10256772556582583205911),(1299,70126220964796988389924912),(1300,46730989215763),(1301,184668477859241989),(1302,1582191371074175674986433171587076),(1303,328789163828871193),(1304,436871705521192977),(1305,123615100264523036400721926),(1306,56631627399209),(1307,136904567349449),(1308,382835108740366361),(1309,1026922973514604573),(1311,131399223705648),(1312,131407545245744),(1313,123314344747336099095494722),(1314,9335119975916029411356),(1315,4169419077551936348201),(1316,116559172567189),(1317,8560320698774204096645),(1318,1121526065091354788),(1319,436895898602283033),(1320,508967237542551600),(1321,436884902143983641),(1323,1008892082800304153),(1324,2089071),(1325,486444291670253609),(1326,954862638818426964),(1327,486444290798026772),(1328,954865387664212033),(1329,99516809453715),(1330,53332421550100),(1331,62129588445220),(1333,119860459159732),(1335,119687825596956837415600194),(1336,973055026759360682935169073188),(1338,5704802324),(1340,255041340828938943801141018628),(1344,436899747496984607),(1345,2147688455),(1346,531481385576480803),(1347,8264956587270854148140),(1348,153826074712310752356334116195437035700228),(1349,26391030841349),(1350,1067479020399337635),(1351,90712930852902),(1352,220690126978818056),(1353,815241702440730736),(1354,864785694038827049),(1355,2324505948611653345288),(1356,544987237797502998),(1358,1139541013222342768),(1360,184663529318678545),(1361,1139541012483276900),(1362,16913219788),(1363,35665156537706858974199828),(1364,1260140483612286810789112826616193675690033156),(1365,531457194978435094),(1368,59380809375812),(1369,61026049794084),(1370,53332488216599),(1371,15053002578593355210760),(1372,184665178854596613),(1373,46733808017427),(1374,124259512262803),(1375,14610172621787475607558),(1376,81919321194564),(1379,486444291267928132),(1380,486444291267928137),(1382,8560329705973257404578),(1383,119988322805682997972582406),(1384,1139458540185231385),(1385,9777152703221035737092),(1386,1769950940862922756),(1387,8781690621113876766894),(1388,10805764242),(1389,138551351279669),(1390,436884899660742664),(1391,138555176689728),(1392,1468229558380732439),(1393,508963387104108580),(1394,454892702778163205),(1395,212947450041573385342862540804),(1397,16980386005),(1398,414379000178581533),(1399,990910679572963476),(1400,1040457421292904614),(1401,119860459159610),(1402,4169292959168036372505),(1403,436865108451442708),(1404,18777434771310937015360314304907837444),(1405,4169401056556357263389),(1407,508967237810782253),(1408,2089190),(1409,25088088728324772628398084),(1410,3726625148993387438105),(1411,4169292948172920094745),(1412,454910295165706265),(1413,16980484301),(1414,531472588141281305),(1415,10967429183057254106075693010265456646),(1416,16980410540),(1417,3578997142212260896793),(1418,51682885484569),(1419,1139531116745236628),(1420,7859128224800230776966),(1421,544987237797503046),(1422,238717171549937672),(1423,4169459609950059102241),(1424,508960090515644448),(1425,193138594917351635189179219972),(1426,990909030103941189),(1427,2150175607069896720337866078683142),(1428,1121524414749917334),(1429,328789163828887577),(1430,118781315505997179472887812),(1431,382819713698390024),(1432,118780098020886115820675078),(1433,973046562987099060803037364230),(1434,46732801245209),(1435,99517815881786),(1436,463918595274227737),(1437,534855084482252557420029427750),(1438,1044961022799544357),(1439,1148522365496639510),(1440,8117553783565471350924),(1441,56628405936150),(1442,436862909226819592),(1443,454892702174224403),(1444,391840657452507144),(1446,153824413075908924954535577570379481350150),(1447,1121517267924459668),(1448,68916741670855888258441364),(1449,3579091706258489786385),(1450,62129654865929),(1451,79793273545154528748314628),(1452,1139541012483776675),(1453,8781690628810659405990),(1454,9335169524312118607992),(1455,116551789551637),(1456,17047437516),(1457,7084364974254185283648),(1458,66498890031626628634001542),(1459,7822284272946888998961),(1461,968389381894422674),(1462,68916741670855888258367620),(1464,7785341243557791547526),(1467,140203370545351),(1468,17114644654),(1470,436899746289295377),(1471,1071984270166532259),(1472,91812442480676),(1473,463918595274252313),(1474,436896994557108244),(1475,114910240514180),(1476,125357748953229),(1477,76774906955189633609343124),(1479,6899870508621260685452),(1480,184665178586136593),(1481,436871705521209361),(1482,1031423832416870548),(1483,9335038892430503157900),(1484,486444290798067732),(1487,8449599694786998206597),(1488,1148524020402372778),(1489,50583239335955),(1490,414377900465627161),(1491,2072781),(1492,9298122892879197806617),(1493,508967234253758473),(1494,1837520880809984030),(1495,119861130395734),(1496,959366238043398301),(1497,9298280530413041139796),(1498,139094999711780),(1499,139103053717532),(1500,138553297903644),(1502,47832916992025),(1503,138553296846876),(1504,130307496738860),(1506,139104864895072),(1508,81917173448740),(1509,1139532216055365696),(1510,139104865656952),(1511,990910679573217413),(1512,139654957080733),(1513,125908309147692),(1516,454910295165779973),(1517,283744370790965256),(1518,9335119975912271347740),(1519,2251609940123707495251472887627780),(1520,139654957146156),(1521,139102449279060),(1522,139102448680988),(1523,76170739305822506296090649),(1525,968391031967523014),(1526,119860459274312),(1527,69218087537911223741988928),(1528,1139547059998621724),(1529,16980287516),(1530,139102852169908),(1531,17047724245),(1532,5111694646051022739763108121968668),(1534,139103590588621),(1535,125908712857797),(1536,123159933714528),(1537,138548934565941),(1538,17047683191),(1539,125358956970084),(1540,64878568857667),(1541,995412629328732307),(1542,121510330343571),(1543,14832803868),(1544,1139536614504374429),(1545,9335169524311380041848),(1546,9335061429123290472544),(1548,102262634979357),(1549,802215371997000544479961743364),(1550,114905475416096),(1551,64382716224268346938425477),(1552,53332622581777),(1553,269896318663066720822047588356),(1554,69218973125754597615673480),(1555,8412616112100734443564),(1556,454917444138770437),(1558,124258908332213),(1559,507911),(1560,531485783086219311),(1562,65893357053016709761564818),(1563,75264155698214696579039400),(1565,4169419077551936512045),(1566,1040457421158686884),(1567,139102986543277),(1568,139101979648157),(1569,1144053408204169373),(1570,1460496911638618596537382763282436),(1571,139103053258776),(1572,508960089911697440),(1573,1139533864718540896),(1574,995342250450124820),(1576,64080595566944165240741972),(1577,1260143205206608170497214324796108801478541316),(1578,982954919705794484848919207942),(1579,1783460640703479836),(1580,9335119974268373672000),(1581,104466155479210),(1582,65300718810405818845633438347245436932),(1583,76473081265603003850457116),(1584,815240603533222000),(1587,193138595286295528811232698377),(1590,414377897445457925),(1591,1031423831544316016),(1593,508967237810921517),(1596,743134073912107033),(1597,7248584771),(1598,66498963701488990584733843),(1599,842272647731642501),(1604,139103322087597),(1606,9335065913478242377756),(1607,9335119980317432447020),(1608,130307430383661),(1609,8744788135111843749940),(1610,121509256028245),(1611,508942496181723153),(1613,118781315506010373612421124),(1615,842272647731814548),(1616,12949938620908582281220),(1617,64878099054599),(1618,959366237305085976),(1619,6899897530218219479124),(1620,8117526747124300087429),(1621,531485236350738502),(1622,125908377182299),(1623,9335047913926362038324),(1624,69521130536906402029600793),(1625,47832917041177),(1626,69823841895464978548695174),(1627,69219378954113222767190150),(1628,16980287584),(1630,2393579372455478630316069804441604),(1631,10872741912),(1632,3984951630217435586597),(1635,16040902827),(1636,16980328626),(1638,9150449851206141845652),(1639,950312853393612825),(1640,508960090381090833),(1641,436896998315237401),(1644,1121520015763833012),(1645,1139466236766789652),(1646,864796144299262113),(1648,9335047908976948912180),(1649,436895896521908249),(1651,544987237797503001),(1652,16040444007),(1653,46733606649888)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23342d6844710ad 0x305437d87ff0c4a 0x1e44620830d0232 0x216419e860905c2) (w 0x6340c8837b0f9e 0x1c4481812f02fa 0x4be0d88001010a 0x1eda0bec1b10fa5)) (q (w 0x5f6097817d0676 0x6363e7833b0f61 0x7063cf8bbd0f99 0x70419d8cb30f5d) (w 0x5c431141c180e2 0x994080417189f2 0xdf41558c971202 0x6f43d9410180e2))) (q (q (w 0x24243da81ad11ea 0xc2c0708653197a 0x18241708137061a 0x1ea43d187b102ae) (w 0x7040b881010676 0xdf464b8a830556 0xdcc0be867f0b72 0x514000808500e2)) (q (w 0x4060d8812f1202 0x6440e081710319 0x41b9812f0202 0x140460a41018362) (w 0xcfc2728af2825f 0x20346448c8d0c42 0x374136837c82e3 0x1c43e787d30e7e)))) (q (q (q (w 0x1d540de8c5e82fb 0x3844848221035a 0x4dc186830b0ca6 0xaac0ab860905c2) (w 0x19fc39c837d192e 0x1b443a487570ea2 0x1c40be833f0e86 0x2140b88a57101a)) (q (w 0x60d881010002 0xae4675408590f2 0x217c0c8877b10e6 0x21418b89030002) (w 0x1ae2042c00110ee 0x21e2080c0f301da 0xdf20abc0011206 0x55c42f81910d42))) (q (q (w 0x55e00080710f3a 0x55c03681010389 0x4042861106e6 0xd2c0dc879c810b) (w 0x4042875d10f2 0x21cc33f877a8203 0x1d740c28071062e 0xba20abc001010a)) (q (w 0x234452780270bf2 0x20e4602822d024e 0x136c1a580dd1026 0x217c0c2807106fa) (w 0x1d7408081570002 0x2160008327010a 0x2143ec888510f1 0x6c35c40858002))))) (q (q (q (q (w 0x4060368c110f8a 0x20e438782bd1699 0x40443388731026 0x1e7419d87d91882) (w 0x21e41a4875d068e 0xdf400080850f7a 0x240c42f819100e2 0x1ef443c83490eba)) (q (w 0x188a000c001010a 0x7a43324071989a 0x1de418b88fc810b 0x22ec422410190ea) (w 0x1db20abc1010002 0x5c631084ff062e 0x5c41a388bb0f59 0x55e000810102ae))) (q (q (w 0x4040ab88bb0f19 0xd2c3ac41018002 0x25420abc7990202 0x5c6252861510d2) (w 0x55c080831704a5 0x5f6258894a82af 0x55c39c834b0ebd 0x2f3442241018202)) (q (w 0x13a43b541578002 0x6c60348c1e831b 0x211a0abc15710e9 0xc5c3dd41b98002) (w 0x3bc37341bd82ae 0xcbc31541c181ea 0x2e3c0ae82790baa 0x92c0e0848b1712)))) (q (q (q (w 0x185466c85910492 0x1b417b837309e6 0x200401d41c58b2e 0x6a45a841f580f2) (w 0x11c04087668353 0x302c1c8838f045b 0x1b424384850832 0xe4c1c8822c8493)) (q (w 0x8b6036824908c2 0x8b40fe80790361 0x6a638681a88363 0x7040d4859b0361) (w 0x55c0dc8597038a 0x6a6080806d037a 0x32a0d8c4eb1681 0x22c04640cb85e6))) (q (q (w 0x13f403387dd02be 0x1e45c7800d0776 0x1e40d8801303fa 0x12bc0e080cb0dce) (w 0x4041b9806d0352 0xdcc56d81b902ae 0x6f41b9852d037a 0xbac65b890680cf)) (q (w 0x2c644588c348117 0x241c04588a501e2 0x1de2045c2eb0412 0xd243d6406780ce) (w 0x45f1874d062e 0x40665786208197 0x32c18b81a9974e 0x13a40998bae837b)))))) (q (q (q (q (q (w 0x6f40b88ba70c42 0x32e0ab80670196 0x2e9c099c18d0c41 0x403380cb0eda) (w 0x1d6c23488a480cf 0x244c47e834b05d6 0x2f6a065c1b90f36 0x5a43d2415782c6)) (q (w 0x7e4106839082e3 0x5b40a1418d925a 0x8340fc8392837b 0x1e040ed8764838b) (w 0x5544a7422d8fd2 0xe744aa80d701d2 0x92e06781268493 0x3ac05d80b90bf5))) (q (q (w 0x2e609081250046 0x12442478111139d 0x123c087829c8177 0x1432088c4531532) (w 0x94e1d3868b0cb2 0xf5212bc4030b89 0x2f2c310426d894a 0xa662ec89328527)) (q (w 0xa7642480010e6d 0xa960a6825906c5 0x1792160c5cb1955 0x2d92173c3f30866) (w 0xba622e860305da 0x18aa18fcb831079 0x2c02196c333198e 0x1a3c35343518ace)))) (q (q (q (w 0xaec15488c286c7 0x306060833486f7 0xfa1c5cb850fc9 0x237c2f5830f0522) (w 0x4dc4f043c5843a 0x2ccc34943ed85c2 0x5ac4e783cf00b2 0x25fc10b821d0432)) (q (w 0x114c2498721061e 0x308c2a7440b8216 0x124c2fa854d081b 0x87431b8693079e) (w 0x34406f830f042e 0x42c30481df130e 0x232423f86028833 0x36c5c244438a7a))) (q (q (w 0x112e02d8b44888f 0x8f2226c1d70471 0x86c2b944678576 0x31643c0421b8b9e) (w 0x11fe60187ba88d3 0x195a05fc0bf15b1 0x251a243c2a90576 0x87432d448f8a7a)) (q (w 0x184411783228927 0x11842bd8392896f 0x23bc4c444c78bfa 0x13f6152815a89ef) (w 0x27aa29dc0791951 0x154e488808d00ee 0x15422b4cb0110d9 0x1204263457b872e))))) (q (q (q (q (w 0x136c4bc448188be 0x102432a83a8898f 0x131c1ef8107004e 0x4844688a650a3a) (w 0xea626d80dd024e 0x482263c2850cb5 0x2cb22c8c10702f6 0xf3c4e786930432)) (q (w 0x16760c18b908b2f 0x48413b816510fd 0x4ac5144165820e 0x2504321863b0257) (w 0x16e615882348b53 0x9f22e2c64f0d85 0x534152825902a2 0x9f60a782a4829b))) (q (q (w 0xf922e7c1ff13c5 0x29644da45d98126 0x17f600e82628bd3 0x1c0230cc26304f5) (w 0x13ec375463d960a 0x195627686ea8c9f 0x199627d84e90dd5 0xfc233ac6210e19)) (q (w 0x2334356444f889e 0x41c0bf81208cfb 0x1c84085895e8d33 0x940d688048d43) (w 0x12143fb86dd11ce 0x17e422d830f051a 0x144c248887f08a2 0x48435f88cb0126)))) (q (q (q (w 0x2e140b286a10246 0x5c00680150216 0x182404480870102 0x12424e46a389a2) (w 0x18b435c46a5809a 0x5c1aa800d002a 0x446c86e48d4f 0x1aa40a580ea8d53)) (q (w 0x494011863f0cba 0xb8428986b90dc2 0x2c545de82e305ca 0x204374803d12fe) (w 0x1be40858089010e 0x5c00680150dee 0x1a9437c86a30d4e 0x32fc00680150dee))) (q (q (w 0x140432a40eb802e 0x334c35f86750e1a 0x32fc00680150dee 0x193c3104513802e) (w 0x144c465870d162e 0x144e0408089010e 0x18ea327c0df15c9 0x1a1409081250046)) (q (w 0xf43438361031e 0x2e9232ac6e90de2 0x22dc24d86c708a2 0x5c0068049002a) (w 0x144c4e34685809a 0x2f2289c04d0092 0x1a1c402832b08b6 0x6b404980250322))))))) (q (q (q (q (q (q (w 0xc3c0918121051a 0x1be40858165177a 0x1b7416c88e70d0a 0x5437b86f1007a) (w 0x182400b8cbf001a 0x1afa0b2c0cd01d6 0x2e144b6832b8fee 0x33400b800d002a)) (q (w 0x1340248165138e 0x32fc00680150dee 0x3ae28980eb002e 0x190c322805302ad) (w 0x1bc401e8b93042e 0x1a5434b828d0dd2 0x1c04537854c82cb 0x1b541128af1035a))) (q (q (w 0x1a54338870702ca 0x1bc438183cf0d2e 0x1bdc026804b0dd2 0xf6c00b800d002a) (w 0xb42a54165851a 0x63c5a94513924e 0x55c0118c448ce3 0x1a16374803d04ee)) (q (w 0x64436e83130dc9 0x9409088e70d47 0x37c35146a58046 0x20143528123024a) (w 0x88436a86710d0a 0xf6c24a8165043a 0x5c00680150dee 0xa3422c845b0bea)))) (q (q (q (w 0x17e44bf810b061e 0x22ec38641658c12 0x3400a81870d7e 0x2c8c0324459802e) (w 0x116409081250046 0x1bc401e86510c92 0x1c1a24ac28d0dd2 0x18c42e486718bca)) (q (w 0x63c0928095012e 0xd540b28509092a 0x17e422d897f061e 0x1bdc35c83db0216) (w 0x182400b800d002a 0x5459f86b882cb 0x12561aa8017001a 0x229c04a82e70e0d))) (q (q (w 0x87436a86a50b32 0xecc24a828d0ad6 0xf6c02680470de2 0x59444484910a12) (w 0x12e400680150dee 0x1844075848d097a 0x5c65f86090216 0x25404b867085cf)) (q (w 0x1bc4146856b114e 0x52c05c428d87b6 0x25c32e81210a42 0x201431f865511e6) (w 0xb941708ad50522 0x228c2f982d905c6 0x1b54352828d061e 0xb9c38083c50a62))))) (q (q (q (q (w 0x11ac37486f1007a 0x59424885091112 0x3ac24684bd0972 0x182465f810b0c22) (w 0x5c00680150dee 0x177c20483a68173 0x14bc53786a50a96 0x164c57885830e02)) (q (w 0x13402586e90de2 0x14c2cb404b87b6 0x1c1c02586d51726 0x1a54318868d0b92) (w 0x2e438183cf0d26 0xf6c374803d06aa 0x142444486b908d6 0x12e40b284910a0a))) (q (q (w 0x1844075848d097a 0x1bdc3048cbf0216 0xf600b800d002a 0x2e637486f118cd) (w 0x1a54346804b0e0d 0x88c38183cf0d26 0x19d2025c3db051e 0x25c290814b89a2)) (q (w 0x12c3528805031e 0xb8c17280b90daa 0x11ac01e897f02c2 0x124428285091112) (w 0x123425e84b902ca 0x32fc085861101d6 0x3400a86f70c12 0x1164092403d802e)))) (q (q (q (w 0x123425c810b007a 0x1bdc65f861101d6 0xf600b800d002a 0x8ea025c26b0bcd) (w 0x17c5178931098e 0x3ae02f89308173 0x227424f86011991 0x5c0068049002a)) (q (w 0xf40b2c6f9009a 0x594386403d8e1a 0x52e0a5847682cb 0x1afa146c6650c41) (w 0x25411d42e79176 0x3740a540958472 0x1c320a5c6cf08a6 0x540a586bf1206))) (q (q (w 0x52e01e8017001a 0xf165d384e50dd5 0x1c320a5c14b02c9 0x21c0a588cb15d6) (w 0xf601e80810112 0x236a0a5c9c10705 0x250c03e416585d6 0xd9c1bf83810286)) (q (w 0x33406d86bf0c5a 0x2043808211130e 0x1b741178403010e 0x1c4401e8709062a) (w 0x1f600b800d002a 0xd9c1bf86190d59 0x2cd431581c903ae 0x2e0c37c88b70d8e)))))) (q (q (q (q (q (w 0x1f446485690baa 0x12400a83150dba 0x2240268017001a 0x50e01e87090e22) (w 0x274c3e182e105a1 0x129444d85690baa 0x13400b800d002a 0x1c24388822f0112)) (q (w 0x50e0a183db007a 0x30dc2c483b911f1 0x50c37c8b830e06 0xf6c117803d0e12) (w 0xc5436e407d80fa 0x50e01e87091612 0x50c46587c916f1 0x1c4404480870102))) (q (q (w 0x1f4377803d0e12 0x1c045048b788287 0x22403e86ef0286 0x1ae203ec6cf0e22) (w 0x5c00a800d06a2 0x8460858adc8287 0x5e40c2832b0825 0x42c10886fd024a)) (q (w 0x13402488b70df2 0x446586ef00be 0x3403e86cb0d9e 0x2240438017002a) (w 0x84437c42d18102 0x5425784a50dee 0xf43848017001a 0x22404380011196)))) (q (q (q (w 0xb4418d42118102 0x1bbc367805f0422 0x3403e86cb045e 0xdf2108c017002a) (w 0x17540c8863106aa 0xfd4222858f0dee 0x232c1d684b107e2 0x20402680470002)) (q (w 0x5435c8089010e 0xf43848017001a 0x1b2c15c82110d9e 0x5c006801500fa) (w 0xc64384407d8e0e 0x1f436a8211807a 0xf403386b885a3 0x1b3c00b800d002a))) (q (q (w 0x1f4168832b8d96 0x1f600b800d002a 0x8bc5c1889b0e05 0xf6c01e8709009a) (w 0x1f420f867485a3 0x1b74168863c80fb 0x1c2418c83150daa 0x1b1c00086e5007a)) (q (w 0xb4600b8015001a 0xf5a1d6c5670b3d 0x14f42b443cf8ace 0xfc62ba856887af) (w 0x15a2209c57f0ad1 0x16042b4441f8b06 0x11662c28568888b 0x15a224ac5870ad1))))) (q (q (q (q (w 0x163c2b4449f8b16 0x12f62c98568894b 0x15a2263c58d0ad1 0x15dc2b4453d8b12) (w 0x15062a085688ad7 0x15a22bac5790ad1 0xf4c2b445778ba6 0x89e113856887a7)) (q (w 0x15a2114c2290ad1 0x23b42b445799192 0x160649c85688aff 0x15a22c1c92d0ad1) (w 0x157c2b44585933a 0x161e2eb85688abf 0x15a22c4ca270ad1 0x29342b4458b942a))) (q (q (w 0x163e2f785688b1b 0x15a22c9ca090ad1 0x2b342b4459795ae 0x174e3e485688b3f) (w 0x15a20a4c1490ad1 0x27c42b445d591f2 0x17be2b38a048baf 0x15a22f9c6df0ad1)) (q (w 0x2d6c2b4461995e2 0x18f648a85688c63 0x15a2115c22b0ad1 0x26bc2b443d987b2) (w 0x5ce0b985688cab 0x15a232ec89b0ad1 0x6dc2b44665986e 0x7be0f78568836f)))) (q (q (q (w 0x15a2338cc3d0ad1 0x23d42b44675921e 0x1a364ba85688d0b 0x15a2351cb7f0ad1) (w 0x159c65846a5996a 0x1aa647885688d4f 0xcb20c6c18d0ad1 0x110c2b4432d8ace)) (q (w 0x123e24785688887 0x1b9a01ec03d0e11 0x2042168523078a 0x5400683db00fa) (w 0x174c46b43c5802e 0x10bc4a58143094a 0xf40268047078a 0x50e0068017002a))) (q (q (w 0x1b1421782d10db1 0x50c25484af0966 0xf400b800d002a 0x13440eb867c8287) (w 0x1aec5d282fb0dce 0x1b2458482d901c6 0x1ad401e8453062a 0x21c46580010d96)) (q (w 0x5400680810112 0x10c440a42d1802e 0xf451b804d0092 0x17c49881c9001a) (w 0x1b1401e8a37085e 0x2ca400b800d002a 0x1340248a370cba 0xf416886c50d6a)))))))) (q (q (q (q (q (q (q (w 0x12600a800d002e 0x2c1421784ab089d 0x1b2402486bb078e 0x1f40268047062a) (w 0x1b2c35a8143007a 0x22404388cb0002 0x3416886c50102 0x178a01ec017002a)) (q (w 0x11e30f85ad14b2 0x3400a803d0db1 0x54373828d002e 0xcaa01ec00d002e) (w 0x5c00680150422 0x1782006c03d045e 0xb9c36340158562 0x1b2c1a486cb0002))) (q (q (w 0x30b457940178d92 0x12619f8bb6807b 0xf2026c0010d8e 0xe4c1ca8401080a) (w 0x134310403d801a 0x1b9c1b98017007a 0xf606d8af6802f 0x1162026c3bb06c9)) (q (w 0x13dc091407d844e 0x2a12040caa100be 0x14f42b04087879a 0x23643f6408987ae) (w 0x20c2108c7d30287 0x34046428d89da 0xb4600689c2811b 0x23ea173c00d1119)))) (q (q (q (w 0x3447f432b801a 0xb1e00682c686cb 0x10121c9c00d0725 0x341c74395801a) (w 0xf160068910871f 0x26aa1e3c00d0ff9 0x345b84401801a 0xb2600682c8880b)) (q (w 0x19d2227c00d1631 0x345b244f7801a 0x15a600686a48acf 0xe2045c00d0115) (w 0x341744039801a 0xa9600682a485d3 0x13f20e2c00d0389 0x342a944fd801a))) (q (q (w 0x120600684808aa7 0x9f20a6c00d0299 0x13a4418400d801a 0x1b40a0427d89f6) (w 0x213a0a0c01904b6 0x19d61e483d3110e 0x26a233ec05b1325 0x14ca1e5c3cb0c16)) (q (w 0x2172305cabb01d2 0x233c3c846a59972 0x1d4235ac3410d5b 0x99c2f046bb8692) (w 0xac422646bf84d6 0x75c3568856889b 0x1ac0f746ad83be 0x32f440d8553097a))))) (q (q (q (q (w 0x239c5ec839d0392 0x1e443a88857118e 0x20ac1a083430d6a 0x38c00786fb0ffe) (w 0x1f3c04782c905b2 0xdac195836906ce 0x216442f862d06aa 0x7be395883f10ba)) (q (w 0xe0a164c2d10669 0x5de08a817702de 0x7bc3b886ad10b9 0x1cac41f80e311ce) (w 0x21742e08c4a83df 0x188c09786ba85a3 0xb443c845538fce 0x1f9c1a483470ea2))) (q (q (w 0x1a9442e81ef0aa6 0x48c0c1890883df 0x13a43104183824e 0x154e45c885e85a3) (w 0x1ab60f783130f61 0xdf235ac4a30afd 0x20fa35dc2ab06b2 0x1f9c42e80011972)) (q (w 0x180a356c72b0d5a 0x14bc30146c387ae 0x1b3e310885c8d8b 0x2c0a36ac2651621) (w 0x2a842a9c4770aa6 0x1344415875101ba 0x1cac352883f0d9e 0x4bc01086ad0ee2)))) (q (q (q (w 0x3ea36bc6cf10ba 0x1b5c37b85d10622 0x1a9442e81ef0f62 0x217236bc7910d9e) (w 0x8e2097c6cf025e 0x19e45338b2306f6 0xe8c1d28aa10b22 0x1d4436ec0dd12aa)) (q (w 0x20ac0e48a87025e 0x7bc3d886fb0ffe 0x1a9441f86cf09a2 0x2d435687710e56) (w 0xa2c2d546df8dae 0x27c4048a891122 0x19dc4db81cf1552 0x1bec3ff882b0dba))) (q (q (w 0x262c33c85911542 0x182423b85f50bf2 0xa2c46788568517 0x298c1818751019a) (w 0x1b5c05a82ef0dbe 0x21740f787b10f22 0x1a9441f86cf09a2 0xa2e35687710e56)) (q (w 0x37455082350aa5 0xa2c158812f0ea2 0x20ac36784d10e56 0x1a9441f86ad0ee2) (w 0xc543d8412f90b2 0x4be097885b03de 0x13a441f80010e55 0x21743108ba71802)))))) (q (q (q (q (q (w 0x19a097c12f0fce 0xf3c4a841ef845e 0x63407884f6846b 0x11840e288be8517) (w 0x15044588140838b 0x9bc09a84fc89ef 0x24f2137c2c7078a 0xf4c24b42c78b32)) (q (w 0xe9c1b184408aa7 0x16432143638812 0x562128c251047a 0x232051c0a305ce) (w 0x107a162c2cd058a 0x3e463f42cd8792 0xf5c29e81b685cf 0x174c13686148883))) (q (q (w 0x16ae5b3884284db 0xd3441a89030e91 0x1ab61a888388d4b 0xf92259c4b3025d) (w 0x234c28c43e580be 0x10ac212882f0bbe 0xf9439246cf8852 0x20d236bc427084a)) (q (w 0x177c26885ad0c4e 0x10ac212882f0a32 0x1a7c41744298852 0x7fc247442b8b5a) (w 0x4bc44788348c4f 0x1e22215c42b0852 0x1b5c3b485cf0d4a 0xf5c1cb8429025e)))) (q (q (q (w 0x109c1f0839d105a 0x1ab42158827084a 0xf4c20f4425906a 0x6c0098688884f) (w 0x16ec2c94429803a 0x12b6256812e8857 0x4ba0cfc19f025d 0x12a409744af895e)) (q (w 0x13e627c812e8953 0x4ba0cec19d025d 0x13d409744f389e6 0x13be277812e89eb) (w 0x4ba224c449025d 0x128409744a7894e 0x138e271812e8943 0x4ba272c4e5025d))) (q (q (w 0x66409744e789ce 0x6860d0812e8333 0x4ba291c523025d 0x14a409745278a4e) (w 0x4be295812e8a53 0x140a0d2c50f0349 0x143c0d345038a1e 0x12e628784b8834f)) (q (w 0x12d225fc50f097d 0x109412444b58a1e 0x2ee30780ba8493 0x442212c60d1979) (w 0x61c1d441118c1e 0x13d427284288753 0x188a214c6cf0c42 0xa7c674450f89ea))))) (q (q (q (q (w 0x149c05785228a57 0x164e1e98bea8a47 0x2462214c4291069 0x2e1a2e7c49f07ae) (w 0xfd41f78203041a 0x12b414583b30b06 0x9745d0428b893e 0x5b409f81a3011a)) (q (w 0x133c00c82ed01ee 0x149c2b384850a46 0xb020d1c45f09c6 0x1abc34a869b079a) (w 0x97628584290d62 0xfbe38b80010f01 0x1cd4188c3110c41 0x3b407980010db2))) (q (q (w 0x3cc18886ca87eb 0xfd43f883f501da 0xfd626686028623 0x229a266c35512fd) (w 0x10a44b745678852 0x1a6e21489088d13 0x190a34fc4291459 0x10a434e46438852)) (q (w 0x1a9621489f88d3b 0x1fa328c4290ca1 0x10a4329407f8852 0x195e21486568ca7) (w 0xffa323c4290c8d 0x10a432043ff8852 0x18d621486348c83 0x29c22e6c4290b99)))) (q (q (q (w 0x10a446146ad8852 0x199e21486668d9f 0x65204fc429013d 0x10a455f41958852) (w 0x1b762148aa88daf 0x1a1a36fc42915f1 0x10a458146878852 0x1b962148b228dc3)) (q (w 0xe6a374c4291485 0x10a415f439b8852 0xfe214803e857f 0x20a375c4291215) (w 0x10a429940838852 0x1bbe2148c5c8a67 0x2242212c4290849 0x10a40aa46f18852))) (q (q (w 0xfb621483ec82ab 0x29ba1bdc42906f5 0x10a424346f78852 0x16a621485a8890f) (w 0x182a040c4290101 0x10a40c1460b8852 0x94621482508307 0x1882214c4f50fc1)) (q (w 0x1e0237cc7411116 0x1be430f85bd069a 0x172420946fb8f42 0xa4e14987e28dfb) (w 0xba2380cbfd0ce5 0x2b4c03242e98ad2 0xe9c347869c8ad3 0x164e22e85928e07))))))) (q (q (q (q (q (q (w 0x2c1a383c2bb0dc9 0x138c5b0470983ae 0x138c43d470d89de 0x13943c2471188be) (w 0x28e09e80a28e4b 0x1cae25984a907a9 0x1d263938a1f1779 0x16543a48a011079)) (q (w 0x211c1a48be48e93 0x211a3aac7e30ea3 0x1ac12647678c3e 0x12a418f88168ed3) (w 0xabc34d431f8966 0x2cac47781d90546 0x1dbe10e805f01d6 0x1884392cba70e49))) (q (q (w 0x1dfe5f188468ee3 0x1e0e4238ba70f09 0x1ac0d28c1d0165 0x9c413a82b90eda) (w 0x259419c837d102e 0x134427284cb0316 0x211c3c1861f0c42 0x1f8c1b28355028a)) (q (w 0x210c175862d06ce 0x6963bf874c80d7 0x1394310406b80d6 0x1ae035884884e3) (w 0x170a13ac3d31359 0xc5442244038806 0xbb416386c68eff 0x1f8a3c1c5ff05de)))) (q (q (q (w 0x33c31b4789867e 0x18e40f086530d12 0x1a2630481371282 0x10fc34483130ed9) (w 0x61c19f85210fc6 0x1a2637a87f90e4e 0xd74359897f0a15 0x4dc1708a0d0c82)) (q (w 0x1a2453347918c12 0x1374290851d0f22 0x1bd43fc8727030e 0x211418a87888d13) (w 0x210c03587cb0d12 0x134426085bd1082 0x2f8c3a6862109ca 0x1ae42385c10f0a))) (q (q (w 0x163a344c8470c3e 0x16b43b347898412 0x2c4442346898d12 0xf7c1b147678d12) (w 0x15442f38b55004e 0x16dc0ed82b1047e 0x10dc013825286c7 0x2acc2d985510872)) (q (w 0xd8c2f385e1047e 0x23a415881db0b6e 0x6961a581a484a7 0x12521efc34b0e99) (w 0x10922d9c2130792 0x14bc24a4791811e 0xcb41aa8a528f2b 0x1e3419e87cb05d6))))) (q (q (q (q (w 0x1f8c42486890b56 0x205a196c7270efe 0xcb418f894b1656 0x1db434485ab043a) (w 0x1c9c3bf8767062e 0x12cc32e431f908a 0x22e4529432d8e56 0x1c9c42486890b56)) (q (w 0x1f8c18b8579065a 0x211418f87670efe 0x12de1b984b6863f 0x17840e485ad0b1d) (w 0x175c10985c90472 0x184425f849f0b02 0x29042c745ab87ae 0x127c42481b70456))) (q (q (w 0x8bc1eb8611096a 0x1e3415884b70fc6 0xc7c42187670d12 0x1a243c682b10b56) (w 0x8ae18f88430ece 0x1e142708783097d 0x158420d831f0c22 0x80c24783d7098e)) (q (w 0x12e43b3822b0eda 0x12e2115c31f0c22 0xf4c25f44b58c22 0xc7c308822b096a) (w 0xc4c0d287e28457 0x2e1441e431f8f1a 0x13241818553019a 0x17b41ef44b58e4e)))) (q (q (q (w 0x1a2418f43df8f0a 0x11644c083f6863f 0xfac59e823e87ef 0x297425a404f809e) (w 0x13c1fc8559076e 0x178421985c907ee 0xf5c2d6849f0bce 0x13c4d38816809f)) (q (w 0x1e142d685ed0e9a 0x1d9c3108ba70c3e 0x1a243c682b10456 0x211c421831f0eda) (w 0x232027c8470ee2 0x17bc027422b833a 0x2e9c1ef404f9092 0x13c3f186890f1a))) (q (q (w 0xc7e530804f908e 0x14615d8051047d 0x31a1dbc4a9092d 0x137c1ff40c7935a) (w 0x35423a864509ae 0x2ac42fa85350052 0xe742a58b990aa2 0xfae310887887bf)) (q (w 0x1fca1fbc90508f9 0xfe639b80010626 0x21e222cc57d0c41 0xfac1fc8849123a) (w 0xfe62cc88ea87d7 0x11f62f282690bbd 0x1b9224bc91d1199 0xaec10b869b165e)))))) (q (q (q (q (q (w 0x283c11f823b0552 0x299434c85cc896b 0x103e22b80d3081e 0x147462485070de1) (w 0x1b94322817f0dd2 0x12de10c8217081e 0x283c09180d31511 0x16bc11882330bc2)) (q (w 0x12dc1fe83fb14ce 0x8ce10b86770d4a 0x194a1fec05908cd 0x73c154869b1666) (w 0x19dc50784b5047a 0x5ac01f446787fa 0x55418781610a3a 0xdea08fc11b023e))) (q (q (w 0x47c53283710d32 0xaa411b8a67081e 0x182423383fd0cee 0x179c62985e0823f) (w 0x16840b0437b8dba 0x2994269811b08ea 0xff4321837b08aa 0x73c292863b08ce)) (q (w 0x182433b811f0472 0xdee0f08a2a823f 0x21e2207cbd110f1 0x53409e8b610b82) (w 0x103c1378b8b054a 0x105c059808c829b 0x276c017828104b2 0x4e409a86b9006a)))) (q (q (q (w 0xbe036807b02b6 0x1dc03c83c70591 0xbc5b0813d09fa 0x103c137814d001a) (w 0xbe50786e4801b 0x3941d2847b1851 0x194c34386ee80f7 0x18da072c8130e1e)) (q (w 0x326c1858103042e 0x5ec372413d95aa 0x60c35280cf024a 0x2841f9414d842e) (w 0x10f41f240a1814a 0x160434b882507a2 0xe64109821d0c8a 0x1c3c02c82bb07fa))) (q (q (w 0x42c42a81031026 0x8f41588be08307 0x1dec2c3882500be 0x21a137c85507d6) (w 0x41c321869b0d2a 0x196c1f140878216 0x2a2c11d82a9005a 0x1c3424142a580a6)) (q (w 0xe7c424845d0942 0x124c1f1893b072e 0x14c08382a50432 0x178a152c10b10aa) (w 0xeac1fd84110a1a 0x1a4415d809b07ce 0x18ec32286e50d7a 0x37c0688219042e))))) (q (q (q (q (w 0x2d240918125132a 0x17c409870f0216 0x26c55b42c985b2 0x58c10b86e51466) (w 0x4943d2899501a2 0x1a6a1ccc05f0246 0x8f41d5c1cd0552 0xe640c186a50476)) (q (w 0x209402f88130e1e 0x77406f88e68307 0x2664383889e83bb 0xe6443381070206) (w 0x17c409870f0306 0x26620c1c1dd104a 0x38c37282c90576 0x2d24091899501a2))) (q (q (w 0x17c40981830216 0x60e0ee82d9104a 0x2cac4ca83fd0755 0x7740c1821d01d6) (w 0x15820c1c8251026 0x176c1f383970862 0x7240e788670ade 0x1a6c075853900be)) (q (w 0xf3c10e88130552 0x21541178611075a 0xb2607f88251706 0xfb446f816301c9) (w 0xa410e88130a4a 0xffa072c123024a 0x14dc2b08815195a 0x10d42ed856f0a5e)))) (q (q (q (w 0x784016886707ce 0x41c16486470042 0x72415482b901ca 0xeb40758b2b07fa) (w 0x8bc409870f043a 0x396412805f0c22 0x58e07282a51049 0x73c433826f10f1)) (q (w 0xaec0b1869b0476 0x209402f88130552 0x182407281830f7a 0xc4c39c40e58216) (w 0x60e04d851882c7 0x1472137c3d70ab9 0x81416341838306 0xa961898714840b))) (q (q (w 0x2ea060c0c30181 0x60c22984751392 0x26cc1ee8518858f 0x43c24842c99636) (w 0x1394418439988b6 0x89c21343ab89ea 0x14ac31643dd8a82 0xffe000873087e7)) (q (w 0x21c412a88bb1086 0x250c05582d484ab 0x4c2df804d12e6 0xefc03c803b0362) (w 0x2ae2308392809b 0x189216ac4a11155 0xf5424a440f8836 0x10c62dd801a882f))))))))) (q (q (q (q (q (q (q (q (w 0xafa22dc3f5099d 0x12cc34644679842 0x1c5c0f7879c88f7 0x120e3cc83190f02) (w 0x70a248c4f90c41 0x1e320e1c621174e 0x1e6c1f784939972 0x1e3c50e830e896f)) (q (w 0x1c5c59a84928973 0xc543be81df0f36 0x1e6425b83190ebe 0xf3c59c84b889af) (w 0x135c3c985950f0e 0x1d7c3be821d05b2 0x1c5c30a8319062a 0x12e625b87990c1a))) (q (q (w 0xf2a26bc271191d 0x12a43c787170216 0x12bc3c684b30f0e 0x124a1e5c7990972) (w 0xc543c9877d160a 0x120c3af87170af2 0x1e6c1e5847b0f0e 0x1df2249c799096e)) (q (w 0x1e4c58284b9862a 0x1d7c38b847b0f0e 0x1e3425b83cb0906 0x19743cc8493095e) (w 0x11ec249872b095e 0xf2e3cc83cb0906 0x187c31084ed191d 0xf2c589878688f7)))) (q (q (q (w 0x1e3a241c75f0e2e 0x1d2451b84db12da 0xf2c06d848302fa 0x1c5c3cc847b0e76) (w 0x11ee2f7879c8797 0xc643cc83cb0971 0x1e2a1e5cb110f32 0x120e3108ba709d2)) (q (w 0xf2c1f7c3ef0f1a 0x124e13681b68797 0x1b921e5c3cb0f35 0x14fc1fc44b781a2) (w 0xf7625e83dc87f3 0x1f0204ec09d057d 0x182445644b98ca2 0x2d5404d812689bf))) (q (q (w 0x138624386570bce 0x177a27ec10b1329 0x20ea04ec5e1013a 0xa411d42e585ca) (w 0x14c428645078046 0x177a2acc54b1562 0x16b42ab85550dfa 0x155e17089fc8aab)) (q (w 0x15602a805b0d35 0xc3c0ca80d90299 0x48c17081371282 0x5fc540414d824a) (w 0x1c5c065832282ff 0x32e1e587810c22 0xb1c23b80b70225 0x2de51285170a2a))))) (q (q (q (q (w 0xe9c0158027024d 0xb1e0d5869a832b 0x33421e5c4610809 0xd6c18644058326) (w 0xd645034517956a 0x239a2b7c8830446 0x5d431b831d18da 0x10fc1b289cc82eb)) (q (w 0xef215ec08f057a 0xc7630f84d704ae 0x44205dcb270175 0xa3c28a830b05c6) (w 0xd6415585e10bce 0xe8c1d280bb0d76 0x2ee22989250c12 0xef60c0835b06f9))) (q (q (w 0x16921acc3591861 0xdcc1f745158b4e 0x15f6256871087df 0xfbc1b980cb0f39) (w 0x117425084848197 0x161e55c869e87df 0x73c1878095010d 0x4f431b8ad50522)) (q (w 0x28d429283cd0d26 0x1686304821d0bd6 0x25922d2c1871572 0x135c30f45ab830e) (w 0x150c61388d089af 0x119e23388c48b77 0x9d22e6c4830f35 0x188430f8c8f08f6)))) (q (q (q (w 0x32e06587811622 0x9d63c983a909ad 0x140a065c0cb0f35 0x9d45d3854304ae) (w 0x129c246861f0c42 0x1e3438b873b0f36 0x1e6c0e180cb0946 0x9d6372830e8197)) (q (w 0xc740e18cd30e75 0x1e3c38b84830f1a 0x1262065c79b0196 0x142a23dc45d0942) (w 0x61c2d58b2109aa 0x259440844838d62 0xc742dd818709b6 0x1e343cd871701ba))) (q (q (w 0x1cec06587870b9a 0x2e62065c79b0386 0x239a0e1c6eb01c6 0x2f8a025c04b04ce) (w 0x7cc1fc42679176 0xad615a8922863b 0x10a20ccc1990455 0x1154378422b89ca)) (q (w 0x11d21fcc47508ae 0x191c5d6442989a6 0x6040c9865288eb 0x130e261851e89ab) (w 0x148221dcb7d0876 0xd0c51d44c38986 0x32e4482896489af 0x1d0c36881c30e9a)))))) (q (q (q (q (q (w 0x18dc3258b568b77 0x16ec4c681210206 0x1b443a186eb0c9e 0x16ee51c81d501c6) (w 0x84c21284bd0ed1 0xd54195830b011e 0x70c0bc87470706 0x1d3451c81c90b76)) (q (w 0x193c06582cb17e6 0x18243a186d10682 0x8bc3ae871305c2 0x16ee189873c884b) (w 0x58a212c753084a 0x1096212847f045e 0x14c41ce83a30105 0x109418c87588107))) (q (q (w 0x213c4b28818884b 0x173634a864288ff 0x1ef22f1c36d0665 0xfce3de83f30c52) (w 0x1a32344c5590bc1 0x1eaa1f9c7a707e6 0x18843dd84f509ca 0x5dc24e46918f76)) (q (w 0x2e0c3d783b708ca 0xfcc1ed8719079e 0xede000871882ef 0x1e8430881ef0635) (w 0x11062208088893b 0x1eea0d4c1a90f75 0x11e3db8439008e 0x1cf46208ce10c41)))) (q (q (q (w 0x1a7e06589590f76 0xac434f81a90f59 0x12743db83190ec2 0xc6422041a9808e) (w 0x32c46787ba8883 0x11c18c87610562 0x1edc0d487b3093a 0x228c29c869a808f)) (q (w 0x6a610e860d115a 0x127446c85570f3d 0x1e9c25587af0aaf 0x1eaa023c691008e) (w 0x1d840bb856b018e 0x105431486150632 0x68409780b10a46 0x1ebc316832b008e))) (q (q (w 0x2dda058c49d0aae 0x11c1f9861507b6 0x25a44a1873c825f 0xa8415880cb1926) (w 0x17c075823d0392 0x1edc2bc87ab043a 0x1eb406383190ec2 0x1ebc058812f12a2)) (q (w 0x127402383f30aae 0x1ecc1ce83e6818f 0x4bc4a887ad018e 0x10e418c876100be) (w 0xfcc2ab87af0162 0x1c643db849d008e 0x1852058c7bd008f 0x26c2ec40c78952))))) (q (q (q (q (w 0x2a9427c874a8137 0x5de27a85f0825f 0xcfc5df412f825e 0x19e03387148343) (w 0x32a1f9c3170e29 0x2c3c47341ff83fe 0xba20ac0e30002 0x183459d402f9726)) (q (w 0x1ca4000883c893b 0x13e6000872c8953 0x74009801b0721 0x7de0fb80ca8723) (w 0x21d22abc7890195 0xcb42bc456b979a 0x1766273812e865b 0x301a061c0c305e9))) (q (q (w 0xa242ef42f589ca 0x233406542898bce 0x83424f893c8be3 0x82610480ca841b) (w 0x188427284f513d9 0x1a4622484ba8c1b 0x2bfa34fc3d30f29 0x233c06546ef8562)) (q (w 0x1c1e2f787368dfb 0x1b64106827f0e45 0xf5c2e482ef05da 0x16b42f786290d86) (w 0x1324306861f0e62 0x1cdc3108ba713da 0x1c365d389ec84ff 0x59626581650e6d)))) (q (q (q (w 0x152c14d83970141 0x14bc1f8857504c6 0x9e2050c6030b0a 0x1b64131820700ea) (w 0x1c8c05082ef05da 0x95c19582cf07be 0x1cdc31686290be6 0x9fc2d6872d0e0e)) (q (w 0x1324366871f0c3e 0x13b438984e90e4e 0x1d6386862102ca 0x2e52050c2b10195) (w 0x1d439a416585da 0x9fe11786110646 0xc8214dc3410df9 0xcae30882cf845e))) (q (q (w 0xa1c34d427f84fe 0x46c08c8507152e 0x2cac5458ae687bf 0x24dc45c88668aeb) (w 0x16162f584df0bee 0x18dc32385071461 0x282a2f5c6930d2e 0x2f022f9c84f094e)) (q (w 0x14bc451855d0ede 0xeb407584df0392 0x8bc308881f100e 0x17cc2c2827f043a) (w 0x2cac15885f08be7 0xb5440c4707843a 0x180438042d5879e 0xb542be84ad10f6))))))) (q (q (q (q (q (q (w 0x173216ac4f10e0e 0x15d41e681070552 0x15cc4518539008a 0x18242928c0909be) (w 0x6a2022c21d07fa 0xaa40e488150042 0x2cac075852f075a 0x11460484df07b6)) (q (w 0x8bc304861105aa 0x9fc10e83fd0b0a 0x158465686ce85ab 0xb41f38435102a) (w 0xaa40e481a90042 0x14bc29b8107075a 0xf6c02f8b2b01d6 0x184402284df1146))) (q (q (w 0x8741fe8585045e 0xb54407870b04fe 0x1fc16140458be6 0x19a417c81ec8553) (w 0x2644a485070c66 0xaa41bc89488133 0x3ac3b7809907be 0xa1c0838041043a)) (q (w 0x14c2838a9083db 0x1a4c34b86370c8e 0xa1c08381ed079a 0x7b610e80410aea) (w 0xaa610e810b1145 0x2644b3802d0351 0x17c2c2854303da 0x17ac1e6876f01d6)))) (q (q (q (w 0x14e446e8575050e 0x1494020810709be 0x302415480450ae6 0x874451827f0c12) (w 0x2e9c4de8c06808b 0x178204cc2eb0c42 0x2862d685bd0142 0x18820d4c4230a3d)) (q (w 0x13c3d641ed84fa 0xaa61d5862084ff 0x3162161c2bb1755 0xb5630f862109ca) (w 0x24dc1aa89cb0089 0x116443c437985c2 0xd5402285c90c5e 0x21ca1d5c2e1126e))) (q (q (w 0x13c35980dd09c2 0xc2426084e90a16 0x187c26885ad0a3a 0x130a184c1870c42) (w 0xc243de43ad8872 0x1cdc43c810b0686 0x24d410e830f1282 0xeac170893706be)) (q (w 0x21a184c3790c12 0xe342b843cf9516 0x10e41e743898712 0x8741fe83890bb6) (w 0x16f4608897a871b 0xdec53188670d72 0x32c3de80870042 0xac40e48acf07b6))))) (q (q (q (q (w 0x8f411d82a101ca 0x1acc1c681a9023a 0x21cc1fe86d70cae 0xd7c49a8941008a) (w 0xc243ae8389126e 0xb84187810b0a4a 0x8741bc87370c12 0x3961bc88790756)) (q (w 0x5c208ec2790195 0xa44470417182d6 0x9640654279851e 0xa3e45c88e084b3) (w 0x9563f682550f6d 0xc262f689fb0c3d 0x21c431085010519 0x1d5c19f87ec851b))) (q (q (w 0x25b21afc7d3051a 0xc4c1af437981ba 0xa343ab83430f6e 0x50e43981430fa6) (w 0x50c00081ed1085 0x267a0a1c73110e2 0x55c321428d81a6 0x237c15782a30c76)) (q (w 0x1dbc59588ef03b2 0x3ae10e805f01d6 0xf34390816b06c1 0x42fb82e10ae2) (w 0x5ae14886830d26 0x41c34d82af04a1 0x18dc148816b061e 0x72c10e852503b2)))) (q (q (q (w 0x15c408583cc84a3 0x1a4c1288a0702c2 0x14940ec81cb0c6e 0x2b540b54161843a) (w 0x14c04388df061e 0x58411d80951566 0x874292804501d6 0x20434040878c12)) (q (w 0xdc1068563103e 0x1d5c062801f0042 0x33417f8c610c06 0x150c0a18775100e) (w 0xf4404d401f87ae 0x25602f89a11292 0x12445c98ae10cf9 0x1a5c04a80dd0eae))) (q (q (w 0x1c1431d86450c86 0x1dd402f828d100e 0x23bc37e40958286 0x17c4a08137012a) (w 0x8410687d3103e 0x1dd41818a9305d6 0x2561eb86090286 0x2a8c3508463109d)) (q (w 0x11e41cb856308ee 0x292424884510a86 0x33417f801f0c06 0x210c43883d7012a) (w 0x2af454e861e803f 0x21c41eb801f18de 0x14cc2608830803f 0x18845d384d11746)))))) (q (q (q (q (q (w 0xe8c5da86770e0a 0x50c3ba85ad0aa2 0x210c438801f10c2 0x13945278756812b) (w 0x76c4fd86210612 0x21c400f8861012a 0x2560a187751086 0x207c55386751305)) (q (w 0x152c427839d08e2 0x17e42fa84530a9a 0x21842d6809508a2 0x1dd44218609003e) (w 0x7e438861f0286 0x1d5c32180dd1541 0x8441848941026e 0x14940e7863b10e6))) (q (q (w 0x19dc10e8087176a 0x440387050a62 0x2560a187750c0a 0x201c38280870df9) (w 0x25443081430eea 0x1cc44218871003e 0xc541ff87ec803f 0x7c4378843010f)) (q (w 0x26e0fd80ca812b 0x32a062c20b0195 0x7f406540eb840e 0x5ae2de80ca82c3) (w 0x32a0e5c2810195 0x170406541d984f6 0x7f62df80ca83f7 0x97a103c26504c1)))) (q (q (q (w 0x994169420b84ca 0x94616580ca8423 0x32a12dc25b0195 0x9cc065407980f2) (w 0x98613285c684bf 0x32a03bc0770195 0xf1406542738ba2 0xa061328a9484f7)) (q (w 0x32a018c0310195 0x2ec406542a39236 0xb2e54680ca855f 0x32a169cb590195) (w 0x1b4065430992d6 0xd7e13288fc80db 0x32a1b0cc410195 0x22c06543898d0a))) (q (q (w 0xe3660980ca8117 0x32a1d5cb8f0195 0x333406541f583ea 0x8b6132822c878b) (w 0x2302107c265041d 0x14ec06543cf84ca 0x52e0a580ca87bf 0x32a1ffc4810195)) (q (w 0x195406544238abe 0x11c631380ca886b 0x32a162c2c50195 0x50406544819886) (w 0x12b627b80ca8283 0x32a173c2e70195 0x1340654497892e 0x137e63e80ca809b))))) (q (q (q (q (w 0x32a035c06b0195 0x30fc06544e18ab6 0x13de65380ca89e3 0x32a006c00d0195) (w 0x99412b4507993e 0x32e16a80ca84af 0x11ac00f808710dd 0x3dc2578484810f)) (q (w 0xe4181426589e6 0xabc30084610916 0x12bc13284f301ee 0xabe165855c84cb) (w 0x21e2051c0a309bd 0xb2e4f7829d1972 0x47216ac4f90fd1 0x1fc214ac297052a))) (q (q (w 0xa5e18a87350002 0x2db2075c0eb0155 0xb9c256844f0156 0x22c17584af0ba6) (w 0x72457188708117 0x22c0a0844f0606 0xc5c56f806705d6 0x13c25781a30c22)) (q (w 0x184460c82cb052e 0xa5c02782650eb6 0x4027408b95be 0x22c65c860d0196) (w 0x7b4438408b862a 0x32c2f488228197 0x184418b80670ba6 0x13a433940cb8116)))) (q (q (q (w 0xbac0658621174e 0x303a065c6110faa 0x2eca0d1c0cb067e 0xd5c07b81a312fe) (w 0x2fcc39a875b05c2 0x32e23580cb067e 0x1c4a0d1c0170db1 0x32a132c7470d4e)) (q (w 0x2ac30140cb86a2 0x6c00981a2852f 0x9cc07583028597 0xd46274801281d7) (w 0x32c43c80cb17ed 0x2b7a227cbcb0197 0x1222230c6210196 0x1fc2242c7dd01d6))) (q (q (w 0xc5423080cb089e 0x113e2ca893c8197 0x1f92230c6fd0fe1 0x14c410e8cd3093a) (w 0x1d044b487df094a 0x127630986211116 0x25a43ef8a010715 0x1884445874101ba)) (q (w 0xb843b2849d0717 0x180423082d50fe2 0x18444cd87d50606 0x1c7406587e3062e) (w 0x3844aa44618116 0x14d41fc40e1874a 0x25542a785b502aa 0x1272256ca670aa2)))))))) (q (q (q (q (q (q (q (w 0xe2c264874119c6 0x187c31084691116 0x82416a808b0e3a 0x11843f880cb0fc6) (w 0xa72230c3170eca 0x62c1be449d8196 0xae462387131172 0x22c39a86210e62)) (q (w 0x6d215cc49d0002 0xb8e10b853505c6 0xfca041c3a50105 0x13c23080010572) (w 0xb5442042b98196 0xae618a82b885ab 0x22e418b867f0e29 0xc4414e87130316))) (q (q (w 0x32c02780010572 0x32c04a43f38116 0xfc41c543f387e6 0x1d9426482ff0c06) (w 0x18a414f8ce9062e 0xc445d385030c5a 0x13c31087f30572 0xfcc045871d0196)) (q (w 0x22e18a83f30fe2 0x32e22b80d508ed 0x3561708ab51555 0xb2a115c22b0c41) (w 0x50c3ba429f803a 0x1c8c00088168573 0x6e60dc87348597 0x48217fc4e5025d)))) (q (q (q (w 0x4160828311819e 0xdee2d0821d06f5 0xc221c5c1690a15 0xc221f8c2ef01e2) (w 0xfce07c84e10bfe 0x1d72230c9d10e7d 0xc64389874103de 0x1c2437e41ef8c22)) (q (w 0xbdc2f7831a893b 0x99226fc75d03de 0x23a43a9817d046a 0x22c0f787390eae) (w 0xc543a080010e9a 0x1d7438984df008e 0x2240df8442808f 0x9b42cf81b7083e))) (q (q (w 0x1d3a0bec53d07ae 0x110451b839711aa 0x38c00087410cba 0x6fe0f7817d0e9a) (w 0x1d5c3a3849d0eb5 0x22211ac1ef0e72 0x6fc11a83e913ba 0x1d0418a80b101c6)) (q (w 0x15e40be874d0002 0x5f6023871303de 0x1d0418a8b090161 0x5f43a987130002) (w 0x1d6a0dfc1ef0e72 0x42437242359972 0x266449d82bb07a2 0x85c322869700be))))) (q (q (q (q (w 0x8d444f81dd168e 0x1d4c3a186d10162 0x1d1c02f875702fa 0x11c0df874d0ba6) (w 0x4260f787390e26 0x22c15881db145d 0x1d342e987470212 0x1d4c0238713037e)) (q (w 0x7bc39c875702fa 0x42617f8620808f 0x5f60228299124d 0x130437882e508ed) (w 0x152c3a58a790746 0x16b40fd84d112c6 0x5f40e7861f0c42 0x11447485cb1852))) (q (q (w 0x18143a186d1043a 0x1d4c29880470eb2 0x17244e9875c82fb 0xd3c0818544837f) (w 0x1cf407181e90242 0x1b444dc831302f2 0x1cfc38983730e86 0x27cc110875d04a2)) (q (w 0x11c3ac8605037e 0x249a0f7c7390e7e 0x79439e4235915e 0x109411a81ef0626) (w 0x1d5c3a9817d0e72 0x6fc35f8a3882fb 0x5f43ab86fd0e26 0xd9c3ae41bf85b2)))) (q (q (q (w 0x18845d3874b137a 0x6fe0df873d05d6 0x11c3ac80e502c5 0x5f20f7c1bf0e7e) (w 0x1cfc0f7873d0536 0x5f62308c03037e 0x11439f85c913a5 0x1cf4189873901ca)) (q (w 0x11c3ac875d02fa 0x6fe084875a82fb 0x1d040f7c0010e25 0x1ab43a9417d82fa) (w 0x178405086530462 0x1b44185894101aa 0x1d6430485ad0e86 0x16ea06ac2e1008e))) (q (q (w 0x1ce421286fd0682 0x18a41aa85c901aa 0x1304200862d011e 0x1d5c26882ff0a06) (w 0x11ac30f8621174e 0x1cfc0f787410eba 0x8c630b87fa81ab 0x5f4338839707ed)) (q (w 0x24c03242358392 0x214081828d0242 0x70c1a7867b0c9a 0x8d43a981e517b2) (w 0x1ce419387430da2 0xb6438980e305f6 0x3543a081630e7a 0x2c7c35d40938eae)))))) (q (q (q (q (q (w 0x7bc04941638556 0xd1c46c87408127 0x2e9c264874a83df 0x7bc39e8c2d0c42) (w 0x7be0be83d701aa 0x1bf211ac07f0d55 0x7be3ae875303de 0x1d3c2fc83d31131)) (q (w 0x266c066896d08ee 0x1d1c19c835504be 0x95c26484cb137a 0x6fc26885031592) (w 0x188430f88af174e 0x3540be846b05d6 0x150c02387590c12 0x38c389404783de))) (q (q (w 0x1cf404981ef130e 0x982023c75b008e 0x117435a40938836 0x3e400b8ca481ab) (w 0xe9c2ac417d81e2 0x11c3a2874c837f 0x7be17688bc808f 0x1f1a12fc6470d6d)) (q (w 0x15342a581e703a6 0x1024282870284cb 0x155214cc5210a3a 0x6fa14dc3971446) (w 0x179c34586c1086e 0xafc328807f013a 0xa1414388e0837f 0x242142c2790bc2)))) (q (q (q (w 0x51c3b142878686 0x32cc3eb40918122 0x21da0a3c73510a6 0xd2c04542e5862a) (w 0xc9e17287f310ee 0xc9c1a7c991008d 0xb9617287f3053a 0x13c2193cbf710f1)) (q (w 0xc9c14e43a789ea 0x67e0cf8046853b 0xfde1aa86e1132d 0x47c1d3827116c1) (w 0x280c0948a290dca 0x19dc2c88aa107ee 0x1dec409870f01ba 0xb9439b887307d6))) (q (q (w 0xfde5fb88488253 0x1ab2094c8790252 0x4b42d48653039e 0x19dc4a081371542) (w 0x1824193884901ba 0x1dec17288130e1e 0x1f6439b887307d6 0x130c36e41298252)) (q (w 0xaec21f84b50bce 0x85c119818f00b2 0x4b633b8137023e 0xb94409870f0922) (w 0xfdc43983eb0ef6 0x11c00687d90c12 0xb9443c87370252 0x1b5443c400d8fe6))))) (q (q (q (q (w 0x36433829d001a 0x4a606e896d0751 0x2d84023884909ca 0x2e9c2688bd1123a) (w 0x1cdc00685430c42 0x1bf4433400d90f2 0xa7627f85f08467 0xfda172c4f3008d)) (q (w 0xc9e39b87f30002 0x11a1f5c5490509 0x2492133c34d04ce 0x1840c9843b0dee) (w 0x75404286370c96 0xe7412489671576 0x16d437483f880c3 0x7543228cc10b5e))) (q (q (w 0xb645ec8abb095a 0xf3416082248327 0x145c44088e10dd2 0x190c34b866d06b6) (w 0x3c04286450c6e 0x2fca124c1d505b2 0x1b402342c18696 0x190c28689be87ef)) (q (w 0xd7420a43f98d7a 0x75c1d4809f0d36 0x25b44c38a31154e 0xb6400780e313ae) (w 0xd3c424440183ba 0x86e10d8592869f 0x161c41283cd10aa 0x61c58980db088e)))) (q (q (q (w 0x1a5c2008849069e 0x3c409870f0c8a 0x343de81dd10e6 0x20a44ca44018e6e) (w 0x7360e6821711ce 0x3440818aa705f5 0x21e2204c2d9001e 0xbec43381d70be2)) (q (w 0x343de82d9130e 0x36c071834e882b 0x102420084d1082a 0x1cdc00687bd039a) (w 0x16b42bd892e839b 0xa7443388b30902 0x11c066887904ce 0x1cdc071884901b6))) (q (q (w 0x1ef417c800d0f7a 0xafc4d3434f801a 0x2d5409341bf837e 0xa140df8401831e) (w 0x22cc43385ad0c9e 0x1a643878849053a 0x21cc1a78879039a 0x343de82d90e6e)) (q (w 0x63c5aa898c837f 0x48e2b38122853b 0x754142829d0d36 0xbec32781c30dd6) (w 0x8cc204c69905b2 0x734409870f037e 0x1cdc439834f10f2 0xc9a0dfc00d0f7a))))))) (q (q (q (q (w 0x6fe43c81bf06e6 0x192c0d4843f00c9 0x21431b86b10906 0x40c223869903aa) (w 0x61c0938025007a 0x212201ec2d905f6 0xf443383a9092e 0x1c3c0df8047088e)) (q (w 0xd3c43c81cd1026 0x343de873710e6 0x10e41428666810b 0x12c13581e3087e) (w 0x2140f281d104ce 0xd3c17d869910f2 0x1ef443982d90e1e 0x21e422c8737001a))) (q (q (w 0x12e07a81f4801b 0x2161d382f50c41 0x320dfc34d0211 0x184418a876500ce) (w 0x28e60680a280cf 0xa5207bc0f7008d 0x96424583330072 0x7460b083aa839b)) (q (w 0x78e16281610239 0x320fac62b0019 0xa043f642338c5a 0x2c743bc4281855a) (w 0x5142ec42958f76 0xe741f5824885eb 0x2c43dc4249874a 0x139427a8bae864f)))) (q (q (q (w 0xe9e16587de869f 0x1c941a78aed0f55 0x4be26884e5025e 0xeae47b8a3904cd) (w 0x5bc05f83ef022d 0x45e11381c6817f 0x5be06e80db0f59 0xfae3d98b990f4d)) (q (w 0x321f7c1b90fe1 0x109624a84158aee 0x11a21dc4eb008d 0x7c12a42f585ea) (w 0x1106276804684ab 0x110e29f81f911d5 0x3aa0afc15f008d 0x35442640eb8c02))) (q (w 0x116646c800c888f 0x8fa230c5931099 0x10644bf805f06ea 0x1de442981df05b2) (w 0x1c2c40788650f76 0x23f8002 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(5,14942159955973048942596),(6,254),(7,974901),(9,14631403653),(10,508967238280519721),(11,729663412841750553),(13,14631403667),(14,14631403683),(15,116560380239984),(23,1967557152032326311008954965098500),(24,34564086254850300066258477625709207596),(28,108312969625746),(30,18777394204012222376401539853556285446),(31,19949157798725024617799689),(34,66527836299305),(35,1277980),(36,1139532216054325307),(37,623986161593718728158153318444),(38,38053472008014293234169472767124086828),(39,14228562004),(40,508929300297293829),(42,22065331385368988333826057),(46,436889300727308305),(48,1260129593911829901103618046695334852694163460),(49,9740205143287027277828),(50,9740205152083120300036),(51,136901345738792),(53,8744711553572380770348),(54,102815277228076),(55,109960827576452),(56,9335115397541893799956),(57,136123913954144765874656359839850557390852),(58,139101174407192),(59,86321394720812),(60,86321126219820),(61,3726656680787043393541),(62,8781695123062290407526),(63,1823983139865886726),(64,180759194672080791679833112580),(65,2292167331389244811841292552388614),(66,1139536056761974828),(67,12147621973),(68,1121522214451314790),(69,16711589932),(70,11678236816),(72,7121280937511807680541),(73,138554371514413),(74,14228562032),(76,9335079426478229069924),(77,99517145063468),(78,2292184664664640061592714541776902),(79,292173798834994853920595116036),(80,9335119980310385508393),(81,64382199778489626193453100),(84,1135023661108338729),(85,117112149655684),(88,16711581748),(91,378413600198067364513151888168753171726359),(92,212947752272915700109789044752),(93,90553272495622284484348333646318574386653091280199686),(95,990909026815631456),(96,104466155217043),(97,837768498751226005),(98,125905155432492),(99,136904768675936),(101,50583239368723),(106,968391031363125350),(112,454910294024724485),(114,66527366176809),(117,959382731254562860),(123,117110136283164),(126,954862087452139652),(128,1139527817404776500),(130,391830761713639443),(132,16979329052),(136,20106642474785449706552222261916516356),(137,10256777031044749778962),(138,10604437650),(139,68310876614821645363994726),(142,792727003912568876),(143,164715442983938234281526974560782164107270),(145,1460447394036899638902293786656772),(148,3689785714489004630041),(149,382838405865873427),(150,164716273994834422245560415289985829380102),(151,76472712515392757103493216),(153,1139527817404678184),(155,64875145715737),(158,973056536625236991079589396484),(160,981887535050678316),(161,1384560),(163,138552827920446),(164,8449577170191053504614),(165,9150454359753705652268),(166,160629229261429881744395021980134528843782),(170,2048763558447101491265794411118596),(171,34636696854536),(175,990879888884989980),(176,92919806599212),(177,4169459609950059241519),(178,125906229420180),(181,139104127590444),(183,954862078995406869),(184,6375776287),(185,1071982616738316390),(186,118780356360889134739636230),(187,121509792972828),(190,959366237305086017),(191,436899747496976409),(193,53332622934033),(196,508960090381066257),(198,69218862391245859177250918),(201,279804977834492405169667874822),(202,97926090784102505085403161),(204,95668317429856),(206,88521223315552),(207,106113677393948),(208,1135028607769911355),(209,89070240825409),(210,116553870221357),(211,864779649745551457),(212,12913157748044910034974),(215,26391299301411),(216,8080633273820288024716),(219,8560307172579944472678),(220,16913170497),(222,981886984153948306),(223,139094663798829),(224,1135024214958645397),(225,2292162374792941593433916395692038),(226,8560320693827207323829),(229,1062946280089681964),(230,299484376366928329532492652795470302773292),(232,6899870506420291018796),(236,1062946280492531756),(238,29139809804293),(241,6272654180269088088108),(246,16980287600),(247,125908175724707),(250,1949886),(251,125905155678252),(253,139104127393836),(254,130307497500716),(255,125905424130092),(258,1031448572972048517),(259,102266259726381),(260,125906229436460),(261,95668988559405),(262,8449626709787826757734),(263,1026913085091373101),(264,797232802831663149),(266,62125561421832),(269,532378599608730601724550963241),(274,10847144907794660253730),(275,92919941062758),(276,96218610196582),(277,139101106602048),(278,8412580081103282741285),(280,4353913542086423437362),(281,190),(282,33551602663442038795665414),(287,623990696467566896259829080089),(292,10322981633325710468711200623921501424629212905478),(293,144131132672335880),(296,106114751733804),(297,508962288867581993),(298,116561118437488),(299,130307430506541),(300,102816082649132),(301,102815814148140),(302,19608405105157085165894528872596652062),(303,1580788759987879942),(304,138554371571757),(306,2190750330704098028477787865759750),(307,139093858492461),(310,1121523864859893862),(311,1062977070777532518),(312,16980336736),(313,99516742271020),(314,2393487756429168293539055860318212),(315,34636696854548),(316,7449518127),(317,106114751643692),(318,139103053717616),(319,14227767348),(320,105556404969513),(322,62129655160879),(323,102261359812637),(324,62129655382063),(325,8449568162992670687328),(326,46730922057736),(327,17113194534),(329,139101106503744),(330,9297969753444739031048),(331,1017930625720795268),(332,17614238565688953992470456692033978372),(333,71637304308223793420697673),(334,34156139337729092104691729),(335,14631403585),(337,104466155331628),(338,106115019112472),(339,508967237810774061),(340,16979460192),(343,70126147164367624667947052),(346,508966138030694417),(348,917544),(350,9408681712851106668561),(351,158471136067117589551607054342),(352,139102515634221),(353,508967233783996425),(354,97318121750572),(355,49266162326693196828114948),(356,36573585135081780534747209),(357,116561654906945),(358,1044959369504800839),(359,16644472873),(360,16980336853),(361,1139541012483694636),(362,125358554218596),(369,454886654860361763),(370,121510329843740),(371,959369537114906668),(372,8117540288163510394982),(378,14831845404),(383,139103052759068),(388,1031423832416747564),(392,144131132672360467),(398,1031441426146468003),(399,116560715481153),(403,12080578612),(405,12080586793),(406,9187509989581532217440),(423,1139532216121688150),(424,1139532216055464069),(425,16980254925),(428,531485783287545903),(431,138550545227821),(432,139101979516972),(433,4169419077002918731817),(434,140200551866512),(440,454916894383251476),(444,414379000178384921),(445,2454426608218495019179771135467526),(450,89070240825411),(452,1139536611148349484),(453,1576312102422495255),(454,9335169524311379607596),(455,108312768168068),(456,14631403719),(457,116009349562500),(458,120407396073604),(460,64877494984723),(461,262473817026188621641226010630),(464,454903699236519941),(467,116561655889992),(468,3689785711190469746713),(469,76468543042237919006064665),(470,508960090314317856),(475,98961751285812),(478,53330676416543),(480,954875284611965060),(481,1026932878649892996),(482,9150449851206141640748),(483,120409074065540),(485,959382731254735013),(486,179226167279687),(487,138554371711021),(488,179227241136199),(489,118210990497894),(490,14362935495),(491,15369789542),(492,8781668110260619231334),(494,968384432145981542),(495,8117526747124300029996),(498,360328107062009881),(501,68916151226370659038167060),(502,2393487759149251365153973366554628),(503,16913170624),(504,1031441424804110380),(505,8707894644215712358444),(506,124259512238235),(507,102815276302364),(508,8032114009535237776278403963666438),(510,508929300431577105),(511,69218862436262611849871404),(512,4169450602746106511377),(513,138554371768539),(514,508960090381361169),(515,89070240825351),(516,18777394204017965253718608101054251014),(517,2393539760490063061416158186119174),(518,18112780208601085385666925855263211524),(519,139102986543301),(521,1071984269831225446),(522,16040452198),(523,8781668110262699606118),(526,116561655931021),(527,1044959371652808806),(528,58337164581772048940056584),(529,8707894634869057962028),(530,1017922379182293094),(531,8560307181928007909478),(532,436899197338927172),(533,1139536613565079654),(534,114912656949392),(535,900808995714924616),(536,1139541013222342803),(538,1031432078149599276),(541,121510733455388),(544,139103053766684),(545,8560320691627378516131),(546,1071984269830963302),(547,68916630936315258546716758),(548,114912455172192),(549,436889297707253777),(550,508935897971236902),(551,9187509997280328712325),(556,1581243),(557,1017934476763349170),(560,8412674674839949967446),(563,10323059694102676481108058011680571133450216783878),(564,9335119974268372779052),(568,1062975417483051052),(570,28715309017115569353261062),(573,118211795402848),(574,62129789599789),(575,7896107236805650858016),(578,8117526766917120065580),(579,14794797680813739851782),(583,1062975417483559014),(585,75264192578191492407140454),(591,128108474212454),(592,119311441764448),(594,136904835670118),(595,119311441666144),(596,117661971955777),(599,136903762026592),(601,136903761928288),(603,1338770267878103130499090403688452),(604,1703910595355922304340927444992004),(606,128106594902118),(607,1117012018828214369),(609,53332421509152),(611,128108473950310),(614,105009199333401),(618,14462684238689358585862),(619,125356808249373),(622,508960089374457885),(625,121510733455456),(626,139103053766752),(627,121510732996704),(631,121510330736736),(632,139102986543148),(634,139103053652064),(635,6899897521421589053484),(638,47832312889369),(641,8154442781860312612961),(643,842272647463206956),(645,1576312102422495262),(647,139104060285024),(649,486445391383642117),(650,531485786106380338),(651,4353868501141206482975),(657,120960775757920),(659,120960775880800),(660,120960239009888),(661,16040583271),(662,138551351525429),(665,30529029805961730265759748),(670,136904835899494),(672,15235047526),(681,972895731106521190),(683,8707894637618642337836),(684,13503516620894436360238),(691,21762362033678585266511876),(692,207996898847158481117142654980),(693,16644743288),(695,62129319714863),(703,7969961829224621981798),(704,1031442525658071142),(705,1031441426146426982),(708,70126146655397089462788144),(709,136903627710566),(710,1121526064956604518),(711,1062975419631042662),(712,17044376592404),(713,118211795820646),(715,8781555511474513100902),(718,184663529318694929),(719,8560307172579944448102),(722,164713781448943503439138773226138506567686),(725,4169401060404647665689),(729,1071980962973802535),(732,508931499656159237),(738,3006729),(743,1062975420436652134),(745,136903493492838),(746,1062977070777794662),(747,8781695138458540515430),(753,1148520721263485098),(758,16980336797),(760,139103590645804),(766,981896881436475563),(773,2048768509300564448245748093591558),(774,16979329048),(780,1031433177661751398),(781,1801507478027583546),(792,8781618563517892575334),(793,14351864145614343290884),(794,1751958535203815490),(795,14499438098204019703812),(796,59380406231075),(797,14647012050793696116740),(798,968389382095683686),(799,14794586003383372529668),(800,1806001730732261442),(801,1783450743219552262),(802,15089733908562725355524),(803,1841997538375368710),(807,454892702778204165),(808,1751925545827958790),(809,1765436344710070278),(811,1805968741356404742),(812,3187055),(813,3763523139640452431888),(814,75264081834669510554353766),(816,3252503),(817,3219739),(818,75264081843683307013079142),(821,1338767792904755858476653420265476),(824,1031432078150107238),(825,14631403698),(827,454910294360268805),(828,50583642480660),(831,508942496181854240),(835,19345137664821423367127046),(836,110620881945343517501292590),(838,136903694819430),(839,3252549),(840,74961407666921881293955168),(842,3252551),(844,53328394526740),(845,19948973277232295430979588),(846,1783483732595408962),(847,8781618563517690724451),(849,1071984266005733478),(850,19948788832309556472315908),(852,1139538264443166822),(858,7933059333877948137574),(861,62126769430560),(865,125908175700070),(866,14094319715),(867,954852191243370580),(868,810737003167514676),(869,864780198695960640),(871,262470491963644309505084358662),(873,1116981777828708472),(874,16980410413),(879,2292167330481849250154945825603588),(880,3062438761954348761092),(882,19948788832312304915841028),(883,138549337931908),(887,508967237810757673),(888,262470491963644302907209203716),(889,6174711875),(891,14610330273066020192322),(892,139101106339868),(893,1139536612692492352),(894,16980418604),(919,139104864895004),(936,116553870221365),(938,116561118134325),(949,119860459012136),(962,119860996178004),(968,43827361287581155373293572),(978,4161183766),(981,119860459110452),(995,207996898847158477818741964804),(1002,12483231802),(1006,990909029164671124),(1008,119860459208768),(1018,14647012061241271173124),(1026,3286111874179291240596150509764612),(1049,136354073247864),(1086,436899197472735261),(1089,62129319985199),(1091,531472590490353689),(1092,47834259308569),(1097,99517749035029),(1098,105565935583377),(1103,454892702174330888),(1104,454889953395154949),(1111,2072685),(1114,436900846606229533),(1119,8560320693827207323812),(1122,2292179711394543328832672076382214),(1128,436895897662758932),(1130,47834460618772),(1136,4161183782),(1137,508966136890007597),(1138,56631627382820),(1139,3557064724),(1140,508963389520060457),(1147,59380406312996),(1158,3726467505963193909283),(1167,531476438915391510),(1170,508966138030858257),(1171,59380540940324),(1172,8560320698775009304709),(1173,12886278265),(1175,1139531116543770772),(1178,7919255559),(1183,391853302507315220),(1184,64875145846825),(1188,328785314934104084),(1190,3578997135614385790996),(1194,454910296172298260),(1195,508963389520125997),(1196,3726679198787327729689),(1198,486444290798067748),(1199,3579096243393221804052),(1201,486445391383535689),(1202,508960090381426720),(1203,508960089106317320),(1204,3579051196402905620505),(1206,50583374045204),(1211,117660630048832),(1214,486444288650321940),(1215,47832916967449),(1217,118211594469399),(1218,414377898519330836),(1219,55528894308372),(1223,81915763957768),(1226,3557081110),(1229,102816485245076),(1232,47830433693704),(1233,1260139121817718259694775929104011868086779908),(1235,508966138030923824),(1236,531472590490353686),(1240,454910297178931221),(1241,50583374045252),(1245,7121163823029634252808),(1258,124258908168355),(1259,414377898519330841),(1260,1139532214645030940),(1266,3726625146244608368665),(1267,486444288650280980),(1268,1076425189040603174),(1270,14631403544),(1279,4169401049959085973529),(1280,136904768676041),(1286,2292174757820739162940200003551238),(1287,53328394526728),(1288,1135006623913361540),(1289,4169401049958951755801),(1291,4169419070954866581540),(1296,9335119980317432512564),(1298,10256772556582583205911),(1303,328789163828871193),(1304,436871705521192977),(1308,382835108740366361),(1311,131399223705648),(1314,9335119975916029411356),(1315,4169419077551936348201),(1317,8560320698774204096645),(1319,436895898602283033),(1320,508967237542551600),(1325,486444291670253609),(1327,486444290798026772),(1330,53332421550100),(1331,62129588445220),(1333,119860459159732),(1338,5704802324),(1348,153826074712310752356334116195437035700228),(1351,90712930852902),(1360,184663529318678545),(1362,16913219788),(1368,59380809375812),(1370,53332488216599),(1372,184665178854596613),(1374,124259512262803),(1376,81919321194564),(1379,486444291267928132),(1380,486444291267928137),(1384,1139458540185231385),(1399,990910679572963476),(1401,119860459159610),(1402,4169292959168036372505),(1405,4169401056556357263389),(1412,454910295165706265),(1413,16980484301),(1414,531472588141281305),(1417,3578997142212260896793),(1426,990909030103941189),(1432,118780098020886115820675078),(1435,99517815881786),(1441,56628405936150),(1443,454892702174224403),(1447,1121517267924459668),(1454,9335169524312118607992),(1455,116551789551637),(1457,7084364974254185283648),(1461,968389381894422674),(1472,91812442480676),(1474,436896994557108244),(1476,125357748953229),(1481,436871705521209361),(1483,9335038892430503157900),(1484,486444290798067732),(1487,8449599694786998206597),(1489,50583239335955),(1491,2072781),(1492,9298122892879197806617),(1495,119861130395734),(1499,139103053717532),(1500,138553297903644),(1503,138553296846876),(1506,139104864895072),(1508,81917173448740),(1509,1139532216055365696),(1510,139104865656952),(1511,990910679573217413),(1513,125908309147692),(1516,454910295165779973),(1518,9335119975912271347740),(1519,2251609940123707495251472887627780),(1522,139102448680988),(1523,76170739305822506296090649),(1526,119860459274312),(1527,69218087537911223741988928),(1528,1139547059998621724),(1529,16980287516),(1530,139102852169908),(1532,5111694646051022739763108121968668),(1535,125908712857797),(1539,125358956970084),(1543,14832803868),(1549,802215371997000544479961743364),(1554,69218973125754597615673480),(1558,124258908332213),(1559,507911),(1565,4169419077551936512045),(1572,508960089911697440),(1576,64080595566944165240741972),(1578,982954919705794484848919207942),(1579,1783460640703479836),(1581,104466155479210),(1593,508967237810921517),(1596,743134073912107033),(1597,7248584771),(1608,130307430383661),(1610,121509256028245),(1613,118781315506010373612421124),(1616,12949938620908582281220),(1617,64878099054599),(1623,9335047913926362038324),(1628,16980287584),(1639,950312853393612825),(1641,436896998315237401),(1645,1139466236766789652),(1646,864796144299262113),(1651,544987237797503001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72411b898f0605 0x6540128550846f 0x6a421c85dd0ace 0x42c26e868b0d6e) (w 0x48402386510c8e 0x33427b8699024e 0xdf43b682ab0a0e 0xaf40c886f50cfe)) (q (w 0x963a887ad001a 0x10e434d890d0acd 0xc1418381a90042 0x49c0908b850d8e) (w 0x191c06680c10d6e 0xdcc35d835b078a 0xbac0c887f90dea 0x3415e83550546))) (q (q (w 0xbac1aa8333049e 0x11c1b08c508183 0xbac01283550182 0xc7c30887510f5a) (w 0x96423837304aa 0x67403b8b970f09 0xd941a4804706c2 0xc7c012827f0466)) (q (w 0x964208847001a 0x211404587550161 0x32012c373004a 0x9642f140c18c52) (w 0x960128726833b 0x1a2c36081950d11 0x920cac65100fe 0xd1c5e94025834a)))) (q (q (q (w 0xedc012c02504fe 0xaae1ab830a834b 0x10142fd84c50d9d 0x299c0aa89b10746) (w 0x24002800f0326 0x1e16e80070006 0x195c32084d90809 0x2400284c50c36)) (q (w 0x142c202825e8013 0x55622a845308de 0x144421c868f1835 0x1c49285df0c86) (w 0x169c2d18003000a 0x5542fd800907f6 0x6cc17d8171043e 0xdcc12a828f035a))) (q (q (w 0x14012833b001e 0x9e40b1400385ba 0x4c408780bc800b 0x115c06b84d30a16) (w 0x18ec33181750d66 0xb6432186530cae 0x11cc2a488e6800f 0x140038405124a)) (q (w 0x5c41a4819317b2 0x17c416a400785b2 0x5d400286528013 0x1c00484d1080a) (w 0x1c7c012817106e6 0x9541a382d9126a 0x3c00083730006 0x940d2800d0676))))) (q (q (q (q (w 0xe01280010e6a 0xbec4aa8c550d39 0x64c12a400594ca 0xdcc26884730012) (w 0x198405b4007804a 0x2de10f82210c86 0x44c11182c90221 0x2dc0ba865f09aa)) (q (w 0x145c1bb88e10f4a 0x1c28e81830a32 0x3a416c800f0002 0x24d438f802501ae) (w 0x41a382d911ce 0x6940dc8003001e 0xbe453a4007804a 0x145436740b7804a))) (q (q (w 0x2f61ba835b0bc2 0x14541e6856d0449 0x1fc36786970cde 0x23843d2810d0c8e) (w 0xa141248399017a 0x15242a3846d124a 0x7a449a80610326 0x2416c81d503be)) (q (w 0x134426984d904aa 0x94007800106e6 0xc0dc8007016e 0x5d432f4009834a) (w 0x23843d28a25035a 0x417c837708ee 0x14740c082d9126a 0xc05b8009001e)))) (q (q (q (w 0xe0038025034a 0x1e02080431329 0xe0d283470005 0x28a004c347064d) (w 0x2ee40dc404385e6 0xeec00940618692 0x6c422e80610912 0x70402186e700f2)) (q (w 0x14b41a3806d0372 0x1861a4804706e6 0x69c11f84af10e9 0xc9203fc1b906e6) (w 0x1cd457a88230962 0x1b9c0b087790392 0x10c01c848b05ee 0x14b403681b90382))) (q (q (w 0xd24023834706e6 0x136062804c8147 0x13403f8aef0399 0x5b41b9808d03a2) (w 0x1b9c03c815d07be 0x1b40dc81c10086 0x4740518870809b 0x18402680ad00f2)) (q (w 0x1b9c1ef82f70e6a 0x1b40dc81c10086 0x11c1a383730a5a 0xc4025407f8692) (w 0x6c4198832f154a 0x70402186e700f2 0x2bc056807f00da 0xf7c0ae804d014e)))))) (q (q (q (q (q (w 0x1b9c03c873505ee 0x1b40dc81c10086 0xd2402383730a5a 0x11ac5df8061068e) (w 0x32018c3490372 0x17b414f4043833a 0xd24023861f03f6 0x13c2018c031068e)) (q (w 0x138c552404b89f6 0x1860cc8046809b 0x1b62f284391045 0x1fe65c8ba7025d) (w 0x28e1eb828b082d 0x1aa053c0250fc5 0xf5c106406b8b5a 0x2be1788140815b))) (q (q (w 0x10a205bc0270ad1 0xc5c19640bd88aa 0x44e0fb82ae821b 0x326a097c2e10555) (w 0x12ac2a94131985e 0x55604583c48283 0x4f20b0c5310a25 0x22c191413d985e)) (q (w 0x5d6307840a82c7 0x320c0c3870531 0xda4006418386ce 0x6661b5800c8327) (w 0x320cec36f0019 0x4e4023400d86da 0x4ee09d80468273 0x11a0a8c151008d)))) (q (q (q (w 0x54c0234135826a 0x696280804682a7 0x11a076c0ed008d 0x66c02340ef81de) (w 0x53e0a780468337 0x11a079c0f3008d 0x1e402340f581ea 0x1de03b804680f3)) (q (w 0x11a0cbc197008d 0x56402341ad89ce 0x5760ae804682b3 0x4fa023c15b008d) (w 0x51407d413f828a 0x5160a2850281f7 0x177c0adc5c90181 0xf4c44387e48363))) (q (q (w 0x14ac11941b38792 0x113c36541c18182 0xc0c0b285ff05de 0x3cc07686ca82cb) (w 0x1f942298888839b 0x70451787df0292 0x22c3b282810e3a 0xf5c0db83c90032)) (q (w 0x704045820f0a7a 0x6ca0e8c3170392 0x16dc4ae87df0382 0x7a63f6871d0116) (w 0x7a40db852f14b5 0x16dc4ae87df094a 0x1fb404581c10392 0x1f7c2c589770eca))))) (q (q (q (q (w 0x2fbc3f485b712ba 0xc5c0e481c10fda 0x74617e81d10116 0x5042cf89770365) (w 0x16dc4ae87df094a 0x7043f687e9045a 0xf8a0a0c08b0e3a 0x19741cb805f0792)) (q (w 0x5040b280890fbe 0x1d942ff860105da 0x11ac0e883170606 0x9820a0c1c10e3a) (w 0x167c00c80fb0df2 0x14f4045868d07d2 0xdc20d83c107ae 0x11ac29e826f0112))) (q (q (w 0x1fc20b2c1410382 0xc5c0b2808b0daa 0x1bec0a0c1410602 0x8ac3f841658fe2) (w 0x1c7456887e483a3 0x166c0a087a11402 0x38c66d41e98fe2 0x5943f487f10e3a)) (q (w 0x5043d081e90fbe 0x50614981410636 0x1fc20b2cbc9169d 0x3fc31e41418282) (w 0xdc20783c283d3 0x11a01bcb8902ba 0x18843f8404780ee 0x694311420d8306)))) (q (q (q (w 0x87e2208622841f 0x1f82111c54113a9 0x132424c422b853e 0x9fa116c39107aa) (w 0x64c046423f87d6 0x1143bc42498332 0x96000802484bf 0x49c09081ab00a9)) (q (w 0x5f202ac0cd02fa 0x7c418141ab8546 0x6ac28341f185da 0x9e666983a88357) (w 0xa3e17981390669 0x1b9a14cc4650c79 0x42c4298299040a 0x84c1eb899501fe))) (q (q (w 0x1eea14cc735044e 0xa6614c82ab8626 0x90e2c182431849 0xabe23282050725) (w 0x3fc155c9950555 0x84c121857f07de 0xf5c11382af07a6 0x128c14c83ee8487)) (q (w 0xfba121c8650486 0x1eea14cc46b0556 0x211c2c1820309fa 0x214c39a810b0532) (w 0x1de441182130486 0xa3c3eb424390ca 0x25fc1aa834d0682 0x80c37387bb05b2))))))) (q (q (q (q (q (q (w 0xecc18e8929086a 0xa661eb85990b06 0x211c08582cd1351 0x214c30387350532) (w 0x1de44118599084e 0x90e432824307ae 0x9ba14cc41503e9 0x13ec1a8426f84c2)) (q (w 0xbcc17886c88557 0xaf601887ba855f 0xabc02583510c42 0x405382bd0062) (w 0x405382c106e6 0x1f72160c2bd06e6 0x29a164c0f5076a 0x1e7c15e80010092))) (q (q (w 0x188401883730582 0x22541194049857a 0x574250816d034e 0x25fc19f885302be) (w 0xb5c31087d706ae 0x2e243008bcf05d6 0x68c5cf87dd076a 0x4053817d05de)) (q (w 0x57602482ed06e6 0x10dc14485590bbd 0x130433486590c6a 0x31ec115853503d6) (w 0x50c2a585511562 0x189419185ad045e 0x40d087d682db 0xaac024815d05d6)))) (q (q (q (w 0x5741b98001014e 0x12417682ef0346 0x85c0e7823a8093 0x2e4c02c81030c7e) (w 0x174411415d8cae 0x17642980d507a2 0x97c2e4824903e9 0x73c322869700ba)) (q (w 0x23c3bc880f0e16 0x4f4349805c8343 0x3fc4078307043a 0xadc3f8405d8216) (w 0x17411d823d0342 0x16407f810b0206 0x1f5a02ec7791726 0x1eec173869b1282))) (q (q (w 0x203c0ef81db039e 0xdec35a413d8042 0x3fc407870b1046 0x686085885308ba) (w 0x8ec05c83a10dc9 0x17c08181070216 0x8dc0c380f68173 0x8f44a08b370606)) (q (w 0x4f43dd86a50d36 0x7240ef81e1039e 0x18240d0805f0172 0x284205cc779101e) (w 0x16dc5cc410785de 0x17fc5258106827b 0x69e0c3851c8343 0x301a09ac1350669))))) (q (q (q (q (w 0x73e3108ba70882 0xb44603423790ca 0xdcc16a88650096 0x4d60ce81348477) (w 0xdcc16a8bf310c9 0x301a11dc23b0696 0x97e30f8ba704ae 0xaae11d83150fd1)) (q (w 0x1ca15bc6091619 0x1ce1fe82bb042e 0xfe02c803f04e9 0xe0a02cc2990119) (w 0x4d413d808d0336 0x207209ac2eb0086 0x1884432421781aa 0x1424230427589a2))) (q (q (w 0x16c400a8a890b96 0x5640186ff0de2 0x190c42683cd0435 0x1a4c00a817f10fa) (w 0x200c37f863b0c6e 0x147440e84dd0312 0x40c1884015830e 0xac455c81af002a)) (q (w 0x1dcc0c385ab0c12 0x8ec3f483130e5a 0x9d443082ab10c6 0x2104094872c802b) (w 0x219200ac275002a 0xc4c3f4412984be 0x3fc223417f8476 0x25240908b85103a)))) (q (q (q (w 0x86e13c8841030e 0x85a01fc11b007d 0x42c32d884d13fe 0xfc092807301fe) (w 0x4dc4a0821b019e 0x2ae430482f701ca 0x9e44208773030e 0x218400a817f0e5a)) (q (w 0x1bfc40182ab10c6 0x1fa40c18098802b 0x5443287d10476 0x4a44328085046e) (w 0x60c1a187d0802b 0x1ecc10f803f8466 0xfc3d94099802a 0x264603820f002a))) (q (q (w 0xd0c22c87d4807f 0x543d981cf0133 0x4a6124823281cb 0x38c16c893f02e9) (w 0x83e15889a282ff 0x78a10bc0e312d9 0x8ca008c01104c6 0x1f4417f8373041a)) (q (w 0x543d98341069a 0x257c6734085810a 0xea4071810b042e 0x7ec60382d11082) (w 0xfc3d981cf069a 0x1cb4042801501ca 0x5411d87e8802b 0xfe0ad8a50802b)))))) (q (q (q (q (q (w 0x149a00ac01510c9 0x472042c4af05ca 0x5440a787dd0072 0x10c19b82f302a6) (w 0x7aa01cc2a304b2 0x14d430586350cd2 0x15442a58ab10052 0x1fba021c39d1732)) (q (w 0xc419340e58282 0x54617a8526829f 0x53a0a9ccb90f75 0x56e00087330116) (w 0x24ac0728163029d 0x3ce07981a2839f 0x1fc20f1c60d0e69 0xd8c43841eb8212))) (q (q (w 0x78c00080a71972 0x73e0f58015039e 0xc43b080670645 0x25f2033c1cf0eca) (w 0x1c60ef80710b5a 0x78a0e7c1410645 0x73c0f5c0a70002 0x54e0188152841b)) (q (w 0x8340a9834b02c5 0x2c2033c1cf00ce 0x73428341538062 0x56c05341cf87ee) (w 0x7ae0f581d082b7 0x762106c0f702a9 0x2bc0ce8403058a 0x1f5c0be81ab04b6)))) (q (q (q (w 0x83404d833f02aa 0x1240f58067015f 0x74439a80310f76 0x15440558b2482ab) (w 0x7c418181c90402 0xb940a180f70b6e 0x1eec0248067002a 0x7ac0e887350062)) (q (w 0x7440aa834b02aa 0x1cca033c1eb1972 0x60c09a41558116 0x208c2598150826b) (w 0x67c0f1877917ce 0x54643a832700ce 0x19c0a8831510e9 0x21d4033819f010a))) (q (q (w 0x11ec05f8526810b 0x26604c8326817f 0x2160338085062a 0x21d20a8c4a1017d) (w 0xa1c3cf4085810a 0x3fc23d884682fb 0xc340f080e1033b 0xb844bf8853013e)) (q (w 0x60c12487d7011e 0x8cc304880f06aa 0x2143bc801500ce 0x13bc05f408583c6) (w 0x170c0e540bf8942 0x14a40598177048e 0xc6443a40b380ee 0xc340e1819c82ef))))) (q (q (q (q (w 0x214c05984491046 0x203c385814312fe 0x1cd400a81770c12 0x21418987bb05b2) (w 0xdfc1c0824906aa 0xd043eb40b380ce 0x67426b80b2833b 0x21418987bb0306)) (q (w 0x2fd2042c23300ce 0x187a059c18304e2 0x2cc138808b071a 0x2ce03380850daa) (w 0x6ae29483531921 0x4c00d839316d5 0x32441698391069e 0x134417f80dd12da))) (q (q (w 0x187c310804f174e 0x1844306832104e2 0x19c0cc8cb90166 0x14a2059c233010a) (w 0x1fa0e1c5230d22 0x9241c081c30626 0x1fe1198cb90632 0x13d404883430f55)) (q (w 0xc4c11782ff09ca 0x57a0e1c2330306 0x8fa07ec04701fa 0x3f4048816f0686) (w 0x16b425380a50022 0x70c31185230a52 0x66412481930702 0x32e403f82330306)))) (q (q (q (w 0x1834189822f002a 0x1fe04280670166 0x5417f83450121 0x2cc042807f045e) (w 0x188a048c0670306 0x1fc1c080910356 0x19e1198067010a 0x25203fc1530281)) (q (w 0x2fe2042c5c90dde 0x5a048c46b0d8a 0x83200bc0ef01ea 0xc43dd83ef0092) (w 0x303c24540958fe2 0x28bc41184b1072e 0x1eec07b855103b6 0x21c42db82ad0062))) (q (q (w 0x5404a832303b6 0x25639a87f107de 0x1fc401881630f75 0x1de43f880950696) (w 0x16b44ec8624812b 0x2ce5f980a6814b 0x39e07384db1309 0x3d62358003029d)) (q (w 0x53e30f8bdd0c41 0x3d603380f50e39 0x3d2076c0ed01e5 0xa4432940f382c6) (w 0x3d631c85e10c6e 0x4061a481fb0201 0x4040258caf0c49 0x29c38e8bf30692)))))))) (q (q (q (q (q (q (q (w 0x1b540b1809501e6 0x22c5e640f3812a 0xc419386d50203 0x2540728001014e) (w 0x1364002409581e6 0x77c4eb80e314ce 0x187c2208468800b 0x24ac04a40f38c42)) (q (w 0x54e0718070812b 0x58e30f8a450c41 0x8d2099c04b0265 0x10e40d8419386b2) (w 0x7c45b183028357 0x12405780948363 0xc43dd8001014e 0xc2a057c7350fe2))) (q (q (w 0x75411081b50652 0x247a0dac53105b2 0x10220e1cab50a12 0x1b8c11781d181c6) (w 0x1bdc14441d98fb6 0x16c1e8865b0d2a 0x10e405e896707c2 0x98c08e41eb873a)) (q (w 0x1e421382450452 0x73418181b10bfe 0x7ac3ef84bd07ba 0x7ae3f2809b0fb6) (w 0x16bc2da805b0d9d 0xe744b180bd12ce 0x283412e851880b7 0x5b42d785b509a2)))) (q (q (q (w 0xe5c1d880bd0a96 0x8403c80690076 0x5043ed86e30362 0x14c444186090136) (w 0xee3ef80e50f42 0x276431285ad08cd 0x334532837104ba 0x14c4441805b0076)) (q (w 0x1f6c371822f03d6 0x18240e787bf026e 0xee0ec87a101ca 0x7d42e480a50139) (w 0x1344290405b8dc6 0xd541ae805a80d3 0xb8409b803b12fe 0x182411781cf0f7e))) (q (q (w 0xee07281d90f42 0x114412e81b31305 0x19e43ef81210fca 0x293c2c88c49034e) (w 0x136c4ac80dd170a 0x1c74304803b030e 0x19c3ed80af012a 0xf201dc0e5002a)) (q (w 0xec149403d81b6 0xee04a8143015e 0x1104115405b8062 0x55402d832680f3) (w 0xfdc076899a80b7 0x2b1c26c8042813b 0xf42021c39d017a 0x189434a84d11366))))) (q (q (q (q (w 0xf8402185ad0dee 0x10e1ce8439017a 0x19aa052c4630c79 0x2ec52f85510052) (w 0x12a4229810f0462 0x16b40fd822b014a 0x4bc00182f7014e 0xb841ab830d01fe)) (q (w 0x69403c40298c12 0x10c39180290c4a 0x1c7c366809d0e36 0x29c02d80030136) (w 0x2541178067002a 0x2bc5f980af0076 0xb1c09040298382 0xb449780cd002e))) (q (q (w 0x1b142a5854d072e 0x249411586bb08be 0x12c3d186250b5a 0x644053820d176e) (w 0xa401880010092 0xec03380af002a 0xc40808326802f 0xa601d80af02b6)) (q (w 0x11dc2fc851708e9 0x266c066896d0cf2 0x22d40c486cd0e36 0xc00084db0136) (w 0x8aa016c609014e 0xcfc016804b05a2 0x2bc04a80290d76 0xec03380170316)))) (q (q (q (w 0x82a00bc0950286 0x4e419a8339001a 0x8040558090801b 0x3dc18181f10392) (w 0xd7c39a81b90092 0x5400b80950fe2 0x39400480168053 0xb618b87328013)) (q (w 0x2401680010165 0x26014809501ca 0x8c34485c500c9 0x6540ab8277016e) (w 0x10dc1be8c730522 0x6444718439087e 0xd1c15987190db6 0xc23582b90b6e))) (q (q (w 0x5400b8095045e 0x2992011c00900ce 0x249c46281c91126 0x18c429783d8805b) (w 0xc0c0e482410a9a 0xb425e86a301da 0x31cc38d85c905d6 0x238c21c82cb067a)) (q (w 0x438f86cd077a 0xae415985b7014e 0x12e42a5402d845e 0x14c40b0856f1946) (w 0x24d40c9403b8c12 0x10e30488f714ce 0x72418182c9166d 0x652021c0f70086)))))) (q (q (q (q (q (w 0x1c8c37681910d76 0x179c21b803b0086 0xcf461d8c73124a 0x11ac15985b7077a) (w 0x8c15c802d176e 0x5c04a822f00ce 0x8e00a80090052 0x7943f685b70755)) (q (w 0x1c740148017002a 0x1a64091402d8046 0x194c0328a0e8077 0xee01d8b310c96) (w 0xad4021c8830dbe 0x15344b181d303ce 0x1f6c371822f0a62 0x1a6a02dc5b70e3a))) (q (q (w 0x84c2e4830f054e 0x12f40d9841f0826 0x3843ef852f0a6a 0x1f6c47b8a170a9a) (w 0xc0a03cc6090b6e 0x172403e8597039a 0x1f625e8283054e 0x6cc03e869b0075)) (q (w 0x1f6c371822f0fbe 0xee2db82b50c12 0x2ac406984d90de1 0xe7409e80bd158e) (w 0x7240e981e70076 0x1f6c37182b500f2 0x19c00a805b0b6e 0x1c740048017012a)))) (q (q (q (w 0x8c01687a10fda 0x12241e583028013 0x6f40af403b8fba 0xbac1648033006e) (w 0x72418181b105de 0x95c01d83970aa2 0x29c5db80f70c4a 0x1e843f685b70012)) (q (w 0x540148023005a 0x252004c017012a 0xd2c00b40238286 0x25c28d40298012) (w 0x192c35780650a16 0xce0418a4e805b 0xcc13280b70495 0x74c2a584dd056a))) (q (q (w 0x14c42db8187124e 0x1b8c117871d0067 0x18f201bc3db0fb6 0x4843f280ff199e) (w 0xdc06e818719a6 0x2f2c174403b8e3a 0x364299405b8946 0x21f40828b8504ca)) (q (w 0x1e8402d87e509ba 0x61c01d80a7069a 0x16dc1ed86e30e3a 0x5401187f1006e) (w 0x2400b809500ce 0x16dc0d540098052 0xa400487df0046 0x260338015002e))))) (q (q (q (q (w 0xae200bc8e910e1 0x258c021402392ae 0x5840e98bf304fe 0xae42db8927056a) (w 0x8c36d87a30e32 0x6ac01940298a62 0x1e8c38c82b90b6e 0x19c01480230db6)) (q (w 0x255c3984023802a 0x54c1334029802a 0x1eda014c0150052 0x54011802911d2) (w 0xa64ab88708047 0xce34381310ca5 0x5401180290f75 0xa618987788047))) (q (q (w 0x5c00480230daa 0x27a00bc0150daa 0x8944ca40238b72 0xa14005869b0cde) (w 0x153415a80d10a6a 0x1cd416c89e70c9e 0xae42db870b101e 0x540f2801700ce)) (q (w 0x14129400b8daa 0x1c2c407873510e2 0x1b5400a80670016 0x1436a87ba800b) (w 0x1de40048313000b 0x1b54438400b8daa 0x214c34f854c806f 0x8e40ba8213010a)))) (q (q (q (w 0x203c423873511ee 0xac42db81db0e16 0x2c00b86d507b6 0x160028037002a) (w 0x1436a8a471045 0x19c01b800b002a 0x142358252800b 0x1601b800b002a)) (q (w 0x58c310831917e1 0x5e0bb87788017 0x1e12005c0090016 0x188422089ed1612) (w 0x1400a861f03f6 0xc9c00580a9064e 0x7443d5400b802a 0x188463d844113da))) (q (q (w 0x4c20388af174e 0x188422082d30036 0x2f9415c861f174e 0xde0028067002a) (w 0x188422081a50f55 0x184416780368077 0xd543c88248806f 0x1c2c0e882b88087)) (q (w 0x1eec39a8847101e 0xb6c3fa8c5680b7 0x77c4f28a39074a 0x1c2c1b9873500b6) (w 0xdc42387bb101e 0x2403380150016 0x2404c800b800a 0x75404182b8806f))))))) (q (q (q (q (q (q (w 0x1164143405b88ee 0x261402d88d080cb 0x1bcc2988ca316be 0x27a202dc4db0c12) (w 0x10c31b81f50442 0x299401385f9005a 0x2564527859111a2 0x5bc0c38379024e)) (q (w 0x1bcc065805b0e32 0x182426d85311946 0x1e9c22881e8804f 0x256452781210f5e) (w 0x1c640b7818706f2 0x8cc0c1817d0686 0x136c0048015004e 0xf415c402780ce))) (q (q (w 0x1c9c3fc86f5005b 0x19c00a80270f5a 0xf65af8070804f 0x2a842c886e5023d) (w 0x1b6c38c87b702de 0x1bcc065807b007a 0x19c26d8015004e 0x103201ec0370016)) (q (w 0x2ae458985f705ba 0x61c5a3897d05f6 0x1c9c37a8b5f03be 0xdc013803d0f5a) (w 0x9e0058067002a 0xb201bc1df01cd 0x19c00a880f0e16 0x1eec4238735006e)))) (q (q (q (w 0x19c00a800b004e 0x2fcc03280148017 0x24168804b0f56 0x46c44f4027800a) (w 0xb610e89871686 0x59201bc9870029 0x5c16c81df181e 0x1eec43a8009002a)) (q (w 0x227a01ec00b004e 0xf4429810b005e 0x17c01b80d101be 0x203c01685d31046) (w 0x1cd400a8067002e 0x9c3dd800910ea 0x36c01b402d8016 0x2439a8017005a))) (q (q (w 0x5e00580270f76 0x6d42da80d10f8d 0x3c49388e511ce 0x1bda016c2d90c9e) (w 0x18ec200843f0986 0xbe409081030d36 0xbe16c864f03aa 0x6d406883ad0735)) (q (w 0x23944738a67005a 0xe43eb8871005e 0x65c0cd808d0506 0x193c021814b02f2) (w 0x3c407870b08d6 0x94416c87350c22 0x1a40af400f8f76 0xa12016c0cd0232))))) (q (q (q (q (w 0x7540e5869b0b5a 0x10e401688e70392 0x1dc07f80d51046 0x9240a387a5011e) (w 0x203c0a583550306 0x1cd416c864f0c22 0xe0402c402d8f76 0x21c401681970336)) (q (w 0x5c0338015001e 0x2c013877904a2 0x5c1958009000a 0x3c03287ba801f) (w 0x2400a800b004e 0x3e18981628017 0x49c1d28ca10715 0x334c5638a650242))) (q (q (w 0x4ca00bc18701ba 0x259400b806b0626 0x187c2d681a70312 0x61c15c862109a2) (w 0x19c00a82a5001e 0x292007c0050012 0x334c090885101fe 0x20840e080dd030e)) (q (w 0x554397806b12d2 0x22c03381011066 0x3c0028ba70c3e 0x9e03a8008802f) (w 0x1acc0c7843f0351 0x18e40ae880502ea 0x250409b8ba31592 0x182420383850cee)))) (q (q (q (w 0x74009801b05c2 0x53c220806b15e6 0x16b45d38bb7026a 0xb631084d10c3e) (w 0x293c37980f50dc1 0x1acc24384011746 0x2ae41c5804102d2 0x334c26081a70242)) (q (w 0x1ac0a2801f01ba 0xbe0c384d10b5a 0x16942a585cb0301 0x2ae44b28531008a) (w 0xb5c2664037830e 0x164c3398233175e 0x101c1c2842f006e 0x74009801b12ca))) (q (q (w 0xbc23582d104fa 0x5c013802d030e 0x2e9c2d684d1001e 0x19c00a861f0c42) (w 0x22007c009000a 0x5e005800f0052 0x6e005800f0e69 0x208a013c6090259)) (q (w 0x12141cb83b51426 0xfb405a8bbf0dce 0x1824117805d0172 0x9c02780f704e6) (w 0x1c2c407808b10ea 0xa8405c84208053 0x78402988a100a2 0x21c4013804f0052)))))) (q (q (q (q (q (w 0x1c2c09a87d705c2 0x21d4304822f101e 0x2e41f640278116 0x1824117880f00ba) (w 0x1b9408f88708053 0x3745d185911462 0x2ae4407870b09b6 0x2e4090402d830e)) (q (w 0x1f1a017c22f1462 0x153c2a6841105c6 0x17c362824f0392 0x60c62d82eb1336) (w 0xa405c87d7024a 0x33406780eb00ba 0x2ae40168847005e 0x1c2c3048027030e))) (q (q (w 0x6c0458875045e 0x54005800f002e 0x16002800900ce 0x1de2004c42d0a51) (w 0x11045fa400b82c6 0x35c17d400f8c42 0x15c1f1401585be 0x6e2a18004802f)) (q (w 0x80c2b083b904dd 0x9e00283d7098e 0x1a540c786b10351 0xca014c3d10cb6) (w 0x53409280d902f6 0x17c08589a10b3a 0x7245c08444805b 0x141eb8583093e)))) (q (q (q (w 0x71c20a8206805f 0xc0a01bc2130146 0x24a410181b10092 0xc8c00283d7098e) (w 0x334242403981ee 0x16ac4a6839709a2 0x2efc5cf403d9426 0x3dc13983090dce)) (q (w 0x10600283f108d6 0xfcc5cf81fd0099 0xfc413983090dce 0x41c3014043800a) (w 0xf402180f907fe 0x160c3bc88230082 0xf5c104831310e2 0x8f201ec0050f76))) (q (q (w 0x17c4ff85c90b66 0xac41eb882300da 0x68414b4041800a 0x10424f8443015a) (w 0x116a021c00507ae 0xc3a022c4e308be 0x2fc429810b006e 0x3e407886e7154a)) (q (w 0xb8430480450606 0x141eb84590fae 0x158c1e787dc806f 0xdc08383bf01f2) (w 0x208c63c800507ae 0x21c415880430516 0x1eec01e83130ef2 0x1541814037800a))))) (q (q (q (q (w 0x160c0c288230d76 0x124104803910e2 0xc8a01cc0050fe2 0x21d401b8039004e) (w 0x1201bc7350f76 0xebc00240398766 0x10e1018004807b 0x12024c5650009)) (q (w 0xee4002404b8aba 0x1460fe8004809b 0x12029c1f90009 0x1584002405583e6) (w 0x166494800480af 0x1202dc5890009 0x2d74002405d9442 0x19e5ff800480cb))) (q (q (w 0x12034c8bf0009 0x224002406b831a 0x1c6338800480db 0x1203cc53d0009) (w 0x1634002407b8cca 0x20e2c0800480fb 0x12042c1490009 0x127c00240898b06)) (q (w 0x25630c80048123 0x1204bc58f0009 0x175400240998d52 0x2761eb80048137) (w 0x12051c48f0009 0x131c00240a982e6 0x2ce32e8004815f 0x1205ac42b0009)))) (q (q (q (w 0x71400240b7840a 0x2ee2ab80048173 0x1205ec6fd0009 0x1b0c00240bf8b9e) (w 0x3462188004819f 0x12056c0ad0009 0xcb400240d3821a 0x35e21a800481ab)) (q (w 0x1206cc5f10009 0x44c00240df83ee 0x396238800481c3 0x12073c4230009) (w 0x82400240eb8712 0x3c60b5800481db 0x12050c0a10009 0x7fc00240f58612))) (q (q (w 0x316062800481ef 0x1207cc1ef0009 0x110c00241018536 0x41600d82788207) (w 0x12083c01b0485 0x6c03940058342 0x1ce07c838e8037 0x1b403e804d04c1)) (q (w 0x22c01384930116 0xdc0588079013a 0x234114824c804f 0x5640cb819b00de) (w 0x27402c843b0276 0x35c057806704a2 0x40402b403781de 0x19c02b404d8146))))))))) (q (q (q (q (q (q (q (w 0x6dc21d839080df 0x2fc048848900a2 0x2ac07b809d0072 0xc8203ec0c501be) (w 0x40406b408d81ee 0x89c1c740c581ca 0x16406b8037083e 0x54419083d5015e)) (q (w 0xde044809d05ca 0x133c0cc80c9027d 0x11427183c70466 0x2bc02c806f08be) (w 0x22c03f4045813a 0x33406d807c80df 0x1f604481c911ce 0x41c1588a3f005d))) (q (q (w 0x2fc2d6807d10e2 0x12da017c73507b6 0x42c15b89a10896 0x17c50782150052) (w 0x3143bc81dd13fe 0x9c16c88710872 0x2bc04e804c80fb 0x1f5c179800c809b)) (q (w 0x1543738341069a 0x1de40578059009a 0x1f443884390082 0x9c04e802f1046) (w 0x114190400d8e6a 0xc43f882f7006e 0x1f5a017c2f7011a 0xbc1a0803788b2)))) (q (q (q (w 0x9c01887f1001a 0x6ec15780c2801b 0x117c49780cf006a 0x22405f803900ba) (w 0x33c177806a804f 0x40c02180ab036e 0x2440448027015a 0x2af40394027813a)) (q (w 0x10c038806708be 0xbe04e80af00b2 0xb442d681ab17d9 0x7b4013861f174e) (w 0xc621c804c804f 0x11ac05e8267004d 0x15ac00680279972 0x34013880e801b))) (q (q (w 0x9e5858672801b 0x167c20f80690445 0xc6430a826d036e 0xd60068079013a) (w 0x9b405c80f90b3d 0xd403f802f0c2a 0x3604e800d00f2 0x2a92017c09d0b3d)) (q (w 0x8a4054403580a2 0xf4c0db80968073 0x72a020c09d0122 0x3dc12880e7083a) (w 0x10c0514045801a 0x1560068846809b 0x16611783db020d 0xa142f38699057d))))) (q (q (q (q (w 0x1cd421c80e3053a 0x50c1178373020e 0x1c02c80450b5a 0x9ac51c405d8f76) (w 0x1a1a033c73505b2 0xc2c18781670682 0x177c2e480a90426 0x1a616c8285056a)) (q (w 0x50c083843900ce 0x18241b987bb000e 0xe2003c05d045e 0x1c02a4039882a) (w 0x283c10a8028800f 0xa621c805f13fe 0xd400e803d0091 0x84c4ca80ff014a))) (q (q (w 0x244042808301be 0xf60bf8734806b 0x34423803510a6 0xd6407870b0ef2) (w 0x19242e482c300c5 0x84c0748633088a 0x239c51c8295035e 0x75c158844d002a)) (q (w 0xf6c0488871006a 0x211c3dd82d9013a 0x1de4407870b001a 0x21c40148734806b) (w 0x211c407870b007a 0x16c45ef403d801a 0xd401e88228093 0x1e00387bb0ef2)))) (q (q (q (w 0xd631084410f55 0x26401a81050e31 0xd600687ad015e 0x10401ec5c90141) (w 0x176048809d0bae 0xac3728a8f00ad 0x26cc4b681c3072e 0x274048805d0f5e)) (q (w 0x343d686090f46 0xfc3d340638ec2 0xac4065818900c6 0x1edc05e80350ec2) (w 0x343d6803b09b6 0x11640074035800e 0xba007c0bd069a 0x18842208391003a))) (q (q (w 0xd3400ec0b50122 0x1c00780348077 0x13a007c313000f 0x114423c4035801a) (w 0x1407a80cd0c06 0x2740768057072e 0x24c02b40058122 0x24404e804b007f)) (q (w 0x26a408587348097 0x6dc04283c910a6 0xd4002804b00a6 0x16304809d0122) (w 0xac5c983ed0065 0x42c1468a0f042a 0xa402f8a131342 0x203c3bc88230e6a)))))) (q (q (q (q (q (w 0xdcc006801f0e16 0x1c00280350c12 0xac44d34005801e 0x74220876b17da) (w 0x61c669847e801f 0x1d425f822d0936 0xe540cc80ad022a 0x2af426480f90466)) (q (w 0x16b4268800f028a 0x13c30f8621174e 0x1405e8313003e 0x16006809d000e) (w 0x1400680030fe1 0x1b2c1aa828e800f 0x1efc109822711c2 0x29c0d98341012a))) (q (q (w 0x2dc075871d001a 0xc3d08609013a 0x9a4034400f801a 0x1f7c12a843900b6) (w 0x182407580af001e 0x3400187a10dc6 0x36464a809a801f 0x16c41fc401d81e2)) (q (w 0x18ec088820f02e2 0x540d7821901d2 0x75c140844d11ce 0x1743f2817f003a) (w 0x1f6c05383db0122 0x1d9400682550dc6 0x8640748048803b 0x239c00a81af0bce)))) (q (q (q (w 0x75c140844d08fa 0x743ef843901e6 0x29c007876504aa 0xc3d086e30fb6) (w 0xd3405e400f801a 0x1e84003800f002b 0xe00680050006 0x14003c00d07dd)) (q (w 0x1b2c1138094801f 0x3405380ad0366 0x1f843ef871d157a 0x1144560401d813a) (w 0x1c6c1758c2d0606 0xc400e8001067a 0x2c2c07580a70c12 0x2bc02b8397009a))) (q (q (w 0x3404e82550086 0x14001800f0646 0x104029803e8003 0xe048809d010a) (w 0x1892002c00110e9 0x3e002800117e2 0x19400ec4410c41 0x3e0008005001e)) (q (w 0x140008327002a 0x1ccc01287ee802b 0x54000800d0626 0x2b40408820804b) (w 0x2af407c86d30042 0x1ccc03284c901ba 0x27405e861f0c42 0x1ddc00688451016))))) (q (q (q (q (w 0x1400a800f004a 0x6b407e40018002 0x1dc08e80110bfa 0x1140cc824900a2) (w 0x3412880f70296 0x422c803900c2 0x140ce87ba800b 0x16003845900b2)) (q (w 0xc82003c39f002d 0x67c2934005800a 0xd0c01b87f0801f 0x163dd80050692) (w 0xbc1c78abd0721 0x2740768057015a 0x4605d80510122 0xfd40d680470251))) (q (q (w 0x27400882ed01c2 0x9ca00ac091033e 0x2b4008801901f6 0xc4c1f74011801a) (w 0xe7c00d4017801a 0x123414683e70cb6 0x10cc25d805f07ca 0x54294800f1046)) (q (w 0x1c2c17b819f05ea 0x78c4a08137101e 0x1f5c0068847003e 0x5c3bc860908b2) (w 0x26ea007c001000a 0x196c003809f0dca 0x252402f802d02f2 0x3740958aa11046)))) (q (q (q (w 0x4dc4a0800f0022 0x11640f187d705c2 0x203c385884706e6 0x5c3bc8609001a) (w 0x341f78001000a 0xc5d481b6800f 0x182404e80910096 0x842001c00d108e)) (q (w 0xf941c183c9084a 0x1b94047843d0492 0x84c22c87d7026e 0x208c02f828d047a) (w 0x203c04e819f0006 0x211c30485b90562 0x3400f80170ef2 0x2040018822801f))) (q (q (w 0x203c2dc800f01ba 0x1de4006801f108e 0x1c1f78735002e 0xe000800d000a) (w 0x26422c827114d5 0x2c2c2874005815e 0xb8401181e2800f 0xaa43d187610f3e)) (q (w 0xd5400280bd0c12 0x161198249011e 0x116400281bf0179 0x1e82002c0010006) (w 0x2f4084834d0696 0x160008003000a 0x1c22c834515e5 0x3e05e810904e2))))))) (q (q (q (q (w 0xbac31084e5004d 0x27417681168023 0x2af406840158086 0x225466e8008802f) (w 0x2b400984e50466 0x81c00a8017071e 0x1c458580390022 0x2740758043009a)) (q (w 0x40018005001e 0x187401e80c0800b 0x1c3b287e109ca 0x2f41a58108800f) (w 0xaa40078005000e 0x21d4001c0010006 0x60008003178a 0xbec1cb81c900d9))) (q (q (w 0x1cd442980e311aa 0x162c05882d900aa 0x27fc00540038002 0xf2443887351046) (w 0x3400183190166 0x352002c00100fe 0x3403f80050632 0xc5400040058002)) (q (w 0x16006800507de 0x1cd441189ff0ef1 0x1ec1e480c710e2 0x403c83190166) (w 0x418a8003001a 0x1fc00680d28007 0xd2c03740078002 0x400280030282)))) (q (q (q (w 0x2f418c803a8007 0x400183150162 0x2cc00e8390800b 0x26400680050632) (w 0xd34001800100f2 0xc18a80bd0162 0x132431040058002 0x50403f829f01f2)) (q (w 0x403c80050132 0x2bec00e40098006 0x240d180ad074e 0x21c04c829f157a) (w 0x50403f80a7000e 0x403c8003000a 0xe0809d001a 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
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
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h44 h52 h58 h62 h63 h64 h76 h92 h111 h117 h120 h122 h123 h125 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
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
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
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
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4090,(R u1 Z5 1),(R u1 Z5 1)⟩,Z904,(R u101 Z1890 101),(R u121 Z2944 121)⟩,⟨(R u71 Z319 71),(R Z1128 u94 94),Z2152,Z3604⟩,⟨Z494,(R u92 Z1328 92),Z2375,Z3928⟩,⟨Z768,(R u92 Z1638 92),(R Z2642 u123 123),Z4002⟩⟩,⟨⟨⟨Z35,Z4111,Z35,Z35⟩,(R u27 Z932 27),(R u101 Z1940 101),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨(R u71 Z361 71),Z1182,Z2250,Z3670⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u92 (R (R Z1444 u76 76) u91 91) 92),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3947 u76 76)⟩,⟨Z804,Z1728,(R u37 Z2706 37),Z4019⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4134,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u92 Z998 92),Z2033,Z3324⟩,⟨(R u65 Z418 65),Z1205,Z2276,Z3824⟩,⟨(R Z647 u69 69),(R u30 Z1505 30),(R u121 Z2529 121),Z3965⟩,⟨(R u65 Z853 65),Z1760,Z2799,Z4051⟩⟩,⟨⟨⟨Z162,(R Z4154 u120 120),Z162,Z162⟩,(R (R Z1073 u69 69) u117 117),(R u121 Z2100 121),Z3425⟩,⟨Z455,(R u57 (R u27 Z1248 27) 57),(R Z2353 u62 62),Z3908⟩,⟨(R u7 Z710 7),(R Z1577 u63 63),(R Z2591 u122 122),Z3981⟩,⟨Z880,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4096 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,Z908,(R u37 Z1906 37),(R u57 (R u27 Z3003 27) 57)⟩,⟨(R u71 Z328 71),(R u7 Z1139 7),(R Z2168 u122 122),Z3613⟩,⟨Z500,(R (R (R u27 Z1362 27) u28 28) u155 155),Z2389,Z3934⟩,⟨Z773,(R u37 (R u1 Z1672 1) 37),Z2675,Z4006⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4115,(R u1 Z43 1),(R u1 Z43 1)⟩,Z950,(R u37 (R u7 Z1973 7) 37),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨(R u71 Z366 71),Z1189,Z2255,Z3696⟩,⟨Z599,(R u30 Z1449 30),(R (R Z2485 u111 111) u128 128),(R Z3952 u76 76)⟩,⟨(R Z810 u76 76),Z1735,(R u37 Z2716 37),Z4023⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4139 u63 63),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u92 Z1011 92),Z2055,Z3351⟩,⟨(R u65 Z430 65),Z1213,(R u101 Z2307 101),Z3868⟩,⟨(R u30 Z668 30),(R u30 Z1512 30),Z2560,Z3969⟩,⟨Z864,Z1765,Z2806,Z4055⟩⟩,⟨⟨⟨Z183,Z4159,Z183,Z183⟩,(R u30 Z1091 30),Z2112,Z3488⟩,⟨Z460,(R u57 Z1254 57),Z2361,Z3913⟩,⟨(R u7 Z723 7),Z1588,Z2607,Z3988⟩,⟨Z884,Z1846,(R u57 Z2920 57),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4100 u62 62),(R u65 Z22 65),(R u65 Z22 65)⟩,Z914,(R u37 Z1911 37),Z3052⟩,⟨(R u7 Z335 7),(R u7 Z1149 7),(R (R Z2193 u44 44) u171 171),Z3641⟩,⟨(R u27 Z512 27),(R (R (R u27 Z1366 27) u28 28) u155 155),Z2437,(R Z3938 u63 63)⟩,⟨Z777,(R u101 (R u65 Z1698 65) 101),Z2682,Z4010⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4125 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,Z971,(R u101 (R u71 Z2000 71) 101),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨(R u71 Z370 71),Z1195,Z2263,Z3753⟩,⟨(R Z623 u5 5),Z1490,(R u57 Z2490 57),(R (R Z3956 u76 76) u120 120)⟩,⟨(R u1 Z823 1),Z1751,Z2757,Z4027⟩⟩,⟨⟨⟨Z153,Z4144,Z153,Z153⟩,Z1032,Z2064,Z3382⟩,⟨Z443,Z1225,Z2329,Z3897⟩,⟨Z680,(R (R u30 Z1525 30) u62 62),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3973⟩,⟨Z869,Z1791,(R Z2832 u63 63),Z4059⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z4163 u62 62) u120 120),(R Z191 u76 76),(R Z191 u76 76)⟩,Z1106,Z2126,Z3506⟩,⟨Z476,(R u121 Z1279 121),Z2367,Z3919⟩,⟨(R u71 Z739 71),(R Z1600 u91 91),(R (R Z2618 u52 52) u179 179),Z3992⟩,⟨Z892,Z1866,(R u57 Z2924 57),(R Z4077 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4106,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u27 Z922 27),(R u101 Z1936 101),(R u57 Z3124 57)⟩,⟨(R u7 Z342 7),(R u71 Z1171 71),(R (R Z2219 u111 111) u123 123),Z3661⟩,⟨Z547,(R u92 Z1438 92),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3942 u76 76)⟩,⟨Z788,Z1723,Z2689,Z4014⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4130 u63 63),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),Z2028,Z3320⟩,⟨(R u1 Z395 1),Z1200,(R Z2272 u76 76),Z3769⟩,⟨Z631,(R (R Z1498 u94 94) u125 125),(R u57 Z2503 57),Z3960⟩,⟨(R u65 Z843 65),Z1755,Z2769,Z4031⟩⟩,⟨⟨⟨Z158,(R Z4149 u120 120),Z158,Z158⟩,Z1051,(R u57 Z2076 57),Z3388⟩,⟨Z451,(R u57 (R u27 Z1239 27) 57),Z2340,Z3902⟩,⟨(R Z701 u94 94),(R u27 Z1558 27),Z2586,Z3977⟩,⟨Z876,Z1817,Z2863,(R Z4064 u63 63)⟩⟩,⟨⟨⟨Z290,(R (R Z4167 u62 62) u63 63),Z290,Z290⟩,(R Z1123 u94 94),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3598⟩,⟨Z486,(R u30 Z1305 30),Z2371,Z3924⟩,⟨Z758,Z1614,Z2632,(R Z3997 u62 62)⟩,⟨Z899,Z1870,(R u57 Z2928 57),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4091,(R u1 Z6 1),(R u1 Z6 1)⟩,Z905,(R u101 Z1891 101),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u71 Z320 71),Z1129,(R Z2164 u122 122),Z3608⟩,⟨(R u27 Z496 27),(R (R Z1339 u94 94) u122 122),Z2377,Z3930⟩,⟨Z769,(R (R Z1656 u94 94) u128 128),(R Z2644 u123 123),Z4003⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4112 u62 62),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u27 Z935 27),Z1957,(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨(R u71 Z362 71),Z1183,Z2251,Z3689⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u92 (R (R Z1445 u76 76) u91 91) 92),(R (R Z2482 u111 111) u128 128),(R Z3948 u76 76)⟩,⟨(R Z805 u76 76),Z1729,(R u37 Z2708 37),Z4020⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4136 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z999,Z2034,Z3325⟩,⟨(R u65 Z421 65),Z1206,(R u37 Z2278 37),Z3825⟩,⟨(R Z651 u69 69),(R u30 Z1506 30),Z2541,Z3966⟩,⟨(R u65 Z854 65),Z1761,(R (R Z2800 u117 117) u120 120),Z4052⟩⟩,⟨⟨⟨Z163,Z4155,Z163,Z163⟩,(R (R Z1075 u69 69) u117 117),(R u121 Z2102 121),Z3443⟩,⟨Z456,(R u57 (R u27 Z1250 27) 57),Z2356,Z3909⟩,⟨(R u7 Z713 7),Z1581,(R Z2592 u122 122),Z3983⟩,⟨Z881,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R Z2882 u52 52) u184 184),Z4070⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4097,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z909,(R u37 Z1907 37),(R u57 Z3013 57)⟩,⟨(R u71 Z331 71),(R u7 Z1143 7),(R Z2169 u122 122),Z3632⟩,⟨(R u27 Z503 27),(R (R (R u27 Z1363 27) u28 28) u155 155),(R Z2406 u63 63),(R Z3935 u62 62)⟩,⟨Z774,(R u37 (R u1 Z1677 1) 37),Z2676,Z4007⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4118,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z964 u91 91),(R u37 (R u7 Z1974 7) 37),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R u71 Z367 71),Z1191,Z2257,Z3746⟩,⟨Z605,(R u30 Z1450 30),(R (R Z2486 u111 111) u128 128),(R Z3953 u76 76)⟩,⟨Z811,Z1737,(R Z2722 u181 181),Z4024⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4140,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u92 Z1014 92),(R Z2058 u120 120),Z3352⟩,⟨Z436,Z1219,(R u101 Z2311 101),Z3870⟩,⟨(R u30 Z671 30),(R u30 Z1514 30),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3970⟩,⟨Z865,Z1773,Z2807,Z4056⟩⟩,⟨⟨⟨Z186,(R Z4160 u62 62),Z186,Z186⟩,(R u30 Z1094 30),Z2117,Z3495⟩,⟨Z465,(R u121 Z1268 121),Z2362,Z3914⟩,⟨(R u7 Z725 7),Z1589,Z2613,Z3989⟩,⟨Z885,Z1848,(R u57 Z2921 57),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4101 u63 63),(R u65 Z23 65),(R u65 Z23 65)⟩,Z917,(R u101 Z1932 101),(R u92 Z3098 92)⟩,⟨(R u7 Z339 7),(R u71 Z1161 71),(R (R Z2194 u44 44) u171 171),Z3644⟩,⟨Z515,(R u92 Z1431 92),Z2439,(R Z3939 u76 76)⟩,⟨Z778,(R u101 (R u65 Z1703 65) 101),Z2683,Z4011⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4127,(R u65 Z68 65),(R u65 Z68 65)⟩,Z973,Z2011,Z3317⟩,⟨Z386,Z1197,Z2266,Z3754⟩,⟨(R Z625 u5 5),(R (R Z1495 u94 94) u125 125),(R u57 Z2493 57),(R Z3957 u76 76)⟩,⟨(R u1 Z827 1),Z1752,Z2760,Z4028⟩⟩,⟨⟨⟨Z155,(R Z4145 u62 62),Z155,Z155⟩,Z1041,(R u57 Z2067 57),Z3384⟩,⟨Z444,(R Z1231 u120 120),Z2330,Z3898⟩,⟨Z682,(R (R u30 Z1526 30) u62 62),Z2568,Z3974⟩,⟨Z871,Z1799,Z2850,(R Z4061 u120 120)⟩⟩,⟨⟨⟨Z247,(R (R Z4164 u63 63) u120 120),Z247,Z247⟩,Z1109,Z2135,Z3524⟩,⟨Z483,(R u121 Z1280 121),Z2368,Z3920⟩,⟨(R u71 Z742 71),Z1606,(R (R Z2619 u52 52) u179 179),Z3993⟩,⟨Z894,Z1867,(R u57 Z2925 57),(R Z4078 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4107,(R u65 Z32 65),(R u65 Z32 65)⟩,Z924,(R u101 Z1937 101),(R (R Z3129 u62 62) u63 63)⟩,⟨(R u7 Z343 7),(R u71 Z1172 71),(R Z2220 u123 123),Z3663⟩,⟨Z548,(R u92 (R (R Z1441 u76 76) u91 91) 92),(R (R Z2457 u44 44) u176 176),(R Z3944 u76 76)⟩,⟨Z798,Z1724,Z2693,(R Z4015 u62 62)⟩⟩,⟨⟨⟨Z87,(R Z4131 u63 63),Z87,Z87⟩,(R (R (R Z994 u28 28) u52 52) u148 148),Z2029,Z3321⟩,⟨(R u1 Z396 1),Z1201,(R Z2273 u76 76),Z3818⟩,⟨Z632,(R u30 Z1501 30),Z2511,Z3961⟩,⟨(R u65 Z845 65),Z1756,Z2796,(R Z4032 u62 62)⟩⟩,⟨⟨⟨Z159,Z4150,Z159,Z159⟩,Z1054,(R u57 Z2080 57),Z3390⟩,⟨Z452,(R u57 Z1242 57),Z2342,Z3903⟩,⟨(R Z702 u94 94),(R u27 Z1559 27),(R Z2588 u122 122),(R Z3978 u62 62)⟩,⟨Z877,Z1818,Z2869,Z4065⟩⟩,⟨⟨Z293,(R Z1124 u94 94),(R (R Z2142 u58 58) u170 170),Z3601⟩,⟨(R Z488 u76 76),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2372,Z3925⟩,⟨Z759,(R u30 Z1620 30),Z2633,(R Z3998 u63 63)⟩,⟨Z901,(R u37 Z1876 37),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4092,(R u1 Z10 1),(R u1 Z10 1)⟩,Z906,(R u101 Z1898 101),(R u57 Z3001 57)⟩,⟨(R u71 Z321 71),(R u7 Z1135 7),(R Z2166 u122 122),Z3609⟩,⟨Z497,(R u27 Z1353 27),Z2383,(R Z3931 u120 120)⟩,⟨Z770,Z1659,(R Z2645 u123 123),Z4004⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4113 u63 63),(R u1 Z38 1),(R u1 Z38 1)⟩,Z940,(R u37 (R u7 Z1962 7) 37),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨(R u71 Z364 71),Z1184,Z2252,Z3690⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u92 (R Z1446 u76 76) 92),(R Z2483 u111 111),(R Z3949 u76 76)⟩,⟨(R Z807 u76 76),Z1732,(R u37 Z2712 37),Z4021⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4137,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u92 Z1001 92),Z2048,Z3327⟩,⟨(R u65 Z422 65),Z1209,(R u37 Z2290 37),Z3854⟩,⟨Z652,(R u30 Z1508 30),Z2547,Z3967⟩,⟨(R u65 Z856 65),Z1762,(R (R Z2802 u117 117) u120 120),Z4053⟩⟩,⟨⟨⟨Z164,(R Z4156 u62 62),Z164,Z164⟩,Z1076,(R u121 Z2106 121),Z3446⟩,⟨Z458,(R u57 (R u27 Z1251 27) 57),Z2358,Z3910⟩,⟨(R u7 Z714 7),Z1582,(R Z2593 u122 122),Z3984⟩,⟨Z882,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4098,(R u65 Z19 65),(R u65 Z19 65)⟩,Z910,(R u37 Z1908 37),(R u57 (R u27 Z3014 27) 57)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u7 Z1146 7),Z2170,Z3633⟩,⟨(R u27 Z505 27),(R (R (R u27 Z1364 27) u28 28) u155 155),(R Z2408 u63 63),(R Z3936 u62 62)⟩,⟨Z775,(R u37 (R u1 Z1678 1) 37),Z2677,Z4008⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4120,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z969 u91 91),(R u101 (R u71 Z1988 71) 101),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨(R u71 Z368 71),Z1193,Z2260,Z3750⟩,⟨Z609,(R Z1473 u157 157),(R Z2487 u128 128),(R Z3954 u76 76)⟩,⟨(R u1 Z814 1),Z1749,Z2753,Z4025⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4141,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1019,(R Z2060 u120 120),Z3353⟩,⟨Z440,Z1220,(R u101 Z2320 101),(R Z3895 u76 76)⟩,⟨(R Z674 u142 142),(R u30 Z1517 30),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3971⟩,⟨Z866,Z1787,Z2810,Z4057⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4161 u63 63),(R Z188 u76 76),(R Z188 u76 76)⟩,Z1103,Z2122,Z3500⟩,⟨Z472,(R u121 Z1270 121),Z2365,Z3915⟩,⟨(R u71 Z733 71),Z1594,(R (R Z2615 u52 52) u179 179),Z3990⟩,⟨Z889,Z1852,(R u57 Z2922 57),(R Z4075 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4102 u63 63),(R u65 Z25 65),(R u65 Z25 65)⟩,Z918,(R u101 Z1933 101),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨(R u7 Z340 7),(R u71 Z1163 71),(R (R Z2195 u44 44) u171 171),Z3645⟩,⟨(R (R Z540 u76 76) u91 91),(R u92 Z1433 92),Z2444,(R Z3940 u76 76)⟩,⟨Z782,(R u101 (R u65 Z1704 65) 101),Z2687,Z4012⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4128 u62 62),(R u65 Z69 65),(R u65 Z69 65)⟩,Z976,Z2023,Z3318⟩,⟨Z387,Z1198,Z2270,Z3756⟩,⟨Z628,(R (R Z1496 u94 94) u125 125),(R u57 Z2497 57),(R (R Z3958 u62 62) u76 76)⟩,⟨(R Z833 u145 145),Z1753,Z2765,Z4029⟩⟩,⟨⟨⟨Z156,(R Z4146 u63 63),Z156,Z156⟩,(R Z1044 u5 5),(R u57 Z2070 57),Z3385⟩,⟨Z447,(R Z1233 u120 120),Z2333,Z3900⟩,⟨Z683,Z1553,Z2573,Z3975⟩,⟨Z873,Z1813,(R (R Z2855 u117 117) u120 120),Z4062⟩⟩,⟨⟨⟨Z285,(R Z4165 u62 62),Z285,Z285⟩,Z1112,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3545⟩,⟨Z484,(R Z1282 u91 91),Z2369,Z3921⟩,⟨(R u71 Z745 71),(R u30 Z1608 30),Z2621,(R Z3995 u120 120)⟩,⟨Z895,Z1868,(R u57 Z2926 57),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4108,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u27 Z926 27),(R u101 Z1938 101),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R u7 Z344 7),(R u71 Z1174 71),(R (R Z2221 u111 111) u123 123),Z3665⟩,⟨Z551,(R u92 (R Z1442 u91 91) 92),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3945 u76 76)⟩,⟨Z799,Z1726,(R Z2696 u120 120),(R Z4016 u63 63)⟩⟩,⟨⟨⟨Z88,Z4132,Z88,Z88⟩,(R (R (R Z995 u28 28) u52 52) u148 148),Z2030,Z3322⟩,⟨(R Z410 u137 137),Z1202,(R Z2274 u76 76),Z3821⟩,⟨Z635,(R u30 Z1502 30),(R u121 Z2516 121),Z3962⟩,⟨(R u65 Z847 65),Z1757,Z2797,(R Z4033 u63 63)⟩⟩,⟨⟨⟨Z160,(R Z4151 u62 62),Z160,Z160⟩,Z1060,(R u121 Z2093 121),Z3417⟩,⟨Z453,(R u57 Z1244 57),Z2344,Z3904⟩,⟨(R Z703 u94 94),(R u27 Z1564 27),(R Z2589 u122 122),(R Z3979 u63 63)⟩,⟨Z878,Z1819,Z2875,Z4066⟩⟩,⟨⟨(R Z296 u69 69),(R Z1126 u94 94),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3602⟩,⟨(R Z490 u76 76),(R u92 Z1316 92),Z2373,Z3926⟩,⟨Z764,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2639,Z3999⟩,⟨Z902,(R u37 Z1885 37),(R u121 Z2942 121),Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4095 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,Z907,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R u57 Z3002 57)⟩,⟨(R u71 Z327 71),(R u7 Z1137 7),(R Z2167 u122 122),Z3610⟩,⟨(R u27 Z499 27),(R u27 Z1358 27),Z2386,(R Z3932 u120 120)⟩,⟨Z771,(R u37 (R u1 Z1666 1) 37),(R Z2646 u123 123),Z4005⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4114,(R u1 Z39 1),(R u1 Z39 1)⟩,Z947,(R u37 (R u7 Z1971 7) 37),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨(R u71 Z365 71),Z1186,Z2254,Z3691⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1447,(R (R Z2484 u111 111) u128 128),(R Z3951 u76 76)⟩,⟨(R Z809 u76 76),Z1734,(R u37 Z2714 37),Z4022⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4138 u62 62),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u92 Z1010 92),Z2052,Z3328⟩,⟨(R u65 Z424 65),Z1210,(R Z2299 u173 173),Z3866⟩,⟨Z656,(R u30 Z1511 30),Z2551,Z3968⟩,⟨Z859,Z1763,(R (R Z2803 u117 117) u120 120),Z4054⟩⟩,⟨⟨⟨Z179,(R Z4157 u63 63),Z179,Z179⟩,(R u30 Z1087 30),(R u121 Z2109 121),Z3469⟩,⟨Z459,(R u57 Z1253 57),Z2359,Z3912⟩,⟨(R u7 Z722 7),Z1583,Z2594,Z3986⟩,⟨Z883,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4099 u62 62),(R u65 Z21 65),(R u65 Z21 65)⟩,Z913,(R u37 Z1910 37),(R u57 (R u27 Z3015 27) 57)⟩,⟨Z334,(R u7 Z1148 7),(R (R Z2191 u44 44) u171 171),Z3635⟩,⟨(R u27 Z509 27),(R (R (R u27 Z1365 27) u28 28) u155 155),Z2435,(R Z3937 u63 63)⟩,⟨Z776,(R u101 (R u65 Z1692 65) 101),Z2681,Z4009⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4124 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,Z970,(R u101 (R u71 Z1997 71) 101),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨(R u71 Z369 71),Z1194,Z2261,Z3752⟩,⟨(R Z621 u5 5),Z1487,Z2488,(R Z3955 u76 76)⟩,⟨(R u1 Z821 1),Z1750,Z2754,Z4026⟩⟩,⟨⟨⟨Z141,(R Z4143 u120 120),Z141,Z141⟩,Z1023,(R Z2061 u120 120),Z3359⟩,⟨Z441,Z1222,(R (R Z2325 u111 111) u125 125),(R Z3896 u76 76)⟩,⟨Z679,(R (R u30 Z1524 30) u62 62),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3972⟩,⟨Z868,Z1788,Z2813,Z4058⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4162 u120 120),(R Z189 u76 76),(R Z189 u76 76)⟩,Z1105,Z2124,Z3505⟩,⟨Z473,(R u121 Z1271 121),Z2366,Z3916⟩,⟨(R u71 Z736 71),Z1595,(R (R Z2616 u52 52) u179 179),Z3991⟩,⟨Z891,Z1865,(R u57 Z2923 57),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4105,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z919 27),(R u101 Z1934 101),(R u57 Z3123 57)⟩,⟨(R u7 Z341 7),(R u71 Z1169 71),(R (R Z2217 u111 111) u123 123),Z3651⟩,⟨(R (R Z544 u76 76) u91 91),(R u92 Z1435 92),Z2450,(R Z3941 u76 76)⟩,⟨Z787,Z1712,Z2688,(R Z4013 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4129 u62 62),(R u65 Z70 65),(R u65 Z70 65)⟩,Z982,Z2025,Z3319⟩,⟨(R u1 Z389 1),Z1199,(R Z2271 u76 76),Z3757⟩,⟨Z629,(R (R Z1497 u94 94) u125 125),(R u57 Z2499 57),(R (R Z3959 u63 63) u76 76)⟩,⟨(R u65 Z840 65),Z1754,Z2766,(R Z4030 u120 120)⟩⟩,⟨⟨⟨Z157,Z4147,Z157,Z157⟩,(R Z1046 u5 5),(R u57 Z2074 57),Z3386⟩,⟨Z450,Z1235,Z2336,Z3901⟩,⟨(R Z699 u94 94),(R u27 Z1554 27),Z2579,(R Z3976 u120 120)⟩,⟨Z875,Z1814,(R (R Z2856 u117 117) u120 120),(R Z4063 u62 62)⟩⟩,⟨⟨⟨Z287,(R Z4166 u63 63),Z287,Z287⟩,Z1115,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3550⟩,⟨Z485,Z1288,Z2370,Z3922⟩,⟨(R u71 Z748 71),(R u30 Z1609 30),Z2626,Z3996⟩,⟨Z897,Z1869,(R u57 Z2927 57),Z4083⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4110 u120 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u27 Z928 27),(R u101 Z1939 101),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨(R Z360 u136 136),(R u71 Z1175 71),(R (R Z2222 u111 111) u123 123),Z3666⟩,⟨Z557,(R u92 (R (R Z1443 u76 76) u91 91) 92),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3946 u76 76)⟩,⟨Z800,Z1727,(R Z2698 u120 120),Z4018⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4133,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),Z2031,Z3323⟩,⟨(R u65 Z415 65),Z1203,(R Z2275 u76 76),Z3823⟩,⟨(R Z646 u69 69),(R u30 Z1503 30),(R u121 Z2523 121),Z3964⟩,⟨(R u65 Z851 65),Z1758,Z2798,Z4050⟩⟩,⟨⟨⟨Z161,(R Z4152 u63 63),Z161,Z161⟩,(R (R Z1072 u69 69) u117 117),(R u121 Z2096 121),Z3424⟩,⟨Z454,(R u57 Z1245 57),Z2347,Z3907⟩,⟨(R Z704 u94 94),(R u27 Z1565 27),Z2590,Z3980⟩,⟨Z879,Z1831,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4067⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1127 u94 94),Z2145,Z3603⟩,⟨Z493,(R u92 Z1317 92),Z2374,Z3927⟩,⟨Z765,(R u92 Z1637 92),(R Z2641 u123 123),Z4001⟩,⟨Z903,(R u37 (R Z1888 u5 5) 37),(R u121 Z2943 121),Z4089⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
