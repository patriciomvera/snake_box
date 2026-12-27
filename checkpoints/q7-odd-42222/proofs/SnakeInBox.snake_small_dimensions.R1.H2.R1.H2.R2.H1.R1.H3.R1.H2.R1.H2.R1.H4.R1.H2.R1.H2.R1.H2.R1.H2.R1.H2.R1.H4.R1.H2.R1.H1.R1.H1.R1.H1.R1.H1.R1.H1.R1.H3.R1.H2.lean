import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2292840 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260715) (lf 57349) (lf 57349)) (node (lf 3422871587) (lf 16913186940) (lf 3422871587) (lf 3422871587)) (lf 532528) (lf 53332690051105)) (node (node (lf 1187975) (lf 1597447) (lf 1187975) (lf 1187975)) (lf 129205167038635) (lf 745539) (lf 62129722712109)) (node (node (lf 30238247673875) (lf 109962437656616) (lf 30238247673875) (lf 30238247673875)) (lf 132503030833297) (lf 1744981) (lf 132506990543024)) (node (node (lf 8117414157133615939724) (lf 138550948364346) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115288604825) (lf 14967070931) (lf 139104060407996))) (node (node (node (lf 4630683653) (lf 3342663) (lf 4630683653) (lf 4630683653)) (lf 3020201989) (lf 1597507) (lf 1013431976714764496)) (node (node (lf 5436088337) (lf 16107044871) (lf 5436088337) (lf 5436088337)) (lf 1062952877965025420) (lf 5436448781) (lf 139104127639725)) (node (node (lf 18143619768329) (lf 109962706092076) (lf 18143619768329) (lf 18143619768329)) (lf 12282405043) (lf 990909030104334484) (lf 16712130791)) (node (node (lf 14966579355) (lf 1597519) (lf 14966579355) (lf 14966579355)) (lf 9224227824150620029098) (lf 68725987057693) (lf 3162371))) (node (node (node (lf 22541666230281) (lf 3195229) (lf 22541666230281) (lf 22541666230281)) (lf 100617059377319) (lf 97926090784102505085681668) (lf 7248560164)) (node (node (lf 5570224147) (lf 109961363914776) (lf 5570224147) (lf 5570224147)) (lf 8781505959783715651750) (lf 647239) (lf 69826438324327)) (node (node (lf 6789122479188201341064) (lf 116560312827956) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103366241173652) (lf 136903762043081) (lf 8523849851)) (node (node (lf 53330676293661) (lf 17047249022) (lf 53330676293661) (lf 53330676293661)) (lf 106115557138589) (lf 139103322218701) (lf 3195149))) (node (node (node (lf 9887797112474236461060) (lf 10201653272) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 26391030824968) (lf 40136872591368) (lf 1108016365720617126)) (node (node (lf 46731190509573) (lf 109961632350236) (lf 46731190509573) (lf 46731190509573)) (lf 62125695639569) (lf 132505178579145) (lf 62129856946257)) (node (node (lf 119859250970779) (lf 123157516910646) (lf 119859250970779) (lf 119859250970779)) (lf 9076653868811560468630) (lf 9150562459341049888920) (lf 17114816699)) (node (node (lf 106113677893777) (lf 15436734566) (lf 106113677893777) (lf 106113677893777)) (lf 140200686117047) (lf 69825498701855) (lf 3277079)))) (node (node (node (node (lf 155655) (lf 3244337) (lf 155655) (lf 155655)) (node (lf 2751766563) (lf 138553901154406) (lf 2751766563) (lf 2751766563)) (lf 4362469408) (lf 436900847076114464)) (node (node (lf 1433735) (lf 13422878792) (lf 1433735) (lf 1433735)) (lf 1417261) (lf 1695949) (lf 8389533805)) (node (node (lf 10256632915856606773254) (lf 14362673192) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 132504104607889) (lf 51132995510293) (lf 811091)) (node (node (lf 2214846487) (lf 109964048269376) (lf 2214846487) (lf 2214846487)) (lf 9150449853405433594024) (lf 1810525) (lf 8523825262))) (node (node (node (lf 188423) (lf 3260747) (lf 188423) (lf 188423)) (lf 25841275035683) (lf 811075) (lf 1013431976446263456)) (node (node (lf 14026940557) (lf 16912539772) (lf 14026940557) (lf 14026940557)) (lf 7449485359) (lf 3984911095072614285324) (lf 139104127393965)) (node (node (lf 17593863946248) (lf 14362705964) (lf 17593863946248) (lf 17593863946248)) (lf 1482805) (lf 8191327264458147414166) (lf 17114783959)) (node (node (lf 1318945) (lf 1753155) (lf 1318945) (lf 1318945)) (lf 9224227823600260169882) (lf 68725718491165) (lf 3252619))) (node (node (node (lf 79790579942186610048679940) (lf 3277151) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 819750800968704134) (lf 1630279) (lf 61029808365607)) (node (node (lf 29138736029715) (lf 14362542104) (lf 29138736029715) (lf 29138736029715)) (lf 62125695688749) (lf 1695943) (lf 110621361574202983892762670)) (node (node (lf 7969822190145161576584) (lf 131953475846196) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3691397158) (lf 136904298930389) (lf 8523833451)) (node (node (lf 53330676293649) (lf 123158724870216) (lf 53330676293649) (lf 53330676293649)) (lf 139101174472861) (lf 121510330736797) (lf 3211535))) (node (node (node (lf 112160656195725) (lf 11275395112) (lf 112160656195725) (lf 112160656195725)) (lf 101166882300070) (lf 110514274869385) (lf 7315742763)) (node (node (lf 83418980732527781374738436) (lf 123155772080156) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 91882494582086001678942224) (lf 123709085524113) (lf 62129789829168)) (node (node (lf 414348759850500108) (lf 139650191573046) (lf 414348759850500108) (lf 414348759850500108)) (lf 136901614297269) (lf 6376104027) (lf 68727732019293)) (node (node (lf 123705863905425) (lf 17046683727) (lf 123705863905425) (lf 123705863905425)) (lf 105015911309471) (lf 140202833862875) (lf 3326235)))) (node (node (node (node (lf 9518817198302440767492) (lf 3350935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 138555109113976) (lf 29140078370853) (lf 29140078370853)) (lf 106115691389089) (lf 53332488618016)) (node (node (lf 1187857) (lf 14227767303) (lf 1187857) (lf 1187857)) (lf 59926672416805) (lf 1794255) (lf 68727060930605)) (node (node (lf 118209782210711) (lf 138549740404776) (lf 118209782210711) (lf 118209782210711)) (lf 3959857203) (lf 414377900465750036) (lf 2056439)) (node (node (lf 6375596055) (lf 123158187999296) (lf 6375596055) (lf 6375596055)) (lf 1531963) (lf 68725718605909) (lf 140204578824383))) (node (node (node (lf 1237127) (lf 3211601) (lf 1237127) (lf 1237127)) (lf 56628003282983) (lf 1613893) (lf 811043)) (node (node (lf 11879587985) (lf 92369177608216) (lf 11879587985) (lf 11879587985)) (lf 12819243183) (lf 14027432077) (lf 1135039063399170220)) (node (node (lf 101715094462613) (lf 138550008840236) (lf 101715094462613) (lf 101715094462613)) (lf 29140413874196) (lf 9076798001593970114710) (lf 16577650871)) (node (node (lf 35736342749209) (lf 15435874371) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472891) (lf 139103322218715) (lf 3326211))) (node (node (node (lf 110511187435657) (lf 3285391) (lf 110511187435657) (lf 110511187435657)) (lf 26940786663461) (lf 7896134315035445444742) (lf 56631426072614)) (node (node (lf 46732801122323) (lf 92369446043676) (lf 46732801122323) (lf 46732801122323)) (lf 35737416605737) (lf 53331750395977) (lf 140203907735783)) (node (node (lf 50031738724379) (lf 105565330604086) (lf 50031738724379) (lf 50031738724379)) (lf 30239925518358) (lf 136903762026649) (lf 8255135803)) (node (node (lf 106113677910173) (lf 138551887888456) (lf 106113677910173) (lf 106113677910173)) (lf 139100905906333) (lf 8265136760400524181660) (lf 3326223))) (node (node (node (lf 253969) (lf 12080701492) (lf 253969) (lf 253969)) (lf 101166882300040) (lf 972891882211819716) (lf 4501501009324950700074)) (node (node (lf 117110136316053) (lf 139648446742556) (lf 117110136316053) (lf 117110136316053)) (lf 132503030849709) (lf 8855378520966094717072) (lf 132507192107217)) (node (node (lf 121506572230797) (lf 109963645616186) (lf 121506572230797) (lf 121506572230797)) (lf 101717107875993) (lf 6376087635) (lf 68727664902236)) (node (node (lf 8264866511433774596240) (lf 126458065109076) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200551833775) (lf 140202699612375) (lf 3326241)))) (node (node (node (node (lf 2483101701) (lf 3293509) (lf 2483101701) (lf 2483101701)) (lf 3557105701) (lf 869299194305118368) (lf 123710025113761)) (node (node (lf 2214731785) (lf 15033171975) (lf 2214731785) (lf 2214731785)) (lf 130304007577741) (lf 1053962173398220994) (lf 7315497005)) (node (node (lf 963870386419851398) (lf 102266124582956) (lf 963870386419851398) (lf 963870386419851398)) (lf 3691405347) (lf 121510330671253) (lf 2056371)) (node (node (lf 12819112095) (lf 139650862661696) (lf 12819112095) (lf 12819112095)) (lf 549471593488007194) (lf 68725987057749) (lf 1148555360443547838))) (node (node (node (lf 13745036271621) (lf 3195219) (lf 13745036271621) (lf 13745036271621)) (lf 56628540203047) (lf 46734143692805) (lf 7315677221)) (node (node (lf 1812111379) (lf 102264782405656) (lf 1812111379) (lf 1812111379)) (lf 16040452267) (lf 15906611405) (lf 62129856929839)) (node (node (lf 119309428007063) (lf 105565196386356) (lf 119309428007063) (lf 119309428007063)) (lf 103915996995733) (lf 119311441764505) (lf 136905708208312)) (node (node (lf 35736342732825) (lf 16644595832) (lf 35736342732825) (lf 35736342732825)) (lf 103916399599773) (lf 139103053766813) (lf 3227913))) (node (node (node (lf 900803498022609030) (lf 3187075) (lf 900803498022609030) (lf 900803498022609030)) (lf 216195324652584968) (lf 44535120453701) (lf 135255904018598)) (node (node (lf 29138736029701) (lf 102265050841116) (lf 29138736029701) (lf 29138736029701)) (lf 62126769446957) (lf 62128917192721) (lf 140203773452463)) (node (node (lf 102815008792731) (lf 12214460470) (lf 102815008792731) (lf 102815008792731)) (lf 9076653869361651925158) (lf 136903761928345) (lf 16980599003)) (node (node (lf 123708011454623) (lf 1753167) (lf 123708011454623) (lf 123708011454623)) (lf 106115691405471) (lf 9298167940976408625308) (lf 3277077))) (node (node (node (lf 385055) (lf 12483354682) (lf 385055) (lf 385055)) (lf 32438747488291) (lf 972891882211819656) (lf 1126030764565946538)) (node (node (lf 116560313385109) (lf 102265856147496) (lf 116560313385109) (lf 116560313385109)) (lf 106114751766697) (lf 12470404363979179180050) (lf 132507124990128)) (node (node (lf 121506572181645) (lf 14362820666) (lf 121506572181645) (lf 121506572181645)) (lf 106115288703129) (lf 14967087323) (lf 139105000063196)) (node (node (lf 2885984291) (lf 15034138720) (lf 2885984291) (lf 2885984291)) (lf 9371810785588483047582) (lf 9371954918371161129118) (lf 3211559))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 155653) (lf 155653)) (node (lf 3615787041520735256611) (lf 17047404670) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 532512) (lf 53332689952801)) (node (node (lf 1302673) (lf 1105987) (lf 1302673) (lf 1302673)) (lf 128654538801323) (lf 876611) (lf 8389501035)) (node (node (lf 30238650343447) (lf 11274936360) (lf 30238650343447) (lf 30238650343447)) (lf 106114751733905) (lf 51132995625029) (lf 1007715)) (node (node (lf 8117414157133615890572) (lf 139650460008506) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 136902151184553) (lf 16846151899) (lf 2089087))) (node (node (node (lf 4630814725) (lf 3162443) (lf 4630814725) (lf 4630814725)) (lf 3557072901) (lf 565315) (lf 8302034753247350751392)) (node (node (lf 5436219409) (lf 16107233392) (lf 5436219409) (lf 5436219409)) (lf 1433647) (lf 6241755205) (lf 139104396091597)) (node (node (lf 18143619751945) (lf 11543371820) (lf 18143619751945) (lf 18143619751945)) (lf 12550840499) (lf 990910679573102740) (lf 16712130775)) (node (node (lf 12819095703) (lf 1695939) (lf 12819095703) (lf 12819095703)) (lf 9224227824150620029082) (lf 68725718556749) (lf 3187075))) (node (node (node (lf 40133852274697) (lf 3277149) (lf 40133852274697) (lf 40133852274697)) (lf 127005338443943) (lf 117111747322053) (lf 6577225764)) (node (node (lf 3025491222364862709779) (lf 10201194520) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1450033) (lf 778319) (lf 69826438291503)) (node (node (lf 7969714099905612644488) (lf 14362771508) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103366442524820) (lf 119311441666201) (lf 8389615723)) (node (node (lf 35736342700049) (lf 13422420040) (lf 35736342700049) (lf 35736342700049)) (lf 139101174472885) (lf 123709890863261) (lf 3244301))) (node (node (node (lf 9887797121270329483268) (lf 10469212167) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 97318121824393) (lf 43985364631560) (lf 1925227)) (node (node (lf 46732801187861) (lf 10469629980) (lf 46732801187861) (lf 46732801187861)) (lf 62126769446929) (lf 132506252353741) (lf 62129856946225)) (node (node (lf 1286173) (lf 131953610063926) (lf 1286173) (lf 1286173)) (lf 106115288719541) (lf 9150593986187843141784) (lf 16846250171)) (node (node (lf 123705863938193) (lf 16107044943) (lf 123705863938193) (lf 123705863938193)) (lf 140200686117039) (lf 12913153249393756454942) (lf 3195163)))) (node (node (node (node (lf 286739) (lf 3260721) (lf 286739) (lf 286739)) (node (lf 29140078338083) (lf 136355548954736) (lf 29140078338083) (lf 29140078338083)) (lf 106115691421873) (lf 53332622934048)) (node (node (lf 1433759) (lf 1695751) (lf 1433759) (lf 1433759)) (lf 26941055131685) (lf 1679555) (lf 7584194637)) (node (node (lf 100615985504407) (lf 123156577386536) (lf 100615985504407) (lf 100615985504407)) (lf 8855234388183685070992) (lf 50583239802948) (lf 811059)) (node (node (lf 6375612447) (lf 12885549120) (lf 6375612447) (lf 6375612447)) (lf 9150418326558640242840) (lf 53332555817045) (lf 8523825246))) (node (node (node (lf 319495) (lf 3293515) (lf 319495) (lf 319495)) (lf 30239321546787) (lf 1614019) (lf 1013430876934635680)) (node (node (lf 10805715081) (lf 17046683655) (lf 10805715081) (lf 10805715081)) (lf 7449468971) (lf 14027432133) (lf 1135039063399416012)) (node (node (lf 17593863929864) (lf 123156845821996) (lf 17593863929864) (lf 17593863929864)) (lf 29140480991253) (lf 9076798002144061571222) (lf 17114783927)) (node (node (lf 18144022470681) (lf 1753283) (lf 18144022470681) (lf 18144022470681)) (lf 106115557187765) (lf 105181121531399715726917660) (lf 3260675))) (node (node (node (lf 79791760533807327459983364) (lf 3318163) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1035923583082487942) (lf 12027628456416746422278) (lf 61029808136231)) (node (node (lf 46730922074131) (lf 131951596797976) (lf 46730922074131) (lf 46730922074131)) (lf 35737416622121) (lf 1827023) (lf 132507192090855)) (node (node (lf 7969822190145161560200) (lf 138550545711156) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3691397142) (lf 123709622493337) (lf 8523833435)) (node (node (lf 87046200935750735069642768) (lf 126457259802696) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 103915996946589) (lf 139103053717661) (lf 3244303))) (node (node (node (lf 112161729937549) (lf 11543085063) (lf 112161729937549) (lf 112161729937549)) (lf 96768366002312) (lf 119311039013063) (lf 7449960547)) (node (node (lf 83418980840616371454885892) (lf 126454307012636) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 91882494649641645491191824) (lf 132505178546321) (lf 508967238280806448)) (node (node (lf 88521223397517) (lf 105565599039546) (lf 88521223397517) (lf 88521223397517)) (lf 106115288719529) (lf 6241869907) (lf 68727664902236)) (node (node (lf 123708011454617) (lf 17047347326) (lf 123708011454617) (lf 123708011454617)) (lf 140200551866551) (lf 140202833862871) (lf 3178785)))) (node (node (node (node (lf 1589382) (lf 3178821) (lf 1589382) (lf 1589382)) (node (lf 24741763391493) (lf 139654889193596) (lf 24741763391493) (lf 24741763391493)) (lf 106115288670369) (lf 123710025212121)) (node (node (lf 1140957193) (lf 14228185172) (lf 1140957193) (lf 1140957193)) (lf 3984712917445207425036) (lf 1794243) (lf 62129722466349)) (node (node (lf 819742003801809030) (lf 139649252048936) (lf 819742003801809030) (lf 819742003801809030)) (lf 3557187619) (lf 50583239688212) (lf 2023635)) (node (node (lf 423355959239458838) (lf 126456722931776) (lf 423355959239458838) (lf 423355959239458838)) (lf 67074169126954) (lf 51133398294557) (lf 140203773386943))) (node (node (node (lf 1368199) (lf 3244369) (lf 1368199) (lf 1368199)) (lf 56628540153895) (lf 46734412161093) (lf 7181492323)) (node (node (lf 14027202705) (lf 94568200896536) (lf 14027202705) (lf 14027202705)) (lf 16040468655) (lf 14832738501) (lf 1957999)) (node (node (lf 119307280507029) (lf 139649520484396) (lf 119307280507029) (lf 119307280507029)) (lf 29140413874196) (lf 123709622509781) (lf 2039929)) (node (node (lf 53328528793625) (lf 15436636262) (lf 53328528793625) (lf 53328528793625)) (lf 103916399665325) (lf 123709890977949) (lf 3350935))) (node (node (node (lf 110512261177481) (lf 3309935) (lf 110512261177481) (lf 110512261177481)) (lf 22542605918217) (lf 8486430125394151096454) (lf 60480052314150)) (node (node (lf 15944596496389) (lf 94568469331996) (lf 15944596496389) (lf 15944596496389)) (lf 26941055115281) (lf 62128917192781) (lf 132507192058031)) (node (node (lf 10404368998033204142098) (lf 12214362166) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 100617327796375) (lf 136904298930377) (lf 114248139091603012690067514)) (node (node (lf 123705863954589) (lf 139651399532616) (lf 123705863954589) (lf 123705863954589)) (lf 9298010295745849426076) (lf 9298167940976811344028) (lf 3178773))) (node (node (node (lf 385041) (lf 12214255623) (lf 385041) (lf 385041)) (lf 32438747504683) (lf 7969930299079227113608) (lf 16040960235)) (node (node (lf 117110136348821) (lf 94569274638376) (lf 117110136348821) (lf 117110136348821)) (lf 106114751783081) (lf 1728595) (lf 132507192107185)) (node (node (lf 121506840682645) (lf 12482895930) (lf 121506840682645) (lf 121506840682645)) (lf 136901614297257) (lf 8255168603) (lf 8389492828)) (node (node (lf 8265006124671624773776) (lf 131955623329876) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200551833759) (lf 122610245099679) (lf 3178789)))) (node (node (node (node (lf 4630585349) (lf 3211591) (lf 4630585349) (lf 4630585349)) (lf 2751766533) (lf 869299194305052832) (lf 123709890961617)) (node (node (lf 3288473609) (lf 15033491552) (lf 3288473609) (lf 3288473609)) (lf 846773498580123788) (lf 5436448837) (lf 68726792233005)) (node (node (lf 1253401) (lf 105564659515436) (lf 1253401) (lf 1253401)) (lf 3691405331) (lf 990910679573217476) (lf 1728691)) (node (node (lf 14966595743) (lf 13422362691) (lf 14966595743) (lf 14966595743)) (lf 549471593488007194) (lf 53332555767837) (lf 1148555359906676926))) (node (node (node (lf 22541666164741) (lf 3227987) (lf 22541666164741) (lf 22541666164741)) (lf 88858040197222780681601030) (lf 4899512325) (lf 6644342821)) (node (node (lf 3422724115) (lf 105563317338136) (lf 3422724115) (lf 3422724115)) (lf 12819226791) (lf 14832738445) (lf 69826572574823)) (node (node (lf 88520954912905) (lf 12080144436) (lf 88520954912905) (lf 88520954912905)) (lf 103366442524850) (lf 123709622509769) (lf 136905708208312)) (node (node (lf 53328528777241) (lf 16912449603) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021037) (lf 123709890928845) (lf 3293449))) (node (node (node (lf 900812294115631238) (lf 3195259) (lf 900812294115631238) (lf 900812294115631238)) (lf 26391030841380) (lf 40136939708425) (lf 130857387475110)) (node (node (lf 46730922074117) (lf 105563585773596) (lf 46730922074117) (lf 46730922074117)) (lf 62125695672337) (lf 101553310987325458780586000) (lf 8855513644349823500462)) (node (node (lf 120409073885339) (lf 13893025846) (lf 120409073885339) (lf 120409073885339)) (lf 9076653869361651925142) (lf 9150593986187843240136) (lf 16980598971)) (node (node (lf 88521223381137) (lf 1753295) (lf 88521223381137) (lf 88521223381137)) (lf 140200686117051) (lf 1826911) (lf 3326229))) (node (node (node (lf 647199) (lf 12885426183) (lf 647199) (lf 647199)) (lf 10994736874783114616866) (lf 972891882211803272) (lf 1941613)) (node (node (lf 116560313417877) (lf 105564391079976) (lf 116560313417877) (lf 116560313417877)) (lf 132503030833321) (lf 14430150867) (lf 1085498367919390896)) (node (node (lf 121508719730837) (lf 123157785346106) (lf 121508719730837) (lf 121508719730837)) (lf 136902151184565) (lf 14832853203) (lf 139105000063164)) (node (node (lf 3422855203) (lf 15436791910) (lf 3422855203) (lf 3422855203)) (lf 9371806279240076607646) (lf 9371950412022486253726) (lf 3227943))))) (node (node (node (node (node (lf 286725) (lf 3178801) (lf 286725) (lf 286725)) (node (lf 24741763391523) (lf 126458870415456) (lf 24741763391523) (lf 24741763391523)) (lf 4362469408) (lf 53332555735073)) (node (node (lf 1433745) (lf 1597575) (lf 1433745) (lf 1433745)) (lf 128655344107691) (lf 876635) (lf 7315742765)) (node (node (lf 30238650327059) (lf 13892911144) (lf 30238650327059) (lf 30238650327059)) (lf 132504104607913) (lf 51132995624981) (lf 1007699)) (node (node (lf 1302559) (lf 12885450816) (lf 1302559) (lf 1302559)) (lf 136902151184537) (lf 14967070875) (lf 69827243663455))) (node (node (node (lf 1105927) (lf 3195211) (lf 1105927) (lf 1105927)) (lf 88253503491431971867082756) (lf 581699) (lf 1013431976714764448)) (node (node (lf 2951695242168969035784) (lf 16644104312) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 3288719403) (lf 7315497029) (lf 139104396091565)) (node (node (lf 17593863946260) (lf 13892943916) (lf 17593863946260) (lf 17593863946260)) (lf 12550856883) (lf 122610110882003) (lf 16712130743)) (node (node (lf 14966579351) (lf 14227767363) (lf 14966579351) (lf 14966579351)) (lf 9224227824150619963546) (lf 51132995575837) (lf 3195139))) (node (node (node (lf 40134926016521) (lf 3211615) (lf 40134926016521) (lf 40134926016521)) (lf 127005875314855) (lf 112163609419970) (lf 7248314404)) (node (node (lf 1220629) (lf 13892780056) (lf 1220629) (lf 1220629)) (lf 26941189365801) (lf 909391) (lf 110620845065368920025317422)) (node (node (lf 7969822190145161576596) (lf 123157382692916) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1499191) (lf 136903762043033) (lf 8389615707)) (node (node (lf 53328528744465) (lf 116561655005256) (lf 53328528744465) (lf 53328528744465)) (lf 106115557073053) (lf 139103322218653) (lf 3326221))) (node (node (node (lf 95118293082253) (lf 10470088732) (lf 95118293082253) (lf 95118293082253)) (lf 101716168335497) (lf 43985364615176) (lf 7449976939)) (node (node (lf 46732801122309) (lf 116558702215196) (lf 46732801122309) (lf 46732801122309)) (lf 91880723694654925561987088) (lf 123709085556881) (lf 62129856716849)) (node (node (lf 51129505521691) (lf 136351656640566) (lf 51129505521691) (lf 51129505521691)) (lf 101717107974313) (lf 9150593986187708924056) (lf 16846119099)) (node (node (lf 123708011454621) (lf 16107823216) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117023) (lf 12913288357382577569822) (lf 3244315)))) (node (node (node (node (lf 548883) (lf 3309873) (lf 548883) (lf 548883)) (node (lf 3020202019) (lf 138554572243056) (lf 3020202019) (lf 3020202019)) (lf 106115691421857) (lf 436900847076114464)) (node (node (lf 1695903) (lf 1105999) (lf 1695903) (lf 1695903)) (lf 59926672416811) (lf 1794253) (lf 7584194605)) (node (node (lf 118208171548823) (lf 131952670539816) (lf 118208171548823) (lf 118208171548823)) (lf 1466419) (lf 50583239802900) (lf 679987)) (node (node (lf 2080595991) (lf 116561118134336) (lf 2080595991) (lf 2080595991)) (lf 9150449853405433495704) (lf 68725987057755) (lf 8523726942))) (node (node (node (lf 581639) (lf 3342667) (lf 581639) (lf 581639)) (lf 56627600613411) (lf 1630403) (lf 843875)) (node (node (lf 11879456905) (lf 17046757502) (lf 11879456905) (lf 11879456905)) (lf 7449468967) (lf 14832771277) (lf 1135039063399415980)) (node (node (lf 88520954929301) (lf 126455380754476) (lf 88520954929301) (lf 88520954929301)) (lf 3557179428) (lf 9076770979996205891734) (lf 16577781975)) (node (node (lf 35736342749213) (lf 15033172035) (lf 35736342749213) (lf 35736342749213)) (lf 106115557187757) (lf 105181121517887267174711324) (lf 3285391))) (node (node (node (lf 79791760605864921497911300) (lf 3342687) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1035927981531652230) (lf 12027736546106338197510) (lf 60480052543558)) (node (node (lf 29139004465171) (lf 136349643374616) (lf 29139004465171) (lf 29139004465171)) (lf 62125695688745) (lf 1958095) (lf 140203907735787)) (node (node (lf 1269787) (lf 139650057355316) (lf 1269787) (lf 1269787)) (lf 30239925518358) (lf 136903762026697) (lf 8523833403)) (node (node (lf 87046201075363972919820304) (lf 131954818023496) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 139100905971885) (lf 139103053652125) (lf 3260687))) (node (node (node (lf 112161730035853) (lf 11543830572) (lf 112161730035853) (lf 112161730035853)) (lf 101166412513416) (lf 114912455614601) (lf 8255299691)) (node (node (lf 99516339658901) (lf 131951865233436) (lf 99516339658901) (lf 99516339658901)) (lf 97318524526761) (lf 132506252353681) (lf 62129789599792)) (node (node (lf 121506840682651) (lf 12482797626) (lf 121506840682651) (lf 121506840682651)) (lf 106115288719513) (lf 8255152219) (lf 8389607532)) (node (node (lf 123708011454609) (lf 14363033684) (lf 123708011454609) (lf 123708011454609)) (lf 140200551866543) (lf 123710025162911) (lf 3211553)))) (node (node (node (node (lf 872488965) (lf 3195205) (lf 872488965) (lf 872488965)) (lf 3020234789) (lf 7121298999747529801888) (lf 123710025212065)) (node (node (lf 2214731789) (lf 1753095) (lf 2214731789) (lf 2214731789)) (lf 486415151055273996) (lf 1925315) (lf 8389501005)) (node (node (lf 963857191877664902) (lf 98967589650476) (lf 963857191877664902) (lf 963857191877664902)) (lf 3557187603) (lf 121510330785941) (lf 2023603)) (node (node (lf 10805829787) (lf 131954281152576) (lf 10805829787) (lf 10805829787)) (lf 67074169126938) (lf 68725718605853) (lf 1148555360443678942))) (node (node (node (lf 1630343) (lf 3293521) (lf 1630343) (lf 1630343)) (lf 30239724199971) (lf 5167980613) (lf 6913024035)) (node (node (lf 7674638256168252833928) (lf 98966247473176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11745452199) (lf 15906480325) (lf 62129856929895)) (node (node (lf 88520954929289) (lf 100067638165556) (lf 88520954929289) (lf 88520954929289)) (lf 3557064724) (lf 119311441764553) (lf 16712122584)) (node (node (lf 53330676293663) (lf 16107044931) (lf 53330676293663) (lf 53330676293663)) (lf 103916399665309) (lf 139103053766869) (lf 3178761))) (node (node (node (lf 110512261243017) (lf 3342703) (lf 110512261243017) (lf 110512261243017)) (lf 26940786663433) (lf 8486466157489704943750) (lf 131407143297191)) (node (node (lf 29139004497941) (lf 98966515908636) (lf 29139004497941) (lf 29139004497941)) (lf 62125695672361) (lf 62128917192777) (lf 140203907735727)) (node (node (lf 10404369013426501156891) (lf 13087719478) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 105015642742935) (lf 123709622395033) (lf 17114833147)) (node (node (lf 106113677910169) (lf 14227767375) (lf 106113677910169) (lf 106113677910169)) (lf 106115691405495) (lf 9298167940976811278492) (lf 3195157))) (node (node (node (lf 647185) (lf 12214919222) (lf 647185) (lf 647185)) (lf 32438613270563) (lf 936859236700815496) (lf 15906726059)) (node (node (lf 98966516727957) (lf 98967321215016) (lf 98966516727957) (lf 98966516727957)) (lf 132503030849705) (lf 6107603027) (lf 132507191877809)) (node (node (lf 121506840682637) (lf 13893058618) (lf 121506840682637) (lf 121506840682637)) (lf 136901614297241) (lf 6376087579) (lf 139105067180253)) (node (node (lf 8265006124671624741008) (lf 136353669906516) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 7084410014100092207262) (lf 140202699579551) (lf 3309861)))) (node (node (node (node (lf 1409392645) (lf 3227975) (lf 1409392645) (lf 1409392645)) (lf 29140078338053) (lf 869299194036617376) (lf 123709890961569)) (node (node (lf 5435957257) (lf 15435874311) (lf 5435957257) (lf 5435957257)) (lf 1062952877965025450) (lf 6241787981) (lf 139104396091627)) (node (node (lf 18143619768341) (lf 11543273516) (lf 18143619768341) (lf 18143619768341)) (lf 3959840803) (lf 990910679573217428) (lf 137455463973042)) (node (node (lf 10671579287) (lf 13423370312) (lf 10671579287) (lf 10671579287)) (lf 105015911211163) (lf 68725987057741) (lf 1148553160883421374))) (node (node (node (lf 40133852209157) (lf 3277139) (lf 40133852209157) (lf 40133852209157)) (lf 88859811084653856798556166) (lf 5704884293) (lf 7315431461)) (node (node (lf 5570207763) (lf 10201096216) (lf 5570207763) (lf 5570207763)) (lf 16040452263) (lf 1695823) (lf 62129856897071)) (node (node (lf 119309428007061) (lf 13087703092) (lf 119309428007061) (lf 119309428007061)) (lf 846777897163571348) (lf 136904298930391) (lf 16711876792)) (node (node (lf 35736342732817) (lf 16913031292) (lf 35736342732817) (lf 35736342732817)) (lf 139100906021021) (lf 139103322218709) (lf 3326217))) (node (node (node (lf 24740957921293) (lf 3219847) (lf 24740957921293) (lf 24740957921293)) (lf 22542538801160) (lf 44535120437257) (lf 135255433986214)) (node (node (lf 46732801155093) (lf 10469531676) (lf 46732801155093) (lf 46732801155093)) (lf 35737416572945) (lf 101553901283135817486237712) (lf 9372026984762365821102)) (node (node (lf 102265185861787) (lf 116560447045686) (lf 102265185861787) (lf 102265185861787)) (lf 9076626847213796245654) (lf 8265118743802991411352) (lf 17114816747)) (node (node (lf 106113677893785) (lf 15033172047) (lf 106113677893785) (lf 106113677893785)) (lf 106115691372719) (lf 69825498701915) (lf 3211543))) (node (node (node (lf 647215) (lf 12886007872) (lf 647215) (lf 647215)) (lf 10994736881380318601250) (lf 630851) (lf 7584194667)) (node (node (lf 1237015) (lf 11274838056) (lf 1237015) (lf 1237015)) (lf 106114751766673) (lf 14698586323) (lf 1085498367919390896)) (node (node (lf 6936696433977169445004) (lf 126456320278586) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 101716973658265) (lf 16846135515) (lf 139104999932092)) (node (node (lf 6644080675) (lf 16107880560) (lf 6644080675) (lf 6644080675)) (lf 1581121) (lf 1843297) (lf 3309863))))) (node (node (node (node (node (lf 548869) (lf 3211569) (lf 548869) (lf 548869)) (node (lf 29139809902627) (lf 138553498501216) (lf 29139809902627) (lf 29139809902627)) (lf 4362469408) (lf 53332622934096)) (node (node (lf 1302663) (lf 13422362631) (lf 1302663) (lf 1302663)) (lf 128655344124075) (lf 12175328519692063703106) (lf 68726792478765)) (node (node (lf 10256524826167014998022) (lf 116559507521576) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 132503030800529) (lf 46734814781461) (lf 1007667)) (node (node (lf 2214846491) (lf 13087801408) (lf 2214846491) (lf 2214846491)) (lf 136901614182553) (lf 9224371956933029675162) (lf 69827176546398))) (node (node (node (lf 73735) (lf 3244363) (lf 73735) (lf 73735)) (lf 1368103) (lf 680003) (lf 1013431976714698912)) (node (node (lf 10805715085) (lf 16912449543) (lf 10805715085) (lf 10805715085)) (lf 3288719399) (lf 7315628109) (lf 132507057627309)) (node (node (lf 13745371906056) (lf 116559775957036) (lf 13745371906056) (lf 13745371906056)) (lf 102266796671155) (lf 9076798002144061571270) (lf 17114783975)) (node (node (lf 14966841503) (lf 14228676692) (lf 14966841503) (lf 14966841503)) (lf 9224218816401005428890) (lf 68725718556701) (lf 3227907))) (node (node (node (lf 40134926082057) (lf 3244383) (lf 40134926082057) (lf 40134926082057)) (lf 127005875364007) (lf 116561924366530) (lf 1892455)) (node (node (lf 15944596496403) (lf 116558433779736) (lf 15944596496403) (lf 15944596496403)) (lf 35737416622125) (lf 1712335) (lf 110621361578709332567638062)) (node (node (lf 7969822186296669536392) (lf 126455917625396) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 30239992635415) (lf 123709622493385) (lf 8389615675)) (node (node (lf 53330676293657) (lf 14362935368) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472877) (lf 139103053717709) (lf 3162383))) (node (node (node (lf 112711552966797) (lf 11274616839) (lf 112711552966797) (lf 112711552966797)) (lf 828759099802173576) (lf 119310502125765) (lf 7315742819)) (node (node (lf 83417800140907063963435012) (lf 14362574876) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 91882494649641645491191848) (lf 132506252353737) (lf 62129789829200)) (node (node (lf 3394345040695296950284) (lf 138550679928886) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 101717107974297) (lf 1794139) (lf 2072701)) (node (node (lf 106113677861009) (lf 16912449615) (lf 106113677861009) (lf 106113677861009)) (lf 105015911309487) (lf 123710025195735) (lf 3277083)))) (node (node (node (node (lf 548899) (lf 3326257) (lf 548899) (lf 548899)) (node (lf 3557072931) (lf 139654083887216) (lf 3557072931) (lf 3557072931)) (lf 106115691389105) (lf 53332622835744)) (node (node (lf 927837191354318982) (lf 1695879) (lf 927837191354318982) (lf 927837191354318982)) (lf 59926403964965) (lf 1925325) (lf 68727060930637)) (node (node (lf 118209782161559) (lf 136350717116456) (lf 118209782161559) (lf 118209782161559)) (lf 3691421747) (lf 46734747664404) (lf 67076786634802)) (node (node (lf 6375596059) (lf 14362869824) (lf 6375596059) (lf 6375596059)) (lf 9150449853405299277976) (lf 53332555816989) (lf 140204578824415))) (node (node (node (lf 1122439) (lf 3178833) (lf 1122439) (lf 1122439)) (lf 30239724216359) (lf 1728707) (lf 876643)) (node (node (lf 14026940553) (lf 85772107743256) (lf 14026940553) (lf 14026940553)) (lf 11879702695) (lf 15906513101) (lf 1080994218401956012)) (node (node (lf 84122774184073) (lf 131952938975276) (lf 84122774184073) (lf 84122774184073)) (lf 3557179412) (lf 9076798002144061472918) (lf 16577781943)) (node (node (lf 53328528793629) (lf 15033983072) (lf 53328528793629) (lf 53328528793629)) (lf 106115557187741) (lf 123709890978005) (lf 3293443))) (node (node (node (lf 92919001391241) (lf 3211631) (lf 92919001391241) (lf 92919001391241)) (lf 1384489) (lf 127008023060679) (lf 60480052543526)) (node (node (lf 46731190509587) (lf 138548666662936) (lf 46731190509587) (lf 46731190509587)) (lf 62126769446959) (lf 1712209) (lf 132507192090799)) (node (node (lf 32437539397651) (lf 102266795671606) (lf 32437539397651) (lf 32437539397651)) (lf 3691298838) (lf 119311307448473) (lf 8255266875)) (node (node (lf 88521357631641) (lf 136352864600136) (lf 88521357631641) (lf 88521357631641)) (lf 139100905971869) (lf 9298167940976811344076) (lf 3293455))) (node (node (node (lf 139271) (lf 12080021511) (lf 139271) (lf 139271)) (lf 828759099802173576) (lf 114912455598217) (lf 7449960491)) (node (node (lf 117108525703317) (lf 138548935098396) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783085) (lf 8265082710607389065360) (lf 62129655382064)) (node (node (lf 121506572230805) (lf 13087752250) (lf 121506572230805) (lf 121506572230805)) (lf 136902151184567) (lf 6241869851) (lf 8389607516)) (node (node (lf 7084274890716363292816) (lf 123159530176596) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200551866527) (lf 140202833862815) (lf 3277089)))) (node (node (node (node (lf 1409359877) (lf 3227973) (lf 1409359877) (lf 1409359877)) (lf 29139809902597) (lf 869299194305118384) (lf 123710025179297)) (node (node (lf 5435957261) (lf 1753223) (lf 5435957261) (lf 5435957261)) (lf 97318390292621) (lf 1925339) (lf 8389500973)) (node (node (lf 7896026205551489900678) (lf 100067101294636) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3959873587) (lf 121510599237781) (lf 2056403)) (node (node (lf 10805829783) (lf 138551351017536) (lf 10805829783) (lf 10805829783)) (lf 67074169061402) (lf 53332555767885) (lf 1148555360443678910))) (node (node (node (lf 1122313) (lf 3342673) (lf 1122313) (lf 1122313)) (lf 56628540137507) (lf 5704851525) (lf 7315677253)) (node (node (lf 1543675923) (lf 100065759117336) (lf 1543675923) (lf 1543675923)) (lf 12819226795) (lf 13758931085) (lf 69826572574827)) (node (node (lf 119307817394327) (lf 102266661453876) (lf 119307817394327) (lf 119307817394327)) (lf 101716973740181) (lf 136903762043093) (lf 16712122552)) (node (node (lf 18143888220177) (lf 16107724912) (lf 18143888220177) (lf 18143888220177)) (lf 139100906021045) (lf 121510733455517) (lf 3211529))) (node (node (node (lf 756688309946753158) (lf 3252619) (lf 756688309946753158) (lf 756688309946753158)) (lf 26940786647049) (lf 1646665) (lf 135255904018630)) (node (node (lf 46731190542357) (lf 100066027552796) (lf 46731190542357) (lf 46731190542357)) (lf 35737416605713) (lf 53331750363153) (lf 140203773485287)) (node (node (lf 10404369013426501148690) (lf 109963377180726) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 7010591510958326464662) (lf 136904298930329) (lf 16980599019)) (node (node (lf 123705863954585) (lf 14228774996) (lf 123705863954585) (lf 123705863954585)) (lf 106115691405487) (lf 9298154428528259072156) (lf 3227925))) (node (node (node (lf 253959) (lf 12482723847) (lf 253959) (lf 253959)) (lf 58827831877675) (lf 972888033719779464) (lf 16040943787)) (node (node (lf 116558702772373) (lf 100066832859176) (lf 116558702772373) (lf 116558702772373)) (lf 132504104607919) (lf 5704933395) (lf 132507124990160)) (node (node (lf 121508719763613) (lf 116560715481146) (lf 121508719763613) (lf 121508719763613)) (lf 106115288703145) (lf 4501428942933745877018) (lf 139105067180221)) (node (node (lf 2617548835) (lf 138552693194836) (lf 2617548835) (lf 2617548835)) (lf 9371810785588751483038) (lf 8265145767599913156766) (lf 3326245)))) (node (node (node (node (lf 2483200005) (lf 3260743) (lf 2483200005) (lf 2483200005)) (lf 3557138469) (lf 869298094524989600) (lf 123709622460577)) (node (node (lf 3288604689) (lf 15436144742) (lf 3288604689) (lf 3288604689)) (lf 8707709976289488486540) (lf 7315529805) (lf 132507057873069)) (node (node (lf 13745439023113) (lf 13087637548) (lf 13745439023113) (lf 13745439023113)) (lf 3959840787) (lf 972894631594852500) (lf 17114800375)) (node (node (lf 12819095707) (lf 1695811) (lf 12819095707) (lf 12819095707)) (lf 7010609527555859234970) (lf 53332555702301) (lf 9408965512754617893054))) (node (node (node (lf 40134925950981) (lf 3178845) (lf 40134925950981) (lf 40134925950981)) (lf 88859811120685952352403462) (lf 5704818693) (lf 7248560196)) (node (node (lf 1812127763) (lf 13087473688) (lf 1812127763) (lf 1812127763)) (lf 16040583343) (lf 663631) (lf 69826572574767)) (node (node (lf 119309428072601) (lf 109963242962996) (lf 119309428072601) (lf 119309428072601)) (lf 101167217918100) (lf 123709622509721) (lf 2056315)) (node (node (lf 53328528777233) (lf 17046683715) (lf 53328528777233) (lf 53328528777233)) (lf 106115557138605) (lf 123709890928797) (lf 3178765))) (node (node (node (lf 42334217805837) (lf 10200743943) (lf 42334217805837) (lf 42334217805837)) (lf 26391030841352) (lf 43985364631620) (lf 1108016365720617126)) (node (node (lf 29139004465157) (lf 13087506460) (lf 29139004465157) (lf 29139004465157)) (lf 62126769446953) (lf 101553901350691461298487312) (lf 1974385)) (node (node (lf 119857371906203) (lf 14362787894) (lf 119857371906203) (lf 119857371906203)) (lf 9076653869361651826838) (lf 9150593986187843240088) (lf 17114816731)) (node (node (lf 123705863938201) (lf 15435874383) (lf 123705863938201) (lf 123705863938201)) (lf 106115691372703) (lf 53332690034719) (lf 3227927))) (node (node (node (lf 9961593105864873607174) (lf 548871) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102816082665643) (lf 876623) (lf 68727060930667)) (node (node (lf 17044108140563) (lf 13087604776) (lf 17044108140563) (lf 17044108140563)) (lf 132504104607917) (lf 14698602707) (lf 132507124760752)) (node (node (lf 8117414157133615939732) (lf 131953878499386) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614280857) (lf 14832853147) (lf 1139548160517701820)) (node (node (lf 2886000675) (lf 16644751480) (lf 2886000675) (lf 2886000675)) (lf 4362469408) (lf 53332690051153) (lf 3326247))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x184250ac2d90801 0x193a50bc4d30b3e 0xcea50cc2390d7a 0x1c2c1a44a1b86fa) (w 0x287e119864f143b 0x9ba510c4370a15 0x79420d4a23848a 0x74c0474a25878a)) (q (w 0x1d7c24c41d383c6 0xe7414f41e38eba 0xefc19d4a278772 0x1f1c42c88049453) (w 0x28b603f82e91457 0x1ec600887b30f61 0x28be27683070dfd 0x1dea518c7470ed9))) (q (q (w 0x16f43bc4a338786 0x1e9c42b8826946b 0xd0251bc011090e 0x2141fa4a39818a) (w 0x3f41a54a3b8106 0x28fe187832e947b 0x14c2520c2c304d5 0x1ea43d34a4389fe)) (q (w 0x1f223d4c0110f4f 0x4403f87a510ba 0x291e1b3833e948b 0x2676444899d0025) (w 0x105a1ffc2d107fd 0x3c419f4a4986ee 0x293619083671497 0xcfa527c4ed0c4d)))) (q (q (q (w 0x154439c4a5181da 0x29560e3840294a7 0xcb252bc311065d 0x13c1374a598432) (w 0x297638f873694b7 0x1cda52fc37b0e6d 0x89c1344a618706 0x7640f6808e94c7)) (q (w 0x299e10f832c94cb 0xcb2534c0650169 0x16843054a6b8422 0x1fc3d987d094db) (w 0xd0a3e8c8210f67 0x1941504a6f86fa 0x29ce079834094e3 0x1343e388590f69))) (q (q (w 0xe1439b4a7580fe 0x29e60f4808e94ef 0x149a53dc5a70edd 0x16cc24c4a7d89f6) (w 0x19ec3bd4a7f8b86 0x2a0e122865c9503 0x1e1a542c4fb0a55 0x6740894a878bb6)) (q (w 0x2a2e3ad871c9513 0x182a546c3210675 0x2a462cd8a8f8382 0xd0a549c71b067d) (w 0x2a5e0788a958786 0xcea54cc7250e75 0x2a761908a9b876e 0x294a54fc4fb0a59))))) (q (q (q (q (w 0x1c8439b4a5386fe 0x2a8e3aa877a9543 0x1472552c5cb0ef9 0x1c8439a4aa78b7e) (w 0x1f2442e88249553 0x1ce2555c07f090e 0x57a556c7230a6e 0xda454c4aaf8342)) (q (w 0x2a6618286fe86d3 0x9b2558c7290f29 0x150c4ff4ab386ee 0x23ea55ac99d0ab2) (w 0x1be255bc37906fa 0x7ac0a44ab9860a 0x21444004abb8aaa 0x3c41a148018fce))) (q (q (w 0x25bc43c8012957b 0x224c4eb808e957f 0x2b061c2873c93af 0xcea561c4e708f1) (w 0xe0449c4ac58646 0x21a40094ac786fa 0xbe41334ac991fe 0xc144974acb8702)) (q (w 0xbec4ca4acd9236 0x9aa566cacd05f2 0xddc1334acf85f6 0x26e40094ad185f2) (w 0x26dc00949b9914a 0xf0c19e4ad39146 0x1f8e42e87e295ab 0x166c2894ad78fba)))) (q (q (q (w 0x2b6e227865c95b3 0x261e43e89870025 0x3ea56ec1eb0285 0x12ac2234adf8a02) (w 0x1dea570c47908ee 0xf0c19d4ae38d4a 0x2b9e18b834895cb 0x2ba6436891f0025)) (q (w 0x9ba575c2f3011d 0x3ec0a04aed8482 0x2bc61ee835695df 0xac4579c199011d) (w 0x2bde38a835e95eb 0x2bc61208af107ba 0x11da57cc3d9011d 0x4c57dc42b085a))) (q (q (w 0xf84395879695fb 0x2c06316864295ff 0x9c2581c30f0661 0x22fc0094b058702) (w 0x1c441d14b0790c2 0x1dba585c35b1613 0x1a5c3b64b0d8e8e 0x24f40094b0f8e82)) (q (w 0x113c396852c927b 0x2c4e1be8a4a9623 0x1de240fc851103d 0xf3419d4b158eaa) (w 0x2c66122826c962f 0x2c6e39583f306b5 0x1c0258ec2fb04e1 0x1de258fc2fb0d4a)))))) (q (q (q (q (q (w 0x19ec37d4b218b12 0x2c8e35287808df7 0x23a592c71f0e69 0xbd41374b27856e) (w 0x224e44980129653 0xd6a595c241011d 0xf940474b2d87aa 0x21940094b2f87c6)) (q (w 0x139c2aa862a9663 0x24f6438893c9667 0x224a598c8df1661 0xf243be4893934e) (w 0x237c00949a78b96 0x2cd61e78a1a91bf 0x26be44d89af0025 0x3bc0a14b3783be))) (q (q (w 0x2cee1f5835a9673 0x2c9a59ec3bd0ef9 0x6541d183a70332 0x2be61eb8af8964f) (w 0x50a59fc96f0025 0x13ec28e4b4183be 0x2d1607785cb1687 0x14aa5a3c9550025)) (q (w 0xbb45764b498e2e 0x17ac394879895db 0x26ae4d580129697 0x23a4d1c9a30025) (w 0x1e625a6c3ed07de 0xf9c1d04b4f8bde 0x2d4e18b839496a3 0xd025aac825090d)))) (q (q (q (w 0x113c2984b5781ee 0x2d6e35d86e696b3 0x9c25aec2bb04dd 0x9fc5a84b5f860a) (w 0x5641f483a296a3 0x2d8e5a8808f16c3 0xd025b2c7070edd 0x15545a04b67879e)) (q (w 0x2da6383878a9683 0x143a5b5c74d0725 0x3745b6c32f0e1a 0x118404e845e96df) (w 0x6842c285f896e3 0x1994335863e96e7 0x26c04c840696eb 0x2de63a0876c96ef))) (q (q (w 0xb8c5bdc4d90ddd 0x2dfe42e87a496fb 0xcb25c0c62d0c81 0x113c2964b838622) (w 0x208c2434b85821e 0xacc04747a38f46 0xbdc0474b878162 0x1541384b898612)) (q (w 0xc145c6c3811717 0x2e462278656971f 0x23a5c9c2450cb1 0x13f428d4b9585ea) (w 0x2e660d48402972f 0x1bda5cdc10b011d 0x17ac2284b9d8d3a 0x2e861e1877c973f))))) (q (q (q (q (w 0x14825d1c3c31545 0x21643e94ba589fa 0x1f4e00880e90f42 0x1db25d3c0b1011d) (w 0x1b6c3cd4ba98d12 0xe841d182810342 0x2eae3b087150e4e 0x1072562c3ab1589)) (q (w 0x2eb60f383030702 0x2ebe25c86750931 0x2ec619283d50745 0x2e925d9c0dd0669) (w 0x21643df4ba58b6a 0x136424380611046 0x8cc12e482389a6 0x2ede119825a976b))) (q (q (w 0x19045dcc7030ed9 0xa4015834c9777 0x2efe3488a30977b 0x2b6a5e0c2330691) (w 0x43c1ae4adb8e5a 0x2f1626a84629787 0x29aa53cc1d714f1 0x1c0c3204bc78622)) (q (w 0x49a5e5c7711793 0x22b40094bcd808e 0xad41434bcf9382 0x2f4e117834897a3) (w 0x20a25eac0670541 0x1c023d6c4870f5a 0x4d41334829860a 0x2f5e3aa8bce826b)))) (q (q (q (w 0xd6a5ecc0dd0a1d 0x4aa5edc10f06e2 0x2f7e0dd8bdd808e 0xd6a5f0c5450e71) (w 0x10dc2894be3821e 0x2f9e2a0873497cb 0x2fa632187090a1d 0x2fae316868d0c81)) (q (w 0x38c5f6c59b17c9 0x2fc621b864497df 0x18fa5f9c10f0a59 0x6e42014bf58c5a) (w 0x209e413848697ef 0x2f7a5fcc4d50c21 0x3b41a04bfb81ae 0x2ffe0e0840697fb))) (q (q (w 0x1f1a600c24506b1 0x300e03f882f10b2 0x1482602c1a102c1 0x301e38b851b027a) (w 0x3026290843108c1 0xcf2605c0f30679 0x303e1e18c0d81e2 0x1cd2608c0c5065d)) (q (w 0x18b43264c138aa2 0x1f263e4807e982b 0x1fa60bc1bb0c21 0x23a515c2e51456) (w 0x143260cc2fd05de 0x30761988c1b8e1a 0x2fd260fc4d508c9 0x8645814bf5886e))))))) (q (q (q (q (q (q (w 0x40c0808a449843 0x3096187832c9847 0x1432613c7050a19 0x18d451b4c298b32) (w 0x15423b4c2b8c66 0x30b6383877088ef 0x4aa617c71106b1 0xf041a14c3181ba)) (q (w 0xcfc38d851e9867 0x30de38d8340986b 0xd741ad82bb15e5 0x30e626b846295e7) (w 0xd3261dc5b50b0d 0x19ec3bf4c3d861e 0x310610c8260987f 0x310e19183b30681))) (q (q (w 0xd0a416c82d090d 0x16843b74c4586ee 0x158a624c747188f 0x158e290852309f6) (w 0x38c60dcc1b065d 0x2ac09d80589897 0x313617c84168277 0x14b429784ff0bf1)) (q (w 0x2bc61b58af0989f 0x195a628c6a30ef1 0x1ee2629c7270da2 0x40409347b990ae) (w 0x315e02a826e98ab 0x205a62cc2a70691 0x1e84008481790ae 0x76c0c147a190b2)))) (q (q (q (w 0x1d043c54c5b80ca 0x317e029826e98bb 0x19dc1414c61860e 0x31962ed852a98c7) (w 0x2d941974c6781fa 0x31ae43c808e98d3 0x1dba636c0fd0a55 0x91456d4c6f8e82)) (q (w 0x176424685d298e3 0x176639386568ba7 0x1bba639c6d50df1 0x124c2e74c7589aa) (w 0x1541364c778916 0x31ee34b877298f3 0x1dbc63ec7050a15 0x32062c48c7a98ff))) (q (q (w 0x320e26684c70dfd 0x299a642c02f0281 0x1c443cd4c87861e 0x43c0a4479d8f3a) (w 0xfc41f9808e9913 0x32361818aea9917 0x323e26684cb0f39 0x1e72648c2111849)) (q (w 0x324e5c48b2f0bde 0x3256215842d08e1 0x23fe47f8a7f11a1 0x325e01980350cbd) (w 0x32661ef83dd011d 0x2baa5c8c72d1721 0x2bae20c841f0346 0x14aa543c6b3150d))))) (q (q (q (q (w 0x12b42384c9b8e36 0x15e42934c9d8966 0x1acc3c44c9f8af6 0x7740f585d29943) (w 0x12e433984989947 0x512652c6ff0e02 0x42c5954ca7821e 0x4a595c35b06b2)) (q (w 0x31dc00949b39366 0x2d1e43a8b4698ef 0x190a654c58918dd 0xcb2655c7090a0e) (w 0xc3c3b98c7f0c7a 0x14ec5a48798995b 0x11e25a4c7290bd6 0xbbc20d4caf806e))) (q (q (w 0x2962658cb2f011e 0xe0420f4cb3861e 0x2cbc36a879c996b 0x299630a81ed14ca) (w 0x32de366869f0df9 0x175a65cc2ff1905 0x247c6524cbb82c6 0xc246494cbd924a)) (q (w 0x16cc53f86cd197a 0x139c492886d123e 0x29fc62588d69927 0x32dc65c858912aa) (w 0x1bfa4aac4e705fe 0x2d044304cbd8da2 0x32fe018802f10ca 0x33064b78a7f11b1)))) (q (q (q (w 0xeb4661c3db0835 0x37465f8a651982 0xbfc65b80c501c6 0x1624586832f09ce) (w 0x255665c8955061e 0x25546498c4b11a5 0x32a449949558b12 0x124c0094a6592aa)) (q (w 0x3254223847a8927 0x115432a826a9927 0x195637f842d006a 0x22ba223c42b088d) (w 0x11d265bc0e301ba 0x324c29d84470caa 0x139c38084b90a02 0x31a232ac2ff1972))) (q (q (w 0x29fc4574c938b12 0x324c07180dd117e 0x1c0434f865500aa 0x195665c82ff09ce) (w 0x2d425d80650bad 0x325664a8ca49927 0x31744568af91305 0x18a42bc8c94994b)) (q (w 0x139c3b38ca30aaa 0x38c4784cc585fe 0x107c1e28c6918de 0x1bf2663c5890c3a) (w 0xfec2eb82bf0d4e 0x69c1e283ad0af2 0xbfc20e841f0c52 0x219457c88d89993)))))) (q (q (q (q (q (w 0x79465b8c689997 0xca41c58cc71992 0x162439985010ece 0x32e432a8cc505fe) (w 0x1404273895514ca 0x25561828b048cab 0x2be2532c4eb14d1 0x173a534c979112e)) (q (w 0xe8a582c4890922 0x31da65bc57d0afe 0x106a65cc7670a02 0x16242a18b0d14d2) (w 0xbfc53283c5160a 0x140432a85d31946 0xc3c5e04a698ece 0x253c47c897d198b))) (q (q (w 0x3146104cc7961a 0xc443a88690286 0x1d9c6518a691972 0x2556280865512aa) (w 0x1aa534c86d1971 0x29a225dc17d0976 0x25e24aac65512aa 0xbc65c4a69961a)) (q (w 0x255632a89551993 0xd24666c22704d5 0x2c344a78ccf861e 0x7845324cd195f2) (w 0xcc1354a6585fe 0x197a668ccd119a7 0x1e241138cd58d66 0x260c18783490e82)))) (q (q (q (w 0x113c3968b0d129e 0x2be45978a69198e 0x336606e8c2099af 0x335c43a886110d2) (w 0x1daa668c2ff19a2 0x1c141508cd78cf6 0x162406281790a1a 0xe9438c839e82f3)) (q (w 0xbfc6698cb8873f 0xe941c58416874b 0xbfc1e28a6519a2 0x174c2c487330652) (w 0x25543b38501160a 0x18f43b543a58caa 0x2c0c28685130e0a 0x299648b88b301ba))) (q (q (w 0x25545328cc90749 0xa821d2c5890caa 0x5f42bf85cf0972 0x1956586894e8aff) (w 0x11d23e6c8510f99 0x32b443a49558862 0x50a532c5891972 0x5e42bf4cc9806e)) (q (w 0xf140f082fd00ca 0x15fe3b385010ba6 0x14464985790c51 0x33462aa8ca309d2) (w 0x334e26584c70c51 0x25f4314846d0cb5 0x3f435986bb1682 0xd2c3a08789044e))))) (q (q (q (q (w 0x260c2ed830f0692 0x2be4652897f129e 0xf140bc8cd3165e 0x140466885551946) (w 0x2d062c48b0d0ece 0x122624484910bad 0xf145a08179197d 0x12462c48c4b0236)) (q (w 0x312c24884891995 0x14046688589161a 0x113c29744918ece 0xe9424845d78e5a) (w 0x2d0663789828923 0x2be42c48ccb961a 0x1d9c2808489165e 0x19ec0b8829e8913))) (q (q (w 0x1d04140876b073e 0x16244db8a0f14fe 0x14a4389852e82e3 0x14a62488a24853f) (w 0x29fc0b78281073d 0x38c197452f997e 0x1dba668c8f1197f 0x328c20d4cdb8b12)) (q (w 0x236266ec7670a02 0x295a66fcc4b161a 0xeb466f4ce181c6 0x1624248852919ba) (w 0xc40178aba8923 0x89c359865a8a53 0x260c1a487410f12 0xc3c2c48b0d198e)))) (q (q (q (w 0x68c3148abb08da 0x23c5978655034e 0x103c2948cd315f2 0x1d9c2808ca30b12) (w 0x1a243b5440f8aaa 0x26dc32ac7410a53 0x14ba55dc0131382 0x2d3a297c163110a)) (q (w 0x2aec5d5c7611756 0x46c2c4852f011e 0xbbc17e840f078a 0x14be1d2849105f2) (w 0x89c1198adb13c1 0x132c14f80fd069a 0x1acc37649e18992 0x17bc314879b099e))) (q (q (w 0x23c63789830eba 0x2c34660897f10f2 0x1d9c2808ca30b12 0x58c207852f0aaa) (w 0x334c17e82ef0586 0x328c2aa849105f2 0x14be1d287670a02 0xc3c5d58c6f19a1)) (q (w 0x219446b840f011e 0x334c17e82ef1896 0x328c2aa849105f2 0x16241d287670a02) (w 0x14bc66f83ad0a5e 0x324a207cae90b12 0x2892248c4e900a6 0x16cc0f2849115f2)))))))) (q (q (q (q (q (q (q (w 0x276c29d84708a5f 0x231406e85130862 0x29a23cdc4c70992 0x324e2c48a698a76) (w 0x13cc58886bb12f9 0x1d0428689790f12 0x22e44bf898301ba 0xc3c1a58b0d01fa)) (q (w 0x324c5128cd1965e 0x1d9c248879b0a5e 0x7942d985890a02 0xe761ce829a8923) (w 0x27844ed452f82fa 0xfea3cdc30f120a 0x107a4f0c0850106 0xca42488c938716))) (q (q (w 0x12461e281e50e66 0x143414e870519ad 0x3746344cd38502 0x124466ec86119af) (w 0x3e40be44918b12 0x2be40ac839f052e 0xbbc1e281e5011e 0x14ec4ed4ce385fa)) (q (w 0x29a4668479b8f36 0x14041948ce30832 0x1e6c17e83c503ca 0xe2c66e858905f2) (w 0x1ccc194849105f2 0x335c45b44918b12 0x14a2248c5890922 0x374294c50d0e0a)))) (q (q (q (w 0x312c45788ed0f37 0x22ca248c5890922 0x103c248892f0f36 0x16244c383a514ca) (w 0x1acc37c43a59902 0x289c0be440f8f12 0x31da248c06502fb 0x1e6e280876710fa)) (q (w 0x276e3e388590fd5 0xd2c04780fd1909 0x10541ec83d70afe 0x5e41878ca3160a) (w 0x1d9c28085d3078a 0x1cb43598c968aff 0x2f04456889f0f12 0x1c542984a2787b6))) (q (q (w 0x15ec2bc8cb714cb 0x15ec5ea85ce8af7 0xc3c3b5867b144e 0x50c2ad8869006a) (w 0xf140bc8031005e 0x1ccc3b38ca30ba6 0x16242bf83810a02 0x12e45ea457f9972)) (q (w 0x22b41ed857b0b9e 0x50c2ad857f0e82 0x32e4018802f006a 0x174c1e2873302f2) (w 0x21d43b385011946 0x15ee3cd83a51972 0x14b42bc87290bf1 0x30a42798897053e))))) (q (q (q (q (w 0x21c44d886101ba 0x159465c8031006a 0x140458287330af6 0x19822bdc3a50ece) (w 0x2f0444f457f8e5a 0x1bb435988970afe 0x228c434830f09aa 0xd444d888910ea)) (q (w 0xbfc1618cb90066 0x176c14f4a2785f2 0x289c2bd4a69912e 0x1fa2bdc3a50f36) (w 0x32b44a749db93b6 0x15ee2bd8589161a 0x13c513c22704dd 0x15ec6568916960b))) (q (q (w 0x142a2bdcc810b12 0x1942974c779956 0xbfc1d6841b15f2 0x133426386fc8a5f) (w 0x106c0be806515f2 0x27aa0bec3ad05fe 0x19ec3b5852f0e82 0xf6c2c4817902fa)) (q (w 0x328c1d682ff0836 0x1bea0bec7670a02 0x1d043c4876b0d66 0x5f424488f109da) (w 0x106c1ed85891896 0x140465183ad05fe 0x186c37e417d8ece 0x1e2434f81430d66)))) (q (q (q (w 0x22b453f81790e82 0x2214447802f10ca 0xf6c1a580fd02fa 0x140465182ff0836) (w 0x1624625830f0ece 0x1c14510417d875a 0x162433d876b0913 0xeb42488af88a5f)) (q (w 0x4c32a89c08923 0x1624297849102e2 0x5f43b385011946 0x27aa0b8c3ad02f2) (w 0x16240b889e50caa 0x14046518cc302fa 0x2aea0b8c3ad0ece 0x32c20bcc17d0b12))) (q (q (w 0x323c1ed83ad1756 0xbbc17e817907b6 0x1d9c2808ca302e2 0x13d451b417182fa) (w 0x143410b820709ee 0x312c46f4179983a 0x1e620b8c1710b12 0x5bc38a81430c26)) (q (w 0x22b41ed839f0742 0x29fc140876318de 0x2214447802f10ca 0x328c1d681710062) (w 0x162462587670a02 0x16245868b4102df 0x1e545cf866082e3 0x331c11387270dae)))))) (q (q (q (q (q (w 0xe040b881e30692 0x1d9c2808ca3083e 0x25d46608879061e 0x170c586896f1896) (w 0x16240b78cdf078a 0x1e643938cc682e3 0x260c0f18b2f0bde 0xbbc17e808f18de)) (q (w 0x25bc2e1817105f2 0x5bc66f897510f2 0x2c344c3857b074a 0x2d1c1d2899d0b12) (w 0x5c606e8be482df 0x5f62c48013117e 0x218453f80dd19a5 0xf142c4817d110a))) (q (q (w 0x144c219817882fb 0x218453f80dd0cc6 0x21a4442888d1106 0xca40be82f919c6) (w 0xc3c5de85890a02 0x5f40b888c482fb 0x22e20bec99d0b12 0x12462c48b0d02e2)) (q (w 0x5f42488cd71181 0x5c4470417d8b12 0x261c0be8c4b115e 0x16240b783a50af6) (w 0xf6c5e7416f968e 0x5f6637893282e3 0x24641ed8b4b1251 0x24643b1817d161a)))) (q (q (q (w 0x15ec2c48a7f161a 0x5bc492891f1236 0x32fc469417d9902 0x5bc48b830f02fa) (w 0x15458e416f9902 0xe9606e8c1c82fb 0x5e2248c6d10cbd 0x1cc444b452f8cfe)) (q (w 0xc941ea83610af7 0xc40198b0d10f2 0x5bc3cd85891972 0x19563a087708c27) (w 0xc943b182810741 0x1e6e3978b928d3f 0xa6a432c0550295 0x326403282a1175e))) (q (q (w 0x16cc4ba887912de 0x162458683d5078a 0x1a7e34f8a7e91bf 0x1a7a48fc9b712fe) (w 0x5e245fc8b9117e 0x330433186550d1e 0x21dc4b9898311f2 0x14ba0bcc58912da)) (q (w 0x241406e86550d1e 0x267c4f289eb118a 0x2892297c4bd1116 0x25d4635488b91be) (w 0xf541ef8b0d118b 0xbbc17e841911bf 0xf142c481e51116 0x1cac0f18b4e924b))))) (q (q (q (q (w 0x23c671896f02f2 0x170c0b185010652 0xdb445f80dd123e 0xbbc17e88df124a) (w 0x162444582ff05f2 0x1a7c43c4179878a 0x237c1e28179110a 0x162444582ef05fa)) (q (w 0x78e087829e82f3 0x1e5a34fc36d0831 0x1a7c297872b0ec2 0xf140bc84cd12ea) (w 0xbe417782fd11be 0x16240f2888b05fe 0x14be2c48b0c82f3 0x5bc309898702f2))) (q (q (w 0x5e636a86fc82df 0x184e018802f15dd 0xcc456872b06c1 0x38c634469f8062) (w 0x15f42bc879890f3 0x222e38c87988afb 0x22fe2c48c4b1661 0x237e398811106b5)) (q (w 0x3204574816f117d 0x202c42887ee82df 0xee41ce81808fdf 0x2174427439d80ca) (w 0x202e24386c5104a 0x54c00887a70fc9 0x2fc0c680e50f4f 0xe5452b832d03f2)))) (q (q (q (w 0x1d1c187834b0726 0x22fe2cc8b0c8fcb 0x1f9658685910fc9 0x291248fc7630741) (w 0x54c1cc492581a2 0xc04178808e92df 0x25d607c818285e3 0xcb40fe8667146d)) (q (w 0x1d1c188870f0eda 0xcbc07280d10a0a 0x7f62d185910622 0x1c02282c70b0c81) (w 0x2c457a499f89c6 0xe761ce8af8936f 0x270620f813d0c49 0x1940c0849302c1))) (q (q (w 0xe741e2808313cb 0x28961e28cb493d7 0x25ea53fc5991995 0x22644d689610fca) (w 0x2cbc1ce816314fe 0x29fe0b7898713d6 0x25c455dc21917e1 0x2bbe33d8b3311f2)) (q (w 0x209442e88450bc5 0x1e240c886b7090e 0x16442d1834b194a 0x1d04577897f0caa) (w 0x260c4b68973061e 0xe7433d8a31129e 0x17f451289eb165e 0x103e3a0840e904b))))))) (q (q (q (q (q (q (w 0x3140bf814d0729 0x67c4e0817e92e7 0xf1414e82b7011e 0x2cbc4128ca50bb6) (w 0x25cc52b482593d6 0x2094188874712e7 0x261c1e2816f14fe 0x1e7e2ed879e904b)) (q (w 0x2c0a4e0c6b30c9d 0x209420d49eb818a 0x3262412c987078a 0x10541ea83df13ca) (w 0xf140b7882506da 0x10dc2304825930e 0x20964d1882493cb 0x106a4bac06512e9))) (q (q (w 0x261c1e2816f073a 0x1f9406e88bc873b 0x1e9400847e594ae 0x2ef43f28b3e8f4b) (w 0xe74187882502c6 0x289606e8a568fcb 0xe743f288b7129e 0x32621cec9a3104a)) (q (w 0x1ea23f2c3c512ea 0x25d618a8313042e 0x5bc41287e50835 0x261c1e283290a02) (w 0x1f721cec9a3073a 0x41c3f2c01116fe 0x1f363e6807e904b 0x2cc223bc44f08ed)))) (q (q (q (w 0x169c43c439d873a 0x1dba1cec39d10f3 0x18b43274a7f984e 0x2a2257ac6bb15df) (w 0x132c5b94a898062 0x4ee017813a967f 0x114a5a0c2b918c5 0x10b42284453885a)) (q (w 0x1156216845488a3 0x17ea2fbc4cb0bed 0x133436e45fb8996 0x111621584448dbb) (w 0x932265c4cb0bf1 0xcc124424d8066 0x17e626686da8493 0x45a125c0330495))) (q (q (w 0xc408941178062 0x46601881188227 0x13ba08ac0310229 0x131c27844ef898e) (w 0x1660178058898f 0x16a02bc02f00ad 0x13345c3405b805e 0x41e0148106899b)) (q (w 0x137a084c0290211 0x12fc26d44df897e 0x112e016844a89b7 0x122226c02d0899) (w 0x9c0254049804e 0x136013804c8097 0x178a220c4230881 0x130c2f244f18986))))) (q (q (q (q (w 0x179626286c88bc7 0x1372362c4c50d89 0x131436344dd897e 0x13e621384f88d8f) (w 0x8ea11ec02b0479 0xac11f423b8056 0x1b2618b834a847f 0x30ea36dc32516a1)) (q (w 0x241447f4b4f89fa 0x24161928b0a91ff 0x2b8253ac02714e9 0x2345934ae195f6) (w 0x2bee2148c2a811b 0x2d8a405c4c51015 0x12fc4114b0b864a 0x2c9e0148c229047))) (q (q (w 0x2caa5a8cc831929 0xc45754b2b86e2 0x1eae3d5801095d7 0x1fa008c7af0021) (w 0x1f1c03f47af8f96 0x1fe3e7807e8f8f 0x13e2243c82b090d 0x20f427c47cb9072)) (q (w 0x13e641d84f88f9f 0x1f1a3a9c85b0ea5 0x21743e047c790b2 0x1f5642e87d48f83) (w 0x210240ac85d1029 0x21743d2482b90ba 0x20e642e8b548f4b 0x1d4a3e5c85d0f95)))) (q (q (q (w 0x215c40e475390ba 0x1f5e42b87d6903b 0x1fea3efc8570fbd 0x215c27c47fb90ae) (w 0x1eae42887aa89f3 0x20d23ddc84b0f75 0x212c40c48359096 0x4642580109033)) (q (w 0x121a03fc84b00fd 0x20443de44879096 0x1f1640887c48f7b 0x1fa23edc8110fb5) (w 0x20443f847e99022 0x1fde40887f68fe3 0x203a3ffc8110ffd 0x10ac009480f9022))) (q (q (w 0x122e24580128857 0x4a217c42f0025 0x10840094495892a 0x10b621680128843) (w 0x4a408c8810025 0x26f4009483b9342 0x126644284988027 0x1132225c4250895)) (q (w 0x1304225444d884a 0x1136260844c8897 0x114a41ec88f1345 0x132422844538992) (w 0x1156264845488a3 0x10b2210c8830841 0x94408442d806a 0x2046446883a8993)))))) (q (q (q (q (q (w 0x2d3a24cc88f0931 0x227c4d9483b8eb2 0x212e44b89aa9083 0x232009c8a90025) (w 0xee4585408d810e 0x215e3978a8290a3 0x21663d48695104d 0x148242dc83d011d)) (q (w 0x220638d885d8856 0xd2a442c30f0691 0x1c6c290488f861e 0x23c0ac839e9343) (w 0x1a2448649a395f2 0x26ce318870e9357 0x20b43d687cf0f62 0x1c5458449bd8bba))) (q (q (w 0x2c2e317870e9613 0xeb417782fd1345 0xc4c18a87a89347 0x14427580b4969f) (w 0x14ac396845296ab 0x1d942c34b63853e 0x2dfe17f841a96e7 0xd5c1ad872f0495)) (q (w 0xe0420a4b87864a 0x42c5c34b9385f2 0x2e4c20a82ef1832 0x2e1e1ea83ad06da) (w 0x10845cfc8111489 0x27c3d9884c9757 0x1dbc0c5856909e2 0x1d0462e84030802)))) (q (q (q (w 0x308e1dc8a70975f 0x3f40a182650289 0x1c02132c227069a 0x19fc5554c2b89da) (w 0x1c5c28e4c3b859e 0x31ae0ce811898c7 0x320648188fd1489 0x9825e9c31717a5)) (q (w 0x20c1854c83842a 0x323e1688400990b 0x27ea64ac22b0691 0x1cd464bc7210e46) (w 0x32b618c8c949947 0x1bba64ac3171929 0x8545f54cb185b2 0x32e6217852a996f))) (q (q (w 0x330626087d10899 0x330e115820504b9 0x1df2663c2d50ddd 0x10e42894ccb8e22) (w 0x334e2ed878a99a3 0x2c9a66bc0fd16c6 0x334c2954cdd8456 0x338e2c585e299bf)) (q (w 0x3372672c84909e1 0x33543c44cdd845e 0x339e0238bc499ab 0x2cc2674ccdd0691) (w 0x33a43644ceb97ee 0x2b5c0834ce9862e 0x227a56bc0bf02a6 0x1acc32c4ced8cba))))) (q (q (q (q (w 0x323c5744cef8f12 0x33ce64b873699e3 0x60267acc8f1229 0x200c13d4cf782c2) (w 0x33ee3378cf98022 0x10ba67ec627135d 0x33fe14f852b006a 0x2b4a680c4d31555)) (q (w 0x1b12681c40705be 0xaac337807f10a6 0x34163a687890736 0x9ea683c68d17e1) (w 0xcba400c1531002 0x14f439a4d0981ba 0x343606283429a17 0x1df4687c7190681))) (q (q (w 0x344e27b850c9a23 0xa5268ac7230e6d 0x30a02ec2d300ba 0x972061c4f70202) (w 0x18d41014d178076 0x1045934d1984ea 0x198268dc12b024a 0x98268ec72d089e)) (q (w 0x7140954d1f808e 0x17845554d218082 0xf1c5914d238bba 0x342e3918d0a9a4b) (w 0x1942693c43717d1 0x1e22694c2330c5a 0x10bc38e4d2b8d76 0x34be35b88389a5b)))) (q (q (q (w 0x348a698c6470495 0x2492699c4d709a2 0x24960e48207042e 0x20b269ac6b30dd1) (w 0x190a69bc58b0b2e 0xacc2fc4d39886e 0x34f61b787369a77 0x34fe06880e5146d)) (q (w 0x350632b82bd0491 0x92a6a1c74d1a55 0x166c2864d458576 0x1c8c5f34d4781ae) (w 0x71c0dc88e897cf 0x352e33985f89a93 0x20da6a6c2150c81 0x354626f8d4f8f62))) (q (q (w 0x354e26e87a3105d 0x2afa6aac2110669 0x9c0934d57944a 0x1a945694d598052) (w 0x34f63928d3c9ab7 0x357611380fd06c1 0x107c20c83df1831 0x35861088bb29abf)) (q (w 0xcea6b1c4ff0e39 0x359e1e18d6586c6 0x35a635b867d0dd1 0x35ae27a858b0a19) (w 0x35b633e862f0c81 0x20d626d88350ff9 0x2e226b7c6bb0f0d 0xf1c6af4d7187be))))))))) (q (q (q (q (q (q (q (q (w 0x35ce34588269abf 0x19146bac43d1071 0x18ec2874d779ada 0x86c3d284f70e1e) (w 0x35d45f44d798412 0x1e926bacd791ada 0xc7418f850f087e 0x1e226bacd750e1a)) (q (w 0x35f63a68d7b8d7e 0x1bbc37484d31a5d 0x18c4655870e9a5f 0x17843c54d7f8412) (w 0x35fa6c1c74d1b03 0x10a43874d7f863a 0x130c3c34d85884e 0x2fc3d34d87898a))) (q (q (w 0x36260c5878a8f4f 0x362e3a681910f15 0x4223d3c5750f4d 0x363627b87e58fca) (w 0x13d42c585dd0aed 0x35d66b58d749b1f 0x364627a85690a19 0x6c46c9c1910249)) (q (w 0xb740e184069b2b 0x3666512893c9b2f 0x1d346c48d8b0249 0x366e42284f09b17) (w 0x100a6cec2cb0801 0x37449e4d9f8362 0x1f243a68d749b43 0x108c2874d759ab2)))) (q (q (q (w 0xc846b24da3884e 0x36966c884f09acb 0x36a63a68da78f16 0x5442c98d910aed) (w 0xc846b3457789ea 0x35e44228da89acf 0x1fe26bccda30e9a 0x143c11f80230f4a)) (q (w 0x35e43868317063e 0x1bb413086bb03ee 0x368c6c58d5904be 0x28404f8d2100e6) (w 0x33926bcc0410256 0x36a66c88ce58f9a 0x36ae3d688430b55 0x128e28684a30a1d))) (q (q (w 0x183a6d6c2df080d 0x26ca6d7c4bf0986 0x26ce41687b1063a 0x36c61e683cf11a5) (w 0x144a6d9c2df0801 0x36b26dac49d0936 0x13143764db78362 0xc841c64db9897e)) (q (w 0xcf26ddc3410686 0x236a6dec32106c6 0x4a26dfc3c3079e 0x19426e0c029004e) (w 0xc5c4a946358c6a 0x11c12e4dc39b0a 0x371e15487889b8b 0x37266d88c8f1b7d))))) (q (q (q (q (w 0x1ea43e486b9104d 0x6412f46b98f4a 0x128c6d54dcb84b6 0x36ae6c8850d0947) (w 0x1f226e6c1c10805 0x34be3778d2f09b2 0x36ea6e7c1bf0c21 0x8243204dd1818a)) (q (w 0x37566a484069ba7 0x375e16a82df1235 0x182c4c785db1561 0x26646df81bb0b36) (w 0xf0c5eb85fd1baa 0x17ac4c74ab1879e 0x36cc4cc89910c4e 0x1ba426786b31562))) (q (q (w 0xf3433d8dd70dde 0x2f5c3be87790786 0x2ac65eb877c9333 0x1e924ccc9991b31) (w 0x48c3e48261040a 0x36dc6ce84070386 0x375c43188dd11c6 0xf341e78dbf1b62)) (q (w 0x35d2091c77d0786 0x1d346c38d791b46 0x21346d38d7d1b16 0x35646be8d790f66) (w 0x35d63a68d871b16 0x3146e48d0f0245 0xf4467a89388247 0x48c49e4d798792)))) (q (q (q (w 0x37406b80cb01b6 0x2ba2091c9991aea 0xf346ea899985a2 0xf0c4c385fd079e) (w 0x369e6478db09aeb 0x369c0dc89990811 0x14ec4c74999879a 0x349c4c484e70c56)) (q (w 0x265448d8991042a 0xf341e18d751332 0x189a48dcbd70efa 0x246c6cc499589ce) (w 0x37243be491b8246 0x35e43be499997ae 0x3745eb899911aa 0xa4a48dc91b01ae))) (q (q (w 0x1f14162827300c2 0x348441c882d0f92 0x1e2a139cd590b16 0x18bc28682731b56) (w 0x190421e843f0e12 0x1d346c3821517d2 0x356c5748da31b16 0x3412139c7810cf6)) (q (w 0x1c2431789b3029e 0x17421e843f0e16 0x8545f48b810c82 0x9cc2bb8d5b15d2) (w 0x1d346c387810cf6 0x1766d18d591b16 0x9ce02081b70255 0x261a3e2c4e30c4d)))))) (q (q (q (q (q (w 0x1741e18dc917ee 0xb4c130405d9b32 0x24f40628d109333 0x35e446a4d0581ba) (w 0x37406b8d051b92 0x2afc091891b00ba 0x136a02ec893160e 0x1ba437782ad1806)) (q (w 0x17602e80128247 0x1ec427b80cb0a1d 0x1a2c33e863d105a 0x32c07f81249237) (w 0x300e345883881ff 0x259a682cd6d1aee 0x8fc12f4d7586c6 0x35e616889309aef))) (q (q (w 0x369e13081f704bd 0x36ae01d821b04c1 0x17a4047806519ed 0x17ac3134cf78bde) (w 0x36fe0e187ae9b6f 0x37261f083630831 0x33761a48cdd0695 0xd8c20f8d710831)) (q (w 0x375635a864c9ae3 0x2b225acc72d16b1 0x24745554dd780ba 0x2aaa6ecc92310d6) (w 0x374a6edcd591b46 0x2ef44394dd38c62 0x377e18683409bbb 0x378621384230a15)))) (q (q (q (w 0x378e25f84c30c0d 0x234a6f2c68f0ed5 0x30626f3c3c1077e 0x1e226f4c41511be) (w 0x40c0944deb8d6e 0xd8c6194ded8366 0x23a41e5892a9bdf 0x23b41e5892e9be3)) (q (w 0x22844da8aaa9be7 0x362c278878a9beb 0x178a6fbc839108a 0x137430886070366) (w 0x2f9441c8831108a 0x142a6fccd6b1a42 0xd8c5a34dfb89ea 0x203640682ea9bfb))) (q (q (w 0xe526ffc3171781 0x129c3d488270ade 0x1db406480d9040e 0x1d1c52b832d161a) (w 0x86c5f44e018622 0x6246c64e03887e 0x10dc5e68bdd0a1e 0x362408181249c0b)) (q (w 0x35ee6bd8aaa9c0f 0x14c2704c2ff0739 0x28c46eb4e0b8892 0x1c3427b896e9c1b) (w 0xc7c0a9839692df 0x1f343f3896f0e1e 0xc741cc43979ab2 0x19a46e8839692df))))) (q (q (q (q (w 0x1d1c399847f0cce 0x376a23fc5910b4e 0x23745554e0f9022 0x37447074e1190c6) (w 0x168c2c8873308fe 0x11fe6cb8d9d1b3e 0x36c3d4815312dd 0x19a43f383970196)) (q (w 0xe5e3d787cd0cce 0x248c435891d1bb2 0x168c2c885a70e8e 0x23741cb8e108ccf) (w 0x11fc1e588e310c6 0x365c6ce8d9f0cce 0x168c2c885a70e8e 0x209c31887a8872f))) (q (q (w 0x38341cb898688ff 0x375c70686971bae 0x8a413c8202872f 0x13dc31e87a904f3) (w 0x144c701870d0e12 0x9e2333cde10a1a 0x1ea418e82090c62 0x378433380cb01b6)) (q (w 0x18f404f826084f3 0x199e02085130256 0x375c3a383970edd 0x23746f78dc2872f) (w 0x24cc17f8a0e92df 0x283e1b18dc9083e 0x2dfc1f18cf71329 0x258443a895b12ae)))) (q (q (q (w 0x258c46b891712d2 0x6245ee495b941e 0x40c1a54969979a 0x25a44ad8995862e) (w 0x283e317863e92d3 0x368c6ac8e0512b5 0xbfc2738cbc92b7 0x278c4f489c313be)) (q (w 0x37266ed8dd913ba 0x374618b807d19b9 0xf8c5978cf7149d 0x278c47189e916fe) (w 0x376425e888d13ba 0x25a44ad8dd11bb6 0x361c6fb4b7f9b46 0x2dfe7018da316fe))) (q (q (w 0xe5267bc2a91015 0x140c4d94187830e 0x368c005820917d2 0x1ea40208c548a07) (w 0x209c2818b7f12b6 0x380c6d18d591bee 0x32544ac45039bce 0x22344f18d7116fe)) (q (w 0x164428184bd00ea 0x1a5434187470b32 0x1d651886971bce 0x376c6c58df912d1) (w 0x368c6ac882704f2 0x143427a86671bce 0x361c3268dc884f3 0x131403d807d1bc6))))))) (q (q (q (q (q (q (w 0x13d421b82790982 0x143428986670e12 0x1a0c34b874700ea 0x29ea03aca310d2a) (w 0x7346e0407b8e8e 0x35fc3d4806f00ee 0xff441c88270fda 0x3144b780db0196)) (q (w 0x25640a68b5280df 0x278c4718d7102fe 0x164403784bd111a 0x1a5434187470b32) (w 0x1be06286971bce 0x1f615682a904b5 0x1d1c518806f0edd 0x1c3a037c07b00ea))) (q (q (w 0x9e618f807589ee 0xe5c518868900dd 0x19a41c9406f9bae 0x1bc44943978e8e) (w 0x61e0c3840280df 0x12f60c481910c15 0x2cba037c06f160d 0x130620c841f05fa)) (q (w 0x1db2281c06f1b31 0x25041888e01072e 0x140c44889a513aa 0xe5e0378dd70e8e) (w 0x230c45a81fd1619 0xe5c46388bd10be 0x1be55f8dd700de 0x143a0fec62f1a99)))) (q (q (q (w 0xbf4538439789ee 0x199e2cc876e8a07 0x31ba461c59918dd 0x5446c7495b8b4e) (w 0x19ae335870e92d3 0x13024b7c321067d 0x16443b744c1877e 0x54c3f4882c94e3)) (q (w 0x1fa61c983950cd2 0x2dfe31f87090a15 0x350432e4c55886e 0x1a5c6a6465d8e42) (w 0xbfc1df841e992b 0x1576391855c9a83 0x35fe17f83c50835 0x149a6c5c23304bd))) (q (q (w 0x17ac53e4d8f8e2e 0x37260788c429b33 0x374622088150f6d 0x379e18c831b0f49) (w 0x37de10a82d5176d 0x37e6190836706b9 0x2e6a0fec68503f9 0x32641ac835b048e)) (q (w 0x1c1c3c44b9b86da 0x381606a832e9c03 0x383601d80d30255 0x44a709c4450a35) (w 0x1f442254e15832e 0x1f46327864d0462 0x209a70bc2190c85 0xcc270cc44b103a))))) (q (q (q (q (w 0x385e10c8e170e16 0xcea596c3251659 0x260270dc3230766 0xc1c5ca4e1d8e9a) (w 0x387e1118330972b 0x112a141c2b50505 0x100a710c7a51036 0x1d1c4b34e23836a)) (q (w 0x153c28f4e25929e 0x38a638d851c9c4f 0x38ae28e84b30889 0x1c72716c1bb0249) (w 0x28645934e2f89f6 0x385e06e8e169c63 0x107a719c7570ef5 0x153439a4e358606))) (q (q (w 0x1d642da877c9c6f 0x38ee34686e89c73 0x1cda71ec4d50dd9 0x165c69f4e3f870e) (w 0x1c3466e4d3f8b16 0x390e10c8b809c83 0x1e1a680c4d91a01 0x16d428e4e458e96)) (q (w 0x3926076833c9c8f 0x2aaa725c43508bd 0x1d246914e4d8e96 0x393e35d8d2b0f1a) (w 0x2d3a728c4fb0a35 0x19f46b94e538876 0x395616784069ae7 0x393272bc219126d)))) (q (q (q (w 0x4640a44e4d8e92 0x1c6c0d388de9cb3 0x237e14f852d189e 0x1bb272dc1a50225) (w 0x12cc2234e5d8c06 0x14b472d85269cbf 0x398626a860e9cb7 0x3592445c88b06b5)) (q (w 0x10c431f4e63877e 0x3c461a4e6588e6 0x399e1ba873a986b 0x29b2734c6bb1829) (w 0x13545ad4e6b8376 0x1afc35b8aaa9cdb 0x39c63a1876c9cdf 0x30ee1678c3b1556))) (q (q (w 0x1e9233fc67f1ce1 0x1f2410b8207062a 0x39ce10c825a9ce3 0x209a70bc4371c2d) (w 0x1c0c3b54e758d06 0xdcc5504e778c7e 0x65c0cd888a86e7 0x2a863448e429117)) (q (w 0xcba73cc5050659 0x1ebc3d28b4f0192 0x3645a74e7b8f92 0x147273ec335065a) (w 0x1c0c31f4e7f8b12 0x3a0e0d481409d03 0x3a1616e81c90811 0x2aaa743c5450e79)))))) (q (q (q (q (q (w 0x180462e4e898392 0xd24128832c9d17 0x129c2c688269d1b 0x1dba747c76f0eda) (w 0x3a4e2c68e918e8a 0x100271fc7231c7d 0xd32746c30f1d1a 0x31c3d44e959bce)) (q (w 0x3a6606581269d2f 0x3a6e06580db0f49 0x3146ef4e9d824e 0x2a9e0798aa69d3f) (w 0x3a863418209146d 0x13ec29b87231cb5 0x3a962cc860a9d47 0x1c5c08981a30f31))) (q (q (w 0x3a9e2f58527053e 0x14b2514c37b1451 0xd3432880fd0892 0x3aae12981269d53) (w 0x3ab6117822b1489 0x1db2757c6971231 0x1dc2758c7430d0e 0x3ad62858eb38e0a)) (q (w 0x1e7427685ef011d 0x2643074eb78dfa 0x3a043b64099813a 0x105c44584cc9d03) (w 0x3ae61f0872b0832 0x1bba65ac1dd1969 0x59a75dc09b013a 0x1a747194ebd82ae)))) (q (q (q (w 0x12ee25d817e9d7f 0x1962760c1d1011d 0x7847604ec38d96 0x3b1610c86449d83) (w 0x190a763c20f0f51 0xcba764c32d0e16 0x2d3c3d28ecb819a 0x2962766c20f0446)) (q (w 0xa9c3274ecf8e16 0x1fec3d74ed18552 0x52c0cb81469da7 0x2c661b88b189dab) (w 0xcb2625c59b1895 0x204c2204ed796ca 0x1cbc5cd48138f42 0xcb4383876c9737))) (q (q (w 0x87c76dc6971db3 0x16542d48e749dbb 0xc4c5b287a90eda 0xcb406680df0e0e) (w 0x16547484e75866a 0x168406a8c688b2b 0x1cc429c8a9e9d23 0x42c1af4edf821e)) (q (w 0xc0c1798c99011e 0x18bc23f408f8702 0x11fe26a860686bf 0x209c3e787490e1d) (w 0x163c2ee860a9dc3 0x246c27a850e9dc7 0x1c2431f4ee58c7a 0x39e2774c50f1dcf))))) (q (q (q (q (w 0x1a0c3b64eeb843e 0x3241984eed8e86 0x29ca777c219062a 0x3aac1a64ef18796) (w 0xcfc1df838c9d57 0xc9c696438d8682 0x84447b43278932 0x149c29f81129de7)) (q (w 0x212c2f587290a62 0x3bd624c842f085a 0x10b401887291485 0x358a521c4931096) (w 0x4a6b1c75f0e52 0x334c2c34ef78eb6 0x2e9a77cc4f30e0a 0x2bdc1ab4ba7832a))) (q (q (w 0x2a0e2168a8286af 0x231a57bc741188d 0x9b277dc0e301aa 0x522056c269015a) (w 0xf4095426980b6 0x67408a4efd81b2 0x7e41528a449dff 0x11c2780c1c90726)) (q (w 0xc5c1a84f03888e 0x3c161e58ae886a3 0x1f22783c3cb0685 0x1b543cb4f099b02) (w 0x3c361ea84169e17 0x1c020abc57502ad 0x10ac28d457589d6 0x3c46407882c9e1f)))) (q (q (q (w 0x3c4e4c982d91259 0x3c564c782d91251 0x1df278bc4b5088d 0xedc1d14f198b12) (w 0xcf278dc75b0646 0x1d1c55f4f1d876a 0x3c8636187889e3f 0xd62791ceff06b5)) (q (w 0xd72792c24107e2 0x147a793c0310066 0x3c7c3b64e2b9c56 0x3ca610f83329e3f) (w 0x1a34795c21f1701 0x105c1f18ec09e5b 0x1d043c34f2f883e 0x3cce0d385309e63))) (q (q (w 0x28da79ac05904d9 0x3a3a79bc4350876 0x135c3074f399dda 0x135c0e486109e77) (w 0x2b60568f349e7b 0x2afa79ac4450a41 0x3d0619d8f3f8646 0x149a626c3c71899)) (q (w 0xf1c48a4f438e36 0x9041f383589e8b 0xd42284f47864a 0x1c6c1a9853088a3) (w 0x3b961078ee486a7 0x252a7a4c67b0dcd 0x3d16344868d1e8a 0xb2634682c90dd1)))))))) (q (q (q (q (q (q (q (w 0x3bfa70cc5dd1c31 0xc941ac4eff8e62 0x10dc2874f4b87aa 0x69c2c084ca8a1f) (w 0x3d3638f8bce8b03 0x3d3e21d82230c85 0x3d46041804f1cb1 0x1f4a7a9c6a10ef5)) (q (w 0xa041d34f55802e 0x3b5676a81189eaf 0x14327acc5790bf5 0x112c6ea4f5b8b4e) (w 0x13dc3d88821105a 0xd42294dd589ea 0x115601a845488a7 0x224a7aec0ed160d))) (q (q (w 0x20c0464f5f81e6 0x3d866ad8ae8811b 0x140a660c02d1981 0x1c8432f4503878a) (w 0x1c863988bf28cbf 0xd4a5f9c72b1e49 0xc6c06143538e2a 0x346618e8d188187)) (q (w 0x38124b4c75112d1 0x1d145384f258622 0x222e1f9888a94e3 0x2bca5c2c5431709) (w 0x219c6404af39e4e 0x38464718e109903 0x36324f1c9e31be9 0x108c4094d8d8052)))) (q (q (q (w 0x37d62618e189027 0x2eaa691c4c31a45 0x1d442bb4bab8992 0x1d462138e408aef) (w 0x340270cc02b1d59 0x13147374d01897e 0x34ce2618d329c83 0x1ae2737c4231e6d)) (q (w 0x130c6d446b9898a 0x48e6dc81229b53 0x30ea6bdcd871af5 0x108c4d94c3b85c6) (w 0x26f626189bc9367 0x1ab6356848f0d61 0x1ac601980350cb5 0x2a0a6dcc761157d))) (q (q (w 0x32c0614ead8e5e 0x222e395888a8187 0x36325c2c7311709 0x10946fa4d8d884e) (w 0x3cde06b8f5a9beb 0x2d1a091c02b0245 0x36144de4f5b8642 0x3d8e7a68734937b)) (q (w 0xd325b9c15b16e5 0x2f027b2c30f0466 0x3146214f6796d2 0x276e4ed81ca9ed3) (w 0x20827b5c36d06b5 0x35327b6c04b0f7a 0x81c3d44f6f8c5a 0x3b478e4f71842e))))) (q (q (q (q (w 0x1a542c68aaa9e3b 0x1d047768b790ede 0x3dd62ce87729ee7 0xc8c5394f778d2a) (w 0x19d448f4f79876a 0x3dee13f829a923f 0x1dc27becbe712bd 0xc8c1a04f7f8d2e)) (q (w 0x3e0e03f88529f03 0x4a27c2cf3f0681 0xd027c3c1c50082 0x1a743c04f899342) (w 0x56e0ad81809f17 0x1dc27c6c4371dd1 0x13ec7094f8f8b32 0x3e4e22985309f23))) (q (q (w 0x3e5637f84af0df1 0x1432149c8230525 0x1714558482389e6 0xf5e1eb839e9563) (w 0x17743c386e10c0d 0x7146914f978e96 0x1b8435f86110c0e 0xb841668d229f33)) (q (w 0x3e760658d129f37 0x14327cfc0db1c05 0x3b941984fa181ba 0xcc2772c0dd1c3e) (w 0x16c0a14fa38a0a 0x3e9e06f8b4e9f4b 0x30e27d4c3230679 0x12e43be4fab808a)))) (q (q (q (w 0x15642284fad8ef6 0x1a243224faf8a8a 0x252469589469f63 0x252416f88f49f67) (w 0x3ede3ad8aa49f6b 0x284650586891421 0x3ee66f080d10f49 0x1e2a159c2b30db9)) (q (w 0x223a633c88f18ce 0x385c4ab4fbb81fa 0x86c21f8fb09f7b 0x3f062cc87729f7f) (w 0xd327e1c5491ec5 0xcea7e2c31b0202 0x60c5984fc786f6 0x3f2e1c28e869f93))) (q (q (w 0x1f227e6c3650675 0x3f3e41c82c705ae 0x2aaa7e8c3cf1661 0xddc5624fd385ae) (w 0x936323824c9fab 0x3a9a7ebc21904b9 0xa9c12e4ea78e52 0x37be0798dee9fb3)) (q (w 0xd3a7edc53914f9 0x10dc63f4fdd8466 0x1eca7f0c5991fbf 0xedc19e4fe38392) (w 0x2ff61918bfc9fcb 0x3f9e2e283bd0f01 0xcf25f1c73117c5 0xcea7f4c32106ce)))))) (q (q (q (q (q (w 0x2cc27f5c32106ce 0xc845234fed81de 0x3fc674d87c89fdf 0x30ca4bac9751765) (w 0xc8c6054c3381da 0x3fce3ad877e9817 0x8fa7fac0ed1fd1 0x3e9c19a4ed39da6)) (q (w 0x57e0b1815e9f4f 0xd5a7fbc2191f45 0x303277fc3591dfe 0xde419d4ff986f2) (w 0x3ff62d487729ff7 0x10f431f4fff8d1e 0x9ee13d8398a003 0x29121ccc68f0ee5))) (q (q (w 0x1fd4112500383ee 0x44c29847f58022 0x401e3448f8ea00b 0xd5a804c1dd1725) (w 0x13646e7500b81fa 0x403617184089b9f 0xc945ed500f8392 0xf3c7fa4bdb8e62)) (q (w 0x40461d8877a9feb 0xd72809c43717b1 0x172c5985015864a 0x182c24e860ea02f) (w 0x406601a8afc893b 0x2cb280dc42b1ca1 0x13fc5b9501d81fa 0xeec7f94b738b66)))) (q (q (q (w 0x3ede1de8fb69fe7 0x34b242cc20f10b1 0x1b5c420501f8932 0x408e3b08bcea043) (w 0xa6c14386750a05 0x20f40e9428780ca 0x140e41e8af883a7 0x29e2428c83d10a1)) (q (w 0x20f45c44a79907a 0x2e2641e8c4e95f3 0xbc2579c83d15e5 0x20f459542f1907a) (w 0x313e41e8ca49657 0x2cba575c83d15d5 0x20f45a64b2f907a 0x322e41e8c8a969b))) (q (q (w 0x32624dbc83d136d 0x20f45c34c99907a 0x268e41e89a2970f 0x357a60cc83d1831) (w 0x20f46b84ca5907a 0x35c641e8de89abf 0x2e6a5cac83d1729 0x20f42604b9b907a)) (q (w 0x37a641e8ec08983 0x237a75bc83d1d6d 0x20f404748df907a 0x2e9e41e8ba6811f) (w 0x3232760c83d1e5d 0x15a42f1483d907a 0x21342f14c8d8c22 0x40961e88aa49e5f))))) (q (q (q (q (w 0x2ab442550278eaa 0x40ae5eb8aa4a053 0x40b6018803306ad 0x2bfa817c1d30c49) (w 0xd42964aff9d72 0x138437b4eb98062 0xc9438e50318d46 0x40d66608460a067)) (q (w 0x4a2819c7612065 0x8645c1503781fa 0x2cee1928b3aa073 0x40ee2c4842b0a45) (w 0x2afa81ec4990855 0xef41d1503f9e4a 0x410e33d863ea083 0x216a822c3eb157d))) (q (q (w 0x405c00950478482 0xfac1928360a093 0x41362c48bf8a097 0x119e28e84670a41) (w 0x2bfa827c03708c1 0x1b5c3304aff8eaa 0x41462f781148daf 0x308a829cc5b10a1)) (q (w 0x38f2428c8510602 0x14442d4e3d85be 0x3c060da8f00a0ab 0x2caa82bc42d1dbd) (w 0x414a595cf271916 0x1be2829c7610772 0x416637b80b38166 0x1cd251aca35135d)))) (q (q (q (w 0xeec3bd505b8a8a 0x417e1678400a0bb 0x266c4e18ec70f5d 0x13c42d49c3910e) (w 0x41860a2814b021a 0x216a831c10f1659 0x132a832c1e703aa 0x9ba833c5310eb2)) (q (w 0x1c02834c245011e 0x10cc413506b8612 0x42c58d506d9ee2 0x41be66084629637) (w 0x41c61b8824506ad 0x2a7a839c42d11bd 0x76c0a15075885a 0x3b4e0158ed2a0ef))) (q (q (w 0x2c6283cc0b91e01 0x2dc40244b1980aa 0x76c5794b7188c2 0x3c0283ec13f20f7) (w 0x1d6c6964f0181a2 0x4de09b907aa0ff 0x29461b3832114a1 0x1dec2c4867b18a9)) (q (w 0x230c009507b8efa 0x420e0da860aa103 0x2eac842c4390a15 0x2da404f81b50c02) (w 0x1c344ce84010806 0x24f452c8313062a 0x2f92843cac91b3a 0x34fa63bc43718ee))))))) (q (q (q (q (q (q (w 0x31dc693862f0c62 0x86469c4d3f8c86 0x2964385831112e2 0x24964928a569a73) (w 0x24f4844ca57157d 0x10dc10c8d3ea117 0x81c7dc87c89a7f 0x81e0e48601042e)) (q (w 0x27a44898d3f13a5 0x421c4a688ab137e 0x421e6478918929b 0x260a846c28b0801) (w 0x24c2499c933178e 0x85c7804983991e 0x100c5c18a570802 0x423e188874d1e03))) (q (q (w 0x224a848c6df1ec1 0x85c83c509381de 0x2e0c52b83950802 0x25dc188874d0806) (w 0x42564ea89a51122 0x111284bcecf0c81 0x60c6039099896e 0x2a94603c5cb01de)) (q (w 0x421e5e39086954b 0x426e48385391211 0x425429c90871251 0x3a2499d09b1266) (w 0x14e442550878002 0x253484fc893213b 0x425684a8906929b 0x234a850ce8b0805)))) (q (q (q (w 0x8243d450a39b9a 0x238c84788d8a14b 0x23c446888dd10c6 0x373447348f19896) (w 0x3e9e7d3832ca11f 0x212a853c8c311dd 0x25364a690a98a86 0x42ae4f688c31401)) (q (w 0x1eba856cf711f4d 0x26ba857c1ad037a 0x3cea4a6c987129a 0xf448154f3b837e) (w 0x2944756894ca057 0x31bc4c18910929b 0x29466e68b309307 0x4cc19f494d929a))) (q (q (w 0x261c4a689aea163 0xe8415a824a929b 0x34fc4ce50b386c2 0x108440884c91126) (w 0x22c12550b5927a 0x14e485a50b786c2 0x34fc47050b58a86 0x237443188e311ca)) (q (w 0x312c44950b991aa 0x239285dcb31127a 0x23c66e688d511e2 0xd6a85ad0b51591) (w 0x1aec4204d459a8a 0x19ec6ad82df0dd2 0x33c41de875b0ef6 0x323c49450bd929a))))) (q (q (q (q (w 0x41560179054a17f 0x81a85ed0bd1591 0x100c52b878b1e42 0x25e43a68b831b06) (w 0x22544ec89ed13f6 0x24244a682079286 0x2cf285ed0b5217a 0x301c3be4b3d8eb6)) (q (w 0x332c83e805b0282 0x3bc2a783d118b6 0x42fc484405b8b96 0x16e85a90bd00b6) (w 0x16e02d90b5211d 0x42fa603cdcd11a1 0x24248478207204a 0x42d402d8719064a))) (q (q (w 0x16e4d78bcf129a 0x16c812c10f1095 0x1b0c726405b930e 0x1e2c3c681b509a2) (w 0x41f679e860b0c0e 0xcb285ac05b2101 0x1d1463f80d120da 0x166463487070e86)) (q (w 0x27a450989d30cce 0x16c85a88ab137e 0x3a241ff48ab8a86 0x22ac44949bf9d62) (w 0x26413048ab8a72 0x1b04555821905ba 0x22ac42549d39e62 0x2444461909a9157)))) (q (q (q (w 0x24f402d88ab1226 0x239457b89f680b7 0x100c16e89da9157 0x16c4d749138802) (w 0x27a619290b280b7 0x1d6c82e4a138eb6 0x3cc62a888929d13 0x41761928d452029)) (q (w 0x37e254ec3671539 0xd9c190810f1a8a 0x41b67fa908f1a8b 0x7041ff8b171251) (w 0xc84836873111ce 0x16c4a68ff506ce 0x10041e58d78a137 0x35163988d449af3))) (q (q (w 0x16c4a688c31402 0xf34494509ba136 0x3c45ff8fe905a2 0x41b439889ed11ce) (w 0x3fd4598506d9fea 0x42d63008402a167 0x351602d894d1a89 0x26fc47383cb1251)) (q (w 0x388c2ce858d0b42 0x3c47908fe918de 0x26a44fd89ed0e82 0x3514500889513b2) (w 0x253402d909b20da 0xf341ff8928937f 0x3fae47381c11fd6 0x26bc4df8d451211)))))) (q (q (q (q (q (w 0x3144118530937f 0xaec1fb833f034e 0x2a746fc835b08a6 0xc84398810f0a86) (w 0x236c2cd898f06ce 0x230c4cb506d9fea 0x26fc4c8805b20da 0x292c4c6506d929a)) (q (w 0x16c1b3832120da 0xed41a1405b937e 0x16c6a28a02937f 0x10bc799885a80b7) (w 0x4dc15d8141009e 0xdc4793835b06ba 0x1e2a09bc10f0e62 0x351655f8a4b8e9a))) (q (q (w 0x1c6c19285310bb6 0x43c3988453026e 0x132a799c5010ab6 0x124c845853107d2) (w 0x1cc4793835b085e 0x41b4192908aa0db 0x114c1b88f33018a 0x3cce280855b021e)) (q (w 0x41b64a38c4b11d5 0x14044a68f332175 0x1e143274f3380b6 0x166c59847858e06) (w 0x42ee6698530a137 0x14c285ec4f30e0a 0xd5a860c5db085e 0x3cca823d02d208e)))) (q (q (q (w 0x3147414f33a152 0x289e1618a26a187 0x431602781db0281 0x1002863c42f10b9) (w 0x1d341ca840320f2 0x423a83cc01f0622 0x3ccc84f50c99f6e 0xc8407681369e67)) (q (w 0x23bc2cd907c826f 0x31744dd88a713a2 0x2afa84fc78d098a 0x1e2c3a6909f153a) (w 0x282454e897ca13f 0x427c3c587410e9a 0x1d3454e8976a13f 0x41f42d0878b13ee))) (q (q (w 0x23944d2889113aa 0x430484f89f1138a 0x150c7938453026e 0xdc44a687310a72) (w 0x3ccc425832100b6 0xc841b8833e826f 0x42c409b494d81e2 0x3ccc190805b06e2)) (q (w 0xb1c4ed4137930e 0x27162018401013e 0x1cda09bc137135d 0x4dc392805b06e2) (w 0x213c363405b979e 0x20c0e78fa4826f 0x43c39884531712 0x3e9612583609e67))))) (q (q (q (q (w 0x16c84fc42d1711 0x2e22858c10f0e62 0x43c0a181cf2032 0x16c3238f330e62) (w 0xb441088258839f 0xc941f48fa484b3 0x69c65c4fa58116 0x42da65cc02f0e62)) (q (w 0x40663238731021e 0x1c6c85bc42d0e41 0x43c65c9018a183 0x16c0e790c12162) (w 0x32e628088f0839f 0x73c65c8fa52161 0x43c39883670c8e 0x32e62ed8a4a839f))) (q (q (w 0x212a7d2c4cf0c21 0x24945c141cf839e 0x24962018d9d1c46 0xf9c42d905520ed) (w 0xc4478043e787d2 0x284e1de8a129e03 0x1d9404584cb0a55 0x27a2125c24b0e2e)) (q (w 0x261a3b2c75b0776 0xfa484f41cf839e 0x212c39886471426 0x73c098805b0026) (w 0xd9c0e78adf1186 0x73c06283672116 0x73e7db88928263 0x129c2c68c6513a5)))) (q (q (q (w 0x1d04637876d09f6 0x249c4358923123a 0x274e7118d9d1262 0x274a509c1a91991) (w 0x9824e9c731191e 0xb4410883ff1426 0x284c4e989289427 0xf9c01a8b8893a7)) (q (w 0x27a21f3c73107d2 0x3ccc1f383610496 0x212c1dc83250e62 0x92e323805b13a6) (w 0x50a1f3c131039e 0x2e2422990551732 0xeec36d876507d2 0x1d6c32387312146))) (q (q (w 0x274e80b88e48ecb 0x16c5098765211d 0x704477476587ce 0x14ac2ed8c5d0806) (w 0x239c39888ab09f6 0x16c1f387651b9a 0x9c7aa43e78262 0x98419a8313062a)) (q (w 0x1d96168821114d6 0x29421f3d02507cd 0x4c41f388aba126 0x27a6051860e87cf) (w 0xd9c49e83e71591 0x318c1e8877c87cf 0x2b7e5a285cb1252 0x11a4265819b0285)))))))))) (q (q (q (q (q (q (w 0x14ac28e851f0af2 0x1cc454f84fb08a6 0x425456f8a5088d3 0xf9c098805b1426) (w 0x241c23489089427 0x4c4323805b1426 0x2f1c4b687649427 0x294408d816315be)) (q (w 0x43c3b2c909212a 0xf9c098805b1426 0x319632384689427 0x2804664d0a118dd) (w 0x3ccc0878c649e67 0x11a2632c05b212a 0x284c6324469821e 0x250a509c3e70262))) (q (q (w 0x16c509894108d2 0x284e09883670c8e 0x2352632c0c52111 0x31944a080ef1b9a) (w 0x4c41b383e71426 0xf9e25288128263 0x2bca098c131130d 0x43c0a381450156)) (q (w 0x43c8394a138e62 0x81c4844c658e62 0x1cc4087905c840f 0x3d5632381311096) (w 0x81a632c05b18c9 0x3fd47f542078c8e 0x4c463282071212 0x319485542079eaa)))) (q (q (q (w 0x4324103c131040e 0x4c4192805b1426 0x31bc018903a98cb 0x16c50089430496) (w 0x16c1928a130a02 0x16c1928a13211e 0x280457b88e68497 0xc94509824b1e3a)) (q (w 0x81c632890900b6 0x16c09883251426 0x31963168c948497 0x81c455c5011155) (w 0x1d944a1424b8496 0x191c02d846912de 0x92c10385010262 0x4c42348f328263))) (q (q (w 0x22ac103864700b6 0x100a098c987040e 0x3b2a103cd9d215e 0x92e10390ad062a) (w 0x427a098c131135d 0x1d6c5b08731021e 0x11a642583bd064a 0x31bc2c48b431125)) (q (w 0x212c02d80131186 0x2d0a234c05b08d2 0x16041d147658b12 0xc945c285d7167e) (w 0x274c28e4581821e 0x42e2455c50109f6 0x1d6c45583bb0b02 0x23943b28c6e8b03))))) (q (q (q (q (w 0x234c2c090a711de 0x11a447588e7191e 0x92a234c13100b6 0x160644e89b113be) (w 0x275444889a50495 0xc9427d8a8a8ecb 0x26a412548918e5e 0x1d9444889d9112a)) (q (w 0x24fa2c0cc4b0b02 0x14ac2eb84f31442 0x1d96548859b0bb6 0xc945238dcd08d1) (w 0x277c492897c88d3 0x337a448c89d1362 0x10ba455c7170e7e 0x2c442278b89010e))) (q (q (w 0x43c09888911a72 0x2246234873100b6 0x175c455907b127d 0x1e2c48a85db07a2) (w 0x251c49b874d191e 0x1cc4098805b1122 0x224623488f1021e 0x2244455d0951281)) (q (w 0x41e45c1489188d2 0x218c47188e594ae 0x23ae46a88d911ba 0x224602d8b451121) (w 0x26ec45389251295 0x23c6461898113ce 0x26044dd88a711c9 0x13ec73f8de318de)))) (q (q (q (w 0x249462e894a924b 0x22ac27d852b0bb6 0x1cc4087889111e2 0x3c02295c46900b6) (w 0x26a44bc874d1b0e 0x2b7a448c8ab112a 0x16c44888ab991e 0x3ccc234852b1286)) (q (w 0x373423488eb0a56 0x427a234cac91fde 0x1cc402d83bd16c2 0x14ae3ad8325021e) (w 0xcbc7118e710669 0x218c4718d9d1d0a 0x1d9446a45818b02 0x368c295906d0b02))) (q (q (w 0x11a4062813100b6 0x422c449810f0e62 0x43c83a8469018a 0xcd2098c05b0e62) (w 0x4c4425452b8432 0x16064618a088263 0x37347f690811125 0x2942098c4690262)) (q (w 0x2b24234813101da 0x318c3be4131930e 0x11a607783d10b96 0x237a098c131135d) (w 0x1c1c1964765821e 0x40b480a83f69123 0xc401980870112 0x23ae02a8afc91bf)))))) (q (q (q (q (q (w 0x16c22987651095 0x23aa3b2c13106e2 0x4c41b8876511be 0x1cc4425405b80b6) (w 0x23c601781468ecb 0x4c4756876500b5 0x4c6017842a80b7 0x208a02dc05b179d)) (q (w 0x87c19a4765818a 0x7c0fb87d2924b 0x14c465c894e8fa7 0x25be1a0871b0646) (w 0x274e3e682dd1b95 0x41c3ee87e11bce 0x131436184250bc2 0x194418d8b690052))) (q (q (w 0x2f047ee8a1f143a 0x10dc58049d58466 0x291e38a834093bf 0x2b7e5738f8112d5) (w 0xb444b783cb122d 0xd024b7c40113aa 0x230c48b8967079a 0x2754200895d05a2)) (q (w 0x41f24b7c96f0e2a 0x1df429885890bb6 0x240c1a087190e36 0xf3c523886711fa) (w 0x25bc48388c31222 0x25be02d83890236 0x230c4cb83cf15bd 0x254447d898d0466)))) (q (q (q (w 0x115c2ad845312de 0x16c1c48139027a 0x255c4ea890092df 0x257c4ea8908948f) (w 0x291e08d8a470a86 0x262456fc543131d 0x25be02d896f148e 0xc8c2988cb912f9)) (q (w 0x2822523c7150e36 0x114c52388c316ce 0x25bc4fd89f10a86 0x16c1c48139027a) (w 0x27c61da8f8092df 0xd02523c22f1015 0x230c4984b89827a 0xf2c20082d1124e))) (q (q (w 0x14325c4cb89079e 0x379c27b834b016e 0x392a631cde10f4a 0x95c63b4c959982) (w 0x118430185ff080e 0x190a66fc43708be 0x379c1a44d39887e 0x16c5c483889bc7)) (q (w 0x10b43a690ba9713 0x392e38d87151e7e 0x89c6774e718272 0x257c4bc83490e9a) (w 0xc8c38a830d1ce2 0x16c1c48b8900b6 0x2d9c488496f92de 0x16c1c4813d1186))))) (q (q (w 0x2424725896f120e 0x16c1c4896f0272 0x4f604f89e88273 0x257a09cc139130d) (w 0x19744a189fb198a 0x15147d7837f1592 0x1e9209cc05b0272 0x41c3ee87e113a6)) (q (w 0xc6418d81910d86 0x2f047b38fdd143e 0xc8c545465d8466 0x274e6ef834892df) (w 0x26ba4f4c0a113b5 0xc08341398272 0x1f243d78c630fbe 0x4fdcf3d097a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(8,14942159955973048942596),(9,2064508),(36,9740061028098951421956),(37,9740205143287027277828),(38,9740205152083120300036),(43,92369178460297),(44,109961364504713),(45,1144037463540818073),(46,66498742336049359281422377),(55,544757697216952384430357291049),(58,549493036313624595),(61,68725181472797),(62,61026049794084),(63,14942214005766452543494),(70,9224218816401005355167),(71,609124836751509062139663032454),(76,53332622319625),(86,900821091886612632),(89,1085498367919399057),(97,382836206641291283),(127,382823562593116179),(131,1252017190694215698),(132,1252030385236402194),(137,100066162573463),(138,117658348617879),(139,963870386419859607),(140,117659959279767),(145,2292179709278148300181285718179856),(152,1613961),(154,55617081717386495095152791),(155,14462814868921438257198),(156,42207532663252354141548435605713789055),(157,109961968525449),(158,53332622581777),(171,10404391531424638001170),(173,66499000599488434414002316),(175,119857371897885),(183,8154023897059201384501),(184,106115691405438),(188,9408924974858399776943),(190,8892235968219786322073),(195,549474892626935839),(231,139100771557460),(233,1013405584475791494),(241,8191327264457341984921),(254,7181017129),(259,14610172622885779382278),(285,10846928735012546469922),(286,10847144907794660253730),(287,10847144912193109418018),(292,100067236446375),(293,23576488745466114156503046),(294,100067236438119),(300,2398315445104255746056),(306,534841180249096177520994607154),(308,534850550051423522048869318800),(313,184663529318678545),(316,549493036313698323),(317,6044460151296494579917000215379994),(321,128654404575399),(323,477901681540660198305766285457),(329,10323059698186064803007398237336947566836132839428),(335,999917878962077846),(345,1144046262788374705),(356,62129789329453),(376,1085464828586475654),(403,619044377214654560521313239220),(424,32439284318230),(425,8191322751510859112615),(427,855785096552431766),(431,245139331487481008941919420420),(436,136903694672053),(441,136904701305001),(454,614073272288864172512975716500),(459,46733807747091),(460,68727060791373),(462,3570132465858263811203232050970677),(463,855787295844155546),(466,414377898519330841),(491,7121289991997915218074),(499,269896318663066720822047588356),(511,35737148137504),(519,1085497264380567677),(528,67),(533,1613958),(534,199),(535,1728646),(544,11953868503918762827780),(546,13691846853),(547,14228750533),(549,21878079559),(550,21878325319),(552,14362935495),(553,15436677319),(554,15436792007),(563,8117526774615044055188),(564,9335025395926144622745),(571,69823436044569111323549849),(575,508960090515800137),(579,14942340130748496445506),(580,67626139820105),(581,1679494),(584,9408947495606859382950),(585,1794182),(586,1925254),(588,128657491853447),(590,53332622811168),(593,168797668211071234014984479319514989953044),(605,56825859922511189674983568),(606,53332488216599),(608,77076142272406910624071814),(611,1080978823225868432),(612,7),(613,1144037465621479582),(614,1076457628526428294),(621,12396644407632368042000),(622,12396716465226405969936),(623,12396716473473078755344),(631,1008921229187940496),(632,1576312652513886238),(636,1787978535727161362),(641,869299743993495686),(642,7248175140),(647,46734747705364),(660,563012082002993172),(661,3557105684),(663,14832083003),(686,75264745971508706415280280),(689,614085967448973804700899147924),(698,1085497266058690705),(699,409874299294556180),(701,16577388679),(702,1148553159742546110),(703,1071983719337214118),(704,9298194910889743491157),(714,8389353501),(745,1135030266232471708),(747,8523395679932774949014),(748,140203706343622),(753,1576329145188302878),(754,13503584176538450182190),(763,1008928926708973726),(764,1080995317913796782),(765,1144036915530088606),(777,64079857652130375701569671),(794,56629546762275),(810,69827377856604),(814,2576121058888343677645143801004038),(815,1121527164602728614),(819,68727664812117),(821,549500184615862322),(831,8389533803),(847,855784546460819582),(854,138554573168812),(856,15973802119),(860,153826074712310752356334116195437035700228),(866,13503521126143666995246),(867,13503584177088541573166),(868,3959873558),(875,9408947492308324499622),(877,9224218816401341014189),(878,1144046262788374702),(893,1085498366040080493),(912,7969961829224420925593),(936,25088088696799575236804612),(937,118781610915157872095215674),(946,116008476704853),(962,572024779554152486),(973,130857387352233),(974,140203706269886),(975,9408965512754617630815),(976,14351864145614343290884),(977,14352044320389790793794),(978,14499438098204019703812),(979,1926992330709070757955680631570436),(980,14647012050793696116740),(981,14794586003383372529668),(982,14794766178158820032578),(983,14610172612439680614406),(984,15089733908562725355524),(985,15089787958356128956422),(988,3252489),(989,3318025),(990,3350793),(992,3219725),(994,8892344075504718553248),(995,14351918195407746891782),(996,14462598659850004201478),(997,1769964137217679378),(998,14794640053176776130566),(999,1801489334609272850),(1000,2231320101671337131886455503847430),(1001,1703885826580317912225929867968518),(1002,3219733),(1003,3252501),(1005,3350805),(1007,3252503),(1009,3219739),(1010,163424406938748711427205283844),(1012,166075907614470545595699788911587885285394),(1015,2498849),(1016,3350817),(1018,1338767792904755849467804898082820),(1019,3350821),(1021,3252519),(1023,3350823),(1024,17614096474918247351157474233877225490),(1029,277332120402588647808542720046),(1030,122105640140007374858846224),(1031,3350833),(1032,79),(1033,207996898847158477818741964804),(1034,3219781),(1035,3252549),(1036,3318085),(1038,3252551),(1039,3285319),(1041,116004651442196),(1042,163418362162049664093891117060),(1043,14610298737421724516418),(1044,1085497266528592041),(1045,3219805),(1046,15053020595190753755202),(1050,10884011393588184809488),(1052,14499618272979467206722),(1053,1139532766214004890),(1054,869292046204256390),(1056,1884262),(1061,214),(1064,619042866131027395395489865862),(1067,127006882062505),(1068,170159296342070071981092742889091895443460),(1069,95668115996806),(1070,990909030103941254),(1074,65289410679062857581273236),(1084,68725181423645),(1088,990909028023566470),(1090,3691421734),(1093,1148519072331473055),(1095,3691421718),(1096,8254824484),(1097,1736788),(1109,626462949731681733738729316393),(1119,68725986992187),(1121,69827377766485),(1122,837765198806908986),(1135,9372053980518251159687),(1138,314466089307601593394048442374),(1141,972888031773270150),(1144,7969822186296669536391),(1151,8634089657919538003996),(1154,57430913249740898260172950),(1161,1947304460243430733878405030412294),(1165,153825742405334092676031109087219173867524),(1167,8744815141316982169778),(1170,3557138452),(1177,42207390609620756000377874875765235765),(1182,1474612),(1190,959367338091946137),(1194,936859236700323909),(1197,69827377668125),(1204,4685909893919564849181),(1207,1139545959749345461),(1209,544750442702754444329548685362),(1210,982950083301467685690076766214),(1217,9297933724653022052417),(1219,1572928),(1226,32439284260889),(1228,202684525636100104),(1230,1638472),(1231,1085497267669541040),(1232,990909029164671124),(1233,58337570675921678262050950),(1235,1139548158973976733),(1237,1080956277935153192),(1239,1835104),(1241,166075409153982030377393622755871522078724),(1243,105015240040582),(1244,2031736),(1246,172883715272948066476242123497633375895556),(1247,842274297536028820),(1248,131398552535078),(1249,4056660200115955556547333669912580),(1250,237708063994554906109565665286),(1257,846776245680529446),(1258,38387195238928562138718232),(1259,954858789118541908),(1261,1947304454500553425822304321011718),(1263,56630553681956),(1264,1144019321196298385),(1265,594245072691046850945888796688),(1266,46734143701000),(1268,1947311891812675323878802223988742),(1269,81917307691044),(1272,102816485187732),(1277,1081711380164391791641745647558288568400142342),(1287,7248633924),(1288,1135043461646319725),(1289,65289927187904619238072468),(1290,7583834157),(1291,508960089374457885),(1292,508963389318815791),(1293,846776247694729369),(1294,6644228134),(1295,60480052191273),(1296,50583239802953),(1297,8523224525002375504008),(1298,46733204037657),(1299,828755249295925287),(1300,1121502422235496621),(1301,1582186420220897410657437207363590),(1302,2271823009066154195719340926566406),(1303,1085498367180873873),(1304,8389492795),(1305,1139548160517480629),(1306,1139548160517644384),(1307,2150158270771006118228631549427716),(1308,103366241173525),(1309,864796144299327633),(1310,10133889074),(1311,3691421716),(1312,92919873732657),(1313,17114579163),(1314,1582191371073917402547305542893572),(1315,18611443550928946813727391438361403431),(1316,7121298999747328475305),(1317,8523595835),(1318,117110270763161),(1319,8892344075504718184593),(1320,10469777473),(1321,1121531561441140889),(1322,6510092313),(1323,3959857172),(1324,3557179433),(1325,6789194545579406074001),(1326,17114800312),(1327,136905708019893),(1328,136905708019881),(1329,101166882299943),(1330,8191322758108935512214),(1331,3557179437),(1332,972886381230612575),(1333,29140413947945),(1334,563003286043754525),(1335,846776247090618516),(1336,8389353557),(1337,959370086871089309),(1338,193140408490553001469529890820),(1339,136905708019865),(1340,1013405584475758726),(1341,68727664713757),(1342,9076798002144061595846),(1343,68725651447828),(1344,139104999669869),(1345,135255433863337),(1346,9076798002144061595798),(1347,131406605836410),(1348,100065961246871),(1350,103366442541237),(1351,436900847075991581),(1352,436900846606229533),(1353,116010826244244),(1354,1139516820946329748),(1355,9335011874132884627609),(1356,1085498366040219817),(1357,1139513522411446450),(1358,1139513522344337561),(1359,9076770979996407218326),(1360,563012082740928553),(1361,140204713017532),(1362,626462042557841306031840534681),(1363,8302007727800892956829),(1364,16711999704),(1365,2150158270771006118235229424582662),(1366,136903627808952),(1367,122610177507483),(1368,1139534413400612990),(1369,869294245227577480),(1370,119307280253000),(1371,833265447134036008),(1372,1085498367919268009),(1373,486435493899575337),(1374,959370087072440473),(1375,1523770),(1376,136903694753945),(1377,8892344072204908544136),(1378,106115422945461),(1379,833258850064269364),(1380,1376296),(1381,7121222428107295891592),(1382,797230050293841964),(1383,1085462629294850184),(1384,7121258459103539544200),(1385,1966192),(1386,9334921797192333541524),(1387,3320549056651515330583),(1388,436895897662758932),(1389,127008023060646),(1390,68010047216041584393093256),(1391,977391632944144448),(1392,972894081235075208),(1393,1139548160852983981),(1394,1139516820946329778),(1395,3959873574),(1396,1409068),(1397,58337607600932823378354320),(1398,6789226074075802443912),(1399,7382818854),(1400,869295345141883030),(1401,74355727132375418508853392),(1402,69826572509222),(1403,69827377766429),(1404,1085473624947933318),(1405,255045572327589054522597621764),(1406,118760745795718),(1407,77078355922232001445683334),(1408,6912770084),(1409,30240126828564),(1410,6789194545578533593127),(1411,1245208),(1412,1112493574183149722),(1413,67077390614578),(1414,8389361723),(1415,8523849773),(1416,8523368657784919367830),(1417,959366238378991769),(1418,140204713017564),(1419,1139511872942653613),(1420,1040442027123482777),(1421,9408668240540568117401),(1422,1085468676877262984),(1423,1139543210835943593),(1424,139105000063069),(1425,1139543211641372845),(1426,17114800344),(1427,1582191373794443236556237485244420),(1428,8892159402078050238600),(1429,631423775762676315617599103120),(1430,9076667381809868628118),(1431,1148524020670529670),(1432,1277980),(1433,8892344074403931488409),(1434,9334867750697464733849),(1435,88521223381088),(1436,65289853292827638014066824),(1437,9408947465916891193494),(1438,139102986395805),(1439,139653010940059),(1440,16040427691),(1441,990910679707459732),(1442,9335025397028340605081),(1443,1490998),(1444,9408852905719020109974),(1445,1148555359034204350),(1446,1148522920890466438),(1447,14647012061241271173124),(1448,72845935074565467380719792),(1449,67074169167898),(1450,72845197015620544632070284),(1451,7822266263500544508056),(1452,8523395679382683590806),(1453,572019282331623504),(1454,7047484995257253568648),(1455,1085473625417785480),(1456,75564800543959785789448349),(1457,67103352950441143751065734),(1458,8389361715),(1460,8523595827),(1461,69822948196394),(1462,46733808017428),(1463,46733808017433),(1464,79791797634489647120973828),(1465,8302034752697527656605),(1466,7449960516),(1467,4362215433),(1468,8523849836),(1469,508966138030718993),(1470,508966138030858257),(1471,59379802611780),(1472,7248601124),(1473,3959857188),(1474,8523364151435908800665),(1475,58337570702943275355152518),(1477,905324691983769753),(1478,905329639786094745),(1479,1085478024068276377),(1480,130857387614409),(1481,58337681405925716353351833),(1482,1085464828318040198),(1483,990912329042010308),(1484,1318977),(1485,69822587350213885338714246),(1486,1139543212849717456),(1487,163421989087109479419942584324),(1488,1139548159443738805),(1489,1148557009039663285),(1490,1139531116543770772),(1491,797232802361991302),(1492,8389607537),(1493,1697253593662491852804),(1494,869299193029795985),(1495,38388006891171353228328966),(1496,9224241334949502181530),(1497,46732801245209),(1498,463901000940683272),(1499,463901001410486308),(1500,8389492835),(1501,8389492772),(1502,3691397127),(1503,68727060521005),(1504,56628540227625),(1505,74356870835014338048475289),(1506,508960089106333704),(1507,32439150157865),(1508,8255275044),(1509,68726725247012),(1510,328785314464317460),(1511,2080894),(1512,128655344099495),(1513,32439284391977),(1514,8707786544080424902813),(1515,16980598910),(1516,382851052867067929),(1517,7932955738440927092889),(1518,328785314934104084),(1519,3578997135614385790996),(1520,1121531561575383193),(1521,7932955736791659724953),(1522,50583239729172),(1523,16711868617),(1524,46733807878164),(1525,62129319551012),(1526,436895897998303252),(1527,436895897998499869),(1528,59379332751396),(1529,9408668240540568248489),(1530,59380540809289),(1531,4362313753),(1532,508960090381426720),(1533,3579051196402905620505),(1534,846779546430840985),(1535,53330676416541),(1536,74357461157846844609806505),(1537,118781131232248614313640002),(1538,122610177753243),(1539,756690505815302184),(1540,66498779337617295385608200),(1541,7859159754946901352605),(1542,7859159753297432559769),(1543,76472417272896590869577881),(1544,9999654962),(1545,136905708183705),(1546,7382818886),(1547,436899746758762521),(1548,869292046472691846),(1549,50583239565332),(1550,414377898519330836),(1551,508960089106317320),(1552,30240126869524),(1553,8707705472689861009553),(1554,3691421732),(1555,67626139820052),(1556,563003285440184340),(1557,1085497267669303441),(1558,68726725247027),(1559,9261121310098747441318),(1560,382835107532316680),(1561,869295895300251801),(1562,7969952814327645249689),(1563,116011094679700),(1564,436889300727111688),(1565,20771479569277307081933198623699615750),(1566,30240126844950),(1567,1139548159443697773),(1568,29140279697416),(1569,102816485318804),(1570,869298094323605652),(1571,68727664812061),(1572,68725986779165),(1573,53332018634781),(1574,9334921800491069710505),(1575,76773910849008106535108666),(1576,1139548160853246157),(1577,140203907670214),(1578,59379802611785),(1579,7416419876731041923225),(1580,30239925608495),(1581,66497856833785376866992273),(1582,8523849822),(1583,7416419876731041923217),(1584,8892235968219517862033),(1586,68726389317673),(1587,609131789255712062669834346549),(1588,68725651185684),(1589,117659959255191),(1590,9076798002144061571095),(1591,8523849820),(1592,1040449724912951465),(1593,1148550411969757359),(1594,508966138030923824),(1595,50583239729188),(1596,905324691513983129),(1597,8389361709),(1598,67626139820100),(1599,68725651447876),(1600,415961757322706005379592093700),(1601,26391299301384),(1602,8855234388183685071007),(1603,3691421741),(1604,65289927187904618030112904),(1605,1148522920622030982),(1606,105785658232688023620026398),(1607,4362444841),(1608,30240126902313),(1609,5030515483387007369400132094394520),(1610,30830560226042144052461584),(1611,16712130662),(1612,869299743725060230),(1613,9076798002144061317270),(1614,995414278663643334),(1615,9076793500193768792262),(1616,16040059002),(1617,16711876710),(1618,76471679362600695548346502),(1619,65289927187904618030112916),(1620,14832099453),(1621,46734814511125),(1622,3691323427),(1623,972891882211819529),(1624,508966136890007597),(1625,3691421737),(1626,7121289985950198505625),(1627,62129319551017),(1628,14966317115),(1629,9298154428528259072029),(1630,1148550411634475184),(1631,46732801359901),(1632,459406197741830160),(1633,247722721268752392),(1634,56628540252201),(1635,508966136889843753),(1636,69827377766465),(1637,139104798605500),(1638,96768365756455),(1639,792726452277010485),(1640,414377899861377029),(1641,14966317178),(1642,9076838524641814241402),(1643,534855084482621869633850785815),(1644,382836208453361689),(1645,14832083066),(1646,193138595433910014896731455492),(1647,29319956389874867500490793),(1648,46733204037661),(1649,105785658232688024492875806),(1650,237713202851774099552966148102),(1651,4169401049959085973529),(1652,193138595581506485484544720900),(1653,10469515289),(1654,1107994371125469286),(1656,11543257129),(1657,16711614566),(1658,810742495289180201),(1659,277332120402588647808542720049),(1660,2150098839976533167854894152990724),(1661,2251510887994791519974630409420804),(1662,999920077515260000),(1663,1108007568621101206),(1664,2292174757820739162940200003551238),(1665,131945757745184),(1666,118781131146668675716104228),(1667,508953492036362276),(1668,46732801359897),(1669,16711950551),(1670,103366442524693),(1671,138001327235220),(1672,1139531664621740180),(1673,50583239294995),(1674,16711868600),(1675,184668477859241989),(1676,3800295016303744548899),(1677,12961311734124079252163651856108781572),(1678,1071983719337238694),(1679,328789163828871193),(1680,436871705521192977),(1681,2576128492272046993798200480104454),(1682,1139543211641413805),(1683,46734143422484),(1684,56629546901545),(1685,69827176570983),(1686,137455463710854),(1687,172882219932017626141809767078320173989894),(1688,95668787273831),(1689,2576128492272047016320048250077190),(1690,131399223705648),(1691,123314344747336099095494722),(1692,53881774309381),(1693,1080995317913796785),(1694,16711688375),(1695,240186060173051458759321526278),(1696,8892199939423304261792),(1697,69826572509243),(1698,12483289182),(1699,436895898602283033),(1700,1008892082800304153),(1701,1080995318115123374),(1702,59380204937257),(1703,12433402761948549922820),(1704,18611139252880031170941630281695674372),(1705,2271892346101135253292025345753104),(1706,29140078370836),(1707,102260286070809),(1708,1677885447),(1709,139104127131760),(1710,9076653868811559428119),(1711,72844901921771207070580870),(1712,382835108404863001),(1713,140202431144114),(1714,106115490046133),(1715,139101174423733),(1716,69826572542000),(1717,53332421550100),(1718,7584178212),(1719,572024230469492830),(1720,35726917362247160087874104322480668806),(1721,14610330273065281896514),(1722,9298028309594669809718),(1723,727939572700668332718904590344),(1724,76169300320219352755871785),(1725,21103969166863673719611631572235714566),(1726,69826572148783),(1727,8892199942721302167709),(1728,69827176439839),(1729,69825498406943),(1730,8187830322),(1731,8523825231),(1732,69827175915551),(1733,463901001410486280),(1734,25692736069540179337207812),(1735,9261373532570816012486),(1736,52232909922324),(1737,427859558866821140),(1738,427877700808679444),(1739,35736879570961),(1740,77078097811945552831226054),(1741,1765463836863447070),(1742,4362461225),(1743,4362330137),(1744,98961750958101),(1745,5704802324),(1746,12913153249393420517396),(1747,26391030816776),(1748,237713202667162534831030665222),(1749,26391030734853),(1750,62126769381408),(1751,6510207008),(1752,1139514621720625180),(1753,7583834153),(1754,46734680629268),(1755,9408852908468738850976),(1756,17114816570),(1757,74960485212607560323104916),(1758,869298094457921684),(1759,980472087565787576298069237766),(1760,2147688455),(1761,100063745957947),(1762,328785315336847385),(1763,69827176046639),(1764,959369537115234457),(1765,26391030841349),(1766,6510092317),(1767,508960090381066257),(1768,9777152703221035737092),(1769,7248093219),(1770,1260132316336918792846868206885571883733925892),(1771,66498742336053757865033852),(1772,425883413369146834369548369936),(1773,17614096571487847502423012084151386128),(1774,12214222855),(1776,6174711875),(1777,14499438109750233972740),(1778,563017031214661709),(1779,14499438109751106387972),(1780,869290396399935622),(1781,69827176570987),(1782,436879402505281544),(1783,959372835784401053),(1784,8264992624863697272860),(1785,8855288435223476666396),(1786,38387305919409498479984711),(1787,508963386433052713),(1788,9076622342513851834518),(1789,50583642480708),(1790,106115288703030),(1791,56628808704041),(1792,8523726899),(1793,46731995807749),(1794,29140413816857),(1795,4686022464115415654420),(1796,40046908306449711013435598026268213301),(1797,9076798001593969721415),(1798,184665178854596613),(1799,2150158272886626212480041504374800),(1800,386269332112014665571836854288),(1801,8117540287063797629128),(1802,100066363900055),(1803,382846104058011673),(1804,1582191373794258791636246970105860),(1805,102816686710957),(1806,1135009369202589819),(1807,29140413743109),(1808,21763284487978060213174276),(1809,6510092319),(1810,1135009372893569078),(1811,7859258841836089974932),(1812,990910679572963476),(1813,972894631594885268),(1814,436865108451442708),(1815,1126035161202991282),(1816,153824745646579196030606498570397433331716),(1817,139104060530876),(1818,7121289990348245041297),(1819,136905708183753),(1820,139102919499964),(1821,62129789337645),(1822,4169459609948582846505),(1823,136903627448473),(1824,2576145827663652890332513010057222),(1825,59380540547113),(1826,69826371108955),(1827,9335038908376978964628),(1828,6936804533563976556697),(1829,968373437700685951),(1830,2576170576490284032236265043787782),(1831,21103786600415719543054219865393070086),(1832,990910679707459780),(1833,119988581132171368913592326),(1834,62126769430560),(1835,837768490630062117),(1836,534854781291855223646099546248),(1837,74356907868128918665347224),(1838,4169459609950059102241),(1839,14832795845),(1840,508960090515644448),(1841,106115154485421),(1842,65289669010057024487915618),(1843,1121531561642483865),(1844,69826572509254),(1845,563003286043729945),(1846,4685981960860659884105),(1847,262470492037462823641966329862),(1849,29140279697446),(1850,37781809852299375280365574),(1851,68726725247044),(1852,7248191524),(1853,12961311729172318836749695477174288388),(1854,14647012061240264695814),(1856,8389492804),(1857,6789090952341407989793),(1858,53330676359185),(1859,136903627571353),(1860,139104060137645),(1861,572025878663110689),(1862,35737819324457),(1863,119688268377364150849486914),(1864,563003283292266521),(1865,8389402715),(1866,118779396995073917778444292),(1867,982944339723124794798035222532),(1868,382819713698390024),(1869,118780098020886115820675078),(1870,973046562987099060803037364230),(1871,103366240133141),(1872,170159296017521807157260203128828180086788),(1873,9187446939738518765720),(1874,563003286044188704),(1875,77077323008161509486805144),(1876,4990007617582793109291697770479654),(1877,16624574878776449472577556),(1879,837764097080401978),(1880,8389484589),(1881,68726725247059),(1882,563009333223923780),(1883,5172611207969905655086658834776198),(1884,1108004270019068039),(1885,62129654865929),(1886,46857153055948558150017808277369405452),(1887,139104396075196),(1888,77076142290422958602297478),(1889,1108018015256764582),(1890,59378191736873),(1891,119988322805680797674160132),(1892,4563836964),(1894,120000387034860596245012486),(1895,6644211753),(1896,56631425900591),(1897,252563344060155608334577418256),(1898,534854781291855219797339046024),(1899,68725651185700),(1900,68726724927524),(1901,68723033874468),(1902,8389042221),(1903,968391031162069145),(1904,544517586435401577992500534371590598967314),(1905,572010485097168925),(1906,2292182181833754626959051877195782),(1907,7248437316),(1908,59379332710420),(1909,7248191533),(1910,1024107),(1911,29139809804307),(1912,959366238379024541),(1913,6715371477258046119973),(1914,77077655090088882575163550),(1915,16845856892),(1916,9224362949179656364115),(1917,954846687443263509),(1918,328791912003870725),(1919,57430765657770610398552216),(1921,7969948317326429987014),(1922,103915996815404),(1923,828761848849604756),(1924,970583378695953346030236467206),(1925,9408965512754818957487),(1926,7121289991998519304368),(1927,990910679573217414),(1928,11252991316006586122306),(1929,8486367059600433004593),(1930,963875884917202993),(1931,15906537669),(1932,139104999669853),(1933,1139515171880214682),(1935,12483272812),(1936,69827176489007),(1937,609131183870347988869542273176),(1938,32439150026777),(1939,1107986675685277831),(1940,29140413947924),(1941,59380540547117),(1942,62129319616557),(1943,1837537923575791646),(1944,136903761535060),(1945,1135024762365157441),(1946,8117526774615245389972),(1947,562996688168656921),(1948,14610384323408105685058),(1949,436900845800628241),(1950,436899746289295377),(1951,12148170810),(1952,103366442524730),(1953,9076798002144061472947),(1954,7121294491745090641972),(1955,9076640358562769789097),(1956,130299712094288),(1957,9076667381809868628134),(1958,16712130686),(1959,53880969142277),(1960,534854781291855228594036088977),(1961,1139548160450330797),(1963,75566534542408513138040986),(1964,1144036915731415198),(1965,12148170806),(1966,99516339626008),(1967,99516339626068),(1968,139104126631980),(1969,16711876734),(1970,463901001746030614),(1971,572013783833567273),(1972,102816485318677),(1973,74356059205296692592320662),(1974,12064494896574430781444),(1975,59380540481577),(1976,119988322805682997972582406),(1977,2576175533992912603903148058345478),(1978,68726725288013),(1979,8389402701),(1980,117110539198621),(1981,6936818041613878403212),(1982,136902688030774),(1983,68727664771117),(1984,103366643851412),(1985,13540261456164526620678),(1986,103366240927802),(1987,436871705521209361),(1988,8117526766917590098068),(1989,1139543212648267964),(1990,59379332751380),(1991,563017030879158357),(1992,8117540288163510583496),(1993,74357424408490929508909206),(1994,132507124736176),(1995,4685981961410013003867),(1996,172882219992894570350111999319061985173510),(1997,21103786607843360405955800021114101766),(1998,50583239335955),(1999,46731995848709),(2000,414377900465627161),(2001,59377184964628),(2002,114905475416096),(2003,14647012061240264728582),(2004,846779546632364180),(2005,436889300727308305),(2006,139104999809212),(2007,136903761911961),(2008,68727060594724),(2009,8855473082259450314804),(2010,8855247895676850700337),(2011,139102516633757),(2012,973048679308345234545711300612),(2013,10133889077),(2014,60453005978409947709644825),(2015,563012081532870661),(2016,68726725288021),(2017,136904298897534),(2018,30239120105491),(2019,1121502422705283250),(2020,8117414157133011845148),(2021,136903627645081),(2022,846777347407757481),(2023,17614096554156082120668578286408024070),(2024,139100905971740),(2025,144294678971646624732516993322805295824902),(2026,106115422920873),(2027,29139809910792),(2028,220702223016165384),(2029,9076798001594171441305),(2030,56628540153878),(2031,68725651447881),(2032,68725986992201),(2033,1012664271464551554390421651462),(2034,9334894775594569318548),(2035,1139540463197839517),(2036,846777347407552660),(2038,117108257234972),(2039,100617461899412),(2040,14124629646585805067005501169647878150),(2041,1139540462862295213),(2042,1139511323186667673),(2043,59377185005588),(2044,7859182273494592667801),(2045,869298094323679385),(2046,68726725124125),(2047,68727060668445),(2048,59380205264973),(2049,12961311711839042777250506621497425924),(2050,609133602644441523650286567576),(2051,563017031214702677),(2052,58337681405925716353327257),(2053,855785096552431639),(2054,62126769307665),(2055,62128917061649),(2056,1139548160517480635),(2057,382851053202612249),(2058,9076640358562769715350),(2059,139103053717532),(2061,990910679707459718),(2062,9076667381809868627991),(2063,9224480051020600803506),(2064,140203773485158),(2065,16845856894),(2066,12282175639),(2067,1148557007495995549),(2068,16711852216),(2069,1139527815324213374),(2070,104465954168967),(2071,68010268698602295073677446),(2072,1139543212849471689),(2073,1148553159004086455),(2074,30830301931077870991573000),(2075,83015275585544),(2076,3959857193),(2078,128657491853509),(2079,102258138390553),(2080,76473782318448895560229018),(2081,15905603652),(2082,140200551833658),(2083,57430765657765662059315344),(2084,121510330073116),(2085,9408947465916823945366),(2086,995357646566006816),(2087,75321446023236),(2088,9408852910117938725015),(2089,5172559199072495879951453772742790),(2090,905319193217540233),(2091,118211795673241),(2092,132507124990097),(2093,136905708200089),(2095,7583834159),(2096,4381532844222661455497714086346886),(2097,74356870875548934120857753),(2098,869290396399902854),(2099,42208120937321059761590064915854639254),(2100,4990044749133920792454660816437382),(2101,1085497266528592017),(2103,30830560208012901062148104),(2104,8523251546599669833878),(2111,1139545958205767814),(2112,138546988720213),(2113,436900847075991583),(2114,414377900465790981),(2115,83418980732527781374738439),(2116,12482682900),(2118,35737148153893),(2119,117658213949505),(2120,139104396091436),(2121,86321931657300),(2123,59377185005604),(2124,13423386765),(2125,85768417288277),(2126,14564368537),(2130,119988322751637602145714180),(2132,14564270233),(2135,119686534126683053747314694),(2137,1139511323186634780),(2138,53332690051137),(2139,972895731106373785),(2142,9076766467046702571603),(2143,117659287429161),(2144,972895729294401689),(2145,6789090952340601839637),(2146,55616823408919120069165201),(2147,120960574455942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2292840,get4 s2292840 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2292840 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x254c4ac8d3f12ad 0x2afa545c93510e6 0x3a3449e4b678eb6 0x1eac3ec80e69713) (w 0x142c104821b09ee 0x318e21b8c7717ca 0x224c02d8b891515 0xd0a545c9872152)) (q (w 0x35e41a14cef879e 0x35e60768cef1186 0x35e46478f07124d 0x4e609c8a8b01da) (w 0x261a493c3231fc9 0x4e64d78ac90272 0x4fc1c483cf1549 0x1df22a8c54f0aa2))) (q (q (w 0x23944bc8a8b8eb6 0x276444a89a91286 0x1404499894291cb 0x23941de83d10a72) (w 0x33bc09c85390b96 0x4e4077805b0aa2 0x14e474689428aa3 0x257a472c53912be)) (q (w 0x3a147b949338a72 0x1d043c585e117a6 0x2a946218978954b 0x26a45008c8f1252) (w 0x3bc29c89d9112a 0x154448488e51266 0x261c09c853900b6 0x4e609c853913f2)))) (q (q (q (w 0xd3a2a8c05b168d 0x1e22472c0290056 0x4e4528493398fa 0x35e60da8fe2954b) (w 0xd226efc0e3147d 0x2b62738c70d1c32 0x39c221cc0e10872 0x10dc5f6850b019e)) (q (w 0x182c30885e109ae 0x10e42cd89851316 0x291a21cc98d1312 0x1d243a5834909a2) (w 0x2da43c6860708fe 0xd2223fc78b1ece 0x142c232870d04a6 0x11fc301843718ee))) (q (q (w 0x25444c289890872 0x16c4c688db0b36 0xc8c54d425395be 0x2a9412988fa8873) (w 0x13cc4b742538272 0x1d6c3be85890a16 0x95481a447f879a 0x2f4c0c3840105ba)) (q (w 0x25ec18b874d15ce 0x92c4a2843708fe 0x28143968c8f1256 0x26b44ee89c90cba) (w 0x16c4b0889913de 0x11fe2ad811b1322 0xb742adc1bd080d 0x11fc2a189f88c07))))) (q (q (q (q (w 0x23a44f7895b140e 0x4e6129890b0272 0x27e223fc32320fd 0x427412981390a8a) (w 0x94e38a8f428273 0x335246dcb890aa1 0xd3c1a582270e0e 0x236c56448e98e5a)) (q (w 0x242e156834891b7 0x42124a2c3cf17f9 0x1f241a58de70e1a 0x25ee4728f3d13f6) (w 0x101c16e825520dd 0x149a4c5c6010bfe 0x332c38b873f19a6 0x272c63185890efa))) (q (q (w 0x23944ea89b108a6 0x26462128cde931b 0x8bc115898b12f5 0x26442f089d30986) (w 0x275407689451a8a 0x33fa4c5c3cf0236 0x351436485db01fa 0x1cb44c5894512e2)) (q (w 0xf3c08d8329131a 0x23a607e88e89317 0x1acc4be82271a39 0x2da43c6874d0692) (w 0x1c5464d498d8f16 0x25f436480fd0682 0x23a42eb497d93aa 0x176c4be85d7889e)))) (q (q (q (w 0xf3c4c58945131a 0x275446d80ed0272 0x1e2a4a2c11b0aa2 0x18044becc5d1c3a) (w 0xed41e589830806 0x262e6e5804a9307 0xc3438d8c6d0695 0x16042ed872d0682)) (q (w 0x25144c18bfd12fa 0x154409c811b13aa 0x160644988db01da 0x101a46dc21b1a71) (w 0x1604564494585ae 0x16066e68b311096 0xaa44bece010691 0x16044c34983854e))) (q (q (w 0x1d963b283408b03 0x2636076837f137d 0x97a39dc37f0e75 0x1dea4c8c0270056) (w 0x2aa422949b19ec2 0x2726391905a937f 0x2ffa4e5c10d053d 0xf4459149d385be)) (q (w 0x27e60688d1293df 0x39024fdc4f7020d 0x28163c6878b0e96 0x235a523c43708bd) (w 0x21cc4a989590496 0x2aa65a28b30954b 0x4e45a28e8d1549 0x2d14603805b0b02)))))) (q (q (q (q (q (w 0x1472552c5810272 0x2bdc46b80ef1952 0x2b7e27d8e8d12ce 0x2a9456f8cc91221) (w 0x2a9602d85810272 0x235c2348c8f122d 0x21cc4a989590496 0x4e42c08e8d00b6)) (q (w 0x2a947998aa51212 0x4e46e68aa888d3 0x332450449178b02 0x2c4422788e892b3) (w 0x46c4ea89591c56 0x2d1c49e80f109f6 0x1604234813900b6 0x22aa474cac9122e))) (q (q (w 0x4e44a18a5101e2 0x2b2447484690b02 0x361209cc8e91e66 0x261a234c9bb0e82) (w 0x2c044c941398272 0x4e609c89ae8b03 0x22ae5a7820b0659 0x2ba2176c2ed1ef5)) (q (w 0x30e2474c551190e 0x8dc22687af16ee 0x1f7c3d2881f046a 0x207e08387dd0fc2) (w 0x1d24174880f1a6d 0x12f43c58e61080e 0x1e403885e1036a 0x190a40fc8e5103e)))) (q (q (q (w 0x207c48bc4230852 0x2566144824f0236 0x130e26284c30f19 0x39406889591339) (w 0x223c2a1830f0662 0x207a4acc4c3110a 0x181422f481f8986 0x10942118de10806)) (q (w 0x34427b850e9327 0x93c08d8993103e 0x2674442888f0512 0x23a409c89590446) (w 0x207e42585430aa2 0x12f478487491a6d 0x1f84083807900e2 0x23a63d887ab0f4a))) (q (q (w 0x261a1cbc0d1072d 0x3f9240fc893103e 0x143449f80c506fa 0x1df42c48de112f6) (w 0x256608d875b077a 0xab44ac8b35126d 0xc645b487890bc2 0xd2c18687070e1a)) (q (w 0x130c09c86c9069e 0xab4010893292b3 0x1f843ea87cd01ce 0x130c05b81070fba) (w 0x1f8415687cc8fab 0x143438289fb0f12 0x24823eac4c30faa 0x72479e840705ae))))) (q (q (q (q (w 0x143401088e89267 0x1c3418c831b0a16 0x12f449987d50692 0x24ce26188e51bc2) (w 0x1df438c8a1b1279 0x24dc3008a4a92f7 0x25ec1e783bd0806 0x58c4ac89330b12)) (q (w 0x24ce52881390236 0x29ba4acc37d1c91 0x14324bdc3cf01da 0x1c3419e80c52136) (w 0xcea4c9c37d061a 0x150c49949d59c96 0x423a499c551103e 0x24cc504c94312f6))) (q (q (w 0x24f2499c81f0272 0x4cc4ea4a1b903e 0x286c1be83cd0686 0x4e450489330272) (w 0x4ce4498987103e 0x2c0a40fc0e51c3d 0x1842499c0e50446 0x27560e484070146)) (q (w 0x23a43f082350f9a 0x37844fc84bd020e 0x130c442888f11ca 0x1c5c39f8c66846b) (w 0x8d42c48ccb0efa 0x1544099811b1266 0x34419741339096 0x24ce2f0908291d3)))) (q (q (q (w 0x1f561a487d50695 0x8d2099c1331279 0x8d6187832f01ca 0x393470883bd12d9) (w 0x1e343a68749055a 0x1e2c47288850986 0x100c0da81c90c02 0x8d42c585970b36)) (q (w 0x8d609985510236 0xc5c3c586010fa9 0x23541de89370e9a 0x100c0da81c90382) (w 0x46c099823510de 0x25644c941338aa2 0x37343ea4235861a 0x1f56472893313aa))) (q (q (w 0x166c4bdc97b1661 0xca408d82350faa 0x8d41e78a50846b 0x261c2a881330272) (w 0x197c42041339126 0x1a3426a8cb0846b 0x1f560768b308cbf 0x94a099c1332101)) (q (w 0x4cc4494993885a 0x1ebc7668fa68267 0x2dc3e94a098f92 0x223c6e687d3984a) (w 0x225419789a9110a 0x14e408d8a1b861e 0x2a962a881330a02 0xa9c0fb801f1489))))))) (q (q (q (q (q (q (w 0x309405b88dd0392 0x388c6e684030802 0x22144478ddd0986 0x2d14522c30f065e) (w 0x140402d811b1436 0x24f455285510266 0x3bc1be8cee8aa3 0x3c4098814a81df)) (q (w 0x3bc528413186fa 0x3be2a881330272 0x229c44287d3111d 0xc3c1978cc908d2) (w 0x29122a8c5010236 0x3bc5a3855102c6 0x16e49e813300b6 0x17542bc89931625))) (q (q (w 0x4c4259834302ee 0x14e427d851f0a3a 0x16c799837d01e2 0x261c099813901de) (w 0x3be27e8e4680b7 0x276a098c3bb0ef9 0x16c4d7413381c6 0x4e607d814480b7)) (q (w 0x417c04f81ad1411 0x2f3a2a8c4010806 0xa9c801405b80b6 0x10042018885013e) (w 0x1f240e489448fa7 0x1f4a4c9c20b0f4a 0x1f4e00f888f016e 0x3c1a504cfcf0801)))) (q (q (q (w 0x388c5044a1b81da 0x26945ec88bc9413 0x1e2a522c4270846 0x2aa63a58aa58bba) (w 0x2c1a56fc20f1b19 0xc544744b2380b6 0x2cd6354877e91d3 0x2c8a5a2c43d0a25)) (q (w 0x16e40ad4b2394aa 0x2c8e59189ae82b7 0x1ae25bbceb11fa5 0x2c8c4c346b989a6) (w 0x2e2621f8b4e9647 0x134603c7bd106d 0x2746da845d09ba 0x318e28986110256))) (q (q (w 0x2a6e19083651535 0x2b64095801b18c5 0x319e1688c8298c7 0x2c5a636cdc71459) (w 0x1df264dc32106ca 0xd9419e4b6796ce 0x47c1a74cb18642 0x33262258650869f)) (q (w 0x2102669c2df1591 0x128c6134cd5848a 0x337e17d87008947 0x2ba2677cf5d0685) (w 0xff45914cff9c36 0x34342894b238f06 0xd24386850a9a27 0x351601185129a73))))) (q (q (q (q (w 0x28b26c6c1c30f91 0x1cbc6004dc78552 0xcfc7ae80f69803 0xcfa700c3210a02) (w 0x14fc0f14e1b8faa 0x1c8446f842e9c3b 0x283246fc53f0e62 0x155402a8ac31a56)) (q (w 0x391e323845513a2 0x237a4a2c1bd1289 0x215c42048df885a 0x29e408681489c93) (w 0x9b413882af172a 0x144253cc0550aaa 0x43c22a4e4b9dce 0x155402a8ac3028e))) (q (q (w 0x39c628483349587 0x2d3a73fc1890fa5 0x25d46844ead8046 0x3b2e023825e92eb) (w 0x18fa766c68916f1 0x21ca773c4230852 0x7fc11e4f0191ca 0x1b8c2004f078726)) (q (w 0x3cce50d89309e3b 0x36fa6bbcda71aed 0x62c4ed4da78362 0x3d0e6628ca29b7f) (w 0x1e027aac5c51679 0x2d5a7aec5c507a2 0x3dee1db83231eaa 0x136a7e7cf610f01)))) (q (q (q (w 0x3422603c04b180e 0x6c46c64fd3861e 0x3f8e685884a9b1b 0x1a947444fe59646) (w 0x2f0e3988bc29fd7 0x400e2d186950ed5 0x4a27f2cfe51371 0x1c142514d5d9aba)) (q (w 0x1e2c35f8da88947 0x1d2c25150198f12 0x1cbc42044a38e92 0x22bc1b28ceea06b) (w 0x2a3449e4cef916a 0x21da546ccef06e2 0x2f6e42f889517b6 0x1d043c48f1d0ed9))) (q (q (w 0x3c76397835899df 0x1e6a806c1c32019 0xaa45d7503b8d66 0x33be6778ad2975f) (w 0x41763c6874b09e1 0xcba677ccef0025 0x62c17182cf0266 0x1e3420084030e0e)) (q (w 0x2c8c2fe86bb0f12 0x28fc73f8c248267 0xd2a73fc88f0806 0x363408e906d9bce) (w 0x4062837c40320be 0x156a80cc78b1b2a 0x44442d455b85c6 0x2a7449e41118062)))))) (q (q (q (q (q (w 0x2a6e54d88b4a0e7 0x97a83ac3710871 0x9c015886705be 0x41e618a832ea0ef) (w 0x2a3283dc5c51661 0x2a6c83a88d5077a 0x2a6e6008840951b 0x41d645a8c9b1165)) (q (w 0x23f454e85511f69 0x130c200907705be 0x1c242884a9d99de 0x3c4e3cd8f128a23) (w 0x216a83ecee70aa1 0x22741f4824514b6 0xeec36d907d17b6 0x1e2435986e31e26))) (q (q (w 0x184c19787071a56 0x6a4839832901c6 0x130c20084030586 0x1d6c1c8850107fa) (w 0x2c1c54e837102c6 0x10f441343e999de 0x1b8c10787a90c7e 0x1e34474832d103e)) (q (w 0x1c1c38187490e96 0x3fd46c4818b11ea 0xb3c47e88d113b6 0x100420182df05c6) (w 0x2c1c83b84c30bfa 0x42cc49e418b9646 0xfa40c58cee8c27 0xad615a82488317)))) (q (q (q (w 0x404252dc6a50025 0xc945a34a9d8eb6 0x30ce1bc8c3297b7 0x1b5a789c3bf1889) (w 0x1cac59d46d78e4e 0x3fd6395904a9677 0x24f2808c5bd135d 0x1cac819504b81da)) (q (w 0x418e1b69062a067 0x4102541c7151505 0x1d543be50418eb6 0x2d861928b60a0e7) (w 0x11da0adc3bd02b5 0xdc459544778a86 0x1be127806e9657 0x237a1afc42906bd))) (q (q (w 0x12fc4f448df86ce 0x27a68168d70897f 0x23aa6b8c36b20d1 0x1d04251502d8a9e) (w 0x3e6635b8f988947 0x2caa831c73120c5 0x1cbc6b84b2b8e56 0x3ee60728fb89ae3)) (q (w 0x264a5bbc2c716ed 0x27c6df4993843a 0x2c5a6dfc4030802 0x3ed2834c3670642) (w 0x23e4479906919c2 0x33bc36f82df05b2 0x2c1c1f484010dbe 0x40ec7d94ce18dbe))))) (q (q (q (q (w 0x326c49b874d0f12 0xb6436f8cef15d2 0x3ed607190889f67 0x1b7c1f484011f66) (w 0x1b7c0c543e999c2 0x1b7c3098cee8317 0x292a309c3e9160e 0x219c47c8ce19b7e)) (q (w 0x10046d982cf1206 0x62c1f48b230bfa 0x33bc1f48a8c8317 0x234a546c18b0dbe) (w 0x1e12469c3bd0776 0x34ac099878d0056 0x3c52099c4c30d76 0x1cbc122835d021e))) (q (q (w 0x10041b883fd125a 0x2da46088c5a925b 0x227444f8dbf10b6 0x40941ae489d8986) (w 0x1b6c44e872f048a 0x2cc42e28b61125a 0x17f420082cf0266 0x62c3ad832506e2)) (q (w 0x28544698b23160e 0x1b7c67783e9151a 0x24644358ce08267 0x338446c42458986) (w 0x329a397c4c310c6 0xcbc4bc80c50a7e 0x6a443b8dbf16d2 0x130c59185fd0806)))) (q (q (q (w 0x1d341888972913b 0x1cbc2e283d1113a 0x62c1b88cef048a 0x100c0d48a15160e) (w 0x4cc3098401059e 0x1b7c59185fd07d2 0x1aec82e8d2a8267 0x9161be8cfe8317)) (q (w 0x24fa1f4c4c319c9 0x330429f85d7148e 0x21340c589471286 0x17f426188e50f66) (w 0x1b943c445d78bb6 0x17f41f485d70e96 0x1b8c80043e991ca 0x1e2c3c68a050e06))) (q (q (w 0x91449d88e507d2 0xb8c5918cd3168e 0x6b458382d9059e 0xfa609984010806) (w 0x175e21e868b1c95 0x184e4a38d1d127d 0x1fd2122c2451279 0x21cc2a846e583ee)) (q (w 0x38c0998a3f12a6 0xd2a1f4c3e90986 0x1cbe0c7818d16d2 0x227635f822f12f9) (w 0x2b9a099c133168d 0x350c18b874d1e0e 0x239426190af0ff6 0x417c55f8db30266)))))))) (q (q (q (q (q (q (q (w 0xd2a1f4c3e90806 0x234e0c48d890e0e 0x12fe46984bf0ddd 0x41a496c74b1805) (w 0x1f840c5823d0016 0x1ecc3e687fd109a 0xfa4598418b80fe 0xef45fe88f48fc3)) (q (w 0x1986330884092e7 0x17143ad8c3f097d 0x33bc09988e5077a 0x1b7c59185fd07d2) (w 0x16ae2d58de0897f 0x1d2c24f882b105a 0x1bb43f687f10e92 0x1afc0e587890dd2))) (q (q (w 0x101c46984bf00e6 0x4cc3f084c30ece 0x33bc59185fd07d2 0xc8c4ac44bf8dbe) (w 0x25661de893d12e6 0x210421b8d1d1339 0x1acc35d86e30c7e 0x1e2c3c6884b0e06)) (q (w 0x2214113818b0322 0xb8c1678959111e 0x17f447284c3097e 0x2c8c58381331b66) (w 0x62e36f8cef0fc2 0x276a25fcdb31591 0x100420182e311a6 0x17f41f484c311ca)))) (q (q (q (w 0x24b2099cb230266 0x1e2437487ed1ad2 0x395435f81cb12da 0x1cc03c82cf1afa) (w 0xfa40c584c30266 0x33ba099cb230bfa 0x1ee4026418b8dbe 0x58c5ab43e9908e)) (q (w 0xc8c099811b0a02 0x30023f0c18b076e 0x128c80c47ed86ca 0x40342618b230bfa) (w 0x4cc6ac8da30266 0xedc3f08a39125b 0x4ca3f0c18b0646 0x28546d8495997ee))) (q (q (w 0x25f66588b4692e7 0x291e4b6874d1b85 0x36c261906f12f9 0x3144b98cb1148e) (w 0x62c25f8959125a 0x32c478081330fc2 0x12fc49680c512e6 0x62e49e818b12b2)) (q (w 0x62c06e8bf71259 0x1a5431f41338266 0x12fe3ff88548317 0x1f86016802b0ca1) (w 0x386a496c95b0025 0x380449689598642 0x25f646f889492e7 0x38aa3f4c4a70fd1))))) (q (q (q (q (w 0x2d5e19f8a8d8e36 0x28fa5b0c0551c55 0x155c02d4bfd818a 0x30fe6628b469807) (w 0x1182653c6a51eb9 0x3cc5984cd38876 0x33fe84c852299c3 0x335e3a68cd70d91)) (q (w 0x118a6d8ca55135d 0x2582700c02d004e 0x1c8c54f496194aa 0x13c43e588449c37) (w 0x392e319864c8f97 0x3a8a4dfc9bf1d45 0x20bc26f4ea3885a 0x4264290482f8f8e))) (q (q (w 0x1a6c343882c9e03 0x3c561908ef09e0f 0x161a553c533154d 0x3dea544c5311512) (w 0x172c6884f5d8236 0x2b4a688c0f3079e 0x19d41d34f7b8266 0x23741dc891c874f)) (q (w 0x40062178f0e9f67 0x110e28d84432079 0x1df2806cbe71095 0x1c5c6965019a022) (w 0x1d6c1db877ea04b 0xc841e78a72a077 0x8e411b8b26a07b 0x2f8a82ec3490696)))) (q (q (q (w 0x25ca837c32106ce 0x3b3c321497386ce 0x366c3c5507d8432 0x5f26cdcd871072) (w 0x39c483e507f86fa 0x10dc5b64e718432 0x19ec7f388e0a103 0x3b3c83e8641086e)) (q (w 0x25cc5834ecf8432 0x39c46374973927a 0x1fbc0e54e718026 0x27c6c487ef85d2) (w 0x1e2420084030552 0x4c0998741161e 0x2c8c2fe89731ce2 0xd9c4ac492d925a))) (q (q (w 0x25ce1548dbe92b3 0x39c65fa829113bd 0x20140e5807905d1 0x88c10f87a10fd6) (w 0x100c764809f041e 0x270437c41cb8802 0x2fd44ef867b04a2 0x267420082c30c5a)) (q (w 0x1acc7b086fc8fd7 0x6a431485db0f1a 0x155420084030586 0x4cc3f5880589ce) (w 0x14fc49447eb991e 0x113482781489383 0x100c0d48207103a 0x2704494810f0986)))))) (q (q (q (q (q (w 0x267421b906910d6 0x20143f58367191e 0x81e49e8c8f0266 0x23542e289ef19e9) (w 0x36d2103c2072166 0x117c5b8882f01c2 0xb1c8578cc10f72 0x6b40de84371ce2)) (q (w 0x41a446f89288fd7 0x1e0c1fe897d0fd6 0x20be26181330bfa 0x139c46fc5b116a1) (w 0x20bc4ce8b330aaa 0x100420182c30352 0x24f2103c207127a 0xcd2103c20712b2))) (q (q (w 0x10dc83e482f81c6 0x201476789709253 0x24824accc8f0266 0x2562490c8e1194e) (w 0x40e410c882f1252 0x1e2415489c29253 0x1c1c0de81ad100a 0x23a48408223043e)) (q (w 0x20bc19784010806 0x72a4acc13301c6 0x3b2410f886b123a 0x237443181ca92fb) (w 0xe5c2fe897d194e 0x2b0a0e5c133086e 0x320444383711632 0xc4c5b48d891b7e)))) (q (q (q (w 0xcb406280e50e0e 0x17f410f82c7066a 0x100c04f88e90986 0x2014490497d8802) (w 0x25640e5813312fa 0x2c8c7bd82071252 0x244a0e5cb07125a 0x130c6ce840311a6)) (q (w 0x1094694420791ca 0x16446fd465d8cba 0x1b1424284f0900b 0x1fc424885309e3) (w 0x367420181ad0f9a 0x239430184c30266 0x190a489c5fd0f16 0x101c00882510846))) (q (q (w 0x214c3d981ad020a 0x8bc11586c510aa 0x1d241a5834911b6 0x130c09987070e06) (w 0x41648988e50c06 0xd240c8822f19c9 0x1e34383874b0696 0x239432e81050f12)) (q (w 0x130c2fe8603168e 0x81c5a341059646 0x41659185fd020a 0x391a103c1cb168d) (w 0x22a473889d114f2 0x17f43c584f106fa 0x10f434c863e89e3 0x1e2232ec7031c9a))))) (q (q (q (q (w 0x2124429865d09e2 0xb1c0d687cd00fe 0x39fc20084031296 0x130c4728133128a) (w 0x28b2278c95b1376 0x100c0de81ad1306 0x6f626188e50802 0x4cc4ad891109e2)) (q (w 0x1e244b9840089e3 0x1d0447284c318ba 0x362415487ee8cbb 0x1972362c09f0f12) (w 0x2714799465d8bfa 0x39fc4a588d306fa 0x23bc45389bb13ce 0x17f432e89110806))) (q (q (w 0x2c1c5918cef09e2 0x13c610381cb020a 0x2cca32ec7eb0805 0x100c16181a911be) (w 0x130c32e474b8802 0x1976099840111ca 0x1d2e27385550e95 0x1fae4a3844f1285)) (q (w 0x17f432e874b1339 0x72c0828b071646 0x6f47bd84f1040e 0x81c0e581050266) (w 0x100c46989c4837b 0x2c8c2fe88e50986 0x2342278c1bd040e 0x276a32ec8f3194e)))) (q (q (q (w 0x1b14469870718b2 0x130c2008403013e 0x17f4278813311ca 0x81c0e581051646) (w 0x19744864105837a 0x23546538914837b 0x41608288928397 0xcd2103c8ab0f51)) (q (w 0x81c278c0e5043a 0x72e0e589488d8b 0x3d5a3a5c037206d 0x3a8431f47ef8ec6) (w 0x2156402835f0c86 0xe9a455cd951b8d 0x14c05a43a78ec6 0x1e24455878a8ec7))) (q (q (w 0x2c8c2808f5c9157 0x237e06e852a91ab 0xa245fb81cb037a 0x6f646a8b230266) (w 0x25244978d611219 0x244e7aa8b3091e7 0x21ac48e89750f5d 0x100c16881b1122a)) (q (w 0x365c6ce84c30802 0x2eca168c1bd11aa 0x23d432e8915843e 0x6f45fb88f305a2) (w 0x6f6591813311aa 0x100c0d4907b1bad 0x6f43b3811b17ee 0x1e2a0decb230a02))))))) (q (q (q (q (q (q (w 0x244a168c4a31b52 0x258a32ecb2317ee 0x31408e8cb10d92 0xf3c3c482a905a2) (w 0x22844bf88ed0e9a 0x235604f84c3136a 0x31b2479cca71661 0x23cc48c886b0e9a)) (q (w 0x368c16848f38986 0x9d45b549138986 0xf3c658431d863a 0xc7446c894f1243) (w 0x36c0628e9b20da 0x11f424085aa9253 0x20ac489811d1252 0xb1c26187671b1a))) (q (q (w 0x6c42fe88d511e6 0x2c8c1278403013e 0x6f45fb84010266 0x314490447d8cba) (w 0x23946ac886310e6 0x6f60de8bf708fa 0x329c5d9821f1231 0x11f64bf88d9126e)) (q (w 0xaa4168831d1fe1 0x21bc49d81cb013e 0x130c20084030f12 0x11f43a68a251b3e) (w 0x4cc32e81bd17ee 0x190a0decb230bfa 0x6f400941cb86be 0x361c3a089e685a3)))) (q (q (q (w 0x12067568bb288fb 0x369c204809b1861 0xc4c01184811cf6 0x3745d98d0916da) (w 0x11f4453894b1376 0x3144f84409837a 0xaa43328ddb1c22 0x2de43c485910b46)) (q (w 0x6f423e874118de 0x6c40dc8401013e 0x12060de80130806 0xaa43328da11bb5) (w 0x2de43c485910b46 0x6f423e874118de 0x100c0d88401013e 0x128c45544c38902))) (q (q (w 0x102406e82cb058e 0x130c453894b1376 0x27c0dc81b10902 0x17f409984010806) (w 0x10260de847d1646 0x28b4174887f1e21 0xaa4332806f161e 0x1e242c485910b46)) (q (w 0x46c3a08c6f16f2 0x6f423e81330a02 0x6a4200809f0812 0xb447f284030362) (w 0xb462d18398837b 0x1a543b942e99876 0x2aac204c5a30733 0x3cda23eca711dda))))) (q (q (q (q (w 0x1dca240ca7b0e0a 0x28e409544c38d36 0xa0e33b82828b57 0x2aaa261c5a30985) (w 0x2cc232ec9a9112a 0x1cac6964665876a 0x15062a08ae08e0b 0x1d8a455c585155d)) (q (w 0x1fb44204763972a 0x6f45e748d58642 0x1c5c5a48f9291e7 0x293a489c5eb0e22) (w 0x74a490c1d30b86 0x24a63ce86270daa 0x13b439f8b3119b6 0x1b5436889130222))) (q (q (w 0x1204489c5eb0f3a 0x24b638c81bd0d3e 0x17bc3c78b951d6d 0x7bc2668c2a8f1f) (w 0x1e7449486271116 0x2cc42b0902e83df 0x19ec3c781ef09ce 0x12043b7876d0b12)) (q (w 0xff408d836517e6 0x1a7c399873f0a02 0x19720f7c719037a 0x3f4c49e448193b2) (w 0x19765388a368ac3 0x251c49f87eb10ad 0x22640e38dc08f1f 0x27740e38dae90af)))) (q (q (q (w 0x8141168d189117 0x24a610a825a9133 0x2ac24a2c4f50a19 0xae42fc4947879e) (w 0x19cc80f42b98cee 0x15f44accfad0ef6 0x2d022bec7970efa 0x1acc3cf495b8512)) (q (w 0x18423cfc6ed0c1e 0xc3c5a3497389b2 0x130c5388b7692eb 0x270625e834a92fb) (w 0x270e1688a711875 0x71c4eccb4b135d 0x3bd24edc84b0806 0x293c2d989210d9a))) (q (q (w 0x170c3e2492183a6 0x170e3ca86cd203e 0x130c75882c713c5 0x3bd23e2ca7105b2) (w 0x37645ea829d0cee 0x2b4c168905f0cfe 0x1e545b985c30f8a 0x6a419187290bd6)) (q (w 0xb0c20181c30362 0xfbc4258a710802 0x2d34611892a8cef 0x222c4d6889b12fa) (w 0x71c0d888e50cee 0x19de20082c30806 0x283416c8c231261 0x1ca42f587951242)))))) (q (q (q (q (q (w 0x22a45008a07169a 0x71c1f683ef0cee 0xb6620082c30806 0x1b344cf8d631de9) (w 0x1ca42f587950646 0x19dc17488ec8cef 0x23744718d4914e2 0xb0c16c88ef11ce)) (q (w 0x239420184010362 0xb664ed8b4707de 0x2d3433984e5203d 0x22343ca862716e6) (w 0x12046ed87290bd6 0xd2408e82a71c22 0x168c38387430696 0x6a40d881c30b12))) (q (q (w 0x100453887730eda 0x2d1c33d83230806 0x1d0c62c8aaa8387 0x2440d885a30e0e) (w 0x100453887730eda 0x26b444d8b4d0806 0x258442b888b14aa 0x189a0d8c67b0386)) (q (w 0x19cc80f84af0972 0x74c2f5879516e6 0x295450341c38e52 0x22a44778a010386) (w 0xb641f683230362 0x6c66dc8abf13b6 0x7fc334828d1001 0x29c43b68101054e)))) (q (q (q (w 0xd241ca83930802 0xc5c3a389950696 0x4c0d881c3968e 0x10046cf89c28363) (w 0xb662f5884a83ff 0xb643cc89131095 0xc8439581bd0d3e 0x1e4451788fe85d3)) (q (w 0x293c2d985c30eba 0xfc43958c8b03a6 0x3c9c1b288688903 0xc843958481095f) (w 0x170c39f876e8903 0x74c52785890b66 0x16ce1f8872b1916 0x14c438b8b990b85))) (q (q (w 0x16cc01880351486 0xb6442585b38e56 0x243216cc32105d2 0x219c47e890303fe) (w 0x1cac15e835906ca 0x1fb456442e98642 0x1e7419082e90bf2 0xba65a5875d0bd6)) (q (w 0x1ba313c73f19b5 0x1d8417486271732 0xba6280811b1696 0x2b22257c321095d) (w 0x25fa313c3211f9a 0x74c0378589161a 0x36cc45183eb07e2 0xb6442582e90c4e))))) (q (q (q (q (w 0x26bc59885010236 0x4c0d889b914aa 0xed40e18abe8363 0x2d2a0e1c0131662) (w 0x74e39584af1226 0xd943cc905106b5 0x46c0e9890903de 0x24220e9c3210e56)) (q (w 0x322c2f58793145e 0x1cac25781d30902 0x2b4a0e9c9b91b62 0x21ac0ff41ef942a) (w 0x7bc6f9891d1246 0x1e620e9c3cb03a6 0x37cc2f585b3125a 0xc843958c8f1be2))) (q (q (w 0xf2c85f8db314aa 0x70c0098b3103a6 0x36c44258d0b0362 0x70e10487a48363) (w 0x2ecc5b6863d0ed9 0x24f406e8d090e0e 0x7fe629884083a7 0x11d20d8c1b103a5)) (q (w 0x6c4009405380a6 0x6c44a38b308363 0xd9419f41d3837a 0x40344ce42d98642) (w 0xcfe0cc83f485d3 0x74e49e81d31b61 0xd961878311129d 0x2fc21f8c5971689)))) (q (q (q (w 0xd946844481843e 0x37460d45b3967a 0x6c459885b30b12 0xc942be45b383a6) (w 0x355c39583bd07d6 0x74c0de81b117ae 0x6c65fb8b310b66 0x3c2a0decc1b1285)) (q (w 0x10020e9c85b169a 0x353c26e457d854e 0x160e2c185fa8b67 0x2dba0d8c1b111e5) (w 0x14240e54627886e 0x23e2334c5970b16 0x3b1a33bc9191936 0x6c4449469f8446))) (q (q (w 0x1e462998d988d9b 0x1f1619780c9040d 0x1dcc383859d104e 0x1f123f6ceb10eda) (w 0x1d1474747c5969e 0x14dc4df4801904e 0x1e0c42bcf4d1c6e 0x15262a489ae90d7)) (q (w 0x1002445cd5b1d11 0x87473e48e3858e 0x3e0c363421d8f8a 0x13ec55344c5898a) (w 0xc841b183588f8b 0x7a4832805a91cf 0x23ce0c8888e91df 0x1004152828d1459))))))))) (q (q (q (q (q (q (q (q (w 0x1d1c3b68393030e 0x100452a8bae851b 0x582152c7410f12 0xc8453948ff89fa) (w 0x1dcc3a38eae9207 0xf2c0b190490ede 0x240e2c48903076a 0x217439583212049)) (q (w 0x21f242ec90301e6 0x1cac42e84af19e2 0x23ea42ecdef1e2a 0xc44784903842a) (w 0x51e76a814691e3 0x31da486c6971775 0x2fa406880e50cd2 0x3ac47474913886e))) (q (q (w 0x247616a89289233 0x2eda490c5331ca1 0xaac3c449238dc6 0x9fc1eb43938726) (w 0x299a1ebc3b91bd2 0x6b461d49298622 0x24ae2ca84010806 0x22ba35ac6b51c95)) (q (w 0x63c3c548af9ef2 0x3cc0c1492d872a 0xc9478e41838782 0x4c63ad81309263) (w 0x20ca4a3c4eb0dfd 0x1a0c3b54961902e 0x1a443b9497d8e86 0xb841668aaa933f)))) (q (q (q (w 0x1c941ba8be0935b 0x1cdc2ae873c937f 0x270e06d8cd08abb 0x2cea4edc7470e1d) (w 0x1e224eec375021e 0xb8412f49e38e9a 0x1af4118865293cf 0x1af6389901e8ca7)) (q (w 0x2ba24f8c4992001 0xd9419643cd879a 0x28be0968e14940f 0x33ea495cfff1255) (w 0x2dac3c480b703ee 0xe4c00f86c915ce 0x7e405c8cf8949f 0x2dac1ca87890cde))) (q (q (w 0x1ea205cc393003e 0xd0a00ec01d016e 0x79c20f41f9877e 0x105c0f3850294f3) (w 0x16844cf4a7b883e 0x2a9e1f0906e933f 0x2b22541ca831801 0x111a557c0c51842)) (q (w 0x16146024ab1896e 0x130c53888269587 0x1a4476c44c39d62 0x1976474865c95c3) (w 0x2b8258cc0c920f1 0x1b2c37c4ae18422 0x184405182609647 0x18fa599c1c50082))))) (q (q (q (q (w 0x15ac3874b418d12 0x243610a890c968b 0x14045a4c1b10209 0xee41eb818096df) (w 0x2dce3448ed887af 0xa1e60c828710b5 0x2fc2b781650fd1 0x61c201876d0ede)) (q (w 0x1d1c18b834b072a 0x15be71187d282cb 0x3a023e9c3b70681 0xf7c41e47e98d2e) (w 0x2e825bbc41f0832 0x6bc30545bd8b7a 0x2eee72082c8975f 0x3f1a5eac2a71981))) (q (q (w 0x1d845a54be18e2a 0x6ac0924b4b87b6 0xeac1a04bf38206 0x106c6398de89803) (w 0x308e3488cc6980b 0x30ae3a2858d0ed5 0x301617f83c51809 0x147210ec21d1231)) (q (w 0x3c3248cc4fb0a72 0x1a7c73e4c3b8762 0x32d2629cb191e72 0xe0453d4c598792) (w 0x31ce184850298db 0x107a640c1592081 0x1df2639c41918e6 0x140a653c75b0762)))) (q (q (q (w 0x32c620f841905fa 0x1e32644c5431911 0x8f44424cb59c82 0x2ebe2cd8bae99a3) (w 0x130a66dc69f104d 0x8c19a4207840e 0x14a25b6c0e516da 0x1a243b94ce58b32)) (q (w 0x3d4a678c59919df 0xb843774cf5878e 0x1d3405c4cf989b2 0x2e1c36d90649a17) (w 0x293a68cc3c70eb6 0x2bc48324a4f8e9a 0x352602a810f1912 0xcbc07280d1040d))) (q (q (w 0x12fe25f85e49a9f 0x140a103c8e9040d 0xec453d84190606 0x176c62e4d578702) (w 0x35865a488929ab7 0x2ce26b1c57b10e9 0x152c1258b3103be 0xdc46b0887110d2)) (q (w 0x2234012805b1bf2 0x261c80a802f1106 0x22b4192836107aa 0x77e01880331fea) (w 0x4c4035815b19d5 0x7d4265848d0af2 0x2a7c27d85330a62 0x77c58381b113ae)))))) (q (q (q (q (q (w 0x2240438081006a 0xc941b083d5130e 0x225c01880331fea 0x3b7c1528b068263) (w 0x358401a888d004a 0x225c09888a9130e 0x22b46b1836107aa 0xc446283251fea)) (q (w 0x22404380810066 0x29444d7413190ea 0x6c44eb879110ba 0x2c1c1b1898707ee) (w 0x3d6c6fc83611e4e 0x20401a80330062 0xe4443a8089010e 0x314c4d7415b8262))) (q (q (w 0x2a7c76f8533160e 0x220c44680250062 0x21c43a38875006a 0x21c20efc13102b6) (w 0x224c098815b144a 0x356c456415b83be 0xd5c38d83e10a62 0x56c430836d06ba)) (q (w 0x21d401a80330062 0x226c2f58e1c82b7 0x21840828bcf0cce 0x224c0ad89870362) (w 0x1d1c43a803503be 0x295a0adc1311152 0xbc01884032186 0x3d6c1b18f2683bf)))) (q (q (q (w 0x56c44b41f590ea 0x92e7928b3082b7 0x2292152cae315d1 0x3f0c4eb485d94ba) (w 0x20404480870362 0x21741ba8b071b62 0x2f3c4c38875114a 0x226e52a8b0690bb)) (q (w 0x21c4528d03910d1 0x6c44308df906e2 0x87c4364b399126 0x354598902b1706) (w 0x21c45838311065e 0x21d443484af06e2 0x33aa257c15b0262 0x21d4583838f207a))) (q (q (w 0x261c257824f0e66 0x21c21c7c85d02b6 0x12bc1c78df92072 0x4c443a80330062) (w 0x21d401980311672 0x21821c7c9870262 0x21c409881b103be 0x21b2257c8750642)) (q (w 0x99c8138869191e 0x2c1c16181b91662 0x275c0ef84010806 0xd741908871095e) (w 0xbc0188bcf071e 0x22404380810066 0x261c0ad813110ea 0x2e0c14580b88373))))) (q (q (q (q (w 0x941978b6b0802 0xc84438874d1106 0x1e0c1fb8361061a 0xcc01889870372) (w 0xe4443a8089010e 0x342458340b98262 0x224a0efc36d0373 0x7d44388131144a)) (q (w 0x774598428b8172 0x314071814106c3 0xbc1458861065e 0x4c4188889303be) (w 0xc405c81f510e2 0xf2459841df90ea 0x218476f88968517 0xd44d38b311c0a))) (q (q (w 0xcc1ae871910e2 0xdac528435d8062 0x56c43a81df06ba 0x2e40fa88710622) (w 0x3c9458340b98262 0x21d42bd80b88263 0x56e358889e8173 0x77e078837d11e1)) (q (w 0xec44388e7f130d 0x220c44680252076 0x7d63ad877f0172 0x101a1aeca3f10e1) (w 0x7744c383891482 0x23c439983450066 0xc406281430352 0x21a21c7c0b9005e)))) (q (q (q (w 0x7cc1fbc3811966 0x21c40438081071e 0x3140a188f10172 0xc3c197802f0062) (w 0x2e21c7c0b910e2 0xffc43644af947e 0x147438d8ef10af7 0x3cfc3f746b190d2)) (q (w 0x1b5c4208dff118a 0x16dc0b6857b0932 0x7cc35885c902ee 0xde40d4898700b6) (w 0x77c478814310d2 0xbc018838f01e2 0x21c04080350066 0x228a0b6c0b90112))) (q (q (w 0x22fc4548dad15c6 0xf2c1a087191e7e 0x23c41be8869130e 0x21a42bd83292096) (w 0x7cc82588f106fa 0x224c04380810352 0x26bc4c3832902da 0x2cc45348a9083bf)) (q (w 0x261c0ef81432096 0x26bc01a802f0062 0x77e194816d1126 0xc41c7ca690c15) (w 0x774598859b006a 0x77c1bc81490352 0x224c4d7802f0062 0x100c4c341df82da))))))) (q (q (q (q (q (q (w 0x26bc2cd8b3103ba 0xe3c0d4816d1126 0x26bc01a80310352 0x5b45fe814282db) (w 0xbc01881df10e2 0x6cc092416d8172 0x1c5c3be41df8206 0xf2e3888ef8871f)) (q (w 0x22a4381904303e9 0x292c4628c5d0f16 0x39443948431115a 0x2240438081153e) (w 0xd4018829f0bb6 0xe3c6658eb883eb 0x21f459888a90792 0x224c0d8859b0b32))) (q (q (w 0x7d62c489af03ea 0x225a1c7c3c515d1 0x7d60b68b0703ea 0x2ba22bdcc370a39) (w 0x312459846b19e26 0xf0c1e08abf1152 0x71430847ef8756 0x36470f485d9a02)) (q (w 0x132c2bc817e90eb 0x30dc29648f1967e 0x21c3f788f10e52 0x2cc40e3887d0352) (w 0xa7c2ed860b0376 0x2c1c0fa80350062 0x3e824d3c9af02da 0x2a7c296889309e6)))) (q (q (q (w 0x2312520c0350062 0x22b44788a4b075e 0x269c4388a410e52 0x71c0dd887d1662) (w 0xa7c2ed860b0352 0x20401a8031112e 0x2c1c4d78089010e 0x2e24d3c1f502da)) (q (w 0x224a1aec0c506ba 0xc454f8e5b1046 0x31405c8345006a 0x14342bc83ca9047) (w 0x3d7c4568b3f0996 0x6ec4118b310e52 0x225c14f85db0c16 0xd401880c506ba))) (q (q (w 0x5b458389af010e 0x18fa0b6c9a703ea 0x29920facb810046 0x12ec605833d1586) (w 0xbc0188ad106ee 0x13ec04080350066 0x2e21aec5011ebe 0x2b6c44f43cb8696)) (q (w 0xf2c08e84ae8977 0xcc55943cb960e 0x2f0405c44af805e 0xcc25788690976) (w 0x26bc0e3887d112e 0x12be1e58871160e 0x17240c184b70ac5 0x310c0b044b781e6))))) (q (q (q (q (w 0x2040c1817f00d6 0x1ae25b80f3010e 0x214c3638a1f1081 0x1fc52586d70d12) (w 0x2f4c2ed88f10ed6 0x1c5479f85310e8e 0xcc44680250062 0x198c05c8087006a)) (q (w 0x3cc44b84fb14e6 0x1ac2e588a90b12 0x21a40d981c50932 0x12dc44b87ef06ba) (w 0x6ec598816d0aca 0x2c1c4d781c710fa 0xd02035c7330352 0x5fc2c2818394ca))) (q (q (w 0x13ec079806b0b6e 0x21c43f784af0aca 0x6ec43e8b310796 0xd401881a9038e) (w 0x2c1c0b689af0e66 0x11142b1406b912e 0xcc056435d8e66 0x2f7443483770a6a)) (q (w 0x2224035835d018a 0x123444b816d0a6a 0x2f5412e40ad960e 0xd760238d1f176a) (w 0xf2e4c3806b0805 0x300443e40ad815a 0x31246e68715118a 0x15e459888a90a62)))) (q (q (q (w 0x2b42db85170b6a 0x21c04080350062 0x5b427d89af0112 0x11c5da40ad912e) (w 0x182c2ed8182891b 0xd401885890a2e 0x1fbc44b816d09f6 0x12444514183935e)) (q (w 0x14c42ed84cb1cc2 0xd401980310e5a 0x124627d89af010e 0x3cc6228bc110d1) (w 0x41cc4548e6b1662 0xc429885db0996 0x26bc05c8087006a 0x3ce248884109f6))) (q (q (w 0x3141bb8bdd10d1 0x3cc38a83410676 0x2c1c4d787ef0306 0x5b429a888900d6) (w 0x2b61e580ad112e 0x1ca44208e6d1159 0x39842ed85310e5a 0x21a2079c0350062)) (q (w 0x2ba44138f71159e 0x1fb43a1859d1146 0x30ac3b6877301e6 0xbc441888d004a) (w 0x314a0c1cb190066 0x220c44680250ed2 0x124639485308797 0x182c63785db179e)))))) (q (q (q (q (q (w 0xf2c257c0350062 0x26bc454832d0306 0x2b44388efd09f6 0x225c0b685351112) (w 0x419a1e5c06b160e 0xc458a877f0e22 0x126225bc087006a 0x12dc2da85c71c66)) (q (w 0x2e9225bc89709f6 0x1264222821f13d6 0x1a9434e86a310da 0x12dc33d80f31146) (w 0x1ac05c89af0796 0x5b429a888909f6 0x3ce0568871112e 0xf241e5c56f130d))) (q (q (w 0x2e4441888d004a 0x2ba41e283ca8933 0x12bc0c18769043a 0x35459884991152) (w 0x3bf4079832f065a 0x14d444480ad10e2 0x220c446802509f6 0x2e4583816d135e)) (q (w 0x21c2056c06b112e 0x21f405c87ef1fa6 0x19ec54e40f38362 0xc8c3b288928307) (w 0xf2e1bb8438843b 0x210405c8bc110d2 0x176c018821d16b2 0x159403588970c16)))) (q (q (q (w 0x6c443e873302da 0x2c1c056889301e6 0x3cc3ad8f19135e 0x26bc58380ad1126) (w 0x12665eb8ba0843b 0x228c1198a9910d1 0x1e5438d8958895f 0x2f5c3948a430a62)) (q (w 0x225c01a8031179e 0x36c24d8afa896f 0x1434285870f1082 0x9427987130cb2) (w 0x12ee7ce8033111a 0x2d6442086bb095d 0x1d344f186b30976 0x133c25b85dd15ce))) (q (q (w 0xc430586110bb6 0x6c443e88970172 0x14c43888ba0895f 0x210225dc0350062) (w 0x1c4c32c870f0c92 0x1acc2ed84bb09e6 0x2b9c3a689e31496 0x2afc25785890932)) (q (w 0x1ac44b8033043a 0x21f4399816d0aca 0x2b444980f30362 0x8764d78b070172) (w 0xd401789550a15 0x10c451c8512895f 0x13cc298871508ea 0xd40178031095e))))) (q (q (q (q (w 0x133c2ed859901e6 0x22a42cc8ea50c22 0x15940358897043a 0x2b4449873302da) (w 0x21c2035c9af160e 0x2b4449806b1a12 0x2a2c454406b960e 0x3cc2868c290b12)) (q (w 0xc3458380f31472 0x231418788710e1a 0x22405c806b062e 0x2b64d780870102) (w 0x34c10ecf791661 0x311c3e988a881a7 0x34c3d587d901d6 0x2c1c4418025018a))) (q (q (w 0xc6c18c8707061a 0xc5c462830f10e2 0x275c4d780b900d6 0x2040448087015a) (w 0x1e243618baa81a7 0x1c1c095803d0086 0x3ae05c831b0632 0x34c07581bb0439)) (q (w 0x14c4444872d1082 0x2b44eb84fb0a6a 0xd401885db0bc2 0x225c583816d135e) (w 0xc5c462830f10e2 0x20404480b900d6 0x1ac383878b010e 0x1ccc7178564815b)))) (q (q (q (w 0x225c394830d02da 0x23140568bcf0ec2 0x22405c806b062e 0x1c72069c0870102) (w 0x199c45440eb861a 0x3cc0758525096e 0x26bc06985351126 0x1ca43838b0702da)) (q (w 0x2b45e78761112e 0x2e40358317118a 0x1ae04380810112 0x2b607883790685) (w 0x1ac0b68539112d 0xcc0178aca81a7 0x96c04d825c81d7 0x412c1bc81408137))) (q (q (w 0x774017803110e2 0x2e40358aaf01e7 0xbc018814104da 0x77603581dd0066) (w 0x7741c08d3f10d1 0x223401280f3135e 0x222406988931106 0x225c035816d0a86)) (q (w 0x15bc196416d9662 0x21c40eec30f065e 0x220c446802506fa 0x50405c89af130e) (w 0x876035802f0062 0xc3438a8bc119d9 0x21a41c483cf0682 0xbc0188141043a)))))))) (q (q (q (q (q (q (q (w 0x1ccc03580350066 0x2cc45cc80b9068a 0x2e20b6c16d130e 0x5b4035904b17fa) (w 0x940ee416d9662 0x2e44c38883111a 0x1ac825834083bb 0x77443883b51e7e)) (q (w 0x224c4d788bf118a 0x2240b688a901a6 0x77659880870102 0x21a210ec59918fd) (w 0x2ba441380eb1ee2 0xcb41038743094a 0x199c63f8a710ee6 0x220c446802516da))) (q (q (w 0x166405c89f9061e 0x3cc4d7816d1152 0x224c0358b3103ba 0x124444b40eb81a6) (w 0x3ce01a803109e6 0x5b63948c370a61 0x26bc0758dcd130d 0x1fbc7fd806a83bb)) (q (w 0x1742035c9af03ba 0x126455185f10972 0x14c42ed8a4b179e 0x22a444b80350062) (w 0x1c5438d8f3f1892 0x3ac0b187ef00d6 0x1ae0ee80d3135e 0x2e40358ddf10e1)))) (q (q (q (w 0x1ae069889301d6 0x131a069cc4315d1 0x32e445640eb8962 0xd40188ea7053e) (w 0x270a0eec0b9068a 0x21143d488390b4a 0x4046d2866f108e 0x278c5258b6b063a)) (q (w 0x220c44680250d92 0x15dc05c8995062e 0x17ac25b420781ae 0x21a21c4c897179e) (w 0x212456887cd04e6 0x81c1568da515d2 0x77429d888915ce 0x9458380d7132a))) (q (q (w 0x17f4019802f111a 0xe2452589e3112e 0x1ac03d88a90786 0x14fc14f41dd8172) (w 0xe2452585db03ba 0xc403d88a90786 0x77644b806b006a 0x14fc0f583790291)) (q (w 0x3002103c02f0062 0x3cfc280816301ee 0x20404481dd118a 0x1ac44b8207010e) (w 0xd4019857e83bb 0x21a41198eca8713 0x2e420d82c3060a 0x2842198464876b))))) (q (q (q (q (w 0x10c337812b1072 0x14ec0a988890736 0x212414f87e30f9a 0x176c6c882ad108a) (w 0x292c4f18da50202 0xc5c4ca86c915ce 0x225c01a80250062 0x223444184a30172)) (q (w 0x56a1e7c06b0bfa 0x119421988390d82 0x2234021812b0142 0x22243598d911106) (w 0xc42ed829f0a76 0x21140358897006a 0xab401e8de282b7 0x56c0e687cd0256))) (q (q (w 0x2114424884d0fe2 0x2e43c480251b4a 0x17f444688830946 0x176c14f853b1112) (w 0x1ac44b80350062 0x3d544548c5d1c0e 0x223425183cf118a 0x22404380811106)) (q (w 0x225c1038b070bfa 0x77459880b900d6 0x3ac6db415b90fa 0x1c5c2c481810b86) (w 0x14ec28681610e36 0xa7c0798a430a62 0x2f3c2f587291696 0x20401a803102b6)))) (q (q (q (w 0x1ac0f28897010e 0x21f40ee8b310782 0x2f3c2f5816c81d7 0xf0444b80350062) (w 0x350c1da88a281e7 0x14ec44483891082 0x278c2ed86b3053e 0xc455f83fb1496)) (q (w 0xd140448087006a 0x3cc7c087830172 0x7941e080eb018a 0x81c58381dd1662) (w 0x3ae035889710fa 0xa7c2f58d611159 0x3ac0d888610a7e 0xd40188501112e))) (q (q (w 0x3c6c46240eb80d6 0xfe43a0874d1152 0x2e41a283fd0f16 0xc414f88ab0bb6) (w 0x1ca445687c5006a 0x275c29984fb1d72 0x204044808701d6 0xeac58440f380d6)) (q (w 0x22a452588c5189e 0x22b4079887d0b7a 0x1c4439485db1156 0x13ec2998eb9053e) (w 0x1ac01a80310f8a 0x22404380eb13ae 0x502075c8970102 0x3ce7e9886107ee)))))) (q (q (q (q (q (w 0x275c430854b15b9 0xbc01880e301aa 0x31404480870102 0x16fc5a1889682b7) (w 0x5b6062815b1662 0xcbc0b68533112d 0x3ac43880b9061e 0x224a0b6c87d00d6)) (q (w 0x2cc40f2816d01e6 0xc419780c502b6 0x21c4187806b005e 0x1ae43e80b901d6) (w 0xe2a079c5911289 0x56e20d841905f2 0x220c44680251cfd 0x1ac05c80eb10e2))) (q (q (w 0x1ae34e8778804b 0x6c444b885713ad 0x151444b40eb960e 0x3d8c0758025114a) (w 0x1e0c04480870102 0x9445280b9068a 0x6c458340b9930e 0x2ba2075c8930ab2)) (q (w 0xe0c136416d9452 0xcc0178025114a 0x3ae2a680ea8067 0x261c7f280b9179d) (w 0x166451040b9804a 0x7765118840839b 0x1152103c64708a5 0x1b44420426d8c8e)))) (q (q (q (w 0xe2632b8840853f 0x21021dac6591081 0x191c2fc43cf8cb6 0xfe6396884087ef) (w 0x2102219c7271081 0x1b6442044538d96 0x1246369884088ab 0x2102227c44f1081)) (q (w 0x91c42042438486 0x128e5888840848f 0x2102257cadb1081 0x2e6c42044b1997a) (w 0xdce1b98840896f 0x210225dcec31081 0x347442045259722 0x15665c288408a9b))) (q (q (w 0x21022b1cb591081 0x31c442045658bb2 0x15de6b888408adf 0x210223bc4771081) (w 0x1e6c420457fa0e2 0x16f63238d4a8b6f 0x21022c0c6470b01 0x2c8c42045c39506)) (q (w 0x17e649888408bb3 0x34ea15cc6470571 0x9445246478c8e 0x267232bcfe30c93) (w 0xdec49e8e170a82 0x2b243248035005e 0x21c4eb81b1130e 0xbe42580810112))))) (q (q (q (q (w 0x195c3248be70ab9 0xbe425802f0236 0x212a040c3c90025 0xbc58386491d0e) (w 0x3f947a6905a810f 0x212c3248025130e 0x2c1c3248087070a 0x14dc70d4025805e)) (q (w 0xbe32480350062 0x2f3a018c6b3079d 0xdec52e40359fca 0x226659893c810f) (w 0x96012802f1095 0x9601280330171 0x16643448eb30399 0x38c6168332805f))) (q (q (w 0x2a1c29840338b4e 0x89c07e86611096 0x10b457386c91782 0x943a68317085e) (w 0xf0c1bb841e8173 0xcce06a8a3e839b 0x431a029c4eb00a5 0x9406280d52092)) (q (w 0x157616a86e88a83 0x6c44498fb71661 0x42244c38bf7130e 0x261c0d888930a82) (w 0x92a2a0c93d0ece 0x1d542a0877d0792 0x33aa324c93d157e 0x224c86386579ebe)))) (q (q (q (w 0x19245d089870362 0x27c2324c0250eaa 0x19662fe854b2022 0x79420c83e51de9) (w 0x3dc19083370672 0x122c249849501f2 0x2ea219bc025179e 0x1e4442543398e8e)) (q (w 0xcdc38a842d0cb7 0x196c4494337979e 0x10b438a8b070362 0xcde5e78337130e) (w 0x212a1dbc3b71515 0x199e696865b8e52 0x9419b8bcf1b72 0x16244908db0866f))) (q (q (w 0x224c215884b18de 0x1a9601280130362 0x4042365c1b10cad 0x1b2c86386d194aa) (w 0x1a940d888930a82 0x25ba352c02507fa 0x2f3c21786490cb6 0xff42a086d1004a)) (q (w 0x15060d888930d4a 0x946dc8f3f0ccd 0x1d0c3a288588c93 0x2c643b7877301b2) (w 0x192449e8c69184a 0x431c8198589168e 0x10bc40884c90842 0x4c5e781b11126))))))) (w 0x19260128abf0a82 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(8,14942159955973048942596),(9,2064508),(14,119988322720104708374110214),(18,135),(23,563012082338537545),(24,108862792130662),(25,4612172453919945162781),(26,17046634561),(36,9740061028098951421956),(37,9740205143287027277828),(38,9740205152083120300036),(41,8892235975917911220369),(43,92369178460297),(44,109961364504713),(45,139653010686105),(46,66498742336049359281422377),(53,1139548160853369052),(55,66498742336049359281397801),(58,549493036313624595),(61,68725181472797),(62,61026049794084),(63,14942214005766452543494),(64,106115556941948),(67,140204444229813),(68,12080046121),(70,9224218816401005355167),(71,609124836751509062139663032454),(76,53332622319625),(77,22542538801169),(86,959372836119945369),(89,1085498367919399057),(92,1107955331281379369),(97,382836206641291283),(105,102816485113900),(117,136903761928257),(119,1139531116745236628),(121,68725584338964),(127,382823562593116179),(130,116556755902488),(131,1252017190694215698),(132,1252030385236402194),(136,968374536876777616),(137,100066162573463),(138,117658348617879),(139,963870386419859607),(140,117659959279767),(145,2292179709278148300181285718179856),(152,83566843568157),(153,69826572361793),(154,55617081717386495095152791),(155,14462814868921438257198),(156,534854176828936409132123234454),(157,109961968525449),(158,53332622581777),(163,65289890294415920385392776),(171,10404391531424638001170),(173,5030515483991691649145729809907864),(175,119857371897885),(178,4612037335486569078839),(182,1121502422235496492),(183,8154023897059201384501),(184,106115691405438),(188,9408924974858399776943),(190,8892235968219786322073),(193,139101174456429),(195,549474892626935839),(197,68726054035524),(216,5704785945),(220,83568588398642),(222,963869282478497812),(225,118779396932022972971008004),(229,222852783929062298521679478788),(230,9334921795542730481824),(231,139100771557460),(233,631424986976153409112209752198),(238,6789226074625289551974),(239,436879402505281556),(241,8191327264457341984921),(247,16106659885),(250,59380540915717),(252,869295895300382868),(254,7181017129),(255,140203907399782),(259,13423403111),(270,68725986992196),(282,1121527162387873894),(285,10846928735012546469922),(286,10847144907794660253730),(287,10847144912193109418018),(289,96218610196582),(290,842266049318912044),(291,100617059360870),(292,100067236446375),(293,85765866823705),(294,100067236438119),(297,999917878962077875),(300,2398315445104255746056),(306,534841180249096177520994607154),(308,534850550051423522048869318800),(310,14362927207),(313,184663529318678545),(316,549493036313698323),(317,6044460151296494579917000215379994),(321,131403183644839),(323,477901681540651190555749097606),(325,139101174472732),(326,2535578522601710553129703453097990),(329,10323059698186064803007398237336947566836132839428),(335,140203907735654),(338,1139548160852983852),(345,1144046262788374705),(346,100067035119783),(348,131957435752551),(356,62129789329453),(360,68727060734029),(364,100617462030484),(372,2039880),(374,6936818041063988338828),(376,1085464828586475654),(398,69822948155427),(403,619044377214654560521313239220),(409,30240126771225),(411,1013393489042325562),(412,8389533755),(415,7084410014100092207265),(423,247718871904198665),(424,32439284318230),(425,8191322751510859112615),(427,855785096552431766),(430,180760706198290195289118810128),(431,29924234800717893378031620),(432,106113677860892),(434,102266795630643),(436,136903694672053),(441,136901479964774),(452,135255903748198),(454,614073272288864172512975716500),(455,106115556941868),(457,572024226845179951),(459,46733808017427),(460,8389361741),(462,3570132465858263811203232050970677),(463,855787295844155546),(466,414377898519330841),(467,8744815140217403359386),(474,135255903486054),(475,139102986395829),(485,1139516821147656361),(486,139100905971756),(487,130855172620390),(491,544751954856225219438200324230),(499,269896318663066720822047588356),(500,12949938620908582281220),(504,53332018831380),(507,1080995317913337959),(508,16577650790),(511,35737148137504),(516,8389304397),(519,1085497264380567677),(528,67),(533,1613958),(534,199),(535,1728646),(537,17114783846),(540,139100771778741),(544,11953868503918762827780),(545,70730277996751719241498825),(546,13691846853),(547,14228750533),(549,21878079559),(550,21878325319),(551,118210990497894),(552,14362935495),(553,132507192090726),(554,140203772993638),(563,8117526774615044055188),(564,138546988474418),(571,7933005282983690838118),(574,309510702373001217959620902918),(575,1139545958205792390),(576,486435493899575341),(579,14942340130748496445506),(580,67626139820105),(581,1679494),(582,3800358072196287201305),(584,132507191599206),(585,1794182),(586,1925254),(588,1139531664957284478),(590,53332622811168),(593,7969961829224621981798),(599,118210990227558),(600,1148550410090709094),(603,58337423106461691351711846),(605,1108018015256232038),(606,53332488216599),(607,10884146518071693852718),(608,77076142272406910624071814),(609,14610384303065865404461),(610,311994743918519630106273644550),(611,1080978823225868432),(612,7),(613,1144037465621479582),(614,1076457628526428294),(621,12396644407632368042000),(622,12396716465226405969936),(623,12396716473473078755344),(631,1008921229187940496),(632,46732801318917),(636,1787978535727161362),(641,869299743993495686),(642,7248175140),(647,46734747705364),(648,445906946349367316),(658,130856313757798),(660,563012082002993172),(661,3557105684),(663,14832083003),(672,16979075097),(676,136903762026592),(678,1071974922304405606),(680,34155032393462085966864390),(684,7933045818130055766118),(685,62126769283089),(686,508967238280519721),(688,98961751203865),(689,8191322758109136601190),(690,140203706073190),(695,968384433085554790),(698,1085497266058690705),(699,58337423065929294168506470),(701,8117540287062321045652),(702,4362461223),(703,7010586999660439847014),(704,864747757867892772),(705,1144052309028421790),(714,8389353501),(725,6936791021106028027912),(729,18610835004355367077211853694760435716),(731,130854166012006),(734,1080995318114664551),(737,855785096552456294),(745,1135030266232471708),(747,508957341132627988),(748,1085497268340392038),(753,1576329145188302878),(754,13503584176538450182190),(763,1008928926708973726),(764,7010605022307299934310),(765,1144036915530088606),(769,35736879603729),(777,71939019177761330239701044),(787,46734143561753),(794,56629546762275),(803,1080995317913362535),(804,666602018445934617),(809,508963387439702057),(810,69827377856604),(811,815233451808006169),(812,76473192180281568591970457),(813,2089207),(814,20771337580030681127386421645872775172),(815,508960089106292781),(816,1108016363505762406),(818,103916399665180),(820,1967624014094070632881515929845764),(821,549500184615862322),(827,76471421103678956757155880),(831,8389533803),(847,14647012061240331747334),(850,8523358233),(854,138554573168812),(856,869294245227429932),(858,62129588461638),(860,1260143205206608170497214324796108801478541316),(862,9224425999028509573298),(866,119989023840511191697997830),(867,13503584177088541573166),(868,3959873558),(870,14227611673),(877,9224218816401341014189),(878,1144046262788374702),(882,1338767792904755858476653420265476),(893,1085498366040080493),(898,1148555356215328902),(912,7969961829224420925593),(919,69822679605275),(925,1121531561642467481),(933,83022322073625),(936,25088088696799575236804612),(937,118781610915157872095215674),(945,4888575758291153446160486982844550),(962,572024779554152486),(967,6752319071826200821812),(974,140203706269886),(975,5172633493306766826251792090005536),(976,14351864145614343290884),(977,14352044320389790793794),(978,14499438098204019703812),(979,1926992330709070757955680631570436),(980,14647012050793696116740),(981,14794586003383372529668),(982,14794766178158820032578),(983,14610172612439680614406),(984,15089733908562725355524),(985,15089787958356128956422),(988,3252489),(989,3318025),(990,3350793),(992,3219725),(995,14351918195407746891782),(996,14462598659850004201478),(997,29017724957495256529747986),(998,14794640053176776130566),(999,1801489334609272850),(1000,2231320101671337131886455503847430),(1002,99516071190556),(1003,3252501),(1005,3350805),(1007,3252503),(1008,6913015815),(1009,3219739),(1010,163424406938748711427205283844),(1012,8389165101),(1013,905332938588864564),(1018,1338767792904755849467804898082820),(1019,3350821),(1021,3252519),(1023,3350823),(1024,119688268305301607734149186),(1026,68725584339012),(1029,277332120402588647808542720046),(1030,122105640140007374858846224),(1031,3350833),(1032,79),(1033,207996898847158477818741964804),(1034,3219781),(1035,3252549),(1036,3318085),(1038,3252551),(1039,46732801359877),(1042,163418362162049664093891117060),(1043,14610298737421724516418),(1044,1085497266528592041),(1045,3219805),(1046,15053020595190753755202),(1047,46732801245213),(1050,10884011393588184809488),(1052,14499618272979467206722),(1053,1139532766214004890),(1054,869292046204256390),(1061,214),(1064,619042866131027395395489865862),(1066,20770911632097239134254475812924342276),(1069,95668115996806),(1070,153825244086829875345467957825136062767110),(1074,65289410679062857581273236),(1077,9408960992110882242712),(1082,29140413784069),(1084,68725181423645),(1088,990909028023566470),(1090,3691421734),(1093,139100771688560),(1095,3691421718),(1096,8254824484),(1097,1736788),(1100,463903200232415267),(1101,10201342017),(1102,572019278774394921),(1111,7859155248046590361624),(1119,68725986992187),(1121,69827377766485),(1129,69822679621663),(1130,855784546662424678),(1133,53881774350341),(1135,46732801286169),(1137,4362461229),(1138,450567),(1139,9076667383459068944550),(1140,5704687635),(1141,972888031773270150),(1143,9371729704300569567366),(1145,52230493741087),(1151,959382731590189211),(1153,864783491727204389),(1154,57430913249740898260172950),(1157,61026586738735),(1158,8388976681),(1161,29319587423468194776776710),(1162,46732801318937),(1163,548900),(1164,990910129816936596),(1165,153825742405334092676031109087219173867524),(1166,62125427204134),(1167,8744815141316982169778),(1169,34156250072246625629446180),(1170,3557138452),(1171,1139513522411446420),(1172,3959857197),(1173,37783101178434879249162246),(1174,572024226845179935),(1177,572010485164548127),(1182,1474612),(1186,50583642480660),(1187,1085498365570318481),(1190,959367338091946137),(1197,16040419373),(1200,2761029),(1204,4685909893919564849181),(1209,508960090381090833),(1210,12214247475),(1213,1139510222869700636),(1214,8389484636),(1217,69822679752751),(1219,1572928),(1221,653654103178505948025053118473),(1222,1121499123700441241),(1224,3221561351),(1225,132042519677083008819631920249563324235782),(1226,32439284260889),(1228,202684525636100104),(1230,1638472),(1231,563012082338209821),(1232,990909029164671124),(1233,58337570675921678262050950),(1237,1080956277935153192),(1238,18777495598732707710884511605890203654),(1239,1835104),(1240,1139548157295591468),(1241,166075409153982030377393622755871522078724),(1243,105015240040582),(1244,2031736),(1246,172883715272948066476242123497633375895556),(1247,136903627563161),(1248,436899745081212959),(1250,237708063994554906109565665286),(1252,16711868569),(1253,8191327264457341788313),(1257,508960088569225245),(1258,53332488495121),(1260,1148555358362910816),(1261,563003834994483250),(1262,9408960992109137420441),(1263,56630553681956),(1264,1144019321196298385),(1265,8523726907),(1266,46734143701000),(1267,508929300431511560),(1268,4361195967071186534164319375302816),(1271,1139543211641249949),(1272,8634067138275356352716),(1276,50583239565331),(1277,10256772556582583205911),(1282,314470925601220898813535977478),(1283,102266795630628),(1284,2150175605558407404426254113677318),(1287,7248633924),(1288,1135043461646319725),(1289,65289927187904619238072468),(1290,7583834157),(1291,508960089374457885),(1292,508963389318815791),(1293,828761848849604761),(1294,6644228134),(1295,60480052191273),(1298,46733204037657),(1299,828755249295925287),(1301,1582186420220897410657437207363590),(1302,2271823009066154195719340926566406),(1303,100066363891861),(1304,8389492795),(1305,1139548160517480629),(1306,1139548160517644384),(1307,2150158270771006118228631549427716),(1308,103366241173525),(1309,864796144299327633),(1310,10133889074),(1311,3691421716),(1314,116558433640501),(1315,102266796236867),(1316,7121298999747328475305),(1317,8523595835),(1318,117110270763161),(1319,2576029445582633020405649082851334),(1321,1121531561441140889),(1322,6510092313),(1323,3959857172),(1324,3557179433),(1325,132507057365116),(1326,17114800312),(1327,136905708019893),(1328,136905708019881),(1329,101166882299943),(1331,3557179437),(1333,29140413947945),(1334,563003286043754525),(1335,846776247090618516),(1336,8389353557),(1338,193140408490553001469529890820),(1339,136905708019865),(1340,7121289990348714746001),(1341,58337607614451869671432326),(1342,9076798002144061595846),(1343,68725651447828),(1344,139104999669869),(1346,9076798002144061595798),(1347,131406605836410),(1348,41543364890752995782598201984075350168),(1349,139102986404027),(1350,972894630923624596),(1351,436900847075991581),(1352,436900846606229533),(1353,116010826244244),(1354,1139516820946329748),(1355,9335011874132884627609),(1356,1085498366040219817),(1357,7010591510958326489190),(1358,139104060186811),(1360,563012082740928553),(1362,69827176439899),(1363,9408807857626910466201),(1364,8523620443),(1365,2150158270771006118235229424582662),(1366,136903627808952),(1368,14228693133),(1370,119307280253000),(1371,833265447134036008),(1372,1085498367919268009),(1373,486435493899575337),(1374,959370087072440473),(1375,1523770),(1376,136903694753945),(1377,14966800539),(1378,106115422945461),(1379,833258850064269364),(1380,1376296),(1382,797230050293841964),(1384,7121258459103539544200),(1385,1966192),(1386,9334921797192333541524),(1387,3320549056651515330583),(1388,436895897662758932),(1391,210474893881758721372087050244),(1392,563012079385419817),(1394,1139516820946329778),(1395,3959873574),(1396,1409068),(1397,58337607600932823378354320),(1398,6789226074075802443912),(1399,7382818854),(1400,869295345141883030),(1401,74355727132375418508853392),(1402,69826572509222),(1403,69827377766429),(1404,1085473624947933318),(1406,118760745795718),(1407,77078355922232001445683334),(1408,6912770084),(1409,30240126828564),(1410,6789194545578533593127),(1411,1245208),(1412,1112493574183149722),(1413,67077390614578),(1414,8389361723),(1415,8523849773),(1417,959366238378991769),(1419,1139511872942653613),(1420,3556974611),(1421,9408668240540568117401),(1422,1085468676877262984),(1423,1139543210835943593),(1424,139105000063069),(1426,17114800344),(1427,1582191373794443236556237485244420),(1428,8892159402078050238600),(1429,9408663734191557648528),(1430,9076667381809868628118),(1431,1148524020670529670),(1432,1277980),(1433,3579082704007775592465),(1434,9335178522163913654445),(1435,88521223381088),(1437,1148520721666203798),(1438,139102986395805),(1440,68727060840516),(1442,549493036850831410),(1443,1490998),(1444,116556756066369),(1446,1148522920890466438),(1447,14647012061241271173124),(1448,72845935074565467380719792),(1449,67074169167898),(1450,72845197015620544632070284),(1451,7969952816526668505236),(1453,572019282331623504),(1454,7047484995257253568648),(1455,1085473625417785480),(1456,65289853518014216452341897),(1457,67103352950441143751065734),(1458,8389361715),(1459,139102986403898),(1460,8523595827),(1461,69822948196394),(1462,5704687621),(1463,8523522113),(1464,79791797634489647120973828),(1465,68727060471844),(1466,7449960516),(1467,58337607600940520563802246),(1468,8523849836),(1469,508966138030718993),(1470,508966138030858257),(1471,59379802611780),(1472,7248601124),(1473,3959857188),(1475,58337570702943275355152518),(1476,119989023854029137942831110),(1477,905324691983769753),(1478,905329639786094745),(1479,1085478024068276377),(1481,58337681405925716353351833),(1482,1085464828318040198),(1483,990912329042010308),(1486,1139543212849717456),(1487,163421989087109479419942584324),(1488,1139548159443738805),(1489,1148557009039663285),(1490,1139531116543770772),(1491,797232802361991302),(1492,8389607537),(1493,1697253593662491852804),(1494,869299193029795985),(1495,436900846605951005),(1496,9224241334949502181530),(1497,46732801245209),(1498,463901000940683272),(1499,463901001410486308),(1500,8389492835),(1501,21103786568222931218228882210679816198),(1502,3691397127),(1503,68727060521005),(1504,56628540227625),(1505,7932928714643804045465),(1506,508960089106333704),(1507,32439150157865),(1508,8255275044),(1509,68726725247012),(1510,328785314464317460),(1511,2080894),(1512,128655344099495),(1513,32439284391977),(1515,16980598910),(1516,382851052867067929),(1517,12550823990),(1518,328785314934104084),(1519,3578997135614385790996),(1520,1121532109854834869),(1521,7932955736791659724953),(1522,50583239729172),(1523,16711868617),(1524,46733807878164),(1525,62129319551012),(1526,436895897998303252),(1527,436895897998499869),(1528,59379332751396),(1529,247715023881969684),(1530,59380540809289),(1531,4362313753),(1532,508960090381426720),(1533,3579051196402905620505),(1535,53330676416541),(1537,1144051209113960601),(1538,631422266523908223590536028294),(1539,237708971094869580593655521284),(1540,66498779337617295385608200),(1542,7859159753297432559769),(1543,76472417272896590869577881),(1544,9999654962),(1545,136905708183705),(1546,7382818886),(1547,436899746758762521),(1548,869292046472691846),(1549,50583239565332),(1550,414377898519330836),(1551,508960089106317320),(1552,30240126869524),(1553,563012081197359145),(1554,3691421732),(1555,67626139820052),(1557,68726725288027),(1559,9261121310098747441318),(1560,382835107532316680),(1561,106115020071065),(1562,7969952814327645249689),(1563,116011094679700),(1564,436889300727111688),(1565,9334921798841802350768),(1566,30240126844950),(1567,100062470774825),(1568,29140279697416),(1570,869298094323605652),(1572,68725986779165),(1573,53332018634781),(1574,9334921800491069710505),(1576,1139548160853246157),(1578,59379802611785),(1579,7416419876731041923225),(1580,9334921792793481552025),(1581,66497856833785376866992273),(1582,8523849822),(1583,7416419876731041923217),(1584,8892235968219517862033),(1585,2271870063785038429046003443376148),(1586,68726389317673),(1587,35737148137480),(1588,68725651185684),(1589,117659959255191),(1590,58337607614447471155159174),(1591,8523849820),(1593,72844901921773406295163014),(1594,508966138030923824),(1595,50583239729188),(1596,905324691513983129),(1597,8389361709),(1598,67626139820100),(1599,68725651447876),(1600,9334908288042517389469),(1601,26391299301384),(1602,8855234388183685071007),(1603,3691421741),(1604,64987179224166896868991112),(1605,1148522920622030982),(1606,105785658232688023620026398),(1607,4362444841),(1608,30240126902313),(1609,5030515483387007369400132094394520),(1610,30830560226042144052461584),(1611,16712130662),(1612,869299743725060230),(1613,1139511323186798761),(1614,995414278663643334),(1615,9076793500193768792262),(1616,16040059002),(1617,16711876710),(1618,76471679362600695548346502),(1619,139102986444987),(1620,14832099453),(1621,46734814511125),(1622,3691323427),(1623,972891882211819529),(1624,58337607614451869470163078),(1625,3691421737),(1626,2576145822525718156970339017555974),(1627,62129319551017),(1629,9298154428528259072029),(1631,46732801359901),(1632,459406197741830160),(1633,247722721268752392),(1634,56628540252201),(1635,508966136889843753),(1636,1468230109948870694),(1638,96768365756455),(1639,792726452277010485),(1640,88859811125193400740282402),(1641,40136872099845),(1642,100616656707686),(1643,534855084482621869633850269751),(1644,382836208453361689),(1645,2150158270771006118239078185058310),(1646,193138595433910014896731455492),(1647,1085497266528428201),(1648,117110136283164),(1649,105785658232688024492875806),(1650,563012082338537492),(1651,4169401049959085973529),(1652,193138595581506485484544720900),(1655,8389533788),(1656,68727060832341),(1657,16711614566),(1658,1139548160450371757),(1659,277332120402588647808542720049),(1660,508966138030661649),(1661,2251510887994791519974630409420804),(1662,999920077515260000),(1663,8117540287063126081677),(1665,131945757745184),(1666,118781131146668675716104228),(1667,508953492036362276),(1669,314456719431451236076594831366),(1670,103366442524693),(1671,138001327235220),(1672,139102516584605),(1673,6936804533558204604484),(1674,16711868600),(1675,184668477859241989),(1676,76471679376111494430400646),(1677,12961311734124079252163651856108781572),(1679,328789163828871193),(1680,436871705521192977),(1681,2576128492272046993798200480104454),(1682,1139543211641413805),(1683,46734143422484),(1684,56629546901545),(1685,69827176570983),(1686,137455463710854),(1687,172882219932017626141809767078320173989894),(1688,95668787273831),(1689,2576128492272047016320048250077190),(1690,131399223705648),(1691,123314344747336099095494722),(1692,414377899526119462),(1694,16711688375),(1695,240186060173051458759321526278),(1696,8892199939423304261792),(1698,414377897445457925),(1699,436895898602283033),(1700,532374972536421128722632089734),(1702,59380204937257),(1703,309510702373001221809254014982),(1704,18611139252880031170941630281695674372),(1705,2271892346101135253292025345753104),(1706,29140078370836),(1707,76471679376103796976590982),(1708,1677885447),(1709,14966317181),(1710,609123930057148783290159931400),(1711,72844901921771207070580870),(1712,14228119617),(1714,106115490046133),(1715,139101174423733),(1716,69826572542000),(1717,53332421550100),(1718,7584178212),(1719,572024230469492830),(1721,14610330273065281896514),(1722,9298028309594669809718),(1723,88859811120687052333850632),(1724,123616244075262640916799494),(1725,21103969166863673719611631572235714566),(1726,69826572148783),(1727,8892199942721302167709),(1728,69827176439839),(1729,69825498406943),(1730,8187830322),(1732,69827175915551),(1733,463901001410486280),(1735,9261373532570816012486),(1737,427859558866821140),(1741,314473646127126974687982665758),(1742,4362461225),(1745,5704802324),(1746,12913153249393420517396),(1747,119686534126683053747281926),(1749,26391030734853),(1750,62126769381408),(1753,7583834153),(1756,17114816570),(1757,74960485212607560323104916),(1758,869298094457921684),(1760,2147688455),(1761,100063745957947),(1762,328785315336847385),(1764,959369537115234457),(1765,26391030841349),(1766,6510092317),(1767,508960090381066257),(1768,9777152703221035737092),(1769,7248093219),(1770,1260132316336918792846868206885571883733925892),(1774,12214222855),(1775,46732935602205),(1776,6174711875),(1777,14499438109750233972740),(1778,563017031214661709),(1779,14499438109751106387972),(1781,69827176570987),(1782,436879402505281544),(1786,38387305919409498479984711),(1787,508963386433052713),(1790,106115288703030),(1791,56628808704041),(1792,5369307143),(1793,46731995807749),(1796,40046908306449711013435598026268213301),(1797,9076798001593969721415),(1798,184665178854596613),(1799,2150158272886626212480041504374800),(1801,8117540287063797629128),(1803,382846104058011673),(1804,1582191373794258791636246970105860),(1808,21763284487978060213174276),(1809,6510092319),(1810,1135009372893569078),(1811,7859258841836089974932),(1812,990910679572963476),(1813,972894631594885268),(1814,436865108451442708),(1816,153824745646579196030606498570397433331716),(1818,7121289990348245041297),(1820,139102919499964),(1821,62129789337645),(1822,4169459609948582846505),(1823,136903627448473),(1824,2576145827663652890332513010057222),(1825,59380540547113),(1826,69826371108955),(1828,108863933456486),(1831,21103786600415719543054219865393070086),(1833,119988581132171368913592326),(1834,62126769430560),(1835,837768490630062117),(1836,534854781291855223646099546248),(1837,74356907868128918665347224),(1838,4169459609950059102241),(1839,14832795845),(1840,508960090515644448),(1841,106115154485421),(1842,65289669010057024487915618),(1843,1121531561642483865),(1844,69826572509254),(1845,563003286043729945),(1846,4685981960860659884105),(1847,262470492037462823641966329862),(1849,29140279697446),(1850,37781809852299375280365574),(1851,68726725247044),(1852,7248191524),(1855,2877989348811915829254),(1856,8389492804),(1857,6789090952341407989793),(1858,53330676359185),(1859,136903627571353),(1860,139104060137645),(1861,572025878663110689),(1862,35737819324457),(1863,119688268377364150849486914),(1864,563003283292266521),(1865,8389402715),(1866,118779396995073917778444292),(1867,982944339723124794798035222532),(1868,382819713698390024),(1870,973046562987099060803037364230),(1871,103366240133141),(1873,1121514519010918552),(1874,563003286044188704),(1876,4990007617582793109291697770479654),(1877,16624574878776449472577556),(1880,8389484589),(1882,563009333223923780),(1885,62129654865929),(1886,46857153055948558150017808277369405452),(1887,139104396075196),(1888,77076142290422958602297478),(1890,59378191736873),(1892,4563836964),(1893,328789163828887577),(1894,8523849841),(1896,56631425900591),(1897,252563344060155608334577418256),(1899,68725651185700),(1900,68726724927524),(1901,68723033874468),(1902,8389042221),(1903,968391031162069145),(1904,544517586435401577992500534371590598967314),(1905,572010485097168925),(1906,2292182181833754626959051877195782),(1907,884803),(1908,59379332710420),(1909,7248191533),(1910,1024107),(1911,29139809804307),(1913,6715371477258046119973),(1915,16845856892),(1917,954846687443263509),(1919,57430765657770610398552216),(1920,8117526774614976528525),(1921,7969948317326429987014),(1922,103915996815404),(1923,123315045777652445849600045),(1924,970583378695953346030236467206),(1926,7121289991998519304368),(1927,990910679573217414),(1931,15906537669),(1932,139104999669853),(1935,12483272812),(1936,69827176489007),(1937,609131183870347988869542273176),(1938,32439150026777),(1940,29140413947924),(1941,59380540547117),(1942,62129319616557),(1943,1837537923575791646),(1944,136903761535060),(1946,8117526774615245389972),(1948,14610384323408105685058),(1949,436900845800628241),(1950,436899746289295377),(1951,12148170810),(1952,103366442524730),(1953,1121515058162475049),(1954,7121294491745090641972),(1955,9076640358562769789097),(1956,130299712094288),(1957,9076667381809868628134),(1958,16712130686),(1959,53880969142277),(1960,534854781291855228594036088977),(1964,1144036915731415198),(1965,12148170806),(1967,99516339626068),(1968,139104126631980),(1969,16711876734),(1970,463901001746030614),(1971,572013783833567273),(1972,102816485318677),(1973,74356059205296692592320662),(1974,12064494896574430781444),(1975,59380540481577),(1977,2576175533992912603903148058345478),(1978,68726725288013),(1979,8389402701),(1982,136902688030774),(1983,68727664771117),(1986,103366240927802),(1987,436871705521209361),(1988,8117526766917590098068),(1989,1139543212648267964),(1990,59379332751380),(1991,563017030879158357),(1992,8117540288163510583496),(1994,132507124736176),(1995,4685981961410013003867),(1996,21103786620226387650127486045204455430),(1997,21103786607843360405955800021114101766),(1998,50583239335955),(1999,46731995848709),(2000,414377900465627161),(2001,59377184964628),(2002,114905475416096),(2003,14647012061240264728582),(2004,846779546632364180),(2005,436889300727308305),(2006,139104999809212),(2007,136903761911961),(2008,68727060594724),(2009,851283138406875164),(2010,102260286070813),(2012,118780356360881986638880774),(2013,10133889077),(2014,60453005978409947709644825),(2015,563012081532870661),(2016,68726725288021),(2017,136904298897534),(2018,30239120105491),(2020,8117414157133011845148),(2021,136903627645081),(2023,1139531664621174828),(2024,139100905971740),(2026,106115422920873),(2027,29139809910792),(2028,220702223016165384),(2029,9076798001594171441305),(2030,56628540153878),(2031,68725651447881),(2032,68725986992201),(2034,8523808833),(2036,846777347407552660),(2037,139104395681965),(2038,117108257234972),(2039,100617461899412),(2041,1139540462862295213),(2043,59377185005588),(2044,7859182273494592667801),(2046,68726725124125),(2049,68727664713805),(2050,609133602644441523650286567576),(2051,563017031214702677),(2052,58337681405925716353327257),(2053,855785096552431639),(2054,2040009),(2055,62128917061649),(2056,139103053717600),(2057,382851053202612249),(2059,139103053717532),(2060,1139548158973935712),(2061,990910679707459718),(2062,9076667381809868627991),(2063,9224480051020600803506),(2064,140203773485158),(2065,16845856894),(2068,16711852216),(2070,959377232891158662),(2072,1139543212849471689),(2074,16577388646),(2076,3959857193),(2079,102258138390553),(2082,140200551833658),(2083,57430765657765662059315344),(2084,121510330073116),(2085,86321931657268),(2086,995357646566006816),(2089,5172559199072495879951453772742790),(2090,905319193217540233),(2091,118211795673241),(2092,132507124990097),(2094,255039224581488765096761098244),(2095,7583834159),(2096,4381532844222661455497714086346886),(2097,968380035307593881),(2098,869290396399902854),(2100,1139511323186798745),(2101,1085497266528592017),(2102,14499438109749160230916),(2103,968378385771700377),(2106,76471310360148176395403288),(2107,92366560567303),(2108,3556933651),(2110,4563836969),(2111,8892235966570518880409),(2112,46734143561748),(2115,83418980732527781374738439),(2118,35737148153893),(2120,139104396091436),(2121,86321931657300),(2123,59377185005604),(2124,13423386765),(2126,14564368537),(2130,119988322751637602145714180),(2138,53332690051137),(2139,972895731106373785),(2142,9076766467046702571603),(2144,972895729294401689),(2146,55616823408919120069165201),(2147,120960574455942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2292840 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x295c52a8337135d 0x1a94863811b018a 0x942c481b11126 0x14de29b884a866f) (w 0x31a40628b0d0c91 0x192219bc3370d4a 0x6c444990c70a5e 0x6c432b80250d4a)) (q (w 0x4a19bc337127a 0x41219bc3370a82 0x122c24984950cb2 0xcdc583878300b6) (w 0x1c1202dc02507fa 0x15060128b471eb6 0x149a324c0d51c59 0x362430546578a6a))) (q (q (w 0xa43f246598bc2 0x18d622586348ccf 0x1dca352c21517e1 0x9442d46cb8b42) (w 0x140e01285028da3 0x1332369c02515f1 0x9417844cd804a 0x124e012849285e3)) (q (w 0x2d3236bc025165d 0x9464546d9804a 0x1c9e01289b68e0b 0xe72396c0251931) (w 0x945c3439d804a 0x1e460128b628ecb 0x268a245c0250915 0x94217479b804a)))) (q (q (q (w 0x12560128494885f 0x10aa3e2c02515f9 0x94440442b804a 0x1f660128c188fa7) (w 0x357a3f2c0251949 0x9469647ed804a 0x1fc60128b948fdf 0x130225bc025096d)) (q (w 0x9478744c1804a 0x23e012808e9047 0x3b02420c025174d 0x9441e4857804a) (w 0x15de0128576907b 0x419242cc02520c1 0x94829485b804a 0x21a60128afe90c3))) (q (q (w 0x40b223fc02508fd 0x94863486d804a 0x21f601288ea90e3 0x1d8a428c02510a1) (w 0x940e94763804a 0x22060128a7a83a7 0x406a441c02519ad 0x944774889804a)) (q (w 0xf5e01283d6911b 0x3012143c025050d 0x946364897804a 0x228e0128c72913f) (w 0x3462452c0251961 0x946a448a9804a 0x22b60128d569157 0x3822462c02516ed))))) (q (q (q (q (w 0xfe438e4025804a 0xde460748eb89f6 0x1ab614486ac91df 0x229444081d50fb1) (w 0x65c05886d091e3 0x30e2058c419055e 0x3c448c42af8086 0xe5c072835e9243)) (q (w 0x25562678c229263 0x31e24acc38319e5 0xd5a4b7c37119aa 0x89c33049a38216) (w 0x107c184872c934f 0x270e1b689b78832 0x1cb24ebc72d0839 0x15de2bb85c3009e))) (q (q (w 0x216a4f5c3b1113d 0x28864e1841707ba 0x216c57882410269 0x65c20d41358702) (w 0x4062511c1130346 0x40443bf43bb8776 0x29060628ba49453 0x4ac09381b7164d)) (q (w 0xc1434e85d8836f 0x290e8088a8a8bb3 0x19e63ab84530cf1 0x2102221d0110885) (w 0xf545d8841905e6 0xdac3ad83b11876 0x113c1fc8e5a9083 0x3da52ac4fb14a3)))) (q (q (q (w 0x14d42514a6582c6 0x29ce14f879494d3 0x1b4a53dc5391425 0x28865108a8383aa) (w 0x3dfa54fc1a70831 0xdfc55e4aa38b4e 0x2ace0858268955f 0x1f6414b815907ad)) (q (w 0xa7c3cb42978f36 0xe1c52e43d78866 0x2af61c08c568f37 0xdac630872d0b85) (w 0x1c647b545c399aa 0x2b3e0f384b69597 0x19824edc31713b5 0x258426d4adb8d66))) (q (q (w 0x147a4b0c49b0882 0x40d47a54add8856 0x2be6215852095c7 0x6560cb81951209) (w 0x241617c83bf1491 0x292634482191db1 0xcf257dc2191ce9 0x2bf61b18321077e)) (q (w 0x34a207ac16301e9 0x2c0457fcbb508b6 0x20246d382ea9623 0xeb44784809813e) (w 0x2c5619b898691e3 0x36043334b23960e 0x28fc38383130032 0x6ec197812b066a)))))) (q (q (q (q (q (w 0x2cbe58c864901aa 0x208a59cc035130d 0x2d0e2c48b3f885e 0x26ba55ec3051579) (w 0x3f0c4d745538aa6 0x1d5c3ac84429697 0xc1444f44438e2e 0x19ec84b489f8762)) (q (w 0x2e725a6c2190ef2 0x151c4d74b5988a6 0x7960f289ae8a8f 0x26ba29ec53d135d) (w 0x152c4d745578aae 0x17162e289ae8a97 0x26ba2dfc5bf135d 0x16ec4d745c18b82))) (q (q (w 0x138e27189ae8b77 0x26ba2f5c5eb135d 0x17bc4d745e98bd2 0x17b62f689ae8bdf) (w 0x26ba30ac615135d 0x13a44d744e789ce 0x186630c89ae89d3 0x26ba276c4ed135d)) (q (w 0x187c4d744e589ca 0x186e30d89ae8c3f 0x26ba2aac555135d 0x14fc4d7453b8a76) (w 0x14ce29989ae8a7f 0x26ba30bc617135d 0x18744d741eb83d6 0x16be2d789ae8c3b)))) (q (q (q (w 0x26ba2d8c5b1135d 0x7644d745e78bce 0x75e0eb89ae83b3 0x26ba0f6c1ed135d) (w 0x18ac4d741e983d2 0x188631089ae8c57 0x26ba312c625135d 0x18a44d746238c46)) (q (w 0x174e2fe85d28c53 0x132a2fbc5fd0bed 0x17f427744cb8bfa 0x173e2fe85ce89df) (w 0x17522e8c5fd0ba1 0x17f40f945d58bfa 0x7c62fe81f083e7 0x22322afc5fd0abd))) (q (q (w 0x151c22145fd810a 0x22361b588c48887 0x652455c36d1155 0x20c3b141958332) (w 0x120634684808ec7 0x3baa462c36d1441 0x204469f49af8d1a 0x244e40889129443)) (q (w 0xe4a496c74d1259 0xff401243938e9a 0x1cde1bf8736804b 0x2d8e2aa81eb0c55) (w 0x1b4436984910dfd 0x2e16221901896ef 0x1c025c3c2b5079d 0x10ac2914b9189ce))))) (q (q (q (q (w 0x185454f85fa972b 0x66c54f4b998b62 0x160e5cc877d0b06 0x1e0254fc5570e79) (w 0x14f439c4b998b82 0x2e6e391837b0a7b 0x1cf232bc44f0cad 0x14ec2384b9d8aa6)) (q (w 0x7b43144ba7889e 0x7643684bb589d2 0x2ff62cc8a7e97ab 0x1ca42f5853f0a4d) (w 0x107c1ef87d89803 0xd1c3284c058832 0x23144e143478e16 0x270e02d8986918b))) (q (q (w 0x2572605c08b1909 0x254246bc8d701c6 0x303e7338739070a 0x18aa60cc1ed0e59) (w 0x8ac4124c2389c6 0xcc2412cae70d92 0x204453a4c2981ba 0x2c9e4088b2694eb)) (q (w 0x346a616c81119d1 0x20443d74c399022 0x209e40888268f5f 0x1fa3e3c8110f8d) (w 0x20443e4407f9022 0x1f3640887cc8f93 0x20b23d9c8110f65 0x204441c482d9022)))) (q (q (q (w 0x1eb640887ac9073 0x121a3d1c8110f45 0x204468244879022 0x26ce40889b29877) (w 0x3372555c8111555 0x20446974c439022 0x246e408891a988f 0x38c23e8c8110fa1)) (q (w 0x20443a84c4f9022 0x314e4088e188ea3 0x393a62bc8111d1d 0x20447844c619022) (w 0x31b64088d3698d3 0x39ba638c8111ce9 0x20447704c739022 0x32164088f3898f3))) (q (q (w 0x28aa645c8111ee5 0x20447724a2b9022 0x32964088dd49933 0xd7a658c8111af1) (w 0x20444e2435f9022 0x28264088a08938b 0x264a516c8111459 0x20442a849939022)) (q (w 0x32e6408905c8aa3 0x11f20e5c8110395 0x204451b447d9022 0x32f64088f06946f) (w 0x19a242ac81110a9 0x204414646699022 0x332e4088d52851b 0x35ca4d6c8111359))))))) (q (q (q (q (q (q (w 0x20442614cd79022 0x1976408865c8987 0x59266ec8111da5 0x204449541659022) (w 0x24c640889309257 0x353a0dbc811036d 0x204473f4ce99022 0x2026408880899d7)) (q (w 0x336a57dc81115f5 0x20444004cdb9022 0x20462188a409003 0x18a39dc5570e75) (w 0x51a250c0150942 0x205422041479232 0x29066e8804c9233 0x33b62208817104d))) (q (q (w 0x195a622c3c31889 0x29ca32bc3f909f6 0x40d438e4a738866 0x7645bb471d8642) (w 0x32742234b7783da 0x113c5bb8ba70c56 0x2dda223c4e70a76 0xde40a24b7789ce)) (q (w 0x1cb45f14ba781e2 0x20c5594c9d80a2 0x1c3c05e832e9567 0x340634f8639062a) (w 0x229420b81ed0a05 0x1fc437f4d05875a 0xade15b86d08fe3 0x1004201809f0519)))) (q (q (q (w 0x34663a387709a13 0x187e276861f13ad 0x84c16282d3164d 0x11c2468ecb1986) (w 0x13b43144cc38466 0x11e627384789a37 0x20fa68ec6971701 0x2f2a41fc5ad0f46)) (q (w 0x7b43684d2d8d12 0xbc437e4d2f83b2 0x105c0ca87d89a6f 0xf541d98363114a) (w 0xfe42278c9e9a77 0xa740cc82b69a7f 0x1e6215bc2a1014e 0x17421f9c3f30bde))) (q (q (w 0x25826a1c6af092e 0x1bbc75d801b08ba 0x85416a82610c8a 0x76441e445d8d1a) (w 0x35261bb84170832 0x352e0a78151146d 0x353e39681ed1119 0x1b5c41e81ed083d)) (q (w 0x20f420e4d5387ca 0x110440a8c689aaf 0x134c26c801b0e06 0x9846a6864509aa) (w 0x1a3422e889d0dde 0x214a40ac2d5042a 0x6c2f284411032 0x7f432284d509a6))))) (q (q (q (q (w 0x1bbc374826100fa 0xb5410a868d08ba 0xdfc52e48199bee 0x176c54785ea90a7) (w 0x18942568628951f 0x2c6e1908b1a9abf 0x358e0ec85ed0c51 0x1b4a6b8cccb0c21)) (q (w 0xeac3f68f0d032a 0x89c1da419586c6 0x35e62738b589ae7 0x1d0c2528cdb0659) (w 0x1dbc63f877316ca 0x1b126c0c8e914e2 0x8419a46c591d2 0x152c7154d878046))) (q (q (w 0x4de41c81369b1b 0x32ac6c8c20d146d 0x144c27a84f701c2 0x16944164d958a16) (w 0x33c28587b10b26 0x283c3848631003e 0x10dc31f8f8d0c8a 0x1a643428d909b2f)) (q (w 0x2ca61218b289b23 0x322408785fd15e5 0x322627b8a368bfb 0x39926ccc4e708f5) (w 0x3ba2370c4cf0dc2 0x1c6c72d4d9f8d12 0x2c9c74c8c529b43 0x97416682e10456)))) (q (q (q (w 0x279a6d3cded04c2 0x3a743e449e78082 0x8241668da9964e 0x3e7c6f68da704be) (w 0x77c4d64da793ce 0x35b41a78d6b07e2 0x1ba24d6cda704ae 0x1ae648d86ef0d72)) (q (w 0x279c35c834f1ad5 0x96c1048fc51b4e 0x345a1a7cf9f135a 0x216c0a546b98436) (w 0xc641158202935b 0x345e3d4835f0412 0x38421f851111b5 0x40411587a48a23))) (q (q (w 0x369e6f3906d0692 0x1ebc593881d0c69 0x179437546358206 0x85c06c8b029b5f) (w 0xdac66a8ae281b3 0x3b247298800842f 0x36c676c8683065a 0xdac1828d4f082d)) (q (w 0x76441e84169b6b 0x353e1b5888d1a9e 0x10726c5c2dd1b15 0x89c0184db783d6) (w 0x28605086068063 0x25604a80970c1d 0x311404bc0f1160d 0x52a6e3c8931b7f)))))) (q (q (q (q (q (w 0x25226e8c0550a9e 0x22d447a8939113e 0x286050860a9bab 0xe2213fc27f15d1) (w 0xddc4584dd7885a 0x10e445dcab71176 0xbcc42d4dd9957e 0x37a640e88269bb7)) (q (w 0x25fa457c8af118d 0x24be476892f052e 0x22126f7c4e70ded 0x2192582c503160a) (w 0x139c31548658aaa 0x28b26f9c5471be3 0x152c5ca4a2d854e 0xb5c16387ae9bef))) (q (q (w 0x7a42748628858f 0xb1e16384009bf3 0x2e0c711820b0f52 0x14040828bd68417) (w 0x16646c04dfb8362 0x130e36284c29c0b 0x1b160f481d70da1 0x1a0c6d88d0118ad)) (q (w 0x315e3b7859d0eda 0x99c09a804f13ad 0xdc42bb4db186e2 0xdc409a841c8aef) (w 0x23a703c04f0e5a 0x23e38a8e0704c6 0x2b4c49e8f2d15d1 0xc842bb82f9060a)))) (q (q (q (w 0x23e1b8808f04e2 0x23c59583e11759 0x4d66ed8134811f 0x42c1aa8bad0da1) (w 0x20f420589a286ab 0x4d444683711b62 0x102c12083548817 0x1542aa814886ab)) (q (w 0x13c13189d69657 0x98e205813506e2 0x275e2cd90bd0a19 0x2d7e1b8826316bd) (w 0x23b2047c08f179d 0x115c1038af513ae 0x14fc4498bfd0102 0x89c44690570e62))) (q (q (w 0x50406281490816 0x4d41aa837104c6 0x212c2bb808f16be 0x22ac57a89cc8103) (w 0x15dc04780811096 0x2065af840b044e 0x7ac6db8d1b0e59 0x4d61ef89a2811f)) (q (w 0x1cb40a0c4ed0c55 0x399a131c5fb0af2 0x2d21aac72b0aae 0x2044c3440b89da) (w 0x212c82b88928aef 0x13c741860a911b 0x1ec4062904718da 0xe5c10790810bea))))) (q (q (q (q (w 0x46c0828bcf1e9e 0xd4c2ed84250fc2 0x223421b8b7513be 0x11243908543133a) (w 0x193c5f1871b0ca2 0xd5c113857720ae 0x43c2bf862d06e2 0x212c837893d1096)) (q (w 0x41429f90c0820b 0x416425837117c6 0x52602781e90291 0x2cac0d3820703c5) (w 0x33540a48af30da2 0x14fc8608bc30482 0x212c398810f06e2 0x10bc3904149820a))) (q (q (w 0x1fba0f1c84b085a 0x212c398871b0e2e 0x14c45478bce86a7 0x2d24087873106a6) (w 0x15dc42581e30a72 0x412a1abc1490b36 0x2afc86280c514ae 0x132c5988b3b0e0a)) (q (w 0xdc4449849306ae 0x69c0f185390292 0x43c39883530a62 0x78e21681051096) (w 0x11e21a9c6b30769 0x1dfa1abc0550aaa 0x2c6c5e74479896a 0x3c46b044b586ce)))) (q (q (q (w 0x317a25ac4b51fde 0xdac1ef872d107a 0x15fe0ce85868aef 0x10722c3ceff1611) (w 0x1a5466d470583da 0x2f5420e488d8d06 0x13ac3b147058e0a 0x22ae06084f88ec7)) (q (w 0x22cc4678ae11169 0x328a459c36d06c6 0x325c53b48ed8aa6 0x275e2da8b969347) (w 0x350a53bc5571581 0x2a3e6538a9d0972 0x18aa58dc2510dd1 0x1e143c644ab8956))) (q (q (w 0x2cee36182311e42 0xf9a5afc547167d 0x39e418983151b0e 0x8ea1f3c32d1d92) (w 0x2e5e3268651055a 0x39a431f84590dcd 0x33525d6c62d0d76 0x28aa577c22715de)) (q (w 0x127c2324bc38146 0x33542bb4bd5894a 0x2f8e0ec86d28aef 0x105a058c0b1082d) (w 0x36f25f1c41917c6 0xc6c03a4c5f8786 0x325e128834880eb 0x2f0e3748bc30dcd)))))))) (q (q (q (q (q (q (q (w 0x972283c5070e1d 0x215200bc017003e 0x1d14413418b8316 0x293c5c14d438e86) (w 0x361e3fd87ae949f 0x118263cc35f18f1 0xc643d48c73007a 0x20747e28349089a)) (q (w 0x1e2441382ad0d86 0x28aa361cd230bba 0x315a639c6e70552 0x17143be4db18e8e) (w 0x1c5c2218f009c0f 0x38267148b128887 0x1ea407381f71705 0x142c2868021016e))) (q (q (w 0x1ebc3eb87df13f6 0x39e0d889d5097a 0x2756078837d1ba1 0x4aa1dec3bd1c0d) (w 0x27ee22080210036 0x40c39785e10325 0x262e4c5825e9ba3 0x2c0a4b9c1c912e5)) (q (w 0x27e43d28fb91a8a 0x136436c879e9a8b 0xb8e04882e30392 0x19aa3cfc6b5146d) (w 0x14cc28e466b8cda 0x28c665466d89f6 0x38463448e809c0f 0x340431c8b45104d)))) (q (q (q (w 0x1a0c34a832d18de 0x28aa5a2c74116f2 0x1be20dfc1bf035e 0x17da70ac6df159a) (w 0x26b20d0c5850342 0x1461bc80f100a2 0x206a2c2ce0d1871 0x26b6694844b1b4e)) (q (w 0x1df26d3c1bb1c1a 0x38661e190110eae 0x2fe260bc5a1182d 0x6cc6e84e1b8376) (w 0x27645da86d69ba3 0x22b270ec53b0bd6 0x31e42f148ad9bb6 0x285c70d8e610b1e))) (q (q (w 0x163e42381bb061e 0x35ca63cc0431455 0x3747c64ddb87f2 0x38b66b58a369c3f) (w 0x24f2717cc991c3d 0x172c4384e319252 0x295c0e78abe8b97 0x10bc29041cf818a)) (q (w 0x90e12182669c67 0x24f20e7c1cf0b95 0x73e44981cf1a22 0x1a4c6fa8e45104d) (w 0x134c63042678d02 0x99c5ad86e90146 0x28e35d844b103a 0x2dea133c71715f1))))) (q (q (q (q (w 0x205440c45cb85b6 0x2ce05984ee8d03 0x142a349cebb0091 0x352a40ac4f50b26) (w 0xc763a68395063a 0x3652441c5331105 0x1a6434284371bc2 0x2dc43dd87fc95f3)) (q (w 0x13d451b47bb972e 0x142a5bdc50b09ee 0xa44200450b8b16 0xa4631686430c7e) (w 0x10164168cb10809 0x2c3c6158eed026d 0x24cc55541378d2e 0x210c16b86c70b5a))) (q (q (w 0x20e43d68405109e 0x135c04c80a4880b 0x1f2404a82d70392 0x1f844228e230bc6) (w 0x41b4060866a812b 0x181c22c8b971bce 0x1ebc42687fb0bc6 0x108c3d286c10f66)) (q (w 0x16b47118f3d0fc2 0x2e0410680951056 0x4dc20286c10876 0xa442118437086a) (w 0x1a1432f862d0fc2 0x10dc31687e1080a 0xa442118435026e 0x7243e440958cbe)))) (q (q (q (w 0x15a43074137836a 0x72455484c4880b 0x2542428403036a 0x323c32f862d0fc2) (w 0x12162ee8e44812b 0x135e2b9856d0c0d 0x8061008de70475 0x15a62b8856b0c0d)) (q (w 0x181c0da8cb11e5d 0x1d0c3a485ad0c22 0x135e41584d71072 0x1a14338908d1701) (w 0x1c3c2b488390ad7 0x319c327843b0402 0x193422c84d708b6 0x108c21b8435012a))) (q (q (w 0x80631687e10522 0x184222dc62d0ad5 0x7243d74405880a 0x116c4168405036a) (w 0x135c10087fb0ffe 0x10d421b84230fc2 0x18b404a864d08b2 0xb5c3e440958522)) (q (w 0x6d609b84071c46 0x238c31687e1012a 0x7263358838812b 0x8060f18edf1211) (w 0x20e204acdcd0129 0x22f2148c6850d32 0x52647e89530292 0x116627d80f11b19)))))) (q (q (q (q (q (w 0x116e46385331191 0x24da26bc53314f9 0x26022b4c94b1baa 0x24922b5c3ad078e) (w 0x21a45e7456d81aa 0x207466b457186d6 0x16b627d88828b17 0x20f232fd0170ef9)) (q (w 0x19ae20c841f07ca 0x2ba2338c5490e71 0x1a343bd86c7878e 0x7ac20c482b8cf6) (w 0x1b42421c3c306f2 0x107c4f081a30562 0xbcc20b484d8832 0xe04335885b07c6))) (q (q (w 0x21a654e8abe8cd7 0xfb41d048838cf6 0x1a347448ae89267 0xeb45744b978cf6) (w 0xb0c16a841b18cf 0x31462e38c509963 0x22d2688c2ff15d1 0x1e5a6a5c9410362)) (q (w 0x2ba21edc76107b6 0xec45c247618fca 0x2dae18b8b6a8fcb 0x1e326c6c59d1bc9) (w 0x18f468f86e31f36 0x19f426a804708ca 0x3a4c5044d958d16 0x1a1e7e0869b0d0e)))) (q (q (q (w 0x352a34dc6c50c51 0x20b2504c5550a8e 0x1ecc2ca8cbd1ffa 0x100416b8eb1138a) (w 0x1a4634886e8938b 0x4c65ec5c51661 0x37fc15982349a97 0x2d1c5648495085a)) (q (w 0x229455f84c11a82 0x107c17c82ef0492 0x8d61bd83bf180a 0xace24584930b9d) (w 0x1cf20fcc37b03f1 0x7e61bd81f90a2e 0x13061df81730685 0x174c30e8be10e71))) (q (q (w 0xefc11a81f90982 0x2abc59141f986f6 0x27445f38a00846b 0x173e2738b628983) (w 0x29522e9c3f91095 0xeb420d461d8a6a 0x3ea455f42ff85fe 0x1cbc4698192875b)) (q (w 0x194a0c9c5e1097a 0x1f443198d231bea 0x135426c84d30bc2 0x134e35d878d0d76) (w 0x19b4271812d0c45 0x139c34d46339f22 0x1bbc15486e68ca7 0x257c65989088d37))))) (q (q (q (q (w 0xb5c146472f9286 0x10f463e9002851b 0x1f4610f83e685af 0xc5c68448a5812a) (w 0x2abe396841691a7 0x1eba5f0cd531a91 0x403c7118401059e 0x331e3468cc698fb)) (q (w 0x12c3e48fd91881 0x3947014d098f6e 0x375616a8e3a9aa7 0x2b9c3c4822715b5) (w 0x162e2c5844c95b7 0xb926f2c227079d 0x335c37386e909b2 0x28c410881d101e))) (q (q (w 0x39a450c84850896 0x20da051c62d0d76 0x372c71042e58f66 0x5c69048379d96) (w 0x206c41087a50f66 0x1fe03f880c8f67 0xf1e1e38a6b15d1 0x183a406c3c31279)) (q (w 0x1ca45e74c8d991a 0x379e1bc8a968e53 0x2ba2710c2c304b5 0x38de1bc8d419a82) (w 0x17ac5e74e3b83d6 0xb5416984c49c8b 0x10942148650898b 0x166445581c89c8f)))) (q (q (q (w 0x101442388450b3a 0x37aa0e4cc8d0c22 0x27c3064deb8e92 0x23ea04fc4d90dda) (w 0x2422306c95103c6 0x78c4838e4ba0ae 0xa6e14d8ae89c9b 0x22123edc7db01d1)) (q (w 0x22b44f54e4f855a 0x27ae0408b46915b 0x263a728c5391111 0x280e5018fe5115a) (w 0xe0404581d510b1 0x189425684c683ab 0x144a256c5570c52 0x223461248598b4e))) (q (q (w 0x22364748bf514e2 0x35121e2c3c52011 0xf0c5f04e538b12 0x10fc51b4be186ee) (w 0x32fe18b8cbe9cb7 0x18a2732c53f0c49 0x363c70e44c7898e 0x10cc2f5853b089e)) (q (w 0x330e6618fdc9b1f 0x206c664ca1d1991 0x3f1410982050f4a 0x18d47ee42058466) (w 0x97404d807d0076 0x8cc50f8cc3040a 0x84e7318ae8840b 0x9824ccc0411331))))))) (q (q (q (q (q (q (w 0x184409b804b0596 0x18f421f88390f72 0x3a1453888011996 0xb5c7f0877318fe) (w 0x2ba216bc59912fa 0xee457443bf877e 0xbf617e8ae88773 0x2ba217dc2fb15d1)) (q (w 0x1a9c57443b38766 0xf4e14483d28d4f 0x2ba2150c2a115d1 0xa24142429d853a) (w 0x1aa63548ae8850b 0xc2a033c06715d1 0xbe4574430b8512 0xf461e88ae885f3))) (q (q (w 0x2ba2357c2890d5d 0xa0457446a18d42 0x1b6144806c8503 0x2ba2177c2ef15d1) (w 0xa6457443018602 0x1960328ae88533 0x2ba2400cad115d1 0x2c7c5744ad1963a)) (q (w 0x1b6e36d8ae8963b 0x2ba258bcb1715d1 0xbc45744b1f98b6 0xe761ce8ae885e3) (w 0x2ba23b2c76515d1 0x1f645744c5b9a4a 0x2e4e5c98ae88fb3 0x2ba24f4c9e915d1)))) (q (q (q (w 0x35fc5744cc39b92 0x31366268ae89a4b 0x2ba252dca5b15d1 0x326c574486190c2) (w 0x286e50d8ae89937 0x2ba2428c85115d1 0x41a45744d7f9fe6 0x387683f8ae89b93)) (q (w 0x2ba2141c2890505 0x222c57449ef93de 0xbb61768ae89117 0x2ba244bc89715d1) (w 0x56c5744287850e 0x960128ae882b7 0x2ba2454c8a915d1 0x24145744cf599ea))) (q (q (w 0x30166028ae8920b 0x2ba257ecafd15d1 0xeec57448f191e2 0xa5e14b8ae88777) (w 0x302a1c6c38d15d1 0xadc5744c0b8512 0x34ee69d8ae8856f 0x2ba2731cfeb15d1)) (q (w 0x3da45744cdf99be 0x34166828ae89ccf 0x2ba259acb3515d1 0xa244594d379a6e) (w 0x5f60be8ae89167 0x2ba2576caed15d1 0xa24547456b8ad6 0x7e60fc8ae88513))))) (q (q (q (q (w 0x2ba217fc2ff15d1 0x1ccc01a43c5878a 0x1ec55f4035930e 0x2a3e3ab8cf480f7) (w 0x2ba658386cd130d 0x407a67ac337160d 0x294c67a4e6f8d42 0x261c3998fe51e9a)) (q (w 0x1c6c29b882294a7 0x7e652981f902da 0x8d229bc37b2051 0x7e629b81f9079a) (w 0x8d621f80db17d1 0x1a2c334863116f5 0x35b43228be90c86 0x1b363668b068a6f))) (q (q (w 0x374a529c3bf0685 0x6c445b4e718cf6 0x1cda73ac95112ba 0x2c1c3998fe51e9a) (w 0x261c0fc88930362 0x5b239bca5f03f3 0x5b60fc87370e2a 0x20920fcc4cb0a61)) (q (w 0x35fc5eb8abf0cb2 0x1b8437747378efe 0x128c64b812f0dd2 0x3d846e98641194a) (w 0x1c2427b87370cf6 0x10f4613850d0e1a 0x115c08d8ad9087e 0x4be2a1859b018a)))) (q (q (q (w 0x10844c380a30931 0x124c07885d10992 0x176c54880ed0916 0x2b4c23b8b1704a6) (w 0x4bc5648e1d06fa 0x2d1c5fe8013079a 0x2cc442585430e42 0x3c407688930ba2)) (q (w 0x10b42178457018a 0x10ac26484210926 0x29bc56440ed8916 0x1acc30286ec825f) (w 0x2b4c33082df1b5a 0xd2c152822701ce 0x261c6ff8dcd0692 0xc3438a871917a6))) (q (q (w 0xd0c1a08abf06f2 0x1324210842d01a6 0xf347f48b47025e 0x3b4713889301da) (w 0x2afa073c42f0856 0x224c2cc80d3161a 0x10bc21580ed1c4e 0xeb2073c0e70026)) (q (w 0x2672076c98706f2 0x33c28640e781ce 0x10dc42a412f89ee 0xeb628c8e5e8683) (w 0x219a05ec0bd0f9d 0x41642f8873020a 0x21cc43d808110cd 0x3c5c029447790be)))))) (q (q (q (q (q (w 0xdbc52e44998aea 0x1e0c4c38b47179e 0x21c49e451987fa 0x30845f38900810f) (w 0xd14435889301ba 0x15d470b8ac88aeb 0x24f41a2886b1126 0x15d65838a5d06f6)) (q (w 0x15d2330c0e310b1 0x298456445759f96 0x93413746e18e3e 0x9be38f8a60849b) (w 0x23dc70b8e87116d 0x224c13785751a7a 0x9bc2ba4737955a 0x23dc70b88b68aeb))) (q (q (w 0xe1443588930aea 0x9be137873706de 0x11443708cc503fd 0x9be28c845704de) (w 0x21a28cc3831591 0x21e806899d04de 0x33d43c185571ec5 0x2c8a137c087130e)) (q (w 0x3ac4c34575810e 0x27da043cb25010e 0x209a075c8cf0362 0x5b449e44f989f2) (w 0x7fc7d78ca28dc3 0x1c7c60988928e6f 0x1e6c2ba471f8aea 0x1f3e4e48a008f37)))) (q (q (q (w 0x15d44df8e3f11ed 0x21ae0f1895e904b 0x15d413788bf0f9d 0x26a444649bf8e3e) (w 0x38fc4e3895f112a 0x21c1c381e319e6 0x22362ba87cf0e3e 0x9bc2ba8fe10f9d)) (q (w 0x3d0c4ab47cf8e3e 0x2ad44e3890113ba 0x26fc55f888d0f9e 0x1f3e2ba80870e66) (w 0x267239bc7370ae9 0x1c7c10c89df010e 0x209448447378e6e 0x2342412c79b0e6e))) (q (q (w 0x87c15283d117de 0x1cdc4808825184a 0x9bc3e787550f36 0x24f2043c71f010e) (w 0x21e2ba808710a6 0x9be20c8a831101 0x21e39980871671 0x1b4c6db8263011d)) (q (w 0x212a047c1eb1566 0x140a131c0871f96 0x9be13788810612 0x9ba2bac4370cc1) (w 0x3ddc6a146618756 0x3454425471f990a 0x1e6e6b38b468e6f 0x1c023e7c263160d))))) (q (q (q (q (w 0x1b043c4461f8c3e 0x140c0f688a28d83 0x404c3868f28904b 0x385c4ce485381ba) (w 0x216606e88589103 0x1f2228cc5190e6d 0x14620a9c1530fc6 0xdec49e87cf1c2e)) (q (w 0xba617488930e6e 0xdbc1748ea31095 0x21e04382630e6e 0x5a2131c0c70249) (w 0x8cc35c4169831e 0x6442f1418f935a 0x85434b8bca85d3 0x1cde68886f88a33))) (q (q (w 0xbac31a8e95100d 0x26c12d80270076 0x8cc723807d04ba 0x391c12b88368077) (w 0x1c2c32883191f8a 0x1ecc225409b8466 0x26c6f6825f0552 0x391c38583190ca2)) (q (w 0x26e5e082331f8a 0x287a175c02d1a51 0x13ba04dc2eb0136 0x1fc37f8f950122) (w 0x11c7658ded0552 0x1acc11986df08ae 0x18d404d803a8c6b 0xff436f8a1f05d6)))) (q (q (q (w 0x11b43e2403b9a22 0xa7c258856508d6 0x11ae688899d0137 0xe2c5ee80c50719) (w 0xe3c69284170352 0x1c642ed8e6b1662 0x46c04383d70f3a 0x3444235829f068a)) (q (w 0xe3c14343d7849e 0xa1e14f843307b6 0x11ae46c88dd1859 0x31242ed8db914e5) (w 0x86c235446d9cd6 0xf8c048828708da 0xf6c1eb83e50dae 0x1fa1ebc29f0866))) (q (q (w 0x218c68f899517a6 0x24423688e111b2 0x4f403f446b8dbe 0x218c68f899517a6) (w 0x176c73588e111b2 0x1b7c23586d70f3a 0xa7c21983db07fa 0x3e2209ecd110136)) (q (w 0x11142c488931ebe 0x6a4353860b1d4a 0x1e7469288970bb6 0xa1a1edc38f053e) (w 0xe2c1ed83e507c6 0xf5c09e838f10ae 0x21c688803b0136 0xd141278bcf0236))))))))) (q (q (q (q (q (q (q (q (w 0x212c28b8a7c8077 0x2d1c3058c5f0bb6 0x10b44e185890172 0x26e80890170376) (w 0x4f65648377162d 0x1dec5eb87191386 0x1e6a143d091079a 0x1c444e18abf0172)) (q (w 0x42441e6877b17ae 0xc945674287850e 0xe944de43d78eca 0x209c5a7878b19b6) (w 0xbe468243db9552 0x11b615f86c488d7 0x3182258c5570e69 0x1bb45ad82e10d16))) (q (q (w 0x1aec57a84d30462 0xf7417784168463 0xdb4363876110b6 0x287c4918b8089a7) (w 0x18d615b841e8acb 0xfca328c0c51f51 0x1d3c58543f38e56 0xb3c72e8e548d4f)) (q (w 0xb5e0d882d68e6b 0x3e323a7c7411941 0x13ec53447b39a1a 0x1f3e2188f888f8b) (w 0x201e2a7837d1869 0x28c2028c08500a1 0x20945f148378d2e 0x215e1888b44904b)))) (q (q (q (w 0x2212431cd2f05fd 0x223672786e9054e 0xff41c08ab711e9 0x228e81c8abe912f) (w 0x7f46e984bf047d 0x1a3410a891d00fa 0x12fe6198b3080fb 0x2cc2143ce63050d)) (q (w 0x38c6b548d183ca 0x23764f48f2291b3 0x2cc2470c36f0ce1 0x31b45bd49238b7e) (w 0x1eba4d6c67d0d16 0x26b45be888d1c46 0x14dc107869f0f62 0x26b6187881f072e))) (q (q (w 0x31b422586b50479 0x20843fc89c1110a 0x1a7c3d887a50f5e 0x21f235ac20f061e) (w 0x3aec09547b18a86 0x3aec6184821838a 0x29d4093487d838a 0x223443e8b27024f)) (q (w 0x21d47178c99041e 0x26fe0ef830f0662 0x1edc64684d90099 0x1e943d588470b1e) (w 0x77c10789bf0d3e 0x4ac00c86490202 0x163e18783310376 0x6dc4e0cebb14e9))))) (q (q (q (q (w 0x11aa0dbcbf3111a 0xe3c59849c98706 0x1a3e3478f74871f 0x16242d08fed0a45) (w 0x27a60438ad293bb 0x29763158f590c51 0x3cc401acac10069 0xbe4363841e94c3)) (q (w 0x29be048850294d3 0x18a404180af1cb1 0x1c8c3928087095a 0x2cc2057c1eb070a) (w 0x155c01a44ad966e 0x17f664e85fc806b 0x401a53ecc031945 0x2f3c01a80130e82))) (q (q (w 0x287c47d403594c2 0x3f2c7438c0f070e 0xa222a2c7230a8a 0x21c0b68987131a) (w 0x151450189088513 0x2e5c5c082190d76 0x1d3455f8289127a 0x298428080351a56)) (q (w 0xa265e787331fca 0x15164c3838511e1 0x87c6a68dd91279 0x2e5c2a2862d1702) (w 0x1ccc7f2811b0722 0x263a1c8c035179e 0x15163998fe51d0e 0xe1c4a88cb311f5)))) (q (q (q (w 0x1ccc7f2854506ea 0xdd61448bcf14ee 0x27840578b2b0615 0x107c2c1884d0562) (w 0x2e6c421836903d6 0x5b44c383c30e76 0xe441ba893d06fe 0x3f9404382890aae)) (q (w 0xd601a8bcf0e66 0xd44d140af94fa 0xd60438ad3015e 0x1404057cb49130d) (w 0x2fdc0d689c48513 0x275a185c8e30806 0x2be46cb43698856 0xdfe3698db686eb))) (q (q (w 0xc8455387310bf9 0xc5c14684008723 0x40d41c4428d977e 0x7fe0ff8bce8713) (w 0x25444ae813312c5 0x16fc2a588228267 0x160e6438b468a8b 0x16fe191893d064a)) (q (w 0xcb4474905f0d69 0xb8c4d6843f086e 0xa943358ad3130e 0xb8e12784c90842) (w 0xc341718e050025 0xc945a387190e2a 0x13242108323127a 0x7e2171c5bf0772)))))) (q (q (q (q (q (w 0x1c541e28fbb07b2 0x124c1928b470e36 0x7e6191893d085a 0x212c0fc8ceb130d) (w 0x132421085bf05c6 0xc8c49e8325168e 0x424c84e851e83f3 0x10ac38d81f91126)) (q (w 0x33a414b839c83f3 0x2d1a0b7c3fd02de 0x24f419282979966 0x7e60fc8ac90646) (w 0xb8e0fc87150961 0x2c7c0bf815903a5 0x360406283b90b12 0xc34569832f0986))) (q (q (w 0x132421087190e2a 0x224c191893d166e 0x74e0fc871b0a8a 0xb4433f820f0cb9) (w 0x74c19780e5184a 0x2d1c2648421061a 0x224c191893d064a 0x74e0fc871b0a8a)) (q (w 0x1c640e983bd0025 0x352c59e41d383f2 0x5ba168c1630026 0x2cdc2648421061a) (w 0x24f438d85451126 0x26e40fc82d10646 0x74c5e780af05c6 0x1c6c0fc85451126)))) (q (q (q (w 0x3b6076893c815f 0x6c4583853f1095 0x33d42a5889282df 0xf465c416f82de) (w 0x5be0b7898683a7 0xd5a0fcc9d91095 0xb4667a8ac9085a 0x10bc0b785271095)) (q (w 0x212a0b7c65b085a 0x5e20b7c16f0bd6 0x3244363417985ee 0xe2c5f1893d168e) (w 0x21c36b86d107e6 0x41ac0b7824f0eaa 0x139c0b781791746 0x224c440893c82f3))) (q (q (w 0x5bc5d18755146a 0x7e20bcc179160e 0x1d540b784ed0dae 0x5e44148ac883f3) (w 0x23e20bcc1f902de 0x300442541f99e4a 0x5e4171c42f085a 0xe7606b8c1a82f3)) (q (w 0x8144258d8f1339 0x2f842a08ac90d4a 0x16243aa839d127a 0x404444987671a96) (w 0xb8c58384c90842 0x5e4848867b02de 0x2e84775893c840b 0x5e433d9091040a))))) (q (q (q (q (w 0x27c20b7c75502de 0x2b220bcd0110a96 0x155423842058102 0x87c5f8899d09ce) (w 0x10ac21690910cf6 0xb8e35181791126 0x2b241248dff079d 0x1bcc1588305157e)) (q (w 0x1fb420f826f168e 0x24f442183790786 0x9be0f5842d05c6 0x1c640f2901901ed) (w 0xf0c19d8c45039a 0x2b2449e8377060a 0x19ec5c08f6f043e 0x24f20f2c26f2122))) (q (q (w 0x8546b38505065a 0x424433d8e491592 0x14cc42542e3885a 0xcee21790111046) (w 0x2fc44ce84471095 0x19ec10a833b1126 0x2ca219dc1e52122 0x2ddc69781ed00b2)) (q (w 0x1661828377039a 0x1641cecc871279 0xb8c5a3833b1592 0x166848826f03ca) (w 0x224c5a38ddf1661 0x7960bc808118b2 0x224c137c0d717c9 0x1e042c48d4b2022)))) (q (q (q (w 0xc145c8899d0ece 0xf241258abe8677 0x794583833b0762 0x2c1a0f2c30500b2) (w 0x79449e424b93d6 0x24a447c41e59592 0xec462d84e31052 0x7942e080591732)) (q (w 0xcec41488f48677 0x79602c81e509c6 0x73419e81eb01ed 0x4044564830506ee) (w 0x1dec3c087190b8a 0x79602c81e50786 0x307479288251cad 0x1c3456a893d078e))) (q (q (w 0x2c1c07b80d70a1a 0x352c2e2858903ca 0xcee80888930ece 0x1c840a28fbb168d) (w 0x24f407d884b0a7e 0x40442e2842d085e 0xcec57280fb83d6 0x24f407d81308677)) (q (w 0x2a743bd8abf0786 0x1d9c6a5833b0e32 0x2e0c49e40fb80b2 0xec41e18215157e) (w 0x16407d8c5b0f02 0x86450340fb83ca 0xcee80888928263 0x21a21decbc703c9))))))) (q (q (q (q (q (q (w 0x2d1a1dec3bd00b2 0x2c1c1b683c59842 0xcec07182191766 0x1d9c1de8c5b1a96) (w 0x24f20f2c0fb03ca 0x3dc687433b850e 0x24f41e183790ef6 0x1e0207bc5c52022)) (q (w 0x3ec0f280f7101a 0x1a14320405980b2 0xc145c840f78c5e 0x10f421f89b281f7) (w 0x17141e48f8a83cb 0xd94779832c877b 0x37fc49b43c7926a 0x28d464389408793))) (q (q (w 0xf6634e87571466 0xfce0718365065d 0x1b1c1ec84719286 0xef45988ebf0762) (w 0xf6634e87571466 0xf6449a83f312b9 0x1a743ab8a351466 0x3afc1d883bd1662)) (q (w 0x22c698813487b3 0x139c2aa8a5d07e7 0xdb404081eb02de 0xdb404083f28963) (w 0xfcc369861e87e7 0xdb4258816f011e 0x16434e83d90102 0xdb4087813887b3)))) (q (q (q (w 0x2504643895c8273 0xfce34e87571466 0x277c5fa828f16d5 0x377c3b386df0ad2) (w 0x24fa147cddf0792 0x28cc1fe828f1bbe 0xa3e08d869d0eae 0x1d5c519832f1269)) (q (w 0x24d446b83650d3a 0x28cc09c83f3051e 0x4e6598869d0eae 0x1b3c368806d16a9) (w 0x139c6b186d30dfa 0x2f3c1ec853f0272 0x1d5c51a848f02de 0x3afc36383b10d3a))) (q (q (w 0x1b60f58059077a 0x2e1a035c75700d5 0x1a7433c84530bb2 0x23a09ccd7908a2) (w 0x1ac30d813906da 0x2d646bc85d902de 0x23e86084b680d7 0xfe404782b50975)) (q (w 0x2d64276806b0a7e 0x1a7403686790bb2 0x8544ef406b80b2 0x3bec6aa81f880db) (w 0x28d4519893d160e 0xef4598869d0eae 0x23e75f86c70762 0x24fc06b8b2117c9))))) (q (q (q (q (w 0x28d407d8a331126 0x1ac583808f207e 0xef45988ebf0762 0x270c02c869d0eae) (w 0x364202cc16f179e 0x19b408b406b8442 0x162047c197145e 0x9dc51b40598926)) (q (w 0x387c4c4411784ea 0x250209ccb491272 0x3544a0416f9dd6 0xa14160419781ae) (w 0xa162f38e6484eb 0x265a147c3831aad 0x34bc0ad40eb81d6 0x293c52b42b584fe))) (q (q (w 0x2b6a1dec30f0583 0xa6a1e4c7130e9a 0xf6640082f917a2 0x20921f9c1fd146d) (w 0x1644e8448f8756 0x12ee2dc8b308963 0x2f8a271c4eb20d5 0x13ae1b187ed1832)) (q (w 0x105c24882bb079d 0xde4330454185ee 0x10041658aaa8a8b 0x16e650d8b308ad3) (w 0xa6a059c0b30ded 0xe522dfc3bf05f2 0x2cc20a9c39302a6 0x73e06a80dd039e)))) (q (q (q (w 0x9722e2c719185d 0x1c3a2ecc0270056 0x133c65745e78e82 0x176c07e860f0252) (w 0x13ec32b844f0946 0xc446c245eb8a6a 0x127c32245fd8e8e 0x95c2d5460f8936)) (q (w 0x6360c68ad684af 0x8f22d5c27f1265 0xee4598461b9b0e 0xd2415381368773) (w 0x381449e4349977a 0xfac10c81048c3f 0x21bc43b8ddd065a 0x100441c83490c3e))) (q (q (w 0x1d0c21184a50806 0x3a4c7e08c7f0e0e 0x16640d888bf0ede 0x378416f82d6820b) (w 0x4145e743498b32 0x3202082c8931692 0x262a252c6d10db2 0xa9230fc51118a6)) (q (w 0x37ec53382a587a2 0x4c1888c4b1662 0x2e0a32dc89315a6 0x18046d64661841e) (w 0x31f43d48de111fa 0x2c1c33081e320ee 0x19865b688e90362 0x31f434f90b51bc1)))))) (q (q (q (q (q (w 0x23a432d86611bba 0x196e44983111706 0x1986189820f0659 0x1d4a335cb6f179d) (w 0xa944c981b50906 0x37ec6258b3101a2 0x15cc51f866b0f06 0x6d618788f30e1e)) (q (w 0x264c4228e5313dd 0x109c27a84f70bc6 0x19ac3c18c4b1662 0xa966fd82a48907) (w 0x10a415288e91325 0x8e46128483036a 0x29cc6258b3111e6 0xac6fd866b0bb6))) (q (q (w 0x198432d8b47110a 0x393c39a41b59126 0x35144248ce28473 0x2c0a152c7c90f9a) (w 0x25cc5be85090c7a 0x23cc4d68239054a 0x8e6449866b0f06 0x16242d58b1f0949)) (q (w 0x37844b680af018a 0x377411c88bd1b46 0x28541e88b47061e 0x6c433081b515a6) (w 0x41432d8c4b1662 0x224c49e866b1bf6 0x3142c48860836b 0x8e66d18de112da)))) (q (q (q (w 0x1e62152c1e320ed 0x19ac0da872b208a 0x196c2ed88931bf6 0x4140098105127a) (w 0x120e0828012836b 0xb1e1968b4f058d 0x78c47c80af0fdd 0x2cc410582c70422)) (q (w 0x1cac5838dfb1896 0x23a427881b10cd6 0x78c64788fc815f 0x2be0d88b07015e) (w 0xac0f1825910cd 0x388c057420b804e 0x224c0d88b070416 0x6c40f18b06815f))) (q (q (w 0x864564420b9126 0x3ee2105c93d0416 0x1f1c6368d6b0452 0x34243da87bd1876) (w 0x310404c8d530096 0x35b40d882df04b6 0x2fa45c488268133 0x2b2212ccd6b0662)) (q (w 0xa94489809903c6 0x8e471189ef15a6 0x19ac0d88b071706 0x224c6258b31015e) (w 0x1e9411487c68133 0x98402587b70f6a 0xa9426a82df04b6 0x214455f42298362))))) (q (q (q (q (w 0x2b241148ad31ec2 0x27e460e80e503c6 0x2642c480a10c0e 0x388c1058b830472) (w 0x2cc40d88b07015e 0x19ac6fd81b51896 0x266449893d0906 0x2b4a050cc25168d)) (q (w 0x162428489ef135a 0x2be4498c4b1662 0x28604c80a11279 0x31f43ef8107111d) (w 0x162471189ef15a6 0x21fc0068de112a6 0x224c6258b310362 0x37740578a3e801b))) (q (q (w 0x2640068b47061e 0x4da057c93d0906 0x22140fb8d450afa 0x2d1c305830f1bba) (w 0x120c0da800d015e 0x28404c8893127a 0xac61e8872801b 0x87c00640998052)) (q (w 0x2e82006c93d0142 0x2c41ad40a18eb2 0x2be1b1832111ce 0x2c606f80cd146d) (w 0x41e7bb8e930ad1 0x232a0dac5c71669 0x2f3a105c8cd010e 0x388c08342298bd2)))) (q (q (q (w 0xaac67d41079dda 0x1160228d8a8473 0xa964c78a331285 0x2b4a163c3cd1279) (w 0xe1c54f44a580b2 0x23f40b288f8870f 0x1ec44c744f19222 0x15ce0b689b88ad3)) (q (w 0xd2250c0930941 0xdb409a403586aa 0x2862d880a0826b 0xada00ec0290039) (w 0x15546fc42b78e4e 0x15f63a0878886ab 0x36822d5cd11125d 0x6c52045c78e2a))) (q (q (w 0x2b61df80ac8bd3 0x197a27ac4f50a15 0x1554329450b8d8e 0xe461b383908ca7) (w 0x131232dc42319d9 0x239483642a98552 0xe360b6838c898b 0x12620fac62d03e9)) (q (w 0x37845bd4307860e 0x18ce2a586328933 0x2a12330c7091949 0x1cac5e7466b8a6a) (w 0x19e63ae8bce8cdb 0x2f3a33fc75f179d 0xfac5e744338866 0x1ad63c98bce87d7)))))))) (q (q (q (q (q (q (q (w 0x2f3a14fc29f179d 0xf845e746cf8daa 0x115622a8bce87c3 0x2f3a2fac5f5179d) (w 0xf8c5e745f18be2 0xf961f28bce87c7 0x2f3a1f7c3ef179d 0x40845e743ed87da)) (q (w 0x17be2f78bce8dab 0x2f3a36bc79d179d 0x1e645e746d98f2e 0x1c6e3ca8bce8def) (w 0x1b722fdc7830bf5 0x1e0c26546dd8f06 0xfee3c183fa8997 0x2cc20b5c16b1661))) (q (q (w 0x1734598415982b2 0x17262e48b308b9b 0x2cc2033c0671661 0xebc59843c18782) (w 0x76e0ed8b30875f 0x2cc20f0c1e11661 0x5ec598417382e6 0x5de0bb8b3082f7)) (q (w 0x2cc20bac1751661 0x744598406580ca 0xf461e88b3083a3 0x2cc2390cf051661) (w 0x604598417f82fe 0x5760b1815c8303 0xf4a034c16300d1 0x58c2ea43d382c6)))) (q (q (q (w 0x17460b185d08bab 0x7c20f9c16303e5 0x3540db416382c6 0x7c636786d8836f) (w 0x2d229ecf4d0a79 0xc4c51b40b580ca 0x1c8e19a832d01ca 0x14b4265c1a50995)) (q (w 0x3fb449185228a5b 0x1cae1f586d88e4f 0x158a398c19f02bd 0x311a39ac5db01fa) (w 0x1a3416a8d7d1552 0x3fc3d4473b9b06 0x136c09188331b12 0x331c5e48dd30c1e))) (q (q (w 0x1a3468382d5123a 0x48e10a89991f3e 0x60223cc4790889 0x150c136418180ca) (w 0x391433587908a87 0x183e27d85330e52 0x1e2a1e7c29f079d 0xe6e3a6839b0f4e)) (q (w 0x19ae1568b751015 0x16242cd828b0f01 0xa2c2e687808ea7 0x1d5602c86a317de) (w 0x2c7415080a909dd 0xc14489821f2122 0x28845f78ac90516 0x1643aa84c90842))))) (q (q (q (q (w 0x13be4ce893d1126 0x1d4c5f280c51a1d 0x2b223aac3c31466 0x3143aec215188a) (w 0x1d5433d8ee90c8a 0xa1c449899d086e 0xfea277c05909de 0xd8420f47558332)) (q (w 0x1e0e182875f8702 0x405c5458929157d 0x20450347938516 0x40fc5834795915a) (w 0x19ec73c47978eb6 0x1e563ca87970ef6 0x23dc59788c5160d 0x1e5602c879511fa))) (q (q (w 0xec481f824b1591 0x1e4c10f8c870f2a 0x220c73c424b89de 0x8461088bc70f27) (w 0xb045a3424b8496 0x10845978b07118a 0x412455f83110992 0x92c7318c5b0d8e)) (q (w 0x92e27780590ece 0x167c02f84350951 0x92c406405f8d32 0x2b247d288288583) (w 0x23bc58381bb0136 0x1c4455f8589202e 0x28cc54e87810e32 0x92c160893d00b2)))) (q (q (q (w 0x17c405409b89de 0xe4c55482771a66 0x3cfc4f18a4b16d6 0x2d1c42588eb061a) (w 0x10bc80b87750e3a 0x105a13bc4210992 0x39242a081cd0eaa 0x2f74564830506ee)) (q (w 0x31467080970376 0x10b413b83b710e2 0x16436f809b133a 0x92c160893d050e) (w 0x132c32b409789de 0x92e425809b8f8a 0x9de04b80591c72 0x11d40e886f50835))) (q (q (w 0x1cb402b86d10ba2 0x392417184e30f02 0x15e2488059118a 0x14c40d3819b0835) (w 0xc143d886d11446 0x124402b824900a6 0x212c1fc8525095e 0x10bc216842b0916)) (q (w 0x158a029c277012e 0x11c44f640578222 0x14e24980528223 0x14a0d3c2490769) (w 0xa2c1d88fb5101a 0x92a124c89300a6 0x16404b82490b6a 0x2b2481c893c8493)))))) (q (q (q (q (q (w 0xec4414824b957e 0x2a2213bc0530786 0xfe427f85f300ae 0x6f202bc6d10abe) (w 0x2c1c0cb816f0b36 0xec41e1824a82df 0xfe419341bd80a6 0xc1c5c6855f00ae)) (q (w 0xec402c80871e06 0x124422982490786 0x1bcc02987770d46 0x25c0de85c304ee) (w 0x15c227811080af 0xec404b81bd0b86 0x15e02983c30516 0x27c20dec21f140d))) (q (q (w 0x92404b854f06d2 0x15c13b86a308a6 0x9dc07a887084ef 0x14c1e1828b00ae) (w 0x153c07a40578492 0x1de43ac826713e2 0x170c65f8b4681eb 0x92c4498abf127a)) (q (w 0x15c27086f101ea 0xa2c1e1824908a6 0x15e04b80530762 0x44207ac1a50afd) (w 0x17cc2b142778712 0xec421682768583 0x15c02983c30516 0x1b1c492893c84ef)))) (q (q (q (w 0x250a171c0530786 0xec41c481bd837a 0x15c02983c30d8e 0xb8a183c0970582) (w 0x9dc1838467018a 0xb0612480970582 0xb0427e84ff04ed 0x444085816e84ef)) (q (w 0x20ec27f87790cf6 0x9dc0d2819d01ea 0xa2c36383b100b2 0x1d6412480530786) (w 0x91c1ee827481eb 0x44429281bc8223 0x3d436989470da2 0x1b1c1d88097092e))) (q (q (w 0x3d602b80530786 0x1ddc34e85d3064d 0x5be81a8dd68223 0x5bc0888ab90495) (w 0xf0c02b903101ea 0x14e04b80530762 0x24d44ae8627116d 0x10cc6eb405792ae)) (q (w 0x3d60298097853e 0x44633683e10ded 0x13b431490b70bf5 0x7ac1f0872d07be) (w 0x5ec65d85150a96 0x15e42fd90c11426 0x1cb41ef84ed0c52 0x23140f5805907c2))))) (q (q (q (q (w 0x5ee36786d682df 0x36620cecd61130d 0x155402a8865075a 0x6f62738a98834b) (w 0x1b42123c0f116ad 0x107a124c3e507c6 0x3502125c8d10782 0x287c14f42759a5e)) (q (w 0x6c46b088b104ef 0x16243b942c18d66 0xc1e1df84ea85c7 0x152c078842f15b9) (w 0xda602c80128623 0x27421c4c3791b6d 0x1b621c9c9110d4a 0x5ec69743ad8866))) (q (q (w 0x15cc49e417b8c2a 0xf7671d893c876b 0x135a1efc66d0e55 0x1c6a229ce450e52) (w 0x25c2233ce450e52 0x19ec171447181a6 0x44a171c0590026 0x1b5c0d18b2307c2)) (q (w 0x1ca429385310a7e 0x5ea089c42d1c8a 0x1b4a0bdcd2f07c6 0x44a1f1c6d70bde) (w 0x1952089c4670e2e 0xb8c37c44918b12 0x15e42fd86b4892f 0x12a617186290dfa)))) (q (q (q (w 0x3f22265c2e30e01 0x248c2bd44d7a132 0x26a270cce10e42 0x138e29a88891a7e) (w 0x295202dc05b0025 0x4a275c53510da 0x1a8451444ef9386 0x14e471544fd8eae)) (q (w 0x14567f68b9489ff 0x1c9a298c49b0cb5 0xebc20a454189ae 0x234467f8fc88abf) (w 0x26022b1c9230a66 0xe045c18a6711e2 0x15fe0408967061e 0xc9412085871e8d))) (q (q (w 0x192480e89808b0f 0x2041b588cf1e4a 0x16d613f83a08b3f 0x10722e1c3e10839) (w 0x11c64143098612 0x17ce2258c148ba7 0x17ee38c83cd0ef9 0x1ab235ace450ded)) (q (w 0x17bc41e46ad85c6 0x1bce4cc8c428de3 0x134402f471b842a 0x4c34b8d1880bf) (w 0x3cfa268c5891e7e 0x972297c0130a5e 0x4043d5822b0412 0x1c763e68f870082))))))) (q (q (q (q (q (q (w 0x9741ae8cd318a5 0x40e02381010206 0x11243598c15053d 0x1cae72284530dae) (w 0x1d5629f85ef1395 0x1b62305c1bb0c15 0x206a3bac3e10cda 0x8cc00b8cc91bc6)) (q (w 0x1dde0f58628802f 0x10023cac0650da1 0x1e667468885145a 0x1e761dc81590745) (w 0x16d23d3c7211fd1 0x1e722dad02307da 0x1bfa3ced02307de 0xd2420047ab853e))) (q (q (w 0xa0e14183588693 0xc2a1acc6650685 0xc0c124430b8d0e 0x1ef60f68e348ccb) (w 0x105c20c82ef1a5d 0x1f1e0f086d08f8b 0x7440f087d9155d 0x19b405747cd980a)) (q (w 0x402c09440af87c2 0x15de2bb88d48fdf 0x3f2211cc2390735 0x6822e4c5c900ce) (w 0x408c36b86d90e52 0x1b440f0841a8343 0xc8c2da879d0fb2 0x151c26b48018782)))) (q (q (q (w 0x338427089231f12 0x138619185b489af 0xe8437b82b90865 0x9da15cd0230dae) (w 0x186437e42778d66 0x4047c348238836 0x1fa412caab146e 0x314c12f88299306)) (q (w 0x33f417186fc84bf 0x1b5c2f7837e9067 0x107c1f286d2909b 0xde41e083610832) (w 0x434329826890a3 0x142086c53f0bda 0x12a431540518a9e 0x12a63698a7884d3))) (q (q (w 0x17b66028c190f89 0x1bda430c2290221 0x92420d486582e2 0x21b678c8fa090d3) (w 0xa162d881eb0509 0x149243fc1710db1 0x153c23c48818ce6 0x75c0ae4883974a)) (q (w 0x17bc3ec415d8c4a 0x5c437b841b03af 0x248c28a48899e9a 0x13a447f8e128a2b) (w 0x606491818109ca 0x248c2a58fed0a81 0x13a6561862289cb 0x150617c836b0829))))) (q (q (q (q (w 0x1064311c3e50fb1 0xe1446bc41f11ab 0xa6a1c2c38f06c2 0x1b4413f839f02d6) (w 0x1941598fc882d7 0x7840e8816a8567 0xe3c1b787cc82d7 0x37cc611844491c7)) (q (w 0x5c41d78418888b 0xe0c33848e791a2 0x43c30746719e9a 0x23ae2f78652821f) (w 0x36da477c36f0a79 0x42c59648ff86da 0xdb4462837f07a6 0x1542158d98923b))) (q (q (w 0x18861718620924b 0x4522fcc3eb0bf1 0x2bc42e281111c8a 0x2040ec8d2f0482) (w 0x2d4208ac3e106d6 0xe0c5ce42418b5e 0x6960d285ce8b5f 0x319c2a085871a5d)) (q (w 0x17161b5808107aa 0x18443a1849f1995 0x1b2c7428e930ede 0x7c224fc1c10b42) (w 0x1b420f8d02307da 0x258a1f6c2bf07de 0x2dc1a543ef806a 0x18fc10d870b06be)))) (q (q (q (w 0x2de21b8bf11f1a 0x1c2427b88db0315 0x20142d180b68317 0x31aa05bc4371d6a) (w 0x50e31281431c8a 0x1e742da87951f91 0x24fc21b8e108b9f 0x1e7436847099492)) (q (w 0x1acc6eb476f89c2 0xb7c5fa86e90866 0x28c423847958d12 0x1a2438487d50f2a) (w 0x1c26524893c88e3 0x1f54069479595a6 0x179475d8d8a925f 0x20e4418884f09b6))) (q (q (w 0x10f438387451216 0x3b9c73b897d0ed6 0xb7c34486ef0dd2 0x1624274817e8e8b) (w 0x1bbc267892f0e8a 0x1c8422b868905be 0x13a625685550faa 0x1c841a18367168d)) (q (w 0x1c843b747458faa 0x1e5427487448edf 0x11c64c38ad308e2 0x13a66128bf1127d) (w 0x13a627482191279 0xf7a3a2ced91269 0x28c449b43dfa046 0x1d141ef8ed90f2b)))))) (q (q (q (q (q (w 0x24da3a2cb81053e 0x2fd4518829f07be 0x1d1410c893f126a 0x309449e44e989d2) (w 0x1d43b484988e8b 0x24ec437893f0682 0x18f431c821b0412 0x1a5434187450432)) (q (w 0x41f42848b648e8b 0x11f2499c32d066a 0x367438582dd030e 0x24dc32184010e8e) (w 0x10dc4ef829f07be 0x24ec437893f126a 0x1da438741879266 0x215424c850f0176))) (q (q (w 0x24ec437893f0316 0x18f431c821b0412 0x1a543a281870432 0x69a05dc4e90d06) (w 0x10cc39084e107be 0x28c44b84187853e 0x62e5c0818717e2 0x69e19190590edd)) (q (w 0x287426f825508c9 0x20e4418840105ba 0x10dc32188050852 0x5944b842558dbe) (w 0x69c12a847d9336 0xc0438041a784ee 0x956191876f09da 0xb7426f844d08bd)))) (q (q (q (w 0x20e440d88310802 0x277c40286430852 0xb7634a8683086e 0x69c16e8fe912ad) (w 0x62c33d86830d2a 0x2ec39087d50dbe 0x13b418086fe8317 0x2da0d3c3230ede)) (q (w 0x28c40d3897110ee 0x61c4a740b784ee 0x2dc4ab8bf51462 0xd045a9896c816f) (w 0x1da40bf8075029a 0x1a0c44a84990b12 0x9dc233847d0d2a 0x36740a6827a80eb))) (q (q (w 0x28dc0bf8803063e 0x31fc5388589090e 0x21cc4a9894f1c4a 0x18f431c825500ea) (w 0x2dc33d86830d2a 0x824687834306ce 0x1f54390818b0436 0x1d63b384ad0176)) (q (w 0x1b3c82a80b50da1 0xb8c2f782f11a6e 0x1554273862b0c52 0x261c256847100ea) (w 0x1e8c3f9822480eb 0x283c00f86311262 0x2fc45a08d9f016b 0x219c47e8ad31356))))) (q (q (q (q (w 0x18fa05bc437100a 0x10dc7c68645016a 0x3b241cb869e816b 0x2ee43388fd11ea) (w 0x9542788fe911ed 0x209c05d87d50e42 0x2dc05a867b0d06 0x240421b8409100a)) (q (w 0x219c47e89870ece 0x1d0c32e40b780ea 0x88c3b9876d0b46 0x23d405dcb73041e) (w 0x13c20a6c86711fa 0xd0c1b388f7125e 0x1d9c0a687d50e42 0x2dc1688ad31356))) (q (q (w 0x111203ac98700ea 0x152c3938923095a 0x2dc7088ad2816f 0x5362a587270862) (w 0x2b2203ac0751126 0x1fa203ac075121a 0xf443be4187886e 0x259a0c5cbd7197a)) (q (w 0x3f443be41a7806a 0x9ee345849884ab 0x9843778ebb180d 0xb7c322843d087e) (w 0x1d40c5801285bb 0xb8e2198d728317 0xb721c9c68d0725 0x85408d839308ae)))) (q (q (q (w 0x265c506845d0d1a 0x24fa16ec18b00ea 0x133c5f8862b1412 0x1a344c389af198e) (w 0x95410a84ad15a6 0x19121c9cbd7197a 0x11162a587270862 0xe4c56988930d1a)) (q (w 0xda40c5821505ba 0x26bc47a42dd80ea 0x16465e8ad304aa 0x62c16e891117ae) (w 0x1bca03acb2300ea 0x2e04282807d1f3e 0x62e10a86910d2e 0x1bda12ac5551be1))) (q (q (w 0x3914233862508da 0x22c47542dd97ae 0x114e21684528727 0x12c039809d1b5d) (w 0xea2039c7b7109e 0x408c1ef83eb0506 0x169c67742838cda 0xfae10c882e8753)) (q (w 0x11b62d38fdf1339 0xa7c6f7867b0ee5 0x11cc5588b5488e3 0x193482a86d10892) (w 0x34dc35986cf0d8a 0x1dcc33d869705e2 0x139c1c984710c5a 0xea4569846d0aaa)))))))))) (q (q (q (w 0xbc644980750b4e 0x36cc236c4a50025 0x6c4583898705e2 0x2bea178c9871126) (w 0x11c649a887312a6 0x224238810f1095 0xe6224cc2f100ea 0x6b420143998b52)) (q (w 0x25b443b8aaa89bf 0x1d1c6e1816489d3 0xb2c1cc84df09d2 0x16547768cc30802) (w 0x29345a3890d0c06 0xbc44c380750932 0xeee81183ba8597 0x154224ccdb3130d))) (q (q (w 0xb1a26fc94b1376 0x2f5c8089019169a 0x140422e907709be 0xb2c178807508da) (w 0x33d41788311130e 0x17bc3144075930e 0xb2e24586ae858f 0x209a178c03511ed)) (w 0x33434f85951dda 0x137e51f8399184a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(6,116560312934465),(8,14942159955973048942596),(9,2064508),(11,31132496483491130151968774),(14,14647012050794031783949),(18,596745435509870818425693446188),(23,563012082338537545),(24,108859101069351),(25,4612172453919945162781),(26,136901479833696),(29,4888538597420992169716048390856729),(34,3800358077694784905233),(36,9740061028098951421956),(37,9740205143287027277828),(38,9740205152083120300036),(40,7859218305040390496401),(41,1139543209828933734),(43,7822320307245962952758),(44,16980516960),(45,8523841601),(46,66498742336049359281422377),(47,436891499951923229),(50,79724055724060),(51,112709404557340),(52,112159850864669),(53,32946549295694229631287302),(54,463917495762657321),(55,66498742336049359281397801),(57,533583688965144835436991699323902515814404),(58,864783495888371753),(61,102262970687517),(62,38085332781977114717298729),(63,277317913421027124641863434246),(64,106115154387097),(67,2040049),(68,12080046121),(70,9224218816401005355167),(71,66498779211523657947078752),(74,463924092832587821),(75,16174268518),(76,12214247431),(77,65894390228326215200850017),(79,4169459609949992353809),(80,1139531115201470560),(81,21103786600415719321648253885697294342),(86,959372835649953836),(87,869298094457921662),(88,2150158270166174214993048353546246),(89,8892402629995381981281),(90,2190723092093929674944918430482438),(91,1085484618453090332),(92,1107955331281379369),(93,37783101313553313498046470),(94,1801489334609272853),(97,382836206641291283),(105,102816485113900),(108,247727119315181573),(115,815235651703734316),(117,1135023667216056444),(118,6936664903825934991412),(119,1139531116745236628),(121,68725584338964),(122,139104395731046),(123,7181017124),(125,8892393603553935302752),(127,382823562593116179),(129,180759195041015677002314866704),(130,954862085438447681),(131,37782510828580773648531462),(132,1252030385236402194),(134,40047354546699904709368186010181173344),(135,7933059319031319740512),(136,1126021965586817150),(137,130856313143392),(138,7121267464103233831008),(139,1825605051164074658084740332044292),(140,117659959279767),(145,2576145823129996554289376101867526),(147,1460447394036899638902293786656772),(151,50583239368723),(152,102266795630633),(153,8855392024066918441014),(154,869295344537821337),(155,14462684238689358585862),(156,524947030032342410079595307033),(157,109961968525449),(158,9334921795542863675432),(160,8892321554204019794016),(161,36558151335218112317509066960193699936),(163,544758907138968248728580948104),(164,432382401491304472),(166,959350841658834972),(169,21103969109904225558156954662923796486),(171,10404391531424638001170),(172,102815008776220),(173,5030515483991691649145728937426988),(174,549711876332618841255456800797),(175,119857371897885),(177,5940563244048148340765),(178,562986241667588151),(180,3505295722764799549452),(181,477902286077406522609798316060),(182,16711589932),(183,40047476320394756999779006025877889120),(184,106115691405438),(185,121506840616988),(186,121506840551452),(187,121508719763484),(188,76473192148753621816909920),(189,8892326045159330398304),(190,8892235968219517755436),(191,8117414157133414563868),(192,294039359954567734656396428104671129075740),(193,139101174456429),(195,68725181587501),(197,2555893129225222466355849958072345),(198,405339361438269463),(199,31132496483491130152001542),(201,572010485164466207),(202,1085473625619226805),(203,954862078995406869),(206,14228652159),(208,8781505965829687066721),(210,596747854579260895320201175136),(211,9298280493577791078454),(216,5704785945),(218,9335178518315622957100),(219,153825575886704198022521019410604896755716),(220,83568588398642),(222,8892402610753190043744),(223,1967552202690279148712435183230982),(225,118779396932022972971008004),(228,20937876509664889581294347249791516695),(229,27203635152692927361236996),(230,9334921795542730481824),(231,139091777888277),(232,106113677910044),(233,255037713424214246810292715529),(234,65289927228429318027944084),(235,8228117148917778087980),(236,106113677910112),(237,88520954880028),(238,6789226074625289551974),(239,436879402505281556),(240,106113677795356),(241,12282306713),(242,2474716442137799549494636881002502),(244,88520954880096),(245,106113677860960),(246,106113677795424),(247,16106659885),(248,1108018012035080318),(249,7084274890715557535773),(250,7248601093),(252,6862945429297094172697),(254,7181017129),(255,132504439734374),(256,959375584563241000),(258,106115154255912),(259,13423403111),(261,83570937692184),(264,1139516812153954345),(265,106115154485292),(267,869297544702009446),(270,68725986992196),(276,122610244370528),(280,38387564200849227018215430),(282,46731660304389),(284,11601907027516909300652200883960222535398325272580),(285,10846928735012546469922),(286,10847144907794660253730),(287,10847144912193109418018),(288,596753900057039821689136218208),(289,6789194548878142144614),(290,842266049318912044),(291,7969952816526668505241),(292,106115691053182),(293,7121271974300937355292),(294,55617303109844975584608359),(297,999917878962077875),(298,8892321545957682651232),(299,465520165231902134497039351833),(300,2150175604047176297888527761440774),(303,11601918177890339434873187358118415144483830153220),(305,144131132672360467),(306,534841180249096177520994607154),(307,138003474981012),(308,4888595569262229911651664591568992),(310,14362927207),(311,414377899861450777),(313,184663529318678545),(314,72844901903755708579184684),(315,1085498910291976233),(316,549493036313698323),(317,2292182188181131774346557095198724),(319,102816082649132),(320,129205167022124),(321,56524071293059637711978541),(322,9335038907825880506464),(323,139104395632684),(324,12885942357),(325,139101174472732),(326,37781330205429361556127750),(327,9187347847900386558110),(328,1769974582980657197),(329,10323059698186064803007398237336947566836132839428),(331,12214247465),(332,130304007315500),(333,846773498378551340),(334,1062952877965000748),(335,132507191197798),(336,1062952877964754988),(338,9335178530960609640500),(340,311994441502340579984106831878),(343,436889300727177233),(345,5111692163522295094674888774221852),(346,337592179465092613523687591019678710628396),(347,1062954528037675052),(348,72543740387033773367509118),(352,596759340075451442153403195447),(355,7969930276536620925024),(356,62129789329453),(357,131957302050861),(360,1085478017557864488),(363,309518863323345470897898463238),(364,100617462030484),(366,626472016933849006952684699744),(369,130850340257831),(370,1517738365204692998),(372,1576329145188302871),(373,56628540153863),(374,6936818041063719665708),(375,106114751782956),(376,9187235237563837366312),(380,106114751733804),(381,132503030800428),(382,106114751537196),(383,8892199942722241691692),(384,132503030603820),(387,8892199938873547817004),(388,8892199942722040365201),(389,37782068106723004887834630),(392,117110136316000),(398,21103644556690361983755324076689768452),(403,619044377214654560521313239220),(409,30240126771225),(411,532505),(412,8389533755),(413,139104394575916),(415,7084410014100092207265),(416,2535511673235421412212971778654212),(419,463909248217538583),(420,4612122914324849434630),(423,18777313044663246900662202309575647238),(424,32439284318230),(425,135251071197286),(426,999909628463685728),(427,8892235975916099149920),(428,842274297535954972),(430,180760706198290195289118810128),(431,3652860692343604428804),(432,106113677860892),(434,102266795630643),(436,16174252128),(441,136901479964774),(442,27808430126428061343916038),(447,72844901930778954537574496),(450,9187347827556534812700),(451,136900540309600),(452,7121298995898702045280),(454,55012803315553413157257260),(455,106115556016156),(456,7933005281335363149977),(457,8892235954474548445280),(459,46733808017427),(460,8389238813),(461,172874409723587938309698469697965413941252),(462,12080046125),(463,855787295844155546),(466,414377898519330841),(467,8744815140217403359386),(468,68727060733981),(470,1126030761478045798),(471,106115557187612),(473,103916399665196),(474,8053489708),(475,139102986395829),(476,103916398542876),(477,9335011870830456733740),(478,38385830008724824099487750),(479,106115557138476),(480,106115557138460),(482,100059115233300),(483,6863008549519455862829),(484,7785417781657484091447),(485,1139516821147656361),(486,139100905971756),(487,1085476372988543078),(488,139100904849436),(489,9298010295745848385565),(491,7121285486197787639852),(492,4746561748936031561917209710231596),(493,1416263395515990553143317019419734881379336196),(494,8892199922375168786476),(495,130854434562174),(496,106115691372670),(497,72846562151259687089061984),(498,106115691176062),(499,378341954674786310),(500,12949938620908582281220),(501,46732801286173),(502,1076465326852538494),(503,9187559496738082127926),(504,53332018831380),(505,1825605051163558131231330152792068),(507,1080995317913337959),(508,16577650790),(509,7047494005754975993983),(511,35737148137504),(514,53332421509152),(516,8389304397),(517,72844274606351017906864224),(519,1085497264380567677),(528,67),(533,197),(534,199),(535,211),(537,16576921702),(540,139100771778741),(544,11953868503918762827780),(545,76473819347059323438211168),(546,7859002085523327320092),(547,72845713686606737757225056),(549,21878079559),(550,21878325319),(551,118210990497894),(552,14362935495),(553,118211795206240),(554,131403384602726),(556,7933059328379047845984),(557,977364688466247704),(558,508959540088512553),(563,1126030763155767392),(564,138546988474418),(565,7121285486748617146412),(566,8322416736),(568,6715425559486304428061),(571,288260065650212871),(572,9335178522163578183868),(574,7379535367738820665399),(575,139104731226293),(576,508953492036427821),(577,1135023666410299457),(578,69826371133531),(579,1824016129241743426),(580,67626139820105),(581,205),(582,3800358072196287201305),(583,8892199941072773095520),(584,121504558719084),(585,219),(586,235),(587,1085498366912495712),(588,12885827625),(590,53332622811168),(591,309518863323286924102742646813),(592,1207009233309114377),(593,7969961829224621981798),(594,16979460192),(596,72844901921771755282833553),(597,8117540282664878342240),(598,88520954478620),(599,118210990227558),(600,1085477469681352776),(602,824258248282677313),(603,7121267469050499432550),(605,139103053766684),(606,53332488216599),(607,106115020038172),(608,138555176222792),(609,4612068860683155251206),(610,1769950941131489284),(611,594278322209883427999187075168),(612,7),(613,1085489020191244384),(614,131403519107230),(616,1135028614280405037),(617,1139516820878991404),(619,64382236685490218271604764),(621,12396644407632368042000),(622,12396716465226405969936),(623,4611983286242921127942),(624,6936818044362657087532),(625,7933059328925179363425),(626,64382679438873188518068252),(627,132505178546272),(629,7933059328928870899814),(630,132505178087520),(631,12885942396),(634,53332421550148),(636,32039855012068944381493266),(638,9335110964320070795308),(639,7933059333877881053332),(641,106115691405456),(643,4501446953482488004629),(645,9335178518314816471068),(647,46734747705364),(648,414377897713967109),(650,972894627768827932),(652,68725651120169),(658,130856313757798),(660,563012082002993172),(661,3557105684),(662,4990024949650259334720143267717217),(663,138553297641651),(664,32039855012067844601454596),(665,119311441764448),(667,2292152471272442842941632110706692),(669,119311441666144),(670,1121514517064302688),(671,119311441272928),(672,58337681405931213911490604),(673,977391633413906535),(674,1085473625619210393),(675,119311307448416),(676,136903762026592),(677,119311307055200),(678,1071974922304405606),(680,4169261433971450028038),(681,136903761928288),(682,119310501748832),(683,136903761535072),(684,7933045818130055766118),(685,62126769283089),(686,508967238280519721),(687,58337681401428164509696028),(688,98961751203865),(689,532378599572174924786105581596),(690,508963386433019940),(692,905329089560387648),(693,869298640253304876),(694,29140078272537),(695,968384433085554790),(696,9334921799391490941054),(697,12147687468),(698,562996687564873757),(699,7416460412976784285798),(701,8117540287062321045652),(702,8523849838),(703,76169447840126547880484900),(704,864747757867892772),(705,12214247469),(706,1338775221149491351533018643898388),(707,470474041341877438548746248344),(709,4169455109098875445314),(711,171521090241150603786328824472401753571334),(714,8389353501),(719,5111776344956972419843306325188637),(725,66498041319215767084171292),(726,64987622018051469314842679),(727,1121506821087240288),(728,139103053766752),(729,18610835004355367077211853694760435716),(730,6936818042713389645868),(731,130854166012006),(732,828761847506501660),(733,121510330736736),(734,1080995318114664551),(735,7121258457454271889452),(736,139103053652064),(737,7121271975400449507454),(738,7121285486198861332524),(739,7969961822626277384344),(740,64382863906313925277614108),(741,508966138030694417),(742,139103053651996),(743,4462595634781988624783224567332892),(744,8154442781860312129565),(745,328789164097347609),(746,9298154428527721324573),(747,508957341132627988),(748,2751758343),(753,1576329145188302878),(754,13503584176538450182190),(755,572025878730129458),(756,25390246441303525526994953),(757,64987622022541325113753625),(758,7121289990349184041004),(759,122606217838688),(760,122610245099646),(761,179227778146376),(762,122609976205438),(763,1004422578033639521),(764,6899911046515263520870),(765,1139531664151961644),(766,68723973513269),(769,35736879603729),(773,436900847075696665),(774,864775245390069800),(775,968391027940376672),(777,71939019177761330239701044),(778,122610378874976),(779,122610110439520),(780,122609573568608),(781,252553672137058329290873110534),(782,7933059328928870760550),(783,24115802965946999702881673957216955763580995780624),(784,8892398118699978588256),(785,869299743322259500),(786,999920078052130912),(787,46734143561753),(789,990910679237263456),(793,4888610426356348419146324548706400),(794,71333744660766468464836652),(803,1080995317913362535),(804,436878302859436054),(808,846779546632364053),(809,8892330553157876916320),(810,69827377856604),(811,999917329072070758),(812,572024229395660831),(813,32039855012065095822385156),(815,1139548158973935644),(816,18777434739126007520320986244756586500),(818,869299743322611838),(819,19949268425140223562891268),(820,240188478282778447122031230980),(821,277332120254960644326219595815),(822,16577388670),(824,9187437921542201131104),(827,76471421103678956757155880),(828,16846250110),(831,16846119038),(832,4169342493266647785478),(835,37782510914149717935235078),(839,68727060832333),(840,563012083210649645),(841,79793273545136935488528388),(845,62129655382063),(847,14647012061240331747334),(848,139104127639596),(850,486435493899509801),(851,58829375496242),(852,139104127393836),(854,1135037413057101869),(855,1080994218401955885),(856,869294245227429932),(858,9224480040573360652384),(860,22542538711045),(862,9224425999028509573298),(864,69827176521831),(865,1416263395515990560570957513444996851007881222),(867,139101174472748),(868,3959873558),(869,68726725287965),(870,14228324417),(871,132507191599230),(872,11678236816),(873,132504104607902),(874,131407411134566),(875,130856783429758),(876,1126035162746306686),(877,9224218816401341014060),(878,1080995317913337983),(880,16710533164),(882,1338767792904755858476653420265476),(888,8228117148920664014944),(891,1126035161672564862),(893,1085498366040080493),(898,7121298997547969658976),(900,98964436033577),(909,19949305390694212565147652),(910,66629520845875171954309468078116749316),(911,217711691702338),(912,103915995889692),(913,2150158272886626302564679173685254),(915,7969952814325564178460),(916,16577650814),(917,8892299034558628610144),(918,106115691372688),(919,117659959460008),(920,119859586490397),(922,7933045818124619472919),(923,1085498367919267884),(925,314470925711856323412235722758),(933,83022322073625),(935,16040059005),(936,3062407236756957167620),(937,9335115456918474956885),(938,7932991751842769649760),(942,9334921795540850417701),(943,7121289985950198472732),(944,9334921797192467611692),(945,8892235959972576501900),(946,7121285486198257819692),(951,56523960590058503740424220),(954,1126030761679839358),(955,8191327260608715497568),(961,8892199941621522047004),(962,572024779554152486),(967,6752319071826200821812),(968,8191327264458147430550),(969,1139516812489564196),(970,837768495126904884),(971,1139548704635002909),(972,277318215873874482381063323654),(973,139101174407222),(974,6899884011720674738204),(975,18777434751503292071602495317153464324),(976,14351864145614343290884),(977,1751958535203815490),(978,14499438098204019703812),(979,6752323566632821948444),(980,14647012050793696116740),(981,1085481871217770598),(982,1806001730732261442),(983,1783450743219552262),(984,118210990252185),(985,6936804533559278346313),(988,3252489),(989,17115798302632354173847249274456440836),(990,7121289990348244918368),(992,3219725),(994,7121298999747529146412),(995,869290396399943708),(996,1765436344710070278),(997,29017724957495256529747986),(998,7121289990349183615004),(999,8117526762519073554501),(1000,378341954674860038),(1001,120960574709908),(1002,99516071190556),(1003,3252501),(1004,106114751643692),(1005,123615764234714201433718788),(1007,3252503),(1008,6913015815),(1009,3219739),(1010,9335011878531535167584),(1013,905332938588864564),(1014,8892199941622461800608),(1015,57430765657764004335132680),(1016,1085498366040023198),(1018,1338767792904755849467804898082820),(1019,3350821),(1021,3252519),(1023,3350823),(1024,58337681401426511885860892),(1026,68725584339012),(1027,7859218306689658069145),(1028,980482362844958496334863867910),(1029,277332120402588647808542720046),(1030,139101174472756),(1031,3350833),(1032,1139531116542730261),(1033,207996898847158477818741964804),(1034,50033483874333),(1035,3252549),(1036,4649088459515879596073),(1038,3252551),(1039,46732801359877),(1040,4169450602746106511377),(1041,4888650045273603887601329615798368),(1042,9683530055973641664594801196180394825181676224516),(1043,1783483732595408962),(1044,2576143337577404545405626173489158),(1045,1139548157631144045),(1046,1837526928123854914),(1049,72846562281873971820626016),(1050,10884011393588184809488),(1051,8389091373),(1052,1769972933713297474),(1053,1139532766214004890),(1054,106114751733918),(1055,307041169708493863709141647388),(1056,1139516821147672745),(1057,9334921800490868220000),(1061,214),(1062,596759037143119360483698655328),(1064,8892199937772157386780),(1065,382846104058044441),(1067,4686035980963490996230),(1068,4612068861782666747929),(1069,106114550341785),(1070,153825244086829875345467957825136062767110),(1072,9224358431288323981408),(1073,72844901930780604878290988),(1074,9224480044421853175934),(1076,7121289985949594419326),(1077,117659086823478),(1078,76473782309385614769168409),(1080,14765695124),(1082,29140413784069),(1084,68725181423645),(1086,34156139337729092104691729),(1087,9224480053217946198142),(1088,1067482318733123686),(1089,5132068666242516037503223275397268),(1090,3691421734),(1092,5071218953390089339802384761356332),(1093,139100771188780),(1094,508966135212187695),(1095,3691421718),(1096,8254824484),(1097,1736788),(1099,869296443176157224),(1100,463903200232415267),(1101,10201342017),(1102,572019278774394921),(1103,9335137974922652229785),(1105,12482682921),(1106,31133418901765107285860358),(1108,9334921798841734996012),(1109,1787978535727161367),(1110,1139516821147558041),(1111,6899897518668447449112),(1113,623980117296747592536608284696),(1117,833265441161150488),(1119,68725986992187),(1121,69827377766485),(1122,1085473625686335641),(1128,106113677393948),(1129,37783064226396087712546822),(1130,58337607600937221424660524),(1131,7121289990347640782892),(1132,436899197338689565),(1133,53881774350341),(1134,334869920529725104909323113924153736101932),(1135,46732801286169),(1136,9187586551326631714912),(1137,1121502422368616476),(1138,450567),(1139,7121285486745731465244),(1140,5704687635),(1142,136902687375456),(1143,9187446928742395396192),(1144,869297544768987180),(1145,52230493741087),(1151,7121298996998213673056),(1153,864783491727204389),(1154,869299193835233324),(1157,61026586738735),(1158,8388976681),(1161,3579051196403710984198),(1162,46732801318937),(1163,548900),(1164,14499519186090680950788),(1165,18777556445963633917014614937903874052),(1166,343045504505714974100118876073640103092253),(1167,8744815141316982169778),(1168,990910129817165977),(1169,121510329843740),(1170,8892303531559777149024),(1171,1139513522411446420),(1172,3959857197),(1173,4612194961473526800390),(1174,69822948196383),(1182,1474612),(1186,50583642480660),(1190,959367338091946137),(1194,941321049180839977),(1196,136902151053414),(1197,16040419373),(1200,29017319088586640263872516),(1204,4685909893919564849181),(1207,905324141758062694),(1209,508960090381361169),(1210,12214247475),(1213,1139510222869700636),(1214,8389484636),(1219,1572928),(1221,79791760641907464358526992),(1224,3221561351),(1226,32439284260889),(1228,202684525636165649),(1230,1638472),(1231,563012082338209821),(1232,990909029164671124),(1235,1108016363505238055),(1237,1080956277935153192),(1239,7583735853),(1240,1139548157295591468),(1241,20272877093991946993734425472776847364),(1243,8892199941622528925856),(1244,2031736),(1246,172883715272948066476242123497633375895556),(1247,18777313044663246900716246604280135686),(1248,279807092532163871304199512068),(1249,16980115583),(1252,9187347846251118592044),(1257,508960088569225245),(1258,7859218298442515480729),(1261,563003834994483255),(1262,65289853454955023696666717),(1263,56630553681956),(1265,8523726907),(1266,46734143701000),(1267,508929300431577105),(1268,2039920),(1269,106114214731830),(1276,50583239565331),(1277,97926090784102505085403161),(1282,314470925601220898813535977478),(1283,102266795630628),(1287,7248633924),(1288,1135043461646319725),(1290,7583834157),(1291,508960089374457885),(1292,508963389318815791),(1295,60480052191273),(1298,46733204037657),(1299,828755249295925287),(1301,158471136067117589551607054342),(1304,8389492795),(1305,1139548160517480629),(1306,1139548160517644384),(1307,262470491963644302907209203716),(1308,103366241173525),(1309,864796144299327633),(1310,10133889074),(1311,3691421716),(1313,1139527816331092064),(1314,116558433640501),(1315,102266796236867),(1316,68727060471849),(1317,8523595835),(1318,117110270763161),(1320,65289927305008105422782566),(1321,869295895300177964),(1324,3557179433),(1325,132507056963628),(1327,136905708019893),(1329,101166882299943),(1330,116558434312221),(1331,3557179437),(1332,9334921797191528087596),(1333,29140413947945),(1334,563003286043754525),(1335,106115691405329),(1336,8389353557),(1338,21762362033678585266511876),(1339,136902150922336),(1341,64987621946024667106189460),(1343,68725651447828),(1344,139104999669869),(1345,1085473624947957913),(1347,131406605836410),(1349,139102986404027),(1350,972894630923624596),(1351,139103993077804),(1353,116010826244244),(1354,1139516820946329748),(1355,9335011874132884627609),(1357,7010591510958326489190),(1358,139104060186811),(1360,563012082740928553),(1361,563017029335228445),(1362,69827176439899),(1364,8523620443),(1365,262470491963644309505084358662),(1371,833265447134036008),(1373,486435493899575337),(1374,8892235973167320187033),(1375,1523770),(1378,106115422945461),(1379,833258850064269364),(1380,1376296),(1381,75869171848201439781527702),(1382,797230050293841964),(1384,1085468676608557100),(1385,1966192),(1388,436895897662758932),(1390,118761551708308),(1391,210474893881758721372087050244),(1392,563012079385419817),(1393,7121285486749557244006),(1395,3959873574),(1396,14228652184),(1397,58337607600932823378354320),(1398,6789226074075533738028),(1399,100616656707694),(1401,74355727132375418508853392),(1402,69826572509222),(1403,69827377766429),(1405,4611983285142604193798),(1406,869295345544364076),(1407,3800358079893808160804),(1408,6912770084),(1409,30240126828564),(1410,3914978003123850668616323414024245),(1411,1245208),(1412,1112493574183149722),(1414,8389361723),(1415,8523849773),(1416,463910897484898340),(1417,959366238378991769),(1418,1572889),(1419,1139511872942653484),(1420,3556974611),(1421,4169459615993749102629),(1425,1573016),(1427,163424709612943488351884935172),(1429,60755311598650549368701024),(1431,4685909880173521772569),(1433,3579082704007775592465),(1437,69825900961833),(1439,14765719765),(1441,14497259613),(1442,4686035980963088318470),(1443,1490998),(1445,136903492878432),(1447,14647012061241271173124),(1454,7047484995257253568648),(1455,120960574890080),(1456,65289853518014216452341897),(1457,8117504251668567629920),(1458,8389361715),(1459,139102986403898),(1460,8523595827),(1461,69822948237354),(1464,79791797634489647120973828),(1465,68727060471844),(1466,7449960516),(1468,8523849836),(1471,59379802611780),(1472,7248601124),(1473,3959857188),(1474,1139527817203515488),(1477,905324691983769753),(1479,1085478024068276377),(1480,1085497266058690656),(1481,58337681405923516726059052),(1482,120960776315028),(1485,1121514517668733024),(1487,163421989087109479419942584324),(1488,1139548159443738805),(1490,1139531116543770772),(1491,65289853441459620326613142),(1492,8389607537),(1493,1697253593662491852804),(1494,572019282331623497),(1495,436900846605951005),(1496,9224241334949502181530),(1497,46732801245209),(1498,8191327256760424734816),(1499,463901001410486308),(1500,8389492835),(1501,21103786568222931218228882210679816198),(1502,3691397127),(1503,68727060521005),(1505,2292184664664640061592714541776902),(1506,508960089106333704),(1507,32439150157865),(1508,8255275044),(1510,328785314464317460),(1513,32439284391977),(1514,59928551694344),(1515,16980598910),(1516,382851052867067929),(1517,12550823990),(1518,328785314934104084),(1519,3578997135614385790996),(1521,8892199942722308997216),(1522,50583239729172),(1523,16711868617),(1524,46733807878164),(1525,62129319551012),(1526,436895897998303252),(1527,436895897998499869),(1528,59379332751396),(1529,247715023881969684),(1530,59380540809289),(1531,4362313753),(1532,508960090381426720),(1533,3579051196402905620505),(1535,53330676416541),(1538,7121289990349184565292),(1540,66498779337617295385608200),(1541,1080961228623568941),(1542,7859159753297432559769),(1544,9999654962),(1546,7382818886),(1547,563003285104205849),(1550,414377898519330836),(1551,508960089106317320),(1552,30240126869524),(1553,8892321554207039815776),(1554,3691421732),(1555,67626139820052),(1556,382835108740366361),(1557,68726725288027),(1562,7969952814327645249689),(1563,116011094679700),(1564,1338775221149491351533018375421956),(1565,14499649798177328480292),(1567,100062470774825),(1568,29140279697416),(1569,19949305390692012468076548),(1570,1139516820744904852),(1571,21103786612795120378584834491535310854),(1572,68725986779165),(1573,53332018634781),(1574,9334921800491069677612),(1575,18777434771307309832073100795773583364),(1576,1139548160853188813),(1577,163424709428498568361369796612),(1578,59379802611785),(1579,37783433305400447299133446),(1581,1139543211641413676),(1582,8523849822),(1583,1139516820879220884),(1585,2271870063785038429046003443376148),(1586,68726389317673),(1587,106115557187628),(1588,118479416344720865287602182),(1591,8523849820),(1592,4611983285142268649478),(1593,18777536138788881991925838679640244230),(1594,508966138030923824),(1595,50583239729188),(1596,12130503657084019167540846190651318278),(1597,8389361709),(1603,3691421741),(1604,2150158272886884602024854072377348),(1605,314474552489315160151927422982),(1606,12913288358481417732126),(1607,4362444841),(1608,30240126902313),(1609,5030515483387007369400132094394520),(1610,30830560226042144052461584),(1612,279807395243324200018656829446),(1613,1139511323186765868),(1615,9076793500193768792262),(1619,139102986444987),(1620,14832099453),(1621,46734814511125),(1622,3691323427),(1624,58337681401414966141394985),(1625,3691421737),(1626,2576145822525718156970339017555974),(1627,62129319551017),(1628,31132275073019899883421700),(1630,139103052759068),(1631,382838407610933277),(1632,459406197741830160),(1633,959369537115070508),(1634,56628540252201),(1635,62127776047145),(1637,277330608654923735874344075280),(1638,96768365756455),(1639,792726452277010485),(1640,88859811125193400740282402),(1642,100616656707686),(1643,1783487582161289282),(1644,382836208453361689),(1645,262470491963644313353844834310),(1646,30829600855720030204313616),(1647,1085497266528395308),(1648,117110136283164),(1650,563012082338537492),(1651,4169401049959085973529),(1653,297273313225777158),(1655,8389533788),(1656,68727060832341),(1658,1245249),(1659,277332120402588647808542720049),(1660,508966138030661649),(1662,999920077515260000),(1664,119990389093234577544355846),(1665,131945757745184),(1666,7121285486749086908460),(1667,508953492036362276),(1669,314456719431451236076594831366),(1670,103366442524693),(1671,138001327235220),(1672,132504104607788),(1673,6936804533558204604484),(1675,65964764895877614119922045618673991684),(1676,68726725247035),(1677,8892330561403274535008),(1678,68726389317668),(1679,328789163828871193),(1680,436871705521192977),(1681,2576128492272046993798200480104454),(1683,46734143422484),(1684,56629546901545),(1686,68727060791332),(1687,106114550341728),(1688,95668787273831),(1690,131399223705648),(1692,414377899526119462),(1693,869297544702107692),(1696,8892199939423304155180),(1697,1783494180170465346),(1698,973048679308403792887886921734),(1699,436895898602283033),(1700,7121298999747328417888),(1701,121504357154844),(1703,869298094457823328),(1704,18611139252880031170941630281695674372),(1705,46732801286149),(1708,1677885447),(1709,14966317181),(1710,609123930057148783290159931400),(1711,999917878290677856),(1712,14228119617),(1714,106115490046133),(1715,139101174423733),(1716,69826572542000),(1717,53332421550100),(1718,7584178212),(1719,572024230469492830),(1720,18611342116594985533689393480256978960),(1722,9298028309594669809718),(1723,88859811120687052333850632),(1725,21103969166863673719611631572235714566),(1726,69826572148783),(1727,1139540462862295084),(1729,69825498406943),(1730,8187830322),(1734,563017031214702669),(1737,427859558866821140),(1738,2576145827059448221431432212586502),(1739,3984879566026193477638),(1741,314473646127126974687982665758),(1742,4362461225),(1745,5704802324),(1746,12913153249393420517396),(1747,2089328371306843388441473558192134),(1748,115706971999730732094931335204995917201412),(1749,26391030734853),(1750,62126769381408),(1752,37782510860106522004201478),(1753,7583834153),(1754,8892199941622461702240),(1757,74960485212607560323104916),(1758,869298094457921684),(1759,9335011874132683202584),(1760,2147688455),(1761,100063745957947),(1762,328785315336847385),(1763,9334921795542260023320),(1764,1139511323186634796),(1765,26391030841349),(1766,6510092317),(1767,508960090381066257),(1768,572010482681241625),(1769,7248093219),(1770,62129789313065),(1772,9334867688017851908120),(1773,130856312946727),(1774,12214222855),(1775,46732935602205),(1776,6174711875),(1778,130855172096039),(1779,1139527816666587289),(1780,1472735358306844738),(1781,8523751531),(1782,436879402505281544),(1785,8892321552557503938656),(1786,38387305919409498479984711),(1787,990909026278735968),(1790,106115288703030),(1791,56628808704041),(1792,5369307143),(1793,46731995807749),(1795,277330608654923735874344075313),(1796,66498890031610684910018708),(1797,9076798001593969721415),(1798,184665178854596613),(1799,2150158272886626212480041504374800),(1800,8389533764),(1801,8117540287063797629128),(1802,8892402629993032056876),(1803,382846104058011673),(1804,9335110964320407036000),(1805,4169401060404647665689),(1806,8892235966570250313772),(1808,97309530832932),(1809,6510092319),(1810,1135009372893569078),(1812,990910679572963476),(1814,17614238548354468232217242232575541252),(1815,279800141245684654474579353606),(1816,12080078893),(1817,120960574849172),(1819,8892199937772627370028),(1821,8892199937772157141036),(1822,4169459609948582846505),(1824,2576145827663652890332513010057222),(1825,59380540547113),(1826,122609975935072),(1829,959367337219399720),(1830,100615582285864),(1831,61026586763311),(1832,120960709206169),(1835,837768490630062117),(1837,2150158272886626316082624747159558),(1840,508960090515644448),(1841,139104395681836),(1843,102816484261909),(1844,69826572509254),(1846,4685981960860659884105),(1847,626473226818993890659621290028),(1848,15905136675),(1849,29140279697446),(1850,954868686333870134),(1851,68726725247044),(1852,7248191524),(1858,53330676359185),(1861,572025878663110689),(1864,563003283292266521),(1865,8389402715),(1867,982944339723124794798035222532),(1871,103366240133141),(1876,4990007617582793109291697770479654),(1877,16624574878776449472577556),(1885,62129654865929),(1886,46857153055948558150017808277369405452),(1890,59378191736873),(1892,4563836964),(1893,328789163828887577),(1894,8523849841),(1896,56631425900591),(1899,68725651185700),(1900,68726724927524),(1901,68723033874468),(1902,8389042221),(1903,968391031162069145),(1905,572010485097168925),(1907,884803),(1908,59379332710420),(1910,1024107),(1911,29139809804307),(1915,16845856892),(1917,954846687443263509),(1935,12483272812),(1938,32439150026777),(1941,59380540547117),(1942,62129319616557),(1946,8117526774615245389972),(1949,436900845800628241),(1950,436899746289295377),(1951,12148170810),(1952,103366442524730),(1954,7121294491745090641972),(1956,130299712094288),(1958,16712130686),(1959,53880969142277),(1960,534854781291855228594036088977),(1965,12148170806),(1968,139104126631980),(1970,463901001746030614),(1971,572013783833567273),(1973,74356059205296692592320662),(1974,12064494896574430781444),(1975,59380540481577),(1982,136902688030774),(1986,103366240927802),(1988,8117526766917590098068),(1990,59379332751380),(1991,563017030879158357),(1995,4685981961410013003867),(1996,21103786620226387650127486045204455430),(1998,50583239335955),(1999,46731995848709),(2000,414377900465627161),(2001,59377184964628),(2003,14647012061240264728582),(2005,436889300727308305),(2006,139104999809212),(2008,68727060594724),(2009,851283138406875164),(2014,60453005978409947709644825),(2015,563012081532870661),(2016,68726725288021),(2018,30239120105491),(2020,8117414157133011845148),(2021,136903627645081),(2023,1139531664621174828),(2024,139100905971740),(2026,106115422920873),(2027,29139809910792),(2029,9076798001594171441305),(2031,68725651447881),(2032,68725986992201),(2036,846777347407552660),(2038,117108257234972),(2043,59377185005588),(2044,7859182273494592667801),(2049,68727664713805),(2050,609133602644441523650286567576),(2056,139103053717600),(2059,139103053717532),(2060,1139548158973935712),(2065,16845856894),(2074,16577388646),(2076,3959857193),(2079,102258138390553),(2083,57430765657765662059315344),(2084,121510330073116),(2086,995357646566006816),(2095,7583834159),(2097,968380035307593881),(2103,968378385771700377),(2106,76471310360148176395403288),(2107,92366560567303),(2108,3556933651),(2110,4563836969),(2115,83418980732527781374738439),(2120,139104396091436),(2124,13423386765),(2126,14564368537),(2130,119988322751637602145714180)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2292840 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3bb451b80b120f1 0x31c410782230b2a 0x1d456444e98732 0x1f5455b834280eb) (w 0x1416191876e89e3 0x5722d4c2290ded 0x2caa0aed0110a96 0xafc19f83f50346)) (q (w 0x1ca472284670dee 0x169c2448aa287eb 0x119c1f686f68913 0xfb672287292046) (w 0xafc19f8a3b098d 0xb7423386f70b82 0x2f5c3948e450a7e 0xe4c3f8433f80b2))) (q (q (w 0x3b9c04c80ba898f 0x16e205dc93d0d12 0x168c6a1462986fa 0x39e43b9876d0d3e) (w 0x30922d1c8e91dce 0x1a544af89a919b6 0x23a47768a710b46 0x13c20545a38132)) (q (w 0x102e17d84ad00ca 0xee43ce85b50da1 0x18a42d1893c8b6b 0x24fc33d8b908c9b) (w 0xbec7ef85a30ee6 0x19342d38cef15a6 0x29fc1d98d0c8b47 0x221c4ab88d312e2)))) (q (q (q (w 0xdf41d48ad31c3a 0x19342d38fdf0b46 0x289c57345a3849e 0x2e42200c9810802) (w 0x197617d864d94b6 0x224c0f185a31401 0x168e44981b1160e 0x1dca05dc6290175)) (q (w 0x1a240f180bb0b4e 0x234c55f40bb9126 0xfb4362c957110e 0x78c127840b05a2) (w 0x18845c842d195a6 0x7a468d440b89ce 0x18942c48fde83d3 0x391429f84ad05a2))) (q (q (w 0x169c7ef86c485a3 0x102c0f483ed05a2 0x93c05d8ad305f6 0x78c29f8e451126) (w 0x352c31240bb8b46 0x6b43e442d1895a 0x20e42ad905f0806 0x365c40a867d0d16)) (q (w 0x6b645389bb086e 0x1541aa83ed0801 0x252c1be81ad13a2 0x391429f82d10aa2) (w 0x78c4b389bb114e 0x1b441038754835b 0x44c0f486cf053e 0x39140d68ad30cba))))) (q (q (q (q (w 0x168c44980bb0a7e 0x2ee5748075130e 0xa7a089c1191655 0xe4c1ab87f104da) (w 0x266c26141ad89ce 0x139c26342d1910e 0x3cac5f8829f05a2 0x2b4c34b893d043e)) (q (w 0xd644b84357942a 0xc2c14684018faa 0x61c4ab88871336 0x2b4c1ab837d035a) (w 0x1d40f1824f142a 0xb420d6c013130e 0xa3649e81870f62 0x266c0b2892b0801))) (q (q (w 0x78c3d88957110e 0x1d40d6828d06fa 0x255a146c987030e 0xbd432942d188fa) (w 0x7a41f682d10816 0x261c0c3828d15a6 0x6b40f1853f1c8a 0x2ec449801300ea)) (q (w 0x28da05dc9870d9a 0x254c2a84187846e 0x6b60718a3f10e6 0x1faa122c245067d) (w 0x1d541be8449182a 0xd541f686d107ea 0x1bdc15f86b3048a 0x39145eb84670e52)))) (q (q (q (w 0x14fc16e8cbd035a 0x6c4583884b0e52 0x16456989871126 0x2c1c0f180750176) (w 0x1d44c388930362 0x261c02c81ee835b 0x20ea05dc0bb035a 0x5760bc822902ba)) (q (w 0x137a0a6c14d0175 0x24920bcc9a9112a 0x114c0bc41ad8a96 0x53649e80bb029a) (w 0x261c4dd88a719d5 0x2ea0a6c14d1296 0x304429141798622 0x33bc21887070b12))) (q (q (w 0x266a0d8ce111752 0x1c00784230f76 0x18b43f084e9084a 0xf3c66a8b4683df) (w 0x7be127845103de 0x524114c87309d1 0x2dc0d681ef021e 0x1d412781b115a6)) (q (w 0x24f400980bb0a96 0xcdc5838179029a 0x26bc49e40b7930e 0x40641e88fd1021f) (w 0x52602c8ad317ae 0x1aa435083bb02b9 0x53667a8bd7146a 0x152c49e80f11c11)))))) (q (q (q (q (q (w 0x16456989af2022 0x2dc0a4814d19ea 0x1d603a89870176 0x2de03a83851371) (w 0x10dc4608be71191 0x82c46386891d8a 0x2dc45888cf119a 0xdb43e640b7927a)) (q (w 0x2de2b980b68177 0x408c0b8888902b5 0x289465989068293 0xd140a48abf127a) (w 0x1d4468838f0236 0x5c4400414d816e 0x5362b9814c82bb 0x273a0bccfbd11ed))) (q (q (w 0x5e4471890f1c2e 0x257447189f482f3 0x5e44718f7c8363 0x5340d889b9127a) (w 0x259205bc075016e 0x53405b816d015e 0x21a205bc075071e 0x18ac2f787d90302)) (q (w 0xe142a481490c4a 0x23441c784d71246 0x11bc0a1414980ea 0x1394393862b02fe) (w 0x1d4468854b1fda 0x188c20f41439246 0x5240a1838b02b6 0x1d4468838f09ae)))) (q (q (q (w 0x1acc26786ea8287 0x282c50886d719fa 0xb0c3ec8d110bde 0x19b41f088e10836) (w 0xe3c05b89230286 0x321c05bc07511a2 0x2fc44e34143927a 0x1ce42a9868d042a)) (q (w 0x3d345648b9b15a6 0x26e4449808706f6 0x50e05b80750286 0x1f0c3dc8abb0095) (w 0xa54049801500c2 0x87c62088912006 0x82a00ac2d50d2e 0x2c1a030c08707de))) (q (q (w 0xd44ae4093834e 0xbc44584035918e 0x1840498035002a 0x5649e8143016e) (w 0x24f400a8915016d 0x2d1a00ac9b91126 0x5401ac3c1015e 0x26e45a580750286)) (q (w 0x18684c8f88802b 0x3f2403085470af5 0x2192030c3c119c2 0x242455f8e452046) (w 0x241c4d585a71a32 0x3d3404380750112 0x86434480328127 0x257447789ec8067))))) (q (q (q (q (w 0x23bc4fe40338066 0x24f4043803312c6 0x23dc47789088067 0xce03a80930066) (w 0x233c03a8fcb1401 0x24c70b84c08127 0x5401989f71222 0x1d47a68a5f127a)) (q (w 0x106c0eb82b8802b 0xc8c2708d2f10c6 0x106a019c3bf02e2 0x544dc40939a5e) (w 0x183c0478624802b 0x2d2c00a408f9c8a 0x2b2c08840159372 0x170c3ec85ef0216))) (q (q (w 0x23e299808e816f 0x4620a1c3bf015d 0x2e9c041805108b2 0x57a028c1eb0a96) (w 0x408c192828310c2 0x19b448e83d31816 0xdb41f0841d0832 0x3444569408383d6)) (q (w 0x5261bc8b068233 0x13b40f48e4504d1 0x5e64518936829b 0x1bbc3ec84cf058d) (w 0x7ac2a58cb10836 0x5c463387c50716 0x1ccc3448a3102f2 0x5341244181868a)))) (q (q (q (w 0x308a0a6c1eb07ca 0x22456441a78b76 0x7ac1bc88d68363 0x6c458381d7877e) (w 0x12fc3ca41b180ea 0x1d40b88edd0d2e 0x7be51888b883d3 0x1d434b817103d2)) (q (w 0x16244aa8b6283d3 0x1bf2105c2151a5a 0x139c36982550d5a 0x82c4a482770726) (w 0x32cc44986a5127e 0x1114105c69700ea 0x234410a8697097e 0x3efc039424580ea))) (q (q (w 0x164461d826103fa 0x1ce10a86971a5a 0x1cc465827707c5 0xf0420d82c3176e) (w 0x231c65986a5116a 0x22f446882150d2e 0x32cc03088b480e7 0x7a412280731246)) (q (w 0x1860d8807511a2 0x1ce44985a70a31 0x5361f286d30299 0x11740a680511291) (w 0xd1403985010a96 0x7bc03a82491dba 0x6c434b807502e2 0xe4c369405180c2))))))) (q (q (q (q (q (q (w 0x1074696899d15a6 0x224c1bc85a70d4a 0x7ac10a86970416 0xde449e407380ea) (w 0x321c5698277109a 0x1d4039850108ba 0x6c40308051160e 0x2d1a028c0131592)) (q (w 0x40e449a406186da 0x1ce0b883e1129e 0x10720d8cd1111fd 0x7ac2f787d900c2) (w 0x34441fb84b680c3 0x1c6433c82fd05de 0x2d1c1b681110b86 0x1860f580610dae))) (q (q (w 0x6c649a81b11291 0x1d40eb807300c1 0x1ce1c7841a80c3 0x18458341d791a2) (w 0x7ac05b406180a2 0x22c433683e106da 0x34c409a40b791ee 0x1d403080b683d3)) (q (w 0x39e449a406180a2 0x12244ab40b787c2 0x7be2a585551126 0x7bc0a68ba912c5) (w 0xf8471280b7097e 0x1a5c028807502e2 0x24d205bc061042a 0xce449b414d897e)))) (q (q (q (w 0x22cc47384190782 0x7ac0288ae1029a 0x82e05b806100ea 0x250a122c2151db5) (w 0xdfc18482f7021a 0x106420e83c11292 0x82c122814d06da 0x18403a81eb00a2)) (q (w 0xea4449410d816e 0x5365a380830622 0x21342f786f50eed 0x7bc1bc838906fe) (w 0x2b4a0f7c93512c6 0xc847b5810b06fe 0x7bc336836d0106 0x2dc086814d048a))) (q (q (w 0x2b2403a806100a2 0x25e2028c013160e 0x35c29440619c8a 0x1a2478f40838b4e) (w 0x42e03a8171016f 0x1b5a086ce251751 0xb0c3ec85ef1a6a 0x1820a6c07503ae)) (q (w 0x115404941ef8066 0x1acc3748a1f0586 0xefc51881ef0dae 0x432049c6890302) (w 0x224c04989350066 0x2924085814d0106 0x1a2400a805100ea 0xcc0a187088067))))) (q (q (q (q (w 0x370c621403380ea 0x26545e9807f1b56 0x239403083170e8e 0x9dc276883280c3) (w 0x36ac4da8c428127 0xc5c4ca8bd300fe 0x184472809312fe 0xf943ec817107fa)) (q (w 0x18612481ed0122 0x2d1a03fc4cb19f9 0xe2a030c07500c2 0x24e20e841b077e) (w 0x208c6f08e710b09 0x2b4c2d380d704ee 0x24f41df8b3f1126 0x18540d481d71966))) (q (q (w 0x24c69782a30c2e 0x1ccc08d85ef0fb2 0x287c4b1410b968e 0x43635986cf08aa) (w 0x43469781190125 0x1d4030810b0dae 0xcd2030c11b0e66 0x1f640eb821901aa)) (q (w 0xcc03083e10bde 0x24f403a801500a2 0x14401980610286 0x2afa049c075002a) (w 0x408c451410b9706 0x1840888143127a 0x54019809300ea 0x14ec5da401580a2)))) (q (q (q (w 0x186276807e8067 0x1a0200ac0151591 0x25b443b894f0316 0x28c416a817107c2) (w 0x1cfc5d4407f8d2e 0x3754359807f0db2 0x85434b8b810866 0x3dbc04b89fc80ff)) (q (w 0x24e722807f0d2e 0x13b414f86d31065 0x7b40498f6f15a6 0x1fc34b83e50492) (w 0x24e0498074821b 0x1fe03a807f15a5 0x1b5c03f8f6f053d 0x1d408686970126))) (q (q (w 0x4c5648051002a 0x232453b89fe802b 0x273a028ce4500ea 0x152c2ab89f50aea) (w 0x92a03fc1131ea2 0x24e240893d0912 0x24f421b8859071d 0x5b44f687bd138e)) (q (w 0x27fc33883830b5e 0x1447228015021b 0x271a028c0750492 0xe0c2d789ed0126) (w 0x39144ff89e90ce2 0x14400a85ef107a 0x185c39e405180ea 0x24e2f78383051e)))))) (q (q (q (q (q (w 0x319c15a815f073d 0x14404989b88227 0x106a028c075002a 0x2302049c8d1075e) (w 0x24f41c388c70902 0xe0c4f4838f0496 0x1fc46441198b5e 0x224c551816c80ff)) (q (w 0x19c408c807f127a 0x7b41f2883d0a7a 0x1d1c1c182490f7a 0x271a03fc171157e) (w 0x92c49e89ed10a6 0x14f42d78671071e 0x9243de83e5107a 0x43208cc07f0706))) (q (q (w 0x1fc12483830a7a 0x1fc55189ec80ff 0xe0c29e86710232 0x1fe0b88abf0e8e) (w 0x4364f685a70ee1 0x2564323841d11a2 0x1b5c37b873f0cf2 0x19c47a6808700fe)) (q (w 0xe0c29e89e90d12 0x107433c864680ff 0x45408883730dae 0x21c1c1807f07c2) (w 0x1d400a80511372 0x105c0ec84cc80a3 0x3cac49e407f8832 0x2b4a08cc097010f)))) (q (q (q (w 0x3914425414d816e 0x60676e893c82bf 0x5c40a6418b86ee 0xf9441e806100ea) (w 0x1d412481ed002a 0x62c20e406182be 0x1a420a6c8d103ae 0x20f42f786d70d66)) (q (w 0x53416182f90317 0x1c542d48112829b 0xad40ad83a103b2 0x604089d02318ce) (w 0x3f540a687330702 0x5340c0846a829b 0xb0c0c5414d9faa 0x18400a8075083a))) (q (q (w 0x1d40a680b68303 0x2de0308051002a 0x25c043c697010d 0x24c7ea83810226) (w 0x11aa049c733060a 0x25c7ea8093010e 0x232481f8942810f 0x75c03a838106ee)) (q (w 0x22d2049c075060a 0x2f92089c45b1bbe 0x65c49f88930b4e 0x14ec02b8113207e) (w 0x1acc60a84490a4e 0x1cac37b86d70e2e 0x25c04987291c8a 0x75c043838106ee))))) (q (q (q (q (w 0x46202bc075060a 0x18402b869706ee 0x14400a80b715a6 0x146c086405780ea) (w 0x25e44ed874709e6 0x18b431f843112be 0x185c30c86fd0cf6 0x23440bd86d71c8a)) (q (w 0x15c382841d0d9e 0x2b4c1828097010e 0x14400a8075016e 0x604569405180c2) (w 0x4542e182f9060a 0x5403a805106d6 0xbe40eb40158026 0x15e39486b480a3))) (q (q (w 0xc9a030c09715a5 0x14fc6af8087951e 0x57c42582850e52 0x545eb841102e2) (w 0x24f2049c07506f2 0xf1c18b8ac914d6 0x5c41bc8093157e 0x10bc802409380ea)) (q (w 0x10b442587291c8a 0x24e03a83e50126 0x2de54e8fad0d5d 0x212a086c6730d5d) (w 0x2f5c049811380ae 0x3eb40864093802a 0xf84089410d8ef6 0x24c03a801517ae)))) (q (q (q (w 0x16c42e080868127 0x5c4394836b06ee 0x44e5eb884b00ae 0x24f207cc0f91f91) (w 0x2a407c8abf1e4a 0x924208811319fa 0x212c722805702e2 0xddc5eb86c72032)) (q (w 0x1d40498381160e 0x26bc4a140a9802a 0x44e79686d481f3 0x2b4a08ac10d08cd) (w 0x2a208cc05901f2 0x24c5698377021e 0x24e00a805900ea 0x2f5c02c81150e5d))) (q (q (w 0x24c20f82fd07c2 0x1d400a824903da 0x1b5c30a877c8153 0x1fe5eb841900fe) (w 0xbf408ac4950d5d 0x7b4519841f1f5a 0x1d403f82490152 0x24c00a805917ae)) (q (w 0x2afc71886c68153 0x1d405483b10786 0x11541d640a9802a 0x1ef4124807e829b) (w 0x357c089832680ff 0x1ca4722853f08ce 0x2b4c5eb80f9050a 0x7ac534808100b2)))))))) (q (q (q (q (q (q (q (w 0x2c1c456807f0786 0x3e4406807e81f3 0x1d400a80930152 0x365c019893e81f3) (w 0x26bc49d886f1126 0xf0c12481191c8a 0x1fc363868d0516 0xa92019c05915a6)) (q (w 0x1bdc21985bd1e5a 0x20f417985ef0dae 0xff40198057083a 0x1b1c02c8ad317ae) (w 0x1bc42e1403380fe 0xcc05440578222 0xce03a80150126 0x1fc1e181190d8d))) (q (q (w 0x24c0548057011e 0x3e408d901117ae 0xce03a80150066 0x53402bcf2d1279) (w 0x1b1c0198d2f081a 0x2a4569807f0786 0x545eb80590126 0x3a14083401580ea)) (q (w 0x5424189868067 0xab409b8dac80eb 0x350c41c87b91316 0x3e3c61589730dd2) (w 0x102483b8de112fa 0xb7c2cc802f0d12 0x1fe24c8ac8805f 0x141415987d5160d)))) (q (q (q (w 0x21dc1a4408f8e42 0x3a146654093917e 0x7043088fdf1d26 0x37844be8093011e) (w 0x224c2cc890d0812 0x37fc1718ae68127 0x9dc04780a99302 0x24c6478dcd12ce)) (q (w 0x3734047409395a6 0x23dc34388d311f2 0x24c47e88671222 0x1d44c3889300fe) (w 0x21dc16b4075802a 0x10dc1288d3880ff 0x10f42d9409398ee 0x24c37d8b7f1ba6))) (q (q (w 0x1b7c30184070586 0x4bc0e089bb114e 0x24e267859b0a22 0x23a07cc59918f5) (w 0x10dc03f800d093e 0x378445f890d043a 0x16e2047c02f0b32 0x323c083c3671b9a)) (q (w 0x54006808f01d6 0x2b2403a89871126 0x16547ef8cca80eb 0x23e4be809103b6) (w 0xecc282808d03e5 0x1fc046d0230646 0x378420480f9011e 0x6a42cc8611117e))))) (q (q (q (q (w 0x1dcc18086fa80ff 0x22e473a82c1011a 0x22fc30884cf00fe 0x3e4006802f15a6) (w 0x6a444980150b32 0x340a03fc98700ea 0x24c30841138352 0x6a404681db0b36)) (q (w 0x44c13b80a904ee 0x224c4b3808901d6 0x544c3807f07fe 0x16d203fc0750352) (w 0x4b43d3408983b6 0x12d40478af303e6 0x1024190866d06ce 0x6a42cc86111bc2))) (q (q (w 0x3e4082802f160e 0x120c00a402f9126 0xffc08380ea811b 0x6a400a802f011a) (w 0x2b2403f898700ea 0x20b42d087da805f 0xc545b280210846 0x296419a8ec91d26)) (q (w 0x86476c86830d2a 0x54280893d00eb 0x25b4019407f805e 0x4fc2dc408d90ee) (w 0x14842a790991f92 0x1c840788c370af6 0x236586808c811f 0x54486808f0b12)))) (q (q (q (w 0x24c2d0808c8127 0xbc00a890d1986 0x4c583807f130e 0x3404518402f9592) (w 0x9cc665407f8e3e 0x2fec041840901e6 0x6ec308897d01ae 0x14c473b408d8b42)) (q (w 0x24e615861112fa 0x3712017cb15005d 0x173a054c0471aba 0x166c60e40898112) (w 0x177c5d740eb81c6 0x974166823f18a6 0x1ff43db804b04c2 0x374c00887a5146e))) (q (q (w 0x35b463b8dcf1702 0x14440978537087a 0x5a45d740118b36 0x187a025c59b035e) (w 0x18c02587af059a 0x4bc6cb8b7f087a 0x1f0c2cd8dcf0a22 0x18f427a8cd68097)) (q (w 0x1e943d487b70096 0xf444d8404b8412 0x41e5eb8db3020b 0xba089cbd70209) (w 0x24f41f58987020e 0x19ec63a80e6820f 0x82413d411985be 0x38f460f8b75007e)))))) (q (q (q (q (q (w 0x39c21b8c7718aa 0xf3408c877f0b12 0xa1c569898720ee 0x540178bd7020e) (w 0x197a01fc98719ea 0x52083cbd707a2 0x228c49e411993a6 0x261c08381191116)) (q (w 0x41e017803f1126 0x405c670808f1b75 0x41c6e683cd02da 0xbc00a803f1126) (w 0xbe4c38c8f130e 0xfe76288111fed 0x9cc6b580f71ae1 0x10f42cd8bfb0376))) (q (q (w 0x23e10a80d717d2 0x1c7a017c02f1591 0x1fc5c141079a02 0x15a44c4407f8e8e) (w 0x4b663986ee8233 0x224a09fc76918ad 0x4dc201415f9f82 0x30ac3478eed1072)) (q (w 0x22209bc2cf0d12 0x5a61dc8fed1c52 0x135434481370ddd 0xcbc3eb80e90012) (w 0x1c1c3a18d430cb6 0x16842c684230446 0x38445b9876d0b3a 0x4de3448cf119de)))) (q (q (q (w 0x33ba0b6c6291279 0x4de09b816d0b42 0xb6445c8165116d 0x140445e8ce1115e) (w 0xbc09b8b0682cb 0x381a09bc987002a 0x7045ff86111d26 0x14120bdc5991bc2)) (q (w 0x1c8445c82a100ca 0x22fc7f0817b0c52 0x1a0c34a8ad305f6 0x224c241815f0cf6) (w 0x3b9c04c8cea82bf 0x277429c886b068a 0x24f45dc863f0862 0x2c1c36586290ee6))) (q (q (w 0x388c5de879882f7 0x1945ed85b48303 0x253a0c5c3b90542 0x60417d818b03c6) (w 0x19ec5698b0d16ca 0x361409f41979e7a 0x6be3b4830f177a 0x2dc4074863d0669)) (q (w 0x1f5c01680010012 0x638f813f0f72 0x1eec1b8803703b9 0x108c214895308c2) (w 0x42128007001e 0x93c49e8197035e 0x5ec2808ad305f6 0x62a003cdcd0c52))))) (q (q (q (q (w 0x2d9479e88b90302 0x373433d813f1b62 0x22d2004c85f117a 0x1c004800f82ca) (w 0x2b4c17d817b1b9a 0x1d0c32d863e800f 0x88c2ce858d0e06 0x2676c87730eda)) (q (w 0x140400486cb02d9 0x22d4365816481d3 0x26280800901d2 0x3a65b28bbd19d5) (w 0x5a4135817504c9 0x3ecc2a780550542 0xbec074899b12da 0x24f45b28b0d1fda))) (q (q (w 0x596004867b0c52 0x253c4b8837102f9 0xbec58681650316 0x41a0b2c0090cf6) (w 0xc3c6128bbd1b0a 0xcd418a9086820f 0x25ba0b4c32d07ce 0x340404c88870fc2)) (q (w 0x1c7c3eb81690c72 0x254c1b88b8a82d3 0x1da408381691336 0xbec314893d02ca) (w 0x1c6e680090a02 0x3a40c5410795a6 0x34043a387691172 0x22f433d83e70e3e)))) (q (q (q (w 0x3734280800f10be 0xbec0038009020e 0x222003c15f15a6 0x4dc00340098fa6) (w 0x4c4c3802f002a 0x1a4a003c987066e 0x1a7c3d08cd70f6a 0xe5c27a8c1f041e)) (q (w 0x2dfa007c4371226 0x335c2cb8089887a 0xcb4107869f146e 0x2c02074c81f11d2) (w 0x26fa083c43f0446 0x335c34d413781ba 0x10c2268cc1103a 0x135427a8c1f08be))) (q (q (w 0x1624308415f886e 0x5d606a858e82cb 0x13d45bf85970169 0x3fb400440b5886e) (w 0xc9c44180ee8013 0x6d43148fed0012 0x2f5c80b877f0d42 0x1af4290400987a2)) (q (w 0x11e2077cba51342 0x18b4219800912de 0x1a8407784310c7e 0x6d47f6877f0cf6) (w 0x54314800d202e 0xbc67a83d117ae 0x18fa003c987000e 0x373400340098bd2))))))) (q (q (q (q (q (q (w 0x261a003c987002a 0x13fa0bdc007142a 0x5dc606417d8faa 0x27542a7851d1eb6) (w 0x2e0c2fc89808303 0xe744b3837119aa 0x87c76e88a7114a 0x62e241893d0a02)) (q (w 0x5f404a845103fd 0x2a4c1ac82d1012b 0x1f541be80f91126 0x5ec56989870316) (w 0xd140178015000e 0x5dc79f8c0c82fb 0x27542a781471462 0x1a5c1a2817d00aa))) (q (q (w 0x1f541be80f91126 0x5400389870316 0x2544ce4147805e 0xdf407c88931526) (w 0x2b4c4c3818b0faa 0xbc00a800702f6 0x224c54981470302 0x62c1be87d501f2)) (q (w 0xbc00a8007130e 0x544c3889b0026 0x1a7421580ee812b 0x3fb45eb87790d46) (w 0x25400a800d202e 0x3e62a78b94801b 0x1c006810f15a5 0x261c04a802f12f6)))) (q (q (q (w 0x77c09340079646 0xbe53a8da8801b 0x11d204acb5d0499 0x80a087c47b0a86) (w 0x37340034127846e 0x312c1f34007802a 0x1e0038986828f 0x1342f1809d0c11)) (q (w 0x1b2a04ec7b7108a 0x25420e41778d2e 0x19943af417b860a 0xd841c0828b0832) (w 0x6061e084f082fb 0x2b4c1fe8f2d127a 0xe0402a836102f6 0x1a0bdc24f0102))) (q (q (w 0x15c569418b971e 0x20f453140578316 0x1bdc35985f50c9e 0x1c1c0862d0db2) (w 0x12e408a41978e52 0x2f5c5198ba1035f 0x112c3cf41c1800e 0x206c3e48baf0bbe)) (q (w 0x4bc21e8dcf0f4a 0x26ec4b38b7f1432 0x5dc1068221114e 0x1a34316859b1702) (w 0x70422b80811126 0x5ec0c58ad300ae 0x201a0bdc015000e 0x15e02b817b0856))))) (q (q (q (q (w 0x107436982f703d1 0x2f5c5408b8082f7 0x62e003821f0516 0x31944a541d9927a) (w 0x7660ec858311ea 0x7641f0836d02f5 0x5ee003805706c2 0x2b4a0ecc28b0831)) (q (w 0x3dbc47a417b82f6 0x5ec0edc68d1e5a 0x7a4368417b80ae 0xdb41f0885b0612) (w 0x1dd45eb83d283bb 0x23140ee86cf03e2 0x15c56441e98cda 0x7be61f893c83db))) (q (q (w 0xf9a0f9c6cf03b9 0x2f5c3ba81f31142 0x7c41e941ff88ae 0x80e33681dd118a) (w 0x7fc10188a1028d 0x7fe10a845701d6 0x7bc0ff81e91291 0x1c02b817b03da)) (q (w 0x15e02b81db002a 0x5ee1f284a90491 0x2f5c519867b1701 0x7a627d8ea883b7) (w 0x7be7b786970025 0x17da0ffcc6512cd 0x22e36b808b0cfe 0x7b410a81db03dd)))) (q (q (q (w 0x2d1a02bc057000e 0x5c42af41db9b7a 0x7be0f9877483db 0x82e0038c8713d5) (w 0x321c10581ef11ed 0x82e0038ad317ae 0x2f94067806b13bd 0x166c21b881517ea)) (q (w 0x33e105893c80d7 0x4c20f7cbd703dd 0x4c60038f6f0306 0x7bc4f98edf13f9) (w 0x540c580eb0262 0x93c0038057040e 0x31440594131842a 0x3dbc13b89410cf6))) (q (q (w 0x25240f7893500da 0x33c1278131127e 0x2f5c0038057002a 0x9240cb894280db) (w 0x1bbc1618271009e 0x135465b88f5112e 0x1b43468f2d127e 0x15c003801517ae)) (q (w 0x253c41b8966809f 0x2043c183af190e 0x321c0bb896680db 0x24da036c08100da) (w 0x5dc41b8783075e 0x2442036c06d1296 0x2b4c03688f51dba 0x80c1d788c480db)))))) (q (q (q (q (q (w 0x2f1c4b38981141a 0x9144e88b0115fe 0x2ce0368215049e 0x8540598d1d1295) (w 0xd840f6406d80da 0x5dc1618937112e 0x252c63a8bbf196e 0x1b43468f2d127e)) (q (w 0x15c0038015009e 0x105c5418418809f 0xde40e0806d82f6 0x2ce02780070786) (w 0x17c461a84b30ba9 0x1ca429c89211fb6 0x33e0038379002a 0x2144098c1770025))) (q (q (w 0x1c059804f002a 0x6061fe818082f7 0x15c4e88177000e 0x60e00a80b3009e) (w 0x5dc4fb80cf1401 0x1a340c18bf50302 0x81c00a817b15a6 0x2cc003804f00ae)) (q (w 0x85468e89d0819f 0x1b64837808a82f7 0x19b41f081dd03e6 0x1ca429c81e88117) (w 0x1ac18b8a011126 0x260404581ff0466 0x26ec50688510a8a 0x5ec65b8d1d114e)))) (q (q (q (w 0x2cc067824f042a 0x1c00a8057009e 0x66c3e3404f8c5a 0xebc0f8841b0dee) (w 0xcd202bd02302e2 0x24f410f8b07039e 0x4bc716408b809e 0x682059c59b01ae)) (q (w 0x1c5458483a112b6 0x5c481183af00ae 0x160c0ac8bb0819f 0x28341d780cf0da6) (w 0x24a44c090230ada 0x5667968edd119e 0x24f20bdc4c50f91 0x1c00a808b02b2))) (q (q (w 0x2ac04a408b809e 0xc140e684170492 0x5661bb83c3015e 0x2b220c1c1e10491) (w 0x28cc33d8f6f02b2 0x3eb4519811517ae 0x2f5c003808b0786 0x105c0c1841e822b)) (q (w 0x10620c1c3c102b3 0xc0c41e824903a2 0x60e1e083770306 0x454098818b9592) (w 0x4c600a80070116 0xaa406789951301 0x3dbc12d86850586 0x287c10a88a7119e))))) (q (q (q (q (w 0x2bc5a38d1d0466 0x2832057c3c1042a 0x2bc68e80cf996e 0xc5c38d40af842a) (w 0x3f41318812832f 0xc841b1835b0152 0x65c0ff866d07c2 0x85458088990166)) (q (w 0x38347b786850d32 0x9dc0d040b38376 0xeac19183a312ce 0x26048118171032a) (w 0x229c46789bb0166 0x4c463280cf015e 0x54027808b022a 0x7440ec404f800e))) (q (q (w 0x13c04b408b8492 0x3d44d78ad2812f 0x2b4a057c04f000e 0x3b7400940b3812e) (w 0x408c43f40af815e 0x4560e887c6819f 0x1f2057c0af1279 0x34b42cc855d1032)) (q (w 0x6ba03ec2150d2e 0x2f5c5198ba101ea 0x4c6057804f000e 0x2be0038183015d) (w 0x52c41e824310b5 0x60e29c8b6103aa 0x25c569899f0025 0x2b240578131002a)))) (q (q (q (w 0x1f40988012812f 0x25c00a804f0166 0x26e41c18158809f 0x13c1c78ac905f2) (w 0x5f4564407d800e 0x4dc49e4097800e 0x2be4158ee7160e 0x44c31687e117ae)) (q (w 0x2fd4330886c8167 0xfc46b5820f1236 0x254c08380dd1766 0x2f5c0598935116e) (w 0x15c4089862d0fc2 0x13c5648893071e 0x2ce00a8097000e 0x2be5a384c9015d))) (q (q (w 0x2b4a089c099026d 0x2be5eb80f5015e 0x4c60af82270c25 0x224c1c78571015d) (w 0x5404b80b31592 0x1be204bc007009e 0x42446888b4704ee 0x2be003804f09a6)) (q (w 0x5c443f81a11611 0x37fc2b286b31cae 0x2ce00a8007143e 0x390a0bec0650541) (w 0x2b4c05989351056 0x25c5eb838f015e 0x2be003804f09a6 0x6565eb804f0209))))))))) (q (q (q (q (q (q (q (q (w 0x3f24032829910d1 0x314a0cbc38f0f02 0x1f6404f8e73030a 0x106c35985db0586) (w 0x21a04fc6d90dee 0x173425d8bd702e2 0x21e003804f032e 0x19a4043809f168d)) (q (w 0x14ac48b80c501a2 0xe3c04c82191aa6 0x10cc5eb8007009e 0x134c1b0893d002a) (w 0x6544498007009e 0x1f62043c097015e 0xe3c0ac82fd0116 0x24f446f88928117))) (q (q (w 0x21e04b8087160e 0x25e1c782f90ebd 0x4a057c38f0175 0x79c1244087810e) (w 0x2ee1c08a69189a 0x5447a8c4b120d 0x656003804f0176 0x5410c80eb1125)) (q (w 0x424439b4197832a 0x287c05986b315a6 0x13c00386c717ae 0x46c41580108167) (w 0x25244a0893b10de 0x3d44a4804b01ea 0x166c288812f0166 0x21bc49d8941126a)))) (q (q (q (w 0x46c2698195032e 0x1c5eb8087002a 0x377c49e4011809e 0x2b244498571168e) (w 0x3bec60e404b8d8e 0x224c00a859b0432 0x1c043893d0096 0x2742008c011009e)) (q (w 0x28fc4b3404b9716 0x252c07189110102 0x3ae10c80ea8167 0x272059c94b0166) (w 0x35140958bf311b2 0x2b646148437041e 0xc3c40f81bb01c6 0x2764dd88a70b36))) (q (q (w 0x2744b3866d0b3d 0x3ac00a80071222 0x252c4fb80b3119e 0x1c00a80870022) (w 0x53442d809e8023 0x5c406f80cd0866 0x8644518b031702 0x134c05d8b471592)) (q (w 0x1df42c4850b002a 0x24f43bd8f610cf6 0x1c3638bd70842 0x5d45a34087809e) (w 0x182c2ed81111fee 0x10840438b0701aa 0x24f433d8f610992 0x1df4285877b0b12))))) (q (q (q (q (w 0x1c00a8bd70d8e 0x47c7eb4087809e 0x2761198c211eca 0x4600880870025) (w 0x208426c840519ad 0x4940808b270f52 0x4740b28fc8810f 0x2c9c006409f818a)) (q (w 0x118a006c087038a 0x206c646844d0242 0x40434f87a5108e 0x2c0c0ef888f041e) (w 0x1742059c30f10ea 0x2ec56440cd8926 0xfa417440bb960e 0x35ac092812b087e))) (q (q (w 0x37e0dd80d716fe 0x92428b80ab08e5 0x29a462686b10856 0x2b24216899d06ee) (w 0x184426780df1126 0x19ec3058dcf17f2 0x2f5c5d085891466 0x62c0dd828715a6)) (q (w 0x13c00380150176 0x22e0a4808a8177 0x2e841df8fad0199 0x2c1a045c08b17ae) (w 0x5404580071bce 0x3232045c04f000e 0x2eac42481c509b2 0x26547ce8dd30e3a)))) (q (q (q (w 0x13242108f9f17a6 0x4144498abf168e 0x19ec0a1901702ba 0x2f5c5d085891466) (w 0x351c3a88108819b 0x211c3ef88211f3a 0x49470682e90322 0x2b4c06b85670c16)) (q (w 0x162433d88930ba2 0x2fe46d340df8376 0x195c42540eb8376 0x10844ce85db01d6) (w 0x2d1c3058bf90992 0x3340dd80df15a6 0x3eb42c480bb0116 0x28cc14381431742))) (q (q (w 0x13c1df801517ae 0x460088013000e 0x2ac2df867507b1 0x5c412482b7014e) (w 0xddc1df8905083e 0xd8446a408b85f2 0x3aac6b640a782b2 0xfc46b58e0f164e)) (q (w 0x78415940ab9a42 0x56417c88b08177 0x33a066c38f014e 0x1ba42da86b30e2a) (w 0xe3c20d82c305fa 0xe0456440cf82e2 0x7842da40df800e 0xe3c02b815b0e2a)))))) (q (q (q (q (q (w 0xe3c0b540eb82e2 0x37c583410582e2 0x5c4082841481bf 0x37c0664111871e) (w 0x13a2066c04f000e 0xe0444b88fd10ce 0x22f442f84e881bf 0x1c06f811d916a)) (q (w 0x2afa08fc011019a 0x1c00a88f11892 0x47c08e8011009e 0x182066c011019a) (w 0x1c1b68b47198a 0x17943734061819a 0x110463a84d5059a 0xcc442788170042))) (q (q (w 0x16743858839104e 0x35b448b86411856 0x1a247d88d2d1542 0x5410c806119e2) (w 0x2c1c49e8011019a 0x1861c780a68043 0x29e1c78d1102b1 0x3b5a030c061160d)) (q (w 0x24f410c80610b42 0x1c00a80cd0042 0x562010c011009e 0x1861c783e50fb2) (w 0x10640e887d9082d 0x1f2030c38f00c2 0x344402b40cda072 0x27a41c58a0b0cda)))) (q (q (q (w 0x8408d80cd157e 0x1f4127804f000e 0x33c209810480fb 0x1f43448339157e) (w 0x184008804f000e 0x262030c04f000e 0x1fa03ec86706d6 0x27c059407f8bfa)) (q (w 0x32e44b887ab099e 0x19444788750ec6 0x25b44a783650122 0x5c41f0824911f2) (w 0x27e688838f0836 0x1ccc08d80eb157d 0xf7c47c40b39a22 0x1b4436780b306d6))) (q (q (w 0x1fc04f81d103c2 0x16d203fcad300fa 0xbf4688897f064a 0x27c1f08072813f) (w 0x19b402b8abe80e7 0x15c082897e80af 0xe2c5c1809f00e6 0x46c03f824f0432)) (q (w 0x2c9c0bd40578e66 0x3aec0e4812880e7 0x2f0c03981c509b2 0x39842f48e1080e7) (w 0x23cc0d98ded093a 0x39e4107807300e2 0x253c1b2888d10ea 0x1a247738cf10672))))) (q (q (q (q (w 0x2d1c446807280e3 0x1254355407f830a 0x9fc176829d00ce 0x39e4107807f0da2) (w 0x1d9c2da830d10ea 0x1a2477386df071e 0xff4008807105f2 0x19e0278015000e)) (q (w 0xa6c140848b0d55 0x1c403380650542 0x1d9c1fe838b05f2 0x1b7c399838f0236) (w 0x1c027805700fa 0x54008802100c2 0x19c1b58ac880cf 0x1c02b8a49000e))) (q (q (w 0x440108061009e 0xc3c0394057802a 0x1ba447b81851c9e 0xff416182f90fb2) (w 0x88c10781110132 0xff404c807116e6 0x29c56986891dce 0x411c3a58aec80c3)) (q (w 0x6a40e881e10da2 0xce41c788f90a82 0x16d40f088dc80cf 0x19c81183251762) (w 0x2b4c030866d07c2 0x186053838f0236 0x6145a3804118a5 0x27c12d8c411b56)))) (q (q (q (w 0x25fc08882c30fb2 0x2dcc10c80a7136a 0x18410c8eef1706 0x13c003801500ae) (w 0x4474880210022 0x4b2010c021002a 0x15e0d981c50c0a 0x283a010c0211279)) (q (w 0x18655587c91232 0x231c033cce10d61 0x16e2038c1811162 0x338457e407386f2) (w 0x1c0398b0680fb 0x2b4a039c04f0042 0xefc1bc806d19de 0x540398b070b42))) (q (q (w 0x1c02780210022 0x1ce1bb8ac880db 0x1fe003818b0041 0x105c0b88c4911f1) (w 0x1cc1df8d110116 0x1a245628f1e8117 0x1cc03f808b15a6 0x13c0108011002a)) (q (w 0x2ec282407f800e 0xee01d8ad28117 0x1fc0088007009e 0x8401a806d002a) (w 0x33944494035800e 0x224a04fc0c519c2 0x29e34487471f1e 0x1d9c053808b12ed))))))) (q (q (q (q (q (q (w 0x27c3448fc1077e 0x16243e78a0e8117 0x36343b58ddd1556 0x1d1c18b8bd3132a) (w 0xd143448c2b1dce 0x22c3448cf91f0a 0x76a045c3bf013e 0xefc01a808b013e)) (q (w 0x44003804f0042 0xd6036801500fe 0x50c44989530119 0x2fc0ab408b8076) (w 0x1f043f1806302ce 0x24c34a84dd1062 0x2f7c6908125097a 0x29b42d08b0d1c1a))) (q (q (w 0x253a031cc170376 0x18c0628afd01a6 0x2c3401d808b0a02 0x2fe4049403b8b42) (w 0x383401d86890106 0x1fc01a85a10376 0x13c008802100da 0x1e12003c015000e)) (q (w 0x1c3c3038aa9030e 0x2c0c0688cab0a12 0x1c083862d061e 0x15408784cf0c1a) (w 0x16044ef84311312 0x87c5c086990d0a 0x16447d898510f6 0x19ec13387788023)))) (q (q (q (w 0x224c80b8fed1702 0x16c10f89970022 0xa2c4db4011800e 0xd84040836d1222) (w 0x4656980110b06 0x1c02d8c870c19 0x14c2bf8910802b 0x2b4c003821f002a)) (q (w 0x13bc00340118022 0x865d98b06802b 0x8201ac0dd04b1 0x405c4494021843e) (w 0x19ec009828b0f02 0x87c00a80211702 0x24a44c040118022 0x14c5a38911042e))) (q (q (w 0x2b4c0038c87002a 0xa2c46240118022 0x96c11381348077 0xf5420a82c30da6) (w 0xd8401d8981075e 0x418c4fe404f86da 0x545a3804f12fe 0x18e10f8bc7198a)) (q (w 0x1b631687e10fa1 0xb145358d2316d1 0x233c4cc806d1a3e 0x1f840fe80210422) (w 0x108c72186990c5a 0x5410f80071602 0x25d4535402180c6 0x545e3821f009e))))) (q (q (q (q (w 0x10541138e20809f 0x2d1c1b683d515c6 0x28344bf828b1922 0x87c00a8361009e) (w 0x310a027c021178e 0xd2031c30f01b2 0x233c1f380dd07e2 0x8402988a71376)) (q (w 0x1c0fe804f002a 0x2aa41484035843e 0x6cc66e87c91ba6 0x347c6e280a9058a) (w 0x40d419283d5006a 0x26044cc8063168e 0x14c45389bb119e 0x840038bc7043e))) (q (q (w 0x11b4569804f002a 0x2c3c00340118022 0x222008c0110043 0x24f201ac5970d32) (w 0x161c08a40118022 0x1c1c5528826809f 0x17c1968fa701ee 0x87c4c2887b028e)) (q (w 0x18e003805b0022 0x2c2036c79312cd 0x1b48318895154a 0xc4c55f84230d32) (w 0x3dc73c8707061e 0x299c19a8b831d92 0x440318007043e 0x26145978b0680c7)))) (q (q (q (w 0x26ec59788ce80db 0x1fc5c1879280ff 0x4410f806300da 0x440bb800700b6) (w 0xb4c00d8f6c8023 0x24f200dc25d0896 0x19bc18e40118022 0x236c0978a3680c7)) (q (w 0x20e003859b12d2 0x24f476e801108d9 0xfec04281628023 0x73420b84390332) (w 0x112c6b58de8810b 0x5e4ef8d29002e 0x2f4c4f18aa91015 0x4425f80148113))) (q (q (w 0x45c1cd408b960e 0x1d3418b82790d92 0x24e0aa80c2811b 0x27e3d68a370fce) (w 0x9e45738aa9030d 0xf2439a40a78e9a 0x2d1a054ca4b0d92 0x28dc3868117024e)) (q (w 0x3e742868abf0fda 0x1e043a98a9d02e6 0x2e0411a80f70cf6 0x35ac6d1862d0782) (w 0x1d2436040b3818a 0x2d1c6e8808d013e 0x2cc10682211ace 0x540628da31ad6)))))) (q (q (q (q (q (w 0x18b404587e1006a 0x2afa046c011000e 0x19ec2118a9d014e 0x2e0411a80f71602) (w 0x1c31687e1006a 0x23462f8b470eba 0x4c00880150116 0x27e0398342811b)) (q (w 0x14c00940a7842a 0x1c00a808d0167 0x3384687865e811b 0x1ca05dc3c11126) (w 0x14d419e89d1091a 0x10c4290851f09a2 0x1ce50084fb1602 0x4124023835d1811))) (q (q (w 0x27c4cc861d13a2 0x13ec05380731ba2 0x33846de8b471402 0xf0404680bb13ee) (w 0x44045811b002a 0xa240034073800e 0x1ce01080728117 0x318a046c59b06e9)) (q (w 0x27e06b81bb0b36 0x229c4dd808d0095 0x12e18283790786 0x1ac4ce82bb1579) (w 0x105c264842110b6 0xc141bc80f5039a 0x27443d88a0080d7 0x229c4dd808d014f)))) (q (q (q (w 0x2802025c04b00d6 0x226427989670ab2 0xd7c04189b316d6 0x14440fe81cb022e) (w 0x27444b48035025e 0x26ec10a874d011a 0xf0c5648981114e 0x166c00380110756)) (q (w 0x20e08b8b6a80d7 0x23e410a81fd002d 0x18b43f080350106 0x20e2cd8007025e) (w 0x23dc4a7889907e5 0x2b646b5843f0106 0x1f8401a8a47018a 0x166c003812f0c5a))) (q (q (w 0x3d44628545152a 0x15144c0408386f2 0x26ec45380170112 0xe445004017800e) (w 0xd40fe801712ce 0x2444046821513a2 0x1ac04188a71376 0x22c03980110096)) (q (w 0x1ec44254017960e 0x2bdc00b404b933a 0x27a00bc073000e 0x1cc2cd8de1011e) (w 0x18c4f14017802e 0x94a031c31716d6 0x15e45898b8b040e 0x14e428f84b30baa))))) (q (q (q (q (w 0x3c45498a011242 0x16c12788bb119e 0x2802035c305000e 0x20e0788a930306) (w 0x546df88cf00d6 0x1cc12788931176 0x4400b800700b6 0x13ec29c8adc80d7)) (q (w 0x244454b89068113 0x6c5db408b86f2 0x8cc5808b111a52 0x22c458401b842a) (w 0x29ec500401b8036 0x27dc0ff80f10642 0x441bc80170786 0x2344628b46811b))) (q (q (w 0x28040788088811b 0x1c00d805313ee 0x234059401b960e 0x54583801b1592) (w 0x4400b800700d6 0xddc1e180848037 0x46c1e18d65060a 0x1cc00a8013000e)) (q (w 0x3a5a008c01b0022 0x196c6e28bdf045a 0x3dbc5808699104e 0x17ac4c7406b83fa) (w 0x1e32042c1bb1126 0x17c1628cf71a46 0x2144c4805f8ba6 0x26640fe8ee300d6)))) (q (q (q (w 0x21ec48188fb1c1a 0x1c02d8017130a 0x44039801b0376 0x2c04211806a810b) (w 0x18b43f08ee31c1a 0x1ae10a81bb000e 0x2260dd85eb1401 0x3b8c044805f13a1)) (q (w 0x229c4dd899903fa 0x2b2410a806b00a6 0x6ec00880851126 0x5c03980070036) (w 0x46569807302ee 0x5e4fe861d1399 0x2d82008c01106d1 0x2b4a00dc0f11526))) (q (q (w 0x152c12340118022 0xddc182824a80bf 0x23444918df280d7 0x46010801080e7) (w 0x8605581b31871 0x1b72042c0dd1f45 0x149444084af057a 0x2361458b848113)) (q (w 0x2942047cecd000d 0x1c5c51940ab8a76 0x22600380890156 0x107c60582b107f5) (w 0xf0c0f583791086 0xafc3ab86dc8157 0x4436f8007021a 0x88416d89608167)))))))) (q (q (q (q (q (w 0x10e405540bb8c7e 0xb2c3c040ab86f2 0x30e26a8cc6817f 0x30ec6bd807918d1) (w 0x172c01a8bc91ada 0x1a340038ee71552 0x26bc00840798022 0x33e5f58010819b)) (q (w 0x257a066c0cd1279 0x36647b895d09d6 0x85400880790d01 0x9f45d7829281d7) (w 0x200c35f8e411a46 0x15742e58cc7087e 0x374c0fe8645090e 0x1a3455480350e76))) (q (q (w 0x4416a8215000e 0x313c262883081ef 0x83416d849b09b6 0x7d437486e70c7e) (w 0x1a3435d862d1702 0x1b9a082c011000e 0x18b45c086e90176 0x1c008868d0d76)) (q (w 0x1ee406580488177 0x8844138a3708ca 0xd421b8f8d041a 0x331c2e58bf11552) (w 0x135434686e70d6e 0x2812024c011000e 0xd403141079a46 0x22c03c82211bb2)))) (q (q (q (w 0x12c47e8867097e 0x54003805b0236 0x2eec006404b819a 0x2a5458380c51ba2) (w 0x1e4554820d0442 0xd40258015019a 0x1a3400385cb1dce 0x19446ac40638022)) (q (w 0xac42f835110ee 0x12c1e180630052 0x18e066801506ee 0x4365738d7d0c35) (w 0x4344b884eb12ed 0x19042e586310872 0x1c3468b071ba2 0x33c1bb83450022))) (q (q (w 0x43635f82c8819f 0x3145838a47001a 0x8341108439152a 0xd140088007019e) (w 0x18c42584c906ee 0x360258015019a 0x88472082c9005d 0x1e45548035041a)) (q (w 0x37442e5861d120e 0x219c48488b10146 0x12c006890111fa 0xd1402d80110d1a) (w 0x23da006c013000e 0x1e6c00a402f9ace 0x36009800d019a 0xd607b84e31125))))) (q (q (q (q (w 0x261443d8989131e 0x440038cb700b6 0x2644075404b801a 0x359c5a3801105aa) (w 0x274401a8a0080c7 0x12c03188a71376 0x44003800d196e 0x2cac4ce400d819a)) (q (w 0xf0c3de81eb15d6 0x224425403586ee 0x12e00886df068a 0x25c45738ddb138d) (w 0x2c1c52381050096 0x352428180b3006a 0xd1400383770f7a 0x5400680cd0786))) (q (q (w 0x247c3988cbc806b 0x2dc1db8a9d074e 0x171c05488f90eb6 0x2ac050853b089e) (w 0x1b7c1e18007068a 0x2c1c08289090022 0xd448088fd0156 0xd1400886df000e)) (q (w 0x4c00a800d019a 0xf0c6a78b46806b 0x33400a8035001a 0x10f416d88348097) (w 0x1ba437382c90476 0x2e041068af50c7e 0x1c00886bb0d1a 0x259c2bb80bb0c5a)))) (q (q (q (w 0x34066804b13a2 0x2442025c035002a 0x5401a804b005e 0x35940554035819a) (w 0x4436f80070786 0x93c00680cd0026 0x48a025c015006a 0x117412d8ee70056)) (q (w 0x85416a804b160e 0x1c346800d006a 0x1a345d6400d8022 0x3f1201ac011000e) (w 0x1ebc3d287fb047a 0x434003404b8f92 0x46c6e340638022 0xde41e187b30116))) (q (q (w 0x1a340068015019a 0x20c44940798022 0x1e445389110092 0x4434680351dce) (w 0x540668379001a 0x20e6cb81808093 0x26ec041805f13ed 0xde40248079114e)) (w 0x115c06680110d1a 0x24c015001a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,170159296159535815002110463749784449810456),(3,126),(4,267424670267618015332979048457),(6,8322089005),(7,18777313044665362926728941826878783492),(8,917549),(9,2064508),(10,1572988),(11,72543408309591853333528648),(13,65289853400927224284258441),(14,14647012050794031783949),(16,1260124147399731762057681623025380648181465092),(18,596745435509870818425693446188),(23,9334921795542192668712),(24,108859101069351),(25,4612122903879488970758),(26,6912811053),(29,9335137974922383663132),(31,9335038906720663805993),(34,3800358077694784905233),(36,84120961392680),(37,138846172950354549423977134407836070100996),(38,9740205152083120300036),(39,32071479521657768093780933359457992732),(40,7121298989296262676508),(41,1139543209828933734),(43,18777536180887608593223296299215036422),(44,16980516960),(45,8523841601),(46,66498742336049359281422377),(48,147016938028708591875559622116437208907780),(49,385069),(50,79724055724060),(51,7859182269645495566364),(52,112159850864669),(53,8892199937773230882844),(54,58034047723711091374989341),(55,66498742336049359281397801),(56,58337348896087101176774680),(57,8892290020762505183260),(58,4612122913774288314392),(61,102262970687517),(62,7859182270745812500508),(63,76167935017945374617149469),(64,106115154387097),(66,486435492557258777),(67,153823748076488298739637369324703691358212),(70,9335011878531534422044),(71,1024113),(73,5719862363128656164840501034557459),(74,57732997108169568754401383),(75,869287647083069468),(76,12214247431),(77,65894390228326215200850017),(78,463901001746030617),(79,4132507568406723272729),(81,21103786600415719321648253885697294342),(83,1135000025098584136),(86,959372835649953836),(87,869295343664463900),(88,2150158270166174214993048353546246),(90,267424368073043085725956112390),(92,1107955331281379369),(94,1801489334609272853),(95,9335133493865227976749),(97,508960089106128937),(102,1474605),(105,102816485113900),(108,7416410828844151783464),(111,7121276462503978926109),(115,815235651703734316),(116,2292174757820739180954598982959110),(118,6936664903825934991412),(119,626473226376195468948147830932),(121,68725584338964),(122,139104395731046),(124,990909029500002452),(125,8892393603553935302752),(127,382823562593116179),(129,180759195041015677002314866704),(131,21103786607843359704934478227485884422),(132,1252030385236402194),(133,12482682916),(137,3691678351633069882515630579843097),(140,864784047455928384),(151,50583239368723),(152,2654081351370618230936236357288100768434602009),(153,8855392024066918441014),(155,2292152471272369006435088696811526),(156,524947030032342410079595307033),(157,109961968525449),(158,9334921795542863675432),(159,309517956629016792571394301958),(160,8892321554204019794016),(169,21103969109904225558156954662923796486),(173,5030515483991691649145728937426988),(175,279805280065947311575740432409),(180,1884621242856055427810611911928096200249802776),(182,761192453155160092),(183,40047476320394756999779006025877889120),(188,102266661453865),(190,8707709976287608406044),(191,8117414157133414563868),(198,405339361438269463),(199,31132496483491130152001542),(201,572010485164466207),(206,14228652159),(210,596747854579260895320201175136),(211,8892303538159262892128),(214,8892290020760895037536),(216,3914975525127007927127087597912108),(218,9335178518315622957100),(219,153825575886704198022521019410604896755716),(220,83568588398642),(222,8892402610753190043744),(223,1967552202690279148712435183230982),(225,118779396932022972971008004),(229,27203635152692927361236996),(233,255037713424214246810292715529),(235,7121298993144553373724),(241,12282306713),(242,2474716442137799549494636881002502),(245,106113677860960),(252,6862945429297094172697),(256,959375584563241000),(258,106115154255912),(265,106115154485292),(276,6715177829071206129693),(280,38387564200849227018215430),(284,11601907027516909300652200883960222535398325272580),(286,10847144907794660253730),(288,596753900057039821689136218208),(299,465520165231902134497039351833),(303,11601918177890339434873187358118415144483830153220),(310,14362927207),(311,414377899861450777),(313,184663529318678545),(314,72844901903755708579184684),(316,549493036313698323),(323,139104395632684),(331,12214247465),(332,130304007315500),(343,436889300727177233),(370,1517738365204692998),(373,56628540153863),(380,106114751733804),(381,132503030800428),(383,8892199942722241691692),(387,8892199938873547817004),(409,30240126771225),(411,532505),(413,139104394575916),(416,2535511673235421412212971778654212),(419,463909248217538583),(423,18777313044663246900662202309575647238),(424,32439284318230),(425,135251071197286),(432,106113677860892),(434,102266795630643),(436,16174252128),(454,55012803315553413157257260),(455,106115556016156),(456,7933005281335363149977),(460,8389238813),(466,414377898519330841),(468,68727060733981),(474,8053489708),(475,139102986395829),(476,103916398542876),(478,38385830008724824099487750),(479,106115557138476),(482,100059115233300),(485,1139516821147656361),(488,139100904849436),(491,7121285486197787639852),(492,4746561748936031561917209710231596),(493,1416263395515990553143317019419734881379336196),(494,8892199922375168786476),(499,378341954674786310),(501,46732801286173),(504,53332018831380),(508,16577650790),(516,8389304397),(517,8892330561406026252384),(519,1085497264380567677),(528,67),(534,199),(535,211),(545,76473819347059323438211168),(547,72845713686606737757225056),(549,21878079559),(550,21878325319),(552,14362935495),(558,508959540088512553),(564,138546988474418),(566,8322416736),(568,6715425559486304428061),(571,288260065650212871),(575,139104731226293),(578,69826371133531),(581,205),(583,8892199941072773095520),(584,121504558719084),(586,235),(587,1085498366912495712),(592,1207009233309114377),(593,7969961829224621981798),(594,16979460192),(597,8117540282664878342240),(598,88520954478620),(600,1085477469681352776),(606,53332488216599),(613,1085489020191244384),(617,1139516820878991404),(619,64382236685490218271604764),(621,12396644407632368042000),(625,7933059328925179363425),(626,64382679438873188518068252),(627,132505178546272),(628,562986240862035974),(629,7933059328928870899814),(630,132505178087520),(636,32039855012068944381493266),(638,9335110964320070795308),(641,106115691405456),(643,4501446953482488004629),(647,46734747705364),(648,414377897713967109),(650,972894627768827932),(662,4990024949650259334720143267717217),(663,138553297641651),(665,119311441764448),(667,2292152471272442842941632110706692),(669,119311441666144),(672,58337681405931213911490604),(675,119311307448416),(676,136903762026592),(677,119311307055200),(678,1071974922304405606),(682,119310501748832),(688,98961751203865),(689,532378599572174924786105581596),(693,869298640253304876),(695,968384433085554790),(701,8117540287062321045652),(702,8523849838),(709,4169455109098875445314),(714,8389353501),(725,66498041319215767084171292),(726,64987622018051469314842679),(731,130854166012006),(738,7121285486198861332524),(739,7969961822626277384344),(740,64382863906313925277614108),(741,508966138030694417),(747,508957341132627988),(748,2751758343),(755,572025878730129458),(758,7121289990349184041004),(761,179227778146376),(765,1139531664151961644),(773,436900847075696665),(774,864775245390069800),(782,7933059328928870760550),(786,999920078052130912),(787,46734143561753),(793,4888610426356348419146324548706400),(794,71333744660766468464836652),(804,436878302859436054),(806,8892235963818450878508),(810,69827377856604),(811,999917329072070758),(812,572024229395660831),(819,19949268425140223562891268),(821,277332120254960644326219595815),(827,76471421103678956757155880),(847,14647012061240331747334),(851,58829375496242),(856,869294245227429932),(860,22542538711045),(865,1416263395515990560570957513444996851007881222),(867,139101174472748),(868,3959873558),(877,9224218816401341014060),(878,1080995317913337983),(880,16710533164),(882,1338767792904755858476653420265476),(910,66629520845875171954309468078116749316),(912,103915995889692),(913,2150158272886626302564679173685254),(918,106115691372688),(919,117659959460008),(935,16040059005),(944,9334921797192467611692),(946,7121285486198257819692),(967,6752319071826200821812),(968,8191327264458147430550),(971,1139548704635002909),(977,1751958535203815490),(978,14499438098204019703812),(980,14647012050793696116740),(982,1806001730732261442),(983,1783450743219552262),(984,118210990252185),(985,6936804533559278346313),(988,3252489),(990,7121289990348244918368),(996,1765436344710070278),(997,29017724957495256529747986),(998,7121289990349183615004),(1002,99516071190556),(1004,106114751643692),(1007,3252503),(1008,6913015815),(1010,9335011878531535167584),(1015,57430765657764004335132680),(1018,1338767792904755849467804898082820),(1019,3350821),(1023,3350823),(1026,68725584339012),(1028,980482362844958496334863867910),(1029,277332120402588647808542720046),(1031,3350833),(1033,207996898847158477818741964804),(1034,50033483874333),(1035,3252549),(1038,3252551),(1039,46732801359877),(1040,4169450602746106511377),(1042,9683530055973641664594801196180394825181676224516),(1043,1783483732595408962),(1044,2576143337577404545405626173489158),(1046,1837526928123854914),(1049,72846562281873971820626016),(1052,1769972933713297474),(1055,307041169708493863709141647388),(1056,1139516821147672745),(1057,9334921800490868220000),(1061,214),(1067,4686035980963490996230),(1070,153825244086829875345467957825136062767110),(1073,72844901930780604878290988),(1080,14765695124),(1082,29140413784069),(1084,68725181423645),(1086,34156139337729092104691729),(1090,3691421734),(1094,508966135212187695),(1097,1736788),(1099,869296443176157224),(1102,572019278774394921),(1103,9335137974922652229785),(1105,12482682921),(1108,9334921798841734996012),(1109,1787978535727161367),(1117,833265441161150488),(1121,69827377766485),(1128,106113677393948),(1132,436899197338689565),(1135,46732801286169),(1136,9187586551326631714912),(1138,450567),(1142,136902687375456),(1144,869297544768987180),(1154,869299193835233324),(1157,61026586738735),(1163,548900),(1165,18777556445963633917014614937903874052),(1169,121510329843740),(1171,1139513522411446420),(1174,69822948196383),(1182,1474612),(1186,50583642480660),(1190,959367338091946137),(1214,8389484636),(1219,1572928),(1230,1638472),(1232,990909029164671124),(1235,1108016363505238055),(1244,2031736),(1246,172883715272948066476242123497633375895556),(1248,279807092532163871304199512068),(1249,16980115583),(1252,9187347846251118592044),(1265,8523726907),(1266,46734143701000),(1267,508929300431577105),(1276,50583239565331),(1277,97926090784102505085403161),(1282,314470925601220898813535977478),(1283,102266795630628),(1287,7248633924),(1291,508960089374457885),(1292,508963389318815791),(1298,46733204037657),(1301,158471136067117589551607054342),(1307,262470491963644302907209203716),(1308,103366241173525),(1310,10133889074),(1311,3691421716),(1313,1139527816331092064),(1314,116558433640501),(1315,102266796236867),(1316,68727060471849),(1317,8523595835),(1318,117110270763161),(1321,869295895300177964),(1325,132507056963628),(1330,116558434312221),(1332,9334921797191528087596),(1335,106115691405329),(1339,136902150922336),(1341,64987621946024667106189460),(1347,131406605836410),(1349,139102986404027),(1350,972894630923624596),(1357,7010591510958326489190),(1364,8523620443),(1365,262470491963644309505084358662),(1371,833265447134036008),(1375,1523770),(1379,833258850064269364),(1380,1376296),(1382,797230050293841964),(1384,1085468676608557100),(1385,1966192),(1388,436895897662758932),(1391,210474893881758721372087050244),(1395,3959873574),(1399,100616656707694),(1402,69826572509222),(1403,69827377766429),(1405,4611983285142604193798),(1406,869295345544364076),(1408,6912770084),(1409,30240126828564),(1410,3914978003123850668616323414024245),(1411,1245208),(1415,8523849773),(1417,959366238378991769),(1419,1139511872942653484),(1420,3556974611),(1421,4169459615993749102629),(1425,1573016),(1433,3579082704007775592465),(1437,69825900961833),(1439,14765719765),(1441,14497259613),(1442,4686035980963088318470),(1443,1490998),(1447,14647012061241271173124),(1455,120960574890080),(1456,65289853518014216452341897),(1459,139102986403898),(1468,8523849836),(1472,7248601124),(1473,3959857188),(1474,1139527817203515488),(1480,1085497266058690656),(1481,58337681405923516726059052),(1482,120960776315028),(1487,163421989087109479419942584324),(1497,46732801245209),(1505,2292184664664640061592714541776902),(1506,508960089106333704),(1510,328785314464317460),(1513,32439284391977),(1514,59928551694344),(1516,382851052867067929),(1518,328785314934104084),(1519,3578997135614385790996),(1521,8892199942722308997216),(1522,50583239729172),(1524,46733807878164),(1526,436895897998303252),(1527,436895897998499869),(1529,247715023881969684),(1531,4362313753),(1532,508960090381426720),(1538,7121289990349184565292),(1546,7382818886),(1550,414377898519330836),(1551,508960089106317320),(1552,30240126869524),(1555,67626139820052),(1563,116011094679700),(1565,14499649798177328480292),(1567,100062470774825),(1570,1139516820744904852),(1571,21103786612795120378584834491535310854),(1574,9334921800491069677612),(1577,163424709428498568361369796612),(1581,1139543211641413676),(1582,8523849822),(1583,1139516820879220884),(1587,106115557187628),(1591,8523849820),(1595,50583239729188),(1596,12130503657084019167540846190651318278),(1604,2150158272886884602024854072377348),(1605,314474552489315160151927422982),(1609,5030515483387007369400132094394520),(1610,30830560226042144052461584),(1612,279807395243324200018656829446),(1613,1139511323186765868),(1615,9076793500193768792262),(1619,139102986444987),(1620,14832099453),(1621,46734814511125),(1622,3691323427),(1625,3691421737),(1626,2576145822525718156970339017555974),(1630,139103052759068),(1631,382838407610933277),(1632,459406197741830160),(1638,96768365756455),(1639,792726452277010485),(1640,88859811125193400740282402),(1642,100616656707686),(1643,1783487582161289282),(1644,382836208453361689),(1647,1085497266528395308),(1648,117110136283164),(1651,4169401049959085973529),(1653,297273313225777158),(1658,1245249),(1659,277332120402588647808542720049),(1660,508966138030661649),(1662,999920077515260000),(1664,119990389093234577544355846),(1666,7121285486749086908460),(1667,508953492036362276),(1669,314456719431451236076594831366),(1670,103366442524693),(1672,132504104607788),(1673,6936804533558204604484),(1675,65964764895877614119922045618673991684),(1679,328789163828871193),(1681,2576128492272046993798200480104454),(1683,46734143422484),(1684,56629546901545),(1687,106114550341728),(1693,869297544702107692),(1696,8892199939423304155180),(1699,436895898602283033),(1701,121504357154844),(1703,869298094457823328),(1704,18611139252880031170941630281695674372),(1705,46732801286149),(1708,1677885447),(1709,14966317181),(1712,14228119617),(1714,106115490046133),(1715,139101174423733),(1716,69826572542000),(1718,7584178212),(1719,572024230469492830),(1722,9298028309594669809718),(1723,88859811120687052333850632),(1725,21103969166863673719611631572235714566),(1726,69826572148783),(1727,1139540462862295084),(1729,69825498406943),(1737,427859558866821140),(1738,2576145827059448221431432212586502),(1739,3984879566026193477638),(1741,314473646127126974687982665758),(1742,4362461225),(1745,5704802324),(1746,12913153249393420517396),(1749,26391030734853),(1754,8892199941622461702240),(1759,9335011874132683202584),(1760,2147688455),(1761,100063745957947),(1762,328785315336847385),(1764,1139511323186634796),(1765,26391030841349),(1767,508960090381066257),(1768,572010482681241625),(1769,7248093219),(1772,9334867688017851908120),(1774,12214222855),(1775,46732935602205),(1776,6174711875),(1778,130855172096039),(1780,1472735358306844738),(1781,8523751531),(1786,38387305919409498479984711),(1787,990909026278735968),(1790,106115288703030),(1791,56628808704041),(1792,5369307143),(1793,46731995807749),(1797,9076798001593969721415),(1798,184665178854596613),(1799,2150158272886626212480041504374800),(1801,8117540287063797629128),(1802,8892402629993032056876),(1804,9335110964320407036000),(1805,4169401060404647665689),(1809,6510092319),(1815,279800141245684654474579353606),(1817,120960574849172),(1819,8892199937772627370028),(1821,8892199937772157141036),(1824,2576145827663652890332513010057222),(1829,959367337219399720),(1830,100615582285864),(1832,120960709206169),(1837,2150158272886626316082624747159558),(1840,508960090515644448),(1841,139104395681836),(1843,102816484261909),(1844,69826572509254),(1846,4685981960860659884105),(1847,626473226818993890659621290028),(1852,7248191524),(1858,53330676359185),(1861,572025878663110689),(1864,563003283292266521),(1871,103366240133141),(1885,62129654865929),(1886,46857153055948558150017808277369405452),(1890,59378191736873),(1893,328789163828887577),(1894,8523849841),(1896,56631425900591),(1905,572010485097168925),(1907,884803),(1908,59379332710420),(1910,1024107),(1911,29139809804307),(1915,16845856892),(1938,32439150026777),(1946,8117526774615245389972),(1949,436900845800628241),(1952,103366442524730),(1954,7121294491745090641972),(1956,130299712094288),(1959,53880969142277),(1971,572013783833567273),(1990,59379332751380),(1995,4685981961410013003867),(1996,21103786620226387650127486045204455430),(1998,50583239335955),(1999,46731995848709),(2000,414377900465627161),(2001,59377184964628),(2005,436889300727308305),(2020,8117414157133011845148),(2023,1139531664621174828),(2027,29139809910792),(2036,846777347407552660),(2038,117108257234972),(2043,59377185005588),(2044,7859182273494592667801),(2049,68727664713805),(2056,139103053717600),(2059,139103053717532),(2060,1139548158973935712),(2074,16577388646),(2079,102258138390553),(2086,995357646566006816),(2097,968380035307593881),(2106,76471310360148176395403288),(2110,4563836969),(2120,139104396091436),(2124,13423386765),(2126,14564368537),(2130,119988322751637602145714180)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2292840 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd46e88c95020d 0x1adc03185cb1dce 0x1a3426a80070dce 0x1ecc449405f8022) (w 0x3406683c306ee 0x2d1a03cc0110d1a 0x1e46df805f0b6e 0x135437386b3006a)) (q (w 0x44346800d019a 0x18c4106864080bf 0xf423140798d1a 0x38046e88cc10096) (w 0x17c03c802f1162 0x3b9c2e580631c02 0x1c34684d5006a 0x5400680cd0022))) (q (q (w 0x404405f402f8092 0xddc3d988931c32 0x34008868d0dbe 0xbc56480cd0786) (w 0x2802017c013002a 0x117201ac9810b5a 0xbc10a8d070186 0x1c5878011001a)) (q (w 0x2c4c0788a8c801b 0xbe67088708023 0x1a024c0550129 0x39043c4405f96f2) (w 0x1acc666864e80c7 0x262484880551c2a 0x1c6b0800d132e 0x227c4b840798c5a)))) (q (q (q (w 0x25420b408393a2 0x2b342b5808300aa 0x1561c08345001a 0x1b246c182370471) (w 0x2b9c4f18dc304f2 0x1e402a874d197e 0x346b08acd0c5a 0x1c40f83450132)) (q (w 0x3d40534055861e 0x1c6b080550232 0x261a02ac30f0372 0x1e65f7800d012e) (w 0x15403c8627160d 0x1560038d6115a6 0x255c02980491899 0x18341c0808112ce))) (q (q (w 0x1f32024c00d000e 0xe3c5a3805386d6 0x261c583809f00f3 0x35845668ad30092) (w 0x12602a800d000e 0x1245f78079130d 0x1c6b0800d00aa 0x3419d40499592)) (q (w 0x124569801300ab 0x327c29685268093 0x126024889280f3 0x25e2041c8c3000d) (w 0x33f429984ed0a06 0xef462e85db0c4a 0x11a4491805111a2 0xd1418783331bba))))) (q (q (q (q (w 0x1460038059001a 0x36d42e2903f071d 0x2c1c0068051168e 0xf62028c46d15a6) (w 0x122c09d849500d2 0x123c0358d410f7a 0x24f41df86b106ee 0x1465698051001a)) (q (w 0x151c0de8a870815 0x1c236874100a2 0x146569800d05f6 0x1e2c0a781510f95) (w 0x1a6387892d072a 0x1a2044c00d07b9 0x2afc3a085010c5a 0x2241b28007012e))) (q (q (w 0xe0400688f10102 0x22e4a9822880d3 0x2b9c3a784511bc9 0x224034808b0b5a) (w 0xe044788abf0102 0x1a6003800d012e 0x1a41c081eb0349 0x146569846d00a2)) (q (w 0x1acc2f940699646 0x22e0f180688113 0x2d1204ac4ad09c9 0x1c49c8097861e) (w 0x27e4a8887b130a 0x27c55b801b04e1 0x3456982fb08da 0x22c034854b00a2)))) (q (q (q (w 0x152c319879080a3 0x1c6548d5b09f6 0x2541dc8364813f 0x254c43984e9168a) (w 0x33aa04ac007001a 0x1f8449e80951352 0xc42be40a18c5a 0x28449e8095110a)) (q (w 0xc6003809f08a2 0xc41be801b15a1 0x34569846d00a2 0x6b404580690a96) (w 0x6e5648ad300d2 0xc6396816f0281 0x2382028c08f0035 0x342c19740698e4a))) (q (q (w 0xd945038a470117 0x404404c8ca716ce 0x3400986c71a9e 0xd44b34095800e) (w 0x248c2218fc8806b 0x2862fd8b16813f 0x24f400983772022 0x1a053c00d012a)) (q (w 0x426407740a99386 0x40447e485c9013e 0x27e00683d109fa 0x33d402880a7130d) (w 0x23c04a893c80a3 0x6c028854b0022 0x4404780148023 0x23c05340118036)))))) (q (q (q (q (q (w 0x1952028c0150036 0x1c34485471686 0x2b24008801b00a2 0x308452189668023) (w 0x3445180d518ce 0x3141e2401b8022 0x14404f801280a3 0x2c1c008801b11a2)) (q (w 0x3d3c0c486668037 0x274204acbcd17ba 0x1c2c18980951486 0x228c06a8c670662) (w 0x86448b8eef001a 0x27c50040958022 0x234419a80c50ac6 0x6c1a28095071e))) (q (q (w 0x4410c8b07001a 0x36ac37187888037 0x1904321868b1026 0x229c383870b0626) (w 0x228c06a87e50662 0x1c77782190a02 0x4a04ac4570022 0x2c1c00d8095011a)) (q (w 0xa9c5a78808811b 0x347c6e28bdd1e9e 0x1c2c3218423001a 0x12c44e640958432) (w 0xac04a8330813f 0x75a04ac2191b8a 0x1967e480650e5a 0x259a053c6c71709)))) (q (q (q (w 0x29c00882191606 0x2c1c06a800d0036 0x218c77b86da8157 0x2ac0858c6707aa) (w 0x29c50680110432 0x1cc00d808d001a 0x23400d80a7141a 0x2924008401b801a)) (q (w 0xc4c42f80b0811b 0x1654776842301aa 0x41f41cc8335065a 0x1ccc64940ab8432) (w 0x16ac468838f0652 0x8645c1800d011a 0x6c12780ab1246 0xf540eb40b18022))) (q (q (w 0x19205bc00d0167 0x2dc4b88095018a 0x16ac468838f0022 0x22e2032c923001a) (w 0x16ac05880650166 0x8645c1800d011a 0x4400d80ab1246 0x1940398ad280cb)) (q (w 0x4400d808d0156 0x1ebc10d90a48037 0x2f345f981030202 0x227451c8d5904e6) (w 0x290c4dd89d112ce 0x1c00683bf0646 0x2e45a340658022 0xd480c8abf0e22))))) (q (q (q (q (w 0x6c49e83bf00ca 0x445838007001a 0x34053801280cb 0xefc46884d680e7) (w 0x1cc032408d801a 0x6c49e808d0426 0x290c0094065801a 0x25600683bf00e7)) (q (w 0x25400382130069 0xd6006801b127a 0x132a04ad0111f9d 0xd46888b5f09ce) (w 0xefc0328095141a 0xd600d800d127a 0x19628d84ab1c25 0x24f2053c08f0069))) (q (q (w 0x2c6c57a408d811a 0x2ae00386bb1702 0x34140bc85ad0e5d 0x25241c589351a22) (w 0x6c399824f001a 0x2c60088007014e 0x11c5e6810104bd 0x1c00688291b56)) (q (w 0x2fcc210899d0167 0xe3406282731ab2 0xff41278b3f0a5e 0x4401a80a70ece) (w 0x2ca05bc00d0162 0x35645f989c71352 0x4405383fd04e6 0x34a059c0b70a66)))) (q (q (q (w 0x202a05cc0c5001a 0x2f4c4f183991dda 0x291c4bc85951bfe 0xd405380b30172) (w 0x14cc0588011000e 0xd65838b47016e 0xd449e830715a5 0xd6053801b001a)) (q (w 0x34445af84e70481 0xd4006854715a6 0x6e00d80a7011a 0x2c1c06a83c50021) (w 0x28343638094806b 0x23442178064811b 0x1a42a480351246 0x23b201ac01b1372))) (q (q (w 0x2c1c0088035013a 0x6c4dc8069168e 0x6c00689b90dc2 0x228c63380728037) (w 0xd6008800d1492 0xefc7fc90110bf5 0x2cfa032c93d0026 0x1c248801b0a96)) (q (w 0x6c01a80650d12 0x3c457e4035801a 0x2b449e4065927a 0x1ce00d8069801a) (w 0xd400683690119 0x11c46598072811b 0x44006801b015a 0x69c0184073811a))))))) (q (q (q (q (q (q (w 0x1d9445189490362 0x7ac008834506da 0x3400d854b015a 0xbfa008c073006a) (w 0x4428a40318a06 0x54008c01b0a96 0x460088986802b 0x540038ca9167d)) (q (w 0xac7eb886e802b 0x2fdc008401b804e 0x5600a854b160e 0x37da008ccf50021) (w 0x5449180111fda 0x56003819d0023 0x3fc01acdeb146d 0x2f0a046c1ab00e7))) (q (q (w 0x1c31686bb1432 0x164c51b4095801a 0x19f464c83a50626 0x3fdc10c8eef0d16) (w 0x396a04ec0d71f3e 0xc547d08bd90b26 0x19f464c870d0626 0x1b742a640a78d16)) (q (w 0x251451b898f0cc6 0x2b643d898513f2 0x380a01ac035000d 0x83c01a40b181c2) (w 0x259c1c08a688167 0x29a205bc1eb11ee 0x7ac47a894b158e 0xdb43b089108173)))) (q (q (q (w 0x2e4a05dc1eb0102 0x2fe1c082f9160a 0x5405d8ddf016d 0x358400680b9001a) (w 0x2de00a80070022 0x3406f88f100f5 0x24f203dc0b7002a 0x1d945a340b7804a)) (q (w 0x3407188a31842 0x1ee03d801503d6 0x1a2c0e582090069 0x10dc6cb812f102a) (w 0x1ec49e40b98a22 0x2ee252894a80f7 0xde40f58a691591 0x2b4c1d4800d0026))) (q (q (w 0x1ec00a800d1c76 0x143c1048c888187 0x229c4dd8d0d1a4e 0x16242c985a50f02) (w 0x2c433d867d1a26 0x212a066c4370f66 0x2d1c6ff81a30946 0x30142178abf0fb2)) (q (w 0x7ac42188f1083e 0x4c2aa8379077e 0xefc1bc80cd133a 0x1ec71d8ad30186) (w 0x2b4c1d48015001a 0x54006807b1c76 0x3c943638b6680f7 0x54006893f13a2))))) (q (q (q (q (w 0x1e02061c07b160e 0x33633d894b1e8a 0x1c340668d591c5d 0x368c0618f8d0a1e) (w 0x1ec58380d7002a 0x2ec313809e8187 0x1ec58385890186 0x221c0598c1c8187)) (q (w 0x175c21f8437127e 0x3e746d18513128a 0x30c03d8b0701ae 0x33c5f2809e819f) (w 0x1ec58380d70186 0x28145378abe813f 0x20e44228da51496 0x16942c980151bd6))) (q (q (w 0x30e06b80071b46 0x34bc09582a31381 0x30c0ad40cf8352 0x341a28bf3019e) (w 0x356422b807b0e66 0x1e0433d8ee9087e 0x30e06b80150b12 0x353c47a8a8b03f1)) (q (w 0x162400a80c3168e 0x83c0db89668187 0x2142e28ee90046 0x24444a5903f014e) (w 0x27c22b8015001a 0x2c1c06b8d591b46 0x1b1c061402380f6 0x2c1c00a800d0046)))) (q (q (q (w 0x337a011c09f00f6 0x164273891114b6 0x27c011805995a6 0x2cc1d24023801a) (w 0x368c6ac893d1f3a 0x144c21f85d7128a 0x8c03d8b0701ae 0x8e006809f00b2)) (q (w 0x368c6ac809d1279 0x1ec58380d70046 0x136c16682e480b3 0x23472086e70dd2) (w 0x274066808d9ba6 0x9cc6ac8f9f002a 0x35c00380231b46 0x16942c9807b160e))) (q (q (w 0x2762c4809f08ae 0x8c04e88df0175 0x374a04ec07b160e 0xd45f98d7b0cfa) (w 0x27e00382731ab2 0x16405d82191839 0x2c1c06b8023013a 0x21e449e402380f6)) (q (w 0x18d448240238046 0x16617c8377077e 0x1ac403d801114c9 0x2444011800d002a) (w 0x29e2fd813c813b 0x2f8c13a82bf0379 0x29c04e40b395a6 0x5400680230b12)))))) (q (q (q (q (q (w 0x2c5c6a785c68177 0x2b24216853b06ee 0x2f944ce809d1096 0x3401183bf0176) (w 0x1ec58380d7002a 0x22c41378900813b 0x3432a867b00b2 0x169c0118015000e)) (q (w 0x22202cc07b013a 0x20e437e84471036 0x344427380fb1212 0x1a545698de101e6) (w 0x195433d86890d06 0x54008800d01ae 0x115c04e85a7000e 0xea4059408980b2))) (q (q (w 0x358404488b11176 0xefc03d80070022 0x27400a800d0046 0x82448d405980b2) (w 0x164c4ce8d271b2e 0x1646d18d591f3e 0x22603d8b0701ae 0x82404484f71aa1)) (q (w 0x3e34287846517aa 0x10dc0238d2717ca 0x9cc6ac8f9f133a 0x2c1c06b80591b46) (w 0x2fcc555408980f6 0x2761398d59113a 0x19f404e85ed12cd 0x540068023077e)))) (q (q (q (w 0x2c1c06b80591b46 0x16942c9800700f6 0x35647cf808c8167 0x35c02c8da304e6) (w 0x22422b807b160e 0x2362d28593000e 0x1e0404e8d750165 0x1694046867b0cfa)) (q (w 0x8c1df85890b26 0x1646d18015001a 0x1c03d8b0701ae 0x445328a52811b) (w 0x175c04f8dfd001a 0x234613812f128a 0x368c7cf80150046 0x1ec58380d700b2))) (q (q (w 0x2b4c688864c8047 0x5400680890046 0x364a044c3a90047 0x25146cd878b0356) (w 0x1a0c3a080d71bc2 0x169c00386550d2a 0x4bc1a0408d8046 0x22f442f8b911182)) (q (w 0x19ec34a8511011a 0x2245698d110caa 0x1ec02c80230b4e 0x224c00a800d000e) (w 0x32f405340238022 0x16600680230026 0x19aa03dc0071d9a 0x201422f8ae70c96))))) (q (q (q (q (w 0x2404018843711f2 0x20cc26784e709da 0x15f462e86b30bb6 0x1ac5a388fd0812) (w 0x1ec5698d11060e 0x3400388d100b2 0x2d1a02cc0150046 0x1ae02c8b070ac2)) (q (w 0x1ac1c08a690025 0x353c01188d1001a 0x2b24011800d071e 0x2b4a03dc08f00d7) (w 0x3402c807b016e 0x261c035802311a2 0x16600380111ac2 0x2eca035c75b0db5))) (q (q (w 0x32643868bd90c7a 0x4c65e83b680f7 0x446a5805c8113 0x17602c802311a2) (w 0x8c02e80891279 0x24f41bc80a080bb 0x8c0068013197a 0x67c0eb405d80ba)) (q (w 0x5fc2b3829902c2 0x3140688a371f92 0x3b1440f8331087a 0x19ec04c83651ba6) (w 0x4c65e8781015e 0x35b4468800d071e 0x86448b88df160e 0x226011805900ba)))) (q (q (q (w 0x2c1c0448765052d 0x164006805d11be 0x176236802311a2 0x1acc24b4089811e) (w 0x1bc5698d110afa 0x8c468800d0022 0x22402e800700b2 0x24dc71b897e80df)) (q (w 0xde46a08ad2811b 0x10dc402866a813b 0x176c41984e7127e 0x37fc4f18a4b0d66) (w 0x34440578b4715ce 0x400c046893b1292 0x174003874100b2 0x2344044806f013a))) (q (q (w 0x25fa037c00d0046 0x1bc10c80251706 0x17401188d1001a 0x20ca012c08900b2) (w 0x15f462e86b30bb6 0x34688803109da 0x2b4c003802311a2 0x54012808900ba)) (q (w 0xed200ac0111126 0x540068b07144a 0x544dc4023957e 0x26e44e48ac8804b) (w 0x358400a8987001a 0x8c66c80070022 0x2c1c0068015076a 0x2d1c1b785ec8063)))))))) (q (q (q (q (q (q (q (w 0x8c63380311372 0x358400a8987001a 0x9200ac0070022 0x35844c3801514ee) (w 0x4444980070022 0x560be872c8023 0x24f2011c0830021 0x8c00940259ace)) (q (w 0x14dc21e87228063 0x1c48b8aa91ada 0x34419840598022 0x26402c805d862a) (w 0x162037c2191aa6 0x283a041c0e501a2 0x335c31787490a0e 0x44554869f01d2))) (q (q (w 0x22619580d1000e 0x291c45e8361017d 0x20c044895311fa 0x264006803107a2) (w 0x2d1a041c00700de 0x14da041c083147e 0x2266b68cab03ca 0x263c00787b11311)) (q (w 0x2c1c099830f103e 0x264041898511f6 0x1b7c2808d6100de 0x249a007c0070022) (w 0x2afc49e83790faa 0x261c0078031160e 0x3e00385011ac2 0x1b242ee818d0729)))) (q (q (q (w 0x1c3a683171496 0x3e5a3800f0022 0x23d44a187b1127d 0x2d42c5845e80df) (w 0x20e008800d086e 0x354c02e85d900b1 0x3c10280598432 0x14046b08987160e)) (q (w 0x359449e405d800e 0x3402e800f071e 0x1c2808d61130e 0x378404c8062801f) (w 0x19641f888d91b9e 0x1c2cd80e3184e 0x18a02ec00f0022 0xfac02e834508ee))) (q (q (w 0x38c1f88c270cb2 0x37842808d6111b2 0x44007859b1b9e 0x22745cf405d800e) (w 0x4bc49a8cad0326 0x3784058805d1b9e 0x44003800f0b36 0x23405c80e6811b)) (q (w 0x3c2cd8de1001a 0x11fc43b408d8022 0x21bc175835107f2 0xac453889510e6) (w 0x174011808d0052 0x1b94327408d960e 0x31dc070862d0d76 0x3426a8bed0106))))) (q (q (q (q (w 0x3784554805d025e 0x44003800f0b36 0x20c7a0806e8107 0x23401886c7112e) (w 0x20e2037c00d00ba 0x1f246b48c470d16 0x1bc6be8d831456 0x14046b0800d1552)) (q (w 0x3c2cd8dcf1bc2 0x1be04680070022 0x11dc43783511bb1 0xc403780290056) (w 0x17400385011ac2 0x14046b08987011a 0x30ea037cb07000e 0x2aa43e480838386))) (q (q (w 0x166c6e78de1025e 0x446c18d7d0162 0xe44443408d800e 0x9c44a886f13ca) (w 0x22a455f808d005a 0x174007800d0062 0x14046b0898700de 0x23d2007cb07000e)) (q (w 0x3401880811b92 0x261c007806f00ba 0x23600385011ac2 0x23446790751161) (w 0x3402e806f001e 0x335c67c400f8046 0x8ac0088c530f52 0x32c18d802080bb)))) (q (q (q (w 0x22741a7822b00ba 0x259c010caa91ba2 0x3e7c01188a71376 0x1be0038011001e) (w 0x3e7c49d80211269 0x1640038011001e 0x1f9c049805c8043 0x374444e871d069e)) (q (w 0x1c554800f1f3e 0x172046cb470022 0x3e7c57386c90202 0x446c18aa9001e) (w 0xb846bb405d800e 0x1063fc87c90082 0x33e435383f11c1d 0x246c27b80cb063e))) (q (q (w 0x10461d80830412 0x3e7c6be8d8300ba 0x4400782311552 0x27c0844041800e) (w 0x285c61385e10fba 0x35c3058083024a 0x2342cd812f0376 0x3c7cf8aa90082)) (q (w 0x368a02ec0070022 0x8402e8a471cce 0x3772010c007001a 0x846ac886f1d3e) (w 0x164007800d0d8e 0x14046b0898700de 0x34ec4c04021800e 0x94011800d1296)))))) (q (q (q (q (q (w 0x10601080590082 0x8c4dd8d671275 0x317a02ec02100b2 0x229c6ac886f018a) (w 0x3c011805d0082 0x35844c3802100b2 0x2d1a010c0070a02 0x840078011026e)) (q (w 0x2b2202cc93d0083 0x16455f805d8796 0x4c202cc0310042 0x2b9c4a186b30d76) (w 0x360c007893513c6 0x2b22037c0070022 0x1aec4d340838042 0x2b9c38a842d0d66))) (q (q (w 0xddc5a38b1713c6 0x3402c806f0106 0x1060208031000e 0x291c522805d1275) (w 0x1c01185011376 0x166010800f0236 0x44c43b805d10dd 0xac453887306a2)) (q (w 0x8c02c80410052 0x261c010800f0022 0xae00385011ac2 0x8401180531221) (w 0x106006838f0056 0x15ba02cc8411591 0x2f0c37489791da2 0xac2808d611c82)))) (q (q (q (w 0x2d44b888f91552 0x4400680070042 0x3c0d9807280df 0x1c00883f11552) (w 0x1bc6be8bc280e7 0x18ec02c80731c82 0x214774820f0446 0x37403d83f110fa)) (q (w 0x3c2808d61001a 0x1c554802b0042 0x19da037c0410022 0x222041c93d00ba) (w 0x1c3a680111552 0x22600780cb01b6 0x7dc57a815f0f1d 0x36c06580890fea))) (q (q (w 0x1040418d83001e 0x1c008800d0056 0x226037802111ea 0x18dc046c2790211) (w 0x1f740e28821024a 0x35b461d8be91c1e 0x2aa40158345001e 0xfc46c18d7d0e9a)) (q (w 0x2aaa049c0070022 0x35840068a2b1ad2 0x35f455480210a02 0x27600380111b06) (w 0x335c31c87df0119 0x2740e28821024a 0x3c04483f10126 0x360c3a68aa9068a))))) (q (q (q (q (w 0xac020806f0106 0x1c008800d0042 0x10601580411ace 0x309c50b865900c5) (w 0x166c0dd80d71b9e 0x1c0088aa90082 0x57c4434041801e 0x219c44a8e690ade)) (q (w 0x44020802d00ee 0xac010800f000e 0x291464d893a805b 0x2b2020c9bb11fa) (w 0x2bbc37485ff1da2 0x390465a86e71786 0x18ec4b5807300d6 0x3ba404e820f0446))) (q (q (w 0x1ec43e80850272 0x21ec55486df07a2 0x326c49c80dd07e2 0xb46b0899711f6) (w 0x46c010802b0082 0x3c00685010046 0x2b7a031c0070022 0x19241d2843f097a)) (q (w 0x18c2cd8d4715b2 0x265c64d893901ba 0xd14020802d11f6 0x3c08d80210056) (w 0x8c2808d61001a 0x122007c011000e 0x1404011800f1966 0x2b4a010c93d0022)))) (q (q (q (w 0xae007800d050e 0x865a380310042 0x2c1a016c00f15a5 0x24f2016c02d0076) (w 0xc4015802d11be 0x1404011800f0092 0xc2010c0210022 0x841f58ad300aa)) (q (w 0x1404011800f0092 0x14046b089870022 0x86449800f800e 0x14e427d83f900f1) (w 0x1c008842d1096 0x8c84e8b948047 0x1a011c0211fda 0x8c583402b98de))) (q (q (w 0x113421a8de88047 0x4426a8463183e 0x3fb480b80f8805b 0xc484c8e328063) (w 0xe3c1b08fed1f92 0x2ba018d017001a 0xc4010403b801a 0x2d1c6ff80ec8063)) (q (w 0x341c783fd187e 0x10601080231fda 0xd2c55480c109f1 0x162432a897d0d2a) (w 0x18e0088007001e 0x18c79a8fed01f1 0x18b4187870f09e6 0xd841c78fed0b92))))))) (q (q (q (q (q (q (w 0x18e0038741001a 0x14e427d8b610295 0xd8447a88971286 0x28f40a2406b9fda) (w 0x244450083810a72 0x2d1c0358063061e 0xd847f6804100e2 0x8c010800d001e)) (q (w 0xec5838031160e 0x16240154023960e 0x338449e403190e2 0xc614b80310077) (w 0x19544be869507b5 0x10600380110e82 0x2645a38097000d 0x1c2c080834a80c7))) (q (q (w 0x26f2035c6430396 0x1ac112800b03f6 0x443a0800f001a 0x74095400b800e) (w 0xb9c01c834d014a 0x37440068c8b047a 0x1600280070022 0x1c002890b0af9)) (q (w 0x7600f812a800b 0x1438586430032 0x1c3a0878b0016 0x203c3ff87f7104e) (w 0xabc3614005905a 0x2074226800513f6 0x209c2ff8601102e 0x3c02f86830f16)))) (q (q (q (w 0x16342ce80070e82 0x1604780110056 0x2e0088e8b000d 0x7e45580bd0249) (w 0x8c01880630009 0x64094400587fa 0x112c4fd83471602 0x745804019801e)) (q (w 0x1ea400c843b007a 0x7c38783190636 0x209c40b881d0016 0x1c3a0800f0f5a) (w 0x442ce858d0c5a 0x8c0028eed0056 0x219c033886e800b 0x2c0028b468017))) (q (q (w 0x4c006803100c6 0x13c2a040058042 0x661b5838f07aa 0x7600682131279) (w 0xe3c029401f800a 0x6455f4031801a 0x215c564811b001a 0x1c011801f000a)) (q (w 0x6401888668033 0x34041f34019800a 0x3c341813f104e 0x16742c680070e82) (w 0x195c49f401f8022 0x1f449e40319286 0x7c73c4039801a 0x1ae201ec2190bb2))))) (q (q (q (q (w 0x2aa45558dab054e 0x196459980410d2a 0x176401e876b12fa 0x6401c82191dde) (w 0x1d040118011000a 0x160098021000e 0x66569901718b5 0x1d9c008800d0092)) (q (w 0x19f4554883e8073 0xe43b3800f094e 0xf600280070022 0x3112020c05d1279) (w 0x10447c893719c2 0x311c63c802c8083 0x292c2ed85dd0062 0x35f45e186b70d76))) (q (q (w 0x1c008800d1b06 0x33843588ac88063 0xff400580410062 0x140118039001a) (w 0x1e943fc8cd08063 0x4444680870192 0x254024c223041e 0xff473c8b471ba2)) (q (w 0x4400280390132 0x255a027c0070046 0x13a029c00f01b2 0xf4018809900ae) (w 0x1401c83fd001a 0x2aaa01ec0230022 0x1a2c33e8f9710ba 0x1040188d7d1b06)))) (q (q (q (w 0x1401c800d0016 0xf400380230022 0x21d458c89bc8017 0x3e641b2873f0f0e) (w 0x1a2c33e8d7f0efe 0x341c7800f0cf6 0x4404c8005202e 0x12a018c0070046)) (q (w 0x6cc5a3888d012a 0x13c1078223038a 0x4404c83fd1cf2 0xf400580310046) (w 0x2e01080050072 0x8c44b8809b12f1 0x4443b897f1b2a 0x20fc7cc4031800e))) (q (q (w 0x3c52589e30bba 0x1a2c00380110ece 0x1b24439403d8cfa 0x2b4c01e80298052) (w 0x35fc3bf87590062 0x8c005838f0cf6 0x14006901718b6 0xec069893c8063)) (q (w 0x339c4b8403d801a 0x15ec4bc8cc10a6a 0x24dc44e8dd119c2 0x33e4055803d129e) (w 0x1480b8c5b15a6 0x8c005800d071e 0xf60188011000e 0x2c01e82191cf1)))))) (q (q (q (q (q (w 0x3400c403d8062 0x4040a94019800a 0x292c18b86c90bba 0x1c0088d830e9a) (w 0x10401789348083 0x1480b801919f2 0x4401e80290062 0x1dfa00cc0230016)) (q (w 0x1c4c38b81b51cde 0x3b1421885211342 0xc400c803f00a2 0x14006838f202e) (w 0x2afa005c0210016 0x66002800b00b2 0xbe400a836b1535 0xe3c3bf87191592))) (q (q (w 0x1480b800b001a 0x3aec39687ee802b 0x2f0a010c091038a 0x221a014c00d06a6) (w 0x9c44a84e3178a 0x33540108cc10052 0xe46be83fd06d6 0x1c01180111b06)) (q (w 0x5433d800b206a 0xb200ac0050032 0x5456440219d76 0x20fc0e28bf8802b) (w 0x1a2c33e8df51a46 0x35bc3f084851786 0x5431686bb182a 0x643a68d7d1b06)))) (q (q (q (w 0x1d9c1fe800f0072 0x8c0088005001a 0x36541f34015800e 0x2b4c10c85d91cf2) (w 0x405c62d800f004a 0x1c0088005001a 0x224c0058023002a 0xec0694005801e)) (q (w 0x1c3c523830f1276 0x26942148427001a 0x2e4a98007001e 0x2c8c002c4210009) (w 0x265a00cc11b002b 0x5b2011c00700b6 0x31ba012cac9001a 0x2c1c0128099003e))) (q (q (w 0x1401180070032 0x1402f80228033 0x372c68b40198032 0x242c11782ab0636) (w 0x2aa467b880b104e 0x1c00888e50afa 0x2d1c34a86830d12 0x2de400280190046)) (q (w 0x6600380050046 0x103a012c005130d 0x19ec0068ac905f6 0x14011868915a6) (w 0x1146fa4027800e 0x446948f671a46 0x1f845a380071676 0x1a0c34a8027130e))))) (q (q (q (q (w 0x6431680050046 0x1c002802316f2 0x6600280071386 0x54564894d1279) (w 0x9e00c800f1126 0x36747428e231915 0x1c00881c71b82 0x21bc01980108053)) (q (w 0x9c0148b07149a 0x8c00c800f1126 0x219a00cc025000a 0x31bc00f800102d2) (w 0x1d40038b070e82 0x94008800f066e 0x2de400280230032 0x270c00280070046))) (q (q (w 0x2a000c005000e 0x1d0400687211fd2 0x1c000898500b6 0x1444980151fda) (w 0x29ec4d4400b801e 0xc34187895306e2 0x24ec03a85e711fa 0x5408d8fed0016)) (q (w 0x109c214898500b6 0x1c00288930002 0xaa000c00f0022 0x4c00080110b42) (w 0x1cfc0218d7a800b 0x19ec33e877f005a 0x4470d8589000e 0x1adc010400b8002)))) (q (q (q (w 0x2e00586e71c82 0x4402a80a315a5 0x13ac4254013800e 0x18744844015933a) (w 0x2a00ac0151202 0x2b4c50b801509aa 0x3b8c00686c701ea 0x1c00880010376)) (q (w 0x4ac02181d28017 0x1ac458b80c5061a 0x40dd800d06ee 0x2c0098ac90022) (w 0x370449e8b471ba2 0x4400380010376 0x1b9a005cb07000a 0x8ac4f340138d6e))) (q (q (w 0x18200acaab104a 0x285c00a867d19f2 0x3c6e88017113a 0x6ec7718dc11c1a) (w 0x5600880070002 0x544ab861d12bd 0x3eac2ed8e0a802b 0x27f412f83f91e76)) (q (w 0x31c6e08e0d001a 0x11c09480fd17be 0x446e880010376 0x374c01a4017800e) (w 0x383400b8a171b2a 0x31c0dd8ee31b82 0x4003801117be 0x1354009802c802f))))))))) (q (q (q (q (q (w 0x30dc00b89631b2a 0x545ef8047018a 0x370400686c701ea 0x1c00081bb1dc6) (w 0xc8c12b40138022 0x63c4bf8ecb1b8a 0xa1c4b18dff0466 0x370449e80130462)) (q (w 0x1436380010376 0x1c008800b001a 0x2a4002400b960e 0x7400788930016) (w 0xdc667400b930e 0x3a440958c211222 0x406a80110376 0x259c610891105f2))) (q (q (w 0x40068e9101aa 0x2bdc46740138022 0x4400380010026 0x12840018ebc8027) (w 0x373c30884bd009a 0x1ee42c487e70f7e 0x335c3bf87ad0f46 0x3b8c006867b0cfa)) (q (w 0x440038001142e 0x3e8c02480528007 0x49479280990006 0x398c56980d50256) (w 0x40dd800d207e 0x3d246bf40178022 0x10c2f085891c82 0x3426a8e6117f2)))) (q (q (q (w 0x6ec0038a171dc6 0x2200cc0110002 0xc00b88210c5a 0x3c5698a170032) (w 0x4ac0928f250132 0x40fc73181bb01aa 0xe00680010022 0x2f7c4b182310029)) (q (w 0x40fc73180031842 0x1c06a80990f2e 0x4c36380010022 0x1b4583800d0016) (w 0x2c0008011000e 0x4457b807e8007 0x40fa004c001000e 0x24583800100b2))) (q (q (w 0x2d3c66b8ad28027 0x38347718ff70662 0x6c10c81bb01aa 0x44518e630652) (w 0x2c1c0068011000e 0xc03680090026 0x2c0008011000e 0x1a4001c00f1126)) (q (w 0x1e47284009930e 0x13ec29c83f9085a 0xc4258011000e 0x340458b828017) (w 0x35fa009c007061e 0x1bb433d81bf209a 0x286405184d51cda 0x2afc7318ad30d76))))) (q (q (w 0x2c31680990026 0x440038001001a 0x32cc5a38009000a 0x192002cb470012) (w 0x228c7254009801a 0x24040800d07ae 0x3932005c003000a 0x4e00790631146)) (q (w 0x804500889515f5 0x24009826d0002 0xc006800b09a6 0x3c4498987000a) (w 0x457b805a8007 0xa000c011000e 0x10842 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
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
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h31 h43 h44 h50 h52 h58 h59 h64 h66 h73 h81 h82 h113 h116 h122 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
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
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2292840 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3522,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z825 1),(R Z4145 u43 43),(R u1 Z825 1),(R u1 Z825 1)⟩,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),Z2439⟩,⟨⟨(R u71 Z319 71),Z3912,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1058,(R u37 Z1882 37),Z2757⟩,⟨⟨Z496,Z3987,Z496,Z496⟩,Z1224,Z2117,(R (R Z2911 u116 116) u128 128)⟩,⟨⟨Z702,Z4063,Z702,Z702⟩,Z1437,(R u101 Z2313 101),(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u50 Z883 50),Z1659,(R Z2482 u128 128)⟩,⟨⟨(R u7 Z343 7),Z3931,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1128 u82 82),(R u37 Z1909 37),Z2788⟩,⟨⟨Z551,Z4005,Z551,Z551⟩,(R u121 Z1265 121),(R Z2168 u122 122),(R u121 Z3027 121)⟩,⟨⟨(R u71 Z746 71),Z4083,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1495,Z2345,Z3317⟩⟩,⟨⟨⟨Z158,Z3743,Z158,Z158⟩,Z948,Z1734,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u1 Z402 1),Z3948,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1177,(R u37 (R u7 Z1971 7) 37),Z2817⟩,⟨⟨Z593,Z4025,Z593,Z593⟩,(R (R Z1339 u82 82) u122 122),Z2257,(R u57 Z3106 57)⟩,⟨⟨Z774,Z4102,Z774,Z774⟩,Z1538,Z2369,Z3373⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3896,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2646 u113 113)⟩,⟨⟨Z458,Z3968,Z458,Z458⟩,Z1201,Z2049,Z2862⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4043,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1393,Z2273,(R u121 Z3144 121)⟩,⟨⟨Z798,Z4123,Z798,Z798⟩,Z1586,Z2392,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3547,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u50 Z868 50),Z4160,(R u50 Z868 50),(R u50 Z868 50)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2457 u44 44) u176 176)⟩,⟨⟨(R u71 Z328 71),Z3916,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1076,(R u101 Z1889 101),(R u50 Z2764 50)⟩,⟨⟨(R Z519 u43 43),(R Z3991 u43 43),(R Z519 u43 43),(R Z519 u43 43)⟩,Z1228,Z2135,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z710 7),Z4067,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1442,Z2329,(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3666,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z918,(R u37 (R u1 Z1678 1) 37),(R Z2486 u128 128)⟩,⟨⟨(R u71 Z364 71),Z3936,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1139 7),(R Z1931 u166 166),Z2799⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z4009 u43 43),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1288,Z2218,(R u121 Z3037 121)⟩,⟨⟨Z758,(R Z4087 u43 43),Z758,Z758⟩,Z1499,Z2349,Z3322⟩⟩,⟨⟨⟨Z162,Z3754,Z162,Z162⟩,(R Z964 u81 81),Z1765,Z2607⟩,⟨⟨Z443,(R Z3952 u43 43),Z443,Z443⟩,Z1186,(R u101 (R u71 Z1997 71) 101),Z2832⟩,⟨⟨Z597,Z4030,Z597,Z597⟩,(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),Z2261,(R u57 Z3116 57)⟩,⟨⟨Z778,Z4107,Z778,Z778⟩,Z1542,Z2373,Z3384⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3900,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R (R Z1018 u82 82) u116 116),Z1848,(R u37 Z2710 37)⟩,⟨⟨Z462,Z3973,Z462,Z462⟩,Z1205,Z2055,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R Z676 u30 30) u142 142),Z4049,(R (R Z676 u30 30) u142 142),(R (R Z676 u30 30) u142 142)⟩,Z1424,(R u37 Z2278 37),Z3166⟩,⟨⟨Z802,Z4130,Z802,Z802⟩,Z1591,Z2411,Z3449⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3613,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,Z4165,Z875,Z875⟩,Z1638,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z334,Z3921,Z334,Z334⟩,Z1089,(R u101 Z1895 101),Z2768⟩,⟨⟨Z538,Z3997,Z538,Z538⟩,(R u57 Z1242 57),(R (R Z2142 u58 58) u170 170),(R u121 Z2935 121)⟩,⟨⟨(R u7 Z723 7),Z4072,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1447,Z2335,Z3252⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3690,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z924,Z1712,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u71 Z368 71),Z3940,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1163 71),(R u101 Z1935 101),(R Z2805 u114 114)⟩,⟨⟨Z575,Z4015,Z575,Z575⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2222,(R u121 Z3041 121)⟩,⟨⟨Z764,Z4093,Z764,Z764⟩,Z1530,Z2358,Z3327⟩⟩,⟨⟨⟨Z185,Z3823,Z185,Z185⟩,Z971,Z1813,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z450,Z3960,Z450,Z450⟩,Z1193,Z2022,Z2837⟩,⟨⟨Z609,Z4035,Z609,Z609⟩,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2265,(R u57 Z3124 57)⟩,⟨⟨Z787,Z4112,Z787,Z787⟩,Z1546,Z2377,Z3390⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3904,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1022 u82 82) u116 116),(R Z1865 u116 116),(R Z2722 u181 181)⟩,⟨⟨Z482,Z3979,Z482,Z482⟩,Z1212,Z2060,Z2888⟩,⟨⟨Z687,Z4053,Z687,Z687⟩,Z1428,(R u37 Z2287 37),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨⟨Z806,Z4135,Z806,Z806⟩,Z1597,Z2420,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3639,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u50 Z879 50),(R Z1655 u128 128),Z2470⟩,⟨⟨(R u7 Z339 7),Z3925,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1118,(R u101 (R Z1904 u69 69) 101),(R u50 Z2772 50)⟩,⟨⟨(R Z545 u73 73),Z4001,(R Z545 u73 73),(R Z545 u73 73)⟩,(R u57 Z1250 57),Z2161,(R u121 Z2941 121)⟩,⟨⟨(R u71 Z739 71),Z4078,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1472 u30 30) u157 157),Z2341,(R Z3260 u128 128)⟩⟩,⟨⟨⟨Z152,Z3699,Z152,Z152⟩,Z935,Z1727,(R u50 Z2548 50)⟩,⟨⟨(R u1 Z392 1),Z3944,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1171 71),(R u101 Z1939 101),Z2810⟩,⟨⟨Z582,Z4019,Z582,Z582⟩,Z1320,Z2253,(R (R Z3101 u122 122) u128 128)⟩,⟨⟨Z770,Z4098,Z770,Z770⟩,Z1534,Z2365,Z3353⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3866,(R Z189 u66 66),(R Z189 u66 66)⟩,(R (R Z991 u28 28) u148 148),Z1819,(R (R Z2642 u113 113) u116 116)⟩,⟨⟨Z454,Z3964,Z454,Z454⟩,Z1197,Z2031,Z2850⟩,⟨⟨Z628,Z4039,Z628,Z628⟩,Z1389,Z2269,(R u121 Z3137 121)⟩,⟨⟨Z794,(R Z4116 u43 43),Z794,Z794⟩,Z1582,Z2381,Z3417⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3908,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1034,(R Z1869 u116 116),(R Z2748 u113 113)⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z3983,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,Z1219,(R Z2086 u43 43),(R (R Z2907 u116 116) u128 128)⟩,⟨⟨Z696,(R Z4057 u43 43),Z696,Z696⟩,Z1432,(R u101 Z2304 101),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u1 Z817 1),(R Z4140 u43 43),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1604,Z2432,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z833 u145 145),(R Z4146 u43 43),(R Z833 u145 145),(R Z833 u145 145)⟩,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),Z2444⟩,⟨⟨(R u71 Z320 71),Z3913,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1072 u69 69) u81 81),(R u37 Z1883 37),(R u50 Z2758 50)⟩,⟨⟨Z499,Z3988,Z499,Z499⟩,Z1225,Z2122,(R u57 Z2923 57)⟩,⟨⟨Z704,Z4064,Z704,Z704⟩,Z1438,(R u101 Z2316 101),Z3211⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u50 Z884 50),(R u37 (R u1 Z1666 1) 37),Z2483⟩,⟨⟨(R u7 Z344 7),Z3932,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1129,(R u37 Z1910 37),Z2793⟩,⟨⟨Z557,Z4006,Z557,Z557⟩,(R u121 Z1268 121),(R Z2169 u122 122),(R u121 Z3028 121)⟩,⟨⟨(R u71 Z748 71),Z4084,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1496,Z2346,Z3318⟩⟩,⟨⟨⟨Z159,Z3746,Z159,Z159⟩,Z950,Z1749,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R Z410 u137 137),Z3949,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1182,(R u37 (R u7 Z1973 7) 37),Z2824⟩,⟨⟨Z594,(R Z4026 u43 43),Z594,Z594⟩,(R (R Z1340 u82 82) u122 122),Z2258,(R u57 Z3110 57)⟩,⟨⟨Z775,Z4103,Z775,Z775⟩,Z1539,Z2370,Z3375⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3897,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1002,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2700⟩,⟨⟨Z459,Z3969,Z459,Z459⟩,Z1202,Z2051,Z2863⟩,⟨⟨Z652,Z4046,Z652,Z652⟩,Z1421,Z2274,(R u121 Z3149 121)⟩,⟨⟨Z799,Z4124,Z799,Z799⟩,Z1588,(R Z2404 u43 43),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3548,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z869,Z4162,Z869,Z869⟩,Z1634,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z330 71),Z3918,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1077,(R u101 Z1890 101),(R u50 Z2765 50)⟩,⟨⟨Z525,Z3992,Z525,Z525⟩,Z1231,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z714 7),Z4068,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1444,Z2330,(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3668,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z919,(R u101 (R u65 Z1692 65) 101),(R Z2487 u128 128)⟩,⟨⟨(R u71 Z365 71),Z3937,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1145 7),(R u101 Z1932 101),(R Z2800 u114 114)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4010,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,Z1296,Z2219,(R u121 Z3038 121)⟩,⟨⟨Z759,(R Z4088 u43 43),Z759,Z759⟩,Z1527,Z2353,Z3323⟩⟩,⟨⟨⟨Z163,Z3756,Z163,Z163⟩,(R Z966 u81 81),(R Z1787 u43 43),Z2613⟩,⟨⟨Z444,Z3956,Z444,Z444⟩,Z1187,(R u101 (R u71 Z1999 71) 101),Z2833⟩,⟨⟨Z598,Z4032,Z598,Z598⟩,(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),Z2262,(R u57 Z3117 57)⟩,⟨⟨Z780,Z4109,Z780,Z780⟩,Z1543,Z2374,Z3385⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3901,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R (R Z1019 u82 82) u116 116),Z1849,(R u37 Z2712 37)⟩,⟨⟨Z465,Z3975,Z465,Z465⟩,Z1206,Z2056,(R (R Z2882 u52 52) u184 184)⟩,⟨⟨Z680,Z4050,Z680,Z680⟩,Z1425,(R u37 Z2281 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z803,Z4131,Z803,Z803⟩,Z1592,Z2414,Z3469⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3632,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,⟨Z876,Z4167,Z876,Z876⟩,Z1649,Z2462⟩,⟨⟨(R u7 Z335 7),Z3922,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1099 u150 150),(R u101 Z1898 101),Z2769⟩,⟨⟨(R Z540 u73 73),Z3998,(R Z540 u73 73),(R Z540 u73 73)⟩,(R u57 Z1244 57),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2937 121)⟩,⟨⟨(R (R Z728 u31 31) u143 143),Z4074,(R (R Z728 u31 31) u143 143),(R (R Z728 u31 31) u143 143)⟩,(R (R (R Z1469 u30 30) u31 31) u157 157),Z2336,Z3257⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3691,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z926,Z1723,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z370 71),Z3941,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1165 71),(R u101 Z1936 101),Z2806⟩,⟨⟨Z576,Z4016,Z576,Z576⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2250,Z3052⟩,⟨⟨Z765,Z4094,Z765,Z765⟩,Z1531,Z2359,Z3328⟩⟩,⟨⟨⟨Z186,Z3824,Z186,Z186⟩,Z973,Z1814,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z451,Z3961,Z451,Z451⟩,Z1194,Z2025,Z2839⟩,⟨⟨(R Z621 u5 5),Z4036,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1381,Z2266,Z3129⟩,⟨⟨Z788,Z4113,Z788,Z788⟩,Z1551,Z2378,Z3412⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3905,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1025,Z1866,(R u101 Z2729 101)⟩,⟨⟨Z485,Z3980,Z485,Z485⟩,Z1213,Z2064,Z2889⟩,⟨⟨Z691,Z4054,Z691,Z691⟩,Z1429,(R u37 Z2290 37),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z808,Z4136,Z808,Z808⟩,Z1598,Z2421,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3644,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u50 Z880 50),(R Z1656 u128 128),Z2472⟩,⟨⟨(R u7 Z340 7),Z3926,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1123 u82 82),(R u37 Z1906 37),Z2773⟩,⟨⟨Z546,Z4002,Z546,Z546⟩,(R u57 Z1251 57),(R Z2164 u122 122),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z740 71),Z4079,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R Z1473 u31 31) u157 157),Z2342,(R Z3261 u128 128)⟩⟩,⟨⟨⟨Z155,Z3701,Z155,Z155⟩,Z938,(R u50 Z1728 50),(R u50 Z2551 50)⟩,⟨⟨(R u1 Z395 1),Z3945,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u71 Z1172 71),(R u101 Z1940 101),Z2811⟩,⟨⟨Z583,Z4020,Z583,Z583⟩,(R (R Z1336 u82 82) u122 122),Z2254,(R (R Z3102 u116 116) u122 122)⟩,⟨⟨Z771,Z4099,Z771,Z771⟩,Z1535,Z2366,Z3357⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3867,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),Z1822,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨Z455,Z3965,Z455,Z455⟩,Z1198,Z2033,Z2855⟩,⟨⟨Z635,Z4040,Z635,Z635⟩,Z1390,Z2270,(R u121 Z3138 121)⟩,⟨⟨Z795,(R Z4117 u43 43),Z795,Z795⟩,Z1583,Z2382,Z3420⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3909,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1046 u5 5),(R Z1870 u116 116),Z2753⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z3984,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,Z1221,(R u121 Z2093 121),(R Z2908 u116 116)⟩,⟨⟨Z697,Z4058,Z697,Z697⟩,Z1433,(R u101 Z2307 101),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u1 Z819 1),(R Z4142 u43 43),(R u1 Z819 1),(R u1 Z819 1)⟩,Z1605,Z2434,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3545,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z865,Z4148,Z865,Z865⟩,(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),Z2450⟩,⟨⟨(R u71 Z321 71),Z3914,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1074 u69 69) u81 81),(R u37 Z1885 37),(R u50 Z2760 50)⟩,⟨⟨Z505,Z3989,Z505,Z505⟩,Z1226,Z2124,(R u57 Z2924 57)⟩,⟨⟨Z705,Z4065,Z705,Z705⟩,Z1439,(R u101 Z2317 101),Z3225⟩⟩,⟨⟨⟨Z88,Z3663,Z88,Z88⟩,Z885,(R u37 (R u1 Z1672 1) 37),(R Z2484 u128 128)⟩,⟨⟨(R Z360 u136 136),Z3934,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u7 Z1132 7),(R u37 Z1911 37),Z2794⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4007,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u121 Z1274 121),Z2197,(R u121 Z3029 121)⟩,⟨⟨(R u71 Z749 71),Z4085,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1497,Z2347,Z3319⟩⟩,⟨⟨⟨Z160,Z3752,Z160,Z160⟩,Z952,(R (R Z1761 u66 66) u114 114),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z440,Z3950,Z440,Z440⟩,Z1183,(R u37 (R u7 Z1974 7) 37),Z2829⟩,⟨⟨Z595,Z4027,Z595,Z595⟩,Z1341,Z2259,(R u57 Z3111 57)⟩,⟨⟨Z776,Z4105,Z776,Z776⟩,Z1540,Z2371,Z3380⟩⟩,⟨⟨⟨Z287,Z3898,Z287,Z287⟩,Z1004,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u37 Z2703 37)⟩,⟨⟨Z460,Z3971,Z460,Z460⟩,Z1203,Z2052,Z2869⟩,⟨⟨Z656,Z4047,Z656,Z656⟩,Z1422,Z2275,(R u121 Z3150 121)⟩,⟨⟨Z800,Z4125,Z800,Z800⟩,Z1589,(R Z2408 u43 43),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3550,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u50 Z871 50),Z4163,(R u50 Z871 50),(R u50 Z871 50)⟩,Z1635,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u71 Z331 71),Z3919,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1080,(R u101 Z1891 101),(R u50 Z2766 50)⟩,⟨⟨Z526,Z3995,Z526,Z526⟩,Z1235,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z716 7),Z4070,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1445,Z2332,(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3670,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z921,(R u101 (R u65 Z1698 65) 101),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u71 Z366 71),Z3938,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1148 7),(R u101 Z1933 101),(R Z2801 u114 114)⟩,⟨⟨Z573,Z4012,Z573,Z573⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2220,(R u121 Z3039 121)⟩,⟨⟨Z761,Z4089,Z761,Z761⟩,Z1528,Z2354,Z3324⟩⟩,⟨⟨⟨Z164,Z3757,Z164,Z164⟩,(R Z969 u81 81),(R Z1791 u43 43),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z446,Z3957,Z446,Z446⟩,Z1189,(R u101 (R u71 Z2000 71) 101),Z2834⟩,⟨⟨Z599,Z4033,Z599,Z599⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2263,(R u57 Z3118 57)⟩,⟨⟨Z782,Z4110,Z782,Z782⟩,Z1544,Z2375,Z3386⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3902,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R Z1020 u82 82) u116 116),Z1851,(R u37 Z2714 37)⟩,⟨⟨Z478,Z3976,Z478,Z478⟩,Z1209,Z2057,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z682,Z4051,Z682,Z682⟩,Z1426,(R u37 Z2284 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z804,(R Z4132 u43 43),Z804,Z804⟩,Z1594,Z2415,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3633,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u50 Z877 50),Z1653,Z2465⟩,⟨⟨(R u7 Z336 7),(R Z3923 u43 43),(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1102 u30 30) u150 150),(R u101 Z1899 101),(R u50 Z2770 50)⟩,⟨⟨(R Z541 u73 73),Z3999,(R Z541 u73 73),(R Z541 u73 73)⟩,(R u57 Z1245 57),Z2150,(R u121 Z2938 121)⟩,⟨⟨(R u71 Z733 71),Z4075,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R (R Z1470 u30 30) u31 31) u157 157),Z2339,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3694,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z928,(R u50 Z1724 50),(R u57 Z2503 57)⟩,⟨⟨Z386,Z3942,Z386,Z386⟩,(R u71 Z1167 71),(R u101 Z1937 101),Z2807⟩,⟨⟨Z577,Z4017,Z577,Z577⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2251,(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨Z768,Z4095,Z768,Z768⟩,Z1532,Z2361,Z3351⟩⟩,⟨⟨⟨Z187,Z3825,Z187,Z187⟩,Z976,Z1817,Z2639⟩,⟨⟨Z452,Z3962,Z452,Z452⟩,Z1195,Z2028,Z2841⟩,⟨⟨(R Z623 u5 5),Z4037,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1384,Z2267,(R u121 Z3132 121)⟩,⟨⟨Z790,Z4114,Z790,Z790⟩,Z1580,Z2379,Z3413⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3906,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1028,(R Z1867 u116 116),(R u101 Z2736 101)⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z3981,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1215,(R u57 Z2070 57),Z2895⟩,⟨⟨Z693,Z4055,Z693,Z693⟩,Z1430,(R u37 Z2291 37),Z3192⟩,⟨⟨Z809,Z4137,Z809,Z809⟩,Z1600,Z2427,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3645,(R u1 Z40 1),(R u1 Z40 1)⟩,Z881,(R Z1657 u128 128),Z2474⟩,⟨⟨(R u7 Z341 7),Z3929,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1124 u82 82),(R u37 Z1907 37),Z2781⟩,⟨⟨Z547,Z4003,Z547,Z547⟩,(R u57 Z1253 57),(R Z2166 u122 122),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨(R u71 Z742 71),Z4080,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1487,Z2343,(R Z3262 u128 128)⟩⟩,⟨⟨⟨Z156,Z3703,Z156,Z156⟩,Z940,(R u50 Z1729 50),(R u50 Z2560 50)⟩,⟨⟨(R u1 Z396 1),Z3946,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1174 71),Z1958,Z2813⟩,⟨⟨Z588,Z4021,Z588,Z588⟩,(R Z1337 u122 122),Z2255,(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨Z772,Z4100,Z772,Z772⟩,Z1536,Z2367,Z3359⟩⟩,⟨⟨⟨Z261,Z3868,Z261,Z261⟩,(R (R (R Z994 u28 28) u52 52) u148 148),Z1831,(R (R Z2644 u113 113) u116 116)⟩,⟨⟨Z456,Z3966,Z456,Z456⟩,Z1199,Z2034,Z2856⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4041,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z1391,Z2271,(R u121 Z3142 121)⟩,⟨⟨Z796,Z4118,Z796,Z796⟩,Z1584,Z2385,Z3424⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3910,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1049 u5 5),(R u37 Z1874 37),(R u50 Z2754 50)⟩,⟨⟨Z493,Z3985,Z493,Z493⟩,Z1222,(R u121 Z2096 121),(R Z2909 u128 128)⟩,⟨⟨Z699,Z4060,Z699,Z699⟩,Z1434,(R u101 Z2310 101),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u1 Z821 1),(R Z4143 u43 43),(R u1 Z821 1),(R u1 Z821 1)⟩,Z1606,Z2435,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3546,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z866,Z4151,Z866,Z866⟩,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z327 71),Z3915,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1075 u69 69) u81 81),(R u37 (R Z1888 u5 5) 37),Z2762⟩,⟨⟨(R Z515 u43 43),Z3990,(R Z515 u43 43),(R Z515 u43 43)⟩,Z1227,Z2126,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z707 7),Z4066,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1440,Z2325,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3665,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z917,(R u37 (R u1 Z1677 1) 37),(R Z2485 u128 128)⟩,⟨⟨(R u71 Z362 71),Z3935,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1135 7),(R u37 Z1913 37),Z2795⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4008,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R (R Z1282 u73 73) u81 81),Z2217,(R u121 Z3036 121)⟩,⟨⟨(R u71 Z751 71),Z4086,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1498,Z2348,Z3321⟩⟩,⟨⟨⟨Z161,Z3753,Z161,Z161⟩,Z961,(R (R Z1763 u66 66) u114 114),Z2594⟩,⟨⟨Z441,Z3951,Z441,Z441⟩,Z1184,(R u101 (R u71 Z1988 71) 101),Z2830⟩,⟨⟨Z596,Z4029,Z596,Z596⟩,Z1355,Z2260,(R u57 Z3112 57)⟩,⟨⟨Z777,(R Z4106 u43 43),Z777,Z777⟩,Z1541,Z2372,Z3382⟩⟩,⟨⟨⟨Z293,Z3899,Z293,Z293⟩,(R Z1017 u82 82),Z1846,(R u37 Z2706 37)⟩,⟨⟨Z461,(R Z3972 u43 43),Z461,Z461⟩,Z1204,Z2054,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z674 u142 142),Z4048,(R Z674 u142 142),(R Z674 u142 142)⟩,Z1423,Z2276,Z3158⟩,⟨⟨Z801,Z4128,Z801,Z801⟩,Z1590,Z2409,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3551,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u50 Z873 50),Z4164,(R u50 Z873 50),(R u50 Z873 50)⟩,Z1637,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3920,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1083,(R u101 Z1892 101),Z2767⟩,⟨⟨Z529,Z3996,Z529,Z529⟩,(R u57 Z1239 57),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u7 Z720 7),(R Z4071 u43 43),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1446,Z2333,Z3251⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3689,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z922,(R u101 (R u65 Z1703 65) 101),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u71 Z367 71),Z3939,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1161 71),(R u101 Z1934 101),(R Z2802 u114 114)⟩,⟨⟨Z574,Z4013,Z574,Z574⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2221,(R u121 Z3040 121)⟩,⟨⟨Z762,Z4090,Z762,Z762⟩,Z1529,Z2356,Z3325⟩⟩,⟨⟨⟨Z184,Z3820,Z184,Z184⟩,Z970,Z1799,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z447,Z3958,Z447,Z447⟩,Z1191,Z2011,Z2836⟩,⟨⟨Z605,Z4034,Z605,Z605⟩,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),Z2264,(R u57 Z3123 57)⟩,⟨⟨Z785,Z4111,Z785,Z785⟩,Z1545,Z2376,Z3388⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3903,(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z1021 u116 116),Z1857,(R u37 Z2716 37)⟩,⟨⟨Z479,Z3978,Z479,Z479⟩,Z1210,Z2059,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z685,Z4052,Z685,Z685⟩,Z1427,(R u37 Z2285 37),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z805,Z4133,Z805,Z805⟩,Z1595,Z2418,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3635,(R u1 Z37 1),(R u1 Z37 1)⟩,Z878,(R Z1654 u128 128),Z2468⟩,⟨⟨(R u7 Z338 7),(R Z3924 u43 43),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1105,(R u101 Z1901 101),(R u50 Z2771 50)⟩,⟨⟨Z544,Z4000,Z544,Z544⟩,(R u57 Z1248 57),Z2156,(R u121 Z2940 121)⟩,⟨⟨(R u71 Z736 71),Z4077,(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R (R Z1471 u30 30) u31 31) u157 157),Z2340,(R Z3259 u128 128)⟩⟩,⟨⟨⟨Z141,Z3696,Z141,Z141⟩,Z932,(R u50 Z1726 50),(R u50 Z2547 50)⟩,⟨⟨(R u1 Z389 1),Z3943,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1169 71),(R u101 Z1938 101),Z2808⟩,⟨⟨Z579,Z4018,Z579,Z579⟩,Z1317,Z2252,(R (R (R Z3100 u116 116) u122 122) u128 128)⟩,⟨⟨Z769,Z4096,Z769,Z769⟩,Z1533,Z2362,Z3352⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3854,(R Z188 u66 66),(R Z188 u66 66)⟩,Z982,Z1818,(R (R Z2641 u113 113) u116 116)⟩,⟨⟨Z453,Z3963,Z453,Z453⟩,Z1196,Z2029,Z2843⟩,⟨⟨(R Z625 u5 5),Z4038,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1388,Z2268,(R u121 Z3136 121)⟩,⟨⟨Z791,Z4115,Z791,Z791⟩,Z1581,Z2380,Z3415⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3907,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1032,(R Z1868 u116 116),(R u101 Z2742 101)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z3982,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1217,(R u57 Z2074 57),(R (R Z2906 u116 116) u128 128)⟩,⟨⟨Z694,Z4056,Z694,Z694⟩,Z1431,(R Z2299 u173 173),Z3193⟩,⟨⟨(R u1 Z814 1),Z4138,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1603,Z2430,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3647,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u50 Z882 50),(R Z1658 u128 128),Z2479⟩,⟨⟨(R u7 Z342 7),Z3930,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1126,(R u37 Z1908 37),Z2783⟩,⟨⟨Z548,Z4004,Z548,Z548⟩,(R u57 Z1254 57),(R Z2167 u122 122),(R u121 Z3026 121)⟩,⟨⟨(R u71 Z745 71),Z4082,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1494,Z2344,Z3263⟩⟩,⟨⟨⟨Z157,Z3742,Z157,Z157⟩,Z943,(R u50 Z1732 50),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u1 Z398 1),Z3947,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1175 71),(R u37 (R u7 Z1962 7) 37),Z2815⟩,⟨⟨Z591,Z4022,Z591,Z591⟩,(R (R Z1338 u82 82) u122 122),Z2256,Z3105⟩,⟨⟨Z773,Z4101,Z773,Z773⟩,Z1537,Z2368,Z3372⟩⟩,⟨⟨⟨Z267,Z3895,Z267,Z267⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2645 u116 116)⟩,⟨⟨Z457,Z3967,Z457,Z457⟩,Z1200,Z2035,Z2859⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R Z4042 u43 43),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1392,Z2272,(R u121 Z3143 121)⟩,⟨⟨Z797,Z4122,Z797,Z797⟩,Z1585,Z2386,Z3425⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3911,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1051,(R u37 Z1880 37),Z2755⟩,⟨⟨Z494,Z3986,Z494,Z494⟩,Z1223,(R u121 Z2102 121),(R (R Z2910 u116 116) u128 128)⟩,⟨⟨Z701,Z4061,Z701,Z701⟩,Z1436,(R u101 Z2311 101),(R Z3209 u122 122)⟩,⟨⟨(R u1 Z823 1),(R Z4144 u43 43),(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R (R (R Z1627 u28 28) u30 30) u31 31) u160 160),Z2437,Z3506⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
