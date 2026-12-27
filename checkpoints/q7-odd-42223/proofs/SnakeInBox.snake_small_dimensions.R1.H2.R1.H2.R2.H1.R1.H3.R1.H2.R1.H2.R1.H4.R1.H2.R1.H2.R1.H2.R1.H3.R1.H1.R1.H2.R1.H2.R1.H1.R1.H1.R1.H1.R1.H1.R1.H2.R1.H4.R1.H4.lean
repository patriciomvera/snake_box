import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2438522 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126455112319016) (lf 57349) (lf 57349)) (lf 26940786647049) (lf 14430150867) (lf 508967238281003056)) (node (node (lf 1187975) (lf 14362001487) (lf 1187975) (lf 1187975)) (lf 62125695688749) (lf 16846119067) (lf 2072801)) (node (lf 711652314142883974) (lf 68723570860077) (lf 7181475939) (lf 3178813)) (node (lf 3468267126628559306774) (lf 745549) (lf 15906726059) (lf 1105992))) (node (node (node (lf 2483134469) (lf 136350985551916) (lf 2483134469) (lf 2483134469)) (lf 96218878664867) (lf 50583239688212) (lf 1728691)) (node (node (lf 5436219409) (lf 125358553464916) (lf 5436219409) (lf 5436219409)) (lf 483379) (lf 51132995575837) (lf 3178761)) (node (lf 7969822190145161560200) (lf 12819325087) (lf 15839568068) (lf 3260747)) (node (lf 10805829789) (lf 1053962173398220994) (lf 68726792429645) (lf 16643981319))) (node (node (node (lf 22541666164741) (lf 1597512) (lf 22541666164741) (lf 22541666164741)) (lf 59927477755949) (lf 51682885550102) (lf 8255135803)) (node (node (lf 12013756563) (lf 126459138850916) (lf 12013756563) (lf 12013756563)) (lf 4228276263) (lf 139103053717709) (lf 3211543)) (node (lf 981886983952621714) (lf 1613893) (lf 130857387475110) (lf 3244383)) (node (lf 11476983971) (lf 14832738445) (lf 139104396091565) (lf 125354526933016))) (node (node (node (lf 9887797112474236461060) (lf 16643981379) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1433647) (lf 1008925627905638552) (lf 68726725247036)) (node (lf 117108525670547) (lf 16711622809) (lf 6376087583) (lf 3309861)) (node (lf 88521223348365) (lf 56630687899719) (lf 66527500738633) (lf 3187075)) (node (lf 3154452519) (lf 62128917192777) (lf 62129856897071) (lf 125354795368476)))) (node (node (node (node (lf 286739) (lf 102266124582956) (lf 286739) (lf 286739)) (lf 468400752277356552) (lf 14430134419) (lf 1007715)) (node (node (lf 1695903) (lf 15301640271) (lf 1695903) (lf 1695903)) (lf 62125695672337) (lf 68725987057755) (lf 138555110064352)) (node (lf 13745439023113) (lf 1423205656064114732) (lf 7181459491) (lf 3309885)) (node (lf 14966579355) (lf 876611) (lf 62129722712165) (lf 14227767303))) (node (node (node (lf 2508919334607006007301) (lf 12482838586) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 129205167038635) (lf 121510330671253) (lf 16577781975)) (node (node (lf 1204243) (lf 138552693194836) (lf 1204243) (lf 1204243)) (lf 3959840787) (lf 105181121531399715726917660) (lf 3178765)) (node (lf 10404224882845128286226) (lf 1515697) (lf 15839568068) (lf 3211601)) (node (lf 15100813469) (lf 7315529805) (lf 110016382146554406048989228) (lf 85772107743256))) (node (node (node (lf 40133852274697) (lf 14227767363) (lf 40133852274697) (lf 40133852274697)) (lf 3984712917445207425036) (lf 9076770979996205891734) (lf 16846250171)) (node (node (lf 15944596496403) (lf 131956831289446) (lf 15944596496403) (lf 15944596496403)) (lf 4161159206) (lf 9298167940976811344076) (lf 3195163)) (node (lf 33537319477269) (lf 46734143692805) (lf 66527500755045) (lf 3195235)) (node (lf 24741763391523) (lf 647239) (lf 130307497500845) (lf 138548666662936))) (node (node (node (lf 112160656195725) (lf 647240) (lf 112160656195725) (lf 112160656195725)) (lf 4228243499) (lf 1794139) (lf 139105000063196)) (node (lf 14295441557) (lf 34638710399003) (lf 1008928926708908190) (lf 3326247)) (node (lf 990879889489084556) (lf 963883583311200390) (lf 66528037642281) (lf 10469212167)) (node (lf 6912598055) (lf 101553310987325458780586000) (lf 7449927727) (lf 138548935098396)))) (node (node (node (node (lf 1335443) (lf 11543371820) (lf 1335443) (lf 1335443)) (lf 101166882300040) (lf 51132995625029) (lf 811059)) (node (node (lf 1140957193) (lf 16107044943) (lf 1140957193) (lf 1140957193)) (lf 11879702701) (lf 68725718605853) (lf 3219847)) (node (lf 13745371906056) (lf 4228341807) (lf 59930162520101) (lf 3195205)) (node (lf 53328528793629) (lf 1679555) (lf 59930565189677) (lf 15033171975))) (node (node (node (lf 319495) (lf 117660227125306) (lf 319495) (lf 319495)) (lf 1053937981860438178) (lf 990909030104334484) (lf 2056315)) (node (node (lf 1812127763) (lf 131955757547606) (lf 1812127763) (lf 1812127763)) (lf 12550824099) (lf 139103053766869) (lf 3211535)) (node (lf 102815008792731) (lf 1597507) (lf 61029808365639) (lf 3227987)) (node (lf 1335331) (lf 7315628109) (lf 132507057873069) (lf 10201096216))) (node (node (node (lf 79791760533807327459983364) (lf 15033172035) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 97318390292621) (lf 136903762043093) (lf 68727732019293)) (node (node (lf 46731190542357) (lf 138554572243056) (lf 46731190542357) (lf 46731190542357)) (lf 34088216215574) (lf 1826911) (lf 3178785)) (node (lf 2213753419977885646860) (lf 55531042021381) (lf 62129454243913) (lf 3260781)) (node (lf 55528357437477) (lf 1695943) (lf 8855504637150434525356) (lf 10469531676))) (node (node (node (lf 253969) (lf 15033172040) (lf 253969) (lf 253969)) (lf 7449600047) (lf 6107586587) (lf 8188182622)) (node (lf 17044108140563) (lf 4501284809600976371738) (lf 53332555735073) (lf 3260715)) (node (lf 2214846487) (lf 44535120453641) (lf 7449976939) (lf 11543085063)) (node (lf 127005338427555) (lf 1080978823360118928) (lf 1080995317913600174) (lf 13087604776)))) (node (node (node (node (lf 872488965) (lf 123156845821996) (lf 872488965) (lf 872488965)) (lf 10994520702001000833058) (lf 50583239802948) (lf 2023635)) (node (node (lf 3288473609) (lf 16912449615) (lf 3288473609) (lf 3288473609)) (lf 16174686381) (lf 68725987057741) (lf 3285391)) (node (lf 6789122479188201341064) (lf 4228341791) (lf 486445941139456036) (lf 3342663)) (node (lf 53328528777233) (lf 1925327) (lf 62129722662957) (lf 15435874311))) (node (node (node (lf 1368199) (lf 131953878499386) (lf 1368199) (lf 1368199)) (lf 59926403964965) (lf 52232641372183) (lf 8389615675)) (node (node (lf 10403094675) (lf 126458870415456) (lf 10403094675) (lf 10403094675)) (lf 12349489300) (lf 123709890928797) (lf 3326223)) (node (lf 120409073901723) (lf 811075) (lf 468430992672604198) (lf 3195229)) (node (lf 2886000675) (lf 14832738501) (lf 139104396091621) (lf 13892780056))) (node (node (node (lf 1155085) (lf 15435874371) (lf 1155085) (lf 1155085)) (lf 129754184655018) (lf 123709622493337) (lf 68727664902236)) (node (lf 10182981046450943836164) (lf 12416524441) (lf 53332690001951) (lf 3326241)) (node (lf 3394471143134332092428) (lf 125908377247941) (lf 57731273269289) (lf 3285391)) (node (lf 10773348923200854310916) (lf 62127843418185) (lf 1957999) (lf 13892812828))) (node (node (node (lf 385055) (lf 16643981384) (lf 385055) (lf 385055)) (lf 16040452263) (lf 16846135515) (lf 67077592039486)) (node (lf 5838675991) (lf 1126004372998078618) (lf 53332488618016) (lf 3211569)) (node (lf 6375596059) (lf 468414498119122952) (lf 7181459499) (lf 1597447)) (node (lf 1384489) (lf 5704933395) (lf 62129856946225) (lf 116559507521576))))) (node (node (node (node (node (lf 155653) (lf 131952670539816) (lf 155653) (lf 155653)) (lf 468400752277372964) (lf 14698586323) (lf 508967238012370992)) (node (node (lf 1695889) (lf 14362992726) (lf 1695889) (lf 1695889)) (lf 62125695688745) (lf 9224371956933029675162) (lf 2040049)) (node (lf 963857191810515078) (lf 68723570860061) (lf 6778806307) (lf 3195197)) (node (lf 12819112095) (lf 876621) (lf 16040943787) (lf 1695751))) (node (node (node (lf 2483200005) (lf 138550008840236) (lf 2483200005) (lf 2483200005)) (lf 102816082665643) (lf 117112149942421) (lf 137455463973042)) (node (node (lf 2951695242168969035784) (lf 126458065109076) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 417827) (lf 68725718556701) (lf 3211529)) (node (lf 1269787) (lf 105015844126878) (lf 1933541) (lf 3293515)) (node (lf 10805829785) (lf 1679437) (lf 68726792429613) (lf 16644104312))) (node (node (node (lf 40133852209157) (lf 1695811) (lf 40133852209157) (lf 40133852209157)) (lf 59927477723173) (lf 9076798002144061571270) (lf 16980599019)) (node (node (lf 14161240211) (lf 131956697071716) (lf 14161240211) (lf 14161240211)) (lf 4228276247) (lf 121510330736797) (lf 3277079)) (node (lf 1286173) (lf 46734412161093) (lf 135255433986214) (lf 3277151)) (node (lf 12013854883) (lf 15906480269) (lf 132507057627309) (lf 126454038577176))) (node (node (node (lf 9887797121270329483268) (lf 16644595832) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288719399) (lf 1117012018962530456) (lf 16980599021)) (node (lf 14295408787) (lf 136901614182553) (lf 6376054815) (lf 3326245)) (node (lf 121506572181645) (lf 98530627489893313900199942) (lf 66527500738601) (lf 3219847)) (node (lf 56628003282983) (lf 53331750363153) (lf 7584210991) (lf 126454307012636)))) (node (node (node (node (lf 9518817198302440767492) (lf 11543273516) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 828759099802173576) (lf 14698569875) (lf 1007699)) (node (node (lf 1695919) (lf 15302516836) (lf 1695919) (lf 1695919)) (lf 62125695639569) (lf 53332555816989) (lf 3162371)) (node (lf 18143619768329) (lf 1423205656064114716) (lf 106993846205060452603936802) (lf 3326269)) (node (lf 14966579351) (lf 876635) (lf 68727060930667) (lf 14228185172))) (node (node (node (lf 1105927) (lf 12482895930) (lf 1105927) (lf 1105927)) (lf 102816082649251) (lf 990910679573217476) (lf 136356019618006)) (node (node (lf 1543675923) (lf 123159664394326) (lf 1543675923) (lf 1543675923)) (lf 1532083) (lf 105181121517887267174711324) (lf 3195149)) (node (lf 10404368998033204142098) (lf 1515681) (lf 1892455) (lf 3244369)) (node (lf 10805780625) (lf 6241755205) (lf 110016824868412175078228012) (lf 92369177608216))) (node (node (node (lf 40134926016521) (lf 14228676692) (lf 40134926016521) (lf 40134926016521)) (lf 3984766962290204688396) (lf 9076798002144061472918) (lf 16846119099)) (node (node (lf 46730922074131) (lf 136354877866086) (lf 46730922074131) (lf 46730922074131)) (lf 4161159190) (lf 9298167940976811344028) (lf 3244315)) (node (lf 51129505521685) (lf 55530236715013) (lf 57731273498697) (lf 3228003)) (node (lf 55528088969251) (lf 778319) (lf 139104127393965) (lf 92369446043676))) (node (node (node (lf 112161729937549) (lf 1695816) (lf 112161729937549) (lf 112161729937549)) (lf 7449468971) (lf 6376104027) (lf 8255299679)) (node (lf 14295474325) (lf 4501284810151336230954) (lf 1843297) (lf 3162411)) (node (lf 990878240020267148) (lf 1035941177349128326) (lf 62129453998121) (lf 10470088732)) (node (lf 88859811084653856798556166) (lf 101553901283135817486237712) (lf 110620845065368920025317422) (lf 94569274638376)))) (node (node (node (node (lf 1597587) (lf 13892943916) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 51132995624981) (lf 679987)) (node (node (lf 2214731789) (lf 16107823216) (lf 2214731789) (lf 2214731789)) (lf 16174686383) (lf 53332555767885) (lf 3227907)) (node (lf 17593863946248) (lf 4228341791) (lf 55531981545509) (lf 3227973)) (node (lf 53328528793625) (lf 1794253) (lf 68726792478765) (lf 15033491552))) (node (node (node (lf 581639) (lf 123157785346106) (lf 581639) (lf 581639)) (lf 1053944579064422562) (lf 990910679573102740) (lf 1024123)) (node (node (lf 5570224147) (lf 136353804124246) (lf 5570224147) (lf 5570224147)) (lf 12550824083) (lf 121510733455517) (lf 3244303)) (node (lf 102814874558611) (lf 565315) (lf 61029808136231) (lf 3277139)) (node (lf 2617548835) (lf 7315496973) (lf 139104127639781) (lf 13087473688))) (node (node (node (lf 79791760605864921497911300) (lf 15033983072) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 130304007577771) (lf 119311441764505) (lf 68727732019261)) (node (node (lf 46730922074117) (lf 138555109113976) (lf 46730922074117) (lf 46730922074117)) (lf 1515689) (lf 53332690034775) (lf 3211553)) (node (lf 3394345040695296950284) (lf 97926090784102505085681668) (lf 62129454243881) (lf 3309933)) (node (lf 55528088969221) (lf 1827023) (lf 9298240007368015970476) (lf 13087506460))) (node (node (node (lf 385041) (lf 15301640264) (lf 385041) (lf 385041)) (lf 4058562945784431853606) (lf 4501428942933745877018) (lf 8188182590)) (node (lf 1677910035) (lf 138001260044443) (lf 53332622934096) (lf 3309867)) (node (lf 4228128799) (lf 44535120437257) (lf 7315742763) (lf 11543830572)) (node (lf 783718705347707014) (lf 1728595) (lf 1080995317645164718) (lf 11274879016)))) (node (node (node (node (lf 1409359877) (lf 125355869110316) (lf 1409359877) (lf 1409359877)) (lf 10994736874783114616866) (lf 50583239802900) (lf 2023603)) (node (node (lf 5435957257) (lf 16913129596) (lf 5435957257) (lf 5435957257)) (lf 16174686377) (lf 53332555702301) (lf 3293443)) (node (lf 7969822190145161576596) (lf 516143) (lf 468429893160960036) (lf 3162443)) (node (lf 53328528744465) (lf 1794243) (lf 68727060930637) (lf 15436144742))) (node (node (node (lf 1630343) (lf 136351925076026) (lf 1630343) (lf 1630343)) (lf 33538393350181) (lf 51682885648454) (lf 1007723)) (node (node (lf 14161191059) (lf 131956428636256) (lf 14161191059) (lf 14161191059)) (lf 12349489300) (lf 139103322218701) (lf 3178773)) (node (lf 120409073868947) (lf 1614019) (lf 495453140528185382) (lf 3277149)) (node (lf 6644097059) (lf 15906480325) (lf 132507057823949) (lf 116558433779736))) (node (node (node (lf 42334217707533) (lf 15436636262) (lf 42334217707533) (lf 42334217707533)) (lf 1062946280693907596) (lf 136903762026649) (lf 68727664902204)) (node (lf 86321931657363) (lf 16711622825) (lf 6510338079) (lf 3178789)) (node (lf 88521223397517) (lf 116561924366530) (lf 66528037642341) (lf 3309935)) (node (lf 1368103) (lf 62128917192781) (lf 7584211051) (lf 116558702215196))) (node (node (node (lf 647199) (lf 16912449608) (lf 647199) (lf 647199)) (lf 8781505959783715651750) (lf 14832853147) (lf 2072825)) (node (lf 5838659603) (lf 1126004372998013082) (lf 15101272225) (lf 3244337)) (node (lf 4228112407) (lf 468418346611163144) (lf 4501501009324950700074) (lf 1105987)) (node (lf 26940786663461) (lf 6107619411) (lf 62129856716849) (lf 117659019165736))))) (node (node (node (node (node (lf 155655) (lf 136350717116456) (lf 155655) (lf 155655)) (lf 468396903785332744) (lf 14295916691) (lf 508966138500743216)) (node (node (lf 1302663) (lf 15033172047) (lf 1302663) (lf 1302663)) (lf 26941055115281) (lf 1810525) (lf 2040033)) (node (lf 1253401) (lf 68723570745373) (lf 7181492323) (lf 3244349)) (node (lf 10671579287) (lf 745551) (lf 1126030764565946538) (lf 1105999))) (node (node (node (lf 4630683653) (lf 12482797626) (lf 4630683653) (lf 4630683653)) (lf 102815948431523) (lf 121510599237781) (lf 16712130791)) (node (node (lf 11879456905) (lf 131955623329876) (lf 11879456905) (lf 11879456905)) (lf 417811) (lf 68725718491165) (lf 3227913)) (node (lf 32437539397651) (lf 1564857) (lf 15839568068) (lf 3342667)) (node (lf 10805813401) (lf 5436448837) (lf 59930162339885) (lf 16912449543))) (node (node (node (lf 40134925950981) (lf 1597519) (lf 40134925950981) (lf 40134925950981)) (lf 2213825486369090469900) (lf 8191327264458147414166) (lf 16980599003)) (node (node (lf 7748434236364146507923) (lf 136354743648356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3422871575) (lf 139103053717661) (lf 3326231)) (node (lf 18143888236565) (lf 55530505183301) (lf 1108016365720617126) (lf 3318163)) (node (lf 12013887651) (lf 1695823) (lf 139104127590605) (lf 131951596797976))) (node (node (node (lf 95118293082253) (lf 16912449603) (lf 95118293082253) (lf 95118293082253)) (lf 4228259887) (lf 1117015867454570648) (lf 16980599005)) (node (lf 10537345173) (lf 1531963) (lf 105784551419033653416149022) (lf 3211559)) (node (lf 720662262378037388) (lf 98531217785703672605851654) (lf 57731139051561) (lf 10200743943)) (node (lf 6912548903) (lf 62127843385361) (lf 7449960551) (lf 131951865233436)))) (node (node (node (node (lf 1204359) (lf 13087637548) (lf 1204359) (lf 1204359)) (lf 101166882300070) (lf 8043744303020015894674) (lf 1007667)) (node (node (lf 927837191354318982) (lf 15435874383) (lf 927837191354318982) (lf 927837191354318982)) (lf 11215841098488869093392) (lf 68725718605909) (lf 3187075)) (node (lf 18143619751945) (lf 1423205656064000028) (lf 1876069) (lf 3350935)) (node (lf 1318945) (lf 12175328519692063703106) (lf 62129722712109) (lf 14362001415))) (node (node (node (lf 73735) (lf 13893058618) (lf 73735) (lf 73735)) (lf 129205167055019) (lf 990910679573217428) (lf 2039929)) (node (node (lf 1812111379) (lf 125358687682646) (lf 1812111379) (lf 1812111379)) (lf 1466531) (lf 123709890978005) (lf 3244301)) (node (lf 10404369013426501156891) (lf 1450145) (lf 61029942616135) (lf 3260753)) (node (lf 15100813465) (lf 7315497029) (lf 132507057873125) (lf 94568200896536))) (node (node (node (lf 40134926082057) (lf 14362001475) (lf 40134926082057) (lf 40134926082057)) (lf 3984766960640735870988) (lf 9076798001593970114710) (lf 1135045110511911098)) (node (node (lf 46731190509587) (lf 138553901154406) (lf 46731190509587) (lf 46731190509587)) (lf 3355754518) (lf 9298167940976811278492) (lf 3277083)) (node (lf 51131384602653) (lf 55531042086981) (lf 57731273498665) (lf 3342691)) (node (lf 55528357404707) (lf 909391) (lf 9298240007368016167116) (lf 94568469331996))) (node (node (node (lf 112161730035853) (lf 14227767368) (lf 112161730035853) (lf 112161730035853)) (lf 4228243495) (lf 6241869907) (lf 8255299647)) (node (lf 954848893111279762) (lf 4501284810151336230938) (lf 53332690051153) (lf 3195179)) (node (lf 990879889489035404) (lf 44535120453701) (lf 66527500509225) (lf 11274616839)) (node (lf 127004935774371) (lf 101553901350691461298487312) (lf 132507192090855) (lf 102265856147496)))) (node (node (node (node (lf 1597603) (lf 116559775957036) (lf 1597603) (lf 1597603)) (lf 32438613270563) (lf 46734814781461) (lf 67076786634802)) (node (node (lf 5435957261) (lf 16643981391) (lf 5435957261) (lf 5435957261)) (lf 11879686313) (lf 68725987057749) (lf 3252619)) (node (lf 17593863929864) (lf 516155) (lf 59930162274341) (lf 3211591)) (node (lf 18143888220177) (lf 1925325) (lf 68727060930661) (lf 15301640199))) (node (node (node (lf 1122439) (lf 125356808634426) (lf 1122439) (lf 1122439)) (lf 1417261) (lf 1761367) (lf 8389615723)) (node (node (lf 3025491222364862709779) (lf 138552827412566) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12416606357) (lf 139103053766813) (lf 3260687)) (node (lf 120407060603027) (lf 581699) (lf 495453140528414790) (lf 3342675)) (node (lf 2885984291) (lf 3984911095072614285324) (lf 130307900350637) (lf 10201137176))) (node (node (node (lf 83572548509830) (lf 15301640259) (lf 83572548509830) (lf 83572548509830)) (lf 130303739125901) (lf 123709622509721) (lf 68727731888189)) (node (lf 46731190509573) (lf 1515673) (lf 6510338139) (lf 3277089)) (node (lf 3394471143134332141588) (lf 97926681079912863791333380) (lf 66527500755017) (lf 3211631)) (node (lf 55528357404677) (lf 1958095) (lf 9298226494919463764140) (lf 10469572636))) (node (node (node (lf 647185) (lf 15435874376) (lf 647185) (lf 647185)) (lf 11745452199) (lf 14967087323) (lf 8188051518)) (node (lf 47830433718291) (lf 855786745484361882) (lf 53332622934048) (lf 3326251)) (node (lf 6375612447) (lf 468418346611163204) (lf 7449960547) (lf 12482723847)) (node (lf 1035923583082487942) (lf 5839167571) (lf 1974385) (lf 11274936360)))) (node (node (node (node (lf 2483101701) (lf 126455380754476) (lf 2483101701) (lf 2483101701)) (lf 10994736881380318609451) (lf 46734747664404) (lf 2056403)) (node (node (lf 3288604689) (lf 117661971955796) (lf 3288604689) (lf 3288604689)) (lf 16174686353) (lf 68725987057693) (lf 3326211)) (node (lf 7969822186296669536392) (lf 516127) (lf 486444291670442020) (lf 3195211)) (node (lf 10625473221738958618640) (lf 1925315) (lf 68727060930605) (lf 16107044871))) (node (node (node (lf 1122313) (lf 138550948364346) (lf 1122313) (lf 1122313)) (lf 59926672416805) (lf 51682885648406) (lf 1007707)) (node (node (lf 10403111059) (lf 136354475212896) (lf 10403111059) (lf 10403111059)) (lf 1458324) (lf 123709890863261) (lf 3195157)) (node (lf 981871590655615122) (lf 1630403) (lf 135255904018630) (lf 3342685)) (node (lf 3422904355) (lf 13758931085) (lf 132507057823917) (lf 117657945423896))) (node (node (node (lf 24740957888517) (lf 16107044931) (lf 24740957888517) (lf 24740957888517)) (lf 129753983303820) (lf 136904298930329) (lf 68727664771132)) (node (lf 10268876947) (lf 12416524441) (lf 6376087639) (lf 3227941)) (node (lf 86322065875085) (lf 125358017388738) (lf 62129454227529) (lf 3342703)) (node (lf 2751782947) (lf 53331750395921) (lf 62129856929839) (lf 117658213859356))) (node (node (node (lf 647215) (lf 14227767375) (lf 647215) (lf 647215)) (lf 1450033) (lf 14967070875) (lf 16980517089)) (node (lf 5838725143) (lf 1126002723126591642) (lf 8302034753247350751392) (lf 3309873)) (node (lf 6375596055) (lf 468418346611146760) (lf 16040960235) (lf 1597575)) (node (lf 22542605918217) (lf 5839151123) (lf 62129722499121) (lf 123156577386536))))) (node (node (node (node (node (lf 286727) (lf 138549740404776) (lf 286727) (lf 286727)) (lf 468400752277372936) (lf 14698602707) (lf 1085498367919390896)) (node (node (lf 1433735) (lf 15034081376) (lf 1433735) (lf 1433735)) (lf 62125695672361) (lf 53332555817045) (lf 1974497)) (node (lf 18143619768341) (lf 1423171021246398492) (lf 6913024035) (lf 3277117)) (node (lf 12819095707) (lf 876623) (lf 1941613) (lf 1695879))) (node (node (node (lf 4630814725) (lf 13087752250) (lf 4630814725) (lf 4630814725)) (lf 129204227498147) (lf 119311307415701) (lf 16712130775)) (node (node (lf 7674638256168252833928) (lf 136353669906516) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959840803) (lf 105180088500219139439820828) (lf 3326217)) (node (lf 50031738724379) (lf 12416589985) (lf 1876164) (lf 3178833)) (node (lf 10805813393) (lf 6241787981) (lf 68726792233005) (lf 16912539772))) (node (node (node (lf 22541666230281) (lf 1695939) (lf 22541666230281) (lf 22541666230281)) (lf 3984766962290204688420) (lf 9076798002144061571222) (lf 16980598971)) (node (node (lf 1220629) (lf 138553766936676) (lf 1220629) (lf 1220629)) (lf 4228177943) (lf 139103053652125) (lf 3162395)) (node (lf 33537319477275) (lf 55531042054213) (lf 62129454243941) (lf 3342687)) (node (lf 97867944738979) (lf 663631) (lf 139104127590573) (lf 136349643374616))) (node (node (node (lf 112711552966797) (lf 16913031292) (lf 112711552966797) (lf 112711552966797)) (lf 7449485359) (lf 1117015867454554264) (lf 16980484317)) (node (lf 117108525703317) (lf 34638710399027) (lf 123710025195735) (lf 3227943)) (node (lf 990879889489084564) (lf 98531217821735768159698950) (lf 66528037642313) (lf 10201653272)) (node (lf 6912532515) (lf 62128917192721) (lf 7449960495) (lf 136349911810076)))) (node (node (node (node (lf 1335431) (lf 11543314476) (lf 1335431) (lf 1335431)) (lf 101166412513416) (lf 1744981) (lf 811091)) (node (node (lf 1187857) (lf 15436734566) (lf 1187857) (lf 1187857)) (lf 11216124826914795126800) (lf 51133398294557) (lf 3195139)) (node (lf 17593863946260) (lf 1564735) (lf 59930162520133) (lf 3178821)) (node (lf 18144022470681) (lf 1695949) (lf 68726792478821) (lf 14362402902))) (node (node (node (lf 188423) (lf 116560715481146) (lf 188423) (lf 188423)) (lf 129205167022243) (lf 972894631594852500) (lf 136905708208312)) (node (node (lf 5570207763) (lf 126458199326806) (lf 5570207763) (lf 5570207763)) (lf 1466515) (lf 123709890977949) (lf 3162383)) (node (lf 10404369013426501148690) (lf 104465954111648) (lf 61029942616103) (lf 3342673)) (node (lf 8264866511433774596240) (lf 5167947789) (lf 139104396091627) (lf 102264782405656))) (node (node (node (lf 79790579942186610048679940) (lf 14362894422) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3984766962290204639244) (lf 123709622509781) (lf 2072701)) (node (node (lf 15944596496389) (lf 136355548954736) (lf 15944596496389) (lf 15944596496389)) (lf 4161060886) (lf 9298167940976408625308) (lf 3326235)) (node (lf 51131384569877) (lf 46734412128261) (lf 66528037642343) (lf 3195245)) (node (lf 24741763391493) (lf 1712335) (lf 9298240007368016167084) (lf 102265050841116))) (node (node (node (lf 139271) (lf 14362001480) (lf 139271) (lf 139271)) (lf 7449468967) (lf 6376087579) (lf 7449862207)) (node (lf 1237015) (lf 4501275802401721630746) (lf 53332690051105) (lf 3244331)) (node (lf 2214846491) (lf 40136939708425) (lf 1925227) (lf 11275395112)) (node (lf 127005338443943) (lf 1080987069898670284) (lf 132507192058031) (lf 11274838056)))) (node (node (node (node (lf 106663500726406) (lf 117659287601196) (lf 106663500726406) (lf 106663500726406)) (lf 32438747488291) (lf 51132995510293) (lf 2056439)) (node (node (lf 2214731785) (lf 16644694136) (lf 2214731785) (lf 2214731785)) (lf 11879686289) (lf 53332555767837) (lf 3260675)) (node (lf 119307817394327) (lf 4228341807) (lf 486445941139456068) (lf 3227975)) (node (lf 53328528777241) (lf 1794255) (lf 62129722662989) (lf 15301927012))) (node (node (node (lf 1237127) (lf 126456320278586) (lf 1237127) (lf 1237127)) (lf 33538124898341) (lf 47834326425623) (lf 8389615707)) (node (node (lf 10134659219) (lf 125359358771296) (lf 10134659219) (lf 10134659219)) (lf 1507506) (lf 123709890928845) (lf 3293455)) (node (lf 120409073885339) (lf 680003) (lf 495453140528414758) (lf 3178845)) (node (lf 6644080675) (lf 14027432077) (lf 139104127639725) (lf 10201194520))) (node (node (node (lf 92369178402950) (lf 15302418532) (lf 92369178402950) (lf 92369178402950)) (lf 96768634470540) (lf 136903762043033) (lf 68726792364093)) (node (lf 10182981044251920580612) (lf 2039993) (lf 6510338135) (lf 3293473)) (node (lf 3394471141484863324172) (lf 97926681115943859833552900) (lf 66527500754985) (lf 3244399)) (node (lf 10773096719422698307588) (lf 53331750395977) (lf 9298240007367613317292) (lf 10469629980))) (node (node (node (lf 385031) (lf 16107044936) (lf 385031) (lf 385031)) (lf 12819226795) (lf 14832853203) (lf 7382745150)) (node (lf 2080579607) (lf 1126004372998078634) (lf 53332622835744) (lf 3178801)) (node (lf 2080595991) (lf 360328107062231048) (lf 7449960491) (lf 12483354682)) (node (lf 1035923583015338118) (lf 6107603027) (lf 62129856946257) (lf 13892911144)))) (node (node (node (node (lf 4630585349) (lf 131952938975276) (lf 4630585349) (lf 4630585349)) (lf 10994736881380318601250) (lf 414377900465750036) (lf 2056371)) (node (node (lf 5436088337) (lf 123159530176596) (lf 5436088337) (lf 5436088337)) (lf 1466419) (lf 68725718556749) (lf 3350935)) (node (lf 7969822190145161576584) (lf 12819325103) (lf 486445941139210276) (lf 3244363)) (node (lf 10625756950164884652048) (lf 1925339) (lf 62129722466349) (lf 16107233392))) (node (node (node (lf 22541129293829) (lf 589891) (lf 22541129293829) (lf 22541129293829)) (lf 33538393350157) (lf 47834259308566) (lf 1007675)) (node (node (lf 12013723795) (lf 138553498501216) (lf 12013723795) (lf 12013723795)) (lf 1507476) (lf 139103322218653) (lf 3227925)) (node (lf 981886983952629915) (lf 1728707) (lf 135255904018598) (lf 3211615)) (node (lf 3615787041520735256611) (lf 15906611405) (lf 139104396091597) (lf 123155503644696))) (node (node (node (lf 42334217674757) (lf 16107724912) (lf 42334217674757) (lf 42334217674757)) (lf 129754184654988) (lf 1117015867454570708) (lf 563017030879117372)) (node (lf 10537312403) (lf 16711622825) (lf 52232909938719) (lf 3260709)) (node (lf 121506572230805) (lf 1630279) (lf 62129454227497) (lf 3252619)) (node (lf 56627600613411) (lf 62127843418129) (lf 7584211047) (lf 123155772080156))) (node (node (node (lf 9961593105864873607174) (lf 14228774996) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 26941189365801) (lf 14698569883) (lf 2072817)) (node (lf 84023517438318590189256710) (lf 33539064438813) (lf 6913040483) (lf 3326257)) (node (lf 6375858207) (lf 647245) (lf 16846266603) (lf 589831)) (node (lf 26940786663433) (lf 102157552558725185994768402) (lf 508967238281003088) (lf 125355600674856))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13e246ac61b056d 0xb2a46bc3db0936 0x14da46cc43d0c26 0x10fa46dc1e90bc2) (w 0x184416448dd81f2 0x23860f2853711bf 0x1bda471c3470831 0x1a72472c6af0ec2)) (q (w 0x196a473c00b0d3e 0x161c29148e98c72 0x1a4c3af871e91d7 0xaf2476c00b071a) (w 0x16e429148ef818e 0x23ce1dc852091e3 0x2c349c6950d25 0x1a3c3b186b08d2b))) (q (q (w 0x146247ac00b00fe 0x23e627f88f783a2 0x3e447dc8ef0221 0x23fe07482ba91fb) (w 0xae2480c0e50575 0x16f42914903818e 0x241e200844c920b 0x13d20fbc1c103ed)) (q (w 0x1a7c35c4909893a 0x1ae638c869f80fe 0x242e29b86110599 0x1a82486c0eb0579) (w 0x1fc02986af0ec2 0xfd4251841a921f 0x244e251865c9223 0x14da48ac4010885)))) (q (q (q (w 0xab400b491783ca 0x246e26886709233 0x40248ec4d709e9 0x188a48fc185017a) (w 0x189c31749218c8e 0xabc07182b89247 0x246648c82b6924b 0x1122493c57d0a79)) (q (w 0x12e421649298802 0x24b62da85229257 0xe3435887630e39 0xc5433a492f80fe) (w 0x24ce15682b69263 0x24663c088411231 0xaf249ac1890279 0x187c15b4937855a))) (q (q (w 0x1bc63ac86f09273 0x209e4138777002d 0x232062c4050189 0x5a49dc78b10fe) (w 0xaac15b484b9096 0x24fe30f8668927b 0x207a376c7630dd9 0x82a4a0c2950536)) (q (w 0xae24a1c29505a6 0x251e157894581ba 0x1b22062c0e30189 0x252636086c98ec6) (w 0x10724a5c4970841 0x100c216494d87ea 0xc86190808c929f 0x11760d6845d023d))))) (q (q (q (q (w 0x254627f85490a35 0x19724a9c61705f1 0x168c32d49558c16 0x171c29149578c66) (w 0x256e13b808c92b3 0x13e24aec22504b1 0x3ac15d495f892a 0x93c2b9821e92c3)) (q (w 0x60c4ad4245848a 0x19d20c1c2f905fa 0xc7c190424f89ae 0x256e11282fc8643) (w 0xe324b1c57905e1 0x177c2ff49658e3a 0x25a618a82ca92cf 0xbaa4b5c60d0ce9))) (q (q (w 0x26c1ba496d8c7e 0xfd421e496f86f2 0x62423e84e892e3 0x15c42ba851692e7) (w 0x25de319865a92eb 0x14624bcc3e70c09 0x135c33b497b89fe 0x1c6c1c6497d8bbe)) (q (w 0xa4c046468d8d1a 0x100c2184293853a 0x1c6e1ac842a853b 0x24f24bfc5950cb5) (w 0x11ec09e498185aa 0x12c414e49838172 0x7942ac8204853b 0x1464304865a930b)))) (q (q (q (w 0x2626211835a930f 0x262e01780310599 0xdea4c6c1e50591 0x14624c7c56b07c2) (w 0x13408849918c12 0x26560c281409327 0x1fc0f083110591 0x2c34786910d62)) (q (w 0x1a4615080f301ee 0x1c824cbc06704bd 0x1cec34cc38d0d32 0x26660e782088e43) (w 0xbba4cdc5c50a45 0x267612e81230426 0x4524cfc0c702d9 0xd0421049a1809a))) (q (q (w 0x26960cb89a09347 0x25324d3c3470841 0x183c20e49a9868e 0x125c4d349ab8a36) (w 0x265605e8994935b 0x26be1a3855d0a3d 0x145a4d8c4ef021d 0x1c7c1c649b389fe)) (q (w 0x24e61698938936b 0x26aa4dbc3e109f1 0xf841be49b9868e 0x26f606889a49377) (w 0xada4dfc3bd0a51 0xfd420d49c185a6 0x43c02386909387 0x1d8435749c5822a)))))) (q (q (q (q (q (w 0xb2a4e3c07f0e4e 0xd041bc49c981f2 0x13fc29a49cb8862 0x273e16b82b6939b) (w 0x149a358c6b100fd 0x65c27c49d1884e 0xa34472807e93a7 0xa5c148808c91cb)) (q (w 0x275e1b0853893ab 0x19641a085870a51 0x1344dd49d98842 0x26ce1a389b293b7) (w 0x277607b80f311e9 0x106a4efc60b0835 0xd1c20e49e1892a 0xaec310842e93c7))) (q (q (w 0x279e31082bc93cb 0x120a4f4c3e306f5 0x161c33449eb8962 0x27be15582bc93db) (w 0xafa392c7250719 0x127432e49f185a6 0x11924fac63913e7 0x27de21884330802)) (q (w 0x13a2317c6250c5d 0x27e6224844b080e 0x442352c75f0d49 0x3e408849fb81e6) (w 0x1c4e3af871293fb 0x1a2e3b0868b0015 0x10ea4ffc6330ce9 0x232500c3fb09a6)))) (q (q (q (w 0x18cc32e47778eee 0x133c1c984ca9407 0x133e1f086048997 0x28162d1859d1185) (w 0x1062503c3f5087d 0x282e32e8a098c16 0x28363b7856d0f01 0x21d63f9855710e9)) (q (w 0x21d42b685551001 0x11dc23a844290eb 0x183c20a851a88ef 0x28461a08524941f) (w 0x27fa509c3f50831 0xe5c2644a15861e 0x11ec17c4a17871e 0x161c32c4a1988f2))) (q (q (w 0xbec30f82f49437 0xbee3ac86b485eb 0x111622286190895 0x1b42225c6290a7d) (w 0x67435ac6af0ec2 0x15843f94a1d80fe 0x288630d844c943f 0x1112511c6290a89)) (q (w 0x10ea512c78f09a2 0x1fa513c4f306da 0x283c20c46b58d6a 0x138c26e892e9453) (w 0x28b631986589457 0x28be324822905ed 0x96a3bbc82d0eed 0x1d52518c3bf0782))))) (q (q (q (q (w 0xe342f5871d0ec6 0x2c34986ca8e3b 0x192417b46938256 0x28d611282f69467) (w 0x142c34e870d0e99 0x134433a469d8016 0x26764ce81688e9b 0x1d2a51bc4950cb1)) (q (w 0xe34285871f0ebe 0x176c145892e8e3f 0x82251cc5ff0c0a 0x15a44614a3b8136) (w 0xd1c1bc4a3d8ac6 0x29060638166947f 0xb32347c68f0015 0x1c343ae4a4381f2))) (q (q (w 0x78407f85eb0d8a 0xb2c4c684d70ae2 0x18cc4ff86730592 0xbee17d807e948b) (w 0x10f2523c5710ce1 0x292e1fa8a4981f2 0x20a2526c9df0cb9 0x14da527c8370aaa)) (q (w 0x294e2ef8a5189fe 0x25ca48fc037123d 0x57c4c1497387a6 0x15e01a805682bf) (w 0xda21b5c33d06d5 0xf542f94369867a 0x17c61ea85f08be7 0x10321aec33b06b9)))) (q (q (q (w 0xf4c274440d867e 0x7ce01c81f289d3 0x7da0fac03903e9 0xdc08041f784ea) (w 0x40e01b81028203 0xfc21f7c3cf07dd 0xd402a43f1879e 0xd6e19d835a80ab)) (q (w 0xfb207fc02f01fd 0xf1c1f443ed878e 0xd8e019836287d3 0xd9a1b2c03306c9) (w 0xb402743678066 0x1460168050809f 0xd4a029c02d00a5 0xccc1ab43538666))) (q (q (w 0x13961e584e486af 0xd522f5c3cd0bd5 0xf1c1f543558666 0x142e19c850a87d7) (w 0x7aa1ffc33707fd 0xb8422e41eb8062 0x25a6150896888bb 0x26224bdc54912f5)) (q (w 0x100c4f549838676 0x243e016890e9313 0x1c7247cc54d11f1 0xbc4ee471d879a) (w 0x1a5e34b800a93bb 0x1fa005c69b0015 0x1abc03f469b8d66 0x1fe35b807e8d5f))))))) (q (q (q (q (q (q (w 0xffa1c6c7230719 0x1cd41ff46b38e66 0xffe39883fe8d6f 0x142a391c7490a15) (w 0x1d84363450b8e96 0x1bae3b086ea8d8f 0x1aaa357c7610d5d 0x1d8c35e46ab8ec6)) (q (w 0x1c0e3b187028d7b 0x1ce2388c7630e21 0x1d8c3a747318ec6 0x1a3e3b1868e8e67) (w 0x1c8a39ac76312c9 0x1d7c38b47238ec6 0x1afe3af86be8e2f 0x1b9a36ec75f0db9))) (q (q (w 0x1d7c1ff46e78ebe 0x142e3af850a87ff 0x1cb236fc7590dbd 0x1d643a8472d8eb2) (w 0x1a5e3ac86968e73 0x2a36bc7450dad 0x1d1403f400b8e8a 0xe363a2838c80ff)) (q (w 0x1b12353c70d0d4d 0x1c3436746c58e1a 0x1b6638686d88d9f 0x1ba2371c70d0dc5) (w 0x1c3437a46e98e1a 0x1bfe38686fe8deb 0x5a385c70d0e15 0xe4400b433b8676)))) (q (q (q (w 0xcfe19f80168723 0x5a1cec39d002d 0xcf400b43318662 0xe6e1cd8016867b) (w 0x5a386c779002d 0x211c00b4745908a 0x1d2e42080168e93 0x5a3a7c80d002d)) (q (w 0x215c00b47518fe2 0x1d7e3e980168eb3 0x5a3b0c85b002d 0x218c00b4763909e) (w 0x1ece3d980168ef3 0x5a3e9c867002d 0x217c00b47f190a6 0x4e00983a0802f))) (q (q (w 0xe8200ac0150741 0xcd41b143a18efa 0xd9619a836486c7 0xd8a1b3c33506cd) (w 0xf241b243638792 0xd9e1e4836686cb 0xdaa3a4c7870e91 0xf441b4436b87a2)) (q (w 0x7de01c81f686d3 0xcf2198c77b0661 0xac386433d8076 0x1d163c287448e1b) (w 0x26221d0c7870741 0x1e043a5477d8c8a 0x1d3e3b9874e8e97 0x1d623a8c76f0ea1))))) (q (q (q (q (w 0x1dac3af47598f2e 0x1d863cd87608ebf 0x212a3b1c78f0ec5 0x1e8c3bc476b8f16) (w 0x1e2e3b387b28ef3 0x1fc23d9c7a70fa5 0x1e7c00b47938f26 0x1a460178690802f)) (q (w 0x88c11287490119 0x1fc619d84308fa7 0xc3c406c4d713fd 0x2116009876a9083) (w 0x10c2423c13b0735 0x4c417a484b8c42 0x200a427c321011a 0x1852429c7ff0b2a))) (q (q (w 0x1acc47388578a06 0x135426b87250d32 0x217e30d895290b7 0x213e1488297109d) (w 0x218e325884705f1 0x219e1df83bb0861 0x254e15982b10735 0x1114223862906d5)) (q (w 0x2626325848292cb 0x27ae1598a2f0025 0x29561128a330029 0x295e14a82dd065d) (w 0x2966198874511e9 0x2144442879111e9 0x297630e842c94b7 0x6160c280bd0205)))) (q (q (q (w 0x297e45b85630ff9 0xa84530c1e10591 0x29960e8820894c7 0x149c29183bb06b5) (w 0xf2435c836694cf 0x7740e4820494d3 0x78413f820694d7 0xa1c3024a6d93ba)) (q (w 0x29c618a898c94df 0x2592539c3490841 0x277253ac0ef0e9a 0xb245318a7783ba) (w 0x29e602380410542 0x29ee00a80130ef1 0x298a53ec6cb0255 0x19ec41e4a638622))) (q (q (w 0x2a063a184e494ff 0x43a53bc1e114ed 0x29e60cb811514f2 0x263a422c0151089) (w 0x29dc1644a83809a 0x54009875e950b 0x540098826950f 0x2a2e15782b69513)) (q (w 0x25a2546c933104e 0x2a1618a82a1150a 0x1812547c2ad0c45 0x105c27c4a918b0e) (w 0x15ac1f089a106fa 0x252407f4a93809a 0x14fa4a4c0b10256 0x543a74a958bb2)))))) (q (q (q (q (q (w 0x1bcc10d4a978026 0x2a6e2bb8a998016 0x28fa54ec35f0889 0xf6c4974a3f8aca) (w 0x2a860698114953f 0x2a8e15780df0571 0x5a552c9330f26 0x1eca553c9331546)) (q (w 0x1d6c2f54aa9855a 0x9ac2bb8aab80fe 0x2ab631f867305e2 0xd041a38527118d) (w 0x2ac62b589ba955f 0x29024d7c599135d 0x37c3bc4a418246 0x2ad649982bf1567))) (q (q (w 0x1ac255bc0c7057d 0x64c0cd830d0e06 0x1045504ab9832e 0x2aee30f82bc9543) (w 0x1d6255ec3f90835 0x16fc54b4abf8026 0x2d2560c813103e 0x812561c3f901e6)) (q (w 0x11c4ee4ac58082 0x1de2563c115021e 0x24dc0b38a7b026a 0x4d62e585b7112e) (w 0x232c31484070c45 0x544e4898d1166 0x2ad409a8ab3056a 0x198c44b82a10fce)))) (q (q (q (w 0x4d641085cb0b6e 0x4d4331c9bd10f1 0x2aca09ac681117a 0x225c15e8997002a) (w 0x190c30f8ab50652 0x1f9a55ac6690c8a 0x208409a8ab50cc6 0x82209ac681117a)) (q (w 0xed2331c04d0ad6 0xf6c249805f069e 0x3dc542869f0e4a 0x66c08a405f92d2) (w 0x17e02f8ab5808e 0x164564c3e70145 0x41c084816d150a 0x176c02f80c701a6))) (q (q (w 0x25a433a867309aa 0x298444a87a110c2 0x17e14382a10c7e 0x24ba53cc0d114f1) (w 0x111a565c4d509b6 0x3bc268844788ce 0x27244b486751166 0x161c334861d0c2e)) (q (w 0x4d453c87e700be 0x233c44a88610542 0x1a0445e863f0cfe 0xbc202fc8a70f8e) (w 0x1b3410d81358256 0x29e603f82fb0de6 0x17e33d831500bd 0x1b3407984d5025d))))) (q (q (q (q (w 0xbec08784f502aa 0x55655a8197092e 0x17e02f8a7f1075 0x21ec0268aaf1561) (w 0x1a1445f868311a2 0x3e44c94a7f91a6 0x26e62b289b8955f 0x7942a684ff0a71)) (q (w 0x1a6c38b83649563 0x22a453f87c8959b 0x177c339405f80be 0x2b3e1af837494ff) (w 0x2b2a568c5db0e69 0x1c92569c3e307ae 0xd1c28d4ad58926 0xa1c2cc84ce95af))) (q (q (w 0x150c13c85f095b3 0x18fc53f42798a7a 0x2b7600880ec95b7 0x106a56fc63f049d) (w 0x180a570c0d1092e 0x239c3974ae387c2 0x1a3439343ed87da 0x442573c3eb15cb)) (q (w 0x5a574c02f005a 0x223a575c013002a 0x123c20d4aed8a8a 0x190c2d9866895df) (w 0x48c268848295e3 0xc6618c867495e7 0x2bd62ed85890c01 0x2bde1fb84870835)))) (q (q (q (w 0x2be62c485010a31 0x2bee27b85fb0ced 0x1d4257ec5df0ce1 0x26d257fc0150026) (w 0xabc3a84b018b2e 0x2c1632186689607 0x1d44583c2af0579 0x1fdc57f4b09926e)) (q (w 0x201c33d880495ff 0xd3439a405f80be 0x2c3657c851f1617 0xfe430a85130839) (w 0x144e0e581d30d1e 0x144c57c8b0b1355 0x10741a8868e9617 0x2c2c30982a70552))) (q (q (w 0x2c3e2f186729617 0x2b42588c63f062e 0x2b46302860107b6 0x2b442c6859f0e69) (w 0x283c30a4b13850e 0xc6258ac1cb0a06 0x2c5258bc63f09b6 0xa2c5644b15854e)) (q (w 0xce430a4ac9808e 0xf2c3384b19866e 0x2c43494b1b879a 0x1ad635a819e963b) (w 0x2c7e0b981750ce9 0x106c20e83ab06a9 0x1ac4387868f07f2 0x5f418c4b218d5e)))))))) (q (q (q (q (q (q (q (w 0x11bc58e43198c7e 0x121c26a8472963b 0x66c5644b2387ee 0x2c2e57b8b0a9593) (w 0x2c961fb846b0835 0x43a593c17d021d 0x2ca631f8b1f0632 0x19a2595c73f09c9)) (q (w 0x291c39a4b2d8b8e 0x13c427783331472 0x2c6c20d841d0926 0xc541764a4795ee) (w 0xfe4589812b061a 0x65c5238613066e 0x1b2435787010ad2 0x18fc58d8b110d62))) (q (q (w 0x291e57b8ae91652 0x2cbe08a80411509 0x2cc619b83330839 0x18fc58d8a47165d) (w 0x2c942724a479662 0xc544e486751667 0x2cde1508b358c7e 0x49c2478b2508e5)) (q (w 0x2ca459a4b3987ee 0xbec3a18b3b8542 0x18fc58d8ae91622 0x19c2523ca471652) (w 0x124c27787350aea 0x2cc458d841b0c2a 0x26345564b3d95ee 0x2cfe31f8b1b062a)))) (q (q (q (w 0x2cf41fc8b418256 0x1ac4364819715ee 0x2ca431f8b1b15d2 0x7241244b3d8542) (w 0xebc1d6830d0d2a 0x1b1c34c8701069e 0xbac09586cb0d9a 0x106c30983f9155a)) (q (w 0x9ac2f382670842 0x19d433984ef0bd2 0x2c6c0cb8b3d062e 0x2cc45948ae90c7e) (w 0x239c56a434f95ee 0x2c6c1a78b2e875f 0x22ea1a7cb310c7e 0xd3c363c6810cfe))) (q (q (w 0x1cfc59a434f948e 0x10841d885aa8d97 0x144c3478027039e 0x18fc07986cb0e66) (w 0x1b92289c1b31662 0xa8428945ab8d1e 0x81c30182090ae2 0x2ca457485690c0a)) (q (w 0x27c04e8111156a 0x2ad43638047022a 0x1cec254434f869e 0xeac20e44a98d32) (w 0x124c27945138836 0x7740df4a4787b6 0x1040138208955b 0x2cbe0f0820695ab))))) (q (q (q (q (w 0xf84103826f0c05 0x108259ec283009a 0xf2c27b4b43875a 0x215c1aa4b45878e) (w 0x239c3878b47854e 0x18525a4c7250d1a 0x1454300496392c6 0xa0c13682710406)) (q (w 0x2d3619f86229697 0x10825a7c5c71185 0x180a5a8c3a7074a 0x17a5a9c3c7079a) (w 0xb4089434f869e 0x141c29c4b55805e 0x2d6624384f496af 0x2a125adc2a11631))) (q (q (w 0x2d7631f8b5b1636 0x6cc26a85db075d 0x81c27b860309f2 0x66c14583e70412) (w 0x2d6c5ae806f008e 0xebe31f8b1b0ad2 0x2d7633f885d1509 0x2d725afc04d0409)) (q (w 0x2d7631f8b1b01a6 0x17ac5b0c57705e1 0x59c3aa86730246 0x1f94347831503ca) (w 0xaf414f867f1632 0x18fc10482070366 0x19cc4b1871c96c7 0xa8418a898d0246)))) (q (q (q (w 0x19fc3f2885d02ce 0x13e426a84130926 0x18fc06380a109ee 0x19fc43b4b6580e6) (w 0x2d945b1856d16cf 0x1bc03980470336 0x34406383af16ba 0x2a121d7c0d30196)) (q (w 0x18fc58d868110a2 0x180454a88b896bb 0x19a42c38315131a 0xa7c30d861f0d02) (w 0xa2c10381db057a 0x31c2b48b5d008e 0xd3c06983af0d8e 0x17744da434f80be))) (q (q (w 0xebe34786950d62 0x81a5aec0df0f15 0x12a25b1c203003a 0x3fc4b444a98a26) (w 0x2da64cb801496cb 0x181456883e70d61 0x24cc1948b6895a3 0xd044b787b496d3)) (q (w 0x1eb42cc87c10a52 0x2b2c38b836716d2 0x1ec400a83a3136a 0x1efc3dc87b70eca) (w 0x190c33f87c50d02 0x2dae2c386690c8a 0x2d740b38995088d 0x19a430e864516d6)))))) (q (q (q (q (q (w 0x18a426886810b0e 0x13e2223c7bd0f86 0x2b2c3688493033a 0x2b4414585fb0d5e) (w 0x2b6c56f85db088e 0x1ea418a86750ce6 0x1edc3b287b10c5a 0x15a458b8b110c7e)) (q (w 0x1a043df867f0f8a 0x17ee0cc84f8888f 0x19cc2ed85f71596 0x2b441d683150cea) (w 0x18fc3db87650f62 0x14a24cacb171622 0x2c2c3e08b6b8b8e 0xa1c14587ad0d62))) (q (q (w 0x252c24b8341132a 0x1edc3b287b1088e 0x2bdc58b8b110c7e 0x1efc33f87c50ad2) (w 0x35434749958d02 0x135407f84470d82 0x77433a8adf0156 0xa8418a89690592)) (q (w 0x2c5c31f87650f62 0xd3c4ca86810f7e 0x5ec087434f80be 0x209a4cac193088f) (w 0x2da40b68b0b81be 0x55454487cf00ce 0x202418486430c8a 0x161c3818b130cd2)))) (q (q (q (w 0x1dd44168ad10d62 0x1a04419882b104a 0x2c4e18d867f1072 0x74c10089dd0221) (w 0x171c41a8b0d0396 0xa0c41588250b0e 0x2a225b4c2871012 0x19a43218645132e)) (q (w 0xc240aa87cf16d2 0xa0c40486b10e06 0x2654589827d050e 0x15a44158775105a) (w 0x2bdc55a867f1072 0x2b2a0aac6811066 0x19d454485db0746 0x18c432186450ce6))) (q (q (w 0x2b442c38669132b 0x20ac4128775105a 0x180431889ec9627 0x72c28c49ed8ce6) (w 0x239c389835516db 0x26d40788041083a 0x182430585f70e4a 0x291c549810f022a)) (q (w 0x136c0c9867509ee 0x27b42ed85e31626 0x15a441588250eea 0x2652523caf7156a) (w 0x20ac4128775105a 0x136c0c98afa932b 0x26543348b690d62 0x1dd40aa8a470506))))) (q (q (q (q (w 0x19fc41c85691056 0x1a044198af7156a 0x42410341558f5e 0x26560ee82a3059a) (w 0x31c0d88b07104d 0xc7418d86b0948f 0x136c0c981809527 0x2bee54989dd0d62)) (q (w 0x2bec2f1828313d9 0x2b24523868f1526 0x5b40b380590246 0x34406580d30f9e) (w 0x20e42b48155018e 0x1ebc340867f1066 0xd3c3ba88251056 0x16e43f0415580be))) (q (q (w 0x16e440d434f8fca 0x17045a749ed903e 0x16fc00a8abe948f 0x2baa55fc8c31116) (w 0x16e42e28aeb9126 0x17042e58aea9627 0x19cc1378202969f 0x2da631f831704fe)) (q (w 0x2dbe02381950229 0x2afa5b8c2850411 0x74c5424abf9626 0x211643f884496e7) (w 0x2dce43e884916e5 0x13e43378ab912d9 0xf6c10d84f30bfe 0x1c9430885030756)))) (q (q (q (w 0x2dcc57c85190a3e 0xa2c358869f0dda 0x2c5c422846915a2 0x22945888681113e) (w 0x8d42e085cb0b6e 0x161c43e88490f12 0xd4c389869a8b83 0x198c56a83db07ce)) (q (w 0x229458b82870c0a 0x147c340867f113e 0x170440a81d116d2 0x17062c3887d0f12) (w 0x227c5888b1715a1 0x211414384690d02 0x16e42e28815114a 0x17044508af10b8e))) (q (q (w 0x21f442487890b0e 0xaf40638ab48b83 0x11c5424ab996e6 0x2124104804116d3) (w 0x2b2c4984b7390fa 0x2ae45b98af90516 0x18fc43e88490f12 0x276c4364ab99622)) (q (w 0x2ae445085290682 0x187c4178681113e 0x190c32288450746 0x19fc45249db8cd2) (w 0x170641785c113b6 0x1eec2e0856d10d9 0x1eca0aac05f02aa 0x170644d80150026))))))) (q (q (q (q (q (q (w 0xfa24edc5d90b09 0x181413789c7938e 0x32c20e4ab98c02 0x145439288e707f2) (w 0x43a5b9c5970b12 0x23b25bac0cb01e2 0xc644b44b778196 0x2dee05882ee96f3)) (q (w 0x2be458685970e69 0xa8418982ca96fb 0xabc5544b7f81ee 0x1825c0c2bd1553) (w 0x2e0e123824b039e 0xbb25c2c5dd0c01 0x76c2254b878542 0xb2445a88cd0bb2))) (q (q (w 0xa844e4898d0ce6 0x20f43e4863f062a 0x6cc103415582aa 0x74c104444b8412) (w 0xecc0304b898082 0x2e2e1b185388767 0xb2a5c6c6db03b1 0x80a5c7c2c914ee)) (q (w 0x26625c8c1c903ba 0x2e4434a89998082 0x4ac0cb8b349727 0x1043648743022a) (w 0x2cfc4ee86b105f6 0x19d4592896901e6 0xb240f081dd0c7e 0x185259ac2a1062a)))) (q (q (q (w 0xc543394b958a12 0x2b2c5ccc5db172f 0x1fbc4db84f70926 0x1db43fa83e10c7e) (w 0x29a41bd4b9b9622 0x25a407c8adb0216 0x2c443b68b9b062a 0x4525cdc3e1162e)) (q (w 0x1fcc5cd819b0092 0x2e6c0638b089737 0x201c40186810ffa 0x1fe4403867f0f56) (w 0x2e6e2b387f29613 0x2c24403867f1006 0x17e02f81550fda 0x222442a8795125d))) (q (q (w 0x1dc4405892e9613 0x2cc449748119022 0x17743574b9d95d2 0x1c9c34a873501e2) (w 0x18041f4872b0e52 0x2dd45a440f18c0a 0x2be428f860f125e 0x3c414182010a32)) (q (w 0x43c08a8041008e 0x177439a40f19342 0x17760cf86b50da6 0x1a5415483f90169) (w 0x268c2944b9f8e56 0x2e862c386571347 0x4441f48041173d 0x17740b8816f1326))))) (q (q (q (q (w 0x2e7e3028601013e 0x3c25b6c50316d9 0x3c65b68b551662 0x145c19c850111d9) (w 0x3c406580d3082e 0x17fa078cb6d16aa 0x3c45d1c3c7079a 0x196424a848d093e)) (q (w 0xfa2078c6390b2a 0x271c51c4ba58e4e 0x268408a8b29008e 0x1c7a5d3cb1116aa) (w 0x258c30a898d03ba 0x48c15083150592 0x2e9c063841302ce 0x196424a848d093e))) (q (q (w 0x3c442a88890c72 0x108402083548e3f 0xb225d4c9a1022a 0xa9c0ee8bab862a) (w 0x32c0698bad91ce 0x1c94346870f1752 0x2ebe42a888916aa 0x42414585f70145)) (q (w 0xc544b48a850ce6 0x31c069816d00b2 0x195c5d783f70836 0x215438f859b0b16) (w 0x18e407888890fc2 0x2d45a440a38606 0x2be428f86110c1e 0x44402082010a32)))) (q (q (q (w 0x1ad40b8816f1326 0x2cc45cf82830516 0x239a05acb6d15d2 0xce428087251316) (w 0x34c20b85170c22 0x2e8c5b680b50196 0x196424a848d093e 0x2d618186390b2a)) (q (w 0x2c7c35a809f1471 0x1254246849f1622 0x215444486390cb2 0x2b541aa40f18f2a) (w 0x43422588e68e3f 0x1c7c21080cb01a6 0x66c5848283167a 0x1c3c39287950326))) (q (q (w 0x2ebe42a88890d1a 0x6cc0ec80d3166d 0x11c14582070412 0x2ebc5888b1f0d6a) (w 0x1c9439a86e30e7e 0x22263ca88551112 0x7740f2869d0c29 0x34c08382a1059a)) (q (w 0x22241fb841b0196 0x3c42cd858b0cae 0x28c05a88550f2a 0x28e18183010c72) (w 0x2d60bd817705e1 0x3c6302866307d1 0xfa402686910225 0x1a7614f82bc8d23)))))) (q (q (q (q (q (w 0x17fc397828b07d1 0x14242ba88e70c02 0x1cbc34848898c2a 0x2e545d18b5511ce) (w 0x2224026837d07ca 0xb32348c69d16aa 0x6ec0db82050212 0x1c9447386150377)) (q (w 0x105c209869d0d22 0x2e9c06380cb01a6 0x127c5ad8ba316aa 0x18e432c8495091a) (w 0xcdc19984188d23 0x1c3c58d868c9113 0x222420d8ba907ee 0xa2c0bd892e966f))) (q (q (w 0x265416482cd0506 0x265639288e703ba 0x1a2a5cac1090409 0xd5430a870f0376) (w 0x86c05a41bb8a1a 0x198c141828b0d62 0x1a3c37786db03b2 0x29a205ac6950d16)) (q (w 0x3dc1bd86150a0e 0xa0c14585fd01f2 0x13408980b50896 0x26541fb84190376) (w 0x32c4448b550a1a 0x2c6c063869d01a6 0x166c2c58657166e 0x143418086390d22)))) (q (q (q (w 0x2cf4387871e8377 0x1a46497868d0506 0x2cde1e383cb09e5 0x2ba42108af70d21) (w 0x112a348cb371112 0x2e9e34586af0506 0x29a42fc81df1215 0x13cc34784d30896)) (q (w 0x2cf41f0898f0d62 0x10645d3870f06aa 0x2cdc444899507ee 0x143434880d30196) (w 0x434083869d1316 0x166c2c58691018e 0x12540c9819b0cb2 0xb3a269c50d0c72))) (q (q (w 0x5cc0b8811103fe 0x1a4657482830d6a 0x5be0b9816f05e1 0x2e7c2ee8577054e) (w 0x1a445d18ae90c02 0x27c30245dd9746 0x1341f4498f8516 0x2e7c39a844b0e52)) (q (w 0x263c34885dd0c0a 0x18e432c8ba3091a 0x264a2eecb3115d2 0x1a440cf871f02e2) (w 0x1c7c56a80b4967b 0x11c14581110896 0x1a3436c870f167a 0xfdc1fc8ae90e4a))))) (q (q (q (q (w 0x195c210841b0c26 0xc0c18085dd0b16 0x2d659886391636 0x127c2eec59b0cb1) (w 0x5bc368819e8e3f 0x265428485790d16 0x263c24684130c2a 0x2d6c181871f0cb2)) (q (w 0x262c06980cb0c72 0x10620b7c0c70d3a 0x195c4ca83f71422 0x262c0b785870b16) (w 0x31c06580d30d3a 0x134c58d8b5b016a 0x1c7c051850d0376 0x37c3c940a38c72))) (q (q (w 0xc4449740b58fbe 0x11c0208b8f0626 0x6ee0bb82ec82df 0xd5420e861302dd) (w 0x104598868d0e1e 0x2ba44d0811510d2 0xd54145866289a7 0xfe40ec841d167a)) (q (w 0xa2c34845098012 0xa9c0b7844a8af3 0x2ba428488e68d23 0x142637186d91662) (w 0x184c09582c705d9 0x2d8c088841d02e2 0x1424001804115aa 0x1b3c57485790d22)))) (q (q (q (w 0x2cc4346870f0e4a 0x2652269c4d31636 0x1a745ad8b1b1316 0x134c06380cb01a6) (w 0x162c2518495091a 0x25fc32d865d0b3a 0x28e31c871f0146 0x21f442487891389)) (q (w 0xebc10089fa89a7 0x64c27885ff0c0a 0x1e2457c81d309a6 0x2db455a887d1092) (w 0x45402084d28a13 0x24bc141860489a7 0x134c2bcc19309e2 0x196424c84890a12))) (q (q (w 0x1e2431c8ab516da 0x14262ca887d1092 0x2ca4269898f0d69 0x134e588887d0f12) (w 0x134a253c721094d 0xc0c2ca850916da 0x1a462ed86728a13 0x12240b785790229)) (q (w 0x19641508ab50932 0x77426945798c72 0x2e642bc83150592 0x21f442487890c72) (w 0x2cba269c3030542 0x5bc49785798506 0x13ac34446d18542 0xde24c7c62d0e43))))))))) (q (q (q (q (q (q (q (q (w 0x21b41a08995809a 0x76c511835f0a52 0xb2444e85d91146 0xc5407c867315b6) (w 0xa84269858712d2 0x134e31c85091142 0x14260c980f70225 0xaf415782ad0ed5)) (q (w 0x134e2698a11818e 0x1b440b781930229 0x5be1508ac90912 0x129c235831513fd) (w 0xa844ce805902de 0x21f442487890fb6 0x162c2cd85870cba 0x18e432d859d102a))) (q (q (w 0x2dbc594869e82df 0x5bc24887251622 0x197443e88490f12 0x18e432d858b0b36) (w 0x17c05184d31422 0x1e44428892e8147 0x134e2f3867282df 0x2ca459a45e7862e)) (q (w 0x253407a8b488da3 0x19d402084e507ea 0xc5c4d0810f022a 0x1b645948b9d033e) (w 0x253639a873f0e4a 0x2e2434a82a90d95 0x28461fb8418933b 0x2dea597c09d0229)))) (q (q (q (w 0x8e40e788e70552 0x112c104899d0b52 0x11c08a8111013a 0x1cd43928b29129a) (w 0x8e61c68753136a 0x1b2c2bb86c90269 0xa8418a80f30ce6 0x2ca436880470222)) (q (w 0x4d61c4838715d2 0x48c150831512c5 0xe263ef82a982ce 0xe2434382a90fc9) (w 0x4d609a80c70826 0xaa639a873f1675 0xaa21c4cb31110a 0x2cc41c486871122))) (q (q (w 0xe2658387928553 0x21444da86950362 0x1c92365c791110a 0x1e7442e8891175a) (w 0x32c06986cb0d0e 0x127c09a82a9018e 0x19641818495091a 0x5a09ac6390cb6)) (q (w 0xaf4365c2af055a 0x18e42b88b968da3 0xbc24b1c135129b 0x24bc0958317042e) (w 0x16a41a88b1711ce 0x1c941c686cf0ea6 0xeb41548b37156a 0x108430983f707f2))))) (q (q (q (q (w 0x85e4448ae90836 0x135459182e913fd 0xa3c10342e98c72 0xb4018806f00ee) (w 0xba439286ff11ce 0xc0431c85a1162a 0x1d4a4cec6571112 0xa3a3a9c5a9071a)) (q (w 0x66c5424b298dfa 0xba43a983a909f2 0x32c4448b37133a 0x195c4b1821701a6) (w 0x18e409a83010606 0x2cd618a82f0933b 0x1a7412c81230426 0x1f7c40c81670532))) (q (q (w 0x31c4ce86d10d0e 0xc0c32b8963042e 0x4d42c386390602 0x1c9458a88e6842f) (w 0x1e7442e889112c7 0x22144288962933b 0x258e4ce86870f22 0xf3434388510ea5)) (q (w 0x34c4b18b970da2 0xaa615480c70196 0x48c153821505dd 0x32c069816711ce) (w 0x8e63928239018e 0x1e7442e88910fca 0x214411c87de85df 0xbbc3438791110a)))) (q (q (q (w 0xec4246894d0552 0x85c32e84a3092a 0x2d0209ac639026a 0x1b34150896901e6) (w 0x21f43c48ab505f6 0x19ca10bc5e7162e 0x48c150831516c2 0x1f6c10b80c702ce)) (q (w 0x454026886c842f 0x1a7c18b867509de 0x2c5c43e8789156a 0x1cc0ee821a8473) (w 0xc5459f82c905e2 0x31c0b381230542 0x85c39286f50472 0xc0c24c84890fb6))) (q (q (w 0x18e432d86590602 0x2c5c43e88490f12 0x99c5b18a84842f 0xaa643e884904de) (w 0x1d6c2f582a11319 0x21f43c482a900fe 0x81a154c3150ae2 0xf74050871d03ca)) (q (w 0x1cc023819b09f2 0xc5433a84d50552 0x18e432b8b970ae2 0x2e1a154cb171092) (w 0xc5406381670246 0x1f6c4a687250472 0x19741d8849d0912 0x1a1c44f82170552)))))) (q (q (q (q (q (w 0x4d4424887d114a 0x28e02f86390146 0x1ed209ac6391731 0x1ec451c86b107ca) (w 0x1cd45bc87b70eca 0x1c7c32c848d1622 0x85e3db87b10c72 0x85a11cc2a11669)) (q (w 0xab43c54135826a 0xaa615e82af042f 0xd0415480c70841 0x195c2ca87c10a52) (w 0xbaa09ac1350b0e 0xc5415081b10436 0x1bd41548b5d1622 0x128c24687a90e4a))) (q (q (w 0x196c32e859d0b16 0x1ec431c871f026a 0x1b145b241358f6e 0x106c1d683f90e4a) (w 0x1edc3d884211386 0xc540558a448553 0x253415482a112d2 0x2c5c501865905d2)) (q (w 0x1f1434387bf092a 0x1edc3b28639026a 0xd440e989aa826b 0x28c09a87ba8553) (w 0xab441340a380be 0xd345bb4135855e 0x18dc28b841b004a 0x8642bd42e98c6a)))) (q (q (q (w 0x140457a85db0506 0x1c1c37886990433 0x11c07842ef860e 0x2c34104872901e3) (w 0x127c177828703a2 0x128c24a8655091a 0xbbe5b6882b104a 0x1964304860b05d1)) (q (w 0x20943ba8b6d05de 0xa2c54942e99056 0x1a642ed86010ce6 0x1dd418387070e06) (w 0x1852177c82b104a 0x2e4c2f3c3f9054a 0x1bd641287750a16 0x1bd40e480f10895))) (q (q (w 0x177c4da87350e52 0xbbc14386010bb6 0x125432a848d093e 0xba441588250946) (w 0x125451640f1945a 0x25da174c6871066 0x3c6174883901e2 0xba606381350579)) (q (w 0x1654177c8351742 0x2bdc5208b228cab 0x1f3c18387070d32 0x13e237ac82b104a) (w 0x65c5b78af715ce 0x168437a80d1137a 0x20ac41285a30b1e 0x20cc17786570ca6))))) (q (q (q (q (w 0x3c432a88390d0e 0x2c7c07b810e85df 0x2a4c587892e8ca7 0xb1c10346558e6a) (w 0x139433a828b0deb 0x1954023811101f2 0x123439a873f0ca6 0x20943ba84950ca2)) (q (w 0x29342cd858b1056 0x3c617780f105d2 0x20cc174c4951405 0xbbc07888390d0e) (w 0x28c3d7882f00be 0x3c61af844c8147 0xbbe3b487d1125d 0x25364da85030d29))) (q (q (w 0x2e324b1c2831709 0x2906104899d8d16 0x2682522c60f0a71 0x145a586c99302e2) (w 0xc0c4894b0f8a02 0x99c10149138c72 0xa9c42b4b3b84de 0x2cf606f876a90af)) (q (w 0x2cfe0b8817d09e9 0x149a5a0c50111ed 0x37c3b04b498682 0x24144394b618fc6) (w 0x2dde24a865c96cb 0x280a0b7c88502dd 0x23ac32d4b798602 0x2d94439880f0602)))) (q (q (q (w 0x15a42b6856310ee 0x17e02f80a30c72 0x2d962b1856d10e5 0x102e20582af0c45) (w 0x28c2b6805f1051 0xc4c188869a80bf 0xc461508a708147 0x28da189c31515bd)) (q (w 0x15d430a4a718b2a 0xabc156877896f7 0x2e1e06f82bc970b 0x2e363e68aa30e9d) (w 0x19725ccc59d0cb5 0x1b3c3924b9f891a 0xbac17685730256 0x10622b9c2ed0162))) (q (q (w 0x23da5d3c5170c1e 0xa144ee4ba98b46 0x29ac1668207039e 0x1342ac81e5130a) (w 0x2ebe26b8670975b 0x29c41a386090a2d 0xb5c5464bb18b2a 0x2ed607489ee9767)) (q (w 0x2ede15182a50d1d 0x137e4da84df0d35 0x19ca5a0c5911681 0x33c08a4bb98c1a) (w 0x2fc0814bbb8082 0x40e1ae842a817f 0x14d40f186b906c5 0x1c5c4da46b98a6e))))))) (q (q (q (q (q (q (w 0x7041184bbd86c6 0xacc09982f8977f 0x28d61588a349783 0xd8a13ac275177d) (w 0x2f0e3478bbf8e2a 0x1a5c0bd86c301fd 0xcea5e2c2cd0592 0xaec4f282af055a)) (q (w 0x249e493852293cb 0x2f1e21683b906b9 0x209a5e4c197021d 0x152c4d94bcb81c6) (w 0x2f362078a669367 0x2eba521c1e51485 0x15ac3014bcf8c16 0xd8429a4bd187c2))) (q (q (w 0x2f561fa843a97a7 0x184c5c74bd786c2 0x2724309843c97b3 0xf9c54f4bdb81f2) (w 0x2f7631e8670953f 0x11125efc60f0a69 0xd141ba4be181de 0x2f9631e892e97c7)) (q (w 0x29fc33b863b1595 0x10042154be78bbe 0x2c062c48b0097d3 0x1825f2c63b17c9) (w 0x402030c6af0d52 0x1124221818b016e 0x1aa61f084f6816f 0x19625f5c0eb0859)))) (q (q (q (w 0x121432e4bed8c12 0x2fc6063842c97df 0x294a5f9c0e913c9 0x177c4e64a538a8e) (w 0x65c48445478a8e 0xf842a88966939b 0x178c2ed892e97eb 0x162c31a865a97ef)) (q (w 0x2fee1a0843097f3 0x13ca5fecbed0a2d 0x6341974bff87c2 0x11ac38e4c01861e) (w 0x301624489b49807 0x1224603c6370cb9 0x694073811a9813 0x303606389f09817))) (q (q (w 0x59a607c1db0419 0x2edc1664185830a 0x1bd637a81129823 0x1a3a609c0cb0221) (w 0x44460ac0cb01a6 0x150e3128542982f 0x45260cc0c70d39 0x3ac4954c1b818e)) (q (w 0x3e41b08a069257 0x163c0e588ec983b 0x30860f282ce983f 0xd52611cbb70d61) (w 0x184c1664c258b2a 0x309e07c8361087e 0x442614c18b0201 0x12145fd4c2b83fa))))) (q (q (q (q (w 0x7840ee88f497f7 0x30b627189fe91eb 0x2782491c4511245 0x196a4aac49512aa) (w 0x10ea617c6350b26 0x25c27b4a45948a 0x7c1ab4c318136 0x26404d86049867)) (q (w 0x2a361698a8c986b 0x1fb261bc3bd06b5 0x20ec414856d151a 0x6840464c399766) (w 0xa6c169820c9877 0x30ee0d38c3a987b 0x30fe13382630a6d 0x13d4050817f0d35))) (q (q (w 0x13ca620c26509f2 0x13e2621c48b09aa 0x301a622c149029e 0x14044a64c078922) (w 0x122c26a84f4929b 0x31263088518988f 0x1074625c60f0a2d 0x18d42c7865a989b)) (q (w 0x31464ef8658989f 0xbb2615cc2b0599 0xb544a24c5385fe 0xf0c4df4945855e) (w 0x191c32585c0937f 0x182c3a6848298ab 0x2e845bb474d87e6 0x12544f08c510c16)))) (q (q (q (w 0x16cc2e28a7a98af 0x18243384c59912e 0xd8426b853518b7 0x317e2be852298bb) (w 0x249e312892704f1 0xbe2543c7d9150d 0x18cc4f94c618556 0x834052820e98c7)) (q (w 0xa8418a82d0814b 0x31965e7843c85a3 0x28b2633c6831175 0x136c33a4c698b2a) (w 0x31b654986b118d7 0x8c2637c46f025d 0x38c19d427784ee 0x5a638c42d0856))) (q (q (w 0xc5456d4c738d06 0x31de33d88a898eb 0x31e6341867b11a1 0x1f8263dc64718c1) (w 0x25da63ec75901be 0x18cc53f4c7f8b2a 0x65c24e84f89903 0x10be5e3842e9907)) (q (w 0x83a5e3c6330ce1 0xd2c4764c8580aa 0xf8c1be4c87868a 0x322e47589769913) (w 0x275e2a584ff13ad 0x13da646c13302d5 0x2946424c8f87c6 0x32161ae8430814b)))))) (q (q (q (q (q (w 0x3172648c0d11359 0xda262ec5510bbe 0xa0430043698076 0x13545de4c938b32) (w 0x2f7c21f4bbd89ae 0xbf25efc55106c2 0x441cf886304ee 0x146209dc13b0566)) (q (w 0x5213bc4ff0a96 0x309a431c4ad096e 0x3e45e44c9583ca 0x16b62d685229793) (w 0x2b5a64bc22905f9 0x308a2a5c4ff0a96 0x20ea56bc0470082 0xec1b5483b9766))) (q (q (w 0x2ece1de806886d7 0x315209ac2ab0269 0x293c41d4c238c92 0x29ee44b8a7a949f) (w 0x2a5a544c82d1511 0x291c4f64a979026 0x2c4e2d98b1293db 0x2d725a7c5b7169d)) (q (w 0x3ac59e4b5d81ca 0x31563428c66967b 0x29a2560cb4f1581 0x18f45914a698066) (w 0x2e1e1578b869647 0x2b0a09dc64b0275 0x18dc5cf4ac3854a 0x2a361808a8c973f)))) (q (q (q (w 0x29524fac30313e9 0x7e40aa4a558562 0xbbe3eb82ee82ab 0x2b2a3ebc3cb1779) (w 0x1c3452c4acb8796 0x19063208b388e1b 0x137a515c3cb1455 0xcdc5ec44df8796)) (q (w 0x23d601888f494b3 0x2fda54fc3c7153d 0xf2c5694b39879a 0x2ef61998c8695a7) (w 0x2b6256bc02d15ad 0x157c5a54bd98ad6 0x2fde5a28c409697 0x2ae21d7c3cd075d))) (q (q (w 0x2e8c51c4ab996a6 0x195658d86549473 0x216a590cb311641 0xe542eb485b8796) (w 0xf542a045cf8b9e 0xec2a045d787a2 0x3409d4b538072 0x2b0e0658ac28277)) (q (w 0x2ec23ebc3350fad 0xc455c4bb18aba 0x216e58c885a9573 0x1612620c1371311) (w 0x17b611485b10bda 0x319e2e185b10b81 0x10ba54ac1db1529 0x2992643c401016e))))) (q (q (q (q (w 0x31c4f74a658aca 0x326e02681129933 0x243264ec54d1751 0x16045194c9f8556) (w 0x192c09b82f89467 0x328e16b89329943 0xbda652c5a30cbd 0x1924116c31f045a)) (q (w 0x32a60238112994f 0x9c43384cab8336 0x212c15e4cad8cea 0x32be24a84209097) (w 0x1584658c3471899 0x15e02b80a69967 0x95a053c0a11475 0xfcc20d42218442))) (q (q (w 0x32d618f82f49477 0x13ca65bc32b00bd 0x18f426a86710bee 0x13cc0cd8aca9973) (w 0x32ee2fb85e309f2 0x32f614582831595 0xaa255ec0cb1579 0x254c4ad4cbf81a6)) (q (w 0x19a24adc1370c96 0xae2660c5c70c8a 0x19bc21d4cc38556 0x263429c853b0c1e) (w 0x33162ac81e506c2 0xaf24f4c04b13d1 0x165428f493f927e 0x33262e48014998f)))) (q (q (q (w 0x332e2e585b70029 0x333600780650641 0x2952664c5b51991 0x3c4ad8067199a) (w 0x256c427825692b7 0x2e924adc00f044a 0x158c4534a558d1a 0x81a5d2c7f91142)) (q (w 0xd446634ccd809a 0xafa667c55f03a6 0x12546284cd181ca 0x335664a887699a7) (w 0x335e4018a3d119d 0xda266cc2db1265 0xb4c49949239246 0x131c25a801499b7))) (q (q (w 0x2eae1508baa99bb 0x337e61e83110fed 0x337c670c5d7111d 0xe6441682330382) (w 0x12745434cdf8116 0xe3c0d681a5110e 0x175a671c3970732 0x223c04581f903e6)) (q (w 0x17544498cdf044a 0x33961cc838f0a1a 0x1d22673c29f1219 0x241a674c1690266) (w 0x3bc07c88830c52 0x8443dc803d0226 0x33a40c6832b19c6 0x28dc24e887f150e)))))))) (q (q (q (q (q (q (q (w 0x19642428687110e 0xe5c1cc83d3071e 0x33943fb863307a2 0x1754112825304aa) (w 0x161c1cc838f0a1a 0x226c447889319be 0x16f413a85d68423 0x84444542538732)) (q (w 0x846449888f04a6 0xa94129c0f30599 0xaf4071874884ab 0x241e4d9886a8bab) (w 0x241a671c4a3150d 0x16f443f888b0b0e 0x241c15585d4920f 0x8444498cdf044a))) (q (q (w 0x2a1c486887e8423 0x25dc32c8305092a 0x18cc1cb8399071e 0x17562c38687110e) (w 0x1982483c9810f71 0x7142ea4cdf893a 0x226c10888130462 0x19fc449808b0732)) (q (w 0x2b7c44141c59126 0x25da2eac3150423 0x226c169893d151a 0x224c40985870cfe) (w 0x2ac1664a8d8fee 0x33ae169893c99cb 0x221c075849510fd 0xc0c543868713e2)))) (q (q (q (w 0x20b431c86590cb6 0xe5c1cc838f19d6 0x3a44f84ced8b0e 0x2d3c6768c6699df) (w 0x1fdc4498a8d072e 0x18e4180865a951b 0x2434188813498cf 0xe3c32c849d150e)) (q (w 0x28dc43f83970732 0x220a676c8870c66 0x185c31482f71082 0x2eac0e18a890a7a) (w 0xe641c783d503e6 0x7e41e883970116 0x223c0e1c5d703b6 0x19fc443889b19da))) (q (q (w 0x7142c388930d0e 0xd1c28f41c5951a 0x93c60084f49083 0x76c5114a8d89ae) (w 0xf544c682c9111e 0x2b5c4834ced87a2 0x210c1e282c1040e 0x33c621b8538920f)) (q (w 0x2edc10280230221 0xc6c18e8c6d15ae 0xf1416682cf1956 0x1512679c8430f06) (w 0x33d61e883d50c2e 0xf540ed81e515d9 0x2962576c61707a2 0x1d2252cc68f1526))))) (q (q (q (q (w 0x33de16989251266 0xaf20afc15f13dd 0x19fc4494cf98172 0xf5414c860699f7) (w 0x33f644981c5079e 0x18841f9890313c1 0xf4c48a844310fe 0x289c435490387a2)) (q (w 0x245624a83f51426 0xaac4f0c901150d 0xe3c501830519ff 0x302a680c3970732) (w 0x127454380e7030a 0x245443f8d01090a 0x203426b83151512 0xe641c789031106))) (q (q (w 0x9d40e14903872e 0x241c662888f0bae 0xc6c18a831d1512 0x220c435880d0ada) (w 0xe5c1cc838f08a6 0xc1467f8a888387 0x70c43f8b770602 0xe5c1cc838f1206)) (q (w 0x9d63198813110e 0xe3c5bb830513c1 0x20b2406c3970732 0x240e5018d010602) (w 0x127421680e7150d 0x21fc0e18903090a 0xe5c1cc838f101a 0x186c30c86331026)))) (q (q (q (w 0xcb419487f704ea 0x225c4438cfd0536 0x714449860704fa 0x33ec44d83d5079e) (w 0x224a0e1c8930d0e 0xc1450142758d0e 0x1754416480d893a 0x186c31082ab089a)) (q (w 0x249408080eb0572 0x17561e8808907a6 0x17c499806b19d1 0x203454385d5142e) (w 0xa6c19683290fee 0x20c1cc838f1026 0xa64443889b072e 0x224c303889704ea))) (q (q (w 0x33ec1ea83cf038a 0x10a429241c38386 0x224c34181c2838b 0x33b44e488828387) (w 0x7ce0e081f284eb 0x20ea196c2871025 0xabc3a443cf927a 0x25822eac9cf055a)) (q (w 0x191c33446078556 0x240e3058afc9127 0xf441ea81c10a89 0x24560d2832e920f) (w 0x27860a7814909e9 0x23fa50bc1e514a5 0xb5415b4c0b85aa 0x33a6340889a998b)))))) (q (q (q (q (q (w 0xa8418a8ced0421 0x33ca108cce9110e 0x221c30682c10586 0x225c0e1856919d2) (w 0xf545114ced8baa 0x57c5964cfb87a2 0xcb4301415f8c8e 0x13542828a9f02be)) (q (w 0x285c57e85371116 0x220c67d888f0bbe 0x1e0c0448cf301f2 0x15a467488871086) (w 0xc742ea88970386 0x7e417b81f30636 0x191c18782f90116 0x84454482ab1136))) (q (q (w 0x57e1cc8397071e 0x264c1be802511e9 0xd941fe83e1009a 0x1c5c26b843d0882) (w 0x32ac67d869b1106 0xf140f282c7111e 0x33a444388430f06 0x175444b81c30ad2)) (q (w 0xbdc0f9831b063a 0x191c187808b03f2 0x84454482ab1136 0xcb61cc8397071e) (w 0x220c29b8cfb111d 0x57c07c86090cda 0x15a4676832d059a 0x7cc2ea88970386)))) (q (q (q (w 0x226c323830f05ee 0xe3c1088a890556 0x22c0fc8399072e 0x2514480813c82bf) (w 0xbe40af87b905aa 0x226c3238089061e 0xe3c1088a890556 0x24f20afc399072e)) (q (w 0x7cc17b832d864a 0x93c447888319f6 0x1ee413a860d14fe 0x191c155815f1302) (w 0x33a444382111512 0x22c1cc838f1136 0x57e0e181f9072e 0x176c4cc8b5111d9))) (q (q (w 0x1814628848d1586 0x204c143859d0c02 0x31c3a487d30362 0x2f04486887f057a) (w 0x1e0c1e280890106 0x57c2b488430f0e 0x175444b81230386 0x3142108c2ab05ee)) (q (w 0x9d60af80d10946 0x2e609e80b913dd 0x8461cb80890422 0x24061cb80890171) (w 0x9f414382571025 0x176c5724ced8386 0x1804302848d07d2 0x210c1e28a2d146e))))) (q (q (q (q (w 0x225c0e185690e3e 0x204a1e2c15f0baa 0xf142c3859d04ba 0x33b4103804d008e) (w 0x5743a481c703b6 0x4cc48682bd10fe 0x84431882f31202 0x70c2b482ab065a)) (q (w 0x175444b87b902be 0x8464ee82cc82bb 0x33e2179c8f50599 0x2240ae81410182) (w 0xb5415f40c1872e 0x4fc0a080db02bb 0x3041cb808905ca 0x4fc4f78a88827f))) (q (q (w 0x3941cc8397071e 0x3940ae40c18182 0x22406080b88283 0xe5c1c7813f1512) (w 0x129433040b98732 0x25dc0af40c18b36 0x37c034825c827f 0x20c1c782af057a)) (q (w 0x4404583990466 0x4fc2ce88130b0e 0x21fa09fc15f0386 0xaf407180df19c6) (w 0xe3c09f82b31406 0x4fe0af83970732 0x1ee443f8275150d 0xe3c06e80e301be)))) (q (q (q (w 0xaf4119c3970732 0xabc09f815f0cae 0x16544d1888a827f 0x38c119887f0b0e) (w 0x70c09f8b07018e 0x174c291413f82be 0x17c07281668467 0x24345d942758352)) (q (w 0x14a41948cb704be 0x1d24156893305aa 0x1674242888b1026 0x196c32e85870b2a) (w 0x70c09f81f90106 0x57c31c85d5112e 0xb5465b43c5905a 0x1d241568933121a))) (q (q (w 0x148c2c38659090a 0x18e42ea889703f2 0xe5c1cc8303150e 0x57c41683c5071e) (w 0x9d44434657827e 0xab4486887f146e 0x165432c84850e92 0xc0c54386571116)) (q (w 0xe3c4168639078a 0x2e40fc83970732 0x175444b81c3027e 0x3e4441427582be) (w 0xb5407787b9089a 0x185c57682b7059e 0xbd417e830f0c3a 0xaac05c83d107a6))))))) (q (q (q (q (q (q (w 0x20c3e983c584ea 0x9d409f87870112 0xbe419288d48107 0x7cc1188cf5120e) (w 0x223c0fc808b078a 0x167414386010bbe 0x15a413a80b90556 0x57c0e185d5112e)) (q (w 0x20e1cc80831026 0x10ea05cc4570889 0x25c1be413f86c2 0x7ce02a820a82bf) (w 0x1fda105caa30e91 0x1b840eb40838106 0x24f4416400b8016 0xf1667b808284eb))) (q (q (w 0x21fa32bc45317e5 0xc0c13a43c5878a 0x128c04182d31406 0x82a13ac3c50fb2) (w 0x20c16982751266 0x9d607589f08417 0x1134200868108cd 0xf441e9891f088a)) (q (w 0x11321e2c20b1136 0xbe431082b30202 0x2241e9838f1846 0x4061e2820b07a2) (w 0x3e4166829f1381 0x2eac41681011106 0x76c31680830f72 0x336c4a28748878b)))) (q (q (q (w 0xf1604183c50dc3 0x223a370c6e10105 0x27244418cfb15b6 0xa8418a86e10f72) (w 0x220a370c3c50386 0x1ee431680f90202 0x40631681008f0f 0x31923dcc20b19d1)) (q (w 0x220c3dc888709ae 0x1e1c0e185df0202 0xf1467086e1105a 0x8c408b8a568203) (w 0x188415880bf0886 0xe641e982f905ea 0x20c1e8808b0112 0x2fe105838f1846))) (q (q (w 0x153c2ef8ae310d5 0xf441ea8545111e 0x221c197827d0386 0x2f409e8681034a) (w 0x226c1cb8089017e 0x2f604182dd0416 0x336c0d28a570461 0xf4c2268409027a)) (q (w 0xe5c04580890732 0x2a7a05fc08307a2 0xc7418d84f70c76 0x25f426b8baf188e) (w 0x6340d288870fb2 0x210c3c18a570d02 0x177c105889b0106 0x336c11841178386))))) (q (q (q (q (w 0x22c1cc888f022e 0x2fc44185d70106 0xac41598748817f 0xe3c61180bf05ee) (w 0x45c44140bf8416 0x15142268231111e 0xbe417a86210562 0x308c08080bd017e)) (q (w 0xf541e286e1105a 0x22c1cc83d3071e 0x20a05ec20b07a2 0x2f430d80839382) (w 0xc8c1558082817b 0x20e04480bd0116 0x180a044c3e70bf5 0x1c5c1b1408b8136))) (q (q (w 0x2fe31f8b96817b 0x20e04185d5112d 0x2a1a080c43508c9 0x45e26284b10982) (w 0x1fa426184b30b81 0xe9c27b41c39152 0x16f4468420b89ea 0x70a118c9ed1046)) (q (w 0xde2191c39f0962 0x157c28c438f86be 0xe664df835a872f 0x238a1e2c6490bd9) (w 0x20c04643d1892a 0xc860418320811b 0xa4a0c1c0830305 0x20c4fc42938106)))) (q (q (q (w 0x56041801487a7 0x27521eac083109d 0x20c4f545d58106 0x4e04180128baf) (w 0x218a2f6c0831875 0x20c66445fb8106 0x1d260418cca8dc3 0x33723c1c08312b5)) (q (w 0x30a422140838106 0x1ee60bd81128f0f 0x1f4e01b803b0891 0x1f662b6856910ed) (w 0x1fde1ac85c90a49 0x204e00980150ec1 0xe8400980150675 0xfac279482d86b2))) (q (q (w 0x4c00a87929087 0x10262048622909f 0x70a431c82d0a4d 0x21ca435c40f022e) (w 0x213a43fc5670ab6 0x158443b4883826e 0x14a243fc87f1186 0x131c53d48878b66)) (q (w 0x159c1ba488b896a 0x20642db884e911f 0x4c00a8758912f 0x2406009878a9137) (w 0x29ea445c88b0fcd 0x241e41085c30b62 0x68e0d581a30119 0x2d320d5c0151201)))))) (q (q (q (q (q (w 0x6ec2b9490181c6 0x15ce2018c408377 0x256e656871d0ce1 0x1aea4bec0dd0ef1) (w 0x28a44d346bb8d16 0xef41ae49a3868e 0x27560e58694937f 0xbc0198a070f19)) (q (w 0x27b61e48acc93d7 0x17aa4fcc4d717a9 0x1cf43ae84ab0716 0x281e0cc8c8e8e7b) (w 0x110252bc0dd1699 0x10ea566c02f0066 0xcd419b884d09ae 0x2b96618820895c7))) (q (q (w 0x1d4a576c3d709e5 0x24cc3b54b4d8c6a 0x1fc619f87f0972f 0x2fce1fe80ab087d) (w 0x2d620c1cc230305 0x28427b4b5989aa 0x30ee27f8c9c9853 0x31061fa8a271425)) (q (w 0x81a206c47f0819 0x5ec21e4c659862 0x327610981c6991f 0x10f208ec0350239) (w 0x182457e49039206 0x31c51d4cc98a6e 0x33765c282bc9997 0x338630a866d0a6d)))) (q (q (q (w 0x203a671c43508bd 0x2f8a674c81b068e 0xd4428d4ced94d2 0x2aae1e68aaa99e7) (w 0x150267acbb70591 0x30a267bc5d903b6 0xaac4904c29813a 0x33f61d8851e99f7)) (q (w 0x33fe319871f1671 0x1d7a680c82d0861 0xc41674d039266 0x31c6614d05805e) (w 0x34260e889ae9a0f 0xaac3238a570571 0x342e5b1805094af 0x74c6794d0d840e))) (q (q (w 0x343e5dc82c899e7 0x2942688c26304ce 0xd7c5f04a5183ca 0x7942ab853b1216) (w 0x33ec66582bc97c3 0x4cc64b80129997 0x177c33b4d138566 0x61e0c3813c9a2b)) (q (w 0x345e1fa83f901fd 0x19dc33a863d1671 0x2ce45f286729a33 0x33262ef8cc89a37) (w 0x1d4268ecb130a45 0x34861578d1f855a 0x348e0748401085d 0x1c743ae83dd0d3d))))) (q (q (q (q (w 0x24821eeca9f0bd6 0x2bc440d49218562 0x61c17e4d25952e 0x18cc58c418785ee) (w 0x29d44b44b1990ca 0xfec2394a758c7e 0x349e26b8bfe88e7 0x29162ac83611489)) (q (w 0xafa694c9ef1065 0x24f44194d2b816a 0xf341e586769a5b 0x24cc4be82be9a5f) (w 0x24cc4a3876a92fb 0x7aa699c2d91a63 0xb644be4d358366 0x34e607482be9a6f))) (q (q (w 0x13da69dc56112e9 0x251c3c9415f82be 0x1e4a69fc9331a7b 0x22da6a0c2af055a) (w 0x12c47a4d438a46 0x192c3248d009a8b 0xeac67e4d018c3a 0x18f426a867499fb)) (q (w 0x35262e586689a8f 0x14042bd4d4b898e 0x35365f2892f1672 0x44a6a7c34d0841) (w 0xf6c1d74d519862 0x3556353872e9aa7 0x2d441b983eb00a6 0x108427c81150136)))) (q (q (q (w 0x35662e286689aaf 0x210a6adc26d0a6d 0x1cbe34f8acb0e5e 0x1c72421cb390bfd) (w 0x15944d14d5d8ae2 0x357e4998b5c9347 0x252c08a801f1aad 0xccc28e88549aaf)) (q (w 0x15541b3451d8672 0x2e3a1bbc37706fa 0xabc3a74d61976e 0x1e0c06f87509ac7) (w 0x5a6b2c7cb0fd6 0x18346364d6781be 0x35a66978b8f1ac2 0x1f7c3c180b50579))) (q (q (w 0x24cc6954d6b8556 0x12a625489de9a57 0x3b26acc4c71ab1 0xea427c4d6d855e) (w 0x35c62d086589adf 0x8226b9c58f0cb1 0x1eca6bac04d0ada 0x1e0c5594d7781be)) (w 0x35ee533881a9af3 0x1f8440d878318f9 0x2e364998b8c9afb 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,163421384845592134983488684036),(9,128657491853459),(10,128657491853475),(11,131952268165232),(39,9740061028098951421956),(40,9740205143287027277828),(41,9740205152083120300036),(42,10201727113),(43,62870636630567371377090700),(47,544757697216952384430357291049),(48,1582216129874555527191914881269764),(63,14942214005766452543494),(65,1139539363417579677),(68,508960090381066257),(69,4169459613795195428873),(70,95668115996806),(81,14610172621787475607558),(82,101166412513432),(83,468418894219214865),(90,1008895386972848156),(91,74356907868128918665101461),(92,9187478466035421749398),(94,218258830065735),(95,901179),(96,563012080996155421),(98,959364587500781715),(120,9076798001593969721415),(127,10256777031044749778962),(128,1117015867454062679),(129,8412706208291128754380),(139,1139539363417989148),(142,7969822186296669536391),(154,1466426),(157,120409074008211),(159,463922444504809545),(160,1286297),(170,66498742336049359281422377),(174,1253524),(175,31435650401713008532815889),(183,554629177676250378731163729936),(193,505136059878268190525427335292),(194,8117531250723927548052),(195,75565907348601459046580370),(209,95668317397126),(213,1053962173263577112),(221,1360493835177742709519972781489244339184042007),(225,9298212976966775767068),(226,1062975420973621397),(245,10847144907794660253730),(249,6789194545579406065808),(250,126455515512999),(251,15436439719),(261,53332622811168),(264,1582191372283285980057297462886404),(267,98416492429336),(268,405636854388874081019131767515867754340386),(272,792729753295806604),(278,1126029112009703599),(280,8744788083430233243692),(281,9298240005718412984492),(284,67074169061402),(290,6044306632224107511002792215199756),(295,67076719566910),(297,27490341036051),(298,2550341651),(314,14295572637),(315,486445391383437348),(316,1108017465433841862),(329,132503030710406),(334,1139531116543770772),(340,3837377677625946963973),(360,3959734294),(372,68725986992188),(375,386269332112014665571836854288),(377,1582191372283101476581165808877572),(378,104466155389082),(381,14794640053176776130566),(392,6912696361),(393,6510272571),(396,3959676951),(400,105015910989958),(401,8154447286004326498332),(406,1564859),(408,10872832067),(413,108312768168070),(414,13355991186),(415,116009349562502),(423,9335119940178143903772),(425,11953868503918762827780),(426,11953940561512800755716),(427,11953940565911115702276),(429,14228750533),(430,15302492357),(433,179226167279687),(434,179227241021511),(435,179227241136199),(436,1753287),(437,1884359),(443,98531918798011668768522248),(452,123156175159392),(454,14942340130748496445506),(455,896273505350877192),(456,112710814679174),(459,4169450604950028886052),(460,125908310073485),(461,120407396073606),(462,129203489095814),(464,128657491853447),(471,153826074712310752356334116195437035700228),(473,9887945731261939687428),(482,1085496718316232877),(487,12349014074),(488,4612140935321771196489),(489,74357203020540446424416406),(490,6899879515820582477958),(494,151102985252886795056965713345359145844742),(500,12396644407632368042000),(501,12396716465226405969936),(502,18611139252880031170941630281695674372),(503,131956429430988),(504,131955422757008),(511,14647120165776485146642),(516,1126035161202704531),(517,137455464046739),(518,963886882651070610),(535,1026939476592181396),(546,999917878962077846),(547,283744370790965268),(549,468400752277348360),(558,1121520012542263432),(569,4501428942933745917978),(571,9076793500193768792262),(595,2150173130585465956269840052797468),(596,168800493023393800637966816430639993290772),(613,1135030266232471708),(615,4169450606599229481008),(617,67077390450735),(623,8032096675049588280127517135863814),(626,12913153249393756520478),(628,123160269373598),(644,53328394526728),(645,14647192232167689969698),(649,46734747738132),(654,125351573872676),(673,136904701427878),(675,62129320009798),(677,463926292661215268),(697,8191345281055881388189),(700,508963935651962888),(725,10883876259756947587076),(726,16175161573),(736,1135035763589218428),(743,1135039063399366828),(746,97318390186118),(747,8043699254927503499411),(750,563017031214661709),(755,67076786659347),(757,13503521126143666995246),(758,95668317429894),(760,131957436268718),(761,131957436235950),(765,1053966022695624867),(771,117110539223197),(791,136904701575352),(800,409874299294556180),(809,67072289873940),(810,2474733778134237263694490285244422),(811,968391030222299270),(817,4169292949822187536409),(837,14351864145614343290884),(838,14352044320389790793794),(839,14499438098204019703812),(840,67077793472574),(841,1825580282690812405835944039596036),(842,14647012050793696116740),(843,14794586003383372529668),(844,14794766178158820032578),(845,14610172612439680614406),(846,1212467),(847,15089787958356128956422),(850,3252489),(851,3350793),(852,508960090515644448),(853,3219725),(855,14351918195407746891782),(856,14462598659850004201478),(857,14757800630218742456338),(858,237708063293524588113074192390),(859,15052948535398095282194),(860,149741523498488979248837703033949887004678),(861,10219793473103403728900),(862,3219733),(863,3252501),(866,3350807),(867,16979460192),(868,3219739),(869,16107593840),(871,3350811),(872,16107339888),(875,3318049),(876,3350817),(878,3252517),(879,3285285),(880,1067479020399337635),(881,3350821),(883,3252519),(884,3350823),(885,3186987),(886,3219755),(888,3285291),(890,31434395815928970195705864),(895,3350833),(897,3219773),(901,3350845),(902,401136700218132736694684876804),(904,3219781),(905,3252549),(907,3252551),(909,8449599696438547857613),(910,277332120402588647808542720046),(911,563017031214604365),(912,138555110064225),(913,14499618279578013556770),(914,15053020595190753755202),(918,3285329),(919,1248986026960044997551767982459933386019569670),(920,3219805),(921,3219821),(922,14499618272979467206722),(924,3285357),(926,67793143081153682580200889057141964828),(930,10872832079),(932,1139541012483776675),(933,10872832072),(934,9224362949179656003646),(935,94568872820780),(936,92369849565224),(937,2271899778577775274351287710793772),(940,125355198398564),(943,89070912028700),(944,126454710026342),(945,117658617004118),(949,116559105376340),(955,837765198806908986),(956,136350314676344),(958,1139532766214004890),(961,102815948365981),(963,609131789255712101704511185042),(965,89070643593240),(969,123156175143008),(985,138549337931900),(988,283744370790965256),(1001,1108004270019068039),(1003,3911146645022183063623),(1004,131949516365865),(1016,8117526748223207784582),(1019,125908377247917),(1030,68725986664477),(1032,425883413369146834369548369936),(1033,1053968771273293926),(1043,102265454215226),(1046,1053968221517553861),(1053,12483231802),(1056,3984965149813551734820),(1057,18777536198217863039293849016153014278),(1058,1053962173800874068),(1059,986391133604241542),(1061,120960574849172),(1063,1053965472738410592),(1065,8855464068462991482920),(1067,549494685379813411),(1069,166075409377125679356970471615141194547204),(1071,135802438246554),(1073,128658230165717),(1075,1067470223769706644),(1077,1053963823134769180),(1082,126455112474729),(1087,131956697145449),(1089,70730425507637967457575008),(1091,139103993372868),(1092,6174711875),(1093,9335169522662313492508),(1095,4464621016580968988740),(1097,139104060407995),(1099,76473302856242410617045036),(1101,1053967671761666148),(1130,2023608),(1131,508960089374457885),(1132,51682885484566),(1133,508963939410526255),(1134,47834259308569),(1135,6644285478),(1136,495453140528119849),(1137,454914145604223049),(1138,193133457167108237248782532614),(1139,15089733908562725355524),(1140,68726724984891),(1141,1876077),(1142,2150158270771006118228631549427716),(1143,1458197),(1144,16980517093),(1145,129757741818061),(1146,193138594917351635189179219972),(1147,3984965149814423920681),(1148,486445391383207977),(1149,97858212773896),(1150,97862373548040),(1151,117110337847449),(1152,75566940483363176556175494),(1153,508963389050642454),(1154,16175112365),(1155,9150670558376892497964),(1156,563003286043754525),(1157,495453140527923222),(1158,14295646365),(1159,193140408490553001469529890820),(1160,562997787881611284),(1161,68725181472797),(1162,855785096082595993),(1163,495453140528414761),(1164,12349227080),(1165,14966276206),(1166,53332488675360),(1167,10403119255),(1168,1139545959749345443),(1169,136903493476536),(1170,14295695507),(1171,1121528264114610374),(1172,9076770979996407218326),(1173,1013428677710069917),(1174,15772459181),(1175,2150158270771006118235229424582662),(1176,8188051515),(1177,1507491),(1178,1004422574141300882),(1179,1335444),(1180,2056361),(1181,954858789118541908),(1182,1532088),(1183,139104060407956),(1184,97318121373740),(1185,95119098560648),(1186,1253523),(1187,12349284499),(1188,27204003916433218269806615),(1189,436895897662758932),(1190,2048768509300306193827614299308036),(1191,990912329042010260),(1192,544992186539212836),(1193,120409074065542),(1194,563003285440004116),(1195,68726255222829),(1196,16980418733),(1197,302091223419751159163781742658),(1198,1062952328209211555),(1199,563003285440167968),(1200,117110337847453),(1201,4169450608248966471721),(1202,8191327264458147020934),(1203,508966138500931664),(1204,483350),(1205,6308741171),(1206,279256166205636650),(1207,468414498119122961),(1208,51682885672982),(1209,15034212507),(1210,499958389490360388),(1211,8389492796),(1212,4169450606599229276177),(1213,544994935452770340),(1214,136351791128696),(1215,563017031214735420),(1216,1532057),(1217,116012168552597),(1218,463910896545333256),(1219,4612172464368527048740),(1220,8191345281055680061594),(1221,409607),(1222,56629009989673),(1223,138554572218465),(1224,554002134774620196),(1225,328785314464317460),(1226,3837251568591855493145),(1227,1062962223813861533),(1228,3837138964855463813125),(1229,16980418765),(1230,247607956756579826726766428164),(1231,990879889488969749),(1232,328785314934104084),(1233,3726656680789190975524),(1234,3578997135614385790996),(1235,454914145604149268),(1236,454911396825079828),(1237,3837377677627759034388),(1238,3726679198787327729684),(1239,4169419070954866581540),(1240,3579096243393221804052),(1241,486445391383535689),(1242,14610298737421724516418),(1243,508960090381426720),(1244,3726625148992582090772),(1245,4169432588350818648072),(1246,3579051196402905620505),(1247,15302434957),(1248,1458345),(1249,50583374045204),(1250,12961311744026088150908747689018572804),(1251,1947311891813782304172406491709446),(1252,47832916967449),(1253,544758000333760900841534439432),(1254,563003286043729945),(1255,2039986),(1256,125908645748885),(1257,436899746758762521),(1258,982954919004692093313122091012),(1259,463926292795432998),(1260,8449171802788779958292),(1261,1126029664986677359),(1262,193138595101796555179694358532),(1263,67626139820052),(1264,436900844995321877),(1265,454910297112125460),(1266,972894629849628806),(1267,1728660),(1268,3837359656632314044433),(1269,14361993223),(1270,30830265051100522454581254),(1271,1532052),(1272,1384596),(1273,563017030140657693),(1274,68725986779165),(1275,74961665948361059875356820),(1276,53332153114694),(1277,13745237680136),(1278,47830433693704),(1279,8389378110),(1280,53332421566534),(1281,8389361724),(1282,1080989263283986477),(1283,436900845800628241),(1284,67626139820100),(1285,563000536661000252),(1286,92368037421161),(1287,3837377677628765667349),(1288,50583642480708),(1289,50583374045252),(1290,12818817118),(1291,62129320009769),(1292,995415926924337330),(1293,130300517498972),(1294,193132549993065123368197554182),(1295,756671264898981928),(1296,8191322758108935512214),(1297,1071983719337214118),(1298,7969885235041178214486),(1299,29319919527919614859747397),(1300,31435797966661147397750805),(1301,262472003526792244405626601478),(1302,8389492828),(1303,1058450378587521197),(1304,995408229403304106),(1305,1067482317055287474),(1306,1126004372998037667),(1307,563017030879158357),(1308,153825576535800734017895211149123263905798),(1309,116004651442196),(1310,1080989263015518249),(1311,3726625148994528288776),(1312,141574081327815601633653580674026558242820),(1313,463918593730748441),(1314,3800452665382795550758),(1315,1139541009463378020),(1316,51682885648409),(1317,51682885672985),(1318,563000536660934676),(1319,126456320303162),(1320,495453140528439337),(1321,62129320009766),(1322,2150173129678439523142843855552528),(1323,76473634730983856660488326),(1324,13792322647638064941482509271346233348),(1325,554626153516774707917492453380),(1326,1130524467246309524),(1327,8412724196295184293984),(1328,34088216289321),(1329,3959808041),(1330,3726571092053426774024),(1331,1876180),(1332,3763523139640452431888),(1333,468399103009906696),(1334,141570425950819764567814723265310247419908),(1335,4169450606598088400937),(1336,4612235519711112863829),(1337,414377899861377029),(1338,7969961829220124966971),(1339,193138594917351632440735694852),(1340,747937150781231509090952775926875795875586614177655029766),(1341,1117021365079736440),(1342,14610226646838981910546),(1343,67077793439806),(1344,14757827656764711682078),(1345,4169401049959085973529),(1346,23576488718437918248665092),(1347,1053962173263609884),(1348,1053962173263855674),(1349,1507475),(1350,6789194519736251809879),(1351,137455463973027),(1352,1067415241073754160),(1353,1765453939110707206),(1354,135255433273383),(1355,1053962173263740972),(1356,2150098839976533167854894152990724),(1357,2251510887994791519974630409420804),(1358,999917878961684551),(1359,2292174757820739162940200003551238),(1360,382828510462550021),(1361,12349317267),(1362,123157651628128),(1363,131953744650352),(1364,16912900220),(1365,277332120402588623616199491590),(1366,3615787041520936583203),(1367,391853302507315220),(1368,56631627399209),(1369,1116981778567045240),(1370,436871705521192977),(1371,1507349),(1372,18777536198219676280431294076728623120),(1373,2056340),(1374,50583239335955),(1375,9335119983066211024996),(1376,9335119983066211024940),(1377,46730989215763),(1378,3837107435809445978117),(1379,1582191371074175674986433171587076),(1380,4169401032363879833612),(1381,262472608284849956899566780422),(1382,6308945927),(1383,896273505820680260),(1384,153825576535818068200833542486939473788934),(1385,262472608284872478747336753158),(1386,3837233542096906035205),(1387,193138595286318047908881178633),(1388,34155991781797499349868585),(1389,62129319690299),(1390,954852741670437013),(1391,53332152926267),(1392,436895898602283033),(1393,14362091587),(1394,31435650401695414199025681),(1395,2271892346101135253292025345753104),(1396,1677885447),(1397,1080992568060772464),(1398,436900847076089929),(1399,409874300838060052),(1400,139103993372892),(1401,9224362949183414198299),(1402,508965588745101360),(1403,53332421550100),(1404,508965588745101348),(1405,533578869803671773889447727650373778849796),(1406,67077793439838),(1407,1053962173263708200),(1408,119687825596956837415600194),(1409,98417566302248),(1410,139104060530908),(1411,1212563),(1412,564532698138107373520033136656),(1413,837758601670074426),(1414,328785314866995220),(1415,486447590608248900),(1416,7583785007),(1417,1139541013222342768),(1418,302088805383567908729929359381),(1419,6510043167),(1420,16911982642),(1421,999503),(1422,1926992330709070757955680631570436),(1423,8187551775),(1424,136127071398036826470888273034426607255556),(1425,53332421550106),(1426,52232909922324),(1427,427859558866821140),(1428,14905473641656705450000),(1429,14462679751585358856222),(1430,1139548160047939757),(1431,220690126978818056),(1432,5704802324),(1433,105784551419031454325391380),(1434,549471593488007194),(1435,6510313551),(1436,279807999890746491212096733190),(1437,499956736397221924),(1438,89070979162196),(1439,53332488216599),(1440,481942341511651369),(1441,490942942623146004),(1442,6510207008),(1443,6571802793738510381642197017845764),(1444,1876037),(1445,4169419062158102487081),(1446,20771682447852075387847992645631098924),(1447,1139541012483776624),(1448,46734680629268),(1449,15973802119),(1450,2147688455),(1451,468430990793293859),(1452,53332421550112),(1453,8187830331),(1454,89070979162136),(1455,3837251552646923583513),(1456,1035916984737120284),(1457,468400752277372933),(1458,125352446599209),(1459,16979460168),(1460,23576488718437918248607748),(1461,139103590449325),(1462,486445941138989091),(1463,184663529318678545),(1464,3837125451857222836232),(1465,1260140483612286810789112826616193675690033156),(1466,382823562593116179),(1467,563017030140862524),(1468,68725651234861),(1469,549500184615862322),(1470,7971266780119782930207345771823140),(1471,3959676953),(1472,16912646268),(1473,44531328547216897752445460196662411280),(1474,16644464760),(1475,1286291),(1476,3837377657284981891077),(1477,98531291685284252786163750),(1478,101166612840476),(1479,193138595692164431928665178116),(1480,468400752545832995),(1481,8052374124126931631161220175904774),(1482,31433584114150981452881941),(1483,116560581771348),(1484,563017031214399533),(1485,756671265435885608),(1486,17614096571487847502423012084151386128),(1487,68725584339004),(1488,8449171795641484419092),(1489,62129655578703),(1490,9150611997834485768276),(1491,3984965149814021595204),(1492,4612154448320548675625),(1493,483366),(1494,2089281329887581976379436401238041),(1495,67077592064087),(1496,4612194980717128228937),(1497,108312365498509),(1498,14295720089),(1499,1769950940862922756),(1500,7382482995),(1501,184665178854596613),(1502,2150185509078721673959301611405318),(1503,215510050996295),(1504,1126004372997906579),(1505,212947450041573385342862540804),(1506,1744450649112204177523799582883844),(1507,8389509214),(1508,436896994557108244),(1509,959368986084155450),(1510,1876053),(1511,60479649800275),(1512,4169459609948582707241),(1513,4058752127208774099017),(1514,51682885673030),(1515,463922444504834121),(1516,4169419077551936348201),(1517,51682885484569),(1518,7382745179),(1519,4169459613248057319446),(1520,67103352950392209443446825),(1521,3837377674879584247878),(1522,304556826521888394964130463750),(1523,18777434768835057305868570759885094918),(1524,990910679707459780),(1525,990910679573217437),(1526,68726725304412),(1527,121504424476732),(1528,990910679573217301),(1529,47833453600787),(1530,508966138433773641),(1531,119687235224564391571881990),(1532,68727060914236),(1533,959382179283705925),(1534,4612172464368527310916),(1535,508960090515800137),(1536,101166881431585),(1537,2271904730338006225374926619557934),(1538,980486293957030778804621639746),(1539,68725584134173),(1540,68725987041340),(1541,14295646361),(1542,1384469),(1543,101166882299943),(1544,14499438100403311394820),(1545,382819713698390024),(1546,118780098020886115820675078),(1547,973046562987099060803037364230),(1548,417813),(1549,81915763957768),(1550,463918596079820825),(1551,1393944954803470532306562123364968728857985028),(1552,56629009915926),(1553,138002401026172),(1554,802222928558244470100358373380),(1555,463918595274227737),(1556,53332622581777),(1557,1844859075298320367636),(1558,68725315715103),(1559,68726657876013),(1560,53332622319625),(1561,11953940565911115702281),(1562,508966138500227081),(1563,14228693133),(1564,12483108922),(1565,563006585048506409),(1566,16174620838),(1567,468430992672432175),(1568,3579091739247999885385),(1569,53332421509149),(1570,436893148413927445),(1571,53332421115933),(1572,486445941139071012),(1573,486445941139333188),(1574,3984965149813551693844),(1575,68726658211900),(1576,563009333223923732),(1577,36874525160251198638628890),(1578,16711024736),(1579,1031393040654835732),(1580,9335169524312118607992),(1581,7382786142),(1582,508963389251969097),(1583,16040943845),(1584,137451705688218),(1585,68725986787357),(1586,31435650401695414199042065),(1587,68726724976685),(1588,68727060865116),(1589,67076719362079),(1590,118479231764679692147359750),(1591,10404391531424638001170),(1592,8117540287063797284998),(1593,136900070490224),(1594,7584145467),(1595,136903425753172),(1596,16711123056),(1597,139100973129882),(1598,1026909785482362908),(1599,68727060865084),(1600,68727060881470),(1601,563003285104205849),(1602,8412706206641659936916),(1603,74357350594493037107789976),(1604,3837359656632179630088),(1605,15368953916),(1606,8117409651884117090444),(1607,423386199232077855),(1608,3726679198787327729689),(1609,4169459613798752444461),(1610,463918595274252313),(1611,9224430485583491866778),(1612,1531925),(1613,328785314934104086),(1614,97867676278827),(1615,14295720093),(1616,986392784549593245),(1617,2039971),(1618,4612235513113438814253),(1619,129205167079599),(1620,184665178586136593),(1621,436871705521209361),(1622,8188051503),(1623,563003285440069652),(1624,3984965149813551734804),(1625,4464598510128509558804),(1626,102816082641050),(1627,544757697217028950022069100585),(1628,508966687786893403),(1629,18777597057830910717698743723733753862),(1630,2292174757820923607862939163631622),(1631,3837377677625947004933),(1632,1139536614571860141),(1633,12550865044),(1634,1458329),(1635,4612194982366663966756),(1636,508963939410493478),(1637,9335160489621649588309),(1638,3837251556495415623705),(1639,4612194980716322562053),(1640,12349317273),(1641,563009333559468052),(1642,8854941615169537908761),(1643,9150666049826107293801),(1644,16711491747),(1645,1384611),(1646,16644210808),(1647,563009333559263261),(1648,31435871780657390397308966),(1649,1117015867454554199),(1650,27490341003283),(1651,14295474227),(1652,1026915278745280556),(1653,1532073),(1654,17282033001073361610727133560252383248),(1655,14295572633),(1656,31435871780660140518457367),(1657,3837377684775725506565),(1658,14499438113598524669956),(1659,127006881472551),(1660,11946647699),(1661,139104731414715),(1662,468429892825489444),(1663,2535581008456349590017015153819654),(1664,9261296970277437530260),(1665,101165539934236),(1666,507911),(1667,12550864917),(1668,4169419070954866581545),(1669,5354813648654648176182131672875017),(1670,653663775470538107444107870224),(1671,7382482982),(1672,4161151023),(1673,75565907425167600715538579),(1674,62129319952446),(1675,10256772556582583205911),(1676,279802861439459256778939826182),(1677,18777171050467883509445897014997024774),(1678,139103590629488),(1679,98417566171176),(1680,12013862952),(1681,1026939476726423705),(1682,76472675639914607999221804),(1683,508960090381541449),(1684,123155235209274),(1685,123157651128348),(1686,123157651128378),(1687,647230),(1688,116560581828692),(1689,116559575195732),(1690,10847144907794660253733),(1691,136350784495736),(1692,14295695513),(1693,4464612024227000295492),(1694,1008907482473635936),(1695,123157651595360),(1696,15033852000),(1697,129757405282400),(1698,1582208708279354790900325788229636),(1699,6510305342),(1700,1139548159443837101),(1701,1139548158436941981),(1702,1260139122482819109703493960253169580470566918),(1703,454914145604182036),(1704,3579091706258489786385),(1705,1260143205206608170497214324796108801478541316),(1706,2760969),(1707,2271870063785038429046003443376148),(1708,1139548160047816861),(1709,4058752127208773902383),(1710,277332120513269112250800029742),(1711,101165607067672),(1712,7971180112830798600502005077164036),(1713,98417834737708),(1714,6899838970221339934748),(1715,1080952981548081264),(1716,1967557158379445190462033237164036),(1717,1008909132478808092),(1718,954861537763459221),(1719,490945691871977504),(1720,563017030409355341),(1721,563017030812082268),(1722,4464440855001540362265),(1723,1134996177076527228),(1724,9150427328808548999288),(1725,116559776088108),(1726,8412557552662201335836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438522,get4 s2438522 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438522 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f9a6bfc93d1079 0x1f9a6bcc8211af2 0x103c0764ab39566 0x9726c0c2b7055e) (w 0x12d40418749044e 0x15d438e408382c6 0x360e48288b6844f 0xe226c2c2af0f25)) (q (w 0x2a543394389926e 0x24f43d74a959756 0x11c41fc812e9b0f 0xcd419c853488e3) (w 0x362e49987589b13 0x107a48cc9471231 0x347c15b4c4b9896 0x1e0c5b089ee9a3f))) (q (q (w 0x4a6c7c7e31b1b 0x271a689cd130c92 0x27ba4e3c047009a 0x1d1c2724d919aca) (w 0x4345a889c69b27 0xce428b4d95805a 0x3e440b4d978666 0x59c09980169b33)) (q (w 0x35de6bb87e89b37 0x36760ee81cb0409 0x36363f18d8d1039 0x1a526cfc26f0e39) (w 0xaf26d0c1cf0392 0x171454b4da381da 0x1446aa83e89b4b 0x36a615089c89b4f)))) (q (q (q (w 0x237c39a86e503d5 0x36ae28b8b0f0a06 0x145c06580d31299 0x36b61a3855d189a) (w 0x35c208dc0e50235 0x36443f64d71893e 0x36366c688369b5f 0x12a26cdc7831b35)) (q (w 0x12a631d863d0c16 0xfa26d8cbb70595 0x36ce30086030752 0x81a5cdc5691735) (w 0x183c20f4db58ad2 0x340e4a38d02883f 0x24326afcd5f1985 0x103c1914db7855a))) (q (q (w 0x8c628682308647 0xbe2660c4b51981 0xcc4f64db98c8e 0x29462a68a5093db) (w 0x253202fc1f900bd 0xc6c530494d8672 0x32de0fc8cb694c3 0xf724e3c02d138d)) (q (w 0x18cc25443dd879a 0x32ee2ed8cba8953 0x1cba68dcd2f1a35 0x1584420472f966e) (w 0x271e1e389c69a5f 0x34de4028d370f8d 0x343e0f085e31a1d 0x312e1a685971895))))) (q (q (q (q (w 0x5e40bb896b0595 0x36ee09a82b682f3 0x5c458f860d0595 0x238c24f8dac9b7b) (w 0x30c20648e38b2a 0x2ee65dc89c8881b 0x2d6e412863f16b5 0x2eaa6d6c5a10a2d)) (q (w 0xc429c4c0f981e 0x38c3c54dbf8066 0x370e07582be9b83 0x371626184b31a25) (w 0x10b23a4c7490cd1 0x3843c54dc793ce 0x35160228d4481c3 0x10aa6e4c64b0029))) (q (q (w 0x1874324864b105a 0x37363238b2c9b97 0x3e45dc8cf7059d 0xadc1568b3c9773) (w 0xd2c1bc4cf7857e 0x374602689849b9f 0x5a6e9c3fb0879 0x24943af4dd581c6)) (q (w 0x376649287b29baf 0xafa6edc9bf0865 0xb41bd4ddd9aee 0x189c4944ddf8066) (w 0x15442a987f29bc3 0x4ac36786b68aa3 0x378e325882c8d6f 0x14826f2c0e30f25)))) (q (q (q (w 0x274415d4de78b76 0x37a6324862293a3 0x280c61783b1094d 0x38c3bc4c2f92ee) (w 0x37b6234882c9bd7 0x37be3f38b851219 0x2f6a495c44f1255 0x3e44b44bdb89ae)) (q (w 0xaf449089009be3 0x37d62c082fc9be7 0xb2c0f481e713b9 0x2cac4ad41e78592) (w 0x1e2a595cb1b0e6a 0x12345084df7801a 0x37e649e87ce9423 0x37f616c8dfb99a2))) (q (q (w 0x1f3a6ffc93d105d 0x1940c14b0b9616 0x60e0b5816700ce 0x145a64bc649192d) (w 0x28444a6851b183e 0x37d63248df4983f 0x856153821512d9 0x2262153c94d0a35)) (q (w 0x198244ccb1b0c66 0x169c3304e018b42 0x381647781149c07 0x24ba701c49f1c05) (w 0x24d23c6c84d0f1a 0x344488493588fa 0x382655982be9c0f 0x1e32705c7d91005)))))) (q (q (q (q (q (w 0x5cc223478d9102 0x22062e18996888f 0x22fa4cbc4931a9d 0x80a6a7c7e9097a) (w 0x106a706c55f03a2 0xeec2934e0f87ee 0x384e4de887a9c23 0x350a70ac3f30c45)) (q (w 0x23b26a1c5870b46 0x72c3474e178546 0x2afc2d788c29c33 0x161c6284abf9626) (w 0x2b042d7881e9627 0xe410745af969e 0x12bc1d04ac1806a 0x137c52544bd897a))) (q (q (w 0x2d3e370852889bf 0x124c2438417054d 0x38761fe843e9c37 0x161c2ca85231035) (w 0x379e4168de69c3f 0x2282710c04306f1 0x2cf415d4e238b2a 0x11ac21e4e258fb6)) (q (w 0xaac48687cc9c4f 0x38ae64f883c9c53 0x24aa716c3ab0a2d 0xf9468d492b8802) (w 0x5cc3dc4e2f87b2 0xd842aa85388f73 0x3a422c81209c63 0x7442d189868243)))) (q (q (q (w 0x47601b811c930f 0x37ca719c67b1041 0x27ba6f9c2ab0c52 0x9945f24e3581c6) (w 0x242a71bc6710cee 0x38e62ef855303ca 0x27b2706c2871c19 0x38ee21e843b01fa)) (q (w 0x174271ec45117d1 0x19ca2e8c393073e 0x38fe18b82eb04d6 0x29d2720c22f05ed) (w 0x156c6634a75862a 0x39162e281aa9c87 0x32d62f682231969 0x1ea2723c5a30cb1))) (q (q (w 0x32842eb4e49993e 0xbac0ed8c9c8baf 0x5b264ec2a10592 0x135c2204e4b81d6) (w 0x188c1568c709c9b 0x1eb2727c6290802 0x2cf43ed4e518f06 0x3956389872a9ca7)) (q (w 0x19826b9c6351ae5 0x24ba72bc59d060a 0x378a72cc28b0506 0x9c456b4de38c92) (w 0x7946108a51059a 0x33362ac8ccc9cb7 0x386a539c0d314e5 0x32fc4d189b90196))))) (q (q (q (q (w 0x2dfc17949a38aca 0x305c38a4e5d8542 0x5fc4f68365008e 0x27240ee81e503c2) (w 0xfd421f8a4b059a 0x66c0894e5f81f2 0x18e430a4e618092 0x39960f282cc9cc7)) (q (w 0x12c733c28b040d 0x17840f1853a9cd3 0x34d60fe8d349cd7 0x10aa433c8671135) (w 0x54009833b067e 0x5ec07f4e6d8742 0x60a07fc2cd0592 0xdea0c1c13712a6))) (q (q (w 0x1ac41eb868f008a 0xbea737c9e9125e 0xe6a738c2830516 0x23b2739caa31266) (w 0x39ba73ac1c9039e 0x237c166827101f6 0x136430885070a0a 0x29147188a010a76)) (q (w 0x29162b681e506c2 0x28b2718c1e514d1 0x307a5fdc51f17f6 0x822737cd71068e) (w 0x66c02384f90142 0x9041218d749cef 0x16542ae85169cf3 0x10145a7833e9cf7)))) (q (q (q (w 0x39fe1f184f29cfb 0x29b2740c9ed0881 0xfdc5774a6d94d6 0x178c1ec8b390d6a) (w 0x1804302809f02e2 0x204a0b8c1150222 0x5a2577c64b0c92 0xa2c2f54e83996a)) (q (w 0x1bb45c4807f0eaa 0x15dc10d8a990de6 0x2dfc178867301e6 0x158c5d581dd12d2) (w 0x2a6618a82a10c66 0x36dc742c2af0ec1 0x20da743c8a3121a 0x108c73e4e8993de))) (q (q (w 0x125c4e94e7d8806 0x11c0ee8a5893a7 0x3a2e65f82090406 0x19fc4668d731595) (w 0x25da746c8590f32 0x128c6344e8f860a 0x1a3418d84d29d23 0xe941aa870f0d5e)) (q (w 0xdcc04d80f7003e 0x252c57b89df13a6 0x125c0688115021e 0x35cc2ca8d9e86ab) (w 0x324a269ca2d0ce6 0x98c5344d9f9672 0x24cc74282b69d27 0x3a561818a029d0b))))))) (q (q (q (q (q (q (w 0x8a425b84ad1025 0x1e6c51a82f718e2 0xc947424e978556 0x113c5f88b6e9d33) (w 0x228c49784850802 0x2fe40608c070cba 0xc0c5bf8a631226 0x1f0c44688590f32)) (q (w 0x3a14169880105aa 0x63c0874bf18c66 0x271c08a4e9b81ee 0x162c2ff814d12c6) (w 0x3a6c32a8b3917f2 0x113c21680c716de 0x128c24888a30802 0x21643cc8485094a))) (q (q (w 0x15a427582d50f86 0xb5c46582d31002 0x372a4b1c6331d0a 0x3a5c3b086490bf6) (w 0x228c200844f1c6a 0x2dbc74d86551c1e 0x207446089ef018e 0x395c2ca858b0b36)) (q (w 0x2fc441b89630cb2 0x21643cc86331d32 0xb4c40082d50f86 0x78460845fb9d0a) (w 0x258e1b289ed0e2a 0x10fc30983fd05e5 0x264c088804112c6 0xbce07c8b6f1d36)))) (q (q (q (w 0x216447a869d0599 0x3e41698801111a 0x1a7674282d50f86 0x3a224e3c1951951) (w 0x32406789c71cba 0x22bc07c82f3018e 0x223442c87990bf6 0xb4c40082d50f86)) (q (w 0x2dfc74445fb9d0a 0x2fc674282d50f86 0x43c223817511b1 0x31c5f84ca981ee) (w 0x3a1416a87c31952 0x13842ed8e1697e3 0x19cc1658b751542 0x1c7c18e8b1f13fe))) (q (q (w 0x22bc49586331146 0x21643cc80f717e2 0x200416a87c3111a 0x17ec3f18e8505a6) (w 0xdec6128a1097e3 0x1c3c1b384e50c0a 0x1c5439f828b013e 0x305435a89ff0d16)) (q (w 0x2b5c088811301a6 0xb3c15182a503c2 0x223442c87990596 0x27435a470f89d6) (w 0xc6c56b82070226 0x223442c87990582 0x19bc30142c189d6 0x309635a828b013e))))) (q (q (q (q (w 0x2a8402380cb11e9 0x267270bc10f0226 0x34c065859d0b2a 0x27c10481110c0a) (w 0x385c35a828b008e 0xb04166826d03ba 0x18cc451871f0e1e 0x21643cc88af1256)) (q (w 0x13ac16a87c3111a 0x232c16988010ad2 0x17ec3f18e8505ae 0x9b461242c197e2) (w 0x2d8c5db86d28e1f 0x30940398283033e 0x3a1c525870f059a 0x1f0c44688590f32))) (q (q (w 0x20042b484eb05aa 0x3a1416b88cb05a6 0xb045f885fb0fc6 0x258c5f9869c8da7) (w 0x31c02680470036 0x21643cc810f0226 0xb4c40082d50f86 0x2b5c47d469d9d0a)) (q (w 0x2724167829f03c2 0x2164160869d0da6 0x200416a87c3111a 0xb065f88e8505a6) (w 0x10847078ad511d9 0x20746c7805f090a 0x112c302859d0b16 0x21643cc828b013e)))) (q (q (q (w 0x15a416a87c3111a 0xb5c46582d31002 0x1ad234ec8a31d0a 0x41c085869d0af2) (w 0x20042b4888d0f32 0x3cc16b88cb05a6 0x15e674282d50f86 0x1e646b08d0f0d61)) (q (w 0x76234ec88d10b2 0x197432c82430b2a 0x1b6c4f7805f090a 0x82408a868b018e) (w 0x1a7414580470896 0x3cc2b488590f32 0x18cc38f85791542 0x232c27581a917e2))) (q (q (w 0x228c169880105ae 0xb0407c88af1256 0x1f8c74282d50f86 0x26c4ee468b8bf6) (w 0xa1c5c886050dea 0xc5418d8d8d0b3a 0x1c7c2bc8aa10d16 0x22bc49586331146)) (q (w 0x21645f882c101f2 0x13ac16a87c3111a 0x232c16988010ad2 0x1f8c0d48e8505ae) (w 0x1a1c46442c18bf6 0x1a0446642c18582 0xaac65042c18582 0x90c73b8ae68af3)))))) (q (q (q (q (q (w 0x2e622fdc5931cf2 0xc04176468b8602 0x1b4e5e087608d3b 0x8bc40e880d0fc6) (w 0xaac57782f70452 0xb0445c8395064a 0x66c34f470f9d0a 0xf7438e849909f2)) (q (w 0x17ac3ae84d509b6 0xc5433989ff0ebb 0x17d4387883714c6 0x1e6432786330d12) (w 0xb4c400888d10b2 0x1f0c16b82c11172 0x1c3e2b78e8505aa 0xaf2457c63f1261))) (q (q (w 0x121427a819716c2 0xbdc519822f0cd2 0xc9445788370556 0x22e438788cd0c86) (w 0x3a1416a87c30582 0x258e18d8d0e9263 0x2b44301859f1975 0x19a440e8485050e)) (q (w 0xaac17b8a330452 0x2a7c3218325111a 0xb543e1856912c6 0xb4c40082d71196) (w 0x232426a87991d0a 0x216438788cd0cfe 0x22e449884db0ade 0xa1c4cc4a338582)))) (q (q (q (w 0x66c5428a7915ab 0xc5431f82a1032e 0x2eac0ee896901e6 0x20740e88cfc95df) (w 0x161c2db88c11472 0x13e4242866915e2 0x2a7c519883715de 0x24c426a84db12c6)) (q (w 0x19fc32188c90ad2 0x21643cc870f119a 0x22e41698801111a 0x1f0c16b88cb0582) (w 0x1c3e2b78e8505aa 0x1962498c59d14dd 0x1a22519c6370912 0xb5c16085f50c9e))) (q (q (w 0xc2c5c146899d0a 0x1c0c39a821f188e 0x2a1463686ab0dda 0xf9c1ed84f10bb6) (w 0x2e444cc86050c02 0x28d436946ed850e 0x233474283250c8e 0x176c5648a788da7)) (q (w 0x3cc0ee84d500b2 0x2eac4578e4b0ce6 0xa845bf831512d2 0x1f8c3698837196e) (w 0x258c195888d0f32 0x1f0c16088b90d12 0x200416b88cb05aa 0x16640e8e8505a6))))) (q (q (q (q (w 0x2dfc45784ed1471 0x1d8671a876094df 0x20dc3238b61946a 0x125c24588a314de) (w 0x207402c819711ae 0x223442c87990dda 0x1a244668963064a 0x1f0c16088b90ad2)) (q (w 0x200416b88cb05aa 0x1662428e8505a6 0x1bb6742832516c1 0x2e4430283e715f5) (w 0x228c376881d050e 0x235c5dd84970e6a 0x223442c8799032e 0xb0445c856912c6))) (q (q (w 0xb5c46582d50f86 0x18f431d82d31002 0x20dc63d81230c62 0x1a2446680590c7e) (w 0x2302376ce85064a 0x207440988f70b8a 0x1bb43f186d31942 0x18fc33488370556)) (q (w 0x121402c86310c12 0x20042b4870f064a 0x3a1416b88cb05a6 0x92a02cc689119a) (w 0x18438182130616 0xaac32382f7032e 0x20dc27a831d1526 0x176c5428acb1ad2)))) (q (q (q (w 0x181430083e707b6 0x21643cc82871332 0x23344b18325111a 0xb0445c85690d12) (w 0xb5c46582d50f86 0x16474282d31002 0xaf40e288a280c3 0x23041aa8dcd0b8e)) (q (w 0x13d41f384db1a9a 0x65c46b8c4709f2 0xbdc36982130fc6 0x21643cc82ab0c8e) (w 0x23344b18325111a 0x1f0c16088b90d12 0x3a14169880105aa 0x186030881d00b2))) (q (q (w 0x176c57783dd09f1 0xc54457867309aa 0x18441b8b7f0c7e 0x223442c879900b2) (w 0xb0445c856912c6 0xb5c46582d50f86 0x16674282d31002 0x103c5dd87370955)) (q (w 0xec465b88ed0d1a 0x17dc57784f9090a 0x3cc0ee84d50ae2 0x25a45d588af0ce6) (w 0x20dc5bf863f062a 0x258c44688590f32 0x2e72030c7c30ad2 0xd5455a8e9b0b12)))))))) (q (q (q (q (q (q (q (w 0x1f8c451819701a2 0x204c1d184c70982 0x224c2428a191972 0x1642c380610556) (w 0x1e6434488cd12c6 0xb4c400888d10b2 0xb5c46582c11172 0x3a1419282d50f86)) (q (w 0x1d8445140598e1e 0x21643cc8d8f06aa 0x22e416a87c3111a 0x3a14194895d0582) (w 0x28437a867280c3 0x163c74683dd008e 0x136c2fd881d00c2 0x13e427a83a909aa))) (q (q (w 0x200444688590f32 0x280c2c3863305a6 0x164464867f119a 0xb543e182c11172) (w 0x18674282d71196 0xe8c2c98e790e5d 0x32843818813060e 0x66c0c987e30d62)) (q (w 0x21643cc8061032e 0xc941698801111a 0x280c15582e50e1e 0x164464867f119a) (w 0xb543e182c11172 0x18674282d71196 0x81c476810b1add 0x99c07982a316c6)))) (q (q (q (w 0xb3c16484d50ae2 0xc6c0f08cad0ce6 0x223442c879900c2 0x233431982d31002) (w 0x22e402c88c90cfe 0x3a1416a87c30582 0xb5c46582d310ea 0x327c3f140619d0a)) (q (w 0x12540e2c49d1146 0x233416088b900c2 0x18602c88c90cfe 0x1845168a370389) (w 0x233431982c11172 0x18602c88c90cfe 0x28dc30a86b705e1 0x1d742b885750aee))) (q (q (w 0x22bc33980f309aa 0x27d418a896915be 0x20dc1508b7f14c6 0x19fc466863300c2) (w 0xb0445c80591192 0xb5416987c31002 0x223442c87991d0a 0x18615780c480b3)) (q (w 0x10b2062c4a31499 0x96a0e2c40108a6 0x17b465a822302b6 0x2340988db88497) (w 0x38dc30042c18642 0x38dc30145fb9672 0x13dc50381911672 0x310c69384d70936))))) (q (q (q (q (w 0x1654628419187c2 0x181235bc4950d13 0x1bb61f386d38516 0x1a2a387c09706f5) (w 0x3354458468b8c72 0x1623b0c7c51006 0x1e6a3ccc6291a2a 0xb5408e47c396a6)) (q (w 0x289427a47e381d2 0x125c01d80371386 0x6340d280c70ebe 0xdc16a811f023a) (w 0x1f8c3b58793006a 0x43a08ec00f001a 0x26c23f1c0f70326 0xf4a400ca4b01f2))) (q (q (w 0x21401d80370c32 0xfcc59e842c87a7 0x1d7c49d84ef087a 0x3e45e48801021e) (w 0x214040800f001a 0x217a30cc485010e 0x185c3a68801861e 0x20404388af0eee)) (q (w 0x145c3cb474d810a 0x224c29785870b72 0x1e9c3cf82c90c12 0x1e644b586750cee) (w 0x22bc3bb880113fe 0x18a41a0805912e6 0x214040892917d2 0xdc22284d1010e)))) (q (q (q (w 0x20043cc452f8076 0x19fc457879f0eee 0x1e9c1e987d312e6 0x204297876b092a) (w 0x343c98087010a 0x11142688485001e 0x10f21e9c03b006e 0x24ec21683f309ae)) (q (w 0x21c0428081092a 0x1aa44f6452f890a 0xc6c3cf8c311206 0x19fc26b8e4d063a) (w 0x343c9852f0f4e 0x209a3ccc78f001e 0x1e64089480192d2 0x186406380f9031a))) (q (q (w 0xf4c00687930f1e 0x1e66007811d1bee 0x2006007800d1001 0x1864063852f0f4d) (w 0x37dc1e9878f01f2 0x3c0068793023a 0x3409e8c7a8a5f 0x16dc035413d810a)) (q (w 0x5b433483c30742 0x1e64400852f027a 0x31c07c84850102 0x37dc1e9878f0c32) (w 0x3c0068793023a 0x135c525406b861e 0x253c297c76b027b 0x1864063848500d6)))))) (q (q (q (q (q (w 0x4746fb83d30f1e 0x1ae007800d0f26 0x3c0068a5d0a5d 0x2f6c3c7452f890a) (w 0x1ac007800d0f26 0x1e3c30c80c70a5e 0x37dc006879307a6 0x1e4a035c00f023a)) (q (w 0x4746fb800d027a 0x15bc1ee413d801e 0x11ec26185330742 0x1d7c21682cd175e) (w 0x184c30583fb05f2 0x4d4187819707e6 0x2474279843d0eee 0x2f6c726831d0636))) (q (q (w 0x1dec01584d70626 0x3e4035800d0f26 0x24ec007811d1bee 0x2040438085027a) (w 0x13a423a8166827b 0x63404283a192e6 0x134427a81970ebe 0x1ac01d8037088a)) (q (w 0x3c3c9811d1bee 0x4f609e878f001a 0x2f244e18b3d0ebd 0xf4e063800f001a) (w 0x24a405b8a3b0ed5 0xec0078037001a 0x11d43a6452f818e 0x2cf44b984e90836)))) (q (q (q (w 0x13d40cb852f0ebe 0xf4c3c7844509a2 0x21401d8037018e 0x4746fb800d0f26) (w 0x4f2035c06b001e 0x145a035c06b1576 0x354208ec97b004e 0x156c301413d8336)) (q (w 0x9b40f289ec87a7 0x14be07c89c9059a 0x406035862d0201 0xdc30d83a10899) (w 0x100448680850076 0x119c08080eb0f1e 0x1e4c0cb875f00d6 0x6340078df7001a))) (q (q (w 0x288415e43a18c5a 0x3ac0b3847d0c33 0x1d36200803b006e 0x1d3c2de829904bd) (w 0xf8c1f08a6d0f3e 0x1345dd811306fa 0xd744f8876f141a 0x1dec3c289f70682)) (q (w 0x1e046fb87930c5a 0x1a4006800f0ebe 0xe405247998102 0x31c4d0876f05a6) (w 0x1e041d0874d0f32 0x37dc1c981010f1e 0x3a4c102474d801e 0x1e660268d75130a))))) (q (q (q (q (w 0x2e3c09a86bf0145 0x1e64011890d01b2 0xdf41bc80f307c6 0x1344d081130a12) (w 0xd044f8876f141a 0x6bc0a180eb13ee 0x1dec3c2802b0e9a 0x1e4c31680850102)) (q (w 0xe840078df7001a 0x28e0808781081e 0x28c21284750c31 0x1ac200803b006e) (w 0x1132051c1010f1e 0x21401d803709d2 0x26843b741af8802 0xaf415b80c705a6))) (q (q (w 0x3c6fb81af0c36 0x4043c787810742 0x1ac31684670146 0x18b420784668147) (w 0x327c3af41af80d6 0x11d660c80a28743 0x12433985e90e19 0x43c08a82c30086)) (q (w 0xa8c306800f001a 0x65c1d04619854a 0x18a402c84750c32 0x24ec200844d0f02) (w 0xdc26884db035e 0x37dc00687930076 0x1ddc080878f001e 0x20404380a30542)))) (q (q (q (w 0x10c3c04101810a 0xe8449d41af8222 0x1c340d780d3019e 0x19d418e82c3027a) (w 0x343c98101195a 0xa8c306800f1bee 0x28c1508777054a 0x28e0428081010e)) (q (w 0x28c080c0e902b9 0x80c04c8204835f 0x39416a81188743 0x11d60d28035006e) (w 0x338a051ccc50145 0x1ae0d7806b0c5a 0xdc22684d1115d 0x1ac3c741af8076))) (q (q (w 0x186c3108135035e 0x1a043d3406b8146 0x6be0358e070147 0x46406389110145) (w 0x6b401a803705aa 0x6be0d7876700d6 0x1e6c3cb8c5f0a81 0xec01c8c1d068e)) (q (w 0x121425e8a130f02 0x1d7c23a8df700d6 0x12f6007800d035e 0x264a306c707060d) (w 0xfc43b783b7133e 0x1e0423184fd1382 0x2044b481350d0e 0x6a421a840f0c5a))))))) (q (q (q (q (q (q (w 0x3e425e8a4b09a2 0x6bc3af84751bee 0x6be035800d001e 0x1a5439a84a114e5) (w 0x2ccc2bb87410e7e 0x22bc4b6821501e6 0xac18a8969017e 0x2dfc150877b0f0a)) (q (w 0xede17f80d10c82 0x250c17d8b6f0edd 0x9bc599874f0e86 0x2dfc3c08bab076e) (w 0x3c0068df701a2 0xe401a87850056 0x6bc45780bf09d6 0x115422243b780d6))) (q (q (w 0xdc45784d1076e 0x6bc3c7806b0076 0x6b416a811e876f 0xfc601a803708aa) (w 0x103c00681431b45 0x1e3c1f883b7026a 0x1e6a1dbc06b035e 0x1a1c3cf85df1446)) (q (w 0x6bc3c7803b0072 0x1dec25486710bb2 0xedc03584eb0f0a 0x17fa23ac4d108c7) (w 0x1cd417d858b07ca 0xc6c599873f0e86 0x29fc2ef871f02fe 0xac2aa86870f3e)))) (q (q (q (w 0x1ac275877b0f0a 0x1a1c2f844bd964a 0x18742a282f70b06 0x12f43cd8629089a) (w 0x1e9c23a878108c6 0xdc3bb81350d02 0x214040803b0072 0x12a40d7878f010e)) (q (w 0x1ac27587850ef6 0xd0c1bb4463876e 0x15dc08a8735013e 0x4ac3c082f10092) (w 0x1d0c38b86c905f6 0x2c9413787410e7e 0xc5405f8b3301e6 0x2dfc4b48bab115e))) (q (q (w 0x1dec254802b0542 0x11d603584eb0f0a 0xd0c39a85e50f85 0x12408a809f06ee) (w 0x1764592877b0f0a 0x1d0438b873f0f02 0x9bc0218cf4897b 0x12f40cf82fb022a)) (q (w 0x1cfc3a187470db2 0x12a4339802b1666 0x1e0427587850ef6 0x1e9c4ff865300d6) (w 0x11d42318681061e 0x13ac3bd87850952 0x6bc3c783f11bee 0xede00783b700d6))))) (q (q (q (q (w 0xfc601d80391445 0x16456d86870f3d 0xc5405f85d907e2 0x27bc007800d104e) (w 0x6bc3c783b7018e 0x285442f41af80d6 0x1a043d388af0eee 0x1f4c22284d1126a)) (q (w 0x344958401089e 0x24ec035803b006e 0x2040438085035e 0x37dc521876e876f) (w 0xfc600782d505a6 0x4860d682d50241 0x37dc1db8df10f1d 0x2140d7893b0242))) (q (q (w 0x3c01a8081010e 0x52c089444580d6 0x1dbc4c9804d0297 0x16743cf8c3d0f02) (w 0x4846fb80f90072 0x21c04281af1276 0x3c01a806b0102 0x14da231c3b70f1e)) (q (w 0x30843088ad704e2 0x32a41f881e50aae 0x27bc06382f30222 0x1dec3c2802b127a) (w 0x24ec0908df701f2 0x2040438085035e 0xedc3c7800f00d6 0xd401c89430ede)))) (q (q (q (w 0x196c231802b8e9e 0x1ddc007800d0cba 0x2140408087088a 0xfc4182802a87e3) (w 0x21404080870eee 0x34007875f088a 0x327c3bb402b8c66 0x2140d7893b0056)) (q (w 0x3e44b48081010e 0x6bc49d81211bee 0x1ac0408087010a 0xedc3c7800f006a) (w 0x383a015c06b0146 0xb5c15f406b891a 0xec01c85428147 0x31ca090c02b0f46))) (q (q (w 0xac3d1800f001a 0x1e3a1dbc5f5035f 0x1e4c2748c5d0172 0x3c01b800d08ba) (w 0x1e8c042803b006a 0x148c3cb40b98056 0xe42a08059142e 0x21c1ca85f10076)) (q (w 0x19621dbc3b70f3e 0x1d7c3198595093a 0x47c33d81a50f4e 0xd422e879305c2) (w 0x3401587a3006e 0x299c3cb411f801e 0xfc62cc89b285c3 0xedc3b782df1581)))))) (q (q (q (q (q (w 0x83a1dbc02b0f46 0xd401587a305be 0xb8c56040358072 0x10ca01cc02b0f46) (w 0xac3d1845b01d2 0x83e1db83bb077e 0x1e6c493811f0f2d 0x1e8c01d85f50172)) (q (w 0xe4c63987810056 0xac3d1800f001a 0xf443cb40b98ece 0xedc2df85bb0f4e) (w 0x172c5ec8772823f 0x1e7c1db83d10f4e 0xb843c083f5023e 0x1dac05c84570f1e))) (q (q (w 0x1d9c01c876f041e 0x343c9802b0f46 0x2ec43cb4039801e 0xac33d87a28173) (w 0x1e4c5e680b90f4e 0x2ada05cc00f001a 0x1e5c24a89a705ae 0x1e7c2df85bb0f4e)) (q (w 0xedc01587a30172 0x2e6007800d0f26 0x16464a80350edd 0xeec71e878f0242) (w 0x2e449d83b7077e 0x1e8c0408087010a 0xd63c080390056 0xe601586850f45)))) (q (q (q (w 0x14ac3154035806a 0x47e295836a8173 0x162107c52b0be5 0x14fc02c42e18a7a) (w 0xdae2a0805885c7 0x7d21dbc54500b1 0x14ac0fb41f58a56 0xf46312805883ef)) (q (w 0x162219c62900b1 0x7b402c44458bde 0x7be0f7805883db 0x293a0f8c1f100b1) (w 0x18bc02c445b8a56 0x9e613c805888bb 0x1621e2c3c500b1 0x2ee402c4463924e))) (q (q (w 0x12f654a805888eb 0x16227ecdf300b1 0x48402c452b9c9e 0xae01587a280b3) (w 0x1484090c58717e9 0x31cc5d8875900b2 0x19ec3d980390f26 0x14f6007800d0056)) (q (w 0x14f202ccc5d00b1 0x20449d874b06b6 0x3401a8087010a 0x11446f04035801e) (w 0xae015803b006e 0x1e4a01bc5d906d5 0xac3b1803900b2 0x6bc01a800f001a))))) (q (q (q (q (w 0x36007800d0e96 0x19e2007c9df0cbd 0x1d8c22685d909a2 0x27240ed80ef076e) (w 0xcf45d58969131a 0x18fc18a82a1067e 0x1e1c224402b801a 0xe61438600806b)) (q (w 0x13d201dc68304f1 0x229202cc4db163e 0x29b408840819c46 0x2d5a042cb6f009a) (w 0x1c5c4ee808786c6 0x2b5c34d82cd1cbe 0x794101820504fe 0x74469741af8aae))) (q (q (w 0x14fe15589ce8a7b 0x150615882b3002d 0x150e2e98e110b9d 0xc82046c00d0119) (w 0x341494321801a 0x151600689648527 0xf521c8c00d0721 0x3419f43d5801a)) (q (w 0xe76006839c867f 0xcea1cdc00d0735 0x342ea433b801a 0x16ee00689528b07) (w 0x27922dfc00d108d 0x342f645cf801a 0x17b60068c708bab 0x24022f7c00d0cad)))) (q (q (q (w 0x340d145f1801a 0x17ce0068a568347 0x13f230cc00d0fe1 0x3453a44fd801a) (w 0x14ae006852a8c4b 0x60a314c00d1969 0x347394183801a 0x18be0068e828c57)) (q (w 0x92a320c00d1cf9 0x34160424b801a 0x13042588aea801b 0x150448681868583) (w 0x16042bf839f19f2 0x188a258c5411bea 0x16fa2bfc4010866 0xbe440f85af146a))) (q (q (w 0x302a2c0c5410c8e 0x23e440145af8a82 0xadc19282d30b02 0x10aa2c0c5410b0e) (w 0x3e421e83f308ca 0xd72329c4d709d6 0x15fc45886530776 0x14342d787c50b02)) (q (w 0x19ec36386470a82 0x264c43b42c18582 0x15a1aec8b101f2 0x8ac09c808d07de) (w 0x327c17b82f900da 0x24cc192832b0652 0x191c2a08c0b1382 0x4ec00b86c709d6))))))))) (q (q (q (q (q (q (q (q (w 0x230c5238abf0b8a 0x15e41c84b10582 0x61a036c541056d 0x4600882250f06) (w 0x10ca09cce35002d 0x28d41ae831f03ea 0x19040e3864b0c46 0x31c40185410dc2)) (q (w 0xca412b413b844a 0x89409d85cd0786 0xb4c3e282bd0a86 0x4e4258854105aa) (w 0x15e41c805700da 0x1b6102823b040d 0x71209cc945002d 0x3d4088413b81d2))) (q (q (w 0x7160ed83b6830f 0x16aa0fac32105f1 0x2eac4b481eb01e6 0x4440ca89dc8457) (w 0x24943c942c1822a 0x34f405a814301da 0x2a2c1698cdb13e2 0x90428f431f85a6)) (q (w 0xfbe6f282bc86bb 0x3612258c53306d5 0xeda2a0c90d1b6e 0x2724455454386be) (w 0xa8418883150afe 0x24cc1928a351066 0x3a43df8de5055a 0x22aa2c0c31f0ffa)))) (q (q (q (w 0x38e4179c57f05e6 0x2144442896313ba 0x16ae5b781b10f22 0x3ac3ef80c71332) (w 0x3a43df8de5055a 0x22fc36382870ad2 0x160440c831f0ffa 0x185c25e45818712)) (q (w 0x20cc18883150c62 0x22fc18f87fd0c8e 0xb5465b45818b02 0x224c30f82b70b5f) (w 0x1ff42c088bf0cd2 0x2dd40284653863e 0x2c7c39586a50d2a 0x18241a88ab907d2))) (q (q (w 0x23dc28f8b6d186a 0x214469782030412 0x15a430281d10f22 0x22dc40c8657850e) (w 0x194c2c385c50b96 0xc7c3fe88bf0746 0x195a2e5c581113e 0x7442cc851f069a)) (q (w 0x15e42d746538ad2 0x8443df4579864a 0x18140a0828b03f6 0x106425083a70fbe) (w 0x184430781d314c2 0x22141a685170a3e 0x160444f8b6d10a2 0x84618f87fd0ad2))))) (q (q (q (q (w 0x22fc42788971609 0x18ae2bc862a8caf 0x84c5b78e9b1a99 0xaac17b80d112c6) (w 0xb5419285af0f7e 0x227c3c88851110a 0x3a6c6ca8a388b5f 0x22144b18ac70582)) (q (w 0x32fc068879110a2 0x227c5b687df0f7e 0xc7c3fe85690b02 0x16bc4998d3d0422) (w 0x1f7c32284690422 0x194c2e586570c56 0xc7c3fe8581113e 0x19143348587117e))) (q (q (w 0xc7c3fe86530cae 0x172c2c0889f117e 0x16be16a8d3e8423 0x2144442804d02e1) (w 0x29520b8c5690f22 0x3445b7817116a2 0x176c3028851110a 0x2a920b8c5690c02)) (q (w 0x1efc0b887df0af2 0x161c40c82870b5e 0x11a43228669165a 0x84445b8af1109e) (w 0x227c45f831f0ffa 0x3b20b8c5cb0b02 0x22fc3c989370106 0x20642d781710b02)))) (q (q (q (w 0x23d472c82028107 0x2dbc74d8e0f15f2 0x3444d5834d06a2 0x9a42bd42118ad2) (w 0x2e3c52d83af11da 0x32fc62581cb16e6 0x1e4442888850422 0x277c7078e9b16de)) (q (w 0x15a420d860f0c26 0x8445b588b68423 0x1f7c06384210682 0x2a41578b87057a) (w 0x121445f88190106 0x1efc2c0889f02e2 0x20e18f87fd0b5e 0x87c12283b3048d))) (q (q (w 0x11c53b8e5d0616 0x2e44101820903c2 0xf7c54242119332 0xaac2cf88330c0a) (w 0x31c1fb82bd11da 0x221c1a084210832 0x1c1410881d1116e 0x2af434a86ad0dde)) (q (w 0x21444428b911332 0x227c24285690f22 0xa1c2d787bf0b02 0x50c18f87fd0106) (w 0x131c25a884f0ade 0x106a108c171117e 0x2e444cc8abd14b2 0x8443ef80d116de)))))) (q (q (q (q (q (w 0x16bc3df8083050e 0x22142b48171090a 0xc7c3fe879110a2 0x22fc3638581113e) (w 0x22f433d88be8107 0xc5453f40838106 0x8460268a6482e3 0x329210fc2db08b9)) (q (w 0x14fc41d42458946 0xa845318bac848f 0xb5c6a082b685b7 0x944098862e875f) (w 0x6ea1d9c3d50b06 0x25a44bb8b9f1c06 0xa8418083151226 0xa8473143d58c66))) (q (q (w 0x31c4ee899287bf 0x73c4428851057a 0x134103826f0cc6 0xf94143859d0c02) (w 0x159c2d787bf1262 0x20c40c83af117a 0x1ff22bcc2ad0362 0xab443885791382)) (q (w 0x319c41945799176 0x167405a82bd0556 0x15e404188bb1032 0x128c1f7889e8b03) (w 0x16046a085791cae 0xfbe45d88190106 0xe941a98e5507d1 0x160616989608af3)))) (q (q (q (w 0x20a2e5c1ed1879 0x20c40c830512ee 0x18be5d588328c57 0x194e0418d431031) (w 0x134102823d1999 0x22f42ab881910e2 0x7942d787bf075e 0x18ae329862a8caf)) (q (w 0x18ac2a0c5410fbd 0x312429e8e5e8c57 0x21441ea8d288ca7 0x227c0418819110a) (w 0xc74610465f8c56 0x19e62d787bf01ee 0x2e4c10380470d35 0xc14251800e8d7f))) (q (q (w 0x17a411b8272801f 0x2c840d7827f0636 0x1b40238041009a 0x6c40f2867912ee) (w 0x21443c8800f016a 0x30ec32f80c7110a 0x1efc315889f0aae 0x20c1d788bd0b5e)) (q (w 0xc7c3fe86571032 0x221442883d4801f 0x18ac44f80831032 0x2dd20d7c93d1066) (w 0x256c4768b2b02ea 0xaa45b68b410ca6 0x297c2d181d11ae2 0x22144288791116e))))) (q (q (q (q (w 0x1ff41f785f51032 0x3c169806b0c66 0x1efc315889f035e 0x22f432f80c70b5e) (w 0x18ac5338083075e 0x8a42da825c801f 0x17540b0822082eb 0x170c2d8888282c3)) (q (w 0x6be007824b0c52 0x1972110c3af1179 0xd0c3308b9f169a 0x21444388a0b068e) (w 0x20c0078235110a 0x227c04184a30bea 0x269c06a8e6e846f 0x1e443c980a910e2))) (q (q (w 0x22dc3fe888510a2 0x297c32c858712ba 0x22f4319831f120a 0x20cc44f84a3075e) (w 0x20c11b82990606 0x1c545c54237801e 0x220400741df83be 0x1e4c19085d68497)) (q (w 0x9ce007878300ca 0x5940b681370991 0xaac05a824b04e6 0x20c3278783035e) (w 0x3c11b82990fbe 0x92e1888832835f 0xd0e18f87fd035e 0x1684269846f1531)))) (q (q (q (w 0x27fc5d58a63116e 0x121418a8905145a 0x2214428879100be 0xc7c3fe800f046a) (w 0x20cc31c83430f7e 0x19ca1f7c083035e 0x143c2f5861505ce 0x10545018a2d1ae6)) (q (w 0x305460f8755082e 0x35c42b180cb162a 0x2da408a42e78c72 0xc7c3fe888510a2) (w 0x10541738d82882b 0x6342ea82611542 0x2214428879107de 0x17d4041831f0ffa))) (q (q (w 0x8dc44f87bf0fbe 0x6bc4198343001e 0x3941c441af8442 0x6be0d782370fbe) (w 0x27140658417183d 0x1964242805f031a 0xb942ca8ccf16da 0x63631c871f0ad2)) (q (w 0x27620b0c32702c1 0x2d40b0805f090a 0xb9418f87fd018e 0x244c69587df0c72) (w 0x20c1d788bd113e 0x63445b8389001e 0x221442887910f7e 0x22f444f831f0ffa))))))) (q (q (q (q (q (q (w 0x20c0d788bb075e 0x227c48987df0282 0x58669680b58106 0x258c74d8e0f02dd) (w 0x27bc3df80c716de 0x128c516858b05aa 0x1ff438f80b51066 0x6bc45d889f063e)) (q (w 0x35ac0b080830c66 0x2d600780b51066 0x586007806704e5 0x5843c98dc51919) (w 0x2d4007878301d6 0x38d405a41618556 0x5340e98ac6831b 0x16544bf8cc7145a))) (q (q (w 0x1efc2b4888510a2 0x22f418f87fd0c66 0xdf20d7c083075e 0x3a6c18784691c5e) (w 0x21c417b8011009a 0xd040d788b71bc6 0xaac2b488510f22 0x31c0d881610fbe)) (q (w 0x258c5da87bf126e 0x1ff40078225016a 0x6be1d788bd063e 0x28b42d5814d1775) (w 0x2d3c2c3864b12ee 0x5843ef82ab0a52 0x2ed43df8937018e 0xc7c3fe800f016a)))) (q (q (q (w 0x6343c981af0106 0x5345dd8ac6835f 0x22dc2ca897f145a 0x1efc3198963035e) (w 0x6c449b8bb5018e 0x2d444288510f26 0x1f7c18f87fd0106 0x5ba0b0c18d02c2)) (q (w 0x298c5bf8c0716de 0xc0c32d859b0b16 0x3ac07487df0f7e 0xc7c3fe80b5018e) (w 0x20c0b088330c72 0x396c08841618712 0x22ac0b7c0f91952 0xc7c3fe888510a2))) (q (q (w 0xdbc558418d8f7e 0x2edc12941af930a 0x8860e981cb0d1e 0x2d4229850d1a45) (w 0x6be0d78950846f 0x4545d580c71a51 0x30fc37c828f013a 0x1efc0268ccd0442)) (q (w 0x1e4427f81af046e 0x155c007823510a2 0x21c40b08c55117a 0x6be18f87fd03ca) (w 0x8866f2895d0c5d 0x1efc666827d057a 0xc7c3fe81e510e2 0x17ba11bc00f016a))))) (q (q (q (q (w 0x16f46a0823705aa 0x22dc00781611176 0xa3a0d7c0b5035e 0x88211bc09d0df6) (w 0x1ff414c82bd03ca 0x22ec2de80b5063e 0x22dc6a0800f02c2 0xa9407d8e648443)) (q (w 0x18e432e84a511da 0x22ac44288510f22 0x72c0e98c07035e 0x20c18f87fd189e) (w 0x31c0c642538442 0x20cc0c6c9ef176a 0x2d40d7822104a6 0x379414c895c84a7))) (q (q (w 0x58445d800f13de 0xc7c3fe824b016a 0x315445e897b0b0e 0x92e110825302c2) (w 0x20cc05a81af0319 0x20c12582210606 0x213a0c6c0b50a82 0x22ec00785b10b86)) (q (w 0xc5464e41af82c2 0x37946a086390443 0x2d407587df0606 0x192c17940838106) (w 0x1efc4ae87df035e 0x3a46f280eb026a 0x221442887910532 0x2d418f87fd001e)))) (q (q (q (w 0x31c0c681611176 0x28aa007c0831066 0x20e33986710636 0x31aa007c00f0711) (w 0xc5425e40b5888e 0xf5c24c84f882c3 0x2fdc24c8c04831b 0xf3429a41af968a)) (q (w 0x1341bd424b8792 0x159c5d142538ada 0x54009874484e7 0xf34318867085cf) (w 0x1a0400742f38796 0x6a60d4800e863f 0x3a193c685001d 0x116400743438cfa))) (q (q (w 0xebe343800e8713 0x3a1f7c4bf001d 0x12ec00744158972 0x12de25b800e88b3) (w 0x3a22ac455001d 0x113c00744b989f6 0x6b60d6800e889f 0x3a256c4ad001d)) (q (w 0x139c00744af895e 0x12ee27584ca801f 0x118225ec4eb09d1 0x13ac232446189d6) (w 0x12fe27584c888cb 0x119a264c4eb0999 0x13ac22f446789d6 0x132e259857288bf)))))) (q (q (q (q (q (w 0x39aa266c56b1cd1 0xe4c6f344d38aa6 0x13a60b98dbc89cf 0xd52275c63f1c7d) (w 0x2e8c2fd4355832e 0x143e2428b3689f7 0x24cc15b82af0e89 0xeec2d982e68a83)) (q (w 0x1ec58485270a46 0x1d403e837f070a 0xb5c2a042e7870e 0x143c18f4541912a) (w 0x9cc2c386450cd2 0xb9c43488f11122 0xe1403d8b090a82 0xe1c03a807d06fe))) (q (q (w 0xb9e33d889484e7 0x10cc20089210be1 0x10ec1a3878d10fa 0xf2c1e483c706ea) (w 0xdfc03e807b00ea 0xb9c2b08387070a 0x18fc415827310d2 0x9ce15e8b1b0c16)) (q (w 0xf3415580bf1055 0xb9c179827285cf 0x9cc304824a84e7 0x9cc2ac88688497) (w 0x9cc1e58afc85cf 0x92e3fa82e70496 0x92e125867f1121 0x92c66d89450e89)))) (q (q (q (w 0x21f44e982ee84e7 0xf1c3a289251546 0xdfc03e807b00ea 0xb4c66d8387070a) (w 0xc7c13987b70496 0x23ac2ff40759132 0x1784140860280f7 0x92e55b8c5080fb)) (q (w 0x9ce23f84810c45 0x14e20b7c07502dd 0x149a173c611058a 0x190c00980150676) (w 0x29a2179c99b0c8a 0xf841ba837d0096 0x198a1bfcb11162e 0x144c5154385850e))) (q (q (w 0x243a1c3cb3107ea 0x1d44ee43c780ea 0xf2e03a8a788793 0x2b1a1e6c0751509) (w 0x1d434d447f80ea 0x143e03a89b48903 0x1aba2a0c07514ed 0x1d403f456b80ea)) (q (w 0x15ce03a86b080ff 0x1a7a17dc07505f5 0x1d439245ab80ea 0x16c603a87348b5f) (w 0x1a322ebc0750d31 0x1d41c645e180ea 0x17be03a8b9c871b 0x129a2f8c07516f9))))) (q (q (q (q (w 0x1d43a944a780ea 0x18a603a892e8bf7 0x2c82315c0751525 0x1d45c7462f80ea) (w 0x195e03a86b48ca7 0x2dca32fc07515a1 0x1d435c467980ea 0x6ee03a81ba8cfb)) (q (w 0x2f9a340c07511e9 0x1d4636468580ea 0x1a3603a8bbc8d0f 0x2b5a34cc07511c9) (w 0x1d450e469b80ea 0x1abe03a894c8d3f 0x12a2358c07517c9 0x1d46a244a980ea))) (q (q (w 0x1ae603a88e28d6b 0x79a363c0751b55 0x1d415341e780ea 0x1b6603a8c2e854f) (w 0x307a377c07511d9 0x1d470d46fb80ea 0x1cd603a8e748e4b 0x2b9a3a0c0751345)) (q (w 0x1d471b474580ea 0x1d4e03a8e5c8e9b 0x2c023b3c0751cb1 0x1d4738476f80ea) (w 0x1dde03a8a448ee7 0xd523bdc0751531 0x1d4042435580ea 0x64603a8190810b)))) (q (q (q (w 0x3a2a3aec0750eb9 0x1d4160478180ea 0xb6e03a82da8583 0x1afa1eac07507a9) (w 0x25c32b407580ea 0x1e162ce8a2c8d7f 0x10623c3c71106a5 0x143a3c6c3411c2a)) (q (w 0x1e461a9878f8e26 0x191c196c32d05f1 0xc5434e47938556 0x16b4431469d8542) (w 0x11f623e84bc8b5b 0x1e5e324864b1089 0x17ea3cdc2610119 0x34c23cfc3b10ae2))) (q (q (w 0xa141e447a385aa 0x333453581cf04fe 0x1e9e0f2804d1ba2 0x1cde25585e10e6d) (w 0x242a1dcc3b9097d 0x1ede0f2855701f2 0x1daa3dfc30311d1 0xb5c54547c3928a)) (q (w 0xe661cc85288fa7 0x15e23efc303180d 0x181461a801f06e6 0x74414382090a3e) (w 0x1bba1b9c55b0b32 0x1a1a092c125024e 0x7c30483530e22 0x147c1f083db07ce)))))))) (q (q (q (q (q (q (w 0x258c302820911ee 0x7442ad859906e6 0x34cc3dd4579850e 0x150e0ed85428fe3) (w 0x1fd60ea834b0a35 0x300a3fec30512ad 0xb2433989ff03c2 0xc8417b48018c66)) (q (w 0x206617986229027 0x82240ec55517a5 0x251a01fc28b007e 0x73437742d985b2) (w 0xfe406a8a0f1057 0x20ce20c842107ee 0x239c24784a10b5d 0x140c01180cd0832))) (q (q (w 0x32c428f8b0f0c1e 0x20de2b083470a2e 0x20ae2d285911055 0x211e2ad85951899) (w 0x213e31082af0069 0x7741e48c130d01 0x82410282830516 0x1f8c2f748518a12)) (q (w 0xfe4065851315ee 0x17be0238e668a27 0xa0c1e48c170ae5 0x142442882070396) (w 0x14262af85ef197e 0xb3c27a817f0d35 0x4240868725059a 0x265c3f18766821b)))) (q (q (q (w 0x2be4289810d15ee 0x17bc65f82830402 0x1802086c5090abe 0x144e33c86051aa6) (w 0x42420c8b4b059d 0x144c1fb8af7090e 0x1a5428485ef0902 0x43410181cb04aa)) (q (w 0x2b12086c55f197e 0x2c4c294450983a6 0x2eca289c4210682 0x5d412c8529052e) (w 0x1bba0bac2290b6a 0x182428b8cf3069a 0x1c966b98b6d0cb2 0x1abc0e582a31559))) (q (q (w 0x107c67948518d2a 0xb2220fc0d506a2 0x6f40ee821d04d2 0x143c37786f310a2) (w 0x35cc39285a1071a 0x3cc0ee868e837b 0x8765db8db10592 0x12041e48717010d)) (q (w 0xdf2043c0f901ee 0xabc20442699692 0x1c962eb87428813 0x2fc4e484e50bb6) (w 0xa845bf8315115e 0x5f42eb8a808e87 0x27fc33982cb0bb6 0xc6c339417d8c66))))) (q (q (q (q (w 0x44404b86571672 0x1f4407c8ca9021e 0x1afc08842cb8ed2 0xb9402f46bf821e) (w 0x218e548889290b3 0x161c2ca85230fc1 0x21c64998dd690d3 0x30a243ace350ebd)) (q (w 0x68c197487d89ae 0xb7414d836b03de 0x31920d1c7e50bb2 0xa3a0f7c4d710fa) (w 0xdc410382051b42 0x15ac24084f70dee 0x1f2c2b681ef0d3e 0x10f407d82c70346))) (q (q (w 0xda4082813f0876 0x32b43b487d1086a 0xc741878baf09ae 0x1b414741a3849e) (w 0x7241834881840e 0x22040228695037e 0x15c42bb873d0cb6 0x68c2f5860f07ea)) (q (w 0x1bdc3ad86b1175e 0x1aa427a820b0e0e 0x15ac03f85ab0902 0x1ea40f7869f05f6) (w 0x3e407d82c3058e 0x1ddc2b6831309ae 0xc6c18e87690fa2 0x2ebc0ed80368347)))) (q (q (q (w 0x184c30582cd006f 0x1ddc26b81a3087a 0x10d41b487690fa2 0x1c74013803e8347) (w 0xdf41d586b10dde 0x77435a83dd09e6 0x3f407d82c904de 0x19dc4b5863d0c76)) (q (w 0x1ddc0d1824f11b2 0x135c3b487d10ada 0x68e04f84f2807f 0x24e049809509ed) (w 0x10ec0ed835f0961 0x25ac30585d90592 0x25626b824f0cee 0x1fe2127c5b90cd1))) (q (q (w 0x336c3d544b19a72 0x1eba441c0e90f16 0x22166fe87a91abe 0x1eaa22dc93d08b5) (w 0x1eba446cceb1302 0x22343f6882f19de 0x103444182bc9123 0xaac63d86230186)) (q (w 0xc5444840c38c8e 0x19fc3e2440d812a 0x240c1638cc89107 0x224604a84d70a9e) (w 0x14c63048531175d 0x30c41c88f11069 0xb1c2988ce10a92 0x135c4b889f90586)))))) (q (q (q (q (q (w 0x2e404a8315061e 0x22441fa862d086a 0x33c467040c3881a 0x183c298843a881b) (w 0x1034166489189ae 0x184c161843c881b 0x155c448840d0587 0x135c061889583ca)) (q (w 0x14cc5d740c3812a 0x10f422082cd0c16 0x135c06180f90586 0xd7c01b40c3812a) (w 0x10f422082cd0c16 0x25426b80f90586 0x12ac27a40378186 0x53427b48978d3e))) (q (q (w 0xa41b6889989e6 0x225c02e824d13c2 0x1a0439886f7051e 0x82443e862b0ad6) (w 0xc6c18e84d70d6a 0x21f45724029812a 0x15dc014405d89ae 0x2ebc4f685eb0706)) (q (w 0x110430583fd07f6 0x193c1638971087a 0x10d457180370186 0x2b3402e807f0eb6) (w 0x25418d831d09ae 0x16c45bd874c8053 0x1a7c621849b0d62 0x10dc1b884f309ee)))) (q (q (q (w 0x135c566843515c6 0x6fc2bb85ea913f 0x10ec305860f175e 0x2b8c022868f113e) (w 0x2b3403f875b086a 0x226412641bf89ae 0xe0c2bb889707d6 0x182c00c8baf0bd6)) (q (w 0x38ec0288bd51402 0x3ec14781bf13da 0xa416682050406 0x1a8437b87270eb6) (w 0x18ac2b5807f0e62 0x193c18d831d00ba 0xb0c56680370186 0x1a3a00cc4d7012a))) (q (q (w 0x80414781cf14d6 0xff41638d0d0053 0x135c4f68e3b1c9a 0x15ac37b86a10c56) (w 0x5420dfc31d0636 0xdd40abc15709e2 0x2e44619830900c6 0x1a3c06b8851086e)) (q (w 0x1aac35a801d059a 0xfd438186bd0e22 0xff436483fb025e 0xdf4184815681af) (w 0x9c0e780230042 0x225c06b82070d02 0x4bc2f583830aee 0xff41fd8baf0052))))) (q (q (w 0x120426b860b07ea 0x1bdc39887030d92 0x35e03f875b0ad6 0x185434f849b0d61) (w 0xdc40db84f309ee 0xa45b182070d1e 0x10f421d80fb058e 0x15ac37b81bf01ae)) (w 0xc6c18e83150c56 0xb0c566843515c6 0xd789ae 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,163421384845592134983488684036),(6,9334894772295564501136),(7,122610245099616),(8,9224353924389826568355),(9,128657491853459),(10,128657491853475),(11,131952268165232),(12,5131749245067287593642411717632036),(20,4382510233480744783493838322721027626377543686),(21,9076527747673042001945),(26,74356907868128918665101458),(27,1139477232688488473),(28,4169459615997977010217),(29,1121531562850566246),(31,47152571513933373035061276),(39,9740061028098951421956),(40,9740205143287027277828),(41,9740205152083120300036),(42,10201727113),(43,1080994216991916090),(44,67076719607839),(46,3837359664326949240849),(47,66498742336049359281397801),(48,117108324352147),(53,68725584338964),(54,3837197511650619736072),(58,141568431743745191417538003266524261007366),(61,1031386444457640016),(62,4169432591649823121453),(63,1823983139865886726),(64,8855464092652247294036),(65,302090618956773787957568077830),(66,2109551357974445804882193966858244),(67,141574579910053045044782404648479039209476),(68,508960090381066257),(69,4169459613795195428873),(70,11678236816),(73,53332622319629),(74,6510272574),(81,2039956),(82,101166412513432),(83,468418894219214865),(90,549492482933727252),(91,74356907868128918665101461),(92,136356019486823),(94,218258830065735),(95,901179),(96,563012080996155421),(97,1139477233091223639),(98,562996686692261908),(107,168798665294349634567503543124496457334800),(112,7859042644861767557144),(120,9076798001593969721415),(127,10256777042040805589010),(128,1745049),(129,8412706208291128754380),(134,18777394204017965253664563806349762566),(139,1139539363417989148),(141,7969822190145430036630),(142,36573991008493446672171013),(143,1630311),(144,1067415241006784585),(146,2150123604822501335320604474130436),(154,1466426),(156,131952268222576),(157,120960709206169),(158,436900842579345425),(159,463922444504809545),(160,1286297),(165,3431225015844542259208),(170,66498742336049359281422377),(174,1253524),(175,31435650401713008532815889),(176,135248118333499),(183,31133566489229044794728468),(184,67077793439803),(186,1058471819064221852),(188,4161003547),(190,2535581003922877770971255350476850),(193,66499000594977138003837052),(194,8117531250723927548052),(195,391826912818913288),(198,563003284903239712),(200,279805884528866126089582518278),(209,436900847075729425),(212,10805813344),(213,1053962173263577112),(214,10805780576),(215,8032143720095996018362022384369670),(221,166075907614465590813080528909874447482903),(222,11419141317887366824507647469432770926329823543300),(225,9298212976966775767068),(226,1108016363505238055),(239,970576426671518795110937862179),(243,31132275104545097275015172),(245,10847144907794660253730),(246,92919941062758),(247,3837359664326949257233),(248,96218475946086),(249,6789194545579406065808),(250,1126002723126460560),(251,11476983911),(261,53332622811168),(263,131957435777127),(264,3726571092053426774041),(266,279256166205595683),(267,98416492429336),(268,405636854388874081019131767515867754340386),(270,118779397026600764638806020),(271,136903694557286),(272,801730352057385019),(275,277332120255001184419984195630),(277,2068969205491009173372146391498756),(278,1126029112009703599),(280,1067479014090604588),(281,9298240005718412984492),(283,14610325736477352624161),(284,67074169061402),(290,37783433323421442475663389),(291,16711090234),(293,828731058161418325),(295,1139548160853319900),(297,4464472393944773500953),(298,2550341651),(308,1031381494641795080),(313,135254628515995),(314,14295572637),(315,486445391383437348),(316,1108017465433571430),(329,16174686366),(334,1139531116543770772),(339,2109620689871344523598971118075908),(340,3837377677625946963973),(352,163421989087104979668874362884),(353,51682885492787),(357,25922420651580971444388440686140268564),(360,3959734294),(364,11342651539),(365,31132533376981476862926873),(368,135255903748198),(369,135255903486054),(371,468430990793400343),(372,68725986992188),(375,386269332112014665571836854288),(377,16980599013),(378,104466155389082),(381,1805968741356404742),(392,6912696361),(393,6510272571),(396,3959676951),(399,2072672),(400,12819325072),(401,995415928467324956),(403,2039904),(406,137451504287898),(408,10872832067),(413,13221773458),(414,13355991186),(415,14161297554),(417,16980516960),(423,9335119940178143903772),(425,11953868503918762827780),(426,30226724541558283177238534),(427,11953940565911115702276),(429,14228750533),(430,31435797858561560926330916),(433,179226167279687),(434,179227241021511),(435,179227241136199),(436,1753287),(437,130855172620390),(441,36574175462419535453593641),(443,98531918798011668768522248),(447,2292169807571997572876266713341993),(450,4169292948172920094745),(451,262472003526832765805411827718),(452,119311307055200),(454,1824016129241743426),(455,896273505350877192),(456,13758644370),(459,4169450604950028886052),(460,129757741744269),(461,14698168466),(462,15771910290),(464,468396903785332753),(471,1974368),(473,990894734238392477),(475,1108016363505762406),(476,9298154428528259014753),(482,1085496715363328102),(483,21762362033678585266511876),(484,19948973277232295430979588),(485,91300921726202770879453206208573086057853776417652742),(486,2435235952649341894660),(487,12349014074),(488,16712130662),(489,4464621033075522535472),(490,562996687095160877),(494,18445188629502782599727253331441336326),(495,68726054076475),(500,12396644407632368042000),(501,12396716465226405969936),(502,18611139252880031170941630281695674372),(503,139103053258848),(504,4169428086951019880493),(511,14647120165776485146642),(516,137455464013971),(517,137455464046739),(518,31435871780660139176378406),(522,121510330343520),(527,31435797966661145585754117),(535,1026939476592181396),(537,16577650790),(546,132507191599206),(547,34636696854548),(549,468400752277348360),(551,119311441764448),(554,119311441272928),(556,139103053652064),(557,101162117029946),(558,136903694680166),(559,1117012018962530401),(560,977398781111894113),(561,1121528263980138598),(562,1117012018962038881),(563,1117012018827821153),(568,10404346509174138716187),(569,4501428942933745917978),(570,891768807151353881),(571,9076793500193768792262),(574,122606150967393),(575,163421989345381918547571277828),(576,1783450743219552262),(595,262472305979671137239836409884),(596,4538331434430450860052),(598,121510733455456),(599,121510732996704),(600,828754700681248808),(603,121510330736736),(604,14563942496),(605,1135028616360591457),(606,122610177523809),(607,9298154428528259072097),(612,9298154428527721807969),(613,999919528095211677),(614,508946892819054609),(615,4169450606599229481008),(617,508963387439702057),(623,65798935942198582099328728664627085318),(626,12913153249393756520478),(627,1085496168426414285),(628,270367),(629,32989308665903),(637,18777536198219072334048345119518752774),(638,76473782431053182043381862),(644,3837377653436489867269),(645,14647192232167689969698),(647,1783483732595408962),(649,1031393040319291412),(654,125351573872676),(661,9224362947534483267686),(663,215423330120072092147719020560),(664,463925193955008583),(670,36573990994972750305927209),(671,2039995),(672,19948788832309556472315908),(673,1108016357062533159),(674,999917878962176150),(675,62129320009798),(677,463926292661215268),(680,92366560895079),(693,1751925545827958790),(697,1765436344710070278),(700,36574175462412935766548486),(703,1126018118638256230),(704,117109935120541),(705,11879686302),(725,1841997538375368710),(726,132506520862933),(727,1837526928123854914),(728,1769972933713297474),(733,14698373299),(735,120409073926299),(736,1135035763589218428),(741,132502493880422),(743,118761551495316),(744,1080994217999425708),(746,11678261405),(747,1806001730732261442),(750,563017031214661709),(752,1751958535203815490),(755,67076786659347),(757,13503521126143666995246),(758,990910679573217442),(759,4169432557562143907857),(760,973055026870090689722576289828),(761,9335160489622052815001),(765,277331515939669833294700625964),(771,117110539223197),(774,1801473389945520156),(780,990909026882715794),(786,118761685925947),(788,262470491963644309505084358662),(789,215508507033606),(791,16617074130405028361817667588107321348),(800,1031441426817589397),(809,19949563645109044401799172),(810,2474733778134237263694490285244422),(811,29015916919841163728519174),(815,18777536198219979028368010200595283974),(817,4169292949822187536409),(828,153825742628452979832212521878988984991748),(830,18278994567686642974684595030203695110),(832,19948788832312304915841028),(834,2292167330179986874268293307432966),(835,14462796846272228753414),(836,4612194980716792684564),(837,68727060521005),(838,262473817026188621641226010630),(839,14499438098204019703812),(840,67077793472574),(841,1825580282690812405835944039596036),(842,14647012050793696116740),(843,14794586003383372529668),(844,14811038588914364519153670),(845,19949157798725024617799689),(846,563017027590397978),(847,13903864545800483934175238),(850,3252489),(851,3350793),(852,508960090515644448),(853,3219725),(855,30529029805961730265759748),(856,37177273155511917161349126),(857,14757800630218742456338),(859,4612194980717128228884),(860,20771479596515615055783863879001645062),(861,10219793473103403728900),(863,237698391296649339973652348934),(866,3350807),(867,147019264542846490786566762669879754866728),(868,3219739),(869,16107593840),(871,3350811),(872,16107339888),(873,4169450606598088368145),(875,3318049),(876,309514027361808091749303033884),(878,3252517),(879,3285285),(880,1067479020399337635),(881,3350821),(883,3252519),(884,3350823),(885,3186987),(886,4169450606599229218833),(887,262470491963644302907209203716),(888,3285291),(890,31434395815928970195705864),(893,170158465473148278385631907805168402481156),(895,3350833),(897,3219773),(901,3350845),(902,401136700218132736694684876804),(903,3837283095438648680465),(904,3219781),(905,3252549),(907,3252551),(909,8449599696438547857613),(910,277332120402588647808542720046),(911,563017031214604365),(912,138555110064225),(913,14499618279578013556770),(914,1580821749363736642),(918,3285329),(919,152464114619146117260595541753880369037318),(920,3219805),(921,3219821),(922,2150158270166174178968100162125830),(923,307041169708493863709141647388),(924,3285357),(926,67793143081153682580200889057141964828),(928,250093207523047748132936032262),(929,34155696584341178754228249),(930,277330608654923735874344075280),(932,9335178522164785946787),(933,10872832072),(934,272375221203746967982719500294),(935,94568872820780),(936,92369849565224),(937,163425918354255128197714804740),(940,125355198398564),(942,170159794904020160678759371092746716782598),(943,89070912028700),(944,8855401018070020259943),(945,117658617004118),(947,2292174755704602402217194485432326),(949,116559105376340),(951,14610330273066020192322),(953,14794797680813739851782),(955,299612622925977306830674927622),(956,136350314676344),(957,1393961288523459313615863402395026034520170502),(958,1139532766214004890),(960,141574247866767519669619702156736338214918),(961,102815948365981),(962,68727060791341),(963,14499519186090680950788),(965,89070643593240),(966,9224480030676950417493),(967,1463728159052103746),(968,262470492258837264976979705860),(969,16980074650),(971,1130520068394278996),(972,20106683019793384624309872410663002128),(973,10604380207),(975,277332120513260106701752254508),(977,14228332628),(979,257522660704736070959030804503),(985,138549337931900),(987,4464607518427409883161),(988,34636696854536),(991,68726724976669),(993,116559105433684),(1001,2039955),(1003,3911146645022183063623),(1004,131949516365865),(1007,68725584125981),(1009,53328394526740),(1016,116559574630424),(1018,3837377684774920232965),(1019,125908377247917),(1022,68726255099933),(1024,20771459326489038869546966301295394857),(1030,68725986664477),(1032,425883413369146834369548369936),(1033,1126002723126591632),(1036,1139545961024602290),(1038,4464607518428148457545),(1043,102265454215226),(1045,2211032737889233837254991509766148),(1046,1053968221517553861),(1049,144297005587174289043343684023242564280326),(1051,299614134230816770507564883974),(1053,12483231802),(1056,3984965149813551734820),(1057,18777536198217863039293849016153014278),(1058,1053962173800874068),(1059,37783396483985288355938324),(1061,120960574849172),(1063,9076770979995400429720),(1065,8855464068462991482920),(1067,549494685379813411),(1068,66498742218951368842371113),(1069,166075409377125679356970471615141194547204),(1071,135802438246554),(1073,76472675500252987208106032),(1075,586854309194414905551309930596),(1076,702630268930727964),(1077,1053963823134769180),(1080,117110337667100),(1082,959369535840026652),(1086,53332152819729),(1087,131956697145449),(1088,6166129849513229754007018300112904),(1089,139098422378520),(1090,828755244061261848),(1091,139103993372868),(1092,6174711875),(1093,9335169522662313492508),(1094,12549685272),(1095,4464621016580968988740),(1096,56631493402711),(1097,139104060407995),(1098,36573806509522563442925609),(1101,1053967671761666148),(1111,770107),(1130,2023608),(1131,508960089374457885),(1133,508963939410526255),(1134,47834259308569),(1135,6644285478),(1136,495453140528119849),(1139,15089733908562725355524),(1141,1876077),(1143,1458197),(1144,16980517093),(1145,129757741818061),(1149,97858212773896),(1150,97862373548040),(1151,117110337847449),(1154,16175112365),(1155,9150670558376892497964),(1156,563003286043754525),(1157,495453140527923222),(1158,14295646365),(1161,68725181472797),(1162,855785096082595993),(1163,495453140528414761),(1164,12349284424),(1165,14966276206),(1166,53332488675360),(1167,10403119255),(1168,1139545959749345443),(1169,136903493476536),(1170,14295695507),(1172,9076770979996407218326),(1174,15772459181),(1176,4612194982365254492201),(1177,1507491),(1179,1335444),(1180,2056361),(1182,1532088),(1183,139104060407956),(1184,97318121373740),(1185,95119098560648),(1186,1253523),(1187,12349284499),(1188,27204003916433218269806615),(1189,436895897662758932),(1192,544992186539212836),(1194,563003285440004116),(1195,68726255222829),(1196,16980418733),(1197,302091223419751159163781742658),(1198,1062952328209211555),(1199,563003285440167968),(1201,7583686697),(1203,508966138500931664),(1204,483350),(1206,279256166205636650),(1207,468414498119122961),(1208,51682885672982),(1210,499958389490360388),(1211,8389492796),(1212,4169450606599229276177),(1213,544994935452770340),(1214,136351791128696),(1215,563017031214735420),(1216,1532057),(1217,116012168552597),(1218,463910896545333256),(1219,4612154448317998538793),(1220,8191345281055680061594),(1221,409607),(1222,56629009989673),(1223,138554572218465),(1224,554002134774620196),(1225,328785314464317460),(1226,3837251568591855493145),(1227,454916894383251476),(1228,3837138964855463813125),(1230,247607956756579826726766428164),(1232,328785314934104084),(1234,3578997135614385790996),(1235,454914145604149268),(1236,454911396825079828),(1237,3837377677627759034388),(1238,3726679198787327729684),(1239,4169419070954866581540),(1241,486445391383535689),(1243,508960090381426720),(1244,3726625148992582090772),(1245,4169432588350818648072),(1246,3579051196402905620505),(1247,15302434957),(1248,1458345),(1249,50583374045204),(1251,184663529318694929),(1252,47832916967449),(1253,544758000333760900841534439432),(1254,563003286043729945),(1255,2039986),(1256,1031443625975152818),(1257,436895898468065305),(1258,982954919004692093313122091012),(1259,463926292795432998),(1261,1126029664986677359),(1263,67626139820052),(1264,436900844995321877),(1265,454910297112125460),(1267,1728660),(1268,3837359656632314044433),(1269,14361993223),(1270,3763460089245669244944),(1271,1532052),(1272,1384596),(1273,563017030140657693),(1274,68725986779165),(1277,13745237680136),(1278,47830433693704),(1279,8389378110),(1280,53332421566534),(1281,8389361724),(1282,1080989263283986477),(1283,436900845800628241),(1284,67626139820100),(1288,68725584339012),(1290,12818817118),(1291,62129320009769),(1293,130300517498972),(1295,756671264898981928),(1299,29319919527919614859747397),(1300,31435797966661147397750805),(1301,262472003526792244405626601478),(1302,8389492828),(1303,1058450378587521197),(1304,995408229403304106),(1305,68726725288027),(1306,1126004372998037667),(1307,563017030879158357),(1308,153825576535800734017895211149123263905798),(1310,1080989263015518249),(1311,3726625148994528288776),(1312,141574081327815601633653580674026558242820),(1316,51682885648409),(1317,51682885672985),(1318,563000536660934676),(1320,60480052568105),(1321,62129320009766),(1328,3355828265),(1329,3959808041),(1331,1876180),(1332,3763523139640452431888),(1333,468399103009906696),(1336,4612235519711112863829),(1337,414377899861417989),(1341,1117021365079736440),(1342,14610226646838981910546),(1343,67077793439806),(1345,4169401049959085973529),(1347,1053962173263609884),(1348,1053962173263855674),(1349,1507475),(1350,6789194519736251809879),(1351,137455463973027),(1352,1067415241073754160),(1355,1053962173263740972),(1357,2251510887994791519974630409420804),(1358,999917878961684551),(1359,2292174757820739162940200003551238),(1361,12349317267),(1363,131953744650352),(1364,16912900220),(1365,277332120402588623616199491590),(1367,391853302507315220),(1368,56631627399209),(1369,1116981778029936668),(1370,436871705521192977),(1371,1507349),(1372,18777536198219676280431294076728623120),(1374,50583239335955),(1377,46730989215763),(1380,4169401032363879833612),(1381,262472608284849956899566780422),(1382,6308945927),(1383,896273505820680260),(1385,262472608284872478747336753158),(1386,4169432559761368489989),(1388,34155991781797499349868585),(1389,62129319690299),(1390,954852741670437013),(1392,436895898602283033),(1393,14362091587),(1396,1677885447),(1397,1080992568060772464),(1398,436900847076089929),(1400,139103993372892),(1401,9224362949183414198299),(1402,508965588745101360),(1403,53332421550100),(1404,508965588745101348),(1406,67077793439838),(1407,1053962173263708200),(1409,98417566302248),(1411,1212563),(1413,837758601132458012),(1414,328785314866995220),(1415,486447590608248900),(1416,7583785007),(1419,6510043167),(1420,16911982642),(1422,1926992330709070757955680631570436),(1423,8187551775),(1425,53332421550106),(1427,427859558866821140),(1428,14905473641656705450000),(1429,20272998828069695527951564486786695198),(1430,1139548160047939757),(1431,220690126978818056),(1432,5704802324),(1433,105784551419031454325391380),(1434,549471593488007194),(1436,279807999890746491212096733190),(1437,499956736397221924),(1438,89070979162196),(1439,53332488216599),(1440,481942341511651369),(1441,490942942623146004),(1443,6571802793738510381642197017845764),(1447,1031444174590025891),(1450,2147688455),(1452,53332421550112),(1453,1523779),(1454,89070979162136),(1455,3837251552646923583513),(1457,468400752277372933),(1458,125352446599209),(1459,16979460168),(1462,486445941138989091),(1463,184663529318678545),(1464,3837125451857222836232),(1466,382823562593116179),(1467,563017030140862524),(1468,68725651234861),(1469,549500184615862322),(1471,3959676953),(1472,16912646268),(1474,16644464760),(1475,1286291),(1476,3837377657284981891077),(1478,101166612840476),(1480,468400752545832995),(1481,8052374124126931631161220175904774),(1482,31433584114150981452881941),(1483,116560581771348),(1485,92367097831529),(1487,68725584339004),(1488,8449171795641484419092),(1490,9150611997834485768276),(1491,3984965149814021595204),(1492,4612154448320548675625),(1493,483366),(1495,67077592064087),(1498,14295720089),(1499,1769950940862922756),(1501,184665178854596613),(1503,215510050996295),(1505,212947450041573385342862540804),(1506,1744450649112204177523799582883844),(1507,8389509214),(1508,436896994557108244),(1509,959368986084155450),(1510,1876053),(1511,60479649800275),(1512,4169459609948582707241),(1514,51682885673030),(1515,463922444504834121),(1516,4169419077551936348201),(1517,53332152926233),(1518,7382745179),(1519,4169459613248057319446),(1520,67103352950392209443446825),(1521,3837377674879584247878),(1524,990910679707459780),(1525,990910679573217437),(1526,68726725304412),(1527,121504424476732),(1530,508966138433773641),(1532,68727060914236),(1533,527425930801901020290755633188),(1534,4612172464368527310916),(1535,508960090515800137),(1536,101166881431585),(1539,68725584134173),(1540,68725987041340),(1541,14295646361),(1542,1384469),(1543,101166882299963),(1544,14499438100403311394820),(1546,118780098020886115820675078),(1548,417813),(1549,81915763957768),(1552,56629009915926),(1553,138002401026172),(1555,463918595274227737),(1556,53332622581777),(1557,1844859075298320367636),(1558,68725315715103),(1560,53332622319625),(1562,508966138500227081),(1563,14228693133),(1564,12483108922),(1565,563006585048506409),(1566,16174620838),(1568,3579091739247999885385),(1569,53332421509149),(1570,436893148413927445),(1571,53332421115933),(1572,486445941139071012),(1575,68726658211900),(1576,563009333223923732),(1577,36874525160251198638628890),(1579,1031393040654835732),(1580,9335169524312118607992),(1581,7382786142),(1582,508963389251969097),(1584,137451705688218),(1585,68725986787357),(1587,68726724976685),(1588,68727060865116),(1589,67076719362079),(1591,10404391531424638001170),(1593,136900070490224),(1594,7584145467),(1595,136903425753172),(1596,16711123056),(1597,139100973129882),(1598,1026909785482362908),(1599,68727060865084),(1600,68727060881470),(1601,563003285104205849),(1602,8412706206641659936916),(1603,74357350594493037107789976),(1604,3837359656632179630088),(1605,15368953916),(1607,423386199232077855),(1608,3726679198787327729689),(1609,4169459613798752444461),(1611,1058448728716058778),(1612,1531925),(1613,328785314934104086),(1615,14295720093),(1616,986392784549593245),(1617,2039971),(1618,4612235513113438814253),(1619,129205167079599),(1620,47830836387860),(1621,436871705521209361),(1622,8188051503),(1623,563003285440069652),(1624,3984965149813551734804),(1625,4464598510128509558804),(1627,66498742336063103176745001),(1628,508966687786893403),(1629,2292187140848167779548963253985286),(1630,2292174757820923607862939163631622),(1631,3837377677625947004933),(1632,1139536614504374429),(1633,12550865044),(1636,508963939410493478),(1637,9335160489621649588309),(1638,3800358068347996520473),(1640,12349317273),(1641,563009333559468052),(1643,9150666049826107293801),(1644,16711491747),(1645,1384611),(1646,16644210808),(1647,563009333559263261),(1650,27490341003283),(1651,14295474227),(1652,1026915278745280556),(1653,1532073),(1654,17282033001073361610727133560252383248),(1657,3837377684775725506565),(1659,12349317204),(1661,139104731414715),(1662,468429892825489444),(1663,2535581008456349590017015153819654),(1664,9261296970277437530260),(1665,101165539991580),(1666,507911),(1667,12550864917),(1668,4169419070954866581545),(1669,5354813648654648176182131672875017),(1672,4161151023),(1673,8043699253277296402579),(1675,10256772556582583205911),(1676,279802861439459256778939826182),(1677,2292135137391735948499672895717382),(1678,139103590629488),(1679,101166345240616),(1680,12013862952),(1682,76472675639914607999221804),(1683,508960090381541449),(1687,4464598510128509558820),(1688,116560581828692),(1689,116559575195732),(1690,10847144907794593128457),(1691,136347495235608),(1693,4464612024227000295492),(1699,6510305342),(1700,1139548159443837101),(1701,1139548158436941981),(1703,9298154421375527026716),(1706,2760969),(1707,2271870063785038429046003443376148),(1708,1139548160047816861),(1709,4058752127208773902383),(1710,277332120513269112250800029742),(1713,98417834737708),(1714,6899838970221339934748),(1715,1080952981548081264),(1718,954861537763459221),(1720,563017030409297997),(1721,68726658211932),(1722,4464440855001540362265),(1723,1134996176539451420),(1724,9150427315611925577756),(1725,116559776088108),(1726,8412557552662201335836),(1727,138550814146618),(1728,828748103544905813),(1731,101165270777880),(1732,60480119693379),(1733,125356674793572),(1736,842265492248133660),(1737,15052975561944064507934),(1739,59380608049219),(1740,963864881210269719),(1741,594277716676922830830563393648),(1742,468429889335484424),(1743,153824911860955611539708907908704589971462),(1746,76473302901284455144849452),(1747,237708971094869580593655521284),(1748,47832917041177),(1750,4612154448320548937796),(1751,756636626188566556),(1753,831929862612931781365135179792),(1754,4464620998986635198472),(1757,1507386),(1759,57181517660167),(1760,959355791273533464),(1761,14295695517),(1763,120960776315028),(1764,1130532163022184611),(1765,9261296970277639069883),(1767,3837377671030823256069),(1768,463910896545333273),(1769,51683154124822),(1770,1080981019430133872),(1772,1135024216435081340),(1773,8412706208291128246413),(1774,1135008272039772188),(1775,57179973951495),(1777,1130529414847176891),(1780,1108014715043799218),(1781,1117009816449097848),(1782,1053968221181878363),(1783,136353737015324),(1784,5838954521),(1788,101165539213340),(1789,101165337886748),(1791,116560581263418),(1792,563005484933161020),(1794,97858682560520),(1795,562997787881611289),(1796,1116993873530257436),(1797,1080956277666742377),(1798,508962286250303526),(1799,50583642480660),(1801,76166901865147813826109465),(1804,973051398690409051113929097220),(1806,47833453608979),(1807,774687862968655916),(1808,3837251568591855362053),(1810,7822248247451693252636),(1811,418884798963662870),(1812,959369536510197788),(1813,1135024214622830650),(1814,3984965149814424313933),(1816,25994524766561119477415952),(1817,139099764621356),(1818,14295720083),(1820,62129319518230),(1821,30831076779917153740898320),(1824,9224430487233363329187),(1825,4612231016111485255716),(1826,76473302901284455144685592),(1827,563017030409355309),(1828,959369535167889432),(1830,53332152991766),(1832,6899816456628497383448),(1833,954852191444303900),(1840,436889297707253777),(1846,8634067138275356352716),(1851,31435650392684366317953041),(1852,36574027762346912140042265),(1853,4612194980717195239492),(1855,436900847076057105),(1856,252568180981036273154440478736),(1863,68726724861981),(1864,563012082606972957),(1866,68725651234845),(1869,17044376592404)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2438522 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13cc27b81990955 0x13d40a884aa82af 0x17ac1c18157013e 0x32241b287170eae) (w 0x73c01180210612 0x1cc4347812f004e 0x8661886c90e06 0xe0c39e802711cd)) (q (w 0x17ac5038e7f1912 0x8438a875506ca 0x182c1fe83fb175e 0x7744b8843d0882) (w 0x35c0f78c31058e 0x25418d831d062a 0x2b8c01b80c30c9e 0x8626b8acd086a))) (q (q (w 0x2bb206bc5710bd5 0x182c3588e3b0762 0x1fc3ad80d7175e 0xc74010805d0032) (w 0x2b8c06180950636 0x6626b8acd086a 0x2b8c0c8869f0d51 0x8626b8acd086a)) (q (w 0x82c279849b0d3d 0x1762ed8b39153e 0x27b471d8a01179e 0x2b3421a8ae30042) (w 0x1cec0ab402189ae 0x15c41d883fb0bae 0x13cc3028971087a 0xa2c1f382c70c06)))) (q (q (q (w 0x135c00c802103de 0x193c04a831b063a 0x10d457180370186 0x30e44c088828033) (w 0xdc04a83150ad2 0x68c27a40198032 0xb4c4a388268043 0x30e3f687af19b6)) (q (w 0x35e16a82d30f55 0xc54061c88d0185 0x6600c8037012a 0xfd420c8a271c75) (w 0x135c44a40378042 0x11cc314412f812a 0x13cc0a3857107ae 0x24246318a07145a))) (q (q (w 0x51e31984d7093a 0xf5c07c8dd30c51 0x8427985710d3e 0xc7426b8a2d09ea) (w 0x1f2a0a8c0950636 0x644c7419199d6 0x68e16a89148333 0xa4c0d18a490f91)) (q (w 0x1fa415582f90262 0x2f1c318860b107a 0x6418784d7175e 0x1fe20d1c095062a) (w 0x6fe3f687cb0c0e 0x18520f7c29b065d 0x10b41f9813f044e 0x54424284890932))))) (q (q (q (q (w 0x10d4571866d0636 0x135c04a82c3159a 0x6418a80eb1c56 0x11940cc81a30bea) (w 0x254316843505aa 0xdf401286808417 0x10f416684f107fa 0x3e40888113027a)) (q (w 0x1eec0a8856d009a 0x6418e88a90ff2 0xb0c566843515c6 0x1f2a113c4d7012a) (w 0x125401b403f807e 0x89c5258bd70f92 0xb54169803f0416 0x6404a831b09ae))) (q (q (w 0x89a01fc1990346 0x68c0a884951a62 0x10d4571803f0332 0x46a0a8c4d7159a) (w 0x25c43e480ef034a 0x135c0a888a91496 0x18b422f803f0032 0x12543e4411b886a)) (q (w 0x6945468cf71496 0x135c08d81ef0536 0x68c3368019061e 0x370c01f80950332) (w 0xc5401f8df9007e 0x2f2c15f403f812a 0x46e49982b70556 0x46a0a3c147178d)))) (q (q (q (w 0x51a08dc095062a 0x25418d831d09ae 0x46c45488490f12 0x51a08dc03f0032) (w 0x135c566843515c6 0x3e40cb8c9a828f 0xb5416987c9100e 0x25418d831d028e)) (q (w 0x31020a3c03f0032 0xfc26b811b092e 0x1ac430a403f828e 0x842798531074a) (w 0x125c5ea80370832 0x2b8c18d831d07ea 0x2541618acd086a 0x14cc206403789ae))) (q (q (w 0xc744f688910a5a 0x46e26b82c30636 0x14e43e482d508b5 0xe0c1d483dd145a) (w 0xb1c307805d07d6 0x46c726843b1402 0x2b8c01f8019062a 0x13d40cb84f3086a)) (q (w 0xc6c010856b0e4e 0x25418e84d7159a 0x1f245da88a8828f 0x65c0a38bc7107a) (w 0x25418a84d709ea 0x1f220a3c0370032 0x54606380e91792 0x3e4097813d1d01)))))) (q (q (q (q (q (w 0xb5416987c9100e 0x22a415581510572 0xdc0a3849d107a 0xc6c18e831509ae) (w 0xde01f8019012a 0x4f422082c30a5d 0xb5440387c901f2 0x22a415586070b02)) (q (w 0x1102097c83d0fd2 0x135c07c813d0236 0x7ac0e7868e827b 0x196c18382490366) (w 0x16c437485770ae2 0xd9438a87190e06 0x10f416683fd0a66 0x1c5c2874147959a))) (q (q (w 0x14c42ba836502a3 0x12240a384370c2a 0x84049887d0932 0xfc18d83150236) (w 0x10d45718633006e 0x135c5e380950586 0x46e72487ba8127 0x4f416a81478f5e)) (q (w 0xfc01b812f178e 0x25418a831d0032 0x181c3d4413d89ae 0x23fa0ccc7bb0f5e) (w 0x33443e787db0556 0x3e40498e4c8347 0x4bc09e81a30332 0x25418e831509ae)))) (q (q (q (w 0xfe01b803f0032 0x2563f481410f91 0xdc00c8bd50126 0xde26b803f1496) (w 0x1ebc3d48e5101c1 0x207c1d98838807f 0x18ec5bd40938fca 0x4be16a8d0281c3)) (q (w 0x38ea09ec037063d 0xfec26e89631c72 0xb2c3e58047009a 0x27bc06389c10222) (w 0x18cc3e782ab0b36 0x1f920ccc0f912d2 0x6660cc81a3875e 0x43c6548047033d))) (q (q (w 0x270406387cb0222 0x1b5c15580f913de 0x66432d83070e12 0x18cc3e78037046a) (w 0x3e44b4813d0fd2 0x44a0ccc12f0f52 0x9fc14281ef8cae 0xb3a105cd75009a)) (q (w 0x30ac34d81fd0636 0x82c15e80c70222 0x13408984e903fb 0x1f344e087cb0faa) (w 0x1da43e880370332 0x3e44b487cf0556 0x5a0ccc12f0f52 0xbcc6a58cc11a26))))) (q (q (q (q (w 0x101419f420b8f06 0xeb41d48374844f 0x9361d788ce8493 0xe6c1c884c91cd9) (w 0x2e6c705428f873a 0x24cc6f589f08527 0xffa14dc80505a6 0x31fa059c0b301f2)) (q (w 0x286c29042c38602 0x7ee0fd86008597 0x369217cc3271041 0x24943a743098b66) (w 0xece2ca84ce867f 0xf3a1facab7195d 0x208416b840593ea 0x2e3417c8e331046))) (q (q (w 0xcfa17cc82105ae 0x113c5f4433f9266 0x145c1b685fe881b 0x10de27f85df0a8e) (w 0xdf221dc0a10d31 0x2d7a22dc3ad0752 0x127c5a1445f8ada 0x19cc18e84e488e7)) (q (w 0x23ac40d44ab8ce2 0x33a465783ae8993 0x11cc2fd850d103e 0x245a290c06b1016) (w 0x163c264452d8aae 0x203a264ce1f0a42 0x32cc6bd45219966 0x203c264840f05f2)))) (q (q (q (w 0x180421d85fe8993 0x14be2f386fa8877 0x13fc28b8cf30ca2 0xa946724531893e) (w 0x6c01182048aeb 0x16066d686fa8037 0x358a303c60f07f2 0x31c15e8651855a)) (q (w 0x104c30a44c98992 0x12dc2568a968827 0xdc1c48dc68cdb 0xbe409d881701d2) (w 0xe2609e88168277 0x205c226811f02c1 0x22bc4e480ef09a2 0x18cc150831512d2))) (q (q (w 0x188a350c13b0f5a 0x194435088091bc6 0x206441146a18806 0x1a8620186510d42) (w 0x1df435ac91f0a89 0x2e45fa844f001e 0x10cc1c446bd8806 0x19a440f85870d7a)) (q (w 0x4ec17c862d049e 0x20421c4c6a10c2e 0x44c1be84e907ca 0xbe42b3804d12c6) (w 0xd642fa82328d7b 0x2622119c82d0712 0x113c0078545123e 0x285465046e98806))))))) (q (q (q (q (q (q (w 0x30f43f5472789a2 0x207c5d5831103b6 0x1f3439384ca8e63 0x148c2c38a2d093a) (w 0x2e439888090dd2 0x4ec411861b0c5a 0xdc1d740b985f2 0x207c05c8433102e)) (q (w 0x20b435083890466 0x10346cc40b985f2 0x27043f589a51326 0x8ce09d87ad0556) (w 0x8cc1c4c0c71095 0x2e605c85268467 0xdd4024853314d1 0x158469d8ad306fa))) (q (q (w 0x26943f544cb84de 0x1f343a7881f0b96 0x3ac07185db0bca 0xd14218885b018e) (w 0x113c26583410696 0x2fc457862501e6 0x100431f8bab12d2 0xa845bf8df1102e)) (q (w 0x206c207880b0ee2 0xbe409d87ad0172 0x474079800a8997 0x6c427f8277021e) (w 0x1d3c27e8197134a 0x31c07580e30f9a 0x161c2b0880b0ee2 0x4ec3d686470cd2)))) (q (q (q (w 0x2a5a13bc40105f2 0x9dc374840d0776 0x206c3238669057a 0x2024155813b0172) (w 0x4f417c42778996 0x9de13b88170997 0x13f60a7814d021d 0x208a299c68d1cf5)) (q (w 0x129a350c27712ee 0x3e4319865909fa 0xfec7138658894f 0xdbc47d43fb8c6e) (w 0x18de30a843f053e 0x31c0d989930015 0x184c1fe8431059a 0x129c31a863707e6))) (q (q (w 0x103440b80f907f6 0x145c1a0834b068a 0x103c40587710a32 0x1eb405c881b0ac2) (w 0x9dc41182f90276 0x1b9c24046378d42 0xdf40248d350dd3 0x9b41d38cfd0756)) (q (w 0xb3421e817f094e 0x158407c89c907f6 0x13416987ea84db 0x321c1af8379056e) (w 0x14ac21983410c3e 0x9b440b844f081a 0x183c27f850117da 0x1dc435086370c22))))) (q (q (q (q (w 0x206c2b0840f1016 0xbe409d87ad0172 0x207a136c2771046 0x206c1368595075e) (w 0x9b613b88230172 0x38621d3c03705f1 0x38c43cc85730a12 0x1fac02683791912)) (q (w 0x9844b480f304ea 0xd044df816d0baa 0x27d43e680eb0862 0x1584405877116fe) (w 0xbe409d87ad1036 0x205c20082771046 0x269205cc0b9074e 0x327c3e6826191de))) (q (q (w 0x2024155813b0f5a 0xcfa05cc26d0172 0x9d63f5826d85a6 0x100421840b98172) (w 0x3e41a080c7102e 0x66c7308c89022a 0xbe409d87ad0ac2 0x19642d085ae867f)) (q (w 0x1a3471043fb9ae6 0xb241b382a30d2a 0x9bc2f4871704aa 0xc6c26a86730a1e) (w 0x129e2b080371596 0x11f2295cce70f99 0x13445f041898312 0x39c15f447d9992)))) (q (q (q (w 0x7c08a463785aa 0x6021a9c353004a 0x1a8607b817909b6 0x208a393cd0b1b69) (w 0x50c71447318992 0x1004227842c8e7b 0x1d6e5dd847e8eaf 0x72c16683a1010d)) (q (w 0x8743478bb704e2 0x2ac412a83630e2a 0x1df62b181e514a2 0x1d0a336c66d0171) (w 0x12aa3a1c8af08d6 0x1af41be80f90bee 0x1342d883410e7e 0x1f343f584910466))) (q (q (w 0x2024155873d1382 0x280c4bb859b0e86 0x1eb42b7880b0c66 0x19b418f88230276) (w 0xebc40f82f90ace 0x1214501413b901e 0x4ee18f88230276 0x1f344fa8bb51011)) (q (w 0x194448642338c6e 0x1eb464187cd0c6f 0x203c09d83e10466 0x18cc4f98e288467) (w 0x1004642466d8276 0x17ec28683a7102e 0x2e432d83950ade 0x1f34242849901d6)))))) (q (q (q (q (q (w 0x202c60489f30cba 0x18e4119813b101e 0x207a119c66d1012 0x19442bf43a78cfe) (w 0xdc2c3881717ea 0xe9c05c86430cd2 0x4ec40782331046 0x65c4db40b985f2)) (q (w 0x19b408087ac8cdb 0x2e424284c50f9a 0x4ec1198823074e 0x194415b40b9901e) (w 0x1eb4119c2d50277 0x1434674894a8ca3 0x1a540e580528d7b 0x183c35685190d4a))) (q (q (w 0x2af4570809100c6 0xd341a8811502b2 0x125c0cb80d11296 0xbb457988ae80a7) (w 0x56615083150c7e 0x56440481370f25 0x205c3338309080e 0xd543e6881b05e6)) (q (w 0xbe401b880b102a 0x1dc405c8651063e 0x141c60a841a82b3 0x3dc29685730c1e) (w 0x221a184ce390bbe 0x258c18484330f1a 0x270400687eb011e 0x202c3b882ab045a)))) (q (q (q (w 0xc7c01b8817102a 0x276a006c2f305f2 0x18fc17580bf0426 0x3440482a1062a) (w 0x19a424284b5152e 0xbcc3e68d5902b2 0x202c3b8881b06aa 0x194418f867f103e)) (q (w 0xf2a006c0b9102a 0x274c0acc4f90336 0x11bc2bb81b907ba 0xbac05f88af15b6) (w 0x2c445bf8bab05da 0x8b615083150c7e 0x1614204822f0e9d 0x207c2ec85df0866))) (q (q (w 0x10cc66543098cfe 0x27043f543cb8556 0x2a5c18483cb14a2 0xbe401b8817098e) (w 0xaac3328667090a 0xf9c2c486548613 0x311c74d89df00a6 0x65c33689d311ae)) (q (w 0xc22029c55b01a2 0x202402987cd096a 0x1dc42428abd045a 0xc7c33f881f1016) (w 0x2e440a82f90ca2 0x148417c4053801a 0xaac449858711de 0x1dc455e822d1012))))) (q (q (q (q (w 0xc7c33f881f1016 0x3405c88150ca2 0x105c363422d80a6 0x17fc51c81150cde) (w 0x121c2498c3512ce 0xf9c0cd807100e6 0x1ce0dd896880e3 0x18c440482a1062a)) (q (w 0x202c2c386691126 0x125c243849300a6 0x2e418f8815045a 0xf9c03884f680a7) (w 0xc7435040718336 0x13b42ff41938326 0x1c40c98b3909f6 0x8b4249848700a6))) (q (q (w 0x19fc40f800d0ab6 0x202c3b88651063e 0x1cc417c80b9102a 0x11f2006c0b9102a) (w 0x14e2b485df03ca 0xa2038c6810599 0x117c10386f70bf2 0x19c4163862b0ad6)) (q (w 0x18cc5168675195a 0x1004227854509a2 0x3bc07c80f3102e 0x268474d8111029a) (w 0x1342b6877111de 0xaac60587ad04c2 0x3440783031012 0x2dba014c80b05f2)))) (q (q (q (w 0x302c3d6802911de 0x3418188090556 0x53c4d0402984ea 0xc7c1d381970cda) (w 0x8cc3d6880f001a 0xa4411826d0fd6 0x1af41aa40298f9a 0x8cc3d680d1063e)) (q (w 0xa440a84c91046 0xa63e6880b0ee2 0x2e626488150c6e 0x6ee32482b11c81) (w 0xb8a05cc0b91045 0x2fd4164843303b6 0x205c2c3857d0a56 0x190c01b83a70cd2))) (q (q (w 0x203c17c84c504ee 0x8b605c80290286 0x3494026833f0c55 0xe541cf87eb045a) (w 0x1dc4262827704da 0xc343818651101e 0x193c0148143001a 0x14c1b3422d8172)) (q (w 0x4ec16987eb04a6 0x19fc40b881f07c2 0x1c5c11684670996 0x34316830d0e0a) (w 0x2e432780290286 0x203c17c8651020a 0x1812006c0b9063e 0x18fc0b0402987ca)))))))) (q (q (q (q (q (q (q (w 0xa1c2cc86048173 0x1f5c5ee850e8277 0x1a12116c58d0b3e 0x2841ed85ab063a) (w 0x1c5c11689670c02 0x8b62ef83630e32 0x22c2119c0370f79 0xa244bc4253806e)) (q (w 0x88631f822084db 0x9d61fb848f0831 0x18fc62982150249 0x113c312412585fe) (w 0x234c10f8806842b 0xd1c4448832843f 0x9de2d285910ac2 0x1bba164c2711ab5))) (q (q (w 0xb8e20c83f907ee 0x13da17cc4870831 0x13545ee430988d6 0xc2618484f8867f) (w 0x1ef21d3c5610fe9 0x12021e5c7bb089e 0x44a07ec69501fa 0x11be024837b013e)) (q (w 0xd5e199878f06ad 0x230c23ec67f118d 0x132e38b876e8993 0x391a10ac4010429) (w 0x1bba290c633092a 0x167401c452b8196 0x12022b5c5df0aa6 0x1c5c24040bd817a)))) (q (q (q (w 0x84656872e8b23 0x6d60da81d68c6f 0xf2214cc2990019 0x79448b890b0a0e) (w 0x32fc30384188ca3 0x1aba332c565068e 0x3042350c0d30196 0x1ab618e862b0d02)) (q (w 0x15ca170c57d05c1 0x19d22beccad0042 0xc544b646bd89c6 0x1c9459946f78542) (w 0x257c1ab472580d6 0x26400f80970766 0x1c541b3896f06f6 0x25e1f085b10c52))) (q (q (w 0x28ca1abc4990bb9 0x1afa1d9c4891972 0x123437780cb088e 0x111e65f8d710946) (w 0x1aa433b81730e99 0x35d42fc8cbd0516 0xf84026837d0a2a 0x17762cb85890ad2)) (q (w 0x323a2fcc09f0e1d 0x159c26744d989b2 0x1c3e54f85fe899f 0x2a1a398c59d0c01) (w 0x353a2e0c5c107de 0x12fa22cc5c108b2 0x2a8c2e0c3910736 0x109414744bb8976))))) (q (q (q (q (w 0x109649984ba851f 0x103c15f8cf7051d 0x24cc1938425124a 0xf41be428f85ae) (w 0x87a01ec1a50232 0xf208cc40f08c2 0x31c08c81a5030a 0x121424b87e91352)) (q (w 0x231c2ae834709e6 0xb7c0fc862d08c6 0xf8421a836909ae 0xf643d868311a2) (w 0x17b208cc9050019 0x2acc6614185844e 0xb7e16a897c843f 0x109600a80130679))) (q (q (w 0x20ea230c6831149 0x12bc22c44639986 0xb54499813888b3 0x17ac39187548273) (w 0xb14339861501c2 0x602162c633058e 0xc7459f817909d2 0x116c2d844af89b6)) (q (w 0xd9c53487150096 0x319c60480728977 0xc0418a82a10c72 0x1cc24c8b7880e7) (w 0x2b2c3eb84d280e7 0x135c26d867d0a0a 0x177c1f083e707b6 0x13645df44d38aa6)))) (q (q (q (w 0x18ec35885350b62 0x19c40f186090c16 0xcfc2698cc90cee 0x177c1f083e707b6) (w 0x99c2ff44d38aa6 0xc144c344d98c0a 0x154e2de800c8a6b 0x35c22decb2d0019)) (q (w 0x16ba2f5c34d1412 0x19f653485ab17c6 0x1b543548c430339 0xf8417d8acb0c52) (w 0x18c418881608d63 0xada0b0c6470f5e 0x5860b0861f01ae 0x1c8e66d8dc113e1))) (q (q (w 0x27c43d5473d8f56 0xd1c4f1837f018e 0x156c53f83f30f6a 0x110a3a1c3150c7e) (w 0x1ed42338347159e 0x176c54f87430f76 0x2c5c3398d4709a2 0x1f142ad88af1622)) (q (w 0x1d943d887bb0cfe 0xc7c11980190c5a 0x27a23a1c3150c7e 0xd145658a390976) (w 0x2c5c58883e106fe 0x19cc6a385db0e7a 0x156c3da8a7f115e 0xc543a1867f0f8a)))))) (q (q (q (q (q (w 0x643b287b10c7e 0x1c8c3dd437f863e 0x30d23a1c7ab068e 0xdf41b38a690996) (w 0x136c2f1874306ea 0x643d886750ce6 0xc7c6a383e10ab6 0xd2c04c804e8e87)) (q (w 0x1a941b3837506f6 0x17fc301876f0e2e 0x55c027837a8133 0x1c54351873b06ce) (w 0xd1c1a585b10bae 0x132c1b3404f868a 0x19ac02783750a2e 0x1d0c304863b0132))) (q (q (w 0x6432787b11a8e 0x55e18f83e10ab6 0x19bc027815f00b9 0x13e1f080990bb6) (w 0x13cc614848510c5 0xe041c584d50d62 0x55c18e831b009e 0x6432787650f62)) (q (w 0x13e18f83e10ab6 0x13341af81db06d5 0xcfc35885d913d2 0x181202ec3810716) (w 0xf844f4828b0976 0x55e1f0867d0133 0x55c1c185891471 0x13da02ec3e100ba)))) (q (q (q (w 0x258c02e84db09d2 0x643b287b1009e 0xc7c3da83e10ab6 0x13e424288928033) (w 0x16c437c828d013a 0x161c2c485990b2e 0x2fd419f860311b6 0x6450b85df09fe)) (q (w 0xc7c3d887b507c2 0xf9c14640198ab6 0x1bfc3b785ff0c02 0xd8c11687190e2e) (w 0x177c2a388db067e 0x185c0b0404f89fe 0x188c205821680bb 0x19ec1bf87c682bf))) (q (q (w 0x8b63e087af02c3 0x19ec3e280190f8d 0x8b63e0822d0cfe 0x1f143e380190f5d) (w 0x6633f867b02c2 0x1f1c119840702bd 0x57e02e867b063e 0x643e085b31c89)) (q (w 0x660af805d0cd2 0x188c15e8983110d 0x57c11681ab00ba 0x1f1c1198409042e) (w 0x57e02e831f0cf6 0x8b40af85c511e5 0x133456540198032 0x19c43e2831b0fae))))) (q (q (q (q (w 0x1d943d883a30cfe 0xa1c006415f863e 0x6ac26982290c06 0x19a433f847b0f8a) (w 0x17418f87650f62 0x16e438787c482c3 0x217c17b81610b0e 0xc4419f831b0f5e)) (q (w 0x17418f87650f62 0x242c0bd830f0c36 0x14b4304850502be 0x238429d8a510f82) (w 0x57e0f280190aae 0x220a01cc0390019 0x2f1a0afc15f0bbe 0x57c3e48be109a2))) (q (q (w 0x116c3b985a882c3 0x1a3c0228b6300da 0x3fc36086c30e66 0x1e2c2138936842f) (w 0x904101422d8a52 0x2a411642338486 0x19745f68587042e 0x18443e087650f62)) (q (w 0x24dc3c542178c12 0x3ac36080ff0152 0x127424c87a90b62 0x119c3da82170912) (w 0x1ec4316843502c2 0x5ec282850714a2 0x18444c681e5059a 0x57c3e485570a5a)))) (q (q (q (w 0x1ef43bb87b482c3 0x5863b287b102c2 0x76413282850c51 0x10741b78985040e) (w 0x1b6c07f80030156 0x127c2d885e10d82 0x794166817b091a 0xe1b08557131a)) (q (w 0x106c00d85751789 0x155c0f283610006 0x183c3b287b10f6a 0xe30885050a0e) (w 0x1ef41e5891b17c1 0x58400187b506c2 0x294429686090a76 0x7942ab815f0f92))) (q (q (w 0x1bd413283c88007 0x2ae08481070036 0x41e6668b631785 0x1f84227840117d5) (w 0x2e7c60384891142 0xec424287950ece 0x17ec235867082bf 0x5861d885050c12)) (q (w 0x5843d382850179 0x22b4083826502be 0x3e407b865d0cb6 0x182428385050f2a) (w 0x2944470890b0a76 0x155c12a8d890a5a 0xebc46140bd83ca 0xd8c00d89a082bf))))))) (q (q (q (q (q (q (w 0x5860d787170d2a 0x42c03f86fd1101 0x9940af81610336 0x141407c80f7020e) (w 0x2384485853b0a0e 0x21543ca82550a5a 0x2f40f2855714a2 0x5345f6410b8006)) (q (w 0x26ec1be819f0bfa 0xd8c10289a1004e 0x1b5438b80410036 0xa0c3b984810792) (w 0x1e5407c80f7020e 0x242c29d85ef0a0e 0x9546c4852d14a2 0x7942ab80bd0216))) (q (q (w 0xc7c46340bd8006 0x9c1be410b94a2 0x1041b1820507c2 0xa0c24086510e2e) (w 0x3e407b8507020e 0x14b429d85ef005e 0x42c12a890b1b12 0x1322085c1e50aae)) (q (w 0x6c55a415f94a2 0x1c5438c868f0b56 0x2f4085815e82c3 0x1e9c11840bd8006) (w 0x21dc42e890b0a46 0x2f400181e50aae 0xebc468410b8686 0x32085c10b02bf)))) (q (q (q (w 0x3334143819f92b2 0x113c02941af83ca 0x1642029c1af10de 0x41c1b180f70506) (w 0x14ec48585070066 0x17bc12a8d890a5a 0x299a0d7c55703ca 0x14e00180bd00a6)) (q (w 0x149c4968ded0c51 0x9c1bb83d914ce 0x120400686510e2e 0x141407b87a70506) (w 0x242c0268ccd1ba2 0x17bc05e81af0a5a 0x1e942ab800303ca 0x14e085805310ca))) (q (q (w 0x17f431484910cb1 0x1944013837d07b2 0x2ac08a82830cae 0x14140268ccd1ba2) (w 0xbc07b86090a0e 0x14b447085ef035e 0x7942ab890b1b12 0x1fe03f8b288157)) (q (w 0x2744d0801b1339 0x37443d3807f013b 0x3dc01781e50aae 0x6c597410b84ca) (w 0x1c6434785ab0082 0x3dc08583630e2a 0x794017810704ca 0x2384283801b8aae))))) (q (q (q (q (w 0x242c6c4852d0a76 0x14340f2855704aa 0xc02980ab017a 0x26ec013865080a7) (w 0x2f4286801b013a 0xd8c3d38dd1009a 0x2384083826502c2 0xbc07b852d0a0e)) (q (w 0x1edc029853b04aa 0x155c48580031b12 0x260441a400383ca 0x6e52880030622) (w 0x251449980e90c31 0x197424282d50f46 0x171c01c405396ee 0xcec29440398b0e))) (q (q (w 0x27616a8933128a 0x2742dc80390271 0xb544a289330f66 0xe600d85570006) (w 0x14b4304800300a6 0x34482801a80a7 0x2ae1888838813b 0x1a9c39340bd9302)) (q (w 0x180c1b183e70e32 0xf8403d410b97a2 0xa2c2d5871906c6 0xdc2ab810b04ca) (w 0x14ec0018105017a 0x794485817b005e 0x27400d855711c2 0x1ee16a89328037)))) (q (q (q (w 0xe44c08c671511 0x1ec1cd8391073a 0x6c02982430006 0xc0828bc50152) (w 0x155c485802f1b12 0x14b4283861103ca 0x14201cc01b039e 0x10e434786a31862)) (q (w 0x73c01c877701f6 0x14ec6c48003020a 0x14b4283890b005e 0x794029801b00da) (w 0x126418540398aae 0x2b4c1b783b50936 0xc4433883630b5e 0x1c1c38c8037067e))) (q (q (w 0x90411f82fb0b56 0xe410183a104ca 0x3624029801b00da 0x242c0bd802f0a76) (w 0x18242ab88e103ca 0x238200dc52d0a0a 0x2d3c00640398aae 0x14e1b0853a80a3)) (q (w 0x276458801b075d 0x155c0f2805310ed 0x14e00d809d075e 0xcba045c28b0115) (w 0x9f401c830f05aa 0xe6001801b035a 0xdc43938d551b65 0xe429d808b0c06)))))) (q (q (q (q (q (w 0xc08281e50aae 0x81a029c0530036 0x155c0f280530072 0xe422a8be08073) (w 0x14b2001c0030036 0xe00184d118b6 0xfdc68b86c50b5d 0x1ea407c87dc8037)) (q (w 0x28cc24c82ee8073 0xce429c40538fd2 0xb5455b408b866a 0x2f64a287b2813b) (w 0xa085c63b0d21 0x2d1c09441618bbe 0x940a280ad0d2a 0x13d424087110d92))) (q (q (w 0x2bdc17c8bff0042 0x178c59180590afa 0x135431e83810ce2 0x95c006402587ee) (w 0x4a6111800c815b 0x359a0a2c2590019 0x1b2c4e0417b8f06 0x6be2688544835b)) (q (w 0x19820ecc95d0019 0xb4c66142178946 0x28f41a881bc8447 0x200c42e879d1186) (w 0x161c1a08529035a 0x2af42108913060a 0x3440628c5100d6 0x1bea062c8a50946)))) (q (q (q (w 0x32c4fd41bd868e 0x5b423d83b8845b 0x14a41cc80c702ca 0x1e7433288c30a26) (w 0x229424a864f10ba 0x8c62c381ad1006 0x32ac34086ad059d 0xa441cc825e847f)) (q (w 0x8c4461800d0baa 0x161c43b86651cf2 0x1e7424a82e9146e 0x229406287e510ba) (w 0x8c60d688030c66 0x48c41c829f1669 0x59410989ef057a 0x144c1cc825d018e))) (q (q (w 0x199473c88c3001a 0x6a4319885d0f3a 0x280c06287e50462 0x200c4528a2d0b0e) (w 0x366a121c877035a 0x281429e417b82f6 0x95e0d688031186 0x96618e82c703f9)) (q (w 0x104420b82c51325 0x17641db835f06f2 0x76c0f082590ce6 0xa360268a6b0c66) (w 0x81c036823d0cb5 0x7f2036c04d08be 0x10cc45880f90d7a 0x14340368259051a))))) (q (q (q (q (w 0x3443b87d904ae 0x121402f82ab02f6 0x18cc11881a90486 0x21743ce80c50fca) (w 0x22940d68803020a 0x1a543dc8480818b 0x73c610828504fe 0x37443d38ccd14d6)) (q (w 0x292a0fec1e5009a 0x184429c83630cde 0xa1403a42318e2a 0x8c416680f70792) (w 0x9540e7868f04e2 0xd8a03ac1c903ca 0x237c167853901f2 0x724347871500ea))) (q (q (w 0x1d60f28255039e 0x30841668bb70461 0xe8459d8041010e 0xc0fe8075040a) (w 0x1d60f2855704aa 0x21e33283470a61 0x72602680a104d1 0x1fc07b87b91841)) (q (w 0x99c04388c30392 0x1d443b804d199a 0x3142ab81e50006 0x6b4401885d0f3a) (w 0x11c5b840c5914a 0x7f632382f68393 0x10cc118c13d1161 0xadc6b38d6c847b)))) (q (q (q (w 0x90e0828933057e 0xad431180bb002d 0x1e4c65b40bb85e6 0x2b7468e84b504e6) (w 0x200c36882b50176 0x8f41218105035a 0x8fa05dc0c511a2 0x106c73b8681172a)) (q (w 0xc7c2428193157a 0x200c42e879d0cd2 0x2d04397423d835a 0x1e04329826500fe) (w 0x184c1fc81931cee 0x19a411e831f090a 0x14641a3834d0b0e 0x32fc42e879d0a36))) (q (q (w 0x21da11ec1ad1006 0x229405d88c31a5e 0x5ec3f242578b0e 0xcac333815515c2) (w 0x4140d68803063e 0x74400688d1114a 0x2ec461824304ae 0x5ee0d68803018a)) (q (w 0x183c28b834710ed 0x28f4461858702f6 0x6b440188a50176 0x1344233854482f7) (w 0x8f40e5868f0afa 0x18b41f9860b0c1e 0x3bc09e88b1020a 0x19a42428abd047e))))))))) (q (q (q (q (q (q (q (q (w 0x28f44618cbf0326 0x23440bd831f0176 0x6b440188a5018a 0x1b4209ec79d10ba) (w 0x121409e841b018e 0x314468817b0cd2 0x28fc43b413d914a 0x8744e4871506ce)) (q (w 0xa841e68315008e 0x32fc09e86471072 0x1e7405d88c3147a 0x6b440188a510ba) (w 0x2aa05dc0c511a2 0x2ec06288d10c8e 0x41a055c1ad1006 0x31c0b7847f046e))) (q (q (w 0xc442f4883913de 0x1a5455880030aae 0x79412a879d10ba 0x8f40e581ad1006) (w 0x1e7427f8cbf00ea 0x6b4401855710ba 0x20e410587e4820f 0x3418f831106aa)) (q (w 0x200c42e879d00ea 0x2ac08388c3035a 0x229406288d10176 0x2ee09c87c48157) (w 0x28a465740ab8156 0x2a7417340c5892a 0x41e4c68c2101de 0x2ac09ec327119d)))) (q (q (q (w 0x2a9c20287e482df 0x233c468816f05ae 0xa5c006417b8156 0x8de2e3800c8417) (w 0x3211ec5c30019 0x1724006424384be 0x19e033800c84af 0x3212dc25b0019)) (q (w 0xa54006425d84ba 0x896112800c84bf 0x32133c5b50019 0x8d42e942698b6e) (w 0x8a6114800c84e3 0x32128c2510019 0x250c006406580ca 0xa46518800c851b))) (q (q (w 0x3214ac5830019 0x28d400642978fee 0xb16370800c856b 0x32174cc970019) (w 0x1d2400642f7925a 0x60e0c1800c8617 0x321b5c3c50019 0x28bc006436f8c82)) (q (w 0x46008800c86e3 0x320bac1750019 0x8d42e8400d9a92 0x2ac33d88ce846b) (w 0x10aa1bbc8d1081e 0x9721c1c3bb077e 0x19341dd83bd044a 0x187421585ed1cda))))) (q (q (q (q (w 0xe4616285228717 0x37021ccc0e3160d 0x89c311439b81d2 0x187400882268743) (w 0xed64fa883a8763 0xc5433a84d70ec5 0x18842f684510c7e 0xb5c14789cf124a)) (q (w 0xc9c316883b1946 0xede0cb891c851f 0xa3e33d853f051d 0x12542938c690eb1) (w 0xcec639867b0f66 0xc9c0768933167a 0xee608280a3051e 0xee21ddc67b10f5))) (q (q (w 0x1f4c3c543b99516 0x244c3af43bd9266 0xef43e189450f66 0xa3c33d893316ba) (w 0x18b41e783b90146 0x4d415c40a385ae 0x33420d428f85aa 0x158c0de40cd87f2)) (q (w 0xee60d68802837b 0x1aca1dec5870485 0xc1412240af815e 0x4ac3648572848b) (w 0x3d4064810e878b 0x30241208a3281eb 0x1df40f285088483 0x3240c343d98ac6)))) (q (q (q (w 0xcc5588794830f 0x1f9414c82428067 0xefc1e086590b2a 0x12141ca886b1c8e) (w 0xe5c2ae87f2877f 0x8f454343978a32 0x35d4131807e8783 0x148a131c3e308be)) (q (w 0xee1e8803b05c2 0x18a2170c8710fb5 0x16242cb86850f72 0xf4c4b3828b03fe) (w 0x294c269833f03c6 0x1f920f1c5490bbe 0x5843f241ff8cfe 0x1f9c67587cb0cfe))) (q (q (w 0x31d43f243d18146 0xf461e887cf0cfe 0xf4e6818d81057d 0x1f2a1f9c2af0ebd) (w 0x1c2c2d744059382 0x196c24f848d060e 0x11ca203c633145a 0x102e3e885d71932)) (q (w 0x28442d4834707b1 0x1c1c39c840b0702 0x1f3c0cc8161060e 0xc4400185e5080e) (w 0xb4c3e5876900ea 0x1fa41e982d50f52 0x1f4405187e707a2 0x1e7c04383d88703)))))) (q (q (q (q (q (w 0x101c1c0865d173e 0x66403a83110bca 0x1ea42ab81610006 0xf4c16982d50f96) (w 0x1da41e887e90c66 0x21e05187e70fa2 0x6643ee84330171 0x1f3c04380a30fce)) (q (w 0xf461f0888e8703 0x16cc13c835f0faa 0x1f9c29385230682 0x9e621987e50146) (w 0x1a7a1e9c1910701 0x2f42203ca691506 0x101c14580990bb6 0x15b401284af136e))) (q (q (w 0xa1c548409992c6 0x26424285bd0cd2 0x1f9418f856d07c2 0x1f840cc87d511e2) (w 0x191c04387d10ed2 0xf4c05187e70702 0x4be09787a88133 0xd1c1f0837d009a)) (q (w 0x1f9c04c85630faa 0x26618f83d30146 0x10cc1c0c1990fb9 0x7fa1e9c0a30fce) (w 0xb543d440998132 0x1da41a3866507ea 0x2643f484950fa2 0x7fe3f283af0faa)))) (q (q (q (w 0x7fe0ff8bcd0fc1 0x15c43ae44078322 0x2eac05f88af04de 0x68c51b84070f9e) (w 0x18cc04387d10ed2 0x1d7a0d1c0990fd2 0x172c0d187a905b2 0x1f9404381ff0f96)) (q (w 0x156c55b8cb08347 0x2e441ed86ee83ff 0x1f2c2b482871262 0x31c06982bf05a6) (w 0x28cc6288abd0c6a 0x1f443b48495146e 0x1f9c0d1812f0b3a 0x101e04c87e90146))) (q (q (w 0x3cc0be84470a15 0x2e445c982a50bce 0x1234319871f0a1e 0x176c2f184050817) (w 0x21c3e887690e62 0x101c34587cf0556 0x4bc0d1859d145a 0x1f9c0cc80990fd2)) (q (w 0xa1c20240878146 0x1a2c3e782ab010e 0x21e04c87e90346 0x28c3f385690321) (w 0x1f3c043812f8346 0x2643f481a30d16 0x31445d087e0810f 0x27bc06389550d6e))))) (q (q (q (q (w 0x2643f484950346 0x18e44348a368323 0x101604c87e90346 0x2643f488690345) (w 0x17fc05083e8880f 0x2c3c2ed8af5068e 0x1234383872d0bae 0x31fc5388659060e)) (q (w 0x286319871f0b2a 0x112c1be80271339 0x195c145809f0cc6 0x1344d0822d09d2) (w 0x31c3d489630faa 0x27bc4c081910f96 0xb9409780a119d6 0x68c3f487d10ed2))) (q (q (w 0x28b2043c0870132 0xc540be848d080e 0x1c7c3e881990542 0x1fa405187e70c66) (w 0x68c04387cf080a 0x26617080878132 0x1f52050c57f0701 0x1f92097c7dd027e)) (q (w 0x100c1d8413f8232 0x17b41c5801082fb 0x21c3ed8a87077e 0x27fc18f87e88323) (w 0x1f6c071875e8347 0x192c2d642e1810e 0x264c01c87a70afe 0x1f4406387d50ada)))) (q (q (q (w 0x33ac3e580a30fce 0x1f6c1558c0b0f52 0xaac15e8381810e 0x1f521c5c3010f9e) (w 0x1f942ce8287099e 0x1f3c67587cb0716 0x28c3f38c8b0602 0x204c10581448763)) (q (w 0x14a411282b11bc6 0xefe16988708417 0xd0421a84650855 0xa2c18889bb14d2) (w 0x1f2c0268b7f1506 0x136416a82d30f52 0x159c267840310e2 0x1f94543848507c2))) (q (q (w 0x154c12b82670cb2 0x1f3c31c85230b0e 0x28c3f380870fb6 0x188a133c7d50762) (w 0x192c20183d30b76 0x1f6c0ba8257150e 0x2fd41d88267010e 0xec42c385530fca)) (q (w 0xb844f741758faa 0x1f6c0ba820b04af 0x5d613383b1010e 0x195c494835f0bf1) (w 0x1f7427480ef089e 0x6644b181151326 0x46415e87e5018e 0x1342b683d30ed2))))))) (q (q (q (q (q (q (w 0x28c3f38c0b0f52 0x5d404387db0faa 0x68c22781ae84cf 0x264c07782590072) (w 0x18743e88769018e 0x302c3d489390f96 0x1f9c30f80870fb6 0x1b415e87d50146)) (q (w 0x1f2c3d4856d04ce 0x1f6c49c8c0b0faa 0x5d405187e7010e 0xfca01cc61f0c66) (w 0xe405081a3855a 0x21c3ed80a30fce 0x1f5416d87ce8073 0x1f2c3d487570702))) (q (q (w 0x11b44e08c0b025e 0x1b640d1848508d6 0x21c3ed87d11406 0x2861c5803902ea) (w 0x1802097c59d0fca 0x33ac3e582870bbe 0x1f3c05087e50a9e 0x28c3f3812f18ce)) (q (w 0x58421d40a18072 0x2bf4300817f04ca 0x1da43198c810bbe 0x1f9c01c854f0142) (w 0x28409f88eb0146 0xe40cf87e88073 0x1aa40b986768143 0xa0419f8acb05de)))) (q (q (q (w 0x17fc301859f0512 0x1f443b4856707c2 0x4be18f80a30fce 0x4fe01c88f10fd1) (w 0x349c2ef82790fb9 0x4bc18f8af1090a 0xe43f480a10ade 0x2863ea813f0fca)) (q (w 0x1f743ea8bf504f1 0x93c2c3834f0332 0x28c3f3831f0cd2 0x28408b82f30a1a) (w 0xe43f480870fb6 0x21c1df87da8073 0x51410986f68143 0x196c4ab85870532))) (q (q (w 0x45e01c87e10c7e 0x1a4c3ea834b12e9 0x1dec07984d50eba 0xc442b18a6303ba) (w 0x22bc05f89691756 0xb4c16a87cb0f52 0x21c3ed830110e2 0x1f4401c87e10bea)) (q (w 0x28c3f38b170ed2 0x8543ee4117822e 0x21c3ed81170332 0x1fa208bc0a30fce) (w 0x45e08b812f8cfe 0xc6c18e80530819 0x1f440cc88010fba 0x2d04242864f0bea))))) (q (q (q (q (w 0x18cc32c8cfd1876 0x1ea40e48ba90c22 0x45c3e782ab1816 0x168c0e8851f0682) (w 0x4bc05087cb0ac6 0xe43f080870fb6 0x1f3a029c0a30fce 0xad409fc11704ae)) (q (w 0x14c08b87cf0c2e 0xbd4112887482e7 0x1f6c02981170f9e 0x6242274175810e) (w 0x5d448f844d1252 0x1f84558835f05aa 0x6643ee84010072 0x21c3ed80a30fce))) (q (q (w 0x76413983c082eb 0xdac14c89ef05c2 0x14c08b87cf0556 0x64c077823e8313) (w 0x6443af844f00c2 0x318417a864b044a 0x1da412a85090312 0x4bc319864f0fa2)) (q (w 0x100401c87e10ac6 0xdac3f381990fba 0xaac3d4817302ea 0x14c08b87cf0146) (w 0x71a030c0870fb6 0x1840ed813f044a 0x14c08b87cf0556 0x14e04c832505aa)))) (q (q (q (w 0x14e02980a10f95 0x28e414584ed09f5 0x28cc0c984990cbe 0x26543ea406192c6) (w 0x113c1a080b706be 0x1214030840d0eae 0x1f443b48595145a 0xf4c16a87a90ab6)) (q (w 0x1f2c02987e5142e 0x100401c87e10142 0x1f9c43881990fba 0x18604387db0146) (w 0xf842ee86d314d1 0xc7c0c987d51506 0x6644b180610fd2 0xb543e587a9142e))) (q (q (w 0x1f443b488710142 0x1f8402987e50ab6 0x1f6c05187e70072 0x36a441e4039810e) (w 0xe2029c7c9116a 0x6a401c40618282 0x26840a68038810f 0x181a04cc0c701d6)) (q (w 0x1254062841903a6 0x31620a80388143 0x66c08bcc350229 0x4fe1e38110825f) (w 0x10ea073c0e70071 0x22d20a0c2c902fe 0x2f420b9c87b18ba 0xe343794175850e)))))) (q (q (q (q (q (w 0x3944d680388313 0x9dc41b4191818e 0xb5c4928d1e8333 0x24cc58189ce8347) (w 0x24dc3a841a985ae 0x1fe211fcb87035f 0x8fc06380eb18ae 0x38c1058750847f)) (q (w 0x27bc2c383550ff2 0x203424e87ed145a 0x14343b687ef13ea 0x93c11f8038849f) (w 0xf8c253423f8f56 0x95e4868038849f 0x351c09586cf07f5 0x18cc1508315166a))) (q (q (w 0xa640a282131b5e 0x2af42c385a310a6 0x24343fc8495146e 0x1ffc31987ef0072) (w 0x26c70242138326 0x16542d0824f0e8a 0x12746238a2d1ae6 0x84c0cb89cd1906)) (q (w 0x1ffc319876d0fde 0x8fc69081a9100a 0x2cd2109c8070f56 0x1b242d8812b0aee) (w 0x4ae15084e50e7e 0x12141ff8d730a1d 0xa8c28185ed0c2a 0xb3a004c1b10012)))) (q (q (q (w 0x8fe2d886e503d6 0x320412cc3af0771 0x113c2008009047e 0x18cc3fc86bd0ff6) (w 0xc743f7807901ee 0xd0450f8b0e8013 0x35cc2c78485081a 0x9960758038847f)) (q (w 0x196424284a50eae 0x1fec11f80090b42 0x20143d5831d0d7a 0x263fc86330352) (w 0x19520d1c1a31009 0x8fe57c8117822e 0x103400580f50ff5 0x1db43f78341004e))) (q (q (w 0x2c58781168017 0x1d4400481b1047e 0x302c15e87ab01c6 0x129424887ed0556) (w 0x12740a78305029a 0x103c3b687ef0f7e 0x68c1dc897f0ab6 0x14344298659090a)) (q (w 0x2e0a184588013 0x79a07ac67f0461 0x2d943ff41178086 0x79e0ea882a8347) (w 0x8c641a8df11159 0xbb410d81270311 0x97c197412785d6 0x8fe07187628313))))) (q (q (q (q (w 0x120a133c4b70e35 0x149a007c00f0d6a 0x12cc01c42738852 0x1f641a1887a84ef) (w 0x2c01c42798ada 0xb2625a80388017 0x10b40758cdf0071 0xb6e24e83b681d7)) (q (w 0x100c2bf847901d5 0xb86180883a81d7 0xbae24a867f11a5 0xada0b6c16d0071) (w 0xc0465242ef970a 0xf14176434f8c72 0x176c398435f89d6 0x9624380248703))) (q (q (w 0xe2e16e82d91b15 0xe361d283a90a3d 0x229a100c2011c09 0x5dc4a443a98146) (w 0xec637481ea82ef 0x20121cac39509cd 0xc5c33943b793e2 0x60a18bc63f1676)) (q (w 0xfe01c87af007e 0x1f12006c4c10019 0x21da0c1c7c70d06 0x2a6a1dfc8790d06) (w 0x167443d426b84d6 0xf06301860107c2 0x16121a1c3430155 0x28c16f43c58b66)))) (q (q (q (w 0xf1e0d68cd685bf 0x241a0bec2ab02f9 0x190c1e243d38d06 0xfce0518d78878b) (w 0x5e2008c2b10021 0x6b43b04179863a 0x24e14c809287ff 0xbe2202c61b109d)) (q (w 0xcdc00d42f987ee 0x4ee2af813a8037 0x26ea1fbc3330f21 0x1a0c17544078ace) (w 0x105624f85ea85d7 0xfa20bc31b1a21 0x13fc08e403f8646 0x876682821c823b))) (q (q (w 0x1afa191c56d0f31 0x2224171441995d2 0x107602c857c85c7 0xe2210cb310e49) (w 0x56c01c41338266 0x4c6098803882b7 0xe209bc1370071 0x130c01c4447898e)) (q (w 0x19e033803888ab 0xe2072c0e50071 0x36c01c40df81be 0x1166262803881b7) (w 0xe20d2c1a50071 0x58c01c41a7834e 0x196032803882c7 0xe20d0c1a10071)))))))) (q (q (q (q (q (q (w 0x59c01c43ef87de 0x5ae0b5803882cf 0xe20b4c1690071 0x50c034403982ca) (w 0x3b60a180ec80d3 0xada0a1cd970d8d 0x258c3ad4165880a 0x11b615780ec88cb)) (q (w 0xba223cc36712dd 0x62c25e42e98266 0xc2c113418b8892 0xc2e06389fc844f) (w 0x894008813705f9 0x2c7c5ba869485fb 0xe341f48ab90e56 0x383409d899116da))) (q (q (w 0x32fc2cc89af050e 0xfa60e885630392 0x18fc1788b1d0ce9 0x9bc4ba871c85e3) (w 0x32b45038aaa8893 0x7444d5447b8ce2 0xb844694483868e 0x9ce1398a6685c3)) (q (w 0x20ea243c00301ad 0x10cc01a44918622 0xd1c5d34035889e 0x21ec46388a90ac2) (w 0x12be0a48112894f 0x279a1adc42906b5 0x9944f744b384ca 0x12ee4df816c896b)))) (q (q (q (w 0xd72259c4b30862 0x12e40b6423b8476 0x279c218842d137e 0xe961d283f686bb) (w 0x113c0438ddb02d9 0x4cc0fa43f7818a 0xc8415a87b30566 0x24cc6ec41f580ca)) (q (w 0x2f649980bc8567 0x21e225cc04d080d 0x21fc1e388c50aba 0x4d41a787b2878f) (w 0xab415784850eb2 0x4d431c8bee869f 0x27c40158750897b 0x1ecc25e830304ca))) (q (q (w 0xab4157861b026a 0x3cc6ce8696897b 0xbee17d8cab008e 0x13061b389e910f5) (w 0x239c41e87190622 0x21943d281cb13de 0x1302261c8070ac6 0xb1c0f2821d0e2a)) (q (w 0x81210ec0f910ca 0x3e4079821d0986 0x201c2b18cab008e 0xc8c6e78680843b) (w 0x3cc07b80f9040a 0x65c13244c1809a 0x298c09a82bd0402 0x72c2a083c9040e))))) (q (q (q (q (w 0x21ec02684c103a6 0x120a261c80710ca 0x16431b44838ada 0x168471683fa898b) (w 0x138c26e8a2b0b56 0x9241d58a2c898f 0xdec1ba804b1456 0x24dc58387588097)) (q (w 0xeae4d088728493 0x362a264c265057d 0x133e45084cb924a 0x7742c5859b024d) (w 0x21544618bab0cb6 0x49e18182a10c66 0x31c450871f0841 0x22bc08582bf0996))) (q (q (w 0x15c465d85fa89a7 0x334c6578495075a 0xafc26580c71142 0x1e5418a80bf1a8e) (w 0x24f441a43ad90aa 0xc545bf84d289af 0x10d431c83af1186 0x136e541887289a7)) (q (w 0x134c4fa80730759 0x1ce172823110aa 0x54a118c1ed0419 0x1b3c08a84710122) (w 0x106c32a85af032a 0x162c2cd8e9b00d6 0x18cc25180d1145a 0x6561328cc28123)))) (q (q (q (w 0x3e44b8809f070d 0x24c44cc840b08fe 0x258c0b082870702 0x230c42a8795147a) (w 0x27e3198a050cb2 0x1cc2039c07309ad 0xafa1c3c54f0bbe 0xef451643ad98fa)) (q (w 0x2464898090877b 0x34c135c26b05e1 0x774079810b0842 0xc5405f8b7f115e) (w 0xf545d58df112d2 0x244319871f0542 0xa2c0ee8a4087ab 0x104c32e440b8bde))) (q (q (w 0x2edc1028307036e 0x15cc1e485410e06 0x18cc06981090816 0x3dc079809112c6) (w 0x33fc3a384aa836f 0x1082209c6330b56 0x17bc16389ff0216 0x3dc0db806b0826)) (q (w 0xf54319871f12c6 0x106458f810e836f 0xf560ee86ee858f 0x604167810b09c2) (w 0x5e618e8b1f02f2 0x11e023869b00e1 0x5e4023840b03dd 0x258c16380cb01a6)))))) (q (q (q (w 0x1c407c81b680e3 0x1c604886330e3e 0xe044cc852b013d 0x1e141438b91091a) (w 0x21543ca871f00e2 0x1ffc05188c51186 0x1c6319807305a6 0x196c41a83050969)) (q (w 0x22843198a0518ce 0x3141ae409f80e2 0x33c35640cb84ca 0x11d44e38993030e) (w 0x21cc1b480f9009a 0x21543ca8757115a 0x231446187ff02c2 0xdc441a40d38146))) (q (q (w 0x12dc74a889b097a 0x5e63278485095a 0x6ec05683c30b99 0x49a0c0c1d9044a) (w 0x1d640c08835062a 0x32c0bc80d301c6 0x258c03888a1013e 0xb4c3ff88c30c9e)) (w 0x38c0730652 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527836299305),(4,594275600355546036751951003677),(5,1053963817161850908),(6,1139548158974074924),(7,619036518643415742070060679264),(8,1126019766160744492),(9,128657491853459),(10,128657491853475),(11,131952268165232),(12,139104730939416),(13,32039670540120756280557591),(16,53332622934033),(18,4169401059855697461254),(20,4169450606597618663441),(21,9076527747673042001945),(25,125351238115335),(26,532378599941132304467089997920),(27,8120967255),(28,720660612707876892),(29,136904567210086),(30,623997041667660668564509745237),(31,542282118115259716059657371672),(35,1338752936717221071262267438342148),(37,1393940871913629413796492164902223874785353734),(39,18777455066106893527279670710929522694),(40,1031444174589943852),(41,9298122885734654246974),(42,10201727113),(43,1080994216991916090),(44,67076719607839),(46,139105066483736),(47,66498742336049359281397801),(48,1253404),(50,79724055724060),(51,112709404557340),(52,112159850864669),(53,68725584338964),(54,2535603294399887730677860480106521),(56,594280134639026320958905122841),(57,1026921878499655705),(58,299612622483160858074630266886),(61,1335449),(62,4169432591649823121453),(63,33851730937318614556082182),(64,8855464092652247294036),(65,302090618956773787957568077830),(66,2109551357974445804882193966858244),(67,10805313564),(68,508960090381066257),(69,57181517406246),(70,11678236816),(72,37783101209960074224803846),(73,8117364591142791118876),(74,138546786828312),(75,93546427826572506203282342564600376572585952835518470),(76,64380797443087870613331993),(78,1253397),(80,2535558722513586158553627894292486),(81,249),(82,101166412513432),(83,468418894219214865),(85,131955623403632),(86,96768432898092),(87,14757800630218742456341),(89,14647120164676905934871),(90,549492482933727252),(91,74356907868128918665101461),(92,16509616187),(93,16107044888),(94,138550814384252),(95,901179),(96,563012080996155421),(97,3892641816),(98,121510329843740),(101,125358620540956),(102,50583239368723),(107,12415467544),(109,84122639949852),(111,10000424988),(112,61030076661810),(114,10268876828),(115,117108257234972),(117,36391997917465059541765187666124218428),(118,954846693886672925),(120,9076798001593969721415),(122,139102583201904),(126,1764733057506782404837633412874244),(127,10256777042040805589010),(128,1745049),(129,8412706208291128754380),(131,67103352950382863124512809),(133,7584178238),(134,18777394204017965253664563806349762566),(139,255037713424245772007684309001),(140,16175112236),(141,842256698839367704),(142,4464598511778985189381),(143,1630311),(144,1067415241006784585),(146,17613812570706838555742891998758092804),(148,102816082649132),(149,1360496558433943909497995717185742695150354450),(151,34156139369260884686962705),(152,102815008776220),(153,102814740275228),(154,1466426),(155,120409073868828),(156,16107380848),(157,508962288599146537),(158,131949449314400),(159,1460447394036899638902293786656772),(160,153825908923963987934705359581470733434886),(161,17946687566265440769844575520956989480),(162,129754184630316),(163,684593326741225496),(165,3431225015844542259208),(168,1472735358306844738),(170,66498742336049359281422377),(171,84566322337541638780192698717919200231514470533545990),(172,50193212575245512841942828905628990325199801614541547930202030086),(173,88521089064988),(174,1253524),(175,138546787516512),(176,66528037625897),(177,121506035245084),(178,972895730301075608),(179,990879889287708700),(180,990879889287643164),(181,990876590350106652),(182,990879888884989980),(183,131955623329888),(184,67077793439803),(185,9298122851647176368225),(186,4169459609948582682665),(187,3320801258230648078359),(189,138554572963952),(190,117112149860396),(193,83570937692184),(194,120960776315042),(196,855785095612858412),(197,609133904986603922695329988705),(198,563003284903239712),(200,5645374778431448457289),(201,6509813785),(202,117110539223068),(204,2454421653738217894541208372617222),(207,16980418604),(208,10805829660),(209,1026913082138239076),(210,10805780508),(211,10805714972),(212,16711483432),(213,1053962173263577112),(214,16107511920),(215,92368910041128),(218,10773096721072167100420),(222,170161290082639321332046295835908593729540),(223,6789158470045894246428),(225,9298212976966775767068),(226,1108016363505238055),(228,3837125451857222901777),(236,1062952328209129516),(239,970576426671518795110937862179),(241,2454451367624297151504785676115974),(243,269901457261869364899290955782),(245,10847144907794660253730),(246,92919941062758),(248,96218475946086),(249,6789194545579406065808),(250,76171550850009146992197660),(251,11476983911),(253,34156213174255427399245861),(254,1139515171880190122),(255,55615052323304918047432777),(256,6567261589164813189145),(261,8707894644216115257388),(263,131957435777127),(264,3726571092053426774041),(265,1134999475275440168),(266,118211794960443),(267,563009332753956893),(268,405636854388874081019131767515867754340386),(270,41874089678505996270548743139671285764),(271,9150427334856198258716),(272,97867474108475),(273,12550742164),(274,102815814148140),(275,76473782453573929160826924),(276,129205167022124),(277,2068969205491009173372146391498756),(278,46730922057736),(280,828759099802148966),(281,4021858615968053665830),(282,1080994217999425581),(283,139104127590444),(284,67074169061402),(285,3837377668281440542765),(286,132507057627180),(287,963887429118500950),(288,563003285842567213),(289,129754184384556),(290,4612235513112968929309),(291,16711090234),(292,15302033508),(293,828731058161418325),(294,136347495825504),(295,1360510171390277453559181820924283671334297606),(296,97318255829036),(297,1080981566434181217),(298,2550341651),(299,14295646236),(300,7516979240),(301,1062946280492335148),(302,129753781731372),(303,11879653420),(304,6567477779539381428249),(305,164715276749269505043589932136083595927558),(306,14295408668),(307,8449581680390569566304),(308,139104127639596),(309,10139903617974521572692816082168811208700216786948),(310,4169450606599229251601),(312,9298240007368015970349),(313,15369740437),(314,50033483874333),(315,121510733455388),(316,558512881294639145),(326,92919873732652),(327,10268868666),(328,995408229403279404),(329,131952670613609),(330,11879563308),(331,125908377247788),(332,16174686252),(333,136353737015336),(334,1139531116543770772),(339,2109620689871344523598971118075908),(340,3837377677625946963973),(345,138552760795260),(346,1126004372997955628),(352,163421989087104979668874362884),(353,563012082606759981),(354,1067479020399255596),(355,36875779480289319762182164),(356,139103053766684),(357,1031432075196973148),(360,3959734294),(364,11342651539),(365,563003285573967897),(367,1253496),(368,9298276008119836844077),(369,262471096758640558237613604868),(371,468430990793400343),(372,8670811985640207777820),(373,1085433487404277845),(375,16644505720),(376,89844847580881060766698613581083830173700),(377,16980599013),(378,104466155389082),(379,15772459052),(380,53332421550148),(381,545830198553894049587014005164584401420292),(382,9224214307852568068124),(388,53332421509152),(389,81919454945288),(392,6912696361),(393,6510272571),(395,468406799994003492),(396,3959676951),(399,2072672),(400,12819325072),(401,2454384509794125036997727194652688),(403,2039904),(406,137451504287898),(408,10872832067),(413,13221773458),(414,13355991186),(415,7382769755),(417,1139527262078369888),(423,1135032465255456813),(425,97926090784102505085403161),(426,30226724541558283177238534),(427,563017031214702669),(429,121509726691477),(431,166072750130028516538315437020382989778950),(433,179226167279687),(434,179227241021511),(435,179227241136199),(437,1085496715362746412),(439,1031441426817392684),(441,36574175462419535453593641),(443,131949717749845),(447,76473634573323230991835160),(449,1067471873238515917),(450,4169292948172920094745),(451,4612231016111619309613),(452,120960574849045),(453,125355668217956),(454,468429892020183076),(455,896273505350877192),(456,125908712448044),(458,132506520821965),(459,6198614974904708907044),(460,1745043),(461,117108861214744),(462,15771910290),(464,1126035161068486818),(466,32039855012067844601454596),(467,4464566983281044987909),(468,14228062292),(469,8412165680116428644372),(470,1026921880982683676),(471,1974368),(472,252553672137058329290873110534),(473,68727060832347),(474,837738258221506589),(475,136349374939176),(476,16107044904),(477,16711123016),(478,792710508620513324),(479,8053981256),(480,76166496095335436490506285),(482,1139541563380900010),(483,136355549839465),(484,19948973277232295430979588),(485,8006571527915635900440),(486,2435235952649341894660),(487,12349014074),(488,4464621025926817824836),(489,1085497816954896428),(490,2150158270166174160952600865849348),(492,2454426608218495019179771135467526),(494,18445188629502782599727253331441336326),(495,68726054076475),(500,20106865598624970507989309303745093638),(501,12396716465226405969936),(502,18611139252880031170941630281695674372),(503,139103052759068),(504,4169428086951019880493),(505,842255051987976220),(506,828731057423163460),(507,8412683688639361450012),(509,123315045836205289259089986),(511,1080981568514556007),(514,972895730301034648),(515,4464621025926817808392),(516,137455464013971),(517,1260133677798308013193974136969684778072719364),(518,990910129817288800),(521,170159960753243870821065164608952598659078),(522,68726255427661),(523,401455),(526,14462796846275450601478),(527,31435797966661145585754117),(528,2535563672762512243093092331405332),(530,128657491853511),(535,1026939476592181396),(537,16577650790),(539,4169450606599632363593),(541,2292184664666115801118611305906182),(546,132507191599206),(547,139103053651996),(548,18611443545977187062477295853588987943),(549,468400752277348360),(551,119311441764448),(554,121510330736668),(556,139103053717532),(557,490949539156008968),(558,136903694680166),(559,4464440851153048338457),(560,136903425654868),(561,101165002850362),(562,279794397667305737534230962196),(563,1117012018827821153),(566,954861537494999069),(567,3837251568588969656337),(569,563009882509910036),(571,9076793500193768792262),(572,98531291680774055216578577),(573,20272998828069695564863059882802388998),(574,132506452983908),(576,1783450743219552262),(577,36573732668491525385429012),(579,833232458899841048),(584,102262635290665),(595,76170739305850548406550620),(596,4538331434430450860052),(597,12913270351230808047702),(598,121510733455456),(599,2250633395127130955784),(600,828754700681248808),(601,8412706206638304034844),(602,14295719964),(603,121510330736736),(604,36574175444392491486617625),(605,8412706197842211012636),(606,1135028616427888665),(607,9298154428528259072097),(608,20106683056931585618403839920205651984),(609,343040019959445603673264494712269998055440),(610,20272998828068184296899071606908272646),(611,1393962650317601929158577732049080763629568006),(612,14295695388),(613,125358621261924),(614,508946892819054609),(615,125356674416724),(620,508966138500743215),(621,68912941132607815065870361),(623,65798935942198582099328728664627085318),(638,418868302396465174),(644,3837377653436489867269),(647,1783483732595408962),(654,125351573872676),(656,563005485268770861),(663,1393962649985234075551967863123984768374456324),(665,20771479608898340474292981569543094278),(666,4612154448316991873053),(673,1108016357062533159),(677,463926292661215268),(680,92366560895079),(681,132507057823788),(693,563012082740863017),(697,1765436344710070278),(700,36574175462412935766548486),(703,1126018118638256230),(704,170158465473180467546736421825231422799876),(725,1841997538375368710),(726,132506520862933),(728,1769972933713297474),(735,120409073926299),(736,9298154425226368270433),(741,132502493880422),(743,118761551495316),(747,1806001730732261442),(750,20106865618433522736583306499892387846),(752,1751958535203815490),(758,990910679573217442),(759,4169432557562143907857),(760,973055026870090689722576289828),(761,9335160489622052815001),(774,1801473389945520156),(780,990909026882715794),(786,118761685925947),(788,262470491963644309505084358662),(789,215508507033606),(791,16617074130405028361817667588107321348),(810,2474733778134237263694490285244422),(815,18777536198219979028368010200595283974),(822,4169401060404647665689),(828,153825742628452979832212521878988984991748),(832,19948788832312304915841028),(834,2292167330179986874268293307432966),(835,14462796846272228753414),(836,4612194980716792684564),(837,68727060521005),(838,262473817026188621641226010630),(839,14499438098204019703812),(841,1825580282690812405835944039596036),(842,14647012050793696116740),(844,14811038588914364519153670),(845,19949157798725024617799689),(846,563017027590397978),(848,250093812170479058620862603270),(853,3219725),(854,163427127280061229828849844228),(855,30529029805961730265759748),(860,20771479596515615055783863879001645062),(861,10219793473103403728900),(866,3350807),(868,3219739),(875,3318049),(878,3252517),(879,3285285),(881,3350821),(883,3252519),(885,3186987),(886,4169450606599229218833),(887,262470491963644302907209203716),(888,3285291),(891,4027015210),(897,3219773),(901,3350845),(902,401136700218132736694684876804),(905,3252549),(907,3252551),(910,277332120402588647808542720046),(911,563017031214604365),(912,138555110064225),(913,117109331001368),(922,2150158270166174178968100162125830),(923,307041169708493863709141647388),(926,117108189233176),(928,250093207523047748132936032262),(930,277330608654923735874344075280),(933,10872832072),(936,92369849565224),(937,163425918354255128197714804740),(940,125355198398564),(941,163421989345381918547839754260),(942,170159794904020160678759371092746716782598),(945,117658617004118),(949,116559105376340),(951,14610330273066020192322),(956,136350314676344),(957,1393961288523459313615863402395026034520170502),(963,14499519186090680950788),(965,89070643593240),(967,1463728159052103746),(971,1130520068394278996),(973,10604380207),(977,14228332628),(985,138549337931900),(991,68726724976669),(1003,3911146645022183063623),(1007,68725584125981),(1009,53328394526740),(1016,116559574630424),(1022,68726255099933),(1030,68725986664477),(1038,4464607518428148457545),(1043,102265454215226),(1051,299614134230816770507564883974),(1053,12483231802),(1056,3984965149813551734820),(1057,18777536198217863039293849016153014278),(1058,1053962173800874068),(1059,37783396483985288355938324),(1061,120960574849172),(1067,549494685379813411),(1068,66498742218951368842371113),(1069,166075409377125679356970471615141194547204),(1075,586854309194414905551309930596),(1077,1053963823134769180),(1087,131956697145449),(1088,6166129849513229754007018300112904),(1090,828755244061261848),(1092,6174711875),(1093,9335169522662313492508),(1097,139104060407995),(1111,770107),(1130,2023608),(1131,508960089374457885),(1133,508963939410526255),(1134,47834259308569),(1141,1876077),(1143,1458197),(1144,16980517093),(1150,97862373548040),(1156,563003286043754525),(1161,68725181472797),(1163,495453140528414761),(1164,12349284424),(1168,1139545959749345443),(1169,136903493476536),(1170,14295695507),(1177,1507491),(1179,1335444),(1182,1532088),(1183,139104060407956),(1184,97318121373740),(1186,1253523),(1189,436895897662758932),(1192,544992186539212836),(1197,302091223419751159163781742658),(1201,7583686697),(1204,483350),(1211,8389492796),(1213,544994935452770340),(1215,563017031214735420),(1216,1532057),(1221,409607),(1222,56629009989673),(1223,138554572218465),(1224,554002134774620196),(1225,328785314464317460),(1226,3837251568591855493145),(1227,454916894383251476),(1228,3837138964855463813125),(1230,247607956756579826726766428164),(1234,3578997135614385790996),(1235,454914145604149268),(1236,454911396825079828),(1239,4169419070954866581540),(1241,486445391383535689),(1243,508960090381426720),(1244,3726625148992582090772),(1246,3579051196402905620505),(1247,15302434957),(1248,1458345),(1249,50583374045204),(1252,47832916967449),(1253,544758000333760900841534439432),(1254,563003286043729945),(1256,1031443625975152818),(1258,982954919004692093313122091012),(1259,463926292795432998),(1263,67626139820052),(1264,436900844995321877),(1265,454910297112125460),(1267,1728660),(1268,3837359656632314044433),(1269,14361993223),(1271,1532052),(1272,1384596),(1273,563017030140657693),(1274,68725986779165),(1278,47830433693704),(1279,8389378110),(1281,8389361724),(1283,436900845800628241),(1291,62129320009769),(1301,262472003526792244405626601478),(1302,8389492828),(1305,68726725288027),(1307,563017030879158357),(1310,1080989263015518249),(1311,3726625148994528288776),(1318,563000536660934676),(1320,60480052568105),(1321,62129320009766),(1328,3355828265),(1329,3959808041),(1331,1876180),(1332,3763523139640452431888),(1336,4612235519711112863829),(1337,414377899861417989),(1341,1117021365079736440),(1342,14610226646838981910546),(1343,67077793439806),(1345,4169401049959085973529),(1351,137455463973027),(1352,1067415241073754160),(1364,16912900220),(1367,391853302507315220),(1369,1116981778029936668),(1370,436871705521192977),(1371,1507349),(1374,50583239335955),(1377,46730989215763),(1380,4169401032363879833612),(1381,262472608284849956899566780422),(1386,4169432559761368489989),(1388,34155991781797499349868585),(1392,436895898602283033),(1396,1677885447),(1397,1080992568060772464),(1402,508965588745101360),(1403,53332421550100),(1404,508965588745101348),(1406,67077793439838),(1407,1053962173263708200),(1413,837758601132458012),(1414,328785314866995220),(1415,486447590608248900),(1416,7583785007),(1419,6510043167),(1420,16911982642),(1427,427859558866821140),(1429,20272998828069695527951564486786695198),(1432,5704802324),(1436,279807999890746491212096733190),(1439,53332488216599),(1440,481942341511651369),(1450,2147688455),(1452,53332421550112),(1453,1523779),(1459,16979460168),(1462,486445941138989091),(1463,184663529318678545),(1471,3959676953),(1472,16912646268),(1474,16644464760),(1476,3837377657284981891077),(1480,468400752545832995),(1481,8052374124126931631161220175904774),(1483,116560581771348),(1485,92367097831529),(1488,8449171795641484419092),(1490,9150611997834485768276),(1491,3984965149814021595204),(1493,483366),(1501,184665178854596613),(1509,959368986084155450),(1516,4169419077551936348201),(1517,53332152926233),(1519,4169459613248057319446),(1530,508966138433773641),(1532,68727060914236),(1533,527425930801901020290755633188),(1534,4612172464368527310916),(1536,101166881431585),(1539,68725584134173),(1540,68725987041340),(1541,14295646361),(1542,1384469),(1543,101166882299963),(1546,118780098020886115820675078),(1548,417813),(1549,81915763957768),(1553,138002401026172),(1555,463918595274227737),(1556,53332622581777),(1558,68725315715103),(1562,508966138500227081),(1563,14228693133),(1566,16174620838),(1570,436893148413927445),(1571,53332421115933),(1572,486445941139071012),(1575,68726658211900),(1576,563009333223923732),(1579,1031393040654835732),(1580,9335169524312118607992),(1585,68725986787357),(1587,68726724976685),(1588,68727060865116),(1589,67076719362079),(1591,10404391531424638001170),(1594,7584145467),(1595,136903425753172),(1596,16711123056),(1597,139100973129882),(1598,1026909785482362908),(1600,68727060881470),(1601,563003285104205849),(1604,3837359656632179630088),(1605,15368953916),(1608,3726679198787327729689),(1609,4169459613798752444461),(1612,1531925),(1619,129205167079599),(1621,436871705521209361),(1625,4464598510128509558804),(1629,2292187140848167779548963253985286),(1631,3837377677625947004933),(1633,12550865044),(1638,3800358068347996520473),(1644,16711491747),(1645,1384611),(1646,16644210808),(1647,563009333559263261),(1653,1532073),(1654,17282033001073361610727133560252383248),(1657,3837377684775725506565),(1661,139104731414715),(1664,9261296970277437530260),(1666,507911),(1667,12550864917),(1668,4169419070954866581545),(1676,279802861439459256778939826182),(1677,2292135137391735948499672895717382),(1689,116559575195732),(1691,136347495235608),(1699,6510305342),(1707,2271870063785038429046003443376148),(1710,277332120513269112250800029742),(1714,6899838970221339934748),(1720,563017030409297997),(1721,68726658211932),(1723,1134996176539451420),(1726,8412557552662201335836),(1727,138550814146618),(1731,101165270777880),(1732,60480119693379),(1733,125356674793572),(1736,842265492248133660),(1737,15052975561944064507934),(1739,59380608049219),(1743,153824911860955611539708907908704589971462),(1747,237708971094869580593655521284),(1754,4464620998986635198472),(1757,1507386),(1759,57181517660167),(1763,120960776315028),(1764,1130532163022184611),(1765,9261296970277639069883),(1768,463910896545333273),(1770,1080981019430133872),(1774,1135008272039772188),(1775,57179973951495),(1777,1130529414847176891),(1780,1108014715043799218),(1781,1117009816449097848),(1783,136353737015324),(1784,5838954521),(1789,101165337886748),(1791,116560581263418),(1792,563005484933161020),(1795,562997787881611289),(1796,1116993873530257436),(1799,50583642480660),(1801,76166901865147813826109465),(1806,47833453608979),(1810,7822248247451693252636),(1818,14295720083),(1825,4612231016111485255716),(1833,954852191444303900),(1851,31435650392684366317953041),(1852,36574027762346912140042265),(1863,68726724861981),(1864,563012082606972957),(1866,68725651234845),(1869,17044376592404)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2438522 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c204fce350eb1 0x1c6051864f0e42 0x2282069c66d10e5 0x18cc1558a3704ae) (w 0x1c44bb8305075e 0xa141208628824f 0x1bbc0798caa82f3 0x135426241818c52)) (q (w 0x6020c3c6330912 0x5e60bc89991722 0x9fc0f082551725 0x61a0bcc50f02f2) (w 0x64c0bc8c091cf2 0x49c2d38593075e 0xb4c3ff88550f2a 0x17d405188c500e6))) (q (q (w 0x2dfc0bc412780e2 0x302463384990b26 0x18e442a87950cba 0x49c41a83af0602) (w 0x1c403982d30ffe 0x6de1d78070824f 0x121424e80990965 0x90a04cc977145a)) (q (w 0x105c03f41bb937e 0x212c25e82bc83df 0x269413242418c9e 0x161c0dd8241018e) (w 0x7bc10340998132 0xf8c27c41bb8d02 0x8b40dd82418336 0x264450849514e6)))) (q (q (q (w 0x21543ca8873009a 0x49c0c982990bea 0x6dc03882d30ffe 0x136a038c0730656) (w 0xc94038412794d2 0x1cc16981a300e6 0x1f02038c0a3118a 0x1d62039c07102ba)) (q (w 0x1f0403980dd00f6 0x125c267407180e2 0x3760cb83aa80e7 0x8d4310856f10cd) (w 0x32449f82bd0dde 0x2eec5c880dd018e 0x1ffc0cb8a3d050e 0x1cc16a82d30f82))) (q (q (w 0x125c24d848b1142 0x231442a8795090a 0x230c03888c70146 0xb544a28d8a80e7) (w 0x57406987c082bb 0x231c33f88c300e6 0x132c236407380e2 0xb4c1c589f1056e)) (q (w 0x3cc4ce820281a7 0x1d6c087828303c2 0x2eec0d88937018e 0x42608480468347) (w 0x44c20580f9024d 0x298c06e80c90212 0x65c5dd831116fe 0x2e6c0ae87c10ffe))))) (q (q (q (q (w 0x2314461807301a6 0x3763ca88550146 0x68c06e809f1069 0x21543ca83551142) (w 0x1ffc0ae87c1032e 0x1cc46180d31736 0x231c33f80a3118a 0x1c423e407380e2)) (q (w 0xb4c66d83ac813f 0x18bc1e4899281a7 0x1ffc4b188c281bb 0x42604f807301a6) (w 0x35f418682211069 0x15cc06e870315aa 0xab43f18ab50212 0x31f43e088a10362))) (q (q (w 0x92406380e504ca 0x230c03888550f2a 0x1cc06987ff147a 0xc7c05188c5013e) (w 0xbf2038c071118e 0x8942e040738562 0x5a406d85c0813f 0xbd411282510072)) (q (w 0x69419782950262 0x12fc04f829081a7 0x5b401c81370266 0x33cc2c0403980ca) (w 0x75a04fc60f07f2 0x8c28185e10db6 0x32cc28f8517161e 0xb8a06dc3470ac2)))) (q (q (q (w 0x2c253856f0b2e 0xd1c3d2840f090a 0x1f22005c87b00e2 0x6a440240dd863e) (w 0x128c2ca824a8213 0x4c66848878824f 0x145a0aec4a51c01 0x156c2ca88470d42)) (q (w 0x68e182821682d3 0x6a605182df0f8d 0x52e07c814b13f9 0x1a220dbc5630a69) (w 0x40a0f0c4a301a2 0x4cc3c541038706 0x1ac5b78744842f 0x3444de81e1082a))) (q (q (w 0x12740cb84f91ae6 0x8d63c7835283c3 0x13e46b983a517f9 0x130408942499466) (w 0x2b2125c563009a 0x7dc0f9406980d2 0x7ce121814500ca 0x13620fbc34d174d)) (q (w 0xd9c53487170ede 0xbe420383750092 0x9462ad834707c2 0xbe45d3849301b5) (w 0x4c38640db868e 0x1f8c09f4013802a 0x168c1828cde827f 0xa0e06f839c84ff)))))) (q (q (q (q (q (w 0xa1600c80d711a9 0x1eec148c26513e1 0x125c0cc887a8563 0x23420ccc8650f4a) (w 0x21ea171c8d30d06 0x2d040bc42fd8e82 0xb261648844863b 0x4bc1f383090edd)) (q (w 0x43c07983c90d2a 0x66c1e4813e825f 0xb4c177412f825e 0x1aba09fc0a30212) (w 0xc2662485191316 0x2f21a6c9450ea1 0xd763e480bd85aa 0x8b464483c90ea5))) (q (q (w 0xd1c3a0804d0396 0xda643d8cbf14c6 0x1d4a1b8c2651701 0x7e4432821d0986) (w 0x130c08743758ac6 0xe062b181f9156a 0x2c3a0adc15b05e9 0xe0e31485730f0e)) (q (w 0xac603082b10f55 0xaf21c5c3470141 0xb4c109439d8736 0xeae06f8b96874b) (w 0x18c0a980b118dd 0xfac39486ab0d92 0x43c59f82490b42 0x3a545dd89a5156a)))) (q (q (q (w 0x320c0cb8909093a 0x118445340638ac6 0x54e33f88ce8163 0x18aa124c0b30a1d) (w 0x16940fb43ad8b62 0x17942bd41f78926 0x4962bb81248787 0xb8a1e4c52100e1)) (q (w 0x2acc1db43e38cfe 0xf9e1e483e2876f 0xb8434184b5114d 0x193c34183e712ee) (w 0x1ff41f180710b46 0x233a170c07107c6 0x319c23143e398f2 0x193c2d1817b04ca))) (q (q (w 0x233c16b807107c6 0xb841f143e785c2 0x1c72170c3e7101a 0xc5453180bf1a8e) (w 0xf9e33f87c887c7 0x4b456143eb80c2 0x175c37786cd025b 0x1c42a5887a8817)) (q (w 0x278c1fc81e6882b 0x2bdc20a887b1366 0x152427f8dbf018e 0x19fc43282e100e2) (w 0x105633f841483cf 0x74420bc3a5057d 0x19fc0f384150833 0x79e1f5810500e2))))) (q (q (q (q (w 0x172c403848310f5 0xb8403880c71aee 0x105a0f3c1e70cfe 0x41403882fd0cfe) (w 0x79c1f5867f0f4a 0x1c433f81e70832 0xe920f3c3eb020a 0xd3c15c887b1ba2)) (q (w 0x4144a883410862 0x1c401b88b50802 0x13419189ca85fb 0x37a443d886b0647) (w 0x130c4b4883d0556 0x105c0fc85630392 0x106417e84330326 0x99401b88b50802))) (q (q (w 0x4140f3867f1152 0x79e170807107d6 0x9943dd41f98792 0xd3e4f882fd81ca) (w 0x7e41e4c0610f75 0x1ef42008bfa87d7 0x10643d580370ac6 0xbf41a783eb00c2)) (q (w 0x79c2d1864f05c2 0xeaa1a7c1f900e2 0x27c416981f904ca 0x126405a831c8757) (w 0x1e243fc8a2d0912 0x31c1328ba51092 0x18cc03885a30c5a 0x262c0bc40b585c2)))) (q (q (q (w 0x168c2b18b411892 0x12640c9851d0426 0x2d420c8a2d0912 0x7e41a781050756) (w 0x1c40f3864f0b46 0x125c6ab417985c2 0x6620f3c0d1032e 0x5e417080710cfe)) (q (w 0xc1424b8a028333 0x2fa0ccc1790332 0xa8418a86f7024a 0x336c1cd89f0824b) (w 0xc7616a84b083f3 0x100422986251afd 0xdc33f88a9116a 0x66417083e705aa))) (q (q (w 0x49617f8124869f 0xaac32389210741 0xace16982b285ff 0x66433f83a19152) (w 0xeae33f88a88333 0x36fc0f2808b07b1 0x201a1f5c54909fe 0x92c43d44158cfe)) (q (w 0x19fc0e4807110ca 0x66420a81d10ac6 0xb84038834f032e 0x9fc038419982f2) (w 0x2aa0bcc1790332 0x6660bc82e10202 0x22c4200832310ed 0x99422c80370326))))))) (q (q (q (q (q (q (w 0x21da191c3b90156 0xee43e2885d0496 0x724191819700e2 0x21fc46881990f8a) (w 0x5e403883b903a2 0x1004129424b85c2 0x1f1413f80b517f6 0x103c12585a30332)) (q (w 0xee40d680ab03a2 0x1c4170817910fe 0x23420bcc3af016b 0x66605a8179063e) (w 0x29a438a8c151619 0x2d409e41ad86ce 0x32c0b7413d82f2 0x4f40db8179016a))) (q (q (w 0x1c40cc81790772 0xb4c49983b6816b 0x324469b413d8212 0x229c43c8071027a) (w 0x1c20b7c8d3063e 0x229c0b780b50262 0x18cc122813c8263 0x4c603888a70262)) (q (w 0x4c20b7c62b13fd 0x2d403888a71a12 0x5e614d813190f2 0x2d42fa83c715b2) (w 0x234c18f807110f2 0x21e410887c68333 0x20ec09882ab1816 0x6640bc82870586)))) (q (q (q (w 0xeec098c0b500e2 0x1c41f880b482f3 0x324466c8ddc8333 0xf445a84570f92) (w 0x1c40cc845d0cf6 0x5e4084813105ae 0x1d2a01ec13118ee 0xafa0bcccdb124a)) (q (w 0x19ec1594199847e 0xc9c0848131007a 0x1a2c123403d8262 0xf605a803d0262) (w 0x9b41ed8acb115d 0x298433985db0276 0x166431f82a1062a 0xf3c05a80710abe))) (q (q (w 0x1c45ec877f107e 0x4c416b80b5007a 0x1a1a01ec131064e 0x2be42f8865500f2) (w 0x9413681f71322 0x16642fa887f1b2e 0x1e601e8071016a 0x74405a803d0af2)) (q (w 0x7c6d3413180e2 0x82428f838d186a 0x16642bc83e90276 0x74401e85f510fe) (w 0x7e05a828700e2 0x2b2c68c8c0109ed 0x251466d874a8277 0x30c0fb8124836f))))) (q (q (q (q (w 0x18418e807903aa 0x4140db87ef0eda 0x2d42fa887f00e2 0x367c0974125807a) (w 0xafc00c80c70326 0x940e681d50866 0x49401b8079009e 0x21fc1368d9703ee)) (q (w 0x1c42cc85f5007a 0x341c5744079816a 0xc43b282d10eea 0x1e443741b7805e) (w 0x49401e8037036e 0x2c441d8407985a6 0x140c49e88291756 0x640c9851904da))) (q (q (w 0x21fc03885990866 0xb4c05a803d0bea 0xf4038859912f6 0x178c64941b7816a) (w 0x645ad812f03ef 0xafc15b80c70c36 0x6dc0e681d5127a 0xf42fa887f00e2)) (q (w 0x4be3bf82d3016a 0x1e409781991139 0xf401b8cdb05a6 0x1e643d87f3024a) (w 0x4c401680311b69 0x49605a8287007a 0xb4c0bc407980f2 0xc7a098c7f3025f)))) (q (q (q (w 0x21ea03cc87b00f2 0xc41f44179863e 0x1c42cc84368333 0x2d401e85f510fe) (w 0x1b9c0f58254836f 0x7562b984810d1e 0x17d443f81f700e1 0x34ca0f5c0b5007a)) (q (w 0x7fc18e810503f2 0x166401e807905aa 0x1820fbc071016a 0x33b409d4209906e) (w 0x365c0db80370326 0x17fc2ed81eb04da 0xf443f860504fa 0x2d42cc83e10bea))) (q (q (w 0x7fc3f8813b80e2 0x2d42cc807905a6 0x7e2108c03d00e2 0x1e416982110276) (w 0x140c0e683968277 0x10c1bd41f98b32 0xdc0c98a6903aa 0x4ec0fc87ab1bbe)) (q (w 0x365c13681eb1bbe 0x1c42cc83e1036e 0x2d401e85f510fe 0x4ee18f81f700f2) (w 0x20f418a821500a5 0xb4c0ff83a080a7 0x1c42cc813b100e 0x4ee03c80b5007a)))))) (q (q (q (q (q (w 0x7444d78bd906e5 0xf403880790276 0x193c4c74079816a 0x2d44bf80708277) (w 0x1820dbc0790c66 0x6de03c81b7060a 0xa240e68af50815 0x3dc07984130612)) (q (w 0x7ac1a882c701f2 0x127c1808169156e 0x68c516897f091a 0x18cc3bf883f0f6a) (w 0xf443f80790276 0x2d42fa80710b32 0x6dc3f9886d05a6 0x654499882681ef))) (q (q (w 0x25fc1828301124a 0x18cc05a807105a6 0x3de3f980f700f2 0x9b41f081931085) (w 0x14ca0cac4890932 0x11ac30882a3054a 0x1c408586751392 0x68e03c8633016a)) (q (w 0x18042ff836d0475 0x166421f843d0cde 0x21fc03c863312fe 0xf403880b50bea) (w 0x3640e686ba83ab 0x183c1fe83a70a32 0x3e416381a303aa 0x7ac319897f060a)))) (q (q (q (w 0x1e407b8a2d032a 0x16642fa803d10fe 0x37fa06cc0b500e2 0x1c42cc868b03fe) (w 0x3dc03c80b5007a 0x99430c419585a6 0x121418289251266 0xb4c0ca8a2d12fe)) (q (w 0x18cc05a80710b32 0x5a43d5419580f2 0xd1c104848d093e 0x1fea0b4c76d0fde) (w 0x35c1d283f701b2 0x1fe40df82651816 0x1fb418282ab02d2 0x1db43458a2d12fe))) (q (q (w 0x166407b81950fde 0x193c05a803d00e2 0x7a06cc0790c66 0x4ec06c8d970eca) (w 0x166401e887f00f2 0x6dc05a85f500e2 0xdcc0cc8202803f 0x3646cb828703a2)) (q (w 0x166401e85f510fe 0x7a07bc071016a 0x6dc07b87bb1082 0x17d443f85990276) (w 0x74403c80b5007a 0x36200fc07101b2 0x7c2078373024a 0x1c405a803d01b2))))) (q (q (q (q (w 0xf61dd8878803f 0x59203cc4470591 0x36a05ac46705a6 0x1c42b0801f1b2e) (w 0xee433f887a81b3 0x1c40c889f081b7 0x19402a828c81ef 0x35dc12181450382)) (q (w 0x36464889f10b0e 0x36c07b867f0f92 0xee400f80711282 0x1561dc813f082a) (w 0x19623b818b0885 0x1561dc80550755 0x161c18181d91051 0x1843a58a370cba))) (q (q (w 0xa6424a863305b2 0xd1c1fa40d9803e 0x1c416e80d901b7 0x1d2a06cc0550772) (w 0x161c0f980df0b96 0x27c41698a2d03ce 0x7c14c84950f6a 0x36602a80d90772)) (q (w 0x1c406c8c0d134d 0x1fca06cc055092a 0x1c416a80db81b6 0x36a07bc0d900aa) (w 0x1c406c80f7074a 0x76206cc0550c9e 0xc0c516882f0b0e 0xac43b5849d0cba)))) (q (q (q (w 0x154319810505b2 0x7c06c82990ff2 0x179426340db8772 0x2074237844103d2) (w 0x18cc27f836113ae 0x3de07c80710ac2 0x20c315826f059d 0x16c44ad80491456)) (q (w 0x313c0ae8c070296 0x3e403886331406 0x50457e408381ee 0x7c27f85df1902) (w 0x1c42ad85950c66 0x24cc1818bca81ef 0x27c41698265127a 0x18cc038897f024b))) (q (q (w 0x308c0fa413b84b2 0x4ec18f82b28283 0x18cc00480ca8277 0x17d418f880700e2) (w 0x2752004c13b04b2 0x1304079848103a6 0x2ba45b789931d36 0x21ec4b188ef0ac6)) (q (w 0x24155831f10ca 0xc7c029413b80e2 0x4ee06580dd0276 0x4ec0a2c31f02bd) (w 0x3ee07d80fc8277 0xb3416782a50d59 0x40c4df825c81fb 0x3f2081c01f0856)))))))) (q (q (q (q (q (q (q (w 0xd2c72140fb81f6 0x40c1e580fb03a6 0x8940e381db099a 0xaac4b182bd0736) (w 0x1d943d787b502fa 0x53c5b68d9708ca 0x28b41818485029a 0x158c207801f12ee)) (q (w 0x4ec03885950012 0xa6145802881f7 0x294a07dc0fb0195 0x158c2ef897b03f6) (w 0x894081416580e2 0x40e00f818502fa 0x1344c980f30375 0x158c00f81ef1712))) (q (q (w 0xf34414416980e2 0x2e240818b5b02d2 0x2dbc5748e9b03de 0x158c00f8dc7018e) (w 0x5a43a5418580e2 0x1924008418b8662 0x2d6c0b488288323 0x3a6c0c580150322)) (q (w 0x31c0718b6f15d2 0x3a5425e82bd003e 0x61424284ad096e 0x2409d80fb0c9e) (w 0x21740b48876830b 0x2dbc5748e9b075e 0x12ba0c5c00901f6 0x20c4026808301f2)))) (q (q (q (w 0x1c72041c7751052 0x298c05f815d189e 0x20c18187df0622 0x3ec0c58c9916b6) (w 0x113c00480710276 0xc0c1104083830a 0x3ec1d787c48277 0x234a041c0cb0106)) (q (w 0x20c07dc0a3063e 0x616193824c82bb 0x44c0a581491405 0x113c45980f90222) (w 0x260048879009a 0x12b425b81910029 0x2421781031bd6 0x7c0d480a302fa))) (q (q (w 0x243df883a8013 0x32c0c280710b2a 0x26080815d0106 0x13fc2ef88db0875) (w 0x77a00ac01f00e2 0x270c03586ef0b62 0x20e748807080d7 0x42c57a828b0c55)) (q (w 0x32e03886ef0d1e 0x32a06ac0d50551 0x9d42cb82a70396 0x107c1a38837019a) (w 0x2f2081c0710ac6 0xb540388127063e 0x49e00483af0156 0x3a6c32a858916d9))))) (q (q (q (q (w 0x2ba403885630196 0x177c23c414996de 0x2ba474d84ab0caa 0x182c38b85b10e7e) (w 0x26a44f185890ede 0x156c5748b31106e 0x123c09380dd01a2 0x96403883470942)) (q (w 0x269c0bc414b82f2 0x37406880710296 0x165412c414b824e 0x52c2518071145a) (w 0x20dc0e586788297 0x32fc24781791372 0x52c2b18b3115d2 0x49c06e80d100e2))) (q (q (w 0x5741fc83ec82bb 0x278c1be845b0396 0x1344dc89a71966 0x2ba465f8179068e) (w 0x52c2b18b3116de 0x49c06e80d100e2 0x62e634807082bb 0x2c9a041c08302b9)) (q (w 0x1ac595895b031e 0x222470789a70d5e 0x3445748e07157a 0x28b42d0858f0c66) (w 0x52c2b18083083e 0x1ae0ae84a300e2 0x1d943da80cd0379 0x168420f806b0f62)))) (q (q (q (w 0x158c0ae84a3145a 0x1ae03881270296 0x22944bf83031bfd 0x1fe403882d3075e) (w 0x2418f88a90c66 0x2124232408380d6 0x28b43dd814d029e 0x204041856316da)) (q (w 0x2294319807112fe 0x2418f88a9075e 0xc0c417898100d6 0xebc452807112fe) (w 0x2418f88a90c66 0x29fc118406b80d6 0x31c6bb830f0952 0x97c4f882d3065e))) (q (q (w 0x21c00f8865100e 0x241d780ab00d6 0x215c1154083863e 0x156c6cb86331622) (w 0x104441480710b2a 0x2ba442380f706a2 0x1c455b859503fe 0x1c42ca81ff0f6a)) (q (w 0x15ec01381b4824f 0x140457c8b0f0bb6 0x1c1438386dd0bae 0x52e0388d97003e) (w 0x52c18382e5024d 0x156c2ca848d093e 0x18cc038897f003e 0x2fc079812a824f)))))) (q (q (q (q (q (w 0x37c45bf8969115e 0xc1c6cb812701ae 0x28b4246849f0296 0x7c035855b0b2a) (w 0x20c319807112fe 0x7b2041c06b00c2 0x83403881db14a6 0x20e041825881af)) (q (w 0x2dfc05f81dd04d5 0x25a45d583150542 0xfbc55e87a5107a 0x2400f8155090a) (w 0x158c06e8cbf00d6 0x137a093c0710106 0xf9422581ad0d2a 0x28fc116837d0bfa))) (q (q (w 0x16242cb8347009a 0x50603381408257 0x158c65f812b02f1 0x20c038896302c2) (w 0x31c65981788257 0x504038808702da 0x2db4005801f00d6 0x158c65f806b0256)) (q (w 0xc7c3d280710106 0x3740358087024e 0x2c18f88648017 0x37603580608017) (w 0xc64178400b8016 0x57a093c969062a 0x2c00483430016 0x1bc410c85d68017)))) (q (q (q (w 0x7c306801f00e2 0x4ac06e88588257 0x365c5b68485091a 0x242ca897f145a) (w 0x158c6b8806b010e 0x2c31980710106 0x241d780aa8017 0x1454297400b8016)) (q (w 0x20e2b181d30a22 0x37c07b82310ed5 0xebc4f882d3114a 0x7c12f806b0f12) (w 0x2c3fc831f1152 0x4cc3b540f78012 0xfbc02f414d82ce 0xebc040414f810e))) (q (q (w 0x22a402f8485145a 0x240058087029e 0x2b202fc0f700d6 0x1e5c49e80670652) (w 0x532033c22500e6 0x1214039c0671ca6 0x22a41d78081145a 0x21c00f805f063e)) (q (w 0x37403580090016 0x1c42ca81848017 0x2c07d405f8016 0x18cc02f865880d7) (w 0x1ae202fc06b0946 0x35c5594081813e 0x201412f89f105a6 0x2c0c2805f003e))))) (q (q (q (q (w 0xd1c2af808080bf 0x21e40388c69091a 0x1e8443087c700be 0x28c005806b030a) (w 0x241d4800b05be 0x840ce40098016 0x175c36b84d516b2 0x2424a87070e12)) (q (w 0xc1c18883e28017 0x163c538801f0016 0x222432e8a2d0b42 0x1c4319849500b2) (w 0x29c3a2400b8012 0x244f08c4509aa 0x262c1ea82cc8043 0x2bdc20d86130036))) (q (q (w 0x41404e801b9112 0x16451685a10b1e 0x3342b1841f0c66 0x2c004849500e2) (w 0x6a02fc2df020a 0x29c406c406b8042 0x18cc207800900e2 0x107202fc05f0103)) (q (w 0x15941c5409d89aa 0x2184040807110f2 0x20204fc0090f42 0xc5c183400b8016) (w 0x39dc1fd8acb0e16 0xe2c0418187098a 0x18cc32e8a71003e 0x158c51685a10b1e)))) (q (q (q (w 0x2424a80711112 0xbe42d840838102 0x81444085150df2 0xb4018806f00ee) (w 0x1974538800b0106 0x28b42d0858f0c66 0x1c404088890ac6 0x1aa005c009092a)) (q (w 0x16842c7865d14e2 0x33406a863300b2 0x1d9405085150716 0x1c42b18a2d1112) (w 0x2c00484950102 0x27c444800b03c2 0x204004849500e2 0xaf2005c0a300be))) (q (q (w 0x562016c2ab07e6 0x351c0ee80f307ba 0x2eac4b480bf0216 0xa845308311003e) (w 0x2431f831518d6 0xcac4998e0880bf 0x20ec02f848502aa 0x1e84430813f005a)) (q (w 0x41400f840f0016 0x2c46981530352 0x1c46488878805b 0x28c0d48009005a) (w 0x17e0058094805b 0x1ef2035c0c7051d 0x6600c80818866 0x240388037142e))))))) (q (q (q (q (q (q (w 0xb402f806b0107 0xb540728cc280d7 0x25403d8826812b 0xa8c07f407b8152) (w 0x17c4360409f83ba 0x2862ad809f0396 0x28406580950ee9 0x265c57b807b006e)) (q (w 0x20c03582a91662 0xb403880090ab6 0x1bac380406b80be 0x8e4176821b061a) (w 0x7742ed84d502ee 0x2fc457831512d2 0x7c01b82a11756 0xb4588863f0016))) (q (q (w 0x37ea035c06b0012 0xb4c442407b85aa 0x1ae035807b0f56 0xdfa03dc9330699) (w 0xc5453f80610102 0x17c038806b0c7e 0x1ae0168009006e 0x24cc4a281030e95)) (q (w 0x1ac24b888905aa 0x1dd2040c02d0012 0x10cc16a89330be6 0x1e944f5803305a2) (w 0x2c040802f0062 0x20404187c88103 0x36ea040c02d0016 0x165c2d8409585aa)))) (q (q (q (w 0x1a642b98af50cbe 0x9404a8b11162e 0x125c0448889003e 0x1c4004855b00d6) (w 0x30a035c081005a 0x1ac017803105a2 0xa143e4406b8102 0x1ae005808100d6)) (q (w 0x1a0434a876f0dd9 0x2060ee800900e2 0xbec08686cd025a 0x1ac65f819312c6) (w 0xb4038855b004a 0x3cc04040a18012 0x1ac65f8bab12d2 0x242ad8b17004a))) (q (q (w 0x522040c02d00e2 0x65c06888d713be 0x2040508497019a 0x156c0358cbf004a) (w 0x20601680710012 0x2045ad8c991661 0x2ba460c898a8103 0x3642040c06b0102)) (q (w 0x33ac6b240a18446 0x336c58540a18142 0x7c05087ed13e2 0x9443f940a78102) (w 0x204035803718ea 0xb40388009162e 0x17642ef81c4815b 0x2fc5d5861b067a))))) (q (q (q (q (w 0x27c466d82b701be 0x29e05380ad05a6 0x195418d869915e9 0x2ce43398081003e) (w 0xb4038855b004a 0x277c46b80590012 0x125c0cb80d10112 0x960358009014e)) (q (w 0xcdc5ad8ae10141 0x2040358009003e 0x2ba406880a08113 0xbc01882d10eea) (w 0x1ac00f8089004a 0x5a443d40258102 0xb40c98c99156a 0x103c004802500aa))) (q (q (w 0xda441e40318016 0x1c42b1805f0062 0x103c005802500aa 0xdda016c02d0012) (w 0xc6012800b0cfe 0x19fc3ce402d805a 0x2c012802d0f4a 0x384c005835c805b)) (q (w 0x240058055005a 0xb6018840f004a 0xb4432867f10b9 0x346a005c00b004a) (w 0x1bb40958b17062a 0x258c1ab8b6d1466 0x18cc2b1859512fe 0x175a012c0710012)))) (q (q (q (w 0x16843838703013a 0x19745168d73060e 0x18cc004801f00e2 0xb42d083e2805b) (w 0x1c40048a2d1ae6 0x9dc0d54031804a 0x1214018405588aa 0x2eac22480be80bf)) (q (w 0x122424c82170f5e 0xd044df816b0062 0x99449b805f1096 0x1843dd87c9004a) (w 0x6a42b180090016 0x4043b2405f80e2 0x17e005805f0f12 0x2406d85f50e41))) (q (q (w 0x2c02f82b080d7 0x2c63b88a680bf 0x2c1e440818c9e 0xd9c1a281508113) (w 0xf84038837b080e 0x1874113409d8012 0x5b44df829d0862 0x116400f81a501ce)) (q (w 0x10cc1bf803e814f 0xdc13487bd0356 0x29c02e800d0cd2 0x193c0d4808908b2) (w 0x7c004807100be 0x34c01c8320807f 0x20bc14c82fd05aa 0x1ac0b08311114a)))))) (q (q (q (q (q (w 0x1eec0d281a90c5a 0xe600f800b0012 0xfc0738311051d 0x2c158803f0072) (w 0x2c18881468073 0x2c1588039007e 0xe405380888073 0x1f140b082b080bb)) (q (w 0xe40d4805d0cfe 0xea201cc03f0016 0x56c12d403f8016 0xa54190808d0252) (w 0x337202ec1a1034e 0xfe01f82650146 0x1cc155832b1c49 0x17e005801f00ce))) (q (q (w 0x7742bb834b024d 0x2eac1f1844910da 0x17c41782a1017e 0xc424284890932) (w 0x22a401280710ac6 0x1ae004800b0f12 0x119c268866f020d 0x33342f4807f1852)) (q (w 0x1ac0f283d914a2 0x7c0388563004a 0xdc44e87890c5a 0xe408280090326) (w 0xef2035c00b1152 0x1ce00f848502c6 0x1cc02f8c0f105d 0x1fe412f83a513e2)))) (q (q (q (w 0x7c00588a900d6 0xe4004803f020a 0x41e6812a80d7 0xecc1ab8b6d0dda) (w 0x18cc2ca897f004a 0x9603880090ac6 0x59c09989370c31 0x4cc0f8861880e7)) (q (w 0x111409482f504f6 0x174046832100ae 0x24c03981a1034e 0x1e741b5801280bb) (w 0x14003806f00ee 0x115413b80310002 0x64c00f805d090a 0x601c80250012))) (q (q (w 0x6840d3879b14d1 0x13404c83791912 0x121442583411052 0x20e43ba82990062) (w 0xdc2b1801f0002 0x9403880090326 0x74c28c40018072 0x1dec2c785010d26)) (q (w 0x34140ee80f30eba 0x25a44578a631a8e 0x7c18a80bf1756 0x1c400481930ac6) (w 0x141328000800b 0x1bba000c039004a 0xb40e584890932 0x142412a845f0bca))))) (q (q (q (q (w 0x79452883eb0066 0x158c01b80010622 0x601c80710012 0x17422a827715fd) (w 0x8d2002c3b906d6 0x34140a184ef012e 0x2c444578c810216 0xd5c0a58307062a)) (q (w 0x16544bf818b0766 0x18cc005801f0ab6 0x240388193006e 0x22bc137875c800f) (w 0x4e00480bf1756 0x960388d73005a 0x3cc11c80b314f9 0x25a4009857701c2))) (q (q (w 0x18cc00582a1017e 0x452009c0090326 0x13bc0b740238046 0x43a018c0090336) (w 0x12019c0b3015e 0x27c43f6400593e2 0x12240098265000a 0x1c004801f004a)) (q (w 0x44a002c0390002 0xd4c1738951003a 0x2401b800b06c6 0x2542003c0710a92) (w 0x1c1a580430046 0x185415182a50d2a 0x1c4c38b80310066 0x2c2eb850f0b62)))) (q (q (q (w 0x1c427f80370c66 0x1e00484990912 0x75c18386df0e0d 0x47429b80bf0372) (w 0x313c2f283c312f6 0x13fc319801f0b1e 0x922009c0710a92 0xc544b483df1a8e)) (q (w 0x1c516802d0b42 0x2c00284ff0026 0x2403880390002 0x14148876c800b) (w 0x13c408940018002 0x134644837d0986 0x1214425887b0682 0x1603885630012))) (q (q (w 0x130c1ba81d31ced 0x158c004896901e6 0x70c0b5400780e2 0xaac3d9813305d2) (w 0x14003883d0282 0x9941598937082e 0x41400f800b0012 0xe401f806b0002)) (q (w 0x212c19584ba8003 0x1622c82650992 0xabc3b540078002 0x2c16982b719b6) (w 0x1e00580070ff2 0x1dd441c85dd1051 0x3572009c0710012 0x2fc53183a309aa))))))))) (q (q (q (q (q (q (q (q (w 0x1c57588af0622 0x1cdc65d401d8012 0x2c45780bf09aa 0x16242cb80090c9e) (w 0xbc4b4402380e2 0x4c00e8023004b 0x224c33486430c8a 0x19fc01c80070b0e)) (q (w 0x20e2009c00108b2 0x20a200ec0571126 0x258c0c98a691506 0x1bb40b284b5006e) (w 0x422c867f003a 0xe403880070ac6 0xe3a00ec0130012 0x21dc1a0844d009a))) (q (q (w 0x99442584d101de 0xc444b484010866 0x1c2b180f5115e 0x116433f803900e2) (w 0xd7a011c01d0002 0xa844b484d501e6 0x2c5c31f88af062a 0x15cc381830d0012)) (q (w 0x7c0118b110dda 0x158c00980010c9e 0x2400e8025162e 0x4e01c800700e2) (w 0xaac03c82e90ed5 0x2c00f806700be 0x42c0ab886c803b 0x20bc457831509aa)))) (q (q (q (w 0x2ac0f18963003a 0x158c000864f0756 0xe403881930f12 0x4c0058009006e) (w 0x140404007800e 0x272000c001000e 0x12d45ad4005986a 0x6000800b1092)) (q (w 0x18cc32e81250fe5 0x1e0008009093a 0x1eac4f885cb0735 0x2d5412789cc8027) (w 0x13e451683d70b1e 0xee40098197000e 0x12740c5863300e2 0x82003c0010012))) (q (q (w 0x32437781cb04c6 0x13e45aa8c4700b2 0x7c0cb80631776 0x12740c586330016) (w 0x240008c630ac6 0x1141bc401380e2 0x27c1b386ef0d1a 0xfec28786c50e2e)) (q (w 0x1ed402c847b09aa 0xa640ec878b0152 0x1f143b287af006e 0x161c2c785a10026) (w 0x1c2b189f5145a 0x62c3198071003e 0x1e0008009093a 0x6cc08a80cf03ad))))) (q (q (q (q (w 0xd4c29c809b0a36 0x2c00f87d70e8a 0x40cb807109fe 0x1b8c28787130012) (w 0x2424623824f07f6 0x62c319819709f2 0x246df8001093a 0x76038854909fe)) (q (w 0x318c00e81250f55 0xe7200ec0090002 0x1ebc14c81d90556 0x168400e80130f8a) (w 0x27d451685870b1e 0x62c038801f000e 0x1e0008009093a 0x1fe404d8c1b13e1))) (q (q (w 0x311c009824f0e8a 0x13e42c785a1139a 0x1e243dd8197145a 0x1c4005818b000e) (w 0x4004849d0c66 0x1a0426180fc800f 0xe0406380c9043a 0x201c0c985631776)) (q (w 0x1e943e481970566 0x400580071152 0x1952003c00900e2 0x19a404e86310092) (w 0xdc03885870b12 0x4004866d090a 0x2ce42ed80048027 0xee2002c0130bfe)))) (q (q (q (w 0x2401b867f009e 0x12009c0710a92 0xee446b813107c2 0x65c623867f10fe) (w 0x1600480370002 0x45418a8049022d 0x24f4063829f1796 0xb4c4f88933056e)) (q (w 0x760048001032e 0x161c24288930fd9 0x177c00a866d017e 0x4c00e84150772) (w 0x2d540c980050a92 0x240388001032e 0x1639e80070c9e 0x18a40c081dd0bdd))) (q (q (w 0x162437683828027 0x21dc4b188d70026 0x2eec2b1800b0326 0x40cb8c4716aa) (w 0x3c200ac00900e2 0x10cc50389e909a2 0x158c00f88b10376 0x26940648b551776)) (q (w 0x65c026811301de 0x1c40c980370002 0x2db4065401d8012 0x158c00e88d70bba) (w 0x65c6238b551776 0x2403889a50192 0x269406389e70002 0x24000867f002a)))))) (q (q (q (q (q (w 0x1c401b83d8802b 0xaac100401d8012 0x20e4010cccd08be 0x19fc18881e5003a) (w 0x65c5aa801503c6 0x1c400280070002 0xf9c3e240158012 0x193c00280150106)) (q (w 0x11b415b4005800e 0x5600082d313e2 0x17fc37683e10705 0x258c00985db0b12) (w 0x311c00a87f91776 0x229443f819311ae 0x1e243dd81970756 0x1c4000800b000a))) (q (q (w 0x16003864f0012 0x2c3d140078202 0x1fba002c007000a 0x15841bc804d19d6) (w 0x14199833500e2 0x145ad8005107e 0x1c08087b0800f 0x1600580051092)) (q (w 0x35cc34682a310b5 0x311c4e680c9054e 0x2c4d28bbb031a 0x12743198071032e) (w 0xf4a003c0090002 0x1de40ec857f0c96 0x7c14c82ab0146 0x31a44678e35000a)))) (q (q (q (w 0xb6c459849d00e2 0x140d480090002 0x2400083b50146 0x2e441d4013800a) (w 0x14200843305fe 0x16fc1148a7a802b 0x7f4006801d856a 0xc3c32382ab18f6)) (q (w 0x22cc1898bdb1076 0x2400988d3002a 0x1400f80a30352 0x23c11e80688027) (w 0x1de434381d9044a 0x74c0e58e350d1e 0x95448b85e9000e 0x153427f81a90f42))) (q (q (w 0x31a446782990c66 0x1274038829b03ca 0x1443c80010012 0xa6c248801f0146) (w 0x7f2000c0050146 0x341928c7b003a 0x20ec323893d0556 0x4c00088d30622)) (q (w 0x1400f80a30536 0x6002800b0752 0x400280a310c1 0x2002c50d0003) (w 0xa4410940078232 0x261dc83af020a 0xee400383051915 0x6ba003c0090002))))) (q (q (q (q (w 0x261cc829104ca 0x42278dcb0afd 0x24cc4fa8bca8017 0xe94006c2bf127a) (w 0x4944bb4013820a 0x372200ac00111d6 0xaac3a8857f1bd2 0x85421982670fda)) (q (w 0x76000844f0802 0x161c51684fd12ed 0x3e43f687510416 0xe6400e87fb1be2) (w 0x3a3a00ec0150002 0x4c00e801f8b3a 0x209a003c0070012 0x27bc15e861b0056))) (q (q (w 0x209a004c9370732 0x9944f78399126e 0xcec24282ca8027 0xe6400986390c32) (w 0x760008265126e 0x20e4294820b0675 0x27d408c83990b0e 0x424e880d145a)) (q (w 0x1d2c0d884648047 0xe6441489ef018e 0x127401189b713ea 0x15c1054023832e) (w 0x3754156813b1072 0x9600081190012 0x161c015c5230001 0x941828977005b)))) (q (q (q (w 0xd044ca8828804b 0x142005c40d0016 0xcf400584ad06b6 0x113c01a8a6904ce) (w 0x2e0008105086a 0xde40ed802708bd 0x1340d881c70582 0x21bc3b18a69044a)) (q (w 0x9e74d8b6f1062 0xd940208e1d008d 0xbe07c89930222 0xdbc09a800b004d) (w 0x40638e9b16de 0x1f7c0608d1a8017 0xbc0058303062a 0x2dbc74d84810e2e))) (q (q (w 0x258c00480c715d2 0x942b4801f0732 0x26003801d0046 0xc142c3842701d5) (w 0x46429185ad0a4e 0xab443c89b7119e 0xb6c4598cdd1bd6 0x7e0008197093a)) (q (w 0xb1432583250569 0x20ea011c0010416 0xab449980230276 0x9c429140239bd6) (w 0x42fa8393073e 0x99c6f48424804b 0x113c2008433006a 0x38c08280250002))))))) (q (q (q (q (q (q (w 0x20ea012cdeb055a 0x2abc45980250442 0xab40118305030a 0x21e466e80c71bd6) (w 0x1c0048def003e 0x2649b87b2800f 0x26941a084850711 0x2a00fc4b90cda)) (q (w 0x14c17289ef0616 0x4144b18371003e 0x46446885690732 0x2e000887b009a) (w 0x201a004c3990011 0x20f2005c2b30016 0x7e1ca80b91846 0x2a0c2ec8543040d))) (q (q (w 0xa1c43d83c1009a 0x108c1ad85ec8047 0xd6415d89d103da 0xb4c2938aa9014a) (w 0x7c2bf40258002 0x15b40118aa911a2 0xdc45a843310f6 0x14a00fc001100e)) (q (w 0x212011c10513de 0xebc4688385039e 0x9e41b88023018e 0x9400f887b100e) (w 0x1c469800b020a 0x12946168d1a800f 0x258c2c580968017 0x12743d58a2d00b2)))) (q (q (q (w 0xecc00e8357002a 0x159c3b28633006e 0x14200ac1a90f6a 0x188c1cd8de30c96) (w 0x415589ef02fa 0x10e42fb804a803f 0x2fc4578bf90f7a 0xc0c10a87bf12d2)) (q (w 0x258c3da85670eca 0x28b4014800a8047 0x1ef42348587061e 0x10cc008820b056a) (w 0x27bc00f839b0c2e 0x258c00e80230f5e 0x159c00a87230f56 0x40d487650f6a))) (q (q (w 0x408c80bb0202 0x37a402a8d008017 0x2e43d782ab0c46 0x1004219880d04ca) (w 0x4600080370f7a 0x48c08d869d0f5d 0x994062808702ce 0x196a00ac633081e)) (q (w 0x4400a8305005a 0x2c08086330f8e 0x3a4004400b800e 0x1e003800b0f92) (w 0x2004c5530001 0x149c000400b8a4a 0x565d080008023 0x200ec8f10001))))) (q (q (q (q (w 0x315c000401f98b2 0x9614b80008047 0x2013c19f0001 0xbdc000402994ce) (w 0xbe6f18000805b 0x2018c36f0001 0xe44000403385e6 0xe611b8000806b)) (q (w 0x201dc03b0001 0x82c000403f93a2 0x10e1e280008083 0x2002c00506a9) (w 0x248c01d400184e6 0x1e003803b85ae 0xbc00840458c9e 0x193c58c829f0c46))) (q (q (w 0x10cc19c83df104a 0xcd446e884d0802 0xbe02287b1066e 0x24da022c56d1329) (w 0xe64334833b0852 0xe400580390066 0x336c492833a8073 0x2a023c01105a6)) (q (w 0x2a3c00b40499522 0x22c421984010812 0x1cd200bc01d0066 0x3cc0e48ac900b6) (w 0x25a41e68d470216 0x100467d8829062a 0x1fcc4378ad50866 0x2a3c3a8404b8efe)))) (q (q (q (w 0x1fec21984010812 0xd04024404f8066 0x13c1f084b9050e 0xa4c01b80170096) (w 0x11c0038039003a 0x5c01b8018802f 0x113c0074017800e 0x5c18f400f8806)) (q (w 0x2e142bf4017800e 0xaac47e40198066 0x6445983131076 0x1f1c14d8879009a) (w 0x1c18f8017000e 0x19fc1e8885c800f 0x21941998335107e 0xc7c0038861005e))) (q (q (w 0x1e003802f10ca 0xccc19a8045107d 0x40401d8006802f 0x6661b8242800f) (w 0x1eaa003c0070051 0xbe3f7876d0122 0xae200ac0151499 0xcb2019c2af01be)) (q (w 0xee155864b026e 0x8e4f780c70045 0x155c50182331459 0x31d40034045800e) (w 0x20943ba8004808f 0x2632002c9f5105e 0x19bc2f4808b0d36 0x1c2ab800303ca)))))) (q (q (q (q (q (w 0x27bc1d280c7022a 0x12743198059056e 0x1415589cd032e 0x12616a8918800b) (w 0x11c3fc8ceb105d 0x12e00385df0006 0x1360688e070841 0x162c02684871b0d)) (q (w 0x128c489871f145a 0x320457e817f0096 0x12e00385df0c66 0x10c11782830579) (w 0x224c4458ca7041e 0x20ec155803b003e 0x1c00e813d0622 0xa241d68684803f))) (q (q (w 0x180c03e859f0b1a 0x177c19f83e117ea 0xc3f9803b800e 0x10e00385df0aa2) (w 0x5fc23585ab1b25 0x2bf451682810512 0x1674319838714fe 0x5c3d8404d800e)) (q (w 0x19405b842c802f 0x13e313840108a2 0x1d2a005c0190015 0x6616989330066) (w 0x20a4009802310d9 0x1c00c87f30622 0xce05188788047 0x33ac414830313e5)))) (q (q (q (w 0x14601186330fe6 0xe6400480410e95 0xc4440680051052 0x8c3278877077e) (w 0x1600380510f6a 0x14400281610065 0xa2002c049000e 0x3b2011c2bf04ca)) (q (w 0xadc15f82af001a 0x3632783a50046 0x3a42e782ad007d 0xb6400880290676) (w 0x34008c2d500f6 0x2414c800a801b 0xc4400980ab0013 0x37bc004400b800e))) (q (q (w 0x26051800b119e 0x11424a806d028d 0x142ac86330622 0x1c006800903ca) (w 0x4e24880068017 0xaf4063801518a1 0xaac25a88a705d6 0x5616b88cf0026)) (q (w 0x4e499821f0025 0x1a0c0bd804f1161 0x60c61380150026 0x193c08f81e50016) (w 0x2e0038005001a 0x2c00381210055 0x311c314400b800a 0x65c5aa8241031a))))) (q (q (q (q (w 0x1c2f285e9093a 0x11cc1a4801a8027 0xe6c3dd894b019a 0xa644f781d9018e) (w 0x179400987c50f5e 0x161c4fa80170006 0x18cc24e8059145a 0x14005800d000e)) (q (w 0x28c5c282608027 0x3400280130352 0x4e005880d0016 0x6a200ac161000d) (w 0x3400280150cda 0x16009800b093a 0x27d404a400b80c2 0x1fca002c00b000a))) (q (q (w 0x1412c400b8032 0x1fb41698188801b 0x28453f830f062a 0x2f7a009c0070c66) (w 0x1db43d5804d01f2 0x270200ac0070bbe 0x4c3458015026a 0x4f2005c00b010e)) (q (w 0x2c0064013864e 0x2e03080050026 0x12a009c1db1755 0x27c449981711796) (w 0x1c1698ceb0c66 0x192c15a8750802f 0xb401287ed15fe 0x29fc1cc830f062a)))) (q (q (q (w 0x1fcc01780150ff2 0x140038633002e 0x20ea005c00d0016 0x2c0848ceb008e) (w 0xaa005c011001a 0xebc0bd800d80ae 0x2c18880050c9e 0x2c0b08015800e)) (q (w 0x15ac0034017800e 0x185c000800e8033 0x37ac01880b7006a 0x1c051811f089e) (w 0x20ec45989ef0052 0x28c0d48311184e 0xcc0f280050032 0x1c0058015002e))) (q (q (w 0xb5400b82ee8003 0x60028001064e 0x33ac61e80131079 0x161dc801d100e) (w 0x82005cb6710f5 0x1c3e4883d032e 0x19fc01c80aa801f 0x794004800b001e)) (q (w 0x51400280070622 0x95c1d540098002 0x20f400780750556 0x79400e87a50f92) (w 0x34055400f800e 0x1554188808b001e 0x1c00281e50016 0x160008009028a)))))))) (q (q (q (w 0xc9c1bb804f0161 0xb8c00e83ff119e 0x1c000811f000a 0x2f400e8138800b) (w 0x1012002c001000a 0x21bc4e0812f08ce 0x26003811f0fe6 0x201c15980b502e5)) (q (w 0x1c0028001023e 0x18b40028161004e 0x11c41e400b800e 0x1c0b0880719d6) (w 0x262c6c4803a801b 0x1c2a785df053e 0x1db43f78042801f 0x24005800f1382))) (q (q (w 0x140b0862d006e 0xc7c0064009800e 0x2600280010012 0x28c469400b827e) (w 0x229c0ba8038801b 0x177c3e3801f137a 0xf400680a3000e 0x14000800b01f6)) (q (w 0xc00880018012 0xb7c00380050bbe 0x2 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h44 h58 h59 h63 h64 h66 h82 h90 h94 h96 h100 h113 h116 h122 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u130 := (R Z3330 u207 207)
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
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438522 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3994,(R u1 Z3 1),(R u1 Z3 1)⟩,Z982,(R u121 Z2093 121),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u71 Z319 71),Z4116,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1186,(R u101 Z2322 101),(R u128 (R u96 Z3306 96) 128)⟩,⟨(R Z540 u91 91),Z1509,(R u57 Z2493 57),Z3598⟩,⟨(R Z728 u143 143),(R u37 Z1875 37),(R u101 Z2736 101),(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4014,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1050,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2944 121)⟩,⟨⟨(R u7 Z344 7),Z4134,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 (R u27 Z1248 27) 57),Z2347,Z3351⟩,⟨Z598,(R u96 Z1582 96),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3666⟩,⟨(R u96 Z787 96),(R u101 (R Z1904 u69 69) 101),Z2770,Z3933⟩⟩,⟨⟨⟨Z155,(R Z4080 u100 100),Z155,Z155⟩,Z1091,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3124 57)⟩,⟨⟨(R u65 Z430 65),Z4153,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u27 Z1352 27),Z2372,Z3424⟩,⟨(R Z651 u69 69),Z1712,(R (R Z2643 u113 113) u116 116),Z3753⟩,⟨(R u65 Z849 65),(R u101 Z1940 101),Z2794,Z3954⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4097,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1129,(R Z2271 u100 100),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z473,(R u96 Z1439 96),(R u63 Z2398 63),Z3495⟩,⟨Z689,Z1773,Z2661,Z3866⟩,⟨(R u27 Z922 27),Z2028,Z2813,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4001,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z996 u28 28) u148 148),(R u121 Z2106 121),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z331 71),Z4120,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1198,Z2332,(R u128 (R Z3311 u127 127) 128)⟩,⟨Z548,(R (R Z1522 u26 26) u32 32),(R u57 Z2506 57),Z3603⟩,⟨(R u71 Z746 71),(R u37 Z1883 37),Z2754,Z3921⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z4053 u100 100),(R Z61 u130 130),(R Z61 u130 130)⟩,Z1058,Z2161,(R u121 Z3039 121)⟩,⟨⟨Z387,Z4138,Z387,Z387⟩,(R u57 Z1254 57),Z2353,Z3372⟩,⟨(R Z620 u5 5),(R u128 (R u96 Z1650 96) 128),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3690⟩,⟨(R u96 Z800 96),(R u37 Z1908 37),Z2776,Z3939⟩⟩,⟨⟨⟨Z159,Z4085,Z159,Z159⟩,(R Z1099 u150 150),Z2220,(R u121 Z3149 121)⟩,⟨⟨Z441,Z4158,Z441,Z441⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2376,Z3443⟩,⟨Z664,Z1727,Z2649,Z3767⟩,⟨Z865,(R u37 (R u7 Z1971 7) 37),Z2798,Z3958⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z4103 u100 100),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u7 Z1143 7),Z2276,(R (R Z3209 u94 94) u122 122)⟩,⟨(R u90 Z482 90),Z1450,(R Z2432 u127 127),Z3506⟩,⟨(R Z702 u94 94),(R Z1813 u100 100),Z2665,Z3897⟩,⟨(R u27 Z935 27),Z2033,(R u63 Z2824 63),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4006,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1022 u82 82) u116 116),Z2122,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z335 7),Z4124,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u96 Z1210 96),Z2339,Z3320⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u27 Z1564 27),Z2548,Z3633⟩,⟨Z762,(R u101 Z1890 101),Z2760,Z3925⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4057,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1072 u69 69),(R Z2168 u122 122),Z3105⟩,⟨⟨(R u1 Z398 1),Z4143,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z1279 121),Z2361,Z3384⟩,⟨Z628,Z1659,Z2606,Z3701⟩,⟨Z811,(R u37 Z1913 37),Z2783,Z3946⟩⟩,⟨⟨⟨Z163,Z4089,Z163,Z163⟩,Z1105,Z2252,Z3166⟩,⟨⟨Z453,Z4163,Z453,Z453⟩,(R (R (R u27 Z1367 27) u59 59) u155 155),Z2382,Z3469⟩,⟨(R Z673 u142 142),Z1732,Z2653,Z3814⟩,⟨Z877,(R u101 (R u71 Z1997 71) 101),Z2802,Z3966⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4107 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1149 7),(R u37 Z2294 37),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z494,(R Z1473 u157 157),Z2450,Z3522⟩,⟨(R u7 Z710 7),Z1825,(R u37 Z2703 37),Z3901⟩,⟨Z956,(R Z2060 u100 100),(R Z2856 u127 127),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4010,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1044 u5 5),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2937 121)⟩,⟨⟨(R u7 Z340 7),Z4128,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u96 Z1223 96),Z2343,Z3324⟩,⟨Z593,(R u63 Z1569 63),(R (R Z2563 u58 58) u178 178),Z3651⟩,⟨Z773,(R u101 Z1896 101),Z2766,Z3929⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4061,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1083,Z2188,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z418 65),Z4148,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R u90 Z1337 90) u94 94) u122 122),Z2368,Z3390⟩,⟨Z641,(R u37 (R u1 Z1678 1) 37),(R (R Z2618 u59 59) u179 179),Z3743⟩,⟨(R u1 Z823 1),(R u101 Z1936 101),Z2790,Z3950⟩⟩,⟨⟨⟨Z247,Z4093,Z247,Z247⟩,(R (R Z1124 u82 82) u94 94),Z2262,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z465 u26 26),(R u90 Z1434 90),Z2389,Z3475⟩,⟨(R Z678 u142 142),Z1755,Z2657,Z3823⟩,⟨(R Z889 u26 26),Z2023,Z2806,Z3970⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4111 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1174 71),(R u101 Z2310 101),(R (R u63 (R Z3237 u59 59) 63) u191 191)⟩,⟨(R u27 Z503 27),(R Z1496 u94 94),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3546⟩,⟨(R u7 Z720 7),(R (R Z1842 u44 44) u164 164),(R u37 Z2719 37),Z3912⟩,⟨Z970,(R u57 Z2074 57),Z2863,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3995,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z992 u28 28) u148 148),(R u121 Z2096 121),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u71 Z322 71),Z4117,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1189,Z2325,(R u128 (R u96 Z3308 96) 128)⟩,⟨(R Z545 u91 91),Z1510,(R u57 Z2497 57),Z3599⟩,⟨(R u71 Z739 71),(R u37 Z1876 37),(R u101 Z2742 101),Z3918⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4015,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1051,Z2152,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨(R Z360 u136 136),Z4135,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u57 (R u27 Z1250 27) 57),Z2348,Z3352⟩,⟨Z599,(R (R Z1605 u91 91) u127 127),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3668⟩,⟨(R u96 Z790 96),Z1905,Z2771,Z3934⟩⟩,⟨⟨⟨Z156,Z4082,Z156,Z156⟩,Z1094,Z2217,(R u121 Z3136 121)⟩,⟨⟨(R u65 Z431 65),Z4154,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u27 Z1353 27),Z2373,Z3427⟩,⟨Z652,Z1723,(R (R Z2644 u113 113) u116 116),Z3754⟩,⟨(R u65 Z851 65),(R u101 Z1941 101),Z2795,Z3955⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4098,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1135 7),(R Z2273 u100 100),(R u128 Z3186 128)⟩,⟨(R u90 Z476 90),Z1440,(R u63 Z2401 63),Z3496⟩,⟨Z696,Z1787,Z2662,Z3868⟩,⟨Z924,Z2029,(R u63 Z2815 63),Z3975⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4003,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1017 u82 82),(R u121 Z2109 121),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z332 71),Z4121,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1201,Z2333,Z3317⟩,⟨Z551,(R (R Z1523 u26 26) u32 32),Z2511,Z3604⟩,⟨(R u71 Z749 71),(R u37 Z1885 37),Z2755,Z3922⟩⟩,⟨⟨⟨Z88,Z4054,Z88,Z88⟩,Z1060,(R Z2164 u122 122),(R (R Z3050 u91 91) u127 127)⟩,⟨⟨(R u1 Z389 1),Z4140,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 (R u90 Z1268 90) 121),Z2354,Z3373⟩,⟨(R Z621 u5 5),(R u128 (R u96 Z1651 96) 128),Z2594,Z3691⟩,⟨(R u96 Z801 96),(R u37 Z1910 37),Z2778,Z3940⟩⟩,⟨⟨⟨Z160,Z4086,Z160,Z160⟩,(R Z1100 u150 150),Z2221,(R u121 Z3150 121)⟩,⟨⟨Z444,Z4159,Z444,Z444⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2378,Z3445⟩,⟨Z665,Z1728,Z2650,Z3769⟩,⟨Z868,(R u37 (R u7 Z1973 7) 37),Z2799,Z3960⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4104 u100 100),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u7 Z1145 7),(R u37 Z2278 37),(R u63 Z3225 63)⟩,⟨(R u90 Z485 90),(R Z1469 u157 157),Z2435,Z3517⟩,⟨(R Z703 u94 94),(R Z1814 u100 100),Z2666,Z3898⟩,⟨Z940,Z2034,Z2829,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4007,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1023,Z2124,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z336 7),Z4125,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u96 Z1217 96),Z2340,Z3321⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u27 Z1565 27),Z2551,Z3635⟩,⟨Z765,(R u101 Z1891 101),Z2762,Z3926⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4058,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1075 u69 69),(R Z2169 u122 122),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u1 Z402 1),Z4144,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u121 Z1280 121),Z2362,Z3385⟩,⟨Z631,(R u37 (R u1 Z1666 1) 37),Z2613,Z3703⟩,⟨(R u1 Z814 1),(R u37 Z1915 37),Z2784,Z3947⟩⟩,⟨⟨⟨Z164,Z4090,Z164,Z164⟩,Z1106,Z2253,Z3167⟩,⟨⟨Z455,Z4165,Z455,Z455⟩,(R u96 (R u90 Z1431 90) 96),Z2383,Z3470⟩,⟨(R Z674 u142 142),Z1734,Z2654,Z3816⟩,⟨Z880,(R u101 (R u71 Z1999 71) 101),Z2803,Z3967⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4108 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1151 u151 151),(R Z2299 u173 173),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R u27 Z496 27),Z1493,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3524⟩,⟨(R u7 Z713 7),Z1831,(R u37 Z2710 37),Z3902⟩,⟨(R Z964 u91 91),Z2064,(R Z2857 u127 127),(R Z3987 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4011,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1046 u5 5),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2938 121)⟩,⟨⟨(R u7 Z341 7),Z4129,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u96 Z1226 96),Z2344,Z3325⟩,⟨Z595,(R u63 (R u27 Z1571 27) 63),(R (R Z2565 u58 58) u178 178),Z3661⟩,⟨Z776,(R u101 Z1898 101),Z2767,Z3930⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4062,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1087,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u65 Z422 65),Z4149,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R u90 (R Z1338 u82 82) 90) u122 122),Z2369,Z3412⟩,⟨Z644,(R u101 (R u65 Z1692 65) 101),(R (R Z2619 u59 59) u179 179),Z3746⟩,⟨(R u1 Z827 1),(R u101 Z1937 101),Z2791,Z3951⟩⟩,⟨⟨⟨Z263,Z4094,Z263,Z263⟩,(R Z1126 u94 94),Z2265,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z467,(R u90 Z1435 90),(R u63 Z2392 63),Z3488⟩,⟨Z680,(R (R Z1760 u66 66) u100 100),Z2658,Z3824⟩,⟨Z917,Z2025,(R u63 Z2808 63),Z3971⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4112 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1177,(R u101 Z2311 101),(R u128 (R u96 Z3303 96) 128)⟩,⟨(R u27 Z509 27),(R Z1497 u94 94),(R u128 Z2480 128),Z3547⟩,⟨(R u7 Z722 7),(R (R Z1843 u44 44) u164 164),(R Z2722 u181 181),Z3913⟩,⟨Z971,(R u57 Z2076 57),Z2869,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3996,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z994 u28 28) u148 148),(R u121 Z2100 121),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u71 Z327 71),Z4118,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1194,Z2329,(R u128 (R u96 Z3309 96) 128)⟩,⟨Z546,Z1520,(R u57 Z2499 57),Z3601⟩,⟨(R u71 Z742 71),(R u37 Z1879 37),(R Z2748 u113 113),Z3919⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4051,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1054,Z2156,(R u121 Z3027 121)⟩,⟨⟨(R u71 Z366 71),Z4136,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 (R u27 Z1251 27) 57),Z2349,Z3353⟩,⟨Z605,(R u128 (R u96 Z1639 96) 128),(R (R (R Z2590 u82 82) u113 113) u116 116),Z3670⟩,⟨(R u96 Z796 96),(R u37 Z1906 37),Z2772,Z3935⟩⟩,⟨⟨⟨Z157,Z4083,Z157,Z157⟩,(R Z1097 u150 150),Z2218,(R u121 Z3137 121)⟩,⟨⟨Z436,Z4155,Z436,Z436⟩,(R u27 Z1355 27),Z2374,Z3430⟩,⟨Z653,Z1724,(R Z2646 u113 113),Z3756⟩,⟨(R u65 Z854 65),Z1958,Z2796,Z3956⟩⟩,⟨⟨⟨Z287,Z4099,Z287,Z287⟩,(R u7 Z1137 7),(R Z2274 u100 100),(R u128 Z3187 128)⟩,⟨(R u90 Z478 90),Z1447,Z2404,Z3500⟩,⟨(R Z699 u94 94),Z1788,Z2663,Z3895⟩,⟨(R u27 Z926 27),Z2030,(R u63 Z2817 63),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4004,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1018 u82 82) u116 116),Z2112,(R u57 Z2925 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4122,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1203 u32 32),Z2335,Z3318⟩,⟨Z557,(R (R Z1526 u26 26) u32 32),Z2541,Z3613⟩,⟨Z758,(R u37 (R Z1888 u5 5) 37),Z2757,Z3923⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4055,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1064,(R Z2166 u122 122),Z3052⟩,⟨⟨(R u1 Z392 1),Z4141,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u121 (R u90 Z1270 90) 121),Z2356,Z3375⟩,⟨(R Z623 u5 5),(R u128 (R u96 Z1652 96) 128),Z2600,Z3692⟩,⟨(R u96 Z803 96),(R u37 Z1911 37),Z2780,Z3941⟩⟩,⟨⟨⟨Z161,Z4087,Z161,Z161⟩,(R Z1101 u150 150),Z2222,(R Z3155 u127 127)⟩,⟨⟨Z447,Z4160,Z447,Z447⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2379,Z3446⟩,⟨Z668,Z1729,Z2651,Z3774⟩,⟨Z871,(R u37 (R u7 Z1974 7) 37),Z2800,Z3961⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4105 u100 100),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u7 Z1146 7),(R u37 Z2281 37),(R u63 Z3226 63)⟩,⟨(R Z488 u66 66),(R Z1470 u157 157),Z2437,Z3519⟩,⟨(R Z704 u94 94),Z1819,Z2667,Z3899⟩,⟨Z947,Z2035,Z2833,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4008,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1028,Z2126,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u7 Z338 7),Z4126,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u96 Z1219 96),Z2341,Z3322⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u63 (R u27 Z1566 27) 63),Z2560,Z3644⟩,⟨Z769,(R u101 Z1892 101),Z2764,Z3927⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4059,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1076,Z2170,(R u57 Z3110 57)⟩,⟨⟨(R Z410 u137 137),Z4145,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u90 Z1317 90),Z2365,Z3386⟩,⟨Z632,(R u37 (R u1 Z1672 1) 37),(R (R Z2615 u59 59) u179 179),Z3706⟩,⟨(R u1 Z817 1),(R Z1931 u166 166),Z2786,(R Z3948 u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4091,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,Z1112,Z2256,Z3168⟩,⟨Z458,(R u96 (R u90 Z1432 90) 96),(R u63 Z2385 63),Z3472⟩,⟨(R Z675 u142 142),Z1735,Z2655,Z3820⟩,⟨Z883,(R u101 (R u71 Z2000 71) 101),Z2804,(R Z3968 u100 100)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4109 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1167 71),(R u101 Z2304 101),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨Z497,(R Z1494 u94 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3525⟩,⟨(R u7 Z714 7),(R (R Z1839 u44 44) u164 164),(R u37 Z2712 37),Z3907⟩,⟨(R Z968 u91 91),(R u57 Z2067 57),Z2859,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4012,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1047 u5 5),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2940 121)⟩,⟨⟨(R u7 Z342 7),Z4132,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u96 Z1228 96),Z2345,Z3327⟩,⟨Z596,(R u63 (R u27 Z1572 27) 63),(R (R Z2566 u58 58) u178 178),Z3663⟩,⟨(R Z779 u32 32),(R u101 Z1899 101),Z2768,Z3931⟩⟩,⟨⟨⟨Z141,Z4063,Z141,Z141⟩,Z1089,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u65 Z424 65),Z4150,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z2370,Z3413⟩,⟨(R Z647 u69 69),(R u101 (R u65 Z1698 65) 101),(R (R Z2641 u113 113) u116 116),Z3749⟩,⟨(R u1 Z828 1),(R u101 Z1938 101),Z2792,Z3952⟩⟩,⟨⟨⟨Z264,Z4095,Z264,Z264⟩,(R (R Z1127 u82 82) u94 94),Z2268,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u90 Z469 90),(R u96 Z1437 96),(R u63 Z2394 63),Z3491⟩,⟨Z683,(R (R Z1761 u66 66) u100 100),Z2659,Z3825⟩,⟨(R u27 Z919 27),Z2026,Z2810,Z3972⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4114,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1182,(R u101 Z2317 101),(R u128 Z3304 128)⟩,⟨(R u27 Z512 27),(R Z1498 u94 94),Z2483,Z3550⟩,⟨(R u7 Z723 7),(R (R Z1844 u44 44) u164 164),(R u101 Z2729 101),Z3914⟩,⟨Z973,(R u57 Z2080 57),Z2875,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3997,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z995 u28 28) u148 148),(R u121 Z2102 121),(R Z2908 u116 116)⟩,⟨⟨(R u71 Z328 71),Z4119,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1195,Z2330,(R u128 (R u96 Z3310 96) 128)⟩,⟨Z547,(R (R Z1521 u26 26) u32 32),(R u57 Z2503 57),Z3602⟩,⟨(R u71 Z745 71),(R u37 Z1880 37),Z2753,Z3920⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4052,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1056,Z2158,(R u121 Z3028 121)⟩,⟨⟨Z386,Z4137,Z386,Z386⟩,(R u57 Z1253 57),Z2351,Z3359⟩,⟨Z609,(R u96 Z1649 96),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3689⟩,⟨(R u96 Z798 96),(R u37 Z1907 37),Z2773,Z3936⟩⟩,⟨⟨⟨Z158,Z4084,Z158,Z158⟩,(R Z1098 u150 150),Z2219,(R u121 Z3138 121)⟩,⟨⟨Z440,Z4156,Z440,Z440⟩,(R u27 Z1358 27),Z2375,Z3441⟩,⟨Z655,Z1726,Z2648,Z3757⟩,⟨(R (R Z859 u82 82) u113 113),(R u37 (R u7 Z1962 7) 37),Z2797,Z3957⟩⟩,⟨⟨⟨Z293,Z4100,Z293,Z293⟩,(R u7 Z1139 7),(R Z2275 u100 100),(R u128 Z3198 128)⟩,⟨Z479,Z1448,Z2409,Z3501⟩,⟨(R Z701 u94 94),Z1791,Z2664,Z3896⟩,⟨(R u27 Z932 27),Z2031,(R u63 Z2821 63),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4005 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1020 u82 82) u116 116),Z2117,(R u57 Z2926 57)⟩,⟨⟨Z334,Z4123,Z334,Z334⟩,(R Z1206 u32 32),Z2336,Z3319⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1553,Z2547,Z3632⟩,⟨Z759,(R u101 Z1889 101),Z2758,Z3924⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4056,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1067,(R Z2167 u122 122),(R (R Z3102 u116 116) u122 122)⟩,⟨⟨(R u1 Z396 1),Z4142,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u121 (R u90 Z1271 90) 121),Z2359,Z3382⟩,⟨(R Z625 u5 5),(R u96 (R Z1653 u94 94) 96),Z2601,Z3696⟩,⟨Z806,(R u37 Z1912 37),Z2781,Z3944⟩⟩,⟨⟨⟨Z162,Z4088,Z162,Z162⟩,(R Z1102 u150 150),Z2250,Z3158⟩,⟨⟨Z451,Z4162,Z451,Z451⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2381,Z3449⟩,⟨Z671,Z1730,Z2652,Z3811⟩,⟨Z876,(R u101 (R u71 Z1988 71) 101),Z2801,Z3964⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z4106 u100 100),(R u7 Z303 7),(R u7 Z303 7)⟩,(R u7 Z1148 7),(R u37 Z2291 37),(R u63 Z3231 63)⟩,⟨Z493,(R Z1472 u157 157),Z2439,Z3521⟩,⟨(R u7 Z707 7),Z1822,Z2700,Z3900⟩,⟨Z950,(R Z2058 u100 100),Z2839,Z3985⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4009,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1034,Z2135,(R u121 Z2935 121)⟩,⟨⟨(R u7 Z339 7),Z4127,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u96 Z1222 96),Z2342,Z3323⟩,⟨Z579,(R u63 Z1568 63),(R (R Z2562 u58 58) u178 178),Z3645⟩,⟨Z771,(R u101 Z1895 101),Z2765,Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4060,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1081,Z2185,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z415 65),Z4147,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z2366,Z3388⟩,⟨Z635,(R u37 (R u1 Z1677 1) 37),(R (R Z2616 u59 59) u179 179),Z3742⟩,⟨(R u1 Z821 1),(R u101 Z1935 101),Z2788,Z3949⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z4092,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,(R (R Z1123 u82 82) u94 94),Z2259,Z3178⟩,⟨(R Z464 u26 26),(R u96 (R u90 Z1433 90) 96),(R u63 Z2388 63),Z3473⟩,⟨(R Z677 u142 142),Z1737,Z2656,Z3821⟩,⟨(R Z885 u26 26),Z2022,Z2805,Z3969⟩⟩,⟨⟨⟨(R u7 Z312 7),(R Z4110 u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,(R u71 Z1169 71),(R u101 Z2307 101),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u27 Z499 27),(R Z1495 u94 94),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3545⟩,⟨(R u7 Z716 7),(R (R Z1840 u44 44) u164 164),(R u37 Z2716 37),Z3908⟩,⟨(R Z969 u91 91),(R u57 Z2070 57),Z2862,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4013,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1049 u5 5),(R (R Z2142 u58 58) u170 170),(R u121 Z2941 121)⟩,⟨⟨(R u7 Z343 7),Z4133,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1235,Z2346,Z3328⟩,⟨Z597,(R u96 Z1581 96),(R (R Z2567 u58 58) u178 178),Z3665⟩,⟨(R Z782 u32 32),(R u101 Z1901 101),Z2769,Z3932⟩⟩,⟨⟨⟨Z153,(R Z4079 u100 100),Z153,Z153⟩,Z1090,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u65 Z427 65),Z4151,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z2371,Z3415⟩,⟨(R Z649 u69 69),(R u101 (R u65 Z1703 65) 101),(R (R Z2642 u113 113) u116 116),Z3752⟩,⟨(R Z833 u145 145),(R u101 Z1939 101),Z2793,Z3953⟩⟩,⟨⟨⟨Z266,Z4096,Z266,Z266⟩,(R (R Z1128 u82 82) u94 94),(R Z2270 u100 100),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u90 Z472 90),(R u96 Z1438 96),Z2395,Z3493⟩,⟨Z685,Z1765,Z2660,Z3854⟩,⟨Z921,Z2027,(R u63 Z2811 63),Z3973⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4115,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1183,(R u101 Z2320 101),(R u128 (R u96 Z3305 96) 128)⟩,⟨Z515,Z1508,(R u57 Z2490 57),Z3551⟩,⟨(R u7 Z725 7),(R u37 Z1873 37),(R u101 Z2734 101),(R Z3915 u100 100)⟩,⟨Z976,Z2086,(R (R Z2880 u64 64) u184 184),Z3993⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
