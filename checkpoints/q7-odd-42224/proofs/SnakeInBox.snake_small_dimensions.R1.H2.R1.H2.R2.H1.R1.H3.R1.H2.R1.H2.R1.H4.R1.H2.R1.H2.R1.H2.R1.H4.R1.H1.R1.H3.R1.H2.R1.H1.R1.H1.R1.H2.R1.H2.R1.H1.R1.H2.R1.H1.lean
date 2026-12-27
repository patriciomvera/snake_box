import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (lf 286739) (lf 106114751783081) (lf 140202833862871) (lf 116558702215196)) (node (lf 117108525703317) (lf 864795044787617948) (lf 132507057873069) (lf 139650460008506)) (node (lf 10805829787) (lf 127008023060679) (lf 139104060407996) (lf 131956831289446)) (node (lf 127005875314855) (lf 52232641372183) (lf 3187075) (lf 127005875314855))) (node (node (lf 1630343) (lf 417811) (lf 123709890896033) (lf 116559507521576)) (node (lf 101715094462613) (lf 96114251522628260181950494) (lf 69826572574827) (lf 15435874371)) (node (lf 53330676293661) (lf 12175328519692063703106) (lf 3252619) (lf 53330676293661)) (node (lf 8560118009301034123400) (lf 598041) (lf 1105987) (lf 8560118009301034123400))) (node (node (lf 1433745) (lf 104465954168998) (lf 6912786470) (lf 117659287601196)) (node (lf 10404369013426501148690) (lf 140200551833759) (lf 62129789599792) (lf 15033172047)) (node (lf 123708011454621) (lf 13758931085) (lf 3178785) (lf 123708011454621)) (node (lf 8707709974640019669132) (lf 68725718491165) (lf 16107233392) (lf 8707709974640019669132))) (node (node (lf 7674638256168252833928) (lf 855787295844155546) (lf 1941739) (lf 126456051843126)) (node (lf 121508719730843) (lf 869299194305118384) (lf 8389615707) (lf 139652204838996)) (node (lf 3020234789) (lf 132506252353737) (lf 3260747) (lf 3020234789)) (node (lf 16040583343) (lf 139103053717661) (lf 117657945423896) (lf 16040583343)))) (node (node (node (lf 1409359877) (lf 97318390276241) (lf 140202699579551) (lf 126454307012636)) (node (lf 1237015) (lf 35738356244535) (lf 139104396091621) (lf 117660629778496)) (node (lf 10671579287) (lf 114912455614661) (lf 69827176546398) (lf 139654083887216)) (node (lf 8486322024707295297670) (lf 14430027926) (lf 10469212167) (lf 8486322024707295297670))) (node (node (lf 110511187435657) (lf 409636) (lf 1013431976714698912) (lf 126455112319016)) (node (lf 101715631349909) (lf 140200686117051) (lf 110620845065368920025317422) (lf 13422420040)) (node (lf 87046200935750735069642768) (lf 1794255) (lf 3227913) (lf 87046200935750735069642768)) (node (lf 102815948431523) (lf 14967087323) (lf 1695879) (lf 102815948431523))) (node (node (lf 927837191354318982) (lf 104465886920854) (lf 132506789404873) (lf 131952938975276)) (node (lf 102265185861787) (lf 1581121) (lf 132507192107185) (lf 15435874383)) (node (lf 123708011454609) (lf 647239) (lf 3309861) (lf 123708011454609)) (node (lf 4228259887) (lf 123709890977949) (lf 17046757502) (lf 4228259887))) (node (node (lf 1812127763) (lf 103366643761306) (lf 1941613) (lf 105565599039546)) (node (lf 121508719730829) (lf 869298094524989600) (lf 8523833403) (lf 131955757547606)) (node (lf 95119098552483) (lf 8855378520966094717072) (lf 3260753) (lf 95119098552483)) (node (lf 35737416622121) (lf 9298167940976811344028) (lf 131951596797976) (lf 35737416622121)))) (node (node (node (lf 1105927) (lf 132503030833297) (lf 1843297) (lf 94569274638376)) (node (lf 118208171548823) (lf 35738356211759) (lf 132507057627309) (lf 131954281152576)) (node (lf 14966579351) (lf 1044945627757707400) (lf 17114710238) (lf 14966579351)) (node (lf 26391030841380) (lf 712777) (lf 11543085063) (lf 26391030841380))) (node (node (lf 95118293082253) (lf 1499191) (lf 1925349) (lf 100067101294636)) (node (lf 828750302635278484) (lf 140200686117039) (lf 140203907735727) (lf 123158724870216)) (node (lf 106113677910169) (lf 6241787981) (lf 3260687) (lf 106113677910169)) (node (lf 1417261) (lf 1810525) (lf 14362402902) (lf 1417261))) (node (node (lf 3288473609) (lf 106115288604825) (lf 132506789388457) (lf 105565330604086)) (node (lf 18143888236565) (lf 35738289045536) (lf 1085498367919390896) (lf 16913129596)) (node (lf 2885984291) (lf 1695943) (lf 3309867) (lf 2885984291)) (node (lf 7449600047) (lf 123709890928845) (lf 100065759117336) (lf 7449600047))) (node (node (lf 5704425491) (lf 139101174472891) (lf 68727060930637) (lf 13893058618)) (node (lf 8117414157133615939724) (lf 117111747322053) (lf 8389607532) (lf 126458870415456)) (node (lf 1368103) (lf 14765695172) (lf 3318163) (lf 1368103)) (node (lf 62126769446957) (lf 69825498701911) (lf 94568469331996) (lf 62126769446957)))) (node (node (node (lf 581639) (lf 132504104607889) (lf 53332555735073) (lf 11274838056)) (node (lf 1253401) (lf 69823350956063) (lf 139104127393965) (lf 14227767363)) (node (lf 35736342749209) (lf 745549) (lf 140203706269886) (lf 35736342749209)) (node (lf 101716168335497) (lf 696393) (lf 12482723847) (lf 101716168335497))) (node (node (lf 385041) (lf 34088551759894) (lf 1925283) (lf 109962706092076)) (node (lf 1269787) (lf 140200551866551) (lf 1974385) (lf 14227767375)) (node (lf 106113677893785) (lf 14832771277) (lf 3211543) (lf 106113677893785)) (node (lf 130303739125901) (lf 68725987057741) (lf 1867911) (lf 130303739125901))) (node (node (lf 10805715081) (lf 549473243359494186) (lf 7449976939) (lf 116560447045686)) (node (lf 414348759850450956) (lf 106115691323553) (lf 679987) (lf 15302557780)) (node (lf 1368227) (lf 62127843385361) (lf 3350935) (lf 1368227)) (node (lf 11745452199) (lf 123709890863261) (lf 109961363914776) (lf 11745452199))) (node (node (lf 1946329093) (lf 106115557073053) (lf 13429734148749316948012) (lf 15302344762)) (node (lf 4228128799) (lf 125358554316997) (lf 16980476124) (lf 15436906598)) (node (lf 88859811084653856798556166) (lf 120960574849172) (lf 3309933) (lf 88859811084653856798556166)) (node (lf 91882494582086001678942224) (lf 105784551419033653416149022) (lf 10469531676) (lf 91882494582086001678942224))))) (node (node (node (node (lf 9518817198302440767492) (lf 132503030849705) (lf 123710025162911) (lf 117658213859356)) (node (lf 10470228117) (lf 1135012671898730668) (lf 139104127639781) (lf 109964048269376)) (node (lf 10805829783) (lf 1035941177416278150) (lf 139104060407996) (lf 138553901154406)) (node (lf 100617059360931) (lf 14899929286) (lf 3219847) (lf 100617059360931))) (node (node (lf 1122313) (lf 3959873587) (lf 123709958095056) (lf 117659019165736)) (node (lf 88520954929289) (lf 106115691405495) (lf 69826572574823) (lf 16107044931)) (node (lf 35736342700049) (lf 1695949) (lf 3285391) (lf 35736342700049)) (node (lf 8560118009301034107016) (lf 6376104027) (lf 13422362631) (lf 8560118009301034107016))) (node (node (lf 1302663) (lf 104465954168982) (lf 60480052314150) (lf 123156845821996)) (node (lf 102815008792731) (lf 7084410014100092207262) (lf 62129655382064) (lf 15034081376)) (node (lf 106113677861009) (lf 15906611405) (lf 3277089) (lf 106113677861009)) (node (lf 8707709976289488437388) (lf 105180088500219139439820828) (lf 16912449543) (lf 8707709976289488437388))) (node (node (lf 1543675923) (lf 104466222637226) (lf 15906726059) (lf 131953610063926)) (node (lf 103914654638229) (lf 869299194305118368) (lf 8389615675) (lf 123159664394326)) (node (lf 2751766533) (lf 123709085524113) (lf 3293515) (lf 2751766533)) (node (lf 8781505959783715651750) (lf 139103053652125) (lf 123155503644696) (lf 8781505959783715651750)))) (node (node (node (lf 2483101701) (lf 132503030833321) (lf 8265145767599913156766) (lf 131951865233436)) (node (lf 84023517438318590189256710) (lf 35738356244527) (lf 132507057823917) (lf 123158187999296)) (node (lf 12819095707) (lf 110514274869385) (lf 69827176546366) (lf 139654889193596)) (node (lf 1384489) (lf 122060220711062) (lf 10470088732) (lf 1384489))) (node (node (lf 110512261177481) (lf 409620) (lf 123709957996704) (lf 131952670539816)) (node (lf 101715094446217) (lf 106115691372719) (lf 140203907735787) (lf 13893173320)) (node (lf 88521357631641) (lf 1925327) (lf 3162383) (lf 88521357631641)) (node (lf 129205167038635) (lf 14832853147) (lf 14227767303) (lf 129205167038635))) (node (node (lf 1187857) (lf 106115288719529) (lf 132506789404841) (lf 138550008840236)) (node (lf 119857371906203) (lf 35738356162593) (lf 1085498367919587536) (lf 16107044943)) (node (lf 7084274890716363292816) (lf 778319) (lf 3211559) (lf 7084274890716363292816)) (node (lf 7449485359) (lf 139103053766869) (lf 85772107743256) (lf 7449485359))) (node (node (lf 1220629) (lf 104466155389082) (lf 68727060930667) (lf 12482797626)) (node (lf 6936696433977169445004) (lf 565315) (lf 8255135803) (lf 138552827412566)) (node (lf 125905424130211) (lf 1744981) (lf 3178845) (lf 125905424130211)) (node (lf 62126769446959) (lf 9298154428528259072156) (lf 138548666662936) (lf 62126769446959)))) (node (node (node (lf 73735) (lf 106114751733905) (lf 53332690051105) (lf 100066832859176)) (node (lf 118209782161559) (lf 35738356211743) (lf 139104127590605) (lf 138551351017536)) (node (lf 14966841503) (lf 1044949476249747592) (lf 17114710206) (lf 14966841503)) (node (lf 26391030841352) (lf 712729) (lf 11543830572) (lf 26391030841352))) (node (node (lf 112711552966797) (lf 34088551858214) (lf 1876131) (lf 102266124582956)) (node (lf 828746454143238280) (lf 140200686117023) (lf 140203773485231) (lf 15302459464)) (node (lf 123705863954585) (lf 7315529805) (lf 3293455) (lf 123705863954585)) (node (lf 59926403964965) (lf 68725987057755) (lf 15033171975) (lf 59926403964965))) (node (node (lf 3288604689) (lf 105565532897448) (lf 128108474212521) (lf 12214362166)) (node (lf 51129505521691) (lf 4362469408) (lf 1085498367650955440) (lf 17046683727)) (node (lf 11208532131) (lf 1827023) (lf 3178801) (lf 11208532131)) (node (lf 11879702699) (lf 139103322218709) (lf 102264782405656) (lf 11879702699))) (node (node (lf 1946361877) (lf 103916399599773) (lf 68727060930605) (lf 116560715481146)) (node (lf 8117414157133615890572) (lf 125907840344261) (lf 8389607516) (lf 131956428636256)) (node (lf 56628003282983) (lf 120960574849172) (lf 3342687) (lf 56628003282983)) (node (lf 35737416572945) (lf 69825498701855) (lf 100066027552796) (lf 35737416572945)))) (node (node (node (lf 1122439) (lf 450611) (lf 436900847076114464) (lf 109962437656616)) (node (lf 2214797335) (lf 69823216705591) (lf 8855504637150434525356) (lf 14362001475)) (node (lf 53330676293663) (lf 745539) (lf 3162371) (lf 53330676293663)) (node (lf 6789194545579406164104) (lf 696345) (lf 12483354682) (lf 6789194545579406164104))) (node (node (lf 9961593105864873607174) (lf 105015777091735) (lf 1892455) (lf 11543371820)) (node (lf 32437539397651) (lf 140200551866543) (lf 62129856946225) (lf 14228774996)) (node (lf 123705863938201) (lf 15906513101) (lf 3277079) (lf 123705863938201)) (node (lf 6936768500368374268044) (lf 68725987057693) (lf 15435874311) (lf 6936768500368374268044))) (node (node (lf 11879456905) (lf 549473243359494170) (lf 7315742763) (lf 117659958689846)) (node (lf 103914654638235) (lf 106115557105825) (lf 8187953202) (lf 126458065109076)) (node (lf 1351717) (lf 101553310987325458780586000) (lf 3342663) (lf 1351717)) (node (lf 16040452267) (lf 139103322218653) (lf 10201194520) (lf 16040452267))) (node (node (lf 5704491029) (lf 139101174472877) (lf 13429788191944845393964) (lf 126456320278586)) (node (lf 6375612447) (lf 1630279) (lf 16980476092) (lf 16107995248)) (node (lf 88859811120685952352403462) (lf 120960574849172) (lf 3211631) (lf 88859811120685952352403462)) (node (lf 97318524526761) (lf 123710025195735) (lf 109961632350236) (lf 97318524526761))))) (node (node (node (node (lf 1335431) (lf 132504104607919) (lf 140202833862815) (lf 123155772080156)) (node (lf 14228324501) (lf 1135011022429847708) (lf 130307900350637) (lf 13893107776)) (node (lf 12819112095) (lf 1035945575865442438) (lf 2089087) (lf 139653412798566)) (node (lf 127005875364007) (lf 122060220711062) (lf 10200743943) (lf 127005875364007))) (node (node (lf 79791760533807327459983364) (lf 3691405347) (lf 1013431976714698912) (lf 123156577386536)) (node (lf 101715631349911) (lf 106115691405487) (lf 69826572574767) (lf 16912449603)) (node (lf 53330676293657) (lf 1794253) (lf 3293443) (lf 53330676293657)) (node (lf 10994736874783114616866) (lf 6241869907) (lf 13422878792) (lf 10994736874783114616866))) (node (node (lf 1433735) (lf 101167352037526) (lf 16040911047) (lf 15302230060)) (node (lf 120409073885339) (lf 9371810785588751483038) (lf 132507192107241) (lf 1867855)) (node (lf 123705863905425) (lf 14832738445) (lf 3326241) (lf 123705863905425)) (node (lf 3288719403) (lf 123709890978005) (lf 16912539772) (lf 3288719403))) (node (node (lf 1812111379) (lf 104466222637210) (lf 1958123) (lf 138550679928886)) (node (lf 121506572181645) (lf 869299194305052832) (lf 8523833451) (lf 15302574166)) (node (lf 3020201989) (lf 132505178546321) (lf 3342667) (lf 3020201989)) (node (lf 1450033) (lf 9298167940976811344076) (lf 15302066200) (lf 1450033)))) (node (node (node (lf 2483200005) (lf 106114751766673) (lf 9371954918371161129118) (lf 138548935098396)) (node (lf 84023517546408279781031942) (lf 35738356244511) (lf 139104396091597) (lf 15302393920)) (node (lf 14966579355) (lf 1044949476249747652) (lf 69827176415294) (lf 14966579355)) (node (lf 26940786663461) (lf 712789) (lf 11274616839) (lf 26940786663461))) (node (node (lf 110512261243017) (lf 3355738132) (lf 123709823778976) (lf 138549740404776)) (node (lf 6789122479188201341064) (lf 106115691372703) (lf 132507192090799) (lf 116561655005256)) (node (lf 106113677910173) (lf 1925339) (lf 3211535) (lf 106113677910173)) (node (lf 129205167022243) (lf 14967070875) (lf 14228185172) (lf 129205167022243))) (node (node (lf 3288473613) (lf 106115288719513) (lf 128108608430249) (lf 139649520484396)) (node (lf 119859250970779) (lf 4362584112) (lf 1085498367919587504) (lf 16107823216)) (node (lf 1335331) (lf 909391) (lf 3227943) (lf 1335331)) (node (lf 7449468971) (lf 121510733455517) (lf 92369177608216) (lf 7449468971))) (node (node (lf 1677893651) (lf 106115557187757) (lf 62129722712109) (lf 109963645616186)) (node (lf 8117288054694580748428) (lf 581699) (lf 2072701) (lf 139652339056726)) (node (lf 125905692565667) (lf 6241820693) (lf 3277149) (lf 125905692565667)) (node (lf 35737416605737) (lf 9298167940976408625308) (lf 139648178307096) (lf 35737416605737)))) (node (node (node (lf 188423) (lf 132504104607913) (lf 6510338081) (lf 102265856147496)) (node (lf 118209782210711) (lf 69823350956087) (lf 139104127590573) (lf 139650862661696)) (node (lf 1318945) (lf 1044949476249731208) (lf 17114579134) (lf 1318945)) (node (lf 26391030824968) (lf 794709) (lf 12214255623) (lf 26391030824968))) (node (node (lf 112160656195725) (lf 34088551858198) (lf 1925351) (lf 105564659515436)) (node (lf 828750302635278472) (lf 105015911309487) (lf 9372026984762366017742) (lf 138551887888456)) (node (lf 123708011454623) (lf 7315628109) (lf 3326223) (lf 123708011454623)) (node (lf 97318390292621) (lf 68725718605909) (lf 15033491552) (lf 97318390292621))) (node (node (lf 5436088337) (lf 101717040758936) (lf 132506789159081) (lf 109963377180726)) (node (lf 51129505521685) (lf 106115691421873) (lf 1085497268139327664) (lf 117661971955796)) (node (lf 1351843) (lf 1958095) (lf 3260721) (lf 1351843)) (node (lf 12819243183) (lf 123709890928797) (lf 105563317338136) (lf 12819243183))) (node (node (lf 1677893637) (lf 139100906021037) (lf 62129722466349) (lf 117660227125306)) (node (lf 2214846491) (lf 125908377215173) (lf 8389492828) (lf 138553498501216)) (node (lf 56628540153895) (lf 14765695124) (lf 3178861) (lf 56628540153895)) (node (lf 62126769446953) (lf 69825364451415) (lf 102265050841116) (lf 62126769446953)))) (node (node (node (lf 1237127) (lf 483379) (lf 123710025212113) (lf 11274936360)) (node (lf 144128933447761928) (lf 69823216705583) (lf 9298226494919463764140) (lf 15033172035)) (node (lf 35736342732825) (lf 876611) (lf 3195139) (lf 35736342732825)) (node (lf 8560081976655523119240) (lf 794697) (lf 12886007872) (lf 8560081976655523119240))) (node (node (lf 1187975) (lf 105015642742935) (lf 7382818886) (lf 13892943916)) (node (lf 50031738724379) (lf 140200551866527) (lf 62129856716849) (lf 14362001487)) (node (lf 106113677893777) (lf 14832738501) (lf 3195163) (lf 106113677893777)) (node (lf 8707709976289488486564) (lf 68725718556749) (lf 15436144742) (lf 8707709976289488486564))) (node (node (lf 11879587985) (lf 549471593488007194) (lf 7449960491) (lf 123157516910646)) (node (lf 121506572230805) (lf 106115288670369) (lf 8523849851) (lf 131955623329876)) (node (lf 2751766563) (lf 132506252353741) (lf 3195211) (lf 2751766563)) (node (lf 12819226791) (lf 139103053717709) (lf 13892780056) (lf 12819226791))) (node (node (lf 5704425477) (lf 139101174472861) (lf 132507057873125) (lf 131953878499386)) (node (lf 4228112407) (lf 56630687899719) (lf 16980345020) (lf 16913301628)) (node (lf 100616656707747) (lf 1761367) (lf 3285391) (lf 100616656707747)) (node (lf 106114751783085) (lf 140202833862875) (lf 10469629980) (lf 106114751783085))))) (node (node (node (node (lf 1327238) (lf 106114751766697) (lf 140202699612375) (lf 15302098972)) (node (lf 14228357269) (lf 1564735) (lf 139104127639725) (lf 116561118134336)) (node (lf 14966595743) (lf 360328107062231048) (lf 69827243663455) (lf 138554572243056)) (node (lf 8486285992611741450374) (lf 14899929238) (lf 10201653272) (lf 8486285992611741450374))) (node (node (lf 92919001391241) (lf 3691405331) (lf 123709958095008) (lf 15302197288)) (node (lf 88520954912905) (lf 106115691405471) (lf 69826438291503) (lf 17046683715)) (node (lf 53330676293649) (lf 1925325) (lf 3350935) (lf 53330676293649)) (node (lf 102816082665643) (lf 6241869851) (lf 1105999) (lf 102816082665643))) (node (node (lf 1433759) (lf 855785096552431766) (lf 15503777959) (lf 126455380754476)) (node (lf 120409073901723) (lf 9371806279240076607646) (lf 132507192107217) (lf 1867983)) (node (lf 123708011454617) (lf 663631) (lf 3178789) (lf 123708011454617)) (node (lf 3288719399) (lf 139103322218715) (lf 17046683655) (lf 3288719399))) (node (node (lf 5570207763) (lf 855787295844155546) (lf 16040943787) (lf 139650191573046)) (node (lf 121508719730837) (lf 869299194036617376) (lf 8523833435) (lf 126458199326806)) (node (lf 10773096719422698307588) (lf 132506252353681) (lf 3244369) (lf 10773096719422698307588)) (node (lf 35737416622125) (lf 8265136760400524181660) (lf 126454038577176) (lf 35737416622125)))) (node (node (node (lf 4630814725) (lf 132504104607917) (lf 9371950412022486253726) (lf 139648446742556)) (node (lf 100615985504407) (lf 69823350956091) (lf 139104396091565) (lf 126456722931776)) (node (lf 12819095703) (lf 936859236700815496) (lf 69826371108926) (lf 12819095703)) (node (lf 216195324652584968) (lf 794711) (lf 11275395112) (lf 216195324652584968))) (node (node (lf 900812294115631238) (lf 294932) (lf 1892581) (lf 139649252048936)) (node (lf 720660063086346376) (lf 140200686117047) (lf 140203907735783) (lf 117661166649416)) (node (lf 123705863954589) (lf 128657491869900) (lf 3244303) (lf 123705863954589)) (node (lf 1053937981860438178) (lf 122060556427418) (lf 14362001415) (lf 1053937981860438178))) (node (node (lf 2214731785) (lf 101717107875993) (lf 132506789388489) (lf 102266795671606)) (node (lf 1286173) (lf 4362584096) (lf 8892402629997261095088) (lf 16912449615)) (node (lf 2617548835) (lf 1712335) (lf 3309863) (lf 2617548835)) (node (lf 4228243495) (lf 139103053766813) (lf 94568200896536) (lf 4228243495))) (node (node (lf 1946329107) (lf 106115557187741) (lf 68726792478765) (lf 12482895930)) (node (lf 8117414157133615939732) (lf 680003) (lf 68727664902236) (lf 15302656096)) (node (lf 125905692598437) (lf 414377900465750036) (lf 3211615) (lf 125905692598437)) (node (lf 35737416605713) (lf 1826911) (lf 92369446043676) (lf 35737416605713)))) (node (node (node (lf 319495) (lf 132503030800529) (lf 6510321697) (lf 105564391079976)) (node (lf 963857191877664902) (lf 69823350956079) (lf 130307497500845) (lf 13422362691)) (node (lf 35736342749213) (lf 630851) (lf 140203706269886) (lf 35736342749213)) (node (lf 97318121824393) (lf 6510256153) (lf 12214919222) (lf 97318121824393))) (node (node (lf 112161730035853) (lf 30239925518358) (lf 1892515) (lf 11543273516)) (node (lf 828750302635262088) (lf 105015911309471) (lf 8855513644349823500462) (lf 139651399532616)) (node (lf 88521223381137) (lf 14027432133) (lf 3178773) (lf 88521223381137)) (node (lf 95119232770189) (lf 68725718605853) (lf 1867783) (lf 95119232770189))) (node (node (lf 9731940489) (lf 1531963) (lf 1049465172316979368) (lf 12214460470)) (node (lf 144131132739452940) (lf 106115691389105) (lf 1007667) (lf 123159530176596)) (node (lf 11476983971) (lf 62127843418185) (lf 3277119) (lf 11476983971)) (node (lf 16040468655) (lf 139103322218701) (lf 10201096216) (lf 16040468655))) (node (node (lf 5704458261) (lf 139100906021021) (lf 68726792233005) (lf 123157785346106)) (node (lf 2214846487) (lf 125358017413317) (lf 139104127525053) (lf 139653010145376)) (node (lf 88858040197222780681601030) (lf 14295793812) (lf 3195245) (lf 88858040197222780681601030)) (node (lf 62126769446929) (lf 69825364418591) (lf 105563585773596) (lf 62126769446929)))) (node (node (node (lf 1368199) (lf 417827) (lf 123710025212065) (lf 13892911144)) (node (lf 88520954929301) (lf 69823216705567) (lf 1957999) (lf 1867843)) (node (lf 35736342732817) (lf 876635) (lf 3227907) (lf 35736342732817)) (node (lf 8560118005452542083208) (lf 794649) (lf 548871) (lf 8560118005452542083208))) (node (node (lf 1302673) (lf 855785096552431766) (lf 7382818854) (lf 116559775957036)) (node (lf 10404368998033204142098) (lf 140200551833775) (lf 62129789829168) (lf 14362992726)) (node (lf 123705863938193) (lf 15906480325) (lf 3326235) (lf 123705863938193)) (node (lf 8707709976289488486540) (lf 68725718556701) (lf 16107044871) (lf 8707709976289488486540))) (node (node (lf 14027071633) (lf 105015911211163) (lf 16040960235) (lf 15302311990)) (node (lf 121506572230797) (lf 7121298999747529801888) (lf 8389615723) (lf 138552693194836)) (node (lf 3020202019) (lf 132505178579089) (lf 3244363) (lf 3020202019)) (node (lf 16040452263) (lf 121510330736797) (lf 116558433779736) (lf 16040452263))) (node (node (lf 83418980732527781374738436) (lf 139100905906333) (lf 139104396091627) (lf 138550948364346)) (node (lf 6375596055) (lf 98531217821735768159698950) (lf 139104060407996) (lf 17047519358)) (node (lf 100617059377319) (lf 52232641470487) (lf 3252619) (lf 100617059377319)) (node (lf 132503030849709) (lf 123710025195679) (lf 13892812828) (lf 132503030849709))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x84c3c5432b857e0b0402440e981d21b0c20e834f06560e6c1cc838d10ba108434485b110ae1aba210c1b1076213b4393842104a2214410980270aae0ba405b82a901ce0a12428c251067210841a7885106d20804016876b003a0244024485d869e17542c385d910af0d8c42b40e986560e6c1d880e9108617a2074c32b0d8606c41d88727028e03a4109820110a521662158353080a012400e801b0169214e1c6842b06a6100420285b100911c9e421869081d313b40a3825105ce0ba4154828501d2217c428835308550cae361839b036213b4429821510b221740a3825105ce0ba4154828507b203a442f885106aa0cac26887270939217e013806090bb06c442c85870bba1e7428a82b10e7e10aa3cec4010f39216e1a184ab065d216610a84ed069e0d9c210841d10a2161c42bc7b30a29214612882e705d20aa415882b3050a0124073885090a71b0c1cd85d510a60d8442ac3990d05214e2ce868507320e34341868908aa10043f6874d08551b0e1ca86c28e4f094410a82e901ce1c9c428c01d003602b2393c21508a2213c12882e7055e0ac42178726909f0d541a784d2909711cc37d4731885e197a361c39b0d16178c361862502c21cc4126882b0cb91cc63618625109613b41b583e902720b8c1378730909b204c21786f090970aa4398c8150ced1b0e276836b07d204e436185b504a2212c32e821b109a0a1c15882b30092084c01382e901ce1cc4056484d84a213b41b583e902721b0c2da855705ce0b8c10080e7009202c404883ed871a1b8a1f4c3ed064a0fa2425c251055e155c424c24102fe211e0248845811e090a421c47309e921062cd8048907f022441ec3ef070d06be23381ae907705a40d481ba907313742864837806204dc07945298afe14a23c7c24b0f1d00d61a28034906b138c419c3bb09e515962b283209063117c269482f87960eba3c9c245048607743c9482d82fe0902415c21b045120a60618260904f08340fe80488a5b14b401d42fd85fa10f2066c10d0199209601981c090470604120455f8abe0c82410c11d059d207e0498388903b07d4169481b8126090a40cc287048115b6049824f0485028e051819a8ac305f412045238ada0c842918560902f05c422041098212033240ac21d0e851d36099874c902705d4119481188e61c92407c17503212036151826490170d0c231832e8aaf050c109825105cd0a8601d82a10a6215f42ab453780ba012203fc00300fe146c2c08536901305b400344cb895611fc2654807822a0b3a402c15b0451080e10180489007162c21b80068ebf00b43af4801800e0854128802d0f61081610c820500911ffe246832e8ffb024c1c347fb86020e0a3fcc0930f411fde26e84f08feb128c38b47f3821a0eb420647f189d209623f7c4d70a191fb6258820309a51fae09c813b0d151f3e10387ce8fd30a6c11a47e78352098a3f2c4d709e51f8e20180488fc31f6402487df81860adc13247d9834e1f623e8c1a70fa11f76234850087170c041c547db8aba0c823ecc2b504c51f5e15d82bd00911f561ca868a8fa7100428a47d1818601223e7c16903351f360d482688f5702043d547cb827602ba3e4c3890b61149e2938564854f0a9415347c7872a1b0a1f8c3f10a191f1631887af0c691f0e3a382628f8307ec02447bf87c21ef613b84fc8e931d2402447bb810202ba1bdc2f506f51ee60d482668f6f0f8413e84fc8f6b0f6c09d87728f670ac415980488f6306840a981a28f5f0a8c12147ad84ee09923d5c3e106e9067e21c832e82d705ac0cf47a9872a188217cc33d05f1140e24785028bcf179c2f2472f89f210c439747a7867e0cf427c47a5891213e23d1c4af0a251e8618083888f3f138c279479d871a17823afc1a10ebe068a3cdc38d0d1108b610d822c8f3305f40034797872a16d2153c2a700911e3e0bf878e8f2b07543c9c10500911e460be82448f1f0aac11f478d810e02b23c5c20100911e261ca86d88f0f021c05745e7885e179a29ec401070d030606085390b0614f23c2c5c1000d1e0e2c787368f0305bc229819c8eff164c003477d8c8a16e43bdc169000d1de62f285870e6d1dde24a85008eeb0d8418946bb8b5a1aec024477386c210b23b8c59d000d0c4617a845306211dbe2cd80068edb1a340a386ee8ed7051c05a47698c2e051c31247678dde1bfc3728765880214423b1c21509a51d8619e82f68ebf054c003475d853614323adc4330d651d6601d83210a5a160c2ae475787c213f23aac3d907920cba3a9c3930d5d1d461df84f28e9f056c0d1474d828a01223a5c345006d1d2606182648e8f06a400347458062070a29ac03b0a4e14d23a1c16104511d0601880608313055c0c4473f826a0524024472784a20acc10a8049004e1c9a39ec21d04551cee1e283d1065d1ce61b384288e6f10cc0034521800600ec28e85830a59147e00185210a3d1cd610e82288e67086c1154731811208d2397c3c707ae0cba396c03f00820b0a395c0030642147c2bf855e8e530f4c27c47278342068c0a981888e4b138c278472380f608aa390c03b03f214ac2c085528e3f04fc09780488e3b09e40a082e48e3712c42894719889606040d0471782ea10fa38ac715071e0e7435747158dc60e443584713871e0e7c2f047118daa0e3c36b470f85ea0dc2386c1f10599) (q (ReplayFast.packedGroup 6 0xc342c9c39b0b9d0c362c9830d088617743aa84310b7117761d8844308a608340fe827900920a9c061826703561d52186c30d0736161a186c27902820c3412a82e8858f010401f82c6861b0ec41b584ed08860c34229c39b0f3e174a221c39b0bb90c361e48141061a09e415387d0861b0d8c01588748387070c318821b061a1c8c2f8430d8c8a18f421887548387070c106844308a613b41b583b1061a1c24103874103fa1dac3af88848ed72194429475f84360e3444088830e461d7c2c580488ebf180c20185ef0c06024443d838488a70b5c38e845288870ec418684ed06d61c240e182070e8208340fe876b0ebe0e3442b838d07621f3c3cf86150b3619d434080490122100c1c282fb0602110c33d476b8386081c0fe820d019e1dac13c80990f72033c3e5476b89da0dac384828705ae1c743a082a707621e7c438843510ed1c7600e801b0ed5070e276836b0e120ec40e1871d0646221c136838d0652215e3cf859b10ad222603d873c90af215c33a488789da0dac38482e4910b1e2c33348838e46183a440c7230c1521ee17d83010c12110e0ba84a308851f2e3e5875501ba06ac133471d83861c72426c4a3087d1f462f68754838713b41b5870907ca070c229801d00361e1a229c4ed06d60c8c3d982a706530ec43cf88788387026406783d9079209e419485a90b2e1f2c197806b01ca08b40ad81c308c606ea194c36b0652114a3afc79f0c9d114e1d882870f3e19e4229842f10ed114e12884530ebd1f3e1d8879f0cf90ca627683e50e121d04153432386460ca41f5441f883e19ea3a0c353069e10aa1f2c70906c600a443a83a90855062643f80e703121d02011c023015d0eae2178644831313b41b585cd07d209e40c483ab07ca07f43e747b98f7201223e7c4ed06d620f41f483b1072a16d402487b90f3e19da3dcc0c30f710f963cb83e48a6315f429843e589da0dac2e6818907560fa413c87090fa10eae0c484ed06d60fa413c8709041a00a4018806105be0ce41f283ab075203ac050838707d9062614381890f2e13b41b5883d07620a9c43d441f885e19e20c4c4ed06d60fa413c803d008208340148031000e06241ca865d0c4a086c42686ee831309440b487b10f9e06ec2268188861b107c186887f872a0e6c2f1444f82b60672186c41f0e82107c227801b005200b418684ed06d61c241f4820f04f20b92227c41f089e1d061ca8642889f107c227879709da0dac384820f07d209e43a0830d0fa31f441d8887b8f3e0e5433b47d187d21f4406e87b98f72001a3e8c86b0fa20d0c1f2430d89da0dac41e8287054e0fb443d8449061921ee1d888778f3e193c30a867b10df086c40943ed872a0fb23e8c83d07d221ac1f2834501d61f440df486b8756099241ec32306520f923a0c3650e81113e10a845504a220f220fc3b106d613b41b0841f089e083c435886f10fe1c2443d842b00520fbc43b487f86d613b412a887f0282164e2c9839b0e66174243fc20f05ce0ba4215811304f209b41d482c707d6078443ec49109a121ee1078361076213b4384842b07de0ea443a88778f3e21dc172826d10f313cc26e868090ef0a1c41c85c9054e1a0243ac061068a00c41f5486f841e11541b084d510d311a41d884f48b2701ec03b85ca889f0d841b584ed0b2618f41c6839b0c82173c384842b0752100c102879b089e191220fc8690b2618f420f885710db0e34320486986c20dac276886b10de0e34436886890e709b415482e490e31d542fa47cb803a006c2c587cb0b0d21be276836b10d6165c20f885710b521ae191832910d6033c1f5486d87360dac01e80450b0e1c244294869841e0d8443487550436107c42b87230c0521ae1b083530bfe0504215486989561204268441f883e052439f87b30962145a433c25105d117362e6865104a61ccc03b85d500f617dc03580e70c6a1a141d887d507b20f2409d832f0162022410d82350f3e0a1c42fc66910a309cc2f6c1ab04c5173632883b10f3e19a407386350faa1ccc03d80770bee17541ec802d0b99037e06f82688b9b086c342806b00f617dc1e482730f960cbc04481ab046a0a1c13140e781ce0e6c2e685ed1087200434a45ed8bda20061d8878a8b7b16f400345ed8bda0e6435b474b8e96217a2f6c3b10fca13cc26e85c90bda1bfc2278743100218ba41ec1a1003e1d7a3cdc4d309aa0d0c22f832e8e1304e40a383e88b9b039c1d885cd0e121e2e26e84f2861b0c0418683e507520e0a3b4c02d01690c3619e833906191b0e41e85088b9b0ec442140e9855a0aac02440e787360ec4361841101d2039c3c5879b10a21c9c30f85cd0b1e1da41cc838d0c36188c42bc40110ae10aa432c41d0a29218e1c686e890a3210c331479b8d861e2c07380e9073621441b0879b0452086c2e881470856100442dc38d0cb51e6e1b0841102c2216430f85cd0ed2113c3cd842b09a613541d4885a90c30e34372485190a210bc42ec8591056197a42cc1610c4d21461cc86ab0b4a0c0c1c686af0f3b10041c1479b828e10ac202820500360084189478b81ce03a430b86510e4f058441540e781d21b0c39380e70c2e1e2c15c88150cd11e2e361872701ce075e28a84010f35039e1b582af049a051c17182e70a2a144c20e81d710b2016c05b80e7010d1c9e361839b0baa0abc3ce85148843) (ReplayFast.packedGroup 6 0xe842f045938b26178c1d086b08b270e7c1ce85d88b1700a41b280608b07087c110851e8b03030c15b82668aff0ae4131457d84da07f4106857b854e20a4024457789ea13c41db83c109be157a2b8c21b046915a610d82328ac706fc240832e8abb16d400345598b8a001a2a6c587000d151e2cb80068a7f16b4003453d8b62001a299c58b000d14c62dc80068a5f1724003452b8b1e001a292c5a5000d14762d3800686a30084003430586a20c12181c3510605146e2d4800680330d2417680188a33156429f43218ae20c8201dc5710075000e2b88002896f15f42b444b58afe153224bc5830fb509562c18254890b160c2bb44438b02110a190c563064100ee299803a888714ac01d440f8a5e00ea001c52500051036427879a85b30d3416c43f9828e1dca1b4c2230fd105ee00b817a82ef005c0bb4179802e05e217fc34b07f1009600980248033006417f435b868e0d6a046c0150119022e00a808a805f006c017434f869e0da204bc01d012d061e00f818686ab0d5425b440b87da1c421a9c35308190fa61aa84b487cb0d4c20741c386a6102a0d7c1db035d06de1a987f28313037c0c481b7038509861b1804883870e541c681c3077e1e7c33b867510f2100421341c387d617d20dbc1c304da06dc15182e4836f06240db84dd04c21d442f9426189ba1ccc1b684f284bf14c401d41b78386062443986670436220a0c4c189088606240db825e8373088410f81630a3d06de0dc81890386037c1b582a3036d06e60c484430372062412fc39b07d6174a12ac51d000506e60c481c304f2037c1b5825f05be09541b5877b0371097e13c83e9054d075e03580ee8313037c0c4834f06a610943e34189838609e40c4824d05d106260e1827905ca070c06f83eb0312075c143864f0c2a086c409841e83af09e44334189854e00c40c481d71012197a02ec05d0f29070e12f859a836f09cc42881b907ca00cc0db832f018a09820dcc1c30372125a1f4c03107c90ca600181670a3616042a3425f890a0ca412f859d0d0a0fa42fb83bf072a0e3434586890e9a024c15a824903be1e2c28c869487d316743428273026e1f82194c25f065217dc1df8395071a1a2c34480930f1614f434a43298b3a0ca41ca868b04be167434280df056a0adc1f4804884bf194412f85f70aab01ec399425f84be166a254c40106c2108a0dcc2730371125e13983e5810a03ca12fc25f07c907fe10881ff00910f961f2848587d619a2229c36d0e790fae39e836d0f3d0fa61cc842d06c61a0a1f2c59d065309cc3e141b98372098a191c497090a0cba16cc321095215742c1857a84bf097c1ca87ea84bf0a1c06f87d5071a109c34483ef080220e434a41d784e600c441b818900d6056c116418984e603c412f81ba81cf15542be854281bf039c06f839b0b9e0ec4073818901be18d416c81d709da0dac384824d05c60a144368635049a08c404987c485bb0fbc1c142d98b260ec40eb836b09da1c2412682e304de1d7c31941d785461e7c31940df83120ec406f81d707ca114c19484ed06d60fa40fe820d05b20c8c1f5813505ba1ee204ac09504850fae276836b07d20c8c19481fd041a0f9413682d910d60fac19c838d073610ac2f085870fc50b6616c875487cb0dac27683e9065207f4384820d0eaa0c8c12686bf108d0d161a18345037d0ca61f283b108a60ca4276836b06460fa4136886b07d60d0c1a281bf034e1aac39f82e48d57007400f824886530a8c157832887cb13b41b58709049a0b9c1b584ed0e12093435f832307d20ec415180e907ca1aaa35fc01d00361e32355c79f0bf5146620085188bab093c424459b873617520ebc3b10f161a5406f859b09da0dac0eb83e88b37037c2fb859b111219a22cdc1890572210a06fc1890d56037c3af859b08860d441a9838d0d7e1d1e04983848b3709e40a0859b041a1d543e5824d0e8d1f2e13c81410b3608343aa82e28f7301243b5c01d003e08fa3aac2d70eaa1d040744755803a006c1cd80b50b0d19c633888408b3709e40a083b10b360b7c12684430f3e1d1e1cd87d10ba5166e1d8879f0546166c1cd85d28b370a8c338859b01d20dac27683e50bf5037e35586850eaa1dac34286ab01be07543aa818907621ee401887470b3a09cc0d582b90d2a1d2423481c110121a323dcc59d0d0a06241d88049056e1d1a3cbc02d016d037e35586850eaa037c3b5c85f0ebf0ec43cf40df8d5606241d880df04e61d1a06fc6850b3a0f241d880df08d2202c3a4869505720cac3348031043a20140dd474989ba13ba06fc6850762037c3a3c79f0cd11aae0c487d50d561e5c10681fd09da0dac41e804901d221fc391c24d10891aae3cb81890faa09e4276836b107a0e541f6887f0a82024c3f5824d05be02d401480e88c7b0ce41a184d08c73023c122454584e61f820c4c0e7031215141cc86388bf70e643364545831215142eec3990ca915162ee854503120ec41cc85fb0f3e19b22fdc399043618f439185fa8c7b09b41cc85a50d5618f41cc86ab0eaa037c24286b28c7b07f410682a70e910fde154826287eb0fdc1fa875881bf1d540d580df037d17760c4885481bf09cc06f454583121502293c3210a4e15122e6c17103410c36186803a8a830e641ca86b0861b14ac2c08540838709cc3a381bc8313039c2e681890386))) (q (q (ReplayFast.packedGroup 6 0x1f340b683e9010a189c09e87eb0df502161518084827b1a3c19186908157067c1938273000a1f340d4803302da07042be83f7037e06ec1a2849102b60fa404282a7027a03cc035822d0cbd02160d48273006600142be81bb02a6067c0df833b068a037445381e30af604b403080f3015602120e0c19f04e600140d4803311c61c0402e856302d21f040e080c311c1158e47180330ac6185c139870103ca2392380c1a910ed158e2b1880f033e09cc3e681a9006605b438081be8ac7203c0cf82730f9a06a4019816d0ac60704380c4910df5158e0f2880f02b6158c38048e5850e0b32407c2730f9a06a4019816d0fce0a1c3f5868c833f1f340cf47018e02203c33148e1868603c2445c2870fcd20ee41f850c8e171f34385883b104a222c383483b835200cc13988e08e171c2c0d4827304c600cc15e87c1050e0fdc3e6883b104a238241dc6930fd618b2385c2730f9a06a4019816d107607940aa82730f9a06a401981c108d2209438584bf094610dc381483b837e209437e47c1800a20ec10487c0864722b43f5869482db05b419181c08ac706a4139826304d2042c01980050f9a07fc2b148e182aa07021f8c4dd07e121de0aa81ba80671f340194825893221da019c033033d158e0df84910ac503763e680dd11c2067a06ec433035209cc3b0882506e203741344825835209cc17b833f02aa2092471c2730fcd238617883df06e121ee43d84fa91bf0a6c11947e58fca08aa46ec2d3059e08bc11481f30ea6236e03c85828f9b09cc06287cc854b0a9413348d982ca160a46bc06b0e79235623f84fe91a70e5432c48d1873a1952467c0c504c9233637f82950cbd232e0b1815d0a3d0c3618681289117124424086d08fc70f2c27c4669800a19a23a0c1f711150fd61a583f484c31d041304669849e19a22bdc26f0af51c262c687088f2722cc3c94493843a1c4a241c48309251f2e3e587e2860b0084182430380420c0a464c157030d231e1d483e4918b002403f48c3890e13ea1a7c337069d230600e88bf80420e2204ac0e9012a012245ec17f056a090245dc2770a0122e613e88b787c613fa45ac8b3000d1e663cc82448ec31d841bb48b3803a007c1224799803e1e62081c15f0a3d025e081809691630a5c253850a915f0cfc26a48ad89ba1cfa455c68903e21902454c68f03e2191a453c2df03c604b20d1c02d03450b2e09382cb04b205440e28520805f00bc05a483380f601cc2ef45ff89ba20ca29bc5ff065d04060808536914b05c40cd4247811e091a44ac3b71129227644e822891471f9411448a1849e023c05a43078b06227a00cc3070722006244fc06f04551ac624782808acb12bc3b2412d827a04b4024455388fe13ea1dcc291052614d422185530d620ecc1dc888b0aca07e4237c4df08de13c2358c4430aa613cc27a84df09c21ac43ac847703f117362e682368d6311c4358489d89ae13c244dc2950ad1063610d818d059922660408372912f0ecc44ac4e109e5224e23884f4831b08cc0c682288827104c41c4891824e1d62447c1f3024e0b4a03ac22f045201d42c1488d8a5a103c12a858300da08aa444c46b1111222e0f586b10eb2222626f84f0837308bc0dc822a82270e1c12281dd02260b1217ec4a305f9221e24c8500910b128c21e488389ca139c3ac488187960dd220dc121083521f61e584fc90f70d0c27e487980f608ba43bc487065d1d863b083748f4f1e9c17b421782360b3a101c217040521d610d8295046921ce1b0831490e302041ba486d85ee0dc2130c427085a1014130486b878a0ff42134225844a089c12a486584220d7c43e451985ea0dda259c4b30a25116e0ba8192817f096412d845b017e14642b2485f886616f242bc4330cf103d614680f5059d215614387d2874b0e9426d40f581ea096a16cc1cb05b1214e2558510824b0494169485183d20a5c166484f851e20e22bcc29b0a150c8623c83210af121260f9812305a5211e2198784908b10cc2ae484387421ab2291c523078513be1de847109dd2106362869f0b6e1d6241ec123081d20a62f5839b0dbd202e0ca814f032520260bd81928fff10e42ac46d18da20cba3f9c28f0fd707d416647e9873e1b5a366c7e90927122424986cd065d1fa637d86c70ffd1f2e24787ca8fc7192424486448fc3160c2af47db843a096a3eac121059d1f460c8800b03251f3e1a3834d09811f2e24a86fa8f8f07a414582cc8f8b03e407d850c8f730d341a5850885df0bbc26d429f89d20fcc14f479b89d20a74252850a8c3f187c1974745851e1d123c6c27b0f191e562518508853f0a7c28640b981720fbc1d7478d85d20b8c15688268ef70584322477384fe14023aac161045d1d4e14b8299081d1d36274828f07e11d16274873f8946142a389c073045501de03b822a83af096c11580b903ad154621b8558834b1174001c0030aa20692388c1ed05991c2630e86190a411bb634e86c10b661482358c1eb08d61d620ccc171046e0224057819901611aae13987448d0b137441c82cf059a13cc07d83a305fe014c29a85728cd305a40be82450482023c15a8049004e08240cd4635854609b412682df108a209a2fbc20704a20b7a2f1c54d072614f22e8c65d073e17422f0c55d073e15322d6c7130dc60e4c2f145a98dee0e3c376459b8b361d4c2ec459b8722) (ReplayFast.packedGroup 6 0x8c231405980b2008c0dd806b02260e3c39e86748227024c089824283770164296836b060e0164296836b0876028410440598a5a01640408023087615fc28c8093037609122bfc05900d614b4040802308c60e3c31186030a7a04843aa864104ea222c1674519871e1bac2ff860280b3008c02c852d071e1462296c0230816118e049838901260d440ac824488271c2c29f4059812602cc05880590e5d008e011877108661a32185c3e10ee508ee1c786888047008c11d806b0e7a215c3b7423b80460e5411d83068143024c050430785960374049830681bb20dc3c5841301b90c1e21d80a08477008c1ca823b0126082616587ab04110bee1c786228477008c1ca843b05961eac05082098e9a04840cf80dd871e19d2050c38906060e1c1ba837707520c2c1a98107015d008e1ca80230c42037405080810bde14ac0908159049207ee14382ce81bb0e54011862108760e3c3118093071200841818375070e0ddc17883a9000e10e430f4023872a10ec011806b014203740fd8851042e0bec115822f0bf216242fe821f0442058c12a888f0a5907ee21d80dd00d608bc0b0820902420b3c14381fb045618ec16986370b22088448342098c02181c2f88495086209d42bf850081bb026406780810d3214fc01982090c7d008e1ca8023012608ec06e846305f60c1a231c01d071e23ac13a87c281bb026406780dd071e102c375869b0f1608241d8816d8c8209cc0b6420983da05843a18195045e087c11080131189037613b87ad04c60314205871511320f84178850108c60cba011c0dd00460bec1048307871e180a17dc121059e0b4c0f985ff0d9e1a942e188dd0ea6058c18388fe84130e2417d838707de08241438816841320e416781210c19008e06e8023072a08241c7840b0a331c5428c86e4841310ec10482750fb207ec14382b707120c0c0ec8807015d08262f8863f0b2218ec31b812107122374181837705ea1dea06ec023071e082420580dd0c81082621d88e7117e0924104838882af09cc4738157117f22fc47a402383da05844828195022a008a0b9c8e7071205cc01088f4922707cc20744158a1a105416748f5856e0ad402481d911e9244637284330a79243e218832e902f205c124420982e20bec22041fb84ea055a0b4c169033607ec104804887eb0fd43ca490d859e0b3402981e70619141e02585d4815b009c09b80ac887f141c21f47998126093c3cc490b859a0b3c0f9830c81bb037429e489188de22444824187830e190a055c0ab0a5d24260f6871102c224144288299032a013e027830c83bb13a410e819f0f8e03d4186828f00a60b320c3c0330ab905ce13b81dd030d049e0f688150e22058448281910236049c0b982a082af055c0c3490791fe240a475c6030c82048448241dd84ee055a0ecc01b11d506ee12181dd0375055e124815704c5061e124826303b2061a482c1ed05a5206640c82ce8343093c0c0802d089a06840f288190599240e0f987529203045c08f840e91ff232c1f448fd84ea1dda10bc299042d0fa61f482288e9b180c3a685f488270a3c209819e906f1bac3a6867e85970b2c310416d8102037441b8545003a007c2e2853d02da0922165c6b90d3216ac339821d09d20a3c0cf87350e7a096c1668163059515662ac864a91f7021429e4185830a0ad4124461b8ff20e7430d42cb80ca0b2a47cc7e70a9923de1ce86ac91eb04dc05748f3828604c402448f181261eba477c0b1016e0244013804891db0a440f582cc8e33080c38c489987c22262293c527025105ae0be816a91d300a447442cb82360b2a475c029009123a609b80b685b3116416c468f8d1e10dc3b848e78606207a472c8370a89238e385854c916f126445b48438736210a470c2b90fa5217e42f86f891bf0ae412448db85e20cba2d6c0990b5922ee21b8530916b12ac19748a78736188243bc6e7086e14f22b2c5650605038e0718082904f0f4c3874825810a22d2407c629086e14aa130c70104c11f5e21788cc8f9b0f3c19746c787961b1a3abc27f0ead1dee42c877b0c211f06042854682a714ac042c153010900ce0a980328843054c21047b382a6209239dc1530e751c2e0a9870a81bb054c06e410182a6040204ac153012904b60a9812c8407054c101478d82a61e323d3c153104d19a60a986688afb054c2be432f82a60cba31ac1530c6903a60a980e880bb054c02e432b82a60caa3c9c1530fad1d860a987b28bab054c2ea472f82a61e4a102c15304091c7e0a9872e8a8b054c2a242a782a60a9a024c15300911c060a9871e8da3054c04280068ab3054c04285588d8f1e9c1b84691886e14fa30bc4370ab9122e3e5864b09161c1a2c0c6e5092a19021efc6df0c1a0f7c1e686d08aff0f841e583dd0a6d15ee13a85008ac709d427d4521805a1d8228dc14f0a410f0623883c109e90dfe1bf84da87ef11cc27843f1819e032a1f4c8db045d0d16465855e82a7054c363433b87b622ea14fc21d053e1cd439e828f09d2096c00682cd059e0194165432382ea08e20ffc1610321078e13884fa83830a8c17141bb82b2061a0cfc28f059d05b614383f082a710cc28d413d8446237a055c4330dfd021621b803384e600140d48033033e02ac2c0813d1116021209ec1ff092206fa042c273006606a405585810f8215fc0cf83270e16)) (q (ReplayFast.packedGroup 6 0x8ec208860b0d9616fc48481dc8097012c3f5858d0c32187426e878b09de0ed416682cf0f8a1d02025c04b051e185426e84f108e618443a8844680970e6c0fa8299052e0a5414784dd047610443fb87b908d611c423982d30ea21e2c02783b50326005c0c3830d0982012c25183f30a96125c2d086530bf218dc2a2866a88c70e6435a444f87661432223c1530bdd013e009804e886722ec37c441587b61ef210bc217045d104e07d830c8817046441e43f3901620221f6c4bb05990f8e007858287bf03dc03f43b390a20b3c07d890a871723ec301437f87ae13e21bbc305060d0d2e01380b686470e34375431189121c7a183c4550ee90c06176843c85f70ed4279423b8a0a0b2411d42f58c0e02b6056864485bb1914219877e84d302142a6423b804621fa11cc6310f8217ca113c46f044d08462a282110d55089e3f2822b076a1f820dec487035606f20c2c1850b9d071e2c18228830b13b4471407f801a15c403181c680cf019c26d4023804601fc33386f7030a1b841ce86b70e6601ac1bb82f50dfd061603f8184838f0b34167856900a6071c28d40a185a6044c489407f80fe028437a868b0046197410d84dd052a15c441c822706fe1b8a112c3bf0f15085e1b6878a814301fc011865d0d16085c3d580a0842f181410d8295105615c444d82cd059e08ac031814f038e045c02980790dd9063604380b0814301fc34580230cba02841128677042e00b40c6844d08aa1bc43a286f2844b01fc10b802301421bbc016865d0d160a541128875059e022408a8786844b09dc27e83cf07c6243a10bc07f0a821b5a0ddc07b061901fe0dd807f004608ea03fc1bb004608e41128217052a09a404c836b00fe02041ba87ff07bd09a626e8414847308e40dd836b0132085c3d5807f843616242fc8229113621d4399806300fd08e601185970e6e197a0ddc023072a196434381bb04721b7a0ddc3950d0e06ec10b83950d0e1ae434c85ab0c0209a414f867284d30e541ce86ad037609a405042cb811215c2134c02d0d0e09a431f8295031a115438686dc84d313b42094243869a0d2c287418d852a226c166882b02e2079422740a181421a2c3128023031a1972104c83b0ae102860508023041208ee328823b00d61cca11dc3770d1a0bd41ce86828217098c0858268844f08d441f88388413008c0508209044e184c316823989ba0a5420a4227831a089633285ff0be6020432f837705ea2342104c0a100461eac10486130bde085e14a87d48413008c05087ab031a1654329865700b217ca0f4c27f0a05042e08580ca831b0a540c641dd8c9202143c240ad810a14c2050c0ad0f5206ec04c839508160df4050829503d20fbc0ee88f683d31fbc11a80890f4223da050c0a10db50776180838b011208d416e87ee8377008c46941b78fce151a00ac015002e08e20c3c055061905d63e0863081430a540504127852a0a3c32740a182ea204c19187170882089c3f78015069a129c17683f3011614e429d822504be07cc3e84023804602843cc85a880ff00340a7807e8143008c05086f70b521fe41ce86b68143008c34a81870b5208c431786f70b8e1b4c38281270c9a1a9c0498387036e0284307812105a60b3c08981f303d20a1c207828d0d0209ac12481a71191028604080a0830f008c3708023030b0e5437b40ad872a1a1a011c0ad0c2e02b43458023030a1e641828715005a0c443774185849e1b5c2058541012600b405a811503f615b20b6c56304ea126424384fd07960cba056c1870046093c0b688b30f3202b41c78184815b102c1278081015a023c1c78715005a23a405b8049022a22f40cf867482db05b41828023071e102c38a802d06221b92056c081049e02c4056872e830f008c3cc823a830b06041278603024220620b9c02d062102ce00d80b282db1e6401140dd871e1b9202bc79106a1008e02b868b00461bc40b686f501ba1b5c31285b30d3a1b0404c80590c0a07740408677037605ca0b6c05702da1a2c31285b30d3a1b0404c80590c0a1d5c0b9c9090c8505b602b80230de21b5c06ec5410ff20fb202bc05700461a3a02bc0570046203a02bc0dd00ae008c0b98081071e05b430141738816037602b802306fa024c06e808107120d4421b816d0c11037601183950db61fe447b405780ae0bec02b80230c3618a202bc05701ba04843ea82d3042e214414781f30cde16643358113081d037602b8185030e05cc06e418780ae008c0b98093070e0fbc0c387f9073a19b42d186a90d2e0a7a0c3c703109e19ea0b9c7ab02e506162fa85f90b1217f414f417380ae0e5416540578046015c1c7816d82420b3c143816d02e61af42d7869b00b105ce0498249088e0e220b6c5bb0d421b2402c4057871e015a019c0330b79015e011805702af200c30440578046015c0ab86bd0b5e1a6c1ca86eb0daa1fdc3c5821710a20ec41d98335112205b20abc1570aa20e543c583b106ea1a420abc0930b761a84364870302ae1fdc3c5821710a2191c1d983351121015e43b82770fbe024c0b98389030a00840248137015e015c07581b7070d008e011868b0c4a16cc34e86c10132061c33b805903b9061e31285b30d3a1b0421d809900b218144848186837709cc2da878b0762239202cc059022723fc110889e80b3214448082cf12060b4a011c0590476) (ReplayFast.packedGroup 6 0x15b4411837680771ecc2804039866a02fa00cc04f032900061cd8000801f07641874001897207740b1823b0822059c00080390e1a00ec00783db00321ddc07d879b0cf103ee11d84b902c6003c20881670486005416682cf03ee068418640198486005431b83de801f12e40b1823b0822003c0b380010b2a195c00c864e807709fc16681eb060100e62fe85890bea006627482b6800312e40ee801904ee08ec1ed817502c6059c0bb8411059200ec01c81f703d6226c00080850eee14c2000c571000203fc28784a305d500062b88243002a000201cc4b902c608ec208816702ea006416881a101f600e42528129097e13042a18333096e0e641ad40fb8972058c11d841102ce07740ba801504ee0f6c3ee81ba807700540eb4019847612e40ee816302ce05dc2f7870d05ee17c400c81e502f6181c1eb83c702de06dc29b4019847612e40b1816708220b4407d8156800300ec29a825f0a9e15cc29d801902f200041c6808a83af07c4168850108d212fc25281bb8342061c26141758972058c00781670be61c340ba41a181ee1f1426b823482ef12e40b187ea82cf01ec00781bb0e661cc4330401989460bfc39f400f8972058c11d8411001e0bf416681eb059e04543868167003207740dd8301062e0f6c13f8177034217ec274821d03ad05de12185bb02ee19ea18bc2430b1205dc2fa4301848618cc2c8817681f7090c251873f098212fc180850f09ca139c199805501f6149a17ec4b9001e058c38681670032093c0dd8157104a0b3412782c90c8e0604122809308f506ee25c81630486128c39f81bb0a1e005c21f42f784ee09d42f840198032003c11d84110972058c16687eb03d618742c6861502ef087c274850c803312e400c400f8972003c0b1807b04561cf426b873f083d059e11d84110972058c0b381770ba613a42ed8585056f1e6c286821f859e0b34029841282ef12e40b1817682cf12e40ee800f02c6059a0c3c347030d05a60028168837b09fc45b41b784ea06f20c9c24d11e106161a082f682cf172c38681848033003c0ee816304760b340fa81f10bde18441ed82770eee189a007c1dd02c605dc0c9824f019e0dac1648243059a0b3c0f281f1022a01ec35f822f0456056c26b873f0a1612f417582750fb2003c17e85bb056e060402480270335003e03d822b043e136411782cf022e0b340f581f703e2062c01d8535120215242ad81670016006400781b680331a7c37c83810342006435942eb875622a20c9c1dd03261c3412182cd059e0c6c0fa81eb0c321844480807b070208ac31384d9036f1ddc1d8836e832709d438686110c7618dc2c8805882ef05dc2ed858504620b3416781f703d6045c26d840e82ef176c2eb858500b1058e0ee823b08220a1c1478295052e0a640bb81630c9e195c2ca85f307b609dc0db863103e20baa0b1c16303260a3c2e9824f050e125a0c9c16302ee0774143819305fb16142b6831c83270a1c14c8297047610440c9824f0ada1dac41183e903ca0c5c242813b0cd21514013803100c214f41b185bd05fa1492242c2c908f70e3445543e98822064c127876b0f9e0b4c283830c862f0e3430141938b9609dc0c988f90b9d064e2ed81f105a6061c26084a30bcd058e0bb828f03ba08ec20881630cde16642fa861507b62424319827f051e1ddc33c417b8c0e1ddc2f8416384760774143817706360a6414b829507c613b420881630bde0f6c13b817b03e218443f3852a82f717bc13b861d05d5058e0fa87cf05a624240c3804f0982130c4058193032a128c250817b02c6152c12a8485062e11ea1f1c0710443088411542eb8a0211a41698187098505de0ee8177091201ec11584d9052a0a3c32785950ca6195c282875307020fa4466858306de05941d888fd0c6105de147828709de05dc337866b0b32016430a824f092d05de277828705d615b418e848902ed0c761c685ae82ef0a1c277824f104601ec11584d70f72087c0c58297052a1d4c25a8177071a213437342eb80f6077411584d70f720c6c24482ea8637004c00b858d03ea064a175c07b0456088410f84d9045e0a6414b875305d61864384838102ca189c1b783e30c210bae03d805902c20bac18b831b063a18dc42083e306dd13be24485850bae176c02c8297052a1d4c26dc4b500f608ac10f8177109a179a253c4bf09820ccc1ad449790360e3433a448983ee111e08f82d287c70ec447e438187d20f8c11541dd8736012e0ee87070096111c36786a50b860e0433283df90ea0b3c39983df10550e062e186cf088e06ec38185eb0342118a0ddc23b0822128c285850f059a0b3c26b80fb03ee07ac0dd822a85ff143c44284d709ce08d41c082fe888f17ac1438295064719942b6832283bb0e6c0ee86cb0b7e0fb40ee85e90096218c14382950ada198a1f6c4dd0a1608ec208838d059a072c34241dd87da0e6c14c8295009614140ee84470fae19820eec299050e0774223c78b076a222426e84ef0476104425183010f721e5424b856f071a0bfa1f6c4dd0a160fb427843f3849e1dac2ea41dd871a179c127856d04820604373404b80961c1c31687f30cfe08ec2e186cf0d4a01641cd860d0d9e170c20889090ab1012e1cd81dd00961a8c365862b0b7e016426e823b0822113a0eec04b051e19f41cd804b0d961a8c31585bf00b2)))) (q (q (q (ReplayFast.packedGroup 6 0x70211bc0730fc9018e2748062800713a4001423384f6230a113c13904a21e5a106c2e905c6083415342218546098a0ddc25101150696390816f081d0656035822a829f13a43ae40d385d20b8c156842080030e6c00040698242207201cc4e30512088c11a825b01ea0b3c27884f300d20e9c0698038825b09cc09680f0827b11cc44484f109ea130c27084190375013e1668191032a03e40e7804e81fb058407e406d80da088207ec4731139014e2378053002a157a066c3ad0199022e17482e102860a9a032c237046603f40454003830600343f8825b0a1611740a880650005018e0c1800d05360da409e87f10a16018c0a781a4834f23b41e082250526069a112c889112a0f043ac8741088d049e1e98375024e0f4c394837105e205aa070c37105e20382093c3d30e1e0cb4192806b024e1ca427e849b04ea1d5c11283fd10d620bc04181330191089639e8680824f1ca4093847f065e0f4c1b0842307fa1e9437f421789d215e20fcc36509a505d626e88390a160b343fb84bb02e907ae14a83de83af03e402741a7912a0b3416781170e8104b6139812d034e0a920e6c12105a5060e14e8259039a142a0bcc325065a126a059c01d016502fe0bc80990ba205e42d68179017e075c1cf86430d3a1b042d986f303e2060a0ebc0990b26075c04dc2cf013615c20ebc45511820a1c2898515095612c4203840900920cbc015835f05e20c520bcc0bf03d6085c0bc81f907260b242d786e911561af434d818282f305e40fc41b7836e059403a4179872602642d8859b02f2075c301421787261902108c29103ce0b320fcc3930cb507ae0f582c908020e1c460879d03f21f4c288872d021e078402441f988021f4c28882bb08ca11141aa41eb88021e74429873b095215920c1c8ed0e1a0b4c1498123030502fe1cd81db017e0e6c36f863f0fd2238433984e303f2238433981eb0f3d07e61fb86dc817f0e6c1cf86d703b60e6c31f80bf0dba215438640bf8736196410d80bf0ce60a2411a809b059d07ae1d884a91085076e1c986d4817f0e6c20087d30eca0a1c15d82bd0d7600f405f88210c0105e622a836107aa05e20ebc0730e6506de2c181b683770cc429141b7845601b40ee41839056057c4158165111905e63f6826082ef01243c9871a82e3120c366847f0df505ae230832e820b041416140bf8e021ce41e480bf1169059e246832e82a7119c0ed8354824f12341bf40bf8e020f6439c4053877a11dc27a404b8dca1bfc3e986ee80330ef4449401589c20bea000c0e70002211c00a81eb01cd005600a80530d9e1a942e1862d00b2014c00c864b0002039c24585c5002a18b42e186cf009606ec208860d017e060c1d9844f0cca1fbc274867f100a084205fc60d0b8a0a3c368867e80330054029862d03da0b340dd801500a618b40f685c30d4a1b3c208801880a7089400a8053024e02fc02984dd0f721e2c1de83b509ba00040dd8411089e167c28581790fed049e2f7861102a61854229878a817f08941478053036e039c26e8001071a1ee40b381270cd619d404984f1017e05dc3c541678fee1e2c1da83bd052a0a1c26e800102ce08e43dc8093085e09240b880bf06420bb422086a0817f1164361405381ce00543c18161042d005602581b701ce06ec00a80530c96118c105802d02d61e0433281711135014e05f84dd002a08940c58001037610440294015802a171439b80e6802b06ec05f804b03ae089400a41d783ae07e411341d7836e039c0dd816b03ae0e6435441d78732168c34b81d682d7093c228802d060e05ac1a842278b2a194c0eb41f989ba1ee2070c439065d02fe0db8295017e03820fbc38d07321aba070c287064502fe0258225052a0a3c14381b701ce06ec1c6839901c202fc2f9856d0c050386327856d0ce902fe05f86550ada1aba05fc13b09ba11441b0802d10e60c1c1798021017e196c2a380e103ee1092070c3c9065e06b413180e104d507de22883ef07f6100c284832f0406127c23e84ce836f06dc07380010bd207ae18881ba836f176c2c285eb036e0fb20f4c1dd00fa059411741b78b0a175c2ed85eb051e06dc2e585d304d2075c2e741dd8a3e160c0af822883af1fdc3c5847706da08bc0b282268033058400c40e781ce1b620e5c6d503430e4435640158822005412182cf034224320c1c0150486214416781a11215039e00081bb01ce179437d81830c0e1ed40ec41838376039c000818303ae1b1434f85b700f621e411582cd059e135c08f81170a16072c48088d90e4107661cc86b283af000437d81d70c0e0f6c0f487110c89075e362869f0b6e0162094c45509a5039e0c185b70d8a0fb437e40538a160b3416781cb00a61f140fc80e70251060e36c8505119a0a3c33c81bb050e060c2f280010b6e1a7c36286fb03ae181c1cc86b3017e016431341d787b609dc467833b11aa1b320c1c1830377141416480230476177a0c1c295051e0a1c0c185e50b6e1a7c36286d90cbe19e402580bf0c4e016430380ad0c4e1b1434f85b7082221640f68018836f08942f541838d660e6436c417b873217620bcc459064105de1da83bd064105d63fb878b066a0e8c16c416f80ea232c03681b882cf0e2c320416381060dd20abc45504061ec207fc183047d03ee0f9844680330a5c14c805900320b4a05fc24f005a) (ReplayFast.packedGroup 6 0x155c02440a3877e028a1e4c24f0336028c01382b685030b44280424985d621c20f4c14502660122029c1e900a509160d88280820b144428a8249048a0784082436d83de079c16540a186da02821e3c51f06d90f161838322852b0a540ba43bf84020a721dec7b10a610ee60a382e6876b0a54008437f83e6116a0d6c30506450256074882d0129042e0d6810a84b31154182831483d30f8c0f441c585a213e20a8c21d04b20b3416787350e7a01b40e2815106f6003428f40038e7a000c39a42898512004207cc0f905990c0609f804883a70bec0e94135826a0c040e340bd83aa12ca05dc0bb017a0dfa160c2c105fe14520a4c135029201221d9c31d0649026e14a809a86270c1418943ab860e071a1a3c455068d0e9e17b851480cf019c1bf4321866a1164190438b85ce1c8c102402f807e00ba1c2c093049a051c05a802901d2206a1c0c0e1000d07461758374827b0bdc42940f985a603e423984bf027a074411242c585f60cba0dcc2c503710046162801083530b140d441a5858a06920d3c2c5034d013e162804e80730b1401c413d858a04f20eec2c503b9014e162805283af0b140eb4225858a08921bfc2c50e550dee162840a843f0b1410f4377858a1c82050c2c501410dbe162888280b30b1402c429f858a0a7a1b6c2c512010c36162830c86d30b141dc4367858a1d4a1b2c2c50eb10c86162832086c70b142914361858a110a1afc2c50abd0b2e162840e85430b14150424185e60c8a10cc24104310b1616282ca86bb00b40a380b505ce0244131435b828e02c21aac311065d0d4e17982f10649090e183824286a31c3c1788311121d017e195805f06490d36176834486930bb427f4347860a13521a2c317065d0d0617b8510867f0b4427e433d828e0c8a0c1c4e90305028e12880a28483093412042c384a20b0a002c24b00090cee20883e6867310441a941c38822070a0e3c42b038d0cc621481c68657109c0e343258846071a191c42d038d05160a281c6829305240e3412f825e071a099c133038d04d609a81c6863b0fec0e3431b8792071a18bc3c7038d0c461e281c6828f051c0e3430786ce071a182c361038d0c0e20e81c68603100c0e342ff880a071a17ec3ff038d0bee1fe81c685ef10040e342f386ba071a178c3d1038d0bb61eb81c685d70f540e3413b8276071a09fc13f038d0b661ed81c685a30f4c0e341418282071a165c0f70a390b161a4834d0879022e136808a838f211437741b987c620ac00a801911120d1203ec1b9119601f40e34235877e1f92051c29d02fe028c3c74011843620ac11580110469068e22a81a28587050c1a54257839e063a0dac33d06720c52096c25704be06d4061812c805f023c0174241858604c410241d3804614420acc159048104060e981008587086417082ab053906ee13881ba856f03a41734219849a0b8c174821901d10ab614382ca842f128c10b42a7843620120f5c24f03d506a61698161009d01fe04780488023004403f408b841a022c098825e810b06a4042810a81a7211c37d4005800a034a109c00504250836002820c837700140dd412d800a04b2045c005011505de002817682af00140ab42a5800a1b4214ec00511e509a600288ee830300140c04263800a1082080c005020102560028094840700141014261800a1e3212fc0050f4d095e002857c84a7001431a4189800a0622074c00501d10176002805c849300141954245800a1e4a121c0050ec108160028204847700141534239800a1cda024c0050091077641587330aee059403781dc800f0014003423189620ac428b41538876054a116c7fb10bd07ae411885e83031c6442f41738f46217a093c7a110bd03de21b885e8167060442f40878896217a022c44d10bd010e21d8456807b112442f403388760d52011c4af10bd008621a885e803f10ec182401d88760c0a00dc33f06860dc2008c0f7059d00160108005003a049c0108005003a008c019801f004216842d38011000a006c3b8803d03d614bc3ce85b1072216940b985b8807b006c00f821b0462094c0ca80b28037007c10d801b003a051c0ca80ae806708ec2e2801f008a010c01e80210036001400e853f071a0e541cc839b0b6216d42d28587070a0fbc20085c91072053c14a86710b3a1c740a38251015e163c0358087045a08e40b083f90b721dfc2e0842f0fea00ca11dc01f008a010c01e80210036001400e82430a7e0e341ca839b0b6216d42c3838507de10042e4814f0ce208ec2ce8147015e105404342438042007412185a507221f22121c243104e16e2121c021000a0074093c55d071e1f2200fc25f003d008e1c485e2803f008c12b8597008a010c00f801d024e14141244127800a14bc2cb802104c216d4093853f0736161c1c682430b61049e002852f048a09842da8021024e1e742d283910b6109862cb802104c2207c1c785b084c3104400285e084bf23042cb8005116609342f14249858a0922122c03d008a010c2e288c10b62008c1c686bb09c60e442d2873d09e601ac2dc83b106f5090e20087468047165c0228043007a008400e8671071200142f1801d003e237c2e4800504920a8c3b88245003616842d380110046093c11d858f00b214cc09d87ba84770014000853e8473037c1ea86ba84270944138808b05c6084c15341c1849a)) (q (ReplayFast.packedGroup 6 0x160a053c3a1073e0e6c339867906a219b204fc307027e0c8a01bc037013e029c4218778806f00dc18b83050766027c05380ff0ef1029e01b831700b6027c0a38025054207dc0e5409f80b600dc18b87a5013e0094363409f806e0c5c02d87b702c5016e01b80c7038a09e404f83170f4a016c3bc86c706ea001c0d6806b0152029c099875502ae1ccc309405b80b602ac0718037013e0c5c3d2809b0cbd038e01b83170f4a1a32063c037062e1e940c6409f806e0c5c3d2809f0132031c19f86c706ea038c0d640c7813e031c07fc39b03b5036e18b84f8813f016c01b83170f4a1de404f87ab0269027e01b814b05fa1de4063805b062e1e9406d8305038e07a409a83e306ea0ad404f80a901fe001a06dc0ab0f4a036a0a5c05b015600dc18b87a5064a0c1406dc6c70179031e01b831d018e1ff43bc40c7818e00dc18b831d075e0cac06d84fc818f026401b8317063a0ebc27c84fd04f20914063832b00be052a01bc26d034211fc01b81c50319068602d80ab006e0cbc24681c50179063602d8135815602f634680b581ce1b6201bc0bd08fe071401b8779016a08c442140b58aa60b54121830d08fe07143bc88330eaa229a01bc147017a090c2a982d508fe071419380b5031a0c1409a820509a212b402480370b150636186818d034215542ee41a188621b620c6c24d0126063205ac0bd00b60684002824d016a09340a3824308fe071402d8305038e023c0c641a188fe07142a982d5053606841cc838d0c4608c435741a188fe071431086d50462068214dc72710b6196214bc14710cd090e16c827d11a908c610a834682cf090419740bd82ce0cbc176834911721e94138830d017a041614d8778817b0bb40a3824080b7016c082848d058a0a5c05e82310486145214bc105091a016c1a2410580b60a5a05ec105017a0bb427c4105891a02f602d832f05f60c5c082405b8956144423f81c5095604f417f83030996134405e82030092016c1f48021003e10c402182f9061d0fa623f84f8860711fc18184f8825b0b2406f812d03110f9e3af837487cb08141dc43e3867e1ac40e241d383a602aa09dc13b06190f863e6830c87470b5411983a3068a13f20e3c323118e071a1efc5ff06190f6e438830c86e70ec41dd837301030204186426984d20c320e8c06b00e6074418642a1862e0a821ecc7bf061902c62aa830c80ff0bac186402783d202dc058802700fd0926124830c87af050418643a385da0f52186c2390c0d0aae3fb84dd0a1620e41d1832084a707c407c4151861a03460db82ca80fb034400cc4e9051e054200ac3e3002a0064444807d06bd082e0a38252837f082c1a34035806a06fa130c24d05aa098414e82ab03fa0b820aac17109f502d60a3802f040a0ee40aa80b485bb005c36c41b1877e0cba0c7c18f05b905e60d8817880c306c403043d5910e0b72096c12d05b9022e04582dc810b021416e423384660b72106c20d05b900ee01d82dc817f06c405f43d38af60b720dec1bd05b905a60b482dc86170c2c16e43d18fce0b721e4c5f705b9097e12f82dc84a7094c16e418983120b720d7c1b1035d0f162f682dc87831f6416e403180620b720fec1fd05b900de0d88036835706ac16e43bf890e0b721d6c1b1093909fe13f82dc840f081c16e41bf837e0b721d5c49905b90a160d8828486e3120416e428389220b7213cc48f05b909d624a82dc84e709d416e420b84160b72134c27905b9097613982dc837706c4141413190961fda085c3e107960f74138800702160cba023c251008e04c4134414f829e06ea0d9c33f0db102ee0d98475017609721b7c6d90dfa1eac303427b84f61d0c16e426d84da1e92189c3010dc90a960f882d285430c7419541058656017c0824297869a13e2136c31705da243a112c86505b905fe26e88b1052e05d2068c0d102fd083e3fb88ad08e211ac14b8299044a1e543c583a306c505b60b682dc83ff0c14189418f841e09b417241258752071a08dc2a505b90096182833c802f0e6c2f2401383da0b4c08d888f059a20540b080090e4e063c00b82a0801300240f682cd039e07fa004c88f03da0494169811b00260b2c294816100120e740124009801208ba189c1e9038d0c06168837105ee0e0c184832484c3098416e42e9841e0b72163c26d05b90ade1dd841a83ab094415b829d05620804170410f85c60ba4163810f03aa012216ac27b05b90ade17182e90566098a14dc4930cf1096e097830084470e7c2f2414f877e084a05cc223053613a412d80b9029d070e1d6810d0385039e1cd80e680c7018c39a429f89be13841af4221860a071a080c80d02020882123c39f05a2058a11ec3c1112a044c444835e846308c40a48330843f0f7427c41978722015a0a2c305064903960a482e6812f092c11f809705cd028e22a819680c305140138061016e028c0728322833f0e3402b4197805a0c4a0c1c38f00af244440f8911049e024c02b417f843a0a3c274829f0a1a060c10f40d1833e05fc068873c82ff13a414787da80ab128c38681f1052e0a6426082d3097e0ccc02a846d06de0fd20aac3e507520f140744005800e055400240b5828e0ee41d580e881471d2c1914005814605fc12780b5000a028c1278027032e0ada0bfc00502fe08f2002c0a3000a093c1e4826305aa091a11ec08f047a) (ReplayFast.packedGroup 6 0x494182840c81a303440b441a18e4e197a0bdc0bf01f104960d081bd06861ab41c6817b0d5e06dc22f84c7024906f60d08399023106de0dc80aa83571d241cd85ea82f7210c0bd41a188c206820d4c869105106861a18354824b027c0f4812483371c5c0114125824a0cba068c3a90155030606880c1009105f622a83050ec505ae053810082d30d0c0b54111824e0444116403d807a07e209ac13509f901760be802d02d2066c04788a100ba08fa0bcc1b9070d03c601880f082ef0fc4135411b813603e201ac08100690446088811a82df0a1c07c412f83720e0a02fc32b00be04bc024402b88aa0c140248203005606a418a4129840604a2083c305035a115419281070032080c41888da80cf0bbc03340cf819e09120b1c0cf0675058606782848193033c06440eb81d60c32078c0f1061903b6076830c81df03bc186414b84fe0c32097c12f0619051616c830c827b0c6c186412b82560c32018c031061904de09b830c827304e4186413584ee0c32091c26f0619047613e830c818b031418640c381860c3208dc505067102ae28880aa8203145405540f98a2602aa070c2ff0155036615d80aa81af0af405540d1856602aa060c2b1015502fe15f80aa8177101c05540a9855202aa053c2af0155027e25880aa813b12ac0554023804602aa04dc2b90155023623680ba8107002c0b0407584a20d72013c24f004d01b626e850a80b70b6c0804051858e0832026c3a1015100060008118806b052c186400b8472002a00cc2fb0155002e1cf804d061a0e6c08c82eb003219e400582c9006a016c03681ed0c4e01d40558051017d01d6005806d03ce07bc164803500b61bf425c869f0b6e0e6c068406d859a00d400c86790d3e16dc005804d061a06dc1cd811905d616dc169812306f60d9c10880ab0cbe0146160809f02ed00d600586fb03e2006434f85b7009a0c341cd8119006a03e437e403585d619e413b80070a02006c0bc80e110d9006634f85b7001600641c986e507421acc1cf839b0232020c02886fc80170e7c1cd811900da00d4005406d809a0c3409a869f0b6e006600c80aa809b0e6c08c809900e601b404680ab01360e841cf83930152013425c8074809b16dc34f80350dfa047402682d2811b01b41cd8119006a0e7c005408387420e7c1c98313015101b61cd811900da033c04c824680db1a7c2db811d00e60e6c37e839f07420e4c05486e500a202ac16782d3045e01b414c81650205014608c869f0b6e029c12986fa806b0e6c08c809900690136055811d059e0a640b7849303920ddc026805100e601b404e80d901ae02341db80c080eb0d4403a831106ea020c08d80cb8e7a19e203ac0d306a200d41c0836b05e20cbc37e869f0b6e1374107802080170e84054835107420e4c05486fd0d3e16dc37280a7001601d427840a785ee04f40a2835306a9002e17b83870112034c0d0846b08e2074400587e480eb135c03a4035806a0f2c3bc80a701960e7c1d0839301520c042c040cb806a0f2c3bc80a704f2034c13a80cb0a6204d405584e9051e03de39f80f681970f2c0b140a786160f4c0534035837a00d43bc80a7861a124c0534035837a09cc0e3832f077e0f4c140830d024206ac1df827305a60b3c0f28287006a099c01f80ca838f0f741ea41bd861606f40d841a985e622ba001c21d000506961ca81188207040c1b64191801a057c148806f078d05fe12e830c82c307b40d4415183da03e208bc1f502c20b4c1d081a90e22064424481170226071a08cc2390db1034626e84f109e60cd408c829906ce0d8406881b70ad615d416981a5023a0f0a08cc4dd09e60b3c1558821023205420b7c17f109205bc1bd8367059d072e1cf8778834b0c6418f847881a303440d241a1847206820e3c1cf059506e617b80aa8343068433c84e109e211cc44a82f48343087427183a509e5055e0b9884b000a197c0c681570619063642585b70d3e07720abc26f0e4a19e2087c2c90eda001432f825102ae05cc28286fd0426043c399806b06b505ce002865f02ae094416481730d660e743b6818d0df61ccc3fb806b08e60d6c15683c8831b085414b4173800a197c0ab821b04a2011437d8215100a068a022c02d000a197c2828251008a05cc14e882b04021d3a0b9c0050cbe086c12881950f2d055e0ea80aa82831e5c063410b906a19e2063c39d0d650116002865f008a00b4128814100d602ac10b8679044e02dc18680c700f61bf408586d882830014399865e825b00b4128821508aa0ef2085c10b06e902c6039875480e30fac0388679072a1c9c0588141025901c61b5821b0b6e1a7c34680bd07360e540558011045620ac1438293052201ec03888cb03720b2c37d81f302e60b4c0eb837e81bf037c37d83990d66009400b40b987221b92056c1570db202e410d80ab017a08ac03d80ad04f613fa0abc6d910c21b642aa830d01720e9c1a082f703c2096c19540b985b20b4418685550db102b6186872707560efc19783cf015a02e433c414b85d60de2071c6d90296038c37e414b85ba1b641ca80e7817a1b6407380df004a0762079c0f3061904fe03d8234826b046c33c40ff879a0c32071c395006d031e0a3813907bd018e10d80630e7902a63ad8524812b092c04a407583a208aa005c39b073e0d8c1af811d00e601d4115809d0016))) (q (q (ReplayFast.packedGroup 6 0x1792009c68d002604e42f2839f002d004e00b8223000e1bf4009867909c608743468269002e16dc0b9862700620b9417182e9049a1bec32f873309e211ac2388229112e00340ae80668063005c00386fd00d21a3433c826902e6189c0408287014e030401b865f006203fc43780eb071e0e7408481270dc9004e009868c80d31e2400b40138152004a02fc24f06960fca01fc20704960b7a01cc68d002709a4009401b84d2006c11d4017802e002c2f28249000e1bf400b8119007e00e41f58678807f046402f803f0cf1017e14382c9017a1a7c2db809b0022197a00bc68d04d20f5c00b8679043a00fc36c807f00d20b9412f81fd045601ac077810d00bd01a634683d7002e19e401f86d900fe087413480690cbe03a4018819501e501f602685e4807701fc040803a80d3001c37e868d07ae005c33c803f0db201fc01b828709c609a403485e507260824372406980fe02040b8832a807f001c1f586fc806f09a4060803111ae03ca00bc68d07ae09a401b86d900fe006c11d8016803703c4062801a806f1a340288269000e1bf400b82d7031100ce0c280cd01d9005e172807d04bd001e00b868d006e069401984ed000e002c2f2803f011a01a432f8085019e048404d811b02022414313824f0ada15840e181af04d501a600b8037034a00fc046803300d2033c042408d90fa0552042c0170d1a00dc0d2836b00161794276836e80d300cc00b868d0e4e189c01f86fb006e069400585e507b204841c7839d0dca1acc22a802d03f613b400b868d000e00fc37d80f90202027405d832f036a036202dc0110e6620ac149806f00f2040a01fc0170d1a00dc0d2836b09da002c2f2836f0066005c346803702420a9201bc4ed002e1a34003805b0cbe00fc33c821d006600dc37d81f10016179434f85b705a61cf408a806b0e1a1d0c39a828705160a34313816502be03e4127849f0f2e130425f86b306ae0d640c3846d011a13ac1b2405b807e19e400b80850d1900fe27680170d1a001c01b800b0bca016c3138069015a197c04d811b07e607ac080803f02a600640bb40ad80d2005c3468033006e1bec0f8869f0b6e01ee16980110e6606444154069828a04d202dc0170d1a00cc01b86fb03e213b4003869f0b6e068408b811b05a6127c041811f094e044c2b3403389da005c346800700d21bec01981a50f961f8c27c83dd065e027402d8121016901a603d867900b6005c3468033001617940348627010a060c32f40858d3e16dc144407b806605b40d2403380b613b400b868d000e002c2f280330db20b4419f81c504e60efc1d5832f00320ebc1958133019100ce02d807b0196021431384ed002e1a3400380370016179413980ad0cbe026c08d83c1078a00cc0f540ad8aaa016a042c05b00f60dac01b86fb09da005c346800703ea02b439e865f0cf2026c08d8273078a127c1a687dd097d019600c832e80b7052c0614047829a14c200dc0850a61005e02d806501b60e7c2f2814f0cf20e3c1ca86e50db2011c03283950db2005c00d82d50351036e032822300ca13b41ca836e80cb016c00b8065023a09c427b8679043a026438985e48133001432f873300d601ec0bd4075837205a2032c05b021e01d202dc05b0bca0e7c313805b0bca019404c80b10239026602d80758bca0e6c0d9405b80ca189c02d827100e9016e31380650e4e197c1268099028603a4170881500b619e204cc1c100eb205433c406580ea179416a806480eb0b5400b83bf07560cbc43e86d90c4e098432f83950159019600b823307560cbc43e83a3072e1b6200bc0db03c608cc33c8017102a189a00bc017038a088c00b81e30cf2036c27d811d0466071406e8047800a197c1288099043a1a7c2db837d0e6a1ccc0ad800d02be01ac03782550a42011c29c8263114a019200bc6d901b60cb419384fb09f204740b180170db2051c1c686e507321acc1c2865f015a189c03a82870ae20944044876881b7036c197817f043e1b620bfc0db065e13e41ca82ec81b7036c27c83cb0f11049e09386b282f70dd436c4175893e066a0b8c0cd01dd04f601184d3060e015207bc84b09e103660b884f881af027408d40c389f613f443d83bf07c102ae20b878a80fb05fc0618264807305fc009c3d10a61000634f80010cbe0a5401c8679004203e40e980d701b2004a000c00b0bca1a7c2db80ab000201f40ba88010cf20a1c0f5862700b2020409d817f01de03cc1e080c300620122055c0210156074c0bd80e100270cbc112804880131c440f6800904ae004a069c0e1020102d60fd80f880ab030401180f8809f029c1734007800e1bf201dc13d0069001e05a81ab006e0b4406981b10016001c01d81f10b6e1a7c1da82d30cbe1c3414380550c4e216402c804e80ab002c3bc805700aa07aa01dc27300760f44440828700d608ac26b80f6836316dc34f807d0cf106ae0e580dd016a0dac1be836f0d3e16dc02c862700ae0ed432f41a990fa06c20b4c3930dc904f60c280f2824b034426640618772058411d830700c103460b480d108d21fdc09280d1062200041d480370dbe1a4c09e8147044104f6092813d07520e641c686af070e024c2aa8654824b04f418883b1006e049436f88330fc904960688469076200dc0d540d1806e0494068809f036e0ea418881ff035106de06884c9098a) (ReplayFast.packedGroup 6 0xc3598011001d000e00486270006004c05885e48027000c2db869f000e1bf400480010c4e0164346800f049a1db411e86fb0432058401782a307c9000e03e85b70d3e001c37e80090002189c02c868d001e09341058679047a1bec17483b9050e000a007c0090cbe004c00386fd0cbe00240008089001e005400d821504a201840b9401b90ba003e000865f01120024007801b0026081c0008251008a1bec3be81a2803701f432f80070dfa00040078089001205cc16386790f3e0ec404c400f8002197c04480070dfa002434f85b70c4e003c11e86fb060a200419e80138e6601cc2f2400f8c4e000432f80890592001c37e84dd00121a7c2db84f1047a013437d85e50eda018c3c588950cf20c840c7828700d90006000800f00261a34125801b009e098c070816a8037029c125882d0291004e009800f0002002c2f2805706fa006c00e86fb0146007c219401d800e1bf400585e500ae0e34042401b8026003c000801980161794127877d00ba14c2009c00f0002004c00bc68d000a01f2009c6b3001e0004008c00b032e1792007c001000e197c007868d0022004c00b823102fa0c14068845f013e0eb40a4802b01c20cc200bc65f002a0042009c011001e1a3400086b3002a004c03a40158012001c0c686fc8023003c3468001040e1ccc3468001001201ac03985e504a21db4033400f80121a7c2db800f00b601ea007c00b0bca003c36c8001002a00440df802d01a2041c12c40118d66004408081b90171004634f85b7050e004200ac0070dfa002434f85b7034e1bea007c5550011000600480070dfa1a7c2db86270002003c053823d0df6005400b85e50726012a00bc24d04320f940b0808f0f5d005634f80070dfa002431385b7047a1bec000800f014e0ba400b85e507361b6402683050202005400c809f013a052419782f102cd005e12683b8801f000431380070dfa002434f85b70cbe003c11e86fb02ea0c14393801585d21344068837105060194192400f8cbe189c00386fd0d6601342f2800f01fa1bec1c881750ecd003e32f8627000e1bf403886d900020b243b680090d3e16dc11e86fb02ea0ba402883110c7a04941978043004100063138009000e1bf4346800d000221640f682d30eaa03544514001802a16dc34f80070dfa002411e86fb0016179400080fb022604fc36c8017003e003c33c821d09c603d43e382ca801f0c1404d811b0202027c04e80e10032236c0074017812605e200ac5b70d3e001c37e8009047a1bec35980010027007409780b88003001c37e802300010036346862700121a7c2db865f10561ccc008800d02ba01bc14982910a3e0282004c031002a002400980390d19004e0048015002e00c2004c0150062006c1eb80050bca0e6c36c807f010e001c37e800909ba03dc009401b80121a3405e800b00fe006a00ac015044600541ca86d9004e00c409c824d010200cc05b80290a6203a40ac4033818e0052013c0150c4e002400386fd00261a340558904802b004c3138009000e1bf400a83d701fa1bec01385e507361b6403f8036804f004c00386fd0c4e03f437d83d70062039c10c807f035a020401a832b024600ca00ac6270026020c346400980620054004802700730014111402780120054018868d002f002c0c185e48013005411180090d1a004c00386fd0c4e03f437d8031014e04e4126838a8013004c42c862700120056018801500721a3400b800b0bca04ec0408027017e017a01cc3d7014e092c17380d304c5005e36c80150062067c16e40158026001c37e8627002e0f5c00a803900fe179407e8048806f06b41d086b2802b005c1648627000e1bf434f85b70db2005406f40178c4e00c400980070dfa1a7c2db868d0016179409d80170db201fc0a886fb035a0cac120803b00320cbc06b81ba806301a411180310026197c01b806900a6022409c825101020502018c0130cbe00dc03480530112001c37e86d9011a0e5c0184069806e004c03485e500161a341eb807700fe021c048407780d2179432f821b00ee1b62048c00702621bf2046c65f006e0224091867901c6001c37e801310221bea044c69f0b6e0ed434640538e4e189a01bc0370bca0e7c2f2805305b9021e0d6804c80eb0854043813c80a30c8c1958241060e0064028832e80a7002c346807f07ae01d4195404987421bec0d686b2806f197c10d8013006e0204029868d00d206841c786270dca023437d80c708aa00b4048812b0406012404480a50b99012600980530d1a001c37e838f0dca023437d808108aa00b4048812b026e012404f838904061154266812908d20c241b984f48123086c0cc80af0122080c153819c811b0dac00386fd010b1a7c2db825280d3092401b40538102004c09c80530df61c9c3138251042a019e173834b0181014e00386fd097203f40ab8626807304e4040801300fe00d4191832b066e006419780390df60c1c028c09d018203e201cc0070dfa12e407e862704a20b0c3cb834e806f1b6400bc0070dfa004c34f85b700a5004e009800b0bca005c0d283db000e1bf417a875f0cf1006e1ed85e480271a3400b80130272088a009c017002619e411180070dfa01a404083e68027005c111868d00a209a40e082510cbe189c01c8013002e0e3c37280690d1a0a1c00d886f01fe0444063403182e6)) (q (ReplayFast.packedGroup 4 0x1400386fd0002000c1ce80090d6604b40ab4009800e1bf4004800300020e7c2f28173058e042a002c00300021a3400585e503061a3400085b70d3e001c37e80090006062c32f8005039a1f540f78368800b197c399882b001201e403780030b6e1a7c0c580470651000e00386fd001200042ff80050c4e001c37e800900021a7c2db839f047a179437d80030cbe08640068161071e064c372400d800a001c37e800100120e7c2f280030cbe0934045810a8007000c002869f000e1bf400486270b6e08f437d81750e4e0ba4006816f10dd003601e8054800b1a7c00386fd00120004313868d0b6e0e3c372800b0bca0eec0068093070e0fbc27a811309e60adc199829e8007031c000c0070dfa000426e800f00060044009800504960054151801701ee08540be80e503be010404a8096802f092c15182c7007e22f40a440158012003c0088013000a0412009c0110006003c346800b0bca093c01687990026028c00f80b30c720602009c01301220002009c003001e004400c868c8023002431380110bca02c400180070dfa002400086270022179434f85b7047a1bec18284dd10020c941f787f7046e0edc19085088023000c34f80070dfa002431385b7047a1bec008800110020092008c00100121a7c2db80590d19000e0078003002e) (ReplayFast.packedGroup 0 0x11c80010446)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h44 h50 h52 h58 h59 h60 h64 h66 h73 h90 h113 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1213,Z2414,Z3971⟩,⟨Z479,(R Z1547 u90 90),Z2783,Z4064⟩,⟨(R u71 Z733 71),Z1799,(R (R Z3209 u122 122) u125 125),Z4158⟩,⟨Z952,Z2188,Z3866,Z952⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 (R u26 Z1245 26) 57),Z2476,Z3990⟩,⟨Z575,Z1579,Z2808,Z4093⟩,⟨Z774,(R u37 (R Z1888 u5 5) 37),Z3322,Z774⟩,⟨Z1021,(R u60 (R u44 Z2243 44) 60),Z3913,Z1021⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1389 u89 89) u123 123),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z4009⟩,⟨(R Z625 u5 5),Z1598,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4118⟩,⟨Z800,(R u101 Z1938 101),Z3469,Z800⟩,⟨Z1127,Z2349,Z3932,Z1127⟩⟩,⟨⟨Z386,(R Z1494 u89 89),(R u113 (R u101 Z2732 101) 113),Z4045⟩,⟨Z688,(R Z1654 u128 128),(R u57 Z3111 57),Z4139⟩,⟨(R u26 Z875 26),Z2054,Z3666,(R u26 Z875 26)⟩,⟨(R u71 Z1175 71),Z2374,Z3952,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1220,Z2427,Z3975⟩,⟨Z493,Z1554,Z2790,Z4071⟩,⟨(R u71 Z742 71),Z1845,(R (R (R Z3232 u59 59) u64 64) u191 191),Z4164⟩,⟨Z969,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3897,Z969⟩⟩,⟨⟨Z185,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R Z2485 u128 128),Z3994⟩,⟨Z584,Z1583,Z2829,Z4103⟩,⟨Z780,(R u101 Z1895 101),Z3353,Z780⟩,⟨Z1054,(R u101 Z2304 101),Z3920,Z1054⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1393 u89 89) u123 123),Z2679,Z4013⟩,⟨(R (R Z646 u69 69) u73 73),Z1606,Z2889,Z4122⟩,⟨Z804,(R u37 (R u7 Z1971 7) 37),Z3495,Z804⟩,⟨(R u7 Z1137 7),Z2359,Z3938,(R u7 Z1137 7)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z1498 u89 89) u125 125),Z2753,Z4050⟩,⟨Z698,(R Z1658 u128 128),(R u57 Z3118 57),Z4143⟩,⟨Z891,Z2060,Z3692,Z891⟩,⟨Z1187,Z2378,Z3956,Z1187⟩⟩⟩,⟨⟨⟨Z88,Z1224,Z2435,Z3980⟩,⟨Z526,Z1558,Z2795,Z4075⟩,⟨(R u71 Z749 71),(R Z1868 u108 108),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u71 Z749 71)⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R u60 (R u44 Z2231 44) 60),Z3901,(R (R (R Z992 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z287,Z1341,(R u121 (R u113 Z2519 113) 121),Z4000⟩,⟨(R Z595 u108 108),Z1588,Z2841,Z4107⟩,⟨Z790,(R u37 Z1907 37),Z3386,Z790⟩,⟨Z1076,Z2329,Z3924,Z1076⟩⟩,⟨⟨(R u7 Z340 7),Z1437,Z2686,Z4035⟩,⟨Z653,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2909 u128 128),Z4129⟩,⟨(R u1 Z817 1),(R u101 (R u71 Z1997 71) 101),Z3524,(R u1 Z817 1)⟩,⟨(R u7 Z1149 7),Z2366,Z3943,(R u7 Z1149 7)⟩⟩,⟨⟨(R u26 Z450 26),Z1530,Z2767,Z4055⟩,⟨Z702,Z1749,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z4148⟩,⟨Z917,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3756,Z917⟩,⟨Z1197,Z2388,Z3961,Z1197⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1228,Z2450,Z3985⟩,⟨Z546,Z1563,Z2799,Z4085⟩,⟨Z764,(R u37 Z1875 37),(R (R Z3263 u123 123) u125 125),Z764⟩,⟨Z1004,(R u60 (R u44 Z2237 44) 60),Z3907,Z1004⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u121 (R u113 Z2532 113) 121),Z4005⟩,⟨Z599,Z1592,Z2859,Z4114⟩,⟨Z796,(R u101 Z1933 101),Z3424,Z796⟩,⟨Z1112,Z2343,(R Z3928 u50 50),Z1112⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1469 u30 30) u157 157),(R u37 Z2703 37),Z4041⟩,⟨(R (R Z678 u30 30) u142 142),Z1640,(R u57 Z2928 57),(R Z4134 u50 50)⟩,⟨(R u113 (R u65 Z853 65) 113),Z2030,Z3613,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u71 Z1167 71),Z2370,Z3948,(R u71 Z1167 71)⟩⟩,⟨⟨(R u26 Z457 26),Z1540,(R Z2776 u50 50),(R Z4059 u50 50)⟩,⟨(R u7 Z713 7),(R (R Z1763 u66 66) u97 97),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4153 u50 50)⟩,⟨Z940,(R (R Z2168 u105 105) u122 122),Z3816,Z940⟩,⟨Z1205,Z2404,Z3966,Z1205⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1215,Z2415,Z3972⟩,⟨(R (R (R Z487 u66 66) u73 73) u90 90),(R Z1548 u90 90),Z2784,Z4067⟩,⟨(R u71 Z736 71),(R Z1814 u97 97),(R (R Z3210 u122 122) u128 128),Z4160⟩,⟨Z954,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3868,Z954⟩⟩,⟨⟨Z141,(R u57 Z1248 57),(R (R Z2482 u108 108) u128 128),Z3991⟩,⟨Z577,Z1580,Z2811,Z4095⟩,⟨Z775,(R u101 Z1889 101),Z3324,Z775⟩,⟨Z1022,(R u37 Z2278 37),Z3915,Z1022⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1390 u89 89) u123 123),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4010⟩,⟨Z628,Z1600,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4119⟩,⟨Z801,(R u101 Z1939 101),Z3472,Z801⟩,⟨Z1128,Z2351,Z3935,Z1128⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z1495 u89 89) u125 125),(R u101 Z2736 101),Z4046⟩,⟨Z690,(R Z1655 u128 128),(R u57 Z3112 57),Z4140⟩,⟨(R u26 Z878 26),Z2055,Z3668,(R u26 Z878 26)⟩,⟨Z1177,Z2375,Z3953,Z1177⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1221,Z2430,Z3976⟩,⟨Z515,Z1555,Z2792,Z4072⟩,⟨(R u71 Z745 71),Z1848,(R (R (R Z3233 u59 59) u64 64) u191 191),Z4167⟩,⟨Z970,(R (R Z2222 u105 105) u123 123),Z3898,Z970⟩⟩,⟨⟨Z186,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R Z2486 u108 108) u128 128),Z3995⟩,⟨Z586,Z1584,Z2834,Z4104⟩,⟨Z785,(R u101 Z1896 101),Z3382,Z785⟩,⟨Z1058,(R u101 Z2311 101),Z3921,Z1058⟩⟩,⟨⟨Z334,Z1425,Z2680,Z4015⟩,⟨(R (R Z647 u69 69) u73 73),Z1614,(R Z2906 u128 128),Z4124⟩,⟨Z805,(R u37 (R u7 Z1973 7) 37),Z3500,Z805⟩,⟨(R u7 Z1139 7),Z2361,Z3939,(R u7 Z1139 7)⟩⟩,⟨⟨Z440,(R (R Z1499 u89 89) u125 125),Z2755,Z4051⟩,⟨Z699,(R u37 (R u1 Z1666 1) 37),(R u57 Z3124 57),Z4145⟩,⟨Z894,Z2117,Z3742,Z894⟩,⟨Z1191,Z2380,Z3958,Z1191⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1225,Z2439,Z3982⟩,⟨Z529,Z1559,Z2796,Z4077⟩,⟨(R u71 Z751 71),(R Z1869 u108 108),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u71 Z751 71)⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R u60 (R u44 Z2233 44) 60),Z3902,(R (R (R Z995 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z293,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 (R u113 Z2523 113) 121),Z4001⟩,⟨(R Z596 u108 108),Z1589,Z2847,(R Z4108 u50 50)⟩,⟨Z791,(R u37 Z1908 37),Z3388,Z791⟩,⟨Z1083,Z2332,Z3925,Z1083⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z1442 u90 90) u124 124),Z2689,Z4036⟩,⟨Z656,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2910 u128 128),Z4130⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z1999 71) 101),Z3545,(R u65 Z840 65)⟩,⟨(R u71 Z1158 71),Z2367,Z3944,(R u71 Z1158 71)⟩⟩,⟨⟨(R u26 Z452 26),Z1534,Z2768,Z4056⟩,⟨Z704,Z1750,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z4149⟩,⟨Z924,(R (R Z2165 u105 105) u108 108),Z3757,Z924⟩,⟨Z1199,Z2392,Z3963,Z1199⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 (R u26 Z1239 26) 57),(R (R Z2459 u64 64) u176 176),Z3987⟩,⟨(R u44 Z553 44),Z1566,Z2802,Z4087⟩,⟨Z768,(R u37 Z1882 37),Z3317,Z768⟩,⟨Z1017,(R u60 (R u44 Z2239 44) 60),Z3908,Z1017⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1373,Z2594,Z4006⟩,⟨Z605,Z1594,Z2863,Z4115⟩,⟨Z797,(R u101 Z1934 101),Z3427,Z797⟩,⟨Z1123,Z2345,Z3929,Z1123⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1470 u30 30) u157 157),(R u37 Z2710 37),Z4042⟩,⟨Z681,Z1646,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185),Z4135⟩,⟨Z864,Z2033,Z3651,Z864⟩,⟨(R u71 Z1171 71),Z2371,Z3949,(R u71 Z1171 71)⟩⟩,⟨⟨(R u26 Z459 26),Z1541,(R Z2778 u50 50),Z4060⟩,⟨(R u7 Z714 7),Z1765,(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z4154 u50 50)⟩,⟨Z943,(R (R Z2169 u108 108) u122 122),Z3820,Z943⟩,⟨Z1209,Z2409,Z3968,Z1209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1217,Z2418,Z3973⟩,⟨(R (R (R Z490 u66 66) u73 73) u90 90),(R Z1551 u90 90),Z2786,Z4069⟩,⟨(R u71 Z739 71),(R Z1817 u97 97),Z3211,Z4161⟩,⟨Z961,(R (R Z2218 u105 105) u108 108),Z3895,Z961⟩⟩,⟨⟨Z163,(R u57 Z1250 57),(R Z2483 u108 108),Z3992⟩,⟨Z578,Z1581,Z2815,Z4099⟩,⟨Z777,(R u101 Z1891 101),Z3325,Z777⟩,⟨(R Z1046 u5 5),(R u37 Z2281 37),Z3916,(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1391 u89 89) u123 123),(R u113 Z2632 113),(R Z4011 u50 50)⟩,⟨Z635,Z1603,Z2886,(R Z4120 u50 50)⟩,⟨Z802,(R u101 Z1940 101),Z3475,Z802⟩,⟨(R u7 Z1132 7),Z2356,Z3936,(R u7 Z1132 7)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z1496 u89 89) u125 125),(R u113 (R u101 Z2738 101) 113),Z4048⟩,⟨Z696,(R Z1656 u128 128),(R u57 Z3116 57),(R Z4141 u50 50)⟩,⟨(R u26 Z881 26),Z2056,Z3670,(R u26 Z881 26)⟩,⟨Z1182,Z2376,(R Z3954 u50 50),Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1222,Z2432,Z3978⟩,⟨Z519,Z1556,Z2793,(R Z4073 u50 50)⟩,⟨(R u71 Z746 71),(R Z1865 u108 108),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u71 Z746 71)⟩,⟨Z971,(R u60 (R u44 Z2226 44) 60),Z3899,Z971⟩⟩,⟨⟨Z187,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R Z2487 u108 108) u128 128),Z3997⟩,⟨Z593,Z1585,Z2836,Z4105⟩,⟨Z787,(R u101 Z1901 101),Z3384,Z787⟩,⟨Z1067,(R u101 Z2317 101),Z3922,Z1067⟩⟩,⟨⟨(R u7 Z337 7),Z1426,Z2683,Z4016⟩,⟨(R (R Z651 u69 69) u73 73),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2907 u128 128),Z4125⟩,⟨Z811,(R u37 (R u7 Z1974 7) 37),Z3501,Z811⟩,⟨(R u7 Z1145 7),Z2362,Z3940,(R u7 Z1145 7)⟩⟩,⟨⟨(R u26 Z443 26),Z1528,Z2757,Z4053⟩,⟨Z700,(R u37 (R u1 Z1672 1) 37),Z3158,Z4146⟩,⟨Z897,(R u44 Z2130 44),Z3746,Z897⟩,⟨Z1193,Z2381,Z3959,Z1193⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1226,(R u44 Z2442 44),Z3983⟩,⟨Z538,Z1560,Z2797,Z4078⟩,⟨Z758,(R Z1870 u108 108),(R (R (R Z3260 u123 123) u125 125) u128 128),Z758⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R u60 (R u44 Z2235 44) 60),Z3905,(R (R (R Z996 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u121 (R u113 Z2525 113) 121),Z4002⟩,⟨(R Z597 u108 108),Z1590,Z2853,Z4112⟩,⟨Z794,(R u37 Z1913 37),Z3390,Z794⟩,⟨Z1105,Z2335,Z3926,Z1105⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z1444 u90 90) u124 124),Z2692,Z4038⟩,⟨Z665,Z1634,(R Z2911 u128 128),Z4132⟩,⟨(R u113 (R u65 Z847 65) 113),(R u101 (R u71 Z2000 71) 101),Z3548,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u71 Z1163 71),Z2368,Z3945,(R u71 Z1163 71)⟩⟩,⟨⟨(R u26 Z454 26),Z1535,Z2769,Z4057⟩,⟨(R u7 Z707 7),Z1752,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z4151⟩,⟨Z926,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3810,Z926⟩,⟨Z1200,Z2394,Z3964,Z1200⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 (R u26 Z1242 26) 57),Z2463,Z3988⟩,⟨(R (R Z567 u28 28) u140 140),Z1568,Z2804,Z4089⟩,⟨Z770,(R u37 Z1883 37),Z3319,Z770⟩,⟨Z1019,(R u60 (R u44 Z2240 44) 60),Z3910,Z1019⟩⟩,⟨⟨(R u71 Z319 71),Z1384,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z4007⟩,⟨Z609,Z1595,Z2869,Z4116⟩,⟨Z798,(R u101 Z1936 101),Z3443,Z798⟩,⟨Z1124,Z2346,Z3930,Z1124⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1472 u30 30) u157 157),(R u37 Z2716 37),Z4043⟩,⟨Z685,Z1649,(R u57 Z3106 57),Z4136⟩,⟨(R u26 Z866 26),Z2051,Z3663,(R u26 Z866 26)⟩,⟨(R u71 Z1172 71),Z2372,Z3950,(R u71 Z1172 71)⟩⟩,⟨⟨(R u26 Z460 26),Z1542,Z2780,Z4061⟩,⟨(R u7 Z722 7),Z1773,(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z4156 u50 50)⟩,⟨Z945,Z2170,Z3823,Z945⟩,⟨Z1210,Z2411,Z3969,Z1210⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1219,Z2420,(R Z3974 u50 50)⟩,⟨(R (R (R Z491 u66 66) u73 73) u90 90),Z1553,Z2788,Z4070⟩,⟨(R u71 Z740 71),(R (R Z1841 u52 52) u164 164),Z3225,Z4163⟩,⟨Z966,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3896,Z966⟩⟩,⟨⟨Z184,(R u57 Z1251 57),(R (R Z2484 u108 108) u128 128),(R Z3993 u50 50)⟩,⟨Z583,Z1582,Z2824,Z4101⟩,⟨Z778,(R u101 Z1892 101),Z3328,Z778⟩,⟨Z1051,(R u37 Z2285 37),Z3919,Z1051⟩⟩,⟨⟨(R u71 Z330 71),(R Z1392 u123 123),(R u113 Z2636 113),Z4012⟩,⟨Z641,Z1605,Z2888,(R Z4121 u50 50)⟩,⟨Z803,(R u37 (R u7 Z1962 7) 37),Z3488,Z803⟩,⟨(R u7 Z1135 7),Z2358,Z3937,(R u7 Z1135 7)⟩⟩,⟨⟨(R u1 Z396 1),(R Z1497 u125 125),(R u101 Z2742 101),Z4049⟩,⟨Z697,(R Z1657 u128 128),(R u57 Z3117 57),Z4142⟩,⟨(R Z887 u50 50),Z2057,Z3691,(R Z887 u50 50)⟩,⟨Z1184,Z2377,Z3955,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1223,Z2434,Z3979⟩,⟨Z525,Z1557,Z2794,Z4074⟩,⟨(R u71 Z748 71),(R Z1866 u108 108),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u71 Z748 71)⟩,⟨(R (R Z991 u28 28) u148 148),(R u60 (R u44 Z2229 44) 60),Z3900,(R (R Z991 u28 28) u148 148)⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u121 (R u113 Z2516 113) 121),Z3998⟩,⟨(R Z594 u108 108),Z1586,Z2837,Z4106⟩,⟨Z788,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3385,Z788⟩,⟨(R Z1072 u69 69),(R (R Z2325 u105 105) u125 125),Z3923,(R Z1072 u69 69)⟩⟩,⟨⟨(R u7 Z339 7),Z1428,Z2685,Z4034⟩,⟨Z652,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2908,Z4128⟩,⟨(R u1 Z814 1),(R u101 (R u71 Z1988 71) 101),Z3505,(R u1 Z814 1)⟩,⟨(R u7 Z1146 7),Z2365,Z3941,(R u7 Z1146 7)⟩⟩,⟨⟨(R u26 Z446 26),Z1529,Z2762,Z4054⟩,⟨Z701,(R u37 (R u1 Z1677 1) 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4147 u50 50)⟩,⟨Z903,(R (R Z2142 u58 58) u170 170),Z3752,Z903⟩,⟨Z1196,Z2382,Z3960,Z1196⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1227,(R u44 Z2448 44),Z3984⟩,⟨(R Z541 u73 73),Z1562,Z2798,Z4079⟩,⟨Z761,(R u37 Z1874 37),(R (R Z3262 u123 123) u128 128),Z761⟩,⟨Z1002,(R u44 Z2236 44),Z3906,Z1002⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 (R u113 Z2529 113) 121),Z4003⟩,⟨(R Z598 u108 108),Z1591,Z2855,Z4113⟩,⟨Z795,(R u101 Z1932 101),Z3412,Z795⟩,⟨Z1108,Z2339,(R Z3927 u50 50),Z1108⟩⟩,⟨⟨(R u71 Z361 71),Z1447,(R Z2697 u124 124),Z4039⟩,⟨(R (R Z673 u30 30) u142 142),Z1637,(R u57 Z2925 57),Z4133⟩,⟨(R u65 Z849 65),Z2023,Z3610,(R u65 Z849 65)⟩,⟨(R u71 Z1165 71),Z2369,Z3946,(R u71 Z1165 71)⟩⟩,⟨⟨(R u26 Z456 26),Z1536,Z2773,Z4058⟩,⟨(R u7 Z710 7),(R (R Z1761 u66 66) u97 97),Z3204,Z4152⟩,⟨Z938,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3811,Z938⟩,⟨Z1202,Z2401,Z3965,Z1202⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 (R u26 Z1244 26) 57),Z2465,Z3989⟩,⟨Z573,Z1569,Z2806,(R Z4091 u50 50)⟩,⟨Z772,(R u37 Z1885 37),Z3321,Z772⟩,⟨Z1020,(R u60 (R u44 Z2242 44) 60),Z3911,Z1020⟩⟩,⟨⟨(R u71 Z320 71),(R Z1388 u89 89),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z4008⟩,⟨(R Z621 u5 5),Z1597,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4117⟩,⟨Z799,(R u101 Z1937 101),Z3449,Z799⟩,⟨Z1126,Z2348,Z3931,Z1126⟩⟩,⟨⟨(R u71 Z369 71),Z1487,(R u101 Z2729 101),(R Z4044 u50 50)⟩,⟨Z687,Z1653,(R u57 Z3110 57),Z4138⟩,⟨(R u26 Z869 26),Z2053,Z3665,(R u26 Z869 26)⟩,⟨(R u71 Z1174 71),Z2373,Z3951,(R u71 Z1174 71)⟩⟩,⟨⟨Z462,Z1546,Z2781,Z4063⟩,⟨(R u7 Z723 7),Z1791,(R (R Z3208 u125 125) u128 128),(R Z4157 u50 50)⟩,⟨Z948,Z2183,Z3854,Z948⟩,⟨Z1212,Z2412,Z3970,Z1212⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
