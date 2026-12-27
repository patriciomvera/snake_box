import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2462515 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1736788) (lf 286739) (lf 286739)) (lf 102816082665643) (lf 14832738501) (lf 16040960177)) (node (lf 10805715085) (lf 35737416572945) (lf 14832853203) (lf 14093884496544365527102)) (node (lf 103914386186381) (lf 9224227824150620029082) (lf 12986944728738600452128) (lf 3244331)) (node (lf 88255274378863047984037892) (lf 1613893) (lf 128108474212521) (lf 3277151))) (node (node (lf 11074117765) (lf 59926672416805) (lf 123709085556881) (lf 811059)) (node (lf 29139004465171) (lf 12953460905) (lf 53332555767837) (lf 3285391)) (node (lf 35736342749213) (lf 139101174472885) (lf 6778806307) (lf 3522869)) (node (lf 125906229436549) (lf 125908377247941) (lf 15772442795) (lf 3408231))) (node (node (lf 110512261177481) (lf 8707655931444491223180) (lf 46734814781461) (lf 8523833451)) (node (lf 98966516703364) (lf 1387137825643986964) (lf 139103053766813) (lf 3162383)) (node (lf 123708011454609) (lf 69823350956063) (lf 13134568226422339960868) (lf 3211591)) (node (lf 15503515811) (lf 44535120453641) (lf 139104127639781) (lf 3252619))) (node (node (lf 112711552966797) (lf 11879702695) (lf 1777863) (lf 208915598884972)) (node (lf 120409073885339) (lf 104465954128038) (lf 1826911) (lf 3375389)) (node (lf 1351717) (lf 1581121) (lf 1044962122311188646) (lf 3342673)) (node (lf 128105521160359) (lf 181426532859980) (lf 69826438324271) (lf 3539327)))) (node (node (node (node (lf 1089541) (lf 1884262) (lf 1089541) (lf 1089541)) (lf 102816082649251) (lf 15906480269) (lf 1071986469257216176)) (node (lf 14026940553) (lf 106114751783085) (lf 16846151899) (lf 140204578693311)) (node (lf 8117414157133615939732) (lf 106115557187765) (lf 123710025212065) (lf 3457325)) (node (lf 99517413499043) (lf 46734143692805) (lf 7449976939) (lf 3408225))) (node (node (lf 13221798021) (lf 11068532857727317475340) (lf 14027399313) (lf 2056403)) (node (lf 3557007381) (lf 3959857203) (lf 68725718556749) (lf 3391749)) (node (lf 2214830097) (lf 103915996946589) (lf 15369789603) (lf 3244351)) (node (lf 8412526040113757855876) (lf 1026937276964864197) (lf 68726792478821) (lf 3359083))) (node (node (lf 1155085) (lf 1433647) (lf 1531270608053633044) (lf 17114833147)) (node (lf 153933775536136) (lf 1387137825643986964) (lf 139103322218701) (lf 3293455)) (node (lf 123158188531856) (lf 11732696719070832476190) (lf 1062977070778040516) (lf 3408201)) (node (lf 26940786663433) (lf 12101424440460528091144) (lf 15906676941) (lf 3375485))) (node (node (lf 385041) (lf 12819226795) (lf 15101272277) (lf 139105067049149)) (node (lf 1286173) (lf 106115288703145) (lf 1576329145188302878) (lf 3522845)) (node (lf 29140078338083) (lf 175926223028256) (lf 57731273498697) (lf 3375445)) (node (lf 8560118009301034123428) (lf 15705260236) (lf 16040943847) (lf 138548935098396)))) (node (node (node (lf 4630618117) (lf 1053937981860438178) (lf 53331750395921) (lf 1007735)) (node (lf 7674638256168252833928) (lf 12953460911) (lf 53332555817045) (lf 140203706269886)) (node (lf 2214846491) (lf 103916399665325) (lf 1013431976714764496) (lf 3244337)) (node (lf 95119098552453) (lf 11953868503918762827780) (lf 109412288176133265261609002) (lf 3539297))) (node (node (lf 4899020805) (lf 130304007577771) (lf 6107603027) (lf 1728691)) (node (lf 5704687637) (lf 3959840787) (lf 105180088500219139439820828) (lf 3522821)) (node (lf 53330676293661) (lf 7084401006900703232156) (lf 1053968771944571042) (lf 3375425)) (node (lf 1324114368627277863) (lf 1026937276964839556) (lf 68726792429613) (lf 3285391))) (node (node (lf 42334217805837) (lf 7449485359) (lf 121510330671253) (lf 17114816747)) (node (lf 18790744072) (lf 846777897163571348) (lf 121510330736797) (lf 3375385)) (node (lf 87650737709102135901454371) (lf 12953575599) (lf 1062977070777794724) (lf 3195211)) (node (lf 10920688686960707141640) (lf 8560262142083443769540) (lf 15906480301) (lf 3473789))) (node (node (lf 1187857) (lf 8781505959783715651750) (lf 123159866671304) (lf 139104999932092)) (node (lf 10478164982626875818004) (lf 11585104751532957909018) (lf 17114587355) (lf 3178789)) (node (lf 55528357437477) (lf 106115691421873) (lf 15638257893) (lf 3539285)) (node (lf 8560118009301034107016) (lf 7315529805) (lf 16040911023) (lf 1409068)))) (node (node (node (lf 78582687194285503361908741) (lf 1417261) (lf 123709085556937) (lf 1007715)) (node (lf 1220629) (lf 106114751766673) (lf 51133398294557) (lf 3195139)) (node (lf 6375596059) (lf 139100906021037) (lf 1013431976446263456) (lf 3391797)) (node (lf 125905424130181) (lf 112713432342661) (lf 15906726059) (lf 3457381))) (node (node (lf 9740205152083120300036) (lf 103915728511141) (lf 14698586323) (lf 8523849851)) (node (lf 99516339626117) (lf 1532083) (lf 139103322218715) (lf 3178765)) (node (lf 53330676293649) (lf 35738356244527) (lf 13134568226422340206660) (lf 3522881)) (node (lf 11745435815) (lf 15503794375) (lf 13429788191944845393964) (lf 3359091))) (node (node (lf 112709673787525) (lf 7449468967) (lf 990909030104334484) (lf 16846119099)) (node (lf 32437539397651) (lf 1564857) (lf 9298167940976811344028) (lf 3522841)) (node (lf 15235063971) (lf 17114325179) (lf 108203214782563847118798886) (lf 3342667)) (node (lf 10920940892388331913224) (lf 8560262142083443753096) (lf 139104127393965) (lf 3383707))) (node (node (lf 2214731785) (lf 35737416622121) (lf 6241869851) (lf 69826975096895)) (node (lf 88521223397517) (lf 105016045559963) (lf 53332555735073) (lf 3424553)) (node (lf 29140078338053) (lf 869299194305118368) (lf 15638257833) (lf 3277149)) (node (lf 58827831877675) (lf 7315628109) (lf 140203773452463) (lf 1523770))))) (node (node (node (node (node (lf 141839281831940) (lf 125359358771296) (lf 141839281831940) (lf 141839281831940)) (lf 129204361732267) (lf 15906480325) (lf 15906513073)) (node (lf 11879456909) (lf 11215841098488869093392) (lf 16846135515) (lf 14093884494345342271550)) (node (lf 103914654638229) (lf 9224227824150619963546) (lf 1585320401457250336) (lf 3309867)) (node (lf 95119098552483) (lf 46734412161093) (lf 15638012073) (lf 3318163))) (node (node (lf 13221601413) (lf 59926672416781) (lf 14027432081) (lf 679987)) (node (lf 46731190509587) (lf 11879653521) (lf 68725987057741) (lf 3293443)) (node (lf 4362346527) (lf 106115557073053) (lf 6913024035) (lf 3359035)) (node (lf 6641602578041397330052) (lf 117111747289221) (lf 16846250155) (lf 3424615))) (node (node (lf 92368641532036) (lf 8707709976289488486540) (lf 51132995510293) (lf 8523833435)) (node (lf 116558702747780) (lf 169328347856932) (lf 123709890928845) (lf 3211535)) (node (lf 105563922071696) (lf 69823216705583) (lf 130307497681061) (lf 3227975)) (node (lf 15503581351) (lf 44535120437257) (lf 130307900350637) (lf 3449251))) (node (node (lf 918820095555379332) (lf 12819243183) (lf 1728711) (lf 208915598884956)) (node (lf 12483526811) (lf 12953526453) (lf 69825498701915) (lf 3391773)) (node (lf 24741763391523) (lf 35738356162593) (lf 1071984270166769830) (lf 3227987)) (node (lf 128104447402121) (lf 1794253) (lf 69826438291503) (lf 116558702215196)))) (node (node (node (node (lf 872488965) (lf 2064508) (lf 872488965) (lf 872488965)) (lf 129205167055019) (lf 8707854109071898083468) (lf 130857723101360)) (node (lf 11879587985) (lf 11879702701) (lf 14967070875) (lf 140204511707358)) (node (lf 8117414157133615939724) (lf 106115557187757) (lf 123709890961617) (lf 3522861)) (node (lf 125905692565667) (lf 55530236715013) (lf 7315742763) (lf 3440993))) (node (node (lf 7231862348606289805445) (lf 11068532859376786243596) (lf 15101206673) (lf 2056371)) (node (lf 5704491029) (lf 3557187619) (lf 51132995575837) (lf 3449251)) (node (lf 4362346525) (lf 139100905971885) (lf 15772475619) (lf 3277119)) (node (lf 1368103) (lf 954875284611965060) (lf 59930565189677) (lf 3457387))) (node (node (lf 24740152582149) (lf 3288719403) (lf 12544200348022960848916) (lf 16980599019)) (node (lf 153933775536136) (lf 169328347742228) (lf 123709890863261) (lf 3326223)) (node (lf 1335331) (lf 12953575611) (lf 1062977070778040484) (lf 3424585)) (node (lf 57727649128487) (lf 12101532526851584983048) (lf 15906676909) (lf 3391869))) (node (node (lf 148437157003280) (lf 16040452267) (lf 14564368585) (lf 139104127525053)) (node (lf 15944730714125) (lf 105565532881064) (lf 15101321435) (lf 3359011)) (node (lf 55528357404707) (lf 1441187619047604256) (lf 57731273498665) (lf 3391829)) (node (lf 8560081976655523119240) (lf 1679437) (lf 17114718443) (lf 123156577386536)))) (node (node (node (lf 2483200005) (lf 1053944579064430763) (lf 53331750363153) (lf 974947)) (node (lf 1812111379) (lf 106114751766697) (lf 68725987057755) (lf 1148555359906676926)) (node (lf 4228128799) (lf 103916399665309) (lf 8302034753247350751392) (lf 3309873)) (node (lf 125905692598437) (lf 11953940561512800755716) (lf 16040960235) (lf 3375461))) (node (node (lf 2751602697) (lf 130303739125925) (lf 5704933395) (lf 137454121795762)) (node (lf 29139004465157) (lf 1482931) (lf 105181121531399715726917660) (lf 3547567)) (node (lf 4362346513) (lf 9298023808194401632412) (lf 1876069) (lf 3408193)) (node (lf 1324114368627269666) (lf 1630279) (lf 59930162339885) (lf 3309935))) (node (node (lf 9887797112474236461060) (lf 4228243499) (lf 990910679573217476) (lf 17114816731)) (node (lf 153933775536136) (lf 828761849185206420) (lf 139103053717661) (lf 3408153)) (node (lf 11208532131) (lf 17114341567) (lf 1892455) (lf 3244363)) (node (lf 10920940892388331929636) (lf 7969930299079227113608) (lf 139104127590605) (lf 3506557))) (node (node (lf 1140957193) (lf 1450033) (lf 1794139) (lf 1139548160517701820)) (node (lf 10478164982626875817996) (lf 11585104751532957843482) (lf 139653010940122) (lf 3227943)) (node (lf 29139809902597) (lf 106115691421857) (lf 128108608659657) (lf 3359067)) (node (lf 1400875) (lf 5436448781) (lf 17114718383) (lf 116560312827956)))) (node (node (node (lf 10000343173) (lf 59926672416811) (lf 14027432137) (lf 1007699)) (node (lf 1946329107) (lf 12953460909) (lf 68725718605853) (lf 3227907)) (node (lf 6375858207) (lf 139100906021021) (lf 1013430876934635680) (lf 3424565)) (node (lf 99517413499013) (lf 125908377215173) (lf 16040943843) (lf 3506533))) (node (node (lf 92918464454789) (lf 103915728511117) (lf 1794259) (lf 8389615723)) (node (lf 117108525670533) (lf 1466531) (lf 123709890977949) (lf 3195149)) (node (lf 106113677893777) (lf 35738356244511) (lf 13134568226422340206628) (lf 3547567)) (node (lf 15503532199) (lf 15436677319) (lf 15906726117) (lf 3391859))) (node (node (lf 95118293082253) (lf 7449600047) (lf 990910679573102740) (lf 9372081034554964132026)) (node (lf 50031738724379) (lf 1515687) (lf 9298167940976811278492) (lf 3244315)) (node (lf 11476983971) (lf 140200551866543) (lf 108203214755541699262988326) (lf 3178833)) (node (lf 97318121824421) (lf 745549) (lf 9298226494919463764140) (lf 3408255))) (node (node (lf 3288473609) (lf 35737416605737) (lf 6376087579) (lf 14093884496544902529118)) (node (lf 103914654638235) (lf 105015911211163) (lf 1585320401457348688) (lf 3457321)) (node (lf 55528894341157) (lf 869299194305052832) (lf 128108608430249) (lf 3342685)) (node (lf 10994736874783114616866) (lf 14027432133) (lf 1144045712696983726) (lf 138550948364346))))) (node (node (node (node (node (lf 1335429) (lf 1835104) (lf 1335429) (lf 1335429)) (lf 102815948431523) (lf 13758931085) (lf 130857723298000)) (node (lf 10805715081) (lf 11215908654132681342992) (lf 14832853147) (lf 115457101795695841518534718)) (node (lf 121508719763613) (lf 9224218816401005428890) (lf 1585320401323032608) (lf 3391789)) (node (lf 99517145063587) (lf 55530505183301) (lf 1049465172316979368) (lf 3342687))) (node (node (lf 11074183301) (lf 11068532859376786292772) (lf 15101206729) (lf 13651140118577370775602)) (node (lf 46732801122323) (lf 12953460881) (lf 53332555702301) (lf 3326211)) (node (lf 6509830175) (lf 139101174472877) (lf 15504023779) (lf 3391803)) (node (lf 8412526040113757855906) (lf 125907840311429) (lf 9224444023324234498218) (lf 3457383))) (node (node (lf 109960827576452) (lf 8707709974640019669132) (lf 1531274456545771588) (lf 8523833403)) (node (lf 116560313417877) (lf 169328347856916) (lf 139103322218709) (lf 3244303)) (node (lf 123156108116112) (lf 69823216705567) (lf 128108474179749) (lf 3342663)) (node (lf 1035923583082487970) (lf 57729259970569) (lf 139104127639725) (lf 3187075))) (node (node (lf 918828892453707908) (lf 16040468655) (lf 1827015) (lf 1711436586065690716)) (node (lf 14631010459) (lf 12416622761) (lf 69825498701855) (lf 3440925)) (node (lf 29139809902627) (lf 1441187619047604256) (lf 1071983720075411622) (lf 3277139)) (node (lf 128105521160329) (lf 1925325) (lf 1648378493627318318) (lf 123155772080156)))) (node (node (node (node (lf 4630585349) (lf 2080894) (lf 4630585349) (lf 4630585349)) (lf 129205167022243) (lf 1712209) (lf 130857454665904)) (node (lf 14027071633) (lf 106114751783081) (lf 9224371956933029675162) (lf 140204511707326)) (node (lf 8117414155484147122316) (lf 106115557187741) (lf 123709890961569) (lf 3359023)) (node (lf 125906229436579) (lf 55531042086981) (lf 7449960547) (lf 3490145))) (node (node (lf 1122313) (lf 97318390292645) (lf 1008921229187940496) (lf 1859795)) (node (lf 3556941829) (lf 3557187603) (lf 68725718556701) (lf 3482023)) (node (lf 6509830173) (lf 139100905971869) (lf 15504007331) (lf 3309887)) (node (lf 56627600613411) (lf 1026932878649892996) (lf 68726792478765) (lf 3309933))) (node (node (lf 24740957921293) (lf 3288719399) (lf 1531274456545656852) (lf 16980599003)) (node (lf 18790744084) (lf 103915996881045) (lf 139103322218653) (lf 3358995)) (node (lf 2617548835) (lf 106115691405487) (lf 1044961022799544484) (lf 3490121)) (node (lf 26940786647049) (lf 12101532530700077023240) (lf 16980484301) (lf 3416479))) (node (node (lf 1433745) (lf 16040452263) (lf 15101272265) (lf 139105000063196)) (node (lf 10477894764999764770828) (lf 1531963) (lf 140202833862875) (lf 3457315)) (node (lf 55528894275619) (lf 1441187619047604256) (lf 57731273269289) (lf 3424597)) (node (lf 8560118005452542083208) (lf 5436448837) (lf 16040943791) (lf 1376296)))) (node (node (node (lf 4630683653) (lf 1053944578930204834) (lf 1513254010118275088) (lf 974931)) (node (lf 5570256915) (lf 97318390276241) (lf 53332555816989) (lf 3162371)) (node (lf 6375612447) (lf 139100906021045) (lf 1013431976714764448) (lf 3326257)) (node (lf 99517145063557) (lf 117111747322053) (lf 15906726115) (lf 3391845))) (node (node (lf 4899086345) (lf 130304812884139) (lf 1522266157712302098) (lf 8523800679)) (node (lf 46731190509573) (lf 12550840499) (lf 105181121517887267174711324) (lf 3211529)) (node (lf 6509830161) (lf 9298010295745849426076) (lf 59930430971973) (lf 3440961)) (node (lf 11342766243) (lf 21878079559) (lf 68726792233005) (lf 3342703))) (node (node (lf 9887797121270329483268) (lf 7449468971) (lf 990910679573217428) (lf 17114816699)) (node (lf 1269787) (lf 846776247694688404) (lf 139103053652125) (lf 3424537)) (node (lf 11476967587) (lf 140200686117039) (lf 65427854647335) (lf 3260747)) (node (lf 10920940888539839889416) (lf 8560226109437932765320) (lf 139104127590573) (lf 3539325))) (node (node (lf 3288473613) (lf 26941189365801) (lf 6376104027) (lf 139104060407996)) (node (lf 10478164982626875768844) (lf 11585104749883086422042) (lf 1843297) (lf 3326247)) (node (lf 55528894308389) (lf 106115288670369) (lf 128108608659625) (lf 3391835)) (node (lf 32438747504683) (lf 7315497029) (lf 140203773485287) (lf 1474612)))) (node (node (node (lf 11074084997) (lf 59926403964965) (lf 114912724066449) (lf 1007667)) (node (lf 3556941843) (lf 11879686289) (lf 53332555767885) (lf 3252619)) (node (lf 1318945) (lf 106115557138605) (lf 6913040483) (lf 3473717)) (node (lf 125906229502117) (lf 117111478853765) (lf 16846282987) (lf 3539301))) (node (node (lf 110510650499205) (lf 130304812884133) (lf 1744981) (lf 8389615707)) (node (lf 117110136348821) (lf 12550824099) (lf 139103053766869) (lf 3244301)) (node (lf 123705863938193) (lf 69823350956091) (lf 13134550210374361710628) (lf 3178821)) (node (lf 11745419427) (lf 1646665) (lf 16980484331) (lf 3424627))) (node (node (lf 112711552868493) (lf 91277957943850287122169894) (lf 14967054535) (lf 2072701)) (node (lf 10404368998033204142098) (lf 12819259559) (lf 9298154428528259072156) (lf 3277083)) (node (lf 15235080355) (lf 17114325167) (lf 1071984270166999238) (lf 3211601)) (node (lf 92919941079177) (lf 876621) (lf 1957999) (lf 3441023))) (node (node (lf 5435957257) (lf 26941055115281) (lf 104576584825608357357961242) (lf 14093884496544902529086)) (node (lf 86322065875085) (lf 7010609527555859234970) (lf 12986944728738600452128) (lf 3522857)) (node (lf 55528357404677) (lf 869299194036617376) (lf 15638241481) (lf 3211615)) (node (lf 10994736881380318601250) (lf 14832771277) (lf 16040960233) (lf 1572928))))) (node (node (node (node (node (lf 1327236) (lf 1867876) (lf 1327236) (lf 1327236)) (lf 129205167038635) (lf 15906611405) (lf 130857723297968)) (node (lf 11879456905) (lf 97318524526761) (lf 14967070931) (lf 140204578824415)) (node (lf 121508719730829) (lf 9224227823600260169882) (lf 123710025212113) (lf 3440941)) (node (lf 125905424130211) (lf 55531042054213) (lf 1925227) (lf 3375457))) (node (node (lf 13221666949) (lf 90673421184014633310388236) (lf 123709085524113) (lf 2056419)) (node (lf 1946329093) (lf 1466419) (lf 68725987057693) (lf 3350935)) (node (lf 53330676293663) (lf 139101174472861) (lf 15772459235) (lf 3440955)) (node (lf 8412526040113556504708) (lf 125908377182341) (lf 1941613) (lf 3539303))) (node (node (lf 109962438189188) (lf 8707709976289488437388) (lf 1531274456545771540) (lf 8255135803)) (node (lf 116560313360516) (lf 1387137825643986964) (lf 123709890928797) (lf 3260687)) (node (lf 123158188531868) (lf 11732696719620923834398) (lf 130307497435301) (lf 3375433)) (node (lf 1384489) (lf 57729796874249) (lf 16980484325) (lf 3219847))) (node (node (lf 253969) (lf 11745452199) (lf 122060287918278) (lf 208915598770268)) (node (lf 14631256219) (lf 12953526441) (lf 1576312652513886238) (lf 3490077)) (node (lf 55528088969251) (lf 175926223028272) (lf 1908841) (lf 3342675)) (node (lf 6789194545579406164104) (lf 1925339) (lf 1648386740300103726) (lf 1277980)))) (node (node (node (lf 1409392645) (lf 837765199746654370) (lf 53331750395977) (lf 129757943038128)) (node (lf 14027202705) (lf 11879702697) (lf 1810525) (lf 140204511576254)) (node (lf 8117414157133615890572) (lf 139101174472891) (lf 123709890896033) (lf 3408175)) (node (lf 99517413531813) (lf 55531042021381) (lf 7449960491) (lf 3514795))) (node (node (lf 2751537157) (lf 103915728511147) (lf 1728595) (lf 1859763)) (node (lf 5704425477) (lf 3959840803) (lf 68725718491165) (lf 3514795)) (node (lf 35736342732817) (lf 139100905906333) (lf 15772442787) (lf 3350935)) (node (lf 56628003282983) (lf 1026937276696404100) (lf 68726792429645) (lf 3211631))) (node (node (lf 24740957888517) (lf 4228259887) (lf 119311307415701) (lf 16980598971)) (node (lf 18790645768) (lf 846777897163571364) (lf 139103053717709) (lf 3490067)) (node (lf 2885984291) (lf 140200686117051) (lf 1062975421309026468) (lf 3162443)) (node (lf 57727649128457) (lf 12101532530700077006856) (lf 16980484269) (lf 3441021))) (node (node (lf 1425552) (lf 16040583343) (lf 123709622493385) (lf 139105000063164)) (node (lf 85837127537679366701088780) (lf 11585104751532957909034) (lf 17114603743) (lf 3522851)) (node (lf 29140078370853) (lf 175926222913568) (lf 57731139051561) (lf 3490133)) (node (lf 8560118009301034123400) (lf 6241787981) (lf 17114718439) (lf 105564659515436)))) (node (node (node (lf 4630814725) (lf 1053944579064422562) (lf 1513262256791060496) (lf 974899)) (node (lf 10109185075051814354963) (lf 11879686313) (lf 68725718605909) (lf 3187075)) (node (lf 4228112411) (lf 103916399599773) (lf 1013431976714698912) (lf 3375413)) (node (lf 125906229469349) (lf 125907840344261) (lf 16846266603) (lf 3424613))) (node (node (lf 4899282953) (lf 130303739125901) (lf 1745107) (lf 2056315)) (node (lf 46732801187861) (lf 12148170915) (lf 123709890978005) (lf 3326217)) (node (lf 6510092321) (lf 1564735) (lf 59930162274341) (lf 3506497)) (node (lf 127004935774371) (lf 21878325319) (lf 13429720636300764741676) (lf 3482023))) (node (node (lf 95117487743109) (lf 4228243495) (lf 972894631594852500) (lf 16846250171)) (node (lf 32437673631771) (lf 846777897163456660) (lf 8265136760400524181660) (lf 3490073)) (node (lf 12013838499) (lf 12819325103) (lf 108203214782563847118798918) (lf 3293515)) (node (lf 10920940892388331929608) (lf 8560262142083443769480) (lf 130307497500845) (lf 3359103))) (node (node (lf 5435957261) (lf 35737416622125) (lf 6241869907) (lf 2089087)) (node (lf 88521223397525) (lf 105016045559979) (lf 53332690051153) (lf 3408169)) (node (lf 55528088969221) (lf 869299194305118384) (lf 15638257865) (lf 3178845)) (node (lf 32438613270563) (lf 5167947789) (lf 140203773485231) (lf 123157785346106)))) (node (node (node (lf 13221568645) (lf 59926403964941) (lf 15101206733) (lf 811091)) (node (lf 5704425491) (lf 106114751733905) (lf 68725987057749) (lf 3260675)) (node (lf 2214846493) (lf 106115557138589) (lf 7181475939) (lf 3506485)) (node (lf 125905692565637) (lf 125907571875973) (lf 16040943787) (lf 3359079))) (node (node (lf 110512261111941) (lf 8707709976289488486564) (lf 51132995624981) (lf 8389615675)) (node (lf 117110136283269) (lf 1482805) (lf 121510733455517) (lf 3326221)) (node (lf 123708011454621) (lf 69823350956079) (lf 13134568224772871192612) (lf 3227973)) (node (lf 127005338427555) (lf 40136939708425) (lf 15906726061) (lf 3539315))) (node (node (lf 95118293049477) (lf 11879702699) (lf 1827033) (lf 1711436586065690716)) (node (lf 10404369013426501148690) (lf 1564839) (lf 9298167940976408625308) (lf 3326235)) (node (lf 8338730055520019054755) (lf 1144019871287689390) (lf 1071984270166999206) (lf 3244369)) (node (lf 128104447402149) (lf 876635) (lf 69826438324327) (lf 3506559))) (node (node (lf 5436219409) (lf 35737416605713) (lf 14967087323) (lf 14093884496544902398014)) (node (lf 121506572230805) (lf 9224227824150620029098) (lf 1585320401457348640) (lf 3195179)) (node (lf 55528894275589) (lf 869298094524989600) (lf 15638241449) (lf 3244383)) (node (lf 96218878664867) (lf 15906513101) (lf 16040960209) (lf 1638472))))))
set_option maxRecDepth 524288 in
private def p2462515 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x279e2cf821093cb08140af49e38546278602081ee93bf0aa416449dd8f9e197a4edc6390cfd1a563e2869500051cfe3e0873e93b3021400d804293af0a4c1bb49d5858a274e434844693a3134c4e7c43708b1273631f89cb894e198a4e4c0a913811d663ac83e0938f02c44e049c5856a0c4416a49c381a2254c1b749c181a61c6416249bf897a12324dec59f0c1126ee3c5850493730c7c16b49b78c3a188433289b58f3214ea4d9c313059d26c624f8446935f186c2234985870e26124d6c2c7117b188c22346fb917a1bea4d5c665121324242234299835a156a144c299051201ba4d4c12d0a09232632f879991921e6245fc31d059d1b5e45f86d68dab1f0c36a46d982060302359c6b30db11b0e361806a8e93205c3a442c18582269e38c80d2934b02f416849a38c52146c1fd845293431924406499f88da146a356c6ad0df526760d582e093370b944ccc1bb05c121b6195818f10d9265e17182ce932b009406149939076076237cc7c30df126460ce82d4931f10142a7498d8ae2152a4c5c0ab12e526261b6883b90761be23a9c75307c1261e095836890db0b94167476b90da1daa4c2c51d0a71260e0588981826e03324bfc53d0c3e11224bec12d019925ee20f851a92f30e1c2264977864e19d24bac13712e125ce0968971806e034a4b7c6270b02152a4b6c0b1089125ae0bd88350a7125a6150860e92cf160c30749658bb219d24b1c1b505c125861d0854e8eab1de4350c3e10d421d524afc061048d2576314839508d6114a4adc26702b6085a4acc78f0dad209e3138527104e19b24abc39f0a9925561b2895390761b52355c71b0e3a1aac35687cf0f32199430c853a92a30aa442e494f926606640f6854b0a9a100c00f83aa929b14941dc85730ac123b64768660929714ec30c866092930bfc17e865901c9251e477866f080223c24a2c13710fe19824a1c0b1059506a615c834b060106960d280050351250624280e4927f0c2415a82ce8e5701ac1a486c70f621caa49ec19903d924ee045806e92730e842294937864219c249ac525073615cc2a6493383320e9c2a6493189d61442497c5bd0c0924b6275843b08cd24ae276868a925304741b449278872114a3ebc7d70fb21c5a147c28f00dd24962dd89238a4e1522490c3530aba189c34648d38c92234a48fc39508a50a46152829100dd1d3e214806e84cb022c132806e8d2f1a5c3a783e0923b18e4330491b85520b2448cc84f0cc1245e3e187ce91df19d433885bd0b9a23ba03cc07b00f20db248ac48b09e51a0e05882c50c461122340c6830c221a02489c64505dd244630b861d0cfd243e30c861d121b14f441ac8350585242e3fa8175100d24263e7876d8f861db2483c61d0cc51c1e03786e784021b9a113c707044d24161cd8548920710c424b844a920314a42a548ff8ea20f82373c35705fd1abe35786e691fb0d6c03748fb89de1a3a47cc205060923de269843708a90d361a6806e91eb0c6c33848f38832146a478c64b11df19341f448ed8cfe1f743e448eb86aa01ba460c51d118123a6102823e91cf227c1b748e58a4a1522471c32b03120b52371c7cd0dc523861b788df913e0b2a46ec5c70a95236e14b85cf0c1d23660a1851a91af100c200866c91ab192433648d38bde1a32468c655060d233e31c85b10cc1233631f86629197186c33148bb845622ec33048c98f6e1f42463c39b0a9923161a9868c91870b1c460c8350a7922fe3c787d2917b1ab438e46e98d661ba245dc7d10e131edc38448b9851a01ba3cac7cd0f2922de0f881ef02a6069a45ac185059d22ce15b82ce9163173c33748af88721152456c64b105d22ae25380f4915312b433248a787721582382c7cd0e09229619082d08fdf0a5c15087ee9147175433748a186ca0b0444fc8170e651bfe3e386fe908f211c371489d884a0f5a44dc4250a351e5e3e187969133192434548978542183244ac7350d561b540664893887618ca448c7dd0f0d223e15982d4911b18bc2a6488b8a5e18ca444c06b07c21b0c443c7c70ea1221626384549107134c3384881898a115243fc84306dd1e363c7878c90fb13fc3e5c7cb0f9a1e2243dc4a1026213fa3eec7d90fad1e8e3d187c30fb921e6327863290ef10dc319487589a619ca439c2c50e431acc3904871886e119a437c0cf0e331c64436c7cd0da521ae2d386608f73189433187b90fb21f22434c76f0e3d219e256866290cb1ee43124863817a0b52430c05b048d1b2e3a286a780d61a9c365485f894e13fa42ec16f0585216e0bd82c290b304ec0374857828201ba42ac5cb033a152a429c175058521461548665058a213e40e87ce8edf1abc3b7484d85520b12425c2470486055410b4845826e2112424c84306d1211e3e68732908b0da433188438e6621063e687ca907f10ac28b483d85d20dda3cfc7d90f3d20ee3e18734907303d4078804f01b2035c41bc00300d61a643e386c28d3b000c34dc69d0d3520d638e88338f6e1e62418c2a905851ce63598738905f12f4416c4cf07d120ae1a98359066120a63e6876a904f12e426483e8904b026416a482380060f8434d87c10ea52086262866c903f0c84337481d8d561c6a40dc63f0cc1206621582a30c19205e3e6871885f70c5c17d8242902b04f403748138af206ec0f74811870e1112407c39b08a5) (q (ReplayFast.packedGroup 6 0x5dc0ec414d83b205340eb4b01839a034257fc09f10452bf615982e306a60b8257dc2b10d392be6326867095ef04dc1b4427d84fa076257ac41f0a2d2bce019812901a52bc62e683e895df1dd43a94aed82ce14ea4cbc2b3132d2bae15582ad02e61a745384ae98266034a573c0e901852b961908ada95c704c41b44ae1867a1f3256fc2510cf92b7624884fe95b70acc17182d095b30fbc1f6844c95af1acc066477992b21cdc1b444b38d421de42594ad58862036c24c8acb08f9265615982e305a226541674ad382460cec1b44ad184f20ce41b34acf8efa139a566c12301991f1618187c4959710c423a8446822b00cc09a80d08227044c08a867e955b19142728aac9593059c290844110c92b1e07a844d00920e040154ac581622a12460c38711820b22561c38715072a0c1644ac1864a2a3255fc137157b0da455dc7350daa034255cc4150a05031e00280c6956f1bcc0d94ab591f620124cfc7ff084a267a559c19f1563062c0034aaf886212442234aad868a19fa26fc39709bd2aae05580cc95530e042054aa789e21a2a552c0370ffd2a8e54787fe9543192c2e08672953f2024292854b153b068454dc18d000d2a6644f82c2952f0cf44c34a95815204ac4734a93865a19c2548c53d0f3a1e6c390876f058e188c4b64a8f806e033a360c16f12861c74384871f04560894028804f0d81014e115822500a607e434bc6970d712a36144837e9517205c16546c181620aa40fb81f90ea61a7421980d90d811af639f86bc95130aa4543c03710de23fa542c84d067a29ea541c71f0ede25b2540c5c70cd9239e473884c94ff0cf453ec84d026e29ee44f836894f31acc0674a778e3e29d64ac80cc8eaf1d0c3ba83b5058e155c3ab871c94e705bc4704a71867e0d043544a6f8e3e25644c04a6d8a3a15ac29d4a69882a1a5c3ad498b81561284534898a94d71e7429e4a698da620a44bc4a67826e0dba532c5d30b820fa2531c1710a752986279846694bf02ac250844694bb0e1c29e4a5b8826103c52a4a598a3a156a52bc3250f8d295627184e51111294e019813501a52946087805f000d148e0fb85230d91293e01781d493e709f4026822a937f10cc223491b8172001a47fc0b105891ece3d985e491a30adc0c482ce90c3000c412c70303f51f660b088248f9b09ec1b347c78ce219d4325864d0bb20fa23e2c78109cd1f0e0fa88368f8315342a5840307551efe0b881d88f7b129c09880f08f7718a422a47b7862e21823d8c65909191eae29386328f530ae41ac88d08f4b0af4003478f872a1064261840a846708dc119802a8f07038432c89f28eeb0aac156869c83cb078c0f282e08ee70ae41ac865505fd1d9e01d80908ecb18a422b46f18c6211620c0c6950d3a1bc43a985af03011c1e18b87068ec718fc48d472f8c9a26fa352c72f0d491c5639787148deb1cbc37a46df8e5e1b7a35fc72f0d7d1ade39786b687c31e0c1f0406b8f0601aa001c78300051a7e3d8869e886b1f0421a46f38f821bca3a1c7c10e851cee3e388fe8d331f1c34c46bb8f8e1aea358c7c50d61054639d815080331cec00c46fd8e761bf2385c73b0e151c3e3e1870e8e971f0c3a5470d8f9a1c32376c7cd0dd91a8e3e686a28e4b1f3439246c18f1e1b023a6c78f0e991bbe3db86ee8d8b1edc36247578f6e1e922c8c7d90b2111f63ec847c8d9b1f6436646c98fb21b2204bc7d9012d18963df86248e1f1ef4312470d8f7618922c8c7a90b211bbe3d5859088fb1dcc23e46ed8eea11f221ac76308691bae3b384348d9f1d9421a43e18eae0f8212ec70f04b91b36386825c82a31bbc0a846c98dd60542362c6ed02a1025e36680968d831b3c04b406b8d9201aa358c6c100d51aa6362806a80331ac400c46a38d520062001c6a300051a7e34f80028d4b1a94001470785721c1a4d1c4c3134527ce1a589f293c7160c4f149bf887226fa373c2b90dcd238e15b88e294930d6452449e784d6279a4a0c0ff128129361a9837c949726bc331455d87721572181c30300d528462568a10949319543494a47855a0aac0b9869c948b02c442640e78916039a443c4e707c2221c3be46998d32000a521c03b03cd290639287cd0fb528fe17887170e471f643914a3d8a52057a51dc6270abd28e62e88242946f13bc28b4a35804a031a519c4ef14631094236851090cb1f644324a2f840a0bfa516c65705fd1a6e06e80030d361b6a3a8c3e10bca1d443e387ae94571b4c0664a29890611fc34748bd917a0b12513c663144b213c1654a238c560b82510c9090cc5287e004869c943b0ae450cc3171431286e15c8a198cae081c17f4a1793a60b1a143c287142b0a54037428b853a0a2c0374a138b961542508c0b713d9283e31c86628d8f1a5c39e43038f621b1a17ec3030c560bf2506c483090a0c02505c5d10c1528262bb85ef0c19137607484dc940f17ac2df860a940b0ee423344418c3e110429e4a0383720b8238dc6390e352806306860f080e164c1f449ff8bba19f24fec48108fe119a4fdc40107fa0f424fcc35100dd1aae4db86ab058527de14f88b893eb0d7403749eb93d614fa4f9c2b9061a0c024f8c6630c36111226fc57d0a91136626f83e309b124f601f893c93df185c30a89d493db1c6c16249178522183a38dc71b122e198a4f5c38107b127a629285270bf5) (ReplayFast.packedGroup 6 0x103401683d4989b02c424f8c4c98eb0b840f7804113f131ce31a833f0bc619f2638c03f033207c2637c4030c1d2ece09884a1176522d615b88b498db1ba45bf4c6b815612b45104c698c9e0ad418a830091bb065c46e4c67863e2b6a632c76f0f9e30e2631c623189b31341644c6186960dda62fc35305c20df40dc885897672ecc27f4c5d8b4e183a36bc6d70195316e2c985fa98b301040f84c57862a0c843fc833d0ff9251e2e389470cde189c2a74c55815a00c4069488188d22202629c4ed0ca61a3a628c52b0bd21592627c49f0cc50ec600f83b0989b1c7c40e876f0f9e292a53dca7b0595312e0f4808703d931260728304939718e44e54c478332061c0034c45902e2104161861d0cc9310e24789d4988310dc23484c516f930fe2e983e8987b173461dc5bd07d1224e3298892931f10244c7489b88de226a61cc9af0cbd30de1a98376986b0ca44314c3382ea0ab404e82c6986318ec2d48660966b147c59a497d815225f2617c9b5119d2fa624d8be8985b05ec2d882c30c3a1982608c8d30522304239ec6950e7a0e42615c53d0a760fd41c84c29849e141427f807f02361aa2379c6f30d51309e128824d0ab130960b6817f0eea1a64050c0a1058930860ba8c20984705b434e4c2182f60a0a60fc57111c930760ba8540968f15c45a34c1b89aa17343394c198bd214ac2ae4c1785420ba40f44c158bd214ac2af4c13852e257a504c4250c191d3e3a78a089823282421488ea84cb0d4c1bc826506ed303e277868a981b186c3324c0b823a034a604c16917b9301e31d85ad0cc130163c084e8980704741be48cb908220a424f88cb13613006036804497ff05b41614bfd8926128c39d4bfb8536172c2a4854b0c1e067c1fd83aa97f304dc5fbc49f09fd224633f889109fd2fd605e888497e7027c057869897e3125c4444bef813203225f6c8410ded2fae2498be98c7a198a5f3c6630cc20fe42498752978f0a045e34be5815204ac5f1c9a705952f8616582c317bf02b43ba4bdd8d861aa434c8775013a0b125edc13b13f20a225b6c49f13a702c44e987d50f9e1c843b688bc93a702c4483866311fe186c4e9490f82ea15044878b6c97b30cfc1a0888890fb21f43314bd78fba276a5eac01b004a07b242fc12d10bd2f4e3318bd194ea1f4a32dc3e307ca14b432d863297672ecc3c44bcf816227ba523c2c5148e0b2a5e6c437101d1f2e3e5866697971ccc30e881705852dbe16287698132115229cc3810a71189628e8b6e8a6f189443287210ed21f24164844b0a6e1992144c28906ed2f2633986270a952ede5db8af697732ee42a4446188c21582321c6410c852f1e09c836e978b10dc22946438c8622225e1c52b0c652f0625e8454977f187c29f4bbd815225ca536c17514d92eee46b8bb980520eaa5dbc89f05892ed632684bd0ce12ece4148446976302a41654baf8d6603425d6c137175700dc06848b9975627e445c8376975704ec14f837e9753192c3374ba78ade0e1c5414ba582f60b2a541c0b115052e8e0958ad7088d2e864328716973f0e9c0128550973b11ac4074b9b804e001a5ccc5c70cde251c3138548972f1cd41b2499393260dba5cac2e505a52e4e3188454972326845404b8f8c9618ca5c6c46b08ad2e2e2bf88dc801f003c02a4909815612b44848b3c9713210c3304b8786d2227c52247418c2a10cc2ad86990e820ed25c2c41b08152e0e1338b82945f0af45174b8382b60842147c2a3051d2e060c782b506220b3a341c81710521a0a548c0370156033a541c1751522188430f8a8296ff03c407a811700aa1aec3614a9182ea2a42365c5590aae06bc36583b495af2b5c3b84b7d88a6115401383ac92f7130c4bd47658eca10043dd4b7b805e029c0694b418b562d025bcc20d02bd2dde15d800694170a742118a0a96eb0e6c2a68b738c5a115a5b8c87f0ccd2dbe5b385b116db20cc3e886609593213c161497982c20742220c49f0cc61f3c3cb876d0f920e1c2b7897916c62d6c22285af0b52188c30a843308821d6456481770d492d3605584ad169a2cf25b5ca4516d3213c4664b678b62298a3b5c4490ed6033a5b2c19d14252d8e1c3856f16c314e430f844496bf14a442a46df85de0bc42c580dd0dbe1d625aec0ab025625c25adc431092e2d2c3314b59893e2d5e5a6865e96ab0adc003411f81ae047c078474b8e961f3a5a9c0990891211624f884496a30e042d38548969f01444444b4d8f9e1db42264b4b8f9e1db42224b4984f625125a3c52510a92cc658d8b30968b0fb43a94b43806e0ecc1e64b418a3e298a59fc4e113b52c7e04c8b1e96770094003470d86762cec1b442b1856210cc38641d384b209440e94b3d8c7e219a59dc11105e12ce61288750966f17ac328868a966b1d4c290869c966709ec5334b31965e2224091834106d12cbe13c833f06cd2cb637f86c2965715dc594c52d0382157a45fc19d117d0a163ca8829071e05dc4bf414d8d8601ac34c8713050a053257dcafb05dd2c9e3898284964b16dc591c3e10f592c8617a82ef022e037258fc19d111d2c762f0867c96370a04099836e8eab1d542584b19806e0f32576c52115d92c5e0ff8270962b14942b9854a96270d4c47d4b11806a034a587c2e3161b0a441bf4b0b82460da2584c1330d512c1e2948006960b14a42a74b03805e))) (q (ReplayFast.packedGroup 6 0x1fc23bdc46d15451da64038ab30c6a202440385710c2a35342a844759a6a20140d286110c2e11d424784c70963198c3f387d5015221ca23acd35100a11a421b81a5096220743e78475141d12c630b8b6e88eb34d44028469086e18d440481a5123a0fe4258876908e912c6234802d006e1ffc1dc8577113911d630b82c50e3e2564064881d0e6a2c6c597871d0d5a1c5c3ee87231a6a2014234843d038e0d8415f82eb0c6a2024091812b0d4e1dec3da84b108e60f7c23a84791a92242c2f28681066e0cf41b187f9133a07426a4c4370c22185c2928bc5074e0e8400383e90576070431982e10cae0cdc17887f896a3185430b80b111fe1c7c40e876f0f9e11245a8891c9a8b0e6420c83d0834b06944054d2f8ee21c8447f426391023104013840311ae268c06081030ce906966978d3506c2071c31a8677057e20144048d451a92200465e888108a6009c175800701820aec29681c10c660b84325864d0c9e0d7c1f48cd104d2098c20183a1080a06941978242971f220401383b9072a001c49683e9057614b45c74d499a8a185430b88ff0e3e1dbc6a48d4d870225b26a4c635101234d44028d49100e2e9c3ff83b91a9715dc21283d09a9318d46a3cc1f1011351669a88050c2e11a423688010ffe2a1e0588a869a5f34bc405848f098a2f3e5e788008df7185c37d81d89a5f34d44024a61901232f440087ff077234bc4388a61091211fc6a1c63308a611546a0c02716ed34d669a816f02ea058431a88090fe2201c69fc5cb131934f6308887d0cc619e44244d3b826e184430b8a85067a346404e87310e6e1c8c3c682f109fe11ec34f84e50dba037269ac1371a6a34de30b8a9906dd253640487ff129a201a160c617005e02b416047198e320b1a69acd371a6934e640087e709a6202a69bc1370c2e0b0c38f881d0f1a1cd457b867907df13fc1f785029a6b0a0413c81370c2e0b0c38f881d12b21e3439a8af7068219e435885030eb62eac20a4d3390161fc43278d318b9e19ca615c613185534be296862d077211ac4388a6108fe253a696c30f0cdd34ae04e80ad0d491bce1f78888816702cc16541b38de606ca694c48f141d272609689c89a4f05bc1654d25899a0c6c33a4d2382aa0b52690c31505a1347e09b8037175d34760ce89c499d706446754d1b817a319a4cac3211329346619e83689a2f09fc4444d158e4220c2689c8350a7534360ba883514d9341e26a84c107d128e6652806e90870d9c42188ce91f30c5c1028d0d11f20a2c51c48f9862e08146868d07000a23e4688c5bf07d1343e38e881d10661f3c4a549e5836e27924b0c18b0bae2582685c5c31a15343600288f900c2016c1f486570e0d342e2eb83e89a13195c3194d078516090a682c39509a2114a681c029000d3406054812b11c133fe33784070ce133f640b8841120e0b1267dc2b505a102ce059877499f3193433948f9862e038432c87a511f101ee03d80d299ef02c42234285815e0a124dfc09f137d2dae24f8b6a87ff18341ff860699eb067461a4cf382f21dd2678c49f089933be1548c8a917716c40b888ba99db16f433a4ceb80be091a674c67f04b619ea673c5b119cb0e1c5b04ce39052210461c49ad905226b266fc5b102f6337a670c5bb0a95337e31f89df109e1992516c65901c20c022ccc599145933762de866e97af2bdc5eb873099b71c845f04cd98b5e128c3334cd78c7230c448e86630b5e124c4444cd5902e210416582c317be325a669c73915ed3346170815f04d20d7a667c17302ca1a72666c5c90b760fa24f2c2bd0a5a060c4f247bf8ade1efa3ecc7710f3a11243ec853c9997081c2df85e90b491ec607087b09993268425e866c98bf0b9c62f4ba381562e8a453c2e7114d220621b888096f314bc5bc4cb985ce32e23a0c61f0e812f6e1918bda95ab191c56a4ca985ce32a24a7c62d173522e617388b8927b24f44a74c138ba2304a5adc63d16b5148e1578522995b0a5465649858ad22612638c58118e12636292898c96f30af45bc44df8b92137a60cc5771831307e2e38c1e82b7056c0e24cc786422e625d1c4ad17451bee37d82c2942f02dc2508a16998b17143374cc3909e199a660c38b02fe14f265fc42b0a3214440458a00997b10dc4004cbb8a3a15a429d4cb98b0201bc65bc29f18b132d601d800694870a7c5214cb38176001a658c0b1195f0e1c2244cab869632aa656c191148532ae15c82e0995327dc4534c7598fa07a40c18006914f06ec2bd8c75114d24f62c0893c98eb18bc0dd857b18e9248e1cd85811245267615c899c994f06641d3855083db312c02281ec994b0ae40dc835705c12e6e2298b9b08a9328e19384d50ce9275e19289d699430a7c01d81f0993f091c120830b042d29662b48a58993b177c64dc1f90b2129762b4851d14b9104e20981390a0932662098502992f30c45f3488d8036007c44682d2992b104c1e74c938c7219ea648c60f18b61832647c01f03cd323623c82f096c319943e7876d0f2e2d82645c17b05913226643863105a5321e0c28195000d27c6414884113e131ee49983a718f6149c2688c85897e0fa2641c3a30055320622b845508020eb23e5c12d094e1f2c2824c7f83720d741704c7d83d200740f749638576258a63dc933017618b422c4c798b3e0c1a631cc63144131361548c4c98ef) (q (ReplayFast.packedGroup 6 0x15e434f885b05861fc40b08317052e07ac609801f07591a7e09b871f103a1e3439a87cf15ee0cfc1a086791932335a34ac525074218cc2bdc65708c719641f442638c2a098c02987ed0c6a202423184b50ffe06ec2bd862d100e32c43b887210c2e23fa316c57511e515ee13180530fda18d44048463096a1ffc05886150c22185c17387fd0af61fe4522833d0e2e1c7c4f787230ede123c178896d196203541c088070aea239453284eb08761934246457b80a61fb413186351012118c25a87ff0c2a185c15c864f11fe1c7c3b7896d19620e0440385750a4a2394319843b14c912d60dd857b08da0ee449685610a5614b41f48d45000d118e13180b10c6a202402987ed0376185430b8805096a15e423187f914fe1ff415088a703d21ffc47981611586201a231c0530fda18d44048579096a20140dd869f0c5a118c2b044b584c6201405889b084c7197431a88090cee0afc4008cbd0e920ef425a8469098a114c4c78007057614b4319864b0c9a0fa41d08262896b19dc31a865d10021d241de8cbd1012014c3f682bf100a257434a869f0ff212d43fe81bb0af20a8447981e918ea31f40d3852d08c112d63088617026e0cf425a8a7e8d3f18d440480530fda06ec30b82b90c9e32ac51c82e10c661ff419b85250a5a04dc4038007195a1fc40bd8a9906d11a5632e880500a61fb4308861705ce1ff409b8a870ff225cc19e84b59a3202b4054809d0e621ccc39b8723102e1e3417782f11062053c69d86950d3e11e43bb86dd096a037427283ee950f197440289b101521f9c69c8a75863623ba4d8c0530fda0b9c4cfc7fd133b04dc30b821092bb201431a8801197a20244ae87f90c6a202402987ed0376200449e89730cee19743a483bd197a0afc53f87fd0af20a84479881318fa0114640808501820c9c1bf498f88a6009c22a497385ce29fc3fe495d8572193c319852b0a5a20bc5cd493d813202a447b87e6921b02c424f8a2091e71494623893d03d9227630a8cf68ed3022404781ee8e3714945a847199a5e32c2108ca750e3e0b120d2c84f1239014e029848f034a084415f890b0e3512c660c8577077221c44fd847f07d10536126811501a204940a640538422201c0298635101210f465e84b10ffe15bc15f890b0c26185c116809908b20e04486422d806e08b2258c46b18320ee4438845508a6009c1ca8b77000e0fa42968489891218ca0d2c211100e0afc4858053087a32f40d287fd0c6a19dc30b880b0e9212c469c84c501521c6440244b18ade185c52b82c111de1fc4234832710ba20143f3871f015212c238cc71912e50b06309861708a60b0422a4749901610f465e88090ffe11ac53084c5171e114a38dc6170b331c6c16143758a56195c66542c181320e0446142118c6a202410887f90b320b042478b690c2e254416187f102c234fa160c053087a32f431a8809034a1ff430b8b9d0ffe00dc160880508d2115404c837511390b0631a88090ae2014c21e8cbd173a1ffc31a88090a4a1d242cc803704221fe431a88090a4a014c0e382bf0c22185c3f8816f05861c7c40e874d0f9e233460386610946124c5f385a70eb21d0c2a4854b076e0e041d381a30792052c27c89c10582027435247498b9615242a583a715611c263a482c28b33014c21e86350cee185c4058599098a34e440280a9058a1c7c4ac89730ffe11ac53045998c6a20240298c1f15020e8447844b192b225ca108c63510121494029843d197a184430b82b90c66193c32b865910160fa4108848f09a212c2108c3a10a4a185c229895d08b211a43ff8099100a00dc2cc87e70176001c4b087f102de08422ccc617025a27021bac11d1381097e01b886f0c2e0b12118c43b0f6108b630b821190de0b1a029c1a50c2a185c3fe880101621da44058211100a014c3f8816f058e1c7c3b78a5f19ee1f9c247832711dd014e02988010ed2202c31a8809034a1ff415f8325045a058448585250baa153c58a82470046263c1d5422d834a1ff44008769101602c430a8617058e1c7c3b78cf7091e295a108c769101606943fe822d0fe20c94108422d8162185c1164053900202c40d287fd0c2e014c402829b0fe208b60b782c70ed2202c31a88090c2a1c7c3b7822d100e25b41c08c1e845b071c5d388730ffd08463e384c909720fa4041c64b1989014e40081a50ffa020c3fc8053018f0a6c3f8405384e61da440580b10c6a20240d287fd0c2a05bc4a889ef0e3e1c74247849d094212444ac876f0e12294c4b6838100a6307c40340538fce0c9c1c780530b4e19d2041c8010ed2202c05881a50ffa185430b830f06960ae40418a1b0b321fc40b782c70e3e1dbc67b848f0ce9020e0d287fd069620043b4880b061e0ae432782ff016218d440482bf0c2a185c04187e714be1dc439086b3058e25cc0ba890b0ffe25345c1822d04622c52041c34b061e0ae432782ff04be1e0c1f484d505362e0c1088cab018e0dd40378083021d22762b885150a3613ac20f83e90b7617a4148860690e70ee42368577183210944968d4b07d20f5c1cc840111e602140214769834a1ff430a80b10c2e23fc38f876f136220143088a110fce04fc40e87cf141e123c4cf8617150d11d638f8959151d069630b81a508ea200447f871f103a1dbc39a87cf123a283c2d383f9092e2cc461885ad0ed2) (ReplayFast.packedGroup 6 0x2ec58a46bd80a6203432486c711061af2363c3270d7b27243f342c1900210dc029880d04be0afc3098617077a11ac55c880b1452201c4858921101215ac35e86550ca2194c16087f907d2123c26883eb0eca1f9c68682c3013204b42d4871f0e3a1abc41988ab01e21b1c29e46bd80a620341a98801157228a4403856b057e242c40583bd0c26185c4628a0d0d1e17ac03884291a1a0b0c27883e90b4e16bc2d8871f0e3a0e543f886af1066017429e840b09a21f9c054812d1156004402a86bd185524861dc85ef0aee2482514c4370afa2e741a98a29171e28343138651172f137c1f44b8f854a10a45004b83873a001a55cc43708d6014c40682bf0c922a1c403890b182220242b582c1118a281e26784bd0bd60fa2495c00708f3134423c46d98ce233fc25e83e88d3f343c16145758c9213bc21b8469098a22044c786710db214521e6c46d098a2f3212fc7ed0aea28e412f8807079a02c45d389ef16a21ffa1e6c69f1016185c15f87ed04be242c161881d0f9e1c7441986ad0e3e1d342ba88071472184c50387ff13da00dc2b785ef0df6075429d82730356169c305840d083e0f341d9856518a2189c49583e8940f20043f6861308de109455c8b670fe213bc28884c3096e0a2c50383e89573109423787ed0c2618442b3856b10122ae42d386650a7e123c1c0889b08b627641ec425f8fda15d451c861704be02c447f89ef0e3e123c4ac8a331545097e34f880b0fda097c2ba49ed90020eec3a4ccbd09de11a4233425f900223cc3ff825f100232f423487488d3f185c15f87ed0d3e242c2ba8a390c92201c4f6880101620b1c38f876f174e1ffc30a8cf716a3123c5194ab98bde15dc3024a3f8f8e1fc24f6c6130c2e131441082c30b4e1c74419853b0a7e15bc1c087ff08de249c61e469f8aea28e43f689ed100202c4324869f13dd27b632486110c2e1314410867114ca175462984ed0e5e1fc419b80d505f2217451f87f88aeb15d43fe8771900a1dc440045758aea1fb23a7c655057218ca2bac74f057e18443fe8805101604dc4f687ff006e2ae4403890b0ae92ae63fe8a3913da1ffc01b8617026e270404c89c90fce10f465e8ab9026e18445a8848f0cc62dbe5d787d496a31164598c3a7162b2ddc561cb070c652ae6328865307d22ac626883a108b127b609b82bf0c22185c1de88f3100e242c66a82c31a6e1ccc3c4881d050209e41b487cf0cc630c4251849311121cec08d875d157123ce21e86110c2e0e6c65e846b173a115c247809913d91d3e3f6874f14720afc3fe88050ffe00dc5588807121615bc5f287e70e3223cc3f84ab18ffe00dc324865d087a272469c8a808e9f1d3c3f64a998b9a106c302474f947210dc2358649057e185c3fe8805127a2a1c403890b058e1c74419874f101215ac53682c10b4e283426784d3097a19bc21483e90bd61a34305828b10551d3e235874e950f10dc235839b173a115c26784bd07d2299429387ab0a9e29fe15d8b3a8e9f04dc15f861714fe242c469833706ba0b0c3a7881d04e62e5a53fc5730a4a24145328439097a203a51cc053101928364fa868d0be601ba4e4c6171391099613288c493632684441498388fe1a2a4b9c099019925761d38b76921b2f141c083ce91eb169c46a45558ada185c161871f0e3a1d3435683cd0aaa0752479c16f04f61bea453c5ef0abd1dde32a88f48ee3185c47f871f12b2260a363c01101b61b1c615471b8e361c7a362c1ad0d891c6e4ac80d08e33192419788828d3f123c54045a38b46057a316c0371385175e21b8b9c8aeb335436980d084c7175c131447981760e8c22d4263833e0e942a8421d941a0fa2029c6351012014c3f681bb0c2a185c10e84b50ffe11e431688070e3218d440480530fda06ec1318479043a12d431688070c2e200465e84690e9215d43fe87710faa1c8464587768aeb08744008cbd08d21d2431a880900a61fb40dd8263101611e425a862d100e13d43088617058a1c5c40e869f0e461cd43e787f9152e283c48e8c31067a0fe4646875488f3014c3f686351012087425a87ff04c6202c30a861708f223fc38f876f1962201c2ba871a88f3098c40580530fda0b9c3fe821d0c22185c4008cbd08d21d241628717103a1a7c39187350f9e1fe468c8ad3141e247419e813307f20bbc17883670b1611e412588888e93026405488850fcd1a7e15c880b0c6a202440e87cf141e123c229898f0d2a201c46787f113ca001a10ec263101618543088805121a098c40588050e921fe410e87fd0c6a202402987ed03761a7c40087710faa1c8447987f10c2e0b0c42d8161114e201a479c1bb052615e463a48a7926a18b23b8ccbd100218d440481bb1016283c2478771100e233c3bbc579054231d43f84771973a18b210ec0530c22185c09b8a7f067a3464056809d0e621ccc391881710820bbc17882c3141e24740a7858b043a11e40c047498c6a202402987ed03761a7c4028617057232ac17087fd14720cdc57b8733102e0b0c0b0857918951a7e131880b100a014c3f686110c2e0b9c3fe81371a7a124c34f87f912e60cf468c80ad013a1cc43998723102e210417782c3123a053c2c5821d03011a7e131880b00a61fb417387fd026e34f425387e7091e2db465e88010c6a20240dd8617057226c404c845508b211ac3ff8695100e)))) (q (q (ReplayFast.packedGroup 6 0x2c4e1408a709587048409786a89573333c05943ef89fe0fbc248873a816702cc1614aa788022a1a093c12709fd2a1e60f85c7075600a44c64a738f32150251dcce90ea219ea51cc89f106128de13d8a72945302dc31c8a110c462882504c629087627be61e867293db0b4c0ca8c808c2304dc308849f108a19e443e49bb8eda10344dd42d1916a0b4459d82ce93a3192c5e145758a5a15d24e4c01d00520f524daccf907d123de05e88f6934702fc003499f804e1532451c325114526762e1854e92d7194c029493d854a183a490c9b50cc11a4e32984f10d2523ce1d3819f0a9d23ae3f885d11a2122e63298aa6913b341c3f3488b863219ba439c611189d20de0fb883690af0e7422b481991160fa235ec605011f023c30345c189860fa22bac1c10ac10b063d58554853f1c8c489414d9696283a029c4f10d1d000e1608003029a014c40684ef06a60b9c347862b18fe01bc42b829f14990b060018053101a13bc0a686150c22185c16088070aea202c2e0880111fe1c7c40e876f0f9e32c43ff846d0b061094288848f0cca169c2d8860f052e1fc22e0c5c110e6000c029880d09de053421e846913da17cc2c1842500de32fc25b85108b830b04403800300a62034277814d0c2a185c35e880111fe1c7c3b78cb10ffe160c2e046bd90e6000c029880d029a10f44f6828f0b0628222bac2c1100e1ff40018053101a13bc15f86150c22185c324857511f6200419b835906ba27d405888ff0ff201c438b871f103a1c8c357876f0e6a0bc41778cb10ffe11b421385190a22047440a848f099212e41b287e708960fa4125811f01b60e342c38888858321cc0018053101a13bc30b82c1101622e440c8801016223fc38f876f0bd617cc44e86bd091e1f9c40a883f0a2e27d420f8c5307d122e60018053101a13bc0a6857f0b81206621e88f313d91706348881913e90b060018053101a0afc30b85750582200447f871f0ede22e42e088d5091e227245cc3e909722e42439ca3900060534416c579037617bc51d8c0e8ef717141f447718a5a253a132c64904c91c5608d872a8007000c0a68805100202c43b887150ff91dc600187708e2b27bc24f84a110161f9c10bc327117108462e0854e8007000c51c814d057e0d4c17389630e2a0a845268c37042218ac32a86510ca631fc0378c5f066a085c1f480810ba2001c0c882408423053415082e7149a047430b8a0d02761f9c05482108e2b0d4c32488c50d1e13c461e85eb105a235227cc1bb18fa2dda0f5c493030101ee32887aa800728e40a681c70c22185c3fe8805026e13e403d87ff133a02b4054809d0fce1c5416181610ef6201c42d816d00061a743898c970faa1ce43598a6706d2093c0f5477b8afe1dea38ac80514721ffc4ce8099026e05340e386110e3e20744ac87350f9e299c1b486610cc6093c1fc848f092621cc4038c310b621d6438a81eb850600d4068407b826e05340e386110c2e23cc2c1880700f60264056809d11d62074161885b02c205b43f880030d3a0a5c3898c970faa1ce45338369066e093c141807103d601bc01f8007037217cc58b41eb83d60b6c0f848eb88d618443e78663192e123c34e845b02962e0a03dc137029a071c3088617058a1c7c40e89590e6a1f3c53383690cc2198c618824f07f216c424987590e2a01ec1414873886e273c1d08b310ca2194c1f4477b98f61a2431386510ca61c662aa854c8d132ddc21b8ac289f310f451c814d00a6184c30b880b0c921a244048cbd141a1dec3ff84f9100e15a4439809901521f9c69c89d10e3223541c087f10b4e25aa439c99f100913e63248a0d0546171c598857f09f2332430385490b360fa23bdc14d0546184c30b8a8708d6160c0208429100e24f430783d911b60b142d383810fe21c740bd88330a7d1a2651c880b0c9205342bc85ef0d160a3c30385f989e230f212fc43708d634120a6c7ed04be053451c85f906a6123c62988fb0ca20fa42618bce8bf3097c51c8353029a28e412f8c530d12201c27788fb0d2218a432883e90bf220045d387ff08da21cc4e445f98c5213bc2348921139217e442b46fb88d215545e2468984be053451c86150c2e268c0588b130ca2194c1f486fb0d120d5447588570842310c28b46fb84be053451c89a301622c4c32a87f9109a1c7c4ac86510ca60fa431486270df613bc3bd846709be0eea4e4c4670a2210641dd46fb84be053451c89a301622c4c328865307d2185430b8c4309de1a442fc88570df628da4d1c80108d22c4c328865307d215542618bc48d7b185430b86bc924311a44d1488388da146237dc42100dd0b0626482c08d8f131421b84691a851af625689d489f7105427d455587420fa227cc4cf0583174c46a414d80a62034402814d01620b0430a86170c9213e2160c25f0162185430b82c109f3202c24f89d4858327bc24784a10ce208b619387e6829b201412f82bf10020b043ff803709f2201c485856f045a02b404e86bd10160d84309861705861bec38f871d12b21ab441981d516ce053227cc25f100a200416087ff006e1af44058053101a185c36386270caa194432987f907d217241d089c90a9e15243f381610ae213441618809139e20742aa80990f9e270427c88cc8d8f014c406825f100a10dc4e487e706a6231434785eb09e20fa41d084d1139e) (q (ReplayFast.packedGroup 6 0x34c51c81270a0a0fdc0268082801b012c3f384a1015604dc03c87e10fb61f7c39c86b310521e341b680d3089a049c282807f001a2b641e184151aae1d6c13c86b080f3012c3f384a1015604dc03c87330e6a1cdc41486d50f1a11340698a39024e141403e811595b2020a03cc7f100961f9c25080ab026e35841b681150f221e2435988290f2a034c2268079070226bc448867d09ca09441418037039e103c3ff838d100e15f45b2440f89c619f45e1880916722d1c2c4858d0a76201a08ac7e7026e12840558505022a2b5c56c4115826e1284282840d00fe049c43d8a39152e1fe415a836d0fe2173c58e811510da1fb208ac27304f2262c3218d65100d020e1e18b1c80d31f1c0418d06809710446b08115081e123c20984430fe22f244038491093a04dc074843f0cfe19f427084e515ee1cc439987350e6e1c8c38286d50f1a0fbc034827f0c821fe402585890ea61d4428e82b10dbe0abc34e80af1301012e1158225009601cc0fc81f715fe034a221c6450ff20ad4222443f891e2f244038491093a04dc1c38443087e1cd457b46418c9e08c44f7443f8daa03440668031013e10fc59a870f054e111617282d088872f2440386370c32186c32286730ff2169c15a853f0f36321c3b78b5305a9104e0c78d31182623c2207c40f0823334c3f0440f822a35842078d63026e28e40938505081a2bdc39987350e0a20a436a87ff0b06104c3f8844308220fcc1f88ad9013202bc04f8c990ff2191433e822b0452094441b4443826e2c7403e80d08827063c14b85cf182608fc4de8d071369103e6b18137022a03a46b08a39024e13fc2828413081e2bdc39887330e6a1c8c41484430ff219145e1880910d2201c4df8387088a2efc31186de8887138432782b50462306c1f484431786202443489d11022201a221c61b088e111404c838705aa065c4034115822a1fb20e8cadf050504566b1813714722bdc39887330e6a1c8c3ee87950daa1be45d687ff022a123c24e8aa1100e0fbc1408a53006602bc04f844303b2074459a85670ad606ac29f88090b4e19cc313863713fe157a1f7c7ff07de138450486410ce634c461e87f1046212343fc80d50c8a0bcc33e81f904aa2952320c6270c6e19f45e185dd1ace20221f7c5030cfe105432083ef0eb92a865a58aa10c4e19345cb411595ee1cd409b8505024e1cc43ee86d5175a28e46b58807022a0fb61f683f1177d35ae57b8735026e14140938d610e621f7436a8bad0e6620a451c8d6b022b045458e4d6b95b202646b4ca9d111d2c7620a875d0eb61cec35886411639359e2bb855c9acb19f42ee86090ae22f0c4044d6399a61e424dec5bd137908c6260823096ff02ac36986d50dc620a439a80f5089a0dbc1b48b2f163600441fb827b16fd35866ac87f49abf0b9445a4c9985ca32625e4c5c7032e15fc5e44021804227240878429029113ee3538a550ec213ea12bc2570ab135762e986729ab70ae41804d5994de1ff26abc44d0a0a034c03e8ad90786105401c86b70ec1355636b89ca9a2f301c68b44358eea10d44324d5382da05fc0c08775013a2eda6a8c17502de2c92577c841180e2bba668c6390e621ccc3ee884119fa19f448e84970952177c592817f15dd1ede2568cd08e0f1c1c14e87b69a9f18e438b881d0fba1cd43e7867d06d22cbc58d891d141e048c36183f90b12125c39d402f805e034a577c81719fa0b1424b8aee983f193c18d8cf6954f2a045538c1e91bf09ec0b788df06c933ce47f8cf3128535362e28207047d352e1c6844c9a9313542ec86729a7f1e4428249ad902e26b2537c80114de20145b6880a94df20144008137158a1fe43278d3f091e12843f3831b1696201c537817b1a9129be40280b114de0b2a6a4c7f11a8b193c18d8d309a8702c44c088048d6b188c15582ad19621a6435a80389a7f201440080b1117a34f636989809a771b6c06f4cc390b616c46614cc98c52196432b8cc89483290448942118a4e0842612c85b109e233a5e0c439178127b6169819713d921a62bc886881671b0c3548c25016534de0b4869881bb024c06e4d358f9e2efe3cb876d177e111246ec18f05ad21a629288dc824f1394093413990d2113203fc13906da01fc2824d2f8eea05a41614d218262129c6684d13897a1552682c39f0aa12046217881099f30cbc3e34cf78ce230ee67f866f098230ea389c50500ee03ba141c06b0e260a0a474c18911d1322e0bb8c8a99d301f42824cd19092283a665cb4b154218a43268cc98aaa1162011c023075932fe13d884299330ad46904c8d8ada1ffa645c38f0a793206640802908ad2ff65fe86c298a715a43ff42f7836a258c2948cd105ee057a628c4ad01421f545074b9185522e42627c61d0c32344a621c3690e621ccc3ee881712220b0a61bc9cb0faa028639c8721014130ae0b788df0f992ae62ee868081432b0c55c82ad01412b0e5978ac306d22c4c1b74c11894e33f25e7c51d0ad62d9a3b2c76507d12f360a581fa95bb0c541674a3989c62b72143ca391a31060e0c1828703cd2f0e33e8c73173b177c52a4a29895a28a25c8cba110612e0e2e5828b048d222e327888a917b205c41488bc82b70ae417f82e104ce056a5a5c5c70ce52cee2e3857d0a952cc613d836e93630cbc4d84b2d8e46219417882f50a3e0ce458bcb2d03f5) (ReplayFast.packedGroup 6 0x16bc3aa4b1d80062f843ba8ba08eab188c34f85990b5211dc3aa490f8ade0e142d7890e962f16c45a44b098b6230ba580c52719c1170625b85c0825f0a0409746958d2a0eea57fc5250ae226342a485751a052bae31486570cb22b7e2aa845295bb09ec1408b1695af149c2dd89048f772f042628c3d0f76208236fc3f90dbd18962b58624893312ec1f440df86820294055812b19e61b6c538804d01da03d424c80de916b1fd43f68a370fe11fa63f688b512361fa24cfc99f0f8104563f88115138b0fbc4e241db83be076a00cc0a700310bde0c382f6896311ac258475780061d5a29bc0030a6d076e0dd81da80330e2c00c46418636190217bc2bb05ed2b2e0018b9080d30cbc0344aab865e3522550c3191a9923a618888e892c314a44b04a738c9e34b2011c405004529ae30f844a9473081c62440a5814a282615682c493ff0354180412f825e0dba4f7c12b155527765668acb111123763f383130fe2045446e49d196362fc450749bd8fea1fc43fc81151a3926d625485af0cbd222e2e7888a935f233c0bd8a2480fb048c03e498b90de29124b2c4c912c9254e5ae8953152d26060ba8943103a353c39a87cf067e0d0443d8b1b186212a45f84975806e02c44aac86f12851d1e0bb869c8de7169c48e419b83362712067c6d3019d0f3e01b87310e8e1f2458d8ad3165e0f3c5078c310de503be09580ee9207048c5844901825612b45bf8b5c83af00dc0eb48918162125c51380b1092e198c3ea87cf0e421db447f890310ff005c3ba487b816218e43318cfd0faa1ccc3908b1b11fe2bac4a147b782561eda0edc1b903b605f6306860f0b7a17ea00cc04f02fa00c400c8a6a90db006c0f34869832e20da42ac5790376211e147841303d120de2c1828f102206e40f448118b060a3c62c806e8fd3104c16b47df836a001a3e3c1b900dd1e2e03a82828e4b258c00341ed97aa07b2389c19708891c3e47784c909720fa461e8ba88ddb233c2d887cf0f2e261235cc57f0b8e209c2a44643919e16c40b88a728b1b18dc32287f9062a23bc33784b91879135e2b687ec892319843e78797130a201a222c5c7104e2e2a221c4970cc5104e64387ec881f14742b58a6287df066c207412784ee345a07fc6390e4a2104489821b0cc103be25680ab17a5020e1288282801b0034402407d82661b0a03cc18d120100361b0843d1ab21fd420980ef1016049c0068161111e104c077880b00f203fc19687f900fa1f9a03cc08300f21fb43f38d5f1235020e077808280f303bc209880b00f2049e19680830fcd01e600680ef02c2104c405888f013201e424e84a1091e049c09b8af70e621cd439b87230fba1b543c6897107de1f9a03cc12700f22bda07fc3150626020c3f440ef867a1fe40068413088603bc17287ec81df00342098337056a058440583150c9e0b54077848f09422d2c08a8171100d03be0b082b5062a0b5404c8c6901aa193c09b84450fe209ec0b880ef100e1f9c07f8b4a888b0ad418a82d518d2193c4a08d3088870cf43fc816110160ad456e441386c210f46ac84130fe910fe48d87e68827104c00682e50fda04dc24f8a0f0faa1ce43598b0114cd104e0068161082504563f881150fcd104e31c8845067a1fe415a82d3013210fa006c361087a0032207c189000d0fc60ce85cb10aa182411f820113d100be057802e87db172c307400d9ab200343fa840f07e20cdc19e8341067e04dc405849f141e1fe43ea87d305ca1ce43c68ca512c601bc1b78071196a09cc64383ed03e215fc403440f9ab200343fa840f08261fb409b827b1016127c43f8a0e88271fb420980ab101610fe4658d3c882704dc19f8341067a202c24f87e70fe21fe418988f90566246c4c88807141e1f543e987390f1a2f1c1f6c6a70ec2127c31c8a390a0a0fb444484150b5210461c38d350cbd0fb62d783ed13b9103e00683f190160f0e31c8844839f13546ae400d801a201203ec4a101560cf403e400d9ac2073c006436d8036030a113c2b30417321c16941cf865a1f9c62b8083894202ac03ec13715c6020c03cc7370f1a04dc03e8078824f04dc529828112a9045647c891a81071cd439b86d50f1a33a4069407d89ca049c4488789105226ba03cc50514721cc439987350fba20a436a80d3022a1132006c00d067a0cdc6b08079091e12843fc87e70c9e31a433980e1187901e603c8137001a0cfc1a0833d066e35843fc82b318d2035403f87ed04f601f403880830fce02ac07740838c9e0bfc070806f1836082c1f4407f8566111203ec64f05fe07cc63480d5026e020c07787e701c2306c61e83e90ce6161c10680ff00fa001c16a81a100fe201a077c36f108e03c2041c6c30c9e0bfc0f98c6901aa02640558bf305aa1f9c0a580e1000e306c0d083e9100e161c03e807f80fe0e342d98505177e1e2a03fc3ed07e60fc4113407d94aa222432184ff08621bb43c44079801a0cf403c848f09421fe43f88d450fcd01e609b800d067e0d0419e83371ac21fe43f88a1b0c9e31a469880d5090a341c26b87e707d602ac02587ed00fa01e457986d30daa1b8c3c5871280f31a9c35887610d72105403c8d3e80fb02ac09b8b7f12e901e635986e916f60154077404b856621b2006c04b0fce12840558137001a2b8c39887330e6a1cdc3ee86e310521b543c680f5089a))) (q (q (ReplayFast.packedGroup 6 0x8c31c82bf12021f9c4de827b029a04cc1228099092229e43ea8c07123a16d45ec4491892e10c45104245862635a20a6c62d0fd9008e0a681c7004620144058807048a1fe419e83c31002124469087f50fce14e617280bd044d09160a681c70046201409b880b100e18e43ff82451a421f9c29c88010bc21fd40018a2906d22f5c39984e31082335464b8c311aa624722f0c2b905ca269229ccb6d0c861fd2122c14d0ffe008c4028137100e202c1b08337048a1fd46ac83630fe22efc3f388f9062e27b403084d11966043c0038149010a0644641424585720b944cd872510120654122880106bf02fc169414d8ffe1fb401b8023100a04dc0a681d18ff20cf455e414d9016201c01188050fda1ffc0a68d210fce0ae431c8b170fe2110457b88010e66205c4208c9717aa30d43fa414d8fda00dc09b8abb067e0d0401b8137178e2dbc66b40239016201c01187f9029a071c24887f509ea0744400867706c20d7a248c33d0c72000c36f82a914520f3e68c8ad306ce04cc1e7435f85ca0d7a1e7c28304a2092c520867c86bf0acc168843708d2089c5fa80bf06661c9400381b506be30040c141d18ffe0e1c0e3880b067a18e41e787f500061b7c5148ac50d062b4c1b381330fb607421e7c1c705ca0f3c172880b0ffe0e1c5a687e716b6071c19e849115a60da41b3813304e614e440481bb0af20eb44098c7d180114e631c851d0ad21bb41418c730f46309a248c6390e621ccc39a87dd10821b544ed88cf136a30c43f886a1031e0ca43c082d709ce026456643cf8c6a2154404414d80461fe427a880b0ffe1fb40a688070ade0cf431c87f512161b7c1548ba7121e2bac418875515a62cbc1b3869f0e2e2b2c2d487230a422b74177414d80461fe419e8807101632fc3f887ff006e0acc0a68801196a0da4399873510821b54507848f086e07b62348bef08a9053601187f9067a201c4058cbf0fe21ffc01b856f09ea18e44a983870fce2d6c19483cf0e461f740f68abd023a048c09984910c2e1854178814d01aa123c08480990ed5124631c89db0cfa139c3bf87810e860c0c1db85e10e961a820f6c38716b600dc31c849118e616bc2d4873b00fa2af2011c023038e201c40587ff0cee07b43fa853911ba1f9c4f28809125220042348a290cb61fc2514c8cf02f6210c3ea827717861ce458549299016071c46e87e7016224a44d787f093cb071c46e87e70a3a15a437b87f111f224a44008cbd08d22d4a494c3870d061ccc3b3c9290ecd14e6403802303da1fd4405833706c61fc4514880913ca001c0c885390fce252618b89488a73071c29c4a299016201c01181ed0fea0d8c3f88337038e13d43ff8a29100211a45848b118fce24ae47c892b13d92c261b1833f068204ac0548bad015204ac58e8be29453201c1b187f10c720e1c4e980b1145212443418b5b09521f9c2d486d30ece2f6408e8b109293304c4f6476791f20a5c4a489ed06ae01bc215805b0ece001a4f6c317057228744c9ca2d07d1252647c83171826064400348dd968e29ea37bc17b161114e609580a9019a1b4c40b818105950d8e19f8341119e05ec3ea8bc30e721c841b78be1120507b615c81c710161ffc17283630c86200465e846913da2e0405f87f1000e104c2d888cf036a2de40f687cf0b82159c2bc88090f2e2f1428e85388c870b9465283ad10121bb43db88dc875b0b940e381bb0af201bc2098c4a86c70b9415c880b0ffe0cdc4cd88090e4a09144008cbd08d202fc4f642458c721bb407788dc80471fb4403880b0ffe0d8c65f87f100461fd44858ba714f6200465e87e708d22d92011c7ed100e202c1b18cbf0fe20ae43ff8643100232f42348ccf06220da43998841123a283c2d3848f178a2e6c011824486c70ae43ff87ed006e201c2b78361066e0cfc1b182eb0fea242c170899303560a040ea8a710dee205c5ea4363866e0ae43ff87ed006e201c2b7880b129220243218801197a11a41b18b7f0fe20c441ba85c1178a2e6c4c7802316ba0eb25bfc17116fd190e2b783871202190c08a494990160ae431c87ff0c4a1fc41888a1b022a03a44808801197a11a42e08b9b040a25225f6c7e707de218a1b1c03706c6333c4678bed0f7d1d2e1c285af07961d2c3304ccf8fe232d60958c998fce30d61f78c34882f1ac43ad84168b1316245f34c598b92152236fcaeb0dbd30be32c863295d704ac0548a848dbf0aa419e80030c721cc439987230fba205c42082f113b6213448e88cd023211ec04e86de925b2bac21b892d0f561bea60dc27b13852fc639c8721163629c45eacbe1199e02745234b91825602a45f289c101a605cc5c84bd38176043a38dc137006e1c6a5e4c341067e2f725e1c8cf04fe1f5466d86a8977f02a45e889ca975b060439986d306de03245d4c035050506060b6817f02f606025d0c0a917c52e5e2e8860e968f05b40bf817b025602a41b487330303205c42082c5123a30c45f482ad03012c762b4851d16120cfc1a08639006200d41418a711a022f8458e8b471a1d2e4636a87750e6a2b0a4c9c99303b2240c37b881717c1028668080a105021f545f48bd894f704ac0548a7a96ff09ec4c94b6591f22d4a5aec403048b0624102824496a7131c5cd49a5862626925a4c0bd19122fd232dc437098e2f144c78007075a2ddc47c865a968f) (ReplayFast.packedGroup 6 0xeac21883eb096512ae058817b070e32c4226861f086214fc2d984b28063089c3f6802303a21fd41b08d5910021ffc327831906361fc43f38031100e1ae45dd8444806304ac058800302f60e1c5f282cb0d0600c401a871f0e3a1b4c3ed876f106632c422686b512fe186c30f8431095615a429f85ab17b2228413b8b3913ba1a12113c1d10fea200405887ff004600dc113864393161fe2113c31906361fc43f3816f17c90746113807f044e196c40281370ffe008c3f686ff03a21c4c3fc833d0c86261c39a86fb0daa1fc458f89708c8710f432e87e71a72190a389c4370c9e0ad45a58617105d074640380230cb6089c37f8805026e1fb43ff80370ade2dfc3f881d10c9e0ad469884bd105e134c51c46ff844e196c01187ff1002003430986150c6a202437f88070b8e2a744c646ff85661fb401b8805026e15bc1c387d90d661bf44b88099111e05841f781d904f61fc2113c7ff0cb6201409b802318ae0cac19687f10fce2b8c39a86d50df6089c3f646fb826e00dc60d46c78c8a035c272891105e1089e1728973044d196e011865b0e1d07b601b81ec8cb7008c32d86fb100232f4262846917360a7c29486c68df7196c011832d0fce0c543fc87ff12a61c4c3f6465b80460cb43f38c5706c2261c39887dd0cb6131421b84691882114c1fd840312f62364288808b09c22ae4305465b930e1cd436a89ef1001190e05e8cca87f305ec62143c38552191419e87ff00462bac3f3832f0fe205ec1438831024604cc38b871d103a1c8c3ee88330e6a0bbc33e836703f207d410d806b19761eca17bc02705ad0a7e314864b0c9a2b7a12cc175106107b613d89890f7d053653b82ca81ff18e4422836906ce048c099827706061a9c3c083a509ce23b2041c5c90aa1008e4058023029a096417b87f501fe1fc40c98083100232f41e187e703da1fe436f82a915ee20142348b53110a06d415d85290132057c16281f3053e1c5a0f6c80b0046053412c82f70fea03fc3f8808310020f0c3f382b911f2190c659880515ee001c39983a7108234a44e740838326000c0e386390afe284c1c086830e661f6c1b483670cfa048c099808281ff202c17b87f5004609640a687ff03da200465e83c30fce03fc1fc87f881ff15fc00186df05522b4c57b836906ce2014099827701fe11a426383030fb62d4c3c089db030e139c58084730df50fe601187ff1016053412c82f70fea07b4400857f07861f9c63d8b77197a000c30b8643100a04dc57b8bd70e661cd427084e310821b5448e8a0f180e31541fc848f0ea61dd43d88bb70aaa02644e743c390160bdc3fa802304b22bac69087f90cb620120f6c0030786274c24b84a903da1ccc3ed836906ce276c091813304ee1f1217bc80b004609640a6867706c2065c17282b3059e0b4c17b891b0fce1edc4d188008d2b31cc1414259829a008c40587ff066e0cf43fc82b904b2200465e8643100a04dc1af87f5177e1f9c34a87f111f227b46598ab08d2b04dc1a086950dfe1f5448e8a0f07f2124c09389c28dff04dc5d74695867e0d04018803514e21a9c34a87d50e4230245f04695923a283c202c49307490d7e0cb82e506be1c9212cc337067a1fe420287e70b121fd412c89d30952125c05881ed0da6091401a8ae8848b0cfc1a0824514e1162615c819705ca26ca202c63901dd05a60bc8169179109663f88193129109164448cf3109e301a0f6c0b10d060e24577414d8046202c31c87ed029a1fe419e8245086e10143f881ed0fce09643fa80030dbe0aa457b8d19165e201403e89030b9611a45a986ff17aa052c0c58717131a1c8c3ee8809122619f42ef81fa83db0cf43ff8037130e1ccc39a88410daa04ac21b880b1a42283c402848f03d91016122880b029a1fe43ff87ed080a2b8436f87f50fce02f43998841086e0cf401b8a0f091e11542348abf10091016405814d0ff21fb457086df0fea1cd436a82190ffe00dc011836101d204ac1998a9d17de223a12cc2b319e90916405814d0ff20cf43f680230ffe20044a987e704b21fc420287f500060912202c5cb033a0ca4447891b017214a42a783ab080a2e0a12cc639067a211457087310e661c8c3ee8841123a283c60383f9092e1cec3be85e1024601f427381f512220bba122cd4f148905363f68023101618e415c814d04b209143fa80030c86201457b87310e661f7440b88410cfa2f542c4891c8c5b23e418b8a50848b008c15c862d048a1f9a316c12b0ffe178601b8abc874b16d42d6875884b305343f6802310161ffc40087b70fce09643fa800313a602c46a78497095230ac52382cb0fe21d4c0b088f90b961c1c2c386270cb20fa42a783a5000d09663db82ed006e18e415f89bd04f61f3442287310e661cd43ee88410df224745078c070b4e0fe424b873b0efa18b4091807d09ce31cc340880904b225e44c6414d85721ffc3f680370046202c0a686950fea2fc43ea8a0f091e178440281370e36270c5ea8b128d2b008c19b87ff006e118c3f8827b0d2a2014376c13713851a56011865b8572190e21b85e10b82185e32b87aa8bc311a421b8bc50d2a24b2231cd1d062202fc50d800712c2118c517424586262a74431414d90021ffc19b87ed006e008c0a687f517221f9c4ba816102de1fc418b89ed00c22e0a0a6c7ff1002202c17687ed006e)) (q (ReplayFast.packedGroup 6 0x15dc58188090a3a31cc018429980fa01243f882630566202c011846f06c2045466780e906d21ccc4208a0f123a109424785a702f223a414e88d884c7008c2378337067a1fe41888a1b0b8205e4517824b8c52196411841799346271206fc311145e23a432c85d107d1012640588cf0faa1ce4011807d08de012465f83690fda04ac1728b490fcd012640588cf0faa1ce403e802308de18e419e87f900921fb41728b490fce04ac06f836e809309ec45d836f0092047409587e7017a131c189810e81ff160c14b80b281bf09cc2c18c8701670acc16981e9017e1f7a03ec80b100202cc405807d1002037c0bc87f904c61fd400180b101fe2b1436f884d0552048c09983670e2e353c125426381be1edc3f380230afa0acc13187f116be0674194891b05a9098e011844501be008c2be87cd0e66210448e81a58b4e064e03c8a9d1a0a001a0bcc0df0f6e1f9c01181790fea06943f680ff0fe2064c2e5896f0e0d03fe05880ff0e66205c4208cfd19e6301c24b84a90ea503fe31c800306d20d9c07f8123026609dc44886a8848b0da41b38123026609dc09386a90faa1c8467941a58162000c3db87e7004615f46158d4f0fe2250c2e5816114261c1c1cb857a82f3037c3db87e7004615f408a858906261fb43e68733108224742d380790769037e31c80230cee0cdc19e87f907e21fd412287ed01be1f9c0bc87f103260a5c2e58299062e257a0bcc0b1034a04cc13f836f11c21ccc0bc8cfd09522bba0d2c33f068218e453886a7112233cc1d281a481bf02c419f8341067a18e40958867095a1f5439c87210dd20dbc07a80df0f15091633b80230c720cdc19e87f907e21fd42be8c510fce09143f8829911f2098c003424590f612a424b80b1146e04cc12243f1857210941f884458fda0b9443443f18afa0ac43f3812b10ce1f5439c836f04e609ec3f8831107e10ac61898a2d05620ed648d8d68856315f4294818d09be2c041f4407d9002202c03e80b3900a1844006407d900e2004405807d0fea000c4c087ed016226bc01184250c7212d440480b30f6e1f9c1da836906ce0ac409181330ff21a543eb884c876b02c4001873319a22a2a158c7f10ece1fb2059c00313021fb405889af0fe20a5c01185830c7219dc19b833d06820cfc3fc80b30fce0a6418b8a1d00c217441218609040217ea059c0b10256219c25687d50e721c84374836f040e02ca125c2830e46092c4894299866e0cf44f687f880fb202c271802308da200421288070966202431a851d0f6e1f9c14c87ed0b060b9415887f900fa1fc40c78297065207a416b81b5123501f631c88cf108609dc3ea873906d203fc03e8497086212aa158c7ed05ca0c4c3f442998c6a1edc28e84f50c72008c1de8cbf0ad604543fc84450e621ccc3cf879510820ac464589b5141e30c424b87530e861a741da8298888b15ac28e8b1b165e0d9c56984e70f9230c422244e780460ef43538745076a1e1431a86390e461e7c3ee86cb0ab6276c2ef81ad09ce2b7423d82f289c7008c2368801084a201c19b833d0ff212cc40484e30fda0b943928195106d138e28e86350c72008c1de856b0c4a0454095886701561f243ea879f0e721acc1b78ac30e860ed406481c90ab512ce1dc85770aea0f441eb800707320ec2255ca210f720abc5f944458c7226d44e8416d867e0d0409b816c878723e43fc43ab8a52268a118c453044f0e541f4420780ea03d20e8c31b018105b64e580a902ce1f540bf816d0e721c843748bdd14ce01d44554167939602a4512414d913e2cc2050c91d186216bc050406396f600c61c8853d02ce07ec57d40238ffe07443fa800300c61fe419e86450552008c402813715ee1cc439987350e6e1c8c3ee88170daa1e341788913155a19f433f8c55044e163c12a84e314b61414018814f106100c634d869d094a1d4a011c02300621c3a031c023029a10f401881d10fea1ffc32e864f04621fc46988d3900c600dc5c8406380460744018814d04621fc43278d31105e17143fa865d087a34e410384d3099e1fb414b823f048605840c8806314f634040388341067e0a0a118c02303a200c40a68231100a04dc327843d0fea197410c83ab169620bc69c8527015222d46238b8a875707443fa8023006205341188805026e10f432e880702f60a7c19b83f914f613843f38d390c810a7e21b82b910f2193c17f85a10db108c63278437098a11a4440867308a6263c2018c4114ca13ac11880c0829b00c40e887f500460d843878d58806307443fa80030ffe008c1b0814d0ff20cf432282a90062201409b8af70e621cd439187dd0daa0bc44898aad0cfa19fc62a858f04aa138c113829f0fe22184197814f14f61f9a14fc21903ee0cc4074869a844f027406640318046089c01884c508d20a7c540422783a21fd40a687f900060f0c403414d829a089c0118031086e0ae443c85290afe171c6538006829b07443fa802306361f9c054812b06321fc4403817b0299089e0e887f500460c6c3f380a902560c6445a403183a21fd43ff802306c220046ac80b1044e1fb401887f9067a19141548a450e2e1c7c38e881d0e461dbc419873505e20bbc1d587f1065e1f9c09580d713820d9401a824b05050eae3fc84f50fea200405887ff0cba08640fc833101d212ac40386b9088a0e04014896d089a) (ReplayFast.packedGroup 6 0x284006402180620034011846f0042109438780491041013602087ec804311bc2628629123e23c2006c023100200842be80310b8e01343f3800d0b8e209c26684df11e22a02026c023100200842be80310b8e0134006c00d0006064c3fa404d900202ac09580e9004600842be80310b8e0d84212870f104e183c3028b3b09be15241398161047200a45bb804d0fea0cc44a1864f0e3e207454086af0e6a123c25c836501e20fa419b80d518f101360188021004615f42e388270a922cec0148079000d012661e866b126100864008031004601d402480210fea29bc21280df1286207439a804d0fce133467c851b0a221fc408e836502da13ac61e404d900200843fa803114de008c21280df1286207439a871d10661c7c4ac87170f3e02c40248075100e04ac1b284b31012032428e8273000600b402687f10b9e183c30585670b0617742ac81c90fd9013646f816d0fda169c2c189ea80432004018802306c20acc01080751002008c09580ab009a201400684a10c2a02cc4dd8446809b2004055812b01d200c40248075004619dc1b084250b1a1c3c18a832b0ff21fc4059807d09662024045848f099212e433583e902da161c1b287310e661f74371868501e203d408f85e301b601345a7408b8a22146c46c84eb00da022c61e860b0cda192c2fd407d884a04ac270807d0a221ccc335836502db09cc13d860f0b061fb2059c6350966202203ec6e309ea02ac2708511091e132425c811f01e203d41f480db00a2161c4434049804600c44008075066e0cf43fc80490fea29bc058842501be0ae4059807d0fcd03fe1d983d280fb01f421287f50256340445a82730b06183c61e84b9126101d601180750fea11b453740df8fea201c485817b0fda1fc42c188da81670c6c6928a2d187901f615c85cf0632286c4b2821d0ce901d6400803100460d84159804900ea00863f3832d0e1e003431a88090aee0ee460c85751a0e246c16a8021000d01d60958063815622541b44049806220040118677066e0cf462b87f90e1e31a4402800d122a185431a86791012306402487e71a0e1902024c0ab176500c640580490062201409b807d0046018c3fa807506d2348436f87e701661fe203ac07d0046012419e87f900ea1f9c059c2b9087a32f42eb825f0c2e321203ac33d0ff20ae419b80630fea00c403e802300920e6c4058805026e10f461b84a702ce02a44e587ed02c233f43ea8cbd0b021ccc39086e90bae1544463807501e2185c20386270fe2035410e8235060d018e03e802300920e6c4058031100a10f407f806315ee1ccc4208cbd0bae115c24780bf0cce2a7400385a71609018e011807d0566012407f80630fda202c0188805066e0cf43fc84630fe209ec5338733108215f415887e7094e069433340498062201409b807d101618e440380b30fea01243f880ff01be0da469087330dbe1f9c66a87f911f2242c4958357000e0b7c03787ed05b232b206fc0ff101602cc3fa80490fe201f40188805066e0cf40b68b110ff102ce05987f10566202c018880500fa037c6908c9881bf02cc3f880ff00fa202c0188805066e0cf43fc892b06221f9c50d89cb0faa1ce4533827301be05e20b4c4b1101102ce4058031100a04dc03e86390046233c58b87d50fda1ce4172816906d609cc2c18413016505a64058031100a18e458b87ed05ca008c19b833d0ff21c946528195102103fe03e80a188d6008a03ac12b01520dbc165827f02d100c6018802300fa15f42eb8ad70b81018e1cd8581032e15341d58b748063201c40580310fea01243f88003004601f4237863900c6028446e87e700ea1fe436f82a9079d02860318807101600c43fa80490fe2000c011807d08de242c53d87e7084a131c03a87f904b20a1c38b811d0fba2cfc2894075898e24ac47c8357196620543164063900e202c01887f500921fc4011807d08de0cdc19e8341067e1fe449587e7025602a4031807506de34040c0873280eb1fb402487f10fce0a5c0118583084a02a409580030c720d84141807100ea02843ea87e1141e247424785a70c12177433d84e10286144a050c7210dd20b2c16280f501da05fc156849b0eea34ea031c7f5100e242c5f887d5014101261b18a288063201c02487f100fa008c01887ed05ca063c07f4031856601243f8807d00622fb4405807d00921fc413182990ff2008c237843d0c720ef40958a970e621ccc39a87230fba1e5442086d507e2283c5f48c31095e1d4c1f0873f0e0608bc28e856b18e6018a117c7530bba20243a88b2b04aa0bcc177800701b20abc50f4031901601f402487f104c60a643fc802308de10f431c83bd06521f9c0958a970e621ccc39a87230fba1e5442086d5141e2fa461884af0ea60f8439f870307e200c41288b390a3a15ac03140318046202c31c807d087a11bc02487f104c60a643fc83290fce2a5c39887dd07e217743998841123a169c507848f084a0ed4304822f04761e3c01888090ee22cac5cd8629087216941f4403190162a5c3998841141e12bc6188be907c21c0c3a9873f0e6a1be43ca87310fba1c8c03e843d0c72008c1de851d0ad631cc581803087e319f4340863509c2202465e8a04876b202c54b87331082283c2578c3117d20f8438187530e7e1cd437c87950e621f74391807d087a18e401183bd0ace))))) (q (q (q (ReplayFast.packedGroup 6 0x2c43548283006e21bc5ea41cf8caa1a2c34785f311fa20540e7415586b20b82017c15510161f9c18987f906521fc40f980090c7e211440284ef0f9a1ccc4208663091e28c43ff85e1023a20fc50689f5005d07ce00487e706261fe431f8845100a0acc3f682e518fe1f9c277820900dd0746424866082ab055440541cf83a212ec41f415583e60acc0048805026e21141b4863f0e661cdc3fc81cf0f1a1dcc04c8bf905aa13841f7815513ce29220f9c4ef0fce07cc1ae89f50413205441f80b909760fa432881d083e700bc47d41d18d1617ac1f484cb15e9073e40588cb100906c615489d480130034004880c82071324052c5d911a9019e46b85d311c9002600681b113420cdc47d8009026e2012004c1f3001200340d889a101620cdc0e886d30daa205c41488bd0e6a02944a188ff148a2abc24e84a106de0a9c31182ab0ff21f9c127896d063628b400b810310461c44394858706920fa403381cf1842201a0e8c1d1001107ce19b800d0362268455a41d18162033202cc5cd09aa2352004c1b100121fd419b8339001a268447d8361100a04dc4698a0d0d1e1a34404807109e217ac61e866f11aa0cb4195848f0fce1fc405580590fda27bc36886d30dc620e40b1c163034b06b429140598566016202bc057048105b625080f080131fe43fa82b9001205b419b81a50363002440541a5862a1a343388cff0bd608720b6c6490caa1fea004c009024d03de211829d172d002607b800901dd03de07b833702da18dc32a87f905522844017c6510ca61f9c01783e8830333f439940f780121fd2077c7f516da2012004c00d0012203201cc28b0c1500be277841f099606c2004c181001200e43fc833b067203dc32886530c6e18ac1f488050fda0fac09b849f0cc61f543e787d30e721acc3b6878d14ce2c6c599802f137e141461486b10fe203bc34e875b0fce052c20a8329087e11040d241b18d22145c2f98814830303dc19b84ef0ca2194c1f486910be601bc05c80ef0fcd02e640a84cb107d016617281c707d21c94209828f0846016401d82d3012202e40a34009866e03dc31582e518fe258c0e380390ff20ce432886530cba0d84037872507d201c420982d100120fac1698099017210fc199812b167a12b410c8c6d0fa905b619b88fa81ef03dc093c00d101903de01c833701ed04562cd853081ef1fe431f88fb100a04dc24f887d09c21a3a026c27304f60134048409f8916039204bc69d00e21aa201cc039026e025a01cc0ef00720dbc399884102da1cdc3c6800d013e025e19b800d0472025a04fc49f17ee060408d8c04812f2ad44064039822a09ec127827f04e60864176800d012e03dc0f9816d180e21cc3318667024e18642da822102362fe411787870f221e2404f80af0f3e1acc4f880d1074a1cec35b86f50f5e00e42f383c5077e155c10d81b103a107ce3e9878d0e2a2fda07bc23b056a0cdc21e8239101a201418082ff04c602644a08251000a082410680c300de038407e80f707d21084048802d01921b4c41488410cc6199c30d85a71552112a04bc23b04320cdc247849f092e12a411c880d04c609a44028c07056a0c0404c82ff03e603541398219087a033436886d30e0a20a404b85a70442088c11a89e704d6167c002814b00de030c51680fd01ee0fa4210840b01220e0401684490d4610cc4114097980e0264330861d0c36025c22482870022005c11442879046052c21f426984322034131809917a1098e15a823b04720bfc69182b5047608e417f825193ce1a32093c16d024e16d4333423b86261f9a11cc655101908d611a8c0f0fd508d62d88c0f0fca16244014115822a03be077861b174508be465878917ed07460b689070d92208a0d2c991100d0606420816d0cc6199c4f8863b07ea1a820bcc4a9071a27c20b6c63d0885040e43f894281bf0abc0fb89128167171c337408385ca20da034c26900dd01265dc854a806334bc34e4023872e020a010c73b159e28ea006c00d0062008c01080690fe21754024882f0a4e02862be890480d3008c018800d00420f344028137087a197410c80690fea012425e882f1a7229940548923116901a6018800d004210f41598049099e20bc4788cbd0f550126011800d0bae008601880210fce012403487f080930124402813700621974006843d004234e43f38807014202cc3fa817b050e1fe432782b90ce630f421c87b1145a138419b83f8816700843f38031001a008c23588f68143201409b8031065a0c6c3fa87f902f60a1a024c031001a197421e80211a721f9c024870e80fb188429f40498046003423780310f76040c44d4021801a00c432e812b004201f43fa80a9150a1fe402480a10fe234cc4178a1b066e29ec1458161154102860248807004201f43fa812b01522a143fc800d006205ec53d8337053d0126403802100fa1fd409580a9150a1fe415c800d0062008c18c87f1116a05ec2c188e104e6012405980a1105e19ac2cd8606814310f465e8455131e074203ec2b3025603a4018800d087a008c024807d11de133c41788f1197a0282059c43d197a21e203ec2b30062003421e8023077a19dc62b831506d21fe439886450fba32f453086350cfe1384071872f00fa20bc33480a18c6614bc045c0071346215a03ecbc517360e54478881880eb07e42ef86ee8093) (q (ReplayFast.packedGroup 6 0x198215ac10717c10ac61cd8b8c855b0274504429f80060aa43228864853b066465042998af213e44cc4295864e251a13fc27f179d03ee47788ad01f50a2e32282f11226035c06c87c2850f060c13fc5b1119109de19288b084e71a7c6278621124109a6256865f0fa602ac3b7844c84c705840bd87ef03e1097e2be8b9883af15b40eb425588ea250a043c08700da10a4648422182de0882129c63b0b52197a128c73f0ebd093e414884114950926214860c82330d1417881190cfd09161908996847716c420842358552216a03ec5b1119e1f543e787210f2e01f41614221806e2f8a106c20d05fd082e1a182ef04aa19f2104c025018107ce327867083d704b425385b10c7e19943ea86e90e1627cc41c81e583ea09d4112418787c60f9c2ed41838ade2d9a08ac57f07d904160b885b1162e2ccc30c87330f2a14fa081c653091903de0cb857f03e102960a9815705c1025e15982e305c101fe0ba81d880c7195412887a880a703a4071404b8bb21dea017c00910021fb4017867700a6192402589b101721fd43f3831901521fe4031880514fa00bc3f680530012200419b86490d1e1a3421b84f100fe17142cf85f70b3601bc319829516ee015e0c8805680ff20bc05283e880c7192405c83190cee26c408188210b8a0fa427680e30e5d014e01787ed101601fc3fa8009012e04ac05480e9052e0d840298805028e129c08080630ff20cdc32a82b90d1a1a3c50685eb09e20fa402e842301ee079404840978fce00bc3f6807f0fea04143fc82a90c7e08640048053100a04dc04b83690e621ccc391881710820bbc178884d10622334330814f0b16024c05681ea820b0d64082409780121fb40298805026e200421b802f052e01fc3fa8219066e04143fc833906760454329865107d213442e8825f0ffe060c04c80ad013a11641d183fb0c1617cc003806f0296025a0c1c2a911ce2ea44e04115805e1fb419b81050ff20cec19c807f0fea0aa40048053100a04dc4008219141a01c41418a6711ce1ccc0568209102e2f745ff8806820b195415c831713da1744082407f8012200403f82b305ca063c19482d30fce026405f812b000e06d44b18337030600b43bc80c88173331436c404d8aaa3162017c04d0fda02e400488010c9203ec08a882b0d1a281c01741158c9210dc15982e50c6600bc417852f1346082a080c8cd109e213205cc80b0fce04ac004880106c2014c40284a701721fd40548cfd145502e621b807f05660b941998c7f0caa0d643a783ad0d1a0d7c4b1811480a7200402980b9105a0eea07dccdd0db102e62778a33166e1702029c7491001013600487ed10021fc40c384d311ea002440081f30fea088440380b9100a04dc0bd84d30c9208d43fc88310e3a207441987350cda014c19b89f506ca1924269866d187a33dc45c84f10bde17fc3978809020203ec65d804d0ffd014e61e864900a508d6004880109a61dda05cc009100219244108649141a30f42de806d09da02e2110c00910020606269818083e70cb403f41878fe21fb433b880b03e61fd40c388070b6205ec11082350c6e195411d87f8844305ec2d880091002123c26384d1097e311440283e90e661e2409b82210b0e299c1b48cc30cce09fc13b872b022e046c30e86210c461f243ea87cf08fa1404390879717c22d1429f42358fda1fc440581f30fea061c403817b0b6219dc1228137044208d438f881d1a1e25643c687350f9e299c1b48661180e199c13f82770e56046c31e84a30e761d740688503078e105211ac13702f616c4004880110b630b416582350c420aac3ea87cf0fa60264056827f04ee1ce435987970f1a2f741b4853f0a76046c1c0845b08d6034428183c70ffd09163f8880b03e61fd40bd85b1044609063fc863f04772464418423582f616c46168be10faa1ce4385836f06ce0894129890284470d6455a41878fda202c0f987f50012200411182350c4e18a431b86550ca619443fc855508b20264659884d030e20742a787cf10d5088e00488010fda202c0f987f5091e134425f83e904461fe42bf8b01119a058468a87d4846b1fb400482091001088e3f68009100215fc63d8222845f1d4c31e8be6844710dc583874e84430aa431f8661128a1f243ea827f04ee1c8c39c87210e1a213441886c3015a027469b42098afe31ec34441f3801214e440041818c922a020bfc5b1026705ec65d410782fe308a082c8f905fe001c1008a1519d500260068009101903be36a8baa8173205405c8499107d018e0c0836880b310a44b3402f8ce2235461e843b09e2123434782f901c50026017812b0012018a017c7e700b203bc058800d005e26840048133091e22f439986d30f12123c4028cf71a0e283409b8105020e2cdc069836509c200b413984fd081a0242099c05901de00bc53a8133148a1c7c4ac8d4282671fdc09b813280b301643f341cf893a352a099c009170e1fe2091c1f50d9903be07787f480b300bc26688d500b216f41f484ed113217cc2ff88150a2d03be3f3802f065a00344d08c3b152500be405802f01de00bc09187f5016204cc3998b5119f904ce0048369023a1094277888282471fd400484ef0ffe073c1b481230265073e39988170fce29140e787f8826700241b48133023a0d9c27789d3091e125c254883f048a07cc124806e83e7) (ReplayFast.packedGroup 6 0x4f403746b78a920fec30241d79076075a1d7c2e3075d0cf6276833c8d6b18b403742a385460cfa358c58305422802351c9f902820be2145c72305151a7e06c80db104508fe277846680d3091c11f808100d11a6e1dc89fc8d2b11b4288428986960c4417182888d130504037468389d61442340c397150102ce1908397016519fe186813f06f519ee14883768cf318343078593077d0ebe148830918c1017602e840b075e00a40028c9e8bdf18fc42840938b0617ba009c01302ca35442c5833305de045c049869a8cd718fc13f43d1884a174a1d8c425080a11b41dc85d307a2146c1eb89fb076118ae58087188bf710e425b880e8a2710dc1dc862b0a25026e06c809b01e113861598632875b110c1d6440189c210dc2fd400b80160fcc02a439793420a5418dc00d0ff90a5647884010636171c14a81610be20e5c651866b015202c43f1466b90021f9c2508669825a18a64d68a2a89bf02c44004397872e1fd2200c31b072e1fd432787f905520a540b083270fce200405b82c90e3e2564325864d08020fa431380b709be2a8a2c2c41f0a35100614a8c470fd90e5e54e82958b0a193c3fc862905522684006831b0c9a189c4008a6511e21ff43f6854f072e10043ff8a57052a1fc43f3816f016e0b2438f8959152118a64d0800d0fea09143fe45858c4e2e2a18dc64d0c96189c2aa831b187e153a18dc64b0c9a15542c28a9b13421fd4006831b0ff91616326864b0c5200941f484cf08b1030607480c08637192c32685550c4e2bc42a4857f0636192c3268555087a18a431382bf0b8e153c334845914ae00942c281a28cd323c42678800884f109c1e9448997b62a32243c4870911196e17483210c830a841bb462d884e050428c418585ca06140da896313f227dc02081e687a30ee423683d08c571014212846f09d60ee424b822707a1186e23f848708a5184621b8b7c8c13107c26185108bf70ee428945f78a2a023428845f589de2cda118c2310b4216f433645f1899219d22f7c4250c1d17a65878141052227e41bb45e78c9633722f0c51b0ba70504037829108921832105c645041504663228118809b0f8c026423188de08c2031c35900c50be617382f88b4311bc2d044f58c6a2032238c4f508e1051627a8144829313d40a444db89ea136a216c4f50859051e27a814689e713d427944d989ea136228cc5191009145e28b88048a2b145440245118a22201228dc51b100905060a0880489d713ac40244bb8976201225cc4b9100912de25b88048a1b1434402446988d22012236c46d1009143e28788048a17142c402442b88562012213c4271009109621288048a13142440245078a0e2012276c4ed100913be2778804883f107c40244c389862012265c4cb1009132626488048833106440244c7898e201209ec13d100913362668804898b1314402413f827e2012237c46f10091706148860c8b4b110c49745a18c52192c32682308b370ee41e7458d854e0aa431986590ff1162625380a9144d041e0838b248b0b0014060457b863a2b6a0cdc0bf0335056e1ac815a85270a4c18e883c8af30c740c7857289f30f14050416b85662e520a8c51d0b6218fc256857916c2339c4d5866509f21e841c787d50e8207dc0b581508af3210441484ad187115de15982e305a515d62be88c6836f06140db8423182d15ce17488b28ae316044ab4155857205522b6c40107fa0f62225c3870ade15043cd87970ede1f3c606844a8acb340c22b456381b603c22b0c5b10cbd157e2568ce6889f113c169455d876a331a1bcc5c709150cf61e6868a851b0b9c187833d06960de4146893a846320bc118415d82ba0b822adc64b078e110c2d245539a06323a29cc423054216f422186068517037c1454121867604841b4453193f20df2296c2a9138114ae1bc82611275149610288f91891044e272811309fd144e23584668a070a441bd45018be60d5434844fd895a02dc27c82c90e3e207463244f98c3a188c4d5426f8aa609ba19fc553067d021e2a9808685330a6440444e7914e2022033c067101105f62a9817c89c72bfc40444b5954e20220adc55302b512ce5438808896313e440444ab8aea2022230c461101112a6654880886eb0dd4404449d8aba202224cc8e51011125e60c880889233054404448b931a202223acb2b1011118e594880888bb24d440441bf837e20220e1c1c3101106de0db88088383070440443b987722022224c5f1101111162fa8808888717a440444358a5a20220ddc1bb1011108e2bc88088843154c2c244118ae62022202c577101107162a981c487f3159440443f18ac620221f6c55f10110f3e2b08808879b17bc40443c78a5620221e2c52510110efe2a985fa8777154c1dd43b58ae220221d6c5bb0c0906760ce8527133901f60bd807c84df09bc2fd43ab8b7a29ca1cac4ad11790dae0b78bb086cf19241b2c3530d1d0d8e1928cc4865f0cbc43a433986760ce45fe88cc820f041c3a9435f8c7a12421aec529057618ca1abc81d0f9e2732152c37906fe0a941a6434997be0b2a1a0c45d07b10cfe214806d0b06183462d8058867b0c3c630433385520bd2198c00308690c6e26985c712ed0c6601b8ba085070a0c5ea86a8862712844d442f993ee0dfa0f5c17103d50bce1a286c685db017c5e942d59a162c12162c663080a))) (q (ReplayFast.packedGroup 6 0x14fc37583db0e7900fe17383610152272c3ea8725002e1c8401f82a704c60b22040c7ff000602a4253812d13961f243ea87d30f3e1acc3c68a5901960f04282406985ce0b7c1bb405d80d2202c3fa843d036a06e4173808906a6293442c806f0fce0314046808100ba1c92040c16103be317427e405d85ce2934037808501020234344885909b20d4c320883703e200ac2bf83a907c60f9420180e500ba018c19a4089901a01a440587f5016210f40dc82e70112127c16f837d023a2164507824f0e1a1f9c06287d50f9e1e240b087250dd21db41898ac7081a078c33c4089901a18e405882e70d461a241be89f906960564151842b0ff2201c3ff82a90a3a15a41c38089037612b4052c28b0fe1022640387ff070e15a4154810718ba2d82034c7f501620a343fc80690fe202940dc82e7011229341b3806f011a17e4307408981620a343fc80690fe2029421e81b905ce02240be837d011a01ba052c2a90ace160c2bf87ff100e14741c381ba8113203414687f9042e1f9c19b89f900e20a8c3ff80c3100e15fc34085c702fa1af41fe89e9009101a6173832513ae173c560826513f201a404681da80831fb417281ef0222022402088010fea137c05281e703d20d2c3fc82a913f20b9c0b589e3100e1ffc28e8569070e06ec3f888c315820c942e7816100d107a63fa834b0ff20aa41a989f905ce202c1b687ff08ee201c28e8569070e230c0b081e90662123c08344778afe05640f4816118990db64fc82e713c506462b486f6830b014434f40a5811201043fa84df10021fb40f782e705ca044415382b916ee1fe463e8567030a1ffc0c889f9014a15fc198c7ff0ace201c28e838703761fc452b880b020e127c25686a305170c8c3f341bb82f6230a0c8cb77054e0b9c0c840a5891e200417384df030a2ddc63e82b90ff20a9c052880b0afe041e31f87ff0ace201c28e8cdf070e14dc5b088c3086210cc2d485af020d029617384df030a1ffc5bb8c7d0ace18c4153880106fa029410b814503230644521880702c223020c2cb770b0631f2052c50d0a12119c2c183ba808302243f681ef05ce0b9408880a51016061402081e705762ddc2a981bb06fa134c0a284c483cf0b9c170404185ce06143fa828b0082079c170863105762ddc681802517190a2e173880b00e210f43ff828b100e14742b48cab05c21fe4153863116ee32b4521802500521fc40b08c810376117c247837d105e34e41b3811d0b0e02a440682c91186030c38f838506860d14357856311110a2e17382e103230b9c5bb8c471485061640587f505ce0cdc4fc8353069601c440687f913c6085c07d87ff0fce0c943f880c3100e05ae2bf85c70ed2183a061c0a9055214740bd8569059200641458716814b02243fa87ed03de0b9408880a501860cdc4fc8353069606140b58141085611a428d416b8fe20b9c0b584a70fce0c8c244416b8fe232b4038816a830b0d2c1a982e70fe227e46568071066e123c0b5c7f90552203431c8003119a1f2439187dd02320bbc105867d0b1e01ac3818bcd000d030e05287f10fea0b9c170863116ee064465681e7005a006c00f81bb08ae030c037845f02d61404406416b82d61f9c19184d1097e3444675416b81521182061c50d06f9029605280c3100d05662bf842b0c1a183c2c9826e81870b9c623857f03d102963fa843d00060b9c28e85b119561fe4154863f014a1e4c3ce87970e46219439087cf19de199405480ad013a11dc19886eb0db634ac0fb8b20814b1fd40bd851d0a66086417381330a761ffc2b381e918fa056405281a68113104c0f782b30fda0b9c17281e701120b4c14b891b06d902260f787ed05ca044400282e703ce00b412281e915fa0acc0c28cab012e01141a880890af215cc18f87e702d628f410982d308ca10dc061416b8fe21ffc405880d0c72159c15988070abe200465e816b01321194137860b0bb6101c201845308c211a2232c52f0b4618ca230c12d1aa90dce209824485cb1fb44fb81ee852f268c0b541ef88ca1ff20ddcb770de20094436415985ce27e44fb89e082231fb40dd842302220a5c23287fd05ce31d2088c7ed084606ec08882e5108d04463f887ed084606ec3fa8003022211943fe82e70da212a415087f90ffe07bc0f48c7d05320aa40168045066e0d4c038880d02c210dc1b98c47000e201c0ac84ab08c611841d985dd09620b2404c8c808963191438b871f0e461f743a689130d0a07d40fc8a5514b60e141e4437388d20dca232c00d005e20321b9c42303760b9c15086a3096231f414c8373000e005c255876908ca1462088c7f50006108c0dd880109be00243fe82e70da212a415087f903de07a463e8299055200b40b08045066e0d4c1648071101a1c5c38f86450e461f744ac82f105de032c08881f503f21a9c3da85e50cf90a3e2c1828f102201bc45b842913911c4606d80d711111c3e21580908e1b18e463147078706222237fc4ad049d1bee1dd823f88d210dc11f46f988d2116a37ac9f50d1d1bbe23786df884a146a36cc5d30a2d15c62128604833306642b8454b878a152a351c2e705421a8c1bb46cd8b621b32368c2e7037632aa204c0910c1e102403240b5816a0e3c5358c8a82ef05dc52746cd82f609ca00bc9f9140601ba00ac017002a0b2a363c4c50cd91ae6215806e827b) (q (ReplayFast.packedGroup 6 0xa6e0c5829a839b02fc204862f0729032608b80c90f7a0734372881d05950cd619a827d13250ad609b8a6711c21ccc04e881710820ad4216443b889e1532152c34d02820a92149c0f500ee10541058292854705bc151442d992e33640724413805a01fa141c81d0505004e05482a90e66205c0098830845f1a74117441181523042051c4330146111a172ca9d05ca153a057c38f015e25fa201c64b06c50b46201840708a5095e16887f08433095c3f841a78432069a01cc0390fe1102647987f085130a243f843f58af61fc20cdc19b0fe10fce29287f0865f0cbc3f843ef94321fc21ecc8d10fe10d8e1b187f086eb0dd43f842ed85da1fc20c3c219030d09de13b87f0817302e43f8404b80961fc21e8c88b0fe10f0e1f787f087832aac3f843a991f21fc21d2cd1d0fe10e564c887f086ff28bc3f8437792c21fc21b9cbfb0fe10db655987f086cf22fc3f8423384661fc21a0ca570fe10cfe50d87f0866b28743f843318dce1fc2195c8e30fe1016e02d87f08407080c3f84237846e1fc20ffc1ff0fe1019610c8064865317143f843258b861fc2191c2190bb5017e02f87f0840b08143f841a38432068a109c21904250c7642587f08487090c3f8406180c21fc218cc5d90fe1085610c8214848f091c3f842fb85f61fc218bc21906690c462df87f0861717443f842f98b9e1fc2172c5d50fe10b8618887f0831306243f8419f833e1fc213ec3170fe1074e19487f082fb0c743f84033806609f2091c79f03a609d40d7817d0245005e65b801685b30f0c3f842d5872a033a168c39711450a8e0968318840308043f8429d884a15f4307429b85aa1fc214bc06b164d07a6262843703d10a4e3538760851f0cac3f8405d8cee0172146c4eb0a290a2e21284050ba5099e1bd82d906fd040e2bf804881c710ec071810284cb0ed4131c5c90d6d06860d0841112ad096e1e284e0833b06743f8414f8b961fc2039c06b11121c0c24a80db0c8e03c437086e50e46207419982cb029e07ea005c12d12b21abc3c680d301ea03c427f850500e6002c1f9847b0d2d095e14d830b06f5093e6a386811a26078a11ec44307d108ee31c856082d310d42358169129d08c625c84c907d1085e666849909221552107c439101d062e0c587f0841b2da441841ef884a14420f4c4250d0608c20f3ca130fe1078e1cb84b483bf127c32f41d784f206bc0eb8ad083bb0c2c3f841bb894e06ea0edc35b05fd06ee0988b70836b18e424f81710475052e3ac814b0d49069e4f3820f04ce0fb20cac3250fe1064640e87cf1035063e0548ba4830b10cc218882282fb096c12b40df8c8a0bc406f869e811f023c216416b955e208a0acc657057a08320a8c4a7135104ce1ce80bf08ad045626283d10ddd041e21b846908a903b623785fa81cb18ec31e8752819711b428d40c5852219fa061c52b06ed027e21b856480bb11ac02e408396362f7203ac469178901a6159887680c7070421a84050b3501761dc84f310e101661e38d0880af09b41704041897a249a01dc7ed05ca07bc02081b9003200ec3448057031e07740ef819505ce0df417c89f9063e10ac204405783de1fb402081b90076016400c81b5022201743fc86a3048a202c15982e7002e01c44068639052e200427a831d063e1fc43f380ab095a2cf43e487d50f9e1f4439187dd0dd21e5c08f8057100e32e43ff8c6b169a0d7c311861f0706082c3538889074a01d202bc5b1130a020c3ff403b803207bc01d8373101500ee02c880d00ba1fe400c87ed03de044427a8041036a06ac20982b305ce005c14b8801000e127c50787d30f1a1f3c3b687c90fba1e7c391864500e200ec65080570ace026421f8a2110be0c4c311861f15b2082c5ce855880bb006415987ed03de0b9c18482d080b300643f68041036a06ac0f782e705ca04441a980590e4a104c01d8ca10ace0d4c32d880b052e200417382b305260ddc62f87f106121f9c3fc80ab02a203dc40340598fda1f1c02040578f9e1db43ea86e913721f9c055812d158d00663f6804103de0b94088801906a6017440081b503720b9c526864110b210dc037808d010a01a402b858300b220dc11e81a700520a3c1a080c280af1fd4173805d10020d4c32081b9149a216421b806f011a021403488070a3a1f9c0548003036a06ac3ff85690e4a030c278809f018a23142ee85eb0ab20fa43d3872100ae1fc4031817b13be1fe202bc30b00ad031632486510caa1a1c1f48a0b0669030e0dc82e7149a01bc42c83530c820d9c3478b370ca619541f4833500af256c2e8805680d315fc08a860f03e2171c2a1874f066900663f6811105ca07bc020805d100206d400c857f05be01a41738725002e18bc499406985ce15fc14e8006807f11ac1ec4019901a1fd40dc81ab05ce201c034803f10160c9c192830f0fce1fc43fc80a902f619144ef87170a4600643ff833f00dd02060278184803302a40bd89df0e3a20cc38f86af0e2e1c8c154851d0ad204cc00c81bb0b560fd434f82f505e2087c19b8c0301d900fe28e880d037206ac173803f0ffe030c04081910149030e34482df06f900fe17380c3007e0226344837c807f030c1de880d011200fc3f340c3854627e201fc80d0b060a8c01f40898a3a0c3419187f90fe2233c2d8817b0f921f3c3b18523053e1e5c056809d1a56) (ReplayFast.packedGroup 6 0x21e2b38087077212ac00383c5093a0ee41cf84990a9a17fc4e44087824e1ff440683bd0036159c40080870166202c0f381930b4e053c6668473153a09b409389970ff909b631c81df0fa61e343e7876d0faa1ba43e4849f063e0c243f387f9025a02ac635831301ea2b6430f8077193a29a20c9c0870ace064a0f3c1e703261094666825788da13ac28c41e7884a1a24148829d0c1a16ec137826c82d30b8c2f440bd885224f2043c01b024e1ff42b380870fea006c40081270ffa159c26f87f5101a02f43fc880d0c720d2c5b680c5884a031414887e70c1e12b42d3814f0cca213c69340bd8c72291440e87cf16d611b421282910c1e169c666866509d6123c28840878fea200440580190b8e2e6412b8a73064e05bc3fc87e7055202dc164871f12b225f200dc567017a05a42b58807073624941eb801b101620bc340401b873600fc2eb880d0966071c04380430736006c00e81e716ea11bc3fa839b124a05bc22a83e909a2059c3f343d782d215ac4038567017a20341eb84b3890e268c15844878a52063446343d78736249420d83e9084a0f24405845503ce05841eb44558fea05bc1ebc7f508720e6c0b387e7097e116404c8cb3059614a440e89050f9e1bca1e4c4bd0d01063e0c787f482d302f42b383b908d605a424e844900de10a41eb803d064b018c003424f9a361f9a120c7f51216059c3f38783048106fe0b4887682a70c9420440bd901a0eb412781270ace071c3fe8c8d078a02f42a5849907020e9c0df87f508aa054c2ee84430aaa10e42c683450ff20f240c5800687931fd40b087ff09c60ecc00188310e2e1c7c40e87230fba1d343e7820b1926301c01b8a5b0791054e24c83a70a960f141f68153000d115624c83a70a960f1421d8607018e068c0a983ec8877112435c8916837f0eb42b38c8d017a2a7a0a0c1410e1d02f61d68ccd0872053c2d38c8d078a1ffc09387fd101a093c2b384d90c66121c32c84830ff213042598037037e02f4171843a817b115404c80bd0fce129c09686d70ccd06fe36c84690bfe2e6c28a83ed037e1a22259c14f0c721fd40b782a9159212ca260c7f90b4e05842a384590132130426444d9875a32341e2824f101a159c0e382a709b213bc2a68157153a10e43fa81a3004a1164247859889df25741d644d982c205bc2a687f5074e2d52264c7630fe90eb63ff856f100d093e2b38c8d101600646a385c7049e0e84221808f075913060c689a289730a9c31944b390d6122a223c54d05a60e0404c8cf0882f109414583b908da0f5c28d80430d362e3a1f1c51307610eae26087e6868b0ae461742ad897e1f9a0b9c30902e509c626189388407124408341e183de031c30383e9084a10ac1a2837d00de14cc101827103c20ab21a2c1ef018e10942998689040609c40dc82ad8842070a018c2ad059602b401841ef8ffa0c6c4068009100207bc1a285f508d218241f4434586360cf6277880c83df0c6c40687fd09da0cf40048801096e11bc0f7433d863620340f480e30df62002071c0e30ffd07a6329833c81c72e9c01d40198032193425c868100ce0d0449b80e3100e1fd4400817b068a1fe4522871d106607a43ff8ba714ba04421b1c7830fcd0d1600c84b900ce0c3c57c4215842a09c214ac60f0c16108422441e9803212e4212811589d61a52081c0ab01521fca071c01909721a041f1846903d21842057c1f703f2208a033c0e30636203200cc0e3101a006418d4035868a1a1200cc0190ace30f401a82a10126183c3ff841f07d223c429c86c70ad2040c4034035987a00642b387ed006a019c403856f0ffe04541d840678032159c340829500ce13141f480af096500d62b58c8d100e0a4414e401980320d8c01a87e6827b0d1409e4363899a0c9c67641038b7a0f942938102806b006401a83ab0ff102be21284050b49024e1508092806b00642de864b103e1fd415486c7100202dc2c3866d06c6123c01a880702f60b2426c87170e3e1c743ff876f106610940578ad512fe028c1c68b3510460ec40fb86c90d6206b43f64035855202dc00185870a4e00d416487170e3e1c74357876f0d5a047c56a844d088e0e0430f89251a8e15fc2be87ed0ffe00cc0918706806b05840b78b8b0fd9006661e83e909921a0440385f106421fd418787f905520d040bd8ca30fce0fac071880d01520b2438b871f0e3a1c8c4ac876f106613fc01a8801015e2b5406f873b06860d143618af3003100d62f8830f0ff2328c3f3832109920d041f586c70b421ffc3fa80a90552105c09480351381105e34088070fea05ec15480a905921c7441984ff0e3e1d3438b872301c62034322813d06860d1420b8019006e11a448644ff8a3e16ac29d413d85de0bc40fa871081c713bc32480e308561bd2071c649156a17d44fa806d0462145c09e83590bea08c446a80e318790dbe0a6836f0c3a2e220a6c14d10b913f605e87e6847f08fc40642b1886e0ac227ac39b01da0a6a136c26d012d13661c382c911861c7c30f876f195d12d605b8ba489630ca41f4428d89720a32248c4c70fcd07fe0de81ff147912260988a3688f711bc14586de827f04fc3f3447784b21fe2152c0c706f507ee344821882e70a9433d416583f60cca041c83102e605945688ad30105114e29480a0889f053c245442d964616e21cac34b0431)))) (q (q (ReplayFast.packedGroup 6 0x72c3fc40dd81ba202c015800910020e9c006880d0ca20f9c5bb843705810376405802b001a2034004880101ba0e9c064411785720ea419a83a3000d0376006880d01060d840a38137101600ac1c0802f00122004009896b100e0fa40e5810507460b6400340139016020c006880d066e0d6457b80130ff1020e041880a8193155421c86531629020e015800d101a0024400836103de201c04185f50aa9020e0fb86fb03d100ae064808300560aa408b800d101a00bc0048801015204ac080848f08b611bc55289c08193020c08b800910021f9c26386f8810700ac0428013139a020a009c085119a128c40d8beb0c7e0034406802f0e621ccc391881700262132041c02b010a2334251881b17d60aa4006880d005e04dc0a6863f14ce2c6c5698ad105061c9c006880d005e2b445698b1b0552020c44483030e3e162c36e895905ea03740664085801a203401787d50e721c84041402b801a203401787f9019202a43f38131026e00ac247810d166602140a6410d8012200425f84d107d20034406827d04b102163998841120d00ae08b80091002116406480ad026200244008117027a003440687f90de2195405487e704fa076c1d4813706c210e4003805f05da043449d8149010a0234015816102aa169c11982ff066e2bdc5e581d082ab0bec20583ef07d104f609b800d101a00bc13d8b33029a0dbc399861d0b5a21043ba8be682631fe40068223101903263fc800d101a088c006880d02620f34006880d005e04f439a8a6704f22bdc1b081c7057e0bac09b8a370ff2002440083590572055452481c3038201bc038872b01921f9c19a800708be11e209ec137001a2034017800910020afc36a881d12e20b2c3ff816108ba242a098c361001a203401781c7057e0bac09b8a370ff2195409187e704fa056a091c00d101a00bc208873314ce2bdc58d82790e560326208873315ee299c3698137001a2034064802e822f0264006880d005e002440081230fce04ac08b813103ee1ffc01b82230a5a1fe2098c09902461f9c08b800d101a00bc15f84890822053c3698bbd0ffe15f41048550822f0034406802f057e0d84403890b03de0b2c15a85890e3e207453d828104f218ec31e86af0f9e1ef466c81171111048e004880119660264006880d005e04c43fc83a904f6349c40e81230e6a299a098c009100232cc04c800d101a00bc426871f103a256439a8123026e072c4b88b33100e1ffc0a78452824700240f3880080e713b4406400b80122004324800b097a003440682f911a9002e00583e90632133c336400b87a2048c3fc87e706521b1c006880d005e02a40988587152a213414082790e3e207439a81210152002c252807282470cbc1e084b081eb187c3108195064e05ec50b87e6818703c406180f481030aa40018019015204b41b587170e3e1c7439181a50d5e1ab441980810d02201c2b5851d168234342d980330246169c41c88d50cda12544068637027a2222040c48f105e03c407a85870101030e027869e80f70b8c0618096807f107c637401f83e20b4c00f8b54804700243fe401d815604b407a401b8ace01ec1cd892502ae14a400d83e90836008c01f801d000d006e0ab852900f60e6c2b3801b0aa2068c0cf8006834701ec1cd85670036154414981570a52071c0d18b9f0561006e03d846b05261fd41e4880b029e05bc2d381570c4e01ec1cd81f70036186c107848f188a1ccc59983650ff9055e2b3807b0736249400d81c7009a02842ba83e9029e194c21c863302ae0abc5aa81a2855f194c21c801d004a00fc22c85ff130501ee00d8567191a0f1427383cd009a10dc15783e9124a257403d42af91260b7434942938036159c1498437055e194c27042af953a18aa149c3c50a52268c1588c8c809b0f94026426f89e22032111c655044509a613e87e684bb0f3440641db8402076a12cc359067d08961ac880c843b0f6c1ef85b683ef03b4237839b0afa10dc492827107d1079e26380748397096440e87cf0e6a30c45e3833906d1049e0b8852103ee0abc57686c903960892047c08f0c09043e40681e911d5021e08787e68037159c0938087075a201c2b581e7043a006a069c12d015609a467183810da61e240698c7702a108763fa87fd06120b8c65581c303820ee40378007085200f44e482f707a9006e0f387f5010e201c2b5801b1002049c3fe83ad077a20343fc821d04ba07cc13787e700c6246c633426f8c8a27344848b4d025a02ac3e487d50c46185429a838d10fa1c8c3ee86e90f96139414941f38fea202c0f9899484bb128424f87e703e707cc405421d810e201c2b5801b024e1ff41d883ac83cf021c403856b0036049c3fe83ad03ce0ec201ac7dd0c8a087412e888914aa00d212ec27503ea0d0c12e421d8b56326a0f9c1f3064e179a0f3c01b1002021c403817509be15ac09387fd075a125c5b6880b03ce1fe415482c70e3e25640f9897d0fcd07ce1938d0711dd079e187864f05720d2c0f98cff0439021e2b3801b010e323409387fd03ce09bc3fa88010ffe02c41e2837304db00dc136426f878a0884166899e84432a742bb41e78036021c09387fd191a159c11081e70fe9088613788010ffe0f140588373161a0474110426f878a20043ff82e30fea00dc058837304db05bc4aa41e7953a265a0c9c1911099) (q (ReplayFast.packedGroup 6 0x920e4c13f0a0506a6037813b06f506660c08061010d03d64fb80f4832f0cf412e814880f7045c03d4169827601ba0aec4fd15b5055e0bf805d02050446159800b0fe9024601e841d0121040e12e814c81eb045c1be40e386fe268a067c00910010316344813101e9015e1dd823e8027101c00983e90b2e164c02b82330ff2123c00c880b0026333440388eb0c7e015c20383e90b2e00ec13f820e80af00644058013199a201c47585a7091e0c6c06287ff008a1fd40bd815d0d5615bc088401380260c6c06280cf008a201c07187f48027076c241847f0032202c2d3815500ae054c3fa822500261fe2067c0c50032202c2d3848f029e333423f8483096e076c40080cf0fea015c0228154819f02dc2f787f9019a20743e786650c72048c0a940cd9a4e00ea062c0191016169c2478425019a1fd40818ccd0afa07dc23f8483090a200426f85ef0ff211b412b862d0d120d3414880cf0c1a18e413580c5060e1fb431781990f49040e00c880b019a1fd42d3848f0206120c24284b7030e137c2f787f903ba06a2081c8070032202c06687f5084a101c2d3848f11d60fa40bd85930d56159c2e040e3896e038c40040f784fe00ea07ac50901ea1a22067c47f0906054a066c42500ae03342be85c0819b01a42038019034e05a40c384dd034101a60fb84b7080e01a418883e880d300640348322808b03342478019008a200425b803b101618e466688070ffe23ac28e8286808b015c2d3848f0032040c022880b199a1ffc3f681db006e02ac67180ce808b0ba4150857f032e03dc4468044820703340818c53100d040e2d3848f0032202c40387ff0c723392066c4070032033408183e709ba01c2081c103076a101c00c8323034d040e17180570b82180c287842b0a61033606680698b2a165c03440cd896e101c1f4405780ae0b8c2c9840703c5015e00c81f1080e164c1f4848109060c8c30085fd0566096c0e4810302d2055c066805683e7008c40041f18b26101c0d381e387d2072601184b71001069e0be816882ff04c4037415d90161ffc40387f504761e640bf41398b06109444b40458c1a07c421580448207045c1be80890a1203d60868148819b27e41a883710856055c30640bd822e054a038c1a102d1017606e804181920fa2015c02b1342097401ac117029900ae0f18405005a0c3c0ca803515320104202847507d20f1c0d3802a808300d40168195061e078c1f38291049201bc0e1847506a2085201ac443005a0c8411681e3017a173401a846b07d22f04020839d018100d60f184a9005a02f42e685a70892110c2ee805d0d020fa4239806f00e20c841168195061e006440388010ff21fd43f6818f016e03d415480030d8204b438b871f102e271c0e4876f039e00d205ec44903c6101405e405d83c6006406684bd00b903360168321045a0c3c06683791a8e05841c0848f10021fe43fa80b70272277a066c02d0642123c11681950032201c40087f5025a040c0bd8628805b078c1dc802d05be0b6c33d402d805a19340f181f3080a19bc1f885ff079e10d422486710756123c00c812d000e01bc4e4803d048a0f540818381019a1b4c414844d100100b601681e3080a12ac1dc81e2805b001c0f1825f03e6101400c849707720fa420d85cd02ba0e641ea89c9005a091401d81030fea242c0968be2817b02f403741f383c600645da805c83c7078c0f982cf8fea0c8407d41f383c603ec0ca822d0ffe0064151811083c700ec3ff81e30cba07cc4038ba710010b3607081a88593108c4b44025914a0b3c0128ae682bb08b40ae8674856b123c25082af845a19d2124c40504910a6617382a105310a4e15c830f06010a0e21c8344840713f4101427d80b6042a134c4050ae1023e1da80a1011d09960ba88351839096625b88ae846708940a6422f84d2081404280e10609088e21b82d10c21083e0a38209867a05520a2c10d029903a6074814483ff03a426d414381d2050a0f7c0e9062d019607480648217042c3f3410982121f9a0e9c1d30fcd07a626687e683cf132c3f341db89761f9a02dc05b0fcd017e02f87e6817702ec3f3413b82761f9a0e5c4d30fcd069618687e683470cb43f341a1863e1f9a030c0610fcd060626887e682bb13543f340e181c21f9a07ec0fd0fcd03e607c87e682b719dc27941578cee0efa0aac68b1019054e347880c829b1a3440641498d2220320a3c445101904f61ad880c82630d544064123869e203208bc353101904362f9880c820317ac40640dd8ca62032064c65110190076250801c815b0f14132409d831607fa042c2bd07e5020e1e281a080cf149c0a9402f85760572015c5bd0ab5004e24780a90bdd002e1b0801300ce00344068013001600bc09b802b16621ccc40b8083100e307c23b4083801a2034009800910020604015c00d101a00bc009800b0fce02a424440139016020c01580130fce02a42538101024500ae041813710160034406802f04f62ccc51b814d06de1ccc056809d055616d42d68841045d004e0098009100200ac3fc827d0752043417680068057202c015800d101a002440080dd100e0e9c04285870191037604181371016003440681cb005d0216041880b010a2334251881b17d614cc592401381060d840a38137101600ac1c0800d101a00bc004880101ba201c0828013022e) (ReplayFast.packedGroup 6 0x123c24d84af100211ec3ff83ad006e2bb45a081d50f7e1d4c13a8ab680f700244e5807b0fa901f64038bcf0f3a01ee390836a806300c440587f5002a201c0bd8009001a1ff440080c900560c3c3fc8081007500c640587f5002a201c0bd8009001a1ff400c802b0942147401d856b096a1c7c38e86af0ede20cc20780b5168216cc00e8a5f0146087c31186c4802b03543fa807b0076201c2d8817b0012233c3ea87210e1630cc0188c2500fa1b3411a8701055600542b7873d07ba0fdc115822904ea07f206ac7f500f600ec06a8009001a1ff45b688070b6203643fc834b03910366004800d0ffa0aa41f1820281ab1fd401d807b087a201c5e7879d0e4205ec26f82ca80f7002400687fd101608b403d80c981f6200203dc009001a1ff4405803b0fea201c015856b15060e341c7807b100e14743fa80090ff225441548d0d0e2e16ac0b18185053d01ee116864f002101461e182d680830374137815280130024028807b0fea032405480d90082129c09688070012014401d817505961c7c35780f101aa045c072804101b2201c0ba8357059503963fc823903ba356a06dc0f905f9035e05d80068193014400480c90ff202f606380bc819300ec403817510621c7c3a681c700a200240528117018e035c1bd813b00de043401a862701ba032447583e90c16181c206841b08421ffc0e18b4307f1035e0288009100e0eb42b580d681b3202c0288009134209da06bc25d018e055a05cc7570ea5022e0c083e880a710fc56d4051900e03ac2d880e502e2022c004804104ba03643fc863f01b602e4253812d0cca26dc3e487d50f9e1c8c374870b0f2e026c4f9812714c607ac30f80a700a61a740fa86a901ae0bc4079811b00a211f459a40b98012082405c40db8116097400480e501b60eb2075c08b001200ac40540e58fda022c00481170531036611c820e81730024403808b0fea02e440580d90ff208e4091810281b70a440ab40d98b62064411a40b9811600ac004408b81b202e40048041100e202c01d820901160ebc3fc40d98172078c00440c3852202f2051c4a10156028c0b540b9900e1fd401d80b90ad61b3440540b980761fd40048041100e02e44d0856b02f6000c28e836b025a02a438b871f0e3a1e7c35788331682298c2d385b3022e00d42ee8559035a030c3fc830f052603ec06a816d1001030e1b5871f0d5e02a4096808101860ad440040b9801208b44d080b9022e00d4080889d0cea18040d440bd8246069409e81a8817326840988144802319bc00888ee8117129c3354053845203ac17a40098012003e0e3803a80131fb400789a10082201c3fe800b001204dc3fa8801017a03ec18a8437011619b461e826f00a5022e00587f5134210dc27080b9105e0404297814d066e07b43ff846b011502e614780b880a7014c24640bd834626840dc866f00230eac61e400f8fda202c02088070ffa0044007827b0b6206ea007c0091002002c02087f5026e201c08880e50ff227343ea87390d662c6c0908ad117561ffc00780bd0ad603641f5805d037d03664e687d50e722c6c56881210d4e1d843e9878d082a0542007c6c30d7627343ea86e9094e16a42d7888901b603cc00787bc817b04dc25389cd0faa1ba404d873915a22c6c09086a90f9e1e5c5768747139a1f3c3cb8aed0faa1ce40908b1b0f9218fc253853b017a26dc309861f01b22cb2072c23905c2066c112837f000d00463fe8041026e00244038143162e09ec0b885b11666041430c8b710e66128c382879501ca08ac0c1873f00220e420a1c0091002002c3fa80f589fa074c1e1888e817b18fc09b89451036074413c82810faa1f3c19d86a90dfa1e5c576853b0d3a14740d98176808301044d080bd028501060a180f50081039e073827c832f02ac256838716ad051e09f80a506f5043e283860a818b03240a3814c813f130c2c240418286201c06287ed1016043c02083af0ff218fc3128143022e025c0e089a30aee11a404f404182860104405810f022e201c2d887ed0fea063c38e883314da065a087c0c50082050c403811700f61fd408785a7018e078402b846f084a182c08681010d12146c26184b707d1043e3f6814300f6242c3fa80a905961c744198117100e29b408781e1818e040c12e80dd0c16107c0f0423381e2035417e40c58082050c40387ed1016200425680c5015608cc0b885b108961ffc08b83af012e1fe431f827f03860cf423686b484672004062814300f705f403d41db90022d8c3ff40c58fda050c40387f5174e1ffc212833d08da144406285188083050c10480410922076c0a1813f100e1fd43f6880b0dde0eb4366404182860104104c1a100f501060a188070fea1fb44008ba700821ffa101c8070ffe0eb41c3826483b7050c09f80a5022e0a920bfc7ed174e1ffa020c33d027e11b431685190a2a05fc20c81db0082054a0f9c0191015050e10181f3067a11a4304820907d212dc28a85f70285080e3fe800b0fea008c10188008413032408082088373068c338413d847204f40a24157880a09241ff815681eb0b9c07a811705ce1a240dc8a23017908be212840504d2004c2f041c9834a072210ac2bd045d042e070827d02160d3411b82fc841f048c0a641f180b601ba0f4c1e9055d02f619e80bc80e701cc05e41e3864201ea012c2b305c6))) (q (q (ReplayFast.packedGroup 6 0x82c000829e80ab00b440080550076201c00a802f0fea05d410687f900bf005401780210012017c2d3824111d5017e00a8053814a01461a5833f00a2029402980c701ae081417e80fd0485015602288070076005401787f502ea017c13980210946124c40385a900c61d4c02c84f700aa1d0c38f87ff076e1d3458c405f8042128c249848f0076002431c802d002a201c1d68801005e1fd4001817500aa018c02f858706ea28ec3fc8d150fc1018e00180210946124c0048639100e16a43a98a3b0fae016202fc02d10020eb401080150012090447583e9044e01845c2405982ea0d244294055805a100440040538062066415683e880a3029409d80c7069a01bc10080db048500063678001012a0592022c801005b002400a800d0ffa0114405802d0fea0f0c122402d8042201c016803b015612840ba8668807f1b4c4be402d80420054004843d001a1ff4022880b032a00ec40380510fea242c26f8ba70ffe00fc3fc82a9058e1c7c38e876f1066073c5578341005a22745368587085901461228ae5031210fa01fc1950c9e00fc10a834b059a01bc19f8007018e016c09d809107d10116011803b0042127c0048639100e005402280ab00a2110433186ff0faa1f3c3c486e90eda0c4c00e844d00ee10543b086bf071e0152022c04500a5012e4fc806f037a025a022c03b100e0eb42b580450fea018c21f804500961fd2029c0210076127c40380450fea016402987da80b3008402287f50076127c403805900a720a44208179050a26fc129804b0132014c21f40598042002402287f50076127c31c87a10da61e240258099087e294c0288a8f0042002440387ff00c6147431a81130d96177c2f184fa80a300840048639100e16bc1c68b5880970b8c00a80a500a101165b68021808a00844004045801200343fe807b027e00541ca803b008a01ec40387f9009601643fa80b100d2213202cc009001a1ff400a80a50786265a025c03b001200343fe807b027e00540528807091e01643fa8ba70ffe031c212837b0a2e039c4fc4031810e0424030805f01c20fa40188006808b01ec00a8009001a1ff4022813f100e00ec40581c703d205fc025846d051901ee0f984ad001200343fe801500f6077401d80ab069601f43fa890b059607ec10c871f04020474357823280fb002400687fd002a0a2203dc8070ff200ec0f984ad00b21fd405b847700d317bc38b871d0b4e16a42d78ba710661ffc004800d0ffa201c0ba8015018e0f8c212851d0ad6182c645829f0bba10c405c4059802a002400681a70ff901163fa817d1016100c1188a3e807f193c198402180120c6c0108081002a008401787f5007e1fe401d880702ea02a4165871d10661ab438f86af0e2e1e7c001846f06c2031c2128045091e12dc0098a010c16159c20285dd0a3a155c2ac853d076606bc1c083d300b2104a022c42502ea000c23781c708f61bbc28e856b14da14f42d383810c16116c2ee89d901fe155a01fc46f03ba0d2c19f803f03f60cc412c87648043005401087f5005f05f41fa82e307b2268a010c01500421244052813f018e0dec1a589f90856039c28b4021900e00ec0ba83ad001200bc31c8361002a1ffc054803705961c5c38f871d103a1c8c3ee89590d5e1ab441987cf00fe075412680450ff20164257849b0042147465d81ad198216a434f83e1104a0cca010c2a9100e05d4001802080b3047c14b8129040d00860048639100e252c6188be9023216bc01040458696302c10c402f802a202c0ca802e807f11bc0ee834b067e07ec100833105fa250412540318cae0212017c4c5147d00965c98d411789007e4fe815b08cd0066037820105f9005600c8015006201a40178801007e007c3f683ad100e05c4012807b0ffe002431c85b108d210dc022848f096e130c1438665136e0fa428f87c90f9e1c8c3cb854107020e141c5845713460adc02c87f901be0cdc0e08096808b11a411186110b0a107c34482910529007e00482e90542108c0db89a300fa007c022850b0591007e4d18c8908b2340c00f407d9912115c640801e807f00940178801003200c403480090c72201c00787ed084209fc247846900ea1844148803e805f00643ff8009004a18e440385b1032e01ea00cc03100d201f4400846f00320a2c23d822f013e12dc11e4019804a00c4034807d1002005400c87ed001218e4403827f091e00ba040c13f09221bba03ec03100d200240128639100e01ec25680f707c501ee018806900e20052034c31b001100be23786ef0d120b8c1a88437173600bc0de8a2309c100660188019002a04e40498069030e164c113807480a72abc0a54031801200343fe8015100e009431c8031094e00ec13f805310020b8c03d87f9061232ac67d81c1134501ee4038009119e1f5438585b102e227cc3e787970dd21f243ee8723094e04b409382f3013607ac053869903ca1b0a029c4a7100e002431c827f119e1f3c3cb876d0b6210f40ed84050772034a018c009001a1ff400a81a100620574400403180760054004800d0ffa06840128639100e16c40ef81b50f9e1ffc3cb8bcf080a0ee42558052804b002400687fd002a004615f880b06420b3c01288ef0022192c44e4015801200c431c88070b621fd400a817b001a1ff401d807d00f6063c38e881d0d5a20cc3e786651152) (ReplayFast.packedGroup 6 0x207409a81250d5a1f3c0ea82c5035e1a9a013c00302de1ffc01b8635139e03ac1c087f90552254410687170e3e207424984a30e461f743a687cf0416046464a8c071111005e15c80de800f1fd4009880b0ffe00ec00384110da62ef2003c0a5002e00540c082ad000e0fa200bc059018e0aec093809d03e2091a003c067000d005603e80068027004c00a801680030be4026814d000100560598014803b042411680550cdd005e00b87f51002137c00e84a1117a00fa00ec015045a03fc00a4017802a014408484370172051425e84cf00320fa43198a7f01a9005600a801381221094148860f002604540534015901600541de80270056005c00182e30566047c400801d022e025c06d857715ce00140e2806d04c203a41be401d8156129c4e586ff0faa1f3c3c486e90eda054400e844d15b2013c03b8028802f0acc1718045190e005a015c051086e02e40a2846b02660004270848303fe268c20380db01c9009e013802d0fe9009e00a80b9028a11ac01387f5007600ac0b78167022e024402081ff014e2e3c2b68095008500ae00a81450122016404a80c0804f051417380c10542026a00ac015027e10940658013052204c2010c34b0041005601780148037016404880790036001a00ac0150047202c5b687f4802b2004127880b0fea00ec0138063002a05bc01187f9069606941b180b902b2022a011c831103a1f3c31f80230cc1009e06b81448047169c050401580c60144052812701f201cc21c82ad0b4e005422c87f90132064a00cc05f07d1000e0018801005600640a580228033000c40080230056006407d80db0056000c07e857701b2009c049401980062004011802b0106101400c803b038e105a00cc0031002202c0188023003200ac15982e3005e000c40080fd139603ec3e7876d01b6055a018c02b01060c92017c1a101b6265a005c00b0fe900ae3fa800b00561fd4017803d007605bc3ff80031002137c12a402f8fea002c01d803d0ffe00dc00188010fea137c017834b0c8500be01d803d0ffe00dc00188010fea137c40582d50006200401e87ff0fea00ec26f802f00422a243fc4021827e02941b1833f11d60fa40f38061018e0084018402f8fea00bc405403d901601241de80b5077211b40e181c1000e01bc043803d084d01263fa802f800600b65b68800805310541288084804328d4123401b810e04e40344019800603f412e80fb020a0174024815504de029a00ac0e1021604ec1a680188007000c010803b00160054016801b005200b608b80fb005e037408140158006002c08b80fd002a00b447580c502520fa40518006802b000c07e825d00b202b40474003800600ac18d40038042202c00a8002803705bc00d80fd002603ec0ad80a70ffe10e401b858d05861c7435681d503560fb42ff84690bc100a607e80fb087602ec07b4015807603f400a85a7123a1f5439089510ff20a0c0534015807604443ff803702221ffc01d816f003603f407d80f700f60e04014800701e607041d9811b079610dc2c687088007008418d880b002a0164001400d891e120c0c0820d07d2195c3fc4003807604443ff803700360c6c006800301fa03ec0a7807b02c20e040b380530ff20aa441887170e3e1c7439187dd0e9a1ab4556820b192a0a5c0ec40bb80f6118c681407d80fa02ec4e7404d85f204a409e82f902120a3c339800708a20caa005c00b0ff900be07e804d04ba029c04740218fea00bc18d802081a7034c1f4830b00e500861598020805f00bc3fa4001960e00020afc6810001023e0478000809b0134000415d84e20002033c0670001056e0fb80008013002410e4157888e000200dc01b0001054e2438000829f113c000414d839a00020a5c55d000105161588000828713d4000413d85ca000204ec09d000104e60cf8000826f0db40004131853a0002094c409000102b60568000824f062c0004123833a000208fc3670001046e10b80008107020c000411386ba0002088c4f9000104261cb8000820b098c00040b381660002076c0ed00010286050800081ff097c00040fd878a000207dc3b5000103e614d800081ef122c00040f389c60002075ccc90001039e160800081cb2c1400040df8c2e0002024c0490001036e54e800080f301e400040d98f82000206ac2110001034e2aa80008173175c00040b580122532058c3a50001029e666800081470ddc000409b98e2000204acb9f0001024e2a68000812315f40004087873e0002042c009072502061d0800080ff1514000407d874e000203dc549000101ce2a7800080d3154400040638a52000202fc527000101660a7800080ab171c000405187360002022c581000100be00083b505660b8c1b383c5087a32f4017818d0382118c0af8465127e1124109402f8002268c110402d81ba01ca010c001078a0ed4026805d10ed005600083b5029e031c21d8606801314cc000c02d1002201c00a8009063600bc3fa803b02ea0004016802102ce202c0ca80c88003002418d8001002a01140e583408003202c00a88070076011401780010fea05d410687f900be0112000c8070076005401787f502ea01542b58273002a00bc3fa80210946124c403803b00aa002431a851d0c7202942d385a9000201443fc4001900e1d4c02c87170fba1c8c1f087030d4200b400a80090552)) (q (ReplayFast.packedGroup 5 0x54c4d181448003000c002800d000e033c008800d000a033c00780f50fda004c3ff812b000203bc39a40018006001400680cf0002202c00787ed00261ffc00587f903ae03d42538007025e048468f830300d61e443ea87810f5a217c333800909d1004e00d80048017001c1128005000e08e417080e301610016002800a8023015c1e1805101da11bc0a1812313462dcc069400d800a1ff2003c005063500061478000800b00140088006800b00340028117000e0b8c19e814905220434044400d800e001417181730ff2005401d80170566047c00685770132004c40080030c7231ac5a68b3d06be187c219838907061f2405781631046177c2d685908027001c00685770076071c00282b305c6047c009843708d2268c05f815d0096011c14880650281005e0028071000d005600987fe800b000c00a8007005e0b8c01d81c7022e025c00680410aee0a44053837d01d20234036860b038a040400283e901ca02045734015800e0044003802f00261ffc01d8037001a15dc04c8460801b036c003c00703e6004c3ff803b006e1fd400680a9002a0b5440040158fea003405480130ffe00ec01b8017023a00544d380cc802b000c003829100260eec234843710e2057427583e90032005200bc00d0cba000c0038013077611a421b8871013e13ac14883e90032005400b81ef04cd005627580a7086e019c09b8b77018201cc07381070b3a043a006c0130ffe00ec3fa8007002a200426f826d000e016406380a5001a00841a889f90856016c01c82430b3e0c7200ac003092204fc00983bb08d210dc03a810710e2009428d809f01ae13ac215806f052206f41f480a708ca17b403f8606801b031c0a340078026001c08487f50ffe0154337800d0075001e40580130ffe1fd4003803b022e00dc00a84a7015204b41518bbd13821b4c15382a90dc61fe4078823903ba27fa00ac00300261ffc01d8037191a1fd4405800706c20054061816f0ff220c4154863f0e2e1c7c38e881d0e46256435687cf0066076413a801d0d4e01ac396834705de07e410d86650946124c3ac401d824a034200ac0130ffe00ec01b8007022e1fd40528059018e0dec05e811d02d21fe408682a9006a182c4e0805d0132137c1fe83fb139d001e0038013002a01540af801d056a29cc00187f50ff202dc21e83bb08e206c4217801e802b008c003c00700261fd43ff803b0192003611682a30329001e40080130fea001c00687ff054600ea006c003001e004c40587ff09ae00ec0b78437002a123c0c082ad001a166400c84b8802b10dc01d86390ffe00dc0148099002a009c0894029800605bc1658be30e3a) (ReplayFast.packedGroup 1 0xd019e000c0008007000a015a000c00d019e00143ff800f0fda00dc006800104f61bb2002c0050122))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462515 : (runProg 6 (evenMask 217) (s2462515,get4 s2462515 0) p2462515).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h60 h64 h75 h91 h107 h120 h122 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u12 := (R (R (R Z3957 u60 60) u76 76) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2462515 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4137 u60 60) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1051,(R u101 Z1936 101),(R u120 Z2889 120)⟩,⟨(R u71 Z362 71),Z1199,(R u101 Z2307 101),(R Z3235 u64 64)⟩,⟨Z686,Z1496,(R Z2459 u64 64),Z3521⟩,⟨Z887,Z1712,Z2689,Z3754⟩⟩,⟨⟨(R u65 Z67 65),Z1089,Z2052,(R u57 Z2927 57)⟩,⟨Z446,(R u120 Z1226 120),Z2342,Z3324⟩,⟨Z761,Z1539,(R u57 Z2497 57),Z3570⟩,⟨Z910,Z1755,(R u101 Z2745 101),Z3786⟩⟩,⟨⟨Z186,Z1125,Z2126,(R u57 Z3116 57)⟩,⟨(R (R Z487 u73 73) u76 76),(R (R Z1309 u28 28) u30 30),Z2365,Z3382⟩,⟨Z804,Z1563,(R Z2567 u58 58),Z3644⟩,⟨(R u91 Z958 91),Z1825,Z2784,Z3854⟩⟩,⟨⟨Z293,(R u71 Z1161 71),(R u107 (R u75 Z2205 75) 107),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z635,(R (R u91 Z1389 91) u123 123),Z2382,Z3451⟩,⟨Z864,Z1606,(R Z2644 u123 123),Z3696⟩,⟨Z1005,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2821,Z3886⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4159 u60 60) u124 124),Z35,Z35⟩,Z1060,(R u101 Z1941 101),(R u120 Z2908 120)⟩,⟨(R u71 Z367 71),Z1210,(R u101 Z2316 101),Z3253⟩,⟨Z701,Z1527,Z2465,Z3531⟩,⟨Z895,Z1727,(R u37 Z2703 37),Z3759⟩⟩,⟨⟨(R u65 Z71 65),(R Z1101 u30 30),(R u120 Z2056 120),(R u121 Z2940 121)⟩,⟨(R u12 Z452 12),(R u57 Z1242 57),Z2346,Z3330⟩,⟨(R u12 Z769 12),Z1543,(R u121 Z2523 121),Z3609⟩,⟨Z916,(R Z1759 u97 97),Z2758,Z3801⟩⟩,⟨⟨Z247,Z1129,(R (R Z2141 u44 44) u58 58),(R u121 Z3132 121)⟩,⟨(R (R u12 (R Z567 u11 11) 12) u28 28),(R (R Z1313 u30 30) u58 58),Z2369,Z3388⟩,⟨(R (R Z809 u76 76) u79 79),(R Z1579 u27 27),(R Z2588 u122 122),Z3653⟩,⟨Z976,(R Z1840 u44 44),(R u120 Z2791 120),Z3873⟩⟩,⟨⟨(R u7 Z305 7),(R u71 Z1169 71),(R u107 Z2250 107),Z3194⟩,⟨Z652,Z1431,(R (R Z2408 u39 39) u43 43),Z3458⟩,⟨Z869,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2650,Z3707⟩,⟨Z1018,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u120 Z2833 120),Z3978⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1072 u69 69),Z2026,(R u57 Z2919 57)⟩,⟨Z386,(R u120 Z1217 120),Z2330,(R (R Z3262 u123 123) u128 128)⟩,⟨(R u7 Z707 7),Z1531,(R Z2482 u128 128),Z3547⟩,⟨Z902,(R Z1734 u33 33),Z2722,Z3764⟩⟩,⟨⟨(R u12 Z156 12),Z1106,(R u57 Z2070 57),(R u121 Z2944 121)⟩,⟨(R u12 Z456 12),(R u57 Z1254 57),Z2351,Z3338⟩,⟨Z774,Z1547,(R Z2537 u97 97),Z3614⟩,⟨(R (R Z942 u3 3) u27 27),(R Z1763 u97 97),Z2771,Z3823⟩⟩,⟨⟨Z267,(R u7 Z1139 7),Z2161,(R u121 Z3142 121)⟩,⟨(R (R (R u12 (R Z571 u11 11) 12) u28 28) u44 44),(R Z1337 u122 122),Z2373,Z3432⟩,⟨Z833,(R u91 Z1584 91),(R Z2593 u122 122),Z3663⟩,⟨(R Z991 u28 28),Z1865,(R u120 Z2795 120),Z3877⟩⟩,⟨⟨Z334,Z1177,(R (R Z2275 u76 76) u124 124),(R (R Z3207 u122 122) u128 128)⟩,⟨(R Z675 u30 30),(R Z1470 u30 30),(R u107 Z2420 107),Z3488⟩,⟨Z877,Z1634,(R u120 Z2674 120),Z3715⟩,⟨Z1022,(R u37 Z1908 37),(R u120 Z2839 120),(R (R Z4014 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨Z61,Z1076,Z2048,(R u57 Z2923 57)⟩,⟨Z440,Z1222,Z2336,Z3319⟩,⟨(R u7 Z720 7),Z1535,(R Z2486 u128 128),Z3564⟩,⟨Z906,Z1751,(R u101 Z2736 101),Z3780⟩⟩,⟨⟨(R Z164 u3 3),Z1113,(R u121 Z2096 121),(R u57 Z3106 57)⟩,⟨Z483,(R u121 (R u91 Z1274 91) 121),Z2358,Z3372⟩,⟨Z778,Z1555,(R Z2562 u58 58),Z3619⟩,⟨(R u91 Z948 91),(R u107 Z1799 107),(R Z2777 u56 56),Z3833⟩⟩,⟨⟨Z286,(R u7 Z1148 7),(R Z2168 u122 122),(R u121 Z3150 121)⟩,⟨Z605,(R u91 (R u75 Z1373 75) 91),Z2378,Z3439⟩,⟨(R u65 Z847 65),(R u91 Z1592 91),Z2616,Z3670⟩,⟨(R Z996 u28 28),Z1870,Z2799,Z3881⟩⟩,⟨⟨(R u7 Z339 7),Z1187,(R u37 Z2285 37),Z3230⟩,⟨Z680,Z1476,Z2450,Z3510⟩,⟨Z881,(R Z1655 u128 128),(R u120 Z2680 120),Z3746⟩,⟨Z1032,(R u37 Z1913 37),Z2850,(R (R Z4062 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4147,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z1053,(R u101 Z1937 101),(R u120 Z2901 120)⟩,⟨(R u71 Z363 71),(R Z1205 u56 56),(R u101 Z2310 101),(R Z3236 u64 64)⟩,⟨Z690,Z1497,(R (R Z2460 u44 44) u64 64),Z3524⟩,⟨Z891,Z1723,(R u120 Z2692 120),Z3756⟩⟩,⟨⟨(R u65 Z68 65),Z1092,(R u120 Z2053 120),(R u57 Z2928 57)⟩,⟨Z447,(R u120 Z1227 120),Z2343,Z3325⟩,⟨(R u12 Z764 12),Z1540,(R u57 Z2503 57),Z3589⟩,⟨Z911,Z1756,(R u101 Z2746 101),Z3787⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),Z1126,Z2135,(R u57 Z3117 57)⟩,⟨(R (R Z488 u73 73) u76 76),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2366,Z3384⟩,⟨(R (R Z805 u76 76) u79 79),Z1568,Z2574,Z3645⟩,⟨(R u91 Z961 91),Z1831,Z2786,Z3861⟩⟩,⟨⟨(R Z295 u69 69),(R u71 Z1163 71),(R u107 (R u75 Z2211 75) 107),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R u91 Z1421 91),Z2385,Z3452⟩,⟨Z865,Z1614,(R Z2645 u123 123),Z3701⟩,⟨Z1006,(R u101 Z1891 101),Z2824,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4165 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1064,Z1957,(R (R u120 Z2909 120) u128 128)⟩,⟨(R u71 Z368 71),(R u120 Z1212 120),(R u101 Z2317 101),(R (R Z3258 u123 123) u128 128)⟩,⟨Z702,Z1528,Z2472,Z3534⟩,⟨Z897,Z1728,(R u37 Z2710 37),Z3760⟩⟩,⟨⟨Z87,(R Z1102 u30 30),(R u120 Z2057 120),(R u121 Z2941 121)⟩,⟨(R u12 Z453 12),(R u57 Z1244 57),Z2347,Z3333⟩,⟨(R u12 Z770 12),Z1544,(R u121 Z2525 121),Z3610⟩,⟨Z917,(R Z1760 u97 97),Z2760,Z3806⟩⟩,⟨⟨Z259,(R u7 Z1132 7),(R Z2142 u58 58),(R u121 Z3136 121)⟩,⟨(R (R u12 (R Z568 u11 11) 12) u44 44),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2370,Z3390⟩,⟨Z811,(R u91 Z1580 91),(R Z2589 u122 122),Z3654⟩,⟨Z977,(R Z1842 u44 44),(R u120 Z2792 120),Z3874⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u71 Z1171 71),(R u107 Z2251 107),Z3204⟩,⟨Z657,(R (R Z1446 u76 76) u124 124),(R u107 Z2409 107),Z3477⟩,⟨Z871,(R (R Z1630 u30 30) u64 64),Z2651,Z3708⟩,⟨Z1019,Z1905,(R u120 Z2834 120),Z3992⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1073 u69 69),Z2029,(R u57 Z2920 57)⟩,⟨(R u1 Z392 1),Z1219,Z2332,(R Z3263 u123 123)⟩,⟨(R u7 Z713 7),Z1532,Z2483,Z3550⟩,⟨Z903,(R Z1735 u33 33),(R u101 Z2729 101),Z3775⟩⟩,⟨⟨(R u12 Z158 12),Z1109,(R u57 Z2074 57),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z457,(R u121 (R u91 Z1265 91) 121),Z2353,Z3339⟩,⟨(R u12 Z775 12),Z1550,Z2541,Z3615⟩,⟨(R (R Z943 u3 3) u27 27),Z1765,Z2772,Z3824⟩⟩,⟨⟨(R Z269 u5 5),(R u7 Z1143 7),(R Z2164 u122 122),(R u121 Z3143 121)⟩,⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R Z1338 u122 122),Z2374,Z3433⟩,⟨(R u65 Z840 65),(R u91 Z1586 91),Z2594,Z3665⟩,⟨(R Z992 u28 28),Z1866,Z2796,Z3878⟩⟩,⟨⟨(R u7 Z335 7),Z1182,Z2276,(R Z3209 u122 122)⟩,⟨(R Z676 u30 30),(R Z1471 u30 30),(R (R Z2432 u79 79) u103 103),Z3501⟩,⟨Z878,Z1635,Z2676,Z3733⟩,⟨Z1023,(R u37 Z1909 37),(R u120 Z2841 120),Z4025⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1080,(R u120 Z2049 120),(R u57 Z2924 57)⟩,⟨(R u12 Z441 12),(R u120 Z1223 120),Z2339,Z3321⟩,⟨(R u7 Z725 7),Z1536,(R Z2487 u128 128),Z3566⟩,⟨Z907,Z1752,(R u101 Z2738 101),Z3782⟩⟩,⟨⟨Z179,Z1116,(R u121 (R u107 Z2102 107) 121),(R u57 Z3110 57)⟩,⟨Z484,(R u121 (R u91 Z1276 91) 121),Z2359,Z3373⟩,⟨Z798,Z1556,(R Z2563 u58 58),Z3620⟩,⟨(R u91 Z952 91),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u120 Z2780 120),Z3835⟩⟩,⟨⟨Z287,(R u7 Z1149 7),(R Z2169 u122 122),Z3155⟩,⟨Z609,(R u91 (R u75 Z1375 75) 91),Z2379,Z3445⟩,⟨(R u65 Z849 65),Z1594,Z2618,Z3689⟩,⟨Z997,(R u37 Z1875 37),Z2804,Z3882⟩⟩,⟨⟨(R u7 Z340 7),Z1193,(R u37 Z2291 37),(R Z3232 u64 64)⟩,⟨Z681,Z1487,(R (R Z2456 u44 44) u64 64),Z3512⟩,⟨Z882,(R Z1656 u128 128),Z2683,Z3749⟩,⟨(R Z1046 u5 5),(R u101 Z1932 101),(R Z2858 u103 103),Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4150 u60 60) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1054,(R u101 Z1938 101),(R (R u120 Z2906 120) u128 128)⟩,⟨(R u71 Z365 71),(R Z1206 u56 56),(R u101 Z2311 101),Z3237⟩,⟨Z694,Z1498,(R (R Z2461 u44 44) u64 64),Z3528⟩,⟨Z892,Z1724,(R Z2697 u124 124),Z3757⟩⟩,⟨⟨(R u65 Z69 65),(R Z1098 u30 30),(R u120 Z2054 120),(R (R u57 Z2929 57) u58 58)⟩,⟨Z450,(R u120 Z1228 120),Z2344,Z3327⟩,⟨(R u12 Z765 12),Z1541,(R u121 Z2516 121),Z3591⟩,⟨Z912,Z1757,Z2748,Z3789⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),Z1127,(R (R Z2138 u44 44) u58 58),(R u57 Z3118 57)⟩,⟨(R (R Z489 u73 73) u76 76),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2367,Z3385⟩,⟨(R (R Z806 u76 76) u79 79),Z1569,Z2583,Z3651⟩,⟨(R Z966 u67 67),Z1834,Z2788,Z3866⟩⟩,⟨⟨(R Z298 u69 69),(R u71 Z1165 71),(R u107 (R u75 Z2214 75) 107),(R (R Z3183 u30 30) u58 58)⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R u91 Z1422 91),Z2392,Z3454⟩,⟨Z866,(R (R Z1627 u28 28) u30 30),(R Z2646 u123 123),Z3703⟩,⟨Z1016,(R u101 Z1892 101),(R (R Z2829 u39 39) u56 56),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4166 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1067,Z2011,(R (R u120 Z2910 120) u128 128)⟩,⟨(R u71 Z369 71),Z1213,Z2325,(R (R Z3259 u123 123) u128 128)⟩,⟨Z703,Z1529,Z2474,Z3536⟩,⟨Z899,Z1729,(R u37 Z2712 37),Z3762⟩⟩,⟨⟨Z141,Z1103,(R Z2059 u103 103),(R u121 Z2942 121)⟩,⟨(R u12 Z454 12),(R u57 Z1245 57),Z2348,Z3335⟩,⟨(R u12 Z771 12),Z1545,(R u121 Z2529 121),Z3611⟩,⟨Z921,(R Z1761 u97 97),Z2762,Z3816⟩⟩,⟨⟨Z261,(R u7 Z1135 7),(R (R Z2143 u44 44) u58 58),(R u121 Z3137 121)⟩,⟨(R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44),Z1331,Z2371,Z3401⟩,⟨(R u1 Z814 1),Z1581,(R Z2591 u122 122),Z3658⟩,⟨Z982,(R Z1843 u44 44),(R u120 Z2793 120),Z3875⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1174 71),(R u107 Z2254 107),(R (R Z3205 u122 122) u128 128)⟩,⟨(R Z673 u30 30),Z1447,Z2411,Z3483⟩,⟨Z873,(R (R Z1631 u28 28) u64 64),Z2657,Z3710⟩,⟨Z1020,(R u37 Z1906 37),(R u120 Z2836 120),(R (R Z3996 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1074 u69 69),(R (R Z2034 u39 39) u56 56),(R u57 Z2921 57)⟩,⟨(R u1 Z405 1),Z1220,Z2333,Z3317⟩,⟨(R u7 Z714 7),Z1533,(R Z2484 u128 128),Z3551⟩,⟨Z904,Z1749,(R u101 Z2732 101),Z3776⟩⟩,⟨⟨(R u12 Z159 12),Z1111,(R (R Z2086 u33 33) u43 43),(R u57 Z3010 57)⟩,⟨Z458,(R u121 Z1268 121),Z2354,Z3352⟩,⟨(R u12 Z776 12),Z1551,Z2553,Z3616⟩,⟨(R u91 Z945 91),(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),Z2773,Z3825⟩⟩,⟨⟨(R Z270 u5 5),(R u7 Z1145 7),(R Z2166 u122 122),(R u121 Z3144 121)⟩,⟨Z599,(R Z1339 u122 122),Z2375,Z3434⟩,⟨(R u65 Z843 65),Z1588,Z2614,Z3666⟩,⟨(R Z994 u28 28),Z1867,Z2797,Z3879⟩⟩,⟨⟨(R u7 Z337 7),Z1183,(R u37 Z2278 37),(R (R Z3210 u122 122) u128 128)⟩,⟨(R Z678 u30 30),(R Z1472 u30 30),Z2435,Z3506⟩,⟨Z879,Z1649,Z2677,Z3735⟩,⟨Z1025,(R u37 Z1911 37),Z2843,(R (R Z4031 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1083,Z2050,(R u57 Z2925 57)⟩,⟨(R u12 Z443 12),(R u120 Z1224 120),Z2340,Z3322⟩,⟨Z758,Z1537,(R u57 Z2490 57),Z3568⟩,⟨Z908,Z1753,(R u101 Z2740 101),Z3783⟩⟩,⟨⟨Z180,Z1120,Z2117,(R u57 Z3111 57)⟩,⟨Z485,(R u121 Z1279 121),Z2361,Z3375⟩,⟨Z799,Z1557,(R Z2565 u58 58),Z3632⟩,⟨(R u91 Z954 91),Z1818,(R u120 Z2781 120),Z3837⟩⟩,⟨⟨Z289,Z1151,(R u107 Z2201 107),Z3158⟩,⟨(R Z621 u5 5),(R u91 Z1378 91),Z2380,Z3446⟩,⟨(R u65 Z853 65),(R u91 Z1597 91),(R Z2641 u123 123),Z3690⟩,⟨Z999,(R u37 Z1876 37),Z2806,Z3883⟩⟩,⟨⟨(R u7 Z341 7),Z1194,Z2299,(R Z3233 u64 64)⟩,⟨Z683,Z1494,(R Z2457 u44 44),Z3515⟩,⟨Z883,(R Z1657 u128 128),(R u120 Z2685 120),Z3752⟩,⟨(R Z1049 u5 5),(R u101 Z1933 101),(R u120 Z2886 120),(R (R Z4076 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R (R Z4155 u60 60) u124 124),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97)⟩,Z1058,(R u101 Z1939 101),(R (R u120 Z2907 120) u128 128)⟩,⟨(R u71 Z366 71),Z1209,(R u101 Z2313 101),Z3251⟩,⟨Z698,Z1499,Z2463,Z3530⟩,⟨Z894,Z1726,Z2700,Z3758⟩⟩,⟨⟨(R u65 Z70 65),Z1099,Z2055,(R u121 Z2939 121)⟩,⟨(R u12 Z451 12),Z1235,Z2345,Z3328⟩,⟨Z768,Z1542,(R u121 Z2519 121),Z3593⟩,⟨Z915,Z1758,Z2753,Z3792⟩⟩,⟨⟨(R (R Z191 u67 67) u76 76),Z1128,(R (R Z2140 u44 44) u58 58),(R u57 Z3124 57)⟩,⟨(R (R Z490 u73 73) u76 76),(R (R Z1312 u28 28) u58 58),Z2368,Z3386⟩,⟨(R (R Z807 u76 76) u79 79),(R Z1578 u27 27),Z2586,Z3652⟩,⟨Z970,Z1837,(R u120 Z2790 120),Z3868⟩⟩,⟨⟨(R u7 Z304 7),(R u71 Z1167 71),(R (R u107 Z2217 107) u123 123),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R u91 Z1425 91),(R (R Z2404 u39 39) u43 43),Z3456⟩,⟨Z868,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2647,Z3706⟩,⟨Z1017,(R u101 Z1901 101),(R (R Z2830 u39 39) u56 56),(R (R Z3977 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z1070 u69 69),Z2022,(R (R u120 Z2911 120) u128 128)⟩,⟨(R u71 Z370 71),(R u120 Z1215 120),Z2329,(R (R Z3260 u123 123) u128 128)⟩,⟨Z704,Z1530,Z2476,Z3538⟩,⟨Z901,Z1732,(R u37 Z2716 37),Z3763⟩⟩,⟨⟨(R u12 Z155 12),Z1104,Z2064,(R u121 Z2943 121)⟩,⟨(R u12 Z455 12),(R u57 Z1253 57),Z2349,Z3337⟩,⟨Z772,Z1546,(R u121 Z2532 121),Z3613⟩,⟨Z924,(R Z1762 u97 97),Z2770,Z3820⟩⟩,⟨⟨Z264,(R u7 Z1137 7),Z2158,(R u121 Z3138 121)⟩,⟨(R (R (R u12 (R Z570 u11 11) 12) u28 28) u44 44),(R Z1336 u122 122),Z2372,Z3408⟩,⟨(R u1 Z817 1),Z1583,(R Z2592 u122 122),Z3661⟩,⟨Z989,(R Z1844 u44 44),(R u120 Z2794 120),Z3876⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103),(R u71 Z1175 71),Z2260,(R (R Z3206 u122 122) u128 128)⟩,⟨Z674,(R Z1469 u30 30),(R u107 Z2414 107),Z3486⟩,⟨Z875,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2663,Z3713⟩,⟨Z1021,(R u37 Z1907 37),(R u120 Z2837 120),Z4002⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1075 u69 69),(R (R Z2035 u39 39) u56 56),(R u57 Z2922 57)⟩,⟨(R Z410 u11 11),(R u120 Z1221 120),Z2335,Z3318⟩,⟨(R u7 Z719 7),Z1534,(R Z2485 u128 128),Z3563⟩,⟨Z905,Z1750,(R u101 Z2734 101),Z3778⟩⟩,⟨⟨(R u12 Z161 12),Z1112,(R u121 (R u107 Z2093 107) 121),Z3105⟩,⟨Z459,(R u121 Z1270 121),Z2356,Z3359⟩,⟨(R u12 Z777 12),Z1553,Z2560,Z3618⟩,⟨Z947,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),(R Z2776 u56 56),Z3830⟩⟩,⟨⟨Z285,(R u7 Z1146 7),(R Z2167 u122 122),(R u121 Z3149 121)⟩,⟨Z602,(R Z1340 u122 122),Z2377,Z3437⟩,⟨(R u65 Z845 65),(R u91 Z1590 91),Z2615,Z3668⟩,⟨(R Z995 u28 28),Z1869,Z2798,Z3880⟩⟩,⟨⟨(R u7 Z338 7),Z1184,(R u37 Z2281 37),Z3211⟩,⟨Z679,Z1475,Z2437,Z3509⟩,⟨Z880,(R Z1654 u128 128),(R u120 Z2679 120),Z3742⟩,⟨Z1028,(R u37 Z1912 37),Z2847,Z4058⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1086,(R u120 Z2051 120),(R u57 Z2926 57)⟩,⟨(R u12 Z444 12),Z1225,Z2341,Z3323⟩,⟨(R u12 Z759 12),Z1538,(R u57 Z2493 57),Z3569⟩,⟨Z909,Z1754,(R u101 Z2742 101),Z3784⟩⟩,⟨⟨Z183,Z1124,Z2124,(R u57 Z3112 57)⟩,⟨Z486,Z1288,Z2362,Z3380⟩,⟨Z800,Z1562,(R Z2566 u58 58),Z3635⟩,⟨Z956,Z1822,(R u120 Z2783 120),Z3841⟩⟩,⟨⟨Z290,(R u71 Z1158 71),(R u107 (R u75 Z2203 75) 107),(R (R Z3179 u58 58) u64 64)⟩,⟨(R Z625 u5 5),(R u91 (R u75 Z1384 75) 91),Z2381,Z3449⟩,⟨Z859,(R Z1603 u79 79),(R Z2642 u123 123),Z3691⟩,⟨Z1000,(R u37 Z1885 37),Z2817,Z3885⟩⟩,⟨⟨(R u7 Z344 7),Z1196,(R u101 Z2304 101),(R Z3234 u64 64)⟩,⟨Z685,Z1495,(R (R Z2458 u44 44) u64 64),Z3519⟩,⟨Z884,(R Z1658 u128 128),(R u120 Z2686 120),Z3753⟩,⟨Z1050,(R u101 Z1934 101),(R u120 Z2888 120),(R (R Z4111 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462515 ok2462515)
