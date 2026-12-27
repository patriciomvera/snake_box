import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2470949 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211615) (lf 155653) (lf 155653)) (lf 15235063971) (lf 1597507) (lf 57731139051561)) (node (node (lf 112710479126669) (lf 139648446742556) (lf 112710479126669) (lf 112710479126669)) (lf 97318121824393) (lf 1925339) (lf 16040960209)) (node (node (lf 10256632915856673923090) (lf 138551351017536) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 11879686313) (lf 6510288983) (lf 17114816747)) (node (lf 4228128799) (lf 864792845495894168) (lf 141302345490641) (lf 3293455))) (node (node (node (lf 873787397950718084) (lf 11275395112) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229436579) (lf 15369576645) (lf 7449960547)) (node (node (lf 1695889) (lf 1474732) (lf 1695889) (lf 1695889)) (lf 11745452195) (lf 1062963875027648652) (lf 1153052362061512880)) (node (node (lf 396334361072549896) (lf 17046683715) (lf 396334361072549896) (lf 396334361072549896)) (lf 12148170899) (lf 6241869907) (lf 2089087)) (node (lf 12819095703) (lf 35738356211743) (lf 6913024035) (lf 3260709))) (node (node (node (lf 1122439) (lf 85772107743256) (lf 1122439) (lf 1122439)) (lf 56627600613411) (lf 40136939708425) (lf 16980484331)) (node (node (lf 10805715085) (lf 1474627) (lf 10805715085) (lf 10805715085)) (lf 3288719399) (lf 123709085556937) (lf 2056419)) (node (node (lf 1270064574955216914) (lf 15435874383) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 34638307581975) (lf 12839366271999406604316) (lf 9408965512754617893054)) (node (lf 53328528744465) (lf 140200686117039) (lf 130307497435301) (lf 3326269))) (node (node (node (lf 84122371432581) (lf 139648178307096) (lf 84122371432581) (lf 84122371432581)) (lf 127005875298467) (lf 8560262142083443753096) (lf 1957999)) (node (node (lf 5570224147) (lf 13893025846) (lf 5570224147) (lf 5570224147)) (lf 16040583343) (lf 14564352197) (lf 7986798647)) (node (node (lf 51131384569877) (lf 138553766936676) (lf 51131384569877) (lf 51131384569877)) (lf 9076626847213796245654) (lf 140202699612319) (lf 3252619)) (node (lf 123705863938193) (lf 35738289143840) (lf 131407143526567) (lf 3195211)))) (node (node (node (node (lf 548883) (lf 3195245) (lf 548883) (lf 548883)) (lf 15235113123) (lf 811075) (lf 128108608659625)) (node (node (lf 918820095555379332) (lf 105564391079976) (lf 918820095555379332) (lf 918820095555379332)) (lf 6789194545579406164104) (lf 6241787981) (lf 17248936145)) (node (node (lf 100615582834835) (lf 1597519) (lf 100615582834835) (lf 100615582834835)) (lf 106114751733905) (lf 5973401625) (lf 2056411)) (node (lf 6375596059) (lf 16845725851) (lf 141302345441441) (lf 3277077))) (node (node (node (lf 4630585349) (lf 12886007872) (lf 4630585349) (lf 4630585349)) (lf 99517145063557) (lf 13758931077) (lf 15906726115)) (node (node (lf 1695903) (lf 1597612) (lf 1695903) (lf 1695903)) (lf 97318390292645) (lf 778319) (lf 974899)) (node (node (lf 119307817394327) (lf 13422477384) (lf 119307817394327) (lf 119307817394327)) (lf 1466531) (lf 14967070931) (lf 572024230805094494)) (node (lf 35736342749213) (lf 69823216672815) (lf 15772475619) (lf 3309863))) (node (node (node (lf 1122313) (lf 100065759117336) (lf 1122313) (lf 1122313)) (lf 56628540137507) (lf 3837319124235667931144) (lf 139104127639725)) (node (node (lf 14026940553) (lf 1695924) (lf 14026940553) (lf 14026940553)) (lf 4228243495) (lf 15101206729) (lf 1859763)) (node (node (lf 10537361555) (lf 17046683727) (lf 10537361555) (lf 10537361555)) (lf 531454995955236886) (lf 69825498701915) (lf 17249067233)) (node (lf 87046200935750735069642768) (lf 17114325175) (lf 1062975421309026468) (lf 3326271))) (node (node (node (lf 92919001391241) (lf 100066027552796) (lf 92919001391241) (lf 92919001391241)) (lf 8486322024707362447494) (lf 745551) (lf 13503516619794991923246)) (node (node (lf 15944596496403) (lf 126456051843126) (lf 15944596496403) (lf 15944596496403)) (lf 35737416572945) (lf 1720516) (lf 16577781943)) (node (node (lf 3394471143134332141580) (lf 139654889193596) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 101717107974313) (lf 1843297) (lf 3350935)) (node (lf 123708011454617) (lf 106115691389089) (lf 9076843046387410583718) (lf 3342667)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (lf 55528088969221) (lf 1859779) (lf 15638241481)) (node (node (lf 647185) (lf 11274936360) (lf 647185) (lf 647185)) (lf 8560118009301034123400) (lf 7315628109) (lf 17248886993)) (node (node (lf 819742003801809030) (lf 15033172035) (lf 819742003801809030) (lf 819742003801809030)) (lf 7084346957107568115856) (lf 5973286937) (lf 68727664902236)) (node (lf 3468267126628559306774) (lf 137451705548954) (lf 1153045214564843680) (lf 3326231))) (node (node (node (lf 4630683653) (lf 1105999) (lf 4630683653) (lf 4630683653)) (lf 125906229502117) (lf 56630687899719) (lf 16846250155)) (node (node (lf 3288473613) (lf 1409110) (lf 3288473613) (lf 3288473613)) (lf 130303739076749) (lf 1827023) (lf 811091)) (node (node (lf 119309428007049) (lf 138551887888456) (lf 119309428007049) (lf 119309428007049)) (lf 12349513906) (lf 1126021967331868826) (lf 572022031244836926)) (node (lf 53330676293663) (lf 11732696719070564040734) (lf 1876069) (lf 3244337))) (node (node (node (lf 40134925950981) (lf 109961363914776) (lf 40134925950981) (lf 40134925950981)) (lf 10847144912193109418018) (lf 128107668906183) (lf 16980484301)) (node (node (lf 7674638256168252833928) (lf 15436513382) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702695) (lf 8265082710607389065360) (lf 1040503)) (node (node (lf 14698143899) (lf 15435874390) (lf 14698143899) (lf 14698143899)) (lf 135802505339063) (lf 69825364451415) (lf 17249050817)) (node (lf 123705863954589) (lf 140200551833759) (lf 57731273252903) (lf 3227973))) (node (node (node (lf 6198790635083801870468) (lf 109961632350236) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 26940786647049) (lf 12175328519692063703106) (lf 16040943791)) (node (node (lf 1237015) (lf 13087801408) (lf 1237015) (lf 1237015)) (lf 97318524526761) (lf 52232641372183) (lf 8389615723)) (node (lf 87971467575436) (lf 101717107875993) (lf 53332555735073) (lf 3178765)) (node (lf 8265006124671624741008) (lf 141300197695665) (lf 7047274597) (lf 3342673)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (lf 99517145063587) (lf 11953832472922519257092) (lf 1049465172316979368)) (node (node (lf 1216014783430770704) (lf 125355600674856) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 11745468587) (lf 14027432077) (lf 1153052362330144976)) (node (node (lf 13745439023113) (lf 15435874371) (lf 13745439023113) (lf 13745439023113)) (lf 1378131176212152338) (lf 123709622395033) (lf 140754468946156)) (node (lf 14966595743) (lf 173731159212093) (lf 6913040483) (lf 3277089))) (node (node (node (lf 11074117765) (lf 15301927012) (lf 11074117765) (lf 11074117765)) (lf 8412526037914533249156) (lf 927851487757353094) (lf 68726792429645)) (node (node (lf 3288604689) (lf 16912842876) (lf 3288604689) (lf 3288604689)) (lf 1062946280693907596) (lf 53331750395921) (lf 2056439)) (node (node (lf 972878684850667656) (lf 15033172047) (lf 972878684850667656) (lf 972878684850667656)) (lf 1499191) (lf 68725987057741) (lf 9445881521099734106302)) (node (lf 35736342732817) (lf 17114341567) (lf 468429893160960036) (lf 3178813))) (node (node (node (lf 40134926082057) (lf 123155503644696) (lf 40134926082057) (lf 40134926082057)) (lf 127005338443943) (lf 7969930299079227113608) (lf 139104127590573)) (node (node (lf 3422724115) (lf 12214362166) (lf 3422724115) (lf 3422724115)) (lf 12819226795) (lf 12470404365078690807826) (lf 8523800679)) (node (node (lf 33537319477275) (lf 126458870415456) (lf 33537319477275) (lf 33537319477275)) (lf 135802505322647) (lf 105785658223678075989245982) (lf 3162371)) (node (lf 88521223381137) (lf 35738356260897) (lf 4353927054535982596134) (lf 3260743))) (node (node (node (lf 1207006483456303108) (lf 123155772080156) (lf 1207006483456303108) (lf 1207006483456303108)) (lf 468400752277372936) (lf 1925325) (lf 140203773485287)) (node (node (lf 47830836387863) (lf 12885606464) (lf 47830836387863) (lf 47830836387863)) (lf 11879702697) (lf 4353854988144777674774) (lf 17114833147)) (node (lf 10537353356) (lf 106115288604825) (lf 436900846807679008) (lf 3162383)) (node (lf 2886000675) (lf 1153027620231119008) (lf 7047274537) (lf 3178845))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 286725) (lf 286725)) (lf 11476983971) (lf 565315) (lf 7047028777)) (node (node (lf 95118293049477) (lf 11544100904) (lf 95118293049477) (lf 95118293049477)) (lf 128105521160359) (lf 1053962173398220994) (lf 17248936169)) (node (node (lf 10256777031044749778962) (lf 139650862661696) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 106114751766673) (lf 53332287348761) (lf 17114816731)) (node (lf 6375612447) (lf 864792845361676440) (lf 123710025113761) (lf 3326223))) (node (node (node (lf 1089541) (lf 1409159) (lf 1089541) (lf 1089541)) (lf 99517413531813) (lf 13490495621) (lf 7449960491)) (node (node (lf 1302663) (lf 12215222326) (lf 1302663) (lf 1302663)) (lf 15772016811) (lf 1695823) (lf 1153051262549885104)) (node (node (lf 396334361072533512) (lf 17047249022) (lf 396334361072533512) (lf 396334361072533512)) (lf 1499315) (lf 8255168603) (lf 69827243663455)) (node (lf 14966841503) (lf 69823350956087) (lf 15504023779) (lf 3309861))) (node (node (node (lf 1237127) (lf 92369177608216) (lf 1237127) (lf 1237127)) (lf 30239724216359) (lf 44535120453641) (lf 15906726061)) (node (node (lf 14026940557) (lf 1597620) (lf 14026940557) (lf 14026940557)) (lf 4228259887) (lf 14027432137) (lf 2056403)) (node (node (lf 87421711769747) (lf 15436734566) (lf 87421711769747) (lf 87421711769747)) (lf 279253416822489110) (lf 12839492372788972978204) (lf 17249067261)) (node (lf 53330676293657) (lf 140200686117023) (lf 1062977070778040516) (lf 3162431))) (node (node (node (lf 92918464454789) (lf 92369446043676) (lf 92918464454789) (lf 92918464454789)) (lf 127005875364007) (lf 647245) (lf 69826438324327)) (node (node (lf 10403111059) (lf 12214517814) (lf 10403111059) (lf 10403111059)) (lf 8781505959783715651750) (lf 14497235140) (lf 7986667575)) (node (node (lf 2213753419977885646860) (lf 139653278580836) (lf 2213753419977885646860) (lf 2213753419977885646860)) (lf 9076653869361651826838) (lf 1008928926708908190) (lf 3260675)) (node (lf 123708011454621) (lf 35738289045536) (lf 9076870068535266394310) (lf 3244363)))) (node (node (node (node (lf 548899) (lf 3309933) (lf 548899) (lf 548899)) (lf 8338730055520019054755) (lf 1614019) (lf 15638257865)) (node (node (lf 918828891648401540) (lf 11274838056) (lf 918828891648401540) (lf 918828891648401540)) (lf 8560118009301034123428) (lf 7315529805) (lf 16040730801)) (node (node (lf 100615985504407) (lf 1695939) (lf 100615985504407) (lf 100615985504407)) (lf 12953460905) (lf 6510288969) (lf 2072701)) (node (lf 4228112407) (lf 104465551409306) (lf 1153045214564909264) (lf 3211543))) (node (node (node (lf 1409392645) (lf 1105987) (lf 1409392645) (lf 1409392645)) (lf 125906229469349) (lf 15369543813) (lf 15906726059)) (node (node (lf 1695919) (lf 13423181896) (lf 1695919) (lf 1695919)) (lf 95119232770189) (lf 909391) (lf 1007715)) (node (node (lf 119307280507017) (lf 123158724870216) (lf 119307280507017) (lf 119307280507017)) (lf 1466515) (lf 14967070875) (lf 572024230805094462)) (node (lf 53328528793629) (lf 69823216672799) (lf 15504007331) (lf 3326247))) (node (node (node (lf 13745036271621) (lf 105563317338136) (lf 13745036271621) (lf 13745036271621)) (lf 56628540203047) (lf 3837319128084159971336) (lf 16980484325)) (node (node (lf 11879587985) (lf 1474646) (lf 11879587985) (lf 11879587985)) (lf 7449468967) (lf 123709085524113) (lf 1728691)) (node (node (lf 120407060603027) (lf 17047347326) (lf 120407060603027) (lf 120407060603027)) (lf 531458844581478422) (lf 69825498701911) (lf 17249067201)) (node (lf 87046201075363972919820304) (lf 17114325167) (lf 1062977070777794724) (lf 3350935))) (node (node (node (lf 110511187435657) (lf 105563585773596) (lf 110511187435657) (lf 110511187435657)) (lf 8486322024707295297670) (lf 876623) (lf 13503584176538449985582)) (node (node (lf 15944596496389) (lf 138550679928886) (lf 15944596496389) (lf 15944596496389)) (lf 1369129474381430824) (lf 1769668) (lf 139654554501302)) (node (lf 3394471141484863324172) (lf 101717107974297) (lf 53332690051153) (lf 3178761)) (node (lf 123708011454609) (lf 141300197744825) (lf 9076870068535266164902) (lf 3178833)))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 1335429) (lf 1335429)) (lf 1315073083908046852) (lf 1613893) (lf 15638241449)) (node (node (lf 385055) (lf 13892911144) (lf 385055) (lf 385055)) (lf 8560118009301034107016) (lf 7315496973) (lf 17248886961)) (node (node (lf 819742003734659206) (lf 15033983072) (lf 819742003734659206) (lf 819742003734659206)) (lf 1466419) (lf 15101272265) (lf 68727664902204)) (node (lf 10805829787) (lf 137450900242586) (lf 9445746397715736690848) (lf 3195163))) (node (node (node (lf 4630814725) (lf 1695879) (lf 4630814725) (lf 4630814725)) (lf 125905692565637) (lf 12027664488512367419458) (lf 9224444023324234498218)) (node (node (lf 2214731785) (lf 15033794656) (lf 2214731785) (lf 2214731785)) (lf 792728653582860428) (lf 1958095) (lf 811059)) (node (node (lf 828750302635278472) (lf 139651399532616) (lf 828750302635278472) (lf 828750302635278472)) (lf 101167217918116) (lf 68725987057755) (lf 140204578824415)) (node (lf 18143888220177) (lf 12953575607) (lf 59930162274341) (lf 3309873))) (node (node (node (lf 22541666230281) (lf 10201194520) (lf 22541666230281) (lf 22541666230281)) (lf 100616656707747) (lf 119311039013061) (lf 16980484269)) (node (node (lf 1204243) (lf 16912908412) (lf 1204243) (lf 1204243)) (lf 12819243183) (lf 1728595) (lf 974951)) (node (node (lf 14698111123) (lf 16912449622) (lf 14698111123) (lf 14698111123)) (lf 101717107859607) (lf 69825364418591) (lf 141304224555201)) (node (lf 106113677910169) (lf 9371810785588483047582) (lf 61029808365639) (lf 3162439))) (node (node (node (lf 7379382255801213173892) (lf 10469629980) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 468400752277372964) (lf 1695949) (lf 17114718439)) (node (node (lf 30238247673875) (lf 109964048269376) (lf 30238247673875) (lf 30238247673875)) (lf 106114751783085) (lf 4353854988144777773126) (lf 8389615707)) (node (lf 87971467575436) (lf 106115288703145) (lf 436900847076180048) (lf 3195149)) (node (lf 2617548835) (lf 141300197695649) (lf 57731273498697) (lf 3227987)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (lf 125905424130211) (lf 11953940561512599404548) (lf 1925227)) (node (node (lf 1187975) (lf 126455112319016) (lf 1187975) (lf 1187975)) (lf 11611234467) (lf 15906480325) (lf 1153052362330144944)) (node (node (lf 18143619768329) (lf 15436636262) (lf 18143619768329) (lf 18143619768329)) (lf 12282405043) (lf 123159866572952) (lf 17181942010)) (node (lf 10671579287) (lf 173731159187484) (lf 7181475939) (lf 3178789))) (node (node (node (lf 13221601413) (lf 15436144742) (lf 13221601413) (lf 13221601413)) (lf 8412526040113556504708) (lf 1035941177349128326) (lf 1639370194860933196)) (node (node (lf 5436088337) (lf 17047060606) (lf 5436088337) (lf 5436088337)) (lf 1062946280693858444) (lf 53331750363153) (lf 2023651)) (node (node (lf 7969822190145161576584) (lf 15034081376) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638307680295) (lf 53332555702301) (lf 9445881521099733975230)) (node (lf 53328528777233) (lf 106115691372719) (lf 486444291670442020) (lf 3195197))) (node (node (node (lf 9740061028098951421956) (lf 125354526933016) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 127005875314855) (lf 8560226109437932765320) (lf 130307497500845)) (node (node (lf 5570207763) (lf 13087719478) (lf 5570207763) (lf 5570207763)) (lf 16040452267) (lf 1794259) (lf 8523800663)) (node (node (lf 33537319477269) (lf 138553498501216) (lf 33537319477269) (lf 33537319477269)) (lf 7010591510958326464662) (lf 140202833862875) (lf 3187075)) (node (lf 106113677893785) (lf 35738356162593) (lf 4353900032388126785574) (lf 3293511))) (node (node (node (lf 86321394720901) (lf 125354795368476) (lf 86321394720901) (lf 86321394720901)) (lf 468400752277356552) (lf 1794255) (lf 9372022478413690945710)) (node (node (lf 47832447000599) (lf 123158187999296) (lf 47832447000599) (lf 47832447000599)) (lf 12953460911) (lf 4353854987594686316566) (lf 16980599019)) (node (lf 10738704524) (lf 864792845495992488) (lf 436899747296051232) (lf 3211535)) (node (lf 3615787041520735256611) (lf 1153027620231053472) (lf 57731273269289) (lf 3195229))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 548869) (lf 548869)) (lf 12013854883) (lf 581699) (lf 15638257893)) (node (node (lf 112710479093893) (lf 12080971816) (lf 112710479093893) (lf 112710479093893)) (lf 97318121808009) (lf 1679437) (lf 16040927441)) (node (node (lf 10256777044239291965458) (lf 13423370312) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 12953460909) (lf 5973401673) (lf 2089211)) (node (lf 2080595991) (lf 12819194011) (lf 141302345441489) (lf 3195157))) (node (node (node (lf 1409359877) (lf 1474695) (lf 1409359877) (lf 1409359877)) (lf 95119098552453) (lf 125907571875973) (lf 4501501009324950700074)) (node (node (lf 1433735) (lf 12886310976) (lf 1433735) (lf 1433735)) (lf 15771984035) (lf 663631) (lf 1007735)) (node (node (lf 88520954929289) (lf 13422420040) (lf 88520954929289) (lf 88520954929289)) (lf 12282388643) (lf 6376087579) (lf 69827243663423)) (node (lf 1318945) (lf 69823350956079) (lf 15772459235) (lf 3326245))) (node (node (node (lf 1368199) (lf 11543969816) (lf 1368199) (lf 1368199)) (lf 56628003282983) (lf 44535120437257) (lf 139104127639781)) (node (node (lf 10805715081) (lf 13423247432) (lf 10805715081) (lf 10805715081)) (lf 7449485359) (lf 15101206733) (lf 2056371)) (node (node (lf 10671595675) (lf 16912449615) (lf 10671595675) (lf 10671595675)) (lf 531458844581576742) (lf 1826911) (lf 141304359002337)) (node (lf 53330676293649) (lf 12819292335) (lf 1062977070778040484) (lf 3244351))) (node (node (node (lf 92919001325701) (lf 11544002588) (lf 92919001325701) (lf 92919001325701)) (lf 6715398561535624495238) (lf 630851) (lf 69826438324271)) (node (node (lf 14161240211) (lf 123157516910646) (lf 14161240211) (lf 14161240211)) (lf 1450033) (lf 1769682) (lf 17114783975)) (node (node (lf 3394345040695296950284) (lf 138553901154406) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 9076653868811560468630) (lf 1144037465621381278) (lf 3285391)) (node (lf 106113677861009) (lf 35738154827808) (lf 9076870068535266394278) (lf 3260747)))) (node (node (node (node (lf 1161964990027153412) (lf 3211631) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 1351717) (lf 1630403) (lf 15638257833)) (node (node (lf 253969) (lf 13087604776) (lf 253969) (lf 253969)) (lf 8560081976655523119240) (lf 6241755205) (lf 17248919785)) (node (node (lf 100615985488019) (lf 704579) (lf 100615985488019) (lf 100615985488019)) (lf 11879653521) (lf 53332287234073) (lf 68727732019293)) (node (lf 6375596055) (lf 137451705614506) (lf 1013431976446263456) (lf 3227927))) (node (node (node (lf 2483134469) (lf 1597575) (lf 2483134469) (lf 2483134469)) (lf 125905424130181) (lf 8412634141899923931268) (lf 16040943787)) (node (node (lf 927837191354318982) (lf 1409103) (lf 927837191354318982) (lf 927837191354318982)) (lf 130303739125925) (lf 1712335) (lf 1007699)) (node (node (lf 119309428007063) (lf 125357748158536) (lf 119309428007063) (lf 119309428007063)) (lf 101716973740197) (lf 14698569883) (lf 572024230804963390)) (node (lf 35736342749209) (lf 11732417495893667069982) (lf 15772442787) (lf 3178801))) (node (node (node (lf 22541666164741) (lf 10201096216) (lf 22541666164741) (lf 22541666164741)) (lf 10846928735012546469922) (lf 3837319128084159954952) (lf 15906676941)) (node (node (lf 14027071633) (lf 15033860192) (lf 14027071633) (lf 14027071633)) (lf 7449600047) (lf 14027399313) (lf 1126035161941164210)) (node (node (lf 14698127515) (lf 15033172054) (lf 14698127515) (lf 14698127515)) (lf 105015777091751) (lf 53332690001951) (lf 141304358772929)) (node (lf 88521357631641) (lf 17114325151) (lf 1892455) (lf 3178821))) (node (node (node (lf 110512261177481) (lf 10469531676) (lf 110512261177481) (lf 110512261177481)) (lf 1384489) (lf 745539) (lf 16040943847)) (node (node (lf 1243006692703223812) (lf 139650191573046) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 1369121227842846736) (lf 52232641470535) (lf 2056315)) (node (lf 3394471143134332092428) (lf 106115288719529) (lf 53332690051105) (lf 3211529)) (node (lf 7084274890716363292816) (lf 141300197744817) (lf 9076870067985174806694) (lf 3211601)))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 1597573) (lf 1597573)) (lf 1315106069256880132) (lf 55530505183301) (lf 128108474212521)) (node (node (lf 647199) (lf 11274993704) (lf 647199) (lf 647199)) (lf 1400875) (lf 14027432133) (lf 15638077617)) (node (node (lf 1253401) (lf 15301640259) (lf 1253401) (lf 1253401)) (lf 3691405347) (lf 15101272217) (lf 68727664771132)) (node (lf 10805829783) (lf 68723839311901) (lf 1153045214162190496) (lf 3326235))) (node (node (node (lf 11074084997) (lf 1106006) (lf 11074084997) (lf 11074084997)) (lf 125906229436549) (lf 12027736546106405347394) (lf 1941613)) (node (node (lf 3288473609) (lf 15302230116) (lf 3288473609) (lf 3288473609)) (lf 1062946280693907620) (lf 1712209) (lf 679987)) (node (node (lf 972865490711134344) (lf 704591) (lf 972865490711134344) (lf 972865490711134344)) (lf 12148162724) (lf 53332555816989) (lf 140203773386943)) (node (lf 35736342732825) (lf 12953575599) (lf 486445941139456068) (lf 3326257))) (node (node (node (lf 40133852274697) (lf 13892780056) (lf 40133852274697) (lf 40133852274697)) (lf 127004935774371) (lf 128107668906181) (lf 15906480301)) (node (node (lf 1543675923) (lf 17047126142) (lf 1543675923) (lf 1543675923)) (lf 16040468655) (lf 6107619411) (lf 974935)) (node (node (lf 981871590655615122) (lf 17046683734) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015642841255) (lf 105784551419033653416149022) (lf 17248821441)) (node (lf 123705863954585) (lf 1581121) (lf 61029808136231) (lf 3211591))) (node (node (node (lf 7379454313395251101828) (lf 13892812828) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3837138962656239321096) (lf 1679555) (lf 16040911023)) (node (node (lf 47830433718291) (lf 12885549120) (lf 47830433718291) (lf 47830433718291)) (lf 11879702701) (lf 4353854988144777773078) (lf 8523833451)) (node (lf 10738704538) (lf 106115288703129) (lf 436900847076180000) (lf 3260685)) (node (lf 3422855203) (lf 869299194036617376) (lf 57731273498665) (lf 3277139)))) (node (node (node (node (lf 1597587) (lf 10201653272) (lf 1597587) (lf 1597587)) (lf 99517413499043) (lf 13758963909) (lf 7449976939)) (node (node (lf 1302673) (lf 138549740404776) (lf 1302673) (lf 1302673)) (lf 129204227498147) (lf 13758931085) (lf 1071986469257216176)) (node (node (lf 396334361072549908) (lf 16912449603) (lf 396334361072549908) (lf 396334361072549908)) (lf 1482931) (lf 1794139) (lf 16980590828)) (node (lf 12819095707) (lf 1564735) (lf 6778806307) (lf 3195173))) (node (node (node (lf 13221798021) (lf 16912539772) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 1646665) (lf 1639378441399517260)) (node (node (lf 5436219409) (lf 12215287862) (lf 5436219409) (lf 5436219409)) (lf 1433647) (lf 12396576851988690042896) (lf 2023635)) (node (node (lf 972878685320454280) (lf 15301640271) (lf 972878685320454280) (lf 972878685320454280)) (lf 34638307680279) (lf 68725987057693) (lf 9445881521099197104318)) (node (lf 53330676293661) (lf 106115691372703) (lf 486445941139210276) (lf 3244349))) (node (node (node (lf 9740205143287027277828) (lf 126454038577176) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 100617059360931) (lf 8560262138234951729288) (lf 139104127393965)) (node (node (lf 1812127763) (lf 109963377180726) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 1728659) (lf 8523800631)) (node (node (lf 51129505521685) (lf 139653010145376) (lf 51129505521685) (lf 51129505521685)) (lf 9076653869361651925158) (lf 123710025195679) (lf 3195139)) (node (lf 123705863938201) (lf 35738221944865) (lf 4353927054535982366758) (lf 3342663))) (node (node (node (lf 95117487743109) (lf 126454307012636) (lf 95117487743109) (lf 95117487743109)) (lf 92919941079177) (lf 1925327) (lf 16040960233)) (node (node (lf 47832446984211) (lf 125357211287616) (lf 47832446984211) (lf 47832446984211)) (lf 106114751766697) (lf 1777753) (lf 16980599003)) (node (lf 1302559) (lf 864792845495992472) (lf 123710025179345) (lf 3244303)) (node (lf 11208532131) (lf 9445602264933327044768) (lf 7047258185) (lf 3277149))))) (node (node (node (node (node (lf 286739) (lf 3342687) (lf 286739) (lf 286739)) (lf 15235080355) (lf 680003) (lf 128108608659657)) (node (node (lf 112711552966797) (lf 100066832859176) (lf 112711552966797) (lf 112711552966797)) (lf 128104984289445) (lf 5436448837) (lf 16040927409)) (node (node (lf 87421443301523) (lf 1695811) (lf 87421443301523) (lf 87421443301523)) (lf 11879686289) (lf 48934106505241) (lf 2056427)) (node (lf 4228112411) (lf 12013887643) (lf 123709622460577) (lf 3227925))) (node (node (node (lf 2483101701) (lf 12214919222) (lf 2483101701) (lf 2483101701)) (lf 125905692598437) (lf 15369609413) (lf 16040960235)) (node (node (lf 1433759) (lf 1409091) (lf 1433759) (lf 1433759)) (lf 1053937981860438178) (lf 647239) (lf 974947)) (node (node (lf 101715631349911) (lf 13893173320) (lf 101715631349911) (lf 101715631349911)) (lf 12282388627) (lf 4501428942933745877018) (lf 69826438225983)) (node (lf 18144022470681) (lf 69823350956063) (lf 15369789603) (lf 3227943))) (node (node (node (lf 1630343) (lf 12080840728) (lf 1630343) (lf 1630343)) (lf 56628540153895) (lf 3837319128084159971396) (lf 130307900350637)) (node (node (lf 11879456905) (lf 1474639) (lf 11879456905) (lf 11879456905)) (lf 4228243499) (lf 14027432081) (lf 1859795)) (node (node (lf 120407194837147) (lf 16913129596) (lf 120407194837147) (lf 120407194837147)) (lf 531458844581576726) (lf 53332690034775) (lf 141304359002305)) (node (lf 87045020344130017658339344) (lf 12819292319) (lf 1044961022799544484) (lf 3277119))) (node (node (node (lf 110511187370117) (lf 12080873500) (lf 110511187370117) (lf 110511187370117)) (lf 8486285992611741450374) (lf 876621) (lf 69826438291503)) (node (node (lf 945853788618670227) (lf 125356540198966) (lf 945853788618670227) (lf 945853788618670227)) (lf 35737416622121) (lf 14497235140) (lf 17114783927)) (node (node (lf 3394471143134332141588) (lf 139653412798566) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 106115288719541) (lf 1144036915530023070) (lf 3326211)) (node (lf 123705863905425) (lf 106115691389105) (lf 8781695141208057757862) (lf 3293515)))) (node (node (node (node (lf 1106053) (lf 3244399) (lf 1106053) (lf 1106053)) (lf 55528088969251) (lf 1728707) (lf 128108608430249)) (node (node (lf 385041) (lf 109962437656616) (lf 385041) (lf 385041)) (lf 8560118005452542083208) (lf 7315497029) (lf 17248919729)) (node (node (lf 711652314142883974) (lf 1597526) (lf 711652314142883974) (lf 711652314142883974)) (lf 12953460881) (lf 6510288921) (lf 68726792364093)) (node (lf 6375858207) (lf 137451705614490) (lf 1153045214564909216) (lf 3277079))) (node (node (node (lf 2483200005) (lf 13422878792) (lf 2483200005) (lf 2483200005)) (lf 99517413499013) (lf 1630279) (lf 15772442795)) (node (node (lf 1187857) (lf 1695916) (lf 1187857) (lf 1187857)) (lf 130303739125901) (lf 1695943) (lf 1007667)) (node (node (lf 119309428072601) (lf 126457259802696) (lf 119309428072601) (lf 119309428072601)) (lf 101167217918116) (lf 16846119067) (lf 572024230268092478)) (node (lf 53328528793625) (lf 11732696719620923834398) (lf 8634112179769926238370) (lf 3211569))) (node (node (node (lf 40133852209157) (lf 13087473688) (lf 40133852209157) (lf 40133852209157)) (lf 10847144907794660253730) (lf 119310502125765) (lf 15906676909)) (node (node (lf 14027202705) (lf 15302295652) (lf 14027202705) (lf 14027202705)) (lf 11879702699) (lf 15101206673) (lf 2023543)) (node (node (lf 10671579283) (lf 15301640278) (lf 10671579283) (lf 10671579283)) (lf 105015777091735) (lf 69825498701855) (lf 17249050849)) (node (lf 106113677910173) (lf 140200551833775) (lf 61029942616135) (lf 3195205))) (node (node (node (lf 110512261243017) (lf 13087506460) (lf 110512261243017) (lf 110512261243017)) (lf 22542605918217) (lf 876635) (lf 17114718443)) (node (node (lf 1243008891726479364) (lf 12885450816) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 1369129474381430800) (lf 47834326425623) (lf 8523849851)) (node (lf 88521223397517) (lf 106115288719513) (lf 53332689952801) (lf 3227913)) (node (lf 8264866511433774596240) (lf 106115288670369) (lf 1908841) (lf 3293521)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (lf 95119098552483) (lf 55530236715013) (lf 15638012073)) (node (node (lf 647215) (lf 123156577386536) (lf 647215) (lf 647215)) (lf 96218878664867) (lf 15906513101) (lf 17248690353)) (node (node (lf 18143619768341) (lf 15302418532) (lf 18143619768341) (lf 18143619768341)) (lf 3691405331) (lf 14564270233) (lf 68726725247036)) (node (lf 12819112095) (lf 173727132655644) (lf 1859683) (lf 3178785))) (node (node (node (lf 13221568645) (lf 15033491552) (lf 13221568645) (lf 13221568645)) (lf 8412490009117514285188) (lf 12027736550504854511682) (lf 68726792478821)) (node (node (lf 5435957257) (lf 15436447846) (lf 5435957257) (lf 5435957257)) (lf 8707655931444491223180) (lf 53331750395977) (lf 549504032302579762)) (node (node (lf 972878685320454294) (lf 1695830) (lf 972878685320454294) (lf 972878685320454294)) (lf 12349513892) (lf 68725718605853) (lf 9445881521099734106334)) (node (lf 53328528777241) (lf 12953575583) (lf 486445941139456036) (lf 3195187))) (node (node (node (lf 40134926016521) (lf 10201251864) (lf 40134926016521) (lf 40134926016521)) (lf 100617059377319) (lf 8560262142083443769540) (lf 139104127590605)) (node (node (lf 1812111379) (lf 105565330604086) (lf 1812111379) (lf 1812111379)) (lf 11745452199) (lf 5839151123) (lf 974903)) (node (node (lf 1286173) (lf 125359358771296) (lf 1286173) (lf 1286173)) (lf 105015642742935) (lf 105785658228184424664121374) (lf 1157564759124213952)) (node (lf 123708011454623) (lf 35738356260913) (lf 4353927054535982596166) (lf 3227975))) (node (node (node (lf 1207006482650996740) (lf 10469687324) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 468396903785332744) (lf 1794253) (lf 17114718383)) (node (node (lf 30238650343447) (lf 13893107776) (lf 30238650343447) (lf 30238650343447)) (lf 106114751783081) (lf 4353827965996922093590) (lf 8523833435)) (node (lf 87971467575436) (lf 101716973658265) (lf 436900847076114464) (lf 3326221)) (node (lf 6644080675) (lf 1153027620231119024) (lf 7047274569) (lf 3342675)))) (node (node (node (node (lf 1597603) (lf 10470088732) (lf 1597603) (lf 1597603)) (lf 125905692565667) (lf 125907840344261) (lf 7315742819)) (node (node (lf 1433745) (lf 139649252048936) (lf 1433745) (lf 1433745)) (lf 15772000427) (lf 15906480269) (lf 1153052362329948336)) (node (node (lf 396330512580509704) (lf 16913031292) (lf 396330512580509704) (lf 396330512580509704)) (lf 12148170915) (lf 6376104027) (lf 17181941996)) (node (lf 14966579355) (lf 35738356211759) (lf 7181492323) (lf 3227941))) (node (node (node (lf 882795696314450053) (lf 17046757502) (lf 882795696314450053) (lf 882795696314450053)) (lf 30239321546787) (lf 44535120453701) (lf 15906726117)) (node (node (lf 2951695242168969035784) (lf 12886376512) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 3288719403) (lf 12396644407632502292496) (lf 2023603)) (node (node (lf 1269787) (lf 15302516836) (lf 1269787) (lf 1269787)) (lf 30239992635415) (lf 68725718491165) (lf 9445881518900173848766)) (node (lf 35736342700049) (lf 140200686117047) (lf 128108474179749) (lf 3277117))) (node (node (node (lf 9740205152083120300036) (lf 138548666662936) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 127005338427555) (lf 8560262142083443769480) (lf 9298226494919463764140)) (node (node (lf 3422740499) (lf 12214460470) (lf 3422740499) (lf 3422740499)) (lf 16040452263) (lf 14698569875) (lf 7986798679)) (node (node (lf 51131384602653) (lf 126459138850916) (lf 51131384602653) (lf 51131384602653)) (lf 9076653869361651925142) (lf 140202833862815) (lf 3227907)) (node (lf 106113677893777) (lf 35738289143856) (lf 135805726957799) (lf 3162443))) (node (node (node (lf 95118293082253) (lf 138548935098396) (lf 95118293082253) (lf 95118293082253)) (lf 128104447402149) (lf 1794243) (lf 17248936173)) (node (node (lf 47832447049751) (lf 126456722931776) (lf 47832447049751) (lf 47832447049751)) (lf 97318390276241) (lf 53332287348809) (lf 2072827)) (node (lf 2214846487) (lf 833265998702641304) (lf 123710025179297) (lf 3260687)) (node (lf 11476967587) (lf 1153027619828400288) (lf 7047258153) (lf 3342685))))))
set_option maxRecDepth 524288 in
private def p2470949 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cb607d84f48eff1dfc04c4ae38e962b8a595c6e70e0a1d02594c0fb06912c9e35d85c884b30964171475d8eba0032592c06305112c8e12382769643102435b4b1f816e09ea4f6c0cb13d92c762d3820a96370c1c17a80ac96330a6c1c64b178e0e0e323f0c4710cd21f8440d880c962b11e41534b138086011441f86e706c9008e011875e96230c8c021804506b52c3e36386c30c652c361918b0b8e0e0a7c1c64b098dde1c42583c64f0b952c1638386270c562c1439c4afd95fa2b8a582c6bf07192c0e0aa838e96030ee439e4aff8aa615444e04afd8e0a0ee417d874b0fbe05141c5838f0d7e0ca4567873895f7168c30285c295f31d2c339869a95e72bcc04c4af78ae610fc2794af5847e07ea0e3c099038e2bce3bc88190f2d2bc632782270b952bbe33c873895db12c4256859295d7091c4a1479d90361e72303c6070b8529ae1d78a6b01311dfe408877e94ab13c42ed43918ce6295455f438b87221b141c54ae980fe05c2573c6550d3d2b961ce8ac5107e27c2571c3b907f52b8630586730d412b7e0d283fa95bb168c2e24a1786be0d740858a1695b719843954ad981e213d24d8c66113610eee1de83bb01592b5e25984b111c2224c4a1873d073a264a4d1c9a30c0617dc44d49a39346223a4f1c8210c0620ba184c30913c50f3e1e783d101591cfe03480d08e7b1cfc35c873c95ab18442e14ad38dde1c52568c5a3157d2b3e31682a6959b085c14d82b295970a6c1054ac9829205d2563c4d50a8e13ca562c6ef0e592b0e03f81d902f51d6640c875900191f4640b87d0958303ec08f476f902e1dba55fc6e50ce6178a55ec6e50b561b324f4c36d13d10bb63d682ec9577146c2754ab98a7a1c5255bc373066d1fa63f48470956b189c3504ab38d7a138a558c0fb02412abe25d844a93d70d841af82dd13d52ab618e83349557139c365833495530c6c19a4aa786661b2c2734aa58d7e0cba551c0f701e61d82550c0fb0dc60d1a54fc4310bb52a7618182f301592a362868a8c8ef71dec04c4a9b8b32175a54cc6c309d12a5e12d835c952b06f41f24a9384620cd2548c6050b892a3e11188ba8fc71f8c2384a8d836e2a2e02c8122951304941444a878c2e1a8a542c25306b91ff621385c88fcb1ff43b2c4710eca1f92541c23d0bb52a0612385da94ff0164288811e93271b844c94a7d8db629ee3778a2894f316dc355871294ef17d4123827294eb091c2fd827694e70c8c1d9838e94e30794184837907f929be1ba89a494db02641d88a6b8efe20443e34a69884e138a533c4db09d129962d184210c0e171a531c22d0856171a530c3b90e71297e33685a90bc5297608580ac94b70e8c1ef4a5985f202b252bc63f0b4a170a033c0670846117252ac6c10e711f7e18782fb01591d6e3ad87df08e1294e2cc85b694a310ec3078438949f0e3c2958740949b1bbc3894a1d8e3e1c6c32086511439292e05a80b307c5292630e86210b691cc622480b7088d1cbe39886a50e5d291e35486af0e59291635585b8948719dc17c86a0948327dc44c4a3f8d5e1c5251eca33015a28ee0a283c7071d28ce14c8a32947310842e14a378292272a51ac7e108e128ce1e2838c946308ac1994a2f844626924c2c3cb130928b614d8392945705342414a01864605141e38a0093e30ed44f84a298a961cb2513c19314270e3c1c98197142528961e4835e9447095c1e2835a9443145c09a4a1f8d8e139250ec6fd0905286e1e083c30159286614881fd0525285e12b80ac942b0c04113829294270b640564a1184360a3a507c5a30b85283610e8334941708741974a0987461caa503c22306020a4a3ecc8110fb1281626e832b01cd280e37c871a94030d7c4ffc6b9071d27f621085c693f7094c192836093f30efc373873893ef16642f885b893eb0084205840d08b927ce18d832e93e30edc05649e984ae27a41dd83638d7e0d8a4f7c253064a0d6a4f6c2d313d7065c05649e987760d6a4f3c2f704ae0a424f2c4ad095e117a4f1c2f7015908ee149829103fa08ea4f0c219065d277e1dc838e93bb136c27249db83fe08da3c9c81b0f25276617e822306e60a224ebc301061622924eac37706f222fa4e9c4c908bd27462e189cf8d8e138a4e6c4c90b29272e26e80e69393223c309892c938f0dd41bb8888938b0c2c35049c3833e05524e0c09908e21dec40d87e083430d741b081a1021d26fe20984e6937b1b1c27085c693770c8419849b9885617224dbc6ff0d9926d62a58574936706d41f249b18a8a1ca24d7c19d0a6126b612385d89357142449449a989ba13924d3c22b134b0c7419749a38bf224ba4d0c0490241267e04c805f0ef220643b5499d8dc2176435983488f071f743b4c0990ed21e0a4cdc53d0ae92666101826a932f0c141fd499583ae07ac0564993848e0d124c8c64f046217124bcc6e112f1263e0e183e0931b137c366498b8022006c11b4761801a02643ae881b0ef51d7e00687610ebd262600684710ebe205c3f1498786f20ffa4c2c3cd0159260e04c82ed0ef220643d64981844608c430c497f870a0ae24bec1e103a202b24bdc60d04b60a424bcc2470bb21acc1a249778dc603ec28184f692eb03fc2a683a112e713d435a834692e314d42a38574925724ac4b7c5010a1624a2495c94d0a0a24aa4b6c5010a1e215a4b5c42109c5) (q (ReplayFast.packedGroup 6 0x1642254beb894a12a42b94be9864222325dfc59d177d2f9e49e891513812f9637f871a97230d9c1ff8b9107f12f8e3d682ee97c31e6c10a4bdf837e1d8a5eec5a70b912f6e026821104f52f660d683e097af09ec0f9827897ab06dc08e4bd3810e12825e8c6e706360d9c1df835e979f251c00f8015003a22a25b1c6fd0df6215400a8b62979b19445b44bcb80a606cc0914b6f8ca62dba5e3c653178d2f262648590978f192c45a4bc583860f925e1c6d711792f061d583a90ef52efe10785b6865f0c6c1b3832e977b062c08e4bad80a62eb25b1c8550df61bf45b14bbb841a09ca5dcc273004e09e25dbc05904ed2ed62d085da97670c8419a4bb186360d9c1984baf866a0cdc18d8380975b06fc0914bab8e861d3c4ae4ba983862e925d3c40f08221b325d2c4a5095215e25d1c04d006609ea5d0c2ef04e52e7e3a789388cb3196438e4b9d85d206fc1f14b9b8302060c3964b9995e6072a5cbc4ab09521ca2590c40716412e4e4498b92972b08bc19b4b93802a007c00e880497230ef43ef4ad5847a2cba20fc41f15a9181e20f8606971f165c2db46458df6191438e4b8d847a03c41b24b6991ee2da25b0c01516c12e2e1d283a70ec52e2625e875b0fd52dae4648b6a970f0c6c13d820d06652e16470801f002a00744464b8385ba099a5c0c4130b712dfe25d84b716e928a636d8a2896fb1d8c3eb843496f71b8412385f50b32176a5bcc23d04ed2dde10086cc96eb15242a789c096e7014c0e0812296e3013413b4b6f915e19445b2c01516c92db6464871f0e36190432886fd16d7007c00e8015103d2da600f801d002a21ba3cac795100d2d9e04c88130cd12d9600e801f0ff52d8e00f801d109d2d8600f801d102d2d7e121823f15451e0e2538783086d2d7631a85b696b71b9433c85e282cf14f40de816696b3255c2ff889696af066c071811296ab01fc1594b538d861392200c4010f961d825a8c109020e04cc511806901590bce1d9836f16a60fd41798a9d02162d425a9c2fd06f20fd25a8c32306b60d7c35c86e9071a0a6c1334b4f85362c5c00f4b4d860a1d541fd4b0b86562c2c00e4b4b9276143c42a4b41968224ea5a4c9270a1624ea5a3c84f0a12206a5a2c96d129a142442c4b438e1214c25a0c501126d2cfe4308511126526ae59f89ab10a12cfe282851110ad2cf6287850b10a12cee2d286cc96730cac194847e966f2bf415c8b35893a13a257ec49b09d12b8e3848913071d29ee19183c914a31c141c64a358e0a277a513c2f30606248a4ffc6bf13fd26662a4854b0fd21d943be87670b3a1ada083c32b09ba041c0a780e6924727c405681450715247e19483929237044c09949178d9613a22f3c5e70d7617aa489c15308fd243e1ce83b914f6252a485c6cb0652242620584e8920b0a6414d87f5015908e615c82b30c86193c00f8015047123c63a58ae29187028c5134021906e0082454c83d1185213e40e884e911b209c454486f9052223240fc82510dd206e41a881a903320ec40c4817903e205a408c8391021202641f8808900b208440247fb90461fea3fbc82f0fed236e2578a50890720cc24147cb90621f2a206c047081910064158400905b01144cc443b895e10ea21cc4af08711fd641987f4886f129c21b4435894e10d2219c4a7086510de2028436886b101421a4433880a10ca241c82d0905007e00f8482802b0054241401d803a120a010c9130041230e48f8020909f213c01048a991b60082446c8f1004121be46180209037243c01048199236008240bc86f0041204648b80209013248c0104805911a00823fdc8a900411fde48280208feb242c01047cb9212008223fc47f00411036206802088031004010440f881e008223ac4750041102e20580208823104401047678f961d9a3e4c7cb0f911f063e587c08f6b1f2c3da47ab8f961eaa3d2c7cb0f491e563e587948f231f2c3c847778f961dda238c80508e1026640280988fdf20143f747db900a1f6a006c81100191e8640887a08eeb20443ba44d9902e13623d3c8170f4d1e7e40b879e8f1b205c3c64787902e1e1a3ebc8170fad0c6640d83188fe7206c51a475d90361d723f3c81b10111f4e40d87fa8f9f206c3e747bb90361eea3c2c81b0f091dce40d87728ef320643bc47c390321f0a3dbc8190fa513663f984d88f031fdc26c477d8fea1362238c7e708e10c663db831881331e0404c47798ef202623b1c77d013100363b1800c8ecf1d9c0064af789fe2bda571cae315f9285e1b88a16947b0c8c51e49758dc625d23f0c4ab0fc128762058a1c949f1c245274a278152289a571c30515c5019e28b806694a717c45294a51881a2942519c3231465288e1918a2296670c7c5064a158c2628524f3c36d13cd136620384d88cd712ac33544bd894a12f2334c4ab0cd1156625485588aab12a42aa45578952155a20dc403083510662018418897f129425f4b2b87922caa505c31f141501d6020807480e301040384073808201ca268c4ad09a1043e021810e8227010c0894111808604424ccc2d7133109a6022826884cf01141334265808a0992135c04504d510b6205842c8b5f10442d745678962159a2b1c4b10ac5159625885648877103421d4439881a10e233dc4b30cf52b3e16d8ace945720cc41683b3161a28aa598c3bf0e960ff2597c5990bb1) (ReplayFast.packedGroup 6 0x18e429c87169a5f1bbc6578a4d0e2a18e429989c09a5b01640904d2b86de0d7a579caf3039134a610e822f1151349e523899295970ca42d582171595320612386e100b2320412386e100b2264c1a58a7504f20c5410882e905ce2a8a5e7c6550c862f3a692c14d02f1348e14f86430cda18ca690c14d1685347e36385c293332c844cc4c8b80a6322a68cc0551a312d4600b8b50985f10146174153802e054a612c5ad1849347602280470bcd346e25784b30bcd2666254899895ef135457b4d198a1a2aba67bc40319ed2dfe2548b7e99eb1b6c67a4c73895231ca4b9c6e312e5313e3718c4e983f1b8c60f4aff89522bfa5a8c37116a12dd62548b7498ab1b7c62a4c2f895230ba64ec60519391d6620187588bd71b942f54c27880e309a5f9c94917e52d3e1948b4e93d7339c4f54b618c122d82682c36d1a090e46372839092170cac4854167872a059a0a9c70902a52c9617f8b2499a31d2c6684a918b462a42612c3291849181e2d18606883f193420f48c3813a230a68bc5150be52bee3258afa96b716a45ad4b65915e2d9265bc707196d236e02388da8877011c21d4d1582f605d4041814910112b8e4a5801515c5321e029804d190d344e11483329a2332a40894d0f818a01d2686c29f07252f5607d850317a9124e2498168990b091c6424ae39296007c00e88088be71af427242d98b3217cc2db415382a60cac00d801109022b8c16c839298ab315427b46bb8d761712685c25b0dd2311a684c3b306460d72592c225164930be2a58549185d311e3048c469a0f104c2234d0593ce095c17b8d05006a0a2a0d0cce7034110e602384389a0b027c03989e69a070c8c12b83c506b934062d582550bc933fe25d81c50af533f625d857899f705240bc4a9f8be6166454f4cf98976113267bc415082e262267ac54b14521ab42794cf38dde1ca2678c70507921ce2677c7390e6e068c2b14ced89ba33ac365833299d70864114840e99d305245024ce38856338a673c043008a0d82672c1b70a7a15ea149c2ff00c608941494a85864a2a12671ca630d8e13a2670c4dd09d12ffe5ff84f68337038c0cd4cdf8db20e94333872a99bb08b41494cdb843208a440449e1863e278266ccacf0e81335e37f887499ab1fac25e42d985b20a9a669c041008a0a42292c525028133461e086770e71333e36e8bc10ef6153c3964ccd864221ba665c4b309621cda664c1c31971066e0cd810e88a3179422885ec998f145c2754cc58ab61c0c39d4cc38b5219b42f64cc1864a09841b04cbf864a103265ec6ef15712d862d1822d043610342f44875863a0e3a1b1c87516c10d6e1b1835a997710c436d854b0bae1aac3944cb980b214340914cb78dfe1c245e74cb585b20b741054cb386ea0cc24e6c513139932c62118aaa995f1bc431b87128a6b14d42a4857497f7166c5fd4c7b8a6e31ea656c15b02c215ea57bc54715ed29763748a5c93f319bc4fc47598eb21f3420c4cab86e2042c09d4ca9827a065409c4ca78f4e1d8a652c6f90e861c6a4c8c6051321328e328871c993f077c64f4ca186160dcc1454c9f839e02b2504c6ef141132762d1864f044e171264dc02908352b463028ad0993319cc372873703461ce2059c0b7016615e264bcbff09e5051e0a38530992b10c42794c9386021a6a648c39f0742260a647c43109f1323607d812103022a82645c1c102411d86121823f0ec1321637080fb0a0e10c46424c89847e0d22643cc210ef517ae3398391157e17ac2d582dd04c932161a48c838d6a13da5fccbf9024132061d0839f04ee09e4108820f05d22a8c3bd8c7f98420d2263ec53318f71bcc38a4c79873a06941fa4c7787be0f9461c839f038a270263ac2e9038a0f92639c54d0a8e2702638cc5f0b6931be21084ea98db0e94635c3a7138131a620984e898cf1bc4389428f806e00f41474c65836e266a631c4b713813186218844a82031e340804c5f8d561c4262ec20d0669316e21885dc98b311dc2164c578dea1bdc4e04c558d62175a629c5a90d99314621184e6989f03ec2818aa10d6a13d216ac6a30d320b5433d4c4d885e13e2625c4310bad31260e183e29653091c5944a8188622a0250ec64b0e32287436085c298770ccc5538321063e30ea623c5a30bd1311636584e4988708ac55b4c4180b2113261fc4e90b821c7261ec51709cd30ee215840a98730e8461bc1b107c130d616e82df0e7130ce3ae87d50865296616b8a5896330ca458c4c31865605241c74a5984060a9a186c30d14b130be21987d70fc530b602680eb024530ae357872a94bb0dbc1dd835d06be098c52e4c2986360dac1b04c2789aa135c4c44c25854a082a611c325064e102a610c315062e1d7260fc0fb06952a062fd8a810d66264a540c6e115012b9e18384c715cd307621089cf0b8d306e123827898331bbc60bc3a30dba1cb260ac6db0a961ca2609c30507fd304616f8264981f0cc419b8321063e08c4606c2350ff5302e045817a9323168c4c84c0982fe06342ba4c0785960b141394c05842a09da601c2c50fc130062cd85b497ff1ac42ed4be18eb22f825fec66f0e021cda5fdc7e30b3a1d7a5fcc34104f12fde17383a507bd202e30586e90b5609842f244718c7611c44054bf58172048a5f9c92113812fc617481bf07c92fbe0d780f702411f963f2854097db))) (q (q (ReplayFast.packedGroup 6 0x252c37783a314b61cb43958a4d15a60f8430e82c50922147c34947f5920e128c1ca8c7b0156252c37783a314b61cac5268ad307c2187416284910d272e6c05c89c085c30c6c198822f043a1fd40a482e107260e2c361834f01cd0b861558178824f0c6c4578473066a28346ad89048157081425684b109661d2434f873d05ca0b82054c4b1096602ac4a58b2b155a008c47086d70156252c5808127112611ec23e847301520d8c29e8a3f0e0a2d0448240a9840a02ac4a5869301512d0625784b109661b1c35e8741073a264c1a28b8f128502a623989050d8602a4457490589d213942df803d08aa10b2093c3d508f611f4258847309660e54457870506c62cac18e8d5d141a0cc411783810fea13740a480e70726049c155817081530c74054821d045e1fd40a48cfb10670aac1c940a9906602a405082bb056a020c5d98904960322bc55bc22319691a4e2f782e50d262adc25884b30e0a2cac18e8ccb11c2250c19a856f848e2eea055c56900461c2c1ea8205095a12cc39087570d3e2d040554311848e0d0a055c5ef07aa02ac050856f127e184c3088605062226064c08aac8adf0b9423d847d08e622bc180889316020e541b1856f038a0f8c1ce8c79155915be23e847b08e60c741ca8363115e0b942b783e3073a0cd463cc2a9043a08bc6b6838a969f0c745a5c36b066115be37786d1120e128c1ec81c3158a28a439585490ada15bc58486390c6e2dd43f18cdf180e0b2c3eb876f086e08442d98279088e0172580c90709460f945fb81c5036234ba55bc893060222ba011c023112623dc45788c9121f088c55b402391ee081425684b3004635cc49d402391ee081425684b3004635ac4a340238ad235ec47086d711ee17bc580894b0dde008c487885516962d3c48384a306920d0c64583a90756333c6438c2104ee00bc08f490f921e24da5a4c3751a95243e47b8d751602252c280890f11912b2e27785da921f0dd4565402391ee35ec4708d75047a08fc12382431286181430588c90ad22d244938b011296238436b8907094611cc6be8c7910aa2fbc48786bd126e146c2a580fb191613d4271876309ae008c216490f90aa0c742b48b491602252c47086d7095e11ec23e8473096617b436085ab115e24dc2a5890f1af20e3c5568363029235da6bec05910aa31e61ba8c789af723dc5d888c89af3081463289470ea21c7a6bbc22f0fe935ae3a88d6a9ae71d546b54c79926e2b2e3778a29073a31e456583f498f3152c5148c790ae935ae6ba869e840b35cc457893f040a18d46b58d669ae31b5449b4d678bde16f420988c9196a13a410e8d5b845e13743fa4b8f847a17b2103c20d155908166b38d5b0c6a12bc23e8473096635cc49f85ff1ae235dc3a587550ea2252c49d89470cbe35e44a18d1b1af608143748b8f0bc5081668d86d104da12bc05584b304ca081c10285e30d720e3448789369af709b4055820d11920cbc59982649af335ac6bc4d77895a12cc6bb4d7994a624fa6bbc6a11aeb0c144574d719ace35cc49f826d0c6a12bc05584b1096635d44a58d7112862afc68d85ab165609926bacd73127e18d4464831d1aea31745294d75928618d423d8d671ae622bc3298bcf0dde24fc2ff88f70da21c4438988c9063a241c6ba83d70e5a1cac28f8c5d0b6e16f42cd848d180535d668d823d18ba09ca6b9c64f115d2c063a58b009ae335ac5294d6f89a613a26b6c1490fe935ae1068cb49ad308345294d67912622bc4648d65863a088c19a4a2f86d228ba6b1c39d14f93286309822b1941356e6ad88ae960312c42598b009ac30c5c07983489abf0c4c19a4d5d866a23226adc2ad1969332e3728cca996b2ab44644b4f81f624da565c47b08fa11cc0f481db127614f41b1434b9636195415c434386961aa41a1427585960b1413a4a2d8db6232a353c6b30d4e0d1212ac25515950b861ce83de85a70a6c169838b028a2c6400c8013145a0b845a74acd85720acc31a89ed841a16da170c6c316362cda169c2e102f600640098a2d05360b841948a0d13da2b3411c40c7833a27b416980ad018e04d409e834f16ad1ff610f865b0ff9247e48f83e296ab191c6ad491f8386211a170c29b0032004c5168329010e01fc00f89f1130a16b448f8707033a28f41e98cb505c20ac43194acd853600640098a2d0652085c5668b55010e007c2d6891f196a067405642398572195411c4d5b8cb6007a557c057155d35660ba81790182022a6a5c31d066128b60a68709167228b25f4cbe9066129461dc8a509a870ed41c54be9866e352c5f4497f904e23844bf81df13e2350a6abc6c519a135562158916963f02f458f4d4392fe238441381cf0fbe327c6a188a29a3f1c1466844978d42125c34d4abb89d22aec3088d1e9a870a641c5814d02de355415c497f914625fc413817b010e020c0ba890b1a8525fe4518305104e23844f8807f02ee25fc0a68d558caa190c5c24d43829a2e143838d429aa7245c19a4d518e9619bc39e4be9863e2fa26a7c72d059a1ca26a6c0530241352e11788a29a9302644094d47876a0a8c1c64d4587fe0fe41878a1a9a8730c41c682a51119247e383891e9a8318fc2e24d3f85320aca69ec7091a7705341c74b178c562c5a03dc1df00f605ea69cc121024634de06a81049a6b1dfc3c781049a67258c1d188e69a63) (ReplayFast.packedGroup 6 0x10a400a4d638086003c022883d1036358c1b24a9982f61bec37e8da515322eec24e842c9b2f1bfc19186e91b52365c6d34da98dfe04bc6d3c1750e3a05345b7c64116dd33063748cc09b4b1bf437d80151b4702140bd4da1836215d26cfcd4f0fc21ca26cbc1291b2d348626d8d20946f0c8c0848a369b3b366c51d80ac9b371ba413183c506c936660978d9783b2252a6cac6fb18a535e62d58d789b2700d401e845a8343006c0d04d9191021b6c43b4a2d945a23526bfc015003e35fa6c7c7010e06007a6c6c4130d3a362e25a84469b130dc412d835a9b0f10ac2734aef8e022bba6c2c7051861360e21582330b9136060f281d30159324e3068c929aff00744274d7d83b202b24bdc30d12f535ee3818bba9af309842f4498199ce0f3c4c04a1184a628426bbc39d0cc235d62a2873c9ae7018409e4d6d80d635b26b8c06b015935b60ec813c9ad718746014d678992162a6aec5ed11b617926adc60d1a8b19cc2f34d238cf216a42f64d1b802e003c40c4ce38cba0a9a59dc701167531e6272844f09d1311e12d86090b46311c6718c790d99333e246844699970f241918364994f329c1c74cbf84ae02b22e3cbbb0b8d32d60ba8179032a03040f84ca783360d9264fc709177531e61938cbe94071d1c5014081815a02040bd4c61802a007400f881a979b007400a801f00412f1e25e8572977710ac21384831767007400f840a9723007400f801510312e3e3a3871a96ab31a42dc4b51884e196c2e54a25864628920d0c26103412d063058abe96171c145854b2b803e1fda58dc64117992c2e19186cc8c4f189c2414b018c9222ea576c18b02412bae11e839d06b52b960cd838e95af07f41324ab78ce61792552c4db17252a761c88673069a179a52ec9770ab10d2e2bd851f0ab1008e011834a8613008c1844a3d80462d5211cc0230471031e01180c69463008c6a242d380460b4a513c023193d28760118a1c9437008c52e430d80460c3250bc023172100560118014803b008c00e4a1380462c2a4f8c02316a127b60118a9c93d7008c51349238046248a00fc023003d0bce01182f28777008c1dd43cf80460f3a4c2c023130927960118a1a91e3008c478499580462b924c0c023142d25f60118b1a9297008c4f547df80461f7a4a3c0231329250e0118a12927f008c51e493b804627c2056c023015924de011897c924f168c3278a38920f10a427548f7882613aa470c225051a00dc27540cf8192033c14848c98b521c1c69148af83c205ea449c60b0992115a42ac575091215e23fac6530e391e5e37f8bc70e390d8619183608e330dcc6a546938a36139232cc229066d15be361838c8aab146c273454186d228c2290c08302f112ce4f6833489630cd4274820d095f104c2de44ad801a128e3c480ee88fb1d841a4447b8dfe1962239c16102b615d2176c19b06b50b860ed83f4855b0ab45564251994e0942102c7450e3507ee11082350393137420740ab8b3a07ea050c20304c9023e07884f8804702ac04784b3095a081401186990d3a0284457893b10aa251c172847b08fa12c423984b3060a0c0447b875718922f141ce839511921c141b18b2b18f21d041c08aa4814322bc0558855040a12b425980230d3a12bc0508301039213f4288892713ca115c01b80708393081425684b300461a741808893011e251c34c874912961bbc3aa88f71ae202ac42a82e509460b840e48ad307ca2fdc5268bf1092206d45cd87690ffe20542b485410a2611bc290851f126e249c39484f3086219a2170c205095a12cc011869d06021a643aa88f70156023c4a3847b08fa11cc1ca88c906c60c74198838105c23572055c08f096612b410280230d321a7405587550a2a251c47b82e508f611f425684b108e607241ca836303ba16320e4c4ad09620f940d2858c82ff0c6c1b58332815722bc0118205095a12cc34e8699011e02ac47088c90602224c172831d012624fc62e85ff14ee09cc4a1823d1a35049e0848360815712c42598b2b1aea1d5a054c6f90e861c62011c023128e023e102808d8dfe1c72011c8c9004602a449d812711c205fc457808f015602320bfc4b109660e741d1894b0e921cf2055c6af0dda1bbc55b894b0e92332c56b408f804602a449d8d71024e23840558093127e1c3c1038d66811b008c054893b1ae2049c47087f5012624fc388808f0c720232049c2311559023e054893b004635c4093831d06620f5410284ad0966023c1f181a502fe2b144a587490e0a1a7c5768ccb0602024c1c0417f87aa2adc1c089370aa2252c3a4870515da332c049c5191301023e054893b1ae2081425684b305ca1a7c3a4894b0e5a154449b408d92760c741988d71040a241c25184ad0966023c049808d02fe0f8c172869f0e92252c396872b031a187460183430eb6091c176417f973605fc0d6894b068621543a4870506ee332c5758892811f24ec18e83311ae217bc10284ad09661a4c047894b0e921c1434f8ccb0602250c449856f1559023e1f1890709461cb4395861d0eb61d943cb88030aaa2c0404782cb183e0722580c3e3120e128c3f089c1149606fc42a83771836224a349c93b1ae217bc1028907094612b425982e50d3e1d244a5872d0e5618741628c0313821d9417480bd016a200c44985550c2e0ddc49389ab18c102ae48384a30156)) (q (ReplayFast.packedGroup 6 0x39a51bca93116d24ae2fc83a31255284611a82211009252e6dd83349257091c4c9831112f21a9c2ed8317148e12ac33384050a9e040c3c5878f18420d863bf82e9177104065a788d5020228dc1b0831b06e207246f0842483930194020833304320724272442582720ccc6898043043233ac20584e686c3233445f84251b5a04042f98a3706e204041b0892b0216252c0348dc8929724ac0858371027a07646e4492b86e204e409b8dcb00ca252c3658c2309cd109651b8371084a24ac47c85011ab924ae51b810111fe10ec47c83710a9614046ee88f310522844084810b1255109621288cb0a02152c51b837115b124ae0378617061a019c4954a1180de2842547c06f0842185422e4a1186e204e2212c4250d7a2a3a347c0410271109651b8101084a01bc347843b1196219c2a58501037a15e425a861708bd24ae50c89f48d1f28dc212806f06e20d840808d6d19523722212c425146e0dc446888c5119624ac2f884310a961a3a212ca3706e20d840808ddf18d610ec467806f06e21854508845f08ba10944fa8c23021204ec066894a98d7232c2a588d1125631aa6efca3706e20d840808ddf0646340c37f8a3b1ada02b21b0c043008a0d826f0c1090271377e51b83711ac6253c4af892d0a9614046eec5f708621a3e047868e9baf134c2794a37969e28dc4664dd1994622ca51bcb4f146e22fa6b1c6ff15312d2e0598278946f2d3c4428b4f146d2b0e0ab8953072a377251bca371b4e2b0a51bc867119628dc5a588d10dd2358a5a5c5011ba128de51b83231696233251bca3706460cc46eb88be9bb3108430884569baf28dc6ec83230662375a6eec953197a21da6ebcddd1bb6318c46588d3118e219c1ca8dd69bbb04042f98d629bb714044654dd9946e0c8c1988da6946f28dc1b588be99472d4c3fa4ac39b56234a51bc36b146e03c4465854b0a0213d42698a8f8202139251bc36b118e23040808a8f11a6232c6eb83951142219c1698ac3146e2d4c40f800f127d2a3e1b588850646232c2808ca3151e22826ebc6ef0a96140456985390a66337c6798c370cc627040e283e51bab02f42bc4aa58dfe13ac38e84e50c82126c5524dbf8a96368e27a8d7189a61392547c6ff14660dac2e681011196318c6b88dbf151d35c62a585cd073a0f1c6d18a2919ea1cbc6b886f50dee36f40d281349ba7108c6634dd18646328a547c6ff04070c8c101412b9142193c4674101825604041b888d506362a3c1994d97901a19aa669c4d701aa13da647c1f30bb52bae10b828905e20bfc05649f384ae0a22095c12b02022bac1b889f3044622ca575c8cd025704ac0808a0186e2371a095c12b1402152c47c4a018256365c47f84fd140203c447c8517191e23ca500c12b1b2e23fc080837109fa23e428b88f30bee10c4347c4f30d5a1ac43968aeb0bb508ee0328dcb02660734056412b9b2e13f428b812b01e2373c46888c5191e232a095c12b0202365c27e8dcf0d1e0dc46e58a2304760e741e380ad158a20f211dc3711b96280465f412b82020dc46cb8cd3025204ac28b84fd0476373c347cc6b11a108ee37f871b15321c740ba86530ca21904347868d029a005411d4cd38a2e334c6e7c54b1195334e6cb88d119a613f4635c8c1118e231443388cb086217dc0de8cbb0cc6199c67a8ac719fa21546354cd382020dc46e58cd29b9b10c42244909881e2422669ca230dfe1c6c500871d015a1a3c3468cd29b9701a40ec81329afb07346be4dc99a0602b265fcb11197e0d6a391c6ab0e4617626e3c31b06612e0e5c18c2882032d3c08042678c9e25f415d4101917e23341338d9709fa0ce408a88c711aa234444288d30bf2232c2a58a7d074e145c462843109e62abc27c84d702022e2a6e2c3d90ae9370e059827a98c71014203890d0a9613ca133c26711f6240c44484fd1b2e23fc2fc88ef11ea23e42a5851711e610c465d84f9158e13cc55786630cce134c35684e91452104c0c58c63088d2a66325871c84cf233446a826701e2365c27e8a989b8322ec68ac2d31a292a6646888cb0a9613e421885171189099e4668a9911a9080e101826695330c8c4428a991b2e13f428b89a31196152c6d183a7074a230446388d1118a219c65d843119fa06f43318ac70ed221543f44da38a9636bc5148cf50e5e1bd437b8dbd037a21f46ccc43110e12a6654c888309fa328a54cc5171b7e366454c87f499471bfc51b871d0ca6328c3208da3073a0e3c0a68b649b4736bc458854b145233d439786f50dee36f40d281751b46053400f4dbd894e0f8c42a8dbd05ce10c43f04da382ea05346d14dbf8d721fd26dec3e310aa15e41748b889ae301046b84ae9802e052457480ac9b471fec6d18b6484070d94101838c84cf0d941c682d704cd36ee110823510dd365e5a78d969b73008411788b29b6f206c11788b09abb23e42a58ad984b61ba46ae86ad15b20d826aec54b04b61ba45148729073a19841ae86c91ab9365e6cb88be99fb06ec67e47ff8dfe1fd4452446f8ffe20542a1846f0cd1365e6cb88cc9b6b256c6d9c8b31b631bfc3fa47db8fb61ea261bc3a7186d2df62538b7c9b5f101467a890c9b2f365c6d388d51b5b234c4338dab8a7a0e545694da78dfe36963fa88a09b2f365c37488d51ac7228451b832305a62b0c6b1893f0d861c1c38484e90816) (ReplayFast.packedGroup 6 0x378a6f6c6ef0e5537a610084109bcf26944dd8a1093a7185c4e94de5880a10242eb4b0389021c1c5814a118456284254bc6e9152d378e6f182298446086411487fa9bc7220c117821d100932d60df877a89bf052465a8cfb01ce021c36184df14b1374631087e09b7b28bc4224db78c9e1a8a6d9c0590c0609ea6d7c6370e2136a6245857a9b4f090c6434da186421fea6b6c31d07190e6e37a86f707361f043f44d3f85b619ea686c3691a952d8e5b1865d10892f1e3b48b750fe22f1a67ac2c90bb1336e330869c8caf195c38e4c03816604825f9c23d00920a323b6c75d0eda017a597c6f70a921cb232cc48d1bc504061748bf2818f031c4ae89030cb225a408088ed1292248446a8ca319b614e42998b2f12c630e46578c0299b7031c481865912d22354651810111da257459789631292248461c8caf0e2a1c5c3798639180731dc601889f18ea2fca651c3951a96220445d8aad05a608bc40484dd0292325e502812d09c930662118808981b1b0c38487071bdd2fce1738bf298070ddc4dd8cdb066d07ee21081fb14c92aae2108aab03f707ec2734b2f863a2a4c45d4b2180ae1d8232cc0c7084b36c445d40c7818e109446683771b7110960638b21084a0ddc32c4b21884a22fa58dc5fd149110960638171163604046fa41c9839226a42124b1b818e05c46d342dd85ba0e32312c6630c492a6e2f88a9a93b707cc12749d58a9e36824adc1c507c602f42bd494b93aa22fc32cc9e1137619644374837895612a439746bb844a0a32320c2270d7506361788d3e82e30ddc6a540c7820205c432088e511f623344a5895b022a24e44888897031a256437783a3116626444ab872b018e0e5463d871307be2b4c65784911805031e459883710f2031c272494b8c8205c46e8418d874617e452a818c8fff13fc2fd8431192d1906320810111ae23bc47a894b10d61ffc48086ef0a7a23e42a5850115a62c2453e8c151a9e15d42b983ab0c3a06ec0ac848b1382149e26a85268fff19043ff494b8c8220a40b88b1b120223e453e839d16a613ac45f831d09ca30c419a838d018e252c01e89da9637139436184db16361c72063c2d30d961b0c26d84dd1642103c4838083002a0a7c1c980c7056600f42754b2185a61b2c36184db09ba103c1c68907053e0052540c91d0dde2c8240ac38d15020e4a320c1710202190440a8c18954b06f4495c39507c120565528df1022a24ac59783a30a96140460b86af0dde36bc1a2894512ea090c6f38814965f22c4556821d135236da552c8bd063a0cd4451821d045e26a4446464182e2190455248158a02152c1d18c170d5e1ab437a86f7068a25d4279872f0af20b2c2ea84b98cd21f8440a84b90ed119065978171022a24ac6068d63063a190419a46518a9614042ba46418dfe13942758ca309b600f438e82370ca2190400f4c0d87462304465854b0a0233d2597c1011bd124ae1d18a5512552a060ce8154931b0cac4c64a5986560524686801c941b091c597405d84f22ee402e47f58442303233fc2cb068905c608084fd02e219fc48888e5112e23ec43c894d074629546ae87f50aa236cc4ad86ef072a29343958ad307be12446b547f591ca0e8c52a8973148e1cbc07f8345059635b233fc517087205c427e8101150223d447788d7111221ac47c88f30a9633f4506839d07560ea43b48099102a1ecc45f867f120214f45848cf3114a18740498aad05de19a447e820d14ed19fe18e88f911ae1bfc1c68a9911fa369447f871b0e3a1fd434686410cfe29642f34da5848e2a7a561c7ff120128362a58cfd12e628a4523872f141a03fc1a282cb0a76315a540c51702e213f40808a81158622444458887112a223c2a583a3037a305c357834512ea0f8c67e88550582315a561c10102e2145c54084fd1b4a36f46d48ac29b7b040427e851702e22a046d284fd037a37b42a583a3182e1ab437a86f71b5e13cc6de872e9b4b06f4471854b133637a44754a8189fa21a4431886d10ee21c41d1854b150233d26aec2e903720f8a506c72d1a4e291c39785730dea1bdc1a284b71ab905c60b888b3119a36e4097812d155a0b4c18e822f1bc905c60b888f91b4a240453e839d117e0c741988335025e04b40bd8ad9007221bc50688a49b4b1ffc0b8c1011b4a05c460cc887112a22742a58c1882e337d46fb81711b53152c1d184fd1b5e295467ac975145233d4523872f0dea1bdc6d4834482e322c418e8331025e04b418e8aad05a608bc0b8881a9bef238c4758a7d063a0e741988335025a2b6445182d3045e22326fac8bd1be3232c2a58c1911a536a61218d6d038a36f26d2cda91be236926f9c14502e937c619883371ac61b1418f8917007a1fd411b4da5820237a46f6854b182e1bb46d24def977613a26f6cdb1116137ae01d842c9bd31bfc3fa88a29b730cdc4dd8331063e36e26f3c1c51ad937960b880209bc712442de4de1829a05d2608c5e90bc607f46084ddf81762bca52ac2470bf2349c18886a714a9375618e83611b930cd42cb820d0b7126de6dd802086c30c744db418d8746091c4c98d27062225e418a8317031a199c081878b0f1e0d843ae4833817237520b8c14901ce05c436188329b7708bc19a4dad8cc208f42f34d6d982e1cbc37a8b6789562d9a6aec2430fc131ae35b87250bb12b660a48c310d86)))) (q (q (ReplayFast.packedGroup 6 0x1c542488e1f08e1385e69e8a129bdf24ec58b4db7853e27ac15c4d43944e0a646a145418636150255bc6e5156d2e9626d896a8cbf11dc240865e95d713d427980ff16f91f1e394872f0586315a3b7c25315d5101e3098db6811f1b9c39c86c5011e0d9206cc11d0242009407780db01b21ada1d8c1c30a1e15d40c78ba50efe1f1c40187630f0e1dbc3eb877b0af629742ac86d5076203ec08e8121080e009461080ef0692135c4bb8443086a091c02f4a5d8386143c1ca853d15a62f141618c7b0e2e1c54632857b174a122c35686f1031e02f44e0877f14da10144018a5c865f37bc1974de98dde0e540dc8c7b1c2e1c4a6e6c26d045115863828c31029215826bdc60d157d34463728b129677344409c468f80861a3a589c6730bd92c2e45a89f7116d020618d80810661051e11a81468caf144c2724203866a195c3228e61187d02061018080947713a459d8d7b0d9922be02c8dcc84070c6c39083c90e0a2ab46188b0b1c7e2c4c0a3c221081d02061b583690dce0c6c390814707921c14556838d071e30c451d8d3d16162c4c1018081033624246238039115d2dde01e8334961713a418d872107921c145568b0b18622c4c01e8de8828f0dac1b486e7063639a427484e50a36108c20e8147155a2ddc11b414786362ccc19a814702f60aac53d4e698dce0c6c36184dd09b62aa47348b331b762e9c0218045199539a6373831b07920e3451d81ff0ac63362508c5f91421363e40c85f110212dde6c78b769c1307f419a410f832a043a0a3c31b06620dac0a386928c5f028c6f8840a828f0c6c19a833106d62ec4274803d083a051c3818701090638220a3c03d0dce0c6c36681470c5e29ea0a3c189028e07c404d8e590296102a629c70118a5394e28a813c9bff079c6c080c69a931b5421885f70bb52bb618d836706b906060c08aec992312342da466b8956352433542299172228c6ff8115192222841ca8865155a08a40a48d851ca62812648c115168a22b445888b301f6070c6484bd987422f626ffc8b91bfe2282203c405080e13da6ffce691caa0e54382831d10ca0cd41148dff1ccd39a645688a3116203ec2848c91034a06d44328e67955a2b246f14c9182420f941f080b51921399628f84f49cc7193435144df8656137a730c4db0311397e3628740960f185c1138421160d38865dd8e209ab7096c6ad421b84360a2a72ec6bd09d115861e582a70725051e2b081469cb730843f64e5982f203040ba4e57866a33ae1118e5519d50c3618683011cab005c00780190ff5394e1e681109ca3317c2db4e4f80c6089401f4e4d8a52159a725c6e31905392622a86a29c8f1934308869899cf0c6c6738369104139161c1835e85630ac40a581789c87158c0cf819902ed0626241801d031134a669483369c7b067c29585629c6f19cc3a04bbd83022ef24e1c8c71c6d24de49a8e3c854b14ac4e142a183fe2b3a040c2a1054a007c49b808099ab352c66a83349c83006415080ac9c7f08d419a4e3d921a270271dc6390e2d38e66f18aac9c6f23044e04df79bee228271accaf116938ce5cb86ef128938c650685b88433086419a4e2f872a234a716c2d31145281e1bb8617140d37fe0a48dfe9c57005c007884e940f01bc50349b5868a0d1c12582491545140e28189b499ab088c1c0445d836a24aa064c54b189d01c642a8cd50af100d6210845d08ae0324038803518392f4e20e84c317a5080e36184dd040628ec0874e29807605ea713c055089535ae5268ad30922147c6b54e2586362a4a711c7790fd612fa710c64d0b85387e30e859f0bad320e07d8c829c3b2bfc3944d299a5222e2641cc831541386e26a84f49c330b5c0bd4e178c7231b270ac51f09aa13ca5e9c65517a5384e20b84489b5b03ec5f58dad068535062d28d4089370b5c216849b056d384621584ea83730ba40dc4e0f8b46181454885c31af2383601e840a9bbf1b0c38387091776138a590c051164130961918b0d1a7a35fa134c2a5184a18cc16f82689b3b18e42da4c818dd2096c1b24c2b828a05da104c62f041216ba5f5c6dd18562a820c4c015003e2e9a0c2c189030a291c1a34af387c20f7c05c8af28beb1b842fa49818dce26020d0c6e9034128763a88a1c978f2fac5e346018c02320225cc4ab0971295636d8a5487371bbc1cd47ff8dbe1ffa623c3231b392fee2528dde83930ddc0e44a0d88122fea391c6e9188d08ee007823a8d4b1a9439145f58bea28326d2c6e31b492bae00c8aea95b30cac56c498186e226020d0c325034128c63a58a309be30c9c6f84a3b864628ea705c51718a137ae36f8a9e9a270ddc6894b0b8dce2c2a493c605124d1ff62d387fc9b370c8c6cd4ccb8dce332a512c6e714492bbe3728aee9a471b946914d798dd235e25e7c653179d0b5e24e8dea81430b5c0504e09803a102a703c069051138166f789a49b7b36f442341b983720f92701cc21068d2b763048adc971b2e34090465b8cb6191c5b546298c5216ba65ac1ad19692cae00e801516553806172869a9bff07844a14dfd845e2ab26fdccfb010e296268dc31d10fa346c45b4af383062bca5efc1ad17bd37e607d88b09bef0b4c0bd81750106052440f4df580b209e268dc2d31a362ab41178819029233ec0ba808700fe250c3848a5994b21c1c00e4df1821a050c0734def9376) (q (ReplayFast.packedGroup 6 0xb140798315177209e44c4811b1b510ab6167837510ba072c4ac81ef0ea225943a5896715a60f544a082ad036e07040d78e6d0ef50ab61b088e9059e1b5c1ba885d0396256428781ef0ea225943a589670dde0dcc44d89190af615d424585490a9e22dc1568637155212e402980bd17f21caa158c6f30a661c42156c09312bd09d6167847903de0fac18e8e8505f60e320f7c2cf06ea21740e589590a1e0d8447486d706e6226c5f28965055a0b5413a887d036e14f4632857b0a8a12d418e8e8503de0ac44b386ef116e0a7c1c6839d07ce2b6c34f42b194a20ee4316873c83df256436b885d0a1e21f4632853d036e15ec41d8b9103de259c51a82b102a214b425b87df1c3224ba0f7c95910fa14f442e850f036e15ec25a8721116e0ed40f7427585aa072c4ac8be512ca0c7474282751722251c69e8967073a29f44a842758b820b54742831d055a0d8447482cf0dae0dd442e81cb12b2143c5f2896506e6226c41d8d47144e0fec1ce8b83077224ec4b380af158a1cac53e854f0cc21a6c34f85ef096a1334497861900b211342d2844b08261e0c2e4820d04e9170616a8e85063a0b3c1f38d3d071a2e4417dc29f116d0b560e5883b08ee170416a831d11e229441dc8a35144e05bc16d8e430e790b565f2896512ce170423c82ad06c223a416786d706ea21740e589590a1e20ec3158ac519e60e74330831d05aa1a5434f82fb060a0c3c3cc89228d2b12d434a8adf0af10b5623c82d50d3612641f78c2b0fbd18ae4b381cb12b2152c4a843b587ce0ed22e0c48506c223a416786d706ea21740e589590a1e2f944b28373113621f40db853d18ca0ac42bd43b58d3e0ed433d41ef860a0fec34f867b013e029c0f742b1836e30b44a0891912a203ec5ea854d17960484074876100b20d2472d84bc855b0ab432a88b6855b2f944b28635039625641ea894112320ab430d862b0b820ac429c85330eb61ee432f8967072e293232fc31d14a10ac631a82b08b8318d429e82b18e222c245c18b0512cd0ab65c88be512ca072c4ac82ad0a7a21f426d84e9063a0cd415885c10cbd0ac619a82b11d15251e18e814d13bd0ab631a8be512ca2c244b3831d14a20ab445b41cb86c223a4167837311360dd442e883b139a254407d81cb1c9a06940908059128e24ba3ccc2a703fe0cd20e5c56911360e7407d83d51282246441d8e4b15420d0c4b9831704860ee449d8967015e154c5be877f0ec2321c53f8799024203ac0e54e4d969a22da714c0b91731353607b811d177a060c4b94bcb8366353223ec0fb0dae2f2c7148a7f023e013472684f70d6a135c23e4e4d886a2df43ea824318fd38a607b81a70239273616783751c5221724a3c4c90a261d544e68b5309ca162c4a381d70d7a33447264e9185821e0a5c1c6ef17053a3e1db87de97070ee44b34aa992321d443a5896512ce36bc5ba4a7b85f60fda167c9bb14f50aa615482cf054d0d865d88360946f0ffc1fc83bd061128be04988b686c30d8418d8a3686c32aa447f84dd00220d844ac831b1706226c1b48a2f06652e0e68d84e50a2639244b2808d09d22bf421644af8c6a12ba554c31b17050d8647f856906c21c8436880c710ba2aa44b28a5d10fa2ab4746856909be22da5c1ce8b116d2aa66d888b686c30d844b34a7b9d1a0cda517c223116d0d8637388ff010221f4517889b15520d844b28e4914ba08d4110885d170620621b0caa90dce22dc1188e8909ba0d841048a7a94bb29745524a2f945e22da5c1c36b0636006c0848b8306bd3a3674488b69c0f0dc419282531c0e2602745c3351d1308bc10e88189d0f107c742c7090e0e2e42741c421198d3a0631f864d002939f65be84f889ff13fc25d85729cdf28f45ee4e49916e39bc0de8e4912b139be4af839518f632bc4a089191cde256429e87170c7206e41f283e10586297446889c110ba30e45a788e89cdf22dc724c95f0bfe234468d8395037231ec65785691282246441d8aad166608341178a79121218e426e87f309ca13a43f684fd0a26145420984bf125e310442e4e298a1225426bbc6d30bee10c46bb46a78ad222fc3538e6f1149386627284e908a639225adcc690b791a9e45f86a7114a13743658b331b7621ba3ffc1fd046d1a9e73e88bf0ad209b447a88ef11f21b54063808111ae139428b88f30872014447f87ff16b61a9c2748d4b06420c7c0978e2910dd2d6e3728b690e0216a433c8b5b1a4633bc050868d0c651ffe2748d4b093a04bc0bd46a78dca145c38184e91a961b3409785a31c31014630186d5048e10c43ff8d49158e17742a686b30b42167c3538349059a03f40284e7f8dca314a73ec50111f139ee2188e1480a32abc4e0877b096e1d74028844a9cf30ffc1fb81e51275367626b84d5184e33dc6ce4bb3805603543af410386920d140c581029603108c20e8bb2840b1bfc1028b009cef1b544654b018dfe1c7428984e50d9613ac37f841d1602276e4ee84e50d7a0622137c26f13b533c63398cf09ceb021c0bc8389028a008a6fac5fb1be939ce0cf838e9ce3091c18885f506920b346434d7781f6392c62a8d7709f139be18e8b331b76137c4374c9f8e0e327a736c7bb072d36be3788dae9cd713343504d6b8dde1b44562872b1ad60f7a734c4c90e9e27342c581991c9939862a584f885db0bb44ff4e1f8e26) (ReplayFast.packedGroup 6 0x1ac4269883118aa13a42098421107229242da8491184d115622a81f080bf0b242668205105620c43bc876b0b7e047409080250ec2017a2dfc831059216fa2e8c4cd0dae081435a8aa101f60d2416484d70d62134c00c800f002e00843168809087a13e432485d1048e092441087c50eda1004413811f024200bc0188818904f081401280270052047440cc5b90386209441c8c4310511db64158bbd030200943b647c58382300a3c1ca53006616d2324c1f1107611563398d1d08aa13a2316c43d099a03ec2a580c91cc213d41d483ab0d6a1ab41a48c150baa198441d8b7d1a3a322c307882088a3133407d80450d821ae43768705107e30542a58e610cc213d422886b5023618ae2ea834883e32d4c0f845bf838629aa0f8c83503e2133436b8205003218ac715800f002e0084415883101f616fc0e189750a06047409085750af600942a380b7104a18b41a18e0307c60b043bd462d899a0e741cf831d076220f44ee862d103116fe41485bf10491916415883114d60ebc0e087c5023a0484012875e8b7f00643158e2b099a03ec36b8205001e005c01085bf1b7e20fa2dfc0190c5638ac00780170b7e0082313c047008a348c08d84cd06620dcc4108311073a35422dfc4cd008e011400c800f143e13ac27284130d96134c35e8331066a25dc3138373046e31bc2df882f0bd210c408d449f899a1afc372833102360dcc123882083e3081400c862b1c56003c00b8021106a19145a9849f0be607c224fc019001e005c0108835099a03ec051882b1542313c0648315062e15b4404882502420094006878901de27740ab853d02c2055441e83e119ae0ee441441f193ba0e74007809b03e21e0c40c817b0e3a127c241864901152066051801702aa335c41247838032003c00b8021099a18ac71586d7040a20d407d80a30ac607c41ce883d0a7a1e0c40b886f09d60e8c40487410cde05ec24e848283e3133436b80190c5638ac10280a3106a03ec04d81f10146158c1ce88350032003c00b878300411e663a88be48f070064007801709ca134c27a854b10121a3e3a5873a8c8b133436b80fb023a15b46d1462b899a1b5c412868f06ea031c50f84eb09ca104c36586bd1046189e0238045066a0834549883913ee2c4c41d42058032003c00b87830032003c00b8b47040a20f400780170032010402184fd104a04d40ee88170d1e0dd44378395034a133405183e1073a0e8c18e88090e0a0e3c260c1550a5a1392102c205105e141441a42058f3213f42608839040a18ac2ff8820898313f40238041084225ac22c84db0982191424142058f3213f4102883b011a18d440c8413083a16d42cb84e5008e011435e84db0c4e17b240cc0471125081627e82050e42166404686350b6a104c73484e28f33006400780170f07008428088348c57011c02089d28b9717bc3258afb0b96284408d45c189b6120a266c827099a1704315883c8b83010c02285c1185220922e0c043008a332c41f801906460d9437788350da20e740238e2b0e5619842e0883b0bce17b441285ef0b2e1b1c2d18aad09d220e435dc20d170117060218045199620fc1918365073a1bbc00c8017001e0ecc43786d10e56198c66f872d0032005c0078323008601141b283b310de332c41f839d1056209472a8ce7155a38945ce820d10722bfc31c8a52899b209c19184cd06a20cc441244cd904e170426646958ea62f9232ec7551791170641a85c10a122c44374811b0d7a20941b488210bf2139428984e9105e104c457462d814a006438e838d1a7a2c5c67184828b83345c40e44cd904e2c443678043008a332c266881d06de031a266c6bd09ca04544138019001e005c01080a301361ae4191851b099a07c42e0862b9b62208a2e0c019002e003c437883d14ba205c4128e55071a2ab42b7c2ab02f51336413883500860114665883f0a96140435c8019001e005c266883d18ca205c53987fb17a628aa266c6b90ea21c6a031c0630d75046e08d88d088f71c1439c873b08f62b3c1c6838b06560a9223dc01b06520a941c743f18dfe0bcc5198d808253360409489e887cf145c54743b586c2077c513893b14f50d861fc8e8f07fd0bee1bc8e7885ab0db4185874b16621b9c5388d811aae2602167c06519b9086e129821a855b11dc692814d0072356208dc2ad12ca023437f811b06c20c7445b847b0cba19245c8833519aa276c533822f0a2e10b2156cd1b023623fc156889b145e3922156c26d023623fc1ca82ad12b21c2c1b0831d11d20b3c42e81b507c20e8c4b38cd504510b3e28a81c8855b0b3c45b856902360d8418e8cd506c223a436b811b11fe20ec0638377155a1c1444d8e8904623924083887d18620f2c6be8ae884eb184451c41ef8456172a0e5c3211395046e0f7875112ca1d2c4b38275059e0fcc1f581cb12b20c7408d8b090a7a21f4556817b1a7a00e40ba8b910292127440c84e903fe15ba08dc1ef0ea2259416783f30396256408d853d10fa2ab45648e8c823718d418e82cf06ea21740e589590a1e07bc3a5827507e20fac1b9889b023617bc2ff89a312be0ab41c6838f1a7e1a7425a84c30af62e440db814d10f90ab63608e8682370d8447482cf0dae0dd442e81cb12b2143c0f7875112ca1d2c4b386ef06e6226c4a08919055a0ea41218d4f0e560d0c1a285490c3a))) (q (q (ReplayFast.packedGroup 6 0x173458547c9956e046a3b6cd5b02351c8e52f811a8e1b36b408d46eb9902046a134c5cd04d11ba6707811a8dcb340408d46298b9a18a234aca9702351a26685811a83f707ec08d467b988e046a33ccc11023519d66cd811a8ce7330408d466d9b2a046a0d0c1a102351976649811a8caf25ec08d46459b12046a318caef023518b6691811a8c4f1c8c08d46199682046a307ca9d023518366bc811a8c17249c08d46099192046a12ac2550235181e661811a8c0b2d8408d45ed9322046a2f5cc9d023517a62f5811a87230e4408d45e7941e046a2f2ca910235178e64c811a8bc32b4408d45df9436046a2e8c6070235172e57c811a8b83202c08d425984b2046a2dfcae1023516be55e811a8b572afc08d45a994ca046a12fc25f0235098e131811a84c3098408d45a38cea046a2b7c6790235148e336811a89db16ac08d425b84b6046a266c6e502351306306811a893f182408d44838c1e046a23ec5cd0c311156374811a88a3182c08d443b8b9a20b2135c5cd04d510062f6811a87a7179c08d43af8bca046a153c5e902350a962f1811a840b19cc08d40a58bbe046a051c5e10235026e2e685ae811716a408d40478b46046a022c5cd0875010e2e6867a8083181408d40198b9a1baa00bc30b0c261a8a006c00d1049003e1fd83f905fa0dfa006c0a50146026c40e80170032003c0068515099a022c0208043026a07743fd809310722ab41068205063a0f5419c8047008a13ac50f8b5308260e3c4fb83d31a2220ea102c0a3002e130204dc08b099a0c7408a83d506721002045c00d1052022c34a883c81170034152882903c613342b4801900821154715883501f6026c0ba81570a8a0814418831d155a352c0458483041a0dcc32f838d1042114441f839d0aa62a845f58343180e13b40908e2904f50a96414809b106a133400c8041001a115471580fb0ad21b5c15286af0dde148c5508349031e0b242ab83af0f92201a152c00f002e006440b84cd001a010422a8e2b106a03ec04d8545040a011415387fb13b2024c4108839054a056c0908059105e1d542898d66854f20d426680190082003422a8e2b01f61b5c022882b1062003c00b8c7b0e2a14fc3fd89d91042024c41c8caf054a03a40758989062a3222152c4cd01f6081436b882b106211f408f8d4d1ce1057653f805902ba048204dc835099a0064020800d08aa38ac07d86d7040a13d435a834912e60e74269809b0e9a011c02282a509ca078c0bd8513054e13a424f883b05ae33146918bba854b0a9404d445583d20dd472942a7801a1d3441a84cd0dae010400c82a708aa394c1fc8e2b073a2a8222ac4cd00320dd41b98e2b16522082153c00d0e9a20d410284cd003207a47158d770cae20ba152c00f002e006440b800d0e9a20d426680a501460114020831d0e0a0ee432f8a3516060a94153873b0e7a276437286611042046c5a682470bf207a42b7899d01ee38aa04dc83501360294051800d099a1b5c02280410032003c00b883f0dde2b1418e89950e520eac330845509060e34045881716060a9c4ec8821169a15be266800d040a1b5c00c81a503d238ac07d84f509f22f2c09086b500b20362045c0a50136006400781e3155a05ec1558b150115120e05180170d8614bc38381550906078c59a817a88ab029400c838b071e18c43848483054e1d542628655060a1a7a228c65d13c507c613980b504ed0036412800d02e2133436b84510032003c00b8021040a003406381f1106a145c4178047008a20ac418882113c6014441d831d066a08343fd8093107234442cb86c716a911465a4800d801a20d2200ccd5104502a602c8b2280bf01646d98a751d2209da006c019001e005c26686d7040a008471581f10a3618b4404843d01f6029402f897709ea15142a6800d024206940e081c3036e20a440b80a91042209406c8313066a189c32f856f054d036607d86d715420d24164824716f902a60e188290e322092006c019001e005c01084cd0dae081471580fb03e2146c02f84f50a9a25dc228862d101210f441580a915420d0c35786b3062a0c5c27688210b7e170422a8827080200340e08a4b016e1e242bd80d9105214f45c7883c8b8310d43ed824e8b7f13340238045049620ec3078d4489db133441588311b4d02a600c800f002e008426686d7040a38ac07d81f10a36017c27a854508a218b4404839d015220ec3728e368153006400780170042133436b82051c5603ec0f8851b00be13d42a6854508a218b4404882b1062115427688391ce21664410882701520d244ce86af062a0c5c61082cd080200343228cb5016a02dc3c483e5023a15ec0b080d8815320842cc839d087a133441882c90676267c35b81c1016e15ec30b85bf082616d431a870d015220f22dfc0470082116c72e873b0d121d02276c0191c56133436b820501f607c428d800f002e0084316880900be115427a854508a2011c020842109da091c410861508b62aec274863f09861702276c421073a00640078017101213344ce86611cba1d0222ac5cd099a0ce40228019001e005c2f785f91b1e20842108af1104a32842e5822910dd017e26686d7040a00640078017004218b4404843d01f6134c35a84d715420d242e8854d09da017c0e0811d0242009405b857b08aa046c12485bf1b1e192621084e88b7f) (ReplayFast.packedGroup 6 0x1b7c64a46db8db63982197c367065d00361b6800c8987130c72345cd8e9617323abc09f12b1164e3098af08ad315a43ab451b8ad2146a268c56909a1158e2b485628acb15a42b240218b2600822c6c58d004116462c880208b1f163c010458b8b1600822cac5950041079e0f3802083d707ac01041d183a200820eac1d50041075e0eb802083d307a4010457f8afe00822c4c5890041146628c80208afb15f401045878b0e0082267c4cf0041160e2c180208b0b161401044cb89960082264c4c9004116062c080208abf157c010455d8aba00822adc55b0041131626280208e931d2401041dd83ba00820f0c1e100411d563aa80208a2b1454010474f8e9e00823a2c74500411d363a6802083c7078c01047538ea60082289c513004120f641e81e30e9624242e6870519a21afc0ef8e3d12c9255e0108513129b2d4c38d4939895212ac37686f90e522522488c01f003a00543e542fb8ea20c2c17d48fb9032214a472c69311bd2076113881c919b12a425389351ade13ca307c6030c1d22ce07d84f8912f13cc43cc6b10761216625484a70a0213ca40cc50f17511a5e18088ac8d270e8c41b460f8a222fb2259c50519290ec625384ab0bad0d4e0e1898f18ea0f9438a82c30de60ec2183c57b0aea02f463940c7896e14e42bd402193c626e45ac8957130a225c4598db50e162444063830712ba1d5c37786d106a621644668bb1166623944f68dfd155a12cc43c8021041a10f45a284dd16b618dc31c894d01f62f2c26f8c070fc22bfc26a8aea89bf1cac39483a915fd12ce1a989de88a716e42248597085e100434182a686a736d418380c70e161d5c50788cc860f26144598205099a0c1c4668aad1b722ccc196822f0042137427288190e0a041c096883b039638f44648741179a0e1459b4307818e1d2c34988cd11662ccc18386cb09ba26da183c8b3018e23345998db9130a1144266820513c6114c18382f510761a5c63c861907a61b043648265066a0f3c1a98d930e8200840cf81ca88a723344c28451040a278c4dc8b5912ae114c34e863518f218642cb86c90965114e272845309d1031e06388cd1166285c599830513c626e45ac89571bfa2ab4010820d09ba2d6c31a8e18818f23346da89b912ae26144f18897116624e448888fb1b72183c4ae86d1018e0e046fe8a1109be32bc6b58de910f1183e50b8985099a08144ec89e308a223346dc8c790c1e17a250bca1714361a4e46689e311662ccc5d7822f0d25286e50b8985116623346dc8b33169e2ab4472822f0dae008406384dd040a133438284e50e6e04b471e81ca942f277c50b81d31165285e1ba88cc93bf22cc4668dfd16661a4e01084dd0d2526e645989850bda23324c2c9b9130a23324dcc9b9119a22cc4fb841313be08741178ce1004126e610689de8f6302e43d88bdf05dd26164ab88b304620cd445982310c9e1b244dc8984888327dc53a844116f5284647d88b31b6a0e544668879063636ec26f48f791ee27da507c3751b7127b618e88b305a636ec4f68cfb004127d621782a690fb21f415949ed9166021c45982d3010601fc01088311c2d079618283750e96079217fc2ff05e202b24f5c91304ae2a244f449e59cb220e40ba49e3916635944664127864e049a26fc8b305a6137c01049df955a23324dec70b010208a213ac04704e911ee3a58d1f137a11ea4edc61113f9276636184db19dd267e308899e92170dcc19841e592160fdc0f2883e85a30b4456b45df83ca177a4e9c3710eda195c0378438939b1b1469549bd921220f24d1c041008e1f224cfc421183a26f42744995899a081439c4991808e1b324c2c31f064200824bfc2050e6d25f61c08d4a92f703ec36b83a319062fac1a1842f0cc208f42ea897789820f4a10cc31f043125d65ae808c92cf054c412496590620e3a16ac3bf05a90fb61bc83ed0612249e085835a915f1154684469586e21a5240ac0f5023d06561fc82d1032a032c05641d39826249c0e988ae8037006c14d82d3102915562a58569019203ec1d483ab09f213d43e28b7d09a610f42aa495f88aa0d9203dc91700f6250a006c00d146d0fc600683f08253003409443b5801a0ed21b0c00d06c10bee00682fa85ab003416a4959801a37fa4a8c00d1ce9251e0068db6828f00340a34943801a37ba4a0c00d1a8524fe0068b00927700346be492f801a3832493c00d1cf11ba600686e883f700340fd4923801a2aaa48cc00d19d919ee006867a84cf00341334913801a360232bc00d0cad008e006802286130034184490b801a28c2484c00d144d23fe0068c228bbf00342ef48f1801a30ea474c00d174d23460068a169193003448948b7801a2ce2457c00d13d9226e006890a881700342054411801a104223fc00d08fd224e00689f4881f0034207487d801a27aa23ac00d08e90bce00682f2877700341dd43cf801a0f3a42ec00d130920fe00689e4907b0034478483b801a25f23efc00d0fbd20e60068942906b003449f4831801a24ea056c00d015920be29e8716905b10cc5da482b88521282414ce2d10d1209e46b897f10d114962a78b9b0ae9037606e8524904b003448448238982115412d82a6811f35d404745cd8cee0f0439e42098b9a082208dccf1023520866bd811a903b2b7408d48199cfe046a405cd110235201e629811a8fb7)) (q (ReplayFast.packedGroup 6 0x10b2521c4dd0292237a51cc50912a928de6b288ba88c3185c2648460946b1d5c0564a31859619aa517c4ab1b2d1da61a1834907421da2515c5f71895289e26484589437078405646998b86125434c4a1790620e32508c55b11e1283e47885e30ac528360e783b707f527b630b8a4293c314142a589d8918716644488c7312b10aa61b9831d07ee0fe418488c303261c1c1c589a513c20aa24f2c3bb03d600321b4c37307ee0fe40eb83088517088c1b4825b09820c0414549e386022a1a4e0c39d076e20c439584cf0cc2260a4dfc93d08b926d612385f901f626724c4c6d11589260e41d869e92ff075c0f580ac8ff3150c29487f892eb132422f4949813e13424a2c2ef04f51be630b86f89287304c1fb81eb106111c62488470927b0e54657885892731c240a689e488e31874238493583fe24ba492c75503d6075c4f145c79a82171a488c31d128523ee18d84550d991f663ec880291eb07ac18783fa91e313344bf48df9ab22cd40bc48cd8832231e3e8844e83072b141ef83e10a3e060c174852e915b1f3c20c489793ee13323d8c9a9167501b603687b080a301b4028489180da3672128c06d04a121e60368e1e8dc301b437047c780da1f1a439c06d171121660368de890a701b44c4483780da388a40cc06d1c611fce03689b48fd301b463647e580da2c823f1c06d19691f2e0368af2873701b41cd477f80da260a3bdc06d1a691de60368c568edb01b450641c780da071a3b4c06d190d180603686008ecb01b4697476380da33da3b0c06d0ec11d6e0368c768dcb01b4613469780da29aa336c06d1731192e0368b8a8c3301b45e0452f80da2702238c06d08e114b603687e48a5301b43ad44e380da1d92255c06d0fe512a603687e8894f01b43b444a580da1dfa235c06d0ef50266036809888d301b43bc446380da2d7a227c06d0fc5107e0368762876301b4551433f80da29b217cc4c50b2908a621c868883df007400f8097802a209204ac6b3067e176a048c52d0a5e1b32036c46b08d2118c04b8095012221e403684a7094a0be449e81ef124a142c2fe8d07119907be0f782f9127a01b449a864b0846231c1d884ed0f9608a44298819083e23d2114c517135107be2358091012e0254231846900da138c463852905f224f40f785ef0bfe17f42f88891124a108c114844f1216139447d88f4889f108c35e84dd09b6103c49f85230dc907be294841305f224f40f7894500da12a425584a7094a0ec467984471292249430c844f126a139426988588c97192c66388528c9726fc4a4806d103223d40f789450952143c632883d10e50ec62f883b085f30be4294c8cd00da11ac2348463012e025404884e38a0224da17cc06d094e12942098421124a142c4df8949088e108449285f708721782114c321063e1f2a036c06d0c961d244a4406d845224f427185ef0bfe17f42f88891124a132403685230d2e1a82036c4c90a2619b429486a1061a0be42ae806d127e1182294c4c90a26168c036846113ba24fa036c5130cda01b405681990b29138e4788229127a07bc25484a7126a138c27e85150a2610e44298925112e25d444884f91c6603ec4a4876d11bd138e49a88f109c624e449244e38cda23c4114893d099226fc4a4855f076216fc41d88ac876316641d8441f8a1207bc25484a709f238cc07880fb12922f4446f42298cda107c1148924883f144c210861114ae138c48889cf083d138e29484e2845308a44488603087a23c44df8949126a10e428288370bc126fe0f78e3292eb129c252860e91e311ac2348463012e025404888798daa24da114c879045223c243cc43d09fa10e443c89348453184c463822b1a8209b40f7866d06d20dcc1bb88df11ea214c36b8e331292156c1148bbb0b2523c6463822b11e119b64f6892512ea26fc325894913ba24445fe866d099927b64ba89eb8992162a4dfc4c50b1524e628284a9094e129449c497583de12a425384a509fa1454289893510a6249421c86d510f224f42fe889709f238cc22580fb1292016446f876d1121225e2fe883690f3225c36a81ef0bc221e249cc4f3088e134c4df48e58a2607ea43cce331291192e0f78945095212ac377869289f71d4c5f241ef89f6231c235846908c6025c04a809110f217bc2fc85f70be222444928be70842192c0f7487990f224d4280883709f521e649a8b9f10f1225e2fb883690f313ec36f89390e3520de36f84a9094e225a37cc4c90d4519b649a85f70a0a1b7c254887912b113ee27d89490df21c6c27d8743129113ee27d831d118d13ee27d8335118d13ee27d89250cda08342fe86d1172e1aac4ba466d88d6024404b846308d202543368be68d271b44394466d918e17b445644fb918e13ec3cc88f5099a1154472894889f727ac49a879911ea23ec4f6885313ba13ec273893f063a19b227dc6d10952129c36584d309f61a4c41b80f111be0e741b5835e93db1b4425484a70a1227b24f5c949126a1b54507850113d5283e3cc88f511f612a425389ed9ae213ca4f5c74512ad23ee28b88fb0a25278e05687df0b461a824efc51903d21652370c6e11ce1137e36e84de936b1b844da49d98db237724dec26d13791b8e3718aea9373141c6bb44b38dbe12ca054c5fb015126de23b8e20830b1b740c2498586f227aa23dc3b908f5257628984e492b3) (ReplayFast.packedGroup 6 0x10d43ea87bb05ee12aa170c54b01f61f140e384f881b3140436b8901063a352c4858375113a217c07d87c509f20cf406c420981fe0564016805b07520eac1d1854b0a021b5c170853d12020c74198837506e6217c44e80fb04121f1473e42e181fe1b5c280802d00b60e8c2a58575036e0b84679890107332d2442f42e180b60eac280854b0dae03fc1d4816b08d21fac2ba81b70ae6318c0ac802d0746071c36d84f3158e0d0435884bd08ce122c25c8b09008a08242ed890110be0dd41f341c78a960cf41d483ab16fa1bdc2e785d50dc505666a581c7005a016c1d483ab0746140436b815912020dd41b9885f113a03ec0db8d2c82b314042a58c6302b233ca0e3cd4b0dae14042a5843d07a60dd428d82e1005a071c1cc885e838f1b5c280854b00b60cf463187250752071c299853909ca134c2598dd10d6d0f4e02d843d0746152c28086d710d61a9c6a589c71096146c1ccc0fb1b450b8602d83a3005a0e742a585010dae305467986ed0d5a240443f831d071e05143ef82e1165a217a170c37505c103fe01688d3118203fc46285010dde305402d83ab075205640e385390a660e8c2a583d30af212ec1cc43d3805a234c46080ff118a1bbc60a805b07560ea40ac8867034a37da1ccc6190a5e1eec17bc61d072e1c4a0e3c05b07520eac1d1854b0a021b5c584857502d615cc30e81c7096e03ec70d852e82b31bbc2a585010a7a266c65e8cfd161215cc0ac861d096e149c297416385ee244a07fc8c1005a234c21e80ff119e1bbc02d83a90756152c28086d7182a07dc29e85330a72219c1cc88c10752058c3f043998dae14042a5805b067a1bdc2f886e30682175427c41638cc20cf430d866308a2058c1a480fb108e374c663893f113624e217dc54b08d2129c29787eb0fba198c25e84350af21b6c07d81c683ef36bc584816b0c722f1a07fc5b1087a07dc01688d30dde016c2a585010dae011410480ff01f60cf427c862b1829082602d854b0a021b5c3fc41f78842140436b8cc70aaa211a016c05b074600b417d805b07461ea40fb8799129507de3cc884a8377271c4258373108505ae5398574805b00b42ff879682c708f41a08c4d07a5017602385c4805b2874280854b0dae318c3d482090e16016c1d483ab0746017453680b3068208fc27a84f90d5a135c26a8c15005a1f5440684350cd233f427f8cf908ce11bc0198766805b02cc3c987bb0fa61d740a08033005e00b41cc8cf9086a1f5c407866908ce05ac05d857502c6150a0b5c5730af206ec2a1405d8a960cf463183a907560e8c30c84690f5a01740b584f509e603f41a082ef177209e43ae844303ee15cc2bc86b7038e14ec3bc416b8132204c23487ad0fa61eec3c9841f0a961ab426b84d5182a0bbc0a0866908ce188c4a2857104f21d84019802f005a11341cc816a8ae3135c3c984d502821eec3c287cf0ee61f94013834901da1db42778c9b073201dc223816b82d615c40b1405d87560ea423487ad0ed60e8c5be86db06820bbc02e4a1d80b60ea41d583a3148e11a43d68ba100b60ea41d585010a961b5c5238c6304120d0427a84f909ae28745be4a478a9614045058dc2943b016c1d483ab074614043f2827b1416269e2348be2928b071c2a185748f53082402d83a907560e8c2a585010dae03ec631833d09ea13e43e283490d5a135c2178b7d08d208f460a87ad0cc20f4c2f787a900b21d8453f802f12891ea62a580fb0dae140427c842f00b60cf41a4823d041213d43568c150cc20f4c1d483ab0f8a026440987a90d62093c0f985ef0cd218742db804109822262104c05b0a96140436b820901f60cf427a84f906921ab42ea8c148413016c2a585010dae08243fcc2470bf21bdc371833d8d6a0cf427a46e38dc60d2237bc54b0d62174c27946e3959631aa2e9c6ab0ba6305217dc7991111082602d83a30e420ce400c839d0dc616c417d831d0412210c659888885f7211c17d888484131bfc18e8cd7071a082436680e51cad1b8e37188851086222444c83751bcd1b8e371884705f70bec45f46e39a960dcc4e3884a87cf17bc2fb85f101fe1b8c1f3889c8dc717c44d388fd12c20bec42d43e79112287444c40ff908e221446283e7119d032603785170279016e064854b0a021b5c631897314521cbc52380ff01fa1ab437b86f50cc20d14279823d059610bc2ea83d3097217bc2b987f908d2026437187790ed61ea4246844d0fca016c001824e8ff3152c36b850114521bdc631872f0dea25cc07f8a47068a0b2c35684f30baa12e42b98579047a198421783d30bde29f453880b30376113424687f894e702ec2b94a718a961404514872f0d5a1bd427984350fae203c3344a6d8a96282c5a54a6b8eaa07a41fe4a0b8a9620ca4a3ca0b128d299628a84e494b30ba460d49e586da0c2c4f2875507ed27963aa89e4928f26ec5ca881692832fa445e48af86da096c457407b917601ec440482d81f603dc20f83b10fae20b243ecc211c060d14079823f0eb91db63af876d041e0c5457a407b85a6250423c848114b2202414f808310fa251c497807a928334544a08193121205bc0a6829900462b8a52fc21116e129464dd8b95141620224fec4c903ba14642ca42598b46096230ac61513f9187e30f861d14550c1e38a86f1060d29263308a2a8023004427284e90a26))))) (q (q (q (ReplayFast.packedGroup 6 0x4446c28705063a04441c681ff019504460408d4b07d60f3442e8163070204441368ce91bc5058e1bb806b03b2262c0898a20827b17fc2fc81fb116904ee28a858e81c3038407d84d882531d3409441338eaa04a64bf83fc8117022c31940cf8c2e033a093c7c9040a1144092c4390801032e49784ea818318e429740a793ee104c513406994a222ea033c4131b1501963d584a8807f00fc28a8371018201a403280ad0216075409b406581820194037803f0a2a019c45080a71352207a053c0a705fe095c1928217052e082c24d89ce818300fc28a8371027232a408480c104fe0dc401f8515195204f40f380ad02522282033c03f00ce145470840678b62019c084810b02c6032a033c0670b620dc40b181250436207a067c06f0a3225d2033c03f06e21454143403f807e042408580670c26032e1b8830d024a0b3c40f4067807e042c1b880cf015a01a406580670cad032e14080cb11aa152c28086d5007e03c41b884f50d5a1cb4191839d024d033e14080cb11aa00fc085810906e2033c19183c5024f1a544f086171189033e1408371019e01bc0328439118a207c4f0860c819f095c1b8829105fe2282065c03f021604241b886e70196033c05683cf1302095c54286cb103e0a3c27440cf819600fc033825b019d019e4678281007e04240228067118a37ac11e80cf824e2282033c06906e2145c033845f103e094c06740cb919e00fc085810906e2236c099806f0a2e120c09d80cb1ae60306060881e82771b9c1b883cf13022a143658e0b103d032e28b806f0196033422c8413084627dc40f820d1c0d04ce14085010daa17bc39088cf007e042c0788371118a274c1868deb086208f462a84f90cc215142a68133015e01a429382890c3a35a2099c6e7079e397c4c04127821604241b88069164a1dbc40f40c18ede228201fc371024e27bc1ad825702760a0409386450dbe0dc44f7803f103e0c9c1af86e7043601a413e403f837a0a0409386450dbe0dc41ad823d00ca04cc09c84fd0a2e23142fb817d0dce0d7c3628197197e030401f8a9f119d00fe215822d007d065e37385f7050210c436f81990e8219842ee417d850225c432286df11820dc446a87570a9632ec65f885519fa199c331817d0a5d04ee1b88867050a08ec056881f09ba37c2093c371144a0a04093825b0dbe0d5412b819d0502049c12d86df04a6095c1b8881f00ca0f1c51a8132824f0f140cb83710276207c19381270d9e1b9c0cec9cb033a0b5209dc28106e227ec33986cf0dce23541e380ad00d21d5c09d851713c2231216ac0ad0eae27c20cbc37105aa0dc40328a2d0266065c3ab83c501590b561e78b2511410a1e03481e702750a166e5886685030dc46a588ca84370c9c511821b015a039c1e386bd06bd09f63ab81328437053c51180ac82530bc44f9412586e2094c10d830d02160f1c1ad400d801a04a4142837104fa04941ab427f844a2282094c12905aa00344578371050e09fc112828101e2042c1848291047a22c427988aa85ab00341b881fd14320c241de892684ff0c2c1438371052208f413f88af10361fdc27980f105010a1e457804504fe279c48983710a2e019c655889306122862094c61704fe0d64094828705aa2022143c00d042e0b5445d412986b209fc094800d050e206c10b88b0850f13fc28a81e9001a0a1c1b88a6b0eaa0eec2a1c4cf0b2913fe457837113c10d66094837106b2003416a822509fe22ea293c52717fd14ee21884f30a4f28c462a44ff915e0034112837113c222c21acc1e90a2a04f213fc109050104a6006828706e209fc35e828109ca0d6409483f484ff003413f8371024e13fc3fb8217115513fe006822511550a061b889e9122604ca13ec00d06e209f403483bb06b5058e30988ce801b0a040068163130913ce28284310bee0fb63698bfe86af01a4279428189fe0fb412b891306e20d5c09d8069050213ce1dd83f486af0fb412b891306e2042c1ab830907e90fb61b883ed051201a41dd84f289ff04a41b884ff06120fb40858281026513fe094837107ea0eec034828906ae04ca279c98507e913be247848b088d137e0f381d5015911be26e840e88cf132c05643e78e0a30c442e83cb079a076457443d3927237ea1b4c4cf10610d0628984c90b29068e23b84c50b22068c2b3403b807200ec6a942fb83c60bec6f987de85f71d540f18a0d07f620c426785911bc2159a0fbc1f710cd0b8628984ea83ef07dc18e833905c20f5466a886485c321940fb884110d60b8443f86ef0a1221b402d86d705f61c4c58483970f7e024c43d8341121e218a1a0c50901f61b5c2ff82070b6e1964358859b09c6154427a42fb81f621ac377886d0c6a1d544e0830506d20fec43181a50242014c02c809310e221ec26486390c6e1a7c33084de85c3016c104c74f17c907de433805b10ca14546fe8b331352205a0e3c519099237620acc3a31ad503fe2178dd718f1036628d84e480b703fc6a5854b00b60e8c1d5802d01fe056410480d907520e7428086d718c633cc17081c70db62b1c078834103760bdc1ba8841063a2ab456c83d310b607dc2ff853914da0bea1e9ce3f0442213a17bc6a710d5071e36b854b0a0233cc02d833d18c61bbc10480ff02b20e8c0e3816b0a7214cc17b84ef0d6e174c31084350fae113a17bc3490baa) (q (ReplayFast.packedGroup 6 0x2c6c31c80271185028645084390142049c41086c10d8e1b2450784e91a263162093c4cd1142029c2f482f105ba1b24362831f04ca049a178c4cd13160bc450786c10d86049c27481fd125d0bc623b84db12090b7619a88a08143228421c831d014211dc26d84e905ab2ddc21640a191420c7438288b505aa133405084e90d9a104c6e440a191420c742668205014e1b1c27088210b56049c348868d01422c3c5b284a1066a00e43ff42d5899a081445080a713522d4c2728a1f13ba1b2c41085ab024e0284507868d161e2d944838e090ff50ab645880a7114614543a48b5309ca287c36586bd0392220c6d285e3024e30d426f8543015909a621e843911620a3c45082691176178415685150e92139427589dd09a61af42138b6517fa0b3e2a284b2855b303c150c0a71146229c1bb8051110509a605388a300b6145470889a916a6139450f84eb13ba1fec3fa86cb084e2d942e381c90c7e09a40204291840a1d02147c50511610a263a484c108720e42143c9b911610a1605388a30a2a22c44dc884484cb30d41324025804a00bc13b4281958a151413fc3690b2109f636b85f91359094e3f3846a8477180c5db42378eaa0fe411b83f6832b06541fb423783ae1f7a053c0a71762228211ac75511a108b63a587330abe1f7c34f41ff8e961c044fc419d8c22108428b896b14ae273c26d89b716c9060e382811082370b3416283de814f22840ff80a71156060c422811b117222940ce88a104420e74450851104420e941d380590c061b4418d8339114e08b449e8aad041a09dc6d9823d05d20f5c1ed864b15a61d946578a8b024203c43c686590a5a03544af8e7b020908b64508221074a0e9c45a822d181a08aa116c0590a221b444538395036a297463d8ad3149a2fc41f28a8b024214fc23880e9106e1f1c3bd84f10c1d08ae4508865155a30c43fa422188ba219410dc03d155906760ce88ba842f0b0c02c82e90417060419f419d8306211445288a1010221940da86e7014e22ac288811b11720c6c68688830c06016422e8121073a03c45d78365041a2de208dc6ff033a046a100cceb0665046e45080a71156046c22a85f7116214142188b4f108a3434441805918d2112208dc8a10416228418d86cd014e22ac08a811b0402150461f8bae8403228418d821704020cd210bc6290e39046e18d811a84172d3c42241ff9a1a220a08dc991116a13a42fe84131ba9029e45080a71a1a0c6c6e3811b0436085c35e8351071a07fc10584e884371b0c37d86fd127e13a210bc8a1014e046c10b820106361b340cec4db0339085e45080a70236343437f819d14ce082e54c898b125d080e3338245074a337c352872e823722840c18d0d175d03fe2d38614814f228468688a51172060c42288a101fe21941ca80a681ff220c45288b903062114450831b114e020419a88bb041a1b44377803d055a0e741d283a702360f6410185690a1e22c460a854b0a06198442a85790a6612d407f820b0972186c22885c116ca364c2618236841717e43318a470fd1080e289819682371bbc4538bf1149a2b4c0cb85130eca14cc45884711829029e4588a5d0a26220c19c88a70a1226cc17382e908ba07ec45a89bf11760cfc37387490302046c0248271008a029a0fdc4c90a2623940228dd883072d3c450416395a624f45fb818282231d244ca403d807a088411a8a430ff5043e63489f6807b044445588b5021e13f46a5831d1162058c01e88bb0102228c0ea8da50862220c72583771089075638284cd100e16bc2b0892f09d100f645588b50bfa22c410684e9082600f416b81d513ee16e446f817b0a2a1acc0a2819b03c221140568aa10cea228a0b1c111087222c445a810f11560ab410686c709a61af436184dd1bc604f445d8163117206765b7871c82c717f427e86d514fa1bbc56285150e561544422866100b209dc11e84010b3227dc218866304821adc27b80df0ec504f626e8de319d61b0c3638439116222d4455831d0102228c6d2813c821f043c110823513521fea087c1111156352c18e820d116a139436386c309ba33ac6f18439021e22ec04088a3088204f640580a105ba2b5a087c8b1115622d42fe821b09d6104c16b81d502f607740f181e1021e19ec1c04111841a044409e8923156622d420987db112e082a09ec1111a96145c09e88bb0dce058c1158221046a0e043fd83b91b09058e4588517108a044409e88bb0dce228c07d84cd0d72083445a8a530c6a1c7445c831102c636146f1413d9162044435e820d027a13a420984210fb504466a58157114e085c27e85130a2e2114458811100b6152c0fd41118a260ab418e88bb0e0a06740be88b917ca080c0884217842e0834491821b91ee22d210bc0cb041722ec458813d9a96055c453813d09fa144c28b805b0a9621140fdc8a306ce22940e18a29131e21541cd413d855a08340fd88b509ca13ac26e8413125e24fc6f181ff027a1b442de85b90c6a1aac56d8b0e83ab2914514419789ca2d4c27584dd126a0e32065c31d0e0a032c5f288b9033a07ec0b1873905420e320b1c0811a960f341dc885d114a058c0cb8844833b02046a582ad063a144c28b817d108a0ee44528197937a0e02065c31d055a02046a580cb0a26145c0be83eb022208ac1c0417d8e0a0e3c1c6814503fe158c66c40cb83f6) (ReplayFast.packedGroup 6 0x22841eb8c31063a2ab41068de314ee13340ea80cb0279032605388a3049222e400c88a71c6a057c0be80c90a7214cc3ad40c9814e228c0af83e5034a04441d188bb0e0a030400c88b50e9203241a088b11156369473388a082fb029c45182491172057c1f280191c6a04441d188bb073e030445a88a70e2a1c5c379863909561d6c3f18749108a27f4137415f8492030405388a302220e8c45d815f05d2220c6e68845006e22ac28b803c82bf029c45182491172006471a8111074622ec382839f07420e7406088b50efe19ac2fa88a10192133418e8aad1a7a05f2088c0c104362282060c8b1014e228c06086c30e0e1c1445d805b02be257445540c9814e228c1ce83a3022222ea060c8651162067445580a71146006412488b9114e0e541ea80c10a7a14fc29b8513099203241d183a1073e22ec3a483410b1606940cc83e51c6a14bc45080af05d20c740f681c91105032605388a3049222e429e84c90a260e5436b83e1034a0d042c687490a8a2b1445d40c191620674455824911720e5405388a3003222d44538221050a0f7c1f0845d034a02e40d4884501820b9c44180c9114103061ca80c10efd0a1605388a3003222d412488b9114e0e541ce83a307420e7c45d80c10e92220c4ca8dcd008a033c4224221872a06f4280882f154a0f9431c8220833b092445c8395014e228c453828f033a14f40de8a95154a031c110c39f060d067612488b9003222d445082a111760c740ce839d04420a12150c24911720a84142c0371089067605388a30e9226546d282851372220c0e488448033092445c80a711460674165884505aa22ac00c886508ba0e741d188bb0e0a1d24115c2871329006616a88ab00321c1c0ab822a85bb144c63742d58842067417042cb84de067428a8c6e833b0b2c12488b9033a22ac00c80370e0e211452e886504572284115839d0435067605388a3049222c402d88bb08421b5c16a88a70c22067452b884516ca37340e180fb0c9a174444183110242091c1cf876885ab120416a801911550b5626d86488323144c5d2418581ee06142a781908597140445842bd883200c4014812281930ddc064419789920082060c1b90e2e32bc63d80c0807b228418e8aad007a0e740cb42ad814e228c28981359162016c41e88ba80d70ab40ed803709d622ac20e8423057a04d40358c0a857b029c5ab8174855b145c137c037115509a643280a711460c4c450890b066a220c106803d00b20cec13b41ad8a1617f436b805b16ea0ea42a4872b089e0b2c33387d71ac20d1421b83150ebe1d8c0278448834736bc3888639095105860af88b1014e228c01b884500b622ec3a589b9099a11ea0afc0a7114600dc4228019116a17f414788a102be22c407d826f024206940b080bb036602e422688650b6636cc7334161849222e400c88b502be00dc42288a10c6e0a3c05388a3116203ec1378121035a22943aa81a50c720584453826911060c7419a820d047636cc12182e505de0fec3d783b9034612ac28e8b64835b029c45188b101f622d42fe828f087a06b40da81bf10ca0c741508aad117614ec09e81d484df22c412488b9003222d40af86390c6e22840b080a7114600dc422828f00b20154441826912f6373445d4269814e228c36b88a7114a275c3aa8373123213941ff897f0afe161c15e85cd0d3e22ec33086ef1c39057e12488b9014e228c01b8845003222d414788a7055a0b5435986b10b32166c62f88b10dae17f407d8aa104d20d2427a818f02be0b242448659091a113402a826f0f4e107a16ac2ad1142092445c80a7114600dc42286d7003222d42fe828f114e16dc2da820d0826105445880fb04d2057c3788d6f1abe1ada134c6f309aa3994388415f81f61b5c255880104d21c440af852c84d303ec35786ad0dde09a2156c2491172029c4518037108a1b5c00c88b50bfa0a3c4538e35149a1c4c35786ab0d5a1bcc2da8415095622c440080fb04d32a8427a818f0aad05864508037108a092431a82691172029c45188b101f60a3c0b088bb0e0a26e447889950a8a0e744b94161814e228c45880fb0e42293458482a1114a0bec432815f82c2057c08e42a1814e228c1d1822084d322e405388a30e921d5445d88a507460884450424997ca22c41248ca51175092605388a300b61d3a0f3c4e915fa0b520a9c5a706521b3200cc019122e13a445084dd024d006605388a3006e211421e842b1776079c45d82490d7e1ae400c8041116210e4386805b073a0e8c452875502a60e3c1c688f50ff605447204019814e0062132c3811349092621584db116e327c36685a712cd07f618f8da083cf10ac05388a3006e21144ee81fd1162079c2668c8511060a143a688a50e8a37320f3c70309b6156c29888c90b4e079a0fec037087a146a0f3c89b1475049e0a38334814314544ee40379162029c4518037194a22ec01685150e9e253201bc269116a17f445c88b1051e029c45188a71142028445d805b0a2a139436581c91106369401b8375114a0e8c6b58395066a00f443240378a2a10f427286cb039213ac20986bd13521ec41998049006e0834497844d00ea07f425a81e708a61652050c8a104d222d42fe88b911620a3c21e80a711461b5c45382ad014216646f584311b4a0a8412582490bae220c48c84e9082616e42da84490e62))) (q (q (ReplayFast.packedGroup 6 0x1c5463a84910a5d00b665285f512c600b44a7402583f626d40fd831f0b62091c2fc826d0dae35844ce8de504fa17744bc85a1085e009427e8035135500962fc824702320b0c07b80b908661f543ee875d094e01340128bf481730b0c07b82470bf202a405c8117134e0f6c54540b981722a2c0128be0864b1f543ee875d094e00945b9431f83f6091c2fc85f5133a03ec4a741199bea2ee461941178232045c0128bf905860ec20fdc847048e17e413686d70bea216c2ee842f03f60c7c428843110ad0c7e28980358c2200d2189c4a70fe107ee0fd85f510b6213442b805110a2049e093832115260062093c42109d2245c09341fb92da17d442d81fb13550a7e14f801882fb293c0be874086130334425416386121d143a9886102c6212a184c71f16c61c6a141c4c908a22492094c43105a9023e21883bf087a16c42cc8a49092e023c23e828304ae04a2183c65500310bfe020864d0d3106560ca835e845f2b9c00c41c5845e0062066c019019a36c442f40cd819a0e5417f8018819b1bbc0b1884d157231f438a8a4d108218d400c81c5060e0f841ce83a310920b4c1918d3d184a37ec043847512a205ec41580cd10690c1e36883db0ada1cb20e2c5390da20f7c1f281c50ada1fa430e8cf282c7058c00c820910be0e5417fc841108e0b4c6fe831d07a620920b1c20910be0064377884d149a18d417e816310820bfc1ce83a31092309419182d3127237ec043884f02f6241c2c3882a85ff1b443e5872c85fb1bbc66f83a51ad5058e426820910be1bbc38a82fd109229340b18dbd1085058e00c820910be21340b188470126216a17ec537149a1bbc36883a302b2296c39583e108e2337c0d480b90efe058e31b86390da20e540b142f19aca006207fc4dd08de10e430280fe81cb039427442e18c9e006216ac6d315350b2e3298018855b260c00c42a1807e22f2147c6130c8108c61188018850f182c00c426f8992277a134c755124a1a8c2c8855d0fbd087e10f8018803f007c00a801d0819098623784e4844f089c00c424d86f207a43a683fc8493233c2fe88c4845714244654221961a006210dc6d10aa61cb20fecd4f02d611aa0eac6dd075618643b08c7e83931c1453041b1860a00620d7c83b0471061603b8777095105860b58d4f178d057617e801882b703c43e241398806231c20d40bb80aa112c05d8120826f10c44ac84f909aa03e429741358362071423540df81be13da092c2cd19e90326164824c814f074450d406b826e343c09c403d89da098422a85c1024900ee45e803780b6232a00cc0c90032229401e88ab00d621141478157014e228c45087191106180c02c8269026a00dc0f1817b007607f419a820d1b6622c407d8c8d024202e43364037807a22ac14780a71146006445288a101921c64441806b108a01645f780371bf2322a01bc8a1026a032400c8157006e39b4235413d97b61d8209ac019114a032438c888300d6211401e88ab014e228c1218207047503264328019114a228406487191105032600c88a511420c746598845007a22ac14780a7114603246fc8bca8193229c05388a3006e00f4455828f11420c7400c88a51966211402c80c91bf2047a064c05901d6056c19a8121041a118c11d403d8032229405388a30dae229c21e88b1019222e409a805b0a02228409e815d108a03ec38c8883191600f44328c6501d203ac2a6876106860d2434b86b30d6a308416684f70faa09f421a403d803200f4452413d914222c405388a3026a0064452815d108a2f54432803d855a00f209ac51300322294450831d19660a8442240c99162006445280a71146032402d8a03117503060d783ab030900de0608037039222ac4508019114a029c451831d1966211409e8ab9026a219209ec019114a029c45186ef11761d2c143813c82bb00645a488a4806f07244558019114a05840ea84cf114207244558019114a092445c8037108a086c45d8ad3106222ac01b884511620a3c05388a3003222943aa80fb05f60aa4432815d1105086e00c88a50eaa22ac05388a30e0220fc11541d5839222ac0ea801902c222920eac8a103aa006445287550b2207ac0eb897f0fbe19c4488869e83ab029c45181c904de21144558439116203ec4588545051e006445280a711461b5c4b984f9067a10c41a4823d02c20e74240862d0c0e159c35f86b91ce5044e26e81128393228400c88a50442075410d81c904420a8645884c9003222943aa83410b16075c4bf85450fbe0a844ee85668543029c45180fb0a12132400c88a50eaa1b5c4f685bf1106091c60f833d069107260e488b0850b17fc36b82470bea2dec6b084330faa21f43ae8c21059a083c1a481f110590726450822103aa006445281c9043732cc42241c99142029c451805b1176329445c822101f6072401e88650a7a086a110c0a71146144c458805b1176088465288b88443144c05388a31162016c45d8517108a03ec4508019114a072410d853d055a219210dc019114a1d2c05388a30dae1c5451f813d06920aa4123888283ab1b2c62881fc839300641dc88a4833f0a8c319419d8a5605f60cf856282bf25fc2c785950abe119a09ec019114a1d2c37683b91329044628d84ea81971ac444840c98ea6255a060c249117100660608019116a029c4518111073a0e8c45d87050192) (ReplayFast.packedGroup 6 0xecc0384235846a23b20c8c0e91029052e08088ed022a064459f893301f206940da888107f2227c02c814b09d21b1c26d84dd005a2024212ce8108d100b610f802c82970644499860308261124217842b032224cc4aa84310082011c22a82a50c1a1c8c2d1880908de18bc5dd80ad00fe052a080c101084a0fe444f44258672045413683811a962352080c11503222cfc499875507f2227c02c860312aa32140208047020226dc57184db09d2104c22684b505c209a21fcca3711a90a3e4908a37113e09e43b088ed06ce2e1a080c63f00820fe42918e0081f3109408080f911aa0a3c2878a37113e14e42bd848b090e119c4b185ff18e104061e9810112d10f4e165808c8203235451b889f08ce258c2ff86371802104c27940f981f2119c4b140f991aa28dc44f828f0a1e11dc212855701e217fc4aa80f90a9a03ec476831b02022ec44814101946e227c52e81011102312419d83d3073a2b64404455791aa24842278787146e227c08e8c8b02420164026893310e63394077833b01a6306427940f9946e227c490857909e6104c07c8c8b0242016443940f9946e227c07d80f501f223b418d8bb1066a240c106810117b62062212c42512d111de147850f084a25a429985750a8e2552142c5ff050a091c52f4467812623521fcc5e504ea08346d98932867f03d4074811c851f0a3c1048968851f23541478557176223b2147c8d5146e0454481828f067225f2147ca3911aa0a3c440839507ca255451b889f05ce0e545f8845d0daa0cfc51b889f0316063c10b84f51266134c4ae428f91aa155c476831b07f20cd425c84f3051e004423b84668aaf235451b889f12aa142407d812100b224cc2aac5130a83139462284b88a77131473145378616184c1b68d05026514c611282b48323144c2648611084237640c88a5715c6011432685d086c321cc2bc4173906207ac1b0414b829605ca23fc2e113a10f9e6578921187234c4080875a87630c1c5c942d3829a0f9c16983b108fd14ae0a38305053e0ada293c5fb1895036e06d877c8a430c1c0f7429d8b5a0a7431944ff8c263502207c40f0fed13de19d8b4908c621ba207c40f081630f2279c917097213a2276c1c5196113860e2821d08dd12e619d84b906691366343867d0569130e19081c5104912e60e2846e893724e4233436986d21712147c21d125d00661478018835f06bc00c44918cb600621f3c3e70031120e4a1801888f7251c00c447593c60062234cd830031119e6fd801885170a2c00c41d383a60062231cdfd0031006e00d801883cb079400c445f903a0062031c0630031095612a801887e30fc400c44538c120062221c5ed003110d632e8018801f003c00c4407880e006220fccd50031106e7278018831b063400c440d8b260062202cb0700310fe6712801887a736ec00c43cf940e00621d8c5210031099e133801887572d4400c439b8bd60062011c02300310b4e16980188723238400c4371979e00621b4ca3d003108e611c801886b72b3400c4359963200621abcb2500310d563fe801885270a4c00c4351942600621a5cb3700310cf6519801886772ccc00c4327942a006203ec07d00310abe157801885570aac00c4297852e006217ac2f500310a7614e8018863f191c00c40838106006214dc29b00310ade15b801885730ae400c4087810e006215ac2b500310aee15d8018860b190c00c421d843a0062119c23300310c06180801886070c0c00c42f383d20ace17980188533392c217870c8447088c00c407f80fe006213ec2e3044b0a6400c4215856600620fdc2250031071e115884680d30dd403440fd880a10242ed40b380a620cc5fc4071932e0062028c84101f621da012c001004a091c2fc86d7067201c462d80fd016601442fa839d119e24b447e8519099234cc3a4831d0e0a00641c6829909be1652059c093008a000401282470bf21b5c05940fd808a000401282470bf21b5c0fd80fd0167071c05941fb81fa17d44674071919601c4049c0930031051e41d801881fb17e4012800112f20e741ba8236816f137c17c40b39196316c46240718bea253a016ce6f0031000612385f90002140413e86b30dae009408a850b0bba10cc3ee87910206034c2fa802d09fa253c47c89290842232c1ba8aa7028e139a028c5f912f100b62fc8979048e17e436b85dd0002142c28084330fba0e841cf84a705d200042858501048e17e4139820d04fa17d42cb894f13b624a2000c2470bf21b5c4ce8de504fa17744bc818b0b4200b41cf800100a203f427880b305d20f6c234807081672ee413c875f0166107a000c5f912f200b413e85a10d66091c4ce818b0dae17742fa8025022a0e7c1d1824700020f6c09a827317721e7410a4001848e02dc2528099094e200c3c787a30fba07ec08184330002110c60240b794b202dc02b81fb0fb210ca0fdc34b0af100b62fc8979048e26740c581fb041a00b20fdc27303e2045e16189a6805b00b405ccaad117d00b601680190c9e0c1415a85f912f20e740128a6f0532244c1fd874b006e235201ac05b12a500b601685f5004a23f45a488ce805b17d401689610bf225e41ce827d0b3e16843558247133a062c36b8de506720e7c6998705119e0c7401a839507ae0e3c1c6887b003209cc5dc8299028a0854056879b015e11a201ac71318fa)) (q (ReplayFast.packedGroup 6 0x1bbc60a422d841224c20a6c14d00a1085e08a89aa840308944bf800e83ff26ec27286cb040107de2d08c8e83cb1a8c34f847d0b4507762ae89ae831b11543758e44816f145405b411b83d2261a042c83100e100561958329104a020c0bd893b031a046c169893b039a079418e8015010a08940d7411b83ca07740e685651a42046c00a418d810606320f8c2f7111106360fd818c83cb24ec15186c50d920794182863283cb19c449d4081913a210c0408aad1bc60cb428780690936014463281e38a962252061c4bb03590206421850f113a02044448367110e030c35f84cd112a03ec0f18051036e339429e8bd512e204840758335041a024c4458899148236bc24384451199078e040883d1111030e44e80811112210c28787050772030c0288c650a8a1a3a061c65f044a0a7c1dc8705063a34ec48480c31725020642183d514ba0e040408050839310c45ff41b3942201a20cbc1dd00a101a603488d482272eac5f240ff8d12127c12d804708aa189c53180fe811b097414b8b1c80f714fc2494069812601a418e8335041a28dc44f89630bfe12e4046406980f621845a788ed146e227c4b4896300d2240c19c831d083e328c04e8c7d07cd027628a854080eb01d404e811282fb078c028406980f601a4430415f8a2e1502098c3d506f2271c442411b8852245a068c755011f25fc038405180a2220408d8867011e0342028c86700a20342047c36708f501460e4805102621c84068886703ca11ec42083730002218a028c0d1077203440d988630616023c43486d7049a21040be854510ee014428484f902be3664144415f8e96144c26489ed02bd05f6068874b02fa21ec2e6873d12fe198410282d510ee36642898196836703440d8826d011e03443a583b9046e0fec0f4897f06fe089432f408f81a207fc0fb855b06c61314373808f19a20c1c116408f83ee21dc36a80d103fe156c1b181f1077e1d2c0be887b12fe0be41a084fd10e2023c0d941f78dce03441df87050d1d07c60d880d082e71d540b982368237046c43441c9976221a20d3cbdd05360ca464f8a1706060ad2087c20316e90346433817d10f603440d3820d09c2043a0d3caad10cd060e52686ef0e56262428f847082fb024c43341519c2a14b42448cce811b023425784e881a30344433413187a621fa096c2e10bc9034619d83d3039221fc23d886b02fa0344434836b1082114c2318817025a04c41b18709119221d2098caad041a0c6c25c8b9d088621ec2ff886d090a04c443a86ed0e0a21dc6c88881043626243958b5b0aa2301c31b852e82630c6c25c8afd155a083422a80e3029e0d9433a8147047a02b41a5823b098e0e2443888fb08a2028c34e412d88c6205c18d84b9078e0d3c0a3815081a3110c43d85ff04da11ec19c81a707020c742298463155a12e440b820d020e051c09886cd01a2165c2dc8413020204b40a8c1cb070a23241a5836282631c140a840d188c6205c0838147155a083418e8875071a1b3446482250556165c1b180ad0b72131c2098101026204bc068417d90d611ec1ce81f1034e0e8c440831d0e0a08140c1817d10e907c61ce844310f617fc43f886908aa0c6c1b5884103e20f5c19a84b9041a09cc6d9823d10e20d94228819b10ea1b0463c82a683e321a422a839d088621ec2ff886d195e2fc4556820d14f218e404c88810e0a0a440c18545178a070c63e850f042e0d8204cc6ef0da20bf456983a70fd2026428f88130cd21ca20e4c2f110c506ce3a48205132a18c439e870306c6157c18384c50559069e266815182362202031c15111920c3403180ac83170c0437c414b8eaa09ba08fc4bb047636cc16089a6823707dc43b40e5893a039208cc2b30646177a080c4e109cd030e043817a8003030c03d874b0002081426681c8816720cc4d34001836201ec3a583d50a1e000408080b301f10406330824704da10f402c8df508fa2fbc16289a70d42125c05784d08167143c36b85f9000206c403d874b0cc2091c1ea810113260d241ce818b059a0fec39e8697034a15140594101848e358407e86b3062a176c0808bef04f20b1419289a7086603ec6454101848e1acc2ed83150d6a358407e804d04e22f8408c80fb09ea0c440c786e081f317e412386d701fa301c13b81f104e60134177882d18fe1eba061c50f067209b403d811505c2030c1bf80f90e9606c408080010bf2091c330869f0d3612d43088ce50236016411d844d041a104c59381c882370ed443841018082172a07cc07b01860b8419c826d117e03e41068101040a268c02085e704ea0b4456b8427022f252434e41018dae00042fc824701fa02a4603827703e20134416876881f301ec06188bf05c2179400086d70a1e091c6b085f901fa01ec06185b1038603e44cf88c500b208ec6fa8a8b14b200bc5f083d7062a1fca07cc6d70bf2091c07e8c7d06a62f6463a811b08e2319c33540c3867209b408a844304620004330826504620b843a581b10d3e1a6c15d849901861844268407b820203e40e18903036e01ea080c8d501f204041fc889f0296240c3aa89630bfe069408a82fb11020d044998b3f00b2255408b8903034a08d208bc1910366069c481892101f6047c0758761051e045c1a142fb81f2052c17d8902829706940da8dc1110104060a589030eaa040447680f9034a) (ReplayFast.packedGroup 6 0x1d8c06580df0d6d052e369820911a637b43318661119e16642fc88c10992160445f875503621a7c31a8bbf14a616d4584814b0b2208442468847034a05f419f88528b03144c6ae8b9d0b1a065c42344a78aa6154457f84a70c7232440d1402194521b4c27e8505118a132410488d30e5a151401088bf0b1a06944958196804307a43aa80208adf01144428a29019d040e3ea87dd18421e4408141618a4a05822b3c3bf06d6124a0fbc3c7040a0f042ad8566820b159445440f7820a1d7c218824103ee09da02fc05901e603dc07d827700be384c3b04569913a322c1c3c0fb12a5064e18e8192835f06940da817a832715a42b9856f1c5e020c2be817b02f2064c0a68387035d15f604181fb060208541c381788ae70cac194881e8adf234c36586c50d7e15bc1ce8323117a0e8c2b9857d010605ec27285890afe12622bec8d30ade0c8c45e83a30ae60e7c5ec839d0d8a1afc0da83e50512124c24c866108ce081423c8025015a02bc3bf457391a615bc19188bd073e0e8c1158bd91182070c63e8bc50ae635544674573995e34c4255852f100220cc05a8ab10ab115c610284928adf1b2c22e83e1131e06946aa84e5122e148e28985228ad31c2c36283f9153200d21fcc3f917c9159e102840709250ff61df847707f91596041817a832b0dac1df81948aab08941c642ed84ae0bb4681442d80fe020c418835911520cac0a4896487b705ec1fa807f106100d601a83ab87a6234a1a9c52309d506361ea839d0746063445e403f873a0e8c45e8323007e2b943754303890e0c7a16cc26503cd057e27484e505ae057a0eec6c50d86079a0afc58902f5036619884e9025e148a029c31b073a0cd45a7820d019a085c0da8059185a08ec6d98303024208f417480e901e2257c32582410ebd00d61e980351262057c01a856505e2217c498889d0aaa143c0e180d9074a0e9c1d188eb0636254c2a5857910aa014c17481dc81b3070c287891d173a254c3688b2f0a960eac5144035887a00d416c826501b10b66178889d0aca00d442f896100b210f410b83d5063a107c5d7842d041a0e741d283a71b6608ec4a982e907b608f423581210fce03c44af850705b210541a9863c885b1594178889d006a217c5ce896100b20f541328463175e08346d9895305ce13a421e8217082610b42dc844d090a1aac10d8836806b02745a7803511d515964b085ff05e222722b1c3b5070a2caa2b0c37302e513d61b584f487870ee41fd41bb8376009442443c187860f04056455f8c2e13243aa89c489370a241b5849a8abb0dac1df84988ab70f1c36083b5070a007c15243ab8af2215437a887282a70fdc1fd891306fd03fe2288e6a8033358c11383ab1a822dac26d8709003203fc2d488bd0746232c21c805b0e1a29944234019844e0eac6a08b6b09b61c241ea840d05c200641808405085617140a988c51192165c2ad86610d3a1a6c24e85811685156e19688ca8aaf0824480453780fe0142293c51509d60d04291c2d702f514461e482208a1b01fc0bd45078862141c22444f58792124a1c9c29b003605341c944e78a0e2b02034c2a3079201a2266c3050559131e233849282ef144c2be869f02ee1a8a094c6610252081225cc30716d112be23380ac83db13241a086170b160664162830d156a24fa0bbc47d0409055e0ab81ec8113055c044415582ae0552028c17700a105e60bc805083a3074402841e183c201420e6c1cd00a1073e0e7805080ff01fc0284083810601420efc1df00a107660ec805083b7076c0284145828a01420a1c14300a105be0b7805082930524028449d8e4215a2021c721008501a63a0806889371cdc03444998e7601a2249c73900d111ee39e806888f3157c03444778e9a01a2238c56f00d10f2e1e58068879b0f3403443c3878601a21e0c3c100d10f461e8806887730ee403443bf877e01a2233c67700d1116e3378068840b0814034441b8e6a01a21e4c3c900d1101e3a5806887f31d0c03443e78e8e01a21e3c4cd00d10ed63818068870b1c04034436b8dce01a2148c50d052107f629281fc80bf180c02f43698b321e0a1b1c50513b10d861ca882e83931b7c0e4400d801a14da1a9c6d50c3d0cb636f8a2a864b1b7c29341a7843e069a18fc40311990bfe02382fe8627087c1b443118a02282a008c4dd0021025635480948607144454542fb8e122632045c7070115023610f808c80370ca400d42d38602101a03ec07d083504362d2810c80330b8400c42d18d7a15f427242cd80ae2962053c0a700a109766578c3904b90b162ad8068855714244a74015872a0054028425d9a6231f412e419586ce0c6c0ca8aec854f11e44db42a38e0a01a20c2c16702d200ac63d8caf1a6206120c1c6ef0da21c541d1818281170a7c045405398ba36cc13d805303b90a4602c8cb9024203543bd428f890e122c2de42898e9201a20c6c323031909d631f864d03dd046e1858755023509c618d8cb284df26ec40842698eaa23d2132c6cb097105ee0bd805084bb1d6c173852e83bb0c4c25e417582ea0142099c04508b5043618f846881cf1d542f3842b00ba011c2d1852312fe2eec26d8269099e1a2c056855d0b1e145421c813308aa23fc374810d0122039a099c67906fe1ae40ee8132822f0b4408b8ad6849b239c11bc05b129d021e0438050846b)))) (q (q (q (ReplayFast.packedGroup 6 0x133c0cc424b851217cc249418b85120d74186839500a60274460818b118a02dc1688599119635246578c7b065a092c517430d8a2a02740cb8c45061a0aaa0c5c515031505de1808519099205dc37c43a181ee12ba186c19701ee052c18680ad00fe132c39f4371858a12621aec09d03070bc445f409d85120274444835d1086064c4428183083d0d7604e820b8a2a079e2a08884813b0a2404e41578d7613a204ec157013a014c0f3820b06ba0c6c0c1435d92fa082a0c1c36b05460f242638265040a0d640c1420b84160d3608988d2841717fc1c1820b051239dc45e836b07920c8c263835d0cc22b54102420b872a06cc16881b918f632bc42388c10a5e0e7c22e409d813a082c199c20911a5082e04e820a85a314fc71d420b82ae079c14480530a2a082c45e836b08e2137c168420b872a32bc0dc835f0546082c17380b7004a19ac0d9c1a9074224aa05bc2a3078e06cc2298471016e2daa105c1b907ca0f7c0d4839d073e124c3358025078d0666156817786e20b142c541578512079c1058177018b144c26483410b1606641628157018a0ccc22d8205127e011422c4333899a08bc0f7417780a622fc105884b11f225f44798439066605dc094849b069a0ed41c284c503dd0d3624d847b076a0e141e8849482ef11e4162814702ee0c14290433391e6016428483330a8a162c2c784b5034a183c2788120866723cc1b5831b16a6139450f84d309c212cc199820508020d3424944958a420ab2105c09d117d079e277820b03ce211c0c9849503a20784257c14b0159079e144854105e6099419d8baf0a26161c0e881e10986079c25782ac82c7058c42f44b98326052c07b80ad00fe07840bd420b89de0a2445f854109720bcc132833b175e161c0e881e10986082a168c2890b2a163c267847905a211c405644b985120d04264851303a207842c580ad058a119c26684b9055913d62c381d103c2082e0f3820a89df065c1448526898f0a8c27a44978546093224ac17b02ea020c244c2a3049a052440f412b81ee052c095447185460f2c263444b86de0fd620381d287d7101c22880ff092e07da1f3c47706da07b60ae84828317062c03781ed08c10f8e1b78a6a83930dac19183c9028a0d74078823d03910e4e0ef81cf015a0a8c1ac822502960e2c195816f122e24bc10a432982ba0db41fa42af8a1a20c2155c51506a50a0e1fd84790fbd014e02988ce84ff01fc0ef817a849b0ca41c94249829a14dc0288831055e0e2a07cc3b90931014e07c896100a61e6447e423787ce2f9207cc0f910b6014c5a488fc81f3014c47e824906ce239c36b824d0dde03e41ce872d0a8a08dc1f483eb04fd093602988fd077203e211bc0f900a623f41dc805311fa09241b3824c81f3014c47e824906e622641b388e701f208dc00040f980a623f40d8824906ce239c1b988990eaa0fec0d282ab129e03ec0908059125a2ab4141820d01f200921afc661004a08121a7c31d02950bfe0be82f38a82148c27942db863a052c07b87df015a077c1fd42c9833a11ea137c08702f503be001800701dd057e2a082650a26057a124c9a5038a087413741cb83be02b20c1c6cd0926116c04d414586d60f241af405385e205141ea89151132014c47381cb072a0c74132841f030606e41518a6500f70e5463d81bd0a7a30e455287170e2a0e741cf86f110ea14bc09f807a83970cec0e584631021072e1ea826500a60c844dd841f0287052464b4053969e216c0a181c30a1e014c19d831b066a071441280d3066222640a2894f0292072c078834f02420474645804d01de1e1c1c782a30c9629f20a1c05306760c6c19a81c5104a09942a084f30022144c16b8afd092a057c0bc817b02860784105c0ad028e0792029cb4f10b6051452e83950672226448a894f0a1226cc17382e908ba1504289892d00b2014c10540f785460f3407b414b85460f2c2aa414592c200d41fc413988e2022a095c50d015903de0a2838e801b231410488d30dde1b4446085f708621a4c2a9855118aa0b542eb85dd1bda03ec467859f05920e7445e800d110a01643078507090e04e429780bd1745037e06f866112fe168c07b86a3119610c416a812a81ef25fc16d868102fa07ac01cc2b9056a00e404440df8d421a6c1fd858709ca0c1426d8b6a80cf11ec23c87df058a019c46284c90d3e0c141838b6a80cf11ec23c87df058a019c1c28b6b098a0c1c34f406788f6232c2828e770a8a124c2b383c70862037c0f485150b2a019c55940df917a22cc4234057918a17bc12485f7040a0f1c17f855b0925008602b88850042052c46986d3118215bc46285f7086229f46f6872d0cc2198c33380df119e166425387310826145427540df8c26103418082e11b19015e02b814b11a5015e02b88470042037c2fc86d31182086c52a8a7d1bda1cb433186670aa20b7446284310c1e0164283848715fe12ac22780bd01761e2c5d180f501ed015e01080df0b62230408a814b11a6295453e88bd05e622fc02b82dd1189015e36985f90e5a154c2a88ded0cce198c53e843110f20e5402b8bfb07c60ba457f84ef09122c2202bc44b088e015c57f84ef091a2c220a5ca290411037e06f80218042071a06fc8cf0b3228a42fc86d3118208244698ded0e5a198c33385450aa2129c0a588c5086237ac3988241082e) (ReplayFast.packedGroup 6 0x14bc23588ad1801003e06b800f005502ae0b7838a801f101c05581cf03be02b423384c70362045400740d78056035c1fa88468137101c0d8809a81af035c42340ed864603b206bc0d700560dbc45e812b87720a8c136840703620d7c0a984930d7e052a06bc02b01ae04ac421815d080e0ee41fb412b87ea00aa06bc02b0262211a007c3b9080e003a055c40703620f0a028c02b00ce014c09580d7025e050402889bb1a51014628785ff06ce23ac02881b7185a04140748265070e048415183b902ee0c74556805902aa0a5410685b90b6e123c3ac823f062a02aa082c50f070e0472028c5ff018a0fcc132833b020a0c8419a820d00a10506015812b01ae0e62097c12b01ae00ac38c889c8257035c46940ed84fe0e82007c393001d035e11b802a816308140d883ea8147073c0e5409b87ee0ffc0ef83c080fb166452985b5041a104c6a9402b87f200aa034c1d9039a02b2015c0a300d203b40518067032604540158a5d061a02c445e819305460e841e4809b0a220e3c5b58489085201f2058c193022a0c3419c837d092e0e840a5807f01ae09ac1ab80b081af01fc2608293016312240bc40a38056028c42f817111a5028e076802b00ce0664095826d014602c41508223079e05fc46e40b1872a06f41f28aa5058614f461c8c7d0efe02f4058857b0aee05b40b4850101ae05043ca85588257066413680a30a1614f40de8395152a2a944cd8cff058604060c7877e81db060c01540e38432333419a40a380be15f444d409d878e15c204dc3c901d900ae1fc802a80bf0274095402b80ce00ac08a805f1112064c44280810661017e02f802b00d324044698193022a107c469819300d101ee02c8b8d047501a61b580670546118c13283c90a221b341c783590822026c071836501460674034405f805601ec02f8a5d00cd017e015807b00ce064c029811500be04bc20f405f822a0e0c02f80af83260454151814507922b9202fc8c10a1e070c0c988bd01ee0e84057807f04ba040431a86370c721c3c2bd857506be051c25a82bb0d3a083402f88c510e611442a3828480bf17fc02c805f0241040646085ff03862efc0808107028e083415d852b060e07bc0a68178827f0ac42bd8daf060631c2083c50f056239442de85b70a72166c46382bc8203143c0e185ff00b232e409080f300be0844256407b8056045403381f10a1e22fc632854505460c74132833107020dac03483c90a221b341ac809b040900ae033810100562274421813f02862d3c443831d066a0a8c445834f1bc6041c05680af00f5050e6a58265028638e209fc02b110903b60a6838e805700ac46980530bfe0a8c18e8265155a05540ab4051854605545aa402b8202019c029805100560c6c076884d030a04be19d8335038a209415183c9029221d2076c051169e00ae028897d00a200ac08040d9867609942a084e90a2e0b5c06c817b098604bc19b40d98a82145c13280d880570c74151805300ce118c13283310676052c0c380d30286041c29e81bd072a02b40578aa5073a21d409f88c902ce05a41a8802b090a03b403b87750f11061e19d8463063a0a8c44688e9081e0f1c6d2881a80a30404033805300a2211c0338053118206cc0c2c53d037a0e545528c7b1b5e0f9463a8d3105ce14bc0c3818483670c8c1e482a3013a14441c7826f00c305345b5405186f6211c03081b3013a01420d9c53d072a22f45528daf05a231d463d81b3073e270a030c01518ea230412e88bc80a3125c07b83a100fe01440a4891b00c2207a080c06703e22404425810103572d3c45f410180ce222402985ff0a7a23bc46b86d7117e0a8c18e8265069e36bc27b820701a6041c05680af02aa16dc2dc81010c72104c0d58c3d11e623e420b8af70ec214bc2278273057e1db20aac5970b320f1c36641018bfe14f447788bf1b5e099455685b70b7218e42098101187a13f4479899b0af623e42228c73048609da04ec1d90741023e23b81ec80cf019c04e83e7011d04a609488ca811f092c033809d08ee07b423b82a902aa0de415184770402003c1c681d70d7e0dc4047415588ee044e0ae835c811f11dc1518201071a0e2c195815480cf027423b80670362023c125847b08ce044a047c09d036211dc04783fb058a11e423b897f0b06119c15684cd0761023e162847908ee0f0420d84cf045e13345c94067813a11dc033808f05461572047c09d08ee019c1b5808f08e225fa047c477077e0a0a033c053013a11dc125806708f6119c047406788ee11e416287df07f625fc2c1806708ce0ab426683071709019e23b84790fbe0fec2bf85ff0a82019a085c36b077e0dbc0f4810a86bb05f41fd42db83d211dc2a183c080cf11dc1af806684970ee404e4177854635b2085c3fd0fbe11e408589cd0ab9044e4bf83fa81f30a8c07c40c587720b6a04ec113049605dc029809d06ba0bc408a88bd05120314465837711890d761ae84b902ed0dde09484c6861b343420f424b86ba05dc12581150672064c20f88d284970d740bb809d022a092c25c82890189092e10b84b9072a06d422e8bd907ca0e7c17884b9036a09b4462877f00aa2ac4465417782ee02740ccc2f1108d05de1ae809d033205dc15041998a2a02740c5c37703fd05de28a809d00a6062c14481771262254c09482890546092c1e583cd015a)) (q (ReplayFast.packedGroup 6 0x8c00585410a2609944be82f302be0c6c27a400b801e037c00f802301d613f428a83090022003c36880530e160e540da845d17e22fdc1688caf18f60e8c1d389370fd211ac19f800b06322a02008c01f001e008c0758515061209b402985ff01be13f447c851311e601640c8811301fa10e44be8463007a21bc00884f3040e12142098db30476113405e82c105de12fc3f787b28227016402985ff001e16641968deb0a0e198c12084170ec610543728551096503ae06f801f0046003c02980eb0a8222fc52682d10c6e2fdc0dc8c7b1182014c007852f10b206a449540fd801e014c45f88c1137d019e0328067014d03d606488be81d70e542a088be81bf008c00780350aad02c628a80ce80471d5401181e90a2a011603885431061008e01185130a820112037c35101160e740584045803e008c0758513076603445a9833c8047008c5d887550362231400f826d076603440388045044a0cf423e86c30696037a011c0fd01ea007c011826d00dd03f62a080f480371c1c00d40f5803e03ae13680ee81332ec4423406d86920d0c18b81d48047026401181630132085c00f822d00b20bfc5d8831d09f6247447580f501d203ac19a820d1b6608ec4a982c1047e03ec3af806d024103d65d884fb11d6007c02c84e712a503be1bf817281bb20a444640cf96a609340bd84eb02ea020c0a4840a818b32dc216409991a61d4c5b64067844a19d41e2819b071501960bd8175010601560a48824803f007c2898064808b168c131811a8047144c27680670eaa06c41a0826112fe07ac10e8297042a0ad41838088803f007c1058053003e223c2fe800f018a222c4218217008a22240c98885083e033c21c826508c600f44028baf09e60044106841305ae12145ad85b9035e18dc2cb88fb00aa053c1c4802280ab28140bc80f1072a11740908055013100f610e860d007a0a6c26c40cf803e210c4478053001e03140228889110a064c44a82170bfa222c2cc847d08620cb4330866300ca0b6406782e5028e03741ca81d105e503763688ad313660542067c69b0b0a1a72032c01f03cd011600f80c503621d5402280650a8201be0d887550906003c368806f073a0fa4140406f863a1d540d883fb01a209a42c38225142e07740f2406586fe120a022c01f065e221200fc00f00a60c0436880450a2a019430b806f019e11842178413083a037422989dd003d03762cc85f113ee0834541828c80cb011428a80c501ba062c03280ef001e1bbc010c2a111960e8c01040ef801e0a84460815880cb0e5403240dd808a145406e88bf138e07fa032c19705550116062800f01ba0c04077843d0992144c30b80450306019417880c98612232c45e822b07460a62032c541001e014c2f885990da21bbc45e8c17074637b433086630d3a18d438885b506d2147c246831e808b03bc30b85130992003c06e83090602031410483390192064c68688cb1182011412d82550722209407e80f502920e7403240fd9182071c0078e2f036a11744d982fd031a0e9c3bf80f1016a0482064c0c501ba03bc19c86170a26132418088ef11f2011414588be80cb2d4c1c74045801e1b4437780530b3217c40228457082627dc2da86350c6e18e434e86611bda176439481f30aa2019406440f5801e1b443778ded0e5a19842a2858d014e095c08d40ef81ba031410480ef01ea0bc407e40f5801e0c24029859901ea064c18680ba81fb130421c800f0612232c45f88bd07461c3207ac2170da223cc47c88d708620cb407d80fc81df003c06e80c50da20824094800f0612343405dc8cb00a617c400786d10b32085c37788bf1182231466f8431065a198c089815116121c5431c81370e4e154425384e3037e292c05d87310f12048c07a80ef0ec504de00780530b320cb433184310dde1b442f88cdf158a256409b83d909ae135402a873109c6048c20b84a28253115412d8439104625dc36086c90cc237b41ce8ca682370f1413e4113836a003c02985f11c5e24ac1688c7b07ca1fa405e8e2681bb046c06e40cb8cc6032a06ec755001e031437786d101ba144c2af89b113d503762b0884713ca158445e8217001e1b4446280dd119603ec218800d01fb13e43938e4a81bb1d54180800f0982232c21c870d073a0344100825881af044c0be82ae818b082400780350aae2274104871911a502c63308dec814702b4112838a813b1b7430c8ac480cf1d540be834080c717c412380fd0509014617680a28057070402a84bb017d003e02980670056014400780b1018a018c28785ff19ca06dc4cd85450a7a36bc616800104ca2ec420382a307720c74556809d02aa11ec1068661051e16e447182d5087e25c418f40778a1e17fc67281b7133614f46168a8d16e60474604813f0c7212f43f687730f2601dc06e8164818b02c408a802b001e014438580671c0a0dcc04040b18056003c0338b4907720a8c43a83d5080e06c404e819505920fdc33081ba80c7003c01584070189003e028802b00ce035c08a81c7001e018c63285450546101c000855d1179018e442802b080e0144033800f01ae04540e3805300c623146328545077204a423d40638056101c0ae806701ae003c0db80510a7a04540e38617016215ec25a82a307720d6423a86a118ca0fdc183830508ce15141b68b6b093209ac03189fe825f) (ReplayFast.packedGroup 6 0xc2f88005007a002c00786370c72013c17b80510612015406c88bc80ab003c101800b00a60e8c5bd8d2716ea0b346174051800a014c007800b022a064c20f88bd00b61804142404f801e00140278309007a014c31c86370c6a000c377800b093a1b44025803302e20c0445e83a31bda26245978cdf0cc22dd425581350d360f8430b870f118a142c4ad404f80a6001401e86370006003c377800b022a143c0198cdf0326107c45e83a3000e030448f895b0efd00ce0028635001607c445f89d70446038c04182ba8007003c002800b00060bdc019830901b200ea019c005001e002c08a8193083e00ea001c00f000a000c0198308809b235c02d88f88067003c005804b02e200ea001c033000a00f408a80030326107c00f8115001e130407a4003800a000c46b4033800a00f4007800b093a18d40198309000a00f4007800b093a1b44025843502e2198445f8a091179012e0a18884807b003c01a89008067001408a86350036007e4be88848037003c00584350cc208d417888ca80132ec446040058036001400f888a800b014c23684650806002400285ff1032081c460401f85e2230200dc7990036007c015cbb111a5009e029800f0da2002c37787110c72143c2928daf034614bc3c88c8b1a6e2dca00dc01f004e006c005850f07aa00f45d8801b0016143c00786d107aa0ce402581b10dde14cc29c80330a521dc40178ac51a9e013403c804f063e01640c0852f106600aa027c00b0a7214cc02985990bfe27dc106820f10a616d4069863505760ad4041829b103d0136029800b0bfe143c0268bdb030202ca019c00b0a7214cc0298599001e1b443778637195e198c3128ded058e00ca025c00f0da2014c00586ef0a1e012c6d78525005e1a4c6a7816b16cd012e00786d100a6002c37785330a72012c31b8caf005e2b146a7803380a6002c2ff850f072e1ee401987c300b206041d6404b801614e4299800f0da21bbc6cf802f801e373c00540298016003c0b0800b03c6003a013c01f065e006c08a888506da0ecc0288328803f009c469833b003e118c454814902f1009e03180870016006c031850f07aa00a401380070079009e02985f10b32003c37786d10c6e32bc331862514a60da42ec81f904260e5c3d087be800f002c29c853300a61664007805b0dde143c36884e3089e12ac3e887d7012e001c35b8315062e1d7c0138417009e00bc4fb402780a617c4007800b00b6143c21982bd012a27dc013812080530f5400d8063022a000c31a84530052015413781750e320182003c0e101b60472001c053000617f400580670a6614e4007805b0dde143c52683970f7a1efc3dd87c10fa21e7c271859b000e025c15e804b0b75025e005800f038215b404e4007801e1b4402984190b76084c00381f50f021ada001c00b00ce14cc29c800f00a6016c377850f0da2025c31b870f1b3e113c2b5856d0fa21f5c21b8003057a34640d6400389521ed43d587a5089e002c00786d10dde014c6cf850f0156000c35985b90097009c017c02f0245000e00786d100060ea433f8dec8007000c007800b00a6030428786d10eca093c175804b069202fc5d981228157003c00580530dde1b440558213000e07d44cc40ab801e014c36885b910321acc2ce80f31ac2093c1d48346812f003c00580c100b61b4452683970f7a1efc3dd80330fae138c21b8d19094a18643328dec8067014c3de87bf0fa2138c2cd8c010b6e00cc20c40678016143c01e406387aa209c00786d10036014c00585ff0a1e0f5402d8067048e17d40318a5f1ac208ec331803d041e14cc29c885280cf006c08a826d00ab06c402a81cf03be00a40568831060e0c142d1822507160b8c0a4814d04be025a02ac17b02ea0f6c041814906fe0cec4124029839e077c3ef8831015a089405582b88037006c06e8067003702c4029859900aa17c4014884302ba006c05d81cf03be02b44188225071605bc1ad401b82ba12041828707053e006c15a82b903f601fc427832b142d00a600780551092002c058805b00a617c436c8247108e118c556833b16f6083442789f7088209dc06984330052040a02ac00b001e015402d80c481bf0dd44dd84f6816302c408c80dd8766088405d81cf03be1f7c056833d044a1b0c384834b1afd02ee13780dd02e902c605880bb10ad03760a68d7e817702c405d40c581b2232a01ec00f0dde002c36880530e2a2c246d783970c721efc3dd803d09c502ee0ed826f02ea05342298c608163002c007805b1092076c0ba856502920372043c8870e3222f2033c1db0565015645e8375128100f62a481fc8047002c0078473195a152458f8872803f021c06240118cc20ab2005c00b0022065c0584011803e037c00780530bfe00f4136800b0dde1c2c011830900aa13f428980110706230446580bb118a01640758067117a0e8c07d8aa1173a086c1a18121062e0f7409e40678342019a02ac0230016150400f803d04da003c184805509d60d4c16b80a702f20bd4112814d047101560c98b53049a019427581e10846015441c40eb80a6007c00580df007a23040e38023001e0c242ff86ef149a2fdc5698caf17e218d431c852d0a3a147c60b8989117a0e741d38221106e07bc04384c50942104c49f8c41118900f60058023007a036445f403d804622fc008c01f04da))) (q (q (ReplayFast.packedGroup 6 0x87c0014005800a2f82030c229000501760968002805b00b4001405b800a21e202ac2d30005014e5ee800280a31034001404f880a000a026cd410005012e7088002808f099c00140419776000a01fc327000500f600289c8806f18440014035800a18ea019c427000500be21580028057171400140278b4e000a00fc5a50005007617080028033184c001400f8842000a004c0070032007445f800f001100660038119003100760018455008e0104153828705c2170c21c84690dd223fc39181091396024400e4019915e00264428455000601040e38847008e0a1c170812d118a179c10680590c06104c11d8449047a27d2003c0190042001c42388bd0012007c0138289016d009e014802700060f1c023804105c2081409682a7022e0eba00fc003117e0e8c01b85151ad638444d483951bbe093440f4009803e0022014ce830005009e1cd8002803f000c5e188bd006e1454013801f0d96361c2b940278006145410f823308de207c4ee8a69092201bc00e401f8a2a277400180470922172402e8bbb0006011c23481a70116327c23780a50d99006601088d2800f001c00c8003022a007c1368381181d008e0018231175d007e08a82f1003d00660018047117e064c00c83c705461b3426e84db084a09d440f813906aa07ba00cc003022a22fc02080c8801f000c023849f14c6006422f8255103e0f1c17d8274800f001c00780218126000a00dc003046216a2007c8bd04da002401b800305ba1d5402082e10362039c34d400b85ba000a004c003008e010415383c7040a101c0fb82a5061e03fc21c400780060b8422f8443110900162d880038006001447780090006001446c800f0016000c002805b1219000e005800f000636ac01a4005803600140d580068037001c002801b07e200aa00dc27100a60dbc005800f0da2000c377853d0232232c280854b13c22c2431b863902c1001e005800f009a001406f800b0076003a002c005003622fc561800f0612001c6868888803700840028bb1003500860028099000a00ac010800780a6003c005850f000614f46728b091b5e122c0034021801e002c00181b7065e234c29e8503119500161e9800480371d445b640058016003c3688003000a217c48088eb11a606dc2878719113a0304616810501d215a43b0838700d90016005800f009a000c005853d001e014c0028b090c6e18e4003884900b6215a003c0530016003c00186d1197a17fc29e86ef036e143c03b8c2d0af614d429280e910a6083c08f8022800b000c005853d001e1bbc0298007036e143c002857b161212dc31b8c650186021a003c8430e32211a002c003001614f400786ef0da2014c0db850f0af62c2424586370a0600a438c88ca8007000c46080d9001e001400188ef0812100c02980cd0326230420f8d0d175e222c10685ff0b71000e1e98007000a00f4001800b001e014c013801b0be20084019804b14a608441078b4f007e145c46288cb0a9608d406584b28043014c00d85f10b32000c0138007000a00f4005800f019a143c0e18a53161214cc29c83690b6a013c01080591992083c09080d50959008600d8005007a003c0018027019a002c0e180070a1e2c24299853900a617c41b485990b6a013c377819300420c34028802f0d2615e433184bb0fd1014600780610079013e029800f0016143c18f82bd0cc61f3416a82350f6e10ca00dc00b001e001401e801b0006009c019804b000e014c2ff86d1177e1bbc19c8a4d169e2c24299853900c60e9c1d283d907ae00fc27e8517118a232c2a58d9f0af2300425d844504a209e201fcb53019e0cf403440338672013a00dc003004e001c002803d0672003c02980cd0326006c2ff803304ca12c2019c00f019a002c0e1850f0dde00cc02c812101e20634514891f173a2624173854f052100ce00780cd00a6002c2ff81c30a1e2c2429c8533020e018c10883a7074a0634017815b025d006e001801b0043002c01088848037114c00780270016001401e86ef093a343400d830703de232c384803f1451009e002800b03e2343445f4007800a00f400183390016003c019800700a2009c1848b4f1bb6002c00780530be2015438782030c7218dc377806719fe043c6e2898880cf002c00789d500a61b445e38161185e256c39382d480a300cc001833900a2001401e8053000e00cc31b8635001e1bbc005849d00060ce4066850f0386337c03385750af612d45bf80791a1a008203cc88508ea2312033c0530016003c28781c30c7218dc299870f089e2f1461b87650f1a02d41888d38800f00cc002803d001e000c19c8007004e0c245a780550e1e018c1ec88cb001619440074063801e0186377800b1452232a013c00f0016143c0e180550e1e140c2ba8549004e0e941738c4880ab003c029800b17ee31d461b8764800f00cc0018339000e0146025804f94020a82003c0030016001c145802181023812003c00b001e001401e8635093a006c4424003800a003c001870b006a0b2c45f871d01b21b1420f40038016003c0028053007a000c2f8804f000e0bdc58480510a720c2406c88bd0bea198c02a4007809e000c0078005007a1bbc03080070612012c0b88020800f000c0278061000a00f400786d1022a064c584841f117a0e8c00386631bd9018602985f1000a01f445f404f80a6) (ReplayFast.packedGroup 5 0x1c184803b0016085c46288cb0862000c45e83a31c95000e45f8001804200040068011000611dc08540038002004400680030a2a0b6a001c00303d211dc00d801711ba06c400f866102761514471850500d5007e00e847b0d3e0b1423c84cf098a2e1400f80ac802f001c12380250cc211ec1628479003a0ab426784c5015a00b400b8c61003f007c1c2819e805b158c595801f033d006e00d81e908ee007428a805d05f22e4c22d838501160a744d4880480370de40474017800e17dc36984310a0a0fb404a83451a920e7435882cf08f50046000800d00360dac1df84770021004e00388c5108e22f464288ca802311c4068400d80020ccc00680130002001c37781e90da606c4008803907c50046003801d0eaa22f40388085076e0044012400d800e000c00b89ab0026000446288470862183c25a80070eaa000c00e81b10d3e19840064017800626ac00d8013000200b400b4039803a1d541ce83bd07761cac008c4cf002100b60d8801d0eaa0c8c1d9848300e2034403c835d04d200b40d28225067a083403b803905720e2c35c807b01ca213a00dc01304da00040774017800624a2009c001002607a428a80448027000400189ab000e000c46288850bee005c00381b1003a1d5400c805100aa01bc34d807d082612d4267844d009200fc146836d08760b7c13582b70026022200bc75501ad0006000801b046d000600d80010896006c0008407117a04ac09881d28003000c00b801b167a00041b588d3108e101c632854501f1005e00d80ed0003000c59e801b00a6234c42388bd19ca101c000801d002d014e00d809b00a60dfa00bc4b5002e2212035c00712b21ac4192401b8076006c001836f00c7001c46289e11195006e001851b003a006c0438260804f009c031802a80a70064003830b00060074028806f057600bc15a807f087601cc146400387a6000a016c97f07de14c2001c00b0052000a007c06300a5000e00188d3005a25b4007884718ca232c2a2854b0546101c2ae400f806e25b44238007001e06dc67288cb117a12d407d89a1026500b6007806d00c600b4035805280db003c034c4e90d7a13a448b86c70d86136c237806901160c1c0c440458eaa0112035c14d0492077c0e788310145018602584e5167601d4035405d858a163a00dc02f0221001e00d83d3000d006e02e806d1181002628d89dc800f001c004808d00360184036817f004502360038bb10011000e0938002811704340014087834e000a00bc0170005020e27f8002810311fc001407d8a76000a03cc08d000501de119800280df089c001406d8462000a034c4690005019e189800280c7)) (q (ReplayFast.packedGroup 4 0x21542974011800a00a4462400d801a003e002802912dd0036001800d072a14f40de8aa507ca15ec05e82c30202266a006c00d1196003c4428007086217dc00e80190602014403784130056111c2cb84b519b60cb2007c005003a00a401e888f00de00ac364805e801b0004385849d00222212004c007086217dc369805b0d561bc41968d49048a19aa002c021000a003c1a688470002001c0068009038e11741ce800f000a002c1448057118a232c00f888507060724009400f875600240068a5d108d00260028009092e019400780688013211c000800d000a064c0048383002e23140578007110a22f405483a101ee083403f8046801300640378051009e01340048040801f00bc053889b0295003600780010019003e0378001017100360118002800b00841d58001000e003418486d90dde006c0058217118a17dc0128383001e337c460888500b2232c21883630a0e183c2a98487106e2eb41748cd3006209ec5eb8004801f0004003800b118a17dc44480591196141c209801d001e01a2012c0010612006c00fc0070032002c46285f7003a01440378301082600ac2cb88cb0a0e2fcc6a4401b80021c2c006849d00220e0c0318017803a00dc013806c8023001c00c801d00aa01440378301009e00cc041869b09a2027c021400d8002) (ReplayFast.packedGroup 3 0x420014001800b000e09b405085151352012c5a984eb188a287c41280410002001418280030a2a01e4033829d09be1a0c3428594800300040044007910a001400180a10032001a004c37b000a000c28a8a6509ba0182003c00500061454040806f01060102001c0210756008400780070da600342fc8003002200240de8395157224ac0dc83611336031c35586f1024a063c1298034801300344658007000a1b4c2fc801108622b1c55780031182004c004801500bd002600384310bf21b4c02d80090d5a15342594013800e1b4c2fc8ac70dde08d41018a7d0a96016c33183a707b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470949 : (runProg 6 (evenMask 217) (s2470949,get4 s2470949 0) p2470949).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h3 h22 h26 h28 h58 h60 h64 h74 h93 h94 h106 h107 h110 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470949 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3752,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z847 65),Z1659,Z2663⟩,⟨⟨Z288,Z3979,Z288,Z288⟩,Z1002,(R u101 Z1901 101),(R u120 Z2888 120)⟩,⟨⟨(R Z514 u3 3),Z4077,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u120 Z1221 120),(R u60 Z2229 60),(R u121 Z3142 121)⟩,⟨(R u7 Z713 7),(R Z1445 u124 124),Z2469,Z3388⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3900,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z899,(R u106 Z1752 106),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z322 71),(R (R Z3999 u22 22) u26 26),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u93 Z1060 93),(R Z1957 u110 110),(R u120 Z2910 120)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4101,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,(R u121 Z1271 121),(R u37 Z2281 37),Z3211⟩,⟨(R u71 Z748 71),Z1559,(R u57 Z2503 57),Z3493⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3939,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z921,Z1822,(R u120 Z2781 120)⟩,⟨⟨(R u71 Z362 71),(R Z4020 u26 26),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1135 7),Z2048,(R u121 Z2939 121)⟩,⟨⟨(R (R Z625 u5 5) u29 29),Z4122,(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,Z1358,(R Z2351 u42 42),Z3263⟩,⟨Z776,Z1588,Z2586,Z3604⟩⟩,⟨⟨⟨Z178,Z3959,Z178,Z178⟩,Z958,Z1870,Z2806⟩,⟨⟨(R u1 Z402 1),Z4040,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u71 Z1175 71),(R u106 Z2145 106),(R u57 Z3014 57)⟩,⟨⟨Z671,Z4156,Z671,Z671⟩,Z1391,Z2424,Z3322⟩,⟨Z799,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2633,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3811,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u65 Z856 65),(R u37 (R u1 Z1678 1) 37),Z2677⟩,⟨⟨(R Z295 u69 69),Z3984,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1017,(R u37 Z1907 37),(R u120 Z2893 120)⟩,⟨⟨Z522,Z4083,Z522,Z522⟩,Z1225,(R u60 Z2233 60),(R u121 (R u93 Z3150 93) 121)⟩,⟨(R u7 Z720 7),(R u93 Z1493 93),Z2480,Z3417⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3910,(R u1 Z39 1),(R u1 Z39 1)⟩,Z904,(R u106 Z1756 106),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z331 71),(R Z4004 u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1103,(R u37 (R u7 Z1973 7) 37),(R u57 Z2922 57)⟩,⟨⟨Z579,(R Z4106 u107 107),Z579,Z579⟩,(R u121 (R u93 Z1279 93) 121),(R u101 Z2313 101),(R (R Z3232 u64 64) u191 191)⟩,⟨Z761,Z1571,(R u121 Z2525 121),Z3505⟩⟩,⟨⟨⟨Z141,Z3943,Z141,Z141⟩,Z932,(R Z1842 u164 164),Z2788⟩,⟨⟨(R u71 Z367 71),(R Z4024 u26 26),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1146 7),(R u120 Z2054 120),(R u121 Z2943 121)⟩,⟨⟨(R u93 Z631 93),Z4130,(R u93 Z631 93),(R u93 Z631 93)⟩,(R (R Z1365 u28 28) u155 155),Z2385,(R u120 Z3298 120)⟩,⟨Z780,(R u93 Z1592 93),(R Z2592 u122 122),Z3612⟩⟩,⟨⟨⟨Z184,Z3963,Z184,Z184⟩,Z968,(R u37 Z1879 37),(R Z2829 u56 56)⟩,⟨⟨Z441,Z4045,Z441,Z441⟩,Z1199,(R (R (R u106 (R Z2168 u74 74) 106) u110 110) u122 122),(R u121 Z3040 121)⟩,⟨⟨(R Z676 u142 142),Z4167,(R Z676 u142 142),(R Z676 u142 142)⟩,Z1422,Z2435,Z3328⟩,⟨Z803,Z1638,Z2644,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,Z880,(R u101 (R u65 Z1704 65) 101),(R u120 Z2685 120)⟩,⟨⟨(R u7 Z306 7),Z3988,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1021,(R u37 Z1913 37),(R u120 Z2902 120)⟩,⟨⟨(R Z544 u107 107),Z4089,(R Z544 u107 107),(R Z544 u107 107)⟩,Z1229,(R u60 Z2243 60),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z728 u143 143),(R (R u93 Z1497 93) u94 94),(R Z2485 u110 110),Z3430⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3919,(R u1 Z44 1),(R u1 Z44 1)⟩,Z908,Z1773,(R u101 Z2746 101)⟩,⟨⟨(R u7 Z337 7),(R (R Z4009 u22 22) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1121,(R u101 (R u71 Z1999 71) 101),(R u57 Z2926 57)⟩,⟨⟨Z592,Z4112,Z592,Z592⟩,(R (R (R Z1337 u74 74) u94 94) u122 122),(R Z2325 u110 110),(R (R Z3236 u64 64) u191 191)⟩,⟨Z768,(R Z1579 u29 29),Z2541,Z3547⟩⟩,⟨⟨⟨Z157,Z3948,Z157,Z157⟩,(R Z943 u3 3),Z1852,(R u120 Z2793 120)⟩,⟨⟨Z386,(R Z4029 u26 26),Z386,Z386⟩,(R u71 Z1161 71),Z2059,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u93 Z641 93),(R Z4142 u107 107),(R u93 Z641 93),(R u93 Z641 93)⟩,Z1374,Z2394,(R u120 Z3305 120)⟩,⟨Z788,Z1598,Z2604,Z3635⟩⟩,⟨⟨⟨Z188,Z3968,Z188,Z188⟩,Z982,(R u37 (R Z1888 u5 5) 37),(R u120 Z2836 120)⟩,⟨⟨Z493,Z4066,Z493,Z493⟩,Z1209,Z2188,(R u57 Z3110 57)⟩,⟨(R (R Z699 u74 74) u94 94),Z1428,Z2450,Z3372⟩,⟨Z809,Z1650,(R u60 Z2649 60),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,Z892,(R Z1734 u42 42),(R Z2697 u124 124)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3993,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u93 Z1051 93),(R u101 Z1935 101),(R u120 Z2906 120)⟩,⟨⟨Z548,Z4093,Z548,Z548⟩,(R (R Z1256 u26 26) u29 29),Z2267,(R (R Z3206 u94 94) u122 122)⟩,⟨(R u71 Z740 71),(R (R (R Z1522 u22 22) u26 26) u29 29),(R u57 Z2490 57),Z3472⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3928,(R u65 Z67 65),(R u65 Z67 65)⟩,Z914,(R Z1813 u107 107),Z2770⟩,⟨⟨(R u7 Z342 7),(R Z4015 u22 22),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1126 u94 94),Z2026,(R u121 Z2935 121)⟩,⟨⟨(R Z596 u74 74),Z4118,(R Z596 u74 74),(R Z596 u74 74)⟩,Z1341,Z2343,Z3259⟩,⟨Z772,(R u93 Z1583 93),(R (R Z2565 u58 58) u178 178),Z3598⟩⟩,⟨⟨⟨Z161,Z3953,Z161,Z161⟩,Z950,Z1866,Z2797⟩,⟨⟨(R u1 Z395 1),Z4036,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u71 Z1169 71),(R Z2086 u42 42),(R u57 Z3010 57)⟩,⟨⟨Z655,Z4148,Z655,Z655⟩,Z1386,Z2408,Z3317⟩,⟨Z795,Z1609,(R Z2616 u179 179),Z3647⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u22 22),Z3973,(R (R Z272 u5 5) u22 22),(R (R Z272 u5 5) u22 22)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1892 101),Z2843⟩,⟨⟨Z500,(R Z4071 u107 107),Z500,Z500⟩,(R u120 Z1215 120),(R Z2195 u171 171),(R u121 Z3132 121)⟩,⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z1437,(R (R Z2460 u64 64) u176 176),Z3382⟩,⟨(R u1 Z823 1),(R Z1655 u94 94),(R u60 Z2656 60),Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z849 65),(R u37 (R u1 Z1666 1) 37),(R u60 Z2667 60)⟩,⟨⟨Z290,(R Z3980 u22 22),Z290,Z290⟩,Z1005,(R u101 (R Z1904 u69 69) 101),(R u120 Z2890 120)⟩,⟨⟨(R Z515 u3 3),Z4078,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1222,Z2230,(R u121 Z3143 121)⟩,⟨(R u7 Z714 7),(R Z1446 u124 124),Z2470,Z3390⟩⟩,⟨⟨⟨Z35,(R Z3902 u22 22),Z35,Z35⟩,Z901,(R u106 Z1753 106),(R u37 Z2716 37)⟩,⟨⟨(R u71 Z327 71),(R Z4000 u22 22),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u93 Z1064 93),Z1958,(R u120 Z2911 120)⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4102,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,(R u121 (R u93 Z1274 93) 121),(R u37 Z2290 37),Z3225⟩,⟨(R u71 Z751 71),Z1560,(R u121 Z2516 121),Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3940,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z922,Z1825,(R u120 Z2783 120)⟩,⟨⟨(R u71 Z364 71),(R Z4021 u26 26),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1137 7),(R u120 Z2049 120),(R u121 Z2940 121)⟩,⟨⟨Z626,Z4123,Z626,Z626⟩,(R (R Z1362 u28 28) u155 155),(R Z2354 u42 42),(R u120 Z3292 120)⟩,⟨Z777,Z1589,(R Z2588 u122 122),Z3606⟩⟩,⟨⟨⟨Z179,Z3960,Z179,Z179⟩,Z961,(R u37 Z1873 37),Z2817⟩,⟨⟨(R u65 Z424 65),(R Z4042 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1177,(R (R (R u106 Z2164 106) u110 110) u122 122),(R u57 Z3015 57)⟩,⟨⟨(R Z673 u142 142),Z4157,(R Z673 u142 142),(R Z673 u142 142)⟩,Z1392,(R Z2430 u107 107),Z3323⟩,⟨Z800,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2641,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3816,(R u1 Z17 1),(R u1 Z17 1)⟩,Z859,(R u101 (R u65 Z1692 65) 101),(R u120 Z2679 120)⟩,⟨⟨(R Z296 u69 69),Z3985,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1018,(R u37 Z1908 37),(R u120 Z2895 120)⟩,⟨⟨Z525,Z4084,Z525,Z525⟩,(R u120 Z1226 120),(R u60 Z2240 60),Z3158⟩,⟨(R u7 Z722 7),(R (R u93 Z1494 93) u94 94),(R Z2482 u110 110),Z3424⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3913,(R u1 Z40 1),(R u1 Z40 1)⟩,Z905,(R u106 Z1758 106),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z332 71),(R Z4005 u22 22),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1108,(R u37 (R u7 Z1974 7) 37),(R u57 Z2923 57)⟩,⟨⟨Z581,Z4107,Z581,Z581⟩,(R u121 (R u93 Z1280 93) 121),(R u101 Z2317 101),(R (R Z3233 u64 64) u191 191)⟩,⟨Z762,Z1572,(R u121 Z2529 121),Z3506⟩⟩,⟨⟨⟨Z152,Z3945,Z152,Z152⟩,Z935,(R Z1843 u164 164),(R u120 Z2790 120)⟩,⟨⟨(R u71 Z368 71),(R (R Z4026 u26 26) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1148 7),Z2055,(R u121 Z2944 121)⟩,⟨⟨Z632,Z4131,Z632,Z632⟩,(R (R Z1366 u28 28) u155 155),Z2388,(R u120 Z3299 120)⟩,⟨Z782,(R u93 Z1594 93),(R Z2593 u122 122),Z3613⟩⟩,⟨⟨⟨Z185,Z3965,Z185,Z185⟩,Z969,(R u37 Z1880 37),(R Z2830 u56 56)⟩,⟨⟨Z451,Z4048,Z451,Z451⟩,(R (R Z1204 u22 22) u56 56),(R (R (R u106 (R Z2169 u74 74) 106) u110 110) u122 122),(R (R Z3050 u107 107) u124 124)⟩,⟨(R Z677 u142 142),Z1423,Z2437,Z3351⟩,⟨Z804,Z1639,Z2645,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z885 u22 22) u26 26),Z1712,(R u120 Z2686 120)⟩,⟨⟨(R u7 Z314 7),Z3989,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1022,(R u37 Z1915 37),(R u120 Z2903 120)⟩,⟨⟨(R Z545 u107 107),Z4090,(R Z545 u107 107),(R Z545 u107 107)⟩,Z1235,(R u106 Z2260 106),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z733 71),(R (R u93 Z1498 93) u94 94),Z2486,Z3443⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3920,(R u1 Z45 1),(R u1 Z45 1)⟩,Z909,(R Z1787 u3 3),Z2748⟩,⟨⟨(R u7 Z339 7),(R Z4010 u22 22),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1123 u94 94),(R u101 (R u71 Z2000 71) 101),(R u57 Z2927 57)⟩,⟨⟨(R Z593 u74 74),Z4113,(R Z593 u74 74),(R Z593 u74 74)⟩,(R (R Z1338 u74 74) u122 122),Z2332,Z3251⟩,⟨Z769,(R u93 Z1580 93),Z2560,Z3550⟩⟩,⟨⟨⟨Z158,Z3949,Z158,Z158⟩,Z945,Z1855,(R u120 Z2794 120)⟩,⟨⟨Z387,(R Z4032 u26 26),Z387,Z387⟩,(R u71 Z1163 71),Z2064,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u93 Z644 93),(R Z4145 u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,Z1375,Z2401,Z3306⟩,⟨Z790,Z1604,Z2606,Z3642⟩⟩,⟨⟨⟨Z189,Z3969,Z189,Z189⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1889 101),(R u120 Z2837 120)⟩,⟨⟨Z496,Z4067,Z496,Z496⟩,Z1210,(R Z2191 u171 171),(R u57 Z3111 57)⟩,⟨(R (R Z700 u74 74) u110 110),Z1431,(R (R Z2456 u64 64) u176 176),Z3373⟩,⟨(R u1 Z814 1),Z1651,Z2650,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,Z894,(R Z1737 u42 42),Z2700⟩,⟨⟨(R u71 Z319 71),Z3994,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u93 Z1054 93),(R u101 Z1937 101),(R u120 Z2907 120)⟩,⟨⟨Z551,Z4094,Z551,Z551⟩,(R u121 Z1265 121),(R (R Z2274 u107 107) u124 124),(R (R (R Z3207 u94 94) u110 110) u122 122)⟩,⟨(R u71 Z742 71),(R (R (R Z1525 u22 22) u26 26) u29 29),(R u57 Z2493 57),Z3488⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3930,(R u65 Z68 65),(R u65 Z68 65)⟩,Z915,(R Z1817 u107 107),(R (R Z2776 u22 22) u56 56)⟩,⟨⟨(R u7 Z343 7),(R Z4016 u22 22),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1128 u94 94),Z2029,(R u121 Z2936 121)⟩,⟨⟨Z597,Z4119,Z597,Z597⟩,Z1352,Z2344,Z3260⟩,⟨Z773,Z1584,(R (R Z2566 u58 58) u178 178),Z3599⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3954,(R Z162 u3 3),(R Z162 u3 3)⟩,Z952,Z1867,Z2798⟩,⟨⟨(R u1 Z396 1),Z4037,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1171 71),(R u121 (R u106 Z2096 106) 121),(R u57 Z3011 57)⟩,⟨⟨Z664,Z4151,Z664,Z664⟩,Z1388,Z2411,Z3318⟩,⟨Z796,Z1614,(R Z2618 u179 179),Z3649⟩⟩,⟨⟨⟨Z284,Z3974,Z284,Z284⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1895 101),Z2858⟩,⟨⟨Z503,Z4072,Z503,Z503⟩,(R u120 Z1217 120),(R Z2196 u171 171),(R u121 Z3136 121)⟩,⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R Z1442 u124 124),(R (R Z2461 u64 64) u176 176),Z3384⟩,⟨(R Z833 u145 145),(R Z1656 u94 94),Z2657,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u65 Z851 65),(R u37 (R u1 Z1672 1) 37),(R u120 Z2674 120)⟩,⟨⟨Z291,(R Z3981 u26 26),Z291,Z291⟩,Z1008,Z1905,(R u120 Z2891 120)⟩,⟨⟨(R Z519 u3 3),Z4080,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u120 Z1223 120),(R u60 Z2231 60),(R u121 (R u93 Z3144 93) 121)⟩,⟨(R u7 Z716 7),(R u93 Z1487 93),Z2478,Z3413⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3904 u26 26),(R u1 Z37 1),(R u1 Z37 1)⟩,Z902,Z1754,(R Z2722 u181 181)⟩,⟨⟨(R u71 Z328 71),(R Z4002 u22 22),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u93 Z1067 93),(R u37 (R u7 Z1962 7) 37),(R u57 Z2919 57)⟩,⟨⟨Z577,Z4103,Z577,Z577⟩,(R u121 Z1276 121),(R u37 Z2291 37),Z3226⟩,⟨Z758,Z1562,(R u121 Z2519 121),Z3496⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3941 u22 22),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z924,Z1831,Z2784⟩,⟨⟨(R u71 Z365 71),(R Z4022 u26 26),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1139 7),(R u120 Z2051 120),(R u121 Z2941 121)⟩,⟨⟨(R u93 Z628 93),Z4128,(R u93 Z628 93),(R u93 Z628 93)⟩,(R (R Z1363 u28 28) u155 155),Z2382,Z3293⟩,⟨Z778,(R u93 Z1590 93),(R Z2589 u122 122),Z3609⟩⟩,⟨⟨⟨Z181,(R Z3961 u22 22),Z181,Z181⟩,Z964,(R u37 Z1874 37),Z2821⟩,⟨⟨(R u65 Z431 65),Z4043,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1182,(R (R (R u106 (R Z2166 u74 74) 106) u110 110) u122 122),(R u121 Z3036 121)⟩,⟨⟨(R Z674 u142 142),Z4160,(R Z674 u142 142),(R Z674 u142 142)⟩,Z1393,(R Z2433 u107 107),Z3324⟩,⟨Z801,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2642,Z3666⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3820,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z864,(R u101 (R u65 Z1698 65) 101),(R u120 Z2680 120)⟩,⟨⟨(R u7 Z304 7),Z3986,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1019,(R u37 Z1910 37),(R u120 Z2896 120)⟩,⟨⟨Z531,(R Z4087 u107 107),Z531,Z531⟩,(R u120 Z1227 120),Z2241,Z3166⟩,⟨(R u7 Z723 7),(R (R u93 Z1495 93) u94 94),(R Z2483 u110 110),Z3425⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3914,(R u1 Z41 1),(R u1 Z41 1)⟩,Z906,Z1761,(R u101 Z2742 101)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4006 u22 22),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1109,(R u101 (R u71 Z1988 71) 101),(R u57 Z2924 57)⟩,⟨⟨Z582,Z4108,Z582,Z582⟩,Z1316,(R u101 Z2320 101),(R (R Z3234 u64 64) u191 191)⟩,⟨Z764,(R Z1574 u29 29),(R u121 Z2532 121),Z3545⟩⟩,⟨⟨⟨Z155,Z3946,Z155,Z155⟩,(R Z938 u3 3),(R Z1844 u164 164),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z369 71),(R Z4027 u26 26),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1149 7),(R u120 Z2056 120),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u93 Z635 93),(R Z4140 u107 107),(R u93 Z635 93),(R u93 Z635 93)⟩,Z1372,Z2389,Z3300⟩,⟨Z785,(R u93 Z1595 93),Z2594,Z3632⟩⟩,⟨⟨⟨Z186,Z3966,Z186,Z186⟩,Z970,(R u37 Z1882 37),(R u120 Z2833 120)⟩,⟨⟨(R (R Z464 u26 26) u42 42),Z4049,(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,(R (R Z1205 u22 22) u56 56),Z2181,Z3105⟩,⟨(R Z678 u142 142),Z1425,Z2439,Z3352⟩,⟨Z805,Z1641,Z2646,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z889 u22 22) u26 26),Z1724,Z2689⟩,⟨⟨(R u7 Z315 7),(R Z3991 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1023,(R u101 Z1932 101),(R u120 Z2904 120)⟩,⟨⟨Z546,Z4091,Z546,Z546⟩,(R u57 Z1250 57),(R u106 Z2262 106),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z736 71),Z1516,(R Z2487 u110 110),Z3449⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3924 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,Z910,(R Z1788 u3 3),Z2753⟩,⟨⟨(R u7 Z340 7),(R Z4011 u22 22),(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1124 u94 94),Z2011,(R u57 Z2928 57)⟩,⟨⟨(R Z594 u74 74),(R Z4116 u107 107),(R Z594 u74 74),(R Z594 u74 74)⟩,(R (R (R Z1339 u74 74) u94 94) u122 122),Z2333,Z3257⟩,⟨Z770,(R u93 Z1581 93),(R (R Z2562 u58 58) u178 178),Z3551⟩⟩,⟨⟨⟨Z159,Z3950,Z159,Z159⟩,Z947,Z1858,(R u120 Z2795 120)⟩,⟨⟨(R u1 Z389 1),(R Z4033 u26 26),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1165 71),(R u57 Z2076 57),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R Z647 u69 69),(R Z4146 u107 107),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1378,Z2404,(R u120 Z3310 120)⟩,⟨Z791,Z1606,Z2613,Z3644⟩⟩,⟨⟨⟨Z190,Z3970,Z190,Z190⟩,(R Z993 u148 148),(R u101 Z1890 101),(R u120 Z2839 120)⟩,⟨⟨Z497,Z4068,Z497,Z497⟩,(R u120 Z1212 120),(R Z2193 u171 171),(R u57 Z3116 57)⟩,⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z1432,(R (R Z2458 u64 64) u176 176),Z3376⟩,⟨(R u1 Z819 1),(R Z1653 u94 94),Z2651,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3896,(R u65 Z32 65),(R u65 Z32 65)⟩,Z895,(R u106 Z1749 106),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z320 71),Z3997,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1056,(R u101 Z1938 101),(R u120 Z2908 120)⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4099,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,(R u121 (R u93 Z1268 93) 121),Z2276,(R (R (R Z3209 u94 94) u110 110) u122 122)⟩,⟨(R u71 Z745 71),Z1553,(R u57 Z2497 57),Z3489⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3936,(R u65 Z71 65),(R u65 Z71 65)⟩,Z917,Z1818,(R (R Z2777 u22 22) u56 56)⟩,⟨⟨(R u7 Z344 7),(R Z4017 u26 26),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1129,(R Z2034 u56 56),(R u121 Z2937 121)⟩,⟨⟨(R Z598 u74 74),Z4120,(R Z598 u74 74),(R Z598 u74 74)⟩,Z1353,Z2345,Z3261⟩,⟨Z774,Z1585,(R (R Z2567 u58 58) u178 178),Z3601⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3955,(R Z163 u3 3),(R Z163 u3 3)⟩,Z954,Z1868,Z2799⟩,⟨⟨(R u1 Z398 1),Z4038,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1172 71),(R u121 (R u106 Z2100 106) 121),(R u57 Z3012 57)⟩,⟨⟨Z665,Z4152,Z665,Z665⟩,Z1389,Z2412,Z3319⟩,⟨Z797,Z1620,(R Z2619 u179 179),Z3651⟩⟩,⟨⟨⟨Z285,Z3975,Z285,Z285⟩,Z999,(R u101 Z1896 101),(R u120 Z2886 120)⟩,⟨⟨Z509,Z4073,Z509,Z509⟩,Z1219,Z2223,(R u121 Z3137 121)⟩,⟨Z705,(R Z1443 u124 124),Z2466,Z3385⟩,⟨(R u65 Z840 65),Z1657,(R u60 Z2661 60),Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3757,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z853 65),(R u37 (R u1 Z1677 1) 37),Z2676⟩,⟨⟨Z293,Z3982,Z293,Z293⟩,Z1009,(R u37 Z1906 37),(R u120 Z2892 120)⟩,⟨⟨Z520,Z4082,Z520,Z520⟩,(R u120 Z1224 120),Z2232,(R u121 (R u93 Z3149 93) 121)⟩,⟨(R u7 Z719 7),(R u93 Z1490 93),Z2479,Z3415⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3906,(R u1 Z38 1),(R u1 Z38 1)⟩,Z903,(R u106 Z1755 106),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z330 71),(R Z4003 u22 22),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1072 u69 69),(R u37 (R u7 Z1971 7) 37),(R u57 Z2920 57)⟩,⟨⟨Z578,Z4104,Z578,Z578⟩,(R u121 Z1277 121),(R Z2299 u173 173),Z3231⟩,⟨Z759,Z1563,(R u121 Z2523 121),Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3942 u26 26),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z926,(R Z1839 u164 164),Z2786⟩,⟨⟨(R u71 Z366 71),(R Z4023 u26 26),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1143 7),(R u120 Z2053 120),(R u121 Z2942 121)⟩,⟨⟨Z629,Z4129,Z629,Z629⟩,(R (R Z1364 u28 28) u155 155),Z2383,Z3294⟩,⟨Z779,(R u93 Z1591 93),(R Z2591 u122 122),Z3610⟩⟩,⟨⟨⟨Z182,(R Z3962 u26 26),Z182,Z182⟩,Z966,(R u37 Z1876 37),Z2824⟩,⟨⟨(R Z436 u74 74),Z4044,(R Z436 u74 74),(R Z436 u74 74)⟩,Z1187,(R (R u106 (R Z2167 u74 74) 106) u122 122),(R u121 Z3038 121)⟩,⟨⟨(R Z675 u142 142),Z4161,(R Z675 u142 142),(R Z675 u142 142)⟩,Z1421,(R Z2434 u107 107),Z3327⟩,⟨Z802,Z1637,Z2643,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3821,(R u65 Z19 65),(R u65 Z19 65)⟩,Z868,(R u101 (R u65 Z1703 65) 101),Z2683⟩,⟨⟨(R u7 Z305 7),Z3987,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1020,(R u37 Z1911 37),(R u120 Z2900 120)⟩,⟨⟨(R Z541 u107 107),(R Z4088 u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,(R u120 Z1228 120),(R u60 Z2242 60),Z3178⟩,⟨(R u7 Z725 7),(R (R u93 Z1496 93) u94 94),(R Z2484 u110 110),Z3427⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3916,(R u1 Z43 1),(R u1 Z43 1)⟩,Z907,Z1765,(R u101 Z2745 101)⟩,⟨⟨Z334,(R Z4007 u22 22),Z334,Z334⟩,Z1112,(R u101 (R u71 Z1997 71) 101),(R u57 Z2925 57)⟩,⟨⟨Z591,Z4109,Z591,Z591⟩,(R (R Z1336 u94 94) u122 122),(R u101 Z2322 101),(R (R Z3235 u64 64) u191 191)⟩,⟨Z765,(R Z1577 u29 29),Z2537,Z3546⟩⟩,⟨⟨⟨Z156,Z3947,Z156,Z156⟩,(R Z940 u3 3),Z1846,(R u120 Z2792 120)⟩,⟨⟨(R u71 Z370 71),(R Z4028 u26 26),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1158 71),(R u120 Z2057 120),Z2999⟩,⟨⟨(R u93 Z637 93),(R Z4141 u107 107),(R u93 Z637 93),(R u93 Z637 93)⟩,Z1373,Z2392,(R u120 Z3304 120)⟩,⟨Z787,Z1597,Z2600,Z3633⟩⟩,⟨⟨⟨Z187,Z3967,Z187,Z187⟩,Z973,(R u37 Z1885 37),(R u120 Z2834 120)⟩,⟨⟨(R (R Z465 u26 26) u42 42),Z4065,(R (R Z465 u26 26) u42 42),(R (R Z465 u26 26) u42 42)⟩,(R (R Z1206 u22 22) u56 56),Z2185,(R u57 Z3106 57)⟩,⟨Z680,Z1426,Z2444,Z3353⟩,⟨Z806,Z1649,Z2647,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,Z891,Z1728,(R u120 Z2692 120)⟩,⟨⟨(R u7 Z316 7),Z3992,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1050,(R u101 Z1934 101),(R u120 Z2905 120)⟩,⟨⟨Z547,Z4092,Z547,Z547⟩,(R u57 Z1251 57),(R u106 Z2264 106),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z739 71),(R (R (R Z1521 u22 22) u26 26) u29 29),Z2488,Z3469⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3926,(R u65 Z65 65),(R u65 Z65 65)⟩,Z913,(R Z1791 u3 3),Z2758⟩,⟨⟨(R u7 Z341 7),(R Z4012 u22 22),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1125,Z2022,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R Z595 u74 74),(R Z4117 u107 107),(R Z595 u74 74),(R Z595 u74 74)⟩,(R (R (R Z1340 u74 74) u94 94) u122 122),Z2339,Z3258⟩,⟨Z771,(R u93 Z1582 93),(R (R Z2563 u58 58) u178 178),Z3555⟩⟩,⟨⟨⟨Z160,(R Z3952 u107 107),Z160,Z160⟩,Z948,Z1865,Z2796⟩,⟨⟨(R u1 Z392 1),Z4035,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1167 71),(R u57 Z2080 57),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z652,Z4147,Z652,Z652⟩,Z1384,Z2406,(R Z3313 u124 124)⟩,⟨Z794,Z1608,(R Z2615 u179 179),Z3645⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),(R Z3972 u107 107),(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1891 101),(R u120 Z2841 120)⟩,⟨⟨Z499,Z4069,Z499,Z499⟩,Z1213,(R Z2194 u171 171),(R u57 Z3117 57)⟩,⟨(R (R Z702 u94 94) u110 110),Z1434,(R (R Z2459 u64 64) u176 176),Z3380⟩,⟨(R u1 Z821 1),(R Z1654 u94 94),(R u60 Z2655 60),Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3898,(R u65 Z33 65),(R u65 Z33 65)⟩,Z897,Z1750,(R u37 Z2706 37)⟩,⟨⟨(R u71 Z321 71),Z3998,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u93 Z1058 93),(R u101 Z1941 101),(R u120 Z2909 120)⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4100,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,(R u121 Z1270 121),(R u37 Z2278 37),(R (R (R Z3210 u94 94) u110 110) u122 122)⟩,⟨(R u71 Z746 71),Z1558,(R u57 Z2499 57),Z3491⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3938,(R Z87 u74 74),(R Z87 u74 74)⟩,Z919,Z1819,(R u120 Z2780 120)⟩,⟨⟨(R Z360 u136 136),(R Z4019 u26 26),(R Z360 u136 136),(R Z360 u136 136)⟩,(R u7 Z1132 7),(R Z2035 u56 56),(R u121 Z2938 121)⟩,⟨⟨Z599,Z4121,Z599,Z599⟩,Z1355,Z2349,Z3262⟩,⟨Z775,Z1586,Z2583,Z3602⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3958,(R Z164 u3 3),(R Z164 u3 3)⟩,Z956,Z1869,Z2804⟩,⟨⟨(R u1 Z401 1),Z4039,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u71 Z1174 71),(R u121 Z2109 121),(R u57 Z3013 57)⟩,⟨⟨Z668,Z4153,Z668,Z668⟩,Z1390,Z2418,Z3321⟩,⟨Z798,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2625,Z3661⟩⟩,⟨⟨⟨Z287,Z3978,Z287,Z287⟩,Z1000,(R u101 Z1898 101),(R u120 Z2887 120)⟩,⟨⟨Z512,Z4074,Z512,Z512⟩,Z1220,Z2228,(R u121 (R u93 Z3138 93) 121)⟩,⟨(R u7 Z710 7),(R Z1444 u124 124),Z2468,Z3386⟩,⟨(R u65 Z843 65),(R Z1658 u94 94),(R u60 Z2662 60),Z3749⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470949 ok2470949)
