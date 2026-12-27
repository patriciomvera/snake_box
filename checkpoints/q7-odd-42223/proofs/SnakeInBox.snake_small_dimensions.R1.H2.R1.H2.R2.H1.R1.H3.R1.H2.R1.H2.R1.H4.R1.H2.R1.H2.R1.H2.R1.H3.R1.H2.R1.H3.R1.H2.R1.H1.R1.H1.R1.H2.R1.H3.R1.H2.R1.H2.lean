import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2480437 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17047249022) (lf 155653) (lf 155653)) (lf 130303739076749) (lf 14430134419) (lf 208915397312572)) (node (lf 9731940489) (lf 12550824099) (lf 69825364418591) (lf 3359035)) (node (lf 2214846491) (lf 106115557073053) (lf 1908841) (lf 3539327)) (node (lf 125906229436549) (lf 8412670172895966150788) (lf 129757943038128) (lf 13087637548))) (node (node (node (lf 1155205) (lf 126458065109076) (lf 1155205) (lf 1155205)) (lf 11879702695) (lf 122609976533143) (lf 9408965512754617893054)) (node (lf 12147990675) (lf 105015642841255) (lf 53332555800609) (lf 3178833)) (node (lf 1318945) (lf 69823216672799) (lf 7449976939) (lf 1695879)) (node (lf 127005875364007) (lf 1679555) (lf 2056439) (lf 117659824472116))) (node (node (lf 11342520453) (lf 11215841098488869093392) (lf 6376087579) (lf 3326223)) (node (lf 14429642899) (lf 12416622761) (lf 15504007331) (lf 3514795)) (node (lf 15100813457) (lf 140200551833759) (lf 7315497005) (lf 12483526714)) (node (lf 97318121824393) (lf 14027432077) (lf 1040503) (lf 139650191573046))) (node (node (lf 385055) (lf 12953460881) (lf 12839366271999406669900) (lf 3440941)) (node (lf 102814874558611) (lf 35738222026805) (lf 9003056068993060733092) (lf 3449251)) (node (lf 29140078338053) (lf 581699) (lf 16040911023) (lf 105564391079976)) (node (lf 102816082649251) (lf 1513254010252525584) (lf 966760) (lf 116561118134336)))) (node (node (node (node (lf 1204357) (lf 14362992726) (lf 1204357) (lf 1204357)) (lf 8707709976289488486540) (lf 51133264076869) (lf 14093884496544902529118)) (node (lf 11879587985) (lf 169328817643570) (lf 123710025195679) (lf 3350935)) (node (lf 2080595991) (lf 1564735) (lf 7047258153) (lf 11275395112)) (node (lf 1368103) (lf 8486466157489704943750) (lf 974899) (lf 117659287601196))) (node (node (node (lf 1105927) (lf 126458199326806) (lf 1105927) (lf 1105927)) (lf 12819226795) (lf 1108007568553951382) (lf 3350935)) (node (lf 1482909) (lf 9076653869361651925142) (lf 123710025212065) (lf 3490133)) (node (lf 10805829789) (lf 140200686117051) (lf 16040960235) (lf 14362402902)) (node (lf 8486322024707295297670) (lf 1925327) (lf 2056419) (lf 139650057355316))) (node (node (lf 1187977) (lf 106114751783081) (lf 14832853147) (lf 3326235)) (node (lf 118209782145171) (lf 94905178124558541550665754) (lf 59930430971973) (lf 3539301)) (node (lf 6644097059) (lf 1581121) (lf 130307900350637) (lf 1278031)) (node (lf 8560118009301034123428) (lf 15906611405) (lf 8523800679) (lf 12482895930))) (node (node (lf 1187975) (lf 3557187619) (lf 123709890928845) (lf 3260721)) (node (lf 981886983952621714) (lf 4094124085) (lf 61029942616163) (lf 3391869)) (node (lf 125905424130211) (lf 1630403) (lf 140203773452463) (lf 13892911144)) (node (lf 1053944579064430763) (lf 15101206733) (lf 2056315) (lf 126456722931776)))) (node (node (node (node (lf 1335431) (lf 15302516836) (lf 1335431) (lf 1335431)) (lf 3288719403) (lf 134705007206597) (lf 14093884494345342271550)) (node (lf 1812127763) (lf 9002857885867424759972) (lf 140202699612375) (lf 3522881)) (node (lf 12819112095) (lf 69823350956091) (lf 1908967) (lf 12080701492)) (node (lf 96218610196643) (lf 127556637982856) (lf 811059) (lf 139649520484396))) (node (node (node (lf 581639) (lf 139653010145376) (lf 581639) (lf 581639)) (lf 1450033) (lf 53332287348821) (lf 3547567)) (node (lf 1745077) (lf 106115288719541) (lf 1013431976714698912) (lf 3490135)) (node (lf 123708011454623) (lf 140200686117039) (lf 16846282987) (lf 15301927012)) (node (lf 57727649128487) (lf 1053962173398220994) (lf 1859763) (lf 13087719478))) (node (node (lf 95118293082253) (lf 97318390276241) (lf 16846119067) (lf 3227943)) (node (lf 12416458903) (lf 138001528610971) (lf 13134550210374361710628) (lf 3211631)) (node (lf 11476983971) (lf 106115691421873) (lf 130307497500845) (lf 15033663584)) (node (lf 8560118009301034107016) (lf 663631) (lf 17114783975) (lf 123157785346106))) (node (node (lf 1433735) (lf 3691405331) (lf 1008927827197329612) (lf 3424565)) (node (lf 14832345243) (lf 4362575917) (lf 108203214782563297027211302) (lf 3506557)) (node (lf 99517413531813) (lf 14295867589) (lf 16040927409) (lf 125355600674856)) (node (lf 59926672416811) (lf 1712273) (lf 1007675) (lf 14228676692)))) (node (node (node (node (lf 873787397950718084) (lf 17047347326) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228243495) (lf 52232775720983) (lf 1148555360443678910)) (node (lf 1728659) (lf 11437512784544503578646) (lf 9371950412022486253726) (lf 3195211)) (node (lf 12819095703) (lf 69823350956079) (lf 15638241449) (lf 12483354682)) (node (lf 127005338443943) (lf 745551) (lf 2056437) (lf 13087703092))) (node (node (lf 1630343) (lf 35737416605737) (lf 1549291054346977364) (lf 3211535)) (node (lf 1237015) (lf 12953526455) (lf 15504023779) (lf 3318163)) (node (lf 106113677893777) (lf 140200551866551) (lf 1941613) (lf 11275567144)) (node (lf 10920940892388331913224) (lf 7315628109) (lf 16443547829) (lf 117659958689846))) (node (node (lf 918820095555379332) (lf 11879686289) (lf 6241869909) (lf 3408169)) (node (lf 101165808402568) (lf 9224227824150619963546) (lf 130307497435301) (lf 3359091)) (node (lf 29140078338083) (lf 869299194305118368) (lf 13503516619794991923246) (lf 94569274638376)) (node (lf 129204361732267) (lf 1712335) (lf 16577781943) (lf 12885450816))) (node (node (lf 1187857) (lf 12148170899) (lf 1826911) (lf 3359031)) (node (lf 14832607389) (lf 103916399665325) (lf 8781695141208057757862) (lf 3408255)) (node (lf 125906229469349) (lf 14295801989) (lf 130857723297968) (lf 100067101294636)) (node (lf 103915728511147) (lf 5704933395) (lf 17114816699) (lf 15033983072))))) (node (node (node (node (node (lf 286739) (lf 14227767375) (lf 286739) (lf 286739)) (lf 6936768500368374268044) (lf 14698569875) (lf 1711434935858593852)) (node (lf 14026940557) (lf 12550824083) (lf 105784551419033653416149022) (lf 3391803)) (node (lf 2214846487) (lf 864795044787617948) (lf 7047274597) (lf 1277959)) (node (lf 6641602578041397330052) (lf 1630279) (lf 1007735) (lf 11543371820))) (node (node (node (lf 1351813) (lf 139652204838996) (lf 1351813) (lf 1351813)) (lf 12819243183) (lf 135804116066455) (lf 3227907)) (node (lf 14295474323) (lf 105015642742935) (lf 12986944728738600517712) (lf 3375445)) (node (lf 53330676293663) (lf 106115691405495) (lf 7315742819) (lf 14227767303)) (node (lf 6715398561535624495238) (lf 1794253) (lf 2023651) (lf 123157382692916))) (node (node (lf 1122437) (lf 97318524526761) (lf 14967087323) (lf 3162391)) (node (lf 12282224791) (lf 12953526441) (lf 15772442787) (lf 3391845)) (node (lf 15101075617) (lf 9371810785588751483038) (lf 13429720636300764741676) (lf 12886179904)) (node (lf 101716705222821) (lf 14832738501) (lf 974951) (lf 105565599039546))) (node (node (lf 647199) (lf 7084346957107568115856) (lf 123709890978005) (lf 3457325)) (node (lf 120409073885339) (lf 35738222026797) (lf 9003074083391570215076) (lf 3187075)) (node (lf 55528894341157) (lf 680003) (lf 17114718383) (lf 11274838056)) (node (lf 129205167055019) (lf 15101206733) (lf 966744) (lf 117660629778496)))) (node (node (node (node (lf 1335429) (lf 15033172047) (lf 1335429) (lf 1335429)) (lf 8707709974640019669132) (lf 12544200349672429731908) (lf 14093884496544902529086)) (node (lf 14027071633) (lf 169328347856932) (lf 140202833862871) (lf 3375425)) (node (lf 6375596059) (lf 35738356244535) (lf 15638257893) (lf 11543085063)) (node (lf 30239724216359) (lf 14027382981) (lf 1007715) (lf 123156845821996))) (node (node (node (lf 73735) (lf 139652339056726) (lf 73735) (lf 73735)) (lf 12819226791) (lf 1108003719927611542) (lf 3449251)) (node (lf 1745053) (lf 9076626847213796245654) (lf 123709958095056) (lf 3359063)) (node (lf 106113677910173) (lf 106115691372719) (lf 15906726115) (lf 15033171975)) (node (lf 1384489) (lf 1794243) (lf 2056403) (lf 102266795671606))) (node (node (lf 11342585993) (lf 11879702697) (lf 14967070931) (lf 3178785)) (node (lf 118209782210711) (lf 94905178115550791936065562) (lf 59930430971941) (lf 3359079)) (node (lf 11208532131) (lf 1441187619047702576) (lf 15906676941) (lf 1695900)) (node (lf 8560081976655523119240) (lf 14832738445) (lf 8523800663) (lf 13893058618))) (node (node (lf 1302673) (lf 3557187603) (lf 123709890928797) (lf 3309873)) (node (lf 121506840682651) (lf 4094124077) (lf 61029942616103) (lf 3416479)) (node (lf 99517413499043) (lf 1728707) (lf 9372022478413690945710) (lf 116559507521576)) (node (lf 1053944579064422562) (lf 14027432081) (lf 1040507) (lf 139650862661696)))) (node (node (node (node (lf 1335443) (lf 15435874383) (lf 1335443) (lf 1335443)) (lf 3288719399) (lf 14832804037) (lf 140204578693311)) (node (lf 1237139) (lf 1499191) (lf 140202699579551) (lf 3547567)) (node (lf 14966595743) (lf 35738356211759) (lf 15638257833) (lf 12214255623)) (node (lf 100616656707747) (lf 127557309087880) (lf 679987) (lf 100067638165556))) (node (node (node (lf 1122439) (lf 126459138850916) (lf 1122439) (lf 1122439)) (lf 26941189365801) (lf 5973401685) (lf 3383707)) (node (lf 12147990661) (lf 101717107974313) (lf 123709957996704) (lf 3178841)) (node (lf 10805813393) (lf 140200686117023) (lf 16040943787) (lf 15435874311)) (node (lf 10920688686960707141640) (lf 1679437) (lf 1728691) (lf 12214460470))) (node (node (lf 112710479126669) (lf 11879686313) (lf 9224371956933029675162) (lf 3309863)) (node (lf 12416376969) (lf 7010609527555859234970) (lf 13134568224772871192612) (lf 3285391)) (node (lf 12013854883) (lf 106115691389105) (lf 1067481769849749676) (lf 15302099044)) (node (lf 1400875) (lf 647239) (lf 17114783959) (lf 125356808634426))) (node (node (lf 1433759) (lf 12282405043) (lf 1008927827197329564) (lf 3473717)) (node (lf 121506572230797) (lf 4094074925) (lf 131407143297191) (lf 3539325)) (node (lf 95119098552453) (lf 15369609413) (lf 16040730801) (lf 126455112319016)) (node (lf 59926672416805) (lf 15101206673) (lf 8523833403) (lf 14362001475)))) (node (node (node (node (lf 1122437) (lf 117661971955796) (lf 1122437) (lf 1122437)) (lf 7449468967) (lf 103367511432038939215151174) (lf 1148555360443547838)) (node (lf 1286291) (lf 11437512780695877238806) (lf 1843297) (lf 3244363)) (node (lf 14966579351) (lf 69823350956063) (lf 15638241449) (lf 12886007872)) (node (lf 127005875314855) (lf 876623) (lf 2007267) (lf 12080242740))) (node (node (lf 1122313) (lf 26941055115281) (lf 1794139) (lf 3244303)) (node (lf 47832447049751) (lf 12416639145) (lf 15772459235) (lf 3375457)) (node (lf 123705863938193) (lf 140200551866543) (lf 7315742821) (lf 11544002604)) (node (lf 97318121824421) (lf 14027432133) (lf 16443416757) (lf 123157516910646))) (node (node (lf 918828891648401540) (lf 106114751733905) (lf 6510321749) (lf 3457321)) (node (lf 1269787) (lf 9224218816401005428890) (lf 9003074085041039229124) (lf 3391859)) (node (lf 29140078370853) (lf 869299194305052832) (lf 16040943847) (lf 98967321215016)) (node (lf 102815948431523) (lf 1695943) (lf 16577650871) (lf 13087801408))) (node (node (lf 2214731785) (lf 12550856883) (lf 69825498701915) (lf 3408183)) (node (lf 121508719730829) (lf 103916399599773) (lf 9076843046387410583718) (lf 3441023)) (node (lf 125905424130181) (lf 15369543813) (lf 1071986469257216176) (lf 102266124582956)) (node (lf 97318390292621) (lf 14430150867) (lf 16846250171) (lf 15301640259))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14228774996) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8707709976289488486564) (lf 1744981) (lf 208914457788476)) (node (lf 11879456905) (lf 1482805) (lf 123710025195735) (lf 3440955)) (node (lf 4228128799) (lf 851282596235411612) (lf 57731273498665) (lf 1278087)) (node (lf 8412526037914533249156) (lf 12027664488512300269574) (lf 974947) (lf 13892943916))) (node (node (node (lf 1613957) (lf 123159664394326) (lf 1613957) (lf 1613957)) (lf 16040468655) (lf 1108007568553951430) (lf 3252619)) (node (lf 14295670931) (lf 7010591510958326464662) (lf 12986944728738600517664) (lf 3391829)) (node (lf 53330676293649) (lf 106115691405487) (lf 7315742763) (lf 14228185172)) (node (lf 8486285992611741450374) (lf 1925325) (lf 2023635) (lf 125356405981236))) (node (node (lf 11342520453) (lf 106114751783085) (lf 14832853203) (lf 3277079)) (node (lf 14429708439) (lf 1531963) (lf 1876069) (lf 3424613)) (node (lf 123708011454609) (lf 9371810785588483047582) (lf 15906726117) (lf 1278019)) (node (lf 97318121808009) (lf 15906480325) (lf 974935) (lf 12482797626))) (node (node (lf 647215) (lf 3691421747) (lf 123709890977949) (lf 3178801)) (node (lf 120409073868947) (lf 4362575931) (lf 9003074085041038983332) (lf 3219847)) (node (lf 95119098552483) (lf 811075) (lf 140203773485287) (lf 13087604776)) (node (lf 129205167022243) (lf 1712333) (lf 7919698008) (lf 123158187999296)))) (node (node (node (node (lf 1597573) (lf 15034081376) (lf 1597573) (lf 1597573)) (lf 8707709976289488437388) (lf 1531274456747122770) (lf 14093884496544902398014)) (node (lf 14027202705) (lf 1387141674136125476) (lf 123710025162911) (lf 3408193)) (node (lf 4228112407) (lf 35738356244527) (lf 15638257893) (lf 11543830572)) (node (lf 56628540153895) (lf 127557309087940) (lf 1007699) (lf 125355869110316))) (node (node (node (lf 188423) (lf 125359358771296) (lf 188423) (lf 188423)) (lf 16040452263) (lf 1108007568553853078) (lf 3482023)) (node (lf 1482885) (lf 9076653869361651826838) (lf 1013431976714698912) (lf 3408215)) (node (lf 12953329823) (lf 106115691372703) (lf 16846266603) (lf 15033491552)) (node (lf 26940786663461) (lf 1925315) (lf 2056371) (lf 105565330604086))) (node (node (lf 1384585) (lf 12953460911) (lf 14967070875) (lf 3277089)) (node (lf 1319063) (lf 105015911276699) (lf 57731139018789) (lf 3457383)) (node (lf 11476967587) (lf 1441187619047702560) (lf 15906676909) (lf 14228357204)) (node (lf 8560118005452542083208) (lf 15906480269) (lf 8523800631) (lf 116560715481146))) (node (node (lf 1433745) (lf 3959873587) (lf 123709890863261) (lf 3375413)) (node (lf 10537361549) (lf 35738221977645) (lf 108203214782563847118798918) (lf 3441021)) (node (lf 125905692565667) (lf 1859779) (lf 16040960233) (lf 117659019165736)) (node (lf 1417261) (lf 1843409) (lf 1007723) (lf 1597519)))) (node (node (node (node (lf 1597587) (lf 15436734566) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 1098999269653364932) (lf 140203773386943)) (node (lf 1269907) (lf 11437260579116744491030) (lf 8265145767599913156766) (lf 3227975)) (node (lf 12819095707) (lf 35738356211743) (lf 15638257833) (lf 12214919222)) (node (lf 127004935774371) (lf 127557309071496) (lf 13651140118577370775602) (lf 102266661453876))) (node (node (node (lf 1237127) (lf 139653278580836) (lf 1237127) (lf 1237127)) (lf 35737416622125) (lf 6510288983) (lf 3178761)) (node (lf 14295670941) (lf 12416639157) (lf 123709823778976) (lf 3277149)) (node (lf 12953329821) (lf 105015911309487) (lf 16846250155) (lf 15436144742)) (node (lf 10920940892388331929636) (lf 5436448837) (lf 9224480056518695862450) (lf 13893025846))) (node (node (lf 95118293049477) (lf 106114751766673) (lf 1810525) (lf 3326247)) (node (lf 1319049) (lf 9224227824150620029098) (lf 13134568226422339960868) (lf 3342703)) (node (lf 8338730055520019054755) (lf 7121298999747529801888) (lf 1957999) (lf 15436316774)) (node (lf 10994736874783114616866) (lf 778319) (lf 17114783927) (lf 126456320278586))) (node (node (lf 1695919) (lf 12550840499) (lf 995415378645057692) (lf 3506485)) (node (lf 121508719730843) (lf 106115557187757) (lf 9076870068535266394310) (lf 3359103)) (node (lf 125905692598437) (lf 13758931077) (lf 15906513073) (lf 139649252048936)) (node (lf 90673421238059478307651620) (lf 1728595) (lf 17114816747) (lf 14362894422)))) (node (node (node (node (lf 11074084997) (lf 123159530176596) (lf 11074084997) (lf 11074084997)) (lf 7449600047) (lf 103367511432038939215151126) (lf 1148555359906676926)) (node (lf 1482899) (lf 11437512784544503480342) (lf 53332690051161) (lf 3260747)) (node (lf 14966841503) (lf 34638576148527) (lf 1908905) (lf 1597575)) (node (lf 127005338427555) (lf 12175328519692063703106) (lf 2007251) (lf 13893009460))) (node (node (lf 1188959098322862084) (lf 35737416605713) (lf 6376104027) (lf 3260687)) (node (lf 10256777031044682629126) (lf 106115288703145) (lf 15369789603) (lf 3408225)) (node (lf 123708011454621) (lf 140200551866527) (lf 7315742765) (lf 12080873524)) (node (lf 92919941079177) (lf 14832771277) (lf 134705476960436) (lf 125356540198966))) (node (node (lf 647185) (lf 12953460905) (lf 6510321741) (lf 3522857)) (node (lf 1270064574955216914) (lf 9224227823600260169882) (lf 9003074085041039229092) (lf 3424627)) (node (lf 55528357437477) (lf 869299194036617376) (lf 17114718443) (lf 100066832859176)) (node (lf 129204227498147) (lf 1827023) (lf 7986815065) (lf 12885549120))) (node (node (lf 3288604689) (lf 12282388643) (lf 69825498701911) (lf 3424567)) (node (lf 8117414157133615939724) (lf 106115557138605) (lf 9076870068535266164902) (lf 3473791)) (node (lf 125906229502117) (lf 125908377247941) (lf 130857723101360) (lf 105564659515436)) (node (lf 95119232770189) (lf 14698586323) (lf 16846119099) (lf 15302418532))))) (node (node (node (node (node (lf 1106053) (lf 14362001487) (lf 1106053) (lf 1106053)) (lf 8707655931444491223180) (lf 51133264076883) (lf 2089087)) (node (lf 14026940553) (lf 1387141674136125476) (lf 140202833862875) (lf 3522875)) (node (lf 6375612447) (lf 864795044384964764) (lf 7047274537) (lf 11274616839)) (node (lf 8412526040113556504708) (lf 15503909063) (lf 974931) (lf 116559775957036))) (node (node (node (lf 13221798021) (lf 125358687682646) (lf 13221798021) (lf 13221798021)) (lf 11745452199) (lf 999917328870719638) (lf 3285391)) (node (lf 1286277) (lf 9076653869361651925158) (lf 123710025212113) (lf 3424597)) (node (lf 1297089471455674384) (lf 106115691405471) (lf 7449960491) (lf 14362001415)) (node (lf 8486322024707362447494) (lf 1794255) (lf 2023603) (lf 126455917625396))) (node (node (lf 11342585993) (lf 11879702701) (lf 16846135515) (lf 3195163)) (node (lf 14429905047) (lf 94905178124558541550665770) (lf 59930430972003) (lf 3457381)) (node (lf 2886000675) (lf 9371806279240076607646) (lf 15906726061) (lf 1597596)) (node (lf 6789194545579406164104) (lf 13758931085) (lf 974903) (lf 13087752250))) (node (node (lf 9961593105864873607174) (lf 3959857203) (lf 121510733455517) (lf 3244337)) (node (lf 981871590655615122) (lf 33539064504365) (lf 1892455) (lf 3375485)) (node (lf 99517145063587) (lf 1614019) (lf 131407411994799) (lf 11274936360)) (node (lf 1053937981860438178) (lf 14027432081) (lf 852056) (lf 125357211287616)))) (node (node (node (node (lf 1204359) (lf 15301640271) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 1531274456545771588) (lf 14093884496544365527102)) (node (lf 7674638256168252833928) (lf 169328817643556) (lf 140202833862815) (lf 3440961)) (node (lf 10805829783) (lf 35738356244511) (lf 128108608659625) (lf 12080021511)) (node (lf 88859811084653856798556166) (lf 1044949476048404616) (lf 1007667) (lf 126455380754476))) (node (node (node (lf 319495) (lf 126458870415456) (lf 319495) (lf 319495)) (lf 16040583343) (lf 9076798001593970114710) (lf 3514795)) (node (lf 1745029) (lf 9076653868811560468630) (lf 123709958095008) (lf 3424599)) (node (lf 15100813471) (lf 140200686117047) (lf 15906726059) (lf 15301640199)) (node (lf 57727112241189) (lf 1925339) (lf 1859795) (lf 12214362166))) (node (node (lf 86321394720901) (lf 106114751766697) (lf 14698569883) (lf 3293473)) (node (lf 10805764233) (lf 105015911211163) (lf 13134568226422340206628) (lf 3178861)) (node (lf 12013838499) (lf 1441187618913386528) (lf 15906480301) (lf 14362574934)) (node (lf 8560118009301034123400) (lf 8707854109071898083468) (lf 7986798647) (lf 117660227125306))) (node (node (lf 1302663) (lf 3691405347) (lf 121510330736797) (lf 3391797)) (node (lf 12684861595) (lf 4362575925) (lf 108203214755541699262988326) (lf 3473789)) (node (lf 125906229436579) (lf 1613893) (lf 16040960177) (lf 123156577386536)) (node (lf 26941055131685) (lf 15101206673) (lf 1007707) (lf 14227767363)))) (node (node (node (node (lf 1597603) (lf 17046683727) (lf 1597603) (lf 1597603)) (lf 7449468971) (lf 1761367) (lf 1148555360443678942)) (node (lf 1466515) (lf 11437512784544503578662) (lf 9371954918371161129118) (lf 3162443)) (node (lf 14966579355) (lf 69823350956087) (lf 1908965) (lf 12482723847)) (node (lf 100617059377319) (lf 647245) (lf 2023669) (lf 105565196386356))) (node (node (node (lf 1368199) (lf 139653412798566) (lf 1368199) (lf 1368199)) (lf 35737416622121) (lf 6510288981) (lf 3162383)) (node (lf 954862087519223940) (lf 106115288719529) (lf 6913040483) (lf 3211615)) (node (lf 15100813469) (lf 105015911309471) (lf 9224444023324234498218) (lf 17046757502)) (node (lf 10920940888539839889416) (lf 6241755205) (lf 16443547861) (lf 116560447045686))) (node (node (lf 112711552966797) (lf 12953460909) (lf 6510321755) (lf 3375401)) (node (lf 1515657) (lf 9224227824150620029082) (lf 134706081079493) (lf 3482023)) (node (lf 1351717) (lf 869299194305118384) (lf 69826438291503) (lf 17046929534)) (node (lf 102816082665643) (lf 909391) (lf 16577781975) (lf 139650460008506))) (node (node (lf 927837191354318982) (lf 12148170915) (lf 1008927826794610844) (lf 3522869)) (node (lf 14832378013) (lf 106115557187741) (lf 9076870068535266394278) (lf 3383707)) (node (lf 99517145063557) (lf 15369674949) (lf 130857723298000) (lf 98967589650476)) (node (lf 97318390292645) (lf 5839167571) (lf 17114816731) (lf 15033172035)))) (node (node (node (node (lf 13221568645) (lf 125358553464916) (lf 13221568645) (lf 13221568645)) (lf 11879702699) (lf 135804653068487) (lf 1148553160883421374)) (node (lf 1745043) (lf 101717107957927) (lf 53332690018337) (lf 3342667)) (node (lf 8191210140627843104918) (lf 69823216705591) (lf 1925227) (lf 1105999)) (node (lf 127005875298467) (lf 1695949) (lf 2007219) (lf 116560312827956))) (node (node (lf 9731907717) (lf 35737416572945) (lf 6241869851) (lf 3293455)) (node (lf 12282159251) (lf 12953526453) (lf 15772475619) (lf 3490145)) (node (lf 12953329809) (lf 140200551833775) (lf 7315693613) (lf 12215091254)) (node (lf 128104447402149) (lf 15906513101) (lf 2023543) (lf 126456051843126))) (node (node (lf 385031) (lf 11879653521) (lf 6241820749) (lf 3195179)) (node (lf 102815008792731) (lf 1548349) (lf 8707908163813707907236) (lf 3252619)) (node (lf 55528894308389) (lf 869298094524989600) (lf 17114718439) (lf 102265856147496)) (node (lf 129205167038635) (lf 1958095) (lf 7919698008) (lf 13893107776))) (node (node (lf 5436088337) (lf 12282388627) (lf 69825364451415) (lf 3522871)) (node (lf 1302559) (lf 106115557138589) (lf 9076870067985174806694) (lf 3506559)) (node (lf 125905692565637) (lf 125908377182341) (lf 130857454665904) (lf 11543273516)) (node (lf 130303739125901) (lf 14698602707) (lf 208915397443644) (lf 15436636262))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20e605681670031 0x105241dc291013a 0x10d440d883d86ee 0x206c21a881c907f) (w 0xeb61d680189083 0x73a421c14d03ce 0xec2422c5130336 0x822423c5f50bee)) (q (w 0x1792424c2fb059e 0x1b8c332484b8a02 0x199603382410c6e 0x1da426c6eb0cdd) (w 0x140c2f0484f87e6 0xfcc12f857e90a3 0x21562f885fe90a7 0x11d242bc62b0ce1))) (q (q (w 0x1bac3524859875e 0x1a46318869090b7 0x1b1a42ec2650511 0x2186339885f8dae) (w 0x1600286250c45 0x19e2311c4370bc9 0xa5c34586258dee 0x1b2e37b86ca90c7)) (q (w 0x1ba2432c3f30961 0x219e34686e98dd6 0x11a41d84869869a 0x5340f5486b88c6) (w 0xa220f5c20d0412 0x18bc354486d84ce 0x21c642b86ec90df 0x73a439c15f050d)))) (q (q (q (w 0x137243ac25f008e 0x5f426e48778a9a 0xb0c0e448798a9a 0x1da43ec25d10f7) (w 0x6a243fc131028a 0x58c143488182a2 0x23a442c2f31107 0x56c143488780a2)) (q (w 0x19c31486409113 0x222e028820c8c53 0x1da446c6d90b29 0x21bc33a488f8282) (w 0x1324143840b10df 0x1804302858f0996 0xa1c266840a8993 0x1bb431586710d4e))) (q (q (w 0xfec21244c98992 0x22463188676899b 0x224e23684650761 0x1aba44ac6f70d15) (w 0x225e37d86af8dc2 0x1bec33ec6e10cf9 0x226e25c84f69133 0x182244ec27f0031)) (q (w 0x9dc00c489f88f2 0x143c27b48a184f2 0x1bdc37a48a38972 0x18c6318867e914b) (w 0x10aa33fc8950de9 0x1bac35e489587f6 0x1afe36086be914f 0xe7431c86e50d31))))) (q (q (q (q (w 0x1b8c32148a980ce 0x22ae12e857e8c87 0x146c16081790399 0xafc1608760915b) (w 0x1d840a1876e915f 0x22ce0a180d89163 0x22d63f381431059 0x62362c6e10d89)) (q (w 0xfb425a48b7813e 0x1c9440280769173 0x22f621985e29177 0x6245fc3ed0725) (w 0x213434647f18fe2 0x230e28d81ca9183 0x9743be48c582ea 0x229c35248c784a6))) (q (q (w 0x229e2e984288d4b 0x22da464c3ed0b01 0x27400c48cb897a 0xdb427048cd897a) (w 0xb0441d48cf86ce 0x1b0e37586c29077 0x1382468c24900ed 0x198a469c3771196)) (q (w 0xf6c1c946638dae 0x18b433948d587b2 0x236619582a491af 0x88c46dc11100ed) (w 0x64c13e82a491bb 0x23862d382ac91bf 0x65c46cc8d90656 0xc9e193807691c7)))) (q (q (q (w 0xe42472c86109a1 0x239e00c836706d2 0xcbc474c5d50c31 0x23b6132828a91d7) (w 0x23be0c9827d0555 0x23c62db837709c1 0x1882479c6d70ddd 0x163430048f589e6)) (q (w 0x17c4300458d881e 0x4442fe82dc91ef 0xc0c1ed80770762 0xdcc2ba85450726) (w 0x20ec27084dd02a2 0x5e445088cd0032 0x36445682210b72 0x16e40bc88cf013a))) (q (q (w 0x15ec26c83948607 0x64c00c457587da 0x22862db88d29077 0x23364508169116d) (w 0x233e2f5853f0bfd 0x234e1c385d70855 0x73c0e8822d0ae9 0xe4c1ed80770496)) (q (w 0x66c0e6457587da 0x17541a082a891f3 0x5c412981d091f7 0x23fe29c857a91fb) (w 0x136a480c8c1051d 0x171c2f049038972 0x241e0b481cc920b 0x242614182810031)))))) (q (q (q (q (q (w 0x742485c13701b1 0x1da486c25302ea 0x64c155490f832e 0x244e19182a89223) (w 0x24560e7814b03a1 0x245e198833300ed 0x1dea48cc8a50dcd 0x178a48dc2ed05c2)) (q (w 0x4dc45c491d8b8a 0x233628d88cc923f 0x1812490c4350bc5 0xa92491c2f10a7e) (w 0x1832492c197066a 0xaa2319c6330dea 0x90c03b49278672 0x24a628085e08487))) (q (q (w 0xc9a495c47d0c19 0x38c1d84327864a 0x24be0ed82da925b 0x1da498c4370bc5) (w 0x9f444e493381be 0x24d61f684ac913b 0x24de19d833d00ed 0x73a49cc5c70bc5)) (q (w 0x7fc07e493b8a3a 0x24f619a82d483ff 0x137249fc6990739 0xddc26d4941897a) (w 0x24ce0eb89329287 0xb5a0ebc1d71279 0x75c03b80df066e 0x24f6246807683af)))) (q (q (q (w 0x16324a2c58f0c01 0x18ac31786ed0d52 0x1a9a2c6c6710cea 0x103c376862f8dc2) (w 0xa342c785930c02 0x4dc3f2428d8b1a 0x92c2bf4593826a 0x218414346758ac6)) (q (w 0x1832268c4d10d53 0xb1a430c5890b1e 0x160c30749478be6 0xfdc20e460f8c22) (w 0x234c2d784fa8c23 0x1b843764949870e 0x25362f585fe9297 0x133a4a7c5150711))) (q (q (w 0xb841434951896e 0xe1c215495384ce 0x1cfc3a683fb018e 0x171c21b87550e9e) (w 0x179c2df85c30b8a 0x89403b49558bc2 0xe1c21649578112 0x1da4adc0c712b3)) (q (w 0x93403b495d87e2 0xdc420a495f84c2 0x16642d5884708d2 0x258e1f684aa92c3) (w 0x1d5c2df848b12b5 0x1d3c2e187550b82 0x17842e3873f0b8a 0x256c4aa875092b7))))) (q (q (q (q (w 0x256e1f8857e92ab 0x259627a85a90c31 0x259e2af819b09ed 0x66c3a985090e71) (w 0xe1c27a84fd0972 0x1d543a7873f0abe 0x170c2e285c70eae 0x25a628085bf0b82)) (q (w 0x25ae02183790721 0x1ce445085090ea5 0x130427d81950296 0x234c060896b0032) (w 0x1d1c38283870bae 0x2332450c3fb0a02 0x140c39c8753015e 0x1d3c45087550a0e))) (q (q (w 0x178c21b84350e9a 0x25543a3870512d2 0x233625d84da9143 0x1054435896d8a8a) (w 0x25be1fd85b706ee 0x1cf439d82f30519 0x13740ab817902ea 0x1d1c3a5896f0e9a)) (q (w 0xfb4026839506de 0xa22146c4550ea2 0x1cf417982650b1a 0x10a42ed873f013a) (w 0x97c181458d8182 0x2dc16089151166 0xdbc39d858d0032 0xdec3a5896f0e9a)))) (q (q (q (w 0x1d1c1f6804d072a 0x34425943038e0a 0x108c2da8153039a 0x11242c680190606) (w 0x11d439d8443088e 0x1154146854d09b2 0x1d2c4b7874d0e0a 0xdcc1b783930e8e)) (q (w 0xfb4026839506f6 0x1214255428d8ea2 0x5a426e85450762 0x108e275860a8607) (w 0x16042c6c24b00ed 0x14c42da48b38282 0x3640e180970af6 0xec42a284dd1166))) (q (q (w 0x258c2468485083e 0xa3418180190182 0xe4c3a587470e0a 0x1341ca837b06e6) (w 0x25e280875107da 0xec406084850851 0x168c25e84bb0032 0x50406885748387)) (q (w 0x10a406284b3009a 0x12d2146c3ed0e0a 0x123424288b308ea 0x25c2cb84d7051a) (w 0x1d2c4b787050386 0xe541bd83730e8e 0x14043a883ed009a 0x15140b484dc812f))))))) (q (q (q (q (q (q (w 0xffc20083b10032 0xdec04b859d0b5e 0x1c14026839506e6 0x1ce4280874b0e8e) (w 0xfb428187530a0e 0xddc3a640978ea2 0x1d3c1c48433071a 0x140c3a983ed012e)) (q (w 0x1d2c3a387050eaa 0x105204bc7510a02 0x151443583b107fa 0x16dc1bb84db0a96) (w 0x21c44a641c38972 0x1cf413282f3110a 0x151c0aa873b1072 0x1d1c38285390a5e))) (q (q (w 0x17643ab873f0aee 0x65427b85a70ba2 0x156c3a387050032 0xc0e18b834a851b) (w 0xa363a9809f0519 0x1d1c3828195116d 0x994058873c883f 0x1bd430684190532)) (q (w 0x94c39d44d78cf2 0x23b40ab81630396 0x14c633680b10e7a 0x135a2bac1430969) (w 0x17ac18b85310dee 0x15d43a1841f0ea6 0xe541bc828d10d6 0x1d343a381c3009a)))) (q (q (q (w 0x1d441f6874b0866 0x2584243861689af 0x1da298c5d10abe 0x158412f85758186) (w 0x227427b81cf0556 0x135c39f85d90576 0xec420f85310eae 0xdc41bc81c3051a)) (q (w 0x1d441f6804d072a 0x1d1c3a584330e9a 0x130445b428d8e0a 0x1341ca8379051a) (w 0x70c3a985090e72 0x1d2c3a3870507da 0x25c2ee87510a02 0x10920e1c4330e9a))) (q (q (w 0xdc6242828d87fe 0x1d4c284804d0e71 0x12fc27a441f86e6 0xdc420f83b10ab6) (w 0x175c1f6838d0726 0x25c0e1874f070e 0x1d44280874b0e8e 0x70e2e085e2812f)) (q (w 0x178a20fc5bf0bc5 0x25a42f144d78b86 0x14c64aa88a1012e 0x257c199848f0c3d) (w 0x17762af85d10afe 0x123441cc0c50851 0x2286245861690d7 0x12e41bb850d09c1))))) (q (q (q (q (w 0x5fc0b680189167 0x44c0448076916f 0x25560bd81cc91db 0x4fc12d82c306b9) (w 0x25422480e692c3 0xf2429783b0812b 0x25a617982868a5f 0x6d24b7c6f70d55)) (q (w 0x17fa4b8c505031a 0x25d626789738b16 0x176c41084331051 0x63414b49778bb2) (w 0x143427d45cf8b9e 0x25e625c85d7070e 0x22724bdc0c70555 0x31c15580d90036))) (q (q (w 0x223e097888e92fb 0xb9e17382671111 0x25fe301858b099d 0x18ac31686ed0d8e) (w 0x1382315c6710ce6 0x22dc26f498186f6 0x189c34e49838a9a 0xd2a313c6b5073a)) (q (w 0x64c153469d85c6 0x261606388d28d6b 0x170c2e388370f82 0x262628e8580930f) (w 0x24724c5c0cf038d 0x23944a9491d8866 0x31c15d82a891cb 0x166428d84dc931b)))) (q (q (q (w 0x170c41b498f8b52 0x264e06382a89323 0x19624cac0c70855 0x171c2f249978d86) (w 0x1a6e34d839c9333 0xaaa4cdc5c70f81 0x2a43ab499d8192 0x268628584dc933f)) (q (w 0x268e0bc82bd0521 0xdcc4d2c51709b5 0x26a62e285e4934f 0x17924d5c19b054d) (w 0x1b8c31b49ad8a06 0xf861f080670d42 0x3a2316c62d0cb5 0x2ac3ab46a1822e))) (q (q (w 0x23ce47986c6935f 0x26c612a824500ed 0x21b232dc8d70cb5 0x9944b4486d85d2) (w 0x268e2dc89a291af 0xdc427a84bf0761 0x1341c849b3870e 0x23ce47984ce936b)) (q (w 0x26de2c785910c06 0x29c4dcc09b0031 0x23da4ddc04d122a 0x12a424b48f785d2) (w 0x236a4dec1130886 0x236e15582a90456 0xa224dfc2650535 0x133a4e0c26705c2)))))) (q (q (q (q (q (w 0x12dc2828971132e 0x270e0c482ae932f 0xe724e2c5390c09 0xbbc3f549c78d3e) (w 0x21be437840c9393 0xffc24b49cb8512 0x238a4e6c42b085a 0x157c27a48e3856e)) (q (w 0x1341ca49cf8ba2 0x274e02681ce93a3 0x73a4eac5eb0c19 0x158427b49d78546) (w 0x165c2cd819913b3 0x27760ed815493b7 0x277e0b281db0405 0x10a24f0c53303cd))) (q (q (w 0xe524f1c0b908f2 0x16242f149e586de 0x19c44a5860093cf 0x178c144858313d3) (w 0x1c6403b49eb93ce 0x27b612e835c8e33 0xa224f7c4b9139d 0x161c4e549f193d2)) (q (w 0x141c41749cb8b12 0x15dc12e855f0ede 0x25524f9c5010b02 0xa9c44e8955808a) (w 0x12524fac50f0336 0x31c061861b0886 0x175415382ad0b5a 0x27e607c830493ef)))) (q (q (q (w 0x4b4154835904f6 0x27dc0cb80770186 0xb0c19785d512c2 0x11dc1d1847293ef) (w 0x11cc09a89ec88e7 0xd7a23bc2c3080a 0x1dc12d89fb81f2 0xb0c23b83310666)) (q (w 0x11cc09a880d0e5a 0x142c44d4477880a 0x1744416889b8abe 0x180c0c4882f0a7e) (w 0x19e437682970b9e 0x19b433886f70dc2 0x9b42f882e70b8e 0xca419787d10f76))) (q (q (w 0x226a4fec2f30612 0x62444dc82f0ba2 0xd624ffc2970b9e 0x11cc09a8a0181f2) (w 0x11dc3b789fd080a 0x12e427a4a0388aa 0x6240c6889a940b 0x10cc4f985e49137)) (q (w 0x124c2388825077a 0x47a503c4050886 0x11cc09a8a0701e2 0x226c14d80b9080a) (w 0x15e2078c5c704ca 0x281e03b85630a2e 0x23c4f9803b036d 0xe7421d8471077a))))) (q (q (q (q (w 0x19c32086890d3e 0x1f4418e8a0700f2 0x257c1ad82f701f6 0x14e42a0853d01e2) (w 0x1cb440587f70e56 0x10142398135101a 0x1bac32c845513fa 0x226c14d810d0cde)) (q (w 0x1bdc33c85c713fe 0x9940ad88d70cda 0x1dbc50182b90f76 0x74c16c40f188ee) (w 0x8c44af81f501be 0x17c43e882f706b6 0x203439686030bd2 0x14fc078882c863b))) (q (q (w 0x11cc09a82f3063a 0x1bb422a89fd080a 0x235c33886e10cc2 0x56c50182b90f76) (w 0x3c63f284770ede 0x1bb42f185830c01 0x222418ec6710dc2 0xa1a23bc2f313ce)) (q (w 0x11c218ec9e7063a 0x137a320c3a10756 0x179a272c4e50b36 0x58c18e4661886e) (w 0x1a7e17987e70cdf 0x19be21b82f30cdd 0x20444fb89390f79 0xa1433787710e62)))) (q (q (q (w 0x115421b847703da 0x115407884370d3e 0x1a7e09a84728cdf 0x226e1ef83d90afd) (w 0x279e161825d13f5 0xcbc4f9c9390eb9 0x11dc15c89f293ef 0x279c4fb8a01086e)) (q (w 0x10dc23b84730d3e 0x227234fc40508aa 0xd0406182a9014e 0xaec12f824b00ee) (w 0x135c3f449e78baa 0x135e15d871b13ea 0x26c02389150031 0xcfc1a08077014e))) (q (q (w 0x146438d87df09ae 0x10dc4f385d50576 0x271226bc71b0fbe 0x24e43d649c58dda) (w 0x19bc34f876109ae 0x3c421b84770c82 0x3c622a840508e6 0x137425385970c2d)) (q (w 0x14642a284bb0aee 0x235c44281570fce 0xec42ae884704ca 0x1f7c3ed846d08ca) (w 0x15141f6857689af 0x134a337c5010aba 0x162c1f6804d13ca 0x1f9c0b1853f0c06)))))))) (q (q (q (q (q (q (q (w 0x19be17985010cde 0x1a7e1f6848b0965 0x19bc2f284330fc6 0x1b8436b86ed0d8e) (w 0xec426b86710ce6 0x11542368465026e 0x171c3ef87db01e2 0x19be1d2885889af)) (q (w 0x1d0a363c51d13a1 0x27e226bc7ad09ae 0xb0c1ae835f0652 0x211c236830490b3) (w 0x168430e49d18bf2 0x15741d8461d8c3e 0x50c42c461f8792 0x7b414284d704ba))) (q (q (w 0x1ca403b44d781e2 0x12cc1ee848b091e 0xcc06c48598866 0xf742478077006a) (w 0x245c30d49e58966 0x27ce062807693cf 0x236a4fac0c701b1 0x36421481410b66)) (q (w 0x1f8c026848b018e 0x1f7c15d85d50866 0xcfc30d49f98e36 0xfcc1f48077108e) (w 0x1aac20e84790966 0xfdc20686a30dee 0x2e406380c30fc6 0x1f7c3ed85d501b2)))) (q (q (q (w 0xd0403b43e98e36 0x2fc41d440d867e 0x227420682a9054e 0xaec2ea80470082) (w 0x1dc06182a8883b 0x187430d85630b5a 0xfa2351c5d5081a 0x1c6c20e82bb08aa)) (q (w 0x1a8a1f4c7db0fbe 0xaec1f484a90282 0xfa64fc871b0fbe 0x66c21485b30555) (w 0x1f8c3f4848b018e 0x17541f485c50b86 0xcbc4f643e98576 0xfa615d83e90286))) (q (q (w 0x135a20ec25b11a1 0x79a1f4c0f107d2 0x2dc13d82dd0016 0x24c182866f012a) (w 0x279404280d901f2 0x1864253848f044a 0xd641ae85d50c36 0x25619782b90286)) (q (w 0xa144e8871d12bd 0xf7430e40b783da 0xaa406180b707be 0xd741ac80950b5a) (w 0xa140a182b9065e 0x2562ea81ed080a 0x180c29f89a50fcd 0xb9c33886e10dda))))) (q (q (q (q (w 0x211c3e183c30792 0x16a42cc85e90bf2 0x1f7c3ed82f308aa 0x1d0a05bc3e90ec2) (w 0x1f6c2ae83b108da 0x186c30c84430fbe 0x3c404a80b70baa 0x15dc2af87e881f3)) (q (w 0x12ca182c5010a0e 0x145c2bb44d78c2a 0x1f9c1f984d70d47 0x1bb430185390a7e) (w 0x17c417386710dc2 0xce4206888f0f86 0xbcc22a80f9067e 0x2543b0871b0fbe))) (q (q (w 0x223a04ac3e901e2 0x186c2598617045e 0x1f8c1f685d30916 0x3e638d87df0866) (w 0xf242a284430761 0x17442af83050c2e 0x141c3f387e907da 0x171c07c85e50a12)) (q (w 0x1f7c3b087ad016e 0x2541f480f10fb6 0xcc01c8392816f 0x50c259848f12be) (w 0x245c247861c81f3 0x3e42bf430592be 0xf7425944d78a02 0x187226bc14309ae)))) (q (q (q (w 0xfb426b46ab922e 0xd9c1b4838c89af 0x110c1e483b11077 0xfb407c84b30b02) (w 0x50c26b83df0aba 0x17c43e344d78a02 0xec41ad860305ee 0x185429c83c908ea)) (q (w 0x3e425985810886 0xf7c0a1845507da 0x224c39c489d8aba 0x16ac30b48d18eca) (w 0x27461328888934b 0x17741f984a70d55 0xe427e45dd8abe 0x154c2bb46ab806e))) (q (q (w 0x17741cf83d90752 0x27962af85d10d56 0x27e60b1815b0ee1 0xa1a4fdc53f0c55) (w 0x273a4fec9b70c56 0x27942ee84b907b6 0x17442af85110d56 0x187418485ce8bbb)) (q (w 0xf743da8769102a 0xfb407c46ab87be 0x279444e857e93cb 0x209a355c6ab07da) (w 0x170c24585e50866 0x27ec45a88330966 0x19e437686ab0a2e 0x19b433886f70dc2)))))) (q (q (q (q (q (w 0x126c22a8405050e 0x17741f682f309ae 0x3c405b83e9012a 0x110c30f44d783da) (w 0x3e4259857f0b02 0x1da43b288b10a2e 0xfb424d815b13f2 0xd6c17b873e81f3)) (q (w 0xca4259848f12be 0x1ed438a87ab0286 0x3e426b826504ce 0x2dc04a83e907da) (w 0x211c4f3409581e2 0x122c25983bd07de 0xcac03b40b78ba6 0x155444f40f1865a))) (q (q (w 0x12e427a842d01f3 0xe32195c5d7070e 0x10b21f4c3c3077a 0x129c1f7856713e6) (w 0xfa41c989b30762 0x135e2eb838706e2 0x26422b3c04d01b1 0x110c21245dd8b82)) (q (w 0xfa4238861f888a 0x182a33cc5d7070e 0x11ca355c3090aaa 0x1db244ec1350286) (w 0x9341308709127a 0x26ea44fc3dd04ba 0x1cb43b7851d04ba 0xec2458c4730c82)))) (q (q (q (w 0x15fc2c083c90a52 0x2646246895e916b 0x26ce1ee88290e6a 0x25a4ddc5eb13d1) (w 0x209a04bc43708da 0x15dc2a287311322 0x26cc04b83b10ab6 0xfb42198501116a)) (q (w 0x1424283844307ba 0x110c41d88b5113e 0x14041f684b307ba 0xb0c3b740978866) (w 0x227e41785071162 0x10cc04b88250cf2 0x17842f18501086e 0x24f204bc405113a))) (q (q (w 0x25f421680490342 0xe1c06384d70572 0x1f04288889d0cf2 0x206440087371056) (w 0x17042e285c70bba 0x101404b88b18b7e 0xa9c061890e812f 0xf2426f490f8552)) (q (w 0x31c21444df8786 0x16541fa83f70fc6 0x1834305847909d2 0x10a44de80d889d3) (w 0xfd41fb87e3018e 0x24f615d804d0fbe 0x1b1c49e836f081d 0x1f943f183ed0bb6))))) (q (q (q (q (w 0x70c22a84370866 0x180437686e10d4e 0x11543f582f30bd6 0xcaa207c095012e) (w 0x1f8c3f387e9018e 0x10cc28085090a0e 0x103c3b081c30bc2 0x1b9c37b86f50b82)) (q (w 0x115417985eb0c02 0x103e04a80970fd6 0x19dc207885d0f59 0x17ac30086f30d26) (w 0xbcc04a80970fd6 0x15342c0409588aa 0x231c3f383ed012f 0x13426b87e90a06))) (q (q (w 0x10dc21987e50fc6 0x1df438d87df0fb6 0x171c2f18501012a 0x304214440f8f5a) (w 0x3cc48482da89af 0x17ec1d846c780aa 0x1eb42078904927b 0x25c432d828a881f)) (q (w 0x264632d81b492fb 0x14da4d9c4371271 0x137400c859903ba 0x15344c188b706f6) (w 0x13740fb853683bb 0x68c27b85970b42 0x15ec12381dd0026 0x11c41d883ed0ab6)))) (q (q (q (w 0x68a0eec4b90a9a 0x7de2bd84f7048e 0x68c4bc88bd0fc5 0x5b42cb81f70ac2) (w 0xf0c1de84df09b6 0x153428085c70e36 0x1fa425c80950efa 0x241428487e70a0e)) (q (w 0x7de20787610f5a 0x1f8c2eb83870849 0x111422185e30866 0x1f6c20281f703ba) (w 0x14042e3871b0fbe 0x14243f385070fd2 0x103c3b087ad120a 0xd6a0eec0950efa))) (q (q (w 0x7de48b8077048a 0x1872207c2c306bd 0x51443f89170ac6 0x151c2be44458952) (w 0x212c45a44a98aba 0x1d2c09e84b289bf 0x1d3a3a5c3ed07ba 0x12a44498445016e)) (q (w 0x2162425c25707da 0x10140348071113a 0x12cc24587f490b3 0x21641f684451096) (w 0x1e0426f484b8866 0x98418244df8f0a 0x1194449855d09be 0xfb43c2870d0f02))))))) (q (q (q (q (q (q (w 0x2dc3c484330e76 0x1ec4449873e816f 0xfb412b84a90e96 0x14442af857e860b) (w 0x1f1c449874089bf 0x2166194835a8f8f 0x212c2f1498385ea 0xfb43a583050b8e)) (q (w 0x11142e380b6860b 0x1e0438687850ef2 0x24a445a40b7860a 0x12cc221848d12be) (w 0x70c2198789113a 0x1e0438687850b82 0x2dc1f684050f22 0xe061b38380860b))) (q (q (w 0x11d2425c2c303a1 0xf2e04783cb00a2 0x24a441dc83b1169 0x227445884b30886) (w 0x15f245ac25707da 0x1d2c45a49bd8a9e 0x2de20280b7060a 0x1ee2182c3f1110d)) (q (w 0x11c2443c5c50b8e 0xb5a1d3c39f074e 0x822224c4470892 0x252c47b48b59266) (w 0x10dc21988249267 0x227a4f2c5e31297 0x10142f185e1086e 0x227c2888678913f)))) (q (q (q (w 0xe9c48b88b113ca 0xc041ad8679880a 0x11cc44e8257060a 0x26cc38a489f880a) (w 0x227e05b889f0e5a 0x22c63bc89b30f15 0xd6a44fc0b7113e 0x11cc4f2c2570602)) (q (w 0x12433c8405113a 0x22c405b889f0066 0x17044cd40b7816e 0xb642d682d288e7) (w 0xb662af896485a7 0x18f233cc9390ef1 0x175c4ac463d8da6 0x22c62f58600913f))) (q (q (w 0x109e21385a50859 0x10b61ee83d90965 0x1696062848d084d 0xd1a4acc5650c31) (w 0x7724b2c06d00d6 0x139205bc095016e 0x192a0eec54d02ea 0x266e03386370dc6)) (q (w 0x14044f3c54d09c9 0x3de07b835a93d3 0x169c14089e10c31 0x257c06f82d305ae) (w 0x17e419482f7049a 0x82417d86c693c3 0x1b1e44981df0bf6 0x2162254c3f30951))))) (q (q (q (q (w 0x1e4242cc2f713c2 0x741e549e18386 0x11c41068019077a 0x76c29780eb01c2) (w 0xb5c224825900a2 0x17e419c81d705aa 0xe9c320827b05f6 0xf2e1b789e681d7)) (q (w 0x1404264840b0fce 0xc742f3858702ae 0xba413384370bc6 0x23dc37686e10d4e) (w 0x115407587c3063b 0x1f9438d8405016e 0x170449887e481d7 0x1fa2075c0eb0fd6))) (q (q (w 0x76c00c4449870e 0x138e2cc84e28993 0x16242c3886f0515 0xc8c07b452f8bc6) (w 0x27aa07bc2570602 0x178c2e087d705d2 0xd6a320c455065e 0xc043208405113a)) (q (w 0x12407840f781ee 0x164c15c835501b2 0x3dc21b894b018e 0x3ac1808405074e) (w 0x157c27e40f7816e 0x1cdc2f387350a02 0x178c0e185bf0b86 0xdc01c872d086e)))) (q (q (q (w 0xe9c12b80f6874f 0x12a420640eb81d6 0x74c0ab820481ef 0x1a0433b82c7050e) (w 0x1b9c37986f70d26 0x99c2f882e911ee 0x1f6c22a86c70f86 0x81a1d3c71b0fbe)) (q (w 0xb1c14381d302ae 0x1bdc34986810cee 0x1f0c37386f304ce 0xb7c17d80fb0c02) (w 0x3dc3f583a70bd6 0x224c38d84550a8e 0x2dc18487df0fb6 0x129c2be43a781d6))) (q (q (w 0x14cc03b80c3023e 0x4dc02880f303b2 0xa1c0ab820d040a 0x1b1c3e182e904ce) (w 0x1f6c44985470e36 0x157430c40f38fbe 0x1fac2ea8847023f 0x1f0c499867083b3)) (q (w 0x1c6c22a86c701e6 0x1f7c3ed88930a8e 0x14041f6857a81e7 0x1faa254c5c10bc2) (w 0x14cc29a84a911d2 0x19dc1438157040e 0x99c47b86f30d26 0xb7c17d80fb0f86)))))) (q (q (q (q (q (w 0x2dc22a854701e6 0x3ac3ef87db1126 0x77c16a40f3874e 0x3ee13d82fb0bf6) (w 0x109c2f084e90891 0x1f8c36c86f50bb6 0x178c37384330dee 0x17043e188f704ce)) (q (w 0xcdc08e81190bd6 0x115420680770fd6 0xc2438d87df016e 0xe9e079822304b2) (w 0x141c3f1832b0fd1 0x70c2f084330a02 0x1f9c06181d90b82 0x1bd433b828702be))) (q (q (w 0x1b9c37986f70d26 0x91c3b088f700ee 0x25422a88c704b2 0x99c079871b08da) (w 0x3ec3e182e90be2 0x1f7c3ed8893074e 0xd7a079c0b701d6 0x4f418080fb8572)) (q (w 0xe9e3e5871883b3 0x762224c0c7084d 0x2dc07580f304ae 0x3ce2d682a881d7) (w 0x76622384430c35 0x32e2ed80cb0551 0x752075c0eb0a61 0x191c32f80dd0006)))) (q (q (q (w 0x110403386390dca 0x275429382170216 0x1bd44a382c90c16 0x23dc37386f70d02) (w 0x17ac2e0826705d2 0x3c43c8877b00f2 0x1c2c184832f0646 0xe3c2870d0f06)) (q (w 0x101444e82b91401 0x1df439d84550006 0xe04a80b701d6 0x2563f285931171) (w 0x2de33486d30c99 0x25600189b30129 0xbec07e82cf0405 0x1a6437286d081d7))) (q (q (w 0x1eb2085c39d0ab2 0xfcc25a4095812a 0x85e024830483ab 0x81402a81db1371) (w 0xb52182c2fb041a 0x7fc16944418bf6 0x153c2a383b101c6 0x38c49e41ff85f6)) (q (w 0x12a648482d305aa 0x82404d80a70991 0x3f2264c2fb00a2 0x12a2274c2fb116a) (w 0x13a402b805503fa 0x7fc17d83050992 0x964123807683fb 0x7ec02a84a883ff))))) (q (q (q (q (w 0x22320fdc2fb00ae 0x37c0ff42478dee 0x258a254c0fd060b 0x2543a144e98916) (w 0x153c2a3892c812b 0x1dc02884c901fa 0xbec0fe8335066e 0x1f7c3ed80030e86)) (q (w 0x1faa0fec0950e36 0x10dc0eb85f90386 0x1f7c17d85930266 0x2543a1827b0e36) (w 0x116c18e41fd83fa 0x18544de83b0863b 0xd0c07b8865090e 0x3de036806b07e6))) (q (q (w 0x24d433684790c65 0x10343f585c110da 0x1f7c3ed800301ee 0x1f942f880950e36) (w 0xc240fe87c3063a 0x1a4c33b886c81ef 0xaba264c8f70de6 0x109c2d985ab11ea)) (q (w 0x1fa4063848b114e 0x17142e187eb0fc6 0x150a299c5bf0b82 0xe7434b86e30d9e) (w 0x17fc29184c7073b 0x1b6437685950bc2 0x19b433886f70dc2 0x117c2f1840710da)))) (q (q (q (w 0x99c3ee87d908b2 0x14cc26482e90be2 0x1f9404a81ed01ee 0x3de0fe87c3063a) (w 0x132618e85930e85 0x3de0fe87c301ee 0x8220fec0c90551 0xcdc0ff45238a9e)) (q (w 0x3dc04a871b0fbe 0x14cc18e87c28a67 0xd061a081fe8a6b 0xc1a1811d095d) (w 0x1c6c3ef83410446 0x1f9429980f7012a 0x12f40aa42238a6a 0x3dc0fd84a88683))) (q (q (w 0x1f7c00182fb0e36 0x22e20fdc7db0446 0x1f0c18e87e50006 0xaba0fdc74303f6) (w 0x8842d082a701a2 0x9ec17d81d7066a 0x132409487c300ee 0x22404a871b0fbe)) (q (w 0x237204ac0f703f6 0x2543a140d18112 0x116c21b852e812b 0x22dc284882c81ef) (w 0x1eec3fc876f120a 0x103c07b81d503f7 0x144075809b02ae 0x1f4a075c301064e))))))))) (q (q (q (q (q (q (q (q (w 0x27ac0af82e90a9a 0x116c21b80f713ee 0x88e37b868083ab 0xba443682c90cda) (w 0x1eec3e882650be2 0x7ac20781d5095e 0x36c07483af089a 0x1441a380fd0136)) (q (w 0xc24180806d00d6 0xc0420741d581d6 0xc76239893083d7 0x7ec16381d30409) (w 0x19b437b809b0d02 0xba43dd826510da 0x1a4c34341fb8fa2 0x1b8437685fe868f))) (q (q (w 0x21b40fd86710a72 0x20c43e885eb05d2 0x3ac1848301063a 0x2540f581d5122e) (w 0x3ae00188b90006 0xd6a0eac5091209 0x3ec04a830101d6 0x2032075c0950602)) (q (w 0xf744d980fb895a 0x10dc07d41eb87b2 0xd5419788190386 0xf640f587b50572) (w 0xc0400180eb07ba 0x18f40334095812a 0x3ee1c389b481d7 0x7ae2eb838709e9)))) (q (q (q (w 0xd7204ac0950a61 0xf7c2b541fb865e 0xe261b48388863b 0x126224ac3dd0929) (w 0xf7424b449987ba 0x12a64a58840892f 0x68a0d4c0370351 0xdc0d241a3806e)) (q (w 0x69e01b81a6834b 0x23b2264c2271101 0x16dc459452f87ba 0x14d61ef89568a67) (w 0x21e22a1c51313b5 0xb405e456b8b72 0xc60188384817b 0x120a01ec02b0079))) (q (q (w 0xf5c2ac438587aa 0x63e017818e8907 0x24322acc04d1159 0x9ec49245938a32) (w 0x18ce1b4894e8b43 0x1f1a31cc50312a1 0x50c45c463d8f96 0x191e3b488d08c83)) (q (w 0x260a326c51d10e9 0x170c428465f84ae 0x19c62eb89488cd3 0x232a33bc437107d) (w 0x17044c3468186da 0x1a5e21989a88d0f 0x75a085c3d70215 0x226c41d41d784f6))))) (q (q (q (q (w 0x1a9e15d890e8d33 0xcaa32fc65f10b1 0x18ec033432b8a1a 0x18de31b80668c77) (w 0x1652033c63f00cd 0x1b742ca463f8db6 0x1b1e36b86cc8b2b 0x1a0a358c6c10d61)) (q (w 0x1bac31f46838dd6 0x165637085948c7f 0x18da32ec6930cb9 0x1b9449f46378dc6) (w 0x1a5636f86948d27 0x193a328c6df0ca1 0x1ae4033464f8d72 0x1926344864880cf))) (q (q (w 0x6232ac6890ca9 0xd9c00c436d86da 0xe861d0801886cf 0x621b5c36b0031) (w 0xeac00c436986d2 0x1a263f680188757 0x6235cc7810031 0x200400c46c18eca)) (q (w 0x1b3e3fe80188d9b 0x62368c7470031 0x1fd400c46d38ffe 0x1b663cc80188daf) (w 0x6236dc7db0031 0x1fe400c46dd8f62 0x5600a83b08033 0xec2006c00d0761)))) (q (q (q (w 0x1c741d84017802e 0xf4c1b080308763 0xe261ed83888063 0xda2264c0370991) (w 0x1c7c34443698072 0xec639083b08d13 0x1ae2319c3db0c65 0x1c2436046b98e1a)) (q (w 0x1b3639b86cc8d83 0x1b42367c7310d9d 0x1cd436946d18e0a 0x1b5e39486d68da7) (w 0x1b6236fc7250fe1 0x1c6c36d46d98e22 0x1b7638a86dc8db7 0x75a00cc72d0031))) (q (q (w 0x340c241d785f6 0x80c2a3854d002e 0x5436f41858412 0x76c0ef800d0dc3) (w 0x3941d546e3900a 0x13e42d184fc8dcb 0x1bae132829689f3 0xb6a37ac2650531)) (q (w 0x37c16946f78502 0x954382c32700ee 0xb4a12ac2f5048a 0xb5a17ac0df066e) (w 0x1b32372c5fd0dca 0x1c362e085dd033e 0x9a6134826b0009 0xeaa38cc5b71079)))))) (q (q (q (q (q (w 0x20221d5c2830502 0x10d4415471d886a 0x17f422947219062 0x1c7638e880c8e4b) (w 0x5a3a3c25706b5 0x222a220c1db0882 0x144101476585f6 0x14243b7478185f6)) (q (w 0x159427a4799905a 0x173414b47b18ba2 0x1b8600b86e08f8f 0x109234ec2390d39) (w 0xe1c27a87cb8b5e 0x5400b86b88faf 0x100400b836a8fb3 0x109c214803907fe))) (q (q (w 0x1fb623c84ae8fb7 0x1fc6346884d1111 0x1b6a3fac8990c15 0x1fe600b8015001a) (w 0x5c00a800d0db1 0x1f6600687d88ffb 0x106a3ffc5cb1255 0x1e22400c609112e)) (q (w 0x1b72406c82702ba 0x1ed400b800d002a 0x20f60ae84ce9077 0xd2a3cec79d0ff9) (w 0x1f7c3fc47fd9182 0x1b8600686e08ff3 0x20fe1b9850d09b5 0xd32420c68d0695)))) (q (q (q (w 0x54360467f8cfe 0x211e3b4800d002e 0x91e1b18365048d 0xd8e1eb83d50c11) (w 0xd9608281070c19 0xd2a1c2c6b70709 0x16d235bc237061a 0x179a42cc36b06da)) (q (w 0xc4434e48658a12 0x21be18489c28d3b 0x21e613982b10521 0x1e4a440c2690d35) (w 0x17042f0488b8b8e 0x1b8640286e0911b 0x22a2402c3ff0b69 0x1cbe40787fb0e5e))) (q (q (w 0x128a449c4b91341 0x1cea44bc3d107aa 0x118244dc2ff05fa 0xba43cb44618c4e) (w 0x67c27b462785ca 0x144444ec5d90982 0x8dc18c834a915b 0x22ce12b8094846f)) (q (w 0x1c0e38187451151 0x1d162ae85f50c2d 0x1b7a080c1010591 0xd3245ac0b30142) (w 0x224a080c30f0202 0x5f62dc854d02fa 0x22de3aa80a10da5 0x20bc465c38713dd))))) (q (q (q (q (w 0xe1c41248d1904a 0x221c46587be91bb 0xdcc00a48cb8b8e 0xe342ad801f06ce) (w 0x67c27a839306e2 0x12e41f68979070e 0x11cc39b88191056 0x16fc2e085c50bba)) (q (w 0x23b617f853091d3 0x20c247ac59d09b5 0x100446948e991d2 0x2cc45b49098192) (w 0xc043a848b78eaa 0x19244e3490d8f16 0xb1c164852501ba 0x149625e856a81bb))) (q (q (w 0x20f2324c22d0345 0xbf41af483d8a7e 0x21c414342fd84ae 0x1822492c5ff121f) (w 0x17fa495c5cb08fa 0x20f429f885f0dde 0x9641f589bc8ddf 0x9f413f8366907b)) (q (w 0x24ce0f28154925b 0x24f62ed80c71129 0x24fe13982b50555 0xa9c15481a10ae9) (w 0x213a2bac2b901e2 0x213e25784b5091e 0x21ae2d985a710d5 0x1a6a4a4c3ed0729)))) (q (q (q (w 0x244a018c0310d2a 0xbe4148469584f6 0xa620b8c17104ea 0x163217cc265062e) (w 0x38416b458d84be 0xb943ca49138506 0x48c1a6494f85de 0x17c43d54123862a)) (q (w 0x255e25c84fa862b 0x106a439c26510e5 0x1a94205441b87ee 0x16cc08e80ca8d4b) (w 0x258e213842b139a 0xaba4c1c3c30701 0x261e13e85d9033e 0x21a24d0c2f10695))) (q (q (w 0x2652434c94d062e 0x7324d4c5af0b46 0xf2a4dac01b0046 0x49445443cb82ae) (w 0xd2c1a781230626 0xa5c0d68286824b 0xee422b869a835b 0x18024dcc6010bfe)) (q (w 0x1baa4dec4570bde 0x13d40c485550fea 0xd2a3fac5cd09f6 0x1a444488631035a) (w 0x226414e41ad84ca 0x10f423048998c16 0x17b429e85fe9387 0x17b613282868a7b))))))) (q (q (q (q (q (q (w 0x170c4e3c5070bc1 0x185c08e861893b7 0x250a4f5c55f0ba2 0xe1c49e49438b6e) (w 0x27be28589ee93e7 0x25724fbc135081d 0x7aa4aec4df13d6 0x27e625c89790c92)) (q (w 0x1da4fdc5030fa9 0x25e43e749ff8256 0x156c25f84f69403 0x156c25f81ea9407) (w 0x27fe09c89fe940f 0x211231dc6510c75 0x30c06c4a098576 0xaec47c4a0b8576))) (q (q (w 0x15a4198861891f3 0x15d62ec8574941b 0x233a506c5d11419 0x30c1564a0f91e6) (w 0x96c12480f100ee 0x56c3ae425b8586 0x269421742ad8ef2 0xf6c1ee83df0ba6)) (q (w 0x17dc2e98804934b 0x8a41158154900b 0x14541c384fc9423 0x238415244fd8bae) (w 0x1a9635284a2854b 0x1ba4143858f0c05 0xda427d4603909a 0x238625c817b02d2)))) (q (q (q (w 0x7324cec27f1339 0xda2509c1c9010a 0x7c1c04a1584fa 0x285e22d8600803f) (w 0xaaa00dc01b01b1 0x74250cc27d033e 0x1340e84a1b8096 0x287e294831c943b)) (q (w 0x28861ef83dd0c2d 0x288e19885630c31 0x233a114c22903cd 0x5ec0e84a2585e2) (w 0x155c3054045808a 0x10922abc5c90632 0x3e61c381eb01f2 0x289e17482eb0eed))) (q (q (w 0xaa2514c19b0555 0x9f435a4a2b8126 0x28b60b981d08d6b 0x28be0e4801d039d) (w 0x28c60cb833f054d 0x28ce01a80370555 0xd7c1ab833113fd 0x17e419c861893ff)) (q (w 0x28de2f58608946b 0x28e61558119054d 0x28ee260819509ed 0xdb251ec5b30849) (w 0x28fe20a80250126 0x9ec0cb8335054d 0x255e28789569483 0x2552466c51b1199))))) (q (q (q (q (w 0x11ec01849558a36 0x165c26e403188fa 0x8a416d447b8b46 0x4c00483af0dca) (w 0x79a072c0e50506 0x8a619282db029a 0x206400b80150d99 0x1b964388604864b)) (q (w 0x692438c1df05b5 0x341924a4382a2 0xe41c443259032 0x18ce01c86328713) (w 0x1ec23ecc7850fb1 0x2d445a47b1897e 0x281e2888a06916b 0x11ca4cec5db1339))) (q (q (w 0x152c4d3470d8e1a 0x20fe25c883e934f 0x2652499c2811265 0x174c45049958bb6) (w 0x28c62ea8a309143 0x392522c51b0089 0x171449040e58bfa 0x27e628689f8948f)) (q (w 0x238216cc5d105b1 0x28cc46d48e18a1e 0x1106140844091b7 0x1c0a382c2f70e09) (w 0x232c23947038e92 0x28fe2d78a3e9197 0x2002018c3d50061 0x10b442748018b96)))) (q (q (q (w 0x3e62eb80f8885b 0x128c03f83b507c1 0x4341eb802d094a 0x1afc3ff821d0c22) (w 0x1bb4317840b0de2 0x25bc1fb85cb08fa 0x1b9c452892b0862 0x1fe22d85eb0c02)) (q (w 0xed61ed83df09f1 0xf8601b803909f1 0x392251c4c31265 0x170c46540e5801e) (w 0x166e2cd8a3e894b 0x23d2018c3610061 0x38c39243618b5e 0x151c2ad85368c23))) (q (q (w 0x173417c41df83be 0x13040b289dc85f3 0x266c09345cd8502 0x1bc615c82a88d7f) (w 0x13044758a0d0345 0x174427c84f50b52 0x20d418b87bc8e4b 0x135e20084d6909f)) (q (w 0x232e2fe80e305ad 0x1eda47ac0a90f25 0x1e4c001892b8156 0x151426e49338692) (w 0x1bde2fd86f69337 0x47a499c0a91265 0x98448b411f8bea 0x70a4eec35f06b2)))))) (q (q (q (q (q (w 0x28fe3db8a0d886e 0x876306821d0c11 0x257a02ac0550419 0x4ae4ff89dd0256) (w 0x24aa106c5c31261 0x24ae3dd84731262 0x8402d83c10962 0xd6408a811d01fa)) (q (w 0x1c54095893312be 0x99c442412b8f6a 0x4ae095835e93ff 0x9340fa81d30e09) (w 0x19cc331835b0462 0xc9c1798163051e 0x1ed438a88f50a7e 0x53427182d683eb))) (q (q (w 0xf340f38281097a 0x8402d83a5078e 0x93406f870501fa 0x1ef41ad832712be) (w 0x1c543da832703ea 0x1b720f3c7791266 0x1eda0fac09b014e 0xab43dd80ab01ee)) (q (w 0xd6c12e80a90f26 0x178207bc9330c82 0xf042c0850108e6 0x3f4010805b079a) (w 0x19b411182c901b6 0xc24499826710da 0x1f042f9812b06a6 0x1ed438a80f7122e)))) (q (q (q (w 0x79c3d5877905d6 0x25443df402191ea 0x15f42c0855f0a02 0x12dc26f87be80b7) (w 0x14a42bf8501099e 0x131429f805b0aa6 0x116c3db405b8ef2 0x114c25883fd0f76)) (q (w 0x15142ae857c81ef 0x185407b86008257 0x17dc2ff85390afa 0x16a07bc12b1076) (w 0x20c07b87bd02c6 0xb2406d80fd00a6 0x215c111885f0dda 0x99c436866d0ce6))) (q (q (w 0xd6c3d583150612 0x24cc38a87b50cbe 0x1de4179802104c2 0x215c37688ce80b7) (w 0xbcc07bc163051e 0x7d40f286f68257 0x15f42c0850b063a 0x54446182ac83cf)) (q (w 0x1b7411482db051e 0x3942fe83ab1122 0x15144a6883b0de6 0x4ac3de81e70a72) (w 0x13c07680810106 0xbcc036871500a6 0xd6c4b287c10ef2 0x1e4c02d802104c2))))) (q (q (q (q (w 0x98406b808e809f 0x26e40b0826880a7 0x2244374828f0512 0x20617987010df2) (w 0xfec30585bf0b69 0x14dc3db85550b6e 0x1ef429c845b0976 0x1ee446785ff1162)) (q (w 0xab2041c5eb0ffe 0x1bcc448828f13ee 0x1eec28f80810106 0x14c1f583f31076) (w 0x38c16782d1059a 0xc244b2804f01fa 0x1ecc38987af06b6 0xbcc01082611266))) (q (q (w 0x16c3e085eb0ef2 0x9841af80a90f26 0x217c31c40218042 0x8415f82fc809f) (w 0xb2418489e480a7 0x19b411180fd01b6 0x24ac3f6860c80b7 0xc2448b87c108e6)) (q (w 0x229402d805106b6 0x1c543da886d0cda 0xba4133831504ae 0x24cc01080530f26) (w 0x151c41d40538f56 0x3f442480e30a9e 0x1c543da832700a2 0x14c01082571266)))) (q (q (q (w 0x2532010c0210e8e 0xefc2bc4053921e 0x4d4010405b8afe 0x3f402881f68043) (w 0xeac49740818602 0x20e17d80e30bfa 0x213437489450511 0x36e18f87c681af)) (q (w 0x3961a588c110e5 0x612076c551002d 0x1da0c2c2090a9e 0x130c37b8a11022a) (w 0x277c3c08057002e 0x20c17d828102ca 0x79e0ed80110016 0x284411782010a6d))) (q (q (w 0x17ec08a81d7068a 0xc9c49b84c30dee 0xa0402b8051002e 0x44005808305f6) (w 0xbbc07241f583b6 0x1dbc3d187bb0fca 0x152407640e5905a 0x1bdc237801681db)) (q (w 0x2c04182fb01fa 0x1ffa0fbc1db0022 0x79c0c242018bd6 0x2c04181ff03cf) (w 0xb6c08a81f50022 0xa040ed82fb05aa 0xd2c301868c8453 0x265c3d3422f85de)))))))) (q (q (q (q (q (q (q (w 0x8bc3d287930eb6 0x5b4076820a845f 0x2d406881e6859b 0x2c04181db03ea) (w 0x8a20f3c2fb0022 0x7d40f381f705a2 0x94412141e7816a 0x6120fbc01113be)) (q (w 0xb4c06f81f7016a 0x79c220805703b6 0xbec008800b0106 0x79c16980df03fe) (w 0x79e0ed801105f6 0x1102121c1950b99 0x20c17d805703ea 0xb4a0fac0110016))) (q (q (w 0x278c30642cf860a 0x16442c28296860b 0xc9e1e480fc862b 0x7d4101816b0309) (w 0x20c0ed82550486 0x80e17d80110016 0xd4e3b58509103d 0x2c04181f50309)) (q (w 0x5ac17d82430022 0x76c260819f02aa 0x76c17a81ff0502 0xa3a1d2c2fb0022) (w 0x1f821d5c2ef0ffa 0x55c07e83ab0006 0xb4c105830901a2 0x7fc00b80df0a9e)))) (q (q (q (w 0x8a40c285fb0462 0x44005808305f6 0xa140f381f503b6 0x25d20f3c2030486) (w 0x19cc42b885f0dda 0xa742c482948407 0x20c2a38016852b 0x82214ec0110016)) (q (w 0x1bdc06f829d03fe 0x20c0ed81f5002e 0x82617d80110016 0x18320d3c221034d) (w 0x1b2c45284ef0062 0x14140c689710cae 0x2102018c5c9096e 0xc214ec2ef01ae))) (q (q (w 0x1e4c3d287a90a76 0x6ac117829d0f4e 0x1eb4132897c8063 0xc43cb87e70fd2) (w 0x3f422a846d01ca 0x8a42f485f905a2 0x7d4166815702d6 0xbec005808303b6)) (q (w 0xc240d582090766 0xc600880d10462 0xc4072c54f0415 0x82417d81db03ea) (w 0x76c0fa85228063 0xb3a114c20905f6 0xbec00882290062 0x7fc291403183b6))))) (q (q (q (q (w 0x7d416980df0453 0x82417d801103b6 0xa760ed8522845f 0xbbc1a588c110b9) (w 0x153c105816b0eb6 0x8c418487610eba 0x76c1048031053a 0xc611782fb03ea)) (q (w 0x7dc10580df064d 0xa74068803102ca 0x440ed81f5045e 0x148a018c20905f6) (w 0x76c0fa803104aa 0xc610482fb0022 0x82401882f50451 0xbec00881db03ea))) (q (q (w 0x3960b580e48063 0x82407289050f25 0xe9417d81db03ea 0x1d6a0b5c03103ce) (w 0x3940fbc7a50a12 0x76c0fa82cd02d6 0xbec008800b0106 0xc40f382430412)) (q (w 0x28e452080768063 0xc0c433894c8107 0x5ae02681ca81cb 0x133a0f3c5c910a1) (w 0x22444a941f58d52 0x8a62ea8a208413 0x2352027c04f0ce5 0xe7c2a98519009a)))) (q (q (q (w 0x12e43fa422f8752 0x99418b87c68487 0xa7628e857e84ab 0x205211ec23d1151) (w 0x17042e1881913de 0x8bc3b442cd87b6 0xf7c1ec829c845f 0x8be117876904a6)) (q (w 0x392167c2ef1299 0x1c72168c23905e2 0x13d42eb85e30e96 0xf7c4e388150972) (w 0x2052166c2cd07b6 0xb4e1ed89ef13b6 0x1ed440a85d91409 0xb4c40c80e513b6))) (q (q (w 0xb343ef823905e2 0xf6c1ef854d0f0a 0x2232166c22f0a72 0xb3440882d38a12) (w 0x17142f042f5845e 0xa8c2178809064f 0x16bc26086210346 0x273c1da85d10b52)) (q (w 0xbd440c8669102a 0xf6c03a83dd07be 0xb3440885090356 0x7b42a94075845e) (w 0x16a415184fe845f 0x202430e8229134a 0x171440c88150f6a 0x16fc2e085c30b8e)))))) (q (q (q (q (q (w 0x24a41ed83dd07be 0x36a03ac0750453 0x5cc02a40db84da 0xb363e584fe80ab) (w 0x15da17ac5db1325 0x8a403a83d907be 0x8a605f82aa80eb 0xc0a1cfc8a513a9)) (q (w 0x5440d143a58d22 0xea613682968347 0xd5615c813506a9 0xeae2ed827b1319) (w 0xb8c1d9c30b0695 0xf06170834c876b 0xf021e3c27b0555 0xfb41c643c18622))) (q (q (w 0xffc30843cd8a22 0x17ec0ef43d988ca 0x26ec14341df897e 0x21c04681ce87b7) (w 0x2360128414810f 0xfc1ba83e70729 0xbbc179877c807f 0x47408c842887bb)) (q (w 0xf7e17787e88233 0xf9e25c854d1285 0x75a03bc07500ed 0x1d443f41d780ea) (w 0xfce03a888e87d7 0x2732217c07512bd 0x1d446d444180ea 0x7fe03a81fe88a7)))) (q (q (q (w 0x197a237c0750d4d 0x1d422244c380ea 0x133e03a8916888b 0x1032271c075126d) (w 0x1d4068440d80ea 0x3c603a80f081a3 0x1f6a00bc075002d 0x1d44d844ef80ea)) (q (w 0x5603a80148a47 0x1632006c0750019 0x1d42ba453b80ea 0x154e03a89628aa3) (w 0x96a2bac07512b9 0x1d44ee425b80ea 0x20603a80808b1b 0x3b20c2c0750309))) (q (q (w 0x1d420e40ed80ea 0xc603a8030883b 0x1c6203ac0750105 0x12e443b408387f6) (w 0x157c27b45af82ea 0xd401b82a48b93 0x180e2b180768b9b 0x103430d86190926)) (q (w 0x55c29c89248caf 0x143425c85331286 0x27c232fc5830b12 0xbbc32f466388aa) (w 0x1a9e13d85b48cbf 0x273a354c501139d 0xe1c4f746cb8a22 0x15da37bc8211036))))) (q (q (q (q (w 0xa1a382c55f0a22 0xfb4382471d8406 0x9ec49347479052 0x1da62af88a08e97) (w 0xe1c2af85110e49 0x1e0625e85b48e4b 0xd9a3c2c55f11d5 0xdf41d88015002e)) (q (w 0x1e14443437d86fe 0x138400e838e86ff 0x1b841bd883f077e 0x12e41ff840106d6) (w 0x25e401b83870a1a 0x1ed60068182877f 0x5400680170031 0x5400b86d68f83))) (q (q (w 0x68403b47c7801a 0x1f7e1f184aa8fb7 0x18423f6c27f1429 0x1fb44ab46118922) (w 0x9ec15747ff8336 0x16b41bf48098672 0x28bc3f64811854e 0x20562d8819b09f6)) (q (w 0x20a240cc5ad0f09 0x13f241fc5c30b8a 0xbbc3f044fd8abe 0xbbc31387c29083) (w 0x86010873e8c4f 0x189a3e1c2ef0fc5 0x1f2c27d4627850a 0x13da3e5c515070e)))) (q (q (q (w 0x1f2a319c4ff0c66 0x1ba445847cb8916 0xd2c43781b29093 0x34401181c690df) (w 0x26d2439c0410036 0x1da43bc2bb0336 0x30c03b487f8092 0x103415382a90342)) (q (w 0x1624268488f9466 0x198c38c44d18b0a 0x198e2c1858907f6 0x11ba450c193120d) (w 0x13ea461ca33081a 0x4cc10b48d5833e 0x504259421784b2 0x16ac32b825987da))) (q (q (w 0x195e063848b0852 0x16c446dc5690c65 0x66c15d88c300ee 0x211629d884491d7) (w 0x1da483c583142d 0x124430b41338266 0x4b403b490f8bee 0x27c1b44917827e)) (q (w 0x249e2fc8912924b 0x24a62fb84910c41 0x1da479c8f30bfd 0x25e40f58049045a) (w 0x73a495c4b90a1a 0x1da497c19b04b6 0x17d44ac49338926 0x25162d588a6926f))))))) (q (q (q (q (q (q (w 0x254615d819b0549 0x25662e089c9120d 0x255e4ab87ed0555 0x2674155827d0d99) (w 0x1714331882a92bb 0xf2c205495f8b82 0x22443178791050e 0x116c37986ed08ee)) (q (w 0x257c411843712b2 0x17042c385891392 0x21dc4ab43cb8a16 0x23a24abc2bb0336) (w 0x142c4ab87750796 0x20ac23980c70b7e 0x75a1e5c5c10b8a 0x26bc41141d7842e))) (q (q (w 0x1bb430085e70812 0x2724268828710ae 0x160c2c4850902be 0xf2e2e083cb106a) (w 0x66c289887712b9 0x1dd2268c0c70576 0x11cc2df84d10796 0x23a62e085c51056)) (q (w 0xaac386809b0ead 0x16fc15c85530fda 0x17144158473018e 0x21ac06549598b82) (w 0x24aa065c2b9065a 0x256406580d90e6e 0x23a406382b90036 0x11cc2e085c51056)))) (q (q (q (w 0x62446c887e90d7 0xa2c339862d036e 0x21ac41a850902be 0x1cdc2c489590196) (w 0x31c00d80d90076 0x23a415c85c51056 0x3c2065c5c108e6 0x32c3ba8951008e)) (q (w 0x20ac063873701b2 0x170447482b90b8a 0x68446c40cb88e6 0xf2c145c2b9122e) (w 0x171441580c70196 0x32e2e084730e6e 0x20ac06584d10ee9 0x17142e085bf08e6))) (q (q (w 0x171432f881a8197 0x184c4c389248797 0x24f421487ed0b6a 0x2bc2db84b9018e) (w 0xbbc33144d187f6 0x1ec40cf83be8c27 0xe1c4c2850d12f2 0x197e2e387b70196)) (q (w 0x1edc32f859d1309 0xf2e2e383cb0c26 0x1f8c3d684d10fc1 0x171c2e285bf0796) (w 0xdbc4f443cb8196 0xa1c20585e702ae 0x1e24268c8910c5e 0x241c23b86f30dda))))) (q (q (q (q (w 0x252c41287c308b6 0x184e2e285870b12 0xdac03b803f0019 0xdc0d0819f0926) (w 0x25e444f87b107fe 0xe1c4c289090a1a 0x184c065803f818e 0x140425246138796)) (q (w 0x184c3dd84370bce 0x1d3a1e5c3cb0b8e 0x2192252c5c50156 0x171441384a50952) (w 0x26a436544a58796 0x197e06583870c27 0x1edc331c0ab0a61 0x197e25285c70cbe))) (q (q (w 0xe1c4d486a90bcd 0x184a354c4370196 0x32c2e286a911ba 0x1eec28486608c27) (w 0xf2c2e386130f7a 0x1d1a1e5c65f094a 0x57c14382030a72 0x10b2101c8270a12)) (q (w 0xf861f084f70342 0xf82216c55f0195 0x115421684b90a1a 0xa1c42b86ed0c02) (w 0xbbc44380cb0b7e 0xda21f0c5830b12 0x2274272837b0136 0x14342b287b10a92)))) (q (q (q (w 0x119423687c6885b 0x221c2e2842d123e 0xf840ab815b0f12 0x17143a781370196) (w 0x170c2c482ef0406 0x1da2101c0cb0b8a 0x122c06388a70b56 0x10b6065820307c3)) (q (w 0x1ec41b083731075 0xe1c2868371084a 0x34425743618916 0x157c28585790c3a) (w 0x17fc300853908aa 0x162414388570dda 0x1c54065848b0b06 0xdc407644a58b8e))) (q (q (w 0xab41c389f906c2 0xbbc0d5842d094a 0x171c06583cb0406 0x11543ef40ed8b7e) (w 0x243c2fa86011076 0x215c2af87690dda 0x10b43de815f050e 0x80c24582ef01da)) (q (w 0x171c2c185890b7e 0x1eb2076c3cb0196 0xf2c07687e307c2 0x3b606585c70b8a) (w 0x57e076837f0195 0x1714101c0a70e9d 0x1f1c05f819f0742 0x17d42fb86f1054e)))))) (q (q (q (w 0x17142df815f0b5a 0x3b419782b90b9a 0x2064378415f8196 0xcbc0af80c706c3) (w 0x57e07680cb0b7e 0x32c0af8725110d 0x32a076c0ed0356 0x1ff44a9415f89fa)) (q (w 0x23e40e781570462 0x66c15d804d0a2a 0x25543ff437f85c2 0x124414643a18336) (w 0x1ec41c983bb1076 0xe1c026851501f6 0x2584499861a851b 0x23ac02388448797))) (q (q (w 0x16fc4a885cd0186 0x3b43b682bb0196 0xdfc3e7442d8b8a 0x1f8c21683090672) (w 0x1714076876d0196 0xdfc197881086ff 0x16fc3b682bb0336 0xdfe07680cb0b8a)) (q (w 0xbbc21b845b1395 0x10b44f9876a885b 0xcbc1b044a581da 0x1dbc06384a50ec2) (w 0xdfc07680cb0b7e 0x6c3 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,121501739647029),(2,14647012050793696116740),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(13,101165808402565),(15,1026937276964839561),(16,106115490037814),(24,102815948365981),(30,145136608681988),(31,1148544913942175927),(34,8560320675682782093445),(39,1391671665398423588),(41,4685959416470888136740),(42,71333560125763489614766213),(45,130857454641328),(51,14942214005766452543494),(58,4989935807690343668851409366941830),(59,95668115996806),(63,572010484829167676),(64,5172559200885515615945678212251782),(65,125908847091925),(67,8560230603689764896913),(70,1098999269653364869),(74,53199119357142800555049013),(75,1044961021591421101),(91,2498849),(94,1252047977422446610),(101,139653479850037),(104,105015240040582),(107,229254348898357),(109,1396185707433091110),(110,28683330126454147512456834814838543505086860214290),(114,4685959419220137009200),(117,14794640053176776130566),(118,127001579397161),(120,869299743725060230),(121,9261373514976482222230),(123,572012682040221741),(124,7748454942596971497850931870908534),(125,1044962121572974761),(128,792376530320781445275872280607),(133,33551602663466231138893870),(140,1108003719927554207),(143,140204243247294),(145,11806353092076122857503),(146,3568263527607189239452275158109090302256349190),(149,69825766793261),(153,783714856452989062),(175,8523364128893571096629),(181,1044931881915957412),(184,9002853382267797348521),(190,127008962420909),(194,539798683283568282616250826892),(199,10847144907794660253730),(209,819750801170038951),(210,1035923583082487970),(211,1035927981732987047),(212,1035927981531652258),(214,1072091739731173935371474346025),(225,1040472),(234,6778445865),(235,9224214310602019152006),(236,1148553159742546110),(238,1044961020786090153),(239,129208119943341),(243,8523669605),(245,1071984270166999255),(250,267426484283635808378470940708),(251,1026919682362122292),(253,9408708773487305949344),(254,74356870862036485904154771),(255,97318390186118),(256,1720444883154165822),(257,14362386518),(260,1950094376739184676),(262,6913007701),(267,11611119761),(270,14093884496544902397999),(273,3383611),(276,9076626847213796245651),(279,1067481769849749549),(283,11806488200064943906857),(286,144294678971646624732516993322805295824902),(289,40878466961411726737831724805595258933),(291,1860053724232704050),(298,11437553318590417379366),(300,15101313169),(301,74356059173768196061970566),(308,14647012061241271173124),(325,8523265057398015049862),(326,77078097838966598624682038),(330,1396149973036613654),(334,130855843791017),(338,855785096552431766),(342,6715389554328785559589),(358,74357719596932354134294694),(359,1711437684637442101),(360,4685959419219801382953),(361,8523653161),(364,1148545463832068286),(371,1387141124380270633),(378,968378385838825650),(380,11437553318590417379350),(382,869295895300382880),(385,11806488200064943972400),(386,7748489600081777517864607317213207),(394,1396170314471628838),(398,1144045712696983726),(402,1144042962843959422),(403,852055),(405,945856013929690417008525394038),(416,8449410519962276364451),(419,3547451),(425,1026937274548166740),(426,7121298999747462693021),(432,8523404668986933043253),(433,1720444884832141391),(434,14093884496544901898271),(435,887298196832829572),(436,109412279795844),(437,950348591616016516),(438,1022406185653944452),(440,1108009218089869510),(446,1053968221517553861),(447,1040449173948653621),(448,1026937276964839556),(450,14462679751585358856222),(452,15436792007),(462,269902968788186869195566759980),(463,1860056473011994686),(464,74357461333487230077264041),(466,15975452360723302637616),(467,837765198806908986),(468,11437512784544772055078),(469,968378386040152233),(470,1058434982672908420),(472,128657491853447),(473,11806208974139200823344),(474,11806208973589176516653),(479,4949487369053308801332858196344916),(480,11806488200064876847136),(483,9076640358562769715350),(485,5172633493307689523794581357142150),(486,127008694124740),(492,8302034752697527656605),(493,4685887358876850208804),(494,105564659490869),(495,1035933474257084469),(496,1148544913673740471),(499,1044962122512638125),(500,127558181560518),(501,1013416030708703366),(505,123706736386182),(518,1148522920622030982),(519,869298093988061344),(525,103367511432038939215175750),(526,869292046204256390),(527,2023512),(529,945824577910340330971661320231),(531,122060220711062),(534,535981687675822133),(535,106114751643782),(544,76775866352537745013063830),(546,9408852909017017884806),(548,122060220711095),(553,74355727132375418508853392),(560,262472305979671137239970709570),(567,74355948493304303560294534),(569,17047142519),(571,414379547786846249),(573,1112518865903722660),(577,1648378493627318318),(586,1008928926708973726),(587,1144037465621479582),(588,1144036915530088606),(593,1058448727910678691),(596,123159665344601),(609,9408708775135029731462),(612,126456052408487),(614,1108007568553976006),(615,1148524020670529670),(616,589439014775443754214742512521901666377778),(619,135254830145683),(623,140203236393136),(625,1148522920890466438),(626,1062977070777794724),(628,140202833838295),(631,74357571982443518782259332),(636,1071984270166769830),(657,869292046472691846),(658,1044961019779457187),(663,1004400035360940166),(664,156),(665,127008962683044),(666,1076457628526428294),(669,97318121750662),(670,208914390417453),(673,134705677983913),(680,8523265057399155851398),(681,628947897159989207148763996310),(683,14093884496543895527471),(684,125906229469350),(691,101166412464278),(693,1044961022799421613),(698,9408965504504119541894),(710,9408708775686396182662),(713,1031425481348817032),(714,15532708014095745040434),(717,8375812718491019174022),(720,6899911046515867852950),(722,123709488152735),(727,9003056070092773499049),(740,9408947490659057287334),(742,104465954168967),(743,11437445230550093021225),(750,17047535735),(758,1387141674270367780),(769,1148549307223376006),(775,1720444884026638398),(776,77077138554231572078747805),(782,140203706269886),(783,1108007019066613958),(785,64878166155349),(786,3383607),(787,105565599014965),(788,15089787958356128956422),(789,93393504530379917767442468),(790,3481897),(791,3449173),(792,3547447),(793,74357719596934553090203814),(795,14351918195407746891782),(796,1603340847884836900),(797,10883930309550351187974),(798,1053966022695403578),(799,15385134061506068627506),(800,15101296833),(801,3186967),(803,1053966022695256104),(804,1076460377775333538),(806,101166412513425),(807,3318049),(808,3252519),(810,3350823),(811,9408947486809692496006),(813,2531625),(814,3547433),(816,6980116565),(817,213),(818,193133457167108237248782532614),(820,843877),(823,129207449059484),(824,1044962121572728982),(826,1148545462288375977),(827,73752924596187718491054169),(828,100067101573164),(830,3449143),(831,1724914395572043808),(832,1031449123532882052),(833,3416379),(835,139652406853751),(836,89070240825423),(840,3547457),(841,14499618272979467206722),(842,9076667381809868628118),(843,6980034645),(844,1044956624216260784),(845,14610298737421724516418),(846,11806488200064876781609),(847,140202833797280),(848,1004422576154566802),(849,130857723273424),(850,240188780772721990180549558340),(851,75566940623001156505264311),(853,14094388937636923261046),(855,3449175),(856,3514711),(858,9076653869361651851427),(859,11806208974139200757801),(860,774708206148550700),(863,29017097570010325697298438),(864,756693807639068712),(865,3416421),(866,3449189),(867,3481959),(869,140203236540614),(870,1144003375592931454),(871,1026909785281298532),(872,89070912028804),(873,1035916984536039526),(875,963859390498111574),(876,810737003167514676),(877,864780198695960640),(878,819744202422255670),(879,954852191243370580),(880,1053962173800874068),(881,65894279507321682803384404),(882,169881795002428),(884,3416445),(885,11437512784544503603238),(887,36876074875930963876356137),(888,9076667383459068919958),(890,11437512784544503603222),(891,9408870918461617520724),(897,47152018080079915230937104),(898,140203572125904),(902,1144006124372000887),(908,125908847075538),(910,32644834507258870574235684),(912,1144037465016746073),(919,564532698138107373520033136656),(930,140204243247326),(933,9408947465916891193494),(946,71333523232275341860118673),(948,1148555359436939479),(960,75566940623002805772632227),(962,1148555359436677303),(972,1026943871617933408),(974,1053962173263806516),(986,579421832369809290518511001762),(992,1053965472738410592),(993,963875879145414709),(995,1053962173935091798),(997,77078097838972098397413542),(1003,9076870068535266361559),(1004,1053962173263740972),(1005,8523220012605446946950),(1014,109413689352324),(1016,11843079940439588315177),(1018,40878466961410820043467013833714229301),(1020,1053962173263904832),(1024,314473646274691918979631038534),(1026,9408938480160462266546),(1028,9408947465916823945366),(1030,8412679162495584509989),(1034,609136625549169268745078964393),(1052,1108007568553951391),(1053,1053962173263822902),(1054,130855642439825),(1055,15436791927),(1056,954868679756455989),(1057,52594619603403980974112900),(1058,69822255308815611099938950),(1059,1053962173263708200),(1060,229256697970748),(1061,8560158541697680441480),(1062,3416373),(1063,9371972910221762240575),(1064,7919689829),(1065,1071984269763879057),(1066,208914457526331),(1067,3449141),(1068,619044377583409274917980520580),(1069,3416405),(1070,169328817659957),(1071,3481957),(1072,1720444882952634419),(1073,11843341154166113714214),(1075,3121473),(1076,4685959419220137009184),(1078,20670013493),(1079,3568522166964807085882078008816484914179637256),(1080,75566534542408513138040986),(1081,57732997049617274765361285),(1082,1044936279962468497),(1083,1044962119425269893),(1084,9002880406064719110308),(1085,8560158541697680457892),(1086,1044941227764793508),(1087,95668115939462),(1088,2150158270771006118239079124484100),(1089,11363649245956354228269),(1090,1387164214124494893),(1091,14362787959),(1092,11363464594523139973161),(1093,100067638698036),(1094,1040488),(1095,77078097838949556261634192),(1096,3547445),(1097,1099008066954502308),(1098,1108003720128938134),(1099,1585320401323098191),(1100,314473646569911867457222787094),(1101,106115557138476),(1102,1071984270166646947),(1103,127008492937366),(1104,70126146975197199200444552),(1105,9076870067985375895718),(1106,3383679),(1108,2150158270771006118235229424582662),(1109,1071984268623225001),(1110,130857387352227),(1111,101716972797992),(1112,208915732856892),(1113,58337054090504974547550261),(1114,99516675235924),(1115,126455985225830),(1116,15101296800),(1117,954858789118541908),(1118,7919558741),(1119,127558449938568),(1120,2629941),(1121,77078097627279823683788944),(1122,8449401514412490408072),(1123,97318120980524),(1124,129757943177392),(1125,8080529691580627828893),(1126,9003074086690306425001),(1127,1711437684167639085),(1128,77077581321130277935513686),(1129,127008023134358),(1130,74357498236005667501957283),(1131,1387138925357015076),(1133,631423777496863933121885970598),(1135,7010591510957722460310),(1136,74357461333478982599090322),(1137,869295345141883030),(1138,257522057164172485525500239908),(1139,8560018913614342701188),(1142,12953559221),(1143,9076626847213192241302),(1144,1044961022799683748),(1145,36876222463396004252581924),(1146,100066094661684),(1147,208913383776309),(1148,8560329682331811217544),(1149,9408668240540568117398),(1150,8560118012050081652872),(1151,1071984268623085677),(1152,176475643224100),(1153,9003074085041173471428),(1154,852023),(1155,1711433285852897340),(1156,127008022913171),(1157,1013411081765437576),(1158,1008912432087433260),(1159,1148553160883396823),(1160,74355727132375419045830806),(1161,9224227824150619857043),(1162,8560118009301034098824),(1163,106114550341766),(1164,3137917),(1165,837764093053476917),(1166,712789),(1168,7919640663),(1169,1711423389912539181),(1171,9408695264887715373203),(1172,9408947493956786774206),(1174,887309743919513732),(1175,4990047236499126695458811828830342),(1176,7919640661),(1178,123709958095008),(1179,1148553160682168510),(1180,720951),(1181,828759099802173576),(1182,118211795796151),(1183,1107986125795147926),(1184,9003074085041038721187),(1185,1062977070778040533),(1186,1148555908588691606),(1187,94905362591999278646181930),(1188,127558449922184),(1189,123159664336981),(1190,208915732987964),(1191,102266661511229),(1192,1040435979809530006),(1193,1387144423317872676),(1194,1031425481080356997),(1195,74357498236007315762651286),(1197,130857454403729),(1200,106115624149137),(1203,77078097843478997297979561),(1204,1387137825644060708),(1205,127557644632197),(1206,1099007517265797316),(1207,3383639),(1209,208914457845820),(1210,114861087431616193936982052),(1211,1112505668474814553),(1212,127008962699430),(1213,9076766459352336187558),(1215,940942028239799860733904650276),(1216,9003056068993060470917),(1217,1026942225304035460),(1218,127008023134391),(1219,1040435979809480854),(1220,129756332163241),(1221,55617081717386495296544919),(1223,1130533264211386532),(1224,11400556238304780271652),(1226,118211594469559),(1228,6980042807),(1229,9003069581441411858596),(1231,17047134334),(1232,1441187619047604269),(1233,8449478083853298319529),(1235,134155788370125),(1236,124808999780535),(1237,74357461157846844609806505),(1238,64878099079256),(1239,17047396478),(1241,6510256183),(1243,32644834507276463230050340),(1246,208913719582780),(1247,11437512780696078565398),(1248,169329153237045),(1249,262472306053471624333691027522),(1250,230913347387452),(1251,7919689769),(1255,1148545463832297670),(1256,11363464595622852927529),(1257,1044936280432255142),(1258,1720444884563509310),(1259,574461911225529120721575534728),(1260,9076843046387410395302),(1261,843817),(1264,139649520173100),(1267,1044961020786090148),(1269,140204511649951),(1270,869299194036560032),(1271,140203236565190),(1273,127008023158967),(1274,968375087236645000),(1275,869298093988061341),(1276,8523427204578195865762),(1277,1035930175923855418),(1278,32644834507276463230066724),(1279,1387164214527172653),(1280,8523427188634202849338),(1281,1108014716520554662),(1283,15772475607),(1284,1040432131049070728),(1285,824251651280068744),(1286,8523620437),(1287,314469414812993869586142437412),(1288,8338788606713825362083),(1289,8560118005452542083217),(1292,9076838516946373992598),(1293,8560118009301034107025),(1294,1044936280432255140),(1295,1144045712898310318),(1297,1148555360443310255),(1298,1711437684167680045),(1299,98967589724219),(1300,74357461130824696754151574),(1301,9076653869361651925139),(1302,70124486732196270763475077),(1304,9408668240540568248489),(1305,1107986675685277831),(1306,1148553160883134647),(1307,1720444884563640414),(1308,9076626847213796245663),(1309,9076870068535265927331),(1310,1108007568553853107),(1311,954863185084293174),(1313,1035923583283822759),(1314,1031425481550143621),(1315,794711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480437,get4 s2480437 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480437 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd840cd815f06fd 0x221c146875c82bf 0x32c2e385bf02be 0xf843b6415f81da) (w 0x57c07680cb0b8a 0xdfc0cd87ca851b 0x16fc065815f051a 0x8ac41c8076851b)) (q (w 0x1f2c429861d0b56 0x122c2af85130ed2 0xa34443875d0e2a 0x16fc06580ed02be) (w 0x2ac3aa40cb8b8e 0x1e3a076c5c30196 0x11dc37986ed09a2 0x1624177845b120e))) (q (q (w 0x208421b87730b0e 0x170c06587e901da 0x3b4330882082bf 0x1dcc0af88330a12) (w 0x1b4a076c5c30196 0x27c05787ed1222 0x57e15d80c7127a 0x57c410842d0fd1)) (q (w 0x20fc2e387bf01da 0x3b62e180cb0b7e 0x16b41528a230349 0xcbc37882b904fa) (w 0x31c07685bf0bba 0x32c2e387bf107e 0x238c1e5428d8b86 0x1bc42e685ad051a)))) (q (q (q (w 0x16fc076832f0572 0x171c3df80c70bba 0x3b6065883f0b86 0x122c21380390cad) (w 0x20fc2e387bf018e 0x3b441785dd0b7e 0x2352065c0cb0b86 0xcd415740ed8982)) (q (w 0x1a72146c5d90342 0xd860ad89531182 0xdfe04d80a70dbd 0xf2e04d80a70dad) (w 0xf8610e810b0c11 0x1fe3b6807f0ed5 0x246c3ca82e30eed 0xbbc178877685c7))) (q (q (w 0x12962ec8a18885b 0x1b5a1bfc0ab06fd 0x11f420d44d1800e 0x13f605386d888fb) (w 0xd3a2a4c9310e99 0x89c0d245798472 0xd2a0d2c2af05aa 0xb522c1c2ed0472)) (q (w 0x21fa0a8c2af02a2 0x5440d245898066 0xc4403e834a82a3 0xf0435b81010d7e) (w 0x6962f9826705c2 0x1afa03dc07b0d7d 0x8fe1a5834d047e 0x692309c2271485))))) (q (q (q (q (w 0x1b9c37982230d22 0x4a60948132834b 0x4ce0b381770dad 0x29c0b3c09b0031) (w 0x1afa32bc75102ef 0xd341a5807d046a 0x198629d81c68cbf 0x1aa628e853b1229)) (q (w 0x265235bc2ed0af1 0x18e2378c5b30fda 0x127c1a6463982ba 0x54613d8150893f) (w 0x1dac392c0ab0e71 0x1da649889db0e8f 0x1d823d8c4350385 0x12a42f147cb93b6))) (q (q (w 0x1ff6523881a8fbf 0x1db23ffc4a90385 0x276c3b74811948e 0x20e605487509033) (w 0xefa3b4c7691031 0xe1c503859d01da 0x14042ed835311a6 0x198c2548821018e)) (q (w 0x1da450685e30bc2 0x56c4808582877f 0x24c43f0483f85da 0x274056836890a7) (w 0x17640638553094a 0x29c3a84865856a 0x109c08e898706d6 0xe1c4c280c70882)))) (q (q (q (w 0x1cb40e1894b1212 0x224414744418bb2 0x14e4167886b8de6 0x12e4299894302ae) (w 0x20742f085010f32 0x20bc3d182ef0882 0x11061df87e50ed2 0x110405888650ffd)) (q (w 0xefe3b483bf105e 0xe4a220c0c70aa5 0x12ec29b455387e2 0x163c2c581f48ed3) (w 0x2196506881a83eb 0x1c42e683c70685 0xf1e01a803700de 0x110447780a706d1))) (q (q (w 0x291243fc2bb018e 0x1bc40cb84290a5e 0x36415482a50b66 0x221e15d804d018e) (w 0x2fc06c808b08a5 0xe441bd88e7125a 0xaec28d88a10726 0x146c1c848a7809a)) (q (w 0x21fa46ac04d06ee 0x291c432487f8136 0x23663d8874e90cb 0x176428788e111f1) (w 0x2bc1b448dd8336 0x23bc2a488e1813e 0x176c063844110fe 0x12a2220c3bf0576)))))) (q (q (q (q (q (w 0x236422081c30156 0x155431944418882 0x18ce2ed887e8a93 0x1d4243fc4a90ea2) (w 0x70c43f88d98156 0x20c21dfc441077e 0xefc41183bf1262 0xefc4ed88368883)) (q (w 0x178a43fc3bf0eea 0xefc22089f30e42 0x291c415444190fe 0xefc22088310c66) (w 0x1eaa1dfc3bf0eae 0x1922220c3170622 0x18ce27d84f50296 0x160a324c2391341))) (q (q (w 0x6b22c1c2ed0fe2 0xbc14a41ad85de 0x169c51e402d805a 0x1c861df8a3e805f) (w 0x182c23c85550599 0xa640c4858f10c2 0x1782166c5d7052a 0x1434121475786a6)) (q (w 0x20842f585d7070e 0xc5c2f184370f3e 0x28343ab424393b6 0x1daa121c7210486) (w 0x1f7c121850d9262 0x227c05c82cc8487 0x276c41042cd870e 0x229431282cc8fe3)))) (q (q (q (w 0x19240be8786859b 0xc5c4ea87010d22 0x1e1c345864890c3 0x11e418b817d059a) (w 0x28343f8875710c2 0x219428682430e42 0x1436490881a8487 0x52121c24310a5)) (q (w 0x38614180e110e2 0xc5c0d6870113a9 0x45608a80e68e43 0xfe61fb83f90179) (w 0x178a3f8c0ab0e7d 0x6b437988b1093a 0x1fc418b82ef0e42 0x1c961df82430e4a))) (q (q (w 0x1dea3f8c0ab0e79 0x2c43f8485385ca 0x1d6a392c2430e4a 0x45416d47f18162) (w 0x52c4bc411585aa 0x14243f389f90a66 0x1d844ed85e10fd2 0x218449087e290c3)) (q (w 0x90e1df87250486 0x189445283050de9 0x1c960be878a860b 0x117c29085090739) (w 0x253421e85e10c16 0x1bcc38085830c02 0x6b413282ef0e42 0xb32430c5eb062e))))) (q (q (q (q (w 0x1a2c45289d508f2 0x19243924865862e 0x276c417831710ca 0x21843d187ff0ede) (w 0x202c3fb876f103a 0x1ffe3cc85e08e4b 0x1f941df87bb0e4a 0xee44e147258486)) (q (w 0xb3c458860b0a42 0x1c840d686f30e02 0x1fdc40585eb05de 0x1dbc1df87bb062e) (w 0x1c9420282430fca 0x219605887a2835b 0x6b61218725035a 0x90e0bd81690db9))) (q (q (w 0x183e1eb83d50c1d 0x5ec0b4809b0db1 0x5e4148472582f2 0x5a436f42918582) (w 0x26c01886d890e3 0x23a6054853090ff 0x2294348849f13a9 0x275224fc6e70de6)) (q (w 0x180424e84a10cfe 0x17ac18b81c3093e 0x19fe054879e893f 0x1f843a6849f05de) (w 0x127e1df89310f6e 0x127a475c113092d 0x108c12a449f8cc6 0x108e18b8625114a)))) (q (q (q (w 0x2412480c66d10b9 0xb3441789078846 0x240445289d508f2 0xb362f5831705de) (w 0xb3441cc8390f45 0x1522166c5e30952 0x229412a860b0312 0x1eea2a4c3170c4a)) (q (w 0x127c3f283bf059a 0x24042f58906859b 0x234a488c2ef120f 0x10642f1491b87f6) (w 0x275405c891b104a 0xc5c31288a50dea 0x1e2c2db85ae9237 0x140426581f3105a))) (q (q (w 0x17b41818905059e 0x246c336868b0dce 0x6b41778911105e 0x127c3f283bf0f76) (w 0x127c1668865059a 0x20c44988822835b 0x2bc34041f3835a 0x14f411e8124859b)) (q (w 0x14fc37241238246 0x6b44d74125910a 0x116444041ad83e6 0x14f442680d70512) (w 0x2cc36040d78dd2 0x1ce43ac80310142 0x8f61c387b883e7 0x23fa1dfca390cc1))))))) (q (q (q (q (q (q (w 0x324214449f8aaa 0x2841b640c98802 0x15ae018856b0166 0x16be10982151131) (w 0x198630383490359 0x2502372c14b0031 0x7c42ff486582de 0x17ac34186e9128e)) (q (w 0x22062ec89aa8d07 0x1d4a22cc4590c01 0x147445f48998152 0xdaa488c38911ff) (w 0x13447f491b815a 0x26c27e491f8712 0x24961f980d889fb 0x24ae06c819707e5))) (q (q (w 0x14ec1f980c501b1 0x1340e681d10442 0x175c3eb49338a3a 0x14ec50d80768faf) (w 0x65c0e449418a3a 0x250628e853b1282 0xf2e3a780310795 0x8dc1a68107047d)) (q (w 0x3842fd8014847f 0x25660c481b281c3 0x63a390c7210f65 0x25761638147828e) (w 0x2294348823f13a9 0x1afa11fc6e70de6 0x149445b4107820e 0x149405084d0916f)))) (q (q (q (w 0x2863a787890ad6 0xf4c1eb83d51001 0x14961ea872089a3 0x134640383f709a1) (w 0x1ea2b5c5db12f5 0x66c414402b8056 0x1c8647a873e80f7 0x16e405481710e75)) (q (w 0x1d020b8c2c11132 0x1d06172894f0152 0x71a135c26b0511 0x89c0d14801808e) (w 0x3b62ec80ec8347 0x1d2a113c5d1126d 0x1754404474b8baa 0x22662e9890e9013))) (q (q (w 0xa3247ac5d31251 0x16e4432428d84f6 0x3262ed80c890cb 0x1baa27ec0a909f9) (w 0x32c37a46eb8196 0x166e01a859a8deb 0xe821f3c50b07cd 0xbec07043a18b4e)) (q (w 0xa462dc829081c3 0x20520afc5db02bd 0x176444748158b4e 0x230e15d88c2911f) (w 0x178a23ec5cb08f9 0x32c2f245cb8196 0x1d65198074921f 0x21ca287c50f12ad))))) (q (q (q (q (w 0xbcc0924873800e 0x24a628285e4824b 0x221a497c2b7125d 0x32c21148878bb6) (w 0xefe51983be8847 0xc122a4c0cb0a91 0xbc409143058196 0x3ee28a80fa8247)) (q (w 0x11f2461c5d51185 0x9ec03a44318862 0x11f62ec850e80eb 0x24ba287c5c31251) (w 0xbcc06b49298bb2 0xd2c03e810681af 0x31c44f4107869a 0x24de3d087a7125f))) (q (q (w 0x1f542f981070c19 0x36a399c60f0e66 0x255e13685f312ba 0x40c1b2858f0531) (w 0x1f4a4afc6bf12bb 0x1db24b1c7d51402 0x9ec17a82a700f6 0xacc2ec8a2880f7)) (q (w 0x25c6159888092cb 0x255c24186550da9 0x251c305821b0a4e 0x189411188a501b6) (w 0x5242ca452784da 0x191432983f9031e 0x1db2033c0eb00ce 0x16244924149923e)))) (q (q (q (w 0xbd41e38335066e 0x10cc0a480c70bb6 0x2a439c414984e6 0x2424252891a87f3) (w 0x20cc41380c7130a 0xb4c39885e30866 0x84c03345958b82 0x229437582f912ba)) (q (w 0x1b9c376807d0c4a 0x32c16780e510d2 0x99418b85eb05de 0x182c10d810680cf) (w 0x229434786eb0c1a 0x17b433688570c4a 0x17ac17780cb062e 0x10c1bd894885f3))) (q (q (w 0x220448846538a2e 0x195615d804d0756 0xaec47c89330711 0x257a47cc04d11fe) (w 0xd34375807d0426 0x1a3433d86f90606 0xd9a488c2ef0196 0x136c076891b804e)) (q (w 0x247e25c850b1126 0x1dc02389d701b1 0xcdc19a853b07e6 0x4bc50543358576) (w 0x255e28d88a0924b 0x146c166c2cd11e1 0x12ee25d899a92f7 0x283a45ac0311169)))))) (q (q (q (q (q (w 0x28c1b3497d8a7e 0x1e3a046c415011a 0x1e82051c6d30062 0x152c26d49878142) (w 0x25f60b1897c931b 0x22c429e83b908c1 0x152c2724993929a 0x266e0358498932f)) (q (w 0x1de401880e10db9 0xc407086d2933b 0x121427740e18f1e 0x9cc15a82f489df) (w 0x1ea4d5c7cf134b 0x20a415a85950bb2 0x22f418883091356 0xc242e081e7134a))) (q (q (w 0x1cf401884fc83cf 0xe141f045958eee 0x253a1c2c3630d26 0x10b42cac1ed0b2a) (w 0x10cc11e88fe8d27 0x1efc3ae85e3009a 0x17042f085030a12 0x26ae02688fc847b)) (q (w 0x79e18b81e70479 0x140c1a989711041 0x1f343db82750bc2 0xc4418485c103ce) (w 0x9ec32a41e7862e 0x17843ca81f712e3 0xc4418485c101ee 0x3f406f8498935f)))) (q (q (q (w 0x211c2d58057130a 0xbec46581d7126a 0x1d6439c81df026e 0x140c28487730e12) (w 0x181c13d8655111a 0x94c4e940df8612 0x1f543af819b0576 0x223428085030a12)) (q (w 0x26bc18880df0ef6 0xd4a06fc317047a 0x1edc2f0827b0caa 0x170406f823d8f9a) (w 0x79c18b83110612 0x37c177869281bf 0x16241c940df83ce 0x31c2468387051a))) (q (q (w 0x79c45e882683cf 0x223428085071066 0x1f4c18b87bd0b82 0x4dc49a87710622) (w 0x9ec1f686550ea6 0x37c40f87bd0fa6 0x37e18b83110612 0x191a146c5c10cc1)) (q (w 0x10cc3b9876d140e 0x17842f185030a12 0xc242e0827b0caa 0x27ea323c28d01be) (w 0x10cc3e785e1140e 0xc4432381c30c7a 0x18f62e0828d01be 0x276c41981e7113d))))) (q (q (q (q (w 0x31c1f685010ee2 0x10cc41385e10756 0xc2431e87d30386 0x18f62e0828d0622) (w 0x178450385030f7d 0x119423687b91076 0x213c0e1873f0866 0xc5c2e086070c7a)) (q (w 0x170411e828d01be 0xc5c1888309051a 0x8f60f3892e81bf 0x1ee4026838711fd) (w 0x191e15d85668c7b 0x112203dc33500f5 0x1db41c383ed03ce 0xf1c03d41e78ee6))) (q (q (w 0x10cc4bb81e70576 0x178c28085030a12 0x2dc093407b8bc2 0xd2403d40b78482) (w 0x1ee2e0828d0c0e 0x242a0f3c8e90eb5 0x1e8402688ff0842 0x79c15d88e9126e)) (q (w 0x14c428185090866 0x170414685e10bc6 0x19c42d287da8843 0x1db410b80c7070e) (w 0x195638487730eb2 0x26c354802706d1 0x23e449283931292 0xaec1e383ed009a)))) (q (q (q (w 0x3dc32a40278a02 0x14242198977004e 0x178c29885010a06 0x189c2e086070bc2) (w 0xa341a4807b0842 0x1ee47487a4804f 0xdd400640f7804e 0xffc1e680ed10b2)) (q (w 0x24241c385b30b56 0x3b62ed8a07130a 0x20cc4ed86470ee1 0x10cc41380c701da) (w 0x16f42f085e30a02 0x1d4c09b80f7050a 0x170414680270e62 0x26142ce80ec804f))) (q (q (w 0x10cc31e87be81db 0x1d742f085e30a06 0x9c16985c1051a 0xb4307895e81ef) (w 0x8d43738625114a 0xd3403e85c1119e 0x85405b43758696 0x2de03e860b06ca)) (q (w 0x63c09381030529 0x199c33586510c9e 0x192a0c7c07d0482 0x16bc09380bd0c86) (w 0x9bc138818f00c2 0x253420384c70c7e 0x1be431886e91162 0x1f41ba80b70e02)))))))) (q (q (q (q (q (q (q (w 0x140c2f5834b069a 0x17042f184330bc2 0x11e422a893480c3 0x229437489d51162) (w 0x4dc030868b0d1a 0x1862e0849b0a62 0xb0405488fd0e75 0x1a4c05bc04d0a3a)) (q (w 0x1d7a093c2ef05e2 0xbbc093875b03e6 0xa3403082f105ca 0x18607b80df05a6) (w 0x3de3d383870f41 0x1d4c43080a90f49 0x203c01387bd0ff6 0x1e92093c0610b82))) (q (q (w 0xe1c41980a9120e 0x10cc413804d11fe 0x63e3a985c10bc6 0x1dc40c782ef00f5) (w 0x9c03087bd024e 0x14744d54027851a 0x2fc36f40618582 0xf1c492884480f7)) (q (w 0x207a093c2bb12ee 0x49a0c7c02705a6 0x178c2818821009a 0x132c4a641278bc2) (w 0x213437485ed03e7 0x178409387b71222 0x181c1a480a90f3e 0x37c146849b0b82)))) (q (q (q (w 0x1d3440f87231006 0x37e013818f0ed6 0xd2406f88410cfd 0x265a013c0270e9a) (w 0x58406b40df86e6 0x1ba44a68541051e 0x9a40ac896881af 0x224406b4005800a)) (q (w 0x140b0828e824f 0x253424f860a800b 0x5662f586f30e02 0x14ec2aa85450af5) (w 0x12142468609002e 0xb720b0c51908f2 0x17ec0f282d501ea 0x3d61408465002e))) (q (q (w 0x58438081270df1 0x26c36e80f5095a 0xe44b887af0f72 0x1344a488ff06e6) (w 0x17ac28c83ed0ca6 0x17344434127826e 0x63e3d587cf0576 0x49c39f83ab0e9d)) (q (w 0xa340e18433031e 0xc4418485c1004e 0x25c438b418f862e 0xc5c0c783090e26) (w 0x13420c7c28d0622 0x1ecc1d588070866 0x10cc0a487a0842b 0xaec1d588810386))))) (q (q (q (q (w 0x6ac303834904f6 0x8540c787210612 0x17ac18b8309051a 0x1f240c787948293) (w 0x526188814911d2 0x164c23d804708dd 0xaec2e6851902ea 0x8561848970831f)) (q (w 0xb7449a848d01cd 0xa0401883af0cde 0xc741c484c90026 0x8b427983f30352) (w 0x263c2bd88ff118a 0x153428c83ed009a 0x1de4073c25302ea 0x9c30382150e2a))) (q (q (w 0xa3418b81490612 0x279c020892c842b 0x5d42e68593031e 0x1eac3bd82bb0a9a) (w 0xc4418b8149042a 0x52601385190612 0x13419a803911fd 0x26c39f418f92e2)) (q (w 0x49c39f42158486 0x85449982c10f26 0x10cc2e087130f72 0x49e02688ff0072) (w 0x15240ab853908f5 0x1e8417c80671202 0x139c25c85310152 0xa3424d83890e4e)))) (q (q (q (w 0x10cc2f581ab004e 0x35e42680d680cf 0x91c312802d1222 0x17ac2e082651202) (w 0x155418a84f0805b 0x15ec31886c70312 0x1c0437e85450946 0x12340b080170a76)) (q (w 0x1b6407a8935090a 0x2a404d87250f4e 0xdcc32983ed026e 0x14c428c804d1292) (w 0x49c0338387005a 0x13447f83830072 0x14640c781c30bd6 0x126c0a485c1004e))) (q (q (w 0x23a43cd40f5851a 0xd8c3d988a51202 0x41a093c5eb0b82 0x1a3437c89d50aae) (w 0x24cc160879301ae 0x1ee41c387bf042a 0x10cc2f587130f5e 0x23fc01c85c1024e)) (q (w 0x14640c781c3009a 0x586146849b004e 0x24d434684551091 0xd1407f848d0cbe) (w 0x1b6414084bd1422 0x2a404d87250e1e 0x181c1a48531026e 0x13447f80670ca6)))))) (q (q (q (q (q (w 0x70c0938161005a 0x126c0138519031e 0x63c09380f5051a 0xa3401385190292) (w 0x73c05f892a81eb 0x228401c853b11ce 0x194c02688ff124a 0xa3407fc2bb0a32)) (q (w 0xd9432f4161804e 0x35c34686f9069a 0x8562f585c1031f 0x90616081791265) (w 0x1ebc3dc82150f26 0x49c21980270e26 0x70c02688ff0072 0x856146849b02c2))) (q (q (w 0x155c2758863020d 0x17ac2e089d50c16 0x1a44341834a8487 0x9b412187010df2) (w 0x1784054879501ee 0x10cc24d85c10a62 0x854016804d11fe 0x5840e1812701ea)) (q (w 0x3d6146849b0292 0x3d439382410e1d 0x23fc01c8215005a 0x49c2198027009a) (w 0x5240b0849b0386 0x1ac02c402d851a 0x6a41a282070062 0xe1c0e5822b0992)))) (q (q (q (w 0x15340ba825301ce 0x3fc32987790f72 0xe428c894906e6 0xf6202cc04d11fe) (w 0x108c4ea80e108f2 0x24042f08531114a 0x1dda070c5eb0b82 0x13140b8853110fe)) (q (w 0x19c1c380e1004e 0xb4303834900b2 0x25241b988ff0ca6 0x49c2198519009a) (w 0x9c07f81490386 0x84435f4059851a 0xd34080894700fa 0x1a441a382670696))) (q (q (w 0x94c03081590f26 0x170438987ab0ef2 0x6244b140678bd6 0x189421182550a4e) (w 0x6ac2e089010bc2 0xa5a070c4330bd6 0x72c0ac81890c62 0x1e540ba825304da)) (q (w 0x1e22073c5190eee 0xb0403081791266 0x16403380e101ce 0x70c01c8433024e) (w 0xfb402680ff11fe 0x1464262828d0936 0xb40a485c1004e 0x54407782dc805b))))) (q (q (q (q (w 0xabc30984dd0b32 0x16613d85db018e 0x152c2a284ef108d 0x1b0425e814b00b2) (w 0x176c076809b055e 0x1c2439c876d018e 0x16613d86530a2e 0x30c0c489d900ed)) (q (w 0x1e443781b3006a 0x1adc25c86bf0056 0x1a3432c89771052 0x1c9c3f980d713b6) (w 0xc6c013828d0936 0x56c11c84330632 0x1adc015886e80c3 0x56c11c868d0cb2))) (q (q (w 0x19c426828e80cf 0x56c03080c70bb6 0xa3424d827b00b2 0xc240138517005a) (w 0x70c21983190636 0xac4ac897880c3 0x19644ed86b70f7e 0x1ee406b82390d1a)) (q (w 0xab438987af0eba 0x9c146849b00c2 0xc6c18b81ed005a 0x1860e184330632) (w 0x201c07689db1025 0x38638f87670f66 0xc5c0e1843300c2 0xa3401680270a2e)))) (q (q (q (w 0x3b44ed87a680c3 0x23a438887a101cf 0x9c28b802d00b2 0xc5c3908309051a) (w 0x1860e1843300c2 0x25dc06386f100cd 0x10cc06b89db0f9e 0x1f143e487950386)) (q (w 0x1104474875f0e2e 0xc4418d831900c2 0x9c329802d0936 0x1d8c0c74061851a) (w 0x19e2f585c10e0e 0x24d206bc71101cd 0x14c423c8455026e 0x229437489d51162))) (q (q (w 0x79c324868b0d1a 0x1d9c03340e78b82 0x126c03080e7107e 0x1d7a030c02d051a) (w 0x1e2202cc75d00b2 0xc436940678796 0x276c04d80a281cf 0xdcc4ce40a38a62)) (q (w 0xdc1b883cd01da 0x28c2eb8979070e 0x194c28b80670a62 0x276c3ea40ef862e) (w 0x176c157803701da 0x11043e786f1018e 0x70c219805901de 0x9c3298517005a))))))) (q (q (q (q (q (q (w 0xc441848061051a 0x10cc0e14059862e 0x26c01886c081df 0x11e41cf866c81eb) (w 0x170422a89351382 0xd2c108810681ff 0x2294348894713aa 0x22c437386f30446)) (q (w 0x3d43af826701fe 0x1c1c39c8759026e 0x3d62e0849b0ece 0x27e4083c0310ef1) (w 0xb429880a3047a 0x9c329851707da 0x2182093c28d00c2 0x9944808525048e))) (q (q (w 0x5262f585c10526 0x524219812700cd 0x9c329806101ea 0xa3402c81c3005a) (w 0x1f5401b80ec80cf 0x3fc3e787ab12c6 0x131429889db026e 0x70c21980270a2e)) (q (w 0x3b439940ff851a 0x17c389872713b6 0x8fc45286910052 0x3fc45886e70de6) (w 0x3d40a480e100ce 0x194c28b802d0936 0x70c2198061004e 0xa614685c100b2)))) (q (q (q (w 0x16941c9819d0b11 0x25e41c3805f93f2 0x261c09382930146 0x70c219865307da) (w 0x18401481e7051a 0x19e013802d0a2e 0x35a051c8e90f41 0xa34051872111d2)) (q (w 0x1e82051c0270a2e 0x17c4bc40d78152 0x1f5202fc7a701ee 0x14e406d886513f2) (w 0x1ba41a5894d0362 0x1c0437c86910c62 0x22dc3c740db8526 0x182c23c85550fae))) (q (q (w 0x35c02f80db13aa 0xa4c2f0853113b6 0xa40f380670146 0x145c1f685eb005a) (w 0x70c2198061004e 0xa614685c100b2 0xb7c13a829107f1 0xbc4429402d8e82)) (q (w 0x17e10d860a80b3 0xd8a030c19102a9 0x17bc22c40678bd6 0x35e2a086048147) (w 0x1c9c45440db88be 0x123c30140e18fe6 0x201a076c61b0c32 0x38207ac3d30836))))) (q (q (q (q (w 0xf5407a40e1900e 0x45c226849481eb 0x1f4418587ba81ff 0xdbc280838e824f) (w 0x54606589308293 0xa9a0b0c54b0d45 0x279c3c741718672 0xe3a0c7c15702b6)) (q (w 0x1034076404b8096 0x15a430c40ed8baa 0x6462ea8077081a 0x15fa0f3c3f11311) (w 0x157c289853b010e 0x81e4338604810f 0x10a210ac44b0931 0x1cf210dc3ff0922))) (q (q (w 0x722115c73b05da 0xdf44c6423d82d2 0x7f613f81fc847f 0x2682120c55d0dc1) (w 0xa9a11ac313046a 0x6b2121c2730562 0x154a12ac141122e 0x53c15342698a2e)) (q (w 0x16b4518414f8296 0x7ec0a283eb01da 0x6041b440ed84ba 0x3a20b7c53302de) (w 0x3a62fb85f5002a 0x6062f085850ddd 0x25d20ccc19911b5 0x144c4b341fb8a7e)))) (q (q (q (w 0x146404b426f8baa 0x9c62e885c8812f 0x193420642ad8a26 0x25a2157c5d5054e) (w 0x56c132818d1322 0xbe6082802a85db 0xa1a0b8c5d502e1 0x7ce33686e703e6)) (q (w 0x106a189c5fb0b69 0x7e416e431592de 0x2141c741f985ae 0xc662af8a34810b) (w 0x1c740fa859111e5 0xd9c1b5841483eb 0xec400b800d002a 0x32c2e287a08637))) (q (q (w 0xcd60c486ea863b 0xd1638d82ef0e21 0xa6c14b810d0179 0xd8e19789a4817b) (w 0xd9620080c10855 0xdd628988151101 0x6b21bec44d0d41 0xffc21283710922)) (q (w 0x32c2f043718196 0x36c051869a871f 0x23bc470439f8a7a 0xaec2ed80c7127a) (w 0x13428a81cc8757 0xec6284838e875f 0x14e41e3c5171285 0xe1c4f787e68797)))))) (q (q (q (q (q (w 0x1fa43f185e70a12 0x1fac49885c30b8a 0x2ac3f084370386 0x1b0c374897e879b) (w 0x41410c802a87b3 0x1a441a581b50372 0x152c00641b58cba 0x101401441b98a8a)) (q (w 0xfae32087e88433 0x1f40d8863b028d 0xa5c16381010426 0x18c41a383b3069a) (w 0xc2c13685c70d22 0x40c25086be828f 0xecc1a6821300fa 0xa642f882e50c02))) (q (q (w 0xc2c13685c7052e 0x24421f80dc8427 0x1a2c11182c90212 0xc2c13682990426) (w 0x17fc30083b90bc6 0x171c2f081470de6 0x230a0a3c5f105ca 0xaec13e81931002)) (q (w 0x1006054875487f3 0x1072203c0291041 0x10861af8359065a 0x20da220c5d30c31) (w 0x17c42f587d50652 0x1a7c22284e88897 0x10040a887a6888b 0x11340558820889b)))) (q (q (q (w 0x63c3d3444d8eaa 0x271426d418f8802 0x2bc147868110ae 0x99c16544598b6e) (w 0x8f60c9823c8597 0x117e17b832306a9 0x14742bf8a1f03cd 0x17820f3c3f100da)) (q (w 0x39a0f9c0cb03e6 0x212a073c09b014e 0x2474410447b809a 0x22e434f846b1052) (w 0x11344178755026e 0x18ac4db88888923 0x2ac20344958a7e 0x1e9c1ef8491106e))) (q (q (w 0xf7e3aa83490802 0x1e3c3aa80e70fa9 0x10043d382f305d2 0x11341f5882e81cf) (w 0xf7c20087a70006 0x3c424c825887d7 0x1cd4076832d02be 0x50c12e82c306ba)) (q (w 0xf7c3f4844d105e 0x3b442e87be81db 0x112c30086f31122 0x50c161825d06ba) (w 0x1fa420087a701ce 0x2084231845507be 0x3b6226882f07d6 0x1424419818f08b1))))) (q (q (q (q (w 0x3b43b985e10a02 0x39c06587350826 0xfac41084010f4e 0x1fa40a188b908aa) (w 0x39e226882f07be 0x2ac36f83450051 0xae415a86db0da2 0x1cdc0088007001e)) (q (w 0x173401a80371012 0x1a403883a70e2a 0x2ac45d40ed80de 0x1bc03482ef0432) (w 0x2a4388415f80e2 0x1c00786d102be 0x3b419186db0022 0x1cdc0088007001e))) (q (q (w 0x1a403883a71012 0x1c5401a803700de 0xdc01a893e81db 0xe449e415f8e2a) (w 0x1bc4155418f8e2a 0x1c5401b80350572 0x122c2244219800e 0xa436689310e5a)) (q (w 0x63c36f82190db6 0x57c38880cb05d2 0xe40088007001e 0x1c220afc0ed0e2a) (w 0x10cc2e5418f8576 0x96605586d08433 0x22ec0088007001e 0xd449f87110432)))) (q (q (q (w 0x57c39480370e2a 0xde034807100de 0x10d406c81430e59 0x176c3948033006a) (w 0xda01ac715006e 0xae401a4069883e 0x63a01ac0690e2a 0x17342ec80e713b6)) (q (w 0x175403780350686 0x1c407682c5006e 0x22fc39640358e2a 0x140401c8033086e) (w 0x1c00786df0bc2 0x96401a85c70022 0x178c0088007001e 0x2662003c0350b8e))) (q (q (w 0x15142bb400f8a0e 0x220c0b1804e8023 0x15143b4403384ca 0xde28580e6806b) (w 0x39a01cc4e70711 0x12fc073404f8972 0x1be2af80e680d3 0x39a038c4f501cd)) (q (w 0x13dc07340ed89f6 0x63e27c80e682bf 0x6a210cc4ff01cd 0x139c26441a989ce) (w 0xc8e28880e684b3 0x39a1a2c5d901cd 0x175c07343898a2a 0xf7e2e880e6874f))))))))) (q (q (q (q (q (q (q (q (w 0x39a0cdc19b01cd 0x156c07343eb8982 0x101e2b280e68803 0x39a20fc56101cd) (w 0x67c0734387870e 0x6560ca80e6833f 0x39a224c4f301cd 0x67407341a18342)) (q (w 0x112e46980e6833b 0x39a226c97901cd 0x14cc07344918ce2 0x12864e780e6893f) (w 0x39a195c32b01cd 0x150c07344a389be 0x12e644e80e6895b 0x39a25fc8ad01cd))) (q (q (w 0x242407344c19126 0x13262a880e6898f 0x39a265c9ef01cd 0x280c07344df93d6) (w 0x13ae50380e689d3 0x39a277c9f901cd 0x7ac07342d985b2 0x13c62ba80e683d7)) (q (w 0x39a279c7f501cd 0x2614073417d82fa 0x3e607c80e689eb 0x39a0efc1df01cd) (w 0x227c07343e787ce 0x69e27381a689ef 0x39a23ec47d01cd 0x21dc07344f99252)))) (q (q (q (w 0x3ee07d80e689f7 0x39a27fc78501cd 0x1c14073450b8d96 0x144e48180e68a23) (w 0x39a113c22701cd 0x2544073428b8516 0x149627385dc8a2b 0x39a293c84501cd)) (q (w 0x228c07343a18742 0xfe01f80e68a67 0x39a2a1c88f01cd 0x27cc07344a5894a) (w 0x154631980e68a93 0x39a2abc8dd01cd 0x2594073455b9102 0x158651d80e68abf))) (q (q (w 0x39a2b2c91f01cd 0x282407345698fae 0x6460c880e68aeb 0x39a043c08701cd) (w 0xab4073427184e2 0x9be13780e6855b 0x39a0b7c16f01cd 0xebc073437586ea)) (q (w 0x6660cc80e6875f 0x79a073c31901cd 0xfc402541e789ce 0x843d6404b8a3a) (w 0x1eac083873e8043 0x31c15c801a820f 0x46420e43198de2 0x16cc2d3835f06b2))))) (q (q (q (q (w 0x1c4214119800e 0x1de003807689cf 0xfca2c2c0070d01 0x1c29743f3800e) (w 0x10be003842e8a5f 0x7fa29ac0070a69 0x1c23741ff800e 0x130e00384c288df)) (q (w 0x138a267c007099d 0x1c20644e3800e 0x34600380d0881b 0x252078c00701e1) (w 0x1c1b54095800e 0xeb600383ac86d7 0xdb22c8c00711cd 0x1c1b3436d800e))) (q (q (w 0x148e003852286cf 0x132229dc0070a75 0x1c27844c9800e 0x96e003825a89e3) (w 0x2022c6c0070b19 0x1c20e4081800e 0x13e600384f8883b 0x149a145c0070515)) (q (w 0x1c48b4527800e 0x75e00381d68b27 0x25022d2c007114d 0x1c2b245af800e) (w 0x16f600386a88acb 0x2322e4c00712f5 0x1c0c8408d800e 0x21e00380868323)))) (q (q (q (w 0xaba2e6c0071235 0x1c09442af800e 0x95600382548253 0xb32222c0070889) (w 0x1c22c42cd800e 0x1086003842088b3 0x452003c0071165 0x45600981db0062)) (q (w 0x18614081e100c1 0x884087808900ed 0x1aac153408986b2 0x7860cf84b9021f) (w 0xeba2e8c0c300ed 0xa921d7c2bb0336 0x3c41ae45d78186 0x1776281838e8bb3))) (q (q (w 0xd92301c06f0c2d 0x2940b7460f870e 0x5be1748854814b 0xbcc1a681030cbd) (w 0xf7c03786188207 0x2172313c5f90c27 0x19ec426878b05e6 0x10f41dc810a8c57)) (q (w 0x182c29e88b1129a 0xbcc06585eb13aa 0xdc02782708c67 0x18cc41887ff0c77) (w 0x19b442b88a50dda 0x1dbc4e885cf0316 0x1e2c17980cb0fee 0x18ac375818904ca)))))) (q (q (q (q (q (w 0x97451184f08317 0x215c34781030fca 0xab441685a9110a 0x202c39583df0c76) (w 0x17c31942ad84ca 0x17ac06586ed0df6 0x55c43e81ac80bf 0x20c402f885712d2)) (q (w 0x32c3fb8389055a 0x274a02fc18904ca 0x20c2156c25d0586 0x146415644f1911a) (w 0xbcc29f8032855b 0x40c15687e48067 0x1cac46b88570d1e 0xcc41681891016))) (q (q (w 0xa64375818b00be 0x1e2c06582650c56 0x97428c887a8207 0x17c019882d0312) (w 0x32c13282990dd6 0x1a344268288855b 0x8c40b5428985e6 0xab43f282890696)) (q (w 0x20b408181570a32 0x6240c5805f0066 0x32c31582990dd6 0x17e132878b05e6) (w 0x16642d584151039 0x184c1b7840908aa 0x14fc01984d5092a 0x20c4339885f02b6)))) (q (q (q (w 0xbcc4e885e5111a 0x145c41641038196 0xe20b5c5010206 0xddc21c8391082e) (w 0x405e418b903a 0x19140c58433007a 0x18dc07586350d66 0x8ec119803b021a)) (q (w 0x3c17681b70536 0x202c3958507031a 0x18940ad82650196 0x2744339862d0cda) (w 0x28c1c2400185e6 0x17ac190853d01b6 0x1fdc21988d11062 0x1bb433688a50196))) (q (q (w 0x417989d110ae 0x1812007c30902d6 0x1f041fe871908aa 0xf1c4d385390a8a) (w 0xbcc4e888570dda 0xc240b58001009e 0x17c007881d0b6e 0x606585e30f16)) (q (w 0x441687990205 0x1e2c02f83090356 0xedc20484608003 0x4942c585ef09a6) (w 0x202c3fb853d0bfe 0x215c376867310be 0x14fc0b18265110a 0x32c41685e305e6))))) (q (q (q (q (w 0x55c22c400f8f16 0x5ec04f8590807b 0x28e02685c902d2 0x43b780bd8a32) (w 0xef41ca40db801e 0x76423840eb8786 0xd240d685d301d6 0x207418480cb0006)) (q (w 0x6b4308812681d7 0x5da081c3ff0fca 0x40c12e82c3122a 0xa4c0658751009a) (w 0x15742fa84408207 0x59c3a8410d8612 0x6b412e82c3122a 0xdcc08187c1021a))) (q (q (w 0x13428c80cb06f6 0x135c47580d8824b 0x6b400c82c30182 0x4340b4817b0b2e) (w 0x1f042a284e5119a 0x13428c839507ca 0x13407581250206 0x17c06580db0952)) (q (w 0x43b7800f0a32 0x3c41ba40018b96 0x66c15b825d0c9a 0x17e0f283ac801f) (w 0x32c2d289c70edd 0xe400087bb0baa 0x58c28181f48183 0x20b206dc2f30a7e)))) (q (q (q (w 0x3063c580db0182 0x1dbc15d88ef0cad 0x31c2ea838f0a0e 0x30600087bb0182) (w 0x36e1c389a90a15 0xae419780f309fd 0x12a418a40eb8baa 0x2bc3368479103a)) (q (w 0x16b43f682e70c42 0x32c3a582a90fa2 0x3ce1c188250baa 0x1a3c0d9802b0af1) (w 0x215c186830f0c5a 0x99c17385830ce6 0xae11c815b05e6 0x3fc16b8177060d))) (q (q (w 0x12e42ea82850c42 0x1f9401587d1006e 0xa7c405818901d6 0x36c03784cb01e6) (w 0x1eec23e876f0c76 0xce4060878b0002 0x1f9401587d10bf2 0x1dbc31d818901d6)) (q (w 0x1eec3c5880b08fa 0xe3a075c0c10002 0x16c413740f38f32 0x3cc15d819b0556) (w 0x43dd85d501d6 0x13429340eb8182 0xfc41ca40f38576 0x18ec1bd81a100ee))))))) (q (q (q (q (q (q (w 0x12fc00c80430646 0x3fe05f80c300de 0x1e6448780af0951 0x36c25f801901fe) (w 0x2fc06180f300de 0x43dd80c101d6 0x14e44a187de8183 0x36e01b804f0196)) (q (w 0xa3a075c04d09f1 0x2244075876f02b6 0xdc06d85ff0de6 0x36e06385eb05e6) (w 0xbcc3b787990301 0x17ac06d800f105a 0x140c25b897c81b7 0x291400c40eb85e6))) (q (q (w 0xae440c841d047a 0x3ac41680ff8a2e 0x36e05f80c301b6 0x127c4fa84a90b95) (w 0x11f426481830092 0x36c15c82850516 0x30441880cb035a 0x9fc00980090f16)) (q (w 0x40e4ed80010f76 0xcaa086c0130cad 0x19b44a588a513b6 0x117c3e882e70b96) (w 0x36c2f580cb0ea2 0x129400d8018824b 0xae408680ff0516 0x20c406581ad01b6)))) (q (q (q (w 0x1e2c00080c10f76 0xb3400d86e481ff 0x6cc32d828e821b 0x49411880d90076) (w 0x56c081810d103a 0x624096851705e6 0x36c07f832d054a 0x6b415c878b1062)) (q (w 0x43dd80cb0182 0x1dbc46f86568077 0xae407f832d0076 0x20c406581ad01b6) (w 0x1e2c00087bb0182 0x1a544ff87d08077 0x3ac37983451122 0x36c01d882d119e))) (q (q (w 0x30441881ad0572 0x32c17980010f76 0x29425440018f16 0x13c03784a103d6) (w 0x178c4ed85010f32 0xee3b785c7120a 0x16341ab813f099d 0x30628d8980814b)) (q (w 0x178a000c0011071 0x5940b340db8426 0x8a2075c00102e6 0x3ac3a840ff84fe) (w 0x40e28e8a1c81d7 0x1f443dd81270751 0x41298102821b 0x9cc063855e8207))))) (q (q (q (q (w 0x171c3d188250f76 0x49606585c30b8a 0x49e33d884d10d9 0x49c086412d828e) (w 0x94c02688c50312 0x1eec0968503105a 0x178416082bb0f46 0x202c3fb872b0206)) (q (w 0x49407587d10002 0x40e05f874a81d7 0x6b42fc85dd0c25 0x20b407580cb0692) (w 0x138c10b8750821b 0x6b400080eb021a 0x249a086c0cb0692 0x49617d876509c6))) (q (q (w 0xdec3a880310032 0x5d428c89e70a9a 0xd2406581ad021a 0x20e4000825301d6) (w 0xc0412789f68033 0x1d4400080190fca 0x65c4c588e28033 0xafc05240eb8b26)) (q (w 0x4d400340a584ae 0x441881ad051a 0x2062086c751103a 0x1e6427841278032) (w 0x243400c817d014a 0x185a052c00103da 0x20f404d80e906fa 0xd6c19984cf0102)))) (q (q (q (w 0xc1ef806f0986 0x2943d180cb021a 0xd2412b890d026a 0x1d4440e800103da) (w 0x22f44684081824e 0x641c785010f32 0x6401d40a58196 0x9cc10b85428033)) (q (w 0x1e8c00c87bb056a 0x1f941468831014a 0x43a881270102 0xc6a000c8d9103a) (w 0xf5c276401987fa 0x141c1c7403b87a6 0x19d41f9869e8103 0xbbc01440a587da))) (q (q (w 0x11ea086c80301d3 0x1f7412e88c909b2 0xe40528817021a 0x1341f689490726) (w 0x200a052c5190146 0x29400089310146 0x2043b385190196 0x42228806814b)) (q (w 0x203a086c4370866 0x29606580a510a2 0x3b2093c45b112d 0x1a22076c3a7070e) (w 0x4fe00b8015001a 0x20a3c0291005 0x4ec000413d827a 0x4de09b80008277)))))) (q (q (q (q (q (w 0x20b2c46b0001 0x11b4000416787c6 0x5ce234800082d7 0x20bbc48b0001) (w 0x1224000418b890e 0x6de2478000835b 0x20ecc48d0001 0xfb40004213894e)) (q (w 0x8ce1f780008453 0x20a1c1430001 0x1194000423b88c6 0xa262428000849f) (w 0x2098c1310001 0x514000412f825e 0x5060a08000828b 0x2145c4b50001))) (q (q (w 0x12bc000428d8956 0xa7e25880008537 0x125a000c4b30001 0x14640ee42ab8936) (w 0x1b6036825483bb 0x10820b0c3e502c1 0xb0c0754255856e 0x8fe1d1823e81d7)) (q (w 0x2572043c06b010d 0xd240034105820a 0xab60ad8494800f 0x15fa15bc1430515) (w 0xb5e03b842f083e 0xa341458113028a 0xe441dd800c8227 0x8a42c042e78726)))) (q (q (q (w 0x174c0bb874485db 0xa6c045828c860f 0xc3e1c38424861b 0x226409f4315874e) (w 0x12dc01d431b80de 0x9e413b86888077 0xc86055874884f3 0x1a2201dc5030075)) (q (w 0x10dc352432b815a 0xe4c1b7823308b6 0xfd403b85890722 0xf4427b8425018a) (w 0xe9c190880307aa 0x24c44014339870e 0x8cc1c943758642 0xe160ec80770b12))) (q (q (w 0xea640b803f0f65 0x8b419c83750709 0xe1c226804f03d6 0x171c1d44339806e) (w 0x201a19cc3390b82 0xc844018339123a 0xea6114838c8673 0x3d409383ad870e)) (q (w 0xc8440186ad0d7a 0xe1c1c643b78646 0x10dc1d680e0877b 0x194031805d0866) (w 0x200c1cd8399072e 0x16a1d6c3230642 0x4fc20683e5010a 0xe1c275889905b2))))) (q (q (q (q (w 0x205c07087b300de 0x1742e085c50b8e 0xe641cb806500c6 0xa32042c3230736) (w 0x160420f828b0a5e 0xb661e183c50aee 0x134414483ff0629 0xa2640b813f0bd6)) (q (w 0x200c2bb85110802 0x14a414443158642 0xa26190880300de 0x62c0688227027d) (w 0x115440b828d0516 0x216c37d840b00ce 0xfdc20d86ad0d5e 0xe4c1c388070b8a))) (q (q (w 0xc8440183d507a6 0x7c18a82890afe 0xdbc19c832105b2 0x1a942c38374827f) (w 0x200c1ea83d108b6 0xc8c09f42278642 0x21409fc36f044e 0xbc42f485fe8513)) (q (w 0x14e43ee878309be 0x144412e82530a76 0xef426842d98946 0x1d9c16c88170bd6) (w 0x177c1db85090dd2 0x200c09f83230512 0x4fe19c880f0642 0x28dc275831b102d)))) (q (q (q (w 0x25bc452808501ea 0x49c11386bb06de 0xf541eb83e50452 0x21609f83211006) (w 0x15dc2c081d90a69 0xf0c1e2828d0516 0x8a41d68393003e 0x10dc07083870646)) (q (w 0x18c02e80850866 0xe6c1cc839700ca 0x21619c83211006 0x2070c2ff0e05) (w 0x109c06680f58452 0x49e4ed8084819b 0x18c1cb839901c1 0x3861cd805d00ca))) (q (q (w 0x176c06388ef0655 0x214052879b0566 0x8cc0a28000827f 0x49c09f8766844f) (w 0x31420e40c98192 0x1340a180d906ba 0x214052879b057a 0x205c08685e4827f)) (q (w 0xc844018507111a 0x268a086c0850b86 0x1cbc09e82ff0232 0x1bf4363803b0e92) (w 0x4fc267881700ce 0x89c0868767057a 0xe5c032806300ba 0x1e6c2e1839b0732)))))))) (q (q (q (q (q (q (w 0x9a086c085014a 0x2943cd8147005a 0xa32016c321010a 0x13841b9838b08ea) (w 0x2a413b84bd100a 0x15640e882210352 0x3342dc81790a36 0x1d9c160804d0192)) (q (w 0x214052879b0642 0x4343ee802d102e 0x33633480848193 0x33439781270191) (w 0xe5c032806300ba 0x268a064c39b0732 0x1074522827901c2 0x1cbc0938767057a))) (q (q (w 0xe6403185c30076 0xe6c02e8065072e 0xee04280a50f36 0xec3ee81270059) (w 0x205c03386fd0d8e 0x170c06481d902ee 0x22f4403402d810a 0x170c1908803005a)) (q (w 0x2142e18375010a 0x113c22885b4805b 0x1760d6829e8077 0x1f32031c0170f69) (w 0x14ca032c79f1382 0x4c0c140678336 0xb431440858012 0x3260168460814b)))) (q (q (q (w 0x372066c02d0739 0xb435f40dd805a 0x43601681a481c3 0x48a08cc02d0cbd) (w 0xb43324123805a 0x4fe0168992824f 0xe7a0a3c02d05f1 0xb40da4179805a)) (q (w 0xae016802a834b 0x4b206dc02d01b5 0xd843c3402d805a 0xa43cf87cd0ed6) (w 0x291c37b412d85c6 0xe9c1fd830e8353 0x6d61ef8602835b 0x250c11d85450649))) (q (q (w 0x1004008422182e6 0x89e12785308023 0x1c6213bc5250bc1 0x18c11dc3fd0476) (w 0x127c1f389a712da 0x13c2db83770162 0x9e60b2853080c7 0xb5a144c0b50a61)) (q (w 0x7a15ec1450262 0xef4145839307d2 0x8a41918387057a 0xffc08e82aa8583) (w 0x31c2e1868709ee 0x27438642d788e6 0xad42b580c70036 0xbd216cc47304e6))))) (q (q (q (q (w 0x11cc13982b505ae 0x171441580cb0f52 0x127c0a5844c85af 0x14244b588350d9a) (w 0xe9c30783870a02 0x208c41589db0bc2 0xb5c2f18437086a 0x187c097805c8297)) (q (w 0xdcc0ce80170b12 0xef422684ef0726 0x8a427583a7070e 0x6438c419d8646) (w 0x16dc110896d134e 0x20ac219882306ee 0x142441a804f033a 0x11cc0d585e30bc2))) (q (q (w 0x11cc4e3814b0646 0x1524193882a8033 0x20d428482770032 0x12407882f48443) (w 0x50c06c831904ef 0x114a16bc0c70572 0x16cc16c82b50282 0x178406586870f52)) (q (w 0x10cc41585db018e 0x640a582211046 0x20aa110c8350a12 0x32c2e287a905b2) (w 0x142411085e685b3 0x31c2294221906a 0x20ac0a08273056a 0x32c2e282d90f52)))) (q (q (q (w 0x642f082d98b7e 0x6841c242f98296 0x31c2268387084e 0x208c219882b05ff) (w 0x140428385e300c6 0x6411082d905f2 0x1f3a00cc1ab0296 0x672050c7a10142)) (q (w 0xc15b422185fe 0x110c3e342d98fc6 0xbe6008828b0002 0xbc417782e50141) (w 0xbe2187c0290143 0x1e842dc89a70286 0x10cc18787e305b2 0x13c00c85c10bc6))) (q (q (w 0x141c11080630452 0x1d3216cc1ab0a02 0x422186e102d6 0x8a40a180110516) (w 0xb7218ac063061f 0x45c096808509ce 0x126402b8073023a 0x167c0b5829f079e)) (q (w 0x743a683a30b32 0x152c1b984e5072a 0x7614282290356 0x68421d899b04c5) (w 0x57c2bd83e103ae 0x155429087b70f9a 0x183430483170622 0x16642cb87e10fde)))))) (q (q (q (q (q (w 0x1f32096c53908f2 0x74c13182cb03f2 0x1ac08e81170af6 0x1264200853700e6) (w 0x1ae21d843f0dc2 0x1dc0ff841f0af5 0x147c10b86e100ba 0x1ac09f80c90f0e)) (q (w 0xee40968701068e 0x1fbc2f5894d0a72 0x16642cf874d1082 0x6ca035c229053e) (w 0x56c11c8579028e 0x57c0eb81890f0e 0x182418b85550f6e 0x19743e6860d043a))) (q (q (w 0x1bcc08688a50d22 0x141c28085c10dce 0x16642cb874d0e46 0x45c03588b0822f) (w 0x17ac0d5829f08f2 0x8a43f088410a02 0x1ae00c85c10a0e 0x98c1a7807901c1)) (q (w 0x78c37182370462 0x1a443e684810af6 0x45c20085450a6e 0x22c437086f3021a) (w 0x740358455049e 0x206c02785eb0b32 0x1f84420874d0442 0x641148723062a)))) (q (q (q (w 0x6ac280850700c6 0x5342e6401d85b2 0x14dc0ef808500d7 0x12ec4b685450bf6) (w 0x1a9a03cc04f0802 0x183418b87b7068a 0x17414f821508f2 0x1e4370824f0bfa)) (q (w 0xa14032874d026e 0x13c3f085010b82 0x229428381ab06a6 0x19637988910dce) (w 0x2b415481e100f5 0x1edc13a8345056a 0x192418187cd0612 0x5f43c382390d3a))) (q (q (w 0x17044d380650f3e 0x88402782290bd6 0x6ac280850706a6 0x1a4437388a50fc2) (w 0x4dc3a640658de6 0x16e43cf8607003a 0xaaa00ec1ab06a6 0x112c1b88425018a)) (q (w 0x74523881b070e 0x165c2ce85b90f3e 0x6ac1a985070c0e 0xe9c1b886e0803b) (w 0x291c40d84eb070e 0x17ec2fe86e080f7 0x744d3807a810b 0x141c0d58353009e))))) (q (q (q (q (w 0x1c041d287b680f7 0x1b841ff80f909ea 0x8e4523881b09d6 0x1ec3cf817d0f0e) (w 0x269c28087e10b82 0x6ac1a9804f003a 0x1e1a03dc5eb0a0e 0xbbc178879f02fa)) (q (w 0x141c3f0807b01c3 0x22c203dc1ab06a6 0x1ec070860700ca 0x141c0d58353003a) (w 0x2742e6410d8fc2 0x1edc3e684bf00f2 0x12ec20083170622 0x83c03b409d92da))) (q (q (w 0xa7c085812f0282 0x182c306847908fe 0x2741a5868b114a 0x1154032894d0772) (w 0x206c2bd8231021a 0x147c27584010a8a 0x17ac3f785c10c0e 0x7403d822901c2)) (q (w 0x141c0d583530a02 0x504131409d8fc2 0x42c14f81ed041e 0x18342908479019a) (w 0xd2c34588a50c16 0x85c3a640cd8462 0x4843c3805d00ee 0x107c348834d0c92)))) (q (q (q (w 0x1704066857b02b2 0x10ec2f585090fde 0xee429c809d0dc2 0x1944588455129a) (w 0x8a43f080e10c0e 0x13c00e89a700f6 0x140428381ab06a6 0xb74201806a80bb)) (q (w 0x9ec2fe803b0b6a 0xc443db87cd068a 0x136c02e8309062e 0x1944a6853909ba) (w 0x140403d80e10c0e 0x269c04e86e10fc2 0x6ac1a9804f003a 0xee446801d8a0e))) (q (q (w 0x19a02ec0c500ed 0x25cc2694065868a 0x19cc42b885f0dda 0x14ec2bf40678bda) (w 0x1ee0db861500d7 0x14ec3c385830ed5 0x9fc237409d83fe 0x10402386df081a)) (q (w 0x17541fc82bb03a2 0x174c0bb861a819b 0x42e28e82ec81c3 0x1d1441e85f70dc1) (w 0x18742ea840d0c2e 0x21b 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,122059750637664),(1,121501739647029),(2,983017480915942727563738234886),(3,869289846576422965),(6,128657491853445),(7,106115154387046),(8,1058473471150522470),(10,128657491853459),(11,128657491853475),(12,17046683689),(13,101165808402565),(14,7822284248207340503081),(15,1026937276964839561),(16,103366307348534),(19,125358553686081),(20,954832945695694908),(21,29016618013222200527888422),(22,30830043663157188679344134),(23,122060220711091),(24,102815948365981),(25,463926290647785517),(26,1126030764498788522),(27,15638241382),(28,14362927207),(29,954868682642325545),(30,574473397090785156716562972725),(31,1148543813490761830),(34,8560320675682782093445),(37,108864805871761),(39,15369789542),(41,4685959416470888136740),(42,71333560125763489614766213),(44,102266124640317),(45,130857454641328),(46,118209178165392),(47,1058448728246075524),(48,8338770590665645785251),(49,8560320691625163276384),(50,1071982617677865062),(51,32644723678175640747941924),(52,15772442726),(53,1071984268623028382),(54,139648782442614),(55,17114718310),(56,9076870068534930620518),(58,74355837817346209709605008),(59,11678236816),(60,604185772123488610947104571494),(61,77077581294099890051555424),(63,64685353525544476593324072),(64,6912647209),(65,125908847091925),(66,1130520068394278996),(67,9408668232843181301862),(68,58337681405931764204232855),(70,9003002017000365244573),(74,6494033124647932264501),(75,1031438675689709737),(78,524940077454068649297415938098),(80,8560320692169415860285),(81,127558718496937),(82,1841997538375368710),(91,12148088876),(94,15369674921),(96,9003042556541085712517),(100,32040076413534074370097218),(101,974901),(102,631419545555325331443710984276),(104,12819243169),(107,1711418441103540269),(109,940931155359970965451350401030),(110,3501383072076922298811920849334702630886424594),(111,127558718431396),(112,1148555358362910816),(114,4685959419220137009200),(115,1148553157460549734),(116,954832945695694901),(117,7121267467952061710497),(118,1044959372793659494),(119,8523538517),(120,106115691372688),(121,100616656633958),(122,14899478624),(123,896315288739037236),(124,7748454941085408372399395587407974),(125,118210654707814),(127,1107986675685179539),(128,792376530320781445275872280607),(129,1148520721666203795),(130,115463853326544813659791391),(131,819744746271850540),(133,129754184622176),(134,77077802650527373425221716),(135,63475626863283187360505185475377447030),(137,8560280156481415594080),(138,75565907353110007013286051),(140,792310641760670112783140110342),(143,140204243247294),(145,517282368807274444832554790810963528753158),(146,631420753558776215540413472915),(147,14811038588914364519153670),(148,11678261405),(149,69825766793261),(151,10805829728),(152,106113677910112),(153,7896021708000048857174),(155,10805813344),(157,88521223315552),(158,106113677893728),(160,10805715040),(161,12953329760),(162,106113677795424),(164,936857583271878725),(165,139646433239081),(167,9076653869361651818659),(168,6510256181),(176,15973785805),(178,121510330343520),(179,14027432032),(181,121509793472608),(183,208914457518133),(184,9408681751889541742758),(185,121510330736736),(187,140202699579488),(188,14611532720970039525421),(192,4501473983875741229097),(194,539798683283568282616250826892),(197,140202699612256),(199,1071984267951915110),(200,9408965478114632269926),(202,92919941062758),(204,77078097816448050262253670),(205,100616656707686),(206,8449577159745692549216),(207,100616522457190),(209,100067035119783),(210,8782540878925962670389389932396577),(211,819752450236145767),(212,9408870918461617610836),(214,122060220833894),(218,140204511576166),(219,140202699120736),(220,130307497607301),(225,1040472),(234,6778445865),(236,122609976205408),(238,125907236135081),(243,1144011073717936231),(245,1071984269831364710),(249,15200689129418710753330),(250,3984965149811873849380),(251,1026919682362122292),(253,114861087413600143408472100),(254,9076766462650938220691),(255,11879686302),(256,1720444883154165822),(257,14362386518),(259,176478864769084),(260,1950094376739184676),(262,6913007701),(265,122610379268192),(267,11611119761),(268,9076870065234516426854),(269,1148553159608295574),(272,8560320692724674904160),(273,3383611),(275,14832853088),(276,1712224),(277,810742501396193341),(279,1067481769849749549),(281,14026940512),(282,1441187618577834029),(285,125908779966560),(286,70126146975197199670255779),(287,73753109117679898526916813),(288,9408915957763809050708),(289,9076667383459068944550),(291,1860053724232704050),(295,121510732996704),(298,869298094457823392),(300,100067035111527),(301,9076667379610375495846),(308,125907370123400),(309,169328817643539),(311,1148542162075721830),(312,1148545463496261734),(315,7932969247590541836425),(316,14832803936),(324,1745077),(325,120960239009888),(326,122060556337248),(328,1031427680909017257),(330,1396149973036613654),(333,122060555944032),(334,130855843791017),(335,999920077515260000),(338,855785096552431766),(341,1144036915529629793),(342,31435797966647402495844393),(343,9408668240540568199334),(347,120960239280224),(350,8560226105037402456160),(352,8412683688092625584224),(358,127558718496932),(359,1711437684637442101),(360,4685959419219801382953),(361,8523653161),(363,118210453495904),(364,9371977371489923670057),(369,837768498280669245),(371,8634121181469676208261),(378,968378385838825650),(380,4706086069270386356261281877196886),(382,869295895300382880),(383,8560320692725681537120),(385,11806488200064943972400),(386,8377244297794979301006968348926005),(387,140203504885856),(390,122060555821152),(391,70126147101303481828114516),(393,74357940975877835846017202),(394,70126147015721345012727892),(398,14362771575),(401,1908838),(402,1144042962843959422),(403,852055),(410,1396207697866973237),(416,8449410519962276364451),(418,16577388646),(419,3547451),(425,1026937274548166740),(426,7121298999747462693021),(433,1148536115432972469),(434,135254360244371),(435,108312768168068),(436,109412279795844),(437,116009349562500),(438,124805442584708),(440,9076784490794282647605),(446,122608030015634),(447,10872922196),(448,1026937276964839556),(451,14430036070),(452,15637749862),(455,852021),(464,8449437548707738624102),(467,16577650790),(468,127556637982816),(469,118211795673257),(471,100616656683110),(472,6778429481),(473,11806208974139200823344),(474,11806208973589176516653),(478,1044953325010190438),(479,609122116668419432823647404168),(480,11806488200064876847136),(485,125909249728621),(486,864777446627999785),(492,126034501659974905484509220),(493,4685887358876850208804),(494,105564659490869),(495,17114783846),(496,63473212966842433501781209536843579458),(499,125908376985702),(501,15235047526),(508,9408663733092046110883),(515,140203773485158),(518,140200551833744),(519,869298093988061344),(526,106114751733918),(527,16040452198),(529,1022576860345975360118189383733),(534,98967589756989),(535,12953460894),(536,12618144956902162473030),(548,131404995551334),(549,118211594076262),(550,125908511146086),(553,74355727132375418508853392),(559,869297544702066845),(571,414379547786846249),(574,1031424931324412006),(577,1648378493627318318),(584,1044953322191241318),(588,1144036915530088606),(591,125908376911974),(593,140201692627046),(598,134701919838310),(605,1099007517265797284),(607,130854165962854),(608,1099008066819752038),(611,118209782112358),(612,869295345343004774),(613,140203102093414),(614,1108007568553976006),(619,135254830145683),(623,140204511060070),(625,140200551866512),(626,1062977070777794724),(628,1108014716520022118),(629,15772344422),(631,8449577159745693040742),(633,40878466949022954550415721220490584117),(634,118211594346598),(637,1044935730206384230),(638,10872922164),(646,963886876409471060),(647,56631627546665),(648,140203571937382),(649,9003074085041038983270),(650,855784545856962662),(657,106114751766686),(664,156),(669,11879653534),(670,208914390417453),(673,9408668240540567994470),(676,118211795673190),(680,609136625364764877852272533606),(681,127556637565064),(683,8449433037409314996326),(685,7010591510958326489190),(688,9076870068531105128550),(690,73753182891128349166551142),(691,101166412464278),(692,1071984269562929254),(693,968375087236792486),(698,824255500174557286),(705,2398355981899552628777),(706,125909316837508),(708,11678236809),(712,1044924183790813316),(713,12953436321),(714,810743045045067828),(717,1022438075987673239),(720,6899911046515867852950),(722,1108011415703576745),(727,828762948092854430),(734,828755251108757640),(741,720949),(742,108312969625746),(744,100616992120976),(747,855785096552431775),(748,7121271975400449507472),(750,6913040437),(775,135254359826534),(777,140204511314022),(782,140203706269886),(783,1108007019066613958),(785,64878166155349),(786,3383607),(787,140200484757606),(791,3449173),(792,3547447),(796,13134568225872583958569),(797,140203101831270),(803,100616656650390),(804,1441187619047579689),(817,213),(820,843877),(826,1148545462288375977),(827,73752924596187718491054169),(828,100067101573164),(830,3449143),(840,3547457),(843,6980034645),(844,1044956624216260784),(856,3514711),(858,9076653869361651851427),(860,774708206148550700),(864,756693807639068712),(866,3449189),(871,1026909785281298532),(875,963859390498111574),(876,810737003167514676),(877,864780198695960640),(879,954852191243370580),(880,1053962173800874068),(884,3416445),(885,1396149973036736550),(888,118209782374532),(890,1396149973036736534),(891,9408870918461617520724),(908,125908847075538),(931,11274977320),(933,1148520721666203798),(939,1026937274548273236),(960,75566940623002805772632227),(974,1053962173263806516),(984,8523620439),(993,963875879145414709),(995,1053962173935091798),(997,105564391399488),(1004,1053962173263740972),(1016,117109263073320),(1020,1053962173263904832),(1022,117661972045908),(1030,8412679162495584509989),(1032,117659019255848),(1056,954868679756455989),(1062,3416373),(1064,7919689829),(1066,208914457526331),(1067,3449141),(1070,169328817659957),(1074,1062977070777671843),(1076,4685959419220137009184),(1077,209460992057380),(1080,69218825353623829635694676),(1081,7047484991408358736005),(1082,1044936279962468497),(1084,9002880406064719110308),(1092,11363464594523139973161),(1093,100067638698036),(1094,1040488),(1096,3547445),(1098,1108003720128938134),(1101,106115557138476),(1104,70126146975197199200444552),(1106,3383679),(1109,1071984268623225001),(1111,101716972797992),(1114,842272647731716180),(1118,7919558741),(1120,2629941),(1121,1148518522240180368),(1123,97318120980524),(1125,8080529691580627828893),(1130,125908377190569),(1131,1387138925357015076),(1135,7010591510957722460310),(1138,257522057164172485525500239908),(1140,181),(1142,12953559221),(1143,9076626847213192241302),(1144,1044961022799683748),(1146,1148548761561784510),(1147,208913383776309),(1149,9408668240540568117398),(1161,9224227824150619857043),(1162,8560118009301034098824),(1164,3137917),(1166,712789),(1168,7919640663),(1169,1711423389912539181),(1176,7919640661),(1180,720951),(1181,828759099802173576),(1185,1062977070778040533),(1186,1148555908588691606),(1187,94905362591999278646181930),(1190,208915732987964),(1191,102266661511229),(1193,1387144423317872676),(1194,1031425481080356997),(1195,8449437548707067486344),(1197,130857454403729),(1200,106115624149137),(1205,127557644632197),(1206,1099007517265797316),(1217,1026942225304035460),(1226,118211594469559),(1231,17047134334),(1232,1441187619047604269),(1235,134155788370125),(1238,64878099079256),(1241,6510256183),(1246,208913719582780),(1247,11437512780696078565398),(1248,169329153237045),(1251,7919689769),(1258,1720444884563509310),(1261,843817),(1264,139649520173100),(1270,869299194036560032),(1274,968375087236645000),(1278,32644834507276463230066724),(1285,824251651280068744),(1286,8523620437),(1289,8560118005452542083217),(1298,1711437684167680045),(1299,98967589724219),(1301,9076653869361651925139),(1302,70124486732196270763475077),(1308,9076626847213796245663),(1315,794711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480437 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45e2a785470dc1 0x244c16a805f0dc1 0xc7c3e682f71196 0x8cc000405f8612) (w 0x4fe1148392825b 0x3220a3c16311ad 0x51403b40c9893a 0x7fc2be41458262)) (q (w 0x5662e089d4829b 0x57e1d383870c3d 0x11d20bec0a90e99 0xbac42a41a18786) (w 0x147412e86988367 0x74e334881e83a3 0x1a340ebc84d1381 0x13450587b70766))) (q (q (w 0x5f43cf82e10252 0x77e29d824b0462 0x1edc37581d70cf5 0x55c0e580cd0312) (w 0x13428c817d0f3e 0x72c19a87b6819b 0x18941bf816907f2 0x1e7c06689530cda)) (q (w 0x13428c874d02fa 0xaec450837e819b 0x33418587b703af 0x33602685190e9a) (w 0xe3c211866d1381 0x208c2f981d70f6e 0x5f43cf804d019a 0x3363a681df0a32)))) (q (q (q (w 0x1dac0668851103d 0x5f43cf87cd0196 0x8a414540cd93b6 0x77e0db814c83af) (w 0x1f410881f1024d 0xf044a3810102de 0x1a441a386e90696 0xb8413387010df2)) (q (w 0x9a0b7c3110be2 0x5bc305855500ca 0xc443b5802d0f6e 0x32c39187ef0076) (w 0x17c40be879f0692 0x21e04385428077 0x9bc0cd82bb0b62 0x15f20f0c76b02df))) (q (q (w 0x160c04e8787022e 0x184c0c883090466 0x1bc0be879f09be 0x45c0ef810c813b) (w 0x62431d8756822f 0xae0d580cb0056 0x45c2fa81670dc1 0x1e1c086818b013a)) (q (w 0xb43db81e10056 0x1fbc01d882300de 0x5f43cf82670e46 0x17840d483528057) (w 0x5f43cf80cb02de 0x1fbc016403b8056 0x2760be879f0e46 0xee04e803b0f6d))))) (q (q (q (q (w 0x65404ec37b0dbd 0x13c076860f01f6 0x206c013876b074e 0x17844908501003a) (w 0x32c015803b1046 0xae0be879f0692 0xee23e80bf0aad 0xae3e680cd0055)) (q (w 0x5f43cf8505071d 0x7431d8822821b 0x1f3208bc1ab06a6 0xb943a68787116a) (w 0x9ac002416785e2 0x31c0368452800b 0x8a41ca419193ea 0x11242bd41a98a3a))) (q (q (w 0x8a409b828a83bf 0x78e06589be83c3 0x7c629f816303e9 0x24e20fac14306b9) (w 0x5ec06041f9886a 0x83e12485928183 0x15da10ac3cd0e85 0xdc2a6821d8452)) (q (w 0x4f40b281d6846f 0xfac0ca80ec827b 0x4b60a0812c832b 0x5dc096840d01c1) (w 0x1ba400281788493 0x235401c803a800b 0x1da0bcc04d0756 0x92e0a0812f825e)))) (q (q (q (w 0xd72131c0470bb1 0x11c07882bb01d6 0x9ac0e0825a84d7 0xa841ae41c18b4e) (w 0x70412e81c701d6 0xcbc4b041c18576 0x3aa0e0c1c11186 0xd440f340eb841e)) (q (w 0x70415d89ed01e2 0x3e00780eb04aa 0x6f402380f10549 0x175a075c00f0576) (w 0x164c06c41bd865a 0xd720e0c2bb032e 0x65c2c981c10546 0x70600781bb0576))) (q (q (w 0xaec0de841d1275 0x33c13141bd8382 0x6f40e282bb01d6 0x12ec0f4400f801e) (w 0x28e41528597066e 0x87c29d82530186 0x64c0b48341047a 0x28b2067c2bb04fa)) (q (w 0x9f446140eb8082 0x70619b8076837b 0x10402381bd0dad 0x716014881a837b) (w 0x1f8c14882df0162 0x9a0f3c273001e 0x1f8c41581e70162 0x2ac01341e7801e)))))) (q (q (q (q (q (w 0x3c3f1882b098a 0x5e40e241e98e9e 0x1e840f488270f86 0x3c3f1882b03ce) (w 0x7a612f804483cf 0x13401d80390b49 0x87e0f385d5041f 0x16c413780390721)) (q (w 0x66a11ec04d03ce 0x230c157804b0072 0x14740f382bb047a 0x2404f83808097) (w 0x6fc0dd85808013 0x87c00483bb078a 0x2fc47d85af0096 0x260f382bb04fe))) (q (q (w 0x12c004820306cd 0x10342d686188013 0x175412f83bf0ae2 0x6f42e681cd038e) (w 0x175415d800901fe 0x21a004c04b03ce 0x9f40c981e70576 0x23943d040878012)) (q (w 0x140c1df81570266 0x5c43e78087096e 0x4c13e8193037a 0x209c025836f0012) (w 0x3c3f182bb043e 0x1cf2004c1e70baa 0x26c3a1401389fa 0x29c3a1404b801e)))) (q (q (q (w 0x23bc007804b0db6 0x2415d85db018e 0x1bc406087528097 0x16c402689f50252) (w 0xa940cb82f50b3e 0x21e00480c70576 0x2406386690a29 0xa842294087810e)) (q (w 0xaec00d88730282 0x2404385db018e 0x11c0a080d88037 0x4a422985668253) (w 0x31c15d801b0de2 0x191a00dc0090bb6 0x1bc2094c009018e 0x31c15d82a110e6))) (q (q (w 0x332099c0870012 0x170c0c8874b0c46 0x16ba066c5db018e 0x4a415d80230222) (w 0x18542bf4141810e 0x170c06681910a02 0x12c477836909ae 0x35404380d10036)) (q (w 0x176c06384530116 0x15ac0cd83ab0252 0x50400482bb0266 0x26541b2836a8037) (w 0x31c47781410036 0x2615d80090bb6 0x6e3cf80290f51 0x9a025c2bb10e5))))) (q (q (q (q (w 0x1b6402380ab12ae 0xcdc04d87a900ee 0xb8c115874b0b42 0x21e02582bb0b2a) (w 0xaec1a181110acd 0x1b406c408b801e 0x22c19b8077008e 0xaec47785bf0baa)) (q (w 0x175404f801a80db 0xaec03686d901fe 0x16f2036c0870096 0x6c04f86d9009a) (w 0x21c0368073067e 0x4a025c2bb0096 0x4a025c04b0326 0x4e15d804b11be))) (q (q (w 0x1714061885101e5 0x12e00480130f4a 0x14ec06780450db1 0x30c02585190576) (w 0x4fa009c013017e 0x6642e8404b809a 0x230c20685b1054a 0xd1400484170576)) (q (w 0x1474025406d8336 0x22e08d82aa810f 0x1332034c0690625 0x22e1c3844b0116) (w 0x33621982d70f11 0x1e3206ac0a90e75 0x3543bb40f38a12 0x4a605887768223)))) (q (q (q (w 0x3b2099c3890329 0x4fe0cf83eb0646 0x140c036825f0ae9 0x32c02685e10283) (w 0x12fc35c41718222 0x6a42aa803906f2 0x2294100860b010e 0x27c3c8831103e6)) (q (w 0xb8c065804d02e2 0x105c0888267050a 0x1dec2f8877d0012 0x27c0bc878c813f) (w 0x83c3c6409f8eb2 0xb8c01487910baa 0x105c3be8111050a 0x27c3c387590012))) (q (q (w 0x1340a085e482e3 0x2421981110196 0x1e1c014879102e2 0x44414282e3013e) (w 0x44204fc7590efa 0x21d403a41418bba 0x5041a2819b0712 0x5063ac82bb013e)) (q (w 0x284c450817b0d71 0xaec07f8075008e 0x1d6415d887480eb 0x16840e082a481ff) (w 0x1ae40b4806082e3 0x5c406180bf00ee 0x1d42d1895501fe 0x1e343ac82bb013e))))))) (q (q (q (q (q (q (w 0x5043c685190282 0x14643c640618eb2 0xa203ac7590282 0x1df40bc878707ba) (w 0x5043c687590222 0x230c0f486b88187 0x1d406187910206 0x5043c680610326)) (q (w 0x27c13d87590576 0x1f62030c1110762 0x25b42c283fd047e 0x145c1bb8719015e) (w 0x1843c684550b6e 0xddc01e82cc80eb 0x1843c680750a2e 0x92201ec11107ba))) (q (q (w 0x1e240638177128a 0x172c3c884370866 0xf43c382ef0052 0x1e2201ec77d0222) (w 0x3843c440619242 0x27e13e878080eb 0x276c031854900c1 0xf2030c5010eb2)) (q (w 0x18407940c3801e 0x22a030c7590bc2 0x1843c3408b87f6 0x1e1c09480c30196) (w 0x30e44d803c80c3 0x1ad40cf850f0eb1 0x1e3439d80b30d72 0x21e42cb85b9054e)))) (q (q (q (w 0x2ce01e82730186 0x10ba063c5cb0eed 0x2241ab40f38262 0x2cc06340898552) (w 0x30e06180c68167 0x9fc43c85971455 0xf405980c3018e 0x30e19789e08167)) (q (w 0x332059c03d0166 0x186030803d086e 0x3361ac80f306ad 0x30e03080c30079) (w 0x1e242e280610bc5 0x53c01186b881e7 0x18405985db03fa 0x31a011c0f30186))) (q (q (w 0xf403080230562 0xa7a01ec6790047 0xc0f0406188f2 0x30e055873a8167) (w 0x1dda063c0a90eed 0x5dc00040b5816a 0x10cc3c882290f12 0x1e1c014893101e7)) (q (w 0x178c3c687590146 0xe3c28189db0a02 0x171c3bf870b005a 0xb1402c834d0242) (w 0x3fe01187790616 0xa449880f30079 0xd3409085c70f0e 0x1de418582c500b2))))) (q (q (q (q (w 0x3fc3bb80b10046 0x10fc1dc80dc80b3 0x17fc30081090122 0x88c2f882e50592) (w 0x189414c868d0dd2 0x171c185826d0d16 0x37606880008123 0x1de43bf809100b1)) (q (w 0x4b427140598046 0x1e443c4818b01c2 0x17f420280290866 0x1e1a079c0590ef6) (w 0x10b2079c0f30476 0x3cc01e40d581aa 0x10dc01e40f381aa 0x3fc061878681ff))) (q (q (w 0x1ae2079c0f30207 0x1cec432809b015a 0xc1c3c88029085a 0x10cc3c481030a8a) (w 0x30c3c38517007a 0x1344ed8758815b 0x1f641b98395077a 0x3cc28b8229015a)) (q (w 0xf421987890206 0x75a056c0c30f0e 0x3ce11486750496 0x1d644b585610d71) (w 0x14241c3860f00de 0xe3c2e985010a06 0x10d43c38789016a 0x1cec056878d01fe)))) (q (q (q (w 0x1e22081c03d016b 0x1e1c3ec8433060e 0xa2c0b2824f02d6 0x138c081813b0466) (w 0xf439d80590ef6 0xf421980748207 0x40c02c877b0bf2 0x1e1c0b281e080b3)) (q (w 0xf405a873b00b2 0x354014878680b3 0xc1203ac0590f22 0x1e2205ac3fb074e) (w 0x2d437a89d50832 0x7cc2818625114a 0x1d40948265071e 0x1643c883170bd6))) (q (q (w 0x2b43c6803d01aa 0x8e01187790b8e 0xf601c83770751 0x250c0ab853900a5) (w 0x22a029c04f093e 0xdc2894059874e 0x2cc063407586ee 0x1e1c39d802301fe)) (q (w 0x7e43db40238186 0x32c490408b9036 0x894125828a815b 0xc28b85810aee) (w 0x14fc0d940b58452 0x31e0ff81848187 0x1e7206ac2570045 0x59439e40ff82d6)))))) (q (q (q (q (q (w 0x183c1bc86d88207 0x7dc281819501f6 0x16ec3d285970a02 0x48c22e80d68213) (w 0x4242f040d7846a 0x26cc3cf85b70b8e 0x562088ca470f42 0x11e418b8a251232)) (q (w 0x1044079829f0f52 0x12b4026824b0352 0x16dc3d281f70a06 0x444219879f0452) (w 0x16dc08441238a02 0x4b42b1805c8213 0x6c0bb86170852 0x178c09187a10212))) (q (q (w 0x165c17885c70bc2 0x1e5c088859d0b32 0x1334037801a80bb 0x4263d080f70ad2) (w 0x8a400086750495 0x28c3cf801b1262 0x140c4ed87a50eb6 0x4262f085010212)) (q (w 0x1d6a088c24b0001 0x6c051c7a50146 0xe9c2e9850313b6 0x178408481238a02) (w 0x187c04141098f42 0x132c4d3801b0f3a 0x1e7a041c4eb009e 0x21c36c89b312d6)))) (q (q (q (w 0x3dc04181f7032a 0x178409185010c1e 0x1e5c02e87a105e2 0x24c40bb40838b8e) (w 0x28a00dc79f0036 0x1404041850313b6 0x1e84084801b0bc2 0x6e2e3879705e2)) (q (w 0x14fc3d2803d00e9 0x141c031403d8a72 0x1404079875b03ee 0x18143d4845500eb) (w 0x10cc3cf803d129a 0x171c2f085e30a02 0x291c20b805d05e2 0x182041c7970036))) (q (q (w 0xc5c43489d50242 0x178411480750f52 0x140401e81030b8e 0x229402e84170bc2) (w 0x1e7c52382f10dce 0x1e5c04185e30866 0x46200dc01b0b8e 0xe84087403d85e2)) (q (w 0x17603283450336 0x8a030c3a10ab5 0xfac1b6407582ea 0x20ac22688348107) (w 0xe1c037818e8147 0x3ce280863b104e 0x40e0c681890899 0x5c006801506d1))))) (q (q (q (q (w 0x43e0b680228213 0x209a08cc229056d 0x206a091c509070e 0xb62094c3e7000e) (w 0x14c40d85e3086e 0x9942e3850105e6 0x4c609a874e80a7 0x14e02980230252)) (q (w 0x4c4506822905f1 0x16e405889a71036 0x40c3f180530f42 0x142407980a30a02) (w 0x14e0c68189009e 0x28407283cb0389 0x140402780530206 0x142407980a30362))) (q (q (w 0x1da029c189031a 0x1b3c06280430aa6 0xd9424883eb083e 0x48c1d380ed031e) (w 0x10e2848501104e 0x14e0c6818900a6 0xaf408c84430001 0x10cc49c40a38452)) (q (w 0x7e418a80e580a6 0x63428080530356 0x3ce523806281db 0x6ac07680e5022e) (w 0x63402985010312 0x62c0b9801481db 0x6d404180d10516 0x8a405784a30c26)))) (q (q (q (w 0x3941a98939086a 0xf7c27480530356 0x63428082710b52 0xc0a041c0ed0312) (w 0x99417782871182 0x6c40d782890f4a 0x3b40418835004e 0x4f429840d18a12)) (q (w 0x1f9c077835301cb 0x20c41a81f901a2 0x6ac284805301da 0x20e0e187a880a7) (w 0x1e4c01f801303ed 0x178c2e185c7063a 0x44201fc5e70106 0x153401140838452))) (q (q (w 0x3b619181ea81a3 0x88c33e86e701b5 0x49a081c5c70d0a 0x40c16381010422) (w 0x2441a683b300fa 0x9b418582e50be2 0x5dc06e80e08123 0x8a419182bc81bb)) (q (w 0x4060be879e81c3 0x44600181e10e85 0x45e11485170b01 0x50c15f82fd0045) (w 0x110c05481a08247 0x4640588001071a 0x2a60a182290a2e 0xd7a049c09301b1)))))))) (q (q (q (q (q (q (q (w 0xbec01140d991da 0x4a61808022824f 0x8a098c2530045 0x5fc011413b84a2) (w 0x5062a38022827b 0x61a0a7c2050045 0x15c011416d83da 0x5c6105802280af)) (q (w 0x8a0b9c1ed0305 0x914011417583b6 0x146028802282f3 0x8a0bfc1ff0045) (w 0x148c0114095812a 0x6160f6880c8307 0x8a018c0310045 0x7b42164187842e))) (q (q (w 0x15602a8022831b 0x8a0c7c1dd0045 0xf9c0114097812e 0x1e0038022832b) (w 0x8a092c1250045 0x8dc0114115822a 0x5360a68022832f 0x8a0ccc1ed144d)) (q (w 0x31c01140eb81d6 0x104c01289828047 0x115c24e83e0804b 0x276c0a585e30a82) (w 0x1bb42ff88f70a7a 0x19b442b88a5048e 0xba406585f11112 0x5dc01c40c784ce)))) (q (q (q (w 0x52e024812d0726 0x67e03b81b70105 0x1a00cc0190ee9 0x21a0d0c2f3026a) (w 0x183c2c841af8072 0x6c61c4804d0266 0xd2416188af0eb5 0x38607081d68367)) (q (w 0x14c20ddc1290a61 0x2ac4114137826e 0x267c3d4853102a2 0x6c61d381b08157) (w 0x76401c80110049 0x110c34c83250a76 0x6a4000828b0786 0x13428e804b0452))) (q (q (w 0x9605581370156 0x62025c37b01f5 0x9dc0c84019804a 0x6c41b882e6804b) (w 0x147427583a7070e 0x51c3f840ab809a 0xd4c01e868d109a 0x12443b684330176)) (q (w 0x140c26285010e0e 0x784298403d8172 0x128a05dc92308aa 0x147c11741478452) (w 0xa7c36a83c90906 0x155423c80a50af6 0x17ac3058159020a 0x140c11481470032))))) (q (q (q (q (w 0x189445285e10a02 0x1f411880bb0dce 0x8d41a689a10242 0xbc42e384c50e0e) (w 0xa640c4803c80fb 0x17842f1858f052e 0x1a3431286e90bfe 0xbc429f85c70d16)) (q (w 0x1d7a01ec75d00fa 0xc5c18580190c4e 0x140c3ae803d0612 0x1d6c0b1828e807b) (w 0x9c37988910162 0x1f617884c5144a 0x47c11783c90515 0xd3c4d081210612))) (q (q (w 0x30c379869105e2 0x14440a3875f0462 0xd1403e801901ce 0x13142818229007a) (w 0x102c0a485de807b 0x10bc0fa407d8c5e 0xd8c2ed8024814b 0x8543b0402584e6)) (q (w 0x30e065888a8177 0x1f8200dc01b0f25 0x59404641058222 0x3fe12780fe811b) (w 0x1b640a8828106fd 0xa04053828304ea 0x1b5c0bb802e823f 0x1b62017c3690866)))) (q (q (q (w 0x1b7c01782750b96 0x47c2cf85b3011a 0xbe1408283014e 0x23436f83490165) (w 0x47c13a86d90b66 0xa0c14080a70b3e 0x2cc07486da8167 0x23436f802f0032)) (q (w 0xa0c05386d9023e 0x167c2d982750502 0x1f8c45e87e0805f 0x12053c31d011b) (w 0x158c0cf4005909a 0x8a40a3857f0296 0x3a6086876a8167 0x42a086c02b0fc1))) (q (q (w 0x50c207410b84ba 0x52601387e6823f 0x41a09ac1350a61 0x7401482e505e2) (w 0x13c277855111e2 0x1ee43de83a7070e 0x141c1a485010356 0x1592083c0190a12)) (q (w 0xdac2ce83ff0372 0xe1c09f860f09ea 0x596283814b868a 0x4fc26380af0d9d) (w 0x14241a481650292 0x1f1a0b2c0190a0e 0x16744d383fd12da 0x119c298419186ee)))))) (q (q (q (q (q (w 0x1f1c11d81c30cee 0x6442db896d0a96 0x2840e283771286 0x14040b28827009e) (w 0x59600c85090a0e 0x250c0ca853905a1 0x2840e24191809e 0x141c28088270322)) (q (w 0x24c40ce40a18a12 0xd240d5801d0b82 0x154424f41918a0e 0x14040d58191070e) (w 0x59408380a1074e 0x64600c8507009e 0xa5433e86fb02b1 0x112c0d680b908f2))) (q (q (w 0x2840c8814907f6 0x5940838053062e 0x6428485070692 0x7645e801c80a7) (w 0x14c28081ab01e5 0x17041a4801d0a0e 0x52200ec01900a6 0x741a480190cc6)) (q (w 0xfac2cd401d8a12 0x16422580f902be 0x26fa029c01907f6 0x1c043de80b90c62) (w 0x14c2a48189112a 0xe1c498881f0086 0x141c2808417074e 0x6428485eb0b82)))) (q (q (q (w 0x10c49088268087 0x10e00c85090b82 0x209c029893106a5 0x170428385010f62) (w 0x642f585090356 0x10c41c1807c80a7 0x209c1f8804907ee 0x1ef413980250992)) (q (w 0x170421b845b1272 0x2c440f4025857e 0x1bfc37d86b1004a 0x7dc283801900a6) (w 0x14243f381ab0086 0x3bc4134025803a 0x9407283530582 0x7400c81ab0fce))) (q (q (w 0x2a2012c5090a0e 0x16e44d380a30212 0x14041148011009e 0x62021c0250a0e) (w 0x28340804049941a 0x13bc40d4053850a 0x10a02cc29303f2 0x3c2021c01900a6)) (q (w 0x4a406a8355030e 0x117c13084c880a7 0x14c06387cd04f6 0x6ac02c87b70a62) (w 0x4fc3d8881a80a7 0x21402f853080b3 0x54c18f87cd01be 0xe1c22684f30aa2))))) (q (q (q (q (w 0x1edc0fc881b074e 0x1e7c029800b00b2 0x642f5804f0356 0x1e4c0fc80f680a7) (w 0x1404024805280b3 0x12602180250a0e 0xc3c00e800301c1 0x140428380250092)) (q (w 0x14c407f811880a7 0x12402982290022 0x9428385010086 0x8842e0808c8087) (w 0x10c3f089310356 0x1704283801d0a02 0x1e7200ec0250032 0xd1404f40438162))) (q (q (w 0x2bc3c9844702e6 0x127c2db80b10e32 0x269c4b6804307fa 0xddc2db804f032a) (w 0x1e841d385508087 0x10c14981f900b2 0x17fa021c49f009e 0x17ac02182f310d6)) (q (w 0x250c29c849f02ae 0x74058804f032a 0x140400c8507004a 0x9400e80630356) (w 0x760d585010a0e 0x462012c1a10a61 0x207c01380438006 0x12640f8a0d0292)))) (q (q (q (w 0x62029c25d023d 0x224442e405982ee 0x148421e80c880bf 0x180430581590772) (w 0x17c3798701059e 0x17ac2e083170bc6 0x291c0d7805c80bf 0x105c15d85c10e02)) (q (w 0x2fc2b3405d8012 0x8c409080450dbe 0xaec067834b069a 0x17c3db805d0d22) (w 0x1dac3f785010202 0x1762f58607003a 0x18401c87b1010d 0xaec20b805d0612))) (q (q (w 0x1fbc02f87b70012 0x181c00e876b0202 0x59c3cf401d911a 0x76013801d05de) (w 0x51c3cf80ab0a19 0x641a48131016e 0x73a02ec5c7003a 0xaec0cd806d0276)) (q (w 0x1341c4805d0f6e 0x1e7a02ec01d0032 0x174281838f016e 0xe3c080405d903e) (w 0x6ba02ec05d06a6 0x240b78417086a 0x207a02fc01d0032 0x172c3cf4061935a))))))) (q (q (q (q (q (q (w 0x66c2d882af0566 0x642e2806104de 0x17e004805f003a 0x2ac02687fd0351) (w 0xd240b1806706de 0x17440f853f05e2 0x74c080805f0f6e 0xbc40f8810080bf)) (q (w 0x17440f805f06a6 0xd242fc810c80bb 0x6202fc01d0032 0x105c37b406180de) (w 0x18e02e801d0032 0x1f34141809900d1 0x1edc3f78723005a 0x101c2b086df00ca))) (q (q (w 0xdc00e801907be 0x1e402e804f0182 0xb602e8285006e 0x1b840da87fd0315) (w 0x13c4d3805f005a 0x7400c805d00c6 0xb60808349021a 0x160a031c3df01cd)) (q (w 0x1edc13286130612 0x17c00e801900c6 0x17401685b90f3e 0x8a403d81b480c7) (w 0xdc02f87fd0c26 0x18c3b5801d0032 0x4cc04e405f80ba 0x1dac02f80fb0c1e)))) (q (q (q (w 0x7400c83df00c6 0x17e1a4810d00ba 0x1bdc0378435032d 0x17c02e801d0032) (w 0x16e43cf80cb0bc6 0x276c016c05d005a 0x18e093853080bf 0xe2032c05f0ed5)) (q (w 0x21c11480b301ba 0x17e4016805d0a32 0x19400e80190056 0x64c0b483be8057) (w 0x230c02382bb0baa 0x11c1bf8530808f 0x11e00e801900ba 0x11c13980ad0f3d))) (q (q (w 0x26032802b0012 0x14ec19e84930c35 0x1b82023c5d30bf2 0x21c201ac8f5006a) (w 0x26c02f876b02f6 0x902032c53100ba 0xc2405c80350436 0xd62e986eb03c6)) (q (w 0x1ba434589bd01ad 0x1b7a033c67b0c4a 0x6240e583410082 0x5a01ac519006a) (w 0x34c36f821b03ca 0x9640e581c90082 0x14642fc87b7006a 0x37a01ac0470ba6))))) (q (q (q (q (w 0x17402f876b0a32 0xbc04d8067006a 0x643f787230ffa 0x2104015802d003a) (w 0x1edc02f876b0692 0x1e7c29880650012 0x15436f400980ba 0x4c40188127024a)) (q (w 0x1dac032800901a2 0x17400e801900be 0x822004c17d0a62 0x36c16386f303de) (w 0xc2c1368103076a 0x24086401d8be2 0xae49880098692 0x10dc01580cb007d))) (q (q (w 0x24743d0402b8012 0x9cc0448242805b 0x243f0402f8562 0x2601480088063) (w 0x42014c131012d 0x14640674011806e 0xfe1408114806b 0xbfa020c2f303e1)) (q (w 0x142401e4037806e 0x11e17982ac807b 0x1202ac14b0339 0x17e400c400585e6) (w 0x17e2ea801880bb 0x62032c5d30031 0x17dc00c40678bea 0x1b61ef801880d3)))) (q (q (q (w 0x62037c6150031 0x158c00c40798aba 0x1f6197801880f7 0x62042c3290031) (w 0xcc400c4089867e 0x25e1998018811b 0x6204cc33b0031 0x187400c409d836e)) (q (w 0x28630c8018813f 0x126200cc6170031 0x181c15540a98c0e 0x2b607185308157) (w 0x14c202bc0570a61 0x4e4298409b8136 0x1460288530815f 0x14c2058c16b0a61))) (q (q (w 0x1ec05040b381fa 0x2fe0a0814c8173 0x4ba060c53b0539 0x552063c29b061a) (w 0x14404740c98b52 0x10ac08d80aa811f 0xfc05682da8157 0x75a01fc06302ea)) (q (w 0x32e09b80ad84f2 0x33e10a8105042a 0x2ca069c3230439 0x32401f40b380a2) (w 0xc8c4ad40c982ea 0xe3400f839281af 0x12602487a4803f 0x10bc04680d700ed)))))) (q (q (q (q (q (w 0x1c206dc0a1012e 0x16a403480670212 0x474041407180da 0x50c1af824d085e) (w 0x1aa066c2bf019a 0x640508213023a 0x22aa035c38900da 0x1da06ec51d0452)) (q (w 0x36206fc097011a 0x23b406640d98286 0x541b68218819b 0x3860068109002e) (w 0x1a3406686490fc5 0x209c4fe83d90f42 0x28402c8309030a 0x14e422a806d0032))) (q (q (w 0xf2411785290a5a 0x164032801881c7 0x16403284248033 0xd9c1c640e58212) (w 0x6e40848017002a 0xf242a2851701cf 0x4241d440f18452 0x5c00a800d06ce)) (q (w 0x342808326801b 0x3a440f400d8792 0x140407882790d2e 0xc200ac3230a3a) (w 0x7a074c2790d2e 0x8a41e4803904f2 0x1d8401e85e0803f 0x171400f806b0ee2)))) (q (q (q (w 0xbc41038648803f 0xc242f085090fce 0x14e422a806d0142 0x3a2035c1410a5a) (w 0x171400f806b0a0e 0x27a00fc1410a5a 0x98421780df013a 0x3400a857f003e)) (q (w 0x1e82006c0f10452 0x14240238015819a 0x209c22a80dd0eda 0x343e3814101e2) (w 0x274041401f8792 0x18e4071404780e6 0x11c060876d007a 0xbc430286ed0d8a))) (q (q (w 0x209c0a0801f0fc6 0x1154078800d0f8e 0x89c11483c90a72 0x1a403380e4801b) (w 0xf2400680190b56 0x15b41148698801b 0x36113800d0ade 0x13aa00cc54501cd)) (q (w 0x5243fc87e30a06 0x14041148019004e 0x5200fc0310866 0xd4c0ec84330006) (w 0x640e88001085e 0xd240a182290d32 0x70c11383c9003e 0x56006888d0a02))))) (q (q (q (q (w 0x5200cc0cf0ec1 0x2a4037401584f2 0x54000857d0886 0x12e02581b0803f) (w 0x1b62033c0610141 0x19a034c2830502 0x1b403080df00e2 0xd640bc814480d7)) (q (w 0x17c017406f86ae 0x276c030402f80fa 0x1c600a857c80bf 0x1ce04f809d0149) (w 0xfa00fc01f0515 0x14a40f5403f8502 0x3541ad40a18a56 0xd6404b81828153))) (q (q (w 0x23a40a887a4819f 0x38e331802a81bb 0x3d206ec0dd103d 0x4dc48e882700b2) (w 0x376331881f01ba 0x198c06e88e90091 0x34c00a81128093 0x1aa06ec2290646)) (q (w 0x16e19180d700b6 0x26602e80990171 0x2e634881a5069d 0x1e4219850f01a5) (w 0x5402c87f90fc6 0xa2c00082270162 0x1e602481370452 0x1d8403c80ad0061)))) (q (q (q (w 0x17401f4079826e 0x16240478076815b 0x2740bf814d00f6 0x8a41458001002a) (w 0x1bcc0fd408f826e 0x57411c80b90d92 0x17143b640b985e2 0x8a400080590bc2)) (q (w 0x23c01e80b9026e 0x27a000c04900f2 0x164041807b0112 0x11c060403d8eda) (w 0x19a403cc22900c2 0x31a000c0490002 0x1ee059809b06fa 0x8cc0d180bf01c1))) (q (q (w 0x89c058802300be 0x37c046805100f6 0x50c1498085012e 0x50c054806d0376) (w 0x23403d40238376 0x6ec0a1808501be 0x1dac3ad80030152 0x50c1a4802300a3)) (q (w 0x276c02840238376 0x198c0a183490046 0x362011c0010376 0x2a404b8183057e) (w 0x401181bb0286 0x4b402c801e8047 0x50c04b80df0466 0x10bc03881d6803f))))))))) (q (q (q (q (q (q (w 0x402f80470452 0x7a028c0010286 0x37200fc097085e 0x3343ad803300c2) (w 0x8c000804900a2 0xd2403e80208047 0x1bc15c80208067 0x41a481bb0066)) (q (w 0x7c00040338046 0x1460668792803f 0x27f402fc4550231 0x1424000853f05e6) (w 0x292037c04902ba 0x1bc02882b9008e 0x7c01980010046 0x2742b9829e803f))) (q (q (w 0x1dac00180a500e6 0xd74474875b0cc6 0x7c3ae807d0572 0x8c00083490286) (w 0x75c00a810a803f 0x6000801f0286 0x178200fc02b0175 0x18407640238186)) (q (w 0x1460a887968067 0x2009c0130035 0xc2037c79702a2 0x1be474806f0cc6) (w 0x403788e901c5 0x9f451c85bc80df 0x19a402440718326 0xd7c05780de80e7)))) (q (q (q (w 0x1b406d407b86ae 0x1f6037807300c2 0x16c0f5825d1021 0x1f42d480610646) (w 0x603780730002 0x17602e808500cd 0x12400085090081 0x18412e805a8083)) (q (w 0x1e7a033c07300de 0x1d6a03ec4370cc6 0x602033c04100ce 0x21628481990be2) (w 0x19c042805d0f29 0x1cc036806f0092 0xbc01040418082 0x1bc0ea834911da))) (q (q (w 0x12400080410043 0x1ec09a80ce805f 0xae401140418376 0x124000850900de) (w 0x8e017806f0082 0x8c02480210001 0x1c427d816c8003 0xd141c483af009a)) (q (w 0x4ac02440218576 0x1f42f140238002 0xbe01180010b82 0x6c08c80a303a1) (w 0x140c0fb82290042 0x444680490a02 0x2010c02f0046 0x23a40104023941a))))) (q (q (q (q (w 0xbe44680008043 0x24a020c0ab0849 0x3ac48a86df026a 0x8406a851d009a) (w 0x8c3b580310586 0x17601081228047 0x198c01380b70ec1 0x176000805d0042)) (q (w 0x35400381b306bd 0x19e0a180210376 0x8446381370129 0x9c03387970ec2) (w 0xb4c000805d0cc6 0x14a000c0010092 0x1dac01880210376 0xba000c6630002))) (q (q (w 0x12400080218a12 0x8601080488003 0x8433180230001 0x1e82010c0bd0003) (w 0x40e184350296 0x9e28d80008047 0x2017c0d10001 0x152c000404989ca)) (q (w 0x1761bd800080a7 0x2033c5170001 0x584000406d831e 0xa6014800080df) (w 0x2038c2690001 0x113400040738982 0x13e027800080f7 0x2022c0450001)))) (q (q (q (w 0x154000403b8076 0x46008800080ab 0x201bc0370001 0x43c0004035806a) (w 0x21608b800080fb 0x203ac0750001 0x52c0004089827a 0x25605a8000811b)) (q (w 0x1ca000c04b0001 0x13c19183870aa2 0x1c403b404b874e 0x112c11680c50b12) (w 0xc8c0f5838700f6 0x28340454071809e 0x1cc1ff807080e7 0x167402040718cc6))) (q (q (w 0xe9c00083870096 0x14c370404180e2 0x24c42f085010142 0x1c402085c10cc6) (w 0xc2020c66300e6 0x12e2e086631262 0x1aa029c91d0f71 0x18402d806f04c2)) (q (w 0x1ae020805b8646 0x1ac33189b30061 0x13c019805280df 0x1ac018804100de) (w 0x10608580338cc6 0xe2400a82290225 0x72a020c0330082 0x8a4043813103be)))))) (q (q (q (q (q (w 0x6c03a802f009a 0xbbc004404f8712 0x14c00080a680a7 0x198c0198041009e) (w 0x22000c03300f2 0xbc2c04041929e 0xc8c019822901aa 0x44058879c809f)) (q (w 0xc8c08c82290146 0xf6a037c03300d7 0x1dac132815b00be 0x198c02182f30f6e) (w 0xcc027806f0692 0x3bc3d040438002 0x13e331803100aa 0x13c00cc0530031))) (q (q (w 0x433180330086 0x2c400186e08003 0x340694043844e 0x3609b806103ae) (w 0x647480330002 0xce02e80890091 0x8e03580230001 0x404686630ff9)) (q (w 0x1c23b807e8093 0x3c3318025011a 0x4024845b086e 0x10a003c023026a) (w 0x198c0eb82290022 0x8c00381350692 0xdc016400780b6 0x3e33180310096)))) (q (q (q (w 0x3a008c04d0075 0x4400386630032 0x7c006400f8002 0x40088663000e) (w 0x834000c8e9001e 0x245404986de800f 0xb0c026825d008a 0x1d1c03381350042)) (q (w 0x2006c00113b6 0x1c006400f93b6 0x1d6c001876a800f 0x464114822703a2) (w 0x1c00783490196 0x1d6a001c007019a 0x1e00187970026 0xc2006c0810001))) (q (q (w 0x142007c6630006 0x3c00186630056 0x4411480288023 0x198c001801e8027) (w 0x1b0404086d88033 0x19c019401f8002 0x2543cb4021805e 0xc0078023805e)) (q (w 0x4c010801e804b 0xc3e58000803f 0x3240d3814e8043 0x104034817500c6) (w 0x2c017802100a6 0x2e331800100fa 0x1d8c04880ad0ebd 0x64012875d0e0e))))) (q (q (q (q (w 0x4c00f800b138e 0xd9a005c0010b86 0x1b415d803501d6 0x8a009c0270262) (w 0x3c00580130032 0x15c00b40218006 0xb7c2fe85fb02e2 0x1040048175007e)) (q (w 0x7c047866300fa 0x4c01780190042 0x16401c40138016 0x41148087051a) (w 0x14ec00a8084802f 0x14c00ac047002e 0x2400a40178cc6 0x56331802b031a))) (q (q (w 0x42e189c7000d 0x3448e803c800f 0x2400a8007001e 0x440884007831a) (w 0x46001800f0f2e 0x1943af80990105 0x19ec3b6801d00b2 0x1d8c002891d0d1a)) (q (w 0x170c006875d0e0e 0x4331800f0012 0x2c0c6801b002e 0x198c00180110056) (w 0x400380128003 0x26c33180110056 0x11d2 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h14 h28 h56 h58 h60 h62 h64 h74 h76 h100 h108 h120 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2480437 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4102,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1121,(R u121 Z2106 121),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩,⟨(R u71 Z361 71),(R u121 Z1279 121),Z2401,Z3589⟩,⟨(R u7 Z707 7),Z1540,Z2647,Z3886⟩,⟨Z910,Z1763,(R (R u120 Z2911 120) u128 128),Z4004⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4135,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u71 Z1161 71),Z2214,Z3263⟩,⟨(R u74 Z472 74),Z1378,Z2448,Z3689⟩,⟨Z758,Z1572,(R u37 Z2703 37),Z3920⟩,⟨Z961,(R u101 Z1890 101),(R u121 Z2935 121),Z4026⟩⟩,⟨⟨(R u76 Z181 76),(R Z1205 u56 56),(R u37 Z2291 37),Z3390⟩,⟨(R u76 Z523 76),(R u76 Z1434 76),(R u121 Z2529 121),Z3763⟩,⟨(R u76 Z802 76),Z1598,(R u62 Z2773 62),(R Z3964 u14 14)⟩,⟨Z1002,(R u101 Z1935 101),(R u60 (R u57 Z3000 57) 60),Z4049⟩⟩,⟨⟨(R u7 Z314 7),(R u120 Z1228 120),(R Z2351 u14 14),Z3530⟩,⟨Z631,Z1501,Z2591,Z3861⟩,⟨Z881,(R u37 (R u1 Z1672 1) 37),(R u120 Z2839 120),Z3984⟩,⟨Z1060,(R (R Z2034 u36 36) u56 56),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4117,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1126,Z2128,(R Z3232 u64 64)⟩,⟨(R u71 Z368 71),(R (R (R Z1311 u10 10) u28 28) u58 58),Z2412,Z3613⟩,⟨(R u7 Z716 7),Z1553,(R u60 Z2662 60),Z3900⟩,⟨Z917,Z1817,(R u57 Z2922 57),Z4009⟩⟩,⟨⟨⟨Z88,Z4142,Z88,Z88⟩,(R u71 Z1169 71),(R Z2219 u108 108),Z3328⟩,⟨(R u76 (R u74 Z478 74) 76),Z1390,Z2465,Z3713⟩,⟨(R u76 Z785 76),Z1583,(R u101 Z2729 101),Z3924⟩,⟨Z969,(R u101 Z1896 101),(R u121 Z2939 121),Z4033⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1213,(R u101 Z2311 101),Z3449⟩,⟨Z535,Z1470,Z2553,Z3783⟩,⟨(R u1 Z827 1),Z1606,Z2786,(R Z3969 u14 14)⟩,⟨Z1018,(R u101 Z1939 101),(R u57 Z3010 57),Z4054⟩⟩,⟨⟨(R u71 Z319 71),(R u57 Z1244 57),Z2366,Z3548⟩,⟨(R Z651 u69 69),(R u62 Z1507 62),Z2595,Z3874⟩,⟨Z894,(R u101 (R u65 Z1698 65) 101),Z2850,Z3989⟩,⟨(R Z1073 u69 69),(R u120 Z2051 120),Z3105,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4121,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1132 7),Z2160,(R Z3236 u64 64)⟩,⟨(R u1 Z398 1),Z1336,Z2420,Z3619⟩,⟨(R u71 Z739 71),Z1557,(R u120 (R u100 Z2679 100) 120),Z3904⟩,⟨Z944,(R (R u100 Z1868 100) u108 108),(R u57 Z2927 57),Z4016⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4152,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1182,Z2224,Z3339⟩,⟨(R u76 (R u74 Z482 74) 76),Z1421,(R Z2485 u128 128),Z3722⟩,⟨Z794,Z1588,(R u101 Z2740 101),Z3928⟩,⟨Z977,(R u101 (R Z1904 u69 69) 101),(R u121 Z2943 121),Z4037⟩⟩,⟨⟨Z287,Z1220,(R u101 Z2322 101),Z3501⟩,⟨(R u76 Z578 76),Z1489,(R Z2565 u58 58),Z3820⟩,⟨(R u65 Z849 65),Z1634,Z2798,(R Z3973 u14 14)⟩,⟨Z1022,(R u37 (R u7 Z1962 7) 37),(R u121 Z3036 121),Z4058⟩⟩,⟨⟨(R u71 Z328 71),(R u57 Z1251 57),(R Z2376 u126 126),Z3566⟩,⟨(R u74 Z685 74),(R u62 Z1515 62),Z2620,Z3878⟩,⟨Z901,(R u100 Z1749 100),(R u120 Z2892 120),Z3993⟩,⟨Z1080,(R u120 (R u100 Z2056 100) 120),(R u62 (R u57 Z3112 57) 62),Z4086⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4131,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1146 7),Z2177,(R Z3259 u128 128)⟩,⟨(R u74 (R u65 Z422 65) 74),(R Z1364 u28 28),Z2434,Z3663⟩,⟨(R u71 Z748 71),Z1562,(R u120 Z2686 120),Z3908⟩,⟨Z950,(R u37 Z1879 37),(R u121 Z2931 121),Z4021⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1193,(R (R Z2245 u12 12) u36 36),Z3384⟩,⟨Z493,(R u76 Z1426 76),(R u121 Z2516 121),Z3756⟩,⟨Z798,Z1592,Z2753,(R Z3960 u14 14)⟩,⟨(R Z996 u28 28),(R u37 Z1913 37),(R u121 Z2981 121),Z4042⟩⟩,⟨⟨(R Z295 u69 69),(R u120 Z1224 120),(R u62 Z2335 62),Z3509⟩,⟨(R (R u76 Z597 76) u108 108),Z1497,Z2586,Z3833⟩,⟨Z869,(R Z1655 u128 128),(R Z2829 u56 56),Z3980⟩,⟨Z1053,(R u101 (R u71 Z1988 71) 101),(R u121 Z3040 121),Z4065⟩⟩,⟨⟨Z334,(R u121 Z1271 121),Z2382,Z3572⟩,⟨(R u74 Z697 74),Z1531,Z2643,Z3882⟩,⟨Z905,(R u100 Z1753 100),(R (R u120 Z2907 120) u128 128),Z4000⟩,⟨Z1104,(R u57 Z2074 57),(R u121 Z3144 121),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4114,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1123,(R u121 Z2109 121),(R u62 (R Z3183 u58 58) 62)⟩,⟨(R u71 Z364 71),(R u121 Z1280 121),Z2404,Z3591⟩,⟨(R u7 Z710 7),(R Z1550 u126 126),(R u60 Z2649 60),(R Z3897 u14 14)⟩,⟨Z911,Z1765,(R u57 Z2919 57),Z4006⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4139,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u71 Z1163 71),Z2216,Z3321⟩,⟨(R u74 Z473 74),Z1384,(R Z2456 u64 64),Z3707⟩,⟨Z768,Z1580,(R u37 Z2706 37),Z3921⟩,⟨Z964,(R u101 Z1891 101),(R u121 Z2936 121),Z4027⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1209,(R u101 Z2304 101),Z3422⟩,⟨(R u76 Z525 76),(R u76 Z1437 76),(R u121 Z2532 121),Z3776⟩,⟨(R u76 Z803 76),Z1603,(R Z2776 u56 56),(R Z3965 u14 14)⟩,⟨Z1007,(R u101 Z1936 101),(R u60 (R u57 Z3001 57) 60),Z4050⟩⟩,⟨⟨(R u7 Z315 7),Z1229,Z2356,Z3531⟩,⟨Z635,Z1502,Z2592,Z3866⟩,⟨Z882,(R u37 (R u1 Z1677 1) 37),(R u120 Z2841 120),Z3985⟩,⟨Z1064,(R u100 Z2048 100),(R (R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64) u188 188),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4118,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1127,(R Z2138 u58 58),(R Z3233 u64 64)⟩,⟨(R u71 Z369 71),(R (R (R Z1312 u10 10) u28 28) u58 58),Z2414,Z3614⟩,⟨(R u7 Z720 7),Z1554,(R u120 Z2674 120),Z3901⟩,⟨Z922,(R u100 Z1845 100),(R u57 Z2923 57),Z4010⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4146,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1172 71),(R Z2220 u108 108),Z3333⟩,⟨(R u76 (R u74 Z479 74) 76),Z1391,(R (R Z2482 u108 108) u128 128),Z3716⟩,⟨Z787,Z1584,(R u101 Z2732 101),Z3925⟩,⟨Z970,(R u101 Z1898 101),(R u121 Z2940 121),Z4034⟩⟩,⟨⟨(R u100 Z186 100),(R u120 Z1215 120),(R u101 Z2313 101),Z3469⟩,⟨Z538,Z1472,Z2554,Z3784⟩,⟨(R u65 Z840 65),(R (R Z1628 u28 28) u64 64),(R u120 Z2791 120),(R Z3970 u14 14)⟩,⟨Z1019,(R u101 Z1940 101),(R u57 Z3011 57),Z4055⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1245 57),Z2368,Z3550⟩,⟨Z682,(R u62 Z1509 62),Z2601,Z3875⟩,⟨Z895,(R u101 (R u65 Z1703 65) 101),Z2858,Z3990⟩,⟨(R Z1075 u69 69),(R u120 Z2053 120),(R u62 (R u57 Z3106 57) 62),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4122,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1135 7),(R u74 Z2161 74),Z3253⟩,⟨(R u74 (R u65 Z415 65) 74),Z1341,Z2427,Z3620⟩,⟨(R u71 Z740 71),Z1558,(R u120 Z2680 120),Z3905⟩,⟨Z945,(R (R u100 Z1869 100) u108 108),(R u57 Z2928 57),Z4017⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4153,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1183,(R u60 Z2226 60),Z3341⟩,⟨(R u74 Z483 74),Z1422,(R (R Z2486 u108 108) u128 128),Z3725⟩,⟨(R u76 Z795 76),Z1589,(R u101 Z2742 101),Z3929⟩,⟨(R Z991 u28 28),Z1905,(R u121 Z2944 121),Z4039⟩⟩,⟨⟨Z288,(R u120 Z1221 120),Z2325,Z3505⟩,⟨(R u76 Z580 76),Z1494,(R Z2566 u58 58),Z3823⟩,⟨(R u65 Z851 65),Z1637,(R Z2804 u126 126),(R Z3974 u14 14)⟩,⟨Z1023,(R u37 (R u7 Z1971 7) 37),(R u121 Z3037 121),Z4059⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z1265 121),(R Z2378 u126 126),Z3568⟩,⟨Z687,(R u62 Z1518 62),Z2639,Z3879⟩,⟨Z902,(R u100 Z1750 100),(R u120 Z2895 120),Z3994⟩,⟨Z1089,(R u120 Z2057 120),(R u57 Z3118 57),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4132,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u7 Z1148 7),Z2191,(R Z3260 u128 128)⟩,⟨(R u76 (R u74 Z467 74) 76),(R Z1365 u28 28),Z2435,Z3665⟩,⟨(R u71 Z749 71),Z1563,(R u100 Z2689 100),Z3910⟩,⟨Z952,(R u37 Z1880 37),(R u121 Z2932 121),Z4023⟩⟩,⟨⟨Z141,Z1194,Z2276,Z3385⟩,⟨Z512,(R u76 Z1428 76),(R u121 Z2519 121),Z3758⟩,⟨Z799,Z1594,(R u62 Z2758 62),(R Z3961 u14 14)⟩,⟨Z997,(R u101 Z1932 101),(R u121 Z2982 121),Z4043⟩⟩,⟨⟨(R Z296 u69 69),Z1225,(R u62 Z2341 62),Z3512⟩,⟨Z599,Z1498,Z2588,Z3835⟩,⟨Z875,(R Z1656 u128 128),(R u120 Z2833 120),Z3981⟩,⟨Z1054,(R u101 (R u71 Z1997 71) 101),(R u121 Z3041 121),Z4066⟩⟩,⟨⟨(R u7 Z339 7),(R u121 Z1274 121),Z2385,Z3574⟩,⟨Z698,Z1534,Z2644,Z3883⟩,⟨Z906,(R u100 Z1754 100),(R u120 Z2908 120),Z4001⟩,⟨Z1105,(R u121 Z2093 121),(R u121 Z3149 121),Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4115,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1124,Z2117,(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨(R u71 Z366 71),Z1288,Z2409,Z3593⟩,⟨(R u7 Z713 7),(R Z1551 u126 126),Z2651,(R Z3898 u14 14)⟩,⟨Z914,(R Z1787 u36 36),(R u57 Z2920 57),Z4007⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4140,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u71 Z1165 71),(R Z2217 u108 108),Z3322⟩,⟨(R u74 Z476 74),Z1388,(R Z2458 u64 64),Z3708⟩,⟨Z778,Z1581,(R u37 Z2710 37),Z3922⟩,⟨Z966,(R u101 Z1892 101),(R u121 Z2937 121),Z4028⟩⟩,⟨⟨(R u100 Z183 100),Z1210,(R u101 Z2307 101),Z3427⟩,⟨(R u76 Z526 76),Z1447,Z2541,Z3778⟩,⟨Z804,Z1604,(R u120 Z2780 120),(R Z3966 u14 14)⟩,⟨Z1008,(R u101 Z1937 101),(R u60 (R u57 Z3002 57) 60),Z4051⟩⟩,⟨⟨(R u7 Z316 7),(R u57 Z1239 57),Z2359,Z3545⟩,⟨Z644,(R u62 Z1504 62),Z2593,Z3868⟩,⟨Z891,(R u37 (R u1 Z1678 1) 37),Z2843,Z3986⟩,⟨Z1067,(R u120 (R u100 Z2049 100) 120),(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4119,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1128,(R (R Z2140 u10 10) u58 58),(R Z3234 u64 64)⟩,⟨(R u71 Z370 71),(R (R Z1313 u10 10) u58 58),Z2415,Z3615⟩,⟨(R u7 Z722 7),Z1555,(R u100 Z2676 100),Z3902⟩,⟨Z926,(R (R u100 Z1865 100) u108 108),(R u57 Z2924 57),Z4011⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4147,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1174 71),(R Z2221 u108 108),Z3335⟩,⟨(R u76 (R u74 Z480 74) 76),Z1392,(R Z2483 u108 108),Z3718⟩,⟨(R u76 Z790 76),Z1585,(R u101 Z2734 101),Z3926⟩,⟨Z971,(R u101 Z1899 101),(R u121 Z2941 121),Z4035⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u120 Z1217 120),(R u101 Z2317 101),Z3472⟩,⟨(R u76 (R u74 Z573 74) 76),Z1485,Z2557,Z3789⟩,⟨(R u65 Z843 65),(R (R Z1629 u28 28) u64 64),(R u120 Z2792 120),(R Z3971 u14 14)⟩,⟨Z1020,(R u101 Z1941 101),(R u57 Z3012 57),Z4056⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1248 57),Z2370,Z3563⟩,⟨(R u74 Z683 74),Z1511,Z2615,Z3876⟩,⟨Z897,(R u101 (R u65 Z1704 65) 101),(R u120 Z2886 120),Z3991⟩,⟨Z1076,(R u120 (R u100 Z2054 100) 120),(R u62 (R u57 Z3110 57) 62),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4123,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1139 7),(R Z2164 u108 108),Z3257⟩,⟨(R u74 (R u65 Z418 65) 74),(R Z1362 u28 28),Z2430,Z3645⟩,⟨(R u71 Z745 71),Z1559,(R u100 Z2683 100),Z3906⟩,⟨Z947,(R (R u100 Z1870 100) u108 108),(R (R u57 Z2929 57) u58 58),Z4018⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4157,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1184,(R u60 Z2229 60),Z3351⟩,⟨(R u74 Z485 74),(R u76 Z1423 76),(R (R Z2487 u108 108) u128 128),Z3746⟩,⟨(R u76 Z796 76),Z1590,(R u101 Z2746 101),Z3930⟩,⟨(R Z992 u28 28),(R u37 Z1906 37),(R u121 Z2945 121),Z4040⟩⟩,⟨⟨Z290,Z1222,Z2329,Z3506⟩,⟨(R u76 (R u74 Z583 74) 76),Z1495,(R Z2567 u58 58),Z3825⟩,⟨Z859,Z1653,Z2806,(R Z3975 u14 14)⟩,⟨(R Z1046 u5 5),(R u37 (R u7 Z1973 7) 37),(R u121 Z3038 121),Z4060⟩⟩,⟨⟨(R u71 Z332 71),(R u121 Z1268 121),(R Z2380 u126 126),Z3569⟩,⟨Z688,Z1528,Z2641,Z3880⟩,⟨Z903,(R u100 Z1751 100),(R u120 Z2901 120),Z3998⟩,⟨Z1098,Z2064,(R u121 Z3142 121),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4133,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1149 7),Z2193,(R Z3261 u128 128)⟩,⟨(R u76 (R u74 Z469 74) 76),(R Z1366 u28 28),Z2436,Z3666⟩,⟨(R u71 Z751 71),Z1564,(R u120 (R u100 Z2692 100) 120),Z3914⟩,⟨Z956,(R u37 (R Z1888 u5 5) 37),(R u121 Z2933 121),Z4024⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1196,(R u37 Z2278 37),Z3386⟩,⟨(R Z515 u12 12),Z1431,(R u121 Z2523 121),Z3759⟩,⟨Z800,Z1595,(R u62 Z2762 62),(R Z3962 u14 14)⟩,⟨Z999,(R u101 Z1933 101),(R (R Z2998 u124 124) u126 126),Z4044⟩⟩,⟨⟨(R u7 Z306 7),(R u120 Z1226 120),(R u62 Z2343 62),Z3515⟩,⟨(R (R Z621 u5 5) u14 14),Z1499,Z2589,Z3837⟩,⟨Z877,(R Z1657 u128 128),(R u120 Z2834 120),Z3982⟩,⟨Z1056,(R u101 (R u71 Z1999 71) 101),(R u60 Z3060 60),Z4068⟩⟩,⟨⟨(R u7 Z342 7),(R u121 Z1276 121),Z2388,Z3575⟩,⟨Z702,Z1537,Z2645,Z3884⟩,⟨Z908,Z1755,(R (R u120 Z2909 120) u128 128),Z4002⟩,⟨Z1108,(R u121 Z2096 121),(R u121 Z3150 121),Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4116,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1125,Z2118,Z3211⟩,⟨(R u71 Z367 71),(R (R Z1310 u28 28) u58 58),Z2411,Z3596⟩,⟨(R u7 Z714 7),(R Z1552 u126 126),(R u60 Z2656 60),Z3899⟩,⟨Z915,(R u100 Z1799 100),(R u57 Z2921 57),Z4008⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4141,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1167 71),(R Z2218 u108 108),Z3324⟩,⟨(R u76 (R u74 Z477 74) 76),Z1389,Z2463,Z3710⟩,⟨(R (R Z780 u12 12) u14 14),Z1582,(R u37 Z2716 37),Z3923⟩,⟨Z968,(R u101 Z1895 101),(R u121 Z2938 121),Z4029⟩⟩,⟨⟨(R u76 Z184 76),(R u120 Z1212 120),(R u101 Z2310 101),Z3443⟩,⟨(R u76 Z529 76),Z1469,Z2542,Z3780⟩,⟨(R u1 Z823 1),Z1605,(R u120 Z2783 120),(R Z3967 u14 14)⟩,⟨Z1017,(R u101 Z1938 101),(R u60 (R u57 Z3003 57) 60),Z4052⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u57 Z1242 57),Z2362,Z3547⟩,⟨(R Z647 u69 69),Z1505,Z2594,Z3873⟩,⟨Z892,(R u101 (R u65 Z1692 65) 101),Z2845,Z3988⟩,⟨(R Z1072 u69 69),(R u100 Z2050 100),(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4120,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,(R (R Z2142 u10 10) u58 58),(R Z3235 u64 64)⟩,⟨Z386,(R (R (R Z1314 u10 10) u28 28) u58 58),Z2418,Z3616⟩,⟨(R u71 Z736 71),Z1556,Z2677,Z3903⟩,⟨Z940,(R u100 Z1867 100),(R u57 Z2925 57),Z4012⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4148,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1175 71),Z2222,Z3337⟩,⟨(R u76 (R u74 Z481 74) 76),Z1393,(R (R Z2484 u108 108) u128 128),Z3719⟩,⟨(R u76 Z791 76),Z1586,(R u101 Z2736 101),Z3927⟩,⟨Z974,(R u101 Z1901 101),(R u121 Z2942 121),Z4036⟩⟩,⟨⟨Z284,Z1219,(R u101 Z2320 101),Z3473⟩,⟨(R u76 Z577 76),Z1487,(R Z2563 u58 58),Z3810⟩,⟨(R u65 Z845 65),(R (R Z1632 u28 28) u64 64),(R u120 Z2795 120),(R Z3972 u14 14)⟩,⟨Z1021,Z1957,(R u57 Z3014 57),Z4057⟩⟩,⟨⟨(R u71 Z327 71),(R u57 Z1250 57),Z2373,Z3564⟩,⟨(R u74 Z684 74),(R u62 Z1513 62),Z2618,Z3877⟩,⟨Z899,Z1712,(R u120 Z2889 120),Z3992⟩,⟨Z1077,(R u100 Z2055 100),(R u62 (R u57 Z3111 57) 62),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4130,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1145 7),Z2170,(R Z3258 u128 128)⟩,⟨(R u74 (R u65 Z421 65) 74),(R Z1363 u28 28),Z2432,Z3661⟩,⟨(R u71 Z746 71),Z1560,(R u120 (R u100 Z2685 100) 120),Z3907⟩,⟨Z948,(R u37 Z1873 37),(R u121 Z2930 121),Z4019⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4161,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1187,(R u60 Z2235 60),Z3382⟩,⟨(R u74 Z491 74),Z1425,(R u57 Z2490 57),Z3752⟩,⟨(R u76 Z797 76),Z1591,Z2748,Z3938⟩,⟨(R Z994 u28 28),(R u37 Z1910 37),(R u121 Z2980 121),Z4041⟩⟩,⟨⟨Z293,(R u120 Z1223 120),(R u62 Z2332 62),Z3508⟩,⟨(R u76 (R u74 Z586 74) 76),Z1496,Z2584,Z3830⟩,⟨Z864,(R Z1654 u128 128),Z2824,(R Z3979 u14 14)⟩,⟨Z1051,(R u37 (R u7 Z1974 7) 37),(R u121 Z3039 121),Z4064⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u121 Z1270 121),(R Z2381 u126 126),Z3570⟩,⟨(R u74 Z691 74),Z1529,Z2642,Z3881⟩,⟨Z904,(R u100 Z1752 100),(R (R u120 Z2906 120) u128 128),Z3999⟩,⟨Z1103,(R u57 Z2067 57),(R u121 Z3143 121),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4134,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1158 71),Z2213,(R Z3262 u128 128)⟩,⟨(R u76 (R u74 Z470 74) 76),Z1369,Z2442,Z3670⟩,⟨Z754,Z1566,Z2700,Z3919⟩,⟨Z958,(R u101 Z1889 101),(R u121 Z2934 121),Z4025⟩⟩,⟨⟨(R u100 Z180 100),Z1199,(R u37 Z2285 37),Z3388⟩,⟨(R u76 Z522 76),(R u76 Z1432 76),(R u121 Z2525 121),Z3762⟩,⟨(R u76 Z801 76),Z1597,(R u62 Z2771 62),(R Z3963 u14 14)⟩,⟨Z1000,(R u101 Z1934 101),Z2999,Z4045⟩⟩,⟨⟨(R u7 Z312 7),(R u120 Z1227 120),(R u62 Z2346 62),Z3519⟩,⟨Z628,Z1500,Z2590,Z3854⟩,⟨Z879,(R Z1658 u128 128),(R u120 Z2837 120),Z3983⟩,⟨Z1058,(R u101 (R u71 Z2000 71) 101),(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188),Z4069⟩⟩,⟨⟨(R u7 Z343 7),(R u121 Z1277 121),Z2394,Z3579⟩,⟨Z705,Z1538,Z2646,Z3885⟩,⟨Z909,Z1758,(R (R u120 Z2910 120) u128 128),Z4003⟩,⟨Z1112,(R u121 Z2102 121),(R (R u62 (R Z3180 u58 58) 62) u64 64),Z4094⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
