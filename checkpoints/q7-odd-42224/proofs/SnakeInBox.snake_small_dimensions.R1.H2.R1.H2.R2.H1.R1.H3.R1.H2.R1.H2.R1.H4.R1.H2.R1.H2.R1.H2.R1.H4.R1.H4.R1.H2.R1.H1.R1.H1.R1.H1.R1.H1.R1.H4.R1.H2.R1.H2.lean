import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2190711 : Store4 := (node (node (node (node (node (lf 286725) (lf 128104447385737) (lf 999917878962077846) (lf 3326235)) (node (lf 10805715081) (lf 417811) (lf 53332689952801) (lf 3195245)) (node (lf 88520954912905) (lf 69823350956063) (lf 7449960491) (lf 123155503644696)) (node (lf 106113677910169) (lf 1925327) (lf 7986798679) (lf 12885450816))) (node (node (lf 11074084997) (lf 1053944579064430763) (lf 14564384921) (lf 3391803)) (node (lf 1946361877) (lf 100617327796375) (lf 15504007331) (lf 3416479)) (node (lf 120407194820755) (lf 140200551866527) (lf 132507057873069) (lf 94569274638376)) (node (lf 11476967587) (lf 15906480269) (lf 208915397443676) (lf 14362001475))) (node (node (lf 1122313) (lf 7449468971) (lf 6241869909) (lf 3178833)) (node (lf 954848892909928580) (lf 34638710399003) (lf 1062977070777794724) (lf 11275395112)) (node (lf 8117414157133615939732) (lf 1614019) (lf 132507192058031) (lf 102266124582956)) (node (lf 6778298373) (lf 6107603027) (lf 2089153) (lf 17046683720))) (node (node (lf 9961593105864873607174) (lf 132503030849709) (lf 1826911) (lf 3318163)) (node (lf 7895918115861830975622) (lf 4362575917) (lf 57731273498665) (lf 1966215)) (node (lf 10671579287) (lf 1035941177349128326) (lf 1007715) (lf 126456051843126)) (node (lf 96218610196643) (lf 121510599237829) (lf 3178761) (lf 16107864148)))) (node (node (node (lf 1335429) (lf 1044928033423917192) (lf 48934106603593) (lf 3178789)) (node (lf 7674638256168252833928) (lf 12282388643) (lf 12986944727638820388896) (lf 3342703)) (node (lf 972865490711134344) (lf 69823216672815) (lf 15906726115) (lf 139648178307096)) (node (lf 123705863938201) (lf 1053962173398220994) (lf 1900760) (lf 13893107776))) (node (node (lf 11074183301) (lf 130304007577771) (lf 1008925627905638552) (lf 3408193)) (node (lf 1946329093) (lf 104465887019158) (lf 13134568226422340206660) (lf 3539325)) (node (lf 981886983952621714) (lf 9371810785588483047582) (lf 132507057627309) (lf 11274838056)) (node (lf 12013887651) (lf 1712335) (lf 208914457788476) (lf 15436636262))) (node (node (lf 92918464454789) (lf 16040468655) (lf 53332555767837) (lf 3473749)) (node (lf 84022336846697872777953286) (lf 138001528610971) (lf 108203214782563847118798918) (lf 12886007872)) (node (lf 1302559) (lf 1613893) (lf 8855513644349823500462) (lf 117659287601196)) (node (lf 125905692565667) (lf 14430150867) (lf 139654084690112) (lf 15034081376))) (node (node (lf 1302663) (lf 97318390276241) (lf 69825498701911) (lf 3490145)) (node (lf 2214797335) (lf 4362575901) (lf 16175145191) (lf 92369177608216)) (node (lf 14966841503) (lf 48933703852041) (lf 679987) (lf 12482797626)) (node (lf 127005875314855) (lf 972894631594852500) (lf 3260687) (lf 126458199326806)))) (node (node (node (lf 1335443) (lf 32438613270563) (lf 53332287332425) (lf 3522861)) (node (lf 10134659219) (lf 417829) (lf 6913040483) (lf 3473779)) (node (lf 10404368998033204142098) (lf 106115691405487) (lf 16040943787) (lf 13087506460)) (node (lf 123705863905425) (lf 7315628109) (lf 1007675) (lf 125357211287616))) (node (node (lf 73735) (lf 130303739076749) (lf 16846135515) (lf 3408201)) (node (lf 86321931657363) (lf 450601) (lf 130307497681093) (lf 3441023)) (node (lf 33537319477269) (lf 4362592289) (lf 1080994218401956012) (lf 13892911144)) (node (lf 55528088969251) (lf 1712209) (lf 14093884496544902398014) (lf 17047249022))) (node (node (lf 756683911430455428) (lf 12819226791) (lf 6241820701) (lf 3408215)) (node (lf 118207768879251) (lf 9224227824150619963546) (lf 131407143526599) (lf 14227767303)) (node (lf 2080595991) (lf 55530236715013) (lf 16175194349) (lf 102266795671606)) (node (lf 125905692565637) (lf 14430134419) (lf 3252619) (lf 1966159))) (node (node (lf 1695919) (lf 106114751733905) (lf 69825364418591) (lf 3424613)) (node (lf 2214797321) (lf 106115557187741) (lf 132506789388457) (lf 105563317338136)) (node (lf 53328528777241) (lf 99135754527527676485877768) (lf 2056371) (lf 13893058618)) (node (lf 8486285992611741450374) (lf 103367511432038939215151174) (lf 3211543) (lf 126458870415456)))) (node (node (node (lf 1089541) (lf 102816082665643) (lf 14564384981) (lf 3506485)) (node (lf 1220629) (lf 1387141673934684180) (lf 15504023779) (lf 3187075)) (node (lf 102814874558611) (lf 105015911309487) (lf 7315693645) (lf 125354795368476)) (node (lf 2886000675) (lf 15906480325) (lf 17114816699) (lf 1597512))) (node (node (lf 1122439) (lf 8707709974640019669132) (lf 1810525) (lf 3195211)) (node (lf 117108525703317) (lf 532505) (lf 1062977070778040516) (lf 10200743943)) (node (lf 88521223397525) (lf 12953575585) (lf 69826438324327) (lf 125355600674856)) (node (lf 55528357437477) (lf 12396576851988690042896) (lf 17114587327) (lf 15033172040))) (node (node (lf 95118293049477) (lf 1450033) (lf 123709890928797) (lf 3539287)) (node (lf 100615985488019) (lf 4362575931) (lf 1071984270166769830) (lf 15033491552)) (node (lf 6375596055) (lf 954875284410613892) (lf 8892402629997261095088) (lf 116560447045686)) (node (lf 56627600613411) (lf 12544200349672429731860) (lf 3449251) (lf 117661971955796))) (node (node (lf 2214731785) (lf 1466419) (lf 9371954918370892693662) (lf 3424615)) (node (lf 119307280507029) (lf 1564735) (lf 1925227) (lf 10201194520)) (node (lf 53330676293649) (lf 1679555) (lf 137454121795762) (lf 125356808634426)) (node (lf 92919941079177) (lf 119311441649815) (lf 3490073) (lf 139653278580836))))) (node (node (node (node (lf 9518817198302440767492) (lf 792726454291169416) (lf 999917328870719638) (lf 3522845)) (node (lf 11879456905) (lf 3959873587) (lf 12986944728738600517712) (lf 3211631)) (node (lf 720660063086346376) (lf 69823216705591) (lf 7181459499) (lf 125354526933016)) (node (lf 123705863954585) (lf 1794243) (lf 7986798647) (lf 13087801408))) (node (node (lf 13221568645) (lf 1053944579064422562) (lf 15101272277) (lf 3522875)) (node (lf 46731190542357) (lf 105015642742935) (lf 15772442787) (lf 3441021)) (node (lf 120409073901723) (lf 140200551833775) (lf 130307900350637) (lf 100066832859176)) (node (lf 15235063971) (lf 663631) (lf 208915397443644) (lf 14362894422))) (node (node (lf 40134926016521) (lf 7449468967) (lf 6241869853) (lf 3375445)) (node (lf 1237015) (lf 94905178124558541550665770) (lf 1892455) (lf 12482723847)) (node (lf 8117414157133615939724) (lf 1630403) (lf 140203773485287) (lf 105564659515436)) (node (lf 88255274378863047984037892) (lf 5704933395) (lf 1974497) (lf 14227767375))) (node (node (lf 1302673) (lf 106114751783081) (lf 53332690034775) (lf 3375457)) (node (lf 7896026205551422750854) (lf 4362575901) (lf 57731273269289) (lf 17046683655)) (node (lf 12819095707) (lf 44535120453701) (lf 1007699) (lf 16107618358)) (node (lf 100616656707747) (lf 119311307415701) (lf 3162383) (lf 139652204838996)))) (node (node (node (lf 1597573) (lf 1044931881915957384) (lf 48934106603545) (lf 3211559)) (node (lf 1204243) (lf 12282388627) (lf 15101321377) (lf 3482023)) (node (lf 972865490711117960) (lf 69823216672799) (lf 16846266603) (lf 92369446043676)) (node (lf 106113677893777) (lf 5436448837) (lf 1040507) (lf 116561118134336))) (node (node (lf 13221666949) (lf 130303739125925) (lf 1794139) (lf 3522881)) (node (lf 5704491029) (lf 100617260679318) (lf 13134568226422340206628) (lf 3359103)) (node (lf 1286173) (lf 1581121) (lf 130307497500845) (lf 13087604776)) (node (lf 8338730055520019054755) (lf 1695943) (lf 2089087) (lf 1966147))) (node (node (lf 92919001325701) (lf 11745452199) (lf 6510321741) (lf 3490133)) (node (lf 84023517438318590189256710) (lf 7010609527555859234970) (lf 108203214755541699262988326) (lf 1597575)) (node (lf 2214846487) (lf 46734412161093) (lf 9372026984762365821102) (lf 125355869110316)) (node (lf 95119098552453) (lf 14698586323) (lf 3162371) (lf 15302516836))) (node (node (lf 1433735) (lf 132503030833321) (lf 53332690001951) (lf 3514795)) (node (lf 1677910025) (lf 499757) (lf 132506789404841) (lf 94568200896536)) (node (lf 1318945) (lf 99135754527527676485877828) (lf 13651140118577370775602) (lf 13087752250)) (node (lf 100617059360931) (lf 990909030104334484) (lf 3293455) (lf 16107880534)))) (node (node (node (lf 1597587) (lf 58827831877675) (lf 53332287332377) (lf 3375413)) (node (lf 10403111059) (lf 417813) (lf 7181475939) (lf 3539315)) (node (lf 10404369013426501148690) (lf 106115691405471) (lf 9224444023324234498218) (lf 116558702215196)) (node (lf 8265006124671624773776) (lf 14027432133) (lf 8523833435) (lf 126456722931776))) (node (node (lf 188423) (lf 6936768500368374268044) (lf 14832853147) (lf 3424585)) (node (lf 117108257235091) (lf 450585) (lf 125909316706469) (lf 3473791)) (node (lf 51131384569877) (lf 4362575905) (lf 1067481769849749676) (lf 116559507521576)) (node (lf 3020202019) (lf 53331750395977) (lf 14093884496544365527102) (lf 1695816))) (node (node (lf 756688309476966532) (lf 16040452263) (lf 105180088500219139439820828) (lf 3424599)) (node (lf 100615985504407) (lf 9224218816401005428890) (lf 1071984270166999238) (lf 14228185172)) (node (lf 4228112411) (lf 125908377247941) (lf 16175194289) (lf 105565330604086)) (node (lf 1026913085091496068) (lf 1744981) (lf 3285391) (lf 1966287))) (node (node (lf 927837191354318982) (lf 132504104607913) (lf 105785658223678075989245982) (lf 3457381)) (node (lf 84628054144109948558278664) (lf 103916399599773) (lf 15638241449) (lf 10201096216)) (node (lf 53328528777233) (lf 99135754527527676485861384) (lf 1859795) (lf 116560715481146)) (node (lf 1384489) (lf 103367511432038939215151126) (lf 3277079) (lf 16107962464)))) (node (node (node (lf 4630683653) (lf 102815948431523) (lf 119311441764505) (lf 3522869)) (node (lf 46730922074131) (lf 1499191) (lf 15772459235) (lf 3219847)) (node (lf 120407060603027) (lf 105015911309471) (lf 7315693613) (lf 126454307012636)) (node (lf 6644129827) (lf 13758931085) (lf 16846250171) (lf 1695939))) (node (node (lf 1237127) (lf 8707709976289488437388) (lf 53332555817045) (lf 3244363)) (node (lf 117108257235077) (lf 335897) (lf 1062977070778040484) (lf 10201653272)) (node (lf 121506572230805) (lf 12953559201) (lf 69826438291503) (lf 126455112319016)) (node (lf 6778331173) (lf 1080987069898670284) (lf 1148555359906676926) (lf 15301640264))) (node (node (lf 112711552966797) (lf 35737416605737) (lf 121510330736797) (lf 3391835)) (node (lf 118209782145171) (lf 4094124077) (lf 1071983720075411622) (lf 15435874311)) (node (lf 10805829787) (lf 1026932878448541828) (lf 1007735) (lf 117659958689846)) (node (lf 56628003282983) (lf 12544182333624451366932) (lf 3514795) (lf 123159530176596))) (node (node (lf 5435957257) (lf 450611) (lf 9371950412022486253726) (lf 3457383)) (node (lf 88520954929289) (lf 69823350956091) (lf 7449976939) (lf 13892780056)) (node (lf 87045020344130017658339344) (lf 1794253) (lf 8523800679) (lf 126456320278586)) (node (lf 128104447402149) (lf 999917878962176198) (lf 3195163) (lf 16108011622))))) (node (node (node (node (lf 1106053) (lf 1044931881915957412) (lf 1777753) (lf 3178785)) (node (lf 11879587985) (lf 3959840803) (lf 12986944728738600517664) (lf 3285391)) (node (lf 972865490711134356) (lf 69823216705583) (lf 109412288176133265261609002) (lf 126454038577176)) (node (lf 88521223381137) (lf 1925315) (lf 7986667575) (lf 12885491776))) (node (node (lf 10000375941) (lf 1417261) (lf 14564368537) (lf 3277119)) (node (lf 46730922074117) (lf 855784546461073558) (lf 8634112179769926238370) (lf 3473789)) (node (lf 120409073868947) (lf 140200551833759) (lf 132507057823949) (lf 102265856147496)) (node (lf 11476983971) (lf 778319) (lf 208915397312572) (lf 15033983072))) (node (node (lf 79790579942186610048679940) (lf 7449600047) (lf 53332555767885) (lf 3391829)) (node (lf 47830836387863) (lf 94905178124558541550665754) (lf 61029942616135) (lf 12483354682)) (node (lf 8117414155484147122316) (lf 1728707) (lf 140203773452463) (lf 13892943916)) (node (lf 95119098552483) (lf 6107619411) (lf 1974465) (lf 14228774996))) (node (node (lf 1433745) (lf 132503030849705) (lf 69825498701915) (lf 3408225)) (node (lf 1253401) (lf 532541) (lf 57731139051561) (lf 17046757502)) (node (lf 12819095703) (lf 57729796874309) (lf 1007667) (lf 139650191573046)) (node (lf 127004935774371) (lf 990910679573217476) (lf 3211535) (lf 123159664394326)))) (node (node (node (lf 1204359) (lf 1044931881915941000) (lf 53332287348809) (lf 3227943)) (node (lf 1543675923) (lf 12550824099) (lf 8302034753247350751392) (lf 3359091)) (node (lf 32437673631771) (lf 96111964126363120197550110) (lf 15906726059) (lf 102265050841116)) (node (lf 123708011454621) (lf 7315529805) (lf 1007723) (lf 117660629778496))) (node (node (lf 13221798021) (lf 130303739125901) (lf 104576584825608357357961242) (lf 3547567)) (node (lf 5704425477) (lf 104465886920854) (lf 13134550210374361710628) (lf 3383707)) (node (lf 18143888236565) (lf 4362592317) (lf 1080994218402152652) (lf 11274879016)) (node (lf 1351717) (lf 1827023) (lf 14093884496544902529118) (lf 1966275))) (node (node (lf 92919001391241) (lf 12819226795) (lf 53332555702301) (lf 3539285)) (node (lf 87421443301523) (lf 9224227824150620029098) (lf 108203214782563297027211302) (lf 1105992)) (node (lf 4228128799) (lf 55530505183301) (lf 9372026984762097385646) (lf 16107536428)) (node (lf 125905692598437) (lf 14295916691) (lf 3195139) (lf 15435874383))) (node (node (lf 1433759) (lf 106114751766673) (lf 69825498701855) (lf 3375461)) (node (lf 2214797333) (lf 499741) (lf 15638257833) (lf 100065759117336)) (node (lf 53328528793629) (lf 99135164195684672269221896) (lf 2056419) (lf 12482838586)) (node (lf 127005875298467) (lf 990910679573102740) (lf 3326223) (lf 139652339056726)))) (node (node (node (lf 1597603) (lf 58827831861283) (lf 48933972287513) (lf 3391797)) (node (lf 14161207443) (lf 499749) (lf 6778806307) (lf 3252619)) (node (lf 87421711769747) (lf 106115691372719) (lf 1941613) (lf 117658213859356)) (node (lf 8265006124671624741008) (lf 15906513101) (lf 8523833403) (lf 16107700288))) (node (node (lf 319495) (lf 8707655931444491223180) (lf 16846119067) (lf 3457353)) (node (lf 117108525670547) (lf 3691323417) (lf 130307766132901) (lf 3506559)) (node (lf 85837127663781805736280084) (lf 11806208975238779502624) (lf 1080994217999302828) (lf 117659019165736)) (node (lf 6778298403) (lf 53331750395921) (lf 14093884494345342271550) (lf 14227767368))) (node (node (lf 86321394720901) (lf 16040583343) (lf 123709890978005) (lf 3473751)) (node (lf 118208171548823) (lf 9224227823600260169882) (lf 1071984270166999206) (lf 14362001415)) (node (lf 6375596059) (lf 117111747289221) (lf 16175177961) (lf 12214403126)) (node (lf 1026915284114751620) (lf 46734814781461) (lf 3326211) (lf 17046683727))) (node (node (lf 1187857) (lf 132503030800529) (lf 8265145767599913156766) (lf 3506533)) (node (lf 88520954929301) (lf 106115557073053) (lf 16175145129) (lf 13087473688)) (node (lf 53330676293661) (lf 12175328519692063703106) (lf 1859763) (lf 117660227125306)) (node (lf 22542605918217) (lf 103367511405016791359471638) (lf 3326231) (lf 139653010145376)))) (node (node (node (lf 9463472261) (lf 102816082649251) (lf 15101272279) (lf 3359031)) (node (lf 1946329107) (lf 93696104730988573316399126) (lf 15369789603) (lf 3375485)) (node (lf 120409073885339) (lf 140200551866551) (lf 13429720636300764741676) (lf 16107405340)) (node (lf 87650737709102135901454371) (lf 15906611405) (lf 16846119099) (lf 14227767363))) (node (node (lf 1368199) (lf 3288719403) (lf 6510321755) (lf 3260747)) (node (lf 117108525670533) (lf 4362412057) (lf 1044961022799544484) (lf 10470088732)) (node (lf 6936696433977169445004) (lf 869299194305052832) (lf 13503516619794991923246) (lf 16107503656)) (node (lf 55528088969221) (lf 1728595) (lf 2089201) (lf 15435874376))) (node (node (lf 918828891648401540) (lf 97318524526761) (lf 1008927827197329612) (lf 3277149)) (node (lf 118209782210711) (lf 499771) (lf 1908841) (lf 15436144742)) (node (lf 10805829783) (lf 56630687899719) (lf 974931) (lf 123157516910646)) (node (lf 56628540153895) (lf 12544200349672429617172) (lf 3547567) (lf 125358553464916))) (node (node (lf 5436088337) (lf 483379) (lf 1843297) (lf 3506535)) (node (lf 119307817394327) (lf 69823350956087) (lf 7315742819) (lf 116558433779736)) (node (lf 88521357631641) (lf 1925325) (lf 8523800663) (lf 16107651130)) (node (lf 128104984289447) (lf 999917878962176150) (lf 3244315) (lf 139653412798566))))) (node (node (node (node (lf 1204357) (lf 8560081976655523119240) (lf 53332287348821) (lf 3391779)) (node (lf 14027202705) (lf 12550856883) (lf 12986944728738332016672) (lf 3309935)) (node (lf 972861642219094152) (lf 69823216705567) (lf 16040960235) (lf 16107372568)) (node (lf 106113677893785) (lf 1925339) (lf 1908953) (lf 12885549120))) (node (node (lf 13221601413) (lf 90673421238059478307651620) (lf 15101272217) (lf 3350935)) (node (lf 5704458261) (lf 104465887019174) (lf 1876069) (lf 3506557)) (node (lf 981871590655615122) (lf 9371810785588751483038) (lf 132507057823917) (lf 105564391079976)) (node (lf 15235080355) (lf 909391) (lf 1711434935858593852) (lf 15435874371))) (node (node (lf 84122371432581) (lf 12819243183) (lf 6510321749) (lf 3424597)) (node (lf 47832447000599) (lf 94905178115550791936065562) (lf 61029808365639) (lf 12885426183)) (node (lf 8117414157133615890572) (lf 1859779) (lf 9372026984762366017742) (lf 116559775957036)) (node (lf 125905424130211) (lf 5839151123) (lf 1843393) (lf 14362992726))) (node (node (lf 1695889) (lf 106114751766697) (lf 53332690034719) (lf 3440993)) (node (lf 1677910037) (lf 4362575917) (lf 15638257893) (lf 85772107743256)) (node (lf 14966579351) (lf 44535120437257) (lf 811091) (lf 105565599039546)) (node (lf 100617059377319) (lf 990910679573217428) (lf 3244303) (lf 125358687682646)))) (node (node (node (lf 1335431) (lf 1400875) (lf 53332287348761) (lf 3326251)) (node (lf 1812127763) (lf 12550824083) (lf 1859683) (lf 3391859)) (node (lf 32437539397651) (lf 106115691405495) (lf 16846282987) (lf 105563585773596)) (node (lf 106113677861009) (lf 5436448781) (lf 1007707) (lf 123158187999296))) (node (node (lf 7231862348606289805445) (lf 130304007577765) (lf 14967087323) (lf 3375433)) (node (lf 83418980732527781374738436) (lf 532535) (lf 13134568224772871192612) (lf 3408255)) (node (lf 33537319477275) (lf 35738356260897) (lf 1080994218402152620) (lf 11274936360)) (node (lf 24741763391523) (lf 1958095) (lf 14093884496544902529086) (lf 17046683715))) (node (node (lf 684626317392527492) (lf 16040452267) (lf 6510321693) (lf 3359063)) (node (lf 100615582834835) (lf 9224227824150620029082) (lf 128108608413863) (lf 1695879)) (node (lf 6375612447) (lf 55531042054213) (lf 9372022478413690945710) (lf 139649520484396)) (node (lf 125905424130181) (lf 14698602707) (lf 3227907) (lf 15436734566))) (node (node (lf 1695903) (lf 132503030833297) (lf 69825364451415) (lf 3391845)) (node (lf 1677893641) (lf 106115557187757) (lf 16175145189) (lf 102264782405656)) (node (lf 53330676293663) (lf 99135754527523827993837576) (lf 2056403) (lf 12482895930)) (node (lf 127005875364007) (lf 1761367) (lf 3227925) (lf 125359358771296)))) (node (node (node (lf 873787397950718084) (lf 10994736874783114616866) (lf 53332287234073) (lf 3424565)) (node (lf 7748434236364146507923) (lf 303125) (lf 6913024035) (lf 3449251)) (node (lf 102815008792731) (lf 106115691372703) (lf 7315742821) (lf 123155772080156)) (node (lf 1335331) (lf 14832738501) (lf 17114816747) (lf 139650862661696))) (node (node (lf 581639) (lf 8707709976289488486540) (lf 9224371956933029675162) (lf 3490121)) (node (lf 86321931657349) (lf 532521) (lf 130307497435301) (lf 3539327)) (node (lf 85837127663781805736230924) (lf 12953575601) (lf 1957999) (lf 123156577386536)) (node (lf 3020234789) (lf 53331750363153) (lf 17114718399) (lf 14362001480))) (node (node (lf 95118293082253) (lf 8781505959783715651750) (lf 121510733455517) (lf 3490135)) (node (lf 118209782161559) (lf 1548349) (lf 1044962122311188646) (lf 14362402902)) (node (lf 4228112407) (lf 125908377182341) (lf 16175177905) (lf 13893025846)) (node (lf 1368103) (lf 12544200349672429731908) (lf 3350935) (lf 17047347326))) (node (node (lf 3288473613) (lf 8855301943827497320592) (lf 9371954918371161129118) (lf 3359079)) (node (lf 84122774184073) (lf 105565801250972) (lf 1080992019110461608) (lf 10201137176)) (node (lf 53328528744465) (lf 1695949) (lf 1728691) (lf 123157785346106)) (node (lf 97318121824421) (lf 103367511432038939215052822) (lf 3408153) (lf 16107995236)))) (node (node (node (lf 10000343173) (lf 1053937981860438178) (lf 123709622509721) (lf 3359035)) (node (lf 5704425491) (lf 105015642841255) (lf 15772475619) (lf 3391869)) (node (lf 102815008776339) (lf 140200551866543) (lf 132507057873125) (lf 139648446742556)) (node (lf 11208532131) (lf 14832738445) (lf 1144052309766652090) (lf 14228676692))) (node (node (lf 1630343) (lf 3288719399) (lf 53332555816989) (lf 3342667)) (node (lf 954846693886673028) (lf 1531963) (lf 1062975421309026468) (lf 11274616839)) (node (lf 8117288054694580748428) (lf 680003) (lf 13503584176538449985582) (lf 139649252048936)) (node (lf 6778363941) (lf 5839167571) (lf 2089185) (lf 1966152))) (node (node (lf 385055) (lf 106114751783085) (lf 1008927827197264028) (lf 3211615)) (node (lf 6715326495144419672198) (lf 4094124061) (lf 57731273498697) (lf 1966087)) (node (lf 12819112095) (lf 963883583311200390) (lf 974899) (lf 125356540198966)) (node (lf 88858040197222780681601030) (lf 119311307530437) (lf 3383707) (lf 126458065109076))) (node (node (lf 9731940489) (lf 417827) (lf 53332690051153) (lf 3359083)) (node (lf 119307280507017) (lf 69823350956079) (lf 7315742763) (lf 117657945423896)) (node (lf 106113677910173) (lf 1794255) (lf 8523800631) (lf 139650460008506)) (node (lf 128104447402121) (lf 972895731106496662) (lf 3277083) (lf 17047617662))))))
set_option maxRecDepth 524288 in
private def p2190711 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd0c00b4345868a005a1bcc379002d0d061a08016868f0d1c00b40038c4e000a307c6270c1d180631386008beb189c2fa40618cc20182306c6950c1917be34a85ee8cb71a6c43445cd8d361732316c69b0d01178e34c85e28c2318b430846338d2e18ca2f3c6a10bcd10b6350842c833b1a840ce46218d42188232bc66b0cad18de33586368c6b1a2c33d46078d1618d2282c6ad0a0915ae348856a8bd71a4c2b545e78d1e15aa282c67f0a0910b632d842c833b181c0ce40618bd601822f1c5e300c117562f380608007175400148f78b6e141c2a8854a8c0b1034302480f8016203a190c28706410dd61d3837490eb0ebc43a415b80de056a472c287055114fe0be88e4854b0a1c15241df806a077a064c033019114f61d3853e87730e8c1dc4473874e14f2022c3a508e500c60188044819700cc065454f875e153a2b8c31d0ae10d661a0835880a300e4028404f8072013a1ddc3a90775038601d80e081c700ec07140df8076037a0f8c03d03e115261d7854888ef0eb423b435b86820d6a2a3c3af0a8d152e1d7854a8a9b0ebc2a644a5868e129223dc3ad08f511d61d6847488f30eb423c435f86860d7a1b0c34306c1014e01c8052916722cc2d242d185a2018243dc00310f617c22b8c5990b750c362b8830c8b9b17340014847858a188e31686228c3f1ab430f4085810a211a2f6c0db055109be35685ec84c309bc13080728c73086c16645fd8b360b322e7c0ad0222000c2e785fc86eb0dd429e86390d361a0a47ac0dd055123ce1ce839f046d21b643685a491e3035c20048ef83761fda476c127059d1a161ea83d68c0b120c1b183f082f701840bd85e30d3218120e6c1cd0981189618187fe8bd3162c2d245718c4a0182168c6850bd10b2e1688571059523ae28a85a0886310c421982ce91d31ddc3bf84690ee9239e02b813c91cb02c4066810487ab159c1ea84ac91c70efc1ec48e1875e0eac26c485d85520a9c069885c91bf079c15345df8bbe1a7218bc317062a01ca46ec03d007e1362421c27110850c96191832500e5236e2d2856307ad23661df83f491af146c3fb454f8932126c2a748d5838a086c11948d3843606aa468c27d05ba0a62467c3c508c60fc2466c58b0b61172e34c85cb0005232e1b583f10ca7193c31745d98bb2194a464c3ff08020f3c23b48c78ffa160c3b248c58fda16143b248c389ea1622460c591117f113c2d2463f8c7e0dd245ec527098122ee39f82b70f2d22e615c879686e30edc1b8484585560aa41288844910f166c44348b785ba214a45ac44707b122ce2b183d890130d3c404486d90da0f62458c1e3105122be27984bc915b0d74265485184da097c03948498b4219ce42886728bf321242fc48ab85721c222f2c5e500c122a615b873e914f0fac1a4836e914b016c11c48a383d20a9a450c0c305f20aa244fc0db055518ee31d837490131244254468d89220efc2c083db1012190c356868c913b035c1ff4129812604a244dc4210b11226605588978892224a44ac4ad0ace0f6a449c411112520fe1a7883e91270d3c1ee489181ae0aa207dc0fb040519760f182a68c7b19742e9c3750ba618f2447c24b034a088a094c1610251203e44281cf041212ec25e839900460d620c1c183101d223606b82aa911315e416a83cb1111222e16682cb0b3a22260b081268c9f1ab43274887850e0c3c16746258bd21a143124885839e0d5c25e488381a601ca355c6ab0d5a184a440c50f0af121fe132807290fb02ec1f4487b8d36173243cc58b0b4521de13e82dd0532192c2d148758a0e152c12a824f059921ce1df83f28b6b0dbc03d836a8b6716d42ad85b290e31654161455f8abe15942d8486f84a60924105486d8d46191e34b864686430c84039811706360b3a190c219064121ae08c883490d318e41ba432186320b3218fc31f064201ca433c21b05a52136188884c90b711a42d8415b82b60b3c169815f10b5219612e807290c70c7415442a583ce0c64152474185c20b643a048618416067c106485f861e0aa242ec1e700e5216e126807290b3071c104485784d6083242ac58b0a36168a429c5910b49214634586a4840f071412e81e1040d213e0f182890555213618980729097079c18a82ac909319ac3534847848e21160af80728c07098c0f3820a8bbb1774301484384c601ca337c6a10cdd21061e583e68bb31764333483f877e0f6a41ec5f10bf71a6c2fd483b880a162241cc83904ce09ac3ca48398e8609cc3a6479f8f3e005a41bc6d30f8a01ca41ac3cd012d19c634b86708ed71dac362801690671c9c2e2873c90632074331482f860616c2416c06106ea179434d863890570e1c22f4829854e0aac0b280e08cd319ac3344827884a1622412c4850d3f1a7c350866490470f241ff46798d2e19e2410c35707d5207e22481750909207635686aa90370f342bc45df88d2177c32783f290331ac440bc6970ca520561e585788c37177430d481387920fea408c0b3079a0f9a407c19100e517b6346856a8baf01842eb85ec901b015c039480b889e1212404c3bf0ad5192e30b86a28bb7176c32548078d421a7a33bc6ad0ced1876356861c8ba3000c2e7c5d10b9d201634586728c57177431546458d421912401c00306ea173c34a863a8c2f176430b46158d421852400c4eb03d2082a1c2c385002d) (q (ReplayFast.packedGroup 6 0x18a44b6c6e712d70ae4387495f8e0220f615c878e8c531e540ba83350c52191415c86fd0dee22643814679807207a427688e11202135c2b6857509420aac153834702ca095402480728ac30d742be840d08d219e42b08567107909461268251035525662c685170b45110e1388263062e01cc06982ac8837035c20d8822873f110c4af417f81a604220a0c10b02ba041a03dc18b02fe01ca02ec141027a0e7c02e407980f601e42434917922e0fc2418c4190b111d461e4841907cd02962d888310909026e04d80a50b991b0e3be86c30ea217144ac49698b1e233c4aa85a492cf13cc2c4496589da16224b1c18712c302e4082495f8b1e16921c8c5a50b460e4421e863a92bb19141eb495b85f205ac19e4959855e1d9a4abc4e70b11255640386508e1b1c3424149538c6a19224a8c5610b410f7e1ef86a50af1194e329836e92970efc05388b4904b20942d24937800e248449b85cb1051252634f85a4926f007c01482089243008c0168208901705c4405490189da1362377c5b704aa0c9a361c6c30dde1df42e2894a86cf0d9c07783dc91d30ecc416477392420dca3b7c9370cc91db634f85a88ed310742c446c38d86170c3be46c38ede1b0c212877308421db448082e50ed216f43be477f811a03223b4c775077e1ddc223877f11d2162c2be85a50d3a1a8c353864f0c8e1b16334860507ad1b0e3b886c50b121b0c06b87690efa16f44a445b981ae227420085770b720aa23b7c7670b8a1df2361c5890d861dec3b4c4e90ef91b0e361877c8e1b17641f846c38eea16042c4877712021b0c3b4876f0b8a16f427a84ef0ece1dfc474876d0e4a1de4172858b06ba000c3b989530872113c4a8870d077a02e41f883ed069207d24a9c58b0b4a1a74353881d0cd21e94198848492a310e422783e701721c32480c6c50efa170c3bb89510eda0d8420689010ee92546202894f89d216224a6c2ab04a20c9a4a5c2b90ecd25261b088c8928f09ac102492b92560fda4a2c3ff07f6059c04880de919310041ff88c90aee05a447a435990d20d6425c494387f2135a4a0c3bf07e124fe33b862e927b0f241f2493b81760fa401181069203101420b84110dde24043b949398ace12ba270c1bb09c1216e21d844510b50d66016835883eb137c24881f4926f19141ec41f58ca2195433786070c6a12b41b781f5099519e6264867d0cf2195c35883f10ac606f249ac44912670efc1ec83f112631914328492f879215e2496c4c107c61622495c6570cf924a616a82cd05e2049a493c2dd0ecd249620c88128cd70adc335487f849621fa31cc28d0c7121fe0d2821e84eb09d443f485f850e217a491c02b06b51bd630483970de9220e18b82a7055207bc441491b878a0f1c401490181ae208a352c28905160d02300c57307d10f5647c851b100a1a942d141bd8afa11a42d641b188220f74480834b1059000e20884470b4a1a8c33886470d3a0d3c27288930c020f041eb85190a2e15a42ae83c307aa18fc0d881bd000523e628d88f88c030d3c27284a90ace0f5a27fc2c5011e110616182c509fe0444300863e87830f04220891b0b49248630386488817102c471491f882622d248ec8070b49246e351864707ad246629c84c8922f159c2654915894207b426a49138dbe1eac416463d867a23d442844538c7a114a488c1510589243e23085b0921b1f4c00a800b0026005a485c0c30551242618583090bc90d1e1a283470af1241e1d183a5090d053e0a6814f0b6123fe2ca846d11fd06c60d8849507aa09ba335c7310cd5241617d85b092070ae4374466b80160054009866a92030f0421d83d891ff0c1c2d840dd81ba0ffa270c49109c212aa47ec649100a12b247dc59505f61e9247cc1b9095523de04880e081bb037423b83fa912b09440f848778b2a1e92434c49909ce12ea129c4d309ae094c2a5485b813e02b4401483d8b5a20641f847b1869e12b23d6c43b088a18fa3d4c3b707661e6a3d2c57d10b51e8e24884ca8f3f13941a788948f371194236882c8f330f0c1ec40cb811e044441e80ca8f0712f425d839906b11cae0b0809301c51c46179805704651bd62b783e68a87150c24f85128dbb0a1c0e281e305560a9c069831900e601341348202819b02cc06780cd02060a94026807285df0c3c177833d10a2034c47246d784ce0cf2369c357005a14b411d46cf843617f400a46cd8b3a10da140c28f051a0e0a13fc27f05021742365c6c111e608dc1cd83ea8d830e741cc83ea8d7b045c18d82ca8d5b0a1c18e85990599097e177825f04da1a82066c28f079a033408f80968d432134039811705951a6e14682d28c1315bc1f445cb8aee0faa092c1250705070e2e585d10c1218ec28c81c283a708dc11985210a4e005400581d286430bcc19046998b2221da0adc06902b5005e37080168d271b6434946918d761a42347c6c90d1d1a5e369879e8d171b5c34546818dba1a0233fc6bd0cfd19ee372867a8cd71b0433546618d9a19821c4c6cf07110d0e01f83428d2b095447b435f87560d7a1b0c3ab06c1189e367862687131b2c1c44015802a0e22005c00b0711004e0098388802f1eb400b46938f4a005a348c6f5002d1a3e3c180168d171e8c00b46818f52005a33fc711002d19ee3d880168cd71cac00b46618f32005a313c79b002d0e0e1c180168687) (ReplayFast.packedGroup 6 0xaa447a81e903ce036c13a80730e0a0d84348892500921bf410681ad039e1c0c149c4df09221ec210bc44109ea1bdc2e187010ee620ec00086a70cd21a7440e89c90e12162c2e286f10de61ae437c821705260be417d830106620bfc3618485090e0a1c22583b7054e20b40f4897e8527085c29b8292888313d42e187010ee620ec000869d103a171437882e513921c242c5843d08ca085c29b882506620a4e3d285b10dfe15ec0a88704842f16cc2d682f905f615ec3618705050e228a0a8c6290b1105161db81790911046e27a85890e1215742bd83d70e0a0d241a786290a821c0c2a784b88003171437882e513921c242c585c30e021bdc37986b90df213d42d185a5088e112c21e86fd0b12101420c86ff08d2000433286af0f4a06f4180833105fe13ec416805f876e121a000c9c90e12171437882e5023622b42e187010b16169422386fd09ea1dcc2c484190dfe101422786e7087a112c21c85a30dee1bec30a86210bb2000438181c70d22022c05a83cd07d60d4c259857900be166c2ce801280bf11a42be86f10de61be4361888704fa0bec16288fb0e0a110435a835d02a2195c1fb40018c4218544e4870905ca22b40d6858b0b4a111c37e844f0dce10f422584390b461bcc37c84a710aa25641c886eb0bde0714348808b016a0f341f5835b00b6051436182fb11a218fc3078293015e0004438844100be085a0a2c2f302320512456c1cf039626022ecc1ad04f20a2414582990d22026401685ca8237170c38085c50de20b944e487090b16169422386fd089e1b9c21c85a30a2a1dcc27a811b0aea0a2414584bb0d221c0c05e88550b961bac01188568237170c38089c90e12171437882e50b16169422386fd09ea1dcc2c484190dfe11a42be8405089e1b9c21e844b0b46145437b86f30d721be408d87a5037a0be4180833105fe13ec154882d06ea030c1db835d090e17641fb411b89ea162420c86ff0afa101435a86b30cae18d408d870310aa1bac135820503ae07a4382886989be1244456411b8df621a425d892d098226c4382849b093a0d4c348835d00260fdc08d80c310690e464ac839092ff14e438247738b8a01da0b2c2ab02ca0a9a32fc9c10d7503be32f86fa80ef01dc4bf40ed937a269c41e89a113060d3c22384df01da122433286670c8a18cc44980ef06e503b61a780f101da1dca4e9c58b0b591dce3b9889293a3008c10149cf8cae19d24e6c03b007a0ab24e5c2eb037e0a624bfc97f0dd919ce2238673101127264dd85bd0e0d236e322880711b526c644283571362126c4e3c45b08ae002a4e2c3e907ce0d2421c84a90ce719cc2d4476d85721c3c176876c93870fa41f3839706b527060068005001e17e24dfc03b007a0aaa3b6c171089e1db4244432383ce0c8c15349bd85721e124ddc5ab13730ae44ce49b7840a0084105454589b2135c04a854509a122c614488b0936b09a402489b38396083232ec2890cb926c644280bd0ae60faa4d7c3cd01220faa4d6c40f01cd26ae15c80a70e860bac4cfc99f10d926a616e8617882609f430b4971812625c230bc0a7088e185a4d0c2b90f25221e0f484d50ddf0a9c15581650ddd1a86143830f05e20aa415381e703c62684133827100e61a840b08887043d269e15c8790934b06640ef49918af60bfc29d85ae8edf05d4224876e81cf15f423483bf01ce03b407489911169268e198882488170b9c42a40e7881e111c24286630cca193c322887301ce102a4d0c2f100f60cf24cfc5690c2d26764be899b8f2e26662de8794932f170c2e38794932b1fec4c9c5c50f25185e30b8298932324c4439498f8f1a26362e287ea93170cf412b807a9313162c3d286af100e16824c3c68f0b8a005a01cc039007a082a4c2c6c30c3623424c1c2b90f15260638188550dd524262bf89090bca11b42d8497f855e1bc23b7c76f090925f62e085c50ffd25ee3c785c50fe525e63c589778b8a1f824bac2b90f2925ce15c878c8cbf0ae43c44077857201da2fcc2b90d1d03ce2fc80f2853b0acc3b1407780ee1d4a11ec28306060a7203bc2b30de101161d285cd0ba2197c02282fb05860cd411e80770ba925c60b080e092df0144084496d820a007c084490392be240c393495f856e0aec378472391ba1c9c157872291bb0adc15887528c2f186430b85db0d4622ca2fbc45108150d0e14483428b6f135c26c85530d2909660f484ed04b216dc2fb82a7055a15d401d835f09ad17de27685f703d2095426884d7117f00fc1af44d183d213b426886950cf2154c10545f783d213b448088dd06bd16de12c81e9001a16dc1af89008b6f07a414582a70556033c0b280c3001a09642768589080a23842db80950b86171413a8801008225b44af82ed0bee1bfc38486f108d2227e0ba88818b1621be22788248bef0bb40b880a101e617dc40382b90f2e203e2c588be812b0a2c15382550b6e0aac04a86951102152a12cc1e904b209de145889e84b313b42c4862903d20964104820b10de154c0f4869509ae0fe415582ad05120a1c19b83430dde072c03182768d2b15d424f82a70b6e152a314c1e909da240426a83f90aea0aaa12cc4ed0b121074210841903d2238401c867907f20aac156857505120be426a83430d2a16dc12a880f0042012400e8205062e09642a9854b04ee144411c82d712be))) (q (q (ReplayFast.packedGroup 6 0x12b433686750c9e18dc2ed83f506de0f6c06180410132041a0d8c47f07ad05160a080e2827b0204028412586a20704256411f8922137c25540e7861e0a1c153403980761b24073803881db0cdc4db40218c06079c13180ed0042081208dc4d709b215d404a89bf105103c624c84d304a60df4283835881df1264214835f09a6094c287850709720d5c1ef40ed80ca013c30140eb862e23d403940e9850e079c18c82a681cf0cdc15640dd84e201241064091924a037400fc37b085e1d4449183e48003171403b80010b86171427a89c90062197c41e8973117226f41af84170afa039c23489830b12047c07583e3012217e401480bd003e08342ab84c1134e25ac22780e9036205144d0409181ce260c2c58469051602d404882a905f21e9435a8669101625aa075c0310b8a197c08f8001139222e44de85c3107a105c4b980e7130611a42be835f09ea03bc07689a106ba046c0eb81e703ee03ac2fc828b079a03c41fb80c301d220d4154844f02c60c9c08c896a81e30d7420b80e71306162c234857d0ca219543278817100e181c31a86630d6206f429b8121134e03c41f5843909060ec4475855881e3105c1a484b70ab20ec424380f106d9048626f87a281d7046c0eb85c5000226f401889730cbe0d7c4e488b90b8620f420b80e71306047c07780ed13420d74234857d09ea073c4d380eb09be124421c84cb01d224aa08dc5c5000226f401889730cbe0d7c4e488b90b8620f420b80e71306047c07780ed13420d742c584690afa13d408d828b050e17e4361893705ba10e407485a512aa0fda08dc4690afa0aac15380c305f20fdc40c87a481db13d412c81e909b2135c2a985410aea126440084d101da0084027807f010204640ea82f3027903be01885c50cbe047c1af800109ea046c07789a0823f0044458411b83d213642a9820481df00042e281cd0bf2272445c89bd0b8620f420b803112e6039c4c184690afa197c07784f509860d7409089a709be158429b81b3079a0a2c1f5835b07320e4c1bd8559023609d406c811f1069048600085c5139222e44de85c3107a105c018897301ce260c0e685f9079a0a2c32f80ef09ea085c1f58353024215e425d85570a3e084c1068013089e013c03f8081086a04fc4b54121879a0a2c2b6849b00260a5441a82a9024204944a6429592e2036423c84368427039c4c18353079a0a2c234857d0a2a147c2588989002615e417c859d04260aa210bc28b09ea170c41e80e713061624234857d08720f8425e84c1117a15b424d85150aae14944c4820500260be443f843305520b54109c0c30d860fdc16e8651100e16a20e6c0010b8a272445c89bd0b8620f420b803112e6039c4c1858b0cbe0d7c07784f5000e06c44d081cd042e26c41ab8885098222f417b848f0ada15cc2ba849b0a2a14941f5800b10fe1db421c842b08660b4c1d183b3076e26243618305060e0bec16e87810d8e1d0c2d4882d0d3a14e41098504842f171400084f50062197c1af89c9117226f42e1883d082e25cc0738983000e06c44d084690afa269c07581b3887206ca0e6c5c5000213d4018865f06be272445c89bd0b8620f420b897301ce260c00381b1134211a42be89371242081421c85570982269c0d9c0e9028906c60f48679041105162c584690afa0d7426f849107ee194432a8817100e18d435885a50b42132c3d2832d0a36075c4a3874281d3162c06180e9014a209417c832d05520a1c49340eb92e6197c49b81d703d226841ae84df0922132c33e86370cae0fc41fb83bd01d6229a08dc11b028a167c40d8346828b0df41c2835b079a0faa08dc573094a0fac1be835a81db07a437784d8806300042e284f51062260c00085c5139222e427a80010b8617142c5803105f21974077865f107a26f408d82a901da036c2fc411b888e105c2c58575050e1b0c17d82dd0b4a029c30b86a3035a191c44983dd0f220d2425e40ed907a111c4de841705f20a9c47a81e704ea01cc02489b5041a06b44d54031800217144de80010b86171441e8001082a162c2e284f5088e00c43578645100e16942d085150572029c14a83dd112626ac1a481cd0f2100c622380010b16171427a80310a6e0544076800d07a2036c1b0840308c216c42bd89a081db13d422380310a6e05441d380010b1620c42e2811b0af614ec29c85b101da0a240f18165001e10540778275040a06b40e289aa81db170c27a85f9057200642328447082a162c3c086c7028a20e43a187a9039603b41068023117905160538415044a0bac4d585a510da06cc35183c30ba2191c31d834b07b9046e00085c5134100c6000858b0b8a00c42d740ad87a2036c20140318b1610542ae857b09ea0ae405389a110da07a40a88295124e154c4d58287040a072c0e282ab01b6261a000c5c30b8a13d44e486f70e121bc4380858b0ee6000434e86a30d4e207431986470ce219a4220821708c211a437f82ff10621bf401885af0af6046c382855102a100c637b883b08d21bfc41886fd088e051423684610b161bcc35c86f903e614dc0a887050602264429c84810bc620b40d885e1069602b4018836d098a0dca08dc4f51076111c08d43018b161bdc37986bb0d721be438283610af6264449285af0dfa14e4223814511d2122217fc6f70df61aec27a82f905f619743618287054e) (ReplayFast.packedGroup 6 0xc3c08e4117817e0bcc007821b00ae045c12f88d5046e14a41ca411d84360bcc02b800f04be08cc0cf898a822f02fc179800f0436015c46e811d0356021439181c5032a08e408b81428357086c46a81aa823b237405f82f3001e086c02b82cb022e065408e81ab846e14a439e411d84c21cf205fc2f3001e002408e821b00ae005416f84a30782166c08b81e5046e144c12f8261048e094405f81ab0a9902fe0f2821b05e6003c004811d002a0f0408b80bf03e1094610d82f3001e002408e80150782045c02b81e5046e09840ca873c83cb07940078009023a005429082f300ae086c1e08117032a0b7c3ca873d061e08be158876283cb003c004811d002a1484179805704360f0408b819503a70adc39e41ab8d5a2372008c0bf0022079439141a385ca0d9a05fc2f304361af400780bf04c20a3425081ed035608bc0f281a30e7902fe00880bf117e0a340f681e5111a240a05fc21b00ae0bcc11b800f0012047414684a103da07940e986ad09b621d4128805384aa0a9a008c5c7063e003c02980090022086c179805704be04741948147017e0bbc0f281d3072b1d8c1c5c2b10e790ca6479845c863f0bcc0078009023a086c12f81e500ae074c0c382310e79068e179800f0436015c11b825f03460c6615b879483e3086c02b82f3046e003c004811d002a0b7c0f883e28347068c274855309a9050e1ce814284a3166c2cc854a849309242a5423185761c1a103c87b0efd016e172875280af003c004811d05e6016c02b82de83cb07941c54195801e23541348864810f23bc39e405384360bcc146800f00a6108c1cb85730ade0b34169805702c6021c0e288d504d20944039408785e6003c004811d04360a340298423072e15bc1668057032a04e42b98459065216fc0438206832b07240ca8238810f0a3410d82cd05a6058c007847b04620214123848d010e01ca118c21b051a08dc119819f0461081e21183ba80a70ca4146821b001e002408e82f300a602e421283970ae615bc16682d300ae058c09c8207063208dc1198195033e0e543958415063e06140824415884a08c41ddc4f70b110e56356830f0b910c660b18085048e01cc041810a840f015c10d82f3001e23541b48269063e0f8a09cc28d04360bcc16682d302c6015c0078009023a098418c81d280a70bcc0078009023a014c16f8639051a0ca410d82cb12e215bc08b8139055201da09cc8510d9604e419e408986721ffa029c053001e015c042820702c6098410d825f05e6022435685c88673162c3d24329879210641cb42c9853a1c1a103c21b001e002408e82f302860f0422d8014832b148c20a40898436003c029825f00ed014e02b828d0436003c004811d05e6081c18c8053046e08cc0e984b5033e068c27b8339002a116c1cc8195072a0194031808900f60b24118831d00ed0b26146856f0b320e5c1f58329083223dc1554195909a0c7c11882c90286057c0ca42318af221d411843398b36141c2bc823189b60f2445f40578436003c004811d05e60a3402d8057002a213418f84a30782166c0b183210652094412a82310a250c6610d800f00120474179828d038a2354388805b002a128c1e082510671081e10d800f001204741798319038a2354388805b009e005410383c10673058c03943198436003c004811d05e60ce435686bd061e0c64039805703a6172219cc00900a6086c007841700ee0bcc19c884d00ae022411b83950775105e10d800f0012047417985c50b7a074c02d801509460f042cd852102c6144c12a832883a708dc29481d2882b14ac00a43e3848e097c194413b87ca04ec1f443978436003c004811d05e60a341f1839703921274128841506a6005429183c10472058c4064415893a07241f284bf08b6148c00a439787c6086c0078009023a0bcc4e1839707ca116c09d83c100290e5e10d82f3051a003c004835b07320e5c1cd88a5046e068c0428143059215e21f1c21b001e002408e82f30c720b7c16586f508b6016c08b80b907ca0e644528237038a214448143e18fee13943df4371884222fa021c04306e10a061be882a823b0bcc08e859d0502219a1efc311059508ee22383dc80b3016411d42458b6209142d6406180c21a1a1dcc2eb0a3606fc1dc43c18b361a6a1dcc59111a2192c2d343b185f20b0a1d2c59d023a0b3a0c5c50d0bf901560c58055028d0af61d284e912f207b40d184d705120af437e82ab01ae22fa15ec2bd0e650e9627489150aa625e42a081ed051220040b28837009a0ae437e43a388a20efc204886c8727059415381ab049a0c9a1c5c28d09420714469435f87ce271c4e140df8792204c4a281671386001c06f435586aa0d7a066c00d01990da600786dc82a313b40a84367888e162c2d2869d103a06f4203864f077e15f423486a30c8e0f5c35386690c0a1e94122887302ae0e9c0198485090601f41c585e30c820ee21b0c52f06fa14d21afc0270da506ce2c081b286b30e943d4435189be19ca198c3a50f350c061b4836685ff0cfc48d42f78fa2244a16fc28d0d9d0b564df8844852b0b7c46042638826252a129c58f078108f626f8808842f15fc11e421385ca249a0adc06302b507de4cb897a83e3165c2a1403f807e0d820eac1a503e1073624883bf06ba10241a784cb12a60f6a0d9c40906ba0efc24884df069e)) (q (ReplayFast.packedGroup 6 0x1c8a1c0c8c70af615fc3b0437d918a15fc2be875a86871c242bf86ec82a305441a14369809625b408380850052080a0a8c15106d20df41bfc42712ca035c2c4803f113a10042bb848b111a07fc084437d884e259413a436982a200c4190835309da1da20a8c03106d20544210837781ae089c13bc589035313b401f415180620da419084ed03d2054413b83770b9215042a984d105fa06a21bbc03112ca0c821b4c27509da07a41a9896506e2095626b84d90aea0aac15380cf04aa13421a1c343132e0d0c1afc5c303a50d4606b835110610d4e384857d0dfd0d0e0188343117617242748903113615f44c782b70e690d461e4841b1276133c173888c86870c8413a832988420c9606b803f044d09d613a857b0afa1fa2190c7090af61c1218fc37101e103be4ab842501dd0c6616e8774862f0b643b54237846e00f407342fd8aea07a426b89b705cd0bbe0f3807285cf0a2c1a142df86ae0d4c1c48013002a0d0216ac28710c500c601889b884eb09d43fe42bd83ae0be415642758b021fb2135c7fb04c316043f5425f8ec616143f541178ec6160c3fd40df8792037c1ff401d803a045a008c01d0021015e00e805684b700741af4251803a210a09cc01d027108e600e8442846f007435040eb803a03aa115c01d1361089e00e88c880f7007403d4223803a220a110c01d04e9002e00e800a8027007400940cd803a033210dc01d10a1083e00e8368802b007400a41f1803a0bba0f7c01d062d021600e808483cb007419241b7803a21720d5c01d05a9060e00e8182833f0074190411d803a2132039c01d00e5046e172879281db0b941758742817f0bb4172870e80730d241f640318afe00c408e857d0eb610643ac80a7083a1d74202855d0ab6067a018c11d080a0aec2be857b00621cec3f48419083a1f7c3f880a7003a15ec2ae855b088e21b417282ed05ba1e4c38d86c3050e26fc3504031823a0aec2be80e50062107405f873509da07a42e1811a806306dc0d581e909da04742d580e503ca054415c8039006207a413b85c900421a542a584d703520fe414482ad01da0e120f2c3d3023a039421441b7835607a4276811d036e10640a882770fc2154c10289b7057a1a5a0dbc57d0572263a0d5c01d023a101415d857d0aba156c39a873708321ccc053844710da0b5c17282ed05ba0bac393870b0e4a1c8414380e7061e26fc0f7807b0c79067e223886d05ca1d4c2e28762823b0aec2bd811d0e76067c2c4411d857603944b2873d0b8a240a077c49909ce255c418811d01de00f426b41a992860aaa0d0c2870555067e27a87fa832b13b44134143830e1b5a099c42112cd04c61ae83f0823f04cc0988484815b061c19e401d8fa600740d4407181860fda00ec7d306fe0e041bb801d09ea19aa00ec0710f9600743e9837f07020ea41bb83af0ab216f43eb866b055e09ac3ab8745015a146c0df840b0f9e1a8c338811e80e31f4c1bf838106ee17143c4866b0fa60ebc1d4801d09de17143c4855904d61d1417385bd0fae170c3e480010b12109403840ad83d2050a02cc1cb00b1013e23487a512b6121200ec01d009e1f4a038c4210f8a0d9c3e3406f888e212411e406785ca21e2027c1f306fe0e041bb81aa803b01c428a87d30e62013c29387cb09ea16f42e287d70f12007416b819510f21a8c338869d0cee075c157875703d21f3c03780670f8d01be2bd88690f65019e41880670f89007613584f50b8a1e242de87d70b861f241d583ad05ca21e434e86a3103a19c40ca82af0eae07a40f187cf033e08cc106801d0c4e02b43e3836711f61f1403786c2833f06b408fc11f0f65065613584f50b7a1f5c2e2878905ca21e434e881d0b861f240f283ab075a08144db81c50c4e02b40d04067847a1eca027c731032a1f4c2e2878907020ddc29985bd0fae1d1417384f50aae170c3e4819f041a013c157875703c6189c0258000809f079400385bd0fae0eac03383ad015a259c3e383670f8a1094027419f8a2a21e434e881d0c9e0eac1d6819f039e0abc31387570f6607a4056828b0f9e259c3e3857b080a11a419c835d05f2242c1fb41958e8a14543e9838106ee14cc2e2878905ce06540e381cf0c4e170c2de87c90fae21e434e881d055e1d5c13b81a185161f1c15382f9067106561c083770a6613c42ab8204828713ac47040718fa60e041bb81430a660e04038821f10fe06842e2820f09de1d143c482e70a2a155c2de87d7032a1aa430881b7040a1cc20dbc25b036e089a0f2c2af0ead06561758878828706543e981e50b8a08a429387cb0456050c28a878903e20b94037c3ab00de019c1d685c30b7a24943e487d70f8e21e434e86a3103a19c419c82f905fa1d5c14384e10e62162410682a9084a0384003804e83e31e2429387cb0a2a1f142e187c905ca0d443d941e58aaa1f4a0cac7d30f9e13a41bf838106ee06540d5c66b035317143c4419591c207a43ab85c5055e1e220a1c20f00e20e043b88223044206a40d081a5045206540a187ce832b149c16e827d0f96164428a81950e620ac427087570cda187c1d882a6832b13d4102414389d2238208ec831117d045e0b280e900e502fe20e88be8023004402bc2f3001e086c02b80bf022e1af408e82610a5208da08ec2f300ae086c08b86bd032a1ab405f837d0a8e047418c873c823b) (ReplayFast.packedGroup 6 0xa2c15482f9001a1c540ba80330206022e0d5808500ea022a019c42105160aa417c82ab03ce00340038425008201340fc81ff00e60c6c0b186c3012e165413e8573077a1e0c019408b884a101405f808b041a13d408687e108d212d438e410d88421faa045c425084210140d6808b08d20eaa045c405094a1b543d087b70e2a08fc25a80ab0892022c1ee83d9069615a42b182990d5612da045c6430c9a191c40e861b0bba199c14c8137091215941c784b6808b0a2c15482f90556079c045800d000e1094210840505360394267810d00e6040c0a4831b022a01040fc81ff0d86025c2ca8573077a1e0c02287a70f9a1f7c3de87e904fa0b6423f846911f6032435b86af086e17d431185e70f5a140c16140458d86108413e8595080a00cc23488fb0d5e1ad42f3865709220fc41ae87ba8067101425287b70fce124426f834f0bce09bc31886af0c860dcc0d885b0803305e44278425084210d4202819b0066012c00c87df0fd2105438d40338d161a5c20a867e8033066c0bc884f084a1084202829b020610fc36182fb03260aa42ba8279089a1b0c16c859502d61094210840501ca006421d845d062e1244022846911f61abc35a85e70cae19a419f83bf0066241c3da805f0e2501162028421084a0c5c24886c305b2165425286d50f421edc168871508ca11b40558449054a22640da86430c9a187c137862b0bba0f0c022813688bb13cc25d820d0aae17220c9c15f03260c9a21fc1790206066c42784250842101414389bf05520be404282e5087e113634586970cfe111623484b4887f1094210843b041a13d43f583670fc110ee2128405035a073c152846902d60eae1b388810e250c5e22e87dc854b108425287b70e2a1f9c26f834f1132124447e423f85c61c520cdc179109e10942108435080a0a94361859505f608fc18b86db0f4e1f343ef87e90d0209f41df847f08d223ec00c83ab0d6e1abc222843b0c46179c16282c30a06066c0478802862f05e415286c3109e10942108405062e012c34586970cc223ec1ae86b50cae123218bc179099e040c07e817d05de161c123423f862e1d04002804b047e09740e581e704050a962678287054a239418d89bf00e50cd605b8334821b133c08641df8b9a182c0ef42bd903a0af219ac0b10d250b4616887750966198a168c7d9103e1c5215ec64f0cee0fc42b185670b620af4265423f809602dc2678103021b05f4039405f85c605d4234835d0b2a0bec47d827d014a1adc35a86b3089a10fc31586230cae19a431a8335058a0fdc1f8805f021a023c2b380c90be217cc32d82d10a7208fc26644cf809a061408144b3903a12ca1ddc17d077513160d6820885df273417782ac848f0a1c14f8327048e082a25cc3bd0ac6243c20144b78b5e264429c8330896b11240ba80a50ac60ca2259c59512090eae3bd86810096165417d810302d602920bcc435080a03940bc87870d8e1e5c3c78793084210943c687850f1611a41df835d07e2193c40b86630d62162c1b3844705da12820bcc179075512661b38447093107d61a781f482f305e44544443850e068444a82a882f3110c15b84250e6505be2c584690bd220944b486a702de05e4334882d09630ecc24144ab85ca227a221c3d3056e0b9421084428237046c1b344a5884a1f62251c287059a0a9c12581d4894309142428483029e127e03e817a893323341978484806700cc01b83f6892b003408c88e700e50ba60ba82e910dd124e22480ab11c5017e0b9805e891b11a44a0448b869e19bc32281bb095a12043cf8493092a216a240c34f0cde1914342889288ff11a443b881910e511ee23488fb0d5e1ad4403865710e61d1c20587dc886b095421a424989ae136424f824884ab07a41b884ed04a910d621084348747162c1d1445d8fce1c6420ac4690829110e39a83670e6510d645d843508831cdc15b878e886b10941b88405086a1e343c5878508d20efc1b3844704260a1c3ca84e9086e0ce44e982f90a6e0aa426980c3093221cc3c88651069e257221bc3bf0d5e1ad432286570d8903c627380f0886b1094214c2b70e6a068c39940fd81fa0f0220ec0b1016e1a2a20bc0b1016e1a5a20ac3bf06510fe614380cf10d50f060c281aa8753244427f43818232025a194c0ab0edd0c860f482ac84d70d5c43e41d183d208e20a8c1e90472082a08bc35703a212fa077c18f030201ca03bc7ff0afa1faa018c0770062171c2e080ef064209d4194838081df00c403b85c10b8a0cac077811702a21ffa077c07701de00c42e285c70656156c135897d0e0e1fcc36f87d10f561fdc2bf876312ca0d4418f883312f21efc36182dd00050df6158873e86a7042c1f4802313850c7e06b885e84d70cac4be81518afa263a077c0310b8217142e3895701de045e210870681df255c273837d06a603bc18f407784d6054403b85bd022d01de0a8826b07520f04276889b00ed0f8e082810b01aa013403943c18b7a097a1ddc18500e50ebe2de85bf0fe509ae0a883a904d627242108277075909ae1d785bd04d507964df81e5036d0ec60f18858875f27240f484ed0b7a25941b88544875b10842dc419380ca064a1d5c2b70e6d0ea60a8899902a216f40e94397872e101c20887b6872f1f6420687b4872b02dc1a1c047021505460a8838106fa00c41a1842112ca)))) (q (q (ReplayFast.packedGroup 6 0x1ae1458016807b011c00c803d00ae0ddc1cb403d808e015c0238019007a0ddc4618589021a1faa01ec04700320c9401e804b009a01bc1cb806a80df0134025803b12ce209c05c8097138607fc10080cf0ae615dc1a2801d072501ae00c8047064a00ec03580c3019e034c03980e90d860bec05f80e90d860bec2ca81e712ce13d4132820500de11fc23d81c50d2d01be3f487e70fb21edc34581c500de146c3a4406b909e01ac08281ab0516162427a801680d702c4057403d8032011c192803d00ae0e5a01ec047007a015e41384f50b9100f600c804700760c9402b80d30186259c0648073030a042c045803d03461f7a01ec4690132046c01e81e30cba011432c881700d20be43a6861b0d621fdc17081bf00d503260f380e90d860bec03480bf8fd611a447d847f0d6a1f7c32b803c80d313d4034403d90e600f2045c0d3083a197404584f50fd5015e02b8107109e02dc057c41d02361a0204bc0b9020e0414267804b035615dc35283e880d7157c14c40698442082a01ec3f706ba1ed201dc03b007a01a403589cd03420c9a02bc0cf0162041a023c4410032025c3c387810d8e1c9c2c58057104e172426e84e909de1e4c3c8803f0f0a06ec248841b0f1a11a4206856106ba14e429d80f9008e1d9c10980af0e1e0a5434e80718c9e01c415e40af84fa0f4c2c580e5025602e405f86b70d5e186c33788070bce23440928391078e17bc05740bf881a11a447f80bf087210f422583ed07ce20b41a483bd076e232a05fc58b116e1a7c2504047904e13a43c984dd0f0a00fc20d878d0ac214ec20684690d921b1c3c3829b057e011c38780bf101e220434e817302da207418688cc808f209c27780b907f2032402340f98e8603b41ea4047833e04e40c280470215015e04b872700321e2c02b89570f221e140dd84470b161b2436387810f0e039427284110006120410980bf01da0bb433286af050e0044250846108d21e3406b808107fa02dc058834480af025c3c584470b161b1c3c3801901ca0c943c6846906ce101c10980bf01da0bb402b8443018621cc32788170cc61ac425040978032025c41384dd0b9213a4277803f08360adc39787290d7e0b9439a873b0e721cb42c58469092210342b0835d095614e429d816f0e1610e421e844b01720f9c31d83bd07e2194433785e7024a09fa064c56f0b36096a023c287033e011c1a340978032025c4a785c8812f00641928428811f035c113408181ae041c0828081035500ce2bb82e71139006621a817900321fd43fe84210fda1e5c3e0835d084a1f8c202829b01ca023c38f803301f202dc058884f0cf500ce3e0835d084a1f8c2028033018603fc46c86510caa19bc31a80fd012e1fe424884df069e21a425681d70989025e06980cf0dca0ec433d81cf041a08843ff408f877e05d417180ab08920ca41ec846308d6190c32686470c9e177435188d9026a023c06485f10bf622dc0894033909e1f041ae84250fc61b9420284cf00660104025867b05160aac0eb81e703f207fc0398115012e15cc3c187f909be0d3c434893f06dd00ce01980fd89ea1ffa022c1c5040609741348072803305e400c84350fe21e3c07e884f08421f9421287db0f72011404c83350e2e0b8c1d14045884a00643ed8179086a1fc43c780fd08421f943dc80450e2e0b8c05583a281fb10843f287b906ba10943ed86d9080a030c06780d301fe236432a863500be03f411087f281fb2184105820d0d26075c0e788690fdd011621280190fb610843f283bf0f721b6421a87f102f2133c09b8007051603f415582a90206075c0f381ff03f201cc18d81150eee025c2ca827d0ae61e0c3f78491008a21a209bc179109e0064349804b0066017e27a87f2808b18d42b54019884a10840bc8435080a006407c884f00be1e4c3c687850f1611a408d835d008a1c3a02fc4250842101402f87df0fd20efc23483290e3602dc058868080bf1094202805f08d2046c05f836709561c4a08dc4690132105c05b80b10cc20d74223893280bf02642108405094a1b543d087b7083a02fc38a844902ea162c25585e910da1a7435186a70ace19dc40e86470cd226441ee848906b20d941b18918803310942108179086a101400c80c30076033c06980ff00be1e4c3c687850f2a1e2c234835d09ea088443988610416083432a868f03ae073c31a81210f21043627a87e108d20efc194871c80bf1094210843500be1f7c08d87e880bf006407f80d3019e00ec061842502f2101402f8469021a1ed41ae87e107ee13d4110865510c2082c10686350d2e075c0e788690fb9043623480c3080a21cc32788170cc61ac4234849880bf03fc06980cf00761084252858701161974345805f054208240e5810c80bf06dc4da810d00be0832086c7490f6e06b40e787e70922137c1a784ad0ce21a8c205408b80760a8c105805f84421faa00cc425084205e421a8405109e00643c9878d0f0a1e543c5846906ba13d424688170d620114387803300961a3c14582a905f22332022c0ab126900ce08184cf078205f412382ee803310942108179086a101400c828b05520be402280330fbe1fa4222871a8067011414582a905f20aac0068425080a02fc019805f020605ac045405f83ce0a6c072804d00e60d9c18d87b50f861b443ce871300be1b0a019c421008a) (q (ReplayFast.packedGroup 6 0x8ba0e1c32b12ee10942e08195132a17144cb81f70386263c0998831079206a441183fb01aa007a0e1c32b084a26742bd83390d5e1ad440386570f7e10341ae8183018600564b1871d00270bb4407400b87120054005801306820d141f24059844a20e402c41c182e2064a048c59b012106ee0fb8367133904960118124836b163428b85a08313191440388b2830711a41fb4155860e0b140aa85b0815f146c057416d823a062a01ec2f300f608641ef4019803a22aa000c99b0f2a00c42d5803d0e4e00042e18018807b16ac01888dd12be170c01e415d860a0b0c12085ae828b106449e41138b36044a022c1e3008904960a2810681c30574070410f865e05ea030c3a700c214f207cc28b0bd903a61ce85308093115c486402f8092072c01740cd814617da05fc31d054d0296288824f0a91025e05289310221017e143805f055102462ce82de80bf25c402f401f803e11da037c4190792024200ec2b90039019e0168340803b16ac19581c1039a00744b381d480772074122401d8382007401885ab065600642e187f6803b070403781d5003a01bc0e08195006216ac19580190b861fea00ec0310b560cac00c85c3039a058c01885ab065600642e181f305ca1b7c3d587d10b1611f41e9829b06fe162401d87bf0fd6137405f801d0d86033403385e912b2146421c80e90e3a114c0c480b9012e10ac1f6812901f204fa074c2e50b1603342f4843900ce14644ac885504fa1244018839f0c761834074866d024a05b40da81c305fe043c42385ea82db19b430988d1095a026401c40e98c3e19dc40e82c302da26444d240cd84fa1244018869d0d46187c33b881d04de19c4161816d13220f1c092819903bd007601885ab0656006417280bf007603a40c180cd003a21543a6820f002e012c05d810a803b0d74248858b0d3a1a8c33b881d0ce205b42648991119a075c29c847108de007403a82f7069a06ea05fc2f905f619743be8287055202fc06782058176005a0ffc0bb068507560e080310b560cac1af801880df0704018806f065616ac00c85c30fc107362138031003107060e082b70dd2162427a870683830adc374803100de1bf421185ab065600042e440378096270a01ac037006a132a0ddc519095106c612a8964803b0a1c00e41a3880e124a0bcc40702f10436272810c82370e9c08d41a1881a10da0cfc43d12d104de2c081368337157425c419385da220209cc58102710616179849482fb00141b4401d937e00720bcc57d09190116007804482df10841a840fd8b0203f2088c581022105b62c0886881f30e6c07c40a5881220fa02fc287054e128c165859b00be21fa037c2b900de02942e18163855e1d8a0acc04d021501be0b6806f014a0564213896482b302940ac85c30f7d05660b6806f014a0dfc05285c30ff60294037816d02b2170c21387f70b160d3c3f5840903660a5c0b1416d86be02920b1c2910d190566213896682230efc204813081fb137c0e640ed8496222a064c3870b3623b2037c32b00dd02fe4e681b7009a064408540a58b560cac05240af869e02fc2d040a5803202943788903000225d2052c2b9003201be38380011205016e27681e90409015e2c984650b61011e2b7859d0b3603f200cc019008e1d941578796808f0064023875d055e1e3a023c04700ae0322023c0470f1600641578758808f016c02384110f09011e064805b00321d4c13d84470b160394023878d06ce0bb43c683bf08d21b1c3c38785117e10dc0de84a10a6e0292023c0c900b600643a980af12ce1e4402382ed101e1a8c32388990f09011e02d878500b61c3c06480190ea602bc4b3879104f6111c2c587810f0e0d3c076806f008e1d9c1098303116e236c129869d0d461abc30f86470ce216bc47f8871058a04541eb88930a0204442b382970bfe12bc28c85d2808f011c008868e80df012c0e5806f0f2903b63a180ed037e146c42a80bf82da1a8a057c27b088e162c363878701ca101421083710f1a1e1423483bf06ce02bc21b89d3048a0bb41858537017e0296331864f04de123424784c70f2613b4269405b8032058c157801900b610443aa405b8032056402d80190192111c2f486a30c8e259c3af8755069e0f5c1de816f08c202920b7c27707f505b6338864712720f5a0b1c421055e05660d1875a82731ad435986570c6a04de20684e306ba245a089c2cd02260b4a08dc47306ea1a241da85d6822b027c3cc411382c6049a086c411091502962c580a5065a268a052c58b119a029435783331239011e058804681fb0b7c1f540f9804e0d6a064c0190e4502fe242849f0905011e14780d1008d02be2348447086e0ce2023c3d10701006600c8057008d02364e1802d07d1017e10c81d4803300f400c87e3008e25943fe89670ff21ebc371829b011a01043e0803f00be023c3f6408d807a1f0401e87e30032011c4b283770fda1ff44b387f9036606b40df874f00de1ffa045c1b30ff1011e45d803d808e006414d896712ca00f43c987810d8e1e44046878b0116010401f8785011e017c3c6408d904e13d43ca408b92ca0ddc3c6878b12ce1e443c987950f0a06cc0d681bf00de1d0a02fc35d09be03941df8409069e06cc1b781b5038218bc318864f0c8a23641f883db02b20234103403d8032011c4b2803d00be1622037c4f510ad) (ReplayFast.packedGroup 6 0x158429c853b03e610341ae84690b161e5413087d10dbe1eac16b809b087a112c32d80bd0306195440b86070d62010c2d8890905ee0be43b183070efa017e03d80e500bd02f63d587d10cb61f8420680bd090e0edc17b80c502ae012205ec0c30fa21b7c0b5814b0bca05dc383842512c1026e3f584e30ac214e429d840d06ba11a41308483090a070c1d9809b0306233c0a582f681371fac206846909060ecc0e1848509c6158429c853b04c21f4436f8651102e1ac42d881dd021e0bdc15a83c5085a0b0418640938fd6138c2b085390a7610341ae84690b1609843e886df0f560efc0bc8367088e0684499870d0ca2193c0fa85b1076e0ecc40386630b4212140ee810f0bca0ad4316809b061a147414281af0422076424b819c80ef113c206846905da064c03b880f033e05340b986a705ee19a4258409188c211a449287ea80f7217c073830f050e1c1c21280cf012201ec0f181b703fe005a048c33b030e03b4077407b8e0e25f442f80d3019e109441383d30092039c18782870b8e1fcc03d81eb0496005c05d810b004618243008815125101ee0f8874d05d60c7c3f584690b16217c06980cf00620afc14d832b0fa21b7c039807503fe005c0f681a7034a01ec04c80b90e3a113c407803b0d3a1aa4186881d0bba053c0a9813480f7217c0698073019e0c3c143810b010602b4109888901221822023c2dd008e1df202ac8b503ed009620981f6800b095c3be8795004a0012023c2ed05d61c74008874c805f11a40e04005805e00b4002830f01ce171c12c82a9008e0f3407c8093135e036423c83990d9a2432023c02d0552005c32e81ed034a1cf412a888b057615bc2ce8707121a02e43604005805a00bc1e98763053a0ac438380490e7a10940ca82f904b2204400b80050a620d841cc849d038e22ba002c01104ce0012017c50d0a1608241e9802d03160be403d402d851a0a3c00b4025804a142c017802d0f2a0b2c17c820901d100b63ca802f004a142c1048763008e0d5c016802706c208cc133838a808f145428582090ec603243ff858b09f2001c0238055087211643f985a10d3a1a9c327881d0cd202f42bb813b0ffe15fc2c5840503ba1b7c3d58419084a1fac3df8707018e02242348183037a0c241f9848306ba0f1408d40bd8a12142c0c582f9067224bc3f540558b9601540b64047870e044c2bb85cb07d2108c1404025805e1e540a282cb01c2009401480bd06f6048c0238530817b00bc3ca81450596038405e8007024e058442f822c81c30b2c07081470aee172c36084331219051e166856f04b5051617c830f01d30f4c03dc29d009300543834047843608ca017c50d0f2a011c017807b073a012203dc0bd0ffe011c3b1857f0a1a038428a80550b960fb408e83a5080a24341d0814700f6061c0c682190e0e1fcc3a683eb077a0f2417587eb10f2031c2ef40478a1a0384143830f04b2011a070c357073214b2023c00701c20fb4212804681c3001c05d8047861e1434073885f10fe05140708229067900be38e850d0012001c3ca8763005e0d5c0ad80e90a62087c1bd806d049a049c023822d81921d8a023c0470b960b3a0adc3570ec61ffc2c5850d0a2a08a4295890d07960bb443c869d0d4e207433480c907d60fa421c8455080a10643f9804f0fd500be28683610a5a0864114822d06aa0e74158873d0192172c01740c981760acc383402f8d8200bc2b7811d00e6056c19e4005800a03220b6c00502d900f6002803c852b00141dd4067800a019a034c00500d1074600281d081df00140774291800a0f8a0a8c00502a1094600282508473001411c40eb800a03aa03dc00500f50876002821c8437001410d427f800a0e0a13bc005070909d6002834484cb00141bc41f1800a07c20f7c00503dd02160028084836f00140db411d800a0472039c00500e5096e360890d0a5a10c44104259873a10c448642578b5626720eec46d029e1212064c4c30191029626180a480bf130c02f41b18362077202dc05b03b9092612481dc84ab130c25140f181e207720e8c1d103b9094e17e81dc849f130c13a4247864207720a8c15103b905be0b781dc832b06540ee424192ca077211fc4d103b9089e2db81dc812b02540ee422584b20772111c90103b908864ab81dc843b088c0ee41ed83da07720f4c1e903b9084e26184f6841f13b40ee420b89b207720eac4d703b900fe261803e801f13a40ee400d88d20752002c20b001e001400689868417003c002800d003a19ec2de86e084130c3c14382cc840f11a4327881d07e6228419c41e1888e214a064c28d067a03bc0c081e1043a03242a3825683bb1fec0ee8992815b0bc418780ac83bf09f416341dd803a16f43fe41d58b2a20ba0e5c0cf0516133c0f241c3881a0edc241403b8b1617a401d869c81bb073c06e413987a203441ff40158386171400a412592da25ba047c9c307d2001c0924015802a1f8203bc33905da1abc403880e802b109439e808f12ae00540b7822e802b0cac0fb87bf0b821ffc212898f00ee11a419c840d0d5e1ad44038657002a030c1f983bd02721c7405c818706a504e600987fe811f0cac0fb89970f7e17043ff84250e7a1fec2bd808f131e11a419c840d06ba04e435786b503ae077440386570ec6060c07380c30efa258c14a871c811f00fc212873d011e))) (q (q (ReplayFast.packedGroup 6 0x1b0a027c0a1009d00be207802e809f05c4079880e8067079c105825300a500a60278421009e035c42780290066227409c82748067013c019888d007e07a2014c04f0066019c040810100aa0214014820d00b206a4478405980aa019c027815f00b201a444e83cf075a0382034c05500ce021402780330102040401481a9041900ce02a804f01ae0a7c0be803280cf015402780d7021225b40268033111a079c03481e880b3015402780d701b20164019888d03ce07a4033806980e605a401f88f080cf0134033810880b3013c06c805501ae25b40be8067053e06aa02ac04f0842035c44882470aee00fc44e404f809e16f43f5404f80161e3400e87ec805b02942dd85710b2e223a015c04b136500562c5899e8017002c2e287be8017002c06b884b00f603bc016400b80b2033c01585c50016073c0e380168017016400585c5029617041278425080a030c01581ad002a1fdc3f0835d11b2273c1494015801601640698251018e00ac0d6814b094a1f9c1a7849109be12b433a86710bb61a8c44c8715015a1b0c18c81e080170164069802b035a052c00a800b009e03bc07a81e712ce01a404687eb0fee06cc3f04015805608042c4400b818a1714015810b0052026402c80d304a2033c0d6814b12ce170405d81fb01ce002c05c8055038a00543f6808b0fc5005604b84690fd5002e015802900b2033c06083d30016197417c8014801709dc13f826501d2002a05dc861104e01540604097829e1fac04b87e080b3212c077807b0212101403d842500b2031a03dc02b03f201340f782ac80b3212c07781030b8a00ac01485c1109e015403d81d700b21f8203dc2ab0516030202cc099109e052c02c87ed01fa04dc3fc4059829600ac01480550e3a112412780990fd60d74234893280ab02c400b402d88420422015c32b133a03140a5807b0176078c0f3802d005603bc02c898d0b02026419585c5026225e420383bf00aa081c321405981ae016409d402d81de01dc0168104817708e4101804d03de00ac0db407b80f607bc19b804d017501ee03d80d301fe094405dc587041901ee01582a880d710bc06f402b82a200ac101820d00f60a842c3810880571704128818102a2034c081809902fe08e40fe82730aea052c03580bb016e00ac25e87ff0af609cc143827902960cac3be88390fc21c743fb859505b606fc24882990c26186413785db077e1fac06c88970f7d01ae139828900d505462e2828b0512012c00b414b83a2016c0e8814b009a0804129821c829f1de43a588d70d31052e1078150828f0f3413a414587d204c6059820480fb01f40988484823f111c3218663116a01f4242811f026101f6242807d090504ee0f788df01d504de4b3897d039901be031806e817b02f44014135817a0c32098c0bd02f5000e05e8002824f02f44164123817a196a08dc0bd0bad044e05e85d4821f16540aa410d817a043207dc581026103c62be818281db11f42e440e988fa117a070c47d08ed037e23e847480cf064403340d9883e019a064c5c300cd031e2138066817b02f43c3801d0faa16f43e840c58b8e019a05ec5c50fa102d61d9844b0911026e134825d00e501ee07781e701f6212a03cc0cf05a901de0c7815880e308841b880f080df034c092406783ee0ebc00e87f480bf019c4e84059809a0422027c57701de063c18a81b6807300fc20d402d81a601ca00fc8310352007c20d89c9106206a420c89670ffe01bc00e8996803f10641e4883100b2259c0d480df124a035401687ff003a265c00f402d8b56058c4ce400587a6030c0028059084a1c1c3df88bf0b0e030c02c87eb018e1d8c42f877d10960cac00681e9044e094c15540058fc2030c02c824104c21fac195858909ba1efc4ce81f706ba103423480390e3a00140168071009d016620c88310352208a027c707018e1d8a01cc4690af6162c3df835d0072207412285ad0a7201da01cc69d0025001634e86630f7e0d744ce81f708d20fbc2bd858b0f2a00e409881110306233c1de85690fc2030c00285e90b46112c06486b30c6a013c39e84e3026e15840ed80c4809f030c3f0812b005a1c1c06380bd0ec608dc3be402d884a258a002c12b05ae01ec39e82eb0e9a0b74023877d000a01640168017016a0e0201cc12b0cc6190c3df835d07de26740fb84690af6162c3ca88170d6216c42d6805f05f214e403c82d700f61cf4175874d1072050c027870704c600e43f04079933a162c2bd81f708d2205c35885ad0a721e541f786630b62017c34e87bf06ba06ec3f085a5007311a42c588170d620914331862f087210f4225809b05ee1c1c03c83b7084a02e401c836c801b0d740fb840f133a11a42bd858b0f2a070416e827d0376067c00686630d3a22dc2d1844b017a060c32c88170c461ac40aa815d0b5a14e404d40bd8e3a0d74234857b0fa21eac06180c70ec6032435b86b30c4618d41d482f9060a0ab405e81d70a7213f426640c988d215ec12285ad018b14e405e400d85ba06ec3f0899d03ee11a420781c10e3a0d742bd858b0c9e20740c185b1001a030c17c8763055a01c404981e309ba137c15487f7051608ac00b409b88d2193c331843d08960bdc0bb8487076e1efa049c2bb0e79017e17c857b0b160c2c18381dd0ec61df4223823705e2017c3f0407b81261f8438e87eb09c6) (ReplayFast.packedGroup 6 0x1243fb82210046003c02083570f7e138c206835d004a158407888cf0a7614e40618157007a017a020c22100161efc00586df0f56009c2be84690b16138c206835d0ac214ec29c802501f603c446783bd02ae09ac1f4803d8166011c0c9807302e60ecc093402589c6158429c853b06ba10342be84690b16194432a864f102e201c30386630d62010c242848303ba0ecc09383c5085a04bc4074023844211a4019800b0172061c4b1810b01860104011845b08ae243424d803d004a0fa417583bd0bd21efc34e840d012d00f601383490f7e138c206835d0ca603c2011c0b900460fb2019c4390066008c227800e804702e40c3896302160f9c420802300a2018c041807f00ce04fc0568128806f00744c7403580160012019c439089e0fb405c800e805f002c013402d80161ffa00ac015067900a6403866f11f2146c4a8401987fe10041e7806901c1003e38e800b805e16f400c85bd001613bc016400b806626742de800b09ea0cac014400b801616f42e28001003a0df2005c0c90b7a002c007802d8b8a00a60e68588801700b42de85c50002021400e87af0eca1cfc27a8029104e1f8c00587c080670074017c5c5000100b62e2802b856e0002013c0050e79002e2c0800a804b029402a4021830a0152008c01100a9007e10d8054803707c402a401584da0152006c2f500a90026002873d000f01843df4005800a1e5404589bb0e0e00343f08827075e13cc3fb8007026202e438e844f02c602640f1884f0512059405f80f70d8601141dc8054800f00143ca808b13761c1c00687e1003e209c27982e5032a1fdc24884dd075e109400a89c51386023c1f4803707ce023428a88d7000e24ec013814100d6015404d823500120a8c0164015800a1e5404589bb0e0e00343f0801f104e13cc0ca87f70fd61efc1d7840d06ba137413084250f5615dc1de82af0ec60c8c0f28075009a042c083816b052a030c38e83f5089e028432886550c9e201c31a8663036a02d401a400d801a001404589bb0e0e06c43b18005055e1e52006c00501161e544dd8707007e00341d68162801b0984002808b075e1fac20387bf06ba1eac0058015077e111c1ec809907ae006c1a4834b001a1a7432783f501861e543fb84f313761c1c0d1871d099e008425e857503ca058a010c0050f2a022c4dd8707038e073c157801703961d8a006c7f709e6001404583af088e1e544dd87070f561b7c006858f0b1a164436182e5022a16a405e8515032e13040e7801700f2058a00ac00501160ebc3f582610f7e0d7420383bf0c86191c32786a307ea030c002879501160ebc223800d0b221b0c16a8162801b0b942d2400b86ba101c1df8447069e137c1eb86430c92191c32786770c0e201435181110b6a0dac11e81b5071a00d2002c32b000a002c01580930e39002e0728005004a1c740628005014e0394209800b0d860a744e487ff0f7e111c16e89ad03c226a43f586a3035a191c11d889306921fdc27988af004215d424e80eb04e2037400a8016801708dc14e400580160a744be8977003e1fac06284690016097c00287070056065438e804f0d3a1efc327835d081a0fda005c00d0d8625dc00f87eb001608dc383871d13921ffc01780c4801b25dc195803d0ec6002c38389c9003e22fc3df87eb001a083c0f48249044600cc0ea8095047d00f6195899d06060acc024402b8e0e002c3b1802b05e21b0c01e80490b82189201ec02b05e21b0c383800b0ec604ac4be8057018900ae06285c10ffe162c025803d0e0e002c3b1827b030e04ac22380570d8600ac17583670b4a1fac35484210266186c3fb89cb013201b403b8251023a0cf2015c32b00aa20e40088143002e047405b802b0b0e01da02bc4470b1609ec38380310f561b7c18182dd03c20d9c34e86a30fd6187430f881d0c8e04cc162807b021e015c3fb80cb042e066402d88930f7d016e04f85ce80971c1c005818712ee012405c842505f201dc082810b003e1b5c395804b00b900f62e087ff018a00f417583670fd6016c3838015053a0cdc07c403d818a0cac2e087ff107200f41b387eb002a1c1c02dc187016210840688104802b111c2f486a30c8e1a7440e83670fd6029c209891f002a0a740d6805b01f2036c01f82f9033500f6195883900aa0b743618119007a0cf402983130622061405882c8804b1c1c05182b90f2a03144be80130d46191c3df8025112e1fda049c795018a013c3518647004a1fdc44c87be809f004c4be4025815e1e54055812b05da114405d8707019a1fac049802512fa03143df83d90312070414e8171077a19942308225091200fc18084030186013a05dc45105da02ac3ca80c503761fac210813304421cf43df82b1007e10443b183d9077a2272057c32b0116074c15c8707075e068c014816280db01b40c08290808f011c00b40a5814a12fc08b81c9028e0512052c5230a562432050c44f02ea0ba424285630cc6025e32780fa81030efc018808110e5022e3ff801d000102163fc801d0f2102064ae865080f70a0c181887080e72524241406980c606040b3812480c3162c2088447037202ba01ac491006a04842648243066214f4030868308ce048a02fc105027a041a004c00900bd019e1e683c901c5016624e828d0af101563a685bd0b8a1d3c00e874280a70b5c16e833d061e)) (q (ReplayFast.packedGroup 4 0x61c36f87ab004e0be401183950042000c3df402180160082011c02d003a07dc009801700161b7c3d5802708421efc3f5810d0d5e0222010c04705ba02c401086c28013002c00e800903ed006e0f7822e8033091403e4017802e031c210840500260f4c016801d0016039401886df0f7e1fdc3f5809300e20d7423481790c9e205c33186b10b16111c12281dd00f9005e016801d03ee002c076801300160f4c00b80710fed005e01f802d0026005c0058027000a006406b822e802f15ec223800b0b160f4c00e80e5072e1efc01386df0fd6138c1b383bf08d20d742b08941034214ec327866303ba047a009c00b002610943f04013805a004c00e81f6802700b400e8979001603b407280170092002c009876300160ac401340138016009c25383e10f7e1b7c3d580ed006a00cc0168827042605bc04388bf00621fac04880230cca201c0148013116e003c36181870035008e206829b0b16007407281c3090a05ac0a6806f004617a401d869d0d5204d403e811b0226187c40e861b11a21a240de80a9013a04b423985d1042a077a011c05305d6007a00bc00b01da00d401183c90016039401680490fee08841358039007e1d8c4928139060601a400b86c301c2167402c4023801603b401a8033005a162c072803708d215f401387ab0dbe) (ReplayFast.packedGroup 3 0xa0074000802f0006002c118400592fa00ac01740038b8200b4005801d0026005c2538027000a021c0fb8003000e007400587950126003c0c38027001a002400f801b06790026005801d012607dc223858b00621b7c3d5802701ca0524004840508421efc3f5810d08d2199435780188013002c00e8093001e07dc223853f0012030c06a87eb08d2101c040834f0f7d002600e800b0f2a061c082896d0132011c4c385e9002226143544003805a007400587950026024c0078187002e00240068015005a004c00b800900c6019400e81f700161e54049800f0b16)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2190711 : (runProg 6 (evenMask 217) (s2190711,get4 s2190711 0) p2190711).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h28 h56 h58 h62 h64 h90 h100 h122 h123 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2190711 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1012,(R Z2221 u123 123),Z3449⟩,⟨(R u71 Z365 71),(R u57 (R u26 Z1245 26) 57),Z2444,Z3811⟩,⟨Z583,Z1563,(R u37 Z2716 37),Z3953⟩,⟨Z790,(R u101 Z1896 101),(R u57 Z3013 57),Z4065⟩⟩,⟨⟨(R u65 Z64 65),(R Z1073 u69 69),(R u124 Z2259 124),Z3591⟩,⟨(R u26 Z452 26),Z1381,(R u121 Z2529 121),Z3875⟩,⟨Z638,Z1595,Z2783,Z3980⟩,⟨(R u65 Z843 65),(R u101 Z1941 101),(R (R u62 (R Z3179 u58 58) 62) u64 64),Z4087⟩⟩,⟨⟨Z141,(R u7 Z1145 7),(R u62 Z2335 62),Z3689⟩,⟨(R Z491 u90 90),Z1450,(R Z2593 u122 122),Z3900⟩,⟨Z701,(R u101 (R u65 Z1692 65) 101),Z2839,Z4001⟩,⟨(R u26 Z884 26),(R u57 Z2070 57),(R u128 (R u124 Z3297 124) 128),(R Z4113 u100 100)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1212,Z2382,Z3756⟩,⟨Z541,(R u26 Z1511 26),Z2651,(R Z3932 u56 56)⟩,⟨(R u71 Z742 71),(R Z1814 u100 100),(R u57 Z2923 57),Z4045⟩,⟨Z944,Z2154,Z3351,(R Z4136 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1020 u92 92),Z2225,Z3488⟩,⟨Z386,(R u121 Z1276 121),(R Z2461 u64 64),Z3825⟩,⟨(R Z597 u92 92),Z1571,(R u101 Z2732 101),Z3959⟩,⟨Z797,(R u101 (R Z1904 u69 69) 101),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z4069⟩⟩,⟨⟨(R u65 Z69 65),Z1106,(R Z2271 u100 100),Z3615⟩,⟨(R u26 Z457 26),(R (R Z1390 u92 92) u123 123),(R Z2562 u58 58),Z3879⟩,⟨(R Z651 u69 69),Z1604,Z2795,Z3985⟩,⟨(R u65 Z854 65),(R u101 (R u71 Z1988 71) 101),(R (R u62 (R Z3184 u58 58) 62) u64 64),Z4094⟩⟩,⟨⟨Z179,(R u71 Z1165 71),Z2342,Z3712⟩,⟨Z514,Z1489,Z2615,Z3910⟩,⟨Z705,Z1712,Z2855,Z4009⟩,⟨Z897,(R u121 Z2093 121),(R u128 (R Z3314 u126 126) 128),Z4119⟩⟩,⟨⟨(R u71 Z327 71),Z1220,Z2388,Z3762⟩,⟨(R u28 Z552 28),(R u62 Z1516 62),(R u124 Z2678 124),Z3940⟩,⟨(R u71 Z751 71),Z1836,(R u57 Z2928 57),Z4051⟩,⟨Z952,(R Z2167 u122 122),Z3386,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1028,Z2234,Z3534⟩,⟨(R u65 Z415 65),(R u28 (R u26 Z1290 26) 28),(R u57 Z2490 57),Z3839⟩,⟨(R Z621 u5 5),Z1581,(R u101 Z2742 101),Z3967⟩,⟨Z802,(R u37 Z1913 37),(R u62 (R u57 Z3112 57) 62),Z4073⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1121,(R u101 Z2310 101),Z3653⟩,⟨Z467,(R u28 (R u26 Z1396 26) 28),Z2573,Z3883⟩,⟨Z664,(R u28 Z1612 28),(R Z2803 u126 126),Z3989⟩,⟨Z868,Z2011,(R Z3234 u64 64),Z4102⟩⟩,⟨⟨(R Z190 u100 100),(R u71 Z1172 71),(R u62 Z2348 62),Z3718⟩,⟨Z523,Z1497,Z2632,Z3921⟩,⟨(R u7 Z716 7),Z1728,(R u128 Z2887 128),Z4034⟩,⟨Z909,(R u121 Z2106 121),Z3322,(R Z4124 u56 56)⟩⟩,⟨⟨(R u71 Z332 71),Z1225,Z2401,Z3778⟩,⟨(R u28 Z563 28),Z1529,Z2686,Z3945⟩,⟨Z771,Z1843,(R u121 Z2941 121),Z4055⟩,⟨Z966,Z2191,Z3424,Z4148⟩⟩⟩,⟨⟨⟨Z35,Z1051,(R u124 Z2252 124),Z3569⟩,⟨Z440,(R (R u26 Z1313 26) u58 58),(R u121 Z2516 121),Z3866⟩,⟨Z631,Z1590,(R u62 Z2770 62),Z3974⟩,⟨(R u1 Z823 1),(R u101 Z1937 101),(R u121 Z3144 121),(R Z4080 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1127,Z2329,Z3663⟩,⟨Z479,(R u28 (R u26 Z1406 26) 28),(R Z2588 u122 122),Z3895⟩,⟨Z679,(R u128 Z1642 128),Z2817,Z3993⟩,⟨Z877,(R Z2034 u56 56),(R u128 Z3247 128),(R Z4107 u100 100)⟩⟩,⟨⟨Z290,Z1182,Z2368,Z3724⟩,⟨Z531,(R u26 Z1501 26),(R Z2645 u123 123),Z3926⟩,⟨(R u7 Z723 7),(R Z1760 u100 100),Z2908,Z4041⟩,⟨Z921,(R Z2140 u58 58),Z3333,Z4132⟩⟩,⟨⟨(R u7 Z339 7),Z1235,Z2433,Z3787⟩,⟨Z576,Z1553,Z2700,Z3949⟩,⟨Z778,(R u101 Z1890 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4059⟩,⟨Z999,Z2205,Z3437,Z4157⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1017 u92 92),(R Z2222 u123 123),Z3458⟩,⟨(R u71 Z366 71),(R u57 Z1248 57),(R Z2456 u64 64),Z3820⟩,⟨(R Z593 u92 92),Z1566,(R u37 Z2719 37),Z3954⟩,⟨Z791,(R u101 Z1898 101),(R u57 Z3014 57),Z4066⟩⟩,⟨⟨(R u65 Z65 65),(R Z1075 u69 69),(R u124 Z2261 124),Z3596⟩,⟨Z453,Z1384,(R u121 Z2532 121),Z3876⟩,⟨Z641,Z1597,Z2786,Z3982⟩,⟨(R u65 Z847 65),(R u37 (R u7 Z1962 7) 37),(R (R u62 (R Z3180 u58 58) 62) u64 64),Z4088⟩⟩,⟨⟨Z160,(R u7 Z1148 7),(R u62 Z2339 62),Z3707⟩,⟨Z493,Z1469,Z2594,Z3907⟩,⟨Z702,(R u101 (R u65 Z1698 65) 101),Z2843,Z4002⟩,⟨Z887,(R u57 Z2074 57),(R u128 (R u124 Z3307 124) 128),Z4114⟩⟩,⟨⟨(R u71 Z320 71),Z1213,Z2383,Z3758⟩,⟨Z545,(R u26 Z1512 26),Z2657,Z3937⟩,⟨(R u71 Z745 71),Z1819,(R u57 Z2924 57),(R Z4046 u56 56)⟩,⟨Z945,Z2158,Z3382,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1021 u92 92),Z2227,Z3500⟩,⟨Z387,(R u121 Z1277 121),(R u128 Z2471 128),Z3830⟩,⟨(R Z598 u92 92),Z1572,(R u101 Z2734 101),Z3960⟩,⟨Z798,(R u37 Z1906 37),(R u62 (R u57 Z3106 57) 62),Z4070⟩⟩,⟨⟨(R u65 Z70 65),Z1109,Z2276,Z3619⟩,⟨(R u26 Z459 26),(R (R Z1391 u92 92) u123 123),(R Z2563 u58 58),Z3880⟩,⟨Z652,Z1606,Z2798,Z3986⟩,⟨Z859,(R u101 (R u71 Z1997 71) 101),Z3211,(R Z4095 u56 56)⟩⟩,⟨⟨Z181,(R u71 Z1167 71),(R u62 Z2343 62),Z3713⟩,⟨Z515,Z1494,Z2618,Z3914⟩,⟨(R u7 Z710 7),Z1723,Z2856,Z4011⟩,⟨Z902,(R u121 Z2096 121),Z3317,Z4121⟩⟩,⟨⟨(R u71 Z328 71),Z1221,Z2389,Z3763⟩,⟨(R u28 Z554 28),(R u62 (R u26 Z1518 26) 62),Z2680,Z3941⟩,⟨Z758,Z1839,(R (R u57 Z2929 57) u58 58),Z4052⟩,⟨Z954,(R Z2168 u122 122),Z3388,(R Z4143 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1032,Z2236,Z3563⟩,⟨(R u65 Z424 65),(R u28 (R u26 Z1291 26) 28),(R u57 Z2493 57),Z3841⟩,⟨(R Z625 u5 5),Z1582,Z2748,Z3971⟩,⟨Z808,(R u101 Z1932 101),(R u57 Z3117 57),Z4074⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1123,(R u101 Z2311 101),Z3654⟩,⟨Z470,(R u28 (R u26 Z1397 26) 28),Z2577,Z3884⟩,⟨Z671,(R u28 Z1618 28),(R Z2804 u126 126),Z3990⟩,⟨(R u26 Z869 26),Z2022,(R Z3235 u64 64),(R Z4104 u100 100)⟩⟩,⟨⟨(R Z191 u100 100),(R u71 Z1174 71),Z2351,Z3719⟩,⟨Z525,Z1498,(R Z2641 u123 123),Z3922⟩,⟨(R u7 Z719 7),Z1755,(R u128 Z2894 128),Z4035⟩,⟨(R Z914 u90 90),Z2117,Z3324,(R Z4125 u56 56)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1226,Z2408,Z3780⟩,⟨Z568,Z1534,(R u124 Z2688 124),Z3946⟩,⟨Z773,Z1844,(R u121 Z2942 121),Z4056⟩,⟨Z970,Z2193,Z3427,(R Z4149 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1054,Z2253,Z3570⟩,⟨Z444,Z1341,(R u121 Z2519 121),Z3868⟩,⟨Z632,Z1591,(R u62 Z2771 62),Z3975⟩,⟨(R u1 Z830 1),(R u101 Z1938 101),(R u121 Z3149 121),Z4084⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1128,Z2330,Z3665⟩,⟨Z481,(R u28 (R u26 Z1408 26) 28),(R Z2589 u122 122),Z3896⟩,⟨Z685,(R u128 Z1648 128),Z2824,Z3994⟩,⟨(R u26 Z879 26),(R Z2058 u100 100),(R Z3263 u123 123),(R Z4108 u100 100)⟩⟩,⟨⟨Z293,Z1193,Z2373,Z3735⟩,⟨Z535,(R u26 Z1505 26),(R Z2646 u123 123),Z3929⟩,⟨(R u71 Z733 71),(R Z1761 u100 100),(R u57 Z2919 57),Z4042⟩,⟨Z924,(R Z2141 u58 58),Z3337,Z4133⟩⟩,⟨⟨(R u7 Z341 7),(R u57 (R u26 Z1239 26) 57),Z2434,Z3789⟩,⟨Z577,Z1557,(R u37 Z2703 37),Z3950⟩,⟨Z779,(R u101 Z1891 101),(R u57 Z3010 57),Z4060⟩,⟨Z1000,(R Z2217 u123 123),Z3443,(R Z4158 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1018 u92 92),Z2223,Z3469⟩,⟨(R u71 Z368 71),(R u57 Z1253 57),(R Z2458 u64 64),Z3823⟩,⟨(R Z595 u92 92),Z1568,Z2722,Z3955⟩,⟨Z795,(R u101 Z1899 101),(R u57 Z3015 57),(R Z4067 u100 100)⟩⟩,⟨⟨(R u65 Z66 65),Z1076,(R u124 Z2265 124),Z3610⟩,⟨Z455,(R Z1388 u92 92),Z2537,Z3877⟩,⟨Z644,Z1598,Z2791,Z3983⟩,⟨(R u65 Z849 65),(R u37 (R u7 Z1973 7) 37),(R (R u62 (R Z3181 u58 58) 62) u64 64),Z4090⟩⟩,⟨⟨Z162,(R u7 Z1149 7),Z2340,Z3708⟩,⟨Z500,Z1470,Z2600,Z3908⟩,⟨Z703,(R u101 (R u65 Z1703 65) 101),Z2850,Z4007⟩,⟨Z891,(R u57 Z2076 57),(R u128 (R u124 Z3308 124) 128),Z4115⟩⟩,⟨⟨(R u71 Z321 71),Z1215,Z2385,Z3759⟩,⟨Z546,(R u62 (R u26 Z1513 26) 62),Z2663,Z3938⟩,⟨(R u71 Z748 71),Z1830,(R u57 Z2925 57),Z4049⟩,⟨Z947,(R Z2164 u122 122),Z3384,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1022 u92 92),Z2228,Z3501⟩,⟨(R u1 Z389 1),(R u121 Z1279 121),Z2483,Z3833⟩,⟨Z602,Z1574,(R u101 Z2736 101),Z3964⟩,⟨Z800,(R u37 Z1908 37),(R u62 (R u57 Z3110 57) 62),Z4071⟩⟩,⟨⟨(R u65 Z71 65),Z1112,Z2299,Z3620⟩,⟨(R u26 Z460 26),(R (R Z1392 u92 92) u123 123),(R Z2565 u58 58),Z3881⟩,⟨Z653,(R u28 Z1607 28),(R Z2800 u126 126),(R Z3987 u100 100)⟩,⟨Z864,(R u101 (R u71 Z1999 71) 101),(R Z3232 u64 64),(R Z4096 u56 56)⟩⟩,⟨⟨Z184,(R u71 Z1169 71),Z2344,Z3715⟩,⟨Z520,Z1495,Z2620,(R Z3916 u100 100)⟩,⟨(R u7 Z713 7),Z1724,Z2857,(R Z4013 u56 56)⟩,⟨Z903,(R u121 Z2100 121),Z3319,Z4122⟩⟩,⟨⟨(R u71 Z330 71),Z1222,Z2392,Z3775⟩,⟨(R u28 Z558 28),(R u62 (R u26 Z1519 26) 62),(R u124 Z2682 124),Z3943⟩,⟨Z762,Z1840,(R u121 Z2939 121),(R Z4053 u100 100)⟩,⟨Z958,(R Z2169 u122 122),Z3390,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1041,Z2238,Z3564⟩,⟨(R u65 Z428 65),(R u28 (R u26 Z1299 26) 28),(R u57 Z2497 57),Z3854⟩,⟨Z626,Z1584,Z2753,Z3972⟩,⟨Z809,(R u101 Z1934 101),(R u57 Z3118 57),(R Z4075 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1125,(R u101 Z2322 101),Z3656⟩,⟨Z473,(R u28 Z1402 28),Z2580,Z3885⟩,⟨Z675,(R Z1630 u64 64),(R Z2805 u126 126),Z3991⟩,⟨(R u26 Z873 26),Z2026,(R Z3236 u64 64),(R Z4105 u100 100)⟩⟩,⟨⟨Z284,(R u71 Z1175 71),Z2356,Z3721⟩,⟨Z526,Z1499,(R Z2642 u123 123),Z3923⟩,⟨(R u7 Z720 7),Z1756,(R u128 Z2896 128),(R Z4038 u100 100)⟩,⟨(R Z915 u90 90),Z2126,Z3327,Z4130⟩⟩,⟨⟨Z334,Z1227,Z2430,Z3782⟩,⟨Z573,Z1540,(R u124 Z2691 124),Z3947⟩,⟨Z774,(R u37 (R Z1888 u5 5) 37),(R u121 Z2943 121),Z4057⟩,⟨Z973,Z2194,Z3430,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1060,(R u124 Z2255 124),Z3572⟩,⟨(R u26 Z446 26),Z1367,(R u121 Z2523 121),Z3873⟩,⟨Z635,Z1592,(R Z2776 u56 56),(R Z3976 u56 56)⟩,⟨Z833,(R u101 Z1939 101),(R u121 Z3150 121),Z4085⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1132 7),(R u62 Z2332 62),Z3666⟩,⟨Z484,(R u28 Z1411 28),(R Z2591 u122 122),Z3898⟩,⟨Z699,(R Z1653 u92 92),(R Z2829 u56 56),(R Z3995 u56 56)⟩,⟨Z880,Z2064,(R u128 (R u124 Z3295 124) 128),(R Z4109 u100 100)⟩⟩,⟨⟨(R Z296 u69 69),Z1209,(R Z2376 u126 126),Z3746⟩,⟨Z538,(R u62 (R u26 Z1507 26) 62),Z2647,Z3930⟩,⟨(R u71 Z736 71),Z1773,(R u57 Z2921 57),Z4043⟩,⟨Z926,(R Z2143 u58 58),Z3339,Z4134⟩⟩,⟨⟨(R u7 Z343 7),(R u57 (R u26 Z1242 26) 57),Z2435,Z3791⟩,⟨Z579,Z1560,(R u37 Z2706 37),Z3951⟩,⟨Z785,(R u101 Z1892 101),(R u57 Z3011 57),(R Z4061 u56 56)⟩,⟨Z1003,(R Z2219 u123 123),Z3445,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1019,Z2224,Z3479⟩,⟨(R u71 Z370 71),(R u121 Z1274 121),(R Z2460 u64 64),Z3824⟩,⟨(R Z596 u92 92),Z1569,(R u101 Z2729 101),(R Z3956 u56 56)⟩,⟨Z796,(R u101 Z1901 101),(R u128 (R u124 Z3095 124) 128),Z4068⟩⟩,⟨⟨(R u65 Z68 65),Z1098,(R u124 Z2268 124),Z3613⟩,⟨(R u26 Z456 26),(R (R Z1389 u92 92) u123 123),Z2541,Z3878⟩,⟨(R Z647 u69 69),Z1603,Z2792,Z3984⟩,⟨(R u65 Z853 65),(R u37 (R u7 Z1974 7) 37),(R u62 (R Z3183 u58 58) 62),Z4093⟩⟩,⟨⟨Z178,(R u71 Z1163 71),(R u62 Z2341 62),Z3710⟩,⟨Z503,Z1472,Z2606,Z3909⟩,⟨Z704,(R u101 (R u65 Z1704 65) 101),Z2853,Z4008⟩,⟨Z894,(R u57 Z2080 57),(R u128 (R u124 Z3309 124) 128),Z4117⟩⟩,⟨⟨(R u71 Z322 71),Z1219,Z2386,Z3760⟩,⟨(R u28 Z549 28),(R u62 Z1515 62),(R u124 Z2675 124),Z3939⟩,⟨(R u71 Z749 71),Z1831,(R u57 Z2926 57),Z4050⟩,⟨Z948,(R Z2166 u122 122),Z3385,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1023,Z2230,Z3525⟩,⟨(R u1 Z398 1),(R u121 Z1280 121),Z2488,Z3835⟩,⟨Z605,Z1580,(R u101 Z2740 101),Z3965⟩,⟨Z801,(R u37 Z1909 37),(R u62 (R u57 Z3111 57) 62),Z4072⟩⟩,⟨⟨Z87,Z1115,(R u101 Z2304 101),Z3652⟩,⟨Z462,(R u28 (R u26 Z1395 26) 28),(R Z2566 u58 58),Z3882⟩,⟨Z655,Z1609,(R Z2801 u126 126),Z3988⟩,⟨Z865,(R u101 (R u71 Z2000 71) 101),(R Z3233 u64 64),Z4101⟩⟩,⟨⟨(R Z189 u100 100),(R u71 Z1171 71),(R u62 Z2345 62),Z3716⟩,⟨Z522,Z1496,Z2630,Z3920⟩,⟨(R u7 Z714 7),Z1726,Z2858,Z4016⟩,⟨Z906,(R u121 Z2102 121),Z3321,Z4123⟩⟩,⟨⟨(R u71 Z331 71),Z1224,Z2394,Z3776⟩,⟨(R u28 Z560 28),Z1528,(R u124 Z2684 124),Z3944⟩,⟨Z768,Z1842,(R u121 Z2940 121),Z4054⟩,⟨Z961,Z2170,Z3415,Z4147⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1046 u5 5),Z2241,Z3566⟩,⟨Z436,(R u28 (R u26 Z1302 26) 28),(R u57 Z2503 57),Z3861⟩,⟨Z628,Z1585,(R u62 Z2758 62),Z3973⟩,⟨Z811,(R u101 Z1936 101),(R u121 Z3142 121),Z4078⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1126,Z2325,Z3658⟩,⟨Z477,(R u28 (R u26 Z1405 26) 28),Z2586,Z3886⟩,⟨Z678,(R u128 Z1641 128),Z2806,Z3992⟩,⟨(R u26 Z875 26),Z2029,(R u128 Z3246 128),(R Z4106 u100 100)⟩⟩,⟨⟨Z287,Z1177,Z2362,Z3722⟩,⟨Z529,Z1500,(R Z2644 u123 123),Z3924⟩,⟨(R u7 Z722 7),Z1758,(R u128 Z2900 128),Z4040⟩,⟨Z917,(R Z2138 u58 58),Z3328,Z4131⟩⟩,⟨⟨(R u7 Z337 7),Z1232,Z2432,Z3784⟩,⟨Z574,(R (R Z1552 u90 90) u126 126),(R Z2696 u100 100),(R Z3948 u100 100)⟩,⟨Z776,(R u101 Z1889 101),(R u121 Z2944 121),Z4058⟩,⟨Z997,Z2195,Z3433,(R Z4154 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1072 u69 69),Z2256,Z3589⟩,⟨(R u26 Z450 26),Z1378,(R u121 Z2525 121),Z3874⟩,⟨Z637,Z1594,Z2780,Z3979⟩,⟨(R u65 Z840 65),(R u101 Z1940 101),(R Z3155 u126 126),Z4086⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1135 7),Z2333,Z3670⟩,⟨(R Z490 u90 90),Z1447,(R Z2592 u122 122),Z3899⟩,⟨Z700,(R u37 (R u1 Z1677 1) 37),(R Z2830 u56 56),Z3998⟩,⟨(R u26 Z882 26),(R u57 Z2067 57),(R u128 (R u124 Z3296 124) 128),(R (R Z4110 u56 56) u100 100)⟩⟩,⟨⟨(R u7 Z314 7),Z1210,(R Z2379 u126 126),Z3752⟩,⟨Z540,(R u62 Z1510 62),Z2650,(R Z3931 u56 56)⟩,⟨(R u71 Z739 71),(R Z1813 u100 100),(R u57 Z2922 57),Z4044⟩,⟨Z938,Z2145,Z3341,Z4135⟩⟩,⟨⟨(R u71 Z361 71),(R u57 (R u26 Z1244 26) 57),Z2437,Z3801⟩,⟨Z581,Z1562,(R u37 Z2710 37),Z3952⟩,⟨Z787,(R u101 Z1895 101),(R u57 Z3012 57),Z4064⟩,⟨Z1006,(R Z2220 u123 123),Z3446,(R Z4164 u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2190711 ok2190711)
