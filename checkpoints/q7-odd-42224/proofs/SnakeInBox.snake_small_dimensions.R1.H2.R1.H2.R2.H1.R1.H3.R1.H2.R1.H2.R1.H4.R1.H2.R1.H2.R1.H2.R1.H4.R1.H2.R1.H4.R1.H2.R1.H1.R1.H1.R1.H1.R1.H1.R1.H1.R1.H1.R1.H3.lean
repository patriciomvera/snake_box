import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2226918 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17047249022) (lf 57349) (lf 57349)) (lf 12752183462) (lf 69825498701911) (lf 3260743)) (node (node (lf 1812127763) (lf 139654620758136) (lf 1812127763) (lf 1812127763)) (lf 811075) (lf 66528037642341) (lf 3228009)) (node (lf 10805829787) (lf 6241755205) (lf 13577312605488510795824) (lf 15033171975)) (node (lf 32438613270563) (lf 118761685827734) (lf 3260687) (lf 17046683692))) (node (node (node (lf 1122439) (lf 15033172047) (lf 1122439) (lf 1122439)) (lf 35738222026781) (lf 1585320401457348688) (lf 3178833)) (node (lf 84022336846697872777953286) (lf 56630687899719) (lf 7449960547) (lf 3457393)) (node (lf 35736342732825) (lf 1712335) (lf 25233924152) (lf 102264782405656)) (node (lf 7449468971) (lf 136903762026697) (lf 3195163) (lf 139650191573046))) (node (node (node (lf 42334217805837) (lf 14227898452) (lf 42334217805837) (lf 42334217805837)) (lf 69823216672799) (lf 106993846205060452603936802) (lf 3490135)) (node (lf 1261038683667218440) (lf 12101532530700077023240) (lf 139104396091627) (lf 3187075)) (node (lf 106113677893777) (lf 132505178579145) (lf 16980476124) (lf 10469343260)) (node (lf 62126769446929) (lf 6107586587) (lf 3309863) (lf 109964048269376))) (node (node (node (lf 1695919) (lf 136354475212896) (lf 1695919) (lf 1695919)) (lf 96716463925156082222497824) (lf 13208337187768711561254) (lf 3490145)) (node (lf 981886983952621714) (lf 12175328519692063703106) (lf 132507192090855) (lf 12214255623)) (node (lf 56628540203047) (lf 186922681647172) (lf 3293443) (lf 139648446742556)) (node (lf 3959840787) (lf 123709890978005) (lf 3359035) (lf 14227767363)))) (node (node (node (node (lf 9518817198302440767492) (lf 117661166649416) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 104465886920854) (lf 105784551419033653416149022) (lf 3408201)) (node (lf 1286291) (lf 46734412161093) (lf 13282160193960349040712) (lf 3539307)) (node (lf 12819095707) (lf 100344827939109294114897932) (lf 1085498367919587504) (lf 15435874311)) (node (lf 26941055131661) (lf 119311441764553) (lf 3522835) (lf 13087719478))) (node (node (node (lf 1122313) (lf 15435874383) (lf 1122313) (lf 1122313)) (lf 1564735) (lf 1585320401323032608) (lf 3227987)) (node (lf 118207768879251) (lf 127008023060679) (lf 1941739) (lf 3359091)) (node (lf 53330676293661) (lf 1712209) (lf 2040024) (lf 109961363914776)) (node (lf 12819243183) (lf 123709622395033) (lf 3375389) (lf 13893058618))) (node (node (node (lf 647185) (lf 16913170516) (lf 647185) (lf 647185)) (lf 140200686117051) (lf 1603338648727339076) (lf 3178845)) (node (lf 10268893321) (lf 8560262142083443769540) (lf 1957999) (lf 3383707)) (node (lf 123705863905425) (lf 132505178546321) (lf 210015244632126) (lf 10469531676)) (node (lf 12953460911) (lf 14967070875) (lf 3375405) (lf 117660629778496))) (node (node (node (lf 2214731789) (lf 16107044964) (lf 2214731789) (lf 2214731789)) (lf 11806208975238511067168) (lf 130857454854342) (lf 3375461)) (node (lf 10478020867438799962124) (lf 1925325) (lf 140203773452463) (lf 12886007872)) (node (lf 15503581351) (lf 120960776315076) (lf 3449251) (lf 548908)) (node (lf 34638441930775) (lf 123709890928845) (lf 3195197) (lf 15033172035)))) (node (node (node (node (lf 872488965) (lf 131954818023496) (lf 872488965) (lf 872488965)) (lf 66524816023577) (lf 140202833862815) (lf 3162443)) (node (lf 1745053) (lf 55530236715013) (lf 136904835915977) (lf 3211631)) (node (lf 14966841503) (lf 14832738501) (lf 1085497268139327664) (lf 16643981319)) (node (lf 59926672416781) (lf 136904298930391) (lf 3277079) (lf 116560447045686))) (node (node (node (lf 40133852274697) (lf 16643981391) (lf 40133852274697) (lf 40133852274697)) (lf 69823350956087) (lf 1013431976714764448) (lf 3391829)) (node (lf 100615985488019) (lf 1646665) (lf 62129722712109) (lf 3252619)) (node (lf 53330676293649) (lf 53331750395921) (lf 2072811) (lf 117657945423896)) (node (lf 16040583343) (lf 8265118743802991411352) (lf 3522845) (lf 12483067962))) (node (node (node (lf 9961593105864873607174) (lf 126458199326806) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 140200686117039) (lf 57731273482311) (lf 3244383)) (node (lf 14563942553) (lf 8560262142083443769480) (lf 62129856897071) (lf 3506559)) (node (lf 8264866511433774596240) (lf 6107603027) (lf 17114718431) (lf 116558702215196)) (node (lf 16174817457) (lf 51133398294557) (lf 3522861) (lf 131954281152576))) (node (node (node (lf 5435957257) (lf 131956831289446) (lf 5435957257) (lf 5435957257)) (lf 12953567392) (lf 130857387475110) (lf 3506533)) (node (lf 14832378013) (lf 1925315) (lf 1974385) (lf 13422362631)) (node (lf 1450151) (lf 52232641372183) (lf 3547567) (lf 14227767340)) (node (lf 34638307581975) (lf 123709890863261) (lf 3440961) (lf 15435874371)))) (node (node (node (node (lf 73735) (lf 14227767375) (lf 73735) (lf 73735)) (lf 11584834534455803985946) (lf 9371950412022486253726) (lf 3293515)) (node (lf 47830433718291) (lf 117111747322053) (lf 16175145161) (lf 3342703)) (node (lf 35736342749209) (lf 663631) (lf 203416228479026) (lf 17046757502)) (node (lf 11068532865973856059404) (lf 136903762043033) (lf 3424537) (lf 126456051843126))) (node (node (node (lf 13490135177) (lf 17046683727) (lf 13490135177) (lf 13490135177)) (lf 69823216705591) (lf 6913040483) (lf 3359063)) (node (lf 7895918115861830975622) (lf 44535120437257) (lf 62129722466349) (lf 3449251)) (node (lf 106113677910169) (lf 62128917192721) (lf 2089179) (lf 131951596797976)) (node (lf 62126769446959) (lf 6376104027) (lf 3457315) (lf 16912957498))) (node (node (node (lf 1302663) (lf 139652339056726) (lf 1302663) (lf 1302663)) (lf 140200551833759) (lf 56631493189671) (lf 3342687)) (node (lf 50031738724379) (lf 876621) (lf 69826438291503) (lf 10469212167)) (node (lf 6644129827) (lf 102157552558725185994768402) (lf 3219847) (lf 126454307012636)) (node (lf 3959873587) (lf 51132995575837) (lf 3359031) (lf 13422362691))) (node (node (node (lf 82209907429036952849055752) (lf 136355548954736) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1597507) (lf 57731273498697) (lf 3424615)) (node (lf 4228112407) (lf 5436448837) (lf 62129856716849) (lf 14227767303)) (node (lf 15637815463) (lf 1540282755446259734) (lf 3326217) (lf 15435874348)) (node (lf 11437260579666835849238) (lf 139103053652125) (lf 3547567) (lf 16643981379))))) (node (node (node (node (node (lf 155653) (lf 13422420040) (lf 155653) (lf 155653)) (lf 12752183446) (lf 69825498701855) (lf 3293511)) (node (node (lf 10109185075051814371347) (lf 17047715966) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 1614019) (lf 62129454227529) (lf 3391851)) (node (lf 10805829783) (lf 5167947789) (lf 13577312605488242360368) (lf 15033491552)) (node (lf 58827831877675) (lf 999917878962077846) (lf 3293455) (lf 102266795671606))) (node (node (node (lf 1237127) (lf 15034081376) (lf 1237127) (lf 1237127)) (lf 33539064438813) (lf 12986944728738600452128) (lf 3211601)) (node (lf 84023517438318590189256710) (lf 98530627489893313900199942) (lf 7449960491) (lf 3482023)) (node (lf 53328528777241) (lf 1695943) (lf 206716307046456) (lf 105563317338136)) (node (lf 7449468967) (lf 119311307448473) (lf 3244315) (lf 105565599039546))) (node (node (node (lf 13691388045) (lf 126458065109076) (lf 13691388045) (lf 13691388045)) (lf 106115691405495) (lf 13134568226422340206660) (lf 3539287)) (node (lf 10330428900450345598984) (lf 12101532530700077006856) (lf 139104396091597) (lf 3219847)) (node (lf 123705863938193) (lf 114912724066449) (lf 2089087) (lf 100066027552796)) (node (lf 11215908654132681342992) (lf 12765570287955625000986) (lf 3326247) (lf 12885549120))) (node (node (node (lf 927837191354318982) (lf 16913268832) (lf 927837191354318982) (lf 927837191354318982)) (lf 11806208975238779568176) (lf 13208364209916567142438) (lf 3514795)) (node (lf 1286173) (lf 1695949) (lf 140203907735783) (lf 12214919222)) (node (lf 10846928735012479320070) (lf 1531274456545771588) (lf 3326211) (lf 12214255660)) (node (lf 1499191) (lf 139103322218715) (lf 3391803) (lf 14228676692)))) (node (node (node (node (lf 1204359) (lf 123158724870216) (lf 1204359) (lf 1204359)) (lf 35737953558553) (lf 105785658223678075989245982) (lf 3424585)) (node (lf 1745043) (lf 55530505183301) (lf 13282196226605860028488) (lf 3178861)) (node (lf 14966579355) (lf 14027432133) (lf 8892402629997261095088) (lf 15436144742)) (node (lf 59926672416811) (lf 136903762043093) (lf 3162391) (lf 109963377180726))) (node (node (node (lf 13745036271621) (lf 15436734566) (lf 13745036271621) (lf 13745036271621)) (lf 35738356244535) (lf 123710025179297) (lf 3277139)) (node (lf 100615985504407) (lf 7896134315035445444742) (lf 1958123) (lf 3391859)) (node (lf 35736342700049) (lf 53331750395977) (lf 16712007896) (lf 10201194520)) (node (lf 16040468655) (lf 136904298930329) (lf 3391773) (lf 116560715481146))) (node (node (node (lf 385055) (lf 139652204838996) (lf 385055) (lf 385055)) (lf 106115691372719) (lf 1603340847750594628) (lf 3195229)) (node (lf 14563877015) (lf 7969930299079227113608) (lf 62129856929895) (lf 3408255)) (node (lf 123708011454617) (lf 8855378520966094717072) (lf 210015244501054) (lf 13087506460)) (node (lf 16174686383) (lf 1810525) (lf 3391789) (lf 123158187999296))) (node (node (node (lf 5435957261) (lf 16643981412) (lf 5435957261) (lf 5435957261)) (lf 11806208974138999439392) (lf 130857454854310) (lf 3391845)) (node (lf 10478164982626875817996) (lf 1794255) (lf 8855513644349823500462) (lf 1597447)) (node (lf 15503646887) (lf 1761367) (lf 3482023) (lf 1597484)) (node (lf 31339772698647) (lf 139103322218709) (lf 3350935) (lf 15033983072)))) (node (node (node (node (lf 4630585349) (lf 136352864600136) (lf 4630585349) (lf 4630585349)) (lf 1531963) (lf 140202699579551) (lf 3195211)) (node (lf 116558702772370) (lf 55531042086981) (lf 16712016103) (lf 3244399)) (node (lf 1318945) (lf 15906480325) (lf 811091) (lf 16644104312)) (node (lf 11068316686594672508940) (lf 123709622509721) (lf 3326231) (lf 117659958689846))) (node (node (node (lf 9740205138888510980100) (lf 16644694136) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 69823350956079) (lf 1013431976714698912) (lf 3424597)) (node (lf 118209782145171) (lf 44535120453701) (lf 59930565189677) (lf 3375481)) (node (lf 87045020344130017658339344) (lf 62128917192777) (lf 2072795) (lf 123155503644696)) (node (lf 1450033) (lf 9150593986187843240088) (lf 3522847) (lf 126456320278586))) (node (node (node (lf 1187975) (lf 131955757547606) (lf 1187975) (lf 1187975)) (lf 140200686117023) (lf 61029942616103) (lf 3277151)) (node (lf 972865490711134344) (lf 8560262142083443753096) (lf 69826572574767) (lf 3539327)) (node (lf 8265006124671624773776) (lf 5704933395) (lf 140203706269886) (lf 117658213859356)) (node (lf 16174686353) (lf 53332555767885) (lf 3178801) (lf 136352327729216))) (node (node (node (lf 3288604689) (lf 136354877866086) (lf 3288604689) (lf 3288604689)) (lf 106115624206496) (lf 1908841) (lf 3539301)) (node (lf 990879889489084556) (lf 1925339) (lf 62129856946281) (lf 13422878792)) (node (lf 1368201) (lf 1540282755446358086) (lf 3383707) (lf 14362001452)) (node (lf 11437260579666835947558) (lf 139103322218653) (lf 3473729) (lf 15436636262)))) (node (node (node (node (lf 188423) (lf 14228774996) (lf 188423) (lf 188423)) (lf 11584834533905444192282) (lf 1843297) (lf 3342667)) (node (lf 30238650343447) (lf 112163609419970) (lf 16712016073) (lf 3375473)) (node (lf 53328528793625) (lf 647239) (lf 2039929) (lf 85772107743256)) (node (lf 11068532865974057410572) (lf 123709622493385) (lf 3473689) (lf 131953610063926))) (node (node (node (lf 900803498022609030) (lf 17047347326) (lf 900803498022609030) (lf 900803498022609030)) (lf 69823216705583) (lf 7181475939) (lf 3408215)) (node (lf 1253401) (lf 12101532530700077023300) (lf 59930162339885) (lf 3473785)) (node (lf 123705863954585) (lf 101553901283135817486237712) (lf 2089147) (lf 136349643374616)) (node (lf 35737416605713) (lf 6241869851) (lf 3211559) (lf 139650460008506))) (node (node (node (lf 1433735) (lf 15033204832) (lf 1433735) (lf 1433735)) (lf 9371810785588751483038) (lf 61029808136231) (lf 3375457)) (node (lf 10404368998033204142098) (lf 745551) (lf 110620845065368920025317422) (lf 10470088732)) (node (lf 10699552943005631823907) (lf 1744981) (lf 3227907) (lf 131951865233436)) (node (lf 3691405347) (lf 12839366271999406669900) (lf 3424567) (lf 13423370312))) (node (node (node (lf 10805715081) (lf 16913399920) (lf 10805715081) (lf 10805715081)) (lf 565315) (lf 66528037642343) (lf 3457383)) (node (lf 6375596055) (lf 6241787981) (lf 13577312605488510992464) (lf 14228185172)) (node (lf 1908913) (lf 122610110881943) (lf 3162383) (lf 16107044908)) (node (lf 11437260579116744491030) (lf 1826911) (lf 3178821) (lf 16644595832))))) (node (node (node (node (node (lf 286725) (lf 13893173320) (lf 286725) (lf 286725)) (lf 12282282134) (lf 69825364451415) (lf 3342663)) (node (lf 1237139) (lf 1630403) (lf 66527500738633) (lf 3441003)) (node (lf 12819112095) (lf 7315628109) (lf 13577312604388730732592) (lf 819207)) (node (lf 10994736881380318601250) (lf 122060220711062) (lf 3326223) (lf 105565330604086))) (node (node (node (lf 1368199) (lf 819279) (lf 1368199) (lf 1368199)) (lf 35738221912093) (lf 1585320401457348640) (lf 3342673)) (node (lf 84023517546408279781031942) (lf 98531217785703672605851654) (lf 13355938164705535475754) (lf 3506545)) (node (lf 35736342732817) (lf 1827023) (lf 206716307046456) (lf 10201096216)) (node (lf 7449600047) (lf 136903762026649) (lf 3277083) (lf 13087752250))) (node (node (node (lf 253969) (lf 131955623329876) (lf 253969) (lf 253969)) (lf 106115691405487) (lf 1603340847951945826) (lf 3359067)) (node (lf 1261038684137005064) (lf 119311039013063) (lf 131957302051020) (lf 3416479)) (node (lf 123708011454621) (lf 132506252353741) (lf 69826438225983) (lf 102265050841116)) (node (lf 11216124826914795126800) (lf 14967087323) (lf 3195179) (lf 13893107776))) (node (node (node (lf 1187857) (lf 139653010145376) (lf 1187857) (lf 1187857)) (lf 11806208975238779568160) (lf 131407277777063) (lf 3539297)) (node (lf 51131384569883) (lf 1679555) (lf 132507192058031) (lf 12483354682)) (node (lf 10847144907794593103878) (lf 186923151433796) (lf 3350935) (lf 12482723884)) (node (lf 31339772796951) (lf 139103053766869) (lf 3440955) (lf 14362001475)))) (node (node (node (node (lf 1597587) (lf 13422592072) (lf 1597587) (lf 1597587)) (lf 66524816023607) (lf 140202833862871) (lf 3457353)) (node (lf 1286297) (lf 55531042054213) (lf 132506789404873) (lf 3195245)) (node (lf 12819095703) (lf 14832771277) (lf 1085498367919390896) (lf 16107044871)) (node (lf 59927477723179) (lf 119311441764505) (lf 3211543) (lf 12214460470))) (node (node (node (lf 40133315338245) (lf 16107044943) (lf 40133315338245) (lf 40133315338245)) (lf 35738356244527) (lf 123709890961569) (lf 3342675)) (node (lf 118208171548823) (lf 8486430125394151096454) (lf 1941613) (lf 3424627)) (node (lf 53328528744465) (lf 62127843418185) (lf 16712007896) (lf 13892780056)) (node (lf 12819226791) (lf 136903761928345) (lf 3440925) (lf 117660227125306))) (node (node (node (lf 647199) (lf 123159664394326) (lf 647199) (lf 647199)) (lf 106115691372703) (lf 1603340847951945796) (lf 3162463)) (node (lf 119307817394327) (lf 8560226109437932765320) (lf 69826572574827) (lf 3441023)) (node (lf 123708011454609) (lf 8855446076609906966672) (lf 1720444884026638398) (lf 109961632350236)) (node (lf 132504104607919) (lf 53332555817045) (lf 3440941) (lf 12885721152))) (node (node (node (lf 2214731785) (lf 2064484) (lf 2214731785) (lf 2214731785)) (lf 106115624206496) (lf 127558852591782) (lf 3424613)) (node (lf 10478164998020239958042) (lf 1925327) (lf 9372026984762365821102) (lf 1105987)) (node (lf 127005875364007) (lf 52232641470487) (lf 3514795) (lf 13422362668)) (node (lf 34638307680279) (lf 123709890928797) (lf 3375425) (lf 819267)))) (node (node (node (node (lf 1170973287317045253) (lf 16913072200) (lf 1170973287317045253) (lf 1170973287317045253)) (lf 11584834534455804051498) (lf 8265145767599913156766) (lf 3244363)) (node (lf 1237015) (lf 55531042021381) (lf 15638257865) (lf 3285391)) (node (lf 35736342749213) (lf 15906611405) (lf 811059) (lf 2064391)) (node (lf 11068532865974057410602) (lf 136903762043081) (lf 3375385) (lf 123157516910646))) (node (node (node (lf 10268844169) (lf 2064463) (lf 10268844169) (lf 10268844169)) (lf 69823350956063) (lf 1013431976446263456) (lf 3473749)) (node (lf 118209782210711) (lf 57729259987013) (lf 62129722662989) (lf 3408249)) (node (lf 106113677910173) (lf 53331750363153) (lf 2072763) (lf 10201366552)) (node (lf 35737416622125) (lf 9150593986187708924056) (lf 3178785) (lf 131953878499386))) (node (node (node (lf 1302673) (lf 136353804124246) (lf 1302673) (lf 1302673)) (lf 140200551866551) (lf 61029808365639) (lf 3293535)) (node (lf 32437673631771) (lf 647245) (lf 69826438324327) (lf 10200743943)) (node (lf 8265006124671624741008) (lf 6107619411) (lf 3187075) (lf 123155772080156)) (node (lf 132504104607889) (lf 53332555767837) (lf 3309873) (lf 16913006656))) (node (node (node (lf 5436088337) (lf 16913317990) (lf 5436088337) (lf 5436088337)) (lf 106115624206496) (lf 62129454243941) (lf 3359079)) (node (lf 1302559) (lf 1053962173398220994) (lf 62129856946257) (lf 1105999)) (node (lf 1908903) (lf 1540282755446358038) (lf 3178761) (lf 15033172012)) (node (lf 11437260579666835947542) (lf 139103053717709) (lf 3506497) (lf 16107044931)))) (node (node (node (node (lf 319495) (lf 14362001487) (lf 319495) (lf 319495)) (lf 104466155389082) (lf 53332690051153) (lf 3440973)) (node (lf 47830836387863) (lf 116561924366530) (lf 7449976939) (lf 3408241)) (node (lf 53330676293663) (lf 778319) (lf 25233924200) (lf 10200907800)) (node (lf 1433647) (lf 136904298930389) (lf 3490073) (lf 136351656640566))) (node (node (node (lf 24740957921293) (lf 117661971955796) (lf 24740957921293) (lf 24740957921293)) (lf 69823216705567) (lf 6778806307) (lf 3424599)) (node (lf 1261025489527685128) (lf 12101424440460528091144) (lf 13429734148749317144652) (lf 3506553)) (node (lf 123708011454623) (lf 101553901350691461298487312) (lf 1925307) (lf 16912678936)) (node (lf 62126769446957) (lf 6376087635) (lf 3227943) (lf 12885450816))) (node (node (node (lf 1433759) (lf 126458870415456) (lf 1433759) (lf 1433759)) (lf 9371806279240076607646) (lf 13208364209916567371846) (lf 3408225)) (node (lf 10404369013426501148690) (lf 876623) (lf 110621361578709332567638062) (lf 360455)) (node (lf 1368103) (lf 1531274456545771588) (lf 3252619) (lf 136349911810076)) (node (lf 3691405331) (lf 12839366271999406604316) (lf 3506487) (lf 1597519))) (node (node (node (lf 14027071633) (lf 139654083887216) (lf 14027071633) (lf 14027071633)) (lf 581699) (lf 62129454243913) (lf 3539303)) (node (lf 6375858207) (lf 7315529805) (lf 13577312605488510992432) (lf 14362001415)) (node (lf 127555161342088) (lf 122060287959238) (lf 3211535) (lf 16643981356)) (node (lf 105015642742935) (lf 53332690034775) (lf 3211591) (lf 2064451))))) (node (node (node (node (node (lf 548869) (lf 116561655005256) (lf 548869) (lf 548869)) (lf 104465886920854) (lf 69825364418591) (lf 3375433)) (node (lf 1253523) (lf 1613893) (lf 66528037642313) (lf 3457387)) (node (lf 14966595743) (lf 6241755149) (lf 1085498367919587536) (lf 1106020)) (node (lf 15704899755) (lf 123709622509781) (lf 3440913) (lf 12214362166))) (node (node (node (lf 1630343) (lf 1695844) (lf 1630343) (lf 1630343)) (lf 1423172670715281436) (lf 1585320401457250336) (lf 3195219)) (node (lf 100615582834835) (lf 98531217821735768159698950) (lf 16040960235) (lf 3539313)) (node (lf 53328528777233) (lf 1958095) (lf 2040040) (lf 13087473688)) (node (lf 11879702699) (lf 136904298930377) (lf 3326235) (lf 109963645616186))) (node (node (node (lf 385041) (lf 136353669906516) (lf 385041) (lf 385041)) (lf 106115691405471) (lf 13134568226422340206660) (lf 3539291)) (node (lf 10805780631) (lf 128107668906183) (lf 138554371817676) (lf 3359103)) (node (lf 106113677861009) (lf 132506252353737) (lf 210015244632158) (lf 105563585773596)) (node (lf 11216124835161333678096) (lf 1827035) (lf 3260715) (lf 116561118134336))) (node (node (node (lf 1140957193) (lf 15435874404) (lf 1140957193) (lf 1140957193)) (lf 11806208975238779502624) (lf 131407143297191) (lf 3195235)) (node (lf 51131384602653) (lf 1794253) (lf 140203907735727) (lf 12885426183)) (node (lf 12282355879) (lf 14832836821) (lf 3416479) (lf 12885426220)) (node (lf 34638441930791) (lf 139103053766813) (lf 3522875) (lf 14362894422)))) (node (node (node (node (lf 13020315782) (lf 126457259802696) (lf 13020315782) (lf 13020315782)) (lf 66524279136281) (lf 123710025162911) (lf 3490121)) (node (lf 1745049) (lf 46734143692805) (lf 16175145191) (lf 3309933)) (node (lf 14966579351) (lf 15906513101) (lf 1085498367650955440) (lf 16107233392)) (node (lf 59927477755949) (lf 123709622509769) (lf 3227927) (lf 13893025846))) (node (node (node (lf 40133852209157) (lf 16107823216) (lf 40133852209157) (lf 40133852209157)) (lf 69823350956091) (lf 1013431976714764496) (lf 3375445)) (node (lf 118209782161559) (lf 8486466157489704943750) (lf 62129722712165) (lf 3506547)) (node (lf 53330676293657) (lf 62128917192781) (lf 2089213) (lf 116558433779736)) (node (lf 16040452263) (lf 9150593986187843240136) (lf 3473693) (lf 123157785346106))) (node (node (node (lf 647215) (lf 14362116182) (lf 647215) (lf 647215)) (lf 140200686117047) (lf 1892455) (lf 3211615)) (node (lf 119307280507017) (lf 8560262138234951729288) (lf 69826572574823) (lf 3473791)) (node (lf 7084274890716363292816) (lf 5839167571) (lf 1720444884026638398) (lf 13892812828)) (node (lf 12953460881) (lf 53332555816989) (lf 3457325) (lf 126456722931776))) (node (node (node (lf 3288473609) (lf 17046683748) (lf 3288473609) (lf 3288473609)) (lf 12953567408) (lf 1071984270166769830) (lf 3457381)) (node (lf 10478164998020239958028) (lf 1794243) (lf 9372022478413690945710) (lf 1597575)) (node (lf 1035927981531652230) (lf 47834326425623) (lf 3522821) (lf 1695788)) (node (lf 30239992635415) (lf 139103322218701) (lf 3408193) (lf 1597540)))) (node (node (node (node (lf 1105927) (lf 139651399532616) (lf 1105927) (lf 1105927)) (lf 11584834534455804051482) (lf 9371954918371161129118) (lf 3260747)) (node (lf 30238247673875) (lf 97926681079912863791333380) (lf 16712081641) (lf 3309935)) (node (lf 53328528793629) (lf 15906480269) (lf 679987) (lf 2064519)) (node (lf 11068532859376786292748) (lf 119311441666201) (lf 3408153) (lf 12214632502))) (node (node (node (lf 13490069641) (lf 2064591) (lf 13490069641) (lf 13490069641)) (lf 34638576148511) (lf 1013430876934635680) (lf 3490133)) (node (lf 6715326495144419672198) (lf 57729796874311) (lf 62129722662957) (lf 3424633)) (node (lf 123705863954589) (lf 62127843385361) (lf 2089195) (lf 126454038577176)) (node (lf 62125695688749) (lf 1794139) (lf 3391779) (lf 136351925076026))) (node (node (node (lf 1433745) (lf 16913186902) (lf 1433745) (lf 1433745)) (lf 140200551833775) (lf 61029808365607) (lf 3318163)) (node (lf 32437539397651) (lf 745549) (lf 69826438324271) (lf 10201653272)) (node (lf 2886000675) (lf 5839151123) (lf 3195139) (lf 10469802012)) (node (lf 1080969475564880016) (lf 53332555702301) (lf 3326257) (lf 139650862661696))) (node (node (node (lf 5436219409) (lf 139653412798566) (lf 5436219409) (lf 5436219409)) (lf 12953452704) (lf 66527500755045) (lf 3408231)) (node (lf 6375596059) (lf 1679437) (lf 62129856913457) (lf 1695879)) (node (lf 11879637129) (lf 1540278906820018198) (lf 3211529) (lf 819244)) (node (lf 11437233557518980268054) (lf 139103053717661) (lf 3522881) (lf 16107724912)))) (node (node (node (node (lf 581639) (lf 14362992726) (lf 581639) (lf 581639)) (lf 35738222026797) (lf 53332690051105) (lf 3457357)) (node (lf 47832447000599) (lf 1630279) (lf 7315742763) (lf 3441009)) (node (lf 18143888220177) (lf 909391) (lf 206716307046456) (lf 100065759117336)) (node (lf 7449485359) (lf 123709622493337) (lf 3522841) (lf 16912924726))) (node (node (node (lf 24740957888517) (lf 123159530176596) (lf 24740957888517) (lf 24740957888517)) (lf 69823216672815) (lf 7181492323) (lf 3473751)) (node (lf 1261038684137005078) (lf 12101532526851584983048) (lf 13429734148749316948012) (lf 3539321)) (node (lf 106113677893785) (lf 123709085556937) (lf 1794235) (lf 139648178307096)) (node (lf 62125695672337) (lf 6376087579) (lf 3260711) (lf 13087801408))) (node (node (node (lf 1695903) (lf 131956428636256) (lf 1695903) (lf 1695903)) (lf 1581121) (lf 13208364209916567371814) (lf 3440993)) (node (lf 120409073885339) (lf 876635) (lf 110621361574202983892762670) (lf 1105964)) (node (lf 56628540137507) (lf 186923151433810) (lf 3285391) (lf 16912711708)) (node (lf 3959840803) (lf 12839352759550854397980) (lf 3522871) (lf 1695939))) (node (node (node (lf 1204243) (lf 16913465464) (lf 1204243) (lf 1204243)) (lf 680003) (lf 66527500755017) (lf 3178857)) (node (lf 86441664369572614550798358) (lf 5436448781) (lf 111225344864161882050265136) (lf 14362402902)) (node (lf 32438747504683) (lf 122060287959190) (lf 3244303) (lf 2064428)) (node (lf 104465886920854) (lf 69825498701915) (lf 3227975) (lf 2064579))))))
set_option maxRecDepth 524288 in
private def p2226918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ba40be8907096e12041b1844c9247088c3dc4901910e17143894185811e061431b884086170b44167830b053918de48e83d5088d17de1a7836089bb22e413441eb8bee18dc28f400580520044009802b005a01b4037815d008a011c48081f103d6001426e8904924311cc24a844908721cda48fc2a908d924761ea8364923716342d0c6c30b412416072871c89bb13741128261032617bc2e5c6c50b95137626e87290e461cd448d849909361ce4482873a92371b5c393817d001e074439c891b01161cba48dc4b7032e17342b4866d0c66112c486c51306c113761b684dd12171f6c37988868d17126c2e244dd8d1611cc24c84dd096e240a345c17d0d162414474890783a2240a482c4b709021372481c70f0fee221a474c7bf0dd2221a345c5c50c4f1c4c2e3c7fb110d17161d6852c89bb11342e38196888f10a41edc8e90c610eee003852286db1c1c48641538a3e001c1b24005800a00ac0a9871c85af1d9c0e8877a831b023c3b84153800a03963b586df110d03762d680ee800f22b435a4005808a011c015890103d607c404a8005000600041b680a301ba001c11280e5031a07bc2ac85bb02ca054c485890708720574038806f005a004c01482d708ea111c1b1c66b0ace1a7428242d9811e211a0a9c07100da00b4015801300520d8c31886350ace15ac32e866f02a610e4225415382a61cd20f7c047000a1714482890282a7203404a84290309001e04a815d008a011c015890103e207bc0f5800100060db405180dd01c601bc036802d00ca01240088029000e001416c825f04c217b42f785f10ae6159c2b486a90b56172c35b80ef03360eec24f890305c2156430885bb0aaa0594324868b09ba10e448883db083624640a9873b0e521cbc1d0c3a10b93126c29641538b92189c0a9491988ee147a0a9c0d302a6016448bc08f122b021c489c7e3001d24461a78518921f0d1c16844dd84be12f427885210e6a243c26e880c921f05f40eb805b121b1fbc4434627875a0e8c423450188f6147a229c6fb1036018a16cc09502ba0114023802b120207c40f5800100060db405180dd00de01b40168013002200a400284530776240c2ac85bb02ca140448582d90b9f10e425b84750336171c22345018002011c002809502ba0114015890103e207bc0f5800306da028c06e80290022004c016806d00de114c1dd89030ab216ec0b283d5069e140421c85190d5215cc31783608b8f17342dfc6b90cd916be3d286e5001d140639a880d030b216c0c283a901a5114e07785ad0b5e15a42b586330b9e066c1b1890b096e0b6631382d785ae1f6c37988df100d0b5e04787c708a621120c2c7cd0296216a06ec06f00da00b40158047008a004c0088029000a000c16b82d90a02088c06e81850b4a1a542e345018b7e159c2f782610a0116fe2d585cb01de0c140cd45018a02066c2e7856b0b5e03bc1eb83d90b7e241e397867f8e4e1b5c46f46278e521c8c39c84538932114a2dfc5bf0b93023c40345bf811e20fc3e3858b875215760a580d28a0312ec182890b08b303bc2d685690c660d921b6c045008e001400180010b1616342c785910aaa15642ae855f0b42171431386930b7e18040b2890501ba240c0c18223005601bc036801300220db407785ad0b5e15a42b586330b9e066c25d845889bb126c435448b83a214221b1c34f06c5116639a8365120d114e0e8817c86db0114023802b120207ac0f781f100e201bc0168049002600440038003060a0f640cd85c90b9617342b985670ad219d435486c70d3a1ad43368459121a144c1ac844b06da152c22984dd08b9114e22985210cfe1404245490d8a3210e4485c9070e6924260e8850e920f023c42044dd8a0a137222cc045008e00ac48081ef005a0124003800108b20a8c1b78518920b0b7c06c81849207184c2d08049008a001c00180dd03060b82480c0050006000405081630b2223fe34a85be91fb151c47dc8e10cb523e61c5852891ef1b2434d48f58472152a479c05105c215f4478c6c30c2523be1008205021a02e2476c6f30fb6003a475c5f50cc3198c33048e98d8a1972473c8e10d35233e46786c68cf31ae433c45df8ae2177a472c74d11c70f54094842491c31b2436348df8116003a46ec6790d721b3246dc6b90d6d2366200842491af0fec2a345db8d9a1ae42ed48d582d611b2469c37511a31b3431ec6b90c79233e36485ec8293052403148cd8d5214622bac051006615ec36085748b0b18142b2c0510aca1612465c13d029a018a31bc5710d7d15b62b6863691930e9429448c78bb21aca462c439041a227a461c66911831b2433a45d98d92176245fc4970a4d22f629188bb84ca22e635b88b78d7217c2076c0ef01da00fc06b80d5116b002402885570d8615f2459c0090ab715742ad48b18d4619ba457c5710bed22b6362863091570f8c1f782f4915310e422248a78872227a452c00905c2156c35886149147051c13b48a1887211dc44fc51f113b1ad42b3866b0889226e36286b4913301440e281438af61b042e94137828604dc0314897891e05ac0be42f185e2003a44ac51503e5224e04f837689a30584268845e91230cbc1eb8428911f2234433847b10d12236240847710e1222e3cb84810f3522263db877d10f2087c11581bd04c5221e043800e910b1b8c374820d0e25) (ReplayFast.packedGroup 6 0x25961e5854092c710e422149118a5e11cc146891092c312dc3c04911889210e4249887690b30a3438c8801095a1134337856b0c6a0d9442c886507aa1f8c3b046a988720d3c1b089110c5e1b24354495f815e0e0220fc41f017d257614684830899256e09780be92b30f544aa490d921a112242cc3a70722205c42c8957851a17da4aac28d06c9254e0de826a92a308a4100494f873214a24a6c3ab0a51250623f85228c2f0744288455f85c2157c30b493f82ba118249dc525017e1af449bc6630b3909861028201012a08a405f8261116f22dc2cc414982760522496c0af040922ae2a085311155248626784010a060dcc34d86398d9218e248bc147039e09d23a5c0ab00c51b6e3a586db001d072e0e58062922b05ac23547a589321442308c1d5039a018a2aac5550c220b82393c4cf08021532345c3390a0919d61578495055501be037806d04d119b624e84a1088518ce1a78374848f0afc03882ba81d710e422f402d8d7218ca015c23903e900460d6817c800300ac07580290022004c032802d00da01bc038800112761cec39186d70e4e1ca43f1871b0e3a1cd4123892108e6126424a866b127a1ce439b85670e7e12dc34e8601899e13ea2d6c2a90709000601580eb00021b5c39387e303fe1c6a1a6c61305c10006075802b00220004036834d01d2251a1a6c5ab0ace17bc01580eb00da01bc0168729002601c404a834d0e7609ac133820d0452080c38f434d8dae1c9c49b86d70e4e126c1ad86010fc61c6a075c001012a01b401680650026004401485ad011a242c047834d0db61ba437d858b01d61c0a1a6c08f069a245434580eb923a0f54075434d8cea0ea41a688868b5b00b4485808d0b5918de10f87b88b5b023c038806d002616b41d4863712821a2a31bc6db0df618dc38145ad8b5a19b436d82250dbd19b6336868b8e96221a336c221110e1e9429a87fe8b5b00a4047868b000201b40098011122e1bbc01386db01d21c1c18585ad092a15a4385866d1269245e48b8087125a0254000806d0026004407485ad0ad218cc2fb8887050a0e043f3492d8e96003a3c4c789001d0d363df858b125e12641a640eb927e03aa122c2451259252e200854a8d1700b448585738d16189a000c02b0ae600044a3c71b1287022447bc6d70e4e003a3f1c089001d15ce04685728d8f1c0c33ac7eb110d17363f186fb110d15ce00085598e961b6c44341ef8a6214cc17a41d7868e0ea421b419384e2053e128825300c5034647b8674808b059c0314005839605f2001c6c50b550006016802b00260344394800108e6125424d87370e6a173c39d40018056034433f802b01a2251c39d872f029e004c016872900da01c400286370e660e3c398834f06c218cc2b485cd0b5a18c42b386b50c5e15cc363806f00ca01140088029000600040eb83470e3a08940cd819301de12b4182850703de1cf426485590b1a14bc050873f046215220ebc521041a075c38f41ff844a1c720a7c0d10056004c0368071000a251c39d872f0c6e1ccc393802d0e52097c071806f00ca00a44a1820d0e3e075c1a382d3029e0c4414e414f885e10dc083814e83af097c04a8739129607fc0be81a903ad252e39686d7012a05ac0b3873700c611ec12c873f099e140c34f89498ad21adc28e425984b2080a4a1c0d1005600144a3873b12861c724a3c02b01a21b5c393802d0e5201c4036801311be1806397852b074e18dc39945cf887211242e3c9470cd5171634a860081a3034423985c50a36001412f8095005a004c2e380250de61254383870b126a19ac2b386b50a3e081444245c78b8e034424a8499000a01bc0098011110e1fbc3b587f70fe608942e740d180e201b401680130052034437780270de6023c37d830b0c6e0ea438140d181a2171a4a3c5670d6a14722e3c02d0b8d2516154838092870894037806d12010346038806d002600a404780d10752250644387e30c6e1faa480c26b0fb717c42b486b70a4107ae0f5826a8b8b01bc0168013002217143ed86f309361c4a3edc5c70932125424d886b12021df22e2c02d0052171437780270de61c4c04783ad0615171601685c50b8f1f6c44345c58b8a171a49fc6330d7216b2068c08712610016002807100de01b4016802b00ca004c008802901a21c8c394893b0e76091c2398499092a1ce439b8735087224d433485730cea117c267873f127b14bc39e42478e3a1b5c3938247126f237c39742478e5a1b5c49b80630e6a24f40e887390c6e120425b8733089a04f433682710ad2091c2e687210446066a49ec6370e6604f413b493b8e5224e624d8526926f07240be81ad04dd24d621c8477089124ce0a583ab01a524c6007892f85060a14167492d848e018a495c66f0d4618d2494c1670496081a1a6c283050a0b943ef834d0595249e0e4816702f916c62b885b0831b18c4362869c81a300b4485809500e201b4009802901a206343b3489b913619aa492c1c900c506362c587750c6e0632068c09500e201bc03680650026004401480d0920f1a741ddc6c50cd506161dd891c81a306140688499092a241c3fb87f30b9e1ffc11185350f49241e443870f0e16173c38b82230a6a1b92480c87910e6173c111887f0a6a1eda068c90105060a1417287df0f7e0b3c16683a9069a07440688276920306144808887004a)) (q (ReplayFast.packedGroup 6 0x17ac2c945798bd615e2170c65705c1014632b80508013195c00446478cae1952301c6570c050d6635883588c8b1ac434045bd8d6216f22c7c6b10b1d17fe35885fe88831b0c220434d8d860d322abc6c30aad1906361868c8c5b1b0c32545e98d8617a22b7c6c10add17e6360864c81ff17e407f40838bf2020a00ac5f9002917462fc85d08c3b1ae430e460b8d72182a30cc6c50c3116ce36285b28af71b142bd45e38d8a178a315c6630c81183e331860e8b6f1a8c2db457f8d4615fa0adc6a302b518a635186a08c3f1a8c33d460d8d4618321e1c6c90785146635785188c3b1ab428c46198d561462252c685094916e634484a48b6f1a1c25245b38d061292220c66708810f0e32283c28b13191c1e143598c520d622c3c62d06b1160e315835886131874184457f8c3e0c22170c61905c1056e2dc815a8af716dc0ad40ff8b6603fa041c589010501e62c3807880a3160c028456f8af601422b0c57f00a100562b780148013158400445638ac60022076c22301d926360118990925f26144c648ab803622aa309c31f0c250c2e497830a8aeb00642ba497d893225f2454c477115119d61428674805707640154163803a058a050c01b0141059600e816486b309fc1ac44418502110219dc31906750a5e13d829689b70c7c26d44df863e137a205c31d0815102618e84088067006401942a7803e0a9a152c01f05490a8e00f82a2867b0c6419e40a580360292051c01b014500ee010803a86970c841a540b9804602e205bc023016d13ae19384ea82df00940b74417864a105a14dc283053513b619384ec88330c9420c4415864a1052157c285055d0aae14282aa89df0c9c27742ad850a0ab24d7c4cf01d526b6127827493570aa423449a9869e027c1ba42cf85520b3a2c0c58100a123c620482e111e2193a2abc5570011269e35d88b10899179e2fc85e68bc31b242f048cd8166080a2d1c6c91199156e06d80090ab6168a309c2e109b6184c3618690934b238435949a3816a080a104c023004a08224bfc7a912fd268618683150a19267e23d851c933b1214291499b880e101447945b58dfe0fec1c1413380a204cc2bd86c10b69266602b805504b91a5615483828b031a542c049938f5e1eec20087ac931b26344c9429d85060a724b0c34f12c214824cbc0a906fd26561a7835e808b080c10080ab0089264e2878511062a129c17a43c5878a0df2188c311061a0b2246bc4c911ad26461388277021a24924c7c24d0496018a4c6c283050a0b224c5c1cf124912ae2a98327095608040b584ea931302bc06949878c721aca4c2c3270642143a4c1c1cf00c526061a7837692ff1b94031497d83a625ee01b817c87fb0d541fe837292f3120428e4973807205f24b1c09506ed2586003835c922b138c234491188fa0a8415d83730c72181a30dc61b05c1237e1d385c88b3b167433186bd0a4122f61a7828d06c224ac22142cf80720b3a455c09b012e22d2443c15d0409205e1468962900302543f1c3fb07091ade38c8801001d19ae1c885288b3f038c0494599813e07d20a1c1c3028601422bec123085115c635c85988ad715c42cf41eb837a08440f54569873a14a22b3c57d00a11496297880103de212c38c88de86870a84085c43908b9038608580e083df14bc2b5881703de24e444041ef8a5e21bc0f7852f068624443eb41ef8a5e0d0c3eb85350f7614942398477090221dc43e891503dd09860b5826083df14bc1a187d70a6a1eec3c0821f100220ec0f7856b102e0d0426185210d6e15a42f8826303661442292c52f06861f5c400883b03de14d43dd87190fc621f42618781043e148c35a85670cd6221c45585250e7e2194454812f117a21dc48ac22904561e842d5c16b0401149629783430fae14d43dd87e310fa1e0410f8801107607bc2618719110e1cfc00788ab10ca149435a85670b5602243b0812107aa24040c880ee8fc714bc29286b50d6e159c2b4866b0be21a7c4b0852f06861f5c2b588170a6a1eec4548877092a1e0410f81bd04c613f411584c9122a1e821a1c52f0ad6205c38c8801110e1cfc437878106861e8449c8881041e1f8c2398499092a148c43e897b10ed1f8e2978535068621bc40087190f0215ac40b89391102221c39f87a1041e25dc41d85310fc607440e4887d09da120425b846b0a4625cc43b47e38a5e14d41a1886f10021c643f1856b102e24e444088870e7e1e841078977107607bc4b7817d04ee09bc01480370226041412e80c502a206c42cb88ab08d6143c2b384ad10ee223c4bc497782e209dc1378105035a09721a1c52f10021c6400780850f0221bc2b58817107607bc2988929040a080c0b5817502e2093443b84ef00c60d0c2938977110125ee35a84b70ace25e633588a892ef11dc287887d096e25d628e8973913622a24b8c513088925be187830d0a81259e1a78523000e0d7a2b5c52f10de14bc2b584850906220445f887c8ad714bc4b388810ad6149a4b6c333085118c631885670d6a148a4b5c0b3040925a6110885892cf0a3428e86b50ace18c2488c2110e7e14bc337c7191002221a2b5c28d0ad619ba30ac61505c1216609082648cdf14bc44084730e32200400781750c62221c04285670e7e081435a87a1041e148a318c6310cd624322b5c4730a5e14a442c828d122219bc2b5863506ca) (q (ReplayFast.packedGroup 6 0x9a2257c4af13b5290e14582ba93271b2c1dd84489243144c22e46eb86721baa352c513089506ae2888507035613ba281c29f06f1034606888bf0f69034606887a30a0606f43b2450392721e9c49287b308fa29343d7833301a21e8c3d889210e4204bc52185030d3a1a941dd8661084e14942a1899311f21eac3f788170e8a12b45254a43924a1ecc2678524924324943d9852912721e9c23e8a4d0f5e0ccc46483990f561eb4150834f12421492492c4930a4d244625b84fc832722b41af40d18a4e29440c987ad1222290c25688bf0f6a149c2398a4d0f5e126c3d887a708720ccc1508525099e1804068845c9223064c52689110a4e126c1d885289223064c3d68529074a1eac1a783ad0f4e149c52687af092e124c3d887b50f660a3419989110a5e264a3ddc45d0dcb19e43668a2e8327064c4a787208327149c2398a4d0f5e1ea437284970936124c3d887b50f4e1ecc47c833308721eac1468a570e8a295452584ad088616fc34f86010f76064c0a7892494971ea42a083e707f2292a52bc333088f048c1ea8446944b2954512898f124b04d4492826e94ab0504527c1cf04ed29362938a4d095a11cc33587ad0ad21eac3d884930f6622f45274a5392560d72528c4930f6522f621c88bc949f126c3d34a4d8f521504299853107de1b0a525c5310d85290e2a085311485292604585ae94871ea41f28a42948f048c05f4a45812a0fec1bf4a4387ea1b0a520c2670a0a18a42f94a3f87160df20e5c1d3039528d62398a35092e21ec24d8493102a21d443684f50cd6215a27ac28d08720a8445e85f70c5e18d4460860d08ba13d415d4a3d837a1dfa51dc2250efd0b2e14382ca947305744a84a37854617fc30a4a3590c6048c1ea8497093621ec40a886d0666111e22389548e97040c05b42d3868e0b4a0b6c98f0402080c0b6874a9467076c0ee8556946315c432f4a2f8802151a516c4430a260d7224fc215042e127c06d85a70c3523f647e842094572174335885094531d04513c0890ca9176e11c81d91296176c2cc4a25931e09c2511c5bf089928863ac8a1f8112198a50ec9a50a95286e04486869433077c21e8618942f07841a98618846f076404d8236942b185421e88b293bf0d344fe89df11e5284e04d80be8d1f08e42a442e185c21a3a26bc4d70a9128462668548941f093c10147558dde1d52506c02b0f01282e13f827b06b9282641287ed0e0a23ca45cc8b904c52776265845c93af09dc4eb8270846f08dc0fa44b5939a277425a834c940f093c1004a05906e00343414a03825e0992346c81b0d192806417800d001d1dae434882709861daa4ffc095040527f6120823f0acd27ee04485ae8d8b1cb429885330d8927e609384288fd714143f583390acd27de110812904c927d60cf854893e70f3421249f18036006406149ef85f60be41b249ed86320c74213464986be0c041b043dd93ce15bc2c086490ca610241a785f706be0c041ee43c386a203641e889e7078527ae4f3840893d309fc13d836081f7046407d80be93cf0d441dc835e93cb0c7c18e854693c709fc14085a29393100c4e447eb8a0a13f419787ea93c308ec4efc4d30a9127764e6844d05260d3247fc22b03b209942f685d90bc2238401581f3042a085c4ec854b0a92025c04d81a302ae0efc06d816511fe16924edc4b50c29276611787e693af093430847ef82460f5419987ee93ab087c3bf49d381121a0a4e8c4cf0a8d273e21384f90a992736257843b0889272e1a883cd06bd272611e854a938f20cc2a084c1098614cc35c49c591ce13f24e1c22f12d126f642e89bd10a127061e8835e8df71f1437d49bf8f960e443e449bd869e22d24ddc01b003203024dcc233046a15824dbc3bb0c1126d64aa828d0c6a22c422449b38ce611224d8c22f129526461008205021a02e604280b892271e3c006868891a3241c27e47ef8fde140a45ac3d506bd06be234846d035e13b23ffc54711a20dca3fdc1ab09d51fde1e683d30c351fce19a832b0f7d1fbe352866108511fae266834c8fcf133c2a447df8ac217fc15247dd887211823dfc3ff080623ca3c4c76f0ef6130c364476b801a195a381c35306bd1bee006867a8def12dc4ae46ef81121a12375c32f11e51b2600686548d8b003447b46c3801a16ba360c00d0db51ae600686808d6305fc45a428f851e0d922eec5dd0c560dda2c2c31b0b0a0a9a357c1bd0a091ab63558741043e1d12355c221044a1d92351c2790c9622d2350c3ff0802186c2af85830ac610f42d1468d801a1a1a007c70f001d1a1638186848d071c5c34146818e261a02344c6e30f1119ee374867a8d0f1bec48946678dfe199a331c70b0cc5195e38386568cab1b7c32a4675864619d217ac6f705e9192e37a864a8bd7005c2f54285804e0a1213cc6ed04f10abe19182ae85570c8c15542ad86460ab2326c6f70c990a9e18d82a6854b0c6c15242a386360a8a153c27d054d0a9613e82a4854709f415142f58dde0bd2006c00d05e9003e3fb800e8d0b1fac00746838ffe003a340c7fb001d19ee3df800e8ccf1f9c00746638fe6003a32bc7ef001d19563b5800e8c9b1f7c007464b8fba003a2f5c6eb001d0bbe177800e850b0a14007427984f2003a172c2e5001d0a0e141800e8ac717ac2b145d78bd6175a2e1c5eb0b85169e2f585a68b27) (ReplayFast.packedGroup 6 0x25d623b897495f71ad41dd88a8952f0744297826f152e2be610280850c99279624789e486c7120c19983629347219c4d1885a95ef0e9c1c882aa95eb257424185bf0d3e0ccc27d4af38a3e21ca468c8d11551224e1a7889295e314f429d84ec95df0eec49a4aed913624d23ebc7cb0fa21f043eb87bb0f9d2bae11c81f291a3133c468430f8a1e0c3c2844ae9851a2a42573c4c31225037e06f80f295cb13042a04ae38a9606942a34ae181161a2256ec1d104ed2b6e260891293c721bc11887968d43278c35048ff841623fa49ec27d12792b4e29d85370a721b0a4f2c323064e11ba350c31d0d41277e4f289de87bb0c741ee4ac984f62b4a3f9c31d0fe5298e18f8a628dd70c64375499b863a266a351c5eb0d451efe18e87be927b0c7449e44f588fa13d21a1c4750685205e23c8816895702ec2554585803e1612551c09114351dbe04689428d931dbc36446c38f521b0a35cc8330d712a6629e8a988ceb009c33a42af804e0aba156c02705591ede06887b694d30ea416949dd86a20d4c2b186050c360a8c4ee4a6794ce0d8252ac49b00720c2a523c669089118265348608946f027c52348b7916e02fa4d1c80d0f76213a490c639118224841bb4993851a0d82163c385058e0dfa48fc16b092a247a49ec40107fe28da0dbc4b7036e13f2477c6790d9a1f9a3d0cacd11dd0aae01382aa8c77263c4d1806289d71f9c21c8992895722fc0bc893915921e8456e8925127a295455184eb06661eec31d88f90956111c55a8adb0416022433d4aa388fa19ac31d8343154615a42554aa3851a2a8a3ddc47d099e1eea56fc92b12b92b763cd820b0fa12b6e3a1820b0e8d1f7623c87dc95b302cc1c24ad7866a04c42144ad5866a109a569c28b05222292568c43908f20a34538841508912b3e146844895970a84146847908722a8c2304ac7840a04341004aa38cee2a0e45685f694ab1f3410587969483129c28849d58a222a942874179917e05e44c1c52f10f524f63e7820b0f3115ee0ec843902be0604230857b0ced14661bb862b0a3112962658183094905e60bc852f10d905e629781788c771f24105879289d71e5410587ca89571e4410587c684ab05d4102417982f2149c4928529127a24e440a88750faa2b2c12a842b82ea080212ac22904aa03444ea842b10ae05d4102846581661a0a215c47302ea08143bf8095054206f425b841310c60e744248817130210563158670882704bc1998a4082f3149c49e81790a5e1c5c41b814f14aa1d7c51a837b90920726045868282f313c40bc893d12720dec0e4826e86f713c449282090a4e11cc2a185250a6e14e440a88750f3e13ac2a983fb0efe12dc1bd88570542027c1bc863b0776205c4248569082a041c138437b906e14a4293838b082621240318a35039e1d7c5418274841314bc38b4179849e08241278ac709560c94293842b06f62a0c0bc8274885714a4563824f09560c942158411130626b21bdc24f08ca12ac192837a88cb015c02e81c915450dee127852709560dec0bcc1cf02f2018c087820686f7093c25585290a4e09d4532837b08c92b36011802504092b2e3cf820b0fa92b263e0820b0f152b1e0b3825704012b16045800e958711e421c828d0b7e112246bc16b0409136615489ab11ae0df2119c23309b215220c9c12907aa064a560c08b0d6d2afe11c894a957b2aa442d4abb924a288255cc65701121d5a55bc22911f52ad63a180890d11234e189829c8dcb0d3c20086e5099e05744694ab38f8e06f43b84ab18f9e06f43bc4aaf86d2022c14147a18fae082c3d04aad848609ba1edc40107aa048c1ed4aab93fa159c201854a955310e423a84448327064c2124aa7880218e4470863303d2252a552c4a709dd2a8e0a882748dcb133c3728aa083f7076411c81fa954310e423a845e953f0a74164474f837a1c72360c74f0d81294e529895c8f770a8420087bb0a261ffa54ec8330986130435c4a9b892a0aa42374a998a6a14fc5024a9780be018412e4a958446085a549c02307092a461b0851308852a3e28a889e879f0f3c1ff8424951b0ccc2104a1588762852545c1cf0392263c03180ab040d2a261e783ff08412276256889c950f0a343184a8382822a1a53cc4e108d525de4bb89fb0d5925de06887b712ee1ecc23b87b092ef1e8c3dc8a7902d614bc4bb4a798f462a0c35f856b08e603443db85af0f6212043da808703a21c840be8277005229e2543c13500c52a161a3850e9507034429087b6950304fc13b406d80e201b42134a7f8932143a53ec499125d29ee01b82cc94f3044c0624a77836605f2135c12f04d5166e458859a94eb145c1bb48fb8a9623ec2124a7387162962538c09f054226024e2c9c50a9129be36583bb088529b63f384cf138929ae47087e6936f110c4db82ba94d322b41ae4463899e118a533c61f0c69119629b8539040210542a98465092e13aa532c10304050dee1bd820294c7134c26688f294c30ccc23e86008327064c32e4395872a1722231c7e711ba118a068c0d10f71297e23a84cf021526be23a89ae8687133c1a14a5d854a0ff252dc333084d29661c0837d021e021405b44f989f21522528c8eb084d0f6e45a83db0849234e100820504520254469854c949b124c2954a4b87b60d724edc34f06e5181e15d845d1182181a0dcc2330372)))) (q (q (ReplayFast.packedGroup 6 0x1acc4708935052615243f38b0709aa12fc57fc131037609a24d3c071085112fe450893505260b8617084be920f0f94483411d823a269a576c01b003a07e2567c00d11d9299e0398a66954313240ae846e92a31484393c6b311c2252a372c585148518363bb828d0ed90b2e118822f0f050afe4a0828d15d90116022866e81970ca41654045819614a447480cb0dca008401a808f057e2b3c0b58045158e2bfc03142bf810e032c3728039055a257c014872710c2217441f880b109a216c23b82a1051a147415f860d0d751c9e01c8aa08dcb032c043808f0dca1c9c24a828511a91c9e0438685159e0aac46a8473010e189c33389510d661472372cb150196021c58c82af16361a1458684010dca21cc433884310e22c5c4bc46e588022c443728847108a267c39386b28dcb1b9443c888f0a3a1acc47089b10f6a14d443d4b1190d621a4588899e963712641854b19850a257a58bc6bd0cc2238c58b4b15810e1a1406582ad12be2c5258bc08d0eb12c560438aa18cce1a043318657154223b2587c497161d2c063198b0096271474588c9a513a1064e23f82a103250e361c6851c961f072c0be4a3988fe28e2580c3790542201a550c47714730a8420081938a3a064c359432196021de20c9c6390642064a393c4cf118223845508a390e4d2c063b9876d0f761dea567c0af07022b0e043828494cf01dc21349f3865210a2472c3ff13e516ee30e85e4875f10e423c8ace819719bc58080cb07320eb41d285bb10ba2134405883f075e08140ae8acb10b51f5e1a7828d14ce0d0a2ddc0cb075a2c0447285bb117e1f5a2ddc401074a16ec4218663011a029c3ac820302520f5455b45bb874a0eb404685bb100e1eec525c8bf108916ee1d68399149614d445f80d10b7626c437286cd15862042472c3991619206e3dd88448b77268c43443af814e1a12065c0cb0d8d058e2ab85bb02c5064e470881a819723a40658192871b198435e41938c4e2c041c683af074623944288401011a064a472c38d11ca1004586c0870ccd23961d188e50a3a11dc0468193109d239635e8661011a23940c9c0870db61a1c1a7819291cb20f44718752875f0e3404783ae871b2c041c6839704060ab404687e304522394421880708fe287428e48e591ca1d64585c12907aa23ea472c54b0da21b3433088db0a3a11fc472481b8c7223041b985130a96206c230494988fe2522584c633130f261c2904b078a9208cc26a87be8317062c222494992921b3213fc087011e1a1a13ec27d04fe1f942008372960b20bc3b94b038036007c1bc4b01959a05ac1028201158e02bc05380cf13ae11ac0d882f109d92bfe0d8846a95fb215c417884892a323840b5895112952b560938ad495f3045409285608c07180c2e04a998802276a3efc31b0fbd2a2e00d801f13021bf24aac8ad12a92a1608e842494a3029c3404a4b88020d3c3af881510da04a41ea828d14961092512c6f70ce215b41b049f782d6123c23648cf93ee233c4d849f987ea27e212cc0ab04b11ea60b587a8828f051c09c8062922b24543ae49f9801a23da26fc00d0cad002626f80090d2d275e0e58896931f08a426483fb0aa5142e469850a931b124c24d82ac8ceb1264542446b88e219d4235498b891e138c237491b87ce0fe4489491587ce0fe435c490787ea20da465c8cb10d2121440848cb890e1204406483b801a199a41bc00d0d0920ce17a800d050520ae0068662904f123448a48238046009c1c0481f907e0fcc3a8481b82ba08a4103426b837a09aa402c12f14a2099202fc05f13151ea602f8a8a8c77017c31d478f80be28920b6c05f02d9072e02f81ca8c23017c4eb400d80be0032275c05f131d053e02f814e864f017c4c6404580be0112192c05f0c21052602f81488647017c465424580be0912031c05f00c504de02f813685f70f941fa86b88103020406d891b0149018621282fb084d017e030883300be27e428e42eb94e2190c31f85df0c3e166428a845c85c7205c48384fa80c32a643d482eb103e0e542938805104e11cc171832700c21e3a175c925105620dc17588270a4e126c40287bb104613d42b4881a85c70bac41b892510560c8c1928a3f10360a34275405f85c62c0402f8833106e1acc46082eb124a20ac41d878f0a4e209c24d8a5f100a0a84030881e90770bac02f8833106e249441584cf0d6623843474837907620da4fccafd05d507ae09781ea859b0a1c16645b7899a16da02fc83700be20ee297883a8e5b0ce44fc464d841e1662030c323064a2b64326405f85d61cb411486b311c2017c3c787e7105605ac57c405f80be1cb42a1806103c6097454cc2e315311cb639688370a6a1ea2396caff0f1e1acc2ec8323064a07641938b030e5a083c2cc81f5103e02541c24b03810e1932580ca990f512bfe17588370a5e20ec2d5882b099e1acc460820102ba2a844134afd8902209a575c3431186205a193c325064e08a411c855310752a5e2c987f6905f1004319450d869e10040c94321812a0de2175c32706420bac417850d0a0d27963ed82628a1b0bac4178321064e05ec28649a7826215924c2c28d126923160ec8aea8f8b0a344d3852285db0eec40b42eb905e0bac0ba817113090bae17682e3098e20bc4f2882b05d60bb43b58535152e2be43c787c5095a22fc41984771189) (ReplayFast.packedGroup 6 0xc45685710cc203bc1b280c511ca2a142148303007a107615c866f067507163be8067808e04a40978211117614842ce86b30d7e1af447088af0cc209a40e2841d00ce08940de875a883b23941ea83d30e9212fc3ad41c5825204bc10885210d7a198447286bf115e09a435988e1163a1ad41dd856b0b3a22ec02381c5044a063c0da81bb0e9210743ab8b2f023b047421d854b088a100c24289ce823b0f4c3df811c883b13c410885210d66238435e86610d7e22bc35a8a0b12aa1d5a0e2c129025e08442ce804700ce0f543a040478252011c591812f042222ec290859d0d661afc35e88e1115e198413488e5038a0f2c1e985350a8214cc298841d037a087c3da441d8f121da425f41c5825e084429086bf115e09a445d8067037a087c29a87b480cf084429086bd0cc204bc54286bf115e1acc4708b1d0389011e094804704222c8a023c129083a1df402386d3115e2872023c6a5083a1df443587f910620f341e98129025e167427880e3008a2264409854b1296152420186230bda17bc2f885e10b9615c44a18047037614d43db821f00ce12743fb86130b2610e450b849f03b2256e052895a80cf066c03380c48c472bfc31148998efa04bc15883b50a96252c1fd885506fe22642f88a1d965a280a44cc0950ae202fa20ec6a507a604a4097859d1176148435986bf0d6a2384457856b07762c74134841d11322bfc10f818f036a152c2018549143a2b5c3df4a1d89422c7c4e7c44b052a15d40624899825e09a458e859d09e2226220ec129025e148435f88af04d21acc47086b5077622ec35283cd07a6167427889cf15fe087c0c781b5143a107459a8ad785022b5a59ac5490802100c58e8b0711e616142508b1f051a12144db4a1d943a148256bc27b08961fb24e7c12f0a421afc45782690d66238458e856b0b3a22662a585490806067c44c806f01891a9609486a50da62b5c36646a582521a9459a812f09e223945428429139e17bc2f888ad0ae2236c29089ef0ff22c74097859d06762cde03880c4939f04bc2ce84f11406273c505c131025e10a454288e5163a148435a88ad141627bc19d46a582521a9459ac6650cbe2b5e45788db140614844e7cb2d0ef91a9658e8129025e167407188e5150a10a41958ad70ff2273c2f685ef0be21784456877d0a6a1edc10f886b0e060a341ae86a50a2e127a4e7c12f163a280c4e78b2d843e2cae29a87b695af2b5c5428b1d09e222ec29086bf0d6a22bc4aa826913ea087c58fc5350f6127d64fa8898939f2a140e249439026152c311c40110aa1fe42a48b070992250c43942fd85f20bf4352433b8676188c310834d09ae15ba4a1c48d13551676388859d13e112fe13481c1139d0b8648e80c5002615e20c8c8bb11ca228425f818f084e153424e82e08253011439981910e7622fc4a189390e721c6c394812907aa25b432e88ad12b21cd20c8cb1f008a1ccc106871f0ede1c6c1ea819104522cb20c8c71d11ee1dbc39a871b02520894286873112d605ac39b84770a3a1afc35a88af0b620eec13380ef032222a258fc045163e1ce445f8b2a96670fe4598c4c30a812cae02287330e762cac59885210d6a22b435988e10bb21b54392872b06be145c1a787350a9615243988955097e13243948737153605740b581f30e3d2cbe29086b311c212fc2a54b1f808a1ccc5978b1f16630f544a34b2f845208c438f8b2d8406021447b4b1f963e011439986d50e4a1dbc38d812916160ffc20184010e620e54394896d0cb6199432e88e1115e22b4134836503820a2458b4b1f808a1ccc36a87250e76148435986bf11c222bc5958b1f07a60f343378aff0e392cae11785350e412c7e39d85210d7a198435a88ad0d7e22bc35988e10daa1c9409889cb06ca19bc14987348e9f1d3c1314625899a18522bcc3650852031403889ef05720cec01985790c4919be2a4866f0a95030e03680c281d300f407440df87ce037a58ac29306c928fe1e9832f0851273e1348b170806273a337c40314c516ce4798a63087616ca0e2c1c50a91161e1ff854a808b19bc02286c68ac71214336452b8ac6161a14dc107082d01160478044821f14ac1ca8a3f0702043c20b82e707ca0a6c1b446a58b7e00b4352835c94db021c3414045808a1732295c98d0a55011602288e894ab12dc53646af890612dc19986ae808b01140438285162a0eb452a4b15810e23b445f86550cae0d8c00740458b9a0114474410b88ee042a022c045164a02ec31385210d6a22b458f8b1507aa2c86043808d0db52c5611885210d6623842ec8aed0d7a198435a88ad0d7e22bc58a4b1f811a2c8258ac131150a07cc58f81f4950b100c54241c584d210a40cf81c4823b0f4c2a68b1d0fee184c08e8b14826304c4134807708512ca6242851d12aa1ad2593c4850a392c96106862691d706f44b688eb04cd2c8e04486809643145c043835f07aa1b6a58fcb1d06be028c2a485910346160258ec31f063a15321b1c4b7037a0d8c37b4045808a2c4245dc8bb0a412c6e094822504c92a362008a8c948b29142a54b1986261312198c6eb09b6184c34c83310ac90b8617e82e08c13120c146860905752c5e5318548962b273c13440a3869e0d4c0514b11810e1a222eac6290fd513e6260868c838b01dc02884f90baa071225fc3ff0a421ad41dd86bf115e)) (q (ReplayFast.packedGroup 6 0x526089814904ce05a453b42e9803600dc0c7829d0756293214ec71f041a249439d418f806e0bf40c7841d053a1e641068872853b127c14e801b0a860d6c28681ab08c90a7643c820d0f3506ae01c8499068e29a4469829d05d206aa286cb250f3a14343cb449f964a133c278879d0f2e222c3f386cf0c52096c3b144658f160834409441d88ca063a176c25b096e0bb434e418f806e0bf438f8737041a1cec49c8729117e1ce45358669031e1c7212dc1bd1221091e23c886a8197230444387dc806f00dc00d854304be091c24f8233019605ac5668201158e11ac0d8825b00c600d44eb8af08197097c00d841d0466203c1578851075200e42ab8867111a21c428e86b50d7622b43148779156217dc25b80cb0a0910762ce816b040a029c20e86808b3b21cc40783ab0b91127e24f82b10036150c12f8233055616740b58201158e11ac23681b1091e2bc412d459d90ce21442c8c28d090a147454186b4893f006c4a6887302d629441024247806e127c12385908b271f9c4d2899e8b23006c313844f04660abc48583a90072021c2ab888f0a3a1ad41dd86570b1b19540078571896e22a2119cac3046506ee1128125037512fe22782af10da205423b83a9007214742ab86b314d621ea123c44f006e0bf400d82b1055a15c405082338726257a050c47f0a3a1acc31c81e3151612fc0c98407080a0a841a7847f0a3a1acc31c837711c22c7435e860f0d6a0eec2a4823309aa0a8423f89850fda195c03f8247014106ee0dd8266897f11fc28e86b5077612fa2b8c49f0c4e00da123c58d0b220d342c08289048d155e24c890e897f2614427449f806e11964a6801a806f00dc169c737017305ac5638205097e02e2166c48102ef147435a83bb0ded00de39a801b08ca1cec24f873908ee10e4286872909320d1c0bb838f159a12fc0ae8167006e0b44169829f050e1184577867682ef006c232873b093e1ce42868729068e126423b844f055e147435986b511820eec0bb897d159a080456381cb00c606c42874177893210e40ae845f0992141c28784ad02ee0b34221449f8e761c7423d8735032306f40c84037871e00dc24f88f68a1b11dc14685ce897f25ac47b449f80c6103c0684465803622fc49c87390e52107439b866b0e3a1cc439a84b715d510762498a4d15ee23521b1c08501250cee588871e85fb08bc10c80870b5e021c29a868284331c8429a873c832312dc468418f8dee1cd200dc54306b6097c023801b10c506262518612808f150c12f835b0036011c49c88bf102a21ec43683630efd0346059837e808f006c06880468253047439e40d181a20476108887e81a3011439e4047808a006c0238229046221fc3cf85210d6618e403789ff15f901be2328202808f1dfc39e812f0b3a1ff441a887f0a4222ec35986bf0d6a1af447088af0ad60eec3308aff04d223940de81b5031e011c43681910239011e505895510d9006e094801b008e01bc0908131117e249442f877510ba06f4112826714d617b2052c4090c8e1702040c8b704d1011e00d88610252084429086bf115e01bc4e1804680df006c3aa40478a6a1eba00dc129008a011c03784ab0102038c0498085040608a458583fb063a0ffc200853501a2062400d88bf1272249405288528037088409783d5046a06f447582670bda17bc2f885f511c2000c45685710cc227840778365147e00fc01e827b0cde15d400d80bc831324e44928773014b0ab456c4081945214d4068841d043e08bc09781bd04ce17b447089d9157501be023812900de04c4097808107aa2c6c25f8188810304bc29a80d1043e09942f685ef0be217d42f088e1115a15c43308b1d1392252c472833b03c602fc04082170432145c0f0818305fa0d7c54b80a4867704bc10f82650bea198447285f10ae227c42f688e10a92252c4e48b1d0bc2176424f833b03b200ac4628215042e068c0c1809701b603142d285a70b0212fc01887f70fca0e543ec433b8f3614cc2988ae70675127e097821f11fe2ad220ec8bf093e003a0c4c5f50cc204bc11a818880df011c0378131845e14d4068406f8252011c098806e85fb1d24044827882630f54514406f825e107425f806f05fa04c225fc5f10bea15c433089a70189107629a80d1025e10744e18a28893f02243ad441d91f6100c2fa866103110cee3a1891b0a810bf651880c4846b100c47d4189885223942f685ef0be22384456857113e22c74062836513de09ec20e40478252011c117818904222caa0c4c04703120f541178535038b27ec3a241898252011c1178b2b025e167429086bf0d7a15ac3308429166e04bc29086bd0cc2109420089ed0d6a22b438186bf0ad608d411889b90b1e256a06ec2bd058611fc15340678a6a1d92023c129025e011c03388310ff21c443ae83d5038a082c3ce86810efa01fc112886b0a1a21544b5815d02d621cc21c80dd0da61b2c36886cf115e16c4456866104ce03bc1af8a85036a06ec01f81890a2e159c0ad855681bb08941ea80dd04ce17bc2fa8003115a1984077836511c60c0c01e8b0681bb08941ea81bb01ba199432e85b1115a03bc1b28303160e23ea06ec1bb037a08941ea88e511c62a1421483fb15b20ab4158833b00820bf406e41c5808e019c3ae83d502521c443fc8831025e07141128b1b0bda17bc2f885f511c2) (q (ReplayFast.packedGroup 6 0x29431040fb83f2029407d88468197188442340a5819607e42a18569021e22fc0658ac503f2032c2b48131014a14d43db81571012202c4d8812f0da622bc3b6821f037a099a0abc5690556097c20984ab0642113c2f782210676055c427422184be12ac55a85db01221d4a0abc333025e0cec1108969103a1f9437e8793100a17b42fa815707fe238433082a70a9222442ff86248bdf124c12f84ab109a1e5406885ed12d21d52209c2ab0642124c46a432193460c84241821f096e06f452a841310b9032e09880a50bde22fc06587de82af0764241833312d208842f685f1100a17642f088e10c160ffc462802b042a152415d809702ae133456440cb84be032c420883f108a1dc45518483156612dc3a88225082517be098866b124a1f74065883d1082210c2f78a4a8fbf201c04088108fbb032c4034131826207e2190c3210ee907e60fc887e8c43022c340433d8ade188419e47d7887e1172311c09f0bb218e431142c184be12aa00fc15d135d006600f80190581196647085d9148a00aa0fcc1c903f1188e53a85988bbf022c36d41f981962122068c09f0bb2034455081f88a9b130c56d42d989861b12052c0a50a9a0b642a688c9014a17342a6c0a50a861cbc39d83a10e521cf445f85690e722494399810f0e6e1eec398450d814e199a232c2330df90dc6536873c84c3007c00e84608147028c2d141ff838a17b40dd826504c604540da856500a2196434c85c103fe1b4c2ef85e7093d07fe2a4854b09b60b7c25184a1081208541a785ba838b07642ec85e111c2231410a85490346128c24f84db0b861a6207dc08108c90296065808110f2006c0c7887e8103020413080fb014a064611781c481f7098404081ff0422148435f88af0242270c3b286ab12a502960ff82110a421afc2b589bb03fe084429086bf115e188c35988e10d6a22b42b5801b083603ea040c0cb0f5e0dc4227819106d60204065879d0036106c11881ff041609843db81d912d208842f685d90bc2238411b821713c2152c06c80a5093d0dc604080cb0f3a21cc0ff820b09e209843db89d90da622bc44441918102032c3ce81ff041606442788855013e14d43db802b0bb217b444442618a6a0642068c8e10a9102060ff80cb03222c8c3ae81210fae1df40de811d0036020413488550bda23842868873099e15341fd868115b203441c782ac810307fc0c880cb0fae1df40de8121044a020413485ed118223841b8826110e50dc6267854d06e2297c43547d7845e2caa0c8c4f103211ebe591875c893f076424f88c48e9f238407bc0f70a9507fe3a781ff16411d3e0ff89468d830d3c4ee447d82ea11f22d3c4850f89129625884a4859f1254167447d82d6169a00ac29100290cc618f833085c711f4171410f8716043a140c28114290cee11788ce859f0e5c167425b803e1f7a10cc3eb120d07fe0ff8225120907fe0ff821901960cec313811d04b60474290433b81960bac39d41ff843207fc19d8677844a039219dc21903fe032c08e86270a3e096e35f88af04c606f407241ff83fe0474065873b0a3e1afc457874e843308c419d825b045e08a408e82190b56039404386570cc60a7625b88a084b7032c0dcc6270e7503ee2a580fb05390646065887f023a199429086b5115a1afc2b588af0d66238443d88350e2a19dc0c8879f04b60474311801b0836048435281b9013e026c2c0865313d6152a12dc11d0a421afc45786230ad6006c20d825b0232284a12dc5210d6a22b435988e10539064643d86650cee032c43f811d0a421afc2b5825b10ea05ac10280950d4a28f4065887f023a148435f88af04d2046431186b5115a1acc470801b0a96106c2a487150321096e43d80cb10fe047429086bb0c52096a352c121017d19de065887f023a148435d8629045208c43cf85ab10ea096e267847b04b61dfa332c87b0e7a199451d866f811a1d7a332c665019621fc08e85210d7e22bc51e82628ccb1cf4065887f023a08a4118879f0b56148443a86bb08f618a42d58875099e039412dc25b10d9188e09581c104d1184e3f3843914dd0bae2408734853b15242a5819189a60f72065c0cb124a219c0c888bf10d1064626780cb003604742a1866b11be213c40682a108fa253439a829d0f2e278c17540cb8036032c30988bf0321184e49288df101d020609080808323006c492819110e10bb64568956832319ac4928851069e0a3451287788197184c45f801b0cd6006c065819111be1e2c40884cf08ea08c42a486cf0c52096c3b6419181960bb456887d70f35032e00d88df0a4e11cc065881103221db2065c52708e60bb41a7828d0872032c52342ed90a6133c17646138c26006a176c2ed0ee5184e45f88df129a1ca439c84cf05da1c72065c2a10c72258c06542ed88fa0bb22f7c7e711ba0d0a2e7c5310a661b022e5c81d069e0c6c18f831d0ffd17264e9875e893f0854174c15702c909ee13d82810885047600d803704220ba408e818f093d169e0b381710b4b143c28884c109dd127e17480370422082c3ce8879093e1676439850d82d6107224fc2110efa06f443584b708ea2342232c18f10f1005601f802f002a26ca20ec205010a1a0208ec037023a0ba612f8037095602ec00d866b053b149c0ba8990831f271c1f783e30a621ae201bc037031e0a741748b251621) (ReplayFast.packedGroup 6 0x1acc35f88750bc223842d885a50376152407684d310e1090e12188cd0cc50cee3e78303108601bc17e432180de00da00dc7cf0642106c00d830310850c86292887485fb0bf439b42558606149c17e8a2101c6024c04282548607022c33142fd810e198a17dc20d0a410bd63858aae84d7083c23f82a104d50bce11e87d285bf060c2db40e187920382054c0a907010b664e3853105f50b4e10b821501aa035c35840c7818e02143a542c785ea00341418368858312ec0cd830308990ad611c8658854f197c46c429992721f02135c09f0c72188c490898f06f108f645f87d081ef08f407b821684d30f944fc423b89961f5a0d0c23b042a06842a4426385ce0bcc2634233811619ea116c92b12ad082e23b865683ff0cb419b8b1683f30764115864c83af022c32a41c582d6262a09bc87f117e21ea08ac52f0efe032c0e083a1117e14ec08a81c510f609ac2f98629026d07162b48862838301bc42440cb80de032a0c5ca8f03e903f629188c70c9901ce3c484c10ef501be0c5806f13a603f2037c07300de04aa0bcc3c7083101be03981ef00de05e451a8526824b0d243d2406f80e607bc03780bb024906f621c89b482430e1416382ac80df05e40c5812110fe01bc45d41b587a62c520d5c8370982217a0c8c76b098221a20bcc07303de17220a4c031005e055a09bc8150d5e21b2037c06f00e604ae0f7888282531214291889b15d101be05d806f031604960bc812880df01cc0f7806f0a76045207eca3b0ebd01be0c5806e81f3027c584406f80de08a409280fd026e148435f86b501f215ac4ff86a5161204ac0978190825704ac38a8149045a06aa095c12b038224020d5c8ad07b9064651e8900826f21ec07e81370ebe064435285950b2e24dc31c88ad0d7a26042fb8523053e0ad440a886d104e11dc43a413781fa08a409b8863025e148435f81910ad602fa09bc5370a72281443d8717026e0fec2a884110406025431986390d66148c23981cb061d064611489fe824b03f443f8229024903f63cf822b01f901be037818b80e607ba037c149045608a442b806f0f3d052629780fd8a761ee207cc0f901fa2c2209bc34507e204da092c125040104de2a9843309ce04da092c1750a4d04664c389da8103084410582c10f3901ce03985c900e6049402382110a421afc2b588af02421a941328095045208c4101879e80e7011c10885210d7e15ac4dd8125008e084429086bf115e14d40c5819104c6020400d86b311c209940398119083606ac0da86b5115a05220ddc1df030208520d5cb1d0dba27d20c5c535024a011c10885210d7e15ac45781210d4a099404a822904060b2a0a4c3dd0a95049609281490a6a1aaa0a4ca3b024b04943568125003602040a4818b0f6a087c3bd418b87e61504572853309861e2410f86c282930454092c5350b91045631b877e81cf00dc05cc5cd0e5d028e0238481037a22e428f403781721cd459080b9006e1dda050c53109bd00de05c81f905fa011c01b873501421e5c4368225010221a441287050836150c29a87b1038a113c05181ab12822032051c1d9044a00dc35986bf0bb22384457826304ca06d408a8af90b1e00ac462854908ae028a05cc0a105fa02e459082fd014202e433b818b05fa011c01b808101ce148435986bf0bb22384457812481cf08cc0dd818b05fa028405c803703f2106c073890b008e150c0d587db09320d1c1d4803905a2009c13181490366075a0e2c08103b207fa073c047006e0204242828d0a3e039c35986bf0d6a1af42ec88e1115e22b41dd860f15da2c740e241d783ae0f8c497423385fa028414c80b8838b09944ab82688377062c17e80a1017200dc0fc86650cde011c0dd847308ee12143bf81c50fb6011a0e2c22504c606cc43a881507520d1c01c855702fa29a4233850a837706ec3bf4125963a2bb41318265024a04544fa41bb808e147c35a86b311c22c742ec8aed07761afc4578081044a06ec1318265036a04542c080510ace194c34b85490ffa238420d854b07f6071426d82df087619b42048295069e28cc2d141c5930a205425f83a9132e1a0a0c5c2fd01422c4405cc08103f21c7c39c873d01721c6c1f980c985b2150205cc047006e020439e85210d6a0eec35f88af0d66178429a87210d561c740ec81c5042a10e423b818b04c5028605c8b210a86011c0fc803701720a9c040886905fa148435f88af0cee08cc13181b30192219c0d580a11019032646b80c9112d0a9e05c8371008e00dc17e81f90a420a9c59086bd0c1e1afc45786b311c21ad401b867704c609940d9811305a6242c0eb83a9068e0f8c53e42d3808e2c741dd88ad0102106c4ab846504d208cc1694269822a04941468485130a06d42c282bb13de0cf2073c6b5115a1afc457826304d2039c1b242d3851a2a0c3b942a781720a66040890281730dc417e81f90e6a020439c8047006e14d4390871d043e0a6428f86b30d7e1ad447088af0776152413184c9036602e439b89850cea1ca214cc47705a5099e4b588ec8443002c47b41f98a86097c022801b0e5d055e0f981f502c2057c455404782ae011c310418f8932141a0abc047108e006c0238847008e020443c818f03f104c61b4810f853220ca023c939008d03ee23a8612814b156c45983d70c29011e05280fb10c2011c06540fb81f6))))) (q (q (q (ReplayFast.packedGroup 6 0x23601780210046162c2c886f2800f001c593402f80161a1417a802f02921a1c04683d5025a0554012851d0d6a22b40ed89950dfd076e0058687072e1bcc146870682ab002c0a486870d0a02341ea822d0a36078c33d88850a421ad435e88ad0cc2238c1fd835f004e008c1a783850dfd04b600581490d0e1a1404683d5045a146c0f18027004604b433d88850a42258435e86ff0cc21f8c471412d801605243438685011a0f54012851d0d6a22b41dd835d0a2604b2012c025004211cc0be81d10571023600586db011a00ba0a4c08f005f002c01780df84121ada021c1ef0e2d00be116804303ba076c28b83030dfe088410785210d7a198435a88ad0d7e15ac35988e105ea002c34280df15c6152c12081ed01861a8c02d805900a6030401780130de60d841c4845281bf0c0c06f86fe80871c5c0058221045a083c29080430d0e0c0c37f86b311c214d42d781ef11ea037e1fd80271525010e02183030dfe01640138023070a082420b404383ea08b4110820f0a421afc457800b0d0a016402981490cf60554115826505ce016c02c8053001619543418b1b043e010c36d80df12fd08ae173822d001608c41158ad30d6d052602c8053029202440a8414980161a141168221041e14841db83030dfe0bd41c486f303ea1afc2b586b30bb2009401086ed0dea024436d80bf018a025c01786df0e0e121417c870f03a209b40be8229091e052400042f98d7a198435a83bb0dea005c25b8891050211120fac1f50a360884005868502461b6c17a833b076907d611081f5045a025c0058685025e1ba418186ff041e148435d86290d6a0eec45682f507121a1c012802100160be40be849509321c1c2c6800085f31b7c4e586f5002e06cc0e8870f06461c1c25b890d088a141417c829505010c8e240870683eb0884116820f0a421acc2ec832303e90cee1ad8aa28647002c3428221045204bc374811304e10c0e1168221041e148435f856b05ea002c342851b06d60ecc1ad8a3706050bf6152860302c904b62248706818704b406142f585fa08b417a8221041e148435a88ad0d7e15ac005868506461bfc11681e3004e2962191c22d001628dc4ca830285fb08b417a8221041e1484005868510461bfc35f856b0d6618e4116820f001628dc17e830395461b6a17ec9a9013e107a17dc20f0136046c49d42f58016023c3438685004e0094010802305ea034c089813f0db60f5417d851d08e605f40e8830b11950bee01380230d6a1af44568661132a16d421242f58016023c3438685045a146c0f18027004619ec44285210d6a1af44568661011a1b6c47183d507f626541c186fe85731c1c240870e845b2b3437141d580160c8434341a9836213ba07ac039015e03d44948146822f0ccc5448a8d08020f5c2138ad5022e069a066c147019a24a20d3ca630a8d03d61cb898881db09c413b81d50489006e1a480570932143c55281248003069c43a801b00021f3c023852f10ed00de1ad8036803700043e787b310ea006c42e80ed108601bc01bc03703dd03b600087cf01da1e6443a83eb04560764047873701ea1acc2ec864d10a20e1c17a40f581da1e6400082fb0f9d006e000801a80bb015c02e8150814b06fc0cd400190ce00044398779014a217451580f510e215a42948843074e203c084c22d0ded0296052887101eb000445f8872814b1de425b800110e60c0c4218a1f0eb2029449c880e814b2b7c4ac40018ef20bf40848a21024606a443a80ed0f32083c07a822910521fc438485350a821ecc29985310a4a0764111882b0a420bdc26186b30d7e1ad435e8871111a17642f088e10ad60eec330893b046e2a540dd81a10a9603144e683cf0572025c3df800101490ae60918425112210a41e7840306722c5a0d4c3cb05fa042443a80ed0f32083c07a82290fe21c2429985310a6a149441587b30a420fe40ec86b30eb2178447081230446068415c410990ea14d442e81090eb221d4076879905fa083c28d80f5045220a43f8870b0f66076411181a90646094443b833d0a8214cc298882b05ee130c438888d15e61acc35a85d90bc223841dd82370c9a085c2a589cd01b223c20d4c87501ea1c2c13b81a90676094c02f433b90ba03b412e811106760cf61f783e30a6220aa19dc4330a6614c44b7882a821321d407a80ed028a14d41f982770a8206a429985310a5e09744158109062e03ca15cc8fb08060ffc35986bd0bc2238433082150a9210a40c18330852f0f5410785210d661afc35a86bd11c215ac4568661018a02fc48e89cb084a0a9c15c80710136004c17c82970bf617e42b78555081608fc26b42a787aa15f207ac271144209bc0d387b310ea03b43cc852504720a9c0d9811310521fc4385870903a2017c0bd86630ef2219c43880f5027a149c04584b710ba21cc4218521111a0f5447d89c50d760ffc26985d4854f1c2c02f817b0272149c39b820f10e5090e1078520834f14d443a4187834e061a076c303067621d4385852f10ee03b44218a210cc60214494824304ab09dc138824d00bd090e428870b02260c8c42e89bd07aa00b601682a681db0cec07682430f6503b6510825510e60c0c421833b0e16198c466896b0452093412784eb0496017c0ba877904ee0194089814d00fa21741ea80ed13aa223a076c22310ee20a43f887090a3a) (ReplayFast.packedGroup 6 0x12641554435820a2992054c397015104c61cd813088370fac40f43b588360ed21d9c41b0765054620d81508763106c1d844178836105a02ec43500b910ce219805c886310c402e442f885e0172216c43700b905360a6805c827704ec02e413d827a01721f1c3e300b90f861f0805c883f10b402e414b829601721c3c38700b90e4e1c9805c871f0e3c02e43a9875201721a3c34700b9103e207805c8823104402e440d881a01721a2c34500b90fa61f4805c87df0fbc02e433f867e01721f6c3ed00b90fce1f9805c873f0e7c02e43eb87d601721d5c3ab00b90e461c8805c873b0e7402e4145828a01721cdc39b00b9104e18e831f0a5e151c41c43c7801a192a098c5310a6604c20eec2a903b90afe15f872a874f0e9c02e4367863e0c6c18c843908f20a34303433b887211e411543258c7223041b9851304550afe0378818855707444b9422b86360c7c22e408d864a023210cc2a914b106f6110833a800300041638039055504860b5897d00b20f7202ec05d02421f2c02388650a5e218a090c05d10c214a402e88611272086441f812107960174430880b0a4e11cc11581bd10b50a6e088827084330d9c090c6ef00ba2184431852f0a66149c10c83c70a52024c042822b093605ec1d882770536048210cc86300ba218442d85330a6220dc10c87750a520e944a783ad107e2134084880a8497092c09cc13900890866598885e81530aa4054405d8d8e01720d5c38905cd017602e87cb0e6601bc1e3883e80bb218c1e3883f0eaa038c36387330432217c0e8827704de0174082802f00fa216c3428085035614bc23e8204835700bc42f81d104de1e5410782bf0512144448484c30356052429f825c857f05bc15f897d1015086642d8219096e1dd210cc2190f2a1ccc10784810a461ad41dd88ad078e20fc3aa8a91052a0a4c38087e910421a144e6844500fe144c21e89c111490f1e045868484331dd4342885b010a12dc1f2897911362af2098c21902610ede14481d109820ab4284410d8376009a05bc0b7021a040c139424b845a09bc1258146864b0f7401a805885e3269428042558542260420a8816801f0224007400b8016095207ac00b01e9033600580cc81db002c07642ef80162aba172c00b161d0b4e00583c6828f002c0a342c780160eda02fc00b00bd0a0e005863a848b002c3c7416d801605b20e5c00b039508b60058610829f002c141411580160bba06fc00b1261018e00582f080b7002c1724059801613aa029c00b029d011600583248087002c122402f8016018a013c22305a5008e005825f004a23dc2a1804505ca0bbc178802301cd009600582e505de0bc43418027005e009435c402f804e146c01740278d0608440238026805f011c08a86b6804b148401280278a5e1ada012c6830d7e002c03788af05ca0bbc1788aa30db6270c29a86c28047106c1cf8219058d008624c834914f5005e1fd854e8017005c005802f00421a140128023093623b41998657082608b40f1805b00b2014c01380df099e1eec3338a7308a6010c17140df8016037a021c4b70ca900be00580210d0a009400b8023093623b4209805b00b2014c0178399074a199c22987bb0085104e00b822b0045005e00b87128353113c0d4401b889e006a0e2c44f0ff5048622781208003071400040d181a200021f8c44f0b490f9646b800087bb16ac00043c993ee00021e3c7a900010ede4eb8000859f0b3c000438388d600021b8c69500010d8648f8000867b16b4000433b89b20002191ca9b00010c0e4d58000835f06bc00042f994f2000217ac925000105b60b6800085cf2514000416982d20002154c2a900010ae62728000855f13a400042ad89c200020b5c16b00010a2624780008457124c0004221892a000210dc49100010826246800082df113c0b741f988e200020fac46f00010776236800083b711a400041d5889e22320aac44f111d05262718000825b113c15740dd889e13ba06dc44f0559023644b8000804b00943874023802e149c3894021802e1c4c33586ff0042005c2b487128043005c389800b0d0e00841d383ab044208b437980170e26249406d402180161a1c00b8713045a0084011808d0dd224cc46f852d04421bcc24980db80022b44383408d80161a1c00b871300de253436b402f802e14a43894025802e22fc389401780a6016c02c801708a6009404786d6804b014c02d8059004a08b41068521005e1bfc35985d903f2076a012c02f0dfe014c02d8059002e114c116800b0dd2009435985d9011e0884107809f0e2e14d40968524805f014c02d8059002e114c01783871045005e017802700460d6c04686ff002e01bc36b8393070610340ea8718802f002c017808d0dfe009c01180170d6e10341c240178dd20554017808d0dfe052411080250d7a183c35a88ad0d7e15ac35988e10bc217640ee802f08361bd4376822d041e1bfc01380170046076411b802b118a23d411c868f13d6025c1fd89e7034619443278653070617fc2d08581071e036c379821b0062128c062834d00ea0a2406e41dd80b6016402981db92fe14d438b4155805e023437f814906b6002c2cf41498042008c1c9855c811b0d6c005808d0cf60c840214025804a1472046c1490dae02343834149845a002c1078521013e1acc2ec871703de14d4096c02b0b5d)) (q (ReplayFast.packedGroup 6 0x28c05a8849032714c4299846f02321a3205ac0b50f220654423872f041e21044ce86b30bb2064c3e380a303a211dc21c87710fc209dc50d826f0ea208a40c38105002a1eac0a881d900ca055a0c9c0b50f220654423884108ee028c3b8820d0a461afc45785cd0e5e21240c9847084d710c4186805c8327097c29a85250a621eac165846d043e280a05ac8490a4a212413587c7032620f415880db032a028c0738471017614c405a83b508d902d61e285430a620e041be846d016a105a135c193107a0ac406d8195014608ac17f83b50d0e02141c0419383260c6a10ec52f1091064e10e82a1032a211c42084770872028c3b8826b077e1f1c59386b30d7e2304457845d109211c41088a390326106c2a2822510b10efe0ca8847043a28e417fc0a3050708b4141845284d7028c39780e704561f1a10ec195108e21043c8821d109602e415082b108ee083c04f899d0d6618e431189210a8a2c0210ec195108e1e4410e89410d6609ac05c421d8f220654423820f0171065645f80a3843a0c6c1df87c70146211c422884105ea11d43b884b7032a06cc137822909220b0419982fe892306540d9826f04521dc40df8a1b0ea20bd423a84b70df21f8408e8437107a1e440ec84910cd21134247880705220d0c02485e70cf91246460834305ff24e440342c18c02239c3f3419585ea133c3b88a1b0ea2088c23a84b70df21f8417f84ff0d361a9c34e88e10ba20eec0ca819b0582060c0bf803d09210bfe17a84cf08ea1dc425b82ff0d4e13f2247c49b074e14b217fc2f5099e1dc450d8751044612dc37c87e10ba206540cd818302fe0bfc035848f11c2124624887bf13a1124637c87e1023a114c41e82291336153a247c4cf08ea12dc34d84fc877f028c023831a8147028c10ec7ab030f14d4424410184de09c402f81010a7a061c10e41eb933e12dc57d40a3908207ac0518453077e014e129805300be053413b43bf908a114c21b879103b208a42408771109617343978a1b0ea2088c107851f0d6617642f088e10c9a08dc0d087e7077e152a21bc059029a002a1dfc1d9086e085c2e083bf0c8e1022246c0d701b2115a229c26f04e204f402f40a3908221143e385cd0e5e1dc410880a30a4a0702051c21f045e028a0f5c5cd03d50c6e292884883d72114420872f08a61d4442485250ee212040f587c70df21f8424684810a3a1acc47089e113921aec31485d90d6a12dc0ec823911ea2afc107802b0b2607cc1ff8097078e06fc18d80510b06170450c8164891b09143c841eb843e07aa229c72f0246211442084810ee21be43f0851d0d661ad435e86bb11c2198431488490a4a224425b89c913c20f3c1e381bf08a6060c1a64479827a05340174471909214cc2a0846f898613e2168c34705a111a624c846885e30bc43f3446d87c60fbc0114449829a04f4224446b873a14a2233c5c50ca504361d5852880930124086429780920a5a232c049095d009e024802688af012445241578092055a229c0490b650a06024828082670124099444780921b020a1c0490285104e0248aaa878f01243f54367809227f21a6c04911e50cfe02484b4867701242af432580920d3218fc0490c350c760248564863701242c043198092159a028c04900a10b76024856e85b7012430a42d580921582164c04911550afe02485748537083c4b34283829a0162011c6fb001a008a125c2290b2508ae125822c84371c74037876682f3074413740ad871e00e40a580d304ea02b402f413b85060164027c16704010136154838f0591012641a804f009204744188457009904761c8852882330fbc2a0404f867e1cac10d8049063e0c641e38831117e0e5447c882d1006209440c82e3088e12dc5144049903a086c08c804f023a20b402488310936200c3dd8464823b01244188497009f012429388308093207410d8049064a1acc026c51d0093086c16e82db05aa013c02680490455046610d881d05ba0b6c16a804f009a012418e831b023204743e1813b1062104c40c89db0c7e18e430f86b302f220b42298523045711dc504417984360b7416d82d5009e0134024847b045504ee10d82dd05b60b54027804d009214a41d3839d100620641b38a08823b0474418852907560e7415f411d84360c7418d8413103201bc1a7872b06e618fc31c861f0d66267c416833b10060d1c23383a9085e01741f1813b08d5046614d852f107220740bc87c30826206408e81188827086c09888031292104a0bcc52f02f10a6e2978839008e1f0c0bcc179020e0a6a192c31d06360c92235c21b08e611ec23b882d0322072c234c3470a21119e10d82dd05b60b54027804d009208ae115843914110cee10d82dd05b60b54027804d00920cec50444658a5e20e210dc21b05ea20c2229cadd029604f40a6872b008a083c13780590f19086e10d880308a62c9c22bc6b311c2104a229c2dd05b60b54027804d00922822227c08b00450cfe043864a82330c7418d811884370cfc418821b0a4d0cfe19f83c7863a0c7c18c85310a6614941e3841311fa209436683cb11b6150428e84c3090220b219fc31f063204c440c85310a6614942e583c705520e3c19f83ef0826150436784ad0626130c31482c9105a11cc27d4449805e011415c850e821b088c086429782460a5a21bc239093d058e00e81628557) (q (ReplayFast.packedGroup 6 0x25ea066c4990199033e2e1831e819b00e41d482d0815f036406a834c811b145410b4035811623b2005c087001600d413f808d0416171c32b858d130a0aac476400b82ce051c00540ab851612ec4db40a786aa146201ac627014e00d448540a7811a00e407a849b07420eb4096830a806b029c0578929006a051c06983990c4d029e0ac80a70d020564055816d019a033c0cc808d00be26b41d583a5012a065c0bd81790542260420a83ae8333017c17281fd04e9065e286815882db14a40b6417b90de1eec434416d94a205664948147006a034c31383a502b20eaa01ac173006a01641034159917e24a40a3816d040a05740ac41799036212a0b6c9ad02f6149a0acc12b011a0ac458687bb02b1009e0dd802682b320444228acb10d1050e01c83a901a504ce393851c811b0b4c046816b02da015c1ee8087125a093c03184ed070500de0378036822f0fbc1f18a0081f30e6c1a3842c81871d7c2ac871b013e083c29086b30bb200ac03ac5350e8901b61a3850680d3083c07c405180a202e411c823104521f5408087b880a302e41148231047201440614061958a2112028c0610a3a1aec31486bd0cc2014417c80b9047e09041188401022e096403a833907961414256854080c3014405c823900c207a4034862f03ca0d3c03640c38a6a1e8c0bc87b480db22d41774069880218e431981e480c3148435988e1145e100405c85210d6618e40f68b0306d609f435e86610bb211cc02882f9047e090411884c9026607dc0cc806d090e01a412d83fd00c101a620082f908e6148435980b9046208e4120823f0c7207b42ec84c9026607dc0cc806d09e613dc35e86610d7e1744034853512ee066c3b2406d88021acc31c8b0306d609f435e86610d7e17440a184db0d261a4434c85ff0c8a1904316831d00d201d40e381f1090a01b41b785a3088205643bb8197060a12f2036c6bd0cc201d4036860f0d6618e44ed83fd057a0c0406141f18d7a198403a86b507761acc31c8489054a276c1b983fd0186144c18283010895071e34c831d0d2617fc198833514b901d603a8424833302e429084010d6618e40f686b5094218641a780510595050e12c82dd0ba6071a099c15d03e2140c0fa411788021acc31c8b0306d609f435e866111c2045c12d83fd145e01862668a630dd6018421083d70265045e20086b30c722c0c1b5827d0d7a198447081170266296a061c421084e049c1ef40518802027c12186b30c720de414f85d9041e02e40f681f702ba0be44708375145e13240fa8473047e090458186bd0cc21afc2b580c300a21a5c2e083670bd2096c1aa851306d609f435d86290d6a0eec2e8823904620ba417f8265022e298c1828307078e089c0cc814285ff11cc26d849d088a0a2443442f98172100417c820f013e148435985d90c7223840f6837903ee116c51741ed8a2e07b41ba42f9817208e417c86b30636147217cc2f9069e02e4200863911c218cc54c81e903da148435a82ff0c310c6e23b8b1e85ff115451742f981720b2e11c81e58a6a1eac04787208173079405c42c790820ade045865683cb25441a782b708020b1c359851d12961b2c368862b0c662a640f284510c310b1e5538950856f0b2c05c8951041a083c200894b154e1b4432d86b30c56147454c82c71196074413b8113084e109415b83d50e522a043a642cb92a202e455382ca85df2c844a342cb92a2083c05c862f05620d3c200836b12961b2c368862b04fa18cc54c81e5054a18642fe835f079a0f4c1ea832508762c8439a42c791d21c8a132c487071a2a3205cc26512a2083c04580b884cb254410780b900d7023c47b406980d201ac213407580ea108212cc40114cd08be045805a843f147435988e112961d4c2a583ff0a9213244e486bd0c1e1b643a4859302d627842668b170b0a0cc41918a430e99084629787610a3a1aec314826f036607440e7875b00b21d0425b84fd099e0f720cac1d9046e08e447a868f0b321024266833b0ca5064e1a782a10c11061e21b845282d30e1c177412b82562b04425400582d20012097c6351162261205ac28902d60be2058c8ad077628b2051c22d155a10d40224055849a02c41034001816a065442380a3109204bc00087c70326173402a40018422083439780e70f22212c12c83e5015e0002097c0b91092028c0c980bb00aa1f1c0978195108e1dc4424821f0a5e212c29086bf115e0994117845c80ab028c05a828903a20efc13b826f00ae015403d807d030e0b1c287814904b9087609e840f00b902d610e85cd0e5e02d44038195108e028c420884b00360b2c3c8820f063606cc0e887c704620bfc48c812f09b90c6e2e6872f032a211c05180b5100e006c1658791041e212c3b8831b04861afc45783c50f8e04bc118884904ca087e10f845d8a6a1eaa1e2c5cd0636028c05a880700360efe13b8a1b04de04140a8431b814602d4403884b09320d1c17f84690a1e1f1c25381a908a5006e0e9801a8597212c16582ff0f8e016422942ff8146097c42484710a6211b2165c84b059617343978195108e210423b80a30a3a1af433082ff0f8e04bc424847107961a1c23e88d912d620f217fc2ff01450b2e2e6872f016a201c0ca8847108211dc0518329068e147435e866105961f1c17fc1d100b209ba165c12f08520f2c23840b58b9a) (ReplayFast.packedGroup 6 0x8a407b401b8e6a07f4391806b0e5e02940e882450e360f54297826f00b2006c594872883ff11ec2008b128037006c09040c984d203220fec0e7021314bc39f40f7919a23da052c04d0a49014e0298452809b039c39181870e3e07f4073872302121cec22982290e6a07fc39c84810daa1c9429a85410d8a1c8425682f712de0c4c0ec80130cfe1dbc47b872f0e3601fc1668729014a2734554844d088a088414a8513087a0a0402680bf091a0f4439885e7080a1622052c22303b219a433985e111c2174454a80f7004e03640528b1680d7022c035420b83b2168a084c735002614a41ce872f07221cc41d3872903fe042439c41ff83fa03220acc34704121122069c15901a507f61f786c483ef082418140e78cfe039a0cfc505033e13ea0f9c87d008e08f20f6c34f013e17742cc41a7801a0a120cdc06f0e69065e21f84a482f7076411c8214813b02740d340e5956a03943ae40c381861d7c3ae875705ea177c000817b0a5e15043b085270b9e133c24d83ef00261d3425b8af482f7156438d82f50eae12b40bd848f023a061c3a687530e86027c12a417b895a0bd43ab852f0ec2149c267849b15ea1d320abc4b7002503fe21c828d0526111a061c75f0eae055c3a180e50a421acc47080c30a5e1d82072c20f0315030e0bd81570e86030c3a982390a8607643a486d909e2084c47a87e70d1e0fec26481970e36083c29086b30d6a1aec2ec862903e60574191874d01ca1d440f684ad0a82066c07f41ed8a421ad40ebc3bb12b9066e20f82b481ff083c0158097046e22b447a83fb13c208e424082770366004c25b850506520cb419b81ff086603fc16a83bd08360a3c50c88b2832f052c1c9843104e201741f7899906960c9c1b8417b82ae1d0c0bd818b8ab21c6a0bdc0c30ea608e40ec87490db2083c12182f10d661afc35a86bd0bb2238404d83bb0c1e00ac0f988f50d1e025c0ae84c9099a0c8c3a681ed051a0a4414586a082af120429781870ec20844240822900b2019410f412f896612ec192412d87fe151a072c387056902fe1118a950376123203bc35107a20d72039c28d025e0d92033c1bf0d1500fe26782a30c0a00fc30084fd00ee0c7412087e6807f12c425c893d0a8d00f602a879c802724140cd877f0026075c03340138e82004c0eb87710efe039438e818b00e61dda009c77f00261dcc01e8763007e03940eb871d031601440cb401382f60e241cb871d0efe019c01e8763007e05ec1cb871d041e0e243b8838f05621da43a083d5024604b43c082430d661afc35a86bd0bb2026c2b588ad0cc202fc06288b5123a109421480950026145c1fd8071067a0afc11f815682f71dfc072871d007e00f43b1820f03ae1dc40fb87410eee082c23b85230d7a198435a88ad0d7e15ac10d854107960d9414a803f0a820f2c01e8763041e14940fe817b05e2048c2bc421b895a00fc072871d0eee082c21c8477007a1d8c107889e8417039401e821883fb00f43b185350a4a08e43b241f783ae019c482419b807a1d8c01f820f1209026e08d82410135065635a88ad077625c445a4073807e1db430684850309019e03383e707f20652033c777031600fc01e8763041e14bc2a080670a421e04299823903ee1acc02880730b261db42ec88e10ee6066c47a82a91001062e01f8771007a1d8c107877702f612b40c585a70ed9066e01e87630a5e2834033418b83361d9c3bb817b095a07f401e8763007e088422982290416062c240877b05ae0d1c22482768317083c29186b30bb2062a105c03d0ec6025404f8773071e0b9a0fec03d0ec600fc10788a0832b14c436440ff91ea0ee40ca409b81361d3c20180fe83371dfc01b819a83ef1dc4146803f007a1d8c3b486dd041e267435986b50d7a176447083bb0c1e08dc0fb809f0a4a23d446281ed0d1d07de01e8763005614920f8c5bd05a907b60d184850ac61fcc16182bb0062116c2c241998a8214c458c8368832f14bc3c0403d83da066401e878103ee283a01ec1f1012a00f43b6819b032e195435980b30c722c120f8c199007a066c1ad803f0a3608140f88773001605ac1da80db070107c601f803d0eda28e40b5403d833200f40cd81f10ee60d3c0f6819903ee283c3c083db145107de042865483e307c40cc80d30332093c3c08059045200fc2c9801b0ef507c6466865483d309c40f4826e83db061c0cc41e9827a01120cbc197007d034e0b5822101a5007e1ee801f040103ae0ae80eb02d5079621c84cf14be110c15984fa838f0e1c1b441998332066e0eb87708333039410d4197964e1dda01fc77d007e1ddc513874105ea075c3b8817912721db20bcc9590c6a22c41d7403f807e1dfc0bc817b8a6214cc08c86c882f312b43be817907221dcc1ce8771074e1db42938473117a1dda0bcc5290ef904b6297877e807f0bd43be403d80161c72013c03f007a076401340cb89aa060c2dc85e7042901560658187083a16743138055025a21540ae886b02e605d4310884707660c2c565881280ab05e420e816702ba01542ce86270e7621fc3d78681024621ac0ba8621119a211c11483d50166220447d83fb06fe2b641da82c5053e0fc443c847508c505e6297887e82db11e413a41598036016202ac0cb00be05c402a868081971f4c31380cb0e7503d60b582210402034e126805900be)))) (q (q (ReplayFast.packedGroup 6 0x167c107808507ca1e5a0fec1fd0a81087e33d816b12d508261c3817d06fd01b6104806c83971f5414c85250396000411e82f511f21f243dd846a8397072c17a421b8cf602141f241cb9272072a109c0890cf5072e0e582118a4a1f520e5c7c1002614a43e6823d096e205c33485bf11821a7c1a18a61137d054614f82a911261f22079c1cb14fd038e0718150806f03cc01b420787e600da09ac135006d03c607880368283050401b413f827e00da0ffc3f7006d0226044803683fb0fe401b41f58a8609720f9c543082d03762a180dc83e3150c27641ef8a861062095c553025507b6208812a83d3094c09541e184a204aa0eac2570255074e157812a839b092409541c3849e04aa0e0c4e7025505260a4812a835f14e409540998a6e04aa026c2230099009e11180268107026404140ef87aa03ba069c24f01a506a625882de833722fc4e34189917e0b62092c1d302490206040818883230c84000418b830a1f520c4c7850956083c3e94185800a003a077c12301dd06060f8816482fb103409540a9874602a2068c20f04860344359416f851a1aa20abc1d90c3905560e6826f057206b40fa414587ce00da08cc51503c2077c00a88b2819b05ac3d040058a66001201dc1810306115a011c20f0c610016002852f025614c401184c308da1502002c8bf007611cc0028a9d03a202bc2888813068a1ae412383b6800b00ec2788119076e0514261876b001a0a1424288ed019a00120a2c119076e074401d8473015e14441a284df090a2b3a08cc03b09e211fc23b8191015e203201dc531007502be0e88468807722fc01d8a9d02321ae2049c43b09661112026c215152a05fc057403b8076150408c83f307d600340e882770296024a01dc52f025604b40268155028a001614481d104ee056423c814d007600120aac20f050615320a2c4f10ed612b4453412d82962b72048c091006d04a61498280824f133c17140ed917e003a060c2bf018103961cb80a881870fb401b407b828a00da03ac0ed03d100960478024806f04a43af8535025a049c0728075006e1d1c061875b0e8a14bc3b081270e8604b43ae85210d661764462815d0ab20a240e8817d04ee09bc03d803b020a05440ac4127806e1d1c061875b045601d41ad81f281871d1401b80c30e8d01d603a874700de062a03ac75f00ea1d6c0e881550a5e15041378531024e173a0aac0750eb6130c2e74075818601d2096c12d0e8e146c02387610a5e1d7a096c8bf0eb6030c3a285350ebd04a62ef875081db010c0a680ec824f06a44d0411783821cf207fc16f02f903f610780fc805b00b44ca405380a6210205cc29501fd018614a890c804b022c01288f680a7066c3e6400f90f614d4562812710f2055c4818739041e211443480b9102221ec08b8221024e21e40ab89030e72083c422800f0f6a0764030805303de08e429881af053e0aa40f688528173049c43c899d051a1ad4456812906ca12b41e5854110f5003e05c8845001e07bc43d40b983861ed2007c1570f6a08e4093887901722114007875b07aa045c0ec87f50e1a240c39c812304860a5c47d86b30d6a0ffc2f088e1115a05ec0d0868f036a062208bc7b502ae049c43c884503fa21f411c8117017204b40938879001e1d6c1ea87f50e1a083c0918243052e1afc35a86bd03aa15ac4568661030a0a542bc4117824e21e40ab89030e72083c43d853110d2055408b84390a4622742a041fd908a21ec2a181ee82af07f40938879108a01843cd815710d207fc0ae89830872049c43c800f0eb60184005873910fa061c1ea81230a3a2ca435986b50d7a2304456866108be11840da842509aa24f20ffc00f108a01843cd800b01260184503887d00161ce4007875b12d6214c0428187040e0f540918401156d07f600780610f36002c0f9c36307c9070e007875b0446004a0abc8cb02aa03d2030c7d112061ce40378060824f049c28d898303e5049e093812d92061ce2093c869024e003c3ad82f5025a18bc31c815702f224e44084157824e0bd408e848f030e214c4088a710f3504b6093800f0eb60bd4096811d091e214c4ab8810825b0f540bc899510220e54429408383c2035c1ab80830c860dda093cac51495042602e80f788620c341a540d991de26ba054c0a90072088406f40c98a3a1ad445689ca807f10e426786b30d762304470862914be134409682a3007e18142ff85d708ca13ec27e83390385006e00d80f70e71006e298801b01921cba00dc0130a6a1c84084871b0446006c38f81d90a5e1cfc11c86c505ee1cd405286d50e4a0f5445f873b16521ca41a08157152a05ec01381bb01aa036406b817f0306115c1a68295024e11620abc5e50bc6236c365851d0a9211cc264890882131b1407b8b330e7103de39a801300361c7c29a87210a5e1cfc11c86c505ee029436a8725096e03dc39d82f50a4e11d4160849b06661ca207bc4b70902147435986bb11c218a44f089c90b0e2c5c0df83c681cf039c39140ab865602aa00dc10900361cec45f8739014a14a429382f509361cd4267872906661eec398838b0e5e055c171401b814a1b5439281fd0e4601ac397801b0e7214d439080f705d6147435986b511c20eec297873f13c2272439a83dd045201642c38065067e0c6207bc10900361ce4052899f0d6623840ff87e70e62) (ReplayFast.packedGroup 6 0x3843dc402f83a2070c1008203029e09d4081802f00fa02ac09284ad014d02ae40a817906f5029e23b80f3099222a446180ea8067017c39e87fd06f6083c23b85230d66176411b86bd0cc21ad445686bf0ad600cc45040718a4a0044037802500a6031c00780ed00be1cf443f85270ffa01c43cf81c3085501c649c8a35000223e40ec847508721c5440a8857013e0a842bd80a7010600540558070814f065c33c823a80bf029c0e7805f031204d413840ed8f6e03860e68100818f22fc292887e818b07ac00740a784ee09bc0a081888067048c1ea8959146e24741e180c5052a04bc0194011814e0044060800e802301bc0298525002200940ea881500e609fa053c053004a01bc0088525041a003c40a80a7066621fc464894f0002215c1ea8192808b0114137813904e101ce1ea8072808b07a402281888023014c008800f03d615ca008c06f0072002c0e88499002209ba053c13f04e2063c1224071814e115a019c5770c9e00cc2058071084503060f58052815b057c0ad409981da189a008c01101fd024617d80c080df1494037408f81220002037c7d514da045a02ec293016100962928024806f081c01b404f80a612040074025804a01740e1804f01c10176029802501ee146c3cf81650026017439e820f011e215c0be812b035e0264502806f018e2124029827504d607441c7800f021612dc0ff408f81ee083c04f808f025602b4063c47903a6070414e800e815b03dc107809f011e04ac2648275036607440078481096e148c35d862909fe0ca421983cb053621241f483e101322812047c0f703da017c13a80c7022624ea02ec0f70296245c13a81b303a2017c00781ed015a120425b812b10ae1324084808f07522124218805d07960ca44ca818d09fd042609584c9096e120440a8109073e21241a782ed051a1a7427f832908660f2c5294165804a05340c441539092014c5438814818f1204063800e81ef21fc076846b091e212408e881510ae13d417a406f870e0fa403740ad829609d40e889170726087405680f6818f11cc23b819880df05f410480c7086100960378025042101be2928211000201bc53680a4829f059c0a940a5814a1cf208dc1cb0fa5013e0e1804f08f1038613a81d100be07b40958099038a0f72067c11b04690286103854080a721b429980a100262ae402987cd10da053c22985350f62088c0a6818901c221ac0028869030e1e5c1b68735041e08a43f682f7045e210412185930d661ad42ec85e111c222b446281bb13c228441e180cf02c9053e55c80e110d6053c45686b503e621a41b68735040a090c3cb420581c221ac32b8085133e0f920f9c14f115a1ad40f980e110d621b402987cd0042074413b826f0cae041404380e300ae01f428e84730432143a0f9c52510d9011602288a2829f07cc43680530f9a0084070886b0fda1c140e8827704de041432b80870116021439a80e31082015c03e83d5132a0a5c3cb8525040a053c0ba8219948203720f9c2c703e603844358869133e0d6c02987cd10da14841b6822683e70384435886910da1fb438286bd0cc207cc15b884106da1cd4091896d132a203442782970f2e167c1b088cd049614920f9c3d5058d075609f827104ee07a402241c983860f720ccc149016f0c3c05b414d829a293a0c7c1cf0311038643680530f9a03841b6818f036609bc13b81050cae022c04285250a66149c294893903e626341c283b0831f0adc17a836d0e6a2ae407088bf10d2000429285271272133c23987ef1019038602987cd023a213c0c78001021a1cd445f886908a608a417a848f030e20343cb8a710c7a1b343f38524806f022421980e1006d063e45f83eb073a0662029c25f056e0db4029415383aa080205bc149016d045e0e4811680830cac020410b9196003c43584831025030e061844f032102a61c480a90431030e0e48190816b0d6c1a3806d000a22fc43f84770796148c35986b5118222b405a84c902160a7c0a984990185054e1c78107932a215a061c311153d02d60838347031d01b600288bf10fe041c1e580b5109201b40a481910faa030c057881480db001405a8849117e21fc08383cb00da2054061c485051a054a05ac00507d20f845028099000a030c05a8923044a01d43ea40b5800a0fa41f08a05055a041c05a87d50512122a05ac005117e21fc1f483e1140a0ab414480b50f3e08c411581b313c908ae0838508809b08e4026420d917e21fa0ffc87f10da1f1440a41f7834e07e20f0c17102ab129c0aa41db80f609da0c4c1e903c200ba0b8c499068e2422040c0810e461c7c106873a82ab001418a84c6829f05d40b8850e820f0c5400284a9098d02de0d78099034e076a010c525001b14cc01081550a6200341a084c3045500860aa88bf00c60a140a7868100b606240fb82b9079200840e880e5005e02dc1c28111020e09ca0c4c005107601441e4891282ab14cc0c484c30982069c29a828903a20f240aa8277048209ba0c4c23d000a06242a0853107960fd40ff808f159e137c00d8b2702461af433089f30455010625d83d700820a2c2bf4007800e25620a2c1450a8108f6299823c848b04fc13b4241820a07d211ec3b7117e000411e84df0d722b3c1468485164e1ad41dd8241095a1132120c965165108f6261896f04570a2430b42278036)) (q (ReplayFast.packedGroup 6 0x1eec010c08b0ccd005e004801d008e046c00180010042005c293878b001614a40ba826707610086002801d06660bd40298005096e049c0044017803a000c40a87d9100e0bd400b8b2a801b0024023811b000a13c403d80a10a6a14c400684c4803b188400e400d92de003200ec0530006204c423828d000a13c408587110ff20024023811b096e00f400e87af0372053422980430452288c3db85e503b2088c013821503060084026811f037e00c419b807880430f641968308803b211c0018813000a014c3d78a570371000e49c8002802f014c00280090472036400e8016800f00142788009036214c40f840038c42002401e887f0e221fe400382b1008e046c02988470372000c22982290a6a1edc0ec82230042003c42a834f013e00a431789950bee19241e882950d0201fc14085bb007100a62ec85e10c7207ec0bd81bb06ee05fc17e4021800e088c01e81d900121c443fc8053000a12dc21c80cb004221541a781570d521794011c295052602fa010c0530446001425b82b106d600843348aa88043014c21c8009099e07642f088c111c2082c10b8a5f0a9e0d4406a82a308ce102200bc053000a11d421c81d9001212dc3f380d901f61b2c367815f0c32187c05c4003801200f438887f9000a014c1ea8123002e14d43db82390446033c47d83ff000616a4317865b01de06d4396802714c6178c365868e8007048c1ea823911f60ffc06782230bc22384013868f13c22844077833100061974153401787aa00f438887f91656014c00284750872002425b823903b2088c06582c101b223ec19c832f02c21efa007c221071e0aa40ee81730615003618b8036800f24e43d74005801e001c00280090186062c01680070012030c0c5802900a6003400280170002008c40a848500ea1ee4010820f03b208e403680fd02d2215a014c007000a0024061818b002e000401188150042003403a81d103b6248c3dc87fd0e2a014c21c8477002a00a43cf8007050500a610781d90472148c07e86b30bb21784105802b03762a541e080970a55008e003800500120d1c0b880af03c20e6c13184a701f210bc087813d038e07ba00bc0070012030c0c580050042003400b8029004600b6141879e8047014c40a828d090a008a014c07503a20d1c0ac8171015e048413a8155057210cc08881f4802f001c00480c3031607440ed8021001a001403a87b90ffa1c54029843908ee005c3cf8029102a0054016813b00b2215c0b682a102de2b2c0ce808303be058a016c053051a019402b816d045200b402986690ce217842b680490a2e264a016c93500a500a60e880af0932034c256816d04ea24a44938113012a00a405e859b1151005e029847706b60024002820f03b208e429180fd0d66215c4708153068e05c405a838f0992005c21740218012001c061818b025a0292006c007030a04da003c00f0042001c02f8033001200b4017800d06f500be1bd80090246014c23b851d0d7a19841e784390d66230413086b507761afc2d888e10d76074405d803b008a0004051826f0116292411488ed04f227240498133008200ba01dc49903a200ec13b826f06920414071402d8012030c003802584660002010c00700d60002003c0530066017c0048021000e009403e820f005a003440a81210f3d00b601980210012014c02f812307aa00b400380bb004a0d6c28d84770a3a1af433082a7084a0fec02a83b501b60df440440558652002424c803b83a22424288826f094e06c406e4021804a0174012805f004200ca01cc223007605ea010c00900a6002c010879f000e014440a8857093200e41cb808701bd00860e88021010e09dc1378063022a016c0a38073159e06b4155402580120d6c0c8805f00aa00cc05d851b004a01f410d808080fb048c1ea85210d7e1ad435e856b115a1984170402580120d6c0c8812300660f54029802d0f9202ec003851b087211dc28e86b30d7e1ad435e88c10ad622b41dd80110cc224742128295004a0204049867b127a24fc4b5405580120d6c0c8805480df02cc476405f811e002402f806f001a1722037c5c90066014c23b84390a3a1acc46082610d6a00441dd88ad0d76017c4e589e9011211dc21c897500c2024c25681450a8207f44b285350a6203c4381835f0d8608b422b8517007602b4344405f8012030c109405d80361cf202ac8e901cd00ce0078099001204dc02382f3006622fc02a804583a209dc1378535020a07d402b80e28067066c45f8531122900be111800911c2178402982db0232168c0d08359069a035c074402582460f542bc401187a612ec02e40098026014c292807d001e00cc027805f00de00440128045096e072439e879f04861ad435d83bb0c5200bc40a8333001100be091820f0ffa00bc424893b012a027c0d5885680fb01bc00881490512074405b404580be004402980330a4a0094022800f009e01f413f4009833e13ec3fe87150d061134049844500fe0a44004407d896e0f5428e86b5115a25540588815050e0b3c0834045808a01ba02fc05f00dd01c639e837b0ffa00be10782430d661afc35a86bb0bb215ac45683bb0c5200ba019c52500220bd443f402f896e019c2d3844500c210f401781b70346069444a402f85920242004c43d00110046012807100a601bc0088525018a017c017879f0066) (q (ReplayFast.packedGroup 5 0xac0ae809703f20a142988089034e0f0c222806105ee0a02007c00509e2114c1148003041e002402989790d66176457686b5077622b40a6804306b6013c25b8221001e0084011c20f0c460a7c06840218cce1eb403f808915220f0c2228061025100560a6814b010e0c9c0a188ec801b002406187c1002a1e140068003000a014c4bc86b5077600840b5899104420772010c005000615c402940158012030c3ea87c1001600540988000802b014c0018005001213c4027851b03c60034040851f0d7618a435986390016029406187c1096e00741108151002a1f24034809f01a2007e2038545130208fc27e81bf04b50056001800509e2013c28f80118d6623840118008801b002406188e88017003400880050006014c25b800b002a006c00f897507ca0214066401f92ea0f941b0806e80372b843c8401580a6001425b80030016006c00a8ab5011225d4066401b8006001402984b7002a2ad4044897506c223b200ac003000a13c40278053096e065428e400b80162c42008c00d0012030c3c288e901ce00940028053096e13c4001804f0012147435d862900ce1acc47088c10c721ad406186e70f7a032400880150f92100404e882e802b002406187bd000a014c1b5801f0452284416d85ff0546297c10f400d800a000c278804f00a6003440a80710012000c028801510ad0036017802d0012000c028800d0036008441e401b80361be404585ea8063134c0db401b800a000c02984b712ea078c0028009000613c40278053096e006c121820f0d661afc35a86bb0bb2238404d83bb0c521114033843d0a6a00c43d380a90f5500c646289e1030100360178003000a13c4027851d0d7e15ac00686d5041e26ea017c0870012000c02888ed0cce005600a80e4805b0024001805103c6030c00284f1009e014c3de86e70f821f2447480e7048600fc054800d000100a63df854b084e08a4089826c804f00142788003009e05dc0294023871e06f200ec0030182001200bc0050012014c21d81a8802b0014004800300a612dc4508aa90cd2230447089af03ce1f9a006c00300a6001425b84f1009e002428e86b5077609ec06486bb0c52019c00886b311c2273419f89df0096104a001c01d002e11ac0298005003a0024023811b002e0bd423a8439021a029408e84b70002000c146881709ea19a433888570dfa1f942f0856d001a01dc00a81870a6a264c1b287930f6e0d4c1ec80388007007400080530012011c08d801705ea10e408e8003000a205437887d9101200341a78453030e08a429a878b0f6e07640ab86a90bca065c0114017803a0bd40048003003a005c00288f9006a) (ReplayFast.packedGroup 4 0x980070002009c1bd4001800a000c278804f0012147435a800700a6001425b84f103ae000429883eb0a8208bc26240098016001c002800309e2013c0298b2706661af430780190006014c00284b7000e2c9c35a81d709e2013c19986bb0c5213ec264800d001e01ac004801b0a6605ac117853103ed003e0018053000a12dc0038b270d6a075c000400980a6001425b833309e2000c0278009164e1aec3148505036613ec266800f00ce1ad41dd827b0d7a198430786b311c2003435f805101361b94014400f800a002400184f1009e00c4029400d8d7618a435a83bb0d6623040028009000613c40278053096e0792005c0090186001c0138024800f001c006800b102a1e7c00e80f480170034003800b000a13c4001804f00a612dc0c384530dc21e1c55a801b045214d44bc87830d661ad435d82230bc222b41dd801703760f0c54882950526123422b808d142d001e003837b000e20540058009000a000c278804f00a612dc53680a512f2007435986bb044218e4314801110ae027c034801f0045001e0058007000204c401a4007801a002c29980050012000c278804f00a612dc0a68453008608a40038015014a083c4bc86b30d6a176445683bb15da007400787a7118a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2226918 : (runProg 6 (evenMask 217) (s2226918,get4 s2226918 0) p2226918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  intro h44 h58 h59 h62 h64 h82 h84 h90 h92 h94 h122 h123 h125 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u81 := (R u90 (R u84 (R u82 Z892 82) 84) 90)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have u74 := (R (R (R (R u90 (R Z1337 u89 89) 90) u92 92) u94 94) u122 122)
  have u10 := (R u74 Z440 74)
  have good : Claims4 f s2226918 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4102,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2388,Z3647⟩,⟨⟨(R u1 Z398 1),Z4166,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u37 (R u1 Z1678 1) 37),Z2658,Z3795⟩,⟨(R u71 Z733 71),(R u37 Z1910 37),(R Z2883 u64 64),Z3925⟩,⟨Z1028,(R (R Z2220 u105 105) u123 123),Z3386,(R Z4016 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4118,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1503,(R (R Z2456 u44 44) u64 64),Z3689⟩,⟨Z514,Z1773,(R u37 Z2712 37),Z3829⟩,⟨Z770,(R u101 (R u71 Z1988 71) 101),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3944⟩,⟨(R u7 Z1145 7),Z2263,Z3443,Z4049⟩⟩,⟨⟨⟨Z267,(R Z4134 u114 114),Z267,Z267⟩,Z1572,Z2511,Z3722⟩,⟨(R (R Z570 u10 10) u44 44),(R Z1843 u44 44),Z2781,Z3866⟩,⟨Z798,Z2049,(R (R (R Z3210 u94 94) u122 122) u128 128),(R Z3961 u86 86)⟩,⟨Z1202,(R u37 Z2294 37),Z3505,Z4067⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4150,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1627,(R Z2618 u59 59),Z3762⟩,⟨(R Z651 u69 69),(R u37 (R Z1888 u5 5) 37),Z2833,Z3905⟩,⟨Z935,(R (R (R Z2141 u10 10) u44 44) u58 58),Z3325,Z3979⟩,⟨(R u57 Z1254 57),Z2356,Z3589,Z4085⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4106,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1393 u89 89) u123 123),Z2404,Z3653⟩,⟨(R u90 (R u74 Z472 74) 90),Z1723,(R Z2670 u20 20),Z3809⟩,⟨(R u71 Z745 71),Z1931,(R Z2907 u128 128),Z3929⟩,⟨Z1079,Z2251,Z3410,Z4037⟩⟩,⟨⟨⟨Z141,Z4122,Z141,Z141⟩,Z1553,(R (R Z2461 u44 44) u64 64),Z3701⟩,⟨Z523,Z1799,(R u125 (R u101 Z2734 101) 125),Z3833⟩,⟨Z774,Z2011,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z3948⟩,⟨(R u71 Z1163 71),Z2267,Z3451,Z4055⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4138 u62 62),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1583,(R (R Z2565 u18 18) u58 58),Z3742⟩,⟨(R u74 Z574 74),Z1865,Z2806,Z3881⟩,⟨Z802,Z2056,(R (R (R Z3233 u59 59) u61 61) u64 64),Z3966⟩,⟨(R u84 Z1213 84),(R u101 Z2317 101),Z3527,Z4071⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z4154 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1631 u64 64),(R (R Z2641 u113 113) u123 123),Z3775⟩,⟨(R Z673 u10 10),(R u101 Z1892 101),Z2850,Z3910⟩,⟨(R u84 Z950 84),(R (R Z2164 u105 105) u122 122),Z3333,(R Z4003 u86 86)⟩,⟨Z1347,Z2366,Z3599,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4110,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1413,Z2418,Z3661⟩,⟨(R u90 (R u74 Z485 74) 90),Z1728,Z2681,Z3820⟩,⟨(R u71 Z751 71),(R u101 Z1936 101),(R Z2911 u128 128),Z3933⟩,⟨Z1092,Z2255,Z3427,Z4041⟩⟩,⟨⟨⟨Z159,Z4126,Z159,Z159⟩,Z1560,(R Z2484 u128 128),Z3708⟩,⟨Z531,Z1818,Z2757,Z3854⟩,⟨Z778,Z2026,(R u125 (R u121 Z3136 121) 125),Z3952⟩,⟨(R u71 Z1175 71),Z2271,Z3458,(R Z4059 u114 114)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4142,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1588,Z2597,Z3753⟩,⟨(R u74 Z585 74),Z1869,Z2813,Z3885⟩,⟨Z806,(R u57 Z2070 57),(R u125 Z3251 125),Z3971⟩,⟨(R u84 Z1226 84),Z2336,Z3534,Z4075⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4158,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z2646 u113 113) u123 123),Z3782⟩,⟨(R u74 Z691 74),(R u101 Z1899 101),Z2859,Z3915⟩,⟨(R u84 (R u82 Z997 82) 84),Z2188,Z3339,(R Z4008 u86 86)⟩,⟨Z1358,Z2370,Z3616,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4114,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1471 u61 61),Z2434,Z3668⟩,⟨Z497,Z1749,(R u84 Z2692 84),Z3825⟩,⟨Z764,(R u37 (R u7 Z1962 7) 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3938⟩,⟨(R Z1101 u18 18),Z2259,Z3434,Z4045⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4130,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1566,(R u57 Z2490 57),Z3716⟩,⟨Z541,Z1831,Z2769,Z3861⟩,⟨Z790,Z2031,(R u125 (R u121 Z3143 121) 125),Z3956⟩,⟨Z1191,(R u37 Z2278 37),Z3483,(R Z4063 u62 62)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4146,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1598,Z2610,Z3757⟩,⟨Z609,(R u37 Z1876 37),Z2824,Z3897⟩,⟨(R u1 Z830 1),Z2086,Z3320,Z3975⟩,⟨(R u57 Z1248 57),Z2347,Z3572,Z4079⟩⟩,⟨⟨⟨Z360,Z4162,Z360,Z360⟩,Z1659,Z2650,Z3787⟩,⟨(R u7 Z722 7),(R u37 Z1906 37),Z2869,Z3921⟩,⟨(R u84 Z1003 84),(R (R Z2195 u44 44) u59 59),Z3359,(R Z4012 u86 86)⟩,⟨(R Z1366 u59 59),Z2375,Z3620,Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4103,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2392,Z3649⟩,⟨⟨(R Z410 u10 10),(R Z4167 u62 62),(R Z410 u10 10),(R Z410 u10 10)⟩,(R u101 (R u65 Z1692 65) 101),Z2659,Z3803⟩,⟨(R u71 Z736 71),(R u37 Z1912 37),(R Z2884 u64 64),Z3926⟩,⟨Z1032,(R Z2221 u123 123),Z3388,Z4034⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4119,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1508,(R Z2457 u44 44),Z3690⟩,⟨Z515,Z1787,(R u37 Z2716 37),Z3830⟩,⟨Z771,(R u101 (R u71 Z1997 71) 101),(R (R (R Z3076 u44 44) u58 58) u59 59),Z3945⟩,⟨(R u7 Z1148 7),Z2264,Z3445,Z4050⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z4135,(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,Z1580,(R Z2562 u58 58),Z3724⟩,⟨(R Z571 u44 44),(R Z1844 u44 44),Z2793,Z3868⟩,⟨Z799,Z2050,Z3211,Z3963⟩,⟨(R Z1203 u20 20),(R Z2299 u61 61),Z3506,Z4068⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4151 u62 62),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1628 u64 64),(R Z2619 u59 59),Z3763⟩,⟨Z652,(R u101 Z1889 101),Z2837,Z3906⟩,⟨(R Z938 u20 20),(R (R Z2142 u10 10) u58 58),Z3327,(R Z4000 u86 86)⟩,⟨Z1341,Z2358,Z3591,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4107,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1400,Z2408,Z3654⟩,⟨(R u90 (R u74 Z476 74) 90),Z1724,(R Z2673 u20 20),Z3810⟩,⟨(R u71 Z746 71),(R u101 Z1932 101),Z2908,Z3930⟩,⟨Z1080,Z2252,Z3422,Z4038⟩⟩,⟨⟨⟨Z152,Z4123,Z152,Z152⟩,Z1554,Z2468,Z3703⟩,⟨Z525,Z1813,(R u125 (R u101 Z2740 101) 125),Z3835⟩,⟨Z775,Z2022,(R (R (R Z3102 u92 92) u122 122) u123 123),Z3949⟩,⟨(R u71 Z1165 71),Z2268,Z3452,Z4056⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4139,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1584,(R (R Z2566 u18 18) u58 58),Z3743⟩,⟨(R u74 Z576 74),Z1866,Z2807,Z3882⟩,⟨Z803,Z2060,(R (R (R Z3234 u59 59) u61 61) u64 64),Z3967⟩,⟨(R u84 Z1215 84),Z2329,Z3528,Z4072⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z4155 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1632 u64 64),(R (R Z2642 u113 113) u123 123),Z3776⟩,⟨(R Z674 u10 10),(R u101 Z1895 101),Z2855,Z3912⟩,⟨(R u84 Z952 84),Z2170,Z3335,(R Z4004 u86 86)⟩,⟨Z1349,Z2367,Z3613,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4111,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1447,Z2427,Z3663⟩,⟨(R u74 (R Z488 u66 66) 74),Z1729,(R u84 Z2682 84),Z3821⟩,⟨Z758,(R u101 Z1937 101),(R u57 Z2926 57),Z3934⟩,⟨(R Z1097 u18 18),Z2256,Z3430,Z4042⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4127,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1562,(R Z2485 u128 128),Z3710⟩,⟨Z535,Z1819,Z2760,Z3858⟩,⟨Z779,Z2028,(R u125 (R u121 Z3137 121) 125),Z3953⟩,⟨Z1182,Z2272,Z3467,Z4060⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4143,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1589,Z2601,Z3754⟩,⟨(R Z597 u92 92),Z1870,Z2815,Z3886⟩,⟨Z808,(R u57 Z2074 57),(R (R Z3262 u123 123) u128 128),Z3972⟩,⟨(R u84 Z1227 84),Z2340,Z3545,Z4076⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4159,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1656 u94 94) u128 128),Z2647,Z3783⟩,⟨(R Z702 u94 94),(R u101 Z1901 101),Z2860,Z3916⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R Z2191 u44 44) u59 59),Z3341,(R Z4009 u86 86)⟩,⟨(R Z1363 u59 59),Z2371,Z3617,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4115,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1473 u61 61),Z2435,Z3670⟩,⟨Z499,(R (R Z1761 u66 66) u114 114),(R u84 Z2693 84),Z3826⟩,⟨Z765,(R u37 (R u7 Z1971 7) 37),Z3052,Z3939⟩,⟨(R Z1102 u18 18),Z2260,Z3436,Z4046⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4131,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1568,(R u57 Z2493 57),Z3718⟩,⟨Z546,(R Z1839 u44 44),Z2772,Z3862⟩,⟨Z791,Z2034,(R u125 (R u121 Z3144 121) 125),Z3957⟩,⟨Z1196,(R u37 Z2285 37),Z3500,Z4064⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4147 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1603,Z2613,Z3758⟩,⟨(R Z621 u5 5),(R u37 Z1879 37),Z2829,Z3898⟩,⟨(R Z833 u18 18),Z2117,Z3321,Z3976⟩,⟨(R u57 Z1250 57),(R Z2350 u62 62),Z3575,Z4080⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z4163 u62 62),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u37 (R u1 Z1666 1) 37),Z2652,Z3789⟩,⟨(R u7 Z723 7),(R u37 Z1907 37),(R Z2880 u64 64),Z3922⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2203,Z3382,(R Z4013 u86 86)⟩,⟨(R Z1367 u59 59),Z2382,Z3632,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4104,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2394,Z3651⟩,⟨(R u74 (R u65 Z415 65) 74),(R u101 (R u65 Z1698 65) 101),Z2661,Z3805⟩,⟨(R u71 Z739 71),(R u37 Z1913 37),(R Z2885 u64 64),(R Z3927 u114 114)⟩,⟨(R Z1049 u5 5),(R (R Z2222 u105 105) u123 123),Z3390,Z4035⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4120 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1514,(R (R Z2458 u44 44) u64 64),Z3696⟩,⟨Z519,Z1788,(R Z2722 u61 61),Z3831⟩,⟨Z772,(R u101 (R u71 Z1999 71) 101),(R (R (R Z3078 u44 44) u58 58) u64 64),Z3946⟩,⟨(R u7 Z1149 7),Z2265,Z3446,Z4052⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4136,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1581,(R (R Z2563 u18 18) u58 58),Z3733⟩,⟨(R (R Z572 u10 10) u44 44),Z1849,(R (R Z2802 u86 86) u114 114),Z3875⟩,⟨Z800,Z2051,Z3231,Z3964⟩,⟨(R Z1205 u20 20),(R u101 Z2304 101),Z3519,Z4069⟩⟩,⟨⟨⟨Z334,Z4152,Z334,Z334⟩,(R Z1629 u64 64),Z2627,Z3764⟩,⟨Z662,(R u101 Z1890 101),Z2839,Z3908⟩,⟨(R Z940 u20 20),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3328,(R Z4001 u86 86)⟩,⟨Z1344,Z2361,Z3593,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4108 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1401,Z2414,Z3656⟩,⟨(R u90 (R u74 Z478 74) 90),Z1726,Z2679,Z3811⟩,⟨(R u71 Z748 71),(R u101 Z1933 101),(R Z2909 u128 128),Z3931⟩,⟨Z1085,Z2253,Z3424,Z4039⟩⟩,⟨⟨⟨Z154,Z4124,Z154,Z154⟩,Z1555,Z2474,Z3706⟩,⟨Z526,Z1814,Z2753,Z3837⟩,⟨Z776,Z2023,(R (R (R Z3104 u92 92) u122 122) u128 128),Z3950⟩,⟨(R u71 Z1172 71),Z2269,Z3454,Z4057⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4140,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1585,(R (R Z2567 u18 18) u58 58),Z3750⟩,⟨Z579,Z1867,Z2808,Z3883⟩,⟨Z804,Z2061,(R (R Z3236 u59 59) u64 64),Z3968⟩,⟨Z1217,Z2330,Z3530,(R Z4073 u114 114)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z4156 u62 62) u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1653 u92 92) u94 94),(R (R Z2644 u113 113) u123 123),Z3778⟩,⟨(R Z675 u10 10),(R u101 Z1896 101),Z2856,Z3913⟩,⟨Z961,Z2183,Z3337,(R Z4005 u86 86)⟩,⟨Z1353,Z2368,Z3614,(R Z4091 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u18 18),(R Z4112 u62 62),(R (R Z61 u10 10) u18 18),(R (R Z61 u10 10) u18 18)⟩,(R Z1469 u61 61),Z2430,Z3665⟩,⟨Z493,Z1732,(R u84 Z2683 84),Z3823⟩,⟨Z761,(R u101 Z1939 101),(R u57 Z2927 57),(R Z3935 u62 62)⟩,⟨(R Z1098 u18 18),Z2257,Z3432,Z4043⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4128 u62 62),(R u84 Z184 84),(R u84 Z184 84)⟩,Z1563,(R Z2486 u128 128),Z3712⟩,⟨Z538,Z1821,Z2765,Z3859⟩,⟨Z787,Z2029,(R u125 (R u121 Z3138 121) 125),(R Z3954 u114 114)⟩,⟨Z1184,Z2275,Z3469,Z4061⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4144,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1592,Z2606,Z3755⟩,⟨Z602,(R u37 Z1873 37),Z2817,Z3895⟩,⟨Z809,(R u57 Z2076 57),Z3318,Z3973⟩,⟨Z1228,Z2342,Z3550,(R Z4077 u62 62)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z4160 u62 62),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1657 u92 92) u128 128),Z2648,Z3784⟩,⟨Z705,(R u101 (R Z1904 u69 69) 101),Z2862,Z3919⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R Z2193 u44 44) u59 59),Z3351,(R Z4010 u86 86)⟩,⟨(R Z1364 u59 59),Z2372,Z3618,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4116,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1494 u89 89) u94 94),Z2437,Z3674⟩,⟨Z500,(R (R Z1763 u66 66) u114 114),(R u37 Z2703 37),Z3827⟩,⟨Z768,(R u37 (R u7 Z1973 7) 37),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R Z3941 u86 86)⟩,⟨Z1129,Z2261,Z3437,Z4047⟩⟩,⟨⟨⟨Z261,Z4132,Z261,Z261⟩,Z1569,(R u57 Z2497 57),Z3719⟩,⟨(R (R Z568 u10 10) u44 44),(R Z1840 u44 44),(R Z2774 u62 62),Z3863⟩,⟨Z794,Z2035,(R u125 (R u121 Z3149 121) 125),(R Z3958 u62 62)⟩,⟨Z1197,(R u37 Z2287 37),Z3501,Z4065⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4148,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1605,(R Z2615 u59 59),Z3759⟩,⟨(R Z625 u5 5),(R u37 Z1880 37),Z2830,(R Z3901 u86 86)⟩,⟨Z917,(R (R Z2138 u44 44) u58 58),Z3322,Z3977⟩,⟨(R u57 Z1251 57),(R Z2353 u62 62),Z3578,Z4083⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4164,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u37 (R u1 Z1672 1) 37),Z2653,Z3792⟩,⟨(R u7 Z725 7),(R u37 Z1908 37),(R Z2881 u64 64),Z3923⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R Z2217 u105 105) u123 123),Z3384,(R Z4014 u86 86)⟩,⟨Z1384,Z2383,Z3644,(R Z4099 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4105,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1392 u92 92) u123 123),Z2401,Z3652⟩,⟨(R u90 (R u74 Z469 74) 90),Z1712,Z2664,Z3806⟩,⟨(R u71 Z740 71),(R u37 Z1914 37),(R Z2906 u128 128),(R Z3928 u114 114)⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),Z2250,Z3394,Z4036⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4121 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1523 u26 26) u62 62),(R (R Z2460 u44 44) u64 64),Z3699⟩,⟨Z522,Z1791,(R u101 Z2729 101),Z3832⟩,⟨Z773,(R u101 (R u71 Z2000 71) 101),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z3947⟩,⟨(R u71 Z1158 71),Z2266,Z3449,Z4053⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4137,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1582,(R Z2564 u18 18),Z3741⟩,⟨(R u74 Z573 74),Z1852,(R (R Z2804 u86 86) u114 114),Z3880⟩,⟨Z801,Z2054,(R (R (R Z3232 u59 59) u61 61) u64 64),Z3965⟩,⟨(R Z1207 u20 20),(R u125 (R u101 Z2316 101) 125),Z3522,Z4070⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z4153 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1630 u64 64),Z2639,Z3767⟩,⟨Z668,(R u101 Z1891 101),Z2841,Z3909⟩,⟨(R u84 Z948 84),(R u74 Z2156 74),Z3331,(R Z4002 u86 86)⟩,⟨Z1346,Z2365,Z3596,Z4088⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z4109,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,Z1404,Z2415,Z3658⟩,⟨(R u90 (R u74 Z482 74) 90),Z1727,(R u84 Z2680 84),Z3816⟩,⟨(R u71 Z749 71),(R u101 Z1934 101),(R Z2910 u128 128),Z3932⟩,⟨Z1091,Z2254,Z3425,Z4040⟩⟩,⟨⟨⟨Z156,Z4125,Z156,Z156⟩,Z1557,(R Z2482 u128 128),Z3707⟩,⟨Z529,Z1817,Z2754,Z3840⟩,⟨Z777,Z2025,(R u125 (R u121 Z3132 121) 125),Z3951⟩,⟨(R u71 Z1174 71),Z2270,Z3455,Z4058⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4141 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1586,Z2594,Z3752⟩,⟨Z581,Z1868,Z2811,Z3884⟩,⟨Z805,(R u57 Z2067 57),(R (R Z3237 u59 59) u61 61),Z3970⟩,⟨(R u84 Z1225 84),Z2333,Z3531,Z4074⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z4157 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z2645 u123 123),Z3780⟩,⟨(R Z678 u10 10),(R u101 Z1898 101),Z2858,Z3914⟩,⟨(R Z969 u81 81),Z2185,Z3338,(R Z4007 u86 86)⟩,⟨Z1355,Z2369,Z3615,(R Z4092 u114 114)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4113,Z88,Z88⟩,(R Z1470 u61 61),Z2432,Z3666⟩,⟨Z496,Z1735,(R u84 Z2691 84),Z3824⟩,⟨Z762,(R u101 Z1941 101),(R u57 Z2928 57),(R Z3936 u62 62)⟩,⟨(R Z1099 u18 18),Z2258,Z3433,(R Z4044 u114 114)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4129 u62 62),(R u84 Z186 84),(R u84 Z186 84)⟩,Z1565,(R Z2487 u128 128),Z3713⟩,⟨Z540,Z1824,Z2766,Z3860⟩,⟨Z788,Z2030,(R u125 (R u121 Z3142 121) 125),Z3955⟩,⟨Z1186,Z2276,Z3479,Z4062⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4145 u62 62),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1597,Z2607,Z3756⟩,⟨Z605,(R u37 Z1875 37),Z2821,Z3896⟩,⟨(R u1 Z823 1),(R u57 Z2080 57),Z3319,(R Z3974 u114 114)⟩,⟨(R Z1232 u86 86),Z2344,Z3551,Z4078⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4161,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2649,Z3786⟩,⟨(R u7 Z720 7),Z1905,Z2866,Z3920⟩,⟨(R u84 Z1002 84),(R (R Z2194 u44 44) u59 59),Z3352,(R (R Z4011 u86 86) u114 114)⟩,⟨(R Z1365 u59 59),Z2374,Z3619,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4117,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1502,Z2439,Z3675⟩,⟨Z503,Z1765,(R u37 Z2710 37),Z3828⟩,⟨Z769,(R u37 (R u7 Z1974 7) 37),(R (R (R Z3074 u58 58) u59 59) u64 64),Z3943⟩,⟨(R u7 Z1139 7),Z2262,Z3439,(R Z4048 u62 62)⟩⟩,⟨⟨⟨Z264,Z4133,Z264,Z264⟩,Z1571,(R u57 Z2499 57),Z3721⟩,⟨(R (R Z569 u10 10) u44 44),(R Z1842 u44 44),(R Z2777 u62 62),Z3864⟩,⟨Z796,Z2048,(R u125 (R u121 Z3150 121) 125),Z3959⟩,⟨Z1198,(R u37 Z2291 37),Z3503,Z4066⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4149,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1606,(R Z2616 u59 59),Z3760⟩,⟨Z635,(R u37 Z1885 37),Z2832,(R Z3902 u86 86)⟩,⟨Z932,(R (R (R Z2140 u10 10) u44 44) u58 58),Z3324,(R Z3978 u62 62)⟩,⟨(R u57 Z1253 57),(R Z2354 u62 62),Z3579,Z4084⟩⟩,⟨⟨⟨Z387,(R Z4165 u62 62),Z387,Z387⟩,(R u37 (R u1 Z1677 1) 37),Z2655,Z3793⟩,⟨Z728,(R u37 Z1909 37),Z2882,Z3924⟩,⟨Z1025,(R (R Z2219 u105 105) u123 123),Z3385,(R (R Z4015 u62 62) u86 86)⟩,⟨(R (R Z1388 u89 89) u92 92),Z2385,Z3645,(R Z4100 u62 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2226918 ok2226918)
