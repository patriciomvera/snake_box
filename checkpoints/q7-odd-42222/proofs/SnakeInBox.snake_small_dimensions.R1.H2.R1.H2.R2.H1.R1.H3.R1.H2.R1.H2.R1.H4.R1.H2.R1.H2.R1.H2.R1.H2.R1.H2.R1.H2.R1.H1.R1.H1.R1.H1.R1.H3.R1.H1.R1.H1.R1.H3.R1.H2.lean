import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (lf 1161964988953313284) (lf 29140413874196) (lf 1892579) (lf 123157382692916)) (node (lf 5704425477) (lf 140200551833775) (lf 62129856929895) (lf 13422690376)) (node (lf 4362346521) (lf 13758931085) (lf 3260675) (lf 4362346521)) (node (lf 26391030824968) (lf 119311441666201) (lf 15033171975) (lf 26391030824968))) (node (node (lf 40133852274697) (lf 100617260679318) (lf 1892455) (lf 125356540198966)) (node (lf 84023517546408279781031942) (lf 46734412161093) (lf 974899) (lf 2080975)) (node (lf 1008911880453079184) (lf 101553310987325458780586000) (lf 3178789) (lf 1008911880453079184)) (node (lf 1062946280693858444) (lf 14832853203) (lf 126454038577176) (lf 1062946280693858444))) (node (node (lf 647215) (lf 8389091373) (lf 128108608659625) (lf 12483166266)) (node (lf 88520954929301) (lf 56630687899719) (lf 7986667575) (lf 126458870415456)) (node (lf 55528088969221) (lf 51132995510293) (lf 3342663) (lf 55528088969221)) (node (lf 62126769446959) (lf 68725718556749) (lf 123156577386536) (lf 62126769446959))) (node (node (lf 11879587985) (lf 34638576148527) (lf 68726792478821) (lf 17047224384)) (node (lf 4228128799) (lf 8560226109437932765320) (lf 16980476124) (lf 17047683192)) (node (lf 1368103) (lf 531476438915366934) (lf 3285391) (lf 1368103)) (node (lf 106114751733905) (lf 53332689952801) (lf 123156845821996) (lf 106114751733905)))) (node (node (node (lf 4630683653) (lf 99517749035156) (lf 59380406698020) (lf 136351522422836)) (node (lf 12080840853) (lf 4362592305) (lf 140203773452463) (lf 14227767375)) (node (lf 35736342700049) (lf 778319) (lf 3178761) (lf 35736342700049)) (node (lf 1044928033423917192) (lf 123709622493337) (lf 94568200896536) (lf 1044928033423917192))) (node (node (lf 79791760533807327459983364) (lf 4228341803) (lf 531485236082032678) (lf 138550679928886)) (node (lf 100066162573463) (lf 55530236715013) (lf 811091) (lf 14227996756)) (node (lf 1859749) (lf 1728595) (lf 3309867) (lf 1859749)) (node (lf 4228243495) (lf 1810525) (lf 17046896664) (lf 4228243495))) (node (node (lf 1433759) (lf 8389140533) (lf 136904835899593) (lf 12885450816)) (node (lf 972865490711134344) (lf 127008023060679) (lf 2040024) (lf 17047486560)) (node (lf 10773132750418941878276) (lf 414377900465750036) (lf 3342667) (lf 10773132750418941878276)) (node (lf 62125695672337) (lf 139103322218715) (lf 138549740404776) (lf 62125695672337))) (node (node (lf 1220629) (lf 106115691405487) (lf 62129722662957) (lf 14362001475)) (node (lf 10805829787) (lf 876623) (lf 16980476124) (lf 10805829787)) (node (lf 10847144912193109417990) (lf 118761685926038) (lf 3187075) (lf 10847144912193109417990)) (node (lf 3959857203) (lf 53332622835744) (lf 136350985551916) (lf 3959857203)))) (node (node (node (lf 188423) (lf 279253416822489110) (lf 130307497681093) (lf 105565330604086)) (node (lf 47830433718291) (lf 106115624206496) (lf 62129789829200) (lf 15301640271)) (node (lf 106113677910169) (lf 1958095) (lf 3211535) (lf 106113677910169)) (node (lf 1342104577880981547) (lf 136904298930377) (lf 105563317338136) (lf 1342104577880981547))) (node (node (lf 110512261177481) (lf 4362559541) (lf 131407143526567) (lf 109963645616186)) (node (lf 1253401) (lf 97926681079912863791333380) (lf 1859795) (lf 123159664394326)) (node (lf 1859755) (lf 6107619411) (lf 3277119) (lf 1859755)) (node (lf 16040468655) (lf 68725718605909) (lf 102265856147496) (lf 16040468655))) (node (node (lf 1140957193) (lf 434221) (lf 1117020816129425608) (lf 116561118134336)) (node (lf 12483543195) (lf 1646665) (lf 8389615723) (lf 17047519332)) (node (lf 15369314469) (lf 117112149942421) (lf 3162463) (lf 15369314469)) (node (lf 91880723694654925561987088) (lf 139103322218701) (lf 102266124582956) (lf 91880723694654925561987088))) (node (node (lf 5704425491) (lf 106115691372703) (lf 68726792429613) (lf 16643981379)) (node (lf 12819095707) (lf 1679437) (lf 2089150) (lf 12819095707)) (node (lf 127005338443943) (lf 123709622509781) (lf 11543085063) (lf 127005338443943)) (node (lf 12282405043) (lf 123709823778976) (lf 102266661453876) (lf 12282405043)))) (node (node (node (lf 22541666164741) (lf 531458844581478422) (lf 8707908163813707907236) (lf 13893025846)) (node (lf 30238650327059) (lf 581699) (lf 62129789599792) (lf 16644694136)) (node (lf 123705863905425) (lf 62128917192777) (lf 3326223) (lf 123705863905425)) (node (lf 1417261) (lf 8265118743802991411352) (lf 116558433779736) (lf 1417261))) (node (node (lf 13691617421) (lf 3959857197) (lf 1044962122311188646) (lf 117660227125306)) (node (lf 17593863946260) (lf 125908377247941) (lf 8121147479) (lf 136353804124246)) (node (lf 24741763391493) (lf 14698602707) (lf 3227973) (lf 24741763391493)) (node (lf 8781505959783715651750) (lf 6510321749) (lf 11274936360) (lf 8781505959783715651750))) (node (node (lf 10805715085) (lf 11658900736126495391788) (lf 1941613) (lf 126456722931776)) (node (lf 761889) (lf 43985364631560) (lf 8255135803) (lf 16643981424)) (node (lf 99517413531813) (lf 972894631594852500) (lf 3318163) (lf 99517413531813)) (node (lf 106114751783081) (lf 53332690034719) (lf 11543371820) (lf 106114751783081))) (node (node (lf 5704458261) (lf 105015911309487) (lf 139104127393965) (lf 117661166649416)) (node (lf 6509830175) (lf 6241755205) (lf 3187075) (lf 6509830175)) (node (lf 26940786647049) (lf 123709622509769) (lf 12885426183) (lf 26940786647049)) (node (lf 1499315) (lf 7181475939) (lf 12080242740) (lf 1499315))))) (node (node (node (node (lf 2483101701) (lf 99517816152213) (lf 1876069) (lf 125356405981236)) (node (lf 5704687637) (lf 140200551833759) (lf 62129856929839) (lf 136352864600136)) (node (lf 6509830169) (lf 15906611405) (lf 3293443) (lf 6509830169)) (node (lf 792726454291169416) (lf 136903762043033) (lf 15301640199) (lf 792726454291169416))) (node (node (lf 40134926016521) (lf 104465886920854) (lf 531485236082262086) (lf 126456051843126)) (node (lf 100615985504407) (lf 55530505183301) (lf 1007715) (lf 117661971955796)) (node (lf 1368229) (lf 101553901283135817486237712) (lf 3309861) (lf 1368229)) (node (lf 3288719399) (lf 14832853147) (lf 10201464856) (lf 3288719399))) (node (node (lf 9961593105864873607174) (lf 1024059) (lf 136904835915977) (lf 136351925076026)) (node (lf 84122774184073) (lf 98530627489893313900199942) (lf 2039929) (lf 15033303136)) (node (lf 55528894341157) (lf 50583239802948) (lf 3162443) (lf 55528894341157)) (node (lf 35737416605737) (lf 6241820749) (lf 125355600674856) (lf 35737416605737))) (node (node (lf 14027071633) (lf 34638576148511) (lf 59930565189677) (lf 13422362691)) (node (lf 4228112407) (lf 8560262138234951729288) (lf 2072812) (lf 17047715964)) (node (lf 30239724216359) (lf 531472590289027094) (lf 3309935) (lf 30239724216359)) (node (lf 797232803100295312) (lf 53332622934096) (lf 125355869110316) (lf 797232803100295312)))) (node (node (node (lf 4630814725) (lf 99517749035156) (lf 55531914428452) (lf 138550545711156)) (node (lf 14228324501) (lf 35738289045536) (lf 131407076245678) (lf 14228774996)) (node (lf 53328528744465) (lf 909391) (lf 3211529) (lf 53328528744465)) (node (lf 1044931881915957384) (lf 136903762026697) (lf 98966247473176) (lf 1044931881915957384))) (node (node (lf 79791760605864921497911300) (lf 104466155454634) (lf 131407277777123) (lf 17047142454)) (node (lf 117658348617879) (lf 55531042086981) (lf 811059) (lf 136353669906516)) (node (lf 1400999) (lf 5839167571) (lf 3178801) (lf 1400999)) (node (lf 7449468967) (lf 53332555817045) (lf 94569274638376) (lf 7449468967))) (node (node (lf 1695903) (lf 532525) (lf 136904835899561) (lf 109964048269376)) (node (lf 972865490711117960) (lf 117661570236615) (lf 16712007896) (lf 15301738596)) (node (lf 10773348923201055662084) (lf 50583239688212) (lf 3178833) (lf 10773348923201055662084)) (node (lf 62126769446953) (lf 139103053766869) (lf 17047027752) (lf 62126769446953))) (node (node (lf 1677893651) (lf 106115691405471) (lf 68727060930637) (lf 15033172035)) (node (lf 10805829783) (lf 12175328519692063703106) (lf 16980476124) (lf 10805829783)) (node (lf 12282306727) (lf 972895731106496662) (lf 3219847) (lf 12282306727)) (node (lf 3557187603) (lf 53332488618016) (lf 138550008840236) (lf 3557187603)))) (node (node (node (lf 319495) (lf 531458844581576742) (lf 130307766132933) (lf 12214362166)) (node (lf 30238650343447) (lf 106115624206496) (lf 62129789829168) (lf 917583)) (node (lf 123705863954585) (lf 1712209) (lf 3244303) (lf 123705863954585)) (node (lf 102816082665643) (lf 123709622395033) (lf 10201096216) (lf 102816082665643))) (node (node (lf 110512261243017) (lf 4362559533) (lf 131407143297191) (lf 12482895930)) (node (lf 13745439023113) (lf 97926681115943859833552900) (lf 1728691) (lf 125358687682646)) (node (lf 1017911383730471076) (lf 5839151123) (lf 3350935) (lf 1017911383730471076)) (node (lf 12819226795) (lf 6241869909) (lf 105564391079976) (lf 12819226795))) (node (node (lf 3288473609) (lf 8389042221) (lf 1049465172316979368) (lf 117660629778496)) (node (lf 14631026843) (lf 44535120437257) (lf 8389615707) (lf 136354877866086)) (node (lf 12148121765) (lf 121510599237781) (lf 3211615) (lf 12148121765)) (node (lf 91882494649641645491191824) (lf 139103053717709) (lf 105564659515436) (lf 91882494649641645491191824))) (node (node (lf 46732801122323) (lf 140200686117047) (lf 139104127590605) (lf 16912449603)) (node (lf 12819095703) (lf 5436448837) (lf 17114710206) (lf 12819095703)) (node (lf 127005875314855) (lf 119311441764553) (lf 12080021511) (lf 127005875314855)) (node (lf 12550840499) (lf 123709555343520) (lf 105565196386356) (lf 12550840499)))) (node (node (node (lf 40133852209157) (lf 105015642742935) (lf 1044961022799544484) (lf 116560447045686)) (node (lf 47832446984211) (lf 680003) (lf 62129655382064) (lf 16912449615)) (node (lf 123708011454617) (lf 53331750363153) (lf 3211543) (lf 123708011454617)) (node (lf 7315267629) (lf 9150593986187843141784) (lf 117657945423896) (lf 7315267629))) (node (node (lf 385041) (lf 483381) (lf 1071983720075411622) (lf 123157785346106)) (node (lf 13745371906056) (lf 116561924391109) (lf 8121147447) (lf 138552827412566)) (node (lf 55528357437477) (lf 119861130461395) (lf 3342661) (lf 55528357437477)) (node (lf 1450033) (lf 68725987057741) (lf 13892911144) (lf 1450033))) (node (node (lf 14026940557) (lf 1564735) (lf 62129722712165) (lf 12885819456)) (node (lf 761877) (lf 43985364615176) (lf 2072701) (lf 16912449648)) (node (lf 125905692598437) (lf 990909030104334484) (lf 3342687) (lf 125905692598437)) (node (lf 106114751766697) (lf 53332690001951) (lf 13892943916) (lf 106114751766697))) (node (node (lf 29138736029701) (lf 140200551866551) (lf 138554371768524) (lf 123158724870216)) (node (lf 53328528793625) (lf 7315497029) (lf 3195139) (lf 53328528793625)) (node (lf 26391030841380) (lf 136904298930391) (lf 647175) (lf 26391030841380)) (node (lf 1532083) (lf 7181492323) (lf 13893009460) (lf 1532083))))) (node (node (node (node (lf 4630585349) (lf 12148162724) (lf 59930162274341) (lf 126455917625396)) (node (lf 46732801122309) (lf 7084410014100092207262) (lf 62129856897071) (lf 138551887888456)) (node (lf 6509830161) (lf 663631) (lf 3326211) (lf 6509830161)) (node (lf 1044931881915957412) (lf 123709622493385) (lf 16912449543) (lf 1044931881915957412))) (node (node (lf 40134926082057) (lf 855784546461073558) (lf 531485236082262054) (lf 12214730806)) (node (lf 118208171548823) (lf 55531042054213) (lf 1007699) (lf 123159530176596)) (node (lf 1400997) (lf 123709085524113) (lf 3309863) (lf 1400997)) (node (lf 4228259887) (lf 14698569883) (lf 136349643374616) (lf 4228259887))) (node (node (lf 1302673) (lf 4362510381) (lf 136904835915945) (lf 138550948364346)) (node (lf 7969714099905612644488) (lf 98531217785703672605851654) (lf 16712007896) (lf 136354475212896)) (node (lf 55528357404677) (lf 50583239802900) (lf 3195211) (lf 55528357404677)) (node (lf 62125695672361) (lf 8389369941) (lf 11275206696) (lf 62125695672361))) (node (node (lf 7674638256168252833928) (lf 11732417495893935505438) (lf 68727060930661) (lf 647235)) (node (lf 6375596055) (lf 647245) (lf 2072796) (lf 6375596055)) (node (lf 56628540153895) (lf 531476438915268630) (lf 3342703) (lf 56628540153895)) (node (lf 1466419) (lf 436900847076114464) (lf 126455380754476) (lf 1466419)))) (node (node (node (lf 2508919334607006007301) (lf 12148048020) (lf 59380406452260) (lf 17047126068)) (node (lf 1237015) (lf 12953567408) (lf 62129856716849) (lf 14362001487)) (node (lf 53330676293657) (lf 1712335) (lf 3326217) (lf 53330676293657)) (node (lf 1044931881915941000) (lf 119311307448473) (lf 100065759117336) (lf 1044931881915941000))) (node (node (lf 92919001391241) (lf 104466155454618) (lf 131407277777095) (lf 105565599039546)) (node (lf 963870386419859607) (lf 55531042021381) (lf 679987) (lf 138552693194836)) (node (lf 1466535) (lf 6107603027) (lf 3309873) (lf 1466535)) (node (lf 7449600047) (lf 68725987057755) (lf 98967321215016) (lf 7449600047))) (node (node (lf 113261375897744) (lf 8389140525) (lf 128108474212521) (lf 12885549120)) (node (lf 10404369013426501148690) (lf 126457663258823) (lf 16712007896) (lf 136354743648356)) (node (lf 11611218085) (lf 119311307530437) (lf 3244369) (lf 11611218085)) (node (lf 62125695639569) (lf 123709890928845) (lf 98967589650476) (lf 62125695639569))) (node (node (lf 29138736029715) (lf 140200686117051) (lf 68727060930605) (lf 15301640259)) (node (lf 12819112095) (lf 1794253) (lf 2089198) (lf 12819112095)) (node (lf 15503532199) (lf 118761685827734) (lf 10200743943) (lf 15503532199)) (node (lf 3959873587) (lf 123709823844560) (lf 17047060524) (lf 3959873587)))) (node (node (node (lf 581639) (lf 531458844581576726) (lf 1062977070778040516) (lf 109963377180726)) (node (lf 47830836387863) (lf 12953452704) (lf 508967238280806448) (lf 1695856)) (node (lf 123708011454623) (lf 53331750395977) (lf 3260687) (lf 123708011454623)) (node (lf 12550774955) (lf 136904298930329) (lf 109961363914776) (lf 12550774955))) (node (node (lf 109961364504713) (lf 532539) (lf 1071984270166999238) (lf 13893058618)) (node (lf 18143619768329) (lf 125907840344261) (lf 15168323762) (lf 126458199326806)) (node (lf 1351717) (lf 14430150867) (lf 3178821) (lf 1351717)) (node (lf 16040452267) (lf 53332555767885) (lf 11274838056) (lf 16040452267))) (node (node (lf 5435957257) (lf 1024053) (lf 8255299691) (lf 123158187999296)) (node (lf 6241394715) (lf 43985364631620) (lf 8389615675) (lf 138553901154406)) (node (lf 15369347237) (lf 990910679573217476) (lf 3244383) (lf 15369347237)) (node (lf 97318524526761) (lf 1008927827197329612) (lf 11543273516) (lf 97318524526761))) (node (node (lf 1677893637) (lf 140200686117039) (lf 139104127590573) (lf 13422420040)) (node (lf 1318945) (lf 6241787981) (lf 17114710206) (lf 1318945)) (node (lf 15503646887) (lf 136903762043093) (lf 12214255623) (lf 15503646887)) (node (lf 1482931) (lf 1859683) (lf 12080144436) (lf 1482931)))) (node (node (node (lf 40134925950981) (lf 104465887019174) (lf 1062975421309026468) (lf 117659958689846)) (node (lf 47832447049751) (lf 811075) (lf 974947) (lf 16913129596)) (node (lf 123708011454609) (lf 62127843385361) (lf 3277079) (lf 123708011454609)) (node (lf 792728653582860428) (lf 1794139) (lf 123155503644696) (lf 792728653582860428))) (node (node (lf 647185) (lf 8389091381) (lf 136904835916005) (lf 125356808634426)) (node (lf 17593863946248) (lf 125358017413317) (lf 7986798679) (lf 17047404630)) (node (lf 29139809902597) (lf 1744981) (lf 3211591) (lf 29139809902597)) (node (lf 62125695688749) (lf 6510321741) (lf 116559507521576) (lf 62125695688749))) (node (node (lf 10805715081) (lf 35738356211759) (lf 68727060930667) (lf 136352327729216)) (node (lf 414348759649124364) (lf 110514274869385) (lf 8389501021) (lf 2080880)) (node (lf 125906229469349) (lf 1761367) (lf 3162479) (lf 125906229469349)) (node (lf 97318390276241) (lf 12913148743045081579550) (lf 116559775957036) (lf 97318390276241))) (node (node (lf 46730922074117) (lf 140200551866543) (lf 130307430383788) (lf 125357748158536)) (node (lf 53330676293663) (lf 14832738501) (lf 3227907) (lf 53330676293663)) (node (lf 22542538801160) (lf 123709622509721) (lf 14227767303) (lf 22542538801160)) (node (lf 1482805) (lf 15504023779) (lf 116560312827956) (lf 1482805))))) (node (node (node (node (lf 2483200005) (lf 12148162708) (lf 59380406698052) (lf 12080513076)) (node (lf 117110136316053) (lf 1581121) (lf 13503516619794991923246) (lf 17047289928)) (node (lf 6510092321) (lf 647239) (lf 3350935) (lf 6510092321)) (node (lf 8560081976655523119240) (lf 136904298930389) (lf 92369177608216) (lf 8560081976655523119240))) (node (node (lf 79790579942186610048679940) (lf 1531963) (lf 531481387455791142) (lf 136351656640566)) (node (lf 118209782161559) (lf 46734143692805) (lf 1007667) (lf 125358553464916)) (node (lf 1466533) (lf 1008921229322191048) (lf 3326247) (lf 1466533)) (node (lf 7449485359) (lf 120960977617050) (lf 138548666662936) (lf 7449485359))) (node (node (lf 1433745) (lf 532533) (lf 128108608430249) (lf 17047175226)) (node (lf 972861642219094152) (lf 98531217821735768159698950) (lf 2040040) (lf 138553498501216)) (node (lf 55528894275589) (lf 46734747664404) (lf 3244363) (lf 55528894275589)) (node (lf 62126769446957) (lf 123709890978005) (lf 136350717116456) (lf 62126769446957))) (node (node (lf 3025491222364862709779) (lf 106115691405495) (lf 62129722662989) (lf 14227767363)) (node (lf 6375858207) (lf 745551) (lf 16980476124) (lf 6375858207)) (node (lf 56628540203047) (lf 118761685926086) (lf 3252619) (lf 56628540203047)) (node (lf 3691421747) (lf 53332622934048) (lf 11543642156) (lf 3691421747)))) (node (node (node (lf 73735) (lf 1499191) (lf 130307766132963) (lf 102266795671606)) (node (lf 30238247673875) (lf 12953567392) (lf 62129722499121) (lf 15033172047)) (node (lf 53330676293649) (lf 1695943) (lf 3162383) (lf 53330676293649)) (node (lf 58827831877675) (lf 136903762026649) (lf 102264782405656) (lf 58827831877675))) (node (node (lf 110511187435657) (lf 102816283967642) (lf 131407277777063) (lf 12482797626)) (node (lf 117659959279767) (lf 97926090784102505085681668) (lf 549504032302579762) (lf 17047388244)) (node (lf 1859751) (lf 5704933395) (lf 3309885) (lf 1859751)) (node (lf 11879702695) (lf 6510321755) (lf 100066832859176) (lf 11879702695))) (node (node (lf 1187857) (lf 1024065) (lf 136904835670185) (lf 13893107776)) (node (lf 120409073901723) (lf 126458200178887) (lf 16712007896) (lf 138553766936676)) (node (lf 12148088997) (lf 121510330785941) (lf 3342673) (lf 12148088997)) (node (lf 62126769446929) (lf 139103322218709) (lf 100067101294636) (lf 62126769446929))) (node (node (lf 46730922074131) (lf 106115691372719) (lf 68726792429645) (lf 917571)) (node (lf 10671579287) (lf 14631420108) (lf 17114710206) (lf 10671579287)) (node (lf 100617059377319) (lf 118211594469526) (lf 11274616839) (lf 100617059377319)) (node (lf 3691405331) (lf 123709823844512) (lf 100067638165556) (lf 3691405331)))) (node (node (node (lf 1122313) (lf 531454995955236886) (lf 1062977070778040484) (lf 12214460470)) (node (lf 47832447000599) (lf 565315) (lf 508967238280806448) (lf 16643981391)) (node (lf 106113677861009) (lf 62128917192781) (lf 3293455) (lf 106113677861009)) (node (lf 102266259734699) (lf 136903761928345) (lf 10201194520) (lf 102266259734699))) (node (node (lf 3020005381) (lf 8389140539) (lf 1071984270166999206) (lf 116560715481146)) (node (lf 18143619751945) (lf 125908377215173) (lf 8121147495) (lf 14362214486)) (node (lf 29140078370853) (lf 14698586323) (lf 3195205) (lf 29140078370853)) (node (lf 16040583343) (lf 68725987057749) (lf 109962437656616) (lf 16040583343))) (node (node (lf 5436219409) (lf 1024045) (lf 4501501009324950700074) (lf 125357211287616)) (node (lf 270357) (lf 40136872591368) (lf 8255266875) (lf 17047535718)) (node (lf 15369412773) (lf 990910679573217428) (lf 3277151) (lf 15369412773)) (node (lf 106114751783085) (lf 53332690034775) (lf 109962706092076) (lf 106114751783085))) (node (node (lf 3556974613) (lf 140200686117023) (lf 130307497500845) (lf 116561655005256)) (node (lf 2214846489) (lf 7315529805) (lf 3162371) (lf 2214846489)) (node (lf 1384489) (lf 119311441764505) (lf 12482723847) (lf 1384489)) (node (lf 12550856883) (lf 6913040483) (lf 109963242962996) (lf 12550856883)))) (node (node (node (lf 22541666230281) (lf 104465887019158) (lf 1062977070777794724) (lf 123157516910646)) (node (lf 84023517438318590189256710) (lf 1613893) (lf 974931) (lf 2080847)) (node (lf 1008894837821472912) (lf 62128917192721) (lf 3277083) (lf 1008894837821472912)) (node (lf 1062946280693907620) (lf 6376104027) (lf 125354526933016) (lf 1062946280693907620))) (node (node (lf 647199) (lf 483373) (lf 128108608659657) (lf 126456320278586)) (node (lf 17593863929864) (lf 1630279) (lf 7986798647) (lf 125359358771296)) (node (lf 55528894308389) (lf 46734814781461) (lf 3227975) (lf 55528894308389)) (node (lf 62125695688745) (lf 8389402717) (lf 117659019165736) (lf 62125695688745))) (node (node (lf 11879456905) (lf 35738356211743) (lf 62129722712109) (lf 138551351017536)) (node (lf 2214846487) (lf 7969930299079227113608) (lf 68727664902236) (lf 138555109113976)) (node (lf 125906229502117) (lf 531476438915366982) (lf 3211631) (lf 125906229502117)) (node (lf 106114751766673) (lf 1843297) (lf 117659287601196) (lf 106114751766673))) (node (node (lf 46732801155093) (lf 140200551866527) (lf 1957999) (lf 126457259802696)) (node (lf 2214797329) (lf 15906480325) (lf 3252619) (lf 2214797329)) (node (lf 26391030841352) (lf 136903762043081) (lf 14362001415) (lf 26391030841352)) (node (lf 3557072917) (lf 1876195) (lf 117659824472116) (lf 3557072917))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf9a372c2b706a9 0xfaa373c3af07ae 0x8521dec317077a 0xf6c12f8361095a) (w 0x121421246e9813a 0x25c1b146eb82ce 0xd0a377c4c10ddb 0x18c431e8637054a)) (q (w 0x143c2b4852a8de3 0x1bce1e784e08a57 0xbac27e85670a8d 0x11c14246f58002) (w 0xf441774285808a 0x23410a46f78792 0xf4c17746f986de 0x13fc27e46fb8796))) (q (q (w 0x15ac28844ff8002 0x1bf6000804309f6 0x81a37fc38f0991 0xa7c1a3470180d2) (w 0x45408e804c8e07 0x10c28385188e0b 0x83228cc5410a0f 0x15a42844707810e)) (q (w 0x1c26021802b0a1e 0x13c2385c1190099 0xcd41b3470d84e6 0x1c460b284248e1f) (w 0x2a2389c45909c5 0x41c1f3471581de 0xe3c26547178772 0x1c6621e84c68997)))) (q (q (q (w 0x106a38dc25b09e1 0x2aa1a6c4b1069a 0x1c7610e822101e6 0xbac288856b0a89) (w 0x4a425a471f8086 0x1392094c1f5040a 0xdd4264435386a6 0x1c8e21e84c48e43)) (q (w 0x1c961cb83810d71 0x178a267c397099d 0x11d4274472782b2 0x56c22681868e53) (w 0x1cb623a84e28e57 0x1cbe0ed81590305 0xd2a398c44f099d 0xea427347338772))) (q (q (w 0x1cde19583468e6b 0x13c2062c11b0189 0x7d4102473984da 0x95c11f86448e77) (w 0x1cfe0a782048e7b 0x8823a0c1d90099 0x1d160b5874383f2 0x84a135c26b0099)) (q (w 0x9cc277474783ce 0x1d2e1fb840a8e93 0x106a3a6c1e70401 0x10cc27a474f856e) (w 0xdae164836a8867 0x138227ac4f10d91 0x1cd217ec2ff05fa 0xff420d473588b2))))) (q (q (q (q (w 0x1d4e0a982048ea3 0x10523aac1530415 0x1d342d7475787fa 0x6ce0d9804c8eb3) (w 0x1d6e12282490bd5 0x87a0b7c16f0099 0xedc1f5475d84ce 0x9d413b804c8ebf)) (q (w 0x17423b1c28f0ec3 0x87a3b2c2450462 0xea4272476784f6 0x8bc07681b28ed3) (w 0xa32074c0e9045a 0x9a413541b383b2 0x9f413f804c84d3 0x44c07684f484d7))) (q (q (w 0x9e613c822a81db 0xdba27ac54505d5 0x116427445458592 0x1db615b84148ed7) (w 0x8aa13cc19304f1 0x46c14a476f832a 0x182409f86cc8ee3 0x1dd619583608ee7)) (q (w 0x1dde16784470595 0x73c3bcc31f0935 0x1df62b584fa8ef7 0xbaa3bfc3f70811) (w 0x13227cc4f90a86 0x1c3a2a1c0610362 0xcdc1aa47818592 0xadc21f841a8f07)))) (q (q (q (w 0xcdc1ad478587fa 0x14542b0853086b7 0x1e1e0f982048a63 0x1e260fb82670459) (w 0x5ea1adc3cb06b5 0x4c10b478b82ca 0x10fc21c478d8022 0x8823c7c3fd0592)) (q (w 0xc6416c4791814e 0x44e089870a8f27 0x84a385c4a30811 0x602130c16304c2) (w 0xae420e47958272 0x1e660b5821c8f2f 0x105a3cdc07f068d 0x12dc36b479d8882))) (q (q (w 0x1e8601280be8f3f 0xe0c26447a38206 0x1e9e152834a8f4b 0xd1a3d4c2a50e6d) (w 0x10223d5c40b0952 0x1e9a3d6c3f708d2 0xa9420647af8772 0x1ece1fb84068f63)) (q (w 0x18aa2a3c54705d5 0xc641f547b58976 0x1ee618c82da8f6f 0xd123ddc0790f45) (w 0x5cc10e47bd8656 0x1f061cb84c88f7f 0x81a3e1c4430989 0x144402147c5810e)))))) (q (q (q (q (q (w 0x1f1e08183ea8a23 0x7460e8852b0085 0x14ae0ef81d70099 0x8523e4c2c1084d) (w 0x1c723e5c0970982 0x5840bf47cd82d6 0x1f461bd84c88f9f 0x1f4e10084ad0689)) (q (w 0x1d323d9c2a50f65 0x23c37e47d5827e 0x1ac00047d78126 0x10c289856709fa) (w 0x1f66252834489fb 0xb8a3edc3b70689 0x1fc05f42e38066 0x82425983588fbb))) (q (q (w 0x1f8611b86468fbf 0xb623f1c1f5040d 0xf2c1d347e58636 0x1a8437b84e48fcf) (w 0x1fae0f382168fd3 0x13223f6c38b0991 0x7cc10547ef8722 0xbae2a482ea8fe3)) (q (w 0xa32111c1730445 0x100425a454983b6 0x1fd604b80ba8fe7 0x229cc5670a71) (w 0x62a27bc56909ee 0x654099418b8062 0x1fe615287aa8fef 0x13c23fdc08d06d1)))) (q (q (q (w 0xc6424d47fd84f6 0x11c423686ca8fff 0x200e19583629003 0x12941a14805857e) (w 0x1960168064900f 0xc94404c76109e1 0xa04141804c9017 0x1d060f087408503)) (q (w 0x132406c70d0b21 0xd9a407c27104de 0x28c0b748118742 0x10620b7c21f043a) (w 0x1d4220cc15b07fa 0xcfc205475182b6 0x129426f433f8952 0x205627b85349027))) (q (q (w 0x85a40bc32b0685 0x12ec30e4819811a 0xe8c116481b8972 0x14562b08514903b) (w 0x99613285310085 0xd12298c1bf039a 0x1a84134481f80fe 0xb241b6426984da)) (q (w 0x208e11e86469043 0xd0a412c15b083d 0x9b42794827867e 0x20ae09684b49053) (w 0x4fc2cf412f825e 0x1a84407482d8b0e 0x1c342f6480f84e6 0x20c60fd822e905f))))) (q (q (q (q (w 0x1dba419c47705dd 0x204c3ed476f83f6 0x20d625582009027 0x137a219c4330449) (w 0x13ec0004837876e 0x5c60b881b889f7 0x6e6000877d0a35 0xb8a28ac5150085)) (q (w 0xb2421a42e38592 0x1df61fb84248a37 0xc9a245c3110915 0x7d43a9430d861a) (w 0x150e1888542864f 0x28204fc011013d 0xc1419040a18022 0xb0e00a82c28643))) (q (q (w 0xb1a162c0150589 0x3c01342c7802a 0xa60078028804f 0xaba015c00f0055) (w 0xa5c15942af852e 0xf7618483dc8567 0xac2243c30b090d 0xc1419142b1852e)) (q (w 0x5a600981688647 0x9e23a9c1f50ea9 0xcdc3f3427983ee 0x106622084188eab) (w 0x13c2375c4bf0dd5 0x3c38442838506 0x12e02580e88e13 0x1ba2074c07f0ff1)))) (q (q (q (w 0x443eb46e98982 0x14c60e585308faf 0x2282c5050001 0x140c00045018a02) (w 0x140e28980428003 0x10a287c50f0085 0x15a42a840438a2e 0x145e2b4855c8a27)) (q (w 0x14da287c5690a1d 0x15ac27d45378ad6 0x13d62b584f489f7 0x140229fc5670a7d) (w 0x156400045018ac2 0x10e2ac80428003 0x149a286c5330a19 0x14cc28245278a66))) (q (q (w 0xb0e14c82c28a0b 0xb1a162c2990589 0xc1c16142c78532 0xb1618382c48587) (w 0xb32163c307058d 0xc3c16542cd861e 0xb3e18782ce8597 0x52a187c30f0eed)) (q (w 0x13fc290854708de 0x79c10a414b89ee 0x14ce1d188308a43 0xa4a2a8c1750f3d) (w 0x1140f1455983b6 0x8d412585d083c7 0x158617f82ba8abb 0x1eb22b3c41b082e))))))) (q (q (q (q (q (q (w 0x146416345698276 0x71424d4519860e 0x1dde38d87ca8ad7 0x1f5a3f3c4f10c19) (w 0x4e400647f982c6 0x20401b82a7003a 0xde0128792801b 0x4e635d837f0d09)) (q (w 0xbba153c2350c89 0x1c7a418c3690672 0xdfc2624839862e 0x1ec241ec4431077) (w 0x8c4322483f88d2 0x210e09f82009083 0x19a422c32f0689 0x1f5a033c32f011e))) (q (q (w 0x211e05f80b9003e 0x1d8a424c0250301 0x8023b1c29503be 0x14fc162484b80fe) (w 0xafc16a42c58a06 0x213e18983f0909b 0xbaa428c47f0925 0x102a429c3ab076a)) (q (w 0x6c42454855854a 0x7c410241b189de 0xff421e841690af 0x1e41dc834490b3) (w 0x217618c849890b7 0x217e0e5810d0515 0x13b230cc61905dd 0x4ec204486188fe)))) (q (q (q (w 0x17ee2fd82ee90c7 0x13e42a5486588e6 0x3c05d44f98646 0x1dac20448678022) (w 0x193e32782ee90d3 0xa5414782710a55 0xad421f841490d7 0xcb41d5834490db)) (q (w 0x116c1fc840890df 0x189c38686e090e3 0x21d6118865e90e7 0x1f0a43bc1530bd5) (w 0x9cc14748798722 0x21f6233854690f7 0x13d22ddc5bb05dd 0x21fe438840d0556))) (q (q (w 0x220614d829d095d 0x13ea050c1b90141 0xd1a0dcc06f00fa 0xd12441c29b052e) (w 0xbe41a3488581b2 0xc241f442f9868a 0x10142494887860a 0x6fc0d481ad02f6)) (q (w 0x222e0e5828a9113 0xd2a2b1c563090d 0x126217ac2f505e6 0xf9a446c3050616) (w 0x7c4103488f87b2 0x4400780bc9123 0x22040f686129127 0x225e012817c912b))))) (q (q (q (q (w 0x13fc28884830a8d 0xc0bf489989f6 0x4d40bd489b82f6 0x227e08283ea913b) (w 0x22860e281cb0ba5 0xbba451c4bb0bdd 0x3fc05f46958d2a 0x1a2c17748a5803e)) (q (w 0x229e386861a8d17 0xd1a34ec69d05dd 0xbac282832f00de 0x22a6233845b080a) (w 0x21c443f846709e9 0x98e131821490ff 0x144e29a851307b9 0x892455c1030171))) (q (q (w 0x5040c0417582ea 0x4d410642258032 0x84c3fc8214915b 0x1e5600c8794915f) (w 0x12d2458c4810845 0x1c342d748b38672 0x160c38f48b58976 0x1c0a2c1c6910cda)) (q (w 0x220c38f466d80d2 0x10fc20b470390ce 0xfe437a441787fa 0xc2c2484867853a) (w 0xa5c1a148b7860a 0xc241f148b98536 0x55c10248bb860a 0x137a45fc1f1117b)))) (q (q (q (w 0x58c0bf48c188d6 0x9416b48c3837e 0x3ec04980bc85af 0x231e0dd8492918b) (w 0x82a464c32d0685 0x14b40e948cb83ea 0x8dc11e85f283a7 0xab40a087aa8a5b)) (q (w 0x233e0af8204919b 0x98a465c0691195 0x982468c1ed0126 0xfe4203426183da) (w 0x23560af841c91a7 0x235e0d581a702f5 0xf9a46cc32f095d 0x218a06fc0df01ca))) (q (q (w 0xcbc1a348db87f2 0x17dc221860491bb 0x23860a9885691bf 0x1d7a471c465106d) (w 0x8223afc31f0216 0x158420d48e583e2 0xff421c812310b2 0x4043d04561887a)) (q (w 0x12a41a1485980f2 0xdec26248e7880e 0x23ae238886291d3 0x9342f883270ba1) (w 0x128c20348ed8492 0x238e23288e3054a 0x142a477c1f5119d 0x13ea29bc2af0a6e)))))) (q (q (q (q (q (w 0x7143c548f183de 0x7c4110478b8276 0x118e23188da91e7 0x236e00c8075017d) (w 0x4e247ac2bd06a9 0x2a209cc7bd0f4e 0x4e436748f781d6 0xfac18c86850892)) (q (w 0x1b6c1dc810300f2 0x1fec05c41398d8e 0x4e609c84c88ff7 0x102a47cc2470cbd) (w 0x1fbc22948fb827e 0x100c0bb81390842 0x4fc41a88fa8fdf 0x23f63e886ba906b))) (q (q (w 0x101a47fc0790e6e 0xa9447f49019152 0x1fbc36a84430d0a 0xdec1b647ef8272) (w 0x1d760fb875c91ff 0x1ef416c83a9109d 0x23fc35d484f8582 0x2ec07a808d109e)) (q (w 0xb3401280790f42 0x10f422486d50d0a 0x1fbe09c87ef0d9e 0x23f2427c1590f0d) (w 0x112c34286cf0f52 0x4e43f785c9089e 0xdd4387413980f2 0x23f613b84f08fdf)))) (q (q (q (w 0x174a47fc1470401 0x18b4296824111c2 0x23b611b88ec91c3 0x240e12482370be1) (w 0x1404071851d013d 0x22043c682170426 0x14761e784e4813f 0xbba440c3fd0871)) (q (w 0x112c26349058c6a 0x1bee31a86fa920f 0x1392484c6eb0fad 0x41c1f546fb8df6) (w 0x1322485c3b90632 0xcf4378490d870e 0x1fc41a490f8656 0x1bde31a86f6906b))) (q (q (w 0x6dc245491189ca 0x191c489c4f109da 0x20d61528834922b 0x18dc48bc7bb0c61) (w 0x18ec264872106fe 0x1c3432349199222 0x1fc44885f09237 0x78414a491d80d2)) (q (w 0x1ebe03c87ae923f 0x18f431887210c6e 0x24642d8844b089e 0x246626389110c76) (w 0x13c427682750915 0x163a491c6471243 0xb5248cc9190f4a 0x114a492c3190582))))) (q (q (q (q (w 0x1da448749278842 0xe5c20189190c72 0x24a6264838f0c6e 0x24a431e87191245) (w 0x24a61cc84c89247 0xea43de492b85a2 0x163c31c891d09ca 0x247648c89230c6e)) (q (w 0x109423f84ed0c8d 0x12f448e860f02ca 0x110c31f83f70c72 0x2464491892b0c62) (w 0x109631e84c71222 0x18ec2128449122d 0x248c2c784c71222 0x113c49444258c6e))) (q (q (w 0x248c26384250b62 0x109637d89191222 0x18b4488890b0c75 0xc0c2724425884a) (w 0x245e271847d0607 0xcac267885b0b1d 0x2452267c83b0c72 0x109431884cf0886)) (q (w 0x1f0a212c9110c76 0x1bec31b44cf8716 0x124a212c4251077 0x1114263491188d2) (w 0x246603b87a2922b 0x20e2212c4250c81 0x12a42114839863e 0x248e19a8354923b)))) (q (q (q (w 0xd7a22dc45b10f9 0xaec20a487d8656 0x24ae0ac82049253 0xfa2496c1370301) (w 0xcb4480492f8632 0xa94074879b0952 0x5d60fc817481d3 0x101a480c91b0c59)) (q (w 0x21c3ef4931853e 0x24ce25184de8fbf 0x1fea49ac2c105b1 0x23bc31e493780d2) (w 0x191423684650ba2 0x1fc3ed48ef884a 0x23b448049398656 0x101a49dc4250c8a))) (q (q (w 0xedc378493d9266 0x1bc61688403067a 0x1c7a487c3b7121d 0xf8c1ebc3db07ae) (w 0xc643c984850046 0x10a41fd86410582 0x15dc3178633084e 0x24ec30781650982)) (q (w 0xd0c150863b0582 0xcac2128645076e 0xe5431d838f0c6e 0xa9416a40238992) (w 0xe3c09185668543 0x10f41fe87230872 0x18dc19586f08853 0x19141ca838f0c76)))))))) (q (q (q (q (q (q (q (w 0x10a4264863d084a 0xd7416580230c7e 0x1e9431c402385a2 0x18da011c58f0046) (w 0xe3c31c863b121e 0x10943228383072a 0x16c416884c9120e 0x18c2011c58f0046)) (q (w 0x8e2c780230f82 0xd8a0dcc1b90175 0x1e4e10b8429895a 0x13c2487c8f10a21) (w 0x2a61b680a901e6 0x12fc04b82c10f25 0x1fc47785f0927f 0x128c01187db09be))) (q (q (w 0x109432283b70952 0xdd41bd86370c76 0x8c0b2893f0c72 0x18c4264893b0c1e) (w 0x79c45e85f091df 0x22f649d860f03ca 0x24224a0c1570e75 0x212c09e82170ebe)) (q (w 0x18f445e89410be2 0xdec31b863b11c6 0x18cc47784c906ea 0x12fc21286450c5e) (w 0x594318893f0c72 0x190449d860f0046 0x79438083448ebf 0x25c49c85f1042e)))) (q (q (q (w 0x18dc31c832b076e 0xe441c5837f0c76 0x12fc0b2875f0992 0x24ec30784250c8a) (w 0x110c1cc475f8046 0x2c419e84c70992 0x8c1ae875f0c7e 0x9438080ba917b)) (q (w 0x18fc01184cf0c62 0x79c2f881e50ebe 0x22f431b893b0c1e 0x24ec3078023012e) (w 0xa943808346899f 0x18c431e83870c6e 0x133c43c87190992 0x12b40f2875f0c7e))) (q (q (w 0x24ec30781e70be2 0x18c43788636899f 0x1c6441e87210c7a 0x1f4431d84250c8a) (w 0x18fc25684cf0c72 0x238c31e44cf8ebe 0x1094322843d0c82 0x18dc263875f0c7e)) (q (w 0x20f431884c906ea 0x1d7c31f87d10c76 0x58c37e46f18c72 0x1c0608580bc8dfb) (w 0x21e604b80250179 0xc6424d85310f95 0x1914232887901f6 0x18c421e863d084a))))) (q (q (q (q (w 0x1d7c31f86410886 0x183c26786f1098e 0x8c31985771276 0x58c03a84fc8a63) (w 0x18da27ec2170176 0x9416d82a5121a 0x18f422186310046 0x1d7c31f84c7087a)) (q (w 0x1f2a298c5310c76 0x21e604b80bd01c2 0x18cc298831d09fa 0x130426785770c5e) (w 0x190449d860f012e 0x131c2218631004a 0x8c378875f0c7e 0xa5407a80bc863b))) (q (q (w 0x133e3908639012e 0xa5407a8079017d 0x133c31b40f58046 0x8c49d860f01ea) (w 0x3d60f088088047 0x16c431a80230c8e 0x23b43164023863a 0x8e21286450046)) (q (w 0x564397812b0339 0x95412b85f10ba2 0xa54146876100b2 0x191c476862d01ea) (w 0x16c421286450c6a 0x8e0118017063a 0x2e207ac0050565 0x23c033834501aa)))) (q (q (q (w 0x126a033c079065e 0xac029c05300aa 0x3641d980bf1152 0x33406e40d580f2) (w 0x2e4015809300a2 0x22642484051817e 0x40c07f80f70642 0xcb4155840500a2)) (q (w 0x147c06a83450696 0x13dc28085090a96 0x79c47f80e900ce 0x18cc32080790e9a) (w 0x1bec31b85770c5e 0x19e0f3877680a3 0x18d4382827509e1 0x33440583f0819b))) (q (q (w 0x4fc20640cd8c6a 0x32c07580c681ab 0x122413a84ee818f 0x13dc29a82ae81bb) (w 0x20ec04187d2863b 0x109609f82550c8a 0x4fc25580db0401 0x191421283a910d2)) (q (w 0x1912212c13f04aa 0x10942d844cf84aa 0x102439a8344884b 0x1bec25584ad0c6e) (w 0x33432344fd8402 0x18cc32080e90c62 0x1bec31b85770c5e 0x51c37b82470c5a)))))) (q (q (q (q (q (w 0x1dc2066c07709fa 0x9442e840e983b6 0x91c316842501d2 0x3a4066858e81d3) (w 0x58404f40cd899e 0xcc252832f0306 0xab409a8631068a 0x1ccc3de874d054a)) (q (w 0x33431d80830772 0x2c412885d103b6 0x12ec21282470c5a 0x20ec0f380230c86) (w 0x246c12a86450c1e 0x240204fc2470c5a 0x14430740cd848e 0x5dc04f858f019a))) (q (q (w 0x14612a8645084a 0xd1a04fc4ab0811 0x33620288a9065a 0x3a61a384a9080d) (w 0x4fc0f5806d0401 0x133e3ec84de884b 0xbba27ec0830f79 0x23e2280c69908e6)) (q (w 0x1dc2cc451f84aa 0x17c0c445318106 0x3bc055405f830a 0x20e424684568157) (w 0x1236386862881df 0x1e622a5c1f50e7d 0x7e43e6457783f2 0x10b621684ec8c6b)))) (q (q (q (w 0x63e240818f08ad 0x18fe11080f30439 0xaa615182a90de9 0x1eb2378c3f70f91) (w 0x2ac10f41438286 0x622055c1f70f12 0x2aa01ac05f006a 0x1104440405f84ce)) (q (w 0x99c0fb821c8157 0x1bee0b980aa8def 0x3ba39fc91d06c5 0x1a8417740ef891e) (w 0xb405780c8891f 0x59449f40af808a 0x1dc604b88aa8ebf 0xd0a26cc4d9095d))) (q (q (w 0x6448747778752 0xb0c4584019803e 0xcbc282854105d6 0x8c3214789865a) (w 0x1a6634c82ee8c87 0x12a2edc5db05dd 0x15443da4045808a 0x146600a85188097)) (q (w 0x23822a8c3fd10d9 0xa5c18e479991da 0x1cfe25e873e863b 0xf5a37ec0130df9) (w 0xa5c15443d78612 0x6600780188553 0x3ba3e4c30b1131 0x843f240ef860a))))) (q (q (q (q (w 0x1f6600f87008f9b 0x85a20ac4b10829 0x1fda3f2c4bf02ca 0x1fde0fd8401029a) (w 0x218a404c37d07dd 0x4f427f480b87ee 0x20ee00f80bc9073 0x3a2434c1570415)) (q (w 0x9b4115486d854a 0x226603488ac9103 0x22b649984cf0812 0x2332458c06f1089) (w 0x33410048bd80fa 0x802066c07f11fe 0xf4c30c48cd813e 0x7cc10348e18796))) (q (q (w 0x240618184e291df 0x1242484c47905dd 0x11dc3cb490f8632 0x72c2d6479782aa) (w 0x222c36d491b8c0e 0x1d663ac85ac923b 0x13ea3fbc16d0fed 0x217249cc8b900e6)) (q (w 0x24fe276893b88fe 0x1bb24a1c16102f5 0x940bf46ed8656 0x8642508210928b) (w 0x38e07180b88423 0x86618884ed0d41 0xc460f7808f042d 0x141a350c3770e1d)))) (q (q (q (w 0x57c3f84947821e 0x221606b88849293 0x23324a5c0871121 0x35c1f348cd827e) (w 0xb041af40db81b6 0x42918148929b 0x148e18f889e8293 0xb8244fc0550931)) (q (w 0xa943cd42e1853e 0xb241b9870e8f37 0x253e41a86a88e1f 0x13941e883c90d31) (w 0x1b2c4a7868092a3 0x1a8c41a86b2929f 0x128442549538cf2 0x2343ae4955827e))) (q (q (w 0x255e4aa86ce8ebb 0x10224acc4a11085 0x256e09f849d08ca 0x12841ab80690401) (w 0x111422185b692bb 0x111421e85c292bf 0x16dc3cd85c292c3 0x207a2dbc49f0b7a)) (q (w 0x54401a45c3893e 0xd5417e82bc92c7 0xf2c1e98698857b 0x258e220896292cb) (w 0x130c118876f0c85 0x25a611d864292cf 0x130c33084f104f6 0x190c3cc887492d7))))))) (q (q (q (q (q (q (w 0x94c2e947998986 0x1aea3adc75b0cbe 0x186a43ac6290982 0x25b62d7862112aa) (w 0x194a4b7c2470cc1 0x91c4b8c6110982 0x184425f865892e7 0x21d4124897092eb)) (q (w 0x13610c804c92ef 0x44a382c2190e09 0x8640b741138432 0x1d8610c876082df) (w 0xa02135c21904d5 0x86417742818432 0x20c610c883085df 0x21aa295c2190a55))) (q (q (w 0x8643b1486b8432 0x20ce10c88328ec7 0x1d02484c2191211 0xe7c1ee42198432) (w 0x156c1ee439f87d6 0x1d0625e86d48ab7 0x179230ec4bd0c39 0x1aea2f2c5df097a)) (q (w 0x130435a47418e82 0x12fc30e49798c46 0x19fc03b87a08c3b 0x188426086b28cff) (w 0x1854260867892f7 0xd361a684b492fb 0x196632984bd0cb1 0x193a30ec61d12f1)))) (q (q (q (w 0x48c1a6497987a6 0x12fc314412d825a 0x12f435e434d8daa 0x1e663fe87988dab) (w 0x1b5436b497f89b6 0x87421784ee9303 0x8c432181f704f6 0x260e0e5893e885f)) (q (w 0x259a4c2c72d0bd9 0xdec36a496784f6 0x47a36ac6c90dae 0x21ec146828300c2) (w 0x2c41ba897d04e6 0x1a1c123864b0992 0x47c4258676823f 0x12844af867d027e))) (q (q (w 0x47e26384430e32 0x195c4bd805f12d1 0x257e09f84088507 0xa0c4c3c5bb093a) (w 0x240427284590796 0x1b42141c0b109c6 0x1b8c2e586dd12b6 0x262638c84c7088a)) (q (w 0x21d632f870d10e9 0x25da4bfc70d12fd 0x8f4321897f0e72 0xdd4141898910ea) (w 0x91c22287190992 0x1aba43ac4c3098e 0x25de2e586d1106a 0x257e24e895f0d4d))))) (q (q (q (q (w 0x1c6443a849f103e 0x13941d484e308b2 0x25843cd85bc903f 0x131c40f8445093e) (w 0x47e43a83df023e 0x1a9c356846512bd 0x1fc3ed89568d4f 0x16dc24f894f0d4e)) (q (w 0x1c642228875023e 0x25ea08fc4c70886 0x1872353c6570e1a 0x196411d864300be) (w 0x132426180b106ea 0x170c357405f848e 0x1e6e4b589748b87 0x13941d489210b85))) (q (q (w 0x91c08f879b00be 0x1e6e12a86e280bf 0xa323ccc79912e9 0x8f4321826d0362) (w 0x1e6c3cc84c3069a 0x1e6c3cc870d048e 0x17e08f805f048e 0x1b24343890d12ed)) (q (w 0x91c2618282823f 0x6c62638719088a 0x6c41cc83c9130d 0x138c48084e508b2) (w 0x110c08f86a70992 0x91c38c805f088a 0x1b1a0d8c0b1098e 0x170436186bf12b6)))) (q (q (q (w 0x131c2228719121a 0x255432b428380be 0x1c344b6434d8ca2 0x16dc4a984c1069a) (w 0x47c12381b10506 0x131c22287190886 0x20d4352411f80be 0x1c842e086bf0cf6)) (q (w 0x1c64221811f0fa2 0x47e02f84c7088a 0x19640d8c70d0c39 0x17c08f86d5048e) (w 0x1c3430f42838992 0x195436084bf069b 0x47c36a82830fa2 0x17e264824700be))) (q (q (w 0x47e35184c10c35 0x1972141c2490e81 0x1a9e02f85b7848e 0x1ace359807712b1) (w 0xcd415b808906b1 0xdcc1b3408986e6 0x1b560fc84b48d83 0x12d23a0c2310b61)) (q (w 0x14b4316479983ee 0x1dce3b982008a5b 0x18b23e8c2470ca9 0x207e13d87db8476) (w 0x21d625d861109e2 0x8f431681f70ecd 0x25bc12388748ecf 0x1d02353c6a710eb)))))) (q (q (q (q (q (w 0x2594272490d84f6 0x1b7a4a9c05f129f 0x17c355895304aa 0x1cb412885e892a7) (w 0x190c136876e92ab 0x17a402f86e1047a 0x17c4aa86df04a6 0x1a9c0fe84a10ee6)) (q (w 0x1dce4a9807f00be 0x139448083cb091d 0x12d40fb8822891f 0x1ed44ad86d107fa) (w 0x12e435e83350f3e 0x1b743b9848f0dc6 0x1dc10048238d5e 0x254e2508785026a))) (q (q (w 0xdcc03b81030ff5 0x12dc4a986b5066a 0x22435846b58972 0x12e405881fd0d6a) (w 0x1ac648c86788113 0x8ec30a87990c61 0x18c61fe80770f46 0xcd431881030cfd)) (q (w 0x12ec25c84b70d62 0x19fe23984e08c63 0x22431846b187a6 0x1dcc25d86a7069a) (w 0x18c611d86448113 0x1aca044c0891045 0x188a359c70f0972 0x12ec25b86b30e1a)))) (q (q (q (w 0x1e8c33e46b38d4e 0x19f6359807712b2 0x19f435f80771085 0x208c04487730942) (w 0xae615c82ee8113 0x22435384bb114d 0x170a044c8230ee6 0x22419e84e50752)) (q (w 0x127c42d45c38dc6 0x12ec353834d0112 0x22612a85c30ee6 0xd3602f89550dbd) (w 0x170e37182511309 0x19fa33ec70d1035 0x3441d3467f87a2 0x9b430c83c90672))) (q (q (w 0x19f4278827304ee 0x12ec24684bb0cfe 0x25721a6c34d0b86 0x170e1e7833506e2) (w 0x1af42e1884b0d5d 0x1b8c36884b9027e 0xd3402f84a10dc2 0x189a250c6a70112)) (q (w 0x170e02f84c10e1a 0xde436982c90151 0x20d43138683097e 0x147427886ab04e6) (w 0x1b7c36685c30d72 0x170e1a6805f0162 0x1854192837907e5 0x186c41a8705009a))))) (q (q (q (q (w 0x9cc13b82750c42 0x12ec33e851d09e2 0x12842e184bb091a 0x95404486a7069a) (w 0xd3611e86428113 0x22d4353448d84da 0x17c04485c70b96 0x1bdc11d86468113)) (q (w 0x1ed4044896f02e6 0x128602f86e10f3e 0x1eda28ec3d305dd 0x1fdc2f445c38206) (w 0x238427246158c86 0x91411886148cfb 0x22602f865d0112 0x224278826d12d1))) (q (q (w 0x1c3432e40898942 0x1b4c25f8627048e 0x17e250805f0112 0x197a044c2491081) (w 0x243a044c0890a5a 0x8ec307452d88fe 0x185638684f104da 0x22233fc2470fb5)) (q (w 0xc3c21b408983fa 0x954314430f8876 0x17c25d86148d67 0x215202fc6a70942) (w 0x113c16644a1893a 0xdb42668615888a 0x132266c383014e 0x10bc4b746a7805e)))) (q (q (q (w 0x1642217c96b098e 0x12f42d046b58f4a 0x1cb42f246f78b36 0x131c1cb8453048a) (w 0xa0c02f86f70992 0x91c35a42838cb2 0xa0e02f842f0506 0x8a217c28102dd)) (q (w 0x91411885e512ce 0x1642011c9150cb2 0x13342f2c05f048e 0x8e4b782830046) (w 0x16da141c4750839 0x12842cf40238046 0x165402f8719105a 0x13241ba837f0b32))) (q (q (w 0x12fc26085a10b36 0x16fa266c05f0b1a 0x128235ac5af0982 0x1e944b946f7827e) (w 0x102a266c023099a 0x127c24e834703fe 0x133648a84cc83ff 0x166e2c684c10b35)) (q (w 0x16862c684bf0b41 0x17c266861d0f4a 0xa9420340238046 0xce41b382c90d06) (w 0x127422c84790d32 0x8c2db44cd89c6 0x25943c082bc8047 0xa940ff42bd866a))))))))) (q (q (q (q (q (q (q (q (w 0x172c15288fa83ff 0x127436886870d5e 0x1c6426389150886 0x127602f85a90dfe) (w 0x17c24e870d0b35 0x20b425085948b37 0x166426384450886 0x17c2cf859b0e42)) (q (w 0x1bdc08f44458e32 0x1c344bd897d0d6a 0x1c6426389150886 0x1e94222849d0dfe) (w 0x1e944c0411f888a 0x168438684458b52 0x111224ec05f023e 0x12741c1805f0362))) (q (q (w 0x47e01184c9023e 0x6c608b81110099 0x1c34222c11f0dc1 0x47c4aa449d8046) (w 0x130415e86b88943 0x47c250849d0c4e 0x166e27884448b2b 0x1b3411c84cd0bd1)) (q (w 0x127431384c10d72 0x47c2ca86ab0942 0x11142cd826d0c86 0xddc15e44458046) (w 0xa5215ec6b90d56 0x7fc34144cd8432 0x130415e84450e4a 0x1284366849d0c4e)))) (q (q (q (w 0x7fe02f811f0b4a 0x7fc36f848d0b35 0x7fe08f80230dc2 0x7fc36984bf10e5) (w 0x1d0a011c023023e 0x12c110411f82e6 0x1af43da80a703f2 0x8c02f85a90972)) (q (w 0x7fe118858e8097 0x8c25c82470ca5 0xaf648085da8443 0x116423a88a10935) (w 0x12360418958888b 0x44c40483d11061 0x12cc40f84328227 0x1844053836906da))) (q (q (w 0x12e42f282470ca6 0xdb6011804b0976 0xea41a280d70f6d 0x196c18c844509d2) (w 0xddc3288655093e 0x17c2c883810c96 0x10ce123822106da 0x194421986f70cad)) (q (w 0x16441c0864b06ee 0x91c110836d00be 0x10cc3b3865e8867 0x91c2c88611014e) (w 0x8c02584bb00be 0x9ec0ff44338442 0xdf42c8858d09e2 0x17c1b682210866))))) (q (q (q (q (w 0x7fe011804b0976 0x88639682510b9d 0x188433e848d0c35 0x8c25d870d0442) (w 0x7fa110c04b03fe 0x12ec359804b0e1a 0x18620ffc2210046 0x1fdc2c742218792)) (q (w 0x161c12282310b12 0x17c406805f03fe 0x15dc2df436d8096 0x10ce01184b903fe) (w 0x10cc13d82310c71 0x12c01184b90ca6 0x10cc05381748867 0x2434025417586da))) (q (q (w 0x5d40ff85b303fe 0xdb421980a7023e 0x133208fc04b0e1a 0x6c40bac4f104ee) (w 0x16bc123861101ba 0x12c02f858d03fe 0x12e01184bb023e 0x1e7c38688750045)) (q (w 0x12c25b84bb0c46 0x1ddc27440238046 0x240c044860a8097 0xa9441387a680bf) (w 0x17c411985cc81bb 0xc1c162411f8eca 0xb16123860c83ff 0x13f21b6c0510c79)))) (q (q (q (w 0x19fc2f844338772 0x4400a8364888b 0x12761ed8364891b 0x1d12250c2350c85) (w 0x77402644b3814e 0x5340c181d583aa 0x13f60468802899b 0xc722a0c5410585)) (q (w 0xfdc47542fb85f6 0x111611a84448aef 0x25e219dc3a50675 0xca41af45958796) (w 0x21c0a782088b37 0xa942eb459f83e2 0xab420545a18bc6 0x16de0f984b48b4b))) (q (q (w 0x3522f2c1230871 0x84230cc4e308b2 0x233a30ec0110026 0x3f44a3462183e6) (w 0xd1419788388c47 0x147232ac0830fa6 0x6ac109467d8796 0x1aae44d80288d0f)) (q (w 0x1df22d2c1410b49 0xb2c2b046b382ca 0x34e07880d28ac3 0x12d2078c0731089) (w 0x34c11746b583f6 0x1b4e1e580d38456 0x23fa370c07311b9 0x15c1f546f7810a)))))) (q (q (q (q (q (w 0x17aa02bc10f0516 0x23bc476410f8496 0x1c3e220841a8e0b 0x1c960a6816d030d) (w 0x1e123a1c47909cd 0x21c3f1476582ae 0x1c1604387048ecf 0x1dce27d850b0055)) (q (w 0xf523bbc2ab0695 0xea43e9477d903a 0x1394480877c8f03 0x1e7e18b87c88efb) (w 0xc8c015850d0a9d 0x2fc02a82f505a6 0x193a17ac34b07d6 0x7c4495432388f2))) (q (q (w 0x1e960e7828a8a9f 0x16aa1bfc37f0991 0x24423d3c14f02a6 0xf242fd47b5838e) (w 0x8823edc4e51202 0x1d0a110c4e51202 0x11cc2ed47fb87a2 0x20360cc847c9013)) (q (w 0x17ea40dc1010515 0x11bc26f481d88ee 0x4243d2446f8782 0x40403c80b88213) (w 0x207e47882148f4b 0x4c2b781cb02fd 0x2194274400f801e 0xd2625483489047)))) (q (q (q (w 0x1d1a02fc28700bd 0x8c29047478046 0x1e5e1ff87968a43 0x1bc23a8c4410ea1) (w 0x540ff46f1897a 0x1c3e1fe870e83ff 0xb8a3f5c0230fd5 0x135c0c742e38702)) (q (w 0x44e1be8112831f 0x1e2226bc8b90ca9 0xa1c2224655893e 0xb8e22382e2888b) (w 0x63a25fc4bf0d65 0x21449c418f88be 0x1956195865488bf 0x1ace2e3854b0c11))) (q (q (w 0x20823c4c3790599 0x149c2b2482186f2 0x5400984268a4f 0x109e48484e8802b) (w 0x209e19b879705dd 0x20b622683ff0e9d 0x1f2a418c1590e75 0x108a214c0970852)) (q (w 0xf2c2fd483587f6 0x1f6e12387da9083 0x23ba421c14f0f0d 0x19f4272435386a6) (w 0x8540b387d68cfb 0xec446441678426 0x2116123860a8427 0x181630282c90bfd))))) (q (q (q (q (w 0x211215dc3010575 0x219c2054301849e 0x19a42bf871e908b 0x1c6c3b785ec8aff) (w 0x21f242ac24d04b6 0x21f434648738972 0x1c6c3f04875860e 0xdec05447e190aa)) (q (w 0x15fe346857e8153 0x21d2070c0e101c5 0x43444940e38612 0x43444348558b02) (w 0x12a407748758d1e 0x1c240028347094a 0x220c1ee83e9125e 0x14542ab886f017e))) (q (q (w 0x3be02185290322 0xd120c8c13b02f5 0x6d42454515865a 0x14a6194885a836b) (w 0x1ef22abc9510d89 0x1d5a362c0790772 0x1b8a17ec2fd08e6 0x1fa638d87e10fd2)) (q (w 0x191a3bec1f30ef9 0x1fa43be887d846a 0x1f84371833d04b6 0x1dbc323477d8e36) (w 0x183412282310bda 0x8c638d825b0efa 0x872122c01705c1 0x4d442442e184f6)))) (q (q (q (w 0x1f8648a89128efb 0x1dda214c4c10851 0x12b437c4777876a 0xda237cc2310652) (w 0x1be619486f90f12 0x2a6054842d11d1 0x10b633c88590b7d 0x1adc33cc0970f49)) (q (w 0x108424547898c4a 0x1fa60e087088917 0x131a385c70b09bd 0x212612786df0272) (w 0x216603f80cd01d1 0x155c3d7872d0d99 0x2124341824b0bd2 0x10ac21881868d9b))) (q (q (w 0x1a6445984ed1226 0x77401884e308f2 0x5640f984f104d6 0x8d4321824b0bd2) (w 0x61c3b886b8830f 0x92c2f4854f0c4e 0x2124304855700f2 0x61e3f082470d9a)) (q (w 0x171c36c81cb1035 0x244a0eec1870462 0x4c411740a98152 0x2a41ea83a31166) (w 0x9ec0f984e51202 0x88433c842c8153 0x77427880a904f6 0x2c419e8849030e))))))) (q (q (q (q (q (q (w 0x103c21584528263 0xe8426284ed0b6e 0x2a409883d50732 0x24040c3833d0162) (w 0x77427884e309ca 0x20f448940a99092 0x16bc33c85be8263 0x4c408087891116)) (q (w 0x8c4278827b0152 0x131a054c1dd030e 0x217c303413191be 0x2a42d687db0c02) (w 0x91c42481870462 0x20cc20e40a98942 0xeac1a08844830f 0x24742e441dd876a))) (q (q (w 0x8be12786da8443 0x1a141a388210df1 0x12ec03c801b000a 0x25c28886bb09f6) (w 0x7040468093011e 0x42414587a5017e 0x19cc34d8231045e 0x18a403c81010b0a)) (q (w 0xbd2054c24f0152 0x24c00282d30fd2 0x2fc399805707d6 0x1b1c1dc828b0f4a) (w 0x1a6c11881770152 0x93c31480790202 0x93c08082310442 0x93c15340578ffa)))) (q (q (q (w 0x22c477405780ae 0xa2a054c33d0162 0x25c0774109838e 0x215443a80b90126) (w 0x73c0e082311116 0x92c12385cc81df 0x8861238606839f 0x1f6c02b422f8152)) (q (w 0x3bc30042a78152 0xa2c03c82470bde 0x2a412582a7045e 0x1ff408082270462) (w 0x424077860e8153 0x153c2d840ef8462 0x152c2d541098ba2 0x8d41e48904844f))) (q (q (w 0x8be2ae87fb09ca 0x1e4145810901dd 0x8c431d86411116 0x40411a855d0332) (w 0x11140548057045e 0x222c2e540578152 0x404118884f0dba 0x21f402b824b0bda)) (q (w 0x15e02b82c500ae 0x13fa054c78109cd 0x9342e440ef828e 0x51e12585e88213) (w 0x1fba087c24f021d 0x8be1ba84c50c2a 0x15740e783530991 0xa9e12585dc8463))))) (q (q (q (q (w 0x17f2117c057045e 0x1a8c2ae884300ce 0x8c411780570c36 0x16aa033c10f028e) (w 0x19e033810f8496 0x51c3908057054d 0x19c0588634828f 0xf2c2dd4067828e)) (q (w 0x19e033810e828f 0x1072087c24f0dbd 0x20c4305422f8572 0x147a118c067049e) (w 0x1722118c231050e 0x8c611882f5849e 0x213c1a0c2470bf9 0x13921a9c4a100ae))) (q (q (w 0xe8e48083999082 0x13941dac3cb05dd 0x19c33e8352881f 0x51c27240678462) (w 0x8c403385bd1202 0x7c410e406780ae 0x8c60728520828f 0x87609181270439)) (q (w 0x195c2e9813b0b65 0x2140ee80dc86a7 0x107615287ab00e6 0x1332215c06b017d) (w 0x7140c8442d82d6 0xd7c04e81fe8323 0xdc449141ff86c2 0x10c629980d286c3)))) (q (q (q (w 0x121a229c23f0ba5 0x128615785350a2e 0x11f2229c15308a5 0x13a4069847d85da) (w 0x114c31682570cbe 0x80c0ab81250ba6 0x8fc316445382a6 0x49422984310ba6)) (q (w 0x1daa101c20302a6 0x34c28f84090a66 0x17cc100867f0956 0x195c092812700d2) (w 0x1d6a218c203026a 0x10c410185f302aa 0x1ca412885d288a7 0x10c422985950be6))) (q (q (w 0x165427242038406 0x195c1a9883e8863 0x174c48a87190cb6 0x131638c891288a7) (w 0x20d2225c44b1049 0x7d425a44cd8902 0x244a29ac3350a2f 0x14e42a6455d8842)) (q (w 0x134423084de8a9b 0xc9c229891288c3 0x114e3e086610c96 0x16de0e681bf0e3d) (w 0x114e22986ff0ca1 0x1dc217dc2fb0815 0x84380440b80ee 0x12be26a84ae8b7f)))))) (q (q (q (q (q (w 0x5fa30ac13702f5 0xc8c2e94679839a 0x1b360a8882c8cff 0x9a2060c0c111ed) (w 0x1be614a828d022e 0x622380c3fd0f39 0x18420c4c033088e 0x101a390c6610ffa)) (q (w 0x12c40c3472988ca 0x12c648986d6830f 0x61e19b8351030d 0xa5414782710431) (w 0x1b5e1dc87c686a3 0xac23adc0f907cd 0x24c00282f30a26 0x21bc1f386d705a6))) (q (q (w 0x1e405f80b90e66 0x3dc05c45138772 0x3fc41d476b8126 0x1e260f988808f03) (w 0x15aa3cac1c50f29 0xeb426f479d88da 0x14342b243ad89a6 0xa3c0ef82688a1b)) (q (w 0xee43ad47a5852a 0x1f6e07788708eb7 0xa0a3f0c0330319 0x1f6c38f428382b6) (w 0x119426747db8a06 0x149e29384868fd3 0xa3c3f7c1e104d1 0x3ec05c47fb8df2)))) (q (q (q (w 0x119424840938126 0x208603d88fe9037 0x20963bf800b080d 0x12c21d8c3b10a29) (w 0x108416647198e32 0x11462108450859b 0x12c2167c421059d 0x10d425843fd87fa)) (q (w 0x10e621c84b0886b 0x12c221bc4370961 0x10fc258443b8876 0x110e22184b0887f) (w 0x12c2223c4470961 0x10f425844418882 0x5ce0b984b0887b 0x12c2200c4010961))) (q (q (w 0xb2425844898912 0x5b60b684b08593 0x12c2391c7230961 0x1e3c258436b86d6) (w 0x1e163c284b08f1f 0x12c23f9c7f30961 0x5c425844198832 0x20b641e84b082e3)) (q (w 0x12c220bc4170961 0x245425845518aa2 0x1d5e3ab84b09063 0x248228dc51b0961) (w 0x2ac25848338842 0x1fde3fb84b08157 0x12c22a2c5450961 0xc3c258483592c6))))) (q (q (q (q (w 0xb8e17184b0861f 0x12c23a8c7510961 0x108432c42238446 0x15862b084b08cb3) (w 0x12c22f2c5e50961 0x1c3c25847258e4a 0x1d963b284b08e1f 0x12c237dc6fb0961)) (q (w 0x1f0c25847bf8f7e 0xbf617e84b08f87 0x12c20c4c1890961 0x10840da44b18e02) (w 0x11644308494836b 0x714249442189c6 0x20ee03b88aa8e03 0xd82050c0110141))) (q (q (w 0x4ec3d84361879e 0x210e39c865a907b 0x21161e983cb0d29 0x192069c19501a5) (w 0x444295406583c2 0x132088c7a50df2 0xa3c0d780eb00c2 0x1b84042886680c3)) (q (w 0x212633e86c6835f 0x8e4427c72d0bc1 0x217e419871890ab 0x1d3230ac1c50c29) (w 0x1a94386861f0106 0x213c35f48618d92 0x1b1c430813f026e 0x8ec37c863a909f)))) (q (q (q (w 0x86447e86c890c3 0x167442785c110c2 0x76c12885e08b3b 0x21863648273051a) (w 0x19ec22380310e49 0x216437b82a502ce 0x8e442a85e10d7e 0x8c2c0866b0d1e)) (q (w 0x18ec027821903ce 0x96c13b876104da 0x218430f86c909e2 0x167435286c70d86) (w 0xc442785c08063 0x1b52018c8490fa2 0x3fc3eb41678802 0x139207fc0bf0176))) (q (q (w 0xdcc1b545818796 0x70412e828a86d7 0x66448b86c68b3b 0x187e442828a8b83) (w 0x12a31dc3f50969 0x2504300404b867e 0x66448b433f8062 0xcfe19f85c08cd7)) (q (w 0x180419f83270bc1 0xc9c30040318062 0x19e0bb8066867f 0x7c410281230e39) (w 0x1e1c09287888b83 0xc233dc6430c03 0x12ba2f0c5e104ae 0xb241b344af83da)))))))) (q (q (q (q (q (q (q (w 0xabc2a683208d1f 0xafc21c432185e6 0xc612a80308a9b 0xcfa352c4650e15) (w 0xfaa018c5e10062 0x108a18ac3150776 0x1a7a19fc3070616 0x12a419f44238aba)) (q (w 0x9416c433f86be 0x1afe18383050bc3 0xa8618383050541 0xf8a361c09706c9) (w 0x1a42363c031076e 0xe5436342a18542 0xc2363c309060a 0x205415943918722))) (q (q (w 0x193408d82908567 0x1a4c44681bb0396 0x29c30b852104b6 0x1a3419a8369011a) (w 0x1a342cd83548d93 0xc1c1c48361079e 0xefc1f143618612 0xf8c06c8886879f)) (q (w 0x193206cc309060a 0x8041248069018a 0x31409f82b2818b 0x1a6c2568333011a) (w 0x1b241b0835f06ca 0xcf406c80310712 0xb942bd8309060e 0x316011829f0cca)))) (q (q (q (w 0x193434981cb1119 0x1a7c11e86330e72 0x148430b40d98d36 0x6dc089808d014e) (w 0x1a7c27884ed04b6 0x1cd41f140a781b2 0xc2c18286930922 0xedc45d40d98612)) (q (w 0xc406c869b0227 0x31434480e3014e 0xb6416a8017003a 0xc1401185e10b2e) (w 0x13ac34d401d860e 0x12441d4845908ca 0xc2c182869307c6 0x22dc34940a78612))) (q (q (w 0x11043ab80c588b2 0x16e421180a70d22 0xa7c16a40a7803a 0x29e1838305014e) (w 0xa7c15284190d21 0x38e183830505aa 0x1a6a159c15b0961 0xacc34884650de6)) (q (w 0x71c2ec80e30d12 0x108c45b888d08b2 0x29c018801d0b72 0x1ce431940e38d26) (w 0x71e34d869f047a 0x193405380310de6 0x1762053c0c501c6 0x742dc828304a2))))) (q (q (q (q (w 0xa9434883fd053e 0x1a24182830705aa 0x19340e38423014e 0xb2421c401d81c6) (w 0x3162398550814f 0xc2071c3850061 0xdec01841c7870e 0xcce1ca80308507)) (q (w 0xc21b0c3890061 0xf34018437b87a2 0xc961928030870b 0xc21c3c3930061) (w 0xdf4018437986f2 0xdc61b8803086fb 0xc208dc11b0061 0xf240184389878e))) (q (q (w 0x45608a80308727 0xc208ec11d0061 0xfb401841198232 0xf1e1f78030872b) (w 0xc21e4c3f10061 0xf7c186403187e6 0xe6e1ef839a861b 0x4821e6c3df07a9)) (q (w 0x45c032412187be 0xf4625e894c80cb 0x7fa1eac01d0839 0x40c28941ff8982) (w 0xfb61c982ee87bf 0x3641f7c4e506f6 0xc24183887281b3 0xc24183833e87e3)))) (q (q (q (w 0xccc264433f897a 0x10761bd84e687e7 0xe52239c1b70915 0xbba031c3c700c6) (w 0x18c1cac3850712 0x13b407981b7009a 0xdc419a836909e2 0x3ce16486c080c7)) (q (w 0xd52031c0630d3d 0xc1440d4395872a 0xff43b6448b8616 0x11942c184bd887e) (w 0x10401f803d08b2 0x1a6c17482e705ca 0x7433a842301b2 0x71c26444e7916e))) (q (q (w 0x1a6c245869289d7 0xc2245c69101b2 0x13cc3b0811d00b6 0x57c0cf81a1036a) (w 0x116423681bb0bb2 0xc2c1828491111a 0x17e434980d90d36 0x16e349848b09ce)) (q (w 0xb54194829f0729 0x16c3b2867506be 0x17e41848307060a 0x1a5c34684b909ce) (w 0x1a4c031848b09d6 0xcfc159405b8d3e 0x11b40e585d90b72 0x1934248888d08b2)))))) (q (q (q (q (q (w 0x1a34185830500b6 0x1a6c34980630916 0x1bec2dc405b81b2 0xb6404b80250c2e) (w 0x19d4165833f06ca 0x16c1b080e30b2e 0x122c27586970972 0xc1c18280630d1a)) (q (w 0xc141e7405b8612 0x36434d805b0612 0x165c36384c880b7 0x1a2406c869b0d7e) (w 0x241c150406380b6 0x122a0dac05b0d12 0x19d2150c4c70892 0x6d42dc82a100c6))) (q (q (w 0x1a5a031c2a10cea 0x16c344806307e2 0xce415a82ee80c7 0xde422c8367082a) (w 0xc1434981130922 0x10fc06c869b0616 0x15fc164805b0d12 0xfc17282e700c6)) (q (w 0xf6174803d0082 0xff4220815d0acd 0x19d400e85f900b6 0x116446a403f807a) (w 0x1e7445b829f0bb2 0x1a6c183830505aa 0x1a4c00e85f901b2 0xf433a803f0b72)))) (q (q (q (w 0x76211848b07fa 0xf6192811d0061 0x133201fc1150099 0x154c29f84f50586) (w 0x1061ee801d0aaa 0x16e24281bd0931 0x183a031c15d0e4d 0x15c2e940d98486)) (q (w 0x8dc2c741138b12 0x6f61d284b4836b 0x187a11bc097042d 0xc9416f42a18656) (w 0xee414f838705cb 0x78a173c7bd0e6e 0x7438441e38092 0xc1600e87d685d3))) (q (q (w 0x211a0a5c01d0295 0x742814307803a 0xc2e00e85468613 0x143a19fc01d0ff1) (w 0x74021435f803a 0xd9e00e85108087 0xbaa1cac01d0a0d 0x7427a42eb803a)) (q (w 0xf3e00e8702874b 0x1c7a1f8c01d10fd 0x744574415803a 0x122e00e88a88847) (w 0x1bf2132c01d04c9 0x7442944e7803a 0xaa600e82a889eb 0x620e8c01d03a1))))) (q (q (q (q (w 0x740664019803a 0x140e00e8654819b 0x219a283c01d0c45 0x7437a450f803a) (w 0x77600e81dc8a23 0x16da27cc01d09f1 0x7422d4513803a 0x148600e87da88b7)) (q (w 0x3fa0d7c01d035d 0xdec327401d803a 0x151e23f843481ff 0xbba218c4310ca1) (w 0x100429a45518d62 0x159e04387528a6b 0xc2a29bc5370055 0x3ca2bdc2af0a72))) (q (q (w 0xe2437240f3866a 0x474134457f866e 0x1dfa2c1c7a5051a 0x9ac278459788e2) (w 0x45408e804c84d7 0x16de1c984e48b37 0x11ea2dcc2c91021 0xc9c48b42ed85da)) (q (w 0xc822ecc6ad08f7 0x126c029800505a6 0x4ec0e28181081a 0x47414a42d388d2) (w 0xc5c00284a08643 0x235c231840d0632 0xb4c24d84930302 0x1e2c0e2813b08d2)))) (q (q (q (w 0xa3c02282188943 0xa9a022c1f3051a 0x9042ee42a7864e 0x180431b45e1864e) (w 0x1abc15386510bc2 0xafc21d42a78bb2 0x250415345d982c2 0x11944998728854f)) (q (w 0xecc1e182ea8bc3 0x1c03883430a0a 0x21b420688d30952 0x3a21e1c2a5080e) (w 0x66c24840e988ca 0x24c1e7419b8932 0xcbc03782f910de 0x7e00f867885f3))) (q (q (w 0x6fc18281b906cd 0x7c45e88c502fe 0xf9c07380188373 0x2dc0ee82170422) (w 0x24c28940198166 0xbe400c886f0eee 0x22f40df817910e2 0x6625d81b9003e)) (q (w 0x122c24d879f0925 0xd0c4448210816f 0xcb443783ab0166 0x6e400f8309016e) (w 0x640bd831109fe 0x10da00cc4bb117a 0x204a00fc43d07fa 0x2ce1db807f08ca))))))) (q (q (q (q (q (q (w 0x1740ce812b0305 0x76c2a4826900b2 0xaac28840b78f4a 0x137c25184070b4a) (w 0xd242d241b988c2 0x139a040c081055a 0xcfc03580bd01ee 0x121c24a401d803a)) (q (w 0x4f403d874c8423 0xcc1c680ca80f7 0x7660ec81b0827b 0x9a61bd83930d29) (w 0xbe6200816d014d 0xc2188c47309e1 0x132018c119064a 0x5ba076c11901da))) (q (q (w 0xd4408b880f03f2 0xb40fc842e82df 0xd2431f842c8693 0xeac44743498d7a) (w 0x18e411985de86a3 0x7e40b582e10692 0x12cc35e816f0ca6 0x183414087e682d7)) (q (w 0x10b4170811e8467 0x1d1430680a303f2 0x1f9c10d8233005a 0xc9c2f640a38e8a) (w 0x32415f84fc823f 0x134353811905ca 0x46614f874a8193 0xf2210dc2cb0875)))) (q (q (q (w 0x6f41d342338726 0x203c10c818a837b 0x474149418b84e2 0x86401f82928433) (w 0x86603385ec807f 0x9c62c486ff0bd1 0x17a2149c3cb0f05 0x238c2eb83970992)) (q (w 0x179c2f582710bba 0x17a2170c5e90b12 0x15742f642e5898e 0xb842f182e5087a) (w 0xfcc2f442e18bd2 0xb862c482e10693 0x245a1a4c3490b11 0x17a417085ed10be))) (q (q (w 0x175c48585e685c3 0x17a42c484c9072e 0x174c13885dd0692 0x13ac2ee427185c2) (w 0x17a413880b10226 0x1c8c0e3856085c3 0xd261ae82d10ebe 0x9c41958079068d)) (q (w 0x17742d082830bbe 0xd1e2f48391038e 0x173a1d3c5e9120e 0xe9c2d5875f105e) (w 0x177c2eb83470e32 0xb8413882830722 0xb862f484c90bd2 0x17b21a3c5b71011))))) (q (q (q (q (w 0x17a438c83a79066 0xf2c2ed43c9922e 0x17741e7c4e51202 0x9c40588113085b) (w 0x1fb42eb43c98792 0x9c42f480570bba 0x8642f685ab1306 0xaa210cc2e104e2)) (q (w 0x109406a8871075a 0x170c13840d588ca 0x17ac17083bf05c2 0x1a43f142a98792) (w 0x122e12185d0885f 0x175c2f4844f05c9 0x7b42e8444f8552 0x25c2f686010fca))) (q (q (w 0x2c42e0449584e2 0x173a251c5cd04e2 0xb9422184a3092a 0x9c42f480b30b9a) (w 0x175c10c85d305c2 0x17ac22785ab0552 0x1772059c5df0792 0x175c2f480b30fda)) (q (w 0xdfc2f440b38552 0x2ce05982a90bae 0x2cc2f1844905c9 0x179c15485d70bd2) (w 0x1b603684e68167 0x55c03487a90bc5 0x8660f882051122 0x8642ef81230f21)))) (q (q (q (w 0x7c42eb820503e2 0x201210cc5cd0226 0x23406182e70972 0x1e4447982810bbe) (w 0x22440348123043a 0x215c2f681f10166 0xe1c01840c38226 0x173406182188063)) (q (w 0x48e4a585cc8187 0x222a10cc44705f1 0x16ac08085e70e36 0x48c2a585890bda) (w 0x17342e980c30bba 0x82404386348187 0x48e19a81f1029e 0x174a104c8cb0f41))) (q (q (w 0x1c3406181fd039e 0x5cc223818a8187 0x30e06185ec8317 0x32a030c0610519) (w 0x11c01780c90cda 0x52a017c32b070e 0x7bc46c40478016 0x52e25d87108197)) (q (w 0x18c0e7c7870915 0xd2c078804680c7 0x18c2e6874d09ba 0x17542b881770762) (w 0x117423280c30b9e 0x3c441c40478bce 0x73a031c74d09ba 0xc2c03185cd02ae)))))) (q (q (q (q (q (w 0x178c02385ab0762 0x179c232845d08d6 0x30c2e785d50ae2 0x11c1e284ce808f) (w 0x18e09a8896808f 0x174a023c42f008d 0x8f42e882490e72 0x11e2f680470b9a)) (q (w 0x104c20885470921 0x27424e41cf88b2 0x5e4013850906be 0x12440d382d900a6) (w 0xffc35a41798632 0x6c010830483df 0x85c03a801c8037 0x7605d81ed04c2))) (q (q (w 0x8624881a703a1 0x2fa09ec0870279 0x7f61578009000a 0x85210ec6ab02fd) (w 0x231a138c0df04be 0xb8c2ef428188fe 0x173c370809b053e 0x133428842a98186)) (q (w 0xd1c23e82bc855f 0xf5c0ff42bd89c6 0x138c23e85da83ff 0xe94034886e85c3) (w 0x87409a850b0416 0x141c1a842e582f6 0x157c2b283a5072a 0xb940b281ab090e)))) (q (q (q (w 0x15c40f9854b0b56 0x8d42e880570baa 0x1dec21680c30b9e 0x124c17082f1057a) (w 0xb962f384e308b2 0xe9443783ab08bd 0x3f412f828a85cf 0x97612e868681fb)) (q (w 0x3f412e82e706cd 0x124c17285cd03ce 0x173c25d85d50ae2 0x2cc3bd842d0186) (w 0xaf427184590bce 0x1412145c2e105e2 0x9c410a84f50132 0x1bdc173836704be))) (q (q (w 0x16ac2a585cd03ce 0x15c414581cb0382 0x30c2e784bb0baa 0x2cc2f1877b085a) (w 0xbc415e84590bce 0xb8a12fc4e305c2 0x1ba42ef82c3099a 0x12ec2b8853d06ce)) (q (w 0xa1c08980c30b9e 0x1164059877b085a 0x138c17082ff057a 0x16ac0e0825f0bae) (w 0x1332145c5e70396 0x26415483950a82 0x13ec14482150136 0x152c2e681e70516))))) (q (q (q (q (w 0x15c40e581c10b56 0xa1c08984bb0baa 0xaf43bd80c30b9e 0x97c46982ad0bae) (w 0x2cc2f384e308b2 0x13fa04cc5e3085a 0x115424183090196 0xab404c849301fa)) (q (w 0x15c412f83f911a6 0x173c21684bb0baa 0x2cc2f1877b0186 0xaf427184590bce) (w 0x121c28680268133 0x70446982db0922 0xa9418c80070396 0x1ec443687b30ffe))) (q (q (w 0x15c2f1877b0132 0xaf427184590bce 0x1ef42ef4007885a 0x1a41ff88b30772) (w 0x17340f981570416 0xaf40038809048e 0x8d42e8842d09c6 0x266071857e800f)) (q (w 0x1e003824f0bd5 0x32e19a837106ad 0x126c08280f903a1 0x41639c85d081c7) (w 0x52c0d388db060d 0x178c0b283f702f6 0x1e9c034868f026a 0x1754103820502ae)))) (q (q (q (w 0x2cc06185cf066a 0x7d43e285890206 0x44e1df87c68167 0x1ec43d584590095) (w 0x178c09a85d70b42 0x138a025c73b02ae 0xf43b0414b868e 0x17b401ec37909e2)) (q (w 0x2ce05980070ba6 0x9540bdc3cf0bd5 0x70405985cc8383 0x1be40ec87fa8167) (w 0x20241d385b88383 0x174c48b84e509c6 0xf7c0a541d9800e 0x52e06185cf0bc6))) (q (q (w 0x17740ec80470bd5 0x11f41e640b38166 0x13940a589010806 0x17ac1bc835d09c6) (w 0x17741c08589008e 0x1772059c0b306e6 0x13941d483cf0f7a 0x1f8c03480b30bbe)) (q (w 0x174c11d81048167 0x2cc2e6814b800e 0x90c08240b38bda 0x1c2e980b30bd6) (w 0x139c03140078bda 0x1ac03a831b0416 0x1e8c462811300d2 0xcfc44b4063804a)))))))))) (q (q (q (q (q (w 0x35c10580bd026a 0x2ce012806900ea 0x35e19a837106d1 0x41604680970bbe) (w 0x18c01280b30176 0x17440f987c50b12 0x175c12a85cd0486 0x175406185cf000e)) (q (w 0x2cc08287808167 0x30c2e785d500c6 0x1f142c480070bae 0x173412185d103e6) (w 0x9542e6822704aa 0x24bc1d783dc80c7 0x2ce2aa81030b86 0x17b2031c06302f5))) (q (q (w 0x12c2e640c38296 0x177402385eb0186 0x21b2003c00700c6 0xdba023c0cd00fe) (w 0xa04148404b8e2a 0x30e40585ac80c7 0x9a082c1c90ef1 0xe4c07f402780a6)) (q (w 0xcbc196851081ff 0xeac1a1414b8686 0x7261ca855a82f7 0xd9419880950829) (w 0xc220ecc2c107a2 0xdb204ec4ff013a 0xc9c00342278476 0x140a140c24104bf)))) (q (q (q (w 0xa261fb82a50556 0x5d40d882750365 0x137c26981b882eb 0x6e613e822a8367) (w 0x183418884ed0c19 0x17ea145c5f70f86 0x182c148c37b0726 0x24fa154c60b09ca)) (q (w 0x162a15ec6071236 0xdd41c185fd00ae 0xe2c15e85f685b7 0x19c2fe84c9038e) (w 0x19e26185f300ae 0x1d242f781651289 0x1f3c00f416580ce 0x181c49d802502ca))) (q (q (w 0x59638685ee803f 0x1ffa15ec3a30c15 0x108430542e188ca 0x181c18c82e185c2) (w 0x180a00fc01f0c06 0x7c2d6890705c2 0x19a00fc6070632 0x44c15e42e19066)) (q (w 0x181c18c87af0bfa 0x182c18c811285cb 0x16b40e280070e5a 0xb94301801f120e) (w 0xb84098401f8c0e 0xd242d6401f803e 0xf042874113920e 0x84c394807d00de))))) (q (q (q (q (w 0xa9419587a90686 0x15cc08986030552 0x17dc0e385fd0c0e 0x7c14185ff0722) (w 0x7e264806702ca 0xd0a033c763000d 0xcac037c60b0ed2 0x17dc2ff88e3054a)) (q (w 0x13241f983970706 0x1bfc2fe86070c06 0x44e42f801f0b16 0x4c62fb83970515) (w 0x180c47182a500dd 0x17fc2fe832b0e32 0x132416d838f0666 0x44c2f986070aba))) (q (q (w 0x183400f858b0262 0x1be0b98834803f 0x2302089c86b000d 0x9342f941318776) (w 0x5ce1c485fa82cb 0x63a0fcc1f90f7d 0x114c2c8418f87f6 0x5560aa80068507)) (q (w 0x1a145c94f0dbd 0x3d416a42a9849a 0x56c3f040f585b2 0x28c2f7415b889a) (w 0x126c0d384908147 0x8141018206834f 0x81e3a980068407 0xb56155880708dd)))) (q (q (w 0x7e20afc15f000d 0x1dbc003418b8316 0xb66234856a83f3 0x1a16dc1c51221) (w 0x24041e642e18e5a 0x7d43f942e589ca 0xbc60e2800685cf 0x124a0e9c04303a5)) (q (w 0xbc622c847505e2 0x139217cc39f07d1 0xa9c2fe42ff908a 0x9a613484e4860f) (w 0xc8a188c1cd113d 0xc6e27184e50726 0x12413b81e3007d 0x93))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994134176776196),(3,1409068),(6,382846103521140741),(7,92366560567303),(10,64878099054599),(12,1349348908924422015234269492124276749498523654),(13,22065331425907982049927177),(14,2393487759149767946047280807804936),(15,16711581748),(16,18777536138788881991925838679640244230),(17,974901),(19,79793273545136935488528388),(20,9740205143287027277828),(21,9740205152083120300036),(23,4077160518904772308452596349853781),(24,110511187435616),(26,8560190063046580011160),(27,4169401049959085973529),(30,1148536115969925216),(31,869299193499730016),(32,19608405105157085165894528872596652062),(33,1823983139865886726),(34,869299194237984937),(35,2292162374792941593433916395692038),(36,9408708766889229410400),(37,7933045816480721232024),(38,11678236816),(40,102261359853621),(41,62129654865929),(43,5704785945),(45,508963388110790701),(47,138550948823105),(48,106115624132759),(49,8818412966425591160940),(50,7674714822310257369228),(51,140200685862956),(54,10967246628987793886212243917952385028),(55,8449509606301105324134),(61,247727119315181573),(64,454914145603887109),(68,138551351525429),(73,436879402505281556),(76,1031444725486919776),(78,1764733060227308220828318085201924),(79,59380406312996),(80,25994340335143131013070852),(81,6641589058989466239028),(83,8560307181928007909478),(84,9335115397541893799956),(85,1031433177661751398),(87,65289890285401574774874257),(89,119687825542905394408701977),(91,869297544030920868),(96,100066363891861),(97,54407860475112470654386221),(98,1139536613565079654),(99,972864940955304072),(100,35893233135848152057040551067469406293),(101,990910129816895584),(102,2292182186669716159834600509743110),(105,119859318243501),(106,20771479596517730233115709727635087366),(107,118211795402848),(108,102266796220470),(109,6510329877),(110,454914145604149284),(111,53332488216599),(112,34636696854548),(113,18777536180883679584318558153145065478),(116,4612194980716322783252),(118,95668317397088),(119,119989614136321549866778630),(120,50583239565331),(121,118211795820646),(122,97926681115946059326627910),(126,436884901674221599),(127,1139532214645293120),(130,508966138030694417),(132,1134999469436543016),(135,138555109081153),(136,106115422855321),(137,106115154313260),(138,106113677910112),(140,108308808376356),(141,106113677860960),(142,106113677795424),(143,17047134252),(144,864779649745551457),(145,959382731389051049),(148,1720501),(150,8560320698775278100647),(151,1720487),(152,563017031214702669),(156,9298280537558256099353),(158,7859218298442515480729),(161,508963389520125997),(163,104465887043750),(164,163423802844818829279664062468),(165,262471096758640558239761088516),(170,15369281580),(173,8449514106052710572185),(175,125906229436460),(178,864790092890669101),(179,14094360678),(180,1324114369164197927),(181,100616656592982),(182,11342766182),(183,106115154387097),(184,71938096822548198619160678),(185,8154420259462518145076),(186,140200685936793),(188,10779834714437227166004376652163979177906415910916),(189,436899197338927172),(195,8449568168489692463253),(196,7416352317238737576038),(197,905329640255856742),(199,508965588677648429),(200,508962286250303526),(205,62129789599789),(211,62129655382063),(215,2048768509300564448245748093591558),(216,106114550341785),(217,2535568626033715974153988802232326),(218,837753101963763736),(220,1148520721263485098),(222,1017934476763349170),(224,106115422822553),(227,136903762026592),(228,28715309017115569353261062),(231,71637304312773573274812496),(232,158471136067117589551607054342),(233,277317913421027124641863434246),(234,97318390276254),(236,1315888263552598450917190089326914755518136326),(238,2048763558447101491265794411118596),(241,97318323159199),(247,15369650363),(252,12752216108),(254,97926090784102505085403161),(255,1182078346846480990967247469579196805022875654),(257,959372285894344768),(259,12147916844),(260,6678459985156672585753),(264,906206264896276632062570922030),(265,68725584339012),(268,118210990252134),(269,8781668110262699606118),(270,79791760641907464358526992),(272,12080513089),(273,855784545856962662),(274,454889953395154949),(275,15302344757),(279,8707894651365021622436),(280,427876053152079903),(281,1139531116207931488),(283,4353823444802960932889),(290,8560226109437931724809),(302,4353931536691911606319),(303,1482796),(304,531457195314110505),(305,4353697344013394501654),(306,19345137664821423367127046),(308,16979460192),(309,17114292368),(312,35666890761348763844231199),(316,102816619552941),(320,12147728443),(321,1121501872478748696),(322,864796144299327633),(324,2292167331389244811841292552159236),(325,136353737048184),(328,1139532213839986740),(329,1139531116745236676),(336,391859901187997744),(339,14228562004),(340,11543748673),(343,19608405105155573492039113427040387076),(344,11953940561512800755716),(345,1062975417752035430),(348,125908712857797),(349,116561655931021),(350,117110068969524),(353,179226167279687),(354,17047126081),(355,179227241136199),(356,118210990497894),(357,14362935495),(358,13423403111),(359,14362927207),(361,4169419077002918731817),(362,563005484933226573),(363,328801260268757017),(364,508962288599146537),(365,508967237810757673),(368,16980418604),(369,7933005282983690838118),(370,139102852382817),(371,14094344294),(372,21762362033678585266511876),(373,1837526928123854914),(374,138554371768539),(375,1786060),(376,9335119980310385508393),(378,138549739921448),(380,12913157748044910034974),(381,2211032740307749680867543586226180),(382,1139538264443166822),(383,16980287600),(384,16912908353),(385,16980484301),(386,19949305372668817731354628),(387,14227767348),(388,1783450743219552262),(389,1783483732595408962),(390,114912656949345),(391,8781668110260619231334),(392,508967233783996425),(394,563003284903239712),(397,1139516270451621952),(398,25390246441303524050518020),(400,106114684428384),(402,114912455172192),(403,1482925),(413,117661972979867),(416,116560312827969),(422,102262970974261),(425,8412580083309285474341),(429,1139531116543770772),(432,119311307055200),(435,1765436344710070278),(437,7933059333877948137574),(440,119311441764448),(445,139103053652064),(446,119311441272928),(450,121510330736736),(451,119310501748832),(452,121510733455456),(457,139103053766752),(458,1841997538375368710),(460,1139527817404776500),(461,9150562459340244189281),(470,68726725288027),(472,68725584338964),(474,139103053717708),(478,62128917159968),(481,3984951630217771237382),(483,120960775880800),(486,995415378645057633),(490,30528955996465790372315142),(491,2150175607069896720337866078683142),(494,1576312102422495262),(502,139103053643872),(503,2072672),(504,118781131196211020866011172),(505,16711360608),(510,15369789542),(512,1859686),(517,436896996302168089),(519,16980287692),(523,1062975419631042662),(524,8707894634869326946406),(526,139104060285024),(529,2393487760056462351299445629517828),(530,454892702174224403),(531,139102986649773),(532,391851654649405465),(533,17593863921672),(536,139101106503744),(537,53332153114677),(538,1071984269831225446),(539,1071984269830963302),(540,1044959371652808806),(541,1071980969417031782),(542,136904835899494),(543,128108474212454),(544,128108473950310),(545,136904835670118),(546,12483723329),(547,128106594902118),(549,9187541524126652276905),(552,1117020815994978407),(553,1121501872479477824),(557,14610330273066020192322),(560,68726658211932),(561,58830650449961),(569,16040583271),(573,16980410549),(574,130307430506668),(580,140203772993638),(582,64877494984711),(583,17047724245),(592,4169419070403902808105),(599,4612217497064990793783),(600,1062975417483559014),(606,1062975420436652134),(607,495452590638030889),(610,17114800357),(613,136904768659609),(614,531486885618180166),(615,563009333223923732),(619,14647129172423903354886),(620,4353873004192218964018),(627,163424709428498568361369796612),(629,16711852128),(635,1751936540138848260),(636,277330608654923735874344075280),(637,1769950938648330244),(639,1787965337157812228),(640,9335169524312118607992),(647,30529029805961730265759748),(648,32039854976030797620887556),(649,2292174755704602402217194485432326),(650,50583642480660),(651,15168323765),(652,3763523139640452431888),(653,8781695138458540515430),(654,139103053758677),(655,16913006645),(656,153824413177316021212194034775603890225158),(657,62128917282833),(659,1328622920084013102),(660,116004986986521),(661,106114751766686),(662,1076422440597069897),(664,116558433525781),(665,121510733242538),(666,118211795656806),(667,207996898847158481117142654980),(668,3252549),(671,3252551),(673,131403519107230),(674,968389382095683686),(676,106115624181929),(677,1482921),(678,1044959369504800839),(679,100617462063273),(680,139103590629589),(683,139104864895072),(684,869299193298362528),(689,1819515279467397166),(691,117110136479897),(692,508963389520060457),(699,563006585048506409),(701,262470492258837264976979705860),(704,16980336853),(705,869297544232280160),(714,1139532216055365696),(715,563006585048506404),(717,106114550341728),(718,508942495712141344),(719,959367338091946137),(731,16980336736),(733,119860459012136),(735,436889297707253777),(737,508960090381426713),(748,1071980962973802535),(752,563012082607030340),(754,1044959371652800614),(765,119860459110452),(770,7416487432919978786868),(778,508935897971236902),(780,1139466235625775145),(782,4161200135),(784,125906632220845),(792,138550948364341),(797,14094319715),(801,12483231802),(807,119860459208768),(812,963875881360351296),(821,16980410413),(829,1148524019999244346),(830,2072789),(831,9335119974268372779052),(837,119860996178004),(844,136354073247864),(846,138553096503420),(848,118211795796121),(850,563012082607030308),(857,136347495333928),(865,4353854987593880887321),(866,53332153114649),(870,125908377215145),(873,9335047913925221171370),(875,53332018855961),(880,46733808017427),(883,53332421566496),(885,508963389318815791),(886,4353823461296977666073),(887,391858252256043033),(888,463926292795432998),(891,454910295165779973),(892,106115422879897),(893,1031433178601300070),(896,508967238280519721),(898,959366236700909633),(899,117110136406169),(901,563009333827960868),(902,17114341559),(903,1031432078150107238),(905,2072685),(907,53332622876737),(908,16711983206),(909,2089023),(912,105565666148406),(917,69218419556783805007446152),(918,16980418733),(919,7121258459103539544200),(920,136902687924377),(921,53332018757652),(924,17114341563),(925,1482916),(926,16912957485),(927,495452589698629654),(928,837761894030155816),(929,139102986543277),(931,34088551882790),(934,30240126828564),(935,8560320698775009566884),(936,1031432078418583654),(938,139102919499930),(940,6715425583124864860180),(941,53332622876703),(942,106115422937111),(944,140200686117008),(945,140200685969568),(946,1031441426146566246),(947,14295670937),(949,30238650343444),(952,436896996301938708),(953,178283314408939000453610389508),(954,531476438915391510),(957,508966138030858257),(958,743134073912107033),(959,59380540940324),(960,22541666271249),(962,1031441426146426982),(963,12550840484),(966,64874877435911),(967,1031442525658071142),(969,4353823453049633685526),(970,508931499656159237),(971,125908377247917),(972,124258908332215),(973,17047715893),(974,563012081197359145),(976,328785314934104084),(981,454910296172298260),(982,508963389520060452),(983,454916894383218713),(984,486444290798067748),(985,486445391383535689),(986,508967237810921517),(987,508960090381426720),(988,508960089106317320),(989,436895897998401561),(990,50583374045204),(992,16711753881),(996,18777597010780121137229795922674761732),(997,391847256133091353),(998,436889300727177233),(1001,414377898519330836),(1002,454893802491289620),(1004,436871705521209361),(1006,382835107532316680),(1007,7969952814327443783833),(1009,1482900),(1012,4612194980716792684564),(1013,30240126844950),(1015,869299743993766057),(1016,102816485245076),(1017,14094319718),(1018,391843405828882440),(1019,102815948415078),(1022,17114292407),(1023,508966138030923824),(1024,125352715067437),(1025,531472590490353686),(1029,486445391383207977),(1030,130307430383661),(1035,50583374045252),(1036,680108418610380838),(1037,563012083211083856),(1038,8744788135111843749940),(1039,973056536625236998775969464324),(1040,454892702778204165),(1041,9335083946572611223604),(1042,486445391383642117),(1043,125908377297069),(1044,140203706032315),(1045,15168323751),(1046,136903627710566),(1048,16711491686),(1051,563017030879158357),(1053,53329870921750),(1054,3984951630217771065385),(1055,4169419070954866581540),(1056,9335047913926362038324),(1057,140200282816576),(1061,382835108740366361),(1062,109406776270916),(1064,131399223705648),(1069,53332018872345),(1070,508967237542551600),(1073,486444291670253609),(1074,9335119980317432512564),(1076,125906229543060),(1078,486444290798067732),(1079,53332421550100),(1080,62129588445220),(1083,1135006622973657132),(1084,3209981194294838632456),(1085,140200686051488),(1092,4169419062158102487081),(1093,508942496181854240),(1096,12282405012),(1098,819722210310119483),(1100,12147007509),(1102,90712930852902),(1105,819754096349077556),(1106,22541666254865),(1110,6678284364016685645909),(1112,50583239335955),(1116,6174711875),(1119,15369429173),(1121,508936997617082376),(1122,436879402505281544),(1126,486444288650321940),(1128,531457195313979417),(1131,61026049794084),(1133,22542136057861),(1136,1139532216055283766),(1137,4612194980717128228937),(1138,100617461989524),(1139,486444291267928132),(1143,12550840468),(1146,68916889258320926755881160),(1148,138551351017525),(1152,2072781),(1154,119860459159610),(1164,436889299586457625),(1165,810740296265924657),(1167,106114214789265),(1169,990910679707459780),(1170,4169428084752130842692),(1171,1049464070926041191),(1172,71335183677961896250147016),(1173,99517749108905),(1174,238717171549937672),(1175,508960090515644448),(1176,108309143920738),(1178,463918595744276488),(1179,7969961829221131354137),(1182,563009333827960900),(1184,1876149),(1185,91812442480676),(1188,1031427131153162388),(1189,117110270763161),(1208,963875885588340800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc8e308816b0b65 0x1a088c111000d 0x39c118419d833a 0x6ac0d687468463) (w 0x61401984508357 0x64c00341838306 0x1cb41288006830b 0x6b62a586068327)) (q (w 0x181a195c2210cb5 0x8fc11d80071256 0xcce03c87bc8663 0xcfe08d837d078d) (w 0x181c32081f50661 0x1b7442186410476 0x1120d6c1ad048e 0x20f2022c6f90fde))) (q (q (w 0x6b42e286cb1002 0x1f8c058808a8663 0xd142548862868f 0x11f417282688693) (w 0xd4627183271282 0xedc456880104bd 0xd5e36d89410d96 0x13ca1afc11b10f5)) (q (w 0xbc06487610912 0xf41c3829f0d6e 0x4ec2bb8681081a 0x1c25d83311002) (w 0xd7c3b180490c4a 0x6b42e286cb0236 0xd5c36d89410dba 0x93c32d402f8b46)))) (q (q (q (w 0xd1c1a886db005e 0xc9c154402f8d52 0x12636d865b007b 0xc9c00382410cf5) (w 0x1b6c01780490193 0x77c00340498dba 0x5660ac800683bf 0x1a0a9c153000d)) (q (w 0x684003414d829a 0x67e0cf80068343 0x1a154c479000d 0x6640cb432788ee) (w 0x76e0ed8006832f 0xe20cac195000d 0x75c00340398332 0xcc6397800683af))) (q (q (w 0x1a1a3c72b000d 0x14ac003427984f2 0xd5e2ac800686a3 0x1a1afc549000d) (w 0x2524003436d8f2e 0xde62a7800686df 0x1a1bfc621000d 0x6641a94381904e)) (q (w 0xe0e213800686a7 0x1a1c3c44b000d 0x61c00343918fee 0xe5e20c8006830f) (w 0x1a1cfc751000d 0x75400342b38566 0x34e069800683ab 0x1a0f1c19903c5))))) (q (q (q (q (w 0x2dc00343a38ace 0xe962c18006816f 0x11f21d3c743000d 0x207400341998332) (w 0x56e0ad80068757 0x662003c31b000d 0x240427183cd098a 0xb24329431b89ca)) (q (w 0xeee1218642875f 0xd3e19b834f0705 0x1f6156807d0f55 0x1eac23381dd0295) (w 0xa220a5c871081a 0x15c2c641dd855a 0xd12144c6110c36 0x98a197c32f00e2))) (q (q (w 0x59a131c1ed01be 0x3fc27241238246 0x59e0d685c481ff 0xe0e2d380570d59) (w 0x2e21e4c5390611 0x3b2048c09100d6 0x75c14640ed836e 0x44e08981b104de)) (q (w 0x158a0dbc29f05c5 0x6140b840438086 0x134422e883682e3 0x1ec444c886c84df) (w 0x19e08d8066879b 0xdaa0adc1db02b5 0xcdc069436b866a 0x101c0a2831c879f)))) (q (q (q (w 0x4d408c43d18812 0xf7e1c687de8233 0x73e14f884d039d 0x124c0d181a50e8d) (w 0x8ec02841a38356 0x11941e281b280a3 0x118c2938168834b 0x6ae09d819111ae)) (q (w 0x11a40e2877f0926 0x95c12f41b38276 0xfe6125825e87d3 0x6921bdc37b074d) (w 0x123c35743fb865e 0x95c33586e28823 0xb8208fc941023e 0x20c43744138496))) (q (q (w 0x191c13381f8882b 0x91c11d82510cc2 0x99e315811f0c1a 0x64e08f81930c19) (w 0x10660e2846d0ffd 0x108608f879b0c19 0x2fa088c1110c8d 0x1f72213c10b00a6)) (q (w 0x2ea029c10b00a6 0x68c029830505d2 0x11e4108047019a 0x142c17c831f0055) (w 0x3bc27d85550166 0x20ec047840b0126 0x80408180bf0006 0x1044210400383ce)))))) (q (q (q (q (q (w 0x4d405b864680a7 0x1f543a6823b0b96 0x47c306826704a2 0x198408f860d00fe) (w 0x64c371408f80ae 0x183404786d104aa 0x8ec088408f823e 0x2ce08f860d04a2)) (q (w 0x2cc330811f0589 0x14e029808f0b52 0x161a047c3ed09c9 0x2ce2e3805707e6) (w 0x2504140866b0b91 0x2de261864304be 0xfa42e486d309c9 0x2dc0f98205024a))) (q (q (w 0x130c0648052816f 0x3261c985ba8177 0x172448084e50636 0x2dc12f80530176) (w 0x2cc18d825e8177 0x2ec2d984c300a6 0x16cc08480b70b7a 0x192a059c25f0176)) (q (w 0x2de124865b11c6 0x182a011c0231145 0x9ac02940bb82ca 0x4262778052819b) (w 0x196a088c4f100a5 0x47e325865f0832 0x496305892d0b91 0x2b200fc01f0c11)))) (q (q (q (w 0x2b607580c10196 0x30603c80770bf9 0x32e35180970c35 0x14a075c3830cbd) (w 0x122402941658e36 0x76c095819c8327 0xbc195419d8662 0x9261208642840b)) (q (w 0x99e1ff81570e9d 0x14a135c27b00a5 0x14cc272406780ce 0x20a4029427b832a) (w 0xb1639c80528503 0xba616282470cad 0x10320bac17500a5 0x38217bc2f305ee))) (q (q (w 0x14a06dc0e701b6 0xa9c1a040e189da 0x6160c281b8860b 0x182a0dcc7fd00a5) (w 0x7e218dc24f0826 0x87213ec05304fa 0x182a10ec08109ce 0x522198c24f09c6)) (q (w 0xe441fb877f104a 0xcbc2b985f502ee 0xc141dc831b0c06 0x1f220a4c33108b2) (w 0x222c040849301ce 0xe740a485ad1236 0xcc422c82a90bf6 0x3340278205077a))))) (q (q (q (q (w 0x182c2b985f5050e 0x41c1dc832f049e 0xc1418d86030e2e 0x8d42f840cd8496) (w 0x33612380cd01cf 0x4400987eb0ae9 0x4e38680528023 0x7c40a38061043d)) (q (w 0x5260c2805280c3 0x1a720c2c3d3074d 0x11fc08441f18712 0x7c218dc493040b) (w 0x11b434241f1870a 0xcc624c84930632 0x5ac37d835d0595 0xff43b2821a82d7))) (q (q (w 0xc1618286508437 0x34a1a0c1f3079d 0x1429b40d383f6 0x5ee196817a86bb) (w 0x1ba196c2970af5 0xf0416a406f82d6 0xb5630e881e82d7 0x7621c1c3f71049)) (q (w 0x9cc02941d9891a 0x9b6136805284e7 0x14a13ac27500a5 0x9fc029427784ee) (w 0x5e6260817880a7 0x124413fc47f01c1 0xb243768652873b 0x11cc08843a7857e)))) (q (q (q (w 0x18441d383c181c2 0x97c23487b10c96 0x218a141c65b0506 0x110c14185e507ea) (w 0x4d423487b10c96 0x16cc32d825f0782 0x1ec4325882d12e2 0x196c434865708d2)) (q (w 0x53c09a88910782 0x53e10681f504be 0x53c19e84530115 0x53e38c86568117) (w 0x197a141c3c11061 0x1c8431643a7800e 0x22c2f981e903ce 0x16cc03f813f0402))) (q (q (w 0x7a604585f30506 0x22c2f98251000d 0xf3e28f85f2800f 0x197a003c0070116) (w 0x192c05b82a50c32 0xa0c2d9808b0be6 0x7a42c887c1000e 0x12d419d822c800f)) (q (w 0xf04003814e8117 0x124205bc431000f 0x4c41eb414f840a 0x71c3248579099a) (w 0x196c32c80b70cbe 0x194c1c5864b0582 0x1294003830506ea 0x1f3432c836306ca))))))) (q (q (q (q (q (q (w 0x192c1ba86530582 0x71c1c785910716 0x1cfa0f4c007060a 0xb0432d81e9090a) (w 0xdd4329838b0c96 0xe1a0f4c007060a 0x16cc02d81a708b2 0x16444928037053e)) (q (w 0x196c0e38319071e 0x194c1c5864b0582 0x195c003830506ea 0x2dc32f84851036) (w 0x192c32d81c70632 0x16e00383050716 0xb043e683d703b1 0x101c24882a30902))) (q (q (w 0x76618c83f708ca 0x2d429d831501e9 0x7643e68935072a 0x15e40f4809500b6) (w 0x197c1c785910c92 0x19640e38319016e 0xe2c32582c10cb6 0x1c18283750ca6)) (q (w 0x25641885b280b7 0x10f41fe812d0871 0xdd41c582cb00b6 0x35205ac007060a) (w 0x195c0e38579027e 0x196c05b865f016a 0xe3c2c8838b0c96 0x97a05ac007060a)))) (q (q (q (w 0x130c05a801f023e 0x1c18281c70716 0x132402d8095016e 0x16e0468544800f) (w 0x101c0d783cd0be5 0x15e4074816b0426 0x25632b82a508ca 0x1b7a05ac4011055)) (q (w 0x9d402640b78492 0x5cc18340d584ee 0x2fc00d80b881d3 0x4641ac401b80d2) (w 0xbcc19640f5841a 0x5b40a881888233 0x4b60b685c8823f 0x18a404b854d1005))) (q (q (w 0x1b3435680eb0316 0x29c35d84b90b4e 0xff42e48685089a 0x1a14367812d023e) (w 0x1d7432240a78b92 0x5bc2d3823b1076 0x47e43b820c81d7 0x39a096c1930211)) (q (w 0x442073c24703f6 0x7d40734173850a 0x62606a810881cf 0x4220c5c10307cd) (w 0x1b0c2c541af84e6 0x61420741c78bde 0x18f413d80d283b3 0x7a612786cf046a))))) (q (q (q (q (w 0x7a2102c26b043d 0x66417241e98496 0x90431e419989c6 0x150c084421384da) (w 0x84c146828f03c6 0x11ec367825f0a96 0x247a0f1c1e90cae 0x166a0f4c0d5023a)) (q (w 0x75e146828f03ae 0x8da030c27300c1 0x7cc0a442138976 0x8de0ac873a843f) (w 0x92611d82c50c85 0x9d60f182e90c05 0xcfa13dc0d50221 0x8c43ad42838726))) (q (q (w 0x180c13a82268463 0x9fc42e41e383c6 0x8ae136822a844f 0xf8c2aa80f907b9) (w 0x9fe029804c84eb 0x7a003c0070cb9 0xb9612f8285848e 0x17ca174c3ef0b4d)) (q (w 0x3b408842f384aa 0x2332076c0e1078e 0x2a609f80a908b2 0xbcc183c3ef0cbd) (w 0x87c13f811085e7 0xd4c325862d0062 0x196c35280950486 0xc141e281e305e6)))) (q (q (q (w 0x256121862c8063 0x196c19e82d3040d 0xbcc01881e3010e 0x1e43f4865a8063) (w 0x7cc101421f878a 0xc1417982430c5a 0x78c0188591043e 0xec02a82108063)) (q (w 0xee285855f0052 0x13ec1d980710a29 0x1034002803b07e2 0x1ec4405818108c6) (w 0xc1a01dc4690276 0x59415040318062 0xc1412385ff1236 0xa4407640718062))) (q (q (w 0xdf412782470c16 0xc2038c03100e2 0xba2038c07107f2 0xc140388057049e) (w 0x91c15e40718062 0xc403883f9049e 0xc412785b28063 0xdec06484e480e3)) (q (w 0x1c601880710b92 0xc4064c24b0b65 0x1e43f4403180e2 0x17cc2a5803080e3) (w 0x197a076c3a704aa 0x3b607f80ed04ae 0x93c123854b0c15 0x17fa018c03101da)))))) (q (q (q (q (q (w 0xfbc01840ed8a96 0x28e12380a28063 0x14c17681d5033d 0x19140fc819501a6) (w 0xd32029c159046a 0x7a069c01f058a 0x1f540f140ff84aa 0x18a20cac0830b92)) (q (w 0x3fc35681950026 0xba207fc01f0062 0xfcc26382570272 0x3fe07f825f054e) (w 0xc409cc2c50775 0x3fe07f81958dbe 0x2b606b80ad078d 0x3fa0cfc249003d))) (q (q (w 0xdc405640ff89d6 0xe141c4869883ab 0x1ae2108c371015a 0x87e046809701ae) (w 0xc6a07fc0ff0329 0x1442f841958376 0x19c121858e8493 0xba213fc031058a)) (q (w 0x7c41e3406780ce 0x9fc03341f186c2 0x9fe12b80678062 0x19cc2c2803b0d59) (w 0x17240f18067038a 0xc408d81f104fe 0x9fc36d827f05d2 0x19e12a858a8077)))) (q (q (q (w 0xc820f8c3c500e1 0xc413b80d506a2 0x6ec0c9803e84ef 0x42423f8493097e) (w 0xb1406c427f88ca 0x78c018827704fe 0x92413c803e81b3 0x9cc03081950486)) (q (w 0x78c018846501b2 0x8943378422807f 0x7b4468826103a6 0xa1c25d861d0c82) (w 0x354027826d04b6 0x4440f180310c4a 0x3fc018803f0026 0x90c2d8403f8076))) (q (q (w 0x366018826d00c3 0x11940ca83a500c1 0x59c01881e301b2 0x1ab201fc257007e) (w 0x50403e808d01ae 0x1f2c35d8423042a 0x354322804f03da 0x12ec339825b04da)) (q (w 0x78c01886290222 0xec07f803f0b92 0x150a01dc0310026 0xfe147828d022a) (w 0x1f61b883850159 0xea056c2390c89 0xee088803103d2 0x42206bc23f0491))))) (q (q (q (q (w 0x20340ef403f807e 0x47427182951202 0xec018803f01aa 0x17cc066801e8063) (w 0xba01dc0310a3e 0x197c1e2832f034a 0x15e432480070b66 0x41c445403f860a)) (q (w 0xfc17a803f02ca 0x1240f180310076 0x334142403b8076 0x12617a85b2807f) (w 0x164412a87670be5 0xc0406cc03b0cbe 0x3fc01e80d881ff 0xe8c25086da807b))) (q (q (w 0x22440f18629067a 0xf42d38301010e 0x3fa01ec0d90076 0xf42e485870e0a) (w 0x13e201dc03b01b2 0x7c40b583b1114a 0xfac23080790f76 0xc1201ec3bf0206)) (q (w 0x18b40f9803d0406 0x192412a85f30486 0xee0f1803b0062 0xfac23081191279) (w 0x93c01d40d9875a 0x91c12f860a8077 0x197c125803b0cbe 0x10ea01dc0490076)))) (q (q (q (w 0xc7c23f81ff075e 0xb6416d816102c6 0x118c32485790322 0xbdc1fa84a90c96) (w 0xb642b4883f10c6 0x1f4a024c4a108d2 0x10c407fc0830772 0x78c01885f3027e)) (q (w 0x139c1ec875a8213 0x6040be81bf02d2 0x1444292850b0052 0x148c3bf800109f6) (w 0x52c155887101ba 0x3761dc8081065e 0x4561dc826304b1 0x45418481bf0439))) (q (q (w 0x148c19784bb0786 0x5ec22d41158772 0x14bc2858115080a 0x600084fb09fe) (w 0x42601d825f0211 0x196a08ac4690cb5 0x454324857901ba 0x78c018810906a6)) (q (w 0x1844250865a822b 0x6cc32d411983c6 0x42408a8119041e 0xcf401f410983c6) (w 0xfe12f80310212 0x45612382a90731 0x4540c2884109d1 0xfc1828109048e)))))))) (q (q (q (q (q (q (q (w 0xec335825f0076 0x9744388042807f 0x6ac25d878d01fa 0x1dfc3da81c3013e) (w 0x10e234877b0276 0x1c123847b003d 0x1042a240078076 0xca424f808d01be)) (q (w 0x2e432586530316 0x1b141dc885b10de 0x40c1de80790f76 0x192401f8031060a) (w 0x18440f282048083 0x20ec3ea8201011a 0x17cc03b813f00a2 0x4d4104831c813f))) (q (q (w 0x13a422c8409080e 0x1b9c048850f0b2a 0xef446d833d0af2 0x24dc07a40fd8206) (w 0x1edc32580f306e6 0x146207ac3350206 0x126c0d380e5039a 0xc6401b892f017a)) (q (w 0x194c079864b004a 0xdcc3d0864a81cb 0xa7c106829300d2 0xfdc3bf8407026a) (w 0x13a422c867f01ca 0x3f432980f50752 0xec0208103013e 0x10601f803103c6)))) (q (q (q (w 0x1ffc44483c903f9 0x13422c8407009e 0xcdc06784e90c76 0x52411685fb0796) (w 0x39c02b8247088a 0x61412d81cb021a 0xc141de80db04be 0x15c086888b001e)) (q (w 0xc40f1803b0082 0x97c110400f807e 0x6aa007c00f0cb6 0x15a423484930092) (w 0xee09d81c50086 0x3c01d824b0cb5 0x1e01881e3000e 0x16cc123825f0b59))) (q (q (w 0x1e00380c9000e 0x1c1a007c3190739 0x8424d403b82b2 0x36418b810b01f6) (w 0x1c2c230800b065a 0x2e23283ad127a 0x86003854b079d 0x152c066403f849e)) (q (w 0x182c02980068083 0x86010803f048e 0x13dc22d8509004d 0x1b840bd87b901de) (w 0x194a013c2a507aa 0x10cc041834b036e 0x1bdc013864b0772 0x15e4324859103ce))))) (q (q (q (q (w 0x7741a5402782ee 0x9c1dc8083068a 0x1dd2013c6490af2 0xc8a01fc0df07b6) (w 0x152c2f980270866 0x78c00381770b22 0x24c02340278062 0x282021c07f03ce)) (q (w 0x1ccc45880df055a 0x10c1dc84331076 0x19242bc817700fe 0x11e2a585f28087) (w 0xc400380270086 0x1dc001402783c6 0x10e1cd88f48007 0x6b401080270861))) (q (q (w 0x7c1238027800e 0xce42a2404984be 0x10c0258754809b 0x17c2021c031059a) (w 0xec12382350722 0x1ffc16081788097 0xddc1c680ed0bee 0xe0c203829f06aa)) (q (w 0x13a419b84590efe 0x12c1fb83b50bf6 0x1040c2803b0ae6 0x72201dc2470162) (w 0x14541a284ad04e2 0x163c3f880690f7a 0x56438b85230ada 0xc1406680570772)))) (q (q (q (w 0x8d401d81d90976 0x1c0f180490b3a 0x9c01881070042 0x1061ad82ee8077) (w 0x7e2024c2370145 0x53a025c44504d6 0x12c2f740538632 0xd74203404b848e)) (q (w 0x13a41688459084e 0x238402180bf077a 0xd3c177863b0fe6 0x15c073820b00d2) (w 0x5642c68289030a 0x130c024804b06f2 0x78c01d810705ca 0x8400381770062))) (q (q (w 0x8600381ad004e 0x82013c1ad000d 0x1541f2403b8496 0x142c2a9802b07ba) (w 0x10e0a180468057 0x10aa024c1dd10b5 0x41402483d106ba 0x11a40818407077a)) (q (w 0x10cc023404987ee 0x239c14f82e30ca6 0x5cc09040478772 0x4f42cf88ef018e) (w 0xe3412885f3010e 0x11a40198047060a 0x14a42a240478086 0x1b1405c8653011a)))))) (q (q (q (q (q (w 0x164402180790206 0x1d4287404b808e 0x1844048877107a2 0x194c09183bd0dce) (w 0xc1412885f30a6a 0x11c2c881030096 0x10c23482d10af2 0x1c01881e3004e)) (q (w 0x3a003c03b0042 0x1c325802708d2 0xc40f180210076 0x1cc412886b2800f) (w 0x1364288402182ee 0x63c0ee832f0556 0xee43bf814511ce 0x15cc25b846907ee))) (q (q (w 0x59a013c1430bea 0xee0f181770f5a 0x60a021c1e104f5 0x1cc419a8043025e) (w 0x45c0574043800e 0x124423f818902de 0x101c14f82df0626 0xec09a8043059e)) (q (w 0x7b401385fd071a 0xcc1fb81c10492 0x840a185ef08d2 0x78c018817702ce) (w 0xaba013c00702de 0x1d6c01f83d90586 0x148c27d853d06ce 0x239c375832f0556)))) (q (q (q (w 0x5142c286730c52 0xfdc1dc877f04ae 0xf7a019c4b708d2 0x4d412b86ad1262) (w 0x9c33580330f5a 0x5bc0b384690042 0xfdc003803102ee 0x30a010c2d103c6)) (q (w 0x181a013c4690286 0x78c013803384a2 0x1d9c01740278042 0x9e01387c10db2) (w 0x1722017c47f0501 0x84335803b84ae 0x78c01384691016 0x9e49384c68043))) (q (q (w 0x8e412440438b8e 0x1c00f81e30382 0x1b62021c0210086 0x7c01080270286) (w 0x9e0f1804302ee 0x6ec0c6802d04f5 0x1dfc2d681350936 0x11442fb83190ad2)) (q (w 0xc401984690286 0x78c2618021000e 0x11439e4027804e 0xb600380270cd6) (w 0x9c01680b30b8d 0x8412b8684804f 0x1a8435d402d8cd6 0x58437882570d5a))))) (q (q (q (q (w 0x1ecc24d81bb0306 0xb418c877f026a 0xb34018816708d2 0x78c261866b0042) (w 0x86335803b004e 0x4ec2b485970db5 0x78c3358021004f 0xb60a181668043)) (q (w 0x122015c4fb0055 0x162c0b38469001e 0xc401685730bea 0x181a010c1e30042) (w 0x78c01082510ad2 0x99416a83668043 0x4d43c3873c805b 0x840b384690efe))) (q (q (w 0x19ac01381e30cd6 0x1e54211402183c6 0x1c0425081aa804f 0x4ec23886a5076e) (w 0x16b40e080d68067 0xc4c30282448087 0x1b5c36288e7017e 0x11608183b900f2)) (q (w 0x23404b836b0bfd 0x1d40358772808f 0x88a024c0b9017a 0x23402385ef04e6) (w 0x111c02285fd0092 0x40c082800f0bee 0x181c23480430b16 0x84003803103c6)))) (q (q (q (w 0x9442d685f50ae6 0x3740608348801f 0x17bc250833d0772 0x11a4380847f035e) (w 0x4ec2fa85730c0e 0x78c0038031001e 0xec2a5800f84a2 0x19ac36d403b8cd6)) (q (w 0x664018404384ae 0x4ec05880dc808b 0x126339858508d2 0x1242d380790691) (w 0x11a402286ad0772 0xc4021803b03c6 0x9cc4a18146808b 0xcf4250866b0c52))) (q (q (w 0x4ec0078007008a 0x10c01d81c503c6 0xc401d80430066 0x1a007c02103c6) (w 0x7740b34021833e 0x8c42904033868a 0x105407885230346 0x1ccc1558759080a)) (q (w 0x16bc04183b902ce 0x16b42da856f0b7a 0x5d4089803103c6 0x14201dc007001e) (w 0x78c0038043858a 0x2c438980dc808b 0x181c2fe85f50ae6 0x20419786070002))))))) (q (q (q (q (q (q (w 0x17d42fe85ef0772 0x8401d80450ae6 0xc40f180b10226 0x60078007050e) (w 0x14c4019c0330e65 0x8c45c83f7002a 0x14015403b8772 0x1ebc3b5873310de)) (q (w 0x3040818333017e 0xcbc01d858b0bde 0xee41fb80151172 0xca402d40058046) (w 0x216c05c85ff0bee 0x30408183330f5e 0x9b4124823b0b16 0x1c0f180050222))) (q (q (w 0x1c00980310772 0xe0018166800b 0x199c2be80130c36 0x78c00285fd0b32) (w 0x2a2002c031000e 0x139c00c40158a62 0x181c06088a50ed6 0x542b9858b0bde)) (q (w 0x1445c832f0102 0x4c01883b903c6 0x560108001000e 0x236c48c84ab05f5) (w 0x40c21288cd0402 0x16642be8531027e 0x8400280150bfa 0x601881e30002)))) (q (q (q (w 0x20c33985850065 0x64c0b840058772 0x92413683570362 0x17240ed80050476) (w 0x4fc07f40058c16 0x163058005002b 0xe33985850005 0x172400180eb0c51)) (q (w 0x54018800703c6 0x182c35680050b4e 0x1c01881e30002 0x10c0f14001801e) (w 0x1c2c081850bf6 0x10c3054003801e 0x1c0f180010006 0xe007825e8003))) (q (q (w 0x35402c805d0339 0x5640ed835f052a 0x60018000800b 0x2001c26d03f1) (w 0x9f40d840158486 0x54124826d06ae 0x1c0f182550b5a 0x40338001001e)) (q (w 0x661df83fa802b 0x4b414081b100c5 0xc5c0a7402184da 0x144a015c2d1065a) (w 0x1ffc3db82a301f2 0x178400c802b0bee 0x17d42b983ad08c2 0xefc352814108ca))))) (q (q (q (q (w 0x181c12185f104da 0xc40f1801504aa 0x17c200ac001000e 0x1c400540198006) (w 0x181c08183bf0f6e 0x3c003828703c6 0xc402280150ae6 0x1edc06c40078002)) (q (w 0x236c01e860708ca 0x17d41df8103000e 0x40188015008a 0x6007825f03c6) (w 0x252003c54b0b8d 0x26c04e400b849e 0x7ac0398200801f 0x17fc10c85f6802b))) (q (q (w 0x100c000402b8b5a 0x12f43b283aa8063 0x17c2019c0010132 0x18201dc243058a) (w 0xec12b8005058a 0x11fc1148456800b 0xe5421b813105d6 0x58425284a904ca)) (q (w 0x1e4c1b183db0352 0xafc30281c70852 0x11642f287d9075a 0x12f43c2843f008e) (w 0x17bc2b980b107fa 0xbe201ec0010046 0x146429f810b0aaa 0xf42fb4043858e)))) (q (q (q (w 0xca01ec3bf0b86 0x1f4074403384ae 0x116058833d03aa 0x2f403a80f70059) (w 0x25c3fa8781003a 0x1142ff401d804a 0x17dc01288c3003a 0x8c303803d0066)) (q (w 0x7614385730bde 0x10fc09a8943086d 0xb600083fd0f0a 0x40af818705cd) (w 0x7412b8033840e 0xdbc1dd401d800a 0x1a0c3d080690002 0x4081815f0f0a))) (q (q (w 0x64c0cb403d84ae 0x1160b0821b0266 0xcc10b815703ea 0x190c35c81ed0982) (w 0xf410f82c50422 0x431380b107fa 0x16002801d003e 0x2ec07383810969)) (q (w 0x7600083fd0be6 0x95c000837f0015 0x145a002c005003a 0xff40af811f030e) (w 0x5fa005c0010c16 0x9401b847f0bb2 0x7141fe86850662 0x5b401a401d8002)))))) (q (q (q (q (q (w 0x4220815d0f0a 0x43b2801c8067 0xe2419b81bc806b 0x25c0228216807b) (w 0xf434e807d0d76 0x19140f680b10976 0x431483fd058a 0x1d94342877d03ea)) (q (w 0x172436d81c5006a 0x182c058800b0066 0x6c105400b8002 0x1e1408086850b3a) (w 0x39c314815f0db6 0x197c12580010cbe 0x1430586df0016 0x40aa8784800b))) (q (q (w 0x6612180188017 0x6e00083fd045d 0x11b412080210be1 0x17ca010c0190c0e) (w 0x162c0108033849e 0xd0425a4021800a 0x2504000403583e6 0x904162858e807b)) (q (w 0x84002876704be 0xff401a81b4808b 0x164412680010b22 0x12612f8020808f) (w 0x18b2025c7650001 0x21c126824111de 0x8402280470092 0x25043054005800a)))) (q (q (q (w 0x1e62002c0050002 0x4c0024021866e 0x841b685fa808b 0x17cc02f800107fa) (w 0x17cc1268005008a 0x2010c60b008a 0xadc000404582ae 0x12615a8000808f)) (q (w 0x2028c15d0001 0xc9c0004055883e 0x16601882b080af 0x202dc1510001) (w 0xd1c000405d8836 0x186432800080bf 0x2031c5010001 0x208c00040678572))) (q (q (w 0x1ae1c0800080d3 0x2038c9290001 0x10f400040738e1e 0x1de3c7800080eb) (w 0x203cc7850001 0x2ac000407d887e 0x20620b800080ff 0x2041c2fd0001)) (q (w 0x110400040918962 0x25638c80008127 0x204cc0c50001 0x12f4000409b85c2) (w 0x27e0f78000813b 0x2050c3ab0001 0xe7c000406f80de 0x2a60aa80008147))))) (q (q (q (q (w 0x2055c2b30001 0xbc400040af872e 0x2ce0ad80008163 0x205cc8bf0001) (w 0x99c00040bb839e 0x62a88000817f 0x1972018c031014d 0x2e401040a7849e)) (q (w 0x172002c095000a 0x28a010c0910176 0x1205dc0ab0176 0x27a060c4db04aa) (w 0x1bbc3178669066a 0xa7414d8299095e 0x19c430984bb0b26 0x214401640c18182))) (q (q (w 0x2c36d8031038a 0x2e168809d08b2 0x84c3fa85bf00d9 0x23144618043012e) (w 0x172403d8037004a 0x79c36d83190176 0x82012c0050c52 0x16c010c0930802)) (q (w 0x1b6c18c801d0b92 0x169c0058685004a 0x9b40eb400b8182 0x91c32f823b0c8a) (w 0xb14322401d8182 0x2c00e8239004b 0x30400282470cbe 0xcdc09387f28017)))) (q (q (q (w 0x2fc03c809d00c2 0xc64010401d80fa 0xa2c33e800a8043 0x19f4339400b8182) (w 0x4c005c0c10016 0x16d2016c0050a3e 0x12c331806f05ae 0x192201bc2970532)) (q (w 0xdc2fa82470026 0x2e01685930016 0x2a016c30305dd 0x2392005c0950cfa) (w 0x1201bc08702a6 0x2c4a580438bea 0x18bc26a88948097 0x184c33980350976))) (q (q (w 0x100400280430ce2 0x1861c483c6806b 0xd2036c337013d 0xc47c406f84aa) (w 0x1bc318806f006a 0x15c34e4003806a 0x2c3b38042806b 0x12037c00304a6)) (q (w 0xc037867304a2 0x12d2002c0130007 0x22420081f700d6 0xc00580370086) (w 0x12c0014005800a 0xe0dc8002806f 0xdc00182530159 0x1604d8003800a))))))))) (q (q (q (q (q (q (w 0x9ea01bc7410b65 0x20c01c830d00ca 0x71411340398126 0x742fb80390b5a) (w 0xc01e800505fe 0x7600282510016 0xe3404c829305dd 0xe6001800b008e)) (q (w 0xd8408d80610001 0x6001800b003a 0x1d541b480a501a1 0x7619a837700da) (w 0xddc28e80671245 0x760058003003a 0x74165816d00fd 0xdc2d640438072))) (q (q (w 0x2d421d847f0162 0xf2c3f981fb09d2 0x741658401066e 0xc02180010656) (w 0x94403440018072 0x14740008003000a 0x4a2000c0030002 0xc0c00d4005866e)) (q (w 0x19c0438041008a 0xc000800b000a 0x403a84ca8003 0x179404040018016) (w 0xe200807d0592 0x76c05782bb0341 0x242002c001029a 0x864002400b80a2)))) (q (q (q (w 0x1340b088188037 0xbc31b401d80ee 0x19dc18c823d0922 0x116402b868b003a) (w 0x6b40f380010036 0x74424b401b84a6 0x2bc08583e108b2 0x11fc43c80bd0d86)) (q (w 0xc3c00b82bf05ba 0x5840d4805f00fe 0x6b43e580cb042e 0xa1c20080b30b32) (w 0x4351857d02ee 0x14b40d6401783b6 0xb2c002843508b2 0x420080170cee))) (q (q (w 0x8c00d82530126 0x1ab400085fd03ce 0x129c40c40178002 0x11640508837009a) (w 0x6e03b81610156 0x6c2fb80210359 0xc200dc14d0c16 0x760bb82d104aa)) (q (w 0x1edc18c81a301c5 0x6b412a83b90062 0x4400e800508b2 0x5dc01182870036) (w 0x6b42368052800b 0x17dc12085f104da 0x1410c82510c16 0x14e40048058800b))))) (q (q (q (q (w 0x205c14f80a28023 0x6e30585ff076e 0x95400ec4330d75 0x95c305401b8036) (w 0xbe0bb80308043 0x11fc0d683190335 0xbc16882cb086a 0x100400d802104a6)) (q (w 0x1600b80050126 0x5e31482550bdd 0x643054005800a 0xc2c00883428033) (w 0x133c1d68317094a 0x1064137879d106e 0xedc00c860708da 0x17f430585f50b5a))) (q (q (w 0x1412a80118002 0xbbc02480548033 0x1fac046804d006a 0x1f403b80a902c2) (w 0x6e00086ad003a 0x142423f83110051 0x58404284f7086e 0x543a6884b024a)) (q (w 0x6c09b81c50c2a 0x1004168807d0db6 0x4356801103ce 0x562e486730b0a) (w 0x135c20a82750f6d 0x1b6c18c84330772 0x1a1400086ad0b0a 0x4400c85c9002a)))) (q (q (q (w 0x1ca002c017000a 0xac40b829f00b6 0x5dc00085fd05a2 0xc6422c839c8023) (w 0xee400885f700e2 0x181c20080930106 0x2c2008c0010bfa 0x146c001801588fe)) (q (w 0x172001c07d0802 0xa7c00484e7113a 0x17fc40b87bd007e 0x17d4200807d0006) (w 0x16b400085fd0046 0xc11385f68007 0x16b40e2832f0a46 0xee4303809b0022))) (q (q (w 0xe00280010bfa 0xc004c2510135 0x242f74003800a 0xf400280030023) (w 0x161d081288007 0xc00080cd079d 0xc06685f30012 0x34c001c03d0002)) (q (w 0x1c00bc0030dbe 0x1da003c00302ee 0x9b4115808b0256 0x7d405b80010802) (w 0x66001801704be 0x6434184190db1 0x1c2e3801704be 0x1b7c05380030dbe)))))) (q (q (q (q (w 0x2400f40078006 0x18a00bc0070006 0x5c27184e5000a 0xca001c003000e) (w 0x197a002c60b0076 0x954123823b004a 0x23a002c03d000a 0xbba003c0930106)) (q (w 0x35408e83250466 0xc00280990222 0x17fc14182ee802f 0x35410a804f001e) (w 0x15cc2fa811104b6 0x1c2d6826103da 0xc0c20e400f8be2 0x3400782e88033))) (q (q (w 0x17dc2f881ed004e 0x17f413485f50b5a 0x26c01184db0002 0x354027825b000e) (w 0x4400480190222 0xc0028017058a 0x94412585f28003 0x14000809b000f)) (q (w 0xb1411f89048003 0x2604d85b70032 0x2c27283930059 0x600180050002) (w 0xe4c270801501c1 0x2e00c85b30c9e 0x4005824b0135 0xc00282690012)))) (q (q (w 0x409c86de8003 0x14087865c800b 0xc00085570002 0x182a001c0130003) (w 0xf4001851f0066 0x2e400180070136 0x1e080950002 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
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
  intro h14 h28 h30 h44 h52 h58 h63 h64 h66 h81 h92 h111 h117 h120 h122 h123 h125 h128 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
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
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u17 := (R u81 Z811 81)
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 (R u81 Z2529 81) 121),Z4027⟩,⟨(R u14 Z458 14),Z1597,Z2807,(R Z4110 u120 120)⟩,⟨(R u14 Z770 14),(R u101 Z1938 101),Z3323,(R u14 Z770 14)⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z2258,Z3925,(R (R (R Z996 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z159,(R (R Z1391 u92 92) u123 123),Z2594,Z4044⟩,⟨Z519,Z1723,(R u57 Z2922 57),(R Z4131 u63 63)⟩,⟨(R Z808 u78 78),Z2033,Z3488,(R Z808 u78 78)⟩,⟨(R Z1128 u94 94),(R u101 Z2307 101),Z3955,(R Z1128 u94 94)⟩⟩,⟨⟨(R u7 Z316 7),(R u30 Z1509 30),Z2677,(R Z4061 u120 120)⟩,⟨Z573,Z1773,(R u57 Z3015 57),Z4148⟩,⟨Z880,Z2135,Z3651,Z880⟩,⟨Z1191,Z2346,Z3992,Z1191⟩⟩,⟨⟨(R u71 Z368 71),Z1564,Z2758,(R Z4078 u63 63)⟩,⟨(R u7 Z713 7),Z1867,(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4166 u63 63)⟩,⟨Z917,(R (R Z2193 u44 44) u171 171),Z3823,Z917⟩,⟨Z1225,Z2444,Z4010,Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1338 u92 92) u122 122),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4031⟩,⟨(R (R (R Z487 u66 66) u73 73) u78 78),(R u30 Z1608 30),Z2850,Z4114⟩,⟨Z775,(R u37 (R u7 Z1973 7) 37),Z3351,Z775⟩,⟨(R Z1020 u92 92),Z2262,Z3941,(R Z1020 u92 92)⟩⟩,⟨⟨Z163,(R u30 Z1449 30),(R (R Z2619 u52 52) u179 179),Z4048⟩,⟨(R (R Z540 u67 67) u73 73),Z1728,(R u57 Z2926 57),(R Z4136 u120 120)⟩,⟨(R u81 (R u65 Z847 65) 81),Z2064,Z3524,(R u81 (R u65 Z847 65) 81)⟩,⟨(R u7 Z1146 7),Z2329,(R Z3959 u63 63),(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z330 71),(R u30 Z1513 30),Z2687,Z4065⟩,⟨(R Z597 u92 92),Z1799,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R Z4152 u63 63)⟩,⟨(R Z885 u17 17),(R (R Z2142 u58 58) u170 170),Z3670,(R Z885 u17 17)⟩,⟨Z1198,Z2358,Z3997,Z1198⟩⟩,⟨⟨Z440,Z1581,Z2766,Z4087⟩,⟨(R u71 Z733 71),(R u37 Z1880 37),(R (R (R Z3209 u94 94) u122 122) u125 125),(R u71 Z733 71)⟩,⟨(R Z943 u17 17),(R (R Z2219 u111 111) u123 123),Z3866,(R Z943 u17 17)⟩,⟨(R u57 Z1242 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4014,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1362 u28 28) u155 155),Z2573,Z4035⟩,⟨Z497,(R (R Z1656 u94 94) u128 128),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4120⟩,⟨Z790,(R u101 (R u71 Z2000 71) 101),Z3384,Z790⟩,⟨(R (R Z1044 u5 5) u17 17),Z2266,Z3945,(R (R Z1044 u5 5) u17 17)⟩⟩,⟨⟨Z186,(R u30 Z1501 30),Z2633,Z4053⟩,⟨Z546,Z1735,(R u121 Z2942 121),Z4140⟩,⟨(R u81 (R u65 Z856 65) 81),(R u57 Z2076 57),Z3610,(R u81 (R u65 Z856 65) 81)⟩,⟨(R u71 Z1165 71),Z2335,Z3983,(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z335 7),(R u30 (R u14 Z1517 14) 30),(R Z2694 u120 120),Z4070⟩,⟨(R (R (R Z646 u69 69) u73 73) u78 78),Z1818,(R u57 Z3110 57),(R Z4157 u63 63)⟩,⟨(R u81 Z894 81),Z2152,Z3750,(R u81 Z894 81)⟩,⟨Z1203,Z2369,Z4001,Z1203⟩⟩,⟨⟨(R u14 Z447 14),Z1585,Z2771,Z4097⟩,⟨(R u71 Z745 71),Z1905,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R u71 Z745 71)⟩,⟨Z950,Z2250,Z3901,Z950⟩,⟨(R u121 Z1265 121),(R (R Z2485 u111 111) u128 128),Z4018,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨Z155,(R (R Z1366 u28 28) u155 155),Z2590,Z4040⟩,⟨Z505,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4127⟩,⟨Z802,Z2028,Z3390,Z802⟩,⟨Z1076,Z2271,Z3951,Z1076⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),(R u30 Z1505 30),(R Z2644 u123 123),Z4057⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1755,(R u57 Z3002 57),Z4144⟩,⟨Z876,(R u121 Z2102 121),Z3635,Z876⟩,⟨Z1177,(R u14 Z2342 14),Z3988,Z1177⟩⟩,⟨⟨(R u71 Z362 71),(R u30 Z1522 30),Z2753,Z4074⟩,⟨(R u30 (R u14 Z668 14) 30),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u57 Z3124 57),(R Z4162 u120 120)⟩,⟨Z901,(R Z2167 u122 122),Z3756,Z901⟩,⟨Z1213,Z2386,Z4006,Z1213⟩⟩,⟨⟨(R u14 Z453 14),Z1590,Z2799,Z4106⟩,⟨(R u14 Z762 14),(R u37 Z1910 37),Z3318,(R u14 Z762 14)⟩,⟨Z982,Z2254,Z3909,Z982⟩,⟨(R u121 (R u81 Z1276 81) 121),(R u57 Z2493 57),Z4023,(R u121 (R u81 Z1276 81) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z1322,Z2541,Z4028⟩,⟨(R u14 Z459 14),Z1598,Z2810,Z4111⟩,⟨(R u14 Z771 14),(R u101 Z1939 101),Z3325,(R u14 Z771 14)⟩,⟨(R Z1017 u92 92),Z2259,Z3927,(R Z1017 u92 92)⟩⟩,⟨⟨Z160,(R (R Z1392 u92 92) u123 123),(R (R Z2615 u52 52) u179 179),Z4045⟩,⟨Z525,Z1724,(R u57 Z2923 57),Z4132⟩,⟨(R u81 (R u65 Z840 65) 81),Z2034,Z3495,(R u81 (R u65 Z840 65) 81)⟩,⟨(R u7 Z1135 7),(R u101 Z2311 101),(R Z3956 u120 120),(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u30 (R u14 Z1510 14) 30),Z2681,Z4062⟩,⟨Z574,Z1787,Z3052,(R Z4149 u120 120)⟩,⟨Z882,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3661,Z882⟩,⟨Z1193,(R u14 Z2347 14),Z3993,Z1193⟩⟩,⟨⟨(R u71 Z369 71),Z1565,Z2760,Z4079⟩,⟨(R u7 Z722 7),Z1868,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),(R Z4167 u63 63)⟩,⟨Z922,(R (R Z2194 u44 44) u171 171),Z3824,Z922⟩,⟨(R Z1231 u120 120),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4011,(R Z1231 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1339 u94 94) u122 122),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4032⟩,⟨(R (R (R Z488 u66 66) u73 73) u78 78),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2855 u117 117) u120 120),Z4115⟩,⟨Z776,(R u37 (R u7 Z1974 7) 37),Z3352,Z776⟩,⟨(R Z1021 u92 92),Z2263,Z3942,(R Z1021 u92 92)⟩⟩,⟨⟨Z164,(R (R Z1495 u94 94) u125 125),Z2621,(R Z4049 u63 63)⟩,⟨(R (R Z541 u67 67) u73 73),Z1729,(R u57 Z2927 57),Z4137⟩,⟨(R u81 (R u65 Z849 65) 81),(R u57 Z2067 57),Z3545,(R u81 (R u65 Z849 65) 81)⟩,⟨(R u7 Z1148 7),Z2330,Z3980,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z331 71),(R u30 (R u14 Z1514 14) 30),Z2688,Z4067⟩,⟨(R Z598 u92 92),(R (R Z1813 u67 67) u97 97),(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z4154 u120 120)⟩,⟨(R Z887 u17 17),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3689,(R Z887 u17 17)⟩,⟨Z1200,Z2361,(R Z3998 u63 63),Z1200⟩⟩,⟨⟨(R u14 Z441 14),Z1582,Z2767,Z4089⟩,⟨(R u71 Z736 71),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3210 u94 94) u122 122) u128 128),(R u71 Z736 71)⟩,⟨(R u81 Z945 81),(R Z2220 u123 123),Z3868,(R u81 Z945 81)⟩,⟨(R u57 Z1245 57),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4015,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1363 u28 28) u155 155),Z2579,Z4036⟩,⟨Z499,(R (R Z1657 u92 92) u128 128),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4124 u120 120)⟩,⟨Z791,Z2011,Z3385,Z791⟩,⟨Z1051,Z2267,Z3946,Z1051⟩⟩,⟨⟨Z187,(R u30 Z1502 30),Z2639,Z4054⟩,⟨Z548,Z1737,(R u121 Z2944 121),Z4141⟩,⟨(R u81 Z859 81),(R u57 Z2080 57),Z3613,(R u81 Z859 81)⟩,⟨(R u71 Z1169 71),(R u14 Z2336 14),Z3984,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z340 7),(R u30 Z1518 30),(R Z2696 u120 120),Z4071⟩,⟨(R (R (R Z647 u69 69) u73 73) u78 78),Z1831,(R u57 Z3111 57),Z4159⟩,⟨(R u81 Z895 81),Z2156,Z3752,(R u81 Z895 81)⟩,⟨Z1206,Z2372,Z4002,Z1206⟩⟩,⟨⟨Z450,Z1586,Z2796,Z4099⟩,⟨(R u71 Z748 71),(R u37 Z1906 37),(R (R (R Z3262 u111 111) u123 123) u128 128),(R u71 Z748 71)⟩,⟨Z952,Z2251,Z3903,Z952⟩,⟨(R u121 Z1268 121),(R (R Z2486 u111 111) u128 128),Z4019,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨Z156,Z1384,(R Z2591 u122 122),Z4041⟩,⟨Z509,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4128⟩,⟨Z803,Z2029,Z3424,Z803⟩,⟨(R u30 Z1091 30),Z2274,Z3952,(R u30 Z1091 30)⟩⟩,⟨⟨(R u7 Z305 7),(R u30 (R u14 Z1506 14) 30),(R Z2646 u123 123),Z4058⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z1760 u66 66) u97 97),(R u57 Z3003 57),Z4145⟩,⟨Z877,(R (R Z2112 u73 73) u97 97),Z3641,Z877⟩,⟨Z1182,Z2343,Z3989,Z1182⟩⟩,⟨⟨(R u71 Z364 71),Z1553,Z2754,(R Z4075 u120 120)⟩,⟨(R u30 (R u14 Z671 14) 30),(R (R (R Z1844 u44 44) u52 52) u164 164),Z3158,(R Z4163 u120 120)⟩,⟨Z903,(R Z2168 u122 122),Z3757,Z903⟩,⟨Z1219,Z2389,Z4007,Z1219⟩⟩,⟨⟨Z454,Z1592,(R (R Z2800 u117 117) u120 120),Z4107⟩,⟨Z765,(R u37 Z1911 37),Z3319,Z765⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z2255,Z3917,(R (R (R Z992 u28 28) u52 52) u148 148)⟩,⟨(R u121 (R u81 Z1279 81) 121),(R u57 Z2499 57),Z4024,(R u121 (R u81 Z1279 81) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R Z1336 u92 92) u94 94) u122 122),Z2560,Z4029⟩,⟨Z460,Z1600,Z2813,Z4112⟩,⟨(R u14 Z773 14),(R u37 (R u7 Z1962 7) 37),Z3327,(R u14 Z773 14)⟩,⟨(R Z1018 u92 92),Z2260,Z3935,(R Z1018 u92 92)⟩⟩,⟨⟨Z161,(R Z1393 u123 123),(R (R Z2616 u52 52) u179 179),(R Z4046 u120 120)⟩,⟨Z526,Z1726,(R u57 Z2924 57),Z4133⟩,⟨(R u81 (R u65 Z843 65) 81),Z2055,Z3505,(R u81 (R u65 Z843 65) 81)⟩,⟨(R u7 Z1137 7),(R u101 Z2320 101),Z3957,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z320 71),(R u30 Z1511 30),Z2682,Z4063⟩,⟨Z594,Z1788,(R (R (R Z3099 u122 122) u123 123) u128 128),Z4150⟩,⟨Z883,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3663,Z883⟩,⟨Z1195,(R u14 Z2348 14),(R Z3995 u120 120),Z1195⟩⟩,⟨⟨Z386,(R Z1577 u63 63),Z2764,Z4081⟩,⟨(R u7 Z723 7),(R u37 Z1873 37),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),(R u7 Z723 7)⟩,⟨Z926,(R (R Z2195 u44 44) u171 171),Z3825,Z926⟩,⟨Z1235,(R (R Z2457 u44 44) u176 176),Z4012,Z1235⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z4033 u63 63)⟩,⟨Z493,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2869,Z4116⟩,⟨Z777,(R u101 (R u71 Z1988 71) 101),Z3359,Z777⟩,⟨(R Z1022 u92 92),Z2264,Z3943,(R Z1022 u92 92)⟩⟩,⟨⟨Z184,(R (R Z1496 u94 94) u125 125),Z2626,Z4050⟩,⟨(R Z544 u67 67),Z1732,(R u57 Z2928 57),Z4138⟩,⟨(R u81 (R u65 Z851 65) 81),(R u57 Z2070 57),Z3550,(R u81 (R u65 Z851 65) 81)⟩,⟨(R u7 Z1149 7),Z2332,Z3981,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u30 Z1515 30),Z2689,Z4068⟩,⟨(R Z625 u5 5),(R (R Z1814 u67 67) u97 97),(R (R (R Z3103 u92 92) u123 123) u128 128),Z4155⟩,⟨(R u81 Z891 81),Z2145,Z3691,(R u81 Z891 81)⟩,⟨Z1201,Z2366,Z3999,Z1201⟩⟩,⟨⟨Z443,Z1583,Z2768,Z4091⟩,⟨(R u71 Z739 71),(R u101 Z1891 101),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),(R u71 Z739 71)⟩,⟨(R u81 Z947 81),(R (R Z2221 u111 111) u123 123),Z3895,(R u81 Z947 81)⟩,⟨(R u57 Z1248 57),(R (R Z2482 u111 111) u128 128),(R Z4016 u63 63),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1364 u28 28) u155 155),(R Z2588 u122 122),Z4038⟩,⟨Z500,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z2882 u52 52) u184 184),(R Z4125 u120 120)⟩,⟨Z794,Z2022,Z3386,Z794⟩,⟨(R u81 Z1054 81),Z2268,Z3948,(R u81 Z1054 81)⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),(R u30 (R u14 Z1503 14) 30),(R Z2641 u123 123),Z4055⟩,⟨Z551,Z1750,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4142⟩,⟨Z864,(R u121 Z2093 121),Z3632,Z864⟩,⟨(R u71 Z1171 71),Z2340,Z3985,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 Z341 7),(R u30 (R u14 Z1519 14) 30),(R u37 Z2714 37),Z4072⟩,⟨(R u14 Z656 14),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u57 Z3112 57),Z4160⟩,⟨(R u81 Z897 81),(R Z2164 u122 122),Z3753,(R u81 Z897 81)⟩,⟨Z1209,(R Z2377 u78 78),Z4003,Z1209⟩⟩,⟨⟨(R u14 Z451 14),Z1588,Z2797,Z4103⟩,⟨Z758,(R u37 Z1907 37),(R (R (R Z3263 u111 111) u123 123) u125 125),Z758⟩,⟨(R u81 Z958 81),Z2252,Z3905,(R u81 Z958 81)⟩,⟨(R u121 (R u81 Z1270 81) 121),Z2488,Z4020,(R u121 (R u81 Z1270 81) 121)⟩⟩⟩,⟨⟨⟨Z157,(R (R Z1389 u92 92) u123 123),(R Z2592 u122 122),Z4042⟩,⟨Z512,(R u37 (R u1 Z1678 1) 37),(R u57 Z2920 57),Z4129⟩,⟨Z804,Z2030,Z3427,Z804⟩,⟨(R Z1123 u94 94),Z2276,Z3953,(R Z1123 u94 94)⟩⟩,⟨⟨(R u7 Z306 7),(R u30 Z1507 30),Z2675,Z4059⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1761 u66 66) u97 97),(R u57 Z3013 57),(R Z4146 u63 63)⟩,⟨Z878,Z2117,Z3644,Z878⟩,⟨Z1186,(R u14 Z2344 14),Z3990,Z1186⟩⟩,⟨⟨(R u71 Z365 71),Z1558,Z2755,Z4076⟩,⟨(R (R u14 Z674 14) u142 142),Z1848,(R u30 Z3178 30),(R (R Z4164 u63 63) u120 120)⟩,⟨Z905,Z2170,Z3818,Z905⟩,⟨Z1220,(R Z2408 u63 63),Z4008,Z1220⟩⟩,⟨⟨Z455,Z1594,(R (R Z2802 u117 117) u120 120),Z4108⟩,⟨Z768,(R u101 Z1936 101),Z3321,Z768⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),Z2256,Z3921,(R (R (R Z994 u28 28) u52 52) u148 148)⟩,⟨Z1288,(R u121 Z2516 121),Z4025,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z4030 u120 120)⟩,⟨Z482,Z1606,(R Z2832 u63 63),(R Z4113 u63 63)⟩,⟨(R u14 Z774 14),(R u37 (R u7 Z1971 7) 37),Z3328,(R u14 Z774 14)⟩,⟨Z1019,Z2261,Z3940,Z1019⟩⟩,⟨⟨Z162,Z1447,(R (R Z2618 u52 52) u179 179),Z4047⟩,⟨Z529,Z1727,(R u57 Z2925 57),Z4134⟩,⟨(R u81 (R u65 Z845 65) 81),(R Z2058 u120 120),Z3506,(R u81 (R u65 Z845 65) 81)⟩,⟨(R u7 Z1139 7),(R (R Z2325 u111 111) u125 125),Z3958,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z321 71),(R u30 (R u14 Z1512 14) 30),Z2683,(R Z4064 u63 63)⟩,⟨(R Z596 u92 92),Z1791,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z4151⟩,⟨Z884,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3665,Z884⟩,⟨Z1197,Z2356,Z3996,Z1197⟩⟩,⟨⟨(R Z410 u137 137),Z1580,Z2765,Z4085⟩,⟨(R u7 Z725 7),(R u37 Z1879 37),(R (R (R Z3208 u94 94) u125 125) u128 128),(R u7 Z725 7)⟩,⟨Z935,(R (R Z2217 u111 111) u123 123),Z3854,Z935⟩,⟨(R u57 Z1239 57),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z4013 u120 120),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1341,Z2568,Z4034⟩,⟨Z496,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2875,Z4118⟩,⟨Z778,(R u101 (R u71 Z1997 71) 101),Z3382,Z778⟩,⟨Z1032,Z2265,Z3944,Z1032⟩⟩,⟨⟨Z185,(R (R Z1498 u94 94) u125 125),Z2627,Z4051⟩,⟨(R (R Z545 u67 67) u73 73),Z1734,(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z4139 u63 63)⟩,⟨(R u81 (R u65 Z853 65) 81),(R u57 Z2074 57),Z3603,(R u81 (R u65 Z853 65) 81)⟩,⟨(R u71 Z1161 71),(R u14 Z2333 14),Z3982,(R u71 Z1161 71)⟩⟩,⟨⟨Z334,(R u30 (R u14 Z1516 14) 30),Z2693,Z4069⟩,⟨Z641,(R (R Z1817 u67 67) u97 97),(R (R (R Z3104 u92 92) u122 122) u128 128),Z4156⟩,⟨(R u81 Z892 81),Z2150,Z3696,(R u81 Z892 81)⟩,⟨Z1202,Z2367,Z4000,Z1202⟩⟩,⟨⟨Z444,Z1584,Z2770,(R Z4095 u120 120)⟩,⟨(R u71 Z742 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u71 Z742 71)⟩,⟨Z948,(R (R Z2222 u111 111) u123 123),Z3899,Z948⟩,⟨(R u57 Z1251 57),(R (R Z2484 u111 111) u128 128),Z4017,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z1365 u28 28) u155 155),(R Z2589 u122 122),Z4039⟩,⟨Z503,(R u37 (R u1 Z1666 1) 37),(R (R Z2883 u64 64) u184 184),Z4126⟩,⟨Z801,Z2025,Z3388,Z801⟩,⟨(R (R Z1073 u69 69) u117 117),Z2269,Z3949,(R (R Z1073 u69 69) u117 117)⟩⟩,⟨⟨(R u14 Z264 14),(R u30 Z1504 30),(R Z2642 u123 123),Z4056⟩,⟨Z557,Z1752,(R u57 Z3001 57),(R Z4143 u120 120)⟩,⟨Z875,(R u121 Z2096 121),Z3633,Z875⟩,⟨(R u71 Z1175 71),Z2341,Z3987,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z344 7),(R u30 (R u14 Z1520 14) 30),(R Z2722 u181 181),Z4073⟩,⟨(R u30 (R u14 Z664 14) 30),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u57 Z3123 57),(R Z4161 u63 63)⟩,⟨(R u81 Z899 81),(R Z2166 u122 122),Z3754,(R u81 Z899 81)⟩,⟨Z1210,Z2383,Z4005,Z1210⟩⟩,⟨⟨(R u14 Z452 14),Z1589,Z2798,Z4105⟩,⟨(R u14 Z759 14),(R u37 Z1908 37),Z3317,(R u14 Z759 14)⟩,⟨Z970,Z2253,Z3907,Z970⟩,⟨(R u121 Z1274 121),(R u57 Z2490 57),Z4022,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨Z158,(R (R Z1390 u92 92) u123 123),(R Z2593 u122 122),Z4043⟩,⟨Z515,Z1712,(R u57 Z2921 57),(R Z4130 u63 63)⟩,⟨(R Z806 u78 78),Z2031,Z3446,(R Z806 u78 78)⟩,⟨(R Z1124 u94 94),(R u37 Z2278 37),Z3954,(R Z1124 u94 94)⟩⟩,⟨⟨(R u7 Z315 7),(R u30 (R u14 Z1508 14) 30),Z2676,Z4060⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1765,(R u57 Z3014 57),Z4147⟩,⟨Z879,Z2126,Z3645,Z879⟩,⟨Z1189,(R u14 Z2345 14),Z3991,Z1189⟩⟩,⟨⟨(R u71 Z366 71),Z1559,Z2757,Z4077⟩,⟨(R u7 Z710 7),Z1866,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4165⟩,⟨Z908,(R (R Z2191 u44 44) u171 171),Z3820,Z908⟩,⟨Z1222,Z2435,Z4009,Z1222⟩⟩,⟨⟨Z456,Z1595,Z2806,Z4109⟩,⟨(R u14 Z769 14),(R u101 Z1937 101),Z3322,(R u14 Z769 14)⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),Z2257,Z3923,(R (R (R Z995 u28 28) u52 52) u148 148)⟩,⟨(R u30 Z1305 30),(R u121 (R u81 Z2523 81) 121),Z4026,(R u30 Z1305 30)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
