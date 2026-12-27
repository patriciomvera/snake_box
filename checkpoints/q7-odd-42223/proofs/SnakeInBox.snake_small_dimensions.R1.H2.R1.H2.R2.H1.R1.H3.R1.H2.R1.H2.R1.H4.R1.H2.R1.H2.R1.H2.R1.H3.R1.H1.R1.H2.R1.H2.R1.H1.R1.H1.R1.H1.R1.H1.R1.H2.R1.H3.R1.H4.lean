import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2080975) (lf 155653) (lf 155653)) (lf 59927477755949) (lf 53332555767885) (lf 1153061709118619870)) (node (lf 1140957193) (lf 137451504287898) (lf 9445746397716005191840) (lf 3260743)) (node (lf 13745371906056) (lf 1053962173398220994) (lf 68727060930667) (lf 92369177608216)) (node (lf 88521223381137) (lf 121510330785989) (lf 1085498367919390896) (lf 17047060524))) (node (node (node (lf 2483200005) (lf 125359358771296) (lf 2483200005) (lf 2483200005)) (lf 11745452199) (lf 139103053766869) (lf 1157563659344281824)) (node (lf 7674638256168252833928) (lf 680003) (lf 15839568068) (lf 3277151)) (node (lf 102814874558611) (lf 14832738445) (lf 139104396091627) (lf 17046896664)) (node (lf 97867944738979) (lf 47834259308566) (lf 1728691) (lf 1597512))) (node (node (node (lf 40133852209157) (lf 138554572243056) (lf 40133852209157) (lf 40133852209157)) (lf 97318390276241) (lf 9298154428528259072156) (lf 3195149)) (node (lf 1220629) (lf 125358017388738) (lf 57731273498697) (lf 11274616839)) (node (lf 3394471143134332141588) (lf 53331750363153) (lf 9298240007368016167084) (lf 138548935098396)) (node (lf 783718705347707014) (lf 136903762043033) (lf 2056315) (lf 16644595832))) (node (node (lf 112710479126669) (lf 12349489300) (lf 1843297) (lf 3195173)) (node (lf 117108525703317) (lf 468418346611146760) (lf 62129453998121) (lf 14362001415)) (node (lf 14966579351) (lf 14430150867) (lf 1974385) (lf 138549740404776)) (node (lf 163834346438699) (lf 6107586587) (lf 68726792364093) (lf 14227767375)))) (node (node (node (node (lf 1204359) (lf 126458065109076) (lf 1204359) (lf 1204359)) (lf 2213825486369090469900) (lf 53332555702301) (lf 141304359002361)) (node (lf 3288473609) (lf 4094009373) (lf 7181475939) (lf 3244363)) (node (lf 101715631349909) (lf 7315529805) (lf 68727060930661) (lf 13087473688)) (node (lf 725166411895472272) (lf 119311307415701) (lf 1007715) (lf 1523791))) (node (node (node (lf 1105927) (lf 138553498501216) (lf 1105927) (lf 1105927)) (lf 3288703017) (lf 139103322218709) (lf 3227907)) (node (lf 1812127763) (lf 1728707) (lf 15839568068) (lf 3211631)) (node (lf 120409073868947) (lf 663631) (lf 139104127639725) (lf 10469531676)) (node (lf 24741763391493) (lf 122609976631495) (lf 16712130775) (lf 14227767363))) (node (node (node (lf 40134926016521) (lf 17047715964) (lf 40134926016521) (lf 40134926016521)) (lf 797232803100295312) (lf 1576312652513886286) (lf 3244303)) (node (lf 15944596496389) (lf 98530627489893313900199942) (lf 62129454243881) (lf 1523719)) (node (lf 121506840682651) (lf 101553901350691461298487312) (lf 9298240007367613317292) (lf 11274838056)) (node (lf 26940786647049) (lf 136904298930329) (lf 16980599019) (lf 2080963))) (node (node (lf 112161730035853) (lf 417831) (lf 53332622934096) (lf 3309867)) (node (lf 1237015) (lf 876623) (lf 8255283307) (lf 15301640199)) (node (lf 53328528777241) (lf 14430134419) (lf 508967238281003088) (lf 13087637548)) (node (lf 129204227498147) (lf 14832853147) (lf 563017030879117372) (lf 15033172047)))) (node (node (node (node (lf 1597603) (lf 17047388244) (lf 1597603) (lf 1597603)) (lf 3984766960640735870988) (lf 68725718556701) (lf 141304358969569)) (node (lf 5436219409) (lf 1423205656064000028) (lf 1876069) (lf 3178833)) (node (lf 6789122479188201341064) (lf 7315628109) (lf 68727060930605) (lf 116558433779736)) (node (lf 2617548835) (lf 972894631594852500) (lf 811059) (lf 15033909344))) (node (node (node (lf 581639) (lf 136354743648356) (lf 581639) (lf 581639)) (lf 7583703085) (lf 139103322218653) (lf 3293443)) (node (lf 10134659219) (lf 55531042054213) (lf 468430992672604198) (lf 3342703)) (node (lf 1286173) (lf 1712335) (lf 139104396091597) (lf 13892812828)) (node (lf 10773096719422698307588) (lf 9076770979996205891734) (lf 2039929) (lf 15033172035))) (node (node (lf 79791760605864921497911300) (lf 417811) (lf 123710025195679) (lf 3178773)) (node (lf 10182728842672787832836) (lf 44535120453701) (lf 66528037642341) (lf 1597575)) (node (lf 990879889489084564) (lf 1008921229322190992) (lf 1648378493627318350) (lf 13892911144)) (node (lf 468400752277356552) (lf 1117015867454554264) (lf 17114816731) (lf 14362001480))) (node (node (lf 1695889) (lf 3355754518) (lf 123710025212121) (lf 3350935)) (node (lf 5838659603) (lf 1679555) (lf 4501501009324950700074) (lf 16107233392)) (node (lf 2214797329) (lf 46734814781461) (lf 508966138500743216) (lf 116559775957036)) (node (lf 1053937981860438178) (lf 9224371956933029675162) (lf 140754468946156) (lf 15436734566)))) (node (node (node (node (lf 2483101701) (lf 131955757547606) (lf 2483101701) (lf 2483101701)) (lf 1062946280693907596) (lf 105181121517887267174711324) (lf 141304224686305)) (node (lf 11879456905) (lf 4026925088) (lf 486445941139456068) (lf 3195229)) (node (lf 7969822190145161560200) (lf 14832738501) (lf 68726792233005) (lf 126454038577176)) (node (lf 3615787041520735256611) (lf 52232641470535) (lf 2023635) (lf 16644522104))) (node (node (node (lf 1630343) (lf 136354877866086) (lf 1630343) (lf 1630343)) (lf 11216124826914660876304) (lf 139103053652125) (lf 3211529)) (node (lf 12013723795) (lf 97926090784102505085681668) (lf 130857387475110) (lf 10200743943)) (node (lf 51131384602653) (lf 1712209) (lf 139104127590573) (lf 125354795368476)) (node (lf 6912548903) (lf 136903762043093) (lf 140754200477880) (lf 15436636262))) (node (node (lf 42334217805837) (lf 12550824099) (lf 140202699612375) (lf 3277083)) (node (lf 10537312403) (lf 57729796874249) (lf 66527500738601) (lf 1105999)) (node (lf 10805829787) (lf 5704933395) (lf 140203907735727) (lf 125355600674856)) (node (lf 101166412513416) (lf 8255152219) (lf 9372081034554964132026) (lf 16107044936))) (node (node (lf 1695903) (lf 136901614182553) (lf 123709890961617) (lf 3293509)) (node (lf 711652314142883974) (lf 1925327) (lf 16040943787) (lf 16912539772)) (node (lf 10625756950164750401552) (lf 46734747664404) (lf 141303419363505) (lf 126455380754476)) (node (lf 33538124898341) (lf 53332555816989) (lf 141304358985967) (lf 16644694136))))) (node (node (node (node (node (lf 286725) (lf 117661971955796) (lf 286725) (lf 286725)) (lf 33538124849165) (lf 68725987057749) (lf 1153061709118554334)) (node (lf 2214731789) (lf 137451504222362) (lf 9445746397716005126304) (lf 3342663)) (node (lf 17593863946248) (lf 1679437) (lf 68726792478821) (lf 94568200896536)) (node (lf 123705863938201) (lf 121510330785941) (lf 9445818464107209818288) (lf 1523779))) (node (node (node (lf 4630683653) (lf 126458870415456) (lf 4630683653) (lf 4630683653)) (lf 16040452267) (lf 121510733455517) (lf 3162371)) (node (lf 1543675923) (lf 811075) (lf 1933541) (lf 3318163)) (node (lf 120407060603027) (lf 15906480269) (lf 132507057873069) (lf 92369446043676)) (node (lf 24741763391523) (lf 51682885550102) (lf 137455463973042) (lf 1695811))) (node (node (node (lf 40134925950981) (lf 17047617648) (lf 40134925950981) (lf 40134925950981)) (lf 132503030833321) (lf 1826911) (lf 3326221)) (node (lf 15944596496403) (lf 125358554259650) (lf 57731273498665) (lf 11275395112)) (node (lf 3394471143134332141580) (lf 62128917192721) (lf 8855504637150434525356) (lf 17046929436)) (node (lf 1035923583082487942) (lf 136904298930389) (lf 8389615723) (lf 16912449603))) (node (node (lf 112711552966797) (lf 12349489300) (lf 53332690051153) (lf 3309861)) (node (lf 14295441557) (lf 647245) (lf 66527500509225) (lf 14362402902)) (node (lf 1318945) (lf 14698586323) (lf 62129856946257) (lf 17047027752)) (node (lf 163834346430498) (lf 14967087323) (lf 68727664902236) (lf 14228774996)))) (node (node (node (node (lf 1335431) (lf 131955623329876) (lf 1335431) (lf 1335431)) (lf 3984766962290204688420) (lf 68725987057693) (lf 141304359002353)) (node (lf 5435957257) (lf 8389107757) (lf 6778806307) (lf 3260747)) (node (lf 119307280490633) (lf 5436448781) (lf 62129722662989) (lf 10201137176)) (node (lf 1008894837821505680) (lf 121510330671253) (lf 1007699) (lf 1695930))) (node (node (node (lf 73735) (lf 17047486560) (lf 73735) (lf 73735)) (lf 26941055115281) (lf 123709890928797) (lf 3252619)) (node (lf 5570224147) (lf 1613893) (lf 1892455) (lf 3244399)) (node (lf 837756402579759250) (lf 647239) (lf 139104396091621) (lf 13087506460)) (node (lf 55528357437477) (lf 9076798002144061571270) (lf 17114783975) (lf 14228676692))) (node (node (lf 40134926082057) (lf 1080961229026295952) (lf 1576312102422495310) (lf 3260687)) (node (lf 46731190542357) (lf 98531217785703672605851654) (lf 66527500755017) (lf 1523847)) (node (lf 86322065875085) (lf 132506252353741) (lf 1957999) (lf 13087604776)) (node (lf 468400752277372964) (lf 1117015867454570708) (lf 16980599003) (lf 647240))) (node (node (lf 647185) (lf 417815) (lf 53332622934048) (lf 3178801)) (node (lf 1677910035) (lf 876635) (lf 7449960547) (lf 15301927012)) (node (lf 2214830097) (lf 14698569875) (lf 508967238281003056) (lf 11543314476)) (node (lf 129205167038635) (lf 14967070875) (lf 68726725247036) (lf 15034081376)))) (node (node (node (node (lf 106663500726406) (lf 123159664394326) (lf 106663500726406) (lf 106663500726406)) (lf 3984766962290204639244) (lf 68725718491165) (lf 141304358904033)) (node (lf 2951695242168969035784) (lf 499761) (lf 59930162520133) (lf 3244369)) (node (lf 7969714099905612644488) (lf 6241755149) (lf 68726792429645) (lf 117657945423896)) (node (lf 2885984291) (lf 990909030104334484) (lf 679987) (lf 15302344804))) (node (node (node (lf 1122439) (lf 138553766936676) (lf 1122439) (lf 1122439)) (lf 3288670225) (lf 139103053717709) (lf 3326211)) (node (lf 10403094675) (lf 55530236715013) (lf 495453140528185382) (lf 3252619)) (node (lf 18143888187405) (lf 1695943) (lf 139104396091565) (lf 116558702215196)) (node (lf 10773348923200854310916) (lf 9076798002144061472918) (lf 141303956299961) (lf 15033983072))) (node (node (lf 92919001391241) (lf 1532083) (lf 140202833862871) (lf 3227925)) (node (lf 10182981046450943836164) (lf 40136939708425) (lf 62129454227529) (lf 589831)) (node (lf 990879889489084556) (lf 1728595) (lf 132507192090855) (lf 116559507521576)) (node (lf 101716705222823) (lf 1794139) (lf 17114816699) (lf 15033172040))) (node (node (lf 1302663) (lf 12416524441) (lf 123710025212113) (lf 3178821)) (node (lf 10256777027746147745798) (lf 1794253) (lf 16040960235) (lf 16643981319)) (node (lf 53328528744465) (lf 51132995510293) (lf 141303419363565) (lf 117659287601196)) (node (lf 1053944579064430763) (lf 1810525) (lf 140754468946140) (lf 16107044943)))) (node (node (node (node (lf 4630585349) (lf 136353804124246) (lf 4630585349) (lf 4630585349)) (lf 129753983303820) (lf 123709890978005) (lf 141303956250849)) (node (lf 11879587985) (lf 1597507) (lf 486445941139456036) (lf 3244381)) (node (lf 1269787) (lf 15906480325) (lf 110016824881924623630630988) (lf 131951596797976)) (node (lf 11476983971) (lf 52232641372183) (lf 2023603) (lf 16912957564))) (node (node (node (lf 1122313) (lf 138553901154406) (lf 1122313) (lf 1122313)) (lf 97318524526761) (lf 9298167940976811344076) (lf 3227913)) (node (lf 12013756563) (lf 97926681115943859833552900) (lf 135255433986214) (lf 10201653272)) (node (lf 51131384569877) (lf 53331750395977) (lf 130307497500845) (lf 126454307012636)) (node (lf 6912532515) (lf 119311441764505) (lf 1153058410315055288) (lf 16107044931))) (node (node (lf 9887797112474236461060) (lf 12550824083) (lf 140202699579551) (lf 3178785)) (node (lf 117108525670547) (lf 468418346611163204) (lf 57731139051561) (lf 1695879)) (node (lf 10805829783) (lf 6107619411) (lf 140203773485287) (lf 126455112319016)) (node (lf 101166882300040) (lf 6376087635) (lf 2072701) (lf 16643981384))) (node (node (lf 1695919) (lf 136351858360472) (lf 123709890961569) (lf 3342661)) (node (lf 963857191877664902) (lf 1794243) (lf 1126030764565946538) (lf 2080775)) (node (lf 88521357631641) (lf 414377900465750036) (lf 141303419347121) (lf 131952938975276)) (node (lf 33538393350181) (lf 68725718605909) (lf 140204310388959) (lf 16912449615))))) (node (node (node (node (node (lf 286739) (lf 123159530176596) (lf 286739) (lf 286739)) (lf 59927477723173) (lf 53332555767837) (lf 1153061708850118878)) (node (lf 5435957261) (lf 1126002723126591642) (lf 9445746397715736690848) (lf 3162443)) (node (lf 17593863929864) (lf 5436448837) (lf 59930565189677) (lf 12483493912)) (node (lf 123705863938193) (lf 121510599237829) (lf 1153054011731607728) (lf 1597626))) (node (node (node (lf 4630814725) (lf 131956428636256) (lf 4630814725) (lf 4630814725)) (lf 16040452263) (lf 139103053766813) (lf 3187075)) (node (lf 1812111379) (lf 1614019) (lf 15839568068) (lf 3342687)) (node (lf 120409073885339) (lf 8707854109071898083468) (lf 139104127639781) (lf 94568469331996)) (node (lf 55528088969251) (lf 122610110882003) (lf 17114800375) (lf 1597519))) (node (node (node (lf 22541666230281) (lf 138555109113976) (lf 22541666230281) (lf 22541666230281)) (lf 132503030833297) (lf 53332690034775) (lf 3162383)) (node (lf 46730922074131) (lf 1630279) (lf 66528037642343) (lf 11543085063)) (node (lf 3394471143134332092428) (lf 101553310987325458780586000) (lf 9298240007368015970476) (lf 94569274638376)) (node (lf 1035923583015338118) (lf 123709622493337) (lf 8389615707) (lf 16913031292))) (node (node (lf 112160656195725) (lf 1458324) (lf 53332690051105) (lf 3227943)) (node (lf 14295474325) (lf 745549) (lf 1925227) (lf 15033171975)) (node (lf 18143888220177) (lf 14295916691) (lf 62129856716849) (lf 12483657772)) (node (lf 102816082665643) (lf 14832853203) (lf 68727664902204) (lf 14362001487)))) (node (node (node (node (lf 1335443) (lf 136353669906516) (lf 1335443) (lf 1335443)) (lf 3984712917445207425036) (lf 68725718556749) (lf 141304359002337)) (node (lf 3288604689) (lf 8389107741) (lf 7181492323) (lf 3293515)) (node (lf 119309428007061) (lf 6241755205) (lf 62129722662957) (lf 10201194520)) (node (lf 1008894837821472912) (lf 990910679573217476) (lf 1007667) (lf 14228602964))) (node (node (node (lf 188423) (lf 126459138850916) (lf 188423) (lf 188423)) (lf 62125695672361) (lf 139103322218701) (lf 3260675)) (node (lf 5570256915) (lf 46734412161093) (lf 495453140528414790) (lf 3285391)) (node (lf 981871590655615122) (lf 778319) (lf 132507057823949) (lf 10469572636)) (node (lf 55528088969221) (lf 8191327264458147414166) (lf 17114783959) (lf 14362001475))) (node (node (lf 79790579942186610048679940) (lf 1466419) (lf 123710025195735) (lf 3293455)) (node (lf 46730922074117) (lf 963883583311200390) (lf 66527500754985) (lf 548871)) (node (lf 121506572230805) (lf 132505178579089) (lf 62129856929895) (lf 11274879016)) (node (lf 468396903785332744) (lf 1117012018962530456) (lf 16980598971) (lf 1695816))) (node (node (lf 148439304372230) (lf 3422871575) (lf 53332622835744) (lf 3326257)) (node (lf 47830433718291) (lf 12175328519692063703106) (lf 8255299691) (lf 15436144742)) (node (lf 53328528777233) (lf 8043744303020015894674) (lf 508967238280806448) (lf 11543371820)) (node (lf 102816082649251) (lf 14698569883) (lf 141304224653533) (lf 15301640271)))) (node (node (node (node (lf 872488965) (lf 125358687682646) (lf 872488965) (lf 872488965)) (lf 96768634470540) (lf 105180088500219139439820828) (lf 141304224751857)) (node (lf 10805715085) (lf 499745) (lf 59930162520101) (lf 3342673)) (node (lf 7969822190145161576596) (lf 3984911095072614285324) (lf 68726792429613) (lf 123155503644696)) (node (lf 2886000675) (lf 990910679573102740) (lf 67076786634802) (lf 15436562534))) (node (node (node (lf 1237127) (lf 17047519332) (lf 1237127) (lf 1237127)) (lf 7583703081) (lf 121510330736797) (lf 3350935)) (node (lf 12013707411) (lf 55531042086981) (lf 135255904018630) (lf 3187075)) (node (lf 51129505521685) (lf 1827023) (lf 132507057627309) (lf 117658213859356)) (node (lf 1368103) (lf 9076798001593970114710) (lf 141303956054201) (lf 15301640259))) (node (node (lf 83572548509830) (lf 1466531) (lf 123710025162911) (lf 3277077)) (node (lf 86321931657363) (lf 44535120453641) (lf 62129454227497) (lf 1105992)) (node (lf 990878240020267148) (lf 5839167571) (lf 140203907735787) (lf 117659019165736)) (node (lf 101166882300070) (lf 6376104027) (lf 16846250171) (lf 15301640264))) (node (node (lf 1433735) (lf 16711622825) (lf 141302345490653) (lf 3195205)) (node (lf 118207768879251) (lf 1925325) (lf 16846266603) (lf 16644104312)) (node (lf 6509830169) (lf 50583239802948) (lf 132507192107217) (lf 123156845821996)) (node (lf 1417261) (lf 53332555817045) (lf 139105000063196) (lf 16107823216)))) (node (node (node (node (lf 1409392645) (lf 138552827412566) (lf 1409392645) (lf 1409392645)) (lf 129754184654988) (lf 139103322218715) (lf 1157564759124410592)) (node (lf 14027071633) (lf 565315) (lf 468429893160960036) (lf 3277149)) (node (lf 155037179535378) (lf 13758931085) (lf 110016382146554406048989228) (lf 136349643374616)) (node (lf 12013854883) (lf 51682885648454) (lf 2056403) (lf 2080954))) (node (node (node (lf 13745036271621) (lf 17047535718) (lf 13745036271621) (lf 13745036271621)) (lf 132503030849709) (lf 8265136760400524181660) (lf 3326217)) (node (lf 14161240211) (lf 125908377247941) (lf 1108016365720617126) (lf 10469212167)) (node (lf 2213753419977885646860) (lf 62128917192781) (lf 139104127393965) (lf 131951865233436)) (node (lf 10847144904496058220550) (lf 136904298930391) (lf 136905708208312) (lf 16107724912))) (node (node (lf 9887797121270329483268) (lf 12416606357) (lf 8265145767599913156766) (lf 3277089)) (node (lf 14295408787) (lf 468414498119122952) (lf 66528037642313) (lf 14227767303)) (node (lf 10671579287) (lf 5839151123) (lf 8855513644349823500462) (lf 131952670539816)) (node (lf 1400875) (lf 8255168603) (lf 68727732019293) (lf 16912449608))) (node (node (lf 927837191354318982) (lf 102816283967642) (lf 9445746397716005191888) (lf 3211591)) (node (lf 1253401) (lf 1925315) (lf 1941613) (lf 2080903)) (node (lf 123705863954589) (lf 50583239688212) (lf 1153054011731837136) (lf 136350985551916)) (node (lf 26941055082509) (lf 51133398294557) (lf 9445881521099734106334) (lf 16913129596))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125358553464916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 59926403915789) (lf 68725987057741) (lf 1148555360443678942)) (node (lf 2214731785) (lf 1126002723126591642) (lf 6913040483) (lf 3195211)) (node (lf 88520954929301) (lf 6241787981) (lf 68726792478765) (lf 10201096216)) (node (lf 123705863905425) (lf 121510599237781) (lf 1153054011597390000) (lf 1523784))) (node (node (node (lf 2508919334607006007301) (lf 136354475212896) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1450033) (lf 123709890928845) (lf 3195139)) (node (lf 5570207763) (lf 1630403) (lf 1876164) (lf 3309933)) (node (lf 120409073901723) (lf 1695823) (lf 130307900350637) (lf 12483526684)) (node (lf 55528357404707) (lf 122610110881991) (lf 16712130791) (lf 1695939))) (node (node (node (lf 40133852274697) (lf 17047683192) (lf 40133852274697) (lf 40133852274697)) (lf 132503030800529) (lf 12913153249393756520526) (lf 3211535)) (node (lf 46731190509587) (lf 56630687899719) (lf 62129454243913) (lf 11543830572)) (node (lf 88521223397525) (lf 101553901283135817486237712) (lf 9298226494919463764140) (lf 12483625000)) (node (lf 1384489) (lf 136903762026649) (lf 17114833147) (lf 2080835))) (node (node (lf 112161729937549) (lf 1507476) (lf 53332555735073) (lf 3195179)) (node (lf 954848893111279762) (lf 745551) (lf 7449976939) (lf 15033491552)) (node (lf 2214830105) (lf 14698602707) (lf 62129722499121) (lf 11543273516)) (node (lf 102815948431523) (lf 16846135515) (lf 68727664771132) (lf 14362992726)))) (node (node (node (node (lf 1597587) (lf 138552693194836) (lf 1597587) (lf 1597587)) (lf 3984766962290204688396) (lf 51132995575837) (lf 141304358969585)) (node (lf 5436088337) (lf 68723570745373) (lf 6913024035) (lf 3342667)) (node (lf 119309428072601) (lf 7315497029) (lf 68727060930637) (lf 13892780056)) (node (lf 1335331) (lf 990910679573217428) (lf 811091) (lf 14362820694))) (node (node (node (lf 319495) (lf 131956697071716) (lf 319495) (lf 319495)) (lf 3288702993) (lf 123709890863261) (lf 3285391)) (node (lf 3025491222364862709779) (lf 55530505183301) (lf 495453140528414758) (lf 3309935)) (node (lf 981886983952621714) (lf 909391) (lf 132507057823917) (lf 10469629980)) (node (lf 55528357404677) (lf 9076798002144061571222) (lf 16577781975) (lf 14362894422))) (node (node (lf 79791760533807327459983364) (lf 417827) (lf 140202833862875) (lf 3326223)) (node (lf 46731190509573) (lf 1035941177349128326) (lf 57731273269289) (lf 1105987)) (node (lf 720662262378037388) (lf 132506252353681) (lf 1648379043718709326) (lf 11274936360)) (node (lf 468400752277372936) (lf 1117015867454570648) (lf 17114816747) (lf 14227767368))) (node (node (lf 1187975) (lf 319511) (lf 53332488618016) (lf 3178813)) (node (lf 5838675991) (lf 1695949) (lf 7449960491) (lf 16107044871)) (node (lf 6509830173) (lf 1744981) (lf 508967238012370992) (lf 13892943916)) (node (lf 129205167022243) (lf 16846119067) (lf 1153060609606910172) (lf 15302516836)))) (node (node (node (node (lf 1409359877) (lf 126458199326806) (lf 1409359877) (lf 1409359877)) (lf 129754184655018) (lf 105181121531399715726917660) (lf 141304224751841)) (node (lf 10805715081) (lf 401441) (lf 59930162274341) (lf 3178845)) (node (lf 7969822186296669536392) (lf 15906513101) (lf 59930162339885) (lf 125354526933016)) (node (lf 6644097059) (lf 1761367) (lf 2056439) (lf 16107651184))) (node (node (node (lf 1368199) (lf 131956831289446) (lf 1368199) (lf 1368199)) (lf 7583703057) (lf 139103053717661) (lf 3178761)) (node (lf 10403111059) (lf 55531042021381) (lf 135255904018598) (lf 3219847)) (node (lf 51129505521677) (lf 1958095) (lf 139104127590605) (lf 123155772080156)) (node (lf 2751782947) (lf 123709622509781) (lf 140754200477912) (lf 15302418532))) (node (node (lf 24740957888517) (lf 1466515) (lf 140202833862815) (lf 3277079)) (node (lf 10268876947) (lf 44535120437257) (lf 66527500738633) (lf 1695751)) (node (lf 990879889489035404) (lf 6107603027) (lf 140203907735783) (lf 123156577386536)) (node (lf 96768366002312) (lf 6241869907) (lf 16846119099) (lf 15435874376))) (node (node (lf 1433759) (lf 16711622809) (lf 141302345490593) (lf 3227973)) (node (lf 118208171548823) (lf 1794255) (lf 15906726059) (lf 16912449543)) (node (lf 6509830161) (lf 50583239802900) (lf 132507192107185) (lf 125355869110316)) (node (lf 26941055131685) (lf 68725987057755) (lf 140754468831452) (lf 16643981391)))) (node (node (node (node (lf 2483134469) (lf 17047404630) (lf 2483134469) (lf 2483134469)) (lf 11879702695) (lf 123709890977949) (lf 1157564758855909600)) (node (lf 14027202705) (lf 581699) (lf 486445941139210276) (lf 3211615)) (node (lf 102815008792731) (lf 15906611405) (lf 132507057873125) (lf 138548666662936)) (node (lf 12013887651) (lf 51682885648406) (lf 2056371) (lf 589891))) (node (node (node (lf 22541666164741) (lf 136355548954736) (lf 22541666164741) (lf 22541666164741)) (lf 132503030849705) (lf 9298167940976811278492) (lf 3178765)) (node (lf 7748434236364146507923) (lf 116561924366530) (lf 66527500755045) (lf 10470088732)) (node (lf 3394345040695296950284) (lf 62128917192777) (lf 9298240007368016167116) (lf 136349911810076)) (node (lf 127004935774371) (lf 123709622509721) (lf 140754200232120) (lf 16643981379))) (node (node (lf 95118293082253) (lf 1507506) (lf 9371954918371161129118) (lf 3178789)) (node (lf 10537345173) (lf 468418346611163144) (lf 66528037642281) (lf 14228185172)) (node (lf 14966579355) (lf 6107586579) (lf 9372026984762365821102) (lf 136350717116456)) (node (lf 163830185680930) (lf 6376087579) (lf 68727732019261) (lf 2080840))) (node (node (lf 1187857) (lf 137451504287914) (lf 8302034753247350751392) (lf 3227975)) (node (lf 17593863946260) (lf 1925339) (lf 62129722712165) (lf 85772107743256)) (node (lf 123705863954585) (lf 119311307530437) (lf 1153054011731837104) (lf 138550008840236)) (node (lf 59926672416805) (lf 68725718605853) (lf 1153061709118619886) (lf 2080847))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20da425c59b04bd 0x20ba426c4d1097e 0x2136426882d098a 0x213e19e840908dd) (w 0x97a428c0ef0741 0xac41ba485384e6 0x21563c387930f1a 0x215e0c2817d00f9)) (q (w 0x8e432286b50cd5 0x18d4319485980da 0x13f42514633800e 0x18a4359868890b7) (w 0x17ca42ec00705da 0x304132485f883a 0x218e29584a290c3 0x1282432c4bf0faa))) (q (q (w 0x21943eb48678632 0x1d32432c6030aae 0x21a63ea84c304ea 0x21a2435c5b90946) (w 0x16942dc886b0a56 0x155c3eb88650fb6 0x18ac31448658c06 0x1adc3234629800e)) (q (w 0x18ae003806d0c4e 0x121c434c1ab0935 0x21b613a85b890d7 0x3bc437c8610201) (w 0x75c139803b0e16 0x121c25781b503aa 0x1dac3e8886b0e9a 0x14ac3ea85770a66)))) (q (q (q (w 0x16b42a585f109fa 0x1f5c43286010b36 0x98a432c6030aae 0xd3c241487181c6) (w 0x21d61e385ba90e7 0x21de20d84270601 0x128a43cc5a50b71 0x9dc43c487b8a5e)) (q (w 0x21fe2d2860090fb 0x193a440c40b08d5 0x99a31ac06d0c6a 0x220e071864f84e6) (w 0x17aa442c05f0439 0x9c2443c4fd07e6 0x1b2444c4af0b22 0x18dc445c6250c8a))) (q (q (w 0x3fc00b888d80a2 0x9cc38580ef0206 0x1b4c0b1809703b6 0x91c03f81c70f96) (w 0x1b4c028886e911f 0x21dc439486f838e 0x40c3e781750fa6 0x1f343d08017019a)) (q (w 0x121443b83cc9123 0x5d43e98873069e 0x18dc437889101fe 0x3bc03686450c4a) (w 0x1e843e586d301fa 0xf3603f87d10f9a 0x91c029827303b5 0x21bc1e6870a90df))))) (q (q (q (q (w 0x9921e6c7d1111e 0x47c140486f81ca 0x3fc0b3872d0f0e 0x212a439c0ef10c2) (w 0x1f4439870b04e6 0x166c36a87cd079a 0x15dc25143cd8fa2 0x1cb444087d290e7)) (q (w 0x58c0c0818710ef 0x5ec0bf8876911f 0x1f340b1888f00fa 0xf14240417b8daa) (w 0x102c20887d30f9e 0x21de14685e707e6 0x1cb4447c0df04c9 0xe6c385817b10ee))) (q (q (w 0x12cc444858901de 0xf343a681b9095e 0x18042cd85ad0fa2 0x1f5c2aa85590a96) (w 0x1f7443f86030aae 0x9dc2dc417b90ca 0x133443e87da879b 0x180c2ab817b0fae)) (q (w 0x2194139874c90cb 0x21f618d82be90ef 0x128a43fc4110bcd 0x1e8407184a710fa) (w 0x7142bb81d490fb 0x21f413182550946 0x1f5c25f87d50daa 0x180c2ac855702f6)))) (q (q (q (w 0x5ee43b88650e9a 0x1f6c0e2c5a510d9 0x5ee432874d02f6 0x12ba432c3610755) (w 0x95400948778372 0x10dc2fa487d84ae 0x224e0b382989123 0x2de0ae80b701f1)) (q (w 0x168a44ac0e304c9 0x5bc23548978b9a 0x16a42de4899880a 0x22762d082629137) (w 0x227e12b80dd04c1 0xec2450c4f30969 0xf1c2de48a386c2 0x17c2453c277114b))) (q (q (w 0x10dc2f948a98b8e 0x22b6215838e9157 0x16da457c5270945 0x1adc34348b18b4e) (w 0x22ce03682ed0c8e 0x95412f48b58a9a 0x22e60af812c916f 0x16fa45dc25504c9)) (q (w 0x9cc3af48bd84ea 0x1b2c00948bf84ee 0x1f8c03e47858f0a 0x1eac00948c18dbe) (w 0x230e129825e8f57 0x167c2fa48c584e6 0x114622883f0918f 0x17c2333c6b70ccd)))))) (q (q (q (q (q (w 0x35c13048c98a72 0x10141be48cb84ae 0x233e2d683ae919b 0xd541bc48d188a6) (w 0x23561b1838e91a7 0x214a46bc5330be1 0x21f63d086d510fa 0x85410b832300c9)) (q (w 0x121c25f849c80cb 0x236e2cb828091b3 0x1a02438c27310e1 0x155c2ff46818d5a) (w 0x237e2e385ee91bb 0x238618d83190bdd 0x17ba0edc24303b5 0x14e425148e387e6))) (q (q (w 0x239e0f3821691cb 0x1724474c5cb0601 0x23b6072826291d7 0x1f2477c0e10225) (w 0x564140423b8476 0x17342e9884891e3 0x10dc1b0838e91e7 0xa0247bc0e111eb)) (q (w 0x79c14248f991e6 0x114c2d6860091f7 0x1dd247fc60d11fb 0x17ca480c8290516) (w 0x1a1c17649038c12 0x24162c685e68d0f 0x241e40586191009 0x242616e808b05b5)))) (q (q (q (w 0x117a485c355073d 0x1262486c15f07d6 0x23a2487c4e709d6 0x17dc2f985210a62) (w 0x2446111827e91d3 0x244e14083eb0c0d 0x245611b83430ae1 0xbb248bc4870935)) (q (w 0x1cb2312c6250d0a 0x147c250468589ba 0x8fe11f807c9233 0x15f248dc5530969) (w 0xe4a48ec5550a42 0xfa4096491f86c6 0x108448f49218166 0x17c418c88ea923f))) (q (q (w 0x133c0e648e991d2 0x6e40e548eb8372 0x16242f249238986 0xbc13849258936) (w 0xcfc16f4927805a 0xb1425e492989c2 0x24ae2b782db0a96 0x24b62f485890935)) (q (w 0x1a2a497c0630439 0x1a74317c2ed0c5e 0x24c629b84a28d17 0x55a499c06302ad) (w 0x4bc0a849358182 0x24e61e485ba926f 0xdf249dc04b0209 0x5a449d493d8556))))) (q (q (q (q (w 0x2506158837c927f 0xde24a1c2b111a5 0x25024a2c49d0b1e 0xf042de4947880a) (w 0x252e0ba80fe9293 0x127a4a6c1b50395 0x3fa4a7c2b109a6 0x121c24c495188ca)) (q (w 0x255602581d092a7 0x1a241764957846a 0x171c2e6879c8d13 0x256e19f846e92b3) (w 0x20aa4aec33f05c1 0x32c49f495f8c2e 0x258e447874292c3 0xa624b2c35506ed))) (q (q (w 0x1ad4322496782de 0xa624b4c06d0d22 0x9e443a496b8452 0x25be118896692db) (w 0xa62323c64700d9 0xb1c25849718462 0xaac27e84a892e7 0x254e158895292eb)) (q (w 0xdda4bbc0eb0c55 0x100c1bb49798b16 0x1234247885c92f7 0x25fe158837892fb) (w 0x260613185a10721 0xe444c1c5a104c9 0x261e1a082de930b 0x17d24c4c42107e1)))) (q (q (q (w 0x94c132498b89fa 0x1a3e34782ec931b 0x16f24c7c40b0bcd 0x9d413349918b4e) (w 0x165c29885ee9327 0x265e2d585a2932b 0x26662d585570969 0x19da31dc6b30c75)) (q (w 0x188c00346778d66 0x11141ce46238d6a 0x79c0d0499b86b6 0x267e0f38214933b) (w 0x1f24d0c4f903e1 0x155c25b49a38d96 0xcfc2b849a58b56 0x26a61aa83a0934f))) (q (q (w 0x179c4d5c58b06e9 0xcdc1988584935b 0x18142cb8602935f 0x28602980a08c07) (w 0x18163a684cd0fad 0x181427184cb0eb5 0x163c1b8849c8c0b 0x26ce1aa83749363)) (q (w 0x160a220c1310881 0xfa414049b58a6a 0x167c13e49b787ce 0x9bc1d0427d8506) (w 0x192e356864a8507 0xeca330c6b70cc1 0x15ba1d6c3ad0b32 0x156c2ff43b38a96))))))) (q (q (q (q (q (q (w 0x26ee29784a49373 0x191632286b50cb5 0xed232dc4d70e99 0x16b430346b58b36) (w 0x1b24dfc5d3137b 0x26c41ba46458c8a 0x17fc2cd827e9383 0x270e2ea84f309ee)) (q (w 0x17544e2c1eb04fd 0x268e3c589a2938f 0x86618f83210431 0x27261f383e30c01) (w 0x9fa4e5c1e90341 0x79c13f49cd8baa 0x91411e807c939f 0x274620185e2847b))) (q (q (w 0x20ba4e9c4430c0d 0x1a4eac4d909be 0x3bc3c746278c4e 0x192e325806c93af) (w 0x27661aa80ef073d 0x179a4edc4530901 0x121c25749dd92f2 0x2de01a80b693bf)) (q (w 0x2482486c3351219 0x88c4d04921829a 0xb3e15382ce9343 0x1172166c2a70599) (w 0xcdc2af445d866a 0xb0e15282c28abf 0xdb2160c2a50581 0xcd422f436d8552)))) (q (q (q (w 0x70601b81c088bf 0x70a2aec3370ab9 0xd407d41c3806e 0x3e601a80f881f7) (w 0x1521a8c33106a1 0xa9415f40558066 0x3ce01680f2857f 0xd121a4c3290691)) (q (w 0xc416443458652 0xb2e01882ca8593 0x13a026c02b0099 0xac028404f8056) (w 0xae614e82b880a3 0x112215dc29d0575 0xcb42234449865a 0x112e196844a888f))) (q (q (w 0xd1a2a8c32f0aa1 0xcbc2a743478652 0x6f601781bc8a9f 0x247248bc4bf122d) (w 0xd8c4c4491d8c16 0x2236015888c9313 0x244a435c4c310d5 0xa9447449138bae)) (q (w 0x25be144896e91d3 0x25da4bec2a312f9 0x13844ab4977805a 0x18b6316800692af) (w 0x1b2003c631000d 0x193403646318c92 0xbb634682ec80db 0x19d2320c6b70c81))))) (q (q (q (q (w 0x1adc34c46498d6e 0x189e35b86268c9b 0x19fa33ac6b70d0d 0x1acc329467f8d66) (w 0x199635986648ca7 0x19e2316c6ad0c59 0x1a8c00346798d46 0x1b6351806c800f)) (q (w 0x18f2176c6a305d9 0x19c4321463d8ce2 0x19b6338866c8c87 0x4a152c2a50025) (w 0xaa400942f185e2 0xbf617e80128553 0x4a14dc29b0025 0xbec00942a7854e))) (q (q (w 0x19c63d2801285f7 0x4a343c7a70025 0x1da4009468d8f42 0x1a8e3a580128d33) (w 0x4a356c7c90025 0x1cac00946b38f6e 0x1cae3dc80128d6f 0x4a3a5c7af0025)) (q (w 0x1c2400947698f82 0x1e863e280128e13 0x4a3d2c7b30025 0x3c18040138f7a) (w 0x460088300801f 0xb22180c6d10601 0xa7c16542c9853e 0xb2619582c88597)))) (q (q (q (w 0x1a1a165c32b0595 0xccc16746878db6 0xb3619982cc859f 0xa9a14dc6cf0535) (w 0x1b6433842a78072 0xc0636d83008ce3 0x1a32368c5cb1311 0x1b1c34c468d8daa)) (q (w 0x1a8e36186a28d33 0x1aca356c6fd0d59 0x1afc35b46b38dd6 0x1afe376872a8d6f) (w 0x1eaa395c6e30e95 0x1bd43b446df8dbe 0x1c2635d87088e97 0x1e923b4c6f90f41))) (q (q (w 0x1bc400947a18dce 0x79c343807c8027 0x4435947a583ca 0xe4a3d3c52f0a46) (w 0x168412c87ab854a 0x1ece00786de8f5f 0x1ede3f181e703d6 0xa12094c12905f5)) (q (w 0x175c17d812904b6 0x1ef62d083928f73 0x175c3dc82590509 0x170c34447b987d2) (w 0x17ac2f283ff0826 0x1d64284875c8f83 0x1f262cd88da8f8b 0x114246dc4890b29)))))) (q (q (q (q (q (w 0xd8c2eb81270836 0x175c094828088a3 0x96c12c82fa9313 0xebc2d782ce93c3) (w 0x175c1f849e3875a 0x79c4e6801093cb 0x27a631a86a493cf 0x27ae1a786130b0d)) (q (w 0xe3a4f6c5011165 0x5bc0a049ef8b3a 0x156c25a49f18816 0x6ac0e849f38b56) (w 0x27de30a85b693eb 0x129c251831b057d 0x27ee118857093f3 0x7324fec2291125))) (q (q (w 0x15c24ffc1b70346 0x3c3a54a01845a 0x110c3004a038022 0x17ca503c9d9140b) (w 0x110c2354a0992b2 0x1ece00887b29417 0x1ada494c04b1251 0x1e12506c011001e)) (q (w 0x14f4507c011001e 0x17cc2fb85c90b96 0x284e304879c9423 0x2856008800f0e11) (w 0x1e1450bc25704bd 0x9542d14a19916e 0x3c00886989437 0x287e30a85b8943b)))) (q (q (q (w 0x412510c33d1165 0x3641304a23819a 0x9543b44a2584ae 0x28a645b8768944f) (w 0x2842515c50d129d 0x3643a54a118f16 0x28be0608266945b 0x992511c03f1445)) (q (w 0x28ce2f98a318b3e 0x287251ac00f0d65 0x28de3b7877b0a62 0x2be1ac80eb015d) (w 0x74251cc3670b45 0x41251dc04b09c2 0x17ca0b9c04502e6 0x14842988a030b96))) (q (q (w 0x16e251ec7f90bee 0x121c2584a3f8b52 0x1a3a520c1b90986 0x269a521c3f50802) (w 0x157a522c22d0a1a 0x157e25a84bb044a 0x32c523c40506ed 0x5d40b387369493)) (q (w 0xd1c31286909497 0xb40158100949b 0x3c0088012949f 0x172429285f494a3) (w 0xd5c1fa837694a7 0x13fc244849a94ab 0x296627089a694af 0x8d452dc1750531))))) (q (q (q (q (w 0x4400786a294bb 0x2986285868894bf 0x9924bac9750ad1 0x22ec3518a6384ae) (w 0x297e3a88a5e94cb 0x299e1ab83d506ed 0xde2534c5390be9 0x105a535c2a1053a)) (q (w 0xd544698377061a 0x192c34b86a1088e 0xde220bca671116 0x662223c377061a) (w 0xc3c1be4697836e 0xca4196846c94cf 0x29be15485a294db 0x1542538c539105d))) (q (q (w 0xcbc2b74a738d5e 0x182c4124a758652 0x18644154a778c1a 0x41253cca771086) (w 0x9ec1334a7b82e2 0x1ab253fc5b114fb 0x40a540c8bb14c6 0x1c22541c02d0056)) (q (w 0x640e74a8581b2 0x5b42374a878396 0x2a2629c84a882db 0x1c3c2e485cb1429) (w 0x1160228a7a942b 0x126a53dc0d90f09 0x14ac3bb4a8b834a 0x14cc5384a8d8ef6)))) (q (q (q (w 0x14c40088a3494e3 0x294251ac82f0fde 0x14ac29b8a518fea 0x14cc29e8a50951f) (w 0x28d65478a349523 0x1eca549c52b0bdd 0x9ec12f47b38fc6 0x440078768952b)) (q (w 0x1aa42a84a978ffa 0x99412b8a269533 0x7440c881ce944f 0x2a7632f81b29537) (w 0x68e0d181b70395 0x1d1254fc16712e1 0x1ba44594aa18462 0x22ca551c7ed0f6a))) (q (q (w 0x2a963b686c50ece 0x293e5278a6b1165 0x13f42f0893d0951 0x2a2e2458a8a927b) (w 0x2a9e194832f0ad1 0x2aa6150829d06e9 0x2aae194832d08d1 0x178a556c08f0ae1)) (q (w 0x1e82557c40d0a1e 0x1052558c73701b2 0x12c16e468b8d16 0x208430988349567) (w 0x5c414c4ab5905e 0x22ca55cc233156f 0x22ca55dc6e50f62 0x22ca55ec6ef0f76)))))))) (q (q (q (q (q (q (q (w 0x24f255fc6fb0f8e 0xd5c1ba4ac18182 0x2b1604681049587 0x4a563ca630f41) (w 0x99412b8ac984aa 0x95c12a86ac9597 0x147417686a6959b 0x2b3e0dc81ce8a3b)) (q (w 0x2b4615b81ad1289 0x2b4e12b82550f09 0x2b562d8827b1431 0x170c2e2840d1165) (w 0x2ae655c85e50bd6 0x165256bc22914b5 0x2b6e1ac8ad984a2 0x24f40608ad304c9))) (q (q (w 0x73a49ec5090f26 0x1ca44594add84de 0x122c3144adf8d7a 0x128c5514ae18d12) (w 0x15542e785fc95c7 0x2a763118a9c95cb 0x1262573c58f0961 0xb6c3e54ae98912)) (q (w 0x732575c3290656 0x36436f4aed8366 0x2bc6158878695df 0x129a579c48910d1) (w 0x100c2f34af58556 0x2aee3f48aba95ef 0x1f5257cc85b0bc9 0x168a57dc4d909c6)))) (q (q (q (w 0x274257ec36b04ae 0xcf445a4aff8a12 0x22d62b8856b0686 0x224a580c4eb0b29) (w 0x3641324b03846a 0x18441de89da960b 0x2c261fd85e6960f 0x2c2e24c858f06e9)) (q (w 0x16da586c2b109b6 0x702587c5a9077a 0x169c25d84b5044a 0x21a628a8868844b) (w 0x1262588c54b0959 0x2bfc1588b138b12 0x114c4324aff8a12 0x2c5e071898c962b))) (q (q (w 0x26d6122834d1369 0x18e258cc1ab1245 0x189a31cc2b90c92 0x248a324c24f04a2) (w 0x217258dc1ab045a 0x2bca58ec35b06ba 0x3240824af38a0a 0xb041c64b1f807e)) (q (w 0x2c8e0ad80f89643 0x2c9602e86410c8d 0x91c11f4b27828a 0x2ca60cd81f0847f) (w 0x2cae12d81210501 0x1da4596c259139d 0x8845944b2f9656 0x189c33e82c89653))))) (q (q (q (q (w 0x2cce13a88c29663 0x2cd62d483b910c9 0x1e1a59bc01d00b9 0x25645494b3989ba) (w 0x95c12a82a49677 0x128a59ec2631302 0x14dc50748a19142 0x17f259fc78b0a4a)) (q (w 0x23841604b119622 0xe3c18c82c091c3 0x2d0e30485ba9683 0x2cfa4aac4db12a9) (w 0x2d162f985f1083a 0x2cfc507842d0bed 0x1e2c5a285cb0b92 0x24e613b8938967f))) (q (q (w 0x12825a2c6090bfd 0x3fa474c52b11d2 0xd842d14b4782d2 0x2d2e0ba893a9693) (w 0xcfc5a6c16f08dd 0x16ea5a8c405169f 0x10b45074b538786 0x17c42fb85cb0b92)) (q (w 0x283a5aac6170f16 0x172c2e4838d0636 0x2c625abc78b0b3a 0x13044a94b198452) (w 0x2d66436874692a7 0x1e1c4a98b3f0f25 0x2cfe30b8b5509fa 0x28ca5adc36f13f1)))) (q (q (q (w 0x30406587270862 0x1c143c7835506f2 0x2c3c2d385b70792 0x2d6c3c982b10c2e) (w 0x28ce59f87950f0e 0xf0c2148b570be5 0x185c5aa8a330f1a 0x2cfe2e485f09467)) (q (w 0x17c25aac34308dd 0x28443b24b5792b2 0x28cc52c87909423 0x1e1c5ab84fd046a) (w 0x21d613b88749467 0x17ca5aec9a70f0d 0x2d862e58b5f8842 0x15ba5b1c50d0ad5))) (q (q (w 0x11b25b2c33f09c2 0x12b25b3c5fd0886 0x28cc5ac4b69858e 0x2d662d2879c9467) (w 0xd541ce4a339466 0x1e5a5b6c2c716d7 0x1e725b7ca3310c6 0x6ac491879511ba)) (q (w 0x283c3b285cb0452 0x2d5c29085310a66 0x1e4c51987970f16 0x9d43a38b5916de) (w 0x288246ecb590b72 0x10841c74a218686 0x2d662c784ac9467 0xe325b7c0e90759)))))) (q (q (q (q (q (w 0x13fc5304b7186c2 0x237650988dc94c3 0x16a509c4a30f25 0x3e25b9c88b0c7e) (w 0xec41d581610162 0x2dde19f846c96eb 0x129c2518537057d 0x16ac2ab84bc96f3)) (q (w 0x2606071898096f7 0x284e27e85091425 0x2df602581750205 0xb7a5bfc5890bc5) (w 0x2202263c4c7058e 0x170c2f2488182d2 0x2e0e4f688b31703 0x1262280c5011701))) (q (q (w 0xb1c1d04b8196fe 0x2c462218b10970b 0xa625c3c4451165 0x22ca5c4c23302ee) (w 0x28625c5c29902ee 0x179a5c6c70504ee 0x2e461fb8b8f8b8a 0x24e25c9c4e710b9)) (q (w 0x21b249cc5a50c22 0x16e25cac5a50c1e 0x2e2a5cbc5a50c1e 0xc144594b99971e) (w 0x114c1de83ac9737 0x191c3248270973b 0x6b40d2823312ee 0x40a5cfc1cd039e)))) (q (q (q (w 0x8d44d34add95ba 0x31406686269743 0x9bc32381011747 0x2b740e78a9b02e2) (w 0x1b243c18789174b 0x12ea5d3cb8d0096 0x3040824ba98b4e 0x1e445098ba09757)) (q (w 0x1e6c2db86111427 0x2e863ce85a511ba 0x1e345d083c31425 0x284e46e879b174e) (w 0x2c3a456c0e51159 0xb1c4d44b0f8c36 0x2e943c64ba181de 0x12c36487830f12))) (q (q (w 0x3bc5be4ba5971a 0xf0c3c7879116fb 0x183c2db8ba50772 0x284c3cb879d0b4a) (w 0x26643ce4a13971a 0x1e725d2c6cb059a 0x169c1dc85b70c1e 0x1e5c2678795174a)) (q (w 0x1e4c4fc8a1309c2 0x2172509ca1309b6 0x144c5d2c503034a 0x33406283571362) (w 0x1e244a08855161a 0x136c5c686c90f06 0x1e6c3c684030f26 0x21ec587879111ba))))) (q (q (q (q (w 0x1e7430785b70772 0x1d9411a87970b52 0x40a42aca130452 0x2e34077804b052e) (w 0x215650988550f1e 0x5d446ec40308d5 0x215642a87869427 0x2c3e1d0859304e1)) (q (w 0x3e25c6c0ef058e 0x6dc3154ba782c2 0x2ebe34f8448975b 0x8dc4f6c50f13d9) (w 0x2ece20388b29763 0x21543a382751431 0x275e4eb810290ab 0x8e25dac2d70931))) (q (q (w 0x17144f688b30a32 0x19ac2f385eb0b86 0x141c2f249ed9116 0x1a3c11c8bb78b86) (w 0x27b41fb84071706 0x19ae31a888b0cd6 0x226e1dc82751135 0x15fa4f6c5a710d9)) (q (w 0x21c2364bb98486 0x16ac2ff4bbb8116 0x101c5c54bbd8aae 0x14645cc4bbf87ee) (w 0x2efc2f385eb0b86 0x184c2fe4b99976e 0x2c4c2f24bbf88a6 0x2f0621c8a0e9627)))) (q (q (q (w 0x2f0e044808b0ae1 0x1e5c145887b0ec9 0x1e1c26b84dd0f26 0x19a5e2c8550f32) (w 0x2f1e0a8814f0642 0x1e644318b390f2d 0x2ce65e2879b10aa 0x2f025e2c243125d)) (q (w 0x1e1a5e0c78b084a 0x1e6459c879309ae 0x14c42fa4b3990aa 0x18c25e5c4391793) (w 0x2e3a5e6c46f0122 0x12245704b8f87fe 0x2f3e2c8849a95c3 0x2f461bc858f0931))) (q (q (w 0x2f4e2e185030bc9 0xfc25eac9790bc5 0x3e21b5c36b0166 0x16b41da83ab077e) (w 0xaa4153872b08a6 0x3e6180800f0022 0x28e62e885ad1471 0x2f5e2e685d7152d)) (q (w 0x1fe429885211405 0x149429b8a0297b3 0x22842af4bdb8ff2 0x1cc4506455f8b4e) (w 0x283612982809143 0x2660ea809903b1 0x2f7622785d10c01 0x1596510856509e1))))))) (q (q (q (q (q (q (w 0x7c25efc6090b71 0x3741524be189ee 0x1a3a5f1c38f071a 0x8c43b8466d8cda) (w 0x1dfc304878097cb 0x2104304884297cf 0x2fae348834697d3 0x28325f6c08b1119)) (q (w 0x36439c4bef8b9a 0x6c5f64bf18d66 0x2fce17f843c97db 0xe825fac8b70e55) (w 0x102c2374ae795ce 0x2d041c84bf782d2 0x2d362058b4c9683 0x2fda5fcc3a70bf9))) (q (q (w 0xdb42d14bf7867e 0x2fce17a8bf297f7 0x217202ac05503b1 0x25ca5fec2af0566) (w 0x5524b9c4c1090e 0x5dc2374bff8242 0x26402a4c018682 0x2660df84b680ab)) (q (w 0x17c2166c0390599 0x2d641d04c038a4a 0x23c046856c96b3 0x96c0068988980b) (w 0x121c260849a9313 0x20341b0881a980f 0x302e45b86ac9813 0x1ab22b2c5670ac9)))) (q (q (q (w 0x30364008011001e 0x303e31a86a50891 0x304620d84270021 0x1f7c609c1b91719) (w 0x9dc3b18721182b 0x162c2f24c1784ea 0x305660a87629833 0x169c41e8c171095)) (q (w 0x305e2d285a9103e 0x17c25a3c0ef168d 0x147c2514c1b8a52 0x307e0f58284983b) (w 0x235a610c0d70d59 0x4843564c238c2a 0x21543cc4c2582a2 0xb3e01c82ce8f33))) (q (q (w 0x2f5a569c25315a5 0x1fe45014bd78baa 0x283e3c58a0e9407 0x2a3250ec76f1439) (w 0x14945474a7194e2 0x2a3e2948a90951b 0x2bba542c0df1509 0x14ac2504a9181ca)) (q (w 0x28de5478a3695df 0x2efa582c2571609 0xa344f84bbf8b5a 0x1ebe12d87ae93e3) (w 0x2c22057c251015d 0x14d45e24b098b8a 0x279e12c89e6978b 0x2b7a3d3c5350f4d))))) (q (q (q (q (w 0x1fcc55e4adf8e5e 0x2afe3ff8abe957b 0x18c258ec2a11639 0xbc5d64c27865a) (w 0x2e1e1968b86975b 0x2ff2510c3291441 0x13845224bfd853a 0x2f365368bcc948b)) (q (w 0x22d2315c32f0c55 0xcb420b48b594ea 0x19ae149866a882f 0x2e0a2b2c3290ac9) (w 0xbd42a44b83846e 0xcdc25c45418a82 0x174450745498666 0x2622614c5d30b9e))) (q (q (w 0x31405749898012 0x3162698afe815f 0x2bfe4ac84210bdd 0x13ea615cc170b6d) (w 0x154e0f585230aa6 0x30b629a8523152d 0x2e7e0dc804b173d 0x26724fac4db13e9)) (q (w 0x174c3cc499d84b2 0x2632618c601185f 0x28945144c338182 0x28a64fc8832944b) (w 0x2a5a322c64502f1 0x12d261ac52d0a3e 0x12c0814c378b56 0x30ee20385ea9873)))) (q (q (q (w 0x130c4344c3d8a26 0x30fe129886e90d3 0x17c2620c25504c1 0x13dc4e64c438a42) (w 0x311e0928280988b 0x1b43574c498bae 0x313656982649897 0x992627c5550c05)) (q (w 0x100c1be4c518f7a 0x31561588bd098a7 0xb3c1da4c5789ae 0x15fa62cc59d0b2e) (w 0xdda18bc585062e 0x10c45044c5b86a6 0x271612989c49413 0x4942eb89e111f5))) (q (q (w 0x2786129826091f7 0x5440aa809500cd 0x5560248986812b 0x211c4138613107d) (w 0x1df43088780930f 0x231e463826498bb 0x317e2f8831f0be5 0xb32630c6090b8e)) (q (w 0x142424f4c638782 0x20bc26d87d898cb 0x135427087d498cf 0x14ec0084c6798ce) (w 0x14f4294801098d3 0x31b60778c3898d7 0x86c634c52718d1 0x31c62e688aa98df)))))) (q (q (q (q (q (w 0x2c4cf82410475 0x9060df899c8477 0x2c47d806313cd 0x267e12c886e933b) (w 0x267410d8c6b1091 0x31ce00588fb03ce 0x9640f385d304fd 0x267410d4c7398e6)) (q (w 0x188c31b4c7583ce 0x31e602581ce98ef 0x37c38b8c670faa 0x89c3d381b5131a) (w 0x3410a821b0342 0x79c4ce8c6f04b2 0x1f7a3d3c00b11f6 0x92a63dc72118f2))) (q (q (w 0x92e10a81a1043e 0x1f6263ec0df04cd 0x31fe38d8c6718f2 0x279e00588fb13cd) (w 0x8540d0821f0385 0x71c0f3899d04b2 0x47c11d8762843f 0x2674596827d0ba6)) (q (w 0x2a5210fc21f03ce 0x20fa11dc15701be 0x8ea640c75d13aa 0xc7c29a824b0136) (w 0x267412c82150436 0x87c12089e703ce 0x2cb42e98c7a8477 0x6840da822709aa)))) (q (q (q (w 0x85412c825f04ee 0x267411d87a703ce 0x2c47d8c6f18fe 0x14d40d081b5044e) (w 0x267410a89e718ea 0x96412f827703ce 0x25ec3ab47a78476 0x265c1a9836d160e)) (q (w 0x1d4c12c800d0ba6 0x92c04d87630182 0x86c4c6831f0a6a 0x90411d87a7042a) (w 0x267c63989e7043e 0x2c47d81e7133a 0x9d445b409b84b2 0x87e20185ea842b))) (q (q (w 0x2c03e811f178d 0xcfc2b4423b8136 0x1e9e1e18c2a8497 0x23ee21c84250021) (w 0xbbc146886f1141 0x17943f182f705f2 0xccc4cc499d93a2 0x267e3f887f51002)) (q (w 0x9c24e8c5a70969 0x1a1a4f3c25101d6 0x1f32583c26501ba 0x1fbc27e8bc792a6) (w 0x2c1a637c52f0fc6 0x79c6378b0784a6 0x267e4cf87f50f16 0x1faa637c40b0bd5))))) (q (q (q (q (w 0x180c63ac6131732 0x1b5c1938335066e 0x31ee400828b0f46 0x17143098bb30fd5) (w 0x17ac2f28bb71002 0x31ec113822f0b0a 0x1b5c1938331066e 0x267c3b7828b0f46)) (q (w 0x267e27e87f50ffa 0x1fac01d81750209 0x17cc2bd861903ae 0xa0406080791242) (w 0x97c13282730e1e 0x9244d74bb38b9a 0x1c448b87f90c2a 0x6ac2a487f100f6))) (q (q (w 0x67c27e8bb30ea2 0x28d40f981f11652 0xbe44cf8a8f146e 0x67e3fa82f700f6) (w 0x17340f9c25304fd 0x27e24cfc19f0f16 0x180c4004bb381c6 0x191a63dc335066e)) (q (w 0x2e6463fc675045e 0x171430987eb080e 0x17ac2f28bb71002 0x13f43d186d7064e) (w 0x181a641c28b18f6 0x320c3b74c859852 0x267e3fa899f0ffa 0x320e12f8253141d)))) (q (q (q (w 0x2002643cc7f1715 0x28c1384c898c16 0x6fc5e387f09917 0x1f8c13e81210d0e) (w 0x94c3f784fd10de 0x90c3c5807100ca 0x1fd44cf819f0a5e 0x6843434bc78ea2)) (q (w 0x283c569827d0242 0x1c417c82ef00ca 0x267c1218bc705ee 0x1960cf87510fea) (w 0x1f9c0d0c2c71481 0xcd44a987e3166a 0x1a1e27e87cd0666 0xcdc34389d10fe1))) (q (q (w 0x1612199c0650666 0xcc419b860f0492 0x14bc400807b00e2 0x71c3fa83330fde) (w 0xc9c63a433380ca 0xa2c11487a30dae 0x1ff412489af1002 0x1c42978a8d0ede)) (q (w 0x71c3fa82f700f6 0x25342a4407b80ca 0x6ac11489170fe2 0x1fbc26c84fd0ede) (w 0x120c0a3898c8493 0x30a44508613050a 0xa341f987eb141e 0xbbc2f285e3133a))))))))) (q (q (q (q (q (q (q (q (w 0xbdc17c8331066a 0x170413f8a0e850b 0xbdc17c82ef050a 0x166c2cf8606850b) (w 0x200419a8337050a 0xbdc1248a8f185a 0x1ec0cf84fd0fea 0x19619987f900ca)) (q (w 0x26b203dc2b1093d 0x926201819f8562 0x223a142c1770c69 0x2484132433384a6) (w 0x152612980790502 0xcc40328c890af9 0x992343c7f5066e 0xcdc642499d8166))) (q (q (w 0x1f324cfc33505de 0x133424384b1058e 0x1fc43f387ef0372 0x1d442d585ad10f6) (w 0x18744cf87f90486 0xcdc2c0857d0d0e 0x18763fa80650662 0x1b5c193828b1731)) (q (w 0x1dbc3f582270f46 0x1943fa85810c3a 0x1a1c3fe83370662 0x187430988008c3b) (w 0xcc403287f50afa 0x94c54a461d866e 0x5d414582988d0f 0xcc419b857c8f9b)))) (q (q (q (w 0x2002032c0650fea 0x1fd430e80650c1e 0xcc61ea85e680cb 0x6620cdc19b0381) (w 0x230c3cc41998916 0x31ec2d9884a8c3b 0x212e12988ec8feb 0x1fd4476c99f1001)) (q (w 0x26be31d804e8feb 0x23e24e8c5cd0be9 0x9ec06f80d7025a 0x71c03c826504be) (w 0xbbc507824d0fea 0x4b254ac2f905ee 0x1c3c13280df01ae 0x6e447c827101de))) (q (q (w 0x16b450787f10fce 0x2a544cf859b0b56 0xbdc03c82f905de 0xfcc4c547f19002) (w 0x1e403887a4933f 0x17143454a958db6 0x179452d8ab90616 0x2edc10785710bd6)) (q (w 0x2a543b785110516 0xbdc03c812d0262 0x137c3d186d7064e 0x7743fa87f90fe2) (w 0x2c0a185c065046a 0x2cac18547f5851a 0xbe417787f51142 0x9fc03287f105ee))))) (q (q (q (q (w 0x2cc4c6430b84a6 0x200254ac12d0fe3 0x1c3c177830b1852 0x4bc05d899c8617) (w 0x4be17b80790616 0xbbc185c98d141d 0x4bc06f82f905ee 0xbbc5078079152a)) (q (w 0x17aa097c2f905ee 0x2a56287899d8826 0x283255cc5450945 0xbbc4008a0f1852) (w 0x4be09782f705f2 0xe7217bc50f0bd5 0x4bc3a84b35858e 0x1f8c5968b06825f))) (q (q (w 0x20042d687e711a6 0x2bd44c680c10b2e 0xbbc55c878b11da 0x1942ed856105f2) (w 0x9f40a5821a8ea3 0x1c458282650f4a 0x1cc412986db00f2 0xa2c146878b0ede)) (q (w 0xbe417785db0a7e 0x1c63a880650ac2 0x2e0c4598aad0531 0x171424c85eb061a) (w 0x13442f285890b86 0x14243d186d7064e 0x1c43a887ef00ca 0x1c33181b080cb)))) (q (q (q (w 0x1fe4599878a800f 0x25ea032c12f00ca 0x18cc34140719866 0x52e1a1816c80f3) (w 0x5dc0b6c2370531 0xcd419b89bc85f3 0xcd60ba8970864f 0xbbc3c58bd70a91)) (q (w 0xc9c3f3433780ca 0x1fac0ba80ff01de 0x99406088010c1a 0x1ff412982ef17ae) (w 0x230c139870f00ca 0xbbc5eb85f3025e 0xcdc3c580650ffa 0x4be1cb83ce80cb))) (q (q (w 0x10dc21084331141 0x11ac183846c85df 0xcde26a849a864f 0x126229fc5d50aa5) (w 0x23841c645499316 0x10842198a028aa7 0x3c1808a6e8daf 0x215a36dc065136e)) (q (w 0x19403e470f80ca 0x8f6032823c80fb 0x3a008c0650021 0x19411f400f80ca) (w 0x1cc603288e8847f 0x31ca07cc06501f1 0x194608475180ca 0x1e2e0328c688edf)))))) (q (q (q (q (q (w 0x26a3d1c06518d5 0x19411d409b80ca 0x19603288fa8477 0x1e9623783d50895) (w 0xeaa3f1c8510895 0x1a9422547e7974e 0x1fbe1c284a48fd7 0x1fe630486111051)) (q (w 0x1fe63fc895f1091 0x1d0a3fec0c101fd 0x1cca400c82b0862 0x22aa42bc8050862) (w 0x156403e48ab92b2 0x23863058a9291a7 0xa62474c0110d19 0x184c42048ed846a))) (q (q (w 0x155c5df48fb8c1a 0x317c2108a0292bf 0x14ec252497b8be6 0x4435f49bd857a) (w 0x441524aad801e 0x2bd615e8301001e 0x2c1e00780110f41 0x2e6600780110e55)) (q (w 0x1dbc00782a710c9 0x168a3b7c427076e 0x10846064ba786d2 0x2bd42534bbf8866) (w 0x1522608c5d1178f 0x13443ea45498556 0xc3416d4c6989ba 0x20bc26b87d898d7)))) (q (q (q (w 0x10cc5834c7398d2 0x31ee30585f298eb 0xe42642c5cf0b45 0x14b45014c8996ea) (w 0x109421c8a02991b 0x7c629e81f0991f 0x1dba125c4dd0495 0x2bd4250476f8836)) (q (w 0x324e2128c0c9923 0x180a64ac23516c9 0x2bd264bc54b0886 0xb344cc4c998ba2) (w 0x32762138a029937 0x327e2be809f0afd 0x1aca5a2c5c71689 0x1f2650c00f0022))) (q (q (w 0x45408c80f700a6 0x3de007870880a7 0xd4208ac3bb11ed 0x147c501409f813e) (w 0x174c59541198a5a 0x23de2e789b886a3 0x3da4dcc5270951 0x1840ab40f78022)) (q (w 0x329621980f69947 0x29ba05fc121017d 0x39447a4ca781ba 0x32a62e685f091eb) (w 0x2bba655c0d70e95 0x188c3284cad857e 0xac44e089408c47 0x17d4299861e8ca3))))) (q (q (q (q (w 0xb0618e82c0995f 0x72a657ccaf0be5 0xc646564cb18452 0xc44d486e08633) (w 0xfd433a4cb3805a 0x18d265ac46b064e 0x2edc4b5868f02d6 0x259a65bc28d171e)) (q (w 0x1cb265cc2890452 0x10e46064cbb858e 0x32fe0438644997b 0x17d42f9852b0c3d) (w 0x330e5dd81d09983 0x1472649c5211925 0x2de44104cc58b86 0x1eae15487aa998f))) (q (q (w 0x1e82664c0d70e55 0x1aa42a74ccb81aa 0x333e048846c999b 0x21a2668c28912d5) (w 0x8ac6614869890e 0x334e1f6836c9987 0x323a66ac033022d 0x323e2f985f1188a)) (q (w 0x32c205fc369017d 0xac446c43698372 0x335e2cd82649963 0x1ddc66cc2b10ed5) (w 0x2b4600b8ad099b7 0x34266ec2b70939 0x2346674cdf8ca6 0x3386007868c999f)))) (q (q (q (w 0x148452f4ce38a52 0x339e129889699cb 0x1f6a322c08f0c89 0x33a63028839099e) (w 0x342675c3f31619 0x6b41ac862d0caa 0x19444a08375034a 0x1e4165462d8562)) (q (w 0x96c07a80be80f3 0x4418082a8817f 0x195645b86b681eb 0x33b6129827704bd) (w 0x31d2677c1ab1455 0x35405f4c758842 0x356543804e817f 0x1e6266ec1ad19b9))) (q (q (w 0xaac5444cf1931a 0x994466c0c1119a 0x33ce0dc89de9513 0x12cc44482c516dd) (w 0x99a67ac1b9099a 0x33e606f8cf784ee 0x3a67dc6150e61 0x33f612d8121183e)) (q (w 0x16ea67fc5210f65 0xac416d4d0184ee 0x3132682c4d31a07 0x9543594d0781c6) (w 0x27c2bf4d0984ae 0x342e12c8896813f 0x1dda67bc0e319ed 0x193a686ca1d14a6))))))) (q (q (q (q (q (q (w 0x32ac133464f81be 0x232c36f4d0f916e 0x11ba688c273116e 0x193c35b4d138122) (w 0x345613988cb116e 0x27ea68bc4d70ca1 0x3466269850d067e 0x99c06b80df0ca9)) (q (w 0x346e1398d0e8cab 0x99a68ec8cb0d6d 0x243a68fc27901c6 0xd8c5194d2189ae) (w 0x22dc46587a09467 0x8bc14c4d2384e6 0x13dc0f9879c9a4b 0x94c47c4d2792b2))) (q (q (w 0x349c60683e90f3a 0x187c2f985f118be 0x349e4ac85db0ac2 0x2564694cbcb1959) (w 0x1e04466898c9a57 0x34ac3a182890f3a 0x1ea466c8111056 0x17d43c084fd0356)) (q (w 0x3f431683f3195e 0x13644ac87c70df6 0x4c4316c7df108e 0x34b661989469a57) (w 0x34ac3a1879d0fbe 0x349c42188cd106a 0x187a466c82b1022 0x303429285f1195a)))) (q (q (q (w 0x256466084250872 0x32b43168834995b 0x2cda316c8110262 0x10f40a181410606) (w 0x94c5f789b70236 0x32bc323879d0c82 0x10140b78cd10f02 0x23345c4862d0e86)) (q (w 0x1ffc37d881112b2 0x38c540462d9056 0x18b63b1862d119b 0x2cde45b88cb0d59) (w 0x18b63168cad84e6 0x2042660c277166d 0x33043164d27914e 0x94c14689628c5b))) (q (q (w 0x17141878abe92c7 0x26b45c485eb0b86 0x32b43b1896315ee 0x1d0a4b1c79d0806) (w 0x258c4084d2b98fa 0x18b6415862d1092 0x18b24b1cbb7190d 0x230c3ce462d919a)) (q (w 0x34c631986a49a5f 0x10e4699c53d0be9 0x100419e846e9a6b 0x34e615a837c9a6f) (w 0xbf269dc9b70879 0x26c3738b0719fa 0x317c69d4d3d8b9a 0x2bba69fc5f31a77))))) (q (q (q (q (w 0xae218cca930632 0x2edc63f4aef8cee 0x35062e685f298ff 0x2a126a1c5370be9) (w 0x138c03d4d45916e 0x352611489f49a8f 0x28462f985cd1421 0x2dca6a5c2890531)) (q (w 0x95c34c4d4d802a 0x41400d837c9a9f 0x26c06c86a29aa3 0x4a6a9c7230e8a) (w 0x2cc0734d5581b2 0x350e21c8d429aaf 0x178a6acc5130bc5 0x138c0e84d5b8a06))) (q (q (w 0x26c5424d5d8096 0x358606c87689abf 0x1dda6b1c09b1459 0x358c39f4d6593f2) (w 0x28b439f4d638efa 0x94c6b18264945b 0x35a6558898c9acf 0x1d4609887511561)) (q (w 0x191a558c8bb158d 0x5c420b4ac782e2 0x35b646187049ad7 0xf861f083590239) (w 0x12b26b7c4db0fb5 0x21fa6b8c29f0546 0x31f439c487f851a 0x35d625f87d49ae7)))) (q (q (q (w 0x35de20782b506e9 0x2d8a632c2b118c9 0x2f6459f4d798462 0x28f4216841d1406) (w 0x35ee21685ee967f 0x9a632c4d318c9 0x9e02b81af0082 0x33f667e85d5001d)) (q (w 0x2a5a6a9cd531319 0x12625ebcbd7188e 0x1d02623c29d0546 0x10c46a04d619ac2) (w 0x35fe20e88a09afb 0x338e3b587a319c5 0x23a26c0c04b1a91 0x14dc50e48e9801e))) (q (q (w 0x7ce27b81f29b07 0x361e0fa8d858a86 0x1cf26c4c5331951 0x10346ac4d8b90fe) (w 0x32fe0158cbe9ab3 0x1c9a499c42f1265 0x2e0c55b4d8d8c9e 0x14043628767154a)) (q (w 0x59c06580fe9b1f 0x364e0b582989b23 0x137c0e74d95846e 0xbc36082351b2f) (w 0x163c1bd4d998056 0x35166a289e086f7 0x21ba0cdc2210335 0x14ac61a422184aa)))))) (q (q (q (q (q (w 0x30b62998c2c986b 0x23da5efc5a517bd 0x16945a148f78b56 0x2d162d28b449687) (w 0x33a263ac42918e9 0x171c63d4ce9838e 0x130e2618cf298f7 0x2892679c2731ae5)) (q (w 0x186459f4a2584ea 0x2b560e38ad4967f 0x2b82612c09b1849 0x2046a64ae18546) (w 0x191619486449a9b 0x323a6b9c28d1b19 0x29b465a4c8f8b9a 0x9e1598026996b))) (q (q (w 0x258a26dc4db173d 0xa2c63f49638516 0x31fe0158d4c973f 0x9a6a6c4d700f5) (w 0x346c38e40278192 0x1a1a6c6c75f0193 0x19142b84d9b838e 0x367e0088a6e9b3b)) (q (w 0x255a05ec0bd19a5 0x3f46cd4cd38356 0x368e0778d909b43 0xa6205ec0bd19cd) (w 0x2a860b38b031542 0x20fa6d2c5130931 0xbc2584da7967e 0x132c6ba4da98062)))) (q (q (q (w 0x36ae06e87089aeb 0x2d026d6cd110ea5 0x1c125a0c8710b42 0x216c2f54daf931a) (w 0x1e8e3d185f49b63 0x21ba6d9c5311429 0x36de1c78db58b42 0x364a6dcc983071d)) (q (w 0xd8c5ec4dbb8466 0x327620d8c9c9b7b 0x99c12f82551521 0xf541ad839c9b7f) (w 0x370e07683a09b83 0x1cf26e2c04b11d5 0x3740094dc7915a 0xe3406d82a49b93))) (q (q (w 0x16a445140db871e 0x373624684ac9b97 0x175c57a4dcf89ce 0x374e06e87a09ba3) (w 0x1f72250c52d0941 0xd22296c81d1826 0x1a3a1a4c88b0d22 0xfdc6eac5190a0e)) (q (w 0x1d2e06e874a9baf 0x37661da80b707e1 0x172c2fb85310f65 0x304c39d4ddb8b92) (w 0x14a46c24ddd8e6a 0x9946858ca69bbf 0x3786118875c9a17 0x2fae1938beb08d9))))) (q (q (q (q (w 0x1de404d8cfd0d7d 0x379600487089bc7 0xac44a181351365 0x35fe2908d7e826b) (w 0x36ce2f98db30bed 0x1652561c3fb1585 0x23143cd4de78c92 0x22dc46580129bd3)) (q (w 0x1c9a6f6c2731bd7 0x357c3824def9186 0xa2c37f87031abf 0x36be38f8daf051a) (w 0x1e6a6f8c52b1951 0x37d63b28df38516 0x18c67e4df790f6 0x16c46d04bff97fe))) (q (q (w 0x307e2ea8c1e99fb 0x2b8424e8ba50931 0x14844504ba59586 0x317c6be8d7e9bf3) (w 0x18642e685f10be6 0x4f4054811c9afb 0x1964593805d07fa 0x2a6445863f0c96)) (q (w 0x103c22383e10281 0x8e4366866c823b 0x103417b423990b2 0xf8630988fc85ef) (w 0x1dd43bd87730ba6 0x264c6b344478f02 0x216417b8b828cdb 0x4145358b090112)))) (q (q (q (w 0x33f461982991506 0x19b45998d628d9b 0x140417b8a4e8cdb 0x170c57c8bf0964f) (w 0x277257cc18f17a6 0x25dc57c88b3081a 0x2c24511893b0f3e 0x263407f866d1aa6)) (q (w 0x30cc3368d53008a 0x23f2022ca830d9a 0x144c2f546cd8c22 0x2f4c459840d1447) (w 0x19b46a94af99612 0x1dcc62e88fc8cdb 0x17045064bf18eea 0x10440a0887f0236))) (q (q (w 0x1eb2022c0450196 0x2af44ec85d307c2 0x2aec2248abf173e 0x1a941188403081a) (w 0x2e7a55ec22f0c6a 0x26b455485eb061e 0x2a0c5848bb7157a 0x1eb41f087ba957b)) (q (w 0x1121f0c7b10f8e 0x9c2022c299157a 0x14642f54197832e 0x31763fe898c957b) (w 0x33f64c388fd1035 0x26a434f829f0ce9 0x354e4ec80ef0892 0x83c105801f00b5)))))))) (q (q (q (q (q (q (q (w 0x31245958bfa803f 0x2cac537405b8ba6 0x16b436687370dce 0x1caa5fdcb2d04a6) (w 0x359c5fd87351656 0x1ab25f8cbf1165a 0x1e043a18b2d1656 0x1ab25f8cbf117f7)) (q (w 0x18c61281530166 0x1d0c606809b085e 0x17542eb882b0f02 0x18449a4d638ba6) (w 0xc0c217807d149e 0x13e44d080f90016 0x16b422986070446 0x35fe2068abc9acf))) (q (q (w 0x37ee3d686e11165 0xa0413f811f1acd 0x2b7c55f8dfb1892 0x2c245db8d7f1576) (w 0x5c40b3816304a6 0x2aee0fa804502ea 0x2c245db8d7f1aa5 0x2aee02281751576)) (q (w 0x191c5848bb70ce9 0x1bec3e38c0d0606 0x2aec2e985d50bae 0x363a55dc04502e2) (w 0x111e584844705ee 0x140447e86131aa9 0x55c0608a4f0e56 0x2c2407c842f00c6)))) (q (q (q (w 0x9fc0f58b2d1ad2 0xa0408f8b2b1892 0x2c1a6a9c2531ac6 0x47c6a9830301f2) (w 0x9fc0f582811892 0x2c9a6a9c2531ac6 0x184c132873d0182 0x354c525873511fa)) (q (w 0x358c0b88253088e 0x2c240b1816702ea 0x27646598c0e888f 0x5c45848447072e) (w 0x2fec55d804502ea 0x59c0ba8abb1ac6 0x1daa022c04502c6 0x18a45d181050082))) (q (q (w 0x1f403f86310c8e 0x88c4d0800b031e 0x1dcc2d684530c0e 0x111e54189010ece) (w 0xddc26e85e10ad5 0x152c1da83530d1a 0x181c30982a70026 0x16b422988fd0182)) (q (w 0x10bc031872b02ae 0x2cb40f587a101f2 0x176c5f880af088e 0x46c13f828b051a) (w 0x2cac62480fd016e 0x3e61298281023e 0x18c2223c28b0d31 0x7b411d862900fe))))) (q (q (q (q (w 0x3040668447031e 0x1b143b380af01fe 0xa0408d827f0516 0x8ee0778b2b04a6) (w 0x11240cb85c50b29 0x191c35086290c92 0xc02480c64b0c62 0x240403f807d1266)) (q (w 0x3fc14f80c1019a 0x242c0578cb30742 0xa0408f8c490236 0x7ac0778355072e) (w 0xa4c07c823b03ca 0x94c022827f052a 0x3e411d8b2d0f42 0x11459582950526))) (q (q (w 0x51e0a3826481f3 0x3e6129828101f2 0x8ee3928b2d0d6d 0xa3407c89338516) (w 0x94c14087f1008a 0x114145828d17f6 0x7940a3827c81f3 0x20ac3c087430e1e)) (q (w 0x3e42e98d630dfa 0x114145828d04a6 0xa2c0f6869881f3 0x51e1298b2b04fe) (w 0x2e8c0578d510c4d 0x63c03e807f0c8e 0x1d9c36284030016 0xa2c14a81470d32)))) (q (q (q (w 0x47c595811b01f2 0x51e12980450502 0x19b40608b4b0d19 0x3e4145828d131a) (w 0x1140a38b2d1656 0x24bc180807c84fb 0x18842b98579110a 0x31242ed86070c02)) (q (w 0x7940f58281023e 0x1caa442c25304fe 0x16b413280c112ca 0x16c446e8443110a) (w 0x118414a825304fa 0x2cb459580f90806 0x24ca07cc045028e 0x94c14087f1051a))) (q (q (w 0xa345fd804501f2 0x1ab207cc0450516 0x1e043a1809b160a 0xa3414580f90ba6) (w 0xe942db4045808a 0x10bc65140f98b46 0x22e20a3c70f00fa 0x14442b6427d87d6)) (q (w 0x2cb433843a58462 0x10440a0456d9656 0x46c0b3828d0196 0x2a942b68a0d0e5e) (w 0x23f430987f3074a 0xb8c035832f0652 0x1f942e982e905ce 0x1ffc195832d16d6)))))) (q (q (q (q (q (w 0x15b60ba8a6c874b 0x1141d287f18fd2 0xe96129805a808b 0x22ca442c0450f31) (w 0x23765c188b9956e 0x15aa497cb090a02 0x24bc1498b39127a 0x1e0c3c486c9155e)) (q (w 0xbdc4974933808a 0x15ac2ef8932925f 0x1e0c49782931672 0x11436487970f12) (w 0x184c303854b1267 0x24f62d688fd08a6 0x16ac3ca8ba10f0d 0x276422186130c02))) (q (q (w 0x3fc2cd8860955f 0x152c14a8607156f 0x2abc3cb8933125e 0x1e3c07789d90886) (w 0x32cc02287890f06 0x2e7c45c4933927a 0x170c5cd48b9976e 0x2c242f389ad0122)) (q (w 0x5d4201846f14b6 0x252c5d1869e927b 0xf4c13781bb0896 0x18c2438a0f095e) (w 0x37dc3ca821d0f26 0x15e42a585570aaa 0x16b430086070ae6 0x110c3c186c9072e)))) (q (q (q (w 0x1e1a031c7271bea 0xd544d9885105a2 0x188430044af8f1e 0x2ce425785ad00c6) (w 0x284c221893d051a 0x1e440ba840308de 0x176c36487890f06 0x24cc44285b1008a)) (q (w 0x17fc22b88d280c7 0x3fa2bcc6130c02 0x2245d548d390c2 0x114031879c9267) (w 0x24f62298c5880c7 0x180c24185590e1d 0x284e51682648e1f 0x1c3e1a5842f0e1d))) (q (q (w 0x1c3c2ab80351279 0x24f630984530c06 0x276422186cb0e1d 0x21fc393893d0f1e) (w 0x11430985c11852 0x1b2e022879700c6 0x9ea387c4a91941 0x37d450c8727178a)) (q (w 0x30a43c88af7051a 0x3f42d885c10bb6 0x1b2c4428063008a 0x25da365c0450f2e) (w 0x4143c380470082 0x1e14060818f01fe 0xa343938b0504ca 0x1e243c1892f052a))))) (q (q (q (q (w 0x18c2cf80450d92 0x116022879d0d96 0x1652031c7e51bf5 0x65e5d18649032e) (w 0x1b2e2e285c311b9 0x1e6a442c5570c0d 0x2e6246ec5c70ba6 0x31ec290892f883a)) (q (w 0x207440c8c5f0be2 0x23ee46e88fb11fa 0x317c22c8555160d 0x20a430586010bfe) (w 0x30d4251493d8b5a 0x182c62f4a1985e6 0x2a5a50cca191066 0x28b660e80451472))) (q (q (w 0x94c516860b1be1 0x1b6c032843c945b 0x17fc63d84590aaa 0x28b4419860b0c02) (w 0x94c2d6836f1432 0xb6462a4a19808a 0x1414225846d068e 0x22cc42c86a10d22)) (q (w 0x2954044864b1116 0xb660ba8299020a 0xb6616c84011a71 0x71c022893d1432) (w 0x100653580fd0d0e 0x283c29888e308d5 0x17fc22184590aaa 0x1e6c0ba860b0c02)))) (q (q (q (w 0x23742d684010f22 0x2e62200c04511f6 0x317c2f889b70a42 0x1e3c305825318f6) (w 0x2a0a471c8dd103a 0x100249ec6e502ea 0x23ec49e87f11866 0x17ca50cc04511c6)) (q (w 0x32c2aa87271782 0x1b2430584010bfe 0x237450c879b0f12 0x100602288e30b5a) (w 0x3e236dc0110db5 0x16b4307860104a6 0x238c200885501f3 0x28d2200c04511ba))) (q (q (w 0x4944e8804b05b2 0x1cf41f9834709ca 0xc9c235846d196a 0x1a84348844b1132) (w 0x224325888b0c8e 0x1eec377810514aa 0x21840ba82990fe6 0x1e5c1298bef104a)) (q (w 0x11447d84011082 0x155462f8a0e85b3 0x182c30085ff08b2 0x1b6a200c8dd0f36) (w 0x317c2f9845909f2 0x1a4613f86010bfe 0x2a236dc4050281 0x19641328d61023a))))))) (q (q (q (q (q (q (w 0x1dfc020864b165a 0x25c408280ff046e 0x1fec37b82530532 0x128c1614a19808a) (w 0x1f42178061064a 0x47c5eb84fd0672 0xa5c3a0856b0ade 0x1be41b78a1902ce)) (q (w 0x137446e82530502 0x1b3442280450fba 0x9fc27c82230a96 0x114c12985ad0c0e) (w 0x11446e88fd0c1a 0x47c0a38bd680c3 0x18406080cb0e82 0x9fc14084f90446))) (q (q (w 0x16b4229860704a6 0x237447e860d0df2 0x13dc4974061808a 0x317c2f885f304fe) (w 0x51e129881d0c1a 0x18602288dd00c2 0x18042218b770fb9 0x158441485ad0c42)) (q (w 0x2ccc52e87608587 0x11441481750586 0xb0e030804511ba 0x8c43ba8d351a79) (w 0x94c39b82991892 0x162c2c78564864b 0x2ddc446801b06f2 0x414535844b08da)))) (q (q (q (w 0x159632586a114aa 0x24be14c823710c2 0x71c129893d0fe2 0x94c13f81dd064a) (w 0x47400a80a8864b 0x19646c88105027a 0xa6411882370c96 0x1b6c06587e90dca)) (q (w 0x46c03083250196 0xb0c02288dd17de 0x182407e868705b2 0x23742d682530d22) (w 0x47616c82c3008a 0x1dd44c58303003d 0x1d440a681ef0022 0x774129826514de))) (q (q (w 0x312456386410dce 0x292c3f486e506a2 0x59c0b88175052e 0xb0c5f7827f023a) (w 0x94c02288dd0b5a 0x24ba08ec2d900c2 0x5d43f286e111da 0x474409827f03ba)) (q (w 0x184129804511ba 0xc028406185b2 0x159422581df16ee 0x18c431d810514aa) (w 0x1b4334864b0d42 0x4760608c4c8007 0xbe419a8a5b0006 0x5d447686c90f12))))) (q (q (q (q (w 0x1e6c3c788ff0f22 0xb6402288dd00c2 0x20a436688448007 0x10bc4144061903a) (w 0x6ac0e541df8e82 0xb660078d9e8587 0xc965468a8f0a85 0x28222b2c35706ed)) (q (w 0x21844a546598c1a 0x1e6c12980ef1052 0x35ac07f4691808a 0x242c6c882650182) (w 0x3bc37b869108c2 0x1a46022879b04a6 0xa0b6c17102d9 0xd5452446918d22))) (q (q (w 0x1804221839e8d9b 0x24be4ac83550c1a 0xe961b783a50f31 0x182c30084431215) (w 0x32c4a54a1992b2 0xe9450c88250e7a 0x31ea1d2c397125e 0x1e646478b3f1a76)) (q (w 0x166c2d2883f0c16 0x25641b780ef074a 0xb6618082d8874b 0x9fc1f58c5f09f2) (w 0x17fc3cc825317de 0x280a497c9590c02 0x17cc2f889b709ee 0x16943cc827f18be)))) (q (q (q (w 0x24be4ac892f0b36 0x280c69a83350ef9 0x7bc5094a198e7e 0x364439f8c491432) (w 0x209c3cc825304fe 0x3bc49786090c1a 0x281a1d2c3a512b2 0x10b44ca492f92b2)) (q (w 0x284e6c88d7c940f 0x27645078443189d 0x281e0778a071426 0x317c2f884f70649) (w 0x2564503879704fe 0x24bc4ac885f0b36 0x13e4111855c864b 0x1c9c301827f10bf))) (q (q (w 0x3bc4ec8d910886 0x166c2d583250ac2 0x25645048325925e 0x11744d08602940f) (w 0x9fc622811f00ca 0x17cc21285f117de 0x1e5c2908bc080cb 0x17c42128a8f00ca)) (q (w 0x292439340658be6 0xd541b78d3f0f22 0x24445074a0992b2 0x110c30184f30aba) (w 0x17c421285611216 0x28242f9806518be 0x24bc2cd85ab01de 0x1964ac8397140e)))))) (q (q (q (q (q (w 0x3bc07f8c330f2d 0x24463058a7702ea 0x1c9a05ec0bd17dd 0x364407f8a079866) (w 0x65a504ca4b01de 0x105c22480cd07ba 0x92a20bc0ef06aa 0x65c44684e909da)) (q (w 0x23b40818b87019a 0x105c0ba8d371296 0x191c31a829f0d4a 0x3bc3f889d91352) (w 0xe5c6598355008a 0x2444504813102da 0x1961d280650c1a 0x1094066c4f305b1))) (q (q (w 0x17fc2f98c5f0be2 0x317c06685f0832f 0x3362ff85f31392 0xe00180650d21) (w 0x21043b08b650fb9 0x152c3cd80f910da 0x16b400182930bfe 0x29143ee4065808a)) (q (w 0x4418d84a681f3 0x31242518769188a 0x3e4419424b84a6 0x1d84597877f0496) (w 0x21043cd8351144a 0x25843ee40f98c1e 0x1d043cd8b330ec2 0x2074030806501f2)))) (q (q (q (w 0x11446e8045108a 0x19600d837880c3 0x25da07cc627020a 0x168c03f835300ca) (w 0x4140c781ed00fa 0x9940608d6101fe 0x94c13f8281023e 0x1f0c3fd86f90f36)) (q (w 0xa54032c131008a 0x11440e80030b5a 0xe9622188988497 0x110c22988991051) (w 0xde41a985a2882f 0x1f7426e856f05ae 0x152c3cd825311f6 0x1a4640e85ad0c0e))) (q (q (w 0x11bc225808b13d1 0x20a42028a551132 0xa4c08284170d22 0x32c3fd86f7052a) (w 0x2074030824b0e82 0x112a030c003008a 0x2374030424b93d2 0x3bc55b4061808a)) (q (w 0x1d02032c29500ca 0xc02280651b46 0x18602288dd00c2 0x256447f81470f1d) (w 0x25dc0d7820c80cb 0x51e08280ff18fe 0x2f6c03f83031062 0x17d44c5807d05b2))))) (q (q (q (q (w 0x5340c781ed03de 0x19b44c680c114de 0x2fbc08f8c490262 0x2564129827f03ba) (w 0x366c3df86f50fee 0x51c410420d81fa 0xb6403f83031a86 0x7b40f7898b00fa)) (q (w 0x29bc0a68775031e 0x1b9c13280c10ea2 0x47c12981310f62 0x22d441641ed83ba) (w 0x51a20bc7b5105e 0x2ba424d8373034e 0x105c6238cb50912 0x339c1d484bd109a))) (q (q (w 0x110c23583f5064e 0x19bc14841478c8e 0x4120a3c88b028e 0x1fc5dd818d126a) (w 0x34d41918b29028e 0x13f462282d91a86 0x110c23583f30bea 0x312409880fd0c0e)) (q (w 0x9fc0ee8bef023e 0x51e12981970c16 0x3043238a6b01f1 0x1f4132835300fe) (w 0x2684005818f132e 0x88c2ae82d91a6a 0x2bc0a380f989f2 0x47c0cb860b0236)))) (q (q (q (w 0x94c13f8c4917de 0x31245f7835103da 0x181c22e825304fe 0x24f43f880af01f2) (w 0x9fc14a8293008a 0x47c08d80031892 0x94c0cb860b17de 0x834057c06112b2)) (q (w 0x94c1a881970c12 0x1944ac82950526 0x3e6022800300c2 0x295c16c8d430f25) (w 0x25dc527801909ca 0x15ba0a3c7890f06 0xd0c48a803d1726 0xf451c8146807b))) (q (q (w 0x41452a818f01d6 0x25640608a7b01fe 0x34dc36487890f06 0x267c237403d84ca) (w 0xf20a3c343122a 0x2ce4200879715a6 0xa4c07c878f0f22 0xc0308065052a)) (q (w 0x262c45a403d808a 0x994060814d14aa 0x206440b8bef098a 0x204c3c788e31036) (w 0x16942d586e10f5a 0xa4c01e859b0b5a 0xc030806512b2 0x355c132403d808a)))))))))) (q (q (q (q (q (w 0xf407e836f17de 0x51c12540f980c2 0x51e3cb8a551132 0x2ce42d680cb0802) (w 0x1e4439387890d92 0x256414a80f90f1e 0x114001806100ca 0x256c39640f9807a)) (q (w 0x100459c8146832f 0x1c9c3c486c90196 0x166c129878f0f22 0x114032803d01f2) (w 0x1844ac8003052a 0x19630480cc807b 0x11b4066c54b13a5 0x3bc46940f98ade))) (q (q (w 0x12ba0f6c295028f 0x276459c80f908c6 0x256414a8293015e 0xc0308659072e) (w 0x7b401e40af807a 0x369c41340038006 0x7b6306832481f3 0x25640f68da30e6d)) (q (w 0x2bc305879683db 0x19643c88799125e 0x94c2cd8061007a 0x1b340f640af8006) (w 0xc12980af0e4e 0x2282001c03d00c2 0x8a4446403d8a62 0x311460640618112)))) (q (q (q (w 0x317c2f8841d015f 0x21244ac82530be6 0x7b6001879d008a 0x49462f80af0be1) (w 0x7b41298bef1a7e 0x114424895906de 0x502057c0030f3a 0x9920a0c1670196)) (q (w 0x5043a1814d829a 0x94c4e8811b07e6 0x114424879d17de 0x20042fa41ed8006) (w 0x1e744e28780841b 0x10742168289181a 0x8362fa882b041a 0x2c920a6c2530299))) (q (q (w 0xc0c0828081002a 0x10f40658289027e 0x26dc08d814d0e86 0xdbc3ce8bef04a6) (w 0x11442487ff0df6 0x17d400183f3052a 0x25640f6820d08c2 0x20600180451092)) (q (w 0x82c10781af16e5 0x1e04421823102da 0x350c29e8531106a 0x31140ee8c0d0606) (w 0x1e741298c4904fe 0x1d0c27e87ff0df6 0x114424808112b2 0x25c4054413f8006))))) (q (w 0x224189801514f2 0x41409e81410db6 0x1e745f7811b1b22 0x21243ff86fb0532) (w 0x32c0b38003008a 0xac0af027e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,17113456665),(3,163421384845592134983488684036),(7,128657491853459),(8,128657491853475),(9,131952268165232),(10,5704744985),(15,5435953191798937713921564965306384),(19,3726571090403085459461),(30,76473450488750592482312220),(34,8389304345),(38,9740061028098951421956),(39,9740205143287027277828),(40,9740205152083120300036),(41,4381532844222661455497714086346886),(42,101166412513432),(45,77078097762403756027560093),(48,2878016361612915580932),(49,7895683894591984599056),(50,9408979025753261654194),(54,222656339247110),(56,842241856305274962),(60,252561531298705554139634515972),(61,3984965149813551734820),(62,95668115996806),(64,15838388249),(74,8117486221324723634324),(76,1108016365720379555),(77,102815948365981),(79,77380144857966263905427660),(80,62870636635070971071570060),(87,17180565529),(91,10403119255),(94,1139545960017985723),(95,968376734759198867),(98,4612194980717128228937),(100,136350784225304),(102,1148555360442638431),(106,5354813648654648176182131672875017),(109,66498890031626627358892166),(121,1252047977019793426),(122,1053962173733765266),(123,1053962173263577112),(124,1139547053220560992),(125,117658348617879),(138,1139528917520195737),(140,9150670558377631498360),(142,21),(148,986391133604241542),(151,1117015867454062679),(154,3726634162791054057501),(163,97862373605401),(165,508960090381066257),(170,3837359656632314044433),(182,62126433706001),(185,436871705521192977),(189,77380661420846271945711688),(203,5755893111087761195036),(204,3726467505962992566307),(205,11476992167),(207,4612140932572992053308),(208,463926292795433001),(209,468400752545832995),(222,1324114368224616482),(224,95668787273890),(225,126455515512999),(226,140754603155625),(237,1085468676877262984),(239,9298154421375527026716),(248,76473302901271258052518050),(249,137454860198075),(266,16711491747),(268,995408229403304106),(271,563009333559468092),(272,14295523485),(274,1121523314097193122),(284,2271892346101024563805538547466256),(285,9224214295756799311900),(286,1085464828586475654),(287,1085464828318040198),(288,1040434329870999715),(292,4612140935321771122748),(318,122606016749714),(321,47834259308583),(322,1842025579143241734),(333,10872832067),(338,108312768168070),(339,13355991186),(340,116009349562502),(348,11953868503918762827780),(349,11953940565911115702276),(351,14228750533),(352,15302434957),(353,3837377657285250457638),(356,179226167279687),(357,179227241021511),(358,1753287),(359,1884359),(364,9224480051020600803506),(374,14942340130748496445506),(375,1139539363417989148),(376,112710814679174),(379,563012081533165628),(380,62128917020689),(381,120407396073606),(382,129203489095814),(384,128657491853447),(389,128657491853460),(395,1153054011731583152),(396,9445872513900143747284),(408,563017030006693948),(409,12550643865),(410,508960088233713689),(411,4169450604950028886052),(418,12396644407632368042000),(419,12396716465226405969936),(420,33853465088906224996581382),(424,140200283185299),(436,468430989115596836),(437,9224371956933029175443),(438,981902380739747986),(445,445906946349367316),(466,122602056753181),(470,999917878962077846),(473,1076422440328495152),(486,140754200477849),(496,1125961485936934979),(544,9298154428528259072029),(547,774708206148493373),(548,192420978090074),(549,192420910940246),(552,1013430326977323167),(558,1008928926708973726),(559,1144037465621479582),(592,132506520756420),(609,60480052568105),(611,4169428079254102941704),(621,255046176347754480574004404230),(640,68727060914236),(654,2271899778577775274351287710793772),(662,9298122851646504771609),(671,1085496718316232877),(672,1135039063399366828),(676,76473782453562376972968034),(679,201218144985194),(680,201218077835366),(681,633901773896604304574244364498),(687,9372067517708566831302),(690,50583642480660),(694,6510207001),(700,77078245480487479248289926),(769,140754603065566),(770,126455112474729),(782,1507448),(785,10219793473103403728900),(786,14352044320389790793794),(787,14499438098204019703812),(788,14647012050793696116740),(789,33550126617655973267947524),(790,17047486617),(791,14794766178158820032578),(792,217708536922118),(793,15089733908562725355524),(794,224855362502662),(796,9777152703221035737092),(797,3252489),(798,3350793),(800,3219725),(801,3350797),(802,3542139671865872023558),(803,215509513666566),(804,1769950940862922756),(805,220457315991558),(806,3219805),(807,11342684313),(808,3837377681477190885412),(809,3252501),(810,12349284380),(813,756671264898981928),(816,3219749),(818,3252519),(819,3219755),(821,309514329150460063497083551750),(824,10872832079),(826,14499618272979467206722),(827,3252549),(828,3318085),(831,3252551),(832,3285319),(834,702628069907439644),(835,136351992578200),(836,14610298737421724516418),(837,2150173130585465956269840052797468),(838,10872832072),(839,15053020595190753755202),(843,3615787041520936583203),(844,94568872820780),(849,92369849565224),(854,17046978706),(857,125355198398564),(858,8191322758108935512214),(859,89070912028700),(863,126454710026342),(869,2535605767861155445039664061423622),(872,1139532766214004890),(875,9335169522662314254456),(879,116559105376340),(900,89070643593240),(903,8707917164964172300388),(917,117658617004118),(920,140754468872421),(933,1117009816449097848),(948,138549337931900),(951,74357571995958167096451285),(962,12483575954),(965,1067479020399337635),(972,1523832),(976,123156175143008),(977,9335178522164785946787),(978,12913157752993115406368),(979,140754200305877),(981,8117526748223207784582),(983,8117526761969183522950),(985,1053962173800874068),(987,65894279507321682803384404),(988,995415926722871430),(990,990909029164671124),(992,119688268314298360822988829),(994,8855464068462991482920),(996,16577421466),(998,563003282956853273),(1009,12913148743044813078553),(1011,609131789255712101704511185042),(1013,224306748145750),(1015,1062975420973654229),(1018,563012078579982361),(1020,141303955292256),(1022,81915763957782),(1024,1144053408404865052),(1061,117110539223197),(1063,508960089374457885),(1064,47834259308569),(1065,11946762393),(1066,2039994),(1067,9335047913369357680668),(1068,33852800861985689263276038),(1069,1876077),(1070,2150158270771006118228631549427716),(1071,131957436235947),(1072,1458197),(1073,16980517093),(1074,9076798002144061595846),(1075,129757741818061),(1076,563006585048506409),(1077,486445391383207977),(1079,14295646365),(1080,117109935120537),(1081,132507192041649),(1082,1153058410315030681),(1083,495453140528414761),(1084,140754603155640),(1085,16175112365),(1086,11342651464),(1087,68727664713757),(1088,563003286043729945),(1089,14295572633),(1090,9408965512754819293406),(1091,130306959974460),(1092,495453140527923222),(1093,213860246224902),(1094,2878016356663167098884),(1095,11946664089),(1096,1139548160517644445),(1097,32988570296345),(1098,14295646361),(1099,1139545959749345458),(1100,53332622876701),(1101,136903627808937),(1102,14161477780),(1103,14295695507),(1104,1053962173263609884),(1105,9076770979996407218326),(1106,1121531561441165465),(1107,136905708183705),(1108,140754603188460),(1109,140754468642973),(1110,1013428677710069917),(1111,15772459181),(1112,140754200355032),(1113,32039854985043497655074822),(1114,2292179711696996176203606623911942),(1115,1507491),(1116,2535524053240387856297924787118086),(1117,1335444),(1118,140754200232105),(1119,101715094208552),(1120,954858789118541908),(1121,1532088),(1122,12550742169),(1123,139104060407956),(1124,1153060609606852781),(1125,12349284499),(1126,17047396505),(1127,9408839395470833500310),(1128,9408852906269715611798),(1129,97858682560534),(1130,990912329042010260),(1131,1153060609606951085),(1132,544992186539212836),(1133,549497985189953586),(1134,17114816636),(1135,1153061709319864540),(1136,9408979025752724644060),(1138,16980418733),(1139,1062952328209211555),(1140,128657491853384),(1141,463910896545333256),(1142,62126433837088),(1143,65289853292827638014066824),(1144,1126002723126517919),(1145,16845856892),(1146,1139529467410686109),(1147,140754603040999),(1148,102816283836540),(1150,1153061709118447831),(1152,170157136123450608812002193832766846582788),(1153,1148557009979646172),(1154,68725651243059),(1155,9482765981148183789652),(1156,468414498119122961),(1157,51682885672982),(1158,139653010940059),(1159,499958389490360388),(1161,9408947493956786544818),(1162,508966138500882449),(1163,544994935452770340),(1164,132506923606212),(1165,1108018015256764614),(1166,1148557009375551696),(1167,1139531116543770772),(1168,121506639339669),(1169,463926290177925156),(1170,4612172464368527048740),(1171,409607),(1172,4169401049959085973529),(1173,4990044740971051716564142931869744),(1174,37782916828106975730958372),(1176,16980418765),(1177,671063284660772881),(1179,544759510605645776477924524178),(1180,140204444491929),(1181,328785314934104084),(1183,3578997135614385790996),(1184,454914145604149268),(1185,454911396825079828),(1186,3837377677627759034388),(1187,3726679198787327729684),(1188,1121531561575383193),(1190,752158315597078564),(1191,4169450604949156732964),(1192,3579096243393221804052),(1193,486445391383535689),(1194,3726571092053158297625),(1195,508946892819038233),(1196,2072827),(1197,508960090381426720),(1198,4169432588350818648072),(1199,9408965510005369086167),(1201,309514329593235979306793279494),(1202,50583374045204),(1203,53330340872221),(1204,185272943902726),(1205,32988369068064),(1206,9445854497300731469977),(1207,62128916897821),(1208,62126433869856),(1209,463926292795432998),(1210,8449117752996987011141),(1211,23576488605839131337162756),(1212,67626139820052),(1213,77380587633873826204000376),(1214,255045572327589054522597621764),(1215,454910297112125460),(1216,972894630655230105),(1217,1728660),(1218,118761551593620),(1219,1157561451730042976),(1220,14698373267),(1221,139104999932013),(1222,1532052),(1223,563017030140657693),(1224,136904701575352),(1225,16711491732),(1226,9445872512250876231885),(1227,1148555359436816562),(1228,140203907670214),(1229,53332421566534),(1230,563009332217085981),(1233,102266259619984),(1234,140203907670182),(1235,4169450606599229481008),(1236,47834460635158),(1237,67626139820100),(1238,563000536661000252),(1239,14647039066893768007684),(1240,3837377677628765667349),(1241,50583374045252),(1242,9445818464105129156753),(1243,121510733242546),(1244,129207985799341),(1245,132506520682669),(1246,125908377247917),(1247,1148548761763111099),(1248,31435797966661147397750805),(1249,1153061708246114491),(1251,129205167079597),(1252,1153061708849979611),(1253,1058443780578132131),(1254,129205167079594),(1255,1126002723126616227),(1256,139104060407995),(1258,1080989263015518249),(1259,963872576986357768),(1260,51682885672985),(1261,77380661308244735987212448),(1262,563000536660934676),(1263,495453140528439334),(1264,12550865044),(1265,8191327264458147020934),(1266,8191345281055680061594),(1267,2550341651),(1269,9408924974859540627601),(1270,140754200354985),(1271,1130524467246309524),(1272,563003281681629204),(1273,140203505017030),(1274,3726571092053426774024),(1275,1139547611433148632),(1276,1876180),(1277,508966138500743213),(1278,270240719405555737),(1279,468399103009906696),(1280,4169450606598088400937),(1281,1117021365079736440),(1282,1153061709118619743),(1283,10469212181),(1285,122602056810528),(1286,16778748058),(1287,128657491853498),(1288,140754468700204),(1290,1139548708125474840),(1291,1507475),(1293,137455463973027),(1294,1053962173263740972),(1295,1139547611433148600),(1296,34156065550755547924938758),(1297,563005484933161020),(1299,16912646268),(1300,138552693194852),(1301,4169419070954866581540),(1303,1507349),(1304,2056340),(1305,1139531116745236628),(1306,9335119983066211024996),(1307,9335119983066211024940),(1308,140202431144114),(1309,4169292949822187536409),(1310,9445872512800632045688),(1311,140754200223928),(1312,56631627399209),(1313,123314344747336099095494722),(1314,4169419077551936348201),(1315,436895898602283028),(1317,123155771564057),(1318,2271892346101135253292025345753104),(1320,1080992568060772464),(1321,139103993372892),(1323,508965588745101348),(1324,4169450602749327966249),(1325,53330340872217),(1326,508960088233680921),(1327,1053962173263708200),(1328,119687825596956837415600194),(1329,1212563),(1330,11275501608),(1331,490942942623146004),(1332,1139548160047939757),(1334,6510207008),(1335,9224480020230516654214),(1336,1139541005369638956),(1337,222108798763110),(1338,62129386938416),(1339,1157565308946219104),(1340,141304223629408),(1342,136350717378708),(1343,92369178493049),(1344,2080916),(1345,2147688455),(1346,89070979162136),(1347,468400752277372933),(1348,76473007501146902212812829),(1349,486445941138989091),(1350,1139541013222342768),(1351,1139541012483776624),(1352,89070979162196),(1353,9445872513900143747292),(1354,563012080996155421),(1355,1135035763589218428),(1356,215511728996454),(1357,468400752277348360),(1358,247607956756579826726766428164),(1359,508939746261835801),(1360,6346436628219917738009),(1361,8412192734153678618640),(1362,6346157392399710912528),(1363,62129655578703),(1364,6174711875),(1365,6510313551),(1366,1053968771273293926),(1368,15033598048),(1369,3837251568591855493145),(1370,1157550456076796000),(1372,9298240005718412984492),(1374,563000536124063789),(1375,1143972585508798480),(1376,8449279890830245142589),(1377,68725584339012),(1378,220690126978818056),(1379,1765453937097515014),(1380,131953409015920),(1381,16107339888),(1382,2080947),(1383,468430989316923400),(1384,3837377677625946873861),(1385,179),(1386,102264782921769),(1387,436882152224006169),(1388,67076786634771),(1389,67076786659347),(1390,3837138962655836577800),(1391,5755861582041005129744),(1392,250093812170447533423001124868),(1393,8707340639333031444496),(1394,9445881518900375281886),(1395,3837386685926659637270),(1396,486447590608248900),(1397,6979969092),(1398,5922721126019228111402469926436868),(1399,14647093138680357363716),(1400,102261360074821),(1401,481942341511651369),(1402,1053968221517553861),(1403,563017030140862524),(1404,309515538334588147700911439878),(1405,125352446599209),(1406,137455464046739),(1407,1153060608667246805),(1408,549500184615862322),(1409,508939745993400345),(1411,1053965472738410592),(1412,68725584339004),(1413,3984965149814021595204),(1414,3984951634066867298345),(1415,47833453740054),(1416,5192928283521803164900276073914438),(1417,4612172464368527114300),(1418,77078097811945552831226054),(1419,14295720089),(1420,56631627194409),(1421,508963389520060457),(1422,262469585527588075253608267780),(1423,184665178854596613),(1424,8412706208291128754380),(1425,88520887820434),(1428,128654404575399),(1430,137451504246947),(1432,212947450041573385342862540804),(1433,16711639209),(1434,463922444504809545),(1435,17047158937),(1437,1153060609002873052),(1438,972894629849628806),(1440,8412688192240398573716),(1441,1148557009912266936),(1442,140204713124078),(1443,436896994557108244),(1444,1126035161202991282),(1445,436889298781020180),(1446,68725986951197),(1447,508960090381426717),(1448,508960089911664669),(1449,9445854497301537136824),(1450,508960090381090833),(1451,17181941996),(1452,4058752127208035762198),(1453,1876053),(1454,6862697761558454083632),(1455,1153060609606770901),(1456,140754468692181),(1457,4169459613798752452653),(1458,4169459609948582707241),(1459,633902378359595186569741991968),(1460,4058752127208774099017),(1462,463922444504834121),(1463,999917878962077719),(1464,990910679707459780),(1466,74356907868128918665101461),(1467,508960090515644448),(1468,16980418772),(1469,1148550411634393254),(1470,436896997510029337),(1471,68726725304412),(1472,4612172464368527310916),(1473,2535581002109046274650048324575238),(1474,463918595878494230),(1475,262472608284899501994368172038),(1476,53330340814865),(1477,2150175605558407404426253778157574),(1478,463918595274227737),(1479,68725584134173),(1480,68725987041340),(1482,140204444623017),(1483,140204444623032),(1484,1053962173935091798),(1486,9408960997608574730390),(1487,309512213530320783238754574342),(1490,1393938149156030701489274671420268841783050244),(1491,1126035161202704531),(1492,136904701427878),(1494,23576488637372024974606340),(1495,215510722273370),(1496,309519165997544756919495172102),(1497,15369183381),(1498,32644834507279763174400009),(1499,68726657876013),(1500,9445818464107209531561),(1501,53332622319625),(1502,1153061709118578919),(1503,1144053409278304469),(1505,508966138500227081),(1507,128658230165717),(1508,1139548160853246157),(1509,1139548160853123229),(1510,14610258206122643292166),(1511,486445941139071012),(1512,3984965149813551693844),(1513,68726658211900),(1514,563009333223923732),(1516,9335169526511678734456),(1518,1153061708850012379),(1519,140204713124024),(1520,1067448780742549666),(1521,8117540287063797284998),(1522,954857686586523697),(1523,1157562004975616044),(1524,1157562009539018864),(1525,117269937010192386619605008),(1526,2988723860298931699721),(1527,16980074650),(1529,1058469072567173276),(1530,117660093399126),(1531,4612194978516493901849),(1532,633902378359595186577796161735),(1534,2150185509078721673959301611405318),(1535,66498963701488990584733843),(1536,53332488560657),(1537,1153060609606901989),(1538,508967238280421393),(1539,486445391383437348),(1540,1117008714118381652),(1541,17047158930),(1542,139653681987788),(1544,1148555909394112725),(1545,463918595274252313),(1546,1144006671241764889),(1547,2040055),(1548,68726725173308),(1549,1153060609606901933),(1550,16175161573),(1551,1058448728716058778),(1552,139648849617045),(1553,1139548161390289069),(1554,76774906955189633609343124),(1555,217709677772806),(1556,17114816716),(1557,17181909208),(1558,1085497816955330684),(1559,17114816632),(1560,1153061708849987704),(1561,1531925),(1562,1085497817693896828),(1563,140203706343622),(1564,328785314934104086),(1565,563009333559402556),(1566,563005485268705340),(1567,14295720093),(1568,12349366420),(1569,1153060609606951147),(1570,130307900006578),(1571,59380608049219),(1572,120409074057373),(1573,201765618319366),(1574,148),(1576,120960574849172),(1577,563003285440069652),(1578,3984965149813551734804),(1579,4464598510128509558804),(1581,116004651442196),(1582,102806484885526),(1583,140754468946125),(1584,140204713124045),(1585,136903761911961),(1586,4612194980716322824228),(1587,131956697014313),(1588,125352446664809),(1589,3837341646082565283910),(1590,391853302507372569),(1591,563009333559263261),(1592,1153060607123480733),(1593,131956697145449),(1594,1139539363417989216),(1595,9777071615334374490116),(1596,3837251556495415623705),(1597,140204713058524),(1598,12349317273),(1600,9150666049826107293801),(1601,128657491853496),(1602,1148553160681996466),(1603,2150175605558407404426253778132998),(1604,609131789255725619103550439576),(1605,27490341003283),(1606,74962293214232306752635000),(1608,1062978170289602773),(1609,76776124683528066783871133),(1610,508967237542551593),(1611,140754602025055),(1612,9408970009756571443397),(1613,140203907670230),(1614,9150639026582633226360),(1615,1153054011731837073),(1616,1053967671761666148),(1618,76473192162267170082062360),(1619,75566940483363176556175494),(1620,140754468831419),(1621,1116981778298609784),(1622,17047036057),(1623,76776124724066510945616045),(1624,4464575992130372706340),(1625,14361993223),(1626,118780872923781789446062112),(1627,309508586679029915514709450758),(1628,53329334181917),(1629,702618172557680668),(1630,9372085528807870251165),(1631,3542126161066989912073),(1632,17047691417),(1633,31435650401693764931584017),(1634,20771682447852075387847992645631098924),(1635,1139533865254944864),(1636,963859390968012886),(1637,8264871014483444801632),(1638,215511796146282),(1639,53332622581777),(1640,24741763350557),(1641,4169419064355917733913),(1642,7969822186296669536391),(1643,2023572),(1644,774674666949746732),(1645,1026915278745280556),(1646,3837377684775725506565),(1647,14646840908510499323908),(1648,1053962173263659080),(1649,9335119974269178150956),(1650,76473450488741795449864232),(1651,139104731414715),(1652,136354877743145),(1653,8153947324870419882025),(1654,16711639193),(1655,4169419070954866581545),(1656,1212536),(1657,1026913634041495580),(1658,67103352950392209443446825),(1659,16711852185),(1660,16711393433),(1661,139104932995301),(1662,631424987049868290976283099222),(1663,76473450488741795987030100),(1664,1153058410315055257),(1665,3837377677628564643910),(1666,4169419070955336572998),(1667,1745049),(1668,15302287460),(1669,626473226818885799869377036422),(1670,76472675639914607999221804),(1671,136351791128696),(1672,116559575195732),(1673,436899744678412305),(1674,11342651420),(1675,4464566979983315640356),(1676,508962289740226605),(1677,136350784495736),(1678,828751402348257308),(1679,136903493230745),(1680,4464612024227000295492),(1681,123156644962400),(1682,32988368994321),(1683,1144051211059798100),(1684,9335178533710396555421),(1685,139650326011932),(1686,6899537200461755523101),(1687,2080952),(1688,12949911596012417368068),(1689,1139548159443837101),(1696,140754468700347),(1697,1139548160047816861),(1698,102816686514200),(1699,36573990994972750305894436),(1700,454903697559068680),(1701,26391299227677),(1702,4464598510128509558820),(1703,98417834737708),(1708,563017030409297997),(1709,563017030812082268),(1710,4464440855001540362265),(1711,779209057399644184),(1714,116559776088108),(1718,12349276184),(1719,1116958685332807721),(1720,60480119693379),(1721,837762449692139581),(1722,125352446599271),(1723,454910297112158237),(1724,508967238012543021),(1725,9445872513899808170189),(1727,562996687833366573),(1728,454903697559068697),(1729,76473302901284455144849452),(1730,75566719230548173708026028),(1731,75566719230548173708025901),(1732,1153060609002528941),(1733,8855139785650119508053),(1734,136347495235608),(1737,32988570296337),(1738,62126433738769),(1739,4464620998986635198472),(1740,92367097831431),(1742,2292179711696737701078854317309958),(1744,136351991537689),(1746,4612154448320548937796),(1748,57181517660167),(1749,959355791273533464),(1750,116558500888616),(1751,138548666146840),(1752,125902470742076),(1753,9445872508950931505176),(1754,14295916701),(1755,990910679572783252),(1756,120960776315028),(1757,32988100534289),(1758,76473708761183671857864824),(1759,12349317204),(1760,51133398310982),(1761,391858252255797267),(1762,463910896545333273),(1763,72543851184605551374762012),(1764,1080981019430133872),(1765,9187451444438664528022),(1766,495454789863006278),(1767,490951190235635782),(1768,9261319493223376789691),(1769,1008923425392205920),(1770,123315045777652445849600045),(1771,1010196855010560369844457848877),(1772,5071211534515746555492944578134168),(1773,77380587638373576601141332),(1774,69521130536906402029600793),(1775,626473226597632971122566332603),(1776,1080956272834355240),(1777,69521278327094453767815212),(1778,89070643503128),(1779,118781463224089149433757700),(1780,138549807751292),(1781,131953744617584),(1782,131952737984624),(1783,12349308956),(1784,1153060609002873019),(1785,138550947848237),(1786,138550948757565),(1788,76473450488741795449765916)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f42054c2750ec5 0x30462b810517da 0x210c268857104ca 0x350c2988da1106a) (w 0x94c6248c45181a 0x21244ac87ff0f3a 0xc42384fd008a 0x50666987de827f)) (q (w 0xa54149813f0101 0x25a41a2413f802a 0x2f4462a8571056a 0x1344093807d00fe) (w 0x20d42308843181a 0x32bc299853d03ca 0x94c13f8c4514d2 0xa243ce878117de))) (q (q (w 0x211c09f87430196 0x256437e87ff0df6 0x2bc04085ed09fa 0xa4c02280031092) (w 0x5043b140cb802a 0x14f441a87811666 0x31246228c0d1a86 0x21244ac879d04a6)) (q (w 0xc3a180450006 0xd9c2da83ae824f 0x243405b8c0d1186 0x2fbc1298c450a7a) (w 0x49c144879d0f02 0x305c30b861517d2 0x207c07e80150196 0x11400188490102)))) (q (q (q (w 0x2f43ce4015815e 0xc4248c1706de 0x32c00a8397008a 0x155c5fc89988007) (w 0x112200ac60f1162 0xa9c4cc40458d42 0x148441740818d7e 0x2092057ca8d146a)) (q (w 0x376205ecb070a42 0x180a065c36708b2 0x14c46bd41278aae 0x5065bd883a827f) (w 0x1f6a0a6c1a50331 0x14f4671419996a2 0x14242f541ed8ed6 0x83630588d68417))) (q (q (w 0x2a3c51b85210ef5 0x2c22386f88447 0x34c4224424b8012 0xcc01b81d88523) (w 0xc963c584a883b3 0x1c9a193c86117a9 0x324c2f84367851a 0x20321b9cbcb0be6)) (q (w 0x23421d4c003187e 0x3bc40d8c09076e 0x1d4a1d7c80d01d2 0x9d46df4401987e) (w 0x111e30887a6882f 0x118e60b861116a5 0x15541238c8d13d5 0x1bd42ff8bdd0af2))))) (q (q (q (q (w 0x13e61db8b14895f 0x78a1d4c3a90f31 0xc4c10782130326 0x14442f585e50d96) (w 0x105c200455d976e 0x19aa200c0030f32 0xea220bca5b05f2 0x171c47043a98802)) (q (w 0x15e6183868a8803 0x201a32cc3cf0aa5 0xb32336c80f0a2a 0x2c3a337c99912be) (w 0x120c04b81d7036a 0x8fc2ac857500fa 0x1e6422784510c06 0x129c40d8af5058e))) (q (q (w 0x20e425785ad0946 0x32741d786f50cde 0xc40687db183a 0x30746088827130e) (w 0x31bc001880d107e 0x59c4b8877d0512 0x211442d877d0512 0x112204bc3a90e7e)) (q (w 0xe82228c39f0b8a 0x18c4257c62906ba 0x19bc02381028cdf 0x33f41638b8d0376) (w 0x59c3df87f70de6 0x30bc0018827075e 0xebe39f87db004e 0x20e464d8453024d)))) (q (q (q (w 0x20fc4138987075e 0xea439f828918de 0x25c418877d0a2a 0xa2454f4097908a) (w 0x1df439f8097024f 0x1e9c41440978752 0x19be12985a2875f 0x372413346918ba6)) (q (w 0x2e544058275042a 0x1cda365c0970006 0x2a7a223c733088e 0x118c3ba46cd851a) (w 0xc13a86cd0ee2 0x203c3fc83ae88c7 0xebe001844708c6 0x1d04392828b0669))) (q (q (w 0x118e2518776888f 0x1daa366c4fd0a12 0x1b6e146833517ee 0x1b6c3bf82890669) (w 0x25c36583af088e 0x116c11f40978752 0x2f642aa8ae50afe 0x16b42f984210dae)) (q (w 0x8fe30586f50b8e 0xebe2008c1d0dad 0x111e2f78dbd0cb1 0x2f6448e8555013d) (w 0x111c21984210dae 0x25ea04fc60b0b8e 0xebc04f44479886 0x3e423080fd047e)))))) (q (q (q (q (q (w 0x27e001880d107e 0x171c30684290be5 0x209a07cc003101a 0x27c14480f9066a) (w 0x25c1d4877d0e7e 0x3e630481c4813f 0x71629587ef0801 0x25e04b80f9013d)) (q (w 0x30c204fc3b91855 0xb1c07783a30886 0x1d5416689990eb6 0x1d74307874d013e) (w 0x1d7c60b80030ea6 0x1c8c3a282891542 0x2d9a04bc3a9012e 0x19207cc33f0766))) (q (q (w 0x1962e38c1704a6 0x128211fc09d0311 0x90465343a995ea 0xebe2e98253131a) (w 0x1e644c68b2d0e95 0x116e60d897a8767 0x25a2bfc3b713b5 0x30bc001880d0766)) (q (w 0x64e0c986288767 0x1e6232cc0ef01fd 0x1d4c365c3b31666 0x305c2dc46db8006) (w 0x1d2e5d8899c8dcf 0x94c4c689cf194d 0xecc36d8c17012e 0x25e36585d30d86)))) (q (q (q (w 0x1e621d9c60f1855 0x174c47e4097812e 0xa64117866a8d97 0x2d6236dc28b02ea) (w 0x2dec40482c70996 0x9c42a782cd036a 0x18d403086490d62 0x40c11780170c8e)) (q (w 0x1b743f0829901fe 0x200c077880b0f52 0xc3434547518006 0x17ac2f284990b8a) (w 0x201c33684bf090e 0x16c2d5880913f2 0x2edc12987a90fc2 0x59c3998771101e))) (q (q (w 0xa2c3658bb70ea2 0xc402880f0ee2 0x157202dc0030f1a 0x19b64b88ac70cce) (w 0x1f8436d805b17ca 0x1dc414587a90dba 0x16e04b8003101e 0x2f94336c28b0cd9)) (q (w 0x1b6c40286131016 0x1dc43d486dd0fc2 0xc407805b0006 0x11f40ad823e80b7) (w 0x114c1b088cf0afe 0x173c47e423f876e 0x16b4456823f0ede 0x8fe1db845306c2))))) (q (q (q (q (w 0x1141cf457f81fa 0x1cd439780ef0c96 0x5c0618900808b 0x40c1cf829f0656) (w 0x18c07783a101fe 0x171449380450826 0x17942f5858d0b16 0xd6c198839e80c7)) (q (w 0x1cd456f80ef0b8a 0xcc45c78ae28663 0x18c27e85150a32 0x3494031cbb708c2) (w 0x2e140de46cb987e 0x9c4069800506ba 0x223432486530cca 0x5c31886470262))) (q (q (w 0x8bc07f810300c6 0x1b243c480ef0532 0xc365878f0f06 0x146460c8044800b) (w 0x1af45db833105ca 0x18e2c58450808b 0x6f61ad83d5073d 0x18c2f385e51baa)) (q (w 0xcc632586350d42 0x1b243c4845181de 0x11461f878f0f06 0x140b3817108c2) (w 0xa640448858800b 0x30fc3b240898206 0x59c365c7250ccb 0x1dcc07780890ea3)))) (q (q (q (w 0x158400286c50eda 0x1dbe4378724800b 0x1e9e146878b84a6 0x19b23f7cdf50516) (w 0x1e0c36487890462 0x114440c466d8f2e 0x8bc37787bb0fe6 0x112228c2990462)) (q (w 0x59c230866d187e 0x116230845102e2 0x17945d88b8f0f15 0x1d9432586a100c6) (w 0x1db43b386c50532 0x1dcc077816d0ea2 0x1fbc00280450ef6 0x1602d857f08c2))) (q (q (w 0x114614f82a10741 0xcc4195832d0745 0xb1c0dd84ae8663 0xb340da8b7b1076) (w 0x191c030864904e2 0x210411780170c62 0x25c414c810301fe 0x3bc37b87c30ff6)) (q (w 0x30fc3cd4061903a 0x1840b38741095f 0xa2461f874080c3 0x8fc030857f9bea) (w 0x143bf805b01fa 0x6d40dd8140800b 0x1e0c3c486da80c3 0x16b454186910f22))))))) (q (q (q (q (q (q (w 0x30fc3c8414186c2 0x19b60ba8a4b047f 0x174c50247518282 0x296c3358765199e) (w 0x1e263b687670d8a 0x1e24348c6911be9 0xd842d687510eea 0x34923a8c00500b6)) (q (w 0x3bc198417182e2 0xcc63d886e51026 0xa7c15088510f59 0x5d45368a830db6) (w 0x222198c1710662 0x1dcc3ba80ef02ea 0x1e2619886c50eda 0x1d9c3b684170ee9))) (q (q (w 0x105e19887890d8a 0x1402d87510fde 0x1e6c46e866e8ea3 0x1823c4c3610b5a) (w 0x30c1388627059a 0x12bc00b87410c92 0x5c408180ff0c8e 0x210437b87c30ff6)) (q (w 0x1e2440e80ef12e2 0x1dfc414857f02ea 0x1602d80050ea2 0x6540c880590421) (w 0x189c45c8dd504e2 0x191c31a8b8f0c92 0x1fcc6e380170186 0x25c408180ff0f76)))) (q (q (q (w 0x1572030c1711506 0x1af432386670462 0x59c39e872f0e52 0x3a40b888ad00c2) (w 0xedc1b08453119e 0x312c2a740618c26 0x22141674171865e 0x5020cac5ad074e)) (q (w 0x14030866d00c2 0x1d2c552406180b6 0x1b140b38b8f0532 0x14040b6876d0ece) (w 0x50445687248283 0xd8430983b70ef6 0x233c0ca83b48283 0x1d9466785d30886))) (q (q (w 0xa64044866b01d2 0x18843ba856102ea 0x1b143b3876d0282 0x25c00285b100c2) (w 0x1a4402d83610b5a 0x18602d85ad06c2 0xa2c19886130089 0x116030800500b6)) (q (w 0x179c28781bd1549 0x192c35080630bca 0x184c3bd816d0a02 0x1db4362841708c2) (w 0x1143f7877301de 0x116002805b00c2 0x168a02dc313041d 0x12c2030c3610b5a))))) (q (q (q (q (w 0x1dda031c2c70996 0x3782044cbd3176e 0x145449241418452 0x13640cac1ab02db) (w 0x321464c85a2837b 0xd466a42118726 0xcc62d584ba8627 0x105e12985af1a15)) (q (w 0x192c14f86a10fc5 0x162c2e180911166 0x22042378a6d0612 0x2a0c5c785eb0bce) (w 0x5d4146840b14b6 0xb2c0dc8050895f 0x9c41ae885105aa 0x114400b864901a6))) (q (q (w 0x112c07780ff0206 0x191c23784af0006 0x18c4329863b0cfe 0x29b4541864b0d42) (w 0x2632069c17508d6 0x3c403c42cb81ba 0x1e61aa890b073a 0x2d0a228c3b90599)) (q (w 0xc39044b1878e 0x2f7a2bfc8110abb 0x5bc6a5465384ee 0x19b62a68dcc8ccf) (w 0x329233fcc3f0dfd 0x373c28e46918842 0x1d2e2f285e70622 0xd842d1825517c5)))) (q (q (q (w 0x21ec40347518b5e 0x3e60ba80f88f13 0x356a3f1c6770d25 0xa3c2f547ef8b86) (w 0x26ca409c5110fe3 0x2136201882d8562 0x36c2436c5d51ba1 0x175c33748858816)) (q (w 0x2cc140466f86c6 0x2d6464b83a2911b 0x133c63c48ad81de 0xe9e1d382cc9173) (w 0x22c6458837f0b45 0x211a0e2c1c51855 0x25c408881f013e 0x166416c48c38006))) (q (q (w 0xa94154838c919f 0x23461808011001e 0x2c608380b11645 0x2a544598b831b25) (w 0x9c2083c501171e 0x171c48140f381e6 0x2c745fe8da491af 0x1b5a1adc35d06b6)) (q (w 0x111e51e84470b92 0xcec313804305bd 0x5560aa88b30c8e 0x321246ec40b1025) (w 0x3c40aa48e18b56 0x1644247848d04e2 0x6e416380631336 0x26bc355415589c6)))))) (q (q (q (q (q (w 0x132c16388ac91c7 0x14242698498915b 0x23f665f81d091f7 0x23fe2f38dd70bc9) (w 0x24062d880970e31 0x15e241ccc171071 0x17ac2b885c508ce 0x119e28885010bca)) (q (w 0x21bc11082570d7d 0x1afa2bcc0031012 0x240e132825704aa 0x15e62bc871901be) (w 0x37c40480030e31 0x1454589491181ca 0x16b42ff491d8516 0x172c2e48aac924b))) (q (q (w 0x10742948aac925f 0x148455649358be2 0x180a49ec5f1083a 0x300c556487390e6) (w 0x24be216841d125e 0x28024a5cddf1559 0xfdc2f1495f8a22 0xb2c35f43f78b8a)) (q (w 0x15e439d4961965a 0x4fc49e8c7a92d3 0x256c3eb413f8c1a 0x237a49ec73b02de) (w 0x94c5a4497b8c16 0x16c441e85d31072 0x59c61c499f8f2a 0x1c6448087d701de)))) (q (q (q (w 0x240640b883d1272 0x25c0778c390fad 0x2404411816f102e 0x1cec4cf85b1107a) (w 0x229c38c8795187e 0x1e523ebc5b11072 0x2024001871919da 0xa3408347d78fae)) (q (w 0x20e6233896a902f 0x20f42e989610089 0x1e5412988710e32 0x1e52480c1c70bb6) (w 0x9cc4ee80c113c2 0x202400184110e32 0x2772480c28d1202 0x38c40489618822))) (q (q (w 0x1a1c14689030182 0x1a1e3eb87951202 0x1a1c39d89111319 0x317c49a46878f2a) (w 0x1de441e860d1a82 0x17342bc873b0512 0x15e63ca86871076 0x20dc1f9893d1045)) (q (w 0x17342bc883d041a 0x836343883b0f2a 0x83421c84251bc5 0x1e54343883b03ea) (w 0x15e631e86b0841b 0x1ac63bc828912d1 0x2cb4094420d841a 0x14f42948aad11f2))))) (q (q (q (q (w 0x1bb410689d10d62 0x1a1c41d85cd04a6 0x7bc35f41298f2a 0x2ab448180dd04fe) (w 0x173412984210866 0x8363ca86871076 0x1ac63bc896f106d 0x79c358860b1079)) (q (w 0x20ec3ca820d1a82 0x9fc06e86bf0d0e 0x20ec3ca85cd04a6 0x2634488873b0d0e) (w 0x5bc4b446b18f2a 0x208c306883c8d7f 0x20ec1068d410d62 0x252a106c7950d0e))) (q (q (w 0x317c2f8892f083a 0x1734306813f1a82 0x20f43ca86871076 0x23b4462875a827f) (w 0xc38c81290f2a 0x208c35f820d1012 0x26dc5564129827e 0x31ec62f85f10a42)) (q (w 0x20f409488370c16 0x94c343883b0b9a 0xeec1c741298f2a 0x1824316413f86c2) (w 0x101c33a8a98841b 0x1a1e1fb85010bd6 0x3412c827d0501 0x31140f88300801b)))) (q (q (q (w 0x2c448827f1892 0x9cc18941f180ea 0x92c4b5431381c6 0x2b4c60f424b8d8e) (w 0x52412583011346 0x36dc21b84350846 0x44c36181630316 0xcc01a80e30626)) (q (w 0x52603a807300de 0x62c125c0df1899 0x1b8a189c07300de 0x10142218965075a) (w 0x30406f86b71132 0xcc01a83130226 0x52436f87a10072 0x2542089c00b0012))) (q (q (w 0xe3a0a4c9d901de 0x11941cf83531522 0x52407f86b71182 0x2c00480ef168e) (w 0xfcc03a807300de 0xc4e2d686fc8293 0x10d601c80351146 0x10d4232c0030dbd)) (q (w 0x15a2358c00b0012 0x1bc0c646bf8a12 0x1e12363c11300e6 0xc0238cc00b0012) (w 0x18842aa8157063a 0xe5435686010c0e 0x102c20186b71182 0x16c403a806f0df2)))))))) (q (q (q (q (q (q (q (w 0x304039845d0d8e 0xfcc35886e30292 0x243d081131bca 0x4b45f7473b8016) (w 0x19a3adc0730012 0x17d419183010a52 0x1c6439d875b02ae 0x3041f9806f0d8e)) (q (w 0x379435886e30292 0x2c00487a10226 0x19c46a846480cf 0x1b8c0a480c107e6) (w 0x1e840898de50d62 0x1be2033c00b0012 0x27bc36f840312b2 0xc061f9800b0012))) (q (q (w 0x19c2cc838f08c9 0x1b8c0a480c10602 0x243d083f30d62 0x19e00581131bca) (w 0x2c08980031bc9 0x28cc0f8875a8293 0x268c56980d30df2 0x22c03a807300de)) (q (w 0x40c235846f088a 0x3bc0a488c102ea 0x1e8403a807300de 0x2c0898de50012) (w 0xf8c0a840d380ce 0xec20a4c90d08be 0x1cc0a485ad1306 0x11ac0b486b702c6)))) (q (q (q (w 0xe401a83ad0886 0x1e840898de500ce 0x34c37180090016 0x259454886b681a7) (w 0x3040058009168e 0x2dd462d86de8293 0x2c01a80091146 0x1b8c18980c10072)) (q (w 0x379400487a10292 0x19e033800b0226 0x19e0338a3101a5 0x34e48b80250931) (w 0x44e03385b1025d 0x379400481750f41 0x1ad4132412f8016 0x30a42d680ca8293))) (q (q (w 0xe400580090d5a 0x54608986e305e6 0x5441c383e30291 0x19c1b08039006a) (w 0x5220a8c1130dc6 0xfcc1c3846b0886 0x39461f89368293 0x31ec37c88810d6e)) (q (w 0x110c22f8b770de2 0xe401a8313076a 0x2c00487a100e6 0xe401a814906c2) (w 0xd840978de50f42 0x44c37180670daa 0x634005800902a2 0xed2089c07300de))))) (q (q (q (q (w 0x44c1e8412f8b5a 0x341c089c0670b62 0x1adc12581128293 0x1b8a0a8c0090016) (w 0xd41a98355025e 0x260c1da412f8072 0xf2c01c80350b5a 0x110c09783770182)) (q (w 0x19c2d8862d1132 0x1e840a884050226 0x2c00481490dbe 0x214c65b86c280cf) (w 0x170c15882ad0a3a 0x2b4c4d68b090bd6 0x205c146887f0822 0x1aec36786d90052))) (q (q (w 0x1bb2014c6d50006 0x2d6c37581a10662 0x1b0c36a8039006e 0x19c0c1811104e6) (w 0x1adc5428033006a 0x1ab400186bb0052 0x2592014c00b0012 0x18342f983f3023a)) (q (w 0x2403386ad12b2 0xa601486f90016 0xefc1d684530df9 0xa437180030d76) (w 0xa60338039006a 0xa446083b70869 0x19c037807500e6 0x44e0b388d280cf)))) (q (q (q (w 0x21bc460411d8d6e 0x474037807500e6 0x3bc569800b0012 0x19e01480670dc6) (w 0x23040338b170d75 0x1bc03a80730052 0xa600580090f0a 0x2e72033c3fb0ac9)) (q (w 0xa437a8039006a 0xe401b8ba8823b 0x1aea01bc0290dea 0x1bd400186ad1272) (w 0x2c00486df0052 0xa404b86ac825f 0x7620a4c00b0012 0x1aec01486f504f2))) (q (q (w 0x38c1ca41518292 0x7665be8148831b 0x7c6005800908c9 0x4a2125c4ab059d) (w 0x12d409442cf8aae 0xc4e25d81288603 0x4a2191c4b70251 0x12f409443318972)) (q (w 0x70e25581c2875b 0x4a21e5c5a70251 0x16ac09444358b5e 0x117e2ad8128888b) (w 0x4a20dfc1bf0251 0x266409444659256 0x12de4cb8128896b 0x4a225cc4ab0c09)))))) (q (q (q (q (q (w 0x89409444bb93e6 0x12f64c88128844b 0x4a22abcbbd0251 0x904094455b93da) (w 0x14fe29f81288483 0x4a22d3cc370251 0x23dc09445ab9936 0x157e2af81288b5f)) (q (w 0x4a2302c4ab19d1 0x246c09440998132 0x1ac62558ddc8c5b 0x4a200ac0150251) (w 0x269409443af875e 0x105e20b81288d6b 0x4a235dc8e10251 0x1d4409446c39162))) (q (q (w 0x12ae255885e8d8f 0x1bd201bc0370251 0x9dc38441298052 0x305c01b8c130b76) (w 0x47439581290c22 0x1a3400580090d5a 0xde00580090d46 0x1ab460b861112d9)) (q (w 0x71c0a4812f0e12 0x4a40058009006e 0xf240f88708806f 0x2c00480370786) (w 0x1b9c09440378252 0x7c4384812904ee 0x1e6208ec0090016 0xf041d8835300e2)))) (q (q (q (w 0xa460b8039006a 0x1da400187090252 0x2c00480370f42 0xd413b81168053) (w 0xdda038c1290066 0xdc3d084030182 0x45e00580090ed2 0x16d4088816312b5)) (q (w 0x1cac1aa811700e2 0x1da400984030052 0x1ab438486090c1e 0x230408e868d0006) (w 0x1cc0378033006a 0xdc3d0812900ea 0x21ba014c00b0012 0x2414686b715a6))) (q (q (w 0xf1c477406f8016 0x5bc0ba86b70e12 0x4a4019803502c6 0x2c00480370f42) (w 0x8d403782990067 0x2c00486a30052 0xd41dc8dca80df 0x1ab201ac1290072)) (q (w 0x2c00480130c1e 0x76438440718252 0x1c40378769041a 0x1cac01b87a10252) (w 0x2c0048029006a 0x2d9c2a58c9480e3 0xcc3568c1712b2 0x1c401486a30252))))) (q (q (q (q (w 0x2401b87a1067e 0x1bc3b440338016 0xce00580090066 0x12d460988750e11) (w 0x4a401c86ad182e 0xa401a872b0d46 0x2c019801300e2 0x2c004868d0012)) (q (w 0x240e381508013 0x2e3f383b08013 0x1adc014c1670cb1 0x1b7c27c872b0182) (w 0xa9c2cd87090006 0x1c2400186df01ca 0x39436f40338d5a 0x1caa01ac7090006))) (q (q (w 0x59c65385ad0cb2 0xbc461480350d6e 0x1b7c01980c10d5a 0xce00487090006) (w 0x99439580c1168d 0x283c5698ce70b5a 0xbec17e8c7505de 0xc36f82a905e2)) (q (w 0x2d1c39540358012 0x2a442d687a10d6e 0x1eac67380c10066 0x1ab407e82a90f0a) (w 0xde00480030dbe 0xd601b80350d59 0xbf417882fb0615 0xcc3d040378012)))) (q (q (q (w 0xdc54886b7095e 0x1da2019c00301fa 0x1c22019c033006a 0xda201ac0331a0e) (w 0x6fc1984037899a 0x1be0d58d4c8073 0x1c618f842514a1 0x1f2039c4ab0889)) (q (w 0x2411e40758012 0x44600489e280fb 0x1ee208bc00905e1 0x24154411d8012) (w 0x4be00482fc8253 0xa920a4c00905f5 0x243d741518012 0x7c60048a6e83b3))) (q (q (w 0x2f8a106c0091679 0x24653423d8012 0x14e0048052854b 0x36a154c0090f55) (w 0x241d740db8012 0xbc6004841685df 0x2942004c0090d8d 0x294217dc4330842)) (q (w 0x168a17ec31f07d2 0x1502185c361086a 0xb2c009436983ea 0x4fe071813e875f) (w 0x9e438d80971085 0x25da1d8c1c70b62 0x596082810102ca 0x17c462f84210179))))))) (q (q (q (q (q (q (w 0x20a44158a7918f6 0x20ac2e380bd904a 0x1c5400188051052 0x105e1448970878f) (w 0x201227cc7371496 0x13e438a8003047e 0x374a1e3c3c70e2a 0x17344c68541965a)) (q (w 0x1dd438a8003100a 0x348c3c88829078e 0xc4258804878f 0x17c22dac71504f6) (w 0x196627e850d14ee 0xb5c2a8801b11c5 0x744579849f0116 0x8a453c85711af2))) (q (q (w 0x16d2346c1ab09b2 0x1e442d883c70666 0x1b1e16785fc8d6f 0x2fcc21e854307c6) (w 0x15846c246cf888a 0x17c462f86cf017a 0x1b3e41485cd1a82 0x1b3c53c8aa10d19)) (q (w 0x8a40fa86591246 0xf1c3ab81ab0922 0xa2441487910b9a 0x196641586b70e6e) (w 0x1a3639b8a4b19a1 0x19664148659198d 0x16c407e85b509f1 0x20a42e38791017a)))) (q (q (q (w 0x1c5205ec3c70cb2 0x1e4412980bd112a 0x1e4205ec82b0cb2 0x256406b87a1165a) (w 0x201400187151052 0x1e444c680bd0eea 0x29fa05ec791162e 0x41227cc0bd078e)) (q (w 0x13e406080e51496 0x1c54001804b100a 0xf1c3ab87d3017a 0xf1e0e38096817b) (w 0x209c415806510a9 0x2bd2032c829017a 0x27d205eca390d76 0x254c25e44f98096))) (q (q (w 0x12f4631855e8b6b 0x196614585e4897b 0x1f4a35bc4131579 0x1cdc20880c11282) (w 0x2ac4071880501be 0x2ecc41046cf80ca 0x2bba367cab10d9e 0x2a543e080250822)) (q (w 0x162424c849b0bd6 0x20e2012c4d10bca 0x8b426f828b0006 0xae43f183448dab) (w 0x6fc35a46d9860a 0x1dd411f868c8d6b 0x1b3c38a8003100a 0x1c5403285db008a))))) (q (q (q (q (w 0x150211fc82b0d9e 0x201411f898d0ba6 0x150641587910006 0x1e442a088c50e29) (w 0x2c2466285e68a83 0x26b415882ad0bd6 0x7d43f487b10fa6 0x10442b08065047e)) (q (w 0x194146880500ca 0x201400187148d1b 0x1cdc06f8ab08d9f 0x205a346c6cf0d1a) (w 0x1943f487b10dca 0x2632032c68d104a 0x19439b809b1996 0xc38a823f0f22))) (q (q (w 0xb4c5204065900a 0x1f4a11fc8d911d6 0x39438a8a4b1276 0x1942a0875701c6) (w 0x3032032cab10182 0x10cc21083851232 0xe1660b89f71676 0x150619d840708dd)) (q (w 0x11bc2358091170d 0x114622885b68d1b 0x12b2367cbe51015 0x15ba371c32b065e) (w 0x1b961978329046a 0x163c37146eb899a 0x168a378c39d0ddb 0x18443ff40b98172)))) (q (q (q (w 0x100c55546f58fee 0xb7a37ac6f500ca 0x2a9a37cc4e30096 0x3c33846fd89ba) (w 0x184403247158022 0x185e30b80648c23 0x1921e1c3c300c9 0x183403243bd877a)) (q (w 0x186630c80648c1b 0x1921e4c3c900c9 0xf1403244298852 0x186e30d8064878b) (w 0x192238c47100c9 0x61403244318862 0x60e0c18064830b 0x192215c42b00c9))) (q (q (w 0x10b403246138c26 0x10be2178064885b 0x192213c42700c9 0x11d4032434b8696) (w 0x114e229806488eb 0x192227c44f00c9 0x11dc032445788ae 0x115622a806488ef)) (q (w 0x192239c47300c9 0x11e4032434f869e 0xefe1df806488f3 0x1921dbc3b700c9) (w 0x106c032447b88f6 0x107620e80648837 0x19220fc41f00c9 0x5fc032444d889a)))))) (q (q (q (q (q (w 0x5f60be806482ff 0x1920c3c18700c9 0x1204032447d88fa 0x120e24180648903) (w 0x19223fc47f00c9 0x118422e4065890a 0x1216230862088bb 0xf3a30fc4610c3d)) (q (w 0x118421d43cf88c2 0x10f6230843c8877 0x62a21fc461087d 0x11841e8418b88c2) (w 0x1186214885687a3 0x2b5a0e2c6150389 0x7141c246218516 0xe1617983a8838b))) (q (q (w 0x92022c1c70089 0xfcc55540258a12 0x1c6621485f28753 0x1db239bc4530bf9) (w 0x1fca39dc23111ca 0x1bf43f947518a42 0xc6627e83190eaf 0xcac19484d71a05)) (q (w 0x171c18c85f08eb7 0x1f843ad8aa30ffe 0x1ac17182e70f96 0x137453a431985d2) (w 0xc6430587f30e76 0x1ac3f0875b1546 0x1f2c17482e705c6 0xea42fa43198ffe)))) (q (q (q (w 0x18343f986fd09fa 0x1ffc2e387cb0c16 0x1c5429087568753 0x17c42f984fd0842) (w 0x1f2c18c83a918be 0x1d4218cc7ff0b8e 0x108438687151252 0xea61958cf70852)) (q (w 0x11142e380150b55 0xcac1948d04802b 0x1bf45bc8aa28dfb 0xea43f080150fe6) (w 0x18242ad85f10e9e 0xb8c0358c6111ae 0x171c3e582e905ce 0xc38643a98ffe))) (q (q (w 0xea418c87f68dfb 0xcb43768b348633 0x1bb63f283a98996 0xcac378473b8632) (w 0x1cec3e546f1865a 0x1fb426087ca8e77 0x9d45ef87fe8ea3 0x1fdc18c84c90e9e)) (q (w 0x33ec3fb47578e76 0x1d443ab87f30e76 0x121c371473b8632 0x1f9439d86f08ea3) (w 0x133c3e5473b8632 0x185451f47578632 0x27c3f047698e76 0x1da413b870d0006))))) (q (q (q (q (w 0x1da63fb873b0c2a 0x1d5c3b486e50fe5 0x10043f946e58e9e 0x1ffc1f986eb1546) (w 0xca43718469090e 0xb9c171806b065a 0x1b9418c875705d2 0x193c397406b8e9e)) (q (w 0x29b42b6816f0e1a 0x114c300406b80d6 0x171c2d6860d05c7 0x1ae035873b0ffe) (w 0xb9e2d6845315c9 0x11f2174c6171855 0x1aea04ec481013a 0x106c338871504aa))) (q (q (w 0xe441c680dd084e 0xcbc19486be8633 0x1fda200c06b0ff6 0x138426e874f0ab6) (w 0xf0c45e456d8f96 0x131426487f70e9e 0x10043f644c98ada 0xc62200c7f30992)) (q (w 0x216c2b443198556 0x1326264832f0652 0x1ffa200c7f30802 0xb341d4c3a9096a) (w 0xedc3fb87e50f96 0x1ffa2b6c4010786 0xe7416d83530632 0xc66196832b0652)))) (q (q (q (w 0x11f61a5842708f9 0x1fda327c4bf0ea1 0x5640c446e39856 0x2741f880e301ca) (w 0xd8c20d8481071e 0x16b437646e58ba2 0x1b9438a8ae5088a 0x15b4371847d0ffe)) (q (w 0x12ca200c7cb0802 0x19c40da81bf0996 0x83407180dd00aa 0x26ea02ac32f0656) (w 0x1ffc227800515ea 0x1ac20082730e1a 0x1f92002cc1d038e 0x6fe1db83a70752))) (q (q (w 0x10040df800500a9 0xb3437884b4800b 0x138c3ff84530fca 0x1620080050e9e) (w 0x1563fb83c30dc5 0xb6a002c7cb000a 0xcbc195832912ea 0x1426487f2837f)) (q (w 0x1f2c3278318800b 0xc663f280050fda 0x1c341d3c0ef0745 0xcac3f28319078a) (w 0x114c3ff4319865a 0x1f2a18cc4010632 0x1fb418c83a989ae 0x1ffa002c055000a))))))))) (q (q (q (q (q (q (q (q (w 0x1fb202ac7f70c22 0x1f2c26e81bf0d7e 0x1fec02a832f0652 0x1ffc30987f300d6) (w 0xd8405e4005800a 0x95c12a867080ab 0x1fcc02a85aa817b 0xb6c3e584dd0996)) (q (w 0xaac3e587ff017a 0x1f9205ec32b0652 0xe4c1a98361073a 0xfcc205872f01ca) (w 0xcb4195832908d2 0x1603587fb000a 0x2baa05ec0bd094d 0x1fb41d480050556))) (q (q (w 0xca416f4005817a 0x1ffa05ec7cb0656 0x2f427087f30766 0x1fdc1dc87cb0096) (w 0x226c3a740bd800a 0x143fb870d017a 0x2f600287f7114e 0x6fe00288a70fed)) (q (w 0x1c34196832b074d 0x305c05e81bf0fca 0x1bf2002c0050fee 0x1b9c00287e104ee) (w 0x1ac37a87fa817b 0x2f42d880050fc2 0x2f600289f880d7 0x1fdc002875b0fc1)))) (q (q (q (w 0x1f2c05e87ed00d6 0x1ae5178bd4800b 0x357a05ec0030e05 0x2f40dfc0df0006) (w 0xfbc2d1431981be 0x9b4031432987da 0x544253426d8b22 0x172c2e4800f0022)) (q (w 0x144bb432b9262 0xcbe002897c865b 0x18c21cec0051761 0x1434443a7800a) (w 0xfb6002888a8753 0x191a036c00500d9 0x1432543ef800a 0x132600286348803))) (q (q (w 0x19d22b6c0050d1d 0x143174631800a 0x189600286248c5f 0x1a2a176c00505d9) (w 0x1428e4635800a 0x191e00288b28a3b 0x19aa325c0051639 0x145c5464f800a)) (q (w 0x19c60028bac8cd7 0x2ff233ac0051485 0x1426d4689800a 0xa16002828489b7) (w 0x32da345c00515c1 0x144b1468f800a 0x1b8e0028c868d7f 0x2e7a372c00510b1))))) (q (q (q (q (w 0x1465f46eb800a 0xd2600283488ddb 0x8e2378c00515f1 0x1442e4239800a) (w 0x1bf60028dd48deb 0x1b6a386c0051749 0x1408346db800a 0x1c560028a4c820f)) (q (w 0x2982397c0050e95 0x141ad473b800a 0x556002815486b7 0x1a1a233c00508cd) (w 0x1447e4687800a 0x1d3e00288168e97 0x5923a8c00511fd 0x140124165800a))) (q (q (w 0x1600286d4804b 0xe9a36ac54b0601 0xf0c61547578c52 0x1da61e48d008eb7) (w 0xa2c14c810708cd 0x7a429482168edb 0x14631c805083d3 0x85e15c86770751)) (q (w 0x4b413f807717c1 0x294c6a1800e80ef 0x111436346398656 0x1a0634086a08d8f) (w 0x21243bac5150bd5 0x1de630d8615080a 0x14345a883c90b69 0x34ac14487791086)))) (q (q (q (w 0x16f22dacc171a4e 0x16d441a45bd8792 0x39453e45b58fbe 0xc40881c701fa) (w 0x2efc5e48c0c8ef3 0x106c60e8bc68f23 0x1e8620e87b28f2b 0x14723d5c4610be5)) (q (w 0x1b7a3d7c31109ce 0x94c5488c4917fe 0xef416647b18136 0xb8e2d682e28f73) (w 0x27fc0d4822b0659 0x6e40258dc51172 0x1eae30687aa8457 0x17cc62f85210f41))) (q (q (w 0x1e8640589070be2 0x203a3e0c53119fd 0x1f2e40785f31bb6 0x1b7a3e9c9591191) (w 0x162419b435186a2 0x4b219bc5090bc6 0x263449080b30f62 0x160a096c3eb02be)) (q (w 0x174c506458380fa 0x180a096c12d1022 0x174c300827f00e6 0x1f5e096825300e7) (w 0x263438880c10051 0x130c3c440299a22 0x2222014c0290ea6 0x1e260dc84cd01de)))))) (q (q (q (q (q (w 0x200c01483510e65 0x2cb430185ad0a96 0x174c3eb86c70c02 0xa63c68811025a) (w 0x1b62096c4530755 0x15c45e1801b05ae 0x6ac11681d1093e 0x1aba36cc4d10a1a)) (q (w 0x6c2a882b90cf2 0x2bcc24f833f067a 0x1b642b8856b03a2 0x8b40d584d10a1a) (w 0xa43b886799636 0xc14325839e8db3 0x1c4424c81a701de 0x121c48b80d30a9a))) (q (q (w 0x110c22288031a22 0x1b7430185ff05c6 0x134401487710a1a 0x1b3c2b8856b0a96) (w 0x134401487710a1a 0x202c2e986d90ea6 0x57c492845c8d9f 0x1cc140854b1892)) (q (w 0x8c4333856b0e66 0x174c12980290ee2 0x1dc428686cf1016 0x204440584d10052) (w 0x1c42039c8070f1a 0x34643e746cf9a22 0x1dc468083c90db3 0x203460b880b0052)))) (q (q (q (w 0x1f3a3ebc80700e6 0xa43b881ab12ae 0xf1c3a988071016 0x1f5c38880731022) (w 0xd6c5c38b3480e7 0x36043e747d7890e 0x2e543a98711100e 0x1cc01487711022)) (q (w 0x1f8e13b8b968fc3 0x1f8603988110fc2 0x1a243f2c0f10741 0x17945e9858b0b8a) (w 0x121c14585150932 0x1b3a3f3c2c7097e 0x20340d08753115a 0x1fa640888070fc2))) (q (q (w 0x1fb62ed80451021 0x5d41f18b6f0205 0x17c43d087c107a2 0xda1e8c7110ac2) (w 0x1dc46d680378356 0x201c3f0880d0052 0x13f45da846e8fe7 0xf443d085f102ea)) (q (w 0x203c3e5895907e6 0x1d4c3f987110fda 0x15840148771006e 0x201c25f848700e6) (w 0x200c12587e1101a 0x11ba1e8c7cf0fd2 0xf8c3e047a18e2a 0x171c63d86c70be2))))) (q (q (q (q (w 0x1cc40783d11022 0x6f614581bc8f97 0x14542f285c10aad 0x1dc403988110516) (w 0xf4440387cb0052 0x113c363402993f2 0xf4637e8c3a80e7 0xeaa3e5c4cb16d1)) (q (w 0x10a42f747e1877a 0x1fb613988ca8fd3 0x1fce2848b7f11f5 0x33323fbcc170b79) (w 0x69c37a47fb8c62 0xd6406789b10fff 0xdf61ba837d06ae 0x18cc1fe840f0ad9))) (q (q (w 0x122c01080c706ea 0x315424f8ae90b1e 0x103e26b82b10932 0x1ffe28b85050ffd) (w 0xb6c487856302e1 0xac425689531212 0x2f422b1c2c7090e 0x1572402c4d10a12)) (q (w 0x267455f455d995a 0x1f1c5db8b8f0dfa 0xa6411786fb0992 0x32b4390828902ce) (w 0x2efc0f789cc8dfb 0x273c2ea8c0c9013 0x12bc3c084270836 0x1e7440488490dfa)))) (q (q (q (w 0x39406e87430066 0x1c842ae881104ba 0x34bc5408809995a 0x1b944998264902f) (w 0xa3437e874f0532 0x71c3e386fb02ce 0x1d0a37eccad0e42 0x157440886fd187e)) (q (w 0x350442486fd84a6 0x302a40bc8170f3a 0x20862ae8811113e 0x30401d81a702c9) (w 0x245c25f848701a6 0xbc43a1826503ae 0x1e043c88b291892 0x13f42bd85330a42))) (q (q (w 0x9d442383610f8e 0x205c2ae88111042 0x94c13f8cad0e42 0x274440482648077) (w 0x1e7412988f30076 0x208413a88350c3e 0x152201dc8171092 0x25640048b71090e)) (q (w 0x10a453c83b709a2 0x211c40b88350076 0x2044424882104ea 0x105c3c0403b8aba) (w 0x23d43a18a6902ce 0x1c842148a79076e 0x218c30f41658656 0x204440b803b02ca))))))) (q (q (q (q (q (q (w 0x208413a8cad0aba 0x3bc62e403b9092 0x1c8401d881f0f3a 0x30fc3ce403b995a) (w 0x1c8401d81670e86 0xee2ae8811195a 0xee01d86fd0f39 0x5962f385c30d19)) (q (w 0xdca0ebc4251979 0x37c540437392b2 0x15260018721082f 0xcc411481ab1299) (w 0x136429985730f02 0x1854423803b0ec6 0x15744ac85f48abb 0x45440f82cd02aa))) (q (q (w 0x10dc3ef87790e42 0x1f1c37d85491022 0x211c01d87630c32 0x34a21b9c3730c2a) (w 0x20d4195852b1122 0x95c005437386e6 0xe2c54045498b42 0x14e42fa8bbf1372)) (q (w 0xd94356455d8656 0x36e1e1822101b6 0x5bc3908cf90e85 0x9dc2de422182ea) (w 0x16f6110857b982e 0x59c3a1842b01b5 0x8842de87210afe 0x306c5df85f281b7)))) (q (q (q (w 0xad437a422192b2 0x178c2c4849919ba 0x1a5a2dec7ef1516 0x18a434581a5049e) (w 0xadc1bd8cdc8bc7 0x7842f142b7819e 0x144c17683a90cd2 0x2e9a0f0c7ef0b7a)) (q (w 0x8d456e437b84ae 0x134c67b87210096 0x33042bf45bd81b6 0x185442185bd0bc7) (w 0x16f401d87628b7b 0x8cc56745bd9092 0x1a3625187388d17 0x20e041808508d9))) (q (q (w 0x1c12042c52b0be9 0x1a5e68a86ff1a8a 0x9ae2c9826b073d 0x1da1cfc0b51119) (w 0x1c4203bc00f0022 0xe9a2c9c7050cfe 0x1074528467f845e 0xd9409446fd885a)) (q (w 0x61c0bf807486cb 0xc3c18482da830f 0xd842d6812c8613 0x10fc468412d876e) (w 0x1de60978149022e 0x16fe1e486110b7d 0x191a3c8c631175d 0x107424148098a26))))) (q (q (q (q (w 0x18342f94817889e 0x261db80089043 0x228a0aec15d07e1 0x183c3c04823876e) (w 0x209e1e38780904b 0x20a63be8bdf0f01 0x17aa415c6110f01 0x3143b5483789fa)) (q (w 0x20943be48398ee2 0x20ee5f3877c904b 0x20f63818cf70ef9 0x10842e583630aa5) (w 0x212e615877c8aa7 0x100c4fc8cdb06e9 0x20f43b8877306aa 0x212c1e0877f0792))) (q (q (w 0x20e21e0c77d0e06 0x20a41e04839907a 0xf06381877d04ee 0x20ec41288390ef5) (w 0x20f44fc48298782 0x11a2414c8290eee 0x33619f8b65019a 0x1df41e088291055)) (q (w 0x20a63088c2a8783 0x2f43b887810786 0x20ae1e080fd0efa 0x360a2dbc3c30b6d) (w 0x13cc5a248398a4a 0x31842f88421143a 0x25643be878111ae 0xf0407e80bd0ee2)))) (q (q (q (w 0x12d241dc5db1076 0x14244d3483d88a2 0x8d4415883b0efe 0xf04413874509c2) (w 0x173c2e88c909097 0x8d44d380f909fa 0x1dac425877709c2 0x1e0460b87710e8a)) (q (w 0xf043be8003104e 0x27c3be40f99056 0x1dac609883c89c3 0x3e43bd8781182e) (w 0xf0427087730efa 0x209c3a240f98ee2 0x1a6207cc3c101f2 0x2f407c44e184aa))) (q (q (w 0x1dfa07cc3c101fa 0x20943bd883b0fea 0xf0407c88270e8a 0x3f405e87710d96) (w 0x184c2ab40f98782 0x1b2e30982e28783 0x2dc23bec5d30781 0xb1c1844825876e)) (q (w 0x2bd42508a1c8613 0xcac2f941ef83de 0x209e2068a668943 0x1dca415c85b0eed) (w 0x1e0417184491216 0x153c25f89de8893 0x174c224826f0aae 0x1abc3bd86130eca)))))) (q (q (q (q (q (w 0x147431786a105da 0x3e43c08067104e 0x336428e426f8ece 0x1d9c033882718a6) (w 0x23143b2426f84de 0x209e26688768893 0x1b3413785031055 0x3e462b8d6484df)) (q (w 0x9be3b5826f06de 0x1654068824f0c45 0x8c24985df15b6 0x94464540d186e2) (w 0x5c01081cc849f 0x9466d2870c839b 0x353a1b8c58f06b2 0x9bc060826504aa))) (q (q (w 0x124e2d6882284df 0xf143b988ad0e05 0x1dca311c0f9076e 0x5543a246cd915a) (w 0x3e43b386c504e6 0x2cd2415c2671047 0xaf450e8ae50886 0xe5446a83530b32)) (q (w 0x20ac1e28613071e 0x1dcc0718781096a 0x155a415c13f059a 0x168443887450342) (w 0xf1430989ef071e 0x20ee071813f0ee6 0x348428980190fad 0x127424c82dd1212)))) (q (q (q (w 0x12b444e83930556 0x25cc16388230376 0x1b1441d85ab090e 0x1dfc09f87730ece) (w 0x3e4415877709ae 0xf146dc401981c6 0x6600c878085bb 0x6600c8c7b0f01)) (q (w 0x126457484870aa1 0x154427688da8b57 0x19240268353098e 0x16ac15582b30726) (w 0x1b431d86af01c6 0x15a411a83a707de 0x13f419f8915134e 0x1b142f985f50c1a))) (q (q (w 0x4fc3b980fd0ece 0x3e400c877b09ba 0x15a2263c7810b8e 0x28ca36ac4fd0daa) (w 0x1b523ebc3c501c6 0x1e0416d82c7088a 0x34342fa87d7067e 0xb343b982ab057a)) (q (w 0x643bd84dd027e 0x131c3bb832b01f2 0x247c41c84a88dab 0x131c3bb86d501c6) (w 0x266c0788688898f 0xe541ad83c50742 0x6ec33682ab0566 0x121c4b982c711f6))))) (q (q (q (q (w 0x19b61f6863686b7 0xb7c5e181c9009a 0x4e43b741c9867e 0x4e619f8b7708d2) (w 0x2e1c1f785c31bcd 0x1d9c3628399046e 0x1b1424d81c90272 0x142407c84dd134e)) (q (w 0x1aba09cc2af0566 0x12242a881c985da 0x1a1c1fb82af0272 0x137419f85690ece) (w 0x72209cc50901f2 0x1fcc2d58ae9080e 0x4e20e4c50909ba 0x15a40e482ab0f7a))) (q (q (w 0x3f43b3833f07ee 0x1dfc071835b0a12 0x643bd84dd098e 0x1b1407c813f0ee6) (w 0x4e6071877705ba 0x31420e4c0e31b71 0x7643b2423781c6 0xb6c16384450422)) (q (w 0x1e0411b82ab06fe 0x4e40e483c5067e 0x643bd84dd01c6 0x6607c813f0ee6) (w 0x92c02a80bb09c1 0x11642d683f10196 0x3e400c85b1079e 0x84202ac5d106c6)))) (q (q (q (w 0x2ec10840cb84aa 0x113c1f880cb0d32 0x1dfa05dc5d106c6 0x1d14311860d008a) (w 0x1dcc05d84451826 0x1c0c46a8055076e 0x1043ab40558032 0xe84080890906ba)) (q (w 0x3bc1638b8d0376 0x11142d684cb0ee6 0x2ee07c87670d8a 0x2ec2d180b509c1) (w 0x1c0c2e880550182 0x1561b182ab0032 0x279205ac5611571 0xedc2268111016e))) (q (q (w 0x1543c040bb86c6 0x9642d1405595ea 0x15602a84a68197 0x3fc06980eb000d) (w 0x24fc0c78487180e 0x1c9434c82f102d2 0x1b1406080e501ba 0x17d427e84d70ece)) (q (w 0x3e400c87030b9a 0xc6c50e400786c2 0x99400380bb104a 0x1543bb85cd0bea) (w 0x1e3b282530032 0x5d418d87fd0729 0x31ec3068543079e 0x1c3b980ef0f02)))))))) (q (q (q (q (q (q (q (w 0x28442e685f50b62 0x6438180550eca 0x11c196400781f2 0x2e3c40440418082) (w 0x2ee6dd85eb17a6 0x1daa075c4311041 0x1543b54007800e 0x4e613787708203)) (q (w 0x88a0b4cca90ec9 0x1d942e6816916be 0x1c641f98b4e82d3 0x31c439285cd1a82) (w 0x5a63b581690eca 0x10a40b7895b0ed5 0x224439289d107e6 0x31120e4c7650b9a))) (q (q (w 0x7660e4876504a6 0xae4011801b0209 0x17b40ec80068423 0x1e3b881690392) (w 0x1c3bd860b0f01 0x23e2003c77102d2 0x35042f8822307d2 0x1d942e685db04a6)) (q (w 0x5a63bd87810c16 0x72600384490179 0xd640d681a50c55 0xdd468b8c01192a) (w 0x27442f883f30c1a 0x1d9c36281c90e8a 0x1d940b487810b9a 0x118c00382b101f2)))) (q (q (q (w 0x3546cb41c98ed6 0x7660bb8b5481ab 0x8de41c841d0941 0x1e0430685cd18bd) (w 0x17346c242598eca 0x158412c860d046e 0x1d940e481690f02 0x15442bc804c846f)) (q (w 0x8d457482e10ad2 0x269c158833f0042 0x1dac6a68c5712a6 0xc3bb84d1122a) (w 0x8dc0e484fd02d2 0x2c020b4c00701f2 0x131445a425989da 0x10144b2877285bb))) (q (q (w 0x30406f87251472 0x5a441c825304ca 0x2f43c081c9046e 0x2d4003c765000e) (w 0x1dfa05ac2ff05e6 0x4020b4c00704de 0xbfc0b487710836 0x99418c87708203)) (q (w 0xa34392825310de 0x5a6003877f0eca 0x170c0b785410a39 0x108c2f385eb0e4a) (w 0x1d9c3b5805507e6 0xbfc24880070efe 0x4040b480b507a6 0x1c3bf826f0ee2))))) (q (q (q (q (w 0x2d6265830880ab 0x96c05f86bb0ee6 0x7bc48c83810d32 0x5d42aa84fb0e06) (w 0xc0c2a08a1d087e 0x1e042e085c50a3a 0x17ac2f384fd09d2 0x15424887650ece)) (q (w 0x1c3bf826f0ee2 0x15841f9876b01f2 0x1dfc3d38764817f 0x143c3354101800e) (w 0x13a42e2877b073a 0x4042f585e7017e 0x1dc43b386c507e6 0x2fe003877f04de))) (q (q (w 0x6438184af0f15 0x1dc43b2876b017e 0x2fe003877f04de 0x1dcc16680b50969) (w 0x1dec28e861305ce 0x17143c0874f0bd6 0x179c3928a1d0b86 0xfcc21584270202)) (q (w 0x1d9c362876b0032 0x124407c80070efe 0x1dfc09c80bf00aa 0xedc1c74019800e) (w 0x19943b8405586c2 0x155a05ac019017a 0x174c30982e30d9a 0x1c943a7877b0f02)))) (q (q (q (w 0x64381876b016a 0x1d943b386c5017e 0x6607c80070efe 0x22b43a288710e05) (w 0x3e430985570342 0x1d94129874f0ef6 0x1ddc36287670f02 0x2d6003877f0032)) (q (w 0x5bc4b3854102c9 0x1d9c36280b50816 0x2d6003877f051a 0x2ee14680bb0dc9) (w 0x1dcc39280b50ed5 0x2d42e98780816b 0x1c3bf81390eca 0x2f60488714816b))) (q (q (w 0x102c4b38c010175 0x1dac3a786cb051a 0x1d3c3bd87650ba6 0x643bb87670e4a) (w 0x1c3bf80b50d8a 0x1dfc09c86650f02 0x13445894007800e 0x57c22e40198a12)) (q (w 0x83205dc3eb016b 0x3d205fc0e3078a 0x294c48f83930c72 0x2dc1da40f5886e) (w 0x21bc12a82a881f3 0x3d404a8af50246 0x10dc5298d4301ca 0x172460140958656)))))) (q (q (q (q (q (w 0x40612b812e81eb 0x48e1ab83fd06e9 0x1d7409cc3b10b71 0xac4554837c82cb) (w 0x5a628b850509ae 0x121c6d481710959 0xf7c05287fe8393 0x6bc1038143028a)) (q (w 0x36a40e482d1093a 0x726282848709ae 0x11ac0e481711ae1 0x34640b7828908de) (w 0x300428284871b52 0x10dc46341c989ae 0x2aa439487a901ca 0x14543e184fd0392))) (q (q (w 0xfcc4bd803a8393 0x12740d587490392 0x121c14e87bb0f86 0x145427e84d71a32) (w 0x8140ff82988393 0x121c26b8499093a 0xd641ab86f483df 0x182c455420586ea)) (q (w 0x1c7c38887210dfe 0x36a41f742078e36 0x4543a9420d82ee 0x1d843aa87010e46) (w 0x45468a8206822b 0x8de1fa8374822b 0x8dc08a82c71335 0x834318862706be)))) (q (q (q (w 0x7240f7816f02ea 0x69c28a85050a2e 0x127424c81ab035e 0x121c26b8da91a32) (w 0x7be1ae82588393 0xfbc106c6270c92 0x12b44cd8da90dc6 0x7ec48b425b858e)) (q (w 0x7bc31441fb8402 0x300420c869b04d2 0x69c159820d07de 0x25cc3fd8505122e) (w 0xabc16384ad1336 0x36a40e4829d0562 0x1afc26b8d19090e 0x135c6d482c71336))) (q (q (w 0x724157829d090e 0xfdc04487fa83df 0x7d424885150516 0xd045dd80928113) (w 0x20c11781770403 0x36a434f844b07de 0x112c14b846a8107 0x30046d484c90d4a)) (q (w 0x193420c8c01003e 0x13bc0f780830c82 0xac415780890ff6 0x135c24381c9053a) (w 0xabc3fd85051a32 0x20e68c81c9053a 0x11ac106c4c90fd5 0x193420c8c01052a))))) (q (q (q (q (w 0x5dc1f742699b52 0xfbc225820084df 0x80c134869f04de 0x121c6d48505122e) (w 0xabc044808303f6 0x7bc68c84d7053a 0xabc3fd81c90562 0x20e68c81c9053a)) (q (w 0xd04100c3d508d9 0x36a40b842699802 0x135c13482eb090e 0x452154cd1904d3) (w 0xac404182a902ea 0xa74157808903de 0x5c2041cd190392 0x2bcc11489f50092))) (q (q (w 0x135c6d48d190106 0xf642344083890e 0xf5c234408987ba 0xa143f542a987b6) (w 0x170c20c846f08d2 0x22632680890c62 0x7dc5db8a5b0229 0x1414278891703f2)) (q (w 0x19242ca82a90c62 0xb4c6a482b31a32 0x20c25682d10112 0xa7415882af03de) (w 0x135c2438da90392 0x456100846e8113 0x9bc14c822f07dd 0x80c04983ee83df)))) (q (q (q (w 0x141448b81ef03f6 0x1afc20c869d0c5e 0x224137846f022a 0x20c25682d105a6) (w 0xa7424384d71b52 0x20e0e482af0562 0x20a044c2d10959 0x2b409e40938cce)) (q (w 0xb442568259014e 0x18a412d844b08da 0x141448b81a703fa 0x1a9414482af0c8e) (w 0x20c0b786490992 0x24c11783a707de 0x36a40e4829d0566 0x222049c48709ae))) (q (q (w 0x135c243811504d2 0x5bc0e48d190126 0x145c31840838106 0xedc43240898a0a) (w 0x29e2e687188127 0x2b62438da90ac5 0x12b448b850502e1 0xb1c24384d71b52)) (q (w 0x370c026413d8462 0x136015863b0c52 0x192c0268c271669 0xac157829d058e) (w 0x7261ae8756809b 0x72412c826d0741 0xb1c256802b009a 0xae26b8487053a))))))) (q (w 0xabc015834905bd 0x121c26b8da9058e 0x6bc0d381ff0932 0x135c1148231027a) (w 0x15c083090e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,696345),(2,309521583996649834232844353561),(3,1409068),(4,9224362946984592326752),(5,74356907868128918665101458),(6,1126022514939814044),(7,128657491853459),(8,128657491853475),(9,131952268165232),(10,1148557009912471654),(12,4612231016111485255740),(15,5435953191798937713921564965306384),(18,309521583996807475064887279645),(19,3726571090403085459461),(20,17181605972),(21,299612623073551259419210522640),(25,10872832025),(26,14295515282),(27,544992186539024425),(28,1071965574308061286),(29,2080937),(30,76473450488750592482312220),(32,2693521891030376570889),(34,9408974479267311099929),(39,9740205143287027277828),(40,207996898847158481117142654980),(41,534855083523274103454310801556),(42,990910129816895584),(45,32644428570802857571622954),(48,1148555358363099314),(49,4464575990481239482406),(50,9445732883617782431840),(51,68725584338964),(53,828731058161418325),(54,27179220998),(55,36573990994972750305927209),(56,76473413595262445264543856),(57,77380661420846271743967328),(58,11678236816),(59,41543182378776518843975265147021394075),(60,2069038538597128882140475176304644),(61,3984965149813551734820),(62,132503030833310),(64,1148550407003455590),(65,4464575992131178012717),(66,1139548160853319900),(68,14499631789826468495405),(73,9076798001594171441248),(74,1139536614101713053),(75,140195785932825),(76,1108016361559580774),(77,102815948365981),(78,9445732885817342435424),(79,140754200223957),(80,62870636635070971071570060),(83,1153060607123480672),(84,139654688350248),(86,3837386693624382267465),(87,1139541012483276900),(88,10805764245),(90,1004422578033614945),(91,10403119255),(92,1126035160866939027),(93,122609909063777),(94,277330608654923735874344075313),(95,117110337642592),(98,4612194980717128228937),(100,136350784225304),(101,1126035160867233955),(102,5172633493303925955604097532297257),(104,170159296240645641842358478857540624097286),(105,36573991008493446672171013),(106,43866978312270149264300195031229333520),(109,17047691297),(117,1148557009978892384),(121,10256777042040805589010),(122,140754468823269),(123,1053962173263577112),(124,74357129229057803179745432),(125,117658348617879),(128,15772049570),(131,4612194961473191256070),(136,999917878962176150),(137,97858481233942),(138,53332421509152),(139,13758644370),(140,9150670558377631498360),(142,121510733242538),(145,50033483874333),(147,62125427105817),(148,14161297554),(150,1148536116775272544),(151,15771910290),(154,3726634162791054057501),(156,9445854497302543409264),(159,120960709206169),(160,131952670023725),(163,97862373605401),(164,14698168466),(165,508960090381066257),(166,3726467505963193909283),(168,13221773458),(170,299612622925977306830674927622),(174,75566055071195379098968215),(178,9445854497302542942248),(180,2454441463499187863222598154559494),(182,4612154448317998538788),(184,504464188274507782),(185,436871705521192977),(189,77380661420846271945711688),(190,88521357631584),(191,88521357598816),(193,88521223381088),(194,88521223315552),(195,95668317397088),(197,725166411895406689),(198,990910679573102745),(201,119988322760644801400455172),(202,4612154448317998538793),(203,5755893111087761195036),(204,9150125554644139286557),(205,11476992167),(207,4612140932572992053308),(208,463926292795433001),(209,468400752545832995),(222,563016480653156393),(223,95118293114965),(224,95668787273890),(225,95668787273831),(226,9445872513350387933397),(230,468396903785209861),(235,1144053409278304413),(236,62128917282833),(237,1085468676877262984),(239,9298154421375527026716),(240,1393938149156172708069781185170440499123765252),(244,1139539910153576611),(246,1139541012482949164),(248,1126035158719545490),(249,137454860198075),(258,2150163224646783453100124716187652),(259,5608368706339786162200),(261,563012082607030332),(262,427891448394940422),(264,97926090784102505085403161),(266,16711491747),(267,262470492258837264976979705860),(268,995408229403304106),(271,563009333559468092),(272,1153061159563862189),(273,1139541012483276844),(274,1121505170142019686),(277,257522660704736070959030804503),(283,436899197338927172),(284,277330608654901203030920986640),(285,9224214295756799311900),(286,990910679573217442),(287,4464575992129567137828),(288,842268249416818790),(292,4612140935321771122748),(293,1630311),(295,2550308883),(296,170158465473180467546736421825231422799876),(300,61030076661810),(309,6308945971),(310,4464575984432985825303),(311,215510788874246),(318,122606016749714),(321,47834259308583),(322,224856637710342),(328,237713202851720049759562547204),(333,10872832067),(338,9224480039473044013205),(339,13355991186),(347,31435797966661145585754117),(348,11953868503918762827780),(349,11953940565911115702276),(351,14228750533),(352,15302434957),(353,3837377657285250457638),(356,179226167279687),(357,14295720083),(358,1753287),(359,140203907735654),(364,9224480051020600803506),(366,2454451369135528213012562800148486),(372,139104932790368),(374,1824016129241743426),(375,77078097757886411565244518),(379,563012081533165628),(380,62128917020689),(381,9335133493865295290480),(382,8855504637149964361840),(384,135255903748198),(389,1126018118638256230),(393,135253219131494),(395,1153054011731583152),(396,86321662697516),(401,135255903486054),(402,1031444174590025891),(403,801709460397195349),(404,135254628515995),(405,16980599013),(406,2435123353862430392324),(407,31133492715769044853112836),(408,130855172620390),(409,12550643865),(410,508960088233713689),(411,4612194980716792324132),(418,12396644407632368042000),(419,12396716465226405969936),(420,4132503062610488459270),(421,132505178579040),(423,132505178087520),(424,9408794343528083988564),(434,14295916706),(435,102265051390013),(436,1135039063399366701),(437,9224371956933029175443),(438,981902380739747986),(440,20771297054827670959625499527681720324),(441,139654957244573),(445,137455464013971),(450,1085496168426414285),(463,137451504050323),(466,122602056753181),(467,26575241222),(468,1783483732595408962),(470,1108016363505762406),(471,1080981021107961968),(472,1121528261027111024),(473,140204444623064),(475,119311441764448),(478,136903762042976),(479,119311441272928),(480,1148555360107020384),(481,136903762026592),(482,119311307055200),(483,140199074922521),(484,136903761535072),(485,16712130662),(486,140754200477849),(487,1117012018962038881),(488,1010196854567806978081138638893),(496,1125961485936934979),(502,26105479174),(503,26306805766),(507,68726725288027),(512,26910785542),(519,299614134230816770507564883974),(523,17046937753),(525,121510733455456),(526,139103053766752),(527,121510732996704),(531,121510330736736),(532,139103053717600),(533,121510330343520),(534,139103053652064),(535,121509793472608),(536,139103053258848),(538,16577650790),(541,9298154428528259072097),(542,8154442781860312612961),(543,9298154428527721807969),(544,9298154428528259072029),(546,17114783846),(547,9445872512800631988344),(549,192420910940246),(550,122610245099616),(551,140202699612256),(552,1153058410315030727),(553,140202699579488),(554,122609976205408),(555,140202699120736),(557,77380587633873824794386552),(559,140203773485158),(560,1139532208202743836),(562,4989883792747345456834043454193712),(563,20771479603941441201691355846564651036),(568,122610379333728),(569,122610379268192),(570,141302211256416),(571,141302210764896),(572,121510599204960),(573,121510598811744),(574,77380144785897674012991584),(575,8191345279406278180960),(576,9445732885817342558304),(577,9445732885816805687392),(578,1157563659344281697),(585,9408807868623033122912),(592,140754468774108),(597,131957435752551),(599,68725986533401),(600,9408979025201089413273),(602,140203907399782),(603,1148555358027268198),(604,92367097765991),(605,140203504746598),(606,76775977105067476950130790),(609,60480052568105),(612,27447656454),(621,31133566426178650011541510),(636,3726571092053426774041),(640,68727060914236),(654,277331515939669833294700625964),(662,9298122851646504771609),(671,1085496715363328102),(676,9076770979995400429720),(679,201218144985194),(680,201218077835366),(681,9445872501804039340245),(683,1153061709118578790),(685,140754199847014),(686,1144053408942694573),(687,9372067517708432359526),(689,31435871794170939535073286),(690,50583642480660),(694,1837526928123854914),(701,16711360608),(703,17047388312),(705,77380144857966262831390878),(713,83568521084952),(723,140203706073190),(725,13503516620894637957188),(727,140754603040870),(730,77682855977751032817197101),(731,1153058410315030624),(734,9482770505089581621321),(735,1148554806526419040),(753,17047691476),(769,140754603065566),(770,136346489118761),(774,141304359002208),(776,141304358969440),(777,141304358903904),(779,141304224751712),(780,141304224686176),(781,141303956250720),(782,1507448),(783,1157564758855909473),(784,563003282755493913),(786,1751958535203815490),(787,14499438098204019703812),(788,14647012050793696116740),(790,1108018015256494182),(791,1806001730732261442),(792,1769972933713297474),(793,15089733908562725355524),(794,262472305979671137239836409884),(797,3252489),(798,3350793),(801,3350797),(802,3542139671865872023558),(803,3911115109378759458822),(804,1769950940862922756),(807,37782510828571977488400390),(808,3837377681477190885412),(809,140204713123993),(810,12349284380),(812,68727664902189),(813,756671264898981928),(816,3219749),(819,53329535541277),(821,262472608100382516163411050502),(822,17783980038),(823,135254628802747),(824,2435154886756067835908),(826,15053020599040051159106),(827,3252549),(828,4464621028126579073065),(831,217706591002630),(832,2875719),(834,702628069907439644),(837,468430988846964744),(838,129752841879580),(839,37781736065318682731192326),(840,9335106465120168116248),(843,101166411382808),(849,92369849565224),(854,17046978706),(856,64683287197444554772152345),(857,125355198398564),(858,1148550407473356902),(859,562992288645881885),(865,633900867165427166398670848102),(867,9445881521099398430822),(869,1148555360107946080),(871,116559574630424),(872,1139532766214004890),(875,9335169522662314254456),(876,7821928449542590201901),(877,37782510828569778465218566),(879,116559105376340),(881,262472608100382516163411025926),(882,4132291373084621012998),(883,17181909176),(885,37782252619200288281436166),(886,432363708048670729),(888,37782658488102307275866118),(892,4464472393944773500953),(894,9335133493865294463072),(900,89070643593240),(902,170158465473148278385631907805168402481156),(903,8707917164964172300388),(906,277330608654923735874344075280),(908,1153060609606721632),(917,117658617004118),(919,170161456459292349969437142606721501855788),(920,140754468872421),(923,77380661420849021799030880),(925,14610330273066020192322),(933,257520544162101946733474054168),(935,563012080257703942),(936,123315045836203088490758189),(939,2435123350013669851140),(941,140754200207456),(948,1153058410314539104),(950,309519165813050287986357673990),(954,563005484933021741),(956,76170296588517272074731617),(958,1148550408680816736),(962,12483575954),(964,4464607518427409883161),(968,3911142141423495249986),(970,1085493419110473824),(972,1523832),(976,18611342116594985533689393480256978960),(977,9335178522164785946787),(978,12913157752993115406368),(981,9408979025742992670748),(983,277332120513260106701752254508),(984,8117522258369153572948),(985,1053962173800874068),(987,65894279507321682803384404),(988,136903761911904),(990,990909029164671124),(992,9335137999113988767828),(994,8855464068462991482920),(996,16577421466),(997,4464607518428148457545),(998,563003282956853273),(1001,140754468774061),(1008,75264709069012260095574112),(1009,140204444623001),(1010,47834259308563),(1011,2535600813079532354252825352749062),(1012,9445872513899808071776),(1014,11342651539),(1015,68726658211932),(1016,563009333223596061),(1018,563012078579982361),(1019,136901546942560),(1020,141303955292256),(1023,2211032737889233837254991509766148),(1024,1144053408404865052),(1026,37783396483985288355938324),(1033,563012082002665501),(1035,77380661434344975260450912),(1042,990910129817288800),(1043,544996034964373545),(1044,140204444418144),(1046,454914145738465353),(1051,130300517253180),(1054,77380661416345422372970598),(1062,4612140935321905438793),(1063,508960089374457885),(1064,47834259308569),(1066,2039994),(1072,1458197),(1073,16980517093),(1075,129757741818061),(1076,563006585048506409),(1077,486445391383207977),(1078,1130529414847176891),(1079,14295646365),(1080,117109935120537),(1081,9445881516150790799537),(1082,1153058410315030681),(1084,140754603155640),(1085,16175112365),(1086,11342651464),(1087,68727664713757),(1089,14295572633),(1090,1031393040654630941),(1091,130306959974460),(1092,495453140527923222),(1095,11946664089),(1097,32988570296345),(1099,1139545959749345458),(1100,53332622876701),(1104,1053962173263609884),(1105,9076770979996407218326),(1106,1121531561441165465),(1107,136905708183705),(1108,140754603188460),(1109,140754468642973),(1110,77380660839806044652249113),(1111,15772459181),(1115,1507491),(1116,3800358068347996520473),(1117,1335444),(1119,101715094208552),(1121,1152987481076203545),(1122,12550742169),(1125,12349284499),(1126,17047396505),(1127,9224425999028509573298),(1128,8634067138275356352716),(1130,990912329042010260),(1131,140204713124060),(1132,544992186539212836),(1134,563012082338209821),(1135,1153061709319864540),(1138,16980418733),(1139,1062952328209211555),(1140,128657491853384),(1142,62126433837088),(1144,1126002723126517919),(1145,16845856892),(1149,4612194980717195239492),(1154,68725651243059),(1156,468414498119122961),(1161,9408947493956786544818),(1162,508966138500882449),(1163,544994935452770340),(1166,563007134804508717),(1167,1139531116543770772),(1169,463926290177925156),(1170,1153061709118554327),(1171,409607),(1174,37782916828106975730958372),(1181,328785314934104084),(1184,454914145604149268),(1185,454911396825079828),(1186,3837377677627759034388),(1187,3726679198787327729684),(1188,1121531561575383193),(1191,4169450604949156732964),(1193,486445391383535689),(1194,3726571092053158297625),(1196,2072827),(1197,508960090381426720),(1198,4169432588350818648072),(1199,4612194982365254492201),(1200,562996686692261908),(1202,50583374045204),(1203,53330340872221),(1205,32988369068064),(1207,62128916897821),(1208,62126433869856),(1209,463926292795432998),(1212,67626139820052),(1213,1148557009375559900),(1215,454910297112125460),(1216,972894630655230105),(1217,1728660),(1218,118761551593620),(1219,1157561451730042976),(1220,14698373267),(1221,139104999932013),(1222,1532052),(1223,563017030140657693),(1225,16711491732),(1226,9445872512250876231885),(1235,4169450606599229481008),(1236,47834460635158),(1237,67626139820100),(1238,563000536661000252),(1240,3837377677628765667349),(1241,50583374045252),(1242,9445818464105129156753),(1246,125908377247917),(1247,1148548761763111099),(1248,31435797966661147397750805),(1249,1153061708246114491),(1251,129205167079597),(1252,1153061708849979611),(1253,1058443780578132131),(1255,1126002723126616227),(1256,139104060407995),(1258,1080989263015518249),(1259,963872576986357768),(1262,563000536660934676),(1264,12550865044),(1267,2550341651),(1272,563003281681629204),(1276,1876180),(1277,508966138500743213),(1278,270240719405555737),(1281,1117021365079736440),(1283,10469212181),(1285,122602056810528),(1286,16778748058),(1288,140754468700204),(1290,1139548708125474840),(1291,1507475),(1293,137455463973027),(1295,1139547611433148600),(1296,34156065550755547924938758),(1297,563005484933161020),(1299,16912646268),(1300,138552693194852),(1301,4169419070954866581540),(1303,1507349),(1304,2056340),(1309,4169292949822187536409),(1314,4169419077551936348201),(1315,436895898602283028),(1321,139103993372892),(1323,508965588745101348),(1324,4169450602749327966249),(1326,508960088233680921),(1327,1053962173263708200),(1329,1212563),(1330,11275501608),(1336,1139541005369638956),(1337,222108798763110),(1340,141304223629408),(1342,136350717378708),(1345,2147688455),(1347,468400752277372933),(1348,76473007501146902212812829),(1351,1139541012483776624),(1353,9445872513900143747292),(1355,1135035763589218428),(1357,468400752277348360),(1358,247607956756579826726766428164),(1364,6174711875),(1369,3837251568591855493145),(1370,1157550456076796000),(1376,8449279890830245142589),(1377,68725584339012),(1378,220690126978818056),(1380,131953409015920),(1381,16107339888),(1382,2080947),(1384,3837377677625946873861),(1385,179),(1386,102264782921769),(1388,67076786634771),(1389,67076786659347),(1395,3837386685926659637270),(1396,486447590608248900),(1398,5922721126019228111402469926436868),(1400,102261360074821),(1401,481942341511651369),(1402,1053968221517553861),(1403,563017030140862524),(1405,125352446599209),(1406,137455464046739),(1407,1153060608667246805),(1409,508939745993400345),(1412,68725584339004),(1413,3984965149814021595204),(1414,3984951634066867298345),(1416,5192928283521803164900276073914438),(1419,14295720089),(1420,56631627194409),(1423,184665178854596613),(1424,8412706208291128754380),(1430,137451504246947),(1432,212947450041573385342862540804),(1434,463922444504809545),(1435,17047158937),(1437,1153060609002873052),(1440,8412688192240398573716),(1443,436896994557108244),(1445,436889298781020180),(1446,68725986951197),(1448,508960089911664669),(1451,17181941996),(1453,1876053),(1454,6862697761558454083632),(1456,140754468692181),(1457,4169459613798752452653),(1458,4169459609948582707241),(1462,463922444504834121),(1472,4612172464368527310916),(1476,53330340814865),(1478,463918595274227737),(1479,68725584134173),(1480,68725987041340),(1482,140204444623017),(1484,1053962173935091798),(1499,68726657876013),(1500,9445818464107209531561),(1501,53332622319625),(1510,14610258206122643292166),(1511,486445941139071012),(1513,68726658211900),(1516,9335169526511678734456),(1519,140204713124024),(1524,1157562009539018864),(1525,117269937010192386619605008),(1527,16980074650),(1530,117660093399126),(1536,53332488560657),(1538,508967238280421393),(1542,139653681987788),(1544,1148555909394112725),(1545,463918595274252313),(1546,1144006671241764889),(1547,2040055),(1550,16175161573),(1551,1058448728716058778),(1552,139648849617045),(1553,1139548161390289069),(1554,76774906955189633609343124),(1558,1085497816955330684),(1561,1531925),(1562,1085497817693896828),(1566,563005485268705340),(1567,14295720093),(1568,12349366420),(1569,1153060609606951147),(1570,130307900006578),(1571,59380608049219),(1572,120409074057373),(1577,563003285440069652),(1578,3984965149813551734804),(1579,4464598510128509558804),(1583,140754468946125),(1584,140204713124045),(1586,4612194980716322824228),(1587,131956697014313),(1588,125352446664809),(1589,3837341646082565283910),(1590,391853302507372569),(1591,563009333559263261),(1593,131956697145449),(1595,9777071615334374490116),(1597,140204713058524),(1598,12349317273),(1600,9150666049826107293801),(1601,128657491853496),(1604,609131789255725619103550439576),(1610,508967237542551593),(1615,1153054011731837073),(1616,1053967671761666148),(1620,140754468831419),(1621,1116981778298609784),(1624,4464575992130372706340),(1625,14361993223),(1626,118780872923781789446062112),(1628,53329334181917),(1629,702618172557680668),(1632,17047691417),(1633,31435650401693764931584017),(1636,963859390968012886),(1640,24741763350557),(1641,4169419064355917733913),(1643,2023572),(1646,3837377684775725506565),(1647,14646840908510499323908),(1648,1053962173263659080),(1650,76473450488741795449864232),(1651,139104731414715),(1653,8153947324870419882025),(1655,4169419070954866581545),(1656,1212536),(1657,1026913634041495580),(1658,67103352950392209443446825),(1659,16711852185),(1667,1745049),(1668,15302287460),(1671,136351791128696),(1673,436899744678412305),(1674,11342651420),(1675,4464566979983315640356),(1676,508962289740226605),(1677,136350784495736),(1678,828751402348257308),(1679,136903493230745),(1680,4464612024227000295492),(1686,6899537200461755523101),(1687,2080952),(1689,1139548159443837101),(1696,140754468700347),(1699,36573990994972750305894436),(1702,4464598510128509558820),(1708,563017030409297997),(1710,4464440855001540362265),(1718,12349276184),(1719,1116958685332807721),(1720,60480119693379),(1721,837762449692139581),(1722,125352446599271),(1723,454910297112158237),(1724,508967238012543021),(1727,562996687833366573),(1728,454903697559068697),(1731,75566719230548173708025901),(1732,1153060609002528941),(1733,8855139785650119508053),(1734,136347495235608),(1738,62126433738769),(1740,92367097831431),(1742,2292179711696737701078854317309958),(1748,57181517660167),(1749,959355791273533464),(1751,138548666146840),(1753,9445872508950931505176),(1754,14295916701),(1756,120960776315028),(1757,32988100534289),(1760,51133398310982),(1762,463910896545333273),(1775,626473226597632971122566332603),(1780,138549807751292),(1781,131953744617584),(1782,131952737984624),(1783,12349308956),(1784,1153060609002873019),(1785,138550947848237),(1788,76473450488741795449765916)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x126416d85170691 0xb1c24384d71b52 0x1342868498809b 0x242426b84870106) (w 0x40a026c2c709ae 0x23e02382df011e 0x32a209ec3c30b75 0x190c2b641c989fa)) (q (w 0x16ac2b5405d80ba 0xb1c5888b6c83df 0x12cc2a585fe83ef 0x7ee2a585a683f3) (w 0x16a41dc83611911 0x80e2e986068403 0xe3c15583f31701 0x2e44371425b8722))) (q (q (w 0xa2c10f85190a0e 0x162c141806284d3 0x269a031c2c70b12 0x10c4450428389ba) (w 0x10b40ef42a9952e 0x52421d41df8552 0x273c1524117822e 0x94c4c685d3054b)) (q (w 0x25e04b87008553 0x2152168c1511309 0x86a154cc170552 0x47421f831f0642) (w 0xb2c1c3877903ce 0xb1c0fc411d931a 0x27c26781b90e26 0x1c842e98c17107a)))) (q (q (q (w 0xb7e001802885a7 0xb8638980031005 0x1d442e283d10cd5 0x1a171c28b176e) (w 0xc38b42e790f6 0xaa6154800685d7 0xbc6008800f054d 0x192179cd6f1061)) (q (w 0xa34105430387c6 0xc260b788ec8417 0x1a190c33f1699 0x21430f43418a5e) (w 0x3562042c32b0942 0x180a1a4c2b51356 0x1a1adc61308a6 0x10b407b435f936a))) (q (q (w 0xa944c6437d883a 0xdf450a8c42854b 0x18646d98619085a 0x156c677870086ff) (w 0x185c38b850d12a6 0xdbc4fc837f0e36 0x1d6c388437f8e16 0xdf21bfc61706fe)) (q (w 0x185c45488d70a52 0xdfe1bf80070e42 0x1e21c0c60d0e41 0x270c3824079836e) (w 0x25642f885f306fa 0x2d8a0dbc3810e42 0xfcc4e8437d845a 0x244c05a86068703))))) (q (q (q (q (w 0x2d6140827f0956 0x35b21c3c4c90d29 0xe660e385b104f6 0x2cc21cec1cd0659) (w 0x4b21dac8b9150e 0xe745a543d18496 0xf7611981b91112 0x189c26481cd02e5)) (q (w 0xb220b9c67d0d06 0x123c1da817307ba 0x209c259802d01de 0x13344f388891ae2) (w 0x124c40341738372 0xb1440a8003106a 0x130c25980e901de 0x5cc0dc84cd1112))) (q (q (w 0xc40740e98732 0xf76472800682e7 0x23449d81cd1539 0xe7414b893a811b) (w 0x13346e2822b011a 0x2b12046c02d0372 0x189c264803f039a 0x234164867d0d06)) (q (w 0x13340dc802d076a 0x35c441384b3091e 0x6e426689e71112 0x1e241cc80e90922) (w 0xc44323403f8732 0x17945c885e71712 0x1a0c31e80d4811b 0x2d942b782c90686)))) (q (q (q (w 0x7363d2846c81d3 0x16a00fc51b003d 0xb9422584690622 0xb540e68295003e) (w 0x18dc31f81e3009e 0xfb435086690d4e 0xb2200fc40100da 0x22c02481cd0d02)) (q (w 0x3a400f817700b7 0x8a43338a87039e 0x16e02d868a803f 0xb2400082d515d9) (w 0x198c34181cd01e6 0x1b426486a10cae 0x60dc805b0802 0x72c54386610365))) (q (q (w 0x6e4000829704de 0x7c145808c8003 0x35c401f80fd0002 0x222401684b30986) (w 0x123c2c485910372 0x62668827091a 0x73c3148bbb074d 0xfb45f5401f950e)) (q (w 0x7c11a8233052e 0x40aa80f10736 0x209c259802d091e 0x6e426688891ae2) (w 0xcac05785f48003 0x16e1928006803f 0x23625982c70fa9 0x2052074c2c70965)))))) (q (q (q (q (q (w 0x6e42668731011a 0x23626180010c32 0xbf2078c0f50df9 0x2fbc6a08ca901ea) (w 0x121c417879714f2 0x2360468001104e 0x6e426680e90fb9 0x1a3a046c08d103a)) (q (w 0x179c079c6ed0622 0x1c145896b0bca 0x21cc0e7845700fa 0x73a0bbc4cd044e) (w 0x25ac2f285e701e6 0x3ce266828b0452 0x263429788e71991 0x207c0bb80f3000e))) (q (q (w 0x1b843d680fd0f1e 0xfc00088270b12 0x184c40f41778372 0x20520bbc00102ee) (w 0x23440c81770986 0x37c06b827c82ef 0x174c4c6817b141a 0xfc3c387df0c26)) (q (w 0x13340dc80e90002 0x37c6c5417782ee 0x162458b898d1016 0xfc0bb8797104e) (w 0x19b406a408d811a 0x15bc0e7808b05aa 0x12cc018c031046a 0x6e401f80fd011a)))) (q (q (q (w 0x10c403b408b899a 0x32a462f80f507d2 0x23cc3e98bef1a82 0x308203bc2531092) (w 0x14bc4c6807d11ce 0x11540798843000e 0x12cc67a85890062 0x6e42668077104e)) (q (w 0x404583bf01fa 0x1e743e386fb007e 0x1dc261883480ef 0x1f61df8cf480ef) (w 0x22c03b8453007e 0x114c67a40778002 0xfc000808b077e 0x403e808a811b))) (q (q (w 0x38c02a407d807e 0x2124018801e82ef 0x6e426684b3106a 0x234261803f01fa) (w 0x1f423a808b089a 0x309200fc0770002 0x3cc3a18007037e 0xfc07e81b910fe)) (q (w 0x423b8475011a 0x1dc41385891ae2 0x1e740bb8811099a 0xfc0458927003e) (w 0x403e8475011a 0x1644413400180ee 0x3bc39a40018002 0x1534510401f8dfe))))) (q (q (q (q (w 0xfe0f280068063 0x16940e38be902c9 0x169409c40779086 0x2d6c417407d9086) (w 0x184440c87d9109a 0x252403b807d1086 0xec42d283c70e36 0x202a03bc5b11086)) (q (w 0x16941d88077114a 0x16c442183c70e36 0x1fb4564826280ef 0x2b2a03ec27301be) (w 0x1c6c001880b01ca 0x37b438d407d80fa 0x1c6440580030117 0x1bf2046c5c70c1a))) (q (q (w 0x3ce2f885f70b92 0x173405a8361112d 0x1f4089873c816b 0x16b440c80ef04a6) (w 0x202c05a87971086 0x210c04682530006 0xa94022408d8f2e 0x210442182530ba6)) (q (w 0x2d6001880b0f2e 0x165c4218b2d0089 0x2344208797016a 0x1e5c001880b075e) (w 0x311417d408b8116 0x202c2e68d410be2 0x94c6f6871b0006 0x21845a3408d8f2e)))) (q (q (q (w 0x1f439e83611032 0x1e5c1298ded0e36 0x1734045861f096e 0x1e5c12980031016) (w 0x23403b8ded0e36 0x240a38818811b 0x202c129808d0852 0x1f439e800302ce)) (q (w 0x17346f6871b0116 0xbbc022407d8f2e 0x22c3cb8843088a 0xc405807d1082) (w 0x1c32022cded0e36 0xc405407d8562 0x2362e6827e8117 0x1cda05ac0f11a81))) (q (q (w 0x2d43cb40f18b5a 0x44e333873c816b 0x3d453880710282 0x2d43cb8ca91a82) (w 0x1a038c045105e 0x1d740b78cd11512 0x223c39e40b5808a 0x29e43cb8253016a)) (q (w 0x1c6c405882f00e2 0xdec00940718116 0x256440c85ad165a 0x1f6205ac797000e) (w 0x1d7401b80b50342 0x1c453c861f008a 0x30cc4b241398b62 0x284405a879707e6))))))) (q (q (q (q (q (q (w 0x1d744058843006e 0x1c609c8071008a 0x35340e580cf00f1 0x6ac40c844312ca) (w 0x275407885fd0282 0x149427980af0446 0xfcc37e841d0e7a 0x3cc2f980eb09fa)) (q (w 0x1d744ac87bb0dde 0x210c222860d008a 0x44a03cc0711016 0x1140a08acb01be) (w 0x1e4045871b000e 0xd4c523873c816b 0x95425b80c101be 0x2bf4009c0131596))) (q (q (w 0x2a3c2e58843088a 0x1c4045871b016a 0x2b2a05ac80b00f2 0x17c430f801301ae) (w 0x1c6c05a85b112b2 0x202c03c80710116 0x37c4bc8d8a8027 0x9bc23740718182)) (q (w 0x2e2458487150c62 0x100c3f783490492 0x100c4e08c52816b 0x31c58481e081d7) (w 0x3c614682b712c2 0x2b2a079c0df1595 0x3cc39e841100e2 0x22c00988410e36)))) (q (q (q (w 0x9dc6f540139016 0x20fc40580030e36 0x90c00340718026 0x3ce29c80068117) (w 0x1a089c533000d 0x148c00341398a6a 0x59610e8006828f 0x1a0bbc53d000d)) (q (w 0x86c00341b38a76 0x7360f38006837f 0x151a0f1c1f50a85 0x149c00341e583ea) (w 0x86e294800683cf 0x1a10ec1f50a89 0x7d403441eb83d6 0x88e122800680d3))) (q (q (w 0x1a02fc05f000d 0x86400341db83b6 0x8ae3db80068433 0x1a121c9bd000d) (w 0x30940034245965a 0x9f6616800684df 0x1a04dc09b000d 0x307c00342979846)) (q (w 0xb264578006854b 0x1a16ac45b000d 0x1e8c00342e59396 0xbee5dc800685df) (w 0x1a17ec53f000d 0x271c00342418482 0xc964e780068623 0x1a1a9c55d000d))))) (q (q (q (q (w 0x88400343999b12 0x7a60f480068443 0x1a1cdcd33000d 0x1ec4003439d8b06) (w 0x2560fa8094875f 0x10f2003c11d000d 0x47646b8c611392 0xdbc0098653107d)) (q (w 0x1c6a0fac8411086 0x6fa0fac1f50006 0x176418d831d039a 0x16741c6823d11a2) (w 0x1c843fa8762837f 0xe3a18ec7430076 0x36d421580e50786 0xe3467b831c871b))) (q (q (w 0x210c30b88491022 0xdbc2f1431d8c36 0x1d6c2bf431d863a 0xec618e8277071b) (w 0x4f42dd83c90afd 0xc7618e83b1182e 0xec618e861110f1 0x26321dac8290639)) (q (w 0x10443cc86ff0632 0x1c2c4fc82eb105a 0x1c7c1da83bd0e26 0xdbc1d882770b62) (w 0x1d6c01443b58006 0xc7430883b50793 0x1c6416f837e876b 0xec413b83b512b2)))) (q (q (q (w 0x7da16fc31d0c22 0x256c3ee41f7890e 0xdfe06e8a62863b 0x1c221d8c0e31b55) (w 0x1ac437f43b58066 0x14b438f43df8e5a 0x100600783b487d7 0xd962ce832506c9)) (q (w 0xbbe1b1838305dd 0x20d41c1c5bd0fbd 0xaa42ed83530442 0x16841b287988443) (w 0x17540df44078b62 0xb2c00386ad064a 0x88416f8799187e 0x168a003c2a90b62))) (q (q (w 0x2b34003823d07ce 0x6fe60b82a9080e 0x1e64110c5d70489 0x16c45668007037e) (w 0x36c63640078552 0x1c8401d87630fbe 0x1c1dc881f19ee 0x16c467840078552)) (q (w 0x6fe175880681b7 0xc7211ec40b0415 0xb7c3a0840502de 0x1872154c0db01be) (w 0x1c2f142eb8b62 0x9141cf81f0863b 0x9742d887990ba6 0xc7417585b301b6)))))) (q (q (q (q (q (w 0x976146896083e3 0x7c401480db0182 0x9dc30e42eb800e 0xa42d880030dfe) (w 0xc64175800703e2 0x1c0f8802901b6 0x86c4e480f685d7 0x1c7c4548c6111ae)) (q (w 0x7c401480030afe 0xc761758c17000e 0x318446b81490879 0x9dc00382df116e) (w 0x9dc59b80db01ae 0xc64175831d0552 0x1c0f8802901b6 0x305c0f883cc8553))) (q (q (w 0x30412e871e85bf 0x36c18c82df0dfe 0x1c0f880290006 0x36c4ac829681b7) (w 0xc15482df0e36 0x1e00381f10052 0x36e1ac80c706ed 0xc4203ec4d900f9)) (q (w 0x4420041f184a6 0xa5e022875c84bb 0xaa640a8c130e2d 0x1da438580030791) (w 0x1d6a16fc60f0b4a 0x6e40fc42eb8c1e 0x3da0fcc4cf058e 0x174425384a30636)))) (q (q (q (w 0xaa40018c1d03f2 0xef425a87130342 0xa400183b30f72 0x2e542d8809705d6) (w 0xb7c30785a50ed2 0x1c2c00187ce81ef 0x5ce0b9871e8343 0x7e63078df110a9)) (q (w 0x16c45ca8b19012d 0x6fc30788550732 0x97200ac01503f2 0x318421081f98a42) (w 0x171c30788d70be2 0xb4c3804015802a 0xaa6307870b172a 0xfac169c621000d))) (q (q (w 0xaa41e3883d012e 0x5407b85a50b62 0x16c43cc860f013e 0x5cc10f80f6813f) (w 0xaa627e8015013e 0x6fa16fc28b000d 0xaa42f585150946 0x5cc16f8403000e)) (q (w 0xa407b8015013e 0x563f1860f013e 0x330204fc28505c5 0x18843b140f7802a) (w 0x186c50f88490076 0x3dc3908c170b72 0xe32142c007002a 0xaa630d80f7002a))))) (q (q (q (q (w 0x71441a84f90fbd 0x8a416988490c2a 0x3dc390857f000e 0xa1405480150552) (w 0xa2c4b54015802a 0x3de13d8d2e8153 0x71601d801501fa 0x30e07680c301fd)) (q (w 0x6ac28a828f1259 0xa160898b5681db 0xaa614585110bd5 0x1d0416fc403000e) (w 0x1fdc4528bdf0e66 0x305c1e386ff04f2 0x5439e85b10e86 0xbae308876885c7))) (q (q (w 0x228c005886d0171 0x16a41dc83610402 0xd842a485a28017 0x171c1ef824b0772) (w 0x2e62d282e30e46 0x1c8c1ef824b0015 0x21a439c872705c6 0xc39980b90e82)) (q (w 0x1bfc1718723000e 0xb4c3a0400b8e86 0xb8c39186110c12 0x1b0a05cc7430dfe) (w 0xc4c2538c11033a 0x169422882250976 0x1d0c17180b913f2 0xa2c0ca400b8016)))) (q (q (q (w 0x1cb466980068173 0x1cf400587390dfe 0x2e1718723002a 0x2a0cec28b14b9) (w 0x2e4003400b84ee 0x89620182a88403 0x1cf42d288a70e66 0xaa63a18007002a)) (q (w 0x1c15486210dfd 0x1d0a154c2e30e46 0x2c37382a90c22 0x1d040058bde8553) (w 0x1a32005c7430552 0x14242a742a98a2a 0xfec27386310d52 0x1bb40e742d3881a))) (q (q (w 0xb4c3d788ed046a 0xc26680010372 0x1c8a169c3fb0806 0x1ca416982e3918a) (w 0x2c39f80030dfe 0xaa627e82a90e4e 0xaa61548a0713b9 0x78412880d100cd)) (q (w 0x177c2438cdd15b6 0x2632033c4cd0bc2 0x19c39c40d19582 0x1cfc39486bd01a2) (w 0xd9c46287230016 0xc37f82a90516 0x152c4df874280cf 0x346005873f0002)))))))) (q (q (q (q (q (q (q (w 0xb8a0f0c4530e85 0xc37f81e101a2 0x170c3c840d18e4e 0x17ac2f28b09081a) (w 0x19c394872d16da 0x99406b823a83c3 0x174c129828b0477 0xc37f87430e4e)) (q (w 0x346068873503c2 0x7860688067043d 0x7841b38253064d 0x19e03380d10806) (w 0x77c29080f51bbd 0x35042f88c5f083a 0x18344ac87270e82 0x34603387410e86))) (q (q (w 0x1bfc0efc2730d2d 0x16b439a41e18006 0x35433a8155019a 0x40dc82350a9a) (w 0x1d044ac80030e52 0x18ec264874300ce 0x131435e82f9074e 0x336005873f01a2)) (q (w 0x3340aac1e10e45 0x9ac2ca40cd8e7a 0x110c27684eb06aa 0x249430181710e6a) (w 0x1c8c0008b890a96 0x3342b0860b03c2 0x1cfc35e874301a2 0x19c3a089590016)))) (q (q (q (w 0x1ce40d58398819b 0x2282068c60b0e62 0x17c462f83e909ee 0x166c3e4827f0be6) (w 0x13f41c0426b8bfe 0xc601882dd08de 0x1cf414a83f5032d 0x6e414981cb01a2)) (q (w 0x152c135860d099a 0x256406687270002 0x1cfc03387410e86 0x9ac30680310016) (w 0x1d0c0e580d10e7a 0x1ca435e8293052a 0x334033874112b2 0x152c39381b9099a))) (q (q (w 0x1c8c005873f0002 0xf8c6fc403183c2 0x1b1c63d85f118be 0xf9445040678c16) (w 0x17346a080f518be 0x22841948bee819b 0x219c4e840d184a6 0x294a0cbc7270a6e)) (q (w 0x65c06882ff087a 0xdbc67380cd0c1a 0x33601884450e4e 0x1ce2068c06d14e5) (w 0x1d0a066c743019a 0x7ec30f41978c1a 0xb6c1628561192a 0xc439682b1067e))))) (q (q (q (q (w 0x2c39f80cd09b2 0x1cb20cbc19702aa 0x35040e483f3161a 0x3340aa8727032e) (w 0x19e2e68066819b 0xc4066873d0e4e 0x9a41ad40cd8e86 0x1d0c16784b5059a)) (q (w 0xc439486bd05ce 0xe720aac0cd0e82 0x228422b81390696 0x155c2d786030ba2) (w 0x1af405a8613059e 0x2e401887430e52 0x1cf40aa873909b2 0x3343a0800b0e7e))) (q (q (w 0xb3c2228912832f 0x1d0c0cb836704a6 0x1cf406687410062 0x88c1a6858083c3) (w 0xfc03a41398272 0x80c140827f02be 0x94c0f088a10272 0x65c1b382fd0ba6)) (q (w 0x1d0c22282cf0172 0xc40aa873909b2 0x1cfc39e80cd0e82 0x1ad468e41398016) (w 0x1bfc13980310e7a 0x1d0c09c87230006 0x13445178c548273 0x5e42a88c0482ab)))) (q (q (q (w 0x18bc176865d0d5e 0xbdc2808299043e 0x144414582311612 0x3343a080310e52) (w 0x8ea066c0030272 0x1bfc39385d304a6 0x33606687430006 0x4e600586850e7d)) (q (w 0x1b8a0afc2310ed9 0x137c2334179987a 0x174c04f83c10e7a 0x33439486bd0e86) (w 0x2c39f80a90452 0x3740198daa832f 0x38c13d403381c6 0x1ccc0e38727131a))) (q (q (w 0x7860058def019a 0x7ee4c682410065 0x1ccc0f087230e4e 0x256418541e1819a) (w 0x80e12a80cd0e66 0x173406687ab0e85 0x5d400f80fe8477 0x1bfc10180c10476)) (q (w 0x1c9c066873301c6 0x4e43b6401f8e82 0x8c406687290d7a 0x95400f82648273) (w 0x7e39e81e10272 0x94c09cc03304c9 0x3343998727003e 0x33409c8732803f)))))) (q (q (q (q (q (w 0x4e412987268273 0x80e4c687268273 0x1d0a0cbc28b032d 0x1c9c0cb874100ce) (w 0x1d0a033c1e1003e 0x4e403387230d6a 0x18343f4401f803e 0xcac06687aa80cf)) (q (w 0x2cd439641398e86 0xc1c63541978e6a 0x65a0f0cdc10c6a 0x162c2e285190f22) (w 0x132c0f085e70bd6 0x1ca439a872d1976 0x2c39f8bb7019a 0x8ee262815e83c3))) (q (q (w 0x1ccc3a183d103c1 0x1d04145801f019a 0x10439641398272 0x63c0ba810501fe) (w 0x30407180330dfe 0x4e406687330e52 0x88439341398406 0x79c45082030066)) (q (w 0x128c06687330366 0xc3431a41398272 0x78612280328367 0x174c3a141e7931a) (w 0x80e0198253064a 0xb92110c59d05dd 0x26320f4c1e903a6 0x33439987270406)))) (q (q (q (w 0x237c290803c8407 0x7c1ea8196807b 0x25ec3a0419787ae 0x4e439c84fd0a2a) (w 0x182c01e42418406 0xf432c8740807b 0xf4c1f982030482 0x1af411d403d87b2)) (q (w 0x1cfc10180cd0e52 0x65a11dc01f0016 0x121c2ca824d00c2 0x1ce400f83d707b2) (w 0x171c06687330272 0xf439e823b0e82 0x1434120873c807b 0x18610181390e72))) (q (q (w 0x1a6c20c828b176d 0xc3415c82170cee 0x126c24c81af032f 0x12fc06687290106) (w 0x4e439c801f090e 0x8ee101800b0e7e 0x18a4276835d15b1 0x105439a869b0f96)) (q (w 0xc340cb88250c6a 0x126406981a70556 0x1ccc39486bd0936 0x7c24384bf019a) (w 0x2c39f81390e72 0x18411d83f30406 0x260201ec3f3007a 0x22b437f83c504e6))))) (q (q (q (q (w 0x69c3f387410c1a 0x184435849b0e46 0xaac24384bf0d7a 0x2c39f8203009a) (w 0x1ccc125812d0e6a 0x4e439c801f019a 0x34e145877480c3 0x1d0423080610e59)) (q (w 0x4e439c80cd01a6 0x1cb201ec03d0406 0x2c39f803d0106 0x80c09c8739003e) (w 0x361c3ce400b8e86 0x148410d80f505ea 0x199a00fc9590be2 0x544218007045a))) (q (q (w 0xf601d8763108e 0x1d8c04a86211091 0x22aa030c0070076 0x20d40ce88490706) (w 0x15fc01e800b00c2 0x210c003803b0ec6 0xf607e8847002a 0x2122030c3c305d1)) (q (w 0x3f42bf80610172 0x1d8c26a8007007a 0x211c00a88430076 0xb3460a855e80c3) (w 0x3942158055103e 0x2c0a066c0150076 0x1d8c00a88430512 0x33400580070076)))) (q (q (q (w 0xf403088350afe 0x204a01ec84701fa 0x31f401880618822 0x1c60b87690ff2) (w 0x2d4401840cd84ee 0x12f440880cd18fa 0x210c60b88a70fbe 0xf43908277002a)) (q (w 0x28ac4084031908e 0x305c3ef85b510ea 0x1c8413b80151086 0xc441a81ab007a) (w 0xec3b18847000e 0x107c0f88c0c8063 0xc640c1826f085e 0xe6a01ec0030e42))) (q (q (w 0x30844c640cd885a 0x7a07ac253064a 0x16c421881d70c3e 0x6b41b8401f8062) (w 0x3ae20180eb06ea 0x2e4078803d0015 0x1f7c15880eb0f3a 0x20d401884d91092)) (q (w 0x1bec3e3803b0ec6 0x37c0c1826e807b 0xf41f984110016 0xc158872101d6) (w 0x1bec3ce80b90fbe 0x1d8c41a84d91092 0xf63e380310076 0x99413d88b70065))))))) (q (q (q (q (q (q (w 0xf440888cd025b 0xec2d8879d04a6 0x2c5c408403d8062 0x18620cbc79d0273) (w 0x103c27e85f11a5a 0x1f1c37d83730016 0x25643ef8031106a 0x33ac6a0419d807a)) (q (w 0x33bc07a41c98392 0x25643ce819d1086 0xf43ef8835032e 0x2a01ec03b0ec6) (w 0x304072893b02ce 0x1c84001881114fa 0xec3b185b1007a 0x2a01ec7df0062))) (q (q (w 0x20441a98095024e 0x714421803d0006 0x67659b81978e42 0x14ac30c8ca90f39) (w 0xcac07a41d7807a 0x82207ac197007a 0x189c0ee80570352 0xa246ca83ef011a)) (q (w 0x1bec1f9880101b6 0x11fa02bc2350f8e 0x37c084810d001a 0xce44c486ad04ca) (w 0x262c29b89fb181a 0x68c02b8a530bea 0x8d43ce825301ea 0xcac0eb884309be)))) (q (q (q (w 0xec3b1819d007a 0x7a006c031032e 0x33441ee401f86e6 0x21400f800b02de) (w 0xec3b1803d0b62 0x36e2006c00d0062 0x65c07183c50852 0xa244b3800d1022)) (q (w 0xd4c04a82290016 0xec3b1800d1022 0x8a404f400d807a 0x16c407b401f8152) (w 0x2c20b80310076 0xb9c6bf868e8063 0x7143908139051a 0x1bec3a788430f3a))) (q (q (w 0xec3b1803d0f8e 0x36018800d1092 0xc6116851114b1 0x2a01dc42b0015) (w 0x60c005403d81c2 0x1ce039800c80af 0xa5a042c169081d 0x2363af801505be)) (q (w 0x3460b82eb0e01 0x54204ac75f0006 0x2a61c8809f9436 0xa645c786b70dd5) (w 0x162410b849881c3 0x5b42f28413035e 0x2e3c5db851501a6 0x3de1638ae681eb))))) (q (q (q (q (w 0x25e2d880970ec5 0x31f408e410999ee 0x305c00680950c12 0x1d4c00187010b62) (w 0x2343b0410d8212 0x1d4c2d88095021a 0x9dc04b408d8212 0x42613d808d811a)) (q (w 0x2a086c8bb0d45 0x394005411d90de 0x4e665a83ee81cb 0x1d643a980c50e99) (w 0x11fa0b4c2970ec2 0x10b45cc416d877e 0x11cc2be4183883a 0x171c30c8c42832f))) (q (q (w 0x68e158804c833b 0xa120d4c47b18f5 0x297c12380a100d2 0x10b4501825d0002) (w 0x6a424188170862 0x152c363819d002a 0x1a62e386190c06 0x1f2c43184871941)) (q (w 0x60c501825d02f6 0x6742418817085a 0x171c30c86c7002a 0x26541f8825c8143) (w 0x28423d818702b2 0x152c2ac806900ea 0x1b2c30086030b32 0x1a60ce85c70c32)))) (q (q (q (w 0x28650181a31941 0x1a6034847918f5 0x68e034847112f5 0x23a43e080a10969) (w 0x2e6412e82a7078a 0x14c40898011001e 0x113c2388a930346 0x186400a806908a6)) (q (w 0x202034c19d0b8e 0x1b1c2278011001e 0x14c40ce85c70c32 0x44e20e8c7a8103) (w 0x14c4295819d1942 0x254c0bd81b68347 0x113c2a980290006 0x1b7a0bdc5c70c32))) (q (q (w 0x3c474803512a6 0x1a40ce817b0022 0x68c298852b09fa 0x2064bd80358102) (w 0x23a426581f70e1d 0x4a403483ab0306 0x4400782a702a2 0x280c01a80670f66)) (q (w 0x1b1c0ce80150226 0x1a604085c70c32 0x5414284a30141 0x60c47486190f66) (w 0x1b1c04080690b5a 0x171c01a80670c32 0x15f2034c19d0226 0x11cc01a86190bf6)))))) (q (q (q (q (q (w 0x128c650408180d2 0x5450184cb03ee 0x19c3d984531732 0x171c01a808111d2) (w 0x67408980690c32 0x25ec2e386190aae 0xc3a94067806a 0x19c216897a80d3)) (q (w 0xf144684035806a 0x141424d40678852 0x13343ac40818912 0x136432d40a1897e) (w 0x61c1df80528227 0x4a60d787fe80a7 0x26401c84350599 0x2c402a80fa8073))) (q (q (w 0xd4006409982b6 0x2c61ac897e806b 0x261a07dc9530e99 0x1e620adc0150ac2) (w 0x19a0bdc00d0efa 0x19e3f485370a4a 0x1f720c1c28d0015 0x1094005419d806a)) (q (w 0x2bc61a88408347 0x319c00a82f2815f 0x66e0cd84fa8353 0x71638b84d50e35) (w 0x2a0ebc387068d 0x20b43ed415782ae 0x174c1228caa83e3 0x7de3cc800d131a)))) (q (q (q (w 0xd8c1e2841b071d 0x30fc19981be8407 0x5c404381ce8413 0x1df400081b90142) (w 0x21e0e386e9105e 0x257c08380050c89 0x2edc3c9808709be 0x8a437487b512d6)) (q (w 0x7c419828b106a 0x1637487b51066 0x1e4c33382090015 0x361c2f8401f8452) (w 0x173401a860d18be 0x1e4c002801f106a 0x7e229800c800b 0xd42043c6130019))) (q (q (w 0x2c04dc78d0136 0xa40068613095e 0x73e21783ae8143 0x1ea436e874f0015) (w 0x73c11542098026 0x174c13f82091892 0xa4242800d04a6 0x2843c685b10bb6)) (q (w 0x9941cf86de8143 0x342e3824504a6 0xa20e7c80f0f1a 0x2840e742098c16) (w 0x73e003880c8143 0x85e36780a18142 0x17204dc09b0019 0x745c78bd3187a))))) (q (q (q (q (w 0x283408d89f10286 0xa340b787a91b76 0x1e3400685d30816 0xa43058613101e) (w 0x201c006809b0016 0x203a00ec2170ea6 0x4c3d486dd0e9e 0x99200ec1cf003a)) (q (w 0x94c12286df01ae 0x743c6800d0b8e 0x2a00ec0a10e22 0x201a00ec01d0136) (w 0x7ba02ec01d0cf2 0x1b433986af0422 0xd0c19e806d87da 0x18340ba89fb067e))) (q (q (w 0x134400686dd0052 0x74403850d0462 0x17602e87530d9e 0x8c43d486dd0ed9) (w 0x7402e84d1101e 0x824006405d900e 0x5e204dc05d0026 0x2862f28b910b86)) (q (w 0xa2c28a80290c26 0x1ea436e809b101e 0x4c403801d001a 0x1b64308405d80ba) (w 0x203400a880b0052 0x34403801d00ba 0x137c3b6401d93f2 0x2d428e405d8452)))) (q (q (q (w 0xc3c55482350452 0xe1204dc403135a 0xc2c16640b585ea 0x5e6306800c8237) (w 0x1c6a0e7c4330735 0x320f7c71d002a 0x18a433f4209889e 0x1f6c00a87d8842f)) (q (w 0x126024868a8457 0x1e2116c9a71b39 0xf140c64079806a 0x8ee13c85be831b) (w 0xfcc21581830bd5 0x1de00a80768307 0x7da120cafb0351 0x545ec41f7800e))) (q (q (w 0x9360228c80848f 0x462135c4b10019 0x9d404b4119802a 0x9be1298364812f) (w 0x32057c491015d 0x54223423b8476 0x6e00d805084f3 0xdf2028c357046d)) (q (w 0x13744ae423789aa 0x19e19580668527 0xd22015c22f0055 0xa3463742a9881a) (w 0x4b6003812c858b 0x352102caa90409 0x174c00640d589be 0xb762d6800c85a7))))))))) (q (q (q (q (q (q (q (q (w 0x3216fc5cf0019 0x111400642e38ba2 0xba6304800c85cb 0x32175c60b0019) (w 0xb3c00642ed8bf2 0xbbe2aa800c859f 0x32179c5590019 0x117c00642f588b2)) (q (w 0xbe6308800c85ef 0x32183c4570019 0x17fc006430d8c06 0xc66300800c8623) (w 0x3218dc5fd0019 0x484005400d8c0e 0x47e08f800a8243 0x2a092c1250015))) (q (q (w 0x37c005431d8872 0x36606c800a81bf 0x2a192c4370015 0x17c00541818302) (w 0xc9e20f800a80bf 0x2a194c42f0015 0x614005432b8862 0x5f60be800a830b)) (q (w 0x2a0a9c1530015 0x4c4095400b829e 0x39e09880e68257 0x62a0a7c1310311) (w 0xa8c37841318262 0xb3c24387ca8313 0x7c3f0418b8a96 0x4841524333982e)))) (q (q (q (w 0x6e00d8104854b 0xd0e01e803b0729 0x23521a3c2090631 0x17c0a943498836) (w 0xedc00f811082a7 0xb3c198411186c2 0xd362688d788697 0xfbc323808915d1)) (q (w 0x16415783148113 0x57202cc5170812 0xbc4180415d82c2 0x58617282e305be) (w 0xc5617182df1941 0xafa1a8c2e50621 0xd4e0f284a7017e 0x110205fc0bf13f1))) (q (q (w 0x38c06f810b0606 0xc7c01a81db04ce 0x42e0c385750ae6 0x42e08581c3059d) (w 0x1d320e1c0010ec1 0x43ac87550ac6 0xa416784b91966 0x76e2a583c5077e)) (q (w 0x76c03283e31905 0x15d42798573063e 0x75400a8d0f0682 0xbcc2bb81870216) (w 0x158400181ee8217 0x76e0cf81a083ab 0xa40df8173051a 0x42c12e841b064e))))) (q (q (q (q (w 0x15cc18f83f3006a 0x17aa085c34109e6 0xd4c0854303851a 0xd4e18f84f3006a) (w 0xc7c085879503c9 0x522085c4f3006a 0xc9c50b80e71882 0xc7c1a9810b04ba)) (q (w 0xfcc18140e789e6 0xc9c0b9810b89fa 0xc7c01a825d0836 0x452f430389e6) (w 0xc7c167810b064e 0xc0c13984f30a96 0x3a440d410b81ce 0x1943ed8605077e))) (q (q (w 0xbcc16781870372 0x42c45f8a0307c6 0x15cc2a5831f002a 0x39c181857509e6) (w 0x4400782d080cb 0x3a620d83c501c6 0x2114085c1c3059d 0x54181827300ca)) (q (w 0x196073854b006a 0x1d84419806f0fb9 0x39e17883ac80df 0xc7c0f2841b13f1) (w 0x7520e1c2ff006a 0x106c40681c303ee 0x7cc3cc41c3802a 0xc7c0e18a0309ea)))) (q (q (q (w 0xb7404941c3802a 0xd743f24093803e 0x153c0d786ab0c52 0xb1c3e589170322) (w 0x121c049881d12e6 0x1f0c3ee83510496 0x13f401a85610dee 0x2cd20c8c0870386)) (q (w 0x221a0f9c2af0f22 0x13d42798191051e 0xd418f81e509ca 0x1fc441941918076) (w 0xd427e83f30322 0xb3c1a841918076 0x171424c81f303cb 0x17042c4858b0b86))) (q (q (w 0x1cac26b828d0bd2 0x3c47480930536 0x9f465082f10022 0x13f41f98191028e) (w 0x106c0e18087063e 0xa3c41b400f8076 0xc6a008c3f30076 0x2c2a0a3c01f05ba)) (q (w 0x203c26b81918562 0xa20f9c7dd1066 0xa6e27e83f31616 0x21c14d82b10051) (w 0xb7c474429b801e 0x26343c342af85c6 0xfcc4b280c105a3 0x1940a387d10f9e)))))) (q (q (q (q (q (w 0xa6c043831f055e 0x5841a8429b801e 0xc7c14d8d75059e 0xd4214dc0870386) (w 0x110c18642af810e 0x51c40a82af16da 0x3c40387d5010e 0x19418f829b062a)) (q (w 0x21c20d8028801f 0xa6c00887b28537 0xc7c007851f0682 0x2bc20d880e8023) (w 0x3c01a85610022 0x9b412c87908023 0xab419789a90f96 0xb1c01180c7166a))) (q (q (w 0x20744b283551366 0x1fc437b87c30fba 0xf9c1938073028e 0x13f41f9803507a6) (w 0x1940078341010e 0x221a008c1c30022 0xd454b83410516 0x3c28f831f0022)) (q (w 0x4600f830c801f 0x1d643a4828f01e9 0xc00e40238ec2 0x2be1c582be80cb) (w 0x84207ac0e51305 0x63c02041c38a2e 0x304019810501fe 0x41616081568083)))) (q (q (q (w 0x29f207ac0f50726 0xec6dc418f81ca 0x4141a1421181ca 0xfe01f827e820b) (w 0xbdc16f819b0759 0x134c3ed419b85ca 0x936639824d1062 0x3f412b82550769)) (q (w 0x9b600f831884b3 0x162007c00f06d1 0xb3c18d40598676 0x2ac4bf880e8537) (w 0x19241278271162e 0xfbc0d681a50c52 0x12411f81b9074e 0x1f7426087c30dee))) (q (q (w 0x136a024c79b1066 0x2ae41987c30dee 0x1c7a0dcc2d30f35 0x1263ee80ab0092) (w 0x1e6c055c2d303cd 0x245c0e188d883cf 0x8fe14486548387 0xde41ac812918ad)) (q (w 0xac426b83fd128a 0x2fc3ee8833010a 0x37c06087c30dee 0x2fe13980e3101e) (w 0x10143ee80851451 0x37c3e186f7017e 0x1d205fc0e3101e 0xa02094cca106be))))) (q (q (q (q (w 0x484359411f823e 0xa061758284849f 0x992142c98d0f25 0x3940df42ad84b2) (w 0x25640f042af81be 0x7863c982851066 0x35c35982450f25 0x256414281e1037e)) (q (w 0x93c00540d79066 0xb4c01f41e180be 0x47e169811e807f 0x47c03a818103c1) (w 0x94c01f82af03c3 0x1ba43a78245037e 0x1e4c16980d70f6a 0x21c16981e4849f))) (q (q (w 0xc3c04d866a850b 0x2bdc10f89ad0b86 0x4a204dcb090806 0x152c18683070412) (w 0x26c04382850002 0x1ed4374827f03d6 0x94c01f82d3105e 0x35c00e824f0f26)) (q (w 0x2582094c0071062 0x9cc67982670182 0x740df81290eb2 0x9140f0412981ae) (w 0xfc094828d055e 0x35c3c982d304a6 0xabc13240d7837e 0x1e4c05580d68253)))) (q (q (q (w 0x4a6684812881af 0x4a40b78cd101ad 0x38c4f0879283c3 0x7843ac81eb84e6) (w 0x93e093882e83c3 0x328412782eb1885 0x20cc4ac84210866 0x4a40f08717095e)) (q (w 0x59c07041e181ae 0x1ed43748717049f 0x20cc06b81290512 0xc6a133c1e10852) (w 0x21c43ac4197832e 0xbbc0cb859b000a 0x35c007882f156a 0x99c20d8ca10852))) (q (q (w 0x3e0f08427062a 0x1ba40078c6902bd 0x20cc1b780d70f6a 0x2d02007c1e10852) (w 0x143ac419781c6 0x7864498716800b 0x7ae06b81eb0009 0x20ca133c2eb1a81)) (q (w 0x20bc3c9826701c2 0x35c14487b50dd2 0x7ac38b8167001e 0x7ac38b81270252) (w 0x12007c0d70252 0x6fc06b8793118a 0x35fc3234005801e 0x3842e285c302d6))))))) (q (q (q (q (q (q (w 0x3e20882890bce 0x5441788dd1065 0x745a887d4837f 0x9dc3fb81bf04d6) (w 0x20c400a882f0252 0xa240f080d7000a 0x5441782310252 0x1606b80051062)) (q (w 0x2ea06bc0e513c1 0xb4c186831105ba 0x4a6129803e8177 0x9fc18c84ab05c9) (w 0xb3a0dfc2d3061a 0xc320f0c54b0002 0xcac2f941eb9416 0xf1401e810484cf))) (q (q (w 0x73408b403d8076 0x494090843b0432 0x41602f81570016 0xa2c41f84d50329) (w 0x7363a58298824b 0x14543ed824100f5 0x7dc2bd875f0356 0xf4014407b800a)) (q (w 0x1d7c092815b00f6 0x15c00281f70af6 0xb9451883108053 0x3374128407b92a6) (w 0x1ea092c58f06b2 0x78409283750bc2 0x1ea092c2b109b2 0xb8c039407b83c2)))) (q (q (q (w 0x4a408f807482b7 0x2b4c6328787023f 0xcdc1f9815700be 0xc8c0da82708433) (w 0x164417280a30a96 0x311c4a9807d0ad6 0x20141548d9911f6 0x142411a84d90562)) (q (w 0x37c10c81ad05a2 0xb4c12240a3800a 0x15c05180128433 0x39a051c02906de) (w 0x47c0e0807306be 0x4a4169824505fa 0xb3c172808704a6 0x39c6a3878681cf))) (q (q (w 0x327c08f40e7922e 0x6220e0c08704a6 0x249c09281cd0466 0xac424e85910546) (w 0x7043c384d9010e 0x161a092c00503c2 0x94c08f834f0446 0x13f40924189810e)) (q (w 0x37c07e800501ce 0xd3c111858481cf 0x4960438253023e 0x784092807b0f0d) (w 0x1f203dc087000a 0x8142ee8adb0f06 0x1e1c28985031966 0x62404381e1028e))))) (q (q (q (q (w 0x1ec27e8497092a 0x39c0d681a51462 0xa4051800501be 0x189432f81b080f7) (w 0x1f657480210916 0x1f144a788fb100a 0x135c3a4836f0026 0x28e00282b11586)) (q (w 0x315c24f807d0931 0x1d1a03ec2b109ae 0x28c03e84fd0312 0x1d3415882a91586) (w 0x1ec3a48029000a 0x741e2821080f7 0x8a40e6407b80f6 0x2472051c28b0356))) (q (q (w 0x4963a680e78562 0xa403d81130146 0x72014c00501fa 0xa602b8029007a) (w 0xf64ac817904cd 0xb3419c801f02d9 0xdd4189846507e6 0x72c17289b1036a)) (q (w 0xac426c8cb1128a 0x5b6285820480f7 0xa401e80df144d 0x14286806e8053) (w 0xc003871c80df 0x3940038a7c8313 0x4720d8c189003a 0xa40d841c184b2)))) (q (q (q (w 0x736172829a8363 0xfcc26c81910e15 0xdbc0db81730a12 0x2cc1da41918006) (w 0x914059c15302ae 0x17c0c2819105a6 0xc3828253023e 0x64615881a082a7)) (q (w 0xbbc0a382e11366 0xc9c194825d05be 0x1c6c043836f07e6 0x2ca0a9c00302a6) (w 0xb4c122811f00be 0x1c12059cad504a6 0x5f40c280750252 0x1d600181530166))) (q (q (w 0x1d400e85b1031d 0x1d600280290362 0x28a059c1b70e3d 0x1400180a3838a) (w 0x70405180048253 0xa403a8129003a 0x146c087da8147 0x28c2b081ef002a)) (q (w 0x1d6a051c0750052 0x5cc422812985f2 0xf6014803d0146 0x28e4ac81790e31) (w 0xc00e8d810fba 0x1d401e81bd0166 0x1a201ec029000a 0xf43808259023a)))))) (q (q (q (q (q (w 0x2343af40298052 0x5e44ac826c807b 0xb7c177814680eb 0x120404e814e82a7) (w 0x974171841b02ba 0xd841db847d02a6 0x82a0aec01f0222 0x3b40fb417d8822)) (q (w 0x3b600281a90822 0x1b4c3cf81bd01e1 0xa3420884d9033e 0x1400e802901da) (w 0x20fc67787da81db 0x740fb8845006a 0x616076857b000a 0xac44a1813b1365))) (q (q (w 0x20740e4878e8363 0x7b20e4c1b1038b 0x1e1c6a08ca9083a 0x724105c7dd03db) (w 0x23b409a81c48393 0x716002820b0392 0xc444b289591039 0x23b410981370266)) (q (w 0x35e448b854b05ca 0x7140d582890a1a 0x4de11a800509b2 0x7c16e81b90631) (w 0x7144ac8318838b 0x4de09b82dd003e 0xc420e2c1b10fb9 0x2b40c582e50372)))) (q (q (q (w 0x1440e87dd09b2 0x442a5810a8373 0x4dc03c80130372 0x7401480ed030a) (w 0x15ec0be88448023 0x18a409d80b080f3 0x1ec0d681a5040a 0x1e6c129803f030e)) (q (w 0xac4091873b046a 0x1e4207850b09fe 0xfe37b87dd0f86 0x142c01f8d950c8d) (w 0xac4091840f09fe 0x5f43e186f70fba 0x1bc038800500f2 0x21c038807902fa))) (q (q (w 0x74014801102f2 0x10440ed4011800a 0xa4059803f851a 0x740018011000a) (w 0x135405c81f68023 0x1e621380e880df 0xb0c0da82cd0661 0x7dc0d58923059e)) (q (w 0x4fc0a9807880f7 0x20fc4c3822900f6 0x1bc2bd81f70352 0xb92037c011000a) (w 0x36ec18881710002 0xa7449381068003 0xa342f280190b1a 0x144c12d40798a12))))) (q (q (q (q (w 0x1b2400086470b3a 0x2f4c5c78dbb0f06 0x288a000c28d09b2 0x1b24323407b8826) (w 0x78400040b18f06 0x1e40718b170f2e 0x2c5c3cb4001878a 0x4043807901d3)) (q (w 0x44014800500de 0x36e42148a268003 0x4400080e3078a 0x1be129812c8003) (w 0x1fd438e40798172 0x1e62076c4d50402 0x42e000801100de 0xb942db817b107d))) (q (q (w 0x42c0d582291246 0x4002801101da 0xbe44c3410b8052 0x4076810b026f) (w 0x972076c029000a 0x2c2085c2e305be 0x1ec6dd8b8f17a6 0x65403740b1851a)) (q (w 0x3b426c828d0162 0x4400080050052 0x44668812c8163 0x2c4059816704b2) (w 0x2112000c0290002 0x86c52f40118146 0x1d32076c41d0163 0x10441468005033e)))) (q (q (q (w 0x4fe58b87468277 0x4014813b003a 0x33407685f28277 0x1d844ac81790be2) (w 0x1a2066c0010276 0x3343808259025a 0x44c09240cd8002 0x400e808d0ebe)) (q (w 0x57a076c005019a 0x44c1b786c10e92 0x62c2e08350824b 0x1d5401185e50056) (w 0x1c040ae81670532 0x44c0928297027e 0xa4144808d0ebe 0x33428a85db0002))) (q (q (w 0x8e076836f000a 0x21c3af8125052d 0x14076802305f2 0x72011c0cd0002) (w 0x64c109402b812a 0x5ac1a2820f0d26 0x31c0678133056a 0x26cc4b8808513f6)) (q (w 0x13cc0a3875512ca 0x317c2f981e307e6 0x7401581130be2 0xa414486c10e92) (w 0x14340a0817912b2 0x8c3b08035052e 0x1c6406680050002 0x8c3b0895902f2)))))))) (q (q (q (q (q (q (w 0x103403e40018002 0xac426b8b0b1586 0xa6129811e8047 0x98c179859f028d) (w 0xc62015c08700a6 0x14e00f82dd05a6 0x277203ac2dd00e9 0xa342088273145e)) (q (w 0x56c13e407d9a2a 0x2560c580ad05f6 0x191a056c1b10415 0xac4207812309fe) (w 0x31e6ca83551aee 0x1f0c37b80ad0416 0x135c04a40ad9a2a 0x207405680450fba))) (q (q (w 0x1f600e81f700fa 0x25628480230341 0xc0598707038e 0x68427e8022815b) (w 0x1c14014805f02ca 0x71c05680450116 0xfc00180b30e0e 0x7400180b30312)) (q (w 0x5f468a403f80fa 0x71406387dc80fb 0x1bdc3e1881d1a2a 0x1c72066c1f700fa) (w 0x3340598707012a 0xfc17c8087008a 0xfe00e8003038e 0x3454208819f0f0d)))) (q (q (q (w 0x25600e80531ae6 0x254043807d0089 0x46f4803f003a 0x62400e407d800a) (w 0x21c0298704812b 0xc04a80ad008a 0x1401f807d003a 0x10440f8403f8002)) (q (w 0x9cc2bd881b0caa 0x211203ec0050002 0x39a03ec07d0af6 0x3c32a409589ae) (w 0x9cc04a86d30f3e 0x3e03e8001000a 0xc02056c50d02a9 0xb9405680450316))) (q (q (w 0x207415882cd009a 0x1f400782730fba 0x346a007c0050002 0x195203ec0010476) (w 0x9cc369879f0e9e 0x2b600280950002 0x11404380530f0d 0x3c0028095015a)) (q (w 0x103c11640538002 0xc286823112e2 0xac02240ad89ae 0x9cc05f823f015a) (w 0x14c3ee87c30dee 0x4002800f00fa 0x682007c03f003a 0x1c7417c855b12a6))))) (q (q (q (q (w 0xae00180b30a2a 0x2cc01580950341 0x4002803f001e 0x6da007c01d0006) (w 0x2fd2015c00303ee 0x31a01fc2731196 0x5e40f640538362 0x311c2b382da80fb)) (q (w 0x6c40298299053e 0x1f426882b1026a 0x11401f8cb31a2a 0xac00181b7006a) (w 0x14000801d001e 0x322015c00f00ea 0x7400181b70476 0x77a01fc001001e))) (q (q (w 0x14e37087d1081e 0x152c158804d06a1 0x14c43e84d11af2 0xc0db817912b2) (w 0x11428684d1188e 0xfc015801d006a 0xae000800f000a 0xac01fc2dd04d9)) (q (w 0x3e007895902f2 0x3c00083c5032d 0x13605587988057 0x25c09e4053801e) (w 0x47203ac2f9182e 0x96437987bf020e 0x70438e407d8516 0x3c01581c700ea)))) (q (q (q (w 0xc5c16c40958002 0x1cc17282cf0c5a 0xf6c1ae829080e7 0x9c0dd83a10746) (w 0x3bc0bd82c7171a 0x1bcc3df871d0fb6 0x2540e380751036 0x1c74422807d008a)) (q (w 0x1401581c700ea 0x9e000800f00a6 0x3414384ab0011 0x1e6416985eb07e6) (w 0x44446180b7010e 0x9c1cb82dd003e 0x211412c85150516 0x71c00280750e3a))) (q (q (w 0x14c015800f0002 0x5e40538798804f 0x164a013c00f004e 0x2ac382405386de) (w 0x1f6015800f00eb 0x191a04ac4d102bd 0x3841ff85c302d6 0x1c1c2f5807b0bca)) (q (w 0x14c14585150d72 0x1c7c002800f00fa 0x11c4eb402b8056 0x114372808702ba) (w 0x2ac3c387830e9e 0xa340b382991506 0x11e07e81c70382 0x6600c829d0049)))))) (q (q (q (q (q (w 0x1141268c470129 0x9600285150b62 0x2edc62381b31239 0x14542f285c501a6) (w 0x74c06b407b8516 0x135c1a580730f0e 0x94043807b097e 0x17942c685c1124e)) (q (w 0x145412c836f059a 0xec07280550516 0x140008027008e 0x1f2c0394025801e) (w 0x17042c4879f07c2 0x2edc2f280e102e2 0xa64113822f1506 0x59c1458259059a))) (q (q (w 0x57401dc045010e 0x59c4b88045010e 0x11c28a828b004a 0x3f4002800f0002) (w 0x289a000c0270056 0x59c3e180258082 0x3c12c811d0fba 0x3c051802b0002)) (q (w 0x1c0fb871c8003 0x44404c8480801f 0xfc200fc3b7003e 0xd8c1a4836b0256) (w 0x78a013c2e30836 0xae2f88c5f09e6 0x2e2023c0bb1419 0x29143ee805589aa)))) (q (q (q (w 0x54046800700e2 0xfdc0ec864680e7 0x3664554807b8fde 0x154284800f0552) (w 0x48408b40558806 0x91402f800b02ae 0xb4c0b980df0052 0x2c1d281be8017)) (q (w 0x742b0879b04a6 0x20448a80d08017 0x14341a681ab006e 0x15437b88450016) (w 0x5a4039801d09aa 0x2e00280010ac2 0x1c2203ec0d3001d 0x88c08280d901be))) (q (q (w 0x2561698029048a 0x7aa04bcaf101d5 0x1b2404d81e1052a 0x2e2438a40998806) (w 0xa34237819f1722 0x1fbc04c809502de 0x1f40de82a91552 0x1f6038801d0806)) (q (w 0x7843cd82d3008d 0x11e038807d108a 0x2e4414c80910c8d 0x5bc14687ef08de) (w 0x100c3a380950552 0x1d24360876104d2 0x2c038804700fb 0x14000801d00e6))))) (q (q (q (w 0x291402a87dc8017 0x54046800700e2 0x24144934047803a 0x1ce554828d01e2) (w 0x254048c6c9012d 0x3c26c8aa900e6 0x1ce20180d30806 0x110c006804905c9)) (q (w 0x78416980951132 0x13a024c79b0002 0x132431b86751a2e 0x342218cc307da) (w 0xb943cd82d315a2 0x6ac01b8af303a2 0x13640f080490452 0x1cc37b87c3108a))) (q (q (w 0x1f4002801d0002 0x740008047090a 0x34a005c00b000a 0x8dc03840498806) (w 0x1c52027c54b059e 0x6041468b8f033e 0x4c2038c7ef00fe 0xb4c129802911e2)) (q (w 0x124038809100e7 0x13642378aa90552 0x3aa038c1630806 0x2aa403886b90322) (w 0x12400784d900aa 0x1400e80010806 0x498016 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1867872),(1,696345),(2,1867876),(3,2039852),(4,9224362946984592326752),(5,9298185950424162631704),(6,137455464202462),(7,8053424152),(8,1117009813898723424),(9,131955623403632),(10,2040049),(12,37783396483985287483457565),(13,1703910595355922277320429796491280),(14,1736788),(15,9445723875869107355744),(17,2535600814590689619763913975758888),(18,76170185507183528673280025),(19,549711574101285551830867902493),(20,102814001233948),(21,77380587633869428493156397),(24,4612194978516494032937),(25,14295515285),(26,16980516960),(27,544992186539024425),(28,130853226438758),(29,35560276923991100692424011255556317209),(30,11275272232),(31,140754267332704),(32,7858984051881351053337),(34,16107511920),(35,76171514069125832121262104),(36,76170739305874737930248216),(38,14295171116),(39,8818498486436039598121),(40,53332421550148),(41,117108189134872),(43,88520954478620),(44,3726679194389281349661),(45,1031444174589943852),(46,309521583996730910571277656070),(47,79724055724060),(48,563012081532903453),(49,554009281532977225),(50,1736729),(51,77380587539281739945025632),(52,116559507161113),(53,828731058161418325),(54,1260139122981502729483758273761254532505010182),(55,959369536242647084),(57,842261650668789804),(58,117108189265944),(59,16711491696),(60,527418980216429605657170976809),(61,2535581007550061107733157149949958),(64,481942341511651364),(65,4464575992131178012717),(66,2454421653738217894541208372617222),(67,17248952416),(68,2109620689871344523615465604513798),(69,132503030800428),(70,16711483432),(71,3837251568588969656337),(73,118211795796064),(74,5111763971299124742615391979929624),(78,9445732885817342435424),(79,1126035160867315858),(80,309517654545153852053593104390),(84,75566940496893220112990354),(85,14295719980),(87,121509726691477),(88,76473302829213113855082536),(89,83571205996568),(90,132506520821965),(94,277330608654923735874344075313),(97,391830761713639443),(98,4612194980717128228937),(101,1126035160867233955),(104,499957839599632390),(106,5354855751008359005403812940939280),(107,117110539223068),(108,10000424988),(109,50583239368723),(111,10268876828),(112,37781367103415610171957254),(114,14295408668),(116,131955690774640),(121,139104127590444),(122,8412706206638304034844),(123,3837386685926860963862),(124,74357129229057803179745432),(125,6198592454157792878632),(128,15772049570),(131,4612194961473191256070),(132,101716101103656),(133,16845996184),(134,92368910041128),(138,53332421509152),(140,1085497817693896824),(141,1126017018187104358),(142,14295646236),(143,842270996517191708),(147,62125427105817),(148,16711852128),(150,959364588440322092),(151,15771910290),(155,141295298150496),(156,262472608247997001147854487558),(159,117109263900712),(160,131952670023725),(164,14698168466),(165,508960090381066257),(166,3726467505963193909283),(167,725166411626971165),(168,13221773458),(171,990879888884989980),(174,77380144754370823259422749),(176,138004682866790),(178,129754184384556),(182,18777556485582551836872125558686793732),(185,138552693424252),(187,139104127393836),(188,17249050720),(191,88521357598816),(192,88520954880028),(193,995412624026730592),(198,990909029164458080),(199,1117009816851775516),(204,9150125554644139286557),(205,1062978717964632166),(206,132499473432648),(208,14228324424),(209,139103053766684),(219,139098422247448),(224,14294417433),(225,53836188255897311273836377872443637785),(230,1153058959735373926),(231,1139548158974074924),(234,132501352677461),(235,4132435505867030396934),(236,62128917282833),(242,140754267545702),(243,138552760303660),(244,76473228893603737730572332),(247,83570937692184),(249,76170739305850548406550620),(250,131949717749845),(251,10268639276),(252,9335137999113988702360),(253,959369536309346348),(257,986405426651365472),(259,5608368706339786162200),(260,14967070816),(262,427891448394940422),(264,118761550774300),(266,16711491747),(267,19949084007241281056063492),(268,12550692908),(269,139104127639596),(270,9298240007368015970349),(271,563009333559468092),(272,9335011884027079729196),(274,563012082338537517),(277,8053981256),(284,277330608654901203030920986640),(286,563012082607071261),(289,125908377247788),(290,137451504164908),(291,1139543212782469240),(292,4612140935321771122748),(293,1630311),(295,37781367103415609970597894),(300,1466393),(302,128657491853464),(308,4612122914324916576262),(311,117112149860396),(316,1153060609002741880),(320,16980516908),(321,4464621031975742414896),(329,4464621025926817808392),(331,16107044904),(338,8670811985640207777820),(339,13355991186),(340,68726255427661),(342,1212441),(347,31435797966661145585754117),(348,11953868503918762827780),(349,11953940565911115702276),(352,15302434957),(354,68726725287965),(356,15772459052),(357,14295720083),(358,1753287),(359,16175194214),(361,2056379),(362,77380587633873824793952300),(364,9224480051020600803506),(366,2023639),(369,2056411),(370,2023526),(371,16175112236),(372,17249050873),(373,17249050865),(374,17249034479),(378,14967070935),(379,16040943718),(380,17249017952),(384,135255903748198),(388,508960088233680925),(389,1126018118638256230),(392,140754267586798),(396,140754267586782),(398,139103053651996),(400,563012082338439197),(402,139103053717532),(406,2435123353862430392324),(409,1121514518809722976),(410,508960088233713689),(419,1153058960070893664),(438,981902380739747986),(445,137455464013971),(447,1745043),(468,1783483732595408962),(472,117108861214744),(474,10872881298),(482,119311307055200),(485,16712130662),(487,1117012018962038881),(502,26105479174),(503,26306805766),(507,68726725288027),(525,121510733455456),(576,9445732885817342558304),(599,68725986533401),(690,50583642480660),(713,83568521084952),(787,14499438098204019703812),(793,15089733908562725355524),(803,3911115109378759458822),(804,1769950940862922756),(807,37782510828571977488400390),(808,3837377681477190885412),(810,12349284380),(819,53329535541277),(823,135254628802747),(824,2435154886756067835908),(827,3252549),(840,9335106465120168116248),(849,92369849565224),(872,1139532766214004890),(875,9335169522662314254456),(877,37782510828569778465218566),(881,262472608100382516163411025926),(892,4464472393944773500953),(919,170161456459292349969437142606721501855788),(935,563012080257703942),(939,2435123350013669851140),(962,12483575954),(972,1523832),(976,18611342116594985533689393480256978960),(990,990909029164671124),(998,563003282956853273),(1015,68726658211932),(1063,508960089374457885),(1064,47834259308569),(1078,1130529414847176891),(1086,11342651464),(1089,14295572633),(1090,1031393040654630941),(1097,32988570296345),(1100,53332622876701),(1107,136905708183705),(1115,1507491),(1117,1335444),(1119,101715094208552),(1127,9224425999028509573298),(1140,128657491853384),(1162,508966138500882449),(1163,544994935452770340),(1167,1139531116543770772),(1171,409607),(1184,454914145604149268),(1187,3726679198787327729684),(1194,3726571092053158297625),(1196,2072827),(1197,508960090381426720),(1202,50583374045204),(1203,53330340872221),(1205,32988369068064),(1207,62128916897821),(1208,62126433869856),(1217,1728660),(1222,1532052),(1223,563017030140657693),(1225,16711491732),(1235,4169450606599229481008),(1264,12550865044),(1276,1876180),(1277,508966138500743213),(1278,270240719405555737),(1293,137455463973027),(1303,1507349),(1309,4169292949822187536409),(1314,4169419077551936348201),(1323,508965588745101348),(1327,1053962173263708200),(1330,11275501608),(1342,136350717378708),(1345,2147688455),(1357,468400752277348360),(1364,6174711875),(1369,3837251568591855493145),(1381,16107339888),(1401,481942341511651369),(1402,1053968221517553861),(1406,137455464046739),(1407,1153060608667246805),(1413,3984965149814021595204),(1414,3984951634066867298345),(1419,14295720089),(1423,184665178854596613),(1424,8412706208291128754380),(1437,1153060609002873052),(1448,508960089911664669),(1454,6862697761558454083632),(1456,140754468692181),(1478,463918595274227737),(1479,68725584134173),(1480,68725987041340),(1499,68726657876013),(1510,14610258206122643292166),(1511,486445941139071012),(1536,53332488560657),(1547,2040055),(1550,16175161573),(1571,59380608049219),(1583,140754468946125),(1591,563009333559263261),(1593,131956697145449),(1595,9777071615334374490116),(1610,508967237542551593),(1620,140754468831419),(1628,53329334181917),(1633,31435650401693764931584017),(1643,2023572),(1647,14646840908510499323908),(1648,1053962173263659080),(1650,76473450488741795449864232),(1656,1212536),(1659,16711852185),(1667,1745049),(1673,436899744678412305),(1674,11342651420),(1675,4464566979983315640356),(1676,508962289740226605),(1677,136350784495736),(1679,136903493230745),(1680,4464612024227000295492),(1696,140754468700347),(1710,4464440855001540362265),(1724,508967238012543021),(1734,136347495235608),(1740,92367097831431),(1748,57181517660167),(1751,138548666146840),(1756,120960776315028),(1785,138550947848237)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478501 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x774324814d0c4d 0xadc13f83ef0ce2 0x1fc0c0840501b6 0x1bdc169825300e6) (w 0x5cc3cd84d90f86 0x4e202ac845003a 0xb4c00684431986 0x2bcc0278df305ca)) (q (w 0x1540d5896b006e 0x1f0c023884509b2 0x7400080490dee 0xde0058163000a) (w 0xa62023c181023d 0x11c03f828d0c9e 0x9a43a3825300e6 0x1b043a48163003a))) (q (q (w 0xdc38080010ec2 0xb942d1400b8016 0x282023c487006f 0x1952024c28b0a2a) (w 0xe4c1608157021e 0x13e07189831b72 0x3a02acd070015 0x12635c87070092)) (q (w 0x12426c80790e09 0x4002800b00aa 0x1c7c58b879a8093 0x126005804900ab) (w 0x2c024813f0e01 0x1260e0801c8017 0x1ce00580718006 0xb1203cc4af0001)))) (q (q (q (w 0x1e4039407d8a2a 0x7040b940798016 0x3f409681728123 0x32e403c800b04b2) (w 0x392039c00100e6 0x9640848261095e 0x3f4039876100d2 0x20fa005c0010016)) (q (w 0x522039c2e905d6 0x86c4d38ce115fa 0x13644ac84fd02ee 0x1e606f88bb046a) (w 0x348402181a502d9 0x19445868c950526 0x1e2021c4d90562 0x99203cc0df19ae))) (q (q (w 0xc740218ce10202 0x1e42fa83f30346 0x36644ac80df1176 0xa0400980050002) (w 0x10e007836f0016 0x29f403cc0d90769 0x1c021827b116e 0x3540d28c768087)) (q (w 0xadc55486710396 0x101406d8b5103b2 0x4c11a8d990086 0xdbc007828109b2) (w 0x10e0058001000a 0xc94072804f14f9 0x94c5ae404f800e 0x1426c84fd04ca))))) (q (q (q (q (w 0x1e1a04bc0e3046a 0x17d41f9895b162e 0x40b78959012e 0x25c0378704812f) (w 0x10c00e804f001e 0x3a438d404f8016 0x10c00e8281009e 0x305c18840438016)) (q (w 0x256401589590fb6 0xba43ed402b8ac2 0x14522802b009f 0xae000800b0086) (w 0x72037cd190fb5 0x68c192824703ea 0x176c03985f30be2 0xae005802b12b2))) (q (q (w 0x2f3c4938a5701a1 0x24540d589171af2 0x23a204bc4d90a1a 0xfcc0d185211a2e) (w 0xbac2f98c5f0be2 0x4e4ac801d0026 0xaac1ca810f01e9 0x13f43cb80d7093e)) (q (w 0x81c2f985f505d6 0x4c1b7832501ca 0x401584d9012e 0x10c0d589590bb6) (w 0x2009c00b000a 0x4e02180131972 0xae12c80fd0259 0x10e0098003003a)))) (q (q (q (w 0x2564192804f0be5 0x6ac51d8003003a 0x8d40218667046a 0x4c000800b000a) (w 0x26600382d4809f 0x8a400289550455 0x256403980990356 0xc00e804f000a)) (q (w 0x1f62027c0130016 0xc942f98d5d05d6 0xc1148cb9003a 0x13c02181ab012e) (w 0x256400080050026 0x5dc05840138016 0xf6009803c8087 0x3ec1728afd0d45))) (q (q (w 0x22ec4ac84fd0086 0xa943a3404381be 0xc7452f810d04ae 0x37c02185f50346) (w 0x74005870112b2 0x1d32021c013000a 0x400e804316a2 0x4c380813f0026)) (q (w 0x10c14082968087 0x2992021c0130016 0x13e118866701be 0x2c2c15a81d708dd) (w 0x5bc4b3822f010a 0x12fc0e640858512 0x297c0d183e3010a 0x317c27e852107e6)))))) (q (q (q (q (q (w 0xa5c17585f10be6 0x1d244ac801d009e 0x13c38040858d82 0x17c462f8ce4809f) (w 0x25e14b82eb16c2 0xf40218085009e 0x256400080050e02 0x1a201ec0130016)) (q (w 0xae009803d0056 0x1a407e896f031d 0x1a40158097011a 0x2c4ac8013007a) (w 0x9cc035400b8002 0x3452009c01d0806 0xaa403d402b847a 0x1c1c284801d0806))) (q (q (w 0x164a01ec02b0d72 0xa3400c40438642 0xf41b7804300a6 0x2c002800f0056) (w 0x58c3d040198002 0xa34014809500fe 0xfdc2f587ef0e0a 0x4c38382a90046)) (q (w 0x742018045038e 0x337c1d44013801e 0x144146802106b2 0x92468b894106ea) (w 0x862018aa90562 0x259c2378b910179 0x100c554816f051a 0x59402f80288047)))) (q (q (q (w 0x840118d150e0a 0x140c28980450116 0x3c00e801309fa 0x861628d148027) (w 0x8e1b782c50b26 0x259c6008b910471 0x3454014c40b051a 0x71c01185030a26)) (q (w 0x140c289802900a6 0x1c2a011c1c70046 0x344c11c40218042 0x5bc14c840b1722) (w 0x140c0e38d15051a 0x1c2c01180210a26 0x1400c80130046 0x251a009c00b0002))) (q (q (w 0x9cc32a87dd145e 0x1c7c0008005003a 0x4c02a800b0026 0x964257811c8027) (w 0x40098003003a 0xc0f3801c8033 0x2c82009c0130032 0xa040224019879e)) (q (w 0x86403c898c8043 0x95c12a81508047 0xae68a800a8053 0x1c401580230e09) (w 0x74001800e8047 0xbd407c86d0807b 0x4125801905ba 0x7a436b80370033))))) (q (q (q (q (w 0x994019822104be 0x73c003800f04b2 0xcc0f4825d12b2 0x3c12c825f04ca) (w 0x2c0fb803d039e 0x21f201bc01312b2 0xf6441801d16a2 0x3044b285650419)) (q (w 0x52c35c8705131a 0x7400184051132 0xb2c122812e8087 0x9940f48032809f) (w 0x13c382825904be 0x16c400c81fa8067 0x126200cc3630842 0x213c06080410036))) (q (q (w 0x1c1412c8265008e 0x13f462389150032 0x97421083630bea 0x10c1b781cf0066) (w 0x1401b84d1007a 0x4c4ac800b038e 0x66000802302de 0x247c3de88cf0725)) (q (w 0x4c00c80208037 0x22fc32a40138016 0x860058019838e 0x8438f80c50341) (w 0x14000801d0006 0x2c67b8d1a8007 0x3944c940238006 0x21143e6871c8067)))) (q (q (q (w 0x2c00180230066 0xe00982310002 0x840ea804903dd 0xe0058003008a) (w 0x1b6a010c0910e3d 0x16340298927188e 0x14540e384d70bca 0x1e7c36d40238516)) (q (w 0x74011870b0da6 0xa2c28a81c7043e 0x14001802b0042 0xe009800b0002) (w 0x36344c9821500f1 0x2c00c8071038e 0x17c40d181f88033 0x256417585f318be))) (q (q (w 0x27ec19f81a08043 0x71c01082970a1a 0x1b4c0ba806c8047 0x24542b8833d0e16) (w 0xdbc118850d1a32 0x8414b8c730046 0x4c00581c70002 0xac00280190006)) (q (w 0x2c03b8d1a8007 0x8617485b88033 0xc0008199182e 0x8e00c800b04e6) (w 0x8c00e8d1f00dd 0x400580050032 0x9e400e40198026 0x8e022807303aa))))))) (q (q (q (q (q (q (w 0x82015c3350e39 0x8c0158c1704ea 0xa24000800b0032 0x40a00cc0030026) (w 0x860d382d7065a 0x8e03b807d1089 0x14341628d190fb9 0x2c00280190046)) (q (w 0x6600180130002 0x36a462380a5042d 0x6bc0fe8143028a 0xa240b78917034e) (w 0x19ca011c4bf090e 0x36a424c82b907da 0x6bc11780230812 0x121c25f89170532))) (q (q (w 0x21f2011c28902de 0x256417581e50106 0x1f7428a8c6e8057 0x7ca019c2890106) (w 0xa2400c802b043e 0xdbc002800b0026 0xde0018001080a 0x38c16289e10f35)) (q (w 0xac01b801d04e6 0x2c00980030032 0x45201bc0050002 0x89c2c086e30672) (w 0x141437b87c30532 0xdc27e85170a2a 0x2c0158033059e 0xc009828902de)))) (q (q (q (w 0xae0008019000a 0x20c0d0836f0045 0xbac4ac81e48047 0x2f32019c00b008a) (w 0x17bc0e183f30cee 0xa6427e836f03fe 0x8c36981a10e16 0x256417580330106)) (q (w 0xc009828902de 0xac0008019000a 0x1c2a011c00b008a 0x82019c7dd095e) (w 0x1b8c04480810566 0x110c235846d07f2 0x1c7c3cd82d3001a 0x16462382c50dee))) (q (q (w 0xa240b78967045e 0x3604182e509ae 0x160419c81150c8d 0x1f0c4b38227045e) (w 0x145c28a85050dee 0x20c167800d09fa 0x11401580230066 0xa240b7800b000a)) (q (w 0x400c80030026 0xc009800112de 0xe1f183188003 0x2002c19d0fb1) (w 0xb4c185400b8922 0x22ec3c2400d84a6 0x4e072898d06fe 0xc2a00cc4a30001))))) (q (q (q (q (w 0xbdc10e40218216 0x129c18082bd059e 0x8e00082e50946 0xae1b18afd013d) (w 0x90c164825d05c6 0xce00082e5094e 0x2214000403781fa 0x7c1768038807b)) (q (w 0x37405781510012 0x129c16682bd055a 0x2600080fd0046 0xf400486c1049d) (w 0xdc14789fd051e 0x46c18040098382 0x7e16780b502c2 0x1f7201bcc1d0001))) (q (q (w 0x7040b38025804a 0xb3415e80208073 0x860008023094e 0x7e00082e5003d) (w 0x16a004c0090071 0x168c1d8886d0bae 0x4129898d04de 0x8401484a68047)) (q (w 0x1e5a010c0330002 0x1d1c009828d0612 0x1e5c6cc874e8027 0x417380130422) (w 0xce1bd80a88053 0x263400983c50051 0x220c07182e7001e 0x4e00080090042)))) (q (q (q (w 0xc0412b8255054d 0x7e17282cf003e 0x29945658d9900b9 0x7c44180e306de) (w 0x2bd417b83008053 0x341668183031a 0x38c101851105ca 0xc43cc80398002)) (q (w 0xa43ed875f107e 0x844418013003e 0x12a40cd8af48027 0x4c02a40218002) (w 0x14ac00040098012 0xa625280008027 0x2018c2bd0001 0x2c15d403d8a6e))) (q (q (w 0x10e25380008083 0x2022c5250001 0x2bd400040479676 0x13e4fc80008093) (w 0x2005c00b0e5d 0x464000405181e6 0x6033800080ab 0xb341b0837b013d)) (q (w 0x874279810b0602 0x5402180190062 0x241e588a7000e 0x1eb2004c5db000f) (w 0xa7c4288783001a 0x2600487070542 0x22ea006c4e31565 0xdfc2fa81510716)))))) (q (q (q (q (q (w 0x144014805112b2 0x1140158048802b 0xb944ac80190086 0x1f0a018c0070057) (w 0x2600480310056 0xa7414f800d0f3d 0xf402282d88057 0x1463df80068063)) (q (w 0x3f400380230f05 0x1202011c2e50012 0xa0a02cc2090836 0x5043cf87bb0a22) (w 0x1c3e18883003e 0x14602880230012 0x7c3dd80390f05 0x8c00480070f86))) (q (q (w 0x8e00a800780a2 0xeec1b080e30065 0xb9400389590012 0xe6022819a8067) (w 0xd8c57e8a1b0291 0xf4010404592b2 0x12407189590036 0x220c01c82e5008a)) (q (w 0x5044b3401b8012 0xb3400d83250512 0x240198883003e 0x15a00dc023000e) (w 0x824337817f004e 0xf140bc800100b2 0x1c00482e50036 0x1e4ac80308003)))) (q (q (q (w 0x2400083cb114d 0x1240144001809e 0x1b4a00dc0550013 0x4016802f01ee) (w 0x18cc33d8040803f 0xd43b040219536 0xd440c4023852e 0x106c1f84027903a)) (q (w 0xb617580468053 0x394132825900a5 0xbc25781e6805f 0x1f0c0124031802a) (w 0x9601784af02de 0xbac0098aff0011 0x25bc14b8037004a 0x2601780311972))) (q (q (w 0xcec323401380ea 0xa6423785c3045e 0x102c385898f1722 0x2435c870702de) (w 0x9601780130512 0x1c6c01b86910059 0x4c14489670462 0x24012871f005e)) (q (w 0xb1c031800a8013 0x2e3c3c1878f020e 0x1e1c00084cb051a 0x2a0c12580930156) (w 0x40e0800902ce 0xea005c01503ce 0x21c0ae801909fa 0xa244b58971052e))))) (q (q (q (q (w 0x240e081670016 0x4c3a480e08027 0xa240b3896b1506 0x1d5a009c1c10016) (w 0x23c0dd80c3002e 0x3bc5c6810301fe 0x132c16386f70f86 0xa5c0028027006a)) (q (w 0x4144816712e2 0x240e3824b0126 0x40e0800b0026 0x2c7c0618020802b) (w 0x3437c8305003e 0xb1c02584cd0056 0x1404980270002 0x5401182290496))) (q (q (w 0x59c004836f024e 0x400981c10016 0x14a005c075000b 0x104c2f3400d800a) (w 0x3840b5864700c6 0x340008b8f176e 0x92c38580930e26 0x2cc35c87070016)) (q (w 0x1400481b71b5e 0x192002c04f0002 0x2e002800f009a 0x1940f782250039) (w 0x3600580050012 0x32a46a08003000d 0x2564174879904a6 0x24032871d182e)))) (q (q (q (w 0x340b94003800a 0x53a001c0090006 0xe2402c809d02b2 0xa413280e50086) (w 0xb8c1b182090836 0x20fc12c80370036 0x1e0018005026e 0x8c4156889301c9)) (q (w 0x1e005828b000e 0x1e00380030251 0xc00281290e39 0x140084007800e) (w 0xc0948003000e 0xccc2ce803e800f 0x19438e82f90496 0x40018005000e))) (q (q (w 0x260028cf08003 0x2cc0f780610015 0xc0028065003a 0xd1c1b6400b800e) (w 0xbe460b82d30196 0x1400380650e3a 0x36403c80010006 0x194382800b0012)) (w 0x278d07000e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h27 h28 h31 h32 h44 h58 h59 h64 h66 h82 h90 h94 h96 h100 h113 h116 h122 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u95 := (R u31 Z1553 31)
  have u29 := (R u32 (R u31 (R u27 Z1554 27) 31) 32)
  have u23 := (R u32 (R u31 (R u27 Z1558 27) 31) 32)
  have u15 := (R u32 (R u31 (R u27 Z1559 27) 31) 32)
  have u63 := (R u32 (R u31 (R u27 Z1560 27) 31) 32)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4131 u63 63),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1091,Z2340,(R Z3260 u95 95)⟩,⟨(R u7 Z335 7),(R (R Z1496 u94 94) u95 95),Z2484,Z3647⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u101 (R Z1904 u69 69) 101),Z2755,Z3940⟩,⟨Z795,Z2148,(R Z2908 u116 116),(R Z4016 u63 63)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4147,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1167 71),Z2361,(R Z3316 u96 96)⟩,⟨Z386,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3754⟩,⟨Z631,(R u101 Z1940 101),Z2781,(R Z3959 u63 63)⟩,⟨(R (R Z859 u82 82) u113 113),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2944 121),(R Z4080 u100 100)⟩⟩,⟨⟨⟨Z156,Z4163,Z156,Z156⟩,Z1220,Z2380,Z3373⟩,⟨Z440,(R (R Z1761 u66 66) u100 100),Z2650,Z3899⟩,⟨(R Z675 u142 142),Z2029,Z2801,Z3978⟩,⟨(R Z964 u91 91),Z2259,Z3105,Z4098⟩⟩,⟨⟨Z288,(R (R (R u90 Z1337 90) u94 94) u122 122),Z2435,Z3489⟩,⟨Z479,(R (R Z1844 u44 44) u164 164),Z2666,Z3923⟩,⟨(R u71 Z749 71),(R u121 Z2093 121),Z2859,Z3997⟩,⟨(R (R (R Z1047 u5 5) u23 23) u29 29),(R u37 Z2294 37),Z3178,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4135,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1097 u150 150),Z2344,Z3291⟩,⟨(R u7 Z340 7),(R u32 Z1514 32),(R u57 Z2493 57),Z3665⟩,⟨Z584,(R u37 Z1908 37),Z2764,Z3947⟩,⟨(R Z805 u96 96),Z2158,(R u57 Z2923 57),(R Z4054 u29 29)⟩⟩,⟨⟨⟨Z88,Z4151,Z88,Z88⟩,(R u32 Z1193 32),Z2367,Z3321⟩,⟨(R u1 Z398 1),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3820⟩,⟨Z644,(R u37 (R u7 Z1962 7) 37),Z2788,Z3966⟩,⟨Z876,Z2207,(R u121 Z3028 121),Z4085⟩⟩,⟨⟨⟨Z160,(R Z4167 u63 63),Z160,Z160⟩,(R Z1229 u96 96),(R (R Z2406 u15 15) u63 63),Z3385⟩,⟨Z451,Z1787,Z2654,(R Z3907 u29 29)⟩,⟨Z682,Z2035,Z2805,Z3985⟩,⟨Z982,Z2268,(R u121 Z3136 121),(R Z4102 u63 63)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u31 (R u27 Z1352 27) 31),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3524⟩,⟨Z493,(R u37 Z1880 37),(R u37 Z2708 37),Z3927⟩,⟨Z771,(R u121 Z2106 121),(R (R Z2880 u64 64) u184 184),Z4004⟩,⟨Z1056,(R u101 Z2311 101),(R (R Z3183 u58 58) u190 190),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4139 u63 63),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1101 u150 150),Z2348,Z3296⟩,⟨(R u7 Z344 7),(R (R Z1525 u26 26) u29 29),Z2541,Z3689⟩,⟨Z593,(R u37 Z1913 37),Z2768,Z3951⟩,⟨(R u1 Z814 1),(R Z2167 u122 122),(R u57 Z2927 57),(R Z4058 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4155,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u32 Z1197 32),Z2371,Z3325⟩,⟨(R u65 Z415 65),Z1726,(R (R Z2618 u59 59) u179 179),Z3825⟩,⟨Z652,(R u101 (R u71 Z1988 71) 101),Z2793,Z3970⟩,⟨(R Z885 u26 26),Z2220,Z3052,Z4089⟩⟩,⟨⟨Z164,(R u57 (R u27 Z1251 27) 57),Z2412,Z3412⟩,⟨(R Z461 u26 26),Z1819,Z2658,Z3914⟩,⟨(R Z701 u94 94),(R Z2059 u100 100),(R (R Z2832 u23 23) u63 63),Z3989⟩,⟨(R (R Z996 u28 28) u148 148),(R Z2275 u100 100),(R u121 Z3143 121),(R Z4106 u100 100)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2462,Z3613⟩,⟨(R u27 Z509 27),(R u101 Z1890 101),(R Z2722 u181 181),Z3932⟩,⟨(R u32 Z775 32),Z2126,(R (R Z2885 u64 64) u184 184),Z4008⟩,⟨(R Z1072 u69 69),Z2325,(R (R Z3206 u94 94) u122 122),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4143,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1126 u94 94),Z2354,Z3304⟩,⟨(R u71 Z366 71),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R Z2562 u58 58) u178 178),Z3743⟩,⟨Z598,(R u101 Z1936 101),Z2773,Z3955⟩,⟨(R Z833 u145 145),Z2181,(R u121 Z2937 121),(R Z4062 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4159,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1205 u23 23),Z2375,Z3352⟩,⟨(R u65 Z427 65),Z1734,(R (R Z2643 u113 113) u116 116),Z3895⟩,⟨Z668,Z2011,Z2797,Z3974⟩,⟨(R u27 Z926 27),Z2252,(R (R Z3100 u116 116) u122 122),Z4094⟩⟩,⟨⟨Z267,(R u121 Z1279 121),Z2420,Z3446⟩,⟨(R u90 Z472 90),Z1837,Z2662,Z3919⟩,⟨(R u71 Z733 71),(R u57 Z2074 57),Z2841,Z3993⟩,⟨(R (R Z1020 u82 82) u116 116),(R u37 Z2284 37),Z3155,(R Z4110 u100 100)⟩⟩,⟨⟨(R u71 Z331 71),Z1440,Z2472,Z3639⟩,⟨(R Z540 u91 91),(R u101 Z1896 101),(R u101 Z2742 101),Z3936⟩,⟨(R Z780 u15 15),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2894,Z4012⟩,⟨Z1081,Z2333,Z3239,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4132,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1093,Z2341,(R Z3261 u95 95)⟩,⟨(R u7 Z336 7),(R (R Z1497 u94 94) u95 95),Z2485,Z3651⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1905,Z2758,Z3941⟩,⟨Z797,Z2150,Z2909,(R Z4051 u29 29)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4148,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1171 71),Z2362,Z3317⟩,⟨(R u1 Z389 1),(R u37 (R u1 Z1678 1) 37),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3756⟩,⟨Z632,(R u101 Z1941 101),Z2783,Z3960⟩,⟨Z865,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R u121 (R Z2945 u113 113) 121) u122 122),Z4082⟩⟩,⟨⟨⟨Z157,(R Z4164 u63 63),Z157,Z157⟩,Z1221,Z2382,Z3380⟩,⟨Z441,(R (R Z1762 u66 66) u100 100),Z2651,Z3900⟩,⟨(R Z676 u142 142),Z2031,Z2802,(R Z3979 u63 63)⟩,⟨(R Z968 u91 91),Z2261,(R u57 Z3110 57),Z4099⟩⟩,⟨⟨Z293,(R (R u90 (R Z1338 u82 82) 90) u122 122),Z2437,Z3495⟩,⟨(R u90 Z482 90),(R u37 Z1873 37),Z2667,Z3924⟩,⟨Z758,(R u121 Z2096 121),Z2862,(R Z3998 u63 63)⟩,⟨(R (R (R Z1049 u5 5) u23 23) u29 29),(R u101 Z2304 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4136,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1098 u150 150),Z2345,Z3292⟩,⟨(R u7 Z341 7),(R u32 Z1515 32),(R u57 Z2497 57),Z3666⟩,⟨Z587,(R u37 Z1909 37),Z2765,(R Z3948 u100 100)⟩,⟨(R Z808 u96 96),Z2161,(R u57 Z2924 57),(R Z4055 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4152 u63 63),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1194,Z2368,Z3322⟩,⟨(R u1 Z402 1),Z1712,Z2594,Z3821⟩,⟨(R Z646 u69 69),(R u37 (R u7 Z1971 7) 37),Z2790,Z3967⟩,⟨Z877,Z2217,(R u121 Z3036 121),Z4086⟩⟩,⟨⟨Z161,(R Z1233 u96 96),(R (R Z2408 u15 15) u63 63),Z3386⟩,⟨Z453,Z1788,Z2655,(R Z3908 u29 29)⟩,⟨Z683,Z2051,Z2806,Z3986⟩,⟨(R (R Z992 u28 28) u148 148),(R Z2270 u100 100),(R u121 Z3137 121),(R Z4103 u100 100)⟩⟩,⟨⟨(R u7 Z306 7),(R u31 (R u27 Z1353 27) 31),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3545⟩,⟨(R u27 Z496 27),(R u37 Z1885 37),(R u37 Z2712 37),Z3928⟩,⟨(R u32 Z772 32),(R u121 Z2109 121),(R (R Z2881 u64 64) u184 184),(R Z4005 u100 100)⟩,⟨Z1058,(R u101 Z2317 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4140,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R Z1102 u150 150),Z2349,Z3298⟩,⟨(R Z360 u136 136),(R u32 (R u31 Z1608 31) 32),Z2547,Z3691⟩,⟨Z594,(R u37 Z1914 37),Z2770,Z3952⟩,⟨(R u1 Z817 1),(R Z2168 u122 122),(R u57 Z2928 57),(R Z4059 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4156,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u32 Z1199 32),Z2372,Z3327⟩,⟨(R u65 Z418 65),Z1728,(R (R Z2619 u59 59) u179 179),Z3854⟩,⟨Z663,(R u101 (R u71 Z1997 71) 101),Z2794,Z3971⟩,⟨(R Z889 u26 26),Z2221,Z3085,Z4090⟩⟩,⟨⟨Z184,(R u121 (R u90 Z1268 90) 121),Z2414,Z3415⟩,⟨(R Z465 u26 26),Z1822,Z2659,(R Z3915 u100 100)⟩,⟨(R Z702 u94 94),Z2064,Z2833,Z3990⟩,⟨Z1001,Z2276,(R u121 Z3144 121),(R Z4107 u100 100)⟩⟩,⟨⟨(R u71 Z327 71),(R u90 Z1434 90),Z2463,Z3632⟩,⟨(R Z515 u15 15),(R u101 Z1891 101),(R u101 Z2729 101),Z3933⟩,⟨Z776,Z2135,Z2887,Z4009⟩,⟨(R Z1073 u69 69),Z2329,(R (R Z3207 u94 94) u122 122),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4144,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1127 u82 82) u94 94),Z2356,Z3307⟩,⟨(R u71 Z368 71),Z1659,(R (R Z2563 u58 58) u178 178),Z3745⟩,⟨Z599,(R u101 Z1937 101),Z2774,Z3956⟩,⟨(R u65 Z849 65),Z2188,(R u121 Z2938 121),(R Z4063 u29 29)⟩⟩,⟨⟨⟨Z141,Z4160,Z141,Z141⟩,Z1209,Z2376,Z3353⟩,⟨(R u65 Z430 65),Z1737,(R (R Z2644 u113 113) u116 116),Z3896⟩,⟨Z671,Z2022,Z2798,Z3975⟩,⟨(R u27 Z932 27),Z2253,(R Z3101 u122 122),Z4095⟩⟩,⟨⟨(R Z269 u5 5),(R u121 Z1280 121),Z2427,Z3469⟩,⟨Z473,(R (R Z1839 u44 44) u164 164),Z2663,Z3920⟩,⟨(R u71 Z736 71),(R u57 Z2076 57),Z2843,Z3994⟩,⟨(R (R Z1022 u82 82) u116 116),(R u37 Z2287 37),Z3158,(R Z4111 u100 100)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1445 u91 91) u96 96),Z2474,Z3641⟩,⟨(R Z544 u91 91),(R u101 Z1898 101),(R Z2748 u113 113),(R Z3937 u63 63)⟩,⟨Z785,(R (R Z2142 u58 58) u170 170),Z2900,Z4013⟩,⟨Z1087,Z2335,Z3254,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4133,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1094,Z2342,(R Z3262 u95 95)⟩,⟨(R u7 Z338 7),(R Z1498 u94 94),Z2486,Z3661⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u37 Z1906 37),Z2760,(R Z3944 u29 29)⟩,⟨Z799,Z2154,(R Z2910 u116 116),(R Z4052 u29 29)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4149,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1174 71),Z2365,Z3318⟩,⟨(R u1 Z392 1),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2590 u82 82) u113 113) u116 116),Z3757⟩,⟨Z635,Z1957,Z2784,Z3961⟩,⟨Z868,Z2197,(R u121 Z3026 121),Z4083⟩⟩,⟨⟨⟨Z158,Z4165,Z158,Z158⟩,Z1224,Z2383,Z3382⟩,⟨Z444,Z1765,Z2652,Z3901⟩,⟨(R Z678 u142 142),Z2033,Z2803,Z3980⟩,⟨(R Z969 u91 91),Z2262,(R u57 Z3111 57),Z4100⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z2439,Z3501⟩,⟨(R u90 Z485 90),(R u37 Z1875 37),Z2700,Z3925⟩,⟨Z769,(R u121 Z2100 121),Z2869,(R Z4001 u29 29)⟩,⟨Z1051,(R u101 Z2307 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4137,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1099 u150 150),Z2346,Z3293⟩,⟨(R u7 Z342 7),(R u32 Z1516 32),(R u57 Z2499 57),Z3668⟩,⟨Z588,(R u37 Z1910 37),Z2766,Z3949⟩,⟨(R Z809 u96 96),(R Z2164 u122 122),(R u57 Z2925 57),(R Z4056 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4153,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1195,Z2369,Z3323⟩,⟨(R u1 Z405 1),Z1723,(R (R Z2615 u59 59) u179 179),Z3823⟩,⟨(R Z647 u69 69),(R u37 (R u7 Z1973 7) 37),Z2791,(R Z3968 u100 100)⟩,⟨Z880,Z2218,(R u121 Z3037 121),Z4087⟩⟩,⟨⟨Z162,Z1235,Z2409,Z3388⟩,⟨Z455,(R Z1813 u100 100),Z2656,Z3911⟩,⟨Z685,Z2053,Z2807,(R Z3987 u100 100)⟩,⟨(R (R Z994 u28 28) u148 148),(R Z2273 u100 100),(R u121 Z3138 121),(R Z4104 u100 100)⟩⟩,⟨⟨(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23),(R u27 Z1355 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3551⟩,⟨Z497,(R u37 (R Z1888 u5 5) 37),(R u37 Z2714 37),Z3930⟩,⟨Z773,Z2112,(R (R Z2883 u64 64) u184 184),Z4006⟩,⟨Z1060,(R u101 Z2320 101),Z3198,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4141,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1123 u82 82) u94 94),Z2351,Z3301⟩,⟨(R u71 Z362 71),(R u32 (R u31 Z1609 31) 32),Z2548,Z3696⟩,⟨Z595,(R Z1931 u166 166),Z2771,Z3953⟩,⟨(R u1 Z823 1),(R Z2169 u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4060 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4157 u63 63),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u32 Z1200 32),Z2373,Z3328⟩,⟨(R u65 Z421 65),Z1729,(R (R Z2641 u113 113) u116 116),Z3866⟩,⟨Z665,(R u101 (R u71 Z1999 71) 101),Z2795,Z3972⟩,⟨Z917,Z2222,Z3097,Z4091⟩⟩,⟨⟨(R (R Z189 u66 66) u100 100),(R u121 (R u90 Z1270 90) 121),Z2415,Z3417⟩,⟨Z467,Z1825,Z2660,(R Z3916 u100 100)⟩,⟨(R Z703 u94 94),(R u57 Z2067 57),Z2834,Z3991⟩,⟨(R (R Z1018 u82 82) u116 116),(R u37 Z2278 37),(R u121 Z3149 121),(R Z4108 u100 100)⟩⟩,⟨⟨(R u71 Z328 71),(R u90 Z1435 90),Z2464,Z3633⟩,⟨Z523,(R u101 Z1892 101),(R u101 Z2734 101),Z3934⟩,⟨(R u32 Z777 32),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2888,Z4010⟩,⟨Z1076,Z2330,(R (R Z3209 u94 94) u122 122),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4145,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1128 u82 82) u94 94),Z2358,(R Z3313 u96 96)⟩,⟨(R u71 Z369 71),(R u37 (R u1 Z1666 1) 37),(R (R Z2565 u58 58) u178 178),Z3746⟩,⟨(R (R (R Z625 u5 5) u15 15) u29 29),(R u101 Z1938 101),Z2776,Z3957⟩,⟨(R u65 Z851 65),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2940 121),(R (R Z4064 u29 29) u63 63)⟩⟩,⟨⟨⟨Z152,(R Z4161 u63 63),Z152,Z152⟩,Z1212,Z2377,Z3359⟩,⟨(R u65 Z431 65),Z1755,(R Z2646 u113 113),Z3897⟩,⟨(R Z673 u142 142),Z2025,Z2799,Z3976⟩,⟨(R Z940 u23 23),Z2255,(R (R Z3102 u116 116) u122 122),Z4096⟩⟩,⟨⟨(R Z270 u5 5),(R u90 Z1317 90),Z2430,Z3472⟩,⟨(R u90 Z476 90),(R (R Z1842 u44 44) u164 164),Z2664,Z3921⟩,⟨(R u71 Z742 71),(R u57 Z2080 57),Z2855,Z3995⟩,⟨Z1023,(R u37 Z2290 37),Z3166,(R Z4112 u100 100)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1494 u94 94) u95 95),Z2482,Z3644⟩,⟨Z546,(R u101 Z1899 101),Z2753,(R Z3938 u63 63)⟩,⟨Z788,(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z2906 u116 116),Z4014⟩,⟨Z1088,Z2336,Z3258,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4134,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1095,Z2343,(R Z3263 u95 95)⟩,⟨(R u7 Z339 7),(R Z1499 u95 95),(R u57 Z2490 57),Z3663⟩,⟨Z573,(R u37 Z1907 37),Z2762,Z3946⟩,⟨Z802,Z2156,(R Z2911 u116 116),(R (R Z4053 u29 29) u100 100)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4150,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1182,Z2366,Z3319⟩,⟨(R u1 Z396 1),(R u101 (R u65 Z1698 65) 101),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3816⟩,⟨Z641,Z1958,Z2786,(R Z3964 u29 29)⟩,⟨Z871,Z2201,(R u121 Z3027 121),Z4084⟩⟩,⟨⟨⟨Z159,(R Z4166 u63 63),Z159,Z159⟩,Z1227,(R Z2404 u15 15),Z3384⟩,⟨Z447,Z1773,Z2653,Z3902⟩,⟨Z679,Z2034,Z2804,(R Z3983 u29 29)⟩,⟨Z970,Z2265,(R u121 Z3132 121),(R Z4101 u63 63)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z2450,Z3519⟩,⟨(R Z488 u66 66),(R u37 Z1879 37),(R u37 Z2703 37),Z3926⟩,⟨(R u32 Z770 32),(R u121 Z2102 121),Z2875,Z4003⟩,⟨Z1054,(R u101 Z2310 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4138,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1100 u150 150),Z2347,Z3295⟩,⟨(R u7 Z343 7),Z1520,(R u57 Z2503 57),Z3670⟩,⟨Z591,(R u37 Z1911 37),Z2767,Z3950⟩,⟨Z811,(R Z2166 u122 122),(R u57 Z2926 57),(R Z4057 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4154,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u32 Z1196 32),Z2370,Z3324⟩,⟨(R Z410 u137 137),Z1724,(R (R Z2616 u59 59) u179 179),Z3824⟩,⟨(R Z651 u69 69),(R u37 (R u7 Z1974 7) 37),Z2792,Z3969⟩,⟨Z883,Z2219,(R u121 Z3039 121),Z4088⟩⟩,⟨⟨Z163,(R u57 (R u27 Z1250 27) 57),Z2411,Z3390⟩,⟨Z458,(R Z1814 u100 100),Z2657,Z3913⟩,⟨(R Z699 u94 94),Z2057,(R (R Z2830 u23 23) u63 63),Z3988⟩,⟨(R (R Z995 u28 28) u148 148),(R Z2274 u100 100),(R u121 Z3142 121),(R Z4105 u100 100)⟩⟩,⟨⟨(R u71 Z319 71),(R u31 (R u27 Z1358 27) 31),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3598⟩,⟨(R u27 Z503 27),(R u101 Z1889 101),(R u37 Z2716 37),Z3931⟩,⟨(R u32 Z774 32),Z2117,(R (R Z2884 u64 64) u184 184),Z4007⟩,⟨Z1067,(R u101 Z2322 101),(R Z3205 u122 122),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4142,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1124 u82 82) u94 94),Z2353,Z3302⟩,⟨(R u71 Z365 71),(R u32 (R u31 Z1614 31) 32),Z2560,Z3742⟩,⟨Z596,(R u101 Z1934 101),Z2772,Z3954⟩,⟨(R u1 Z827 1),Z2170,(R u121 Z2935 121),(R Z4061 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4158,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u32 Z1202 32),Z2374,Z3351⟩,⟨(R u65 Z424 65),Z1732,(R (R Z2642 u113 113) u116 116),Z3868⟩,⟨Z667,(R u101 (R u71 Z2000 71) 101),Z2796,Z3973⟩,⟨(R u27 Z919 27),Z2250,(R (R Z3099 u116 116) u122 122),Z4092⟩⟩,⟨⟨Z264,(R u121 (R u90 Z1271 90) 121),Z2418,Z3427⟩,⟨(R u90 Z469 90),Z1831,Z2661,Z3918⟩,⟨(R Z704 u94 94),(R u57 Z2070 57),Z2837,Z3992⟩,⟨(R (R Z1019 u82 82) u116 116),(R u37 Z2281 37),(R u121 Z3150 121),(R Z4109 u100 100)⟩⟩,⟨⟨(R u71 Z330 71),(R u90 Z1436 90),Z2471,Z3635⟩,⟨Z526,(R u101 Z1895 101),(R u101 Z2736 101),Z3935⟩,⟨(R u32 Z778 32),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2889,Z4011⟩,⟨Z1077,Z2332,(R (R Z3210 u94 94) u122 122),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4146 u63 63),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u71 Z1161 71),Z2359,(R Z3315 u96 96)⟩,⟨(R u71 Z370 71),(R u37 (R u1 Z1672 1) 37),(R (R Z2567 u58 58) u178 178),Z3752⟩,⟨Z628,(R u101 Z1939 101),Z2780,Z3958⟩,⟨(R u65 Z854 65),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2941 121),(R Z4079 u100 100)⟩⟩,⟨⟨⟨Z155,Z4162,Z155,Z155⟩,Z1215,Z2379,Z3372⟩,⟨Z436,(R (R Z1760 u66 66) u100 100),Z2649,Z3898⟩,⟨(R Z674 u142 142),Z2028,Z2800,Z3977⟩,⟨Z947,Z2256,(R (R Z3104 u116 116) u122 122),Z4097⟩⟩,⟨⟨Z287,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z2432,Z3488⟩,⟨(R u90 Z478 90),(R (R Z1843 u44 44) u164 164),Z2665,Z3922⟩,⟨(R u71 Z746 71),(R u57 Z2083 57),Z2856,Z3996⟩,⟨(R (R (R Z1044 u5 5) u23 23) u29 29),(R u37 Z2291 37),Z3167,(R (R Z4113 u63 63) u100 100)⟩⟩,⟨⟨Z334,(R (R Z1495 u94 94) u95 95),Z2483,Z3645⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u101 Z1901 101),Z2754,Z3939⟩,⟨Z791,Z2145,(R Z2907 u116 116),Z4015⟩,⟨Z1089,Z2339,(R Z3259 u95 95),(R Z4130 u63 63)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
