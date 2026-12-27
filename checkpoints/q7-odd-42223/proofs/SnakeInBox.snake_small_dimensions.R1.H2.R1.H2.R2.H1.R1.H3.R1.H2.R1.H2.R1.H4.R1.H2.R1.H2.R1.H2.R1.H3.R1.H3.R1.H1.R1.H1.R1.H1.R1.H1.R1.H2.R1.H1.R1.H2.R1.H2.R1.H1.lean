import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2472781 : Store4 := (node (node (node (node (node (lf 286725) (lf 19864535048) (lf 1540279456911376406) (lf 3359035)) (node (lf 1187857) (lf 101167217803412) (lf 6913024035) (lf 3408255)) (node (lf 7969714099905612644488) (lf 35738356244527) (lf 7449976913) (lf 100067101294636)) (node (lf 53330676293657) (lf 1630279) (lf 3195139) (lf 16912449603))) (node (node (lf 11074084997) (lf 1417261) (lf 6241869851) (lf 3162443)) (node (lf 1812111379) (lf 106115288719513) (lf 130857454854342) (lf 12886007872)) (node (lf 10478164982626875818004) (lf 96114251522628260181950494) (lf 1153058409375531192) (lf 12080242740)) (node (lf 123708011454617) (lf 745551) (lf 3195149) (lf 15033172054))) (node (node (lf 1122313) (lf 7449468967) (lf 139103322218653) (lf 3375457)) (node (lf 12147957909) (lf 104466222637226) (lf 130857723322538) (lf 17046757502)) (node (lf 1302559) (lf 140200551833759) (lf 141304224522429) (lf 15302311990)) (node (lf 3020201989) (lf 15906611405) (lf 3522841) (lf 138553901154406))) (node (node (lf 95118293082253) (lf 3557187603) (lf 1843297) (lf 3482023)) (node (lf 1253401) (lf 106115557138589) (lf 1135037413930598572) (lf 94568469331996)) (node (lf 12819095703) (lf 141300197630113) (lf 141304359002361) (lf 12885450816)) (node (lf 6912532515) (lf 15101206733) (lf 3391789) (lf 6912532515)))) (node (node (node (lf 1106053) (lf 32438613270563) (lf 53332287348761) (lf 3309887)) (node (lf 5436088337) (lf 1396149973036711974) (lf 129757943210148) (lf 3539327)) (node (lf 7969822190145161560200) (lf 35738356211743) (lf 24696963152) (lf 13892943916)) (node (lf 106113677910173) (lf 15638077639) (lf 3293443) (lf 15033172047))) (node (node (lf 11074183301) (lf 1351139264859242508) (lf 68725987057755) (lf 3342667)) (node (lf 29138736029715) (lf 136902151184565) (lf 136904835916005) (lf 704519)) (node (lf 88521223397517) (lf 140200686117051) (lf 8389615707) (lf 15302295604)) (node (lf 1335331) (lf 1925325) (lf 3211535) (lf 16912449622))) (node (node (lf 9739988966106397196292) (lf 12819226795) (lf 139103053652125) (lf 3514795)) (node (lf 12147925125) (lf 104466155389082) (lf 68726792478765) (lf 100065759117336)) (node (lf 6375612447) (lf 175926223028256) (lf 139104060407996) (lf 139650191573046)) (node (lf 125905692565667) (lf 663631) (lf 3522845) (lf 139654889193596))) (node (node (lf 647185) (lf 3959840803) (lf 53332287299617) (lf 3449251)) (node (lf 48930482233365) (lf 139101174472861) (lf 1957999) (lf 105563585773596)) (node (lf 35736342749213) (lf 9445602264933595480224) (lf 141304358969537) (lf 123158187999296)) (node (lf 56628540203047) (lf 1777861) (lf 3375413) (lf 56628540203047)))) (node (node (node (lf 1089541) (lf 102816082665643) (lf 2040025) (lf 3440961)) (node (lf 10805715081) (lf 105015777091751) (lf 1892455) (lf 11543085063)) (node (lf 50031738724379) (lf 34638576148527) (lf 811059) (lf 126455380754476)) (node (lf 123708011454623) (lf 1044953874766020804) (lf 3449251) (lf 15435874383))) (node (node (lf 73735) (lf 130303739076749) (lf 53332555702301) (lf 3473751)) (node (lf 29138736029701) (lf 1116998273120780468) (lf 136355080093924) (lf 1867911)) (node (lf 121508719730843) (lf 140200686117039) (lf 8523833403) (lf 139650057355316)) (node (lf 11476967587) (lf 5436448781) (lf 3326223) (lf 16644833376))) (node (node (lf 684626317392527492) (lf 16040583343) (lf 69825498701915) (lf 3424615)) (node (lf 30238650343447) (lf 139101174472891) (lf 68726792233005) (lf 10201194520)) (node (lf 6375858207) (lf 175926223028256) (lf 1720444884831944766) (lf 13893058618)) (node (lf 125905692565637) (lf 1712335) (lf 3375401) (lf 125905692565637))) (node (node (lf 1187975) (lf 1387137825643986964) (lf 12986944728738332016672) (lf 3391869)) (node (lf 10330573015638421454868) (lf 139100905906333) (lf 7449927727) (lf 10469687324)) (node (lf 18143888220177) (lf 811075) (lf 141304224555201) (lf 138551351017536)) (node (lf 127005875364007) (lf 1613973) (lf 3506485) (lf 127005875364007)))) (node (node (node (lf 1409392645) (lf 129205167022243) (lf 136904298930329) (lf 3547567)) (node (lf 14027071633) (lf 104465886920854) (lf 1612349146650951718) (lf 12214919222)) (node (lf 12483526811) (lf 69823216672815) (lf 140754200363224) (lf 100067638165556)) (node (lf 106113677893777) (lf 1044953874766020744) (lf 3383707) (lf 16912449615))) (node (node (lf 1122439) (lf 8707709976289488437388) (lf 15101305037) (lf 3490139)) (node (lf 99516339658901) (lf 11585104751532957909034) (lf 7181459499) (lf 2031751)) (node (lf 8117414157133615939732) (lf 140200551866551) (lf 208915598884956) (lf 12214460470)) (node (lf 3020202019) (lf 15906513101) (lf 3375385) (lf 2031844))) (node (node (lf 42334217805837) (lf 105564995960976) (lf 69825364451415) (lf 3375473)) (node (lf 47832447049751) (lf 103916399599773) (lf 139104127590605) (lf 126454038577176)) (node (lf 14966595743) (lf 141300197744825) (lf 140754603065566) (lf 126456320278586)) (node (lf 1026915284114751620) (lf 1712209) (lf 3522857) (lf 1026915284114751620))) (node (node (lf 1302663) (lf 101716973625493) (lf 8302034753247350751392) (lf 3506557)) (node (lf 88520954929289) (lf 9298010295745849426076) (lf 140203773452463) (lf 16644276252)) (node (lf 53328528777233) (lf 15369543813) (lf 1157564758855778496) (lf 15033172035)) (node (lf 2617548809) (lf 48934106488855) (lf 3424567) (lf 2617548809))))) (node (node (node (node (lf 548869) (lf 19864518664) (lf 12617996333166656798742) (lf 3391803)) (node (lf 1140957193) (lf 103366241058964) (lf 130307766132901) (lf 3441023)) (node (lf 7969822190145161576596) (lf 35738356244511) (lf 202317522370640) (lf 105564659515436)) (node (lf 53330676293649) (lf 12027664488512300269574) (lf 3227907) (lf 17046683715))) (node (node (lf 13221568645) (lf 1351104630041640972) (lf 6376087579) (lf 3195211)) (node (lf 1812127763) (lf 136902151184567) (lf 130857454854310) (lf 1105987)) (node (lf 10478164980977407000588) (lf 106115691405495) (lf 1153058409375531192) (lf 13893009460)) (node (lf 123708011454609) (lf 876623) (lf 3244301) (lf 1867862))) (node (node (lf 1140924421) (lf 7449600047) (lf 16980353229) (lf 3408225)) (node (lf 99516339626117) (lf 104466222637210) (lf 1941613) (lf 85772107743256)) (node (lf 2214846491) (lf 9371810785588751483038) (lf 140754468831452) (lf 126456051843126)) (node (lf 3557072901) (lf 15906480269) (lf 3244315) (lf 139653412798566))) (node (node (lf 95118293049477) (lf 3959873587) (lf 53332690051153) (lf 3539313)) (node (lf 18143619768341) (lf 139101174472885) (lf 1067481769849749676) (lf 98966515908636)) (node (lf 14966841503) (lf 7121298999747529801888) (lf 141304359002337) (lf 12885549120)) (node (lf 3691372583) (lf 15101206673) (lf 3440941) (lf 3691372583)))) (node (node (node (lf 1335429) (lf 10994736874783114616866) (lf 1843417) (lf 3350935)) (node (lf 10035389081661512712200) (lf 1396149973036711958) (lf 127558718357668) (lf 10200743943)) (node (lf 1269787) (lf 69823350956087) (lf 24696946768) (lf 11543429164)) (node (lf 123705863954589) (lf 15638077637) (lf 3326211) (lf 15034081376))) (node (node (lf 13221798021) (lf 130303739125925) (lf 53332555816989) (lf 3178833)) (node (lf 29139004465171) (lf 136901614280857) (lf 15638257893) (lf 15033171975)) (node (lf 121506840682651) (lf 106115691372719) (lf 8389615675) (lf 126455917625396)) (node (lf 2885984291) (lf 1925327) (lf 3244303) (lf 17046683734))) (node (node (lf 84122371432581) (lf 16040452267) (lf 1135030266232406172) (lf 3539297)) (node (lf 810733705035423876) (lf 106115557187765) (lf 8389501005) (lf 102264782405656)) (node (lf 2080595991) (lf 21475369022) (lf 2089087) (lf 105565599039546)) (node (lf 125906229436579) (lf 647239) (lf 3178785) (lf 125906229436579))) (node (node (lf 647199) (lf 1482805) (lf 12986944728738600517712) (lf 3187075)) (node (lf 48929945329673) (lf 103915996946589) (lf 7449960551) (lf 10469531676)) (node (lf 35736342749209) (lf 9445602264933327044768) (lf 141304358772929) (lf 15302393920)) (node (lf 88859811120685952352403462) (lf 1777813) (lf 3391797) (lf 88859811120685952352403462)))) (node (node (node (lf 872488965) (lf 102815948431523) (lf 1777817) (lf 3473729)) (node (lf 11879456905) (lf 104465954168998) (lf 1612349146651181126) (lf 12080021511)) (node (lf 10404368998033204142098) (lf 69823216705591) (lf 203417839222834) (lf 16644407340)) (node (lf 88521223381137) (lf 972891882010476680) (lf 3482023) (lf 15436734566))) (node (node (lf 188423) (lf 6936768500368374268044) (lf 68725987057693) (lf 3490135)) (node (lf 29139004465157) (lf 1116994424628740248) (lf 1925227) (lf 15435874311)) (node (lf 121508719763613) (lf 140200686117023) (lf 2072701) (lf 102266795671606)) (node (lf 11476983971) (lf 7315628109) (lf 3457297) (lf 138553498501216))) (node (node (lf 1155085) (lf 106114751783085) (lf 69825498701911) (lf 3457383)) (node (lf 47830836387863) (lf 103916399665325) (lf 139104127639781) (lf 13892780056)) (node (lf 10805829787) (lf 21475368992) (lf 1720444884026638398) (lf 12482953274)) (node (lf 125906229436549) (lf 1695943) (lf 3408169) (lf 125906229436549))) (node (node (lf 1302673) (lf 1387137825643986964) (lf 12986944727638820388896) (lf 3416479)) (node (lf 10330573011789929414664) (lf 7084401006900703232156) (lf 8523735087) (lf 123155772080156)) (node (lf 35736342732825) (lf 1679557) (lf 141303956119745) (lf 139650862661696)) (node (lf 819750800901554310) (lf 14832836757) (lf 3522869) (lf 819750800901554310)))) (node (node (node (lf 2483134469) (lf 837765199746654370) (lf 16711884953) (lf 3211591)) (node (lf 14027202705) (lf 106115288719541) (lf 13208364209366475784230) (lf 12482723847)) (node (lf 12483543195) (lf 69823216672799) (lf 140754200363192) (lf 102266661453876)) (node (lf 123705863938193) (lf 1044953874766004360) (lf 3178761) (lf 16913129596))) (node (node (lf 1237127) (lf 4228243499) (lf 16980386013) (lf 3277149)) (node (lf 10537345173) (lf 11585104751532957909018) (lf 16040960235) (lf 16912449543)) (node (lf 8117414157133615939724) (lf 140200551866543) (lf 208915598770268) (lf 13893025846)) (node (lf 3557072931) (lf 14832738501) (lf 3408153) (lf 16913301628))) (node (node (lf 9887797112474236461060) (lf 3691421747) (lf 140202833862815) (lf 3408241)) (node (lf 100615985504407) (lf 139100906021037) (lf 139104127590573) (lf 16644243480)) (node (lf 10671579287) (lf 141300197744801) (lf 140754603065534) (lf 16644522042)) (node (lf 1026919682631049348) (lf 6510223437) (lf 3195179) (lf 1026919682631049348))) (node (node (lf 1433759) (lf 103915996881045) (lf 9445746397716005191840) (lf 3539325)) (node (lf 119307817394327) (lf 9298023808193998979228) (lf 1076488969238724782) (lf 138548935098396)) (node (lf 53330676293661) (lf 15369609413) (lf 1157563659344150720) (lf 1867843)) (node (lf 19864535076) (lf 52232641372183) (lf 3473719) (lf 19864535076))))) (node (node (node (node (lf 548899) (lf 1400875) (lf 1540282755446259734) (lf 3522875)) (node (lf 2214731789) (lf 1499191) (lf 128108474179749) (lf 3473791)) (node (lf 7969822186296669536392) (lf 69823350956091) (lf 24696963180) (lf 11543273516)) (node (lf 87046200935750735069642768) (lf 12027736546106338197510) (lf 3252619) (lf 704591))) (node (node (lf 10000375941) (lf 1351139264859291684) (lf 12765696389844770185242) (lf 3244363)) (node (lf 1220629) (lf 136901614297241) (lf 127558852591782) (lf 1695751)) (node (lf 10478164982626875768844) (lf 106115691405487) (lf 8523849851) (lf 12080300084)) (node (lf 8265006124671624773776) (lf 12175328519692063703106) (lf 3326221) (lf 15435874390))) (node (node (lf 1677795333) (lf 12819243183) (lf 14832738461) (lf 3440993)) (node (lf 10537312389) (lf 855787295844155546) (lf 8389501035) (lf 94568200896536)) (node (lf 2214846487) (lf 9371810785588483047582) (lf 140754468831420) (lf 16644489270)) (node (lf 29140078338053) (lf 8707854109071898083468) (lf 3326235) (lf 16913465468))) (node (node (lf 112711552966797) (lf 3691405347) (lf 53332555800657) (lf 3359091)) (node (lf 13745439023113) (lf 106115557073053) (lf 1135037413930401964) (lf 100066027552796)) (node (lf 8191210140627843104918) (lf 9445602264933595545776) (lf 141304359002305) (lf 13893107776)) (node (lf 6912598055) (lf 1008921229322190992) (lf 3457325) (lf 6912598055)))) (node (node (node (lf 1335431) (lf 10994736881380318601250) (lf 16711950553) (lf 3375425)) (node (lf 10805715085) (lf 1396146124410372118) (lf 129757741613220) (lf 10201653272)) (node (lf 32437673631771) (lf 69823350956079) (lf 1007715) (lf 123156845821996)) (node (lf 106113677910169) (lf 15637979273) (lf 3350935) (lf 1867855))) (node (node (lf 7231862348606289805445) (lf 130303739125901) (lf 68725718605853) (lf 3359063)) (node (lf 15944596496389) (lf 136902151184537) (lf 16712016103) (lf 15033491552)) (node (lf 103914386186389) (lf 106115691372703) (lf 8523833451) (lf 16644472884)) (node (lf 87650737709102135901454371) (lf 15705161932) (lf 3260687) (lf 15302656096))) (node (node (lf 10268778629) (lf 12819226791) (lf 1826911) (lf 3359079)) (node (lf 1237015) (lf 106115557187757) (lf 8389500973) (lf 105563317338136)) (node (lf 6375596059) (lf 175926223028256) (lf 1720444884832075870) (lf 12482797626)) (node (lf 99517413499013) (lf 778319) (lf 3359011) (lf 99517413499013))) (node (node (lf 647215) (lf 169328347856932) (lf 12986944728738600517664) (lf 3219847)) (node (lf 48930482233353) (lf 139100905971885) (lf 8523735147) (lf 10469629980)) (node (lf 53328528793625) (lf 9445602263833815416992) (lf 141304224751841) (lf 126456722931776)) (node (lf 100617059360931) (lf 1810629) (lf 3424565) (lf 100617059360931)))) (node (node (node (lf 1409359877) (lf 129204227498147) (lf 16711884953) (lf 3506497)) (node (lf 14026940553) (lf 104465954168982) (lf 1612349146651181094) (lf 12080701492)) (node (lf 102815008792731) (lf 69823216705583) (lf 141303956185273) (lf 138550008840236)) (node (lf 106113677893785) (lf 1044949476048404616) (lf 3514795) (lf 2031695))) (node (node (lf 319495) (lf 8707709976289488486540) (lf 68725718491165) (lf 3539287)) (node (lf 10182728842672787832836) (lf 1116998273120764056) (lf 7449976939) (lf 15436144742)) (node (lf 6936696433977169445004) (lf 105015911309487) (lf 1711436586065690716) (lf 105565330604086)) (node (lf 93469629776035) (lf 6241755149) (lf 3490065) (lf 139653010145376))) (node (node (lf 15944059559941) (lf 106114751766673) (lf 53332690001951) (lf 3539303)) (node (lf 47832447000599) (lf 103916399665309) (lf 130307900350637) (lf 123155503644696)) (node (lf 10805829783) (lf 106115691421881) (lf 141304358887615) (lf 123157785346106)) (node (lf 810742502000967812) (lf 1827023) (lf 3424553) (lf 810742502000967812))) (node (node (lf 1433745) (lf 169328347742228) (lf 141302345474257) (lf 3441021)) (node (lf 10330573015638421454856) (lf 9298023808194401697964) (lf 140203773485287) (lf 15302098972)) (node (lf 53328528777241) (lf 1876165) (lf 1157564759124410592) (lf 1695811)) (node (lf 1035923583015338118) (lf 120960776175764) (lf 3359031) (lf 1035923583015338118)))) (node (node (node (lf 2483200005) (lf 1053937981860438178) (lf 6376104027) (lf 3227975)) (node (lf 7674638256168252833928) (lf 101717107974297) (lf 131407277777063) (lf 12483354682)) (node (lf 1286173) (lf 96111964126363120197550110) (lf 140754200232120) (lf 105565196386356)) (node (lf 123708011454621) (lf 647245) (lf 3211529) (lf 17046683727))) (node (node (lf 1368199) (lf 7449468971) (lf 15101304989) (lf 3342685)) (node (lf 99516071190661) (lf 11585104749883086422042) (lf 15906726059) (lf 16912539772)) (node (lf 8117414155484147122316) (lf 140200551866527) (lf 141304224653533) (lf 12214517814)) (node (lf 29140078338083) (lf 15906480325) (lf 3424537) (lf 17047519358))) (node (node (lf 9887797121270329483268) (lf 3959857203) (lf 123160269275294) (lf 3441009)) (node (lf 86871620378758) (lf 139100906021021) (lf 130307497500845) (lf 138548666662936)) (node (lf 12819095707) (lf 141300197728441) (lf 140754602934462) (lf 138550948364346)) (node (lf 1368103) (lf 6510223377) (lf 3244331) (lf 1368103))) (node (node (lf 1695903) (lf 103366442524836) (lf 9445746396616225063072) (lf 3359103)) (node (lf 101715631349909) (lf 1564735) (lf 1144045712696787118) (lf 139648446742556)) (node (lf 35736342700049) (lf 13758931077) (lf 3162371) (lf 15435874371)) (node (lf 162730271342600) (lf 1540282755513507910) (lf 3506487) (lf 162730271342600))))) (node (node (node (node (lf 9518817198302440767492) (lf 32438747504683) (lf 1777753) (lf 3277119)) (node (lf 2214731785) (lf 34638307581975) (lf 129757943210180) (lf 3506559)) (node (lf 7969822190145161576584) (lf 35738356211759) (lf 202317522370640) (lf 11543371820)) (node (lf 88521357631641) (lf 126457663250566) (lf 3285391) (lf 1695830))) (node (node (lf 11074117765) (lf 1351139264859291660) (lf 1810525) (lf 3260747)) (node (lf 15944596496403) (lf 106115288703129) (lf 130857387475110) (lf 1105999)) (node (lf 88521223397525) (lf 106115691405471) (lf 8389615723) (lf 123157382692916)) (node (lf 8265006124671624741008) (lf 1695949) (lf 3162383) (lf 2031702))) (node (node (lf 1677860873) (lf 11745452199) (lf 16980353181) (lf 3490145)) (node (lf 12147990677) (lf 103366643761306) (lf 7315742765) (lf 98966247473176)) (node (lf 4228128799) (lf 1581121) (lf 140754468700348) (lf 138550679928886)) (node (lf 99517413499043) (lf 1695823) (lf 3490077) (lf 17047683198))) (node (node (lf 918828891648401540) (lf 3691405331) (lf 53332555735073) (lf 3252619)) (node (lf 18143619751945) (lf 139101174472877) (lf 1135037413527748780) (lf 102265050841116)) (node (lf 1318945) (lf 9445602264933595545760) (lf 141304358969569) (lf 12885606464)) (node (lf 6912663591) (lf 1810649) (lf 3522861) (lf 6912663591)))) (node (node (node (lf 10872733828) (lf 96218878664867) (lf 15101272217) (lf 3408193)) (node (lf 14026940557) (lf 1396149973036613654) (lf 1062977070777794724) (lf 10469212167)) (node (lf 32437539397651) (lf 69823350956063) (lf 1007667) (lf 15302230060)) (node (lf 123705863954585) (lf 15638143113) (lf 3416479) (lf 1867983))) (node (node (lf 1105927) (lf 130304812884133) (lf 68725987057741) (lf 3424599)) (node (lf 29139004497941) (lf 864792845495992472) (lf 16712016101) (lf 1867783)) (node (lf 121506572230805) (lf 140200686117047) (lf 8523833435) (lf 138550545711156)) (node (lf 11208532131) (lf 6241787981) (lf 3293455) (lf 126458870415456))) (node (node (lf 10268844169) (lf 16040452263) (lf 53332690034775) (lf 3408231)) (node (lf 47830433718291) (lf 106115557187741) (lf 7315497005) (lf 10201096216)) (node (lf 4228112407) (lf 175926223028256) (lf 1720444884832075838) (lf 12482895930)) (node (lf 125906229502117) (lf 909391) (lf 3211559) (lf 125906229502117))) (node (node (lf 9961593105864873607174) (lf 169328347856916) (lf 12986944728738600452128) (lf 3375485)) (node (lf 10330320810210796666888) (lf 139100905971869) (lf 8523735143) (lf 13892812828)) (node (lf 53330676293663) (lf 581699) (lf 141304224751809) (lf 16644571200)) (node (lf 127005875298467) (lf 1810581) (lf 3473717) (lf 127005875298467)))) (node (node (node (lf 2483101701) (lf 129205167038635) (lf 16711950553) (lf 3522881)) (node (lf 11879587985) (lf 101167352037526) (lf 1612345298024710182) (lf 12214255623)) (node (lf 10604478619) (lf 69823216705567) (lf 141303956054201) (lf 139649520484396)) (node (lf 123705863938201) (lf 1044953874094915720) (lf 3547567) (lf 2031823))) (node (node (lf 581639) (lf 8707709974640019669132) (lf 12839366271999406604316) (lf 3359067)) (node (lf 86321931657349) (lf 1531963) (lf 7315742763) (lf 2031623)) (node (lf 8117288054694580748428) (lf 105015911309471) (lf 208915598884972) (lf 12214362166)) (node (lf 1351717) (lf 7315496973) (lf 3178773) (lf 15436906598))) (node (node (lf 24740957921293) (lf 97318457409680) (lf 69825498701855) (lf 3285391)) (node (lf 47832446984211) (lf 139100906021045) (lf 139104127639725) (lf 15302066200)) (node (lf 12819112095) (lf 106115691389089) (lf 141304358756543) (lf 15302344762)) (node (lf 1026919682631049378) (lf 1958095) (lf 3457321) (lf 1026919682631049378))) (node (node (lf 1695889) (lf 103916265447589) (lf 9445746397716005191888) (lf 3473789)) (node (lf 10330573015638421438472) (lf 9298023808194401632412) (lf 140203773485231) (lf 126454307012636)) (node (lf 35736342732817) (lf 1613957) (lf 1157564759124213952) (lf 704579)) (node (lf 1035927981531652230) (lf 52232775720983) (lf 3408183) (lf 1035927981531652230)))) (node (node (node (lf 10000343173) (lf 1053944579064430763) (lf 8255152219) (lf 3342663)) (node (lf 1543675923) (lf 136901614297269) (lf 131407143297191) (lf 12885426183)) (node (lf 51129505521691) (lf 96114251527134608588390430) (lf 136904768684216) (lf 12080144436)) (node (lf 123705863905425) (lf 630851) (lf 3178765) (lf 17047347326))) (node (node (lf 1630343) (lf 4228243495) (lf 123709890863261) (lf 3318163)) (node (lf 10268876933) (lf 105015911211163) (lf 16040943787) (lf 17046683655)) (node (lf 8117414157133615890572) (lf 140200551833775) (lf 141304224653501) (lf 123157516910646)) (node (lf 3557138469) (lf 13758931085) (lf 3490073) (lf 16644882534))) (node (node (lf 9887797121271134789636) (lf 3557187619) (lf 139652943691934) (lf 3457393)) (node (lf 100066162565254) (lf 106115557138605) (lf 139104127393965) (lf 139648178307096)) (node (lf 14966579355) (lf 141300197695649) (lf 140203706269886) (lf 139650460008506)) (node (lf 3691307043) (lf 12396644407632502292496) (lf 3309867) (lf 3691307043))) (node (node (lf 927837191354318982) (lf 103366442524820) (lf 7181492323) (lf 3383707)) (node (lf 119309428072601) (lf 35738356244535) (lf 1144045712428351662) (lf 98967589650476)) (node (lf 53328528744465) (lf 15369543813) (lf 3187075) (lf 2031683)) (node (lf 162730271342600) (lf 1540282755513507862) (lf 3522871) (lf 162730271342600))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11b23e5c2ff0695 0xffa3e6c42b089e 0x12523e7c0d908aa 0x10023e8c1e909e2) (w 0xa223e9c0d50812 0x79c24a87d58a22 0x1f660d8800e8faf 0x1f6e0cd818b00fd)) (q (w 0xafe16c82bf0469 0xa2a3eec6730bd5 0x16342c547df8bea 0x14ac29b458b800e) (w 0x1f8e2c885ec8fc3 0x18923f2c43b0a85 0x1c1d285830cce 0x185e2cb86168fcf))) (q (q (w 0x9b23f4c25b04dd 0x16142c147eb84ba 0x16a22c2c0070b07 0x1c03785810cda) (w 0x1fbe33486108fdb 0x18343f8c67f0be9 0x79c1a482890fe7 0x193633f864c8feb)) (q (w 0xa040e681c7001d 0x1fe620a851c8fef 0x19cc33847fb854a 0xd343ffc60f0ffb) (w 0x200e12e826e9003 0xd32402c7e30ce9 0xaac3fc48078302 0x202e0df826c9013)))) (q (q (q (w 0x16c2406c43308d9 0x187c2c6c06f0b1a 0x187e213853a8b63 0x203e24a85110519) (w 0xa0a408c2d50505 0x6dc2444813818e 0x16643328512902b 0x67e0cf807e8a27)) (q (w 0x16ea332c0c10501 0x17ca40bc5eb0ce6 0x74c00745f38b2e 0x19fc30648198396) (w 0x207626c83ac9037 0x1a0c40fc6690c5d 0x17e633485f89043 0x111c2a448238d06))) (q (q (w 0x134c40e482589b6 0x209e0b98352903b 0x1412414c45308d9 0x18b41ff482b89de) (w 0xfb4246482d8b32 0x20c633f867c905f 0xa02419c17b069d 0x165c2ff48359032)) (q (w 0x20de171827e8bff 0x19f2328c6690ca1 0x206e2a7867d9036 0x196241cc1cf04f9) (w 0x1ff432d483b9062 0x20fe1f8848c907b 0x190a420c60f06a5 0x19c623686710ce6))))) (q (q (q (q (w 0xaac421c4150a3d 0x191e3248646908b 0x146a423c7ff06a5 0x111c2a348498952) (w 0x21361f4848a9097 0xd2a427c61706a5 0x21462fa85990c1a 0xe942d4866d0c45)) (q (w 0x13c4275885380de 0x17d433f85b890ab 0x215e18985508beb 0x174242cc15f022d) (w 0x2064141485b8fe2 0x217e418864090bb 0xd3a3fac2ff0fe9 0x12a428c48618cfa))) (q (q (w 0x219614f851c90c7 0x1cb240dc81b0695 0x219e38e872f0ade 0x3a434c2e30a8d) (w 0x1a84007486b8d3a 0x21be1ba848690db 0x9f2291c56f0a45 0xdd4245487185be)) (q (w 0x176e33685da90e7 0x147a43ac7dd0c1d 0x136c2a24877895e 0x1a5634a800e90f3) (w 0x3a2f1c6690bc5 0x178c2f6487b8d72 0x178633985e08bc7 0x191243ec41b10ed)))) (q (q (q (w 0x19842f245918b22 0x172243fc6770bcb 0x106c29145c98b2e 0xf441e983988a47) (w 0x220e0ab807e9103 0xc9c03f4885848a 0x68420c8106864f 0x22262b7851c910f)) (q (w 0xf92445c25b04e1 0x22361cc839706e6 0x14da447c4110a3d 0x157a43fc22910fe) (w 0x14ac29c449f893e 0x17ac2c788409123 0x150a2f5c2750b1f 0x12221ddc3bd0776))) (q (q (w 0x71c141489389b6 0x1fa44bc2ed112b 0xb7416148998492 0x22762b085189137) (w 0x1fa44fc3230529 0x19ba450c3310666 0x108423748a39062 0xba42a348a58846)) (q (w 0xbbc2a348a7888e 0x22ae1ba83f49153 0x832220c4410a8d 0x22b61118229096e) (w 0x22be20980bb0201 0xa52458c33b0581 0xb742a348b38672 0x226245bc447116b)))))) (q (q (q (q (q (w 0x54c16182c702ae 0x22e622985509133 0xaea192c325064d 0x1dca193c5990c02) (w 0xcf403f45998626 0x15842a348bb8676 0x135c26f83ac917b 0x23062238549117f)) (q (w 0xb022cac5950b8d 0xbfc15d45c7866a 0x188c1d248c384c6 0x231627785028c47) (w 0x171a463c2ad1111 0xcdc16145c78422 0x171c03f88c9822a 0x232e28785388b8f))) (q (q (w 0x1542466c3130515 0x13bc3eb48cf8a1e 0x92c16048d18616 0x234e25d84fd04a2) (w 0x14da46ac6690ce9 0x235e12e8273100a 0x154a46cc5250a6d 0x19ba46dc4ef08a6)) (q (w 0x201446c48dd8fe2 0x2386185834a91bf 0x21ca471c0db00fd 0x19ac2db48e58956) (w 0x2d600380b50afa 0x181a2dbc09700fd 0xc842d6c5ad0cae 0x18ac1ef432180de)))) (q (q (q (w 0xf7e03785a70afe 0x15fe04481fb047e 0x75e0eb800b03b5 0x18b20edc3230585) (w 0x19ac2cf46078cfe 0xf741d2805b0c42 0x211c29b462187b6 0x56c08b462b8302)) (q (w 0x79c0fd462d8592 0x239e3ff834a8caf 0x23a629582ff0a6e 0x79c14448eb899a) (w 0x63e0c7819e91db 0x8da0cfc25d1015 0x16f2477c2db042e 0x19242df48f18fde))) (q (q (w 0x23ce0ad811a8b7f 0x189a11cc0650471 0x18ec2c3c3a50b0e 0x7060e082028c4f) (w 0x147247ac37b0919 0x12bc28c48f78832 0x23ee0b9834c91f3 0x1752312c6250749)) (q (w 0x15b43da47ef8fde 0xefe1df848c91fb 0x80a2eac6690ba9 0xaa428d47ef8fde) (w 0x1fd613187f491ff 0x195c2c9c5930bad 0x240603282368baf 0x23b2481c4ad0a31))))) (q (q (q (q (w 0x46a482c6110bf2 0x31c13f490782be 0x242e060827e9213 0x3da486c2ad0ff1) (w 0x16a4037490f902e 0x165e2cb85c08b53 0x1fa2dec6690b79 0xa2a2e0c25504a6)) (q (w 0x20f4285466981aa 0x9b2489c5371223 0x105c290491584b6 0xd243f98668922f) (w 0x220a48cc2ff04c6 0x220e14b8295049a 0x246e21e840b07e9 0xd4a48ec25b0519))) (q (q (w 0xa5248fc0f511e2 0x15dc28e4921853e 0x249616982829247 0xe923f9c7f30699) (w 0x10cc29c43a58c52 0x18ba493c52b0c53 0x15f400345918b22 0x14942a8457d8cd6)) (q (w 0x113e22783fc8c5f 0x872494c25d04e5 0x235429c492b897e 0xd0403f45ed8bda) (w 0x96c40548d5867e 0xcb4195807e925b 0xbf4274854e8657 0x17b629285ec925f)))) (q (q (q (w 0x1d4a498c2fd0581 0x24ce3aa875f08a6 0x1ba49ac25b11d9 0x149429c45ad8b5a) (w 0x79c2778498926f 0x1f7e33f87de9273 0x1bc2d3866b0b95 0x24ee10b82c08b97)) (q (w 0xf414c493d85b2 0x201413a493f8076 0x1c2c185c29283 0x8540da45838226) (w 0x250e10982c08b87 0x221224fc49f0531 0x19fc3004097812e 0x181630c86048c03))) (q (q (w 0xc722c0c581000d 0x70c2c2431d8b5a 0x45a2d6c26104be 0x92c495412f825e) (w 0x11761ea845c910b 0x13fa22fc3d508bd 0xf5c27e44ff87ae 0x7ce01e81f289fb)) (q (w 0x7d227dc3d709f5 0xf40fb41f5807a 0x37e01d80de83ef 0xf9206ec03b01b9) (w 0xe402843e587a2 0x24ae19c855e80a3 0xe121c1c0370705 0xc40244385806e))))))) (q (q (q (q (q (q (w 0x7ae01a81ea8093 0x2332443c2ad110d 0x135c47748cd84c6 0x148e156852291df) (w 0x234a03ec07d1131 0xf24310489987ae 0x15fe1e4857e8c43 0x234e2aa84bb09f9)) (q (w 0x1ba003c589000d 0x169c03745898b56 0x1be2d7806e8b4f 0x22a2d5c5b50115) (w 0x17340d6408b8b66 0x16be31c8424835b 0x6b2212c6370849 0x19fc21241ad8cfe))) (q (q (w 0x16ce3308652884b 0x22a2dac6610cbd 0x1924319408b8cc2 0x16ae32485aa8b9b) (w 0x180a2d7c6490b5d 0x18642f346038ce6 0x176630c85d88bcf 0x16822d3c66b0b4d)) (q (w 0x19b42c045a18cda 0x186633686228b03 0x1a30ec6670c39 0x18fc03740078c7e) (w 0x169630585a480df 0xe0a2e2c60b0b89 0xdbc1c2438386de 0xe0e1e58382870b)))) (q (q (q (w 0xe1a1c2c3cb0709 0x944469438787a6 0x188e01f800e8c17 0x3a319c6a7001d) (w 0x1ac400746378d82 0x18fe35a800e8c73 0x3a324c699001d 0x1af400746538d1a)) (q (w 0x1986356800e8cbf 0x235a03cc07900f9 0xb642e3407d8a56 0x15fe0a3857e8b8f) (w 0xa2a333c25b0511 0x149c312466b84b6 0x14ec29b842d086a 0x1fc08a82c48cdb))) (q (q (w 0xb341298255064a 0x19ce19c82c084a7 0x19fe08a83370589 0x1a3612f82610b09) (w 0x8b6116822b0059 0x17da353c3390591 0x96c335826f0fba 0x2761f1809c8d5b)) (q (w 0xd8c2e080db0529 0xd8e19182cd0542 0x8ca469c4f50981 0x37a46bc2d900c2) (w 0x13d4250494582b6 0x25260f18288928f 0x1cc12b494b84c6 0x23c647880f684af))))) (q (q (q (q (w 0x1da24a6c5d50cb9 0x252a4a7c56f0ada 0x216c0fd43118622 0x177c105485b91da) (w 0xf6c4294007800e 0x252e0e3827c8bbf 0x183c4a8c7dd1015 0xa24411854e92a7)) (q (w 0x1dca4aac1e309e6 0x6b24abc56f0ac2 0x214a0d6c2090902 0x128a104c45108ae) (w 0x18741c24481895a 0x13bc2a749598b12 0x2576256851e92b7 0x224a4afc4ed0c31))) (q (q (w 0x19f44ad48938952 0x14c418289618696 0x130c274850492c7 0x129412784fc92cb) (w 0x22e439e44fd8942 0x25a614f827c92cf 0x147a4b5c53112b5 0x12a4244496d853e)) (q (w 0x25c629888b892df 0xeb24b9c1af03e9 0x5cc37949758e76 0x58406e49778302) (w 0x13ea4bcc293052e 0x1c8c1d6497b8976 0x14c418288b892fb 0x1364269897c92ff)))) (q (q (q (w 0xc3418785889303 0x26160df85ea9307 0x261e30688310aa5 0xd324c4c4e90941) (w 0x163c401498b90ea 0x263e0df870e931b 0x262e40183051315 0x146a4c8c7650759)) (q (w 0xcb42e049938546 0x2656151836d06ce 0x23ea4cbc4e90ab5 0x21d413648fb860a) (w 0x266e26985489333 0x7aa4cec02703b1 0xc5c2a842418482 0x2686277854c933f))) (q (q (w 0x23e24d1c1811319 0x71c32f49a5882e 0x105c4ae465f839a 0x26a6182896a934f) (w 0x128a4d5c4db0a91 0x13cc2a749ad89d2 0x257a4d7c531062a 0x257e285850507b6)) (q (w 0x267e2988457133d 0x16ae02383dd0b55 0x15321b8c3710a25 0x15424d8c3cf079a) (w 0x16aa0a4c1470292 0xc041a545ab82fe 0x5ac181834c9367 0xf241e68470936b)))))) (q (q (q (q (q (w 0xf241e78508936f 0x26ee14d827e9373 0x26f6019803101e9 0x8024dfc3050695) (w 0x16a24e0c1fb002e 0x257e285895f07ba 0x270e0ee81b703f5 0x3da4e2c17908e5)) (q (w 0x9f24e3c04702fa 0xc642d449c98536 0x33414a49cb8636 0x11c0b880f6939b) (w 0x273e3cd83ac82e3 0xb24e1c9c30945 0x5f42c449d180c6 0x6e40ef81fa93a7))) (q (q (w 0x70602281c093ab 0x214a4ebc9d50b0a 0x27663c6877b0d5e 0x1b820a5c14b0575) (w 0x10da4edc2e105be 0x5f41a946278c4e 0x277e13188ec93bb 0x16a44f0c1bb0b01)) (q (w 0x21c60e7887093c7 0xd2a4f2c1ef0945 0xa1c10049e7861a 0x27a60ee8292850f) (w 0xc0c1a681430575 0xdb412a88a08287 0x14ac315425586ce 0x27b6256872a93d7)))) (q (q (q (w 0x19a24f7c5690a35 0xc4c13189711046 0xf741ed885493e3 0xa0242ac50b0a0a) (w 0x159c4d249f3853e 0x95616f825493eb 0x245a4fbc4cd1225 0x17141d24917895e)) (q (w 0xae415d84b70226 0x12de15d80a30227 0x9fa2e2c24f03e5 0x201444849f985c2) (w 0x14dc402826c93f7 0x27fe229854c93fb 0x1412500c5bd0c89 0x280e46c883d907a))) (q (q (w 0x952502c5b51055 0x13dc2ad42558552 0x20ee41d8502940f 0xffa504c8470a75) (w 0x16022fec5fd0b9a 0x1fb2132c26504ce 0x6d2133c0d3019e 0x7c44714a0b8432)) (q (w 0xa841958293052a 0x2836287854e91c7 0x283e02280ad01ed 0xe0a508c5b30bf5) (w 0x125424981e50b62 0x284e30e86248b63 0x70c4f14a158706 0x96c185828a93c7))))) (q (q (q (q (w 0x2866151851c942f 0x286e12381b30439 0x17ac1a9801711e1 0x186c1c140178162) (w 0x934127855a91e3 0x287e3ff8536943b 0x16d43094a21869e 0x13341a7850b1447)) (q (w 0x289e0b7834c944b 0xb3c08b4a298612 0xd4a515c2c90582 0x12943ac47ef8fde) (w 0x28be0ee81e7145b 0x2072518c8dd0519 0x7440074a338ea2 0x158428e4a358392))) (q (q (w 0x9fc2a0851c946f 0x15b42a34541853e 0xaac47b4a398876 0x28ee411895a91ef) (w 0x3c251ec5610ab5 0x21cc3ab4a3f82ea 0xa3450884949483 0x1462508c1e709de)) (q (w 0x28cc3ab4a438822 0x2916206851c9467 0x291e185890511c1 0x28ce519856d0fc9) (w 0x1462524c40d0a31 0x23fa525c4110ade 0x17d407948ff8ade 0x77425245f5851a)))) (q (q (q (w 0x17d612d85f5149b 0x1d5a463c415118d 0x292e5258a4f895e 0x290a528c18106a5) (w 0x12bc5214a53949e 0x295620889029487 0xff252bc41b11f1 0x20b43064a598c0e)) (q (w 0xffa52dc409100e 0x297e06a8a5d8812 0x16d41a884690a11 0x11a634486850c2e) (w 0x15322efc3dd0bbd 0x19642844a618a5e 0x17fc2d988d094c7 0x256c532c6890d0a))) (q (q (w 0x256a533c30b0a1a 0x17fc34188ed0a1e 0x79c24a86550ca2 0x9fa533c4ef14ce) (w 0x185c1a54a698172 0x214a536c68914d7 0x60c1a94a6f8a5e 0x29ce178854894e3)) (q (w 0x29ba53aca4f0a3d 0x104453a4a6f8a5a 0x169c2cf805a94ef 0x169e0df82028b3f) (w 0x10410181b71481 0x191c23883d90732 0x102430886150baa 0x1b2c0c083530d96)))))))) (q (q (q (q (q (q (q (w 0xecc23543998eaa 0x14bc429895f0bbe 0x5bc0c184f309da 0x1a0c1a885531172) (w 0x191630886450cba 0x199c46881dd1459 0x197618585f90ca2 0x154c468c9890eb1)) (q (w 0xc2c32e868311b6 0xaac152871b0e66 0x292c3a587550732 0x24cc53b85170a2a) (w 0x15843af87531466 0x18441a5439994a6 0xa94399830b0cbb 0x28cc3aa84090d96))) (q (q (w 0x1d7c525874b14ee 0x154a4afca530ac2 0x77425184e908d2 0xc2c4af85f90cce) (w 0x2114152871b0e66 0x28cc3aa84090d96 0x29dc28a8a4b0e96 0x11a652985610ebe)) (q (w 0x19144afc81f07f9 0x1d5434d874d0e9e 0x1d7c525874b1466 0xd4a322ca530ac2) (w 0x1b2c0c0895f0c22 0x19141858733054a 0x29dc525874b0eaa 0xe1c23483810ebe)))) (q (q (q (w 0x1584499869d0732 0xe663a98a3314a6 0xa62234c5ff0c95 0x2814342464583de) (w 0x262616f89c892bf 0x28224e4c5691219 0x143c29a4a058866 0x28ce2138538945b)) (q (w 0x29063aa84090ea5 0x1a34525c9830699 0x9d413680b101d2 0x3a42c28a4a94f3) (w 0x5241a64a4b8152 0x9bc34685891306 0x29e40e181bb1496 0x185c2f989dd13ce))) (q (q (w 0x526337867b1062 0x130c3ab85151029 0xa9436581490a6e 0x1d3434d829f0e36) (w 0xa8c3a585250e9e 0x80a0a4c3990eba 0x17ac2f7859301da 0x3a43f740ed84ea)) (q (w 0x1c6c0a480ed01d6 0x1d2c15286cb053e 0x159c52040e98546 0xa9436580e90ebe) (w 0x3a42038a7481d3 0x3040e7828081d3 0x256c468854e81d7 0x10541528a7481db))))) (q (q (q (q (w 0x143c3ee826c8293 0x5d440648d18c1e 0x2906062886a901b 0x18ba525c5f304d9) (w 0x19c429c4a799062 0x23941c383968ce3 0x9d407b81b70082 0x130c5044a7b86ea)) (q (w 0xfd4213848714fb 0x16f41ba8a7b014a 0xd4c30786110fba 0x145c074869d0eae) (w 0x1d7414f871b0a2a 0xa8c3a581810732 0x3a60a486cb14ee 0x16b613a85ad04dd))) (q (q (w 0x29de27984ed10a5 0x29041fa837710d5 0x21ae21384330dce 0x24cc520c5251341) (w 0x21aa53dc5690ebe 0xe643ae846d0822 0x1314293853694ff 0x2a0e256888e9503)) (q (w 0xffa542c181108d 0x21bc3ab4a8781a6 0x9d2544c8d90986 0xfd40db8a8b814a) (w 0x9d2546c37511ca 0xfd4052848b036e 0x1b9c21e875706ea 0x19ec30b85f3104e)))) (q (q (q (w 0xa7c28a871b1512 0x15cc3a581490d96 0xe643ae85670ebe 0x29d40748755081a) (w 0x3a60748755081a 0x14ea0a4c3d90721 0x104450c49119222 0x2a3e208851c94eb)) (q (w 0x9ba074c0e914a5 0x16242c0868d0152 0x37414c4a538b52 0x9b4058868c9523) (w 0x243c13a4a9384ea 0x2a3e14f8a8e921f 0x299a54ac5690a39 0x12a428f4a978616))) (q (q (w 0xc1c0c188529533 0x28a61a583531452 0x17ba54dc4150a31 0x175e12d826d0bae) (w 0x10bc29386171451 0x244448986630852 0x259425149138a16 0x7740f3875912de)) (q (w 0x25960db80e90e66 0x189254ec09f0b01 0x14e429b83b30852 0x2a862948538953f) (w 0x2ec0814aa38852 0x159c47b4aa5832a 0x2a9e156884291ef 0xfd2554ca4f0d96)))))) (q (q (q (q (q (w 0x1b9c1ba8aab8176 0x16a2556c4270866 0x70c0dd828d153a 0x9b41378965060e) (w 0x185c2f985b50696 0x19dc0c1816f0fe2 0x14ec504866f0cf6 0x1d3c4fa8755155a)) (q (w 0x1d7420d869b0e9a 0x96c554874b0732 0x1b2c52788450e36 0x25963ab80e90e66) (w 0x184433a8aa11451 0x1f8c40a826c953b 0x132c262825b153a 0x21143aa871b155a))) (q (q (w 0x130c3ab84af13ea 0x1a6c3a6874f12ca 0x1b2c20d83990eba 0x3a43998aa90e96) (w 0x1fc430688e0902b 0x13a425181dd0cce 0x1c6c53586890a9e 0x1d7429286cb108a)) (q (w 0x2aa43a5830b0732 0x3a439988150ebe 0x96c52349658eb2 0x291c422871a948f) (w 0x1d7c07487330d96 0x2594554874b102a 0x257c4ad4815949e 0x2596287853692bf)))) (q (q (q (w 0x197254ec2650519 0xbac4094aa98baa 0x176414380f4955b 0x159c28c42878b2e) (w 0x2ac64d6854e955f 0x11b2559c823051d 0x297242fc55110be 0x24cc45c86870b9a)) (q (w 0x1ccc40a80d50eaa 0x1d74292854b01d2 0x2acc4ad4a5d8732 0x1a0c0764ab383ce) (w 0x1d742928a4f0bf2 0x293414740ed8732 0x1494559875901da 0x35452783990eba))) (q (q (w 0x3b60748733102a 0xa3a526c2650b51 0x205406a8a4f145e 0x2aba517c0e90e66) (w 0x201c3aa4ab3882e 0x28bc3f8860d1566 0x293c40a80ed0ebe 0x1ff454440ed8ea6)) (q (w 0x23843994a2f8bee 0x20c45584a8981d2 0xa3c0ee8a890c1a 0x1d4c1c380d5145e) (w 0x1ccc1cc875d0a4a 0x205434e80ed149e 0x1f4c3a9469d81d2 0x181c40a80e90e66))))) (q (q (q (q (w 0x1d540c083510c1a 0x205434e875f1566 0x3b60768381149e 0x12cc1fa83730759) (w 0x10bc3738619018e 0x1d3c21384330852 0x1d5a34ec7510e9a 0x121c3ab4a2f86ea)) (q (w 0x1d745178a090986 0x2acc3aa81810732 0xc2c3af8a4f102a 0x28be074873301da) (w 0x1f4c31a8409050d 0x14444687530702 0x2c2d48081008e 0xabc517886b0d3a))) (q (q (w 0x1d540c084110a3e 0xc2c184875f1566 0x1d3c52780ed060e 0xe643ae87510d36) (w 0x205407080e90e66 0x15cc53d400b868e 0x12bc28c83990eba 0xa342fc86830eae)) (q (w 0x1d2c40a875301aa 0x1ccc12d81e70016 0xaa428f40ed81d2 0x2a52143c00b0e96) (w 0x293c14343998552 0x1b9a076c0ed0e36 0x1044076428793f2 0x2940ba828681db)))) (q (q (q (w 0x2952143c0f301ea 0x1d2c07687590ad2 0x9944e5469d8016 0x165c1438045008e) (w 0x24cc1ff8a5d0c6a 0x1d54204869d0ebe 0xaa434d874d0e9e 0x2c3a5825b0e36)) (q (w 0x3a4399881501aa 0xa1e2b98a4484cb 0x96c38d82a904ca 0x2c3a580e90e66) (w 0x15cc52442658ea6 0x16e430384028d3b 0x3542fa80f30702 0x1d5420480e90e66))) (q (q (w 0x1d2c07687590d3a 0x3ce3a988150016 0x17fc13881f90519 0xe1420186350be6) (w 0x3cc02385890c3a 0x354132869b0e9e 0xc6449987550812 0x15a43af8a5d0636)) (q (w 0x1d2c076869d0ea6 0x3a439988150016 0x29fc234828c81e7 0x272c2c081a903be) (w 0x1d343a7804701ce 0x1ccc06a82650d36 0x1d4c40a840901d2 0x7e620485fc81cf))))))) (q (q (q (q (q (q (w 0x5fc2388a0101e9 0x77c2c089cb07ba 0x2a407381f9051a 0x24cc52e80f30162) (w 0x1d343a785690ebe 0x1ccc06a82650d36 0x1a743aa840901d2 0x1d4c40a800b0e96)) (q (w 0x78c0ef87ec81cf 0x1d640738a5481d3 0xaa444740e781da 0x1d2c073871b01e7) (w 0x10bc30c400b8016 0x12b400540e78852 0x14da005c0ed0eb2 0x141a076c5270992))) (q (q (w 0x2c3ad41f989da 0x6640c4807e84cb 0x11a6055826e84e3 0x17d608481550209) (w 0x2a8234dc17706a5 0x1b9e312869d885a 0x1d3647686690db1 0xefa3a7c1cb04f9)) (q (w 0x9340da43bf8786 0x54c2db47518492 0x1d4e3cb881c8b6f 0xeb23aec02b001d) (w 0x28b413646ef8dde 0x18a23f6c7dd0ffa 0x10cc33846298a4a 0x2ec20983f48ce3)))) (q (q (q (w 0x20760ad80dc902b 0xb8c3ad83050edd 0x1334380475b85ae 0x146e2b0851a90d7) (w 0x26ea499c94f0f65 0x158438b494f85c2 0xb5413f49f98e2a 0x28be2618506945b)) (q (w 0xb22524c4cd11b1 0x207414a4a4f897e 0x29ee40e86a694bb 0xa5a53fc0c9001d) (w 0x1c2a01ec03b007a 0x1512544c6f105ca 0xce42ad4a9585da 0x2ac6292854c9543))) (q (q (w 0x58614b81610525 0x100a1fec45307f9 0x1ff429d45918b22 0x2ad619182929567) (w 0x151255bc4cd0f75 0x114450a4ab989a6 0x20ec2a94a1588a6 0x2aee40e81da9077)) (q (w 0x28aa55ec0c510f5 0xeb20adc2c902b6 0x13345594a2b8f3e 0x2afe402853a9567) (w 0x199a560c4c30a75 0x2cc4f047f38fe6 0x28fa4f0c26f04da 0x1512561c0d50812))))) (q (q (q (q (w 0xbfc3564ac589ae 0x2b1e00a80b48d5b 0x41206fc5f501bd 0x17d60668041014a) (w 0x293602380451499 0x272564c1b303e9 0x60c2c4409d80c2 0x2b2e1a583530602)) (q (w 0xb6409f80630c6d 0xe1e01f8386959b 0xeb2567c7970759 0x1cc03c47098e12) (w 0x6b613481ac80f3 0x952134c03d1105 0xf3450a42558ad2 0x2236440888c9107))) (q (q (w 0x99a104c3cd0411 0xd407442678066 0x177e1e485de81d3 0x293250ac3cf14ed) (w 0x114c52d4a4d8062 0x21564dc885494b7 0xea627083a909cd 0xb221b7c36f1105)) (q (w 0x7744d644e1897a 0x220e16c82c289cf 0x6124d6c8cf11d9 0x6ec2c241858b96) (w 0x103450c45cb8386 0x9241a14a778ae6 0x5860b08293036a 0x1832568c42f0a75)))) (q (q (q (w 0x1d0253cc80714f2 0x2b563de8ad38616 0x8ca56bc4bd0581 0x42c1934ad98422) (w 0xc9e0e982828217 0x2b6e0bf804701e9 0x2b762a882430a99 0x2a7a56fc8df04e9)) (q (w 0x73c5564ae18d1a 0x7ae2e781ea95c7 0x19260e981cb0c91 0x266c2a484d912e9) (w 0x2b9e40b827495cb 0x25d2574c0b30d19 0x232c1374aeb8886 0xa22576c7dd0ffa))) (q (q (w 0x2abc3934aef8626 0x159c3b44af18e62 0xf042a34af38ee6 0x99c0784af58a8a) (w 0x2bc0b985ea95ef 0x1f7413a872895f3 0x1edc523876a95f7 0x236257ec7290e82)) (q (w 0x259c39f4aff8cea 0x2c064ad872a92cf 0x2ab2581c4dd0759 0x235c03f4aad838e) (w 0x19fc4bc8335035e 0x19fe10982d9001a 0x1ef2460c2d91181 0xd44306883111b6)))))) (q (q (q (q (q (w 0x29e62298a7891af 0x1d4412882310981 0xb1c0ae85c7068a 0x1841d683251176) (w 0x84c00682d900ca 0x171e12d866884a3 0x22e2581c4d51605 0x137447a4b058a4a)) (q (w 0x1fb430748f58392 0x2c1e3dd87290696 0x4fc05d8329055d 0xcec19c851d0fb6) (w 0x2c2621e840d0ace 0x2c2e0e48b03046d 0xa444a288af055d 0xfc41f6813e915f))) (q (q (w 0x12b41c38393161b 0x24c04d88af111e 0x6d404b825300fe 0x2ab400682330ea2) (w 0xb0412882c702ba 0x94e16c84110426 0xe6c1c984ad070d 0x24c04d8b0d0ea3)) (q (w 0x104404b824500fe 0xe2425183868127 0x142c5358662812f 0xbf4192809b8ed6) (w 0x1eda1c4c3d90986 0x22e434285b5118a 0x22be3d187ad0a4a 0x1f0422984ef1075)))) (q (q (q (w 0x1ef445787b30f52 0x20ec194809a9077 0x129c1c4809d05fa 0xee41d684bb012e) (w 0x2c2c460875107b2 0x8d42618253035e 0x34163815d0126 0x84c1608251161a)) (q (w 0x80a04bc2d90822 0xbf404ec76b1552 0xe2604a8388894f 0x1d0241dc43d08f1) (w 0x17643db81ff03ce 0x256c3d741ff8d12 0x1eec29281ff160a 0x14940ff895a915f))) (q (q (w 0x1ef445787a90f4a 0xbf42538323036e 0xe2422f883b0082 0x6dc0498235012e) (w 0x5741288b0b04a6 0x84c16c82c1058e 0x7fe208800d1182 0xbf40ff83290139)) (q (w 0x94412981b71616 0x10410982d90582 0x182c2514097812e 0xaba0ffc4ad14aa) (w 0xe2645d83390326 0x65c3ed8335055d 0x129e1ad83890aee 0x65c33f8afd0f79))))) (q (q (q (q (w 0x129c1ad8b0b0aee 0x24c11a81ff012e 0x94c0d782c702ba 0x84c16c82c104a2) (w 0x129e0068aad1182 0x181c57d80e507fd 0x1e8c1a5860d0c1e 0x2c1c36b846508c6)) (q (w 0x27404d87ad0ed6 0x129c45d8b090326 0x6dc17e88c106b6 0x25c5568b0b0986) (w 0x574049823503fe 0x94c0d78251001a 0xb6410982c70582 0x1edc46b876a8137))) (q (q (w 0x117c3d184770f5a 0x14641ab83890716 0x49c1fa809b0a3a 0x7fc04b81670256) (w 0x94c0d78093046a 0xbf4128815d1616 0xb6420882c1058e 0x24e5568213001a)) (q (w 0x1ee204bc4450789 0xb6410982511616 0x24e16c89430126 0x26e024857d0b35) (w 0x2ad204ec41908f1 0x205c07842358546 0x94e292881a84a3 0x11021abc56708b9)))) (q (q (q (w 0x35436943898ada 0xf4c25044418f0e 0x271c57b445f87ae 0x129e154827c88cb) (w 0x15f647087ff11b1 0x28122cdc1bf0449 0x5cc48c460b82f6 0x1f6e17e855e8cff)) (q (w 0x205e12d830b0511 0xe44440837700a1 0xf4c03b83d10822 0x253a1e9c84500ef) (w 0x98c577481b818e 0x22060f3828e9077 0x2042457c1830b19 0xf5c3ed4811818e))) (q (q (w 0x73c49247db87aa 0x230616b827e9177 0x9d2462c29d04fd 0xa7414048d7837e) (w 0x117c254878e929f 0x281654b89c78f26 0x7aa22fc4a908bd 0xd2a0f5c58109e6)) (q (w 0x6cc0f9495392a6 0x104447c878e9553 0x29a61778a68956b 0x1472577c1af12f1) (w 0x12b44b94af78556 0x2c1e2668a0295f7 0x12bc1e94b0989de 0xaac41a43d38f1e))))))))) (q (q (q (q (q (q (q (q (w 0x21844b54b0b8182 0x14bc2ef4b0d860a 0x27fc186830f0a5a 0x13bc284878711b6) (w 0x15843cf87750d4a 0x184c2da860d1062 0x15b43c5817b06a6 0x1d941d383ab0dde)) (q (w 0x2c3e4e38ab50ade 0xa4c27782fd04a5 0x1cec49582a50f3e 0x1fac48a81dd04ca) (w 0xf5c2ea87e303f6 0x1e3c22f879307aa 0x2c3c3cd8af90da6 0x1c8c1d383ab0dde))) (q (q (w 0x109c49b43d787a6 0x1e2c2b3809d0f3e 0xd4c04ec16702f6 0x1b4c1eb86110cea) (w 0x2ad41e883d515f2 0xeac3778b0f0f36 0xf5e1e98723074e 0x209c1a9809d0da5)) (q (w 0xf441ea86110cea 0x1bbc587879b156a 0x21da04ec3a70756 0x1b9a1e8c419054a) (w 0x183c13787fd0d1a 0xf443698827015e 0x1cec50184c50996 0x152c52384ef0aee)))) (q (q (q (w 0x2ad43ba86a5078e 0xeac3778b0f0f36 0x117c3c98347074e 0x1c8c1eb81c30f1e) (w 0x27604e87e307a6 0x1a7405585cb0c49 0x131426587fd15da 0x5ec1a98a090c1e)) (q (w 0x1e7c2b3878b0866 0x1a941e383d7013a 0x2c3c3cd8ab50eea 0x1c8c1d383ab0dde) (w 0x27fc3c3409d87a6 0x117c3c984ef078f 0x19bc41885250f1e 0x15cc3c58433126e))) (q (q (w 0x1e7c1d383ab0dde 0x2ad404e87650ad2 0x1e3a04ecb0f0f36 0x1054152851f095e) (w 0x29443ff8890874f 0xe9c25780768757 0x28143b240778f1e 0x159c2b983a78f3e)) (q (w 0xf5603b873b156a 0x15dc3ed88511269 0xf4c3918ab5068e 0x14cc1ea80770e76) (w 0x1e2c41883c687af 0x1e7c277852507aa 0x2ad41eb87650ad2 0x10420d8106878f))))) (q (q (q (q (w 0x27415681950402 0x1dc39d80cd0882 0x177c284409d8eca 0x11fc34189a108a2) (w 0x2741468a110bf2 0x1dd435283190636 0x79c1ea878b04b6 0x15a43cf84ef0a4a)) (q (w 0xf4c39180770e76 0x17441eb8765156a 0x24d204ec3c70cb2 0x149404e81079476) (w 0xf5c3b285690f3e 0x1cec1e98723156a 0xe9a04ec9c700ee 0x2743cd856f0ac2))) (q (q (w 0x1de55a80770e76 0x9d204ec0b91189 0x47408b43a795d2 0x14e02985aa878f) (w 0x14da1e9c2a71215 0x10410043d5899a 0x132c21a853a87af 0x110629583d4886b)) (q (w 0x1e5a22fc20b0579 0xb44161407780ee 0x1b4e29685de8d4b 0xe0a377c3dd1389) (w 0xbbc04e47238c3a 0x1cee16d8548813b 0x10643b2c56d0a39 0x17f622985fc8eeb)))) (q (q (q (w 0xebe23683af08e1 0x1e1e37c84470f89 0x22aa3c5c2950e89 0x26641a9478f8822) (w 0x1e5e2bb88628f27 0x1e6e3f184c315fd 0x9b23cfc09100a1 0x110c56745ed8bda)) (q (w 0x231600f83f48fb7 0xfd21d6c0770759 0x1fa495c0c506fa 0x1dc192407f80ee) (w 0x63e03b818e864b 0x2282134c07704d1 0x1dc46a48a180ee 0xcae03b832a91ab))) (q (q (w 0x17021b1c07706c5 0x1dc47145c180ee 0x95603b825491c7 0x9c24cac0771329) (w 0x1dc2db427180ee 0x24e03b80928b6f 0x22fa4ccc0771605 0xdec1d6407780ee)) (q (w 0x27164cc8488917f 0x150c4e3c4430759 0x15641a0845c940b 0x1da4151873e9423) (w 0x2ad622189909477 0x7ca574c4d91321 0x207416141f3835e 0x15842b387b295ff)))))) (q (q (q (q (q (w 0x2c0c47e87c89607 0x15cc2b487b491fb 0x28740fa4af395e6 0x12ac3a9886e943b) (w 0xddc06283f49607 0x2c461bb83f4961f 0x2c4e26e84d5159d 0x2b3a58ac1ef12f1)) (q (w 0x11144954b1795ea 0x24f4567887b1257 0xddc0074b198126 0x2c6e2b288a686ef) (w 0x2c7622184d90a85 0xeb258fc4df0759 0x110c5154b2189a6 0x2c9645f848a9647))) (q (q (w 0x134c593c4d90759 0x1522595c86f1653 0xce414c4b2d80ee 0x2cc6269848c965f) (w 0xeb426f84490a91 0x47c15d4b339276 0x2cd603a83e4823f 0x42259bc83d0a6d)) (q (w 0x13c03f4b398326 0x2ce60278b389677 0x692025c04b0211 0x2c4c246407580ea) (w 0x123259ec713034b 0x111c5554b3f89b6 0x2d0616d85449557 0xd2a5a1c0a10169)))) (q (q (q (w 0x2dc4e84b45860e 0xdfc0e8848c93a3 0x21ec0f78292968f 0x133c02c82289693) (w 0x133e26a848c80b3 0x29ca5a5c4c30a15 0x11144be4a73888e 0x2d3e14f8922969b)) (q (w 0x9a20a5c14b096d 0xa6207fc0ff0326 0x26fa25bc1f1066a 0x6fc5a8c7eb10ea) (w 0x2d56536897e96a7 0x15e44254b57860a 0x2d6629286709097 0x2d6e419867d12fd))) (q (q (w 0x9b43f186751491 0x60c2c4868d16bb 0x279c1a58353061e 0x3b45704b5f837e) (w 0x1ff4519813e95c3 0x2c141a6868102ce 0x74c43d4a338a4a 0x2d8e3dc8b618396)) (q (w 0x25fa5b2c0bd10f5 0xb5c132886190c2 0x15e443c475b8eb6 0x15e62bc854690f3) (w 0x25621d3c3a704d9 0xb6c4d549598796 0xe9e2e583a692ff 0x5de0b481770b11))))) (q (q (q (q (w 0xffa07dc0fb01fd 0x745a140ff829e 0x2d604f80b4803b 0x1494229817b0ce1) (w 0xb0412381f48ce3 0x6cc1604b678532 0xe459d41b38532 0x111c16e85789677)) (q (w 0x111c178857896d3 0x2db60bd835296d7 0x6120d9c1b316cd 0x91c5644087810e) (w 0x2d9e16082931593 0x20c43ee88cf1015 0x2dbe1a5860d0c1e 0xd0a5b8c0bd0501))) (q (q (w 0x290203ac15700ea 0xc4563434388a6 0x80c13a825f04c2 0x18a25b9c1bf1016) (w 0x143c4d04b758ffa 0x1d4c41781b704da 0x1cb43dc837507ea 0x20c43ee87a708a6)) (q (w 0x5ec1a9860d0c1e 0x104c5bbcb690df2 0xdd43dc4b79853a 0x24dc21383f516f7) (w 0x114c52086810ffa 0x2df600c88ac9483 0x2dfe33788311341 0x1e9c5bc8a410f89)))) (q (q (q (w 0x4bc2bc4b798826 0xb6c4a182c7066e 0x2944c287130426 0x211c314412f8e5a) (w 0x21ec0bd812f0f8a 0x2de405d80bf0df2 0x2d5c3d34337853a 0x1dbc19b8b7984ca)) (q (w 0x40c0488268866f 0x23045bb4269820a 0x1e9a19bc413066e 0x133429d4a419482) (w 0xcdc52087c496ef 0x2bb442043378826 0x5ec09787c50866 0x2fc39686f910f6))) (q (q (w 0xcdc05280c10176 0x10cc576412f96f2 0x4be097876e866f 0x21064f3817706a5) (w 0xe9e1d3826108d1 0x4bc3d844699082 0x1df43c88468825f 0x21062f986170d66)) (q (w 0x3a4f3c67b0c51 0x12ac5954a418396 0x2de61bf8a409657 0x21063e0884113cd) (w 0xd2c4f3c87504e9 0x2b841364b81837e 0x2d7c30787dd0ffa 0x9d2570c1bf0a4a))))))) (q (q (q (q (q (q (w 0x42f985e716fa 0x2df433d8a4896fb 0xd4c0c185a90bb6 0x17545b94b7d837e) (w 0x2df430786110fba 0x2dbc187830d15c2 0x2b8635b877f0f2a 0xbf4582867d1465)) (q (w 0xb6443d80631632 0x114c57087130126 0xadc5b487c50f4e 0x2ec08e841301c2) (w 0x6ec0e18b429467 0x181413688030576 0x1e9c4b886890be6 0x994298830504ba))) (q (q (w 0x1dfc070811d1466 0x22b24b8c72d0d6e 0xc344c1825f00ae 0x17840df8b6f1016) (w 0x1ee202bc5dd0fba 0x17cc2344a339606 0x2b8633d84698c2e 0x28cc3e24b038c52)) (q (w 0x1cb44b886f91606 0x1efc35b877f0f2a 0x2acc307412f825e 0x3045b1828092e3) (w 0x1dbc097829d1567 0x2d0e0e98660825f 0x260a097c12f0f61 0x236c1d3850907ba)))) (q (q (q (w 0x184c41887dd0b6a 0x5ec1a9860d0c1e 0x2d9c19a807e96d3 0x2ec16e88c91672) (w 0x2da437a4335807a 0x13bc3c686af0ef6 0x233c13648c98f6e 0x183430788310fba)) (q (w 0xcd44644b69869a 0xa9442184af0f46 0x2d544b187a4866b 0xcd619a800b060a) (w 0x1ca2464c8330dc5 0x210c19a8b55895e 0x12b44214335854a 0x104c19a812f054a))) (q (q (w 0x2c0c37a4335825e 0x1eec3c686af0ef6 0x1fec19a857696e7 0x12bc3b54335825e) (w 0x104c09782a50a3e 0xe340844335866a 0x6bc14980751707 0xa041fa802b001e)) (q (w 0x25b406085411182 0xcd404e82a5007a 0x14742bb812f0826 0x1d609782a50826) (w 0x104c28f84af0f59 0x1d4097809d854a 0xd4c042818480eb 0xcd605f887a825f))))) (q (q (q (q (w 0x26822a0c82d0c81 0x193441884950a1a 0xde40e889d0970b 0x27464d989e286f3) (w 0x1d7c04988d70e2d 0x1d43e349e39006 0x210c25787bc970f 0x2e1c03a8b89854a)) (q (w 0x39e07385a880eb 0x2e1e18583050e65 0x26b63f888311359 0x1712044c0890309) (w 0x171625284a1035e 0xa3a425c2ef1095 0x24da019c033006a 0x5bc45748019002))) (q (q (w 0x230615588c0915f 0x18fa1bcc04d06f1 0x19a5c5c1cb03a6 0x10c045406780e6) (w 0x2e41558a2c8087 0x13bc532855280e7 0x12b442240b98616 0xae40518006945b)) (q (w 0xdc401988cd0576 0x6ec0e187f10c02 0x2d444aa84ed0c1a 0xc2c12d8953137e) (w 0x1a2431740a38a62 0x248a4aac30b14d6 0x2d463978a658556 0x261e277898706a1)))) (q (q (q (w 0x2e125c6c15d022d 0x134c4b74b8589de 0x2e3e25485c509fa 0x254c37c8b6b0e25) (w 0x1d43a2825b0616 0x28ce51987be96d7 0x2dac0bd87f303ce 0x2dae03a87450616)) (q (w 0x1f143d3845312a9 0x1d45b58b918e8a 0x5ec219880096d7 0x2e4e03a87449003) (w 0xa2406c81e30bbd 0x11bc259852f0516 0x109c3ed88b9119e 0x1fc432385791062))) (q (q (w 0xc2c1a5860d0c2a 0x1d6c22986b70efe 0x1cb442586f902f6 0x2e445c98b6b0f4e) (w 0x224c3a0484b80ea 0x2dbc5b48701036e 0x2dae257886e9127 0x1b94555809306ed)) (q (w 0x114c34c898702f6 0x1834418896686ef 0xddc4b1800a930f 0x29ce03b8a7286ef) (w 0x1cf4229817b1125 0x224c53986e49127 0x2dbc38083770e86 0x138a1bbc73d08a6)))))) (q (q (q (q (q (w 0x15245728ad7077a 0x2aac2238a7305ba 0x189426181f89127 0x109c21584310a92) (w 0xf74380846f05b6 0x1a5c1d3898300ae 0x2e1c18287390e6e 0x16d432387dd02f6)) (q (w 0xd4c30786130c2a 0x2e1c44986e502f6 0x1cf4229837705fa 0x15e425841300ea) (w 0x7e6384899b0e1d 0x15241de8a7312a6 0xc2c555844705ba 0x23944c7437784b6))) (q (q (w 0x26b45b48711036e 0x1c2c0bd860d08a6 0xc2c4a986e10696 0x2e34163470984b6) (w 0x2c7c2a448938582 0xb6c4498217138e 0x153a1bbc3770e12 0xc2c53586890146)) (q (w 0x15c1bb800b0a62 0x230202bc84b0826 0x93424040a38182 0x12f4163815d068a) (w 0x2e4271872b15ae 0x15244c08899077a 0x2aac22382dd14e6 0x10a05cc0a30e32)))) (q (q (q (w 0x2854312858500aa 0x3642ef846f0862 0x14bc27981df01ae 0x154c144828b0a5a) (w 0x20c432388cf1172 0x184c30a817b0fe2 0x2e446486e30c1a 0x1c7c39084530616)) (q (w 0x28c39287190d26 0xaac53486e48087 0x15639e871916b6 0x23b43f8860d137d) (w 0x28b43d240a384c6 0x1540518b570e4a 0x15c021800b170e 0x10e425841300ea))) (q (q (w 0x1d1c39e8a6d1609 0x1e04292837080ab 0x1fa40e180b480af 0x15c05ac25b04da) (w 0xcc50b881703be 0x183430787f10fba 0x38402a825b0696 0x15608e804300ea)) (q (w 0x1a5c3808b7d16bd 0xeb205cc7390e6e 0x3c160892b042e 0x1a6406cc09305b2) (w 0x183c3fe83d482bb 0x14940ae87010172 0xc3c1868b870e8e 0x15417e830b060a))))) (q (q (q (q (w 0x156021841300ea 0x1ce43a38b030dc9 0x210205cc6970e6e 0x2dcc02b80b50f2e) (w 0x285c40b81df126a 0x183c3f887dd0066 0x104c070834b0c1a 0x15405c825b1096)) (q (w 0x2e418580750086 0xce021807500aa 0x1cc5c38a6d12cd 0x1563a387190a4a) (w 0x10c019807511c2 0x299439240579096 0x15c3068831160a 0x1d402a830b16a2))) (q (q (w 0xcc021884b0826 0x14944c3834c80ab 0x25c41a9405782f6 0x2e1c13f82d30e02) (w 0xaac0bd843300ae 0x1d1c38c86e50182 0x2c1440086f080af 0x2384306883116a2)) (q (w 0xcc02a80570616 0x10c425841300ea 0x10e32487408067 0x1dba02ac2131125) (w 0x13a424040578066 0x14f41fa40b583ba 0x134c57440b990de 0xd16254848702bb)))) (q (q (q (w 0x23e41ba84af0171 0x2d2a1bbc76b0173 0x1964257886f0292 0xe1c0f3876b170a) (w 0xd143b541498eda 0x104c1bb83f10292 0x114c02b80750e6a 0x23e20a4c0330ece)) (q (w 0xdde3b583458aee 0xdda1eac8050fd1 0xcc0a480570826 0x1a84585876a8067) (w 0x2a6453387ae80af 0xcc3d841498616 0x96c185895286ef 0x136c254886e8863))) (q (q (w 0x1da4218870d0f5a 0x1cfc52387af0e7e 0xddc019876900ea 0xe9c3f1865c8863) (w 0x107431286270c93 0x24dc2a784b50766 0x29ac33d868911b2 0x10c43d9852512aa)) (q (w 0xc2c35587790f12 0xcc3b480750e7e 0xaac0a487ac8863 0x1d439f841306ee) (w 0xcc21887270ed2 0x1a340de826c8067 0xf3c1e6855280eb 0xdde56b89748293)))))))) (q (q (q (q (q (q (q (w 0x1f1a218c491070d 0xdd4555465d8066 0x29405c4699882a 0x1a6437e817b0bd6) (w 0x2e620a81bf0f7a 0x1c5c3de84db16d5 0x1ed432e87730172 0x206447240b98066)) (q (w 0x197458587bc8d33 0xcc36080b90e62 0x10541a287bc8173 0x2e601980b90f8e) (w 0x152232ec17b109d 0x279c1a446c189be 0x1534231808a8693 0x10bc07684b500be))) (q (q (w 0x20c43fe8937153e 0x183430786130c56 0x260c05889dd008e 0x60454982750b46) (w 0x13642a4408b8a4a 0x1c2614f827e8b47 0x25a401e80290fb1 0x168a3cbc709053e)) (q (w 0x1e5c16044498892 0x8922d1c00b05ae 0x20844674797840a 0x200616988388fb3) (w 0x153a40bc26304c9 0x1fc4418883b09ce 0x20860be85a889cf 0x1d460ec802b0ea1)))) (q (q (q (w 0x20e60e681c710f5 0x21da41dc4191531 0x11c1ef4841882e 0x966108825887bf) (w 0x7ec10181e507bd 0x212e2658a0887bf 0x230639480730de9 0x232625489c312dd)) (q (w 0x236427484c30dae 0x20c43fe85d50a9e 0xd2c306860f0c22 0x255439c48cf8a4a) (w 0x7340e386389257 0x1c3c37a82eb12d2 0x259e0ef858492a7 0x24924c3c16b13a5))) (q (q (w 0xa9428e49ad839a 0x24ae1e6892a9387 0x274e3648a970db1 0x1d9250ac9630f6d) (w 0x15f43a14765853e 0x5ac4104a478f82 0xe2617783889043 0x25f626e84d512f9)) (q (w 0x21a532ca970e79 0x239c52440878062 0x29a6261850494cf 0x80208bc117149d) (w 0x9ba01ac031006a 0x26042a44a4f84c2 0x91e1238aa89303 0x2cca01bc03712b1))))) (q (q (q (q (w 0x24c566495985ba 0x2261e4808894db 0x2cfa3a8c7510961 0xf241ef4aa98392) (w 0x2b36287828a87bf 0x2b96424883b0aed 0x168e17e83050b45 0x1fc44188a0d0cd1)) (q (w 0x1cb44c28712941b 0x2f40e982809607 0x144408f85389667 0x1ff42d981dd092a) (w 0x1a0434281610c0a 0x25ac58686530d12 0x27cc36580c9060a 0x2c2436281cf1002))) (q (q (w 0x152c1a386d709de 0x2c24362411f8a4a 0x47c361890905d6 0xb4c384411f8db6) (w 0x9920b0c7b90e1e 0x304584816112c6 0xf40608835023e 0x10445a7411f823e)) (q (w 0x14cc2a58347134e 0x44e1d9811282c3 0x47c36d81610db1 0x20d61d484c082c3) (w 0x47c3dc89a70f6d 0x25ae01e8b0a823f 0x25ac0608b610501 0xd1c0198161023e)))) (q (q (q (w 0x1b5a08fc1610a96 0x1b6c208896d095e 0x1dd458587ba82c3 0xf42a583470172) (w 0x584559811f02c2 0x58624889d2823f 0x1b6c0b08a830db1 0x10c1404161823e)) (q (w 0x1d02021c0c10616 0x2a0e08f896b952e 0x2a5c4af80eb10d5 0x47c0218a830a4a) (w 0x269c3a1404382c2 0x1fdc38740eb8616 0x30407586b114ce 0x2b945c5828081d7))) (q (q (w 0x152c1a3804301d6 0x5840608533023e 0x152c1a385331246 0x1f02021c161082a) (w 0x1dd43a38a97134e 0x152c1a380430066 0x5845598161023e 0xc2c46789d28087)) (q (w 0x3ae14f82ab0d92 0x47e25d81af0901 0x1a620b0c2ab0dad 0x274c5c787f7807e) (w 0x3ac36e829f0a96 0x1ee2075c1610556 0x1ae454b87bf0d32 0x93c0fb41618e8a)))))) (q (q (q (q (q (w 0x86610c8a0b0982 0x3ac36d829d02c1 0x55406e40438086 0x586062865281d7) (w 0x10f429c8ae10d85 0x1b44367868b084e 0x130c5b5486b8a4a 0x248e2778a03119f)) (q (w 0x2a324afc6d70db2 0x1b5c4af8b6b0f36 0x15dc481479b90d6 0xd1c299879b12be) (w 0x1e6e20886c70a96 0x1b5c435cb290a85 0x14124afc56d0876 0x11241d649d3919e))) (q (q (w 0x2a0e16e84499336 0x185c1a9817b0d86 0x258c36589d30cc6 0x2ca44644ab389de) (w 0x18442ea89d309d2 0xd4c4e9c6130b6a 0x26fc54186ca95cb 0x2b940bd86c313a6)) (q (w 0x257c36a8ab30db2 0x134c5b5495f8dae 0x257c22183ad13a7 0x10c3cd86dd0dae) (w 0x257e20c80b88f37 0x18b2541c875074d 0xa541498ac901b2 0x14e457086e49567)))) (q (q (q (w 0x24ac2928427087a 0x12a34bc6970e6e 0x63c03f804b817e 0xbf4559870e831f) (w 0x13bc4b08265160e 0x124457e82a5142a 0x14941a3854b12be 0x63c31c4ab38d62)) (q (w 0xa4c06d81ef03e2 0x63e35882fd052a 0x2b8631283a70c4d 0x236449b84590996) (w 0x20c43ee87fd0c5e 0xd2c276860d0c1e 0xa943d1818f04a6 0x152c1a380b908c2))) (q (q (w 0x63e3c6877b0d5e 0x24dc22c87dd15c1 0x1e8c30784b50996 0x23842be82530cf6) (w 0x1d0456a895514d6 0xd1c05c8461031e 0x1e343bd86af0a96 0xd1c4af8ab30f6e)) (q (w 0x10c3cd87290a96 0x94e4188adc831f 0x1eec2b687fb12d5 0x152c1a380b9031e) (w 0x29543db4ab38f36 0x63c3dd856d1566 0x1e6c2a583470172 0x2a5c1e88718831f))))) (q (q (q (q (w 0x2ace2a583470172 0x13a42be84c31191 0x184441885d50a9e 0x149418588e10c1a) (w 0x15b438c872f0afb 0x1cac41d8863054a 0x152c4af80b91566 0xf4405c483b868e)) (q (w 0x63a1e8c54b068e 0x2a5c3a348c99246 0x63c46483d11247 0x17cc54548c98f36) (w 0x136426989749567 0x26923f2ca970fca 0x1fec3f249758ada 0xd1c05c88c90ada))) (q (q (w 0x1f963cd818f0a96 0x15f63d2857d0e79 0x18ec29c83a7086d 0x18942c3867b0fba) (w 0x132c53584590c1e 0xc2c4aa88e1098a 0x1acc3be8743148e 0x24da2c3c92b0a4a)) (q (w 0x109c34b88e10ffe 0x23644028a8c8c77 0x2dac2be84c30b0e 0x23822bec4610c76) (w 0x161e1fa80a513ce 0x840ea81af0945 0x273c1cd84d50976 0x6dc2c3843908ea)))) (q (q (q (w 0x1d1c43188e5090e 0x12bc1ba857d0f82 0x20ec2a580b912be 0x233c46c457d868e) (w 0x2e44ba857c8b0f 0x1f941e883470a96 0x63e0c780430f36 0x18921e8c60f11c1)) (q (w 0x153c1d984b50c92 0x1a2446c85390d3a 0x12d629284690cf6 0xa622bec0bf07e9) (w 0x18b60d781b10c5a 0x99405f848d10f6 0xdd417e830507ea 0x130c21387b9096a))) (q (q (w 0x11a433d88d90a72 0x1e5435b877f023a 0x152c1a380b9081e 0x1f14292872d0db6) (w 0x246a234c043031e 0x11a437c80bb16f6 0x152c1a386db0172 0x1f741e84469831e)) (q (w 0x1cb42348745122a 0x15f21e8c043031e 0x2fc588446986fe 0x15f60c787b8896b) (w 0x123417e862d05e5 0x2943a98b810a92 0x2aac55483f50e26 0x12d443d857d06ea))))))) (q (q (q (q (q (q (w 0x2e41e8843b081e 0x10c396854b068e 0x80a1e8c18f0db6 0x175450b82750bea) (w 0x183c30887f10fba 0x103c185834b0c1a 0x1cb42a586db0172 0x63c02182b10e8a)) (q (w 0x21ea158c3d1068e 0xdd459e43d188d2 0x1cb43dc81bf0afb 0xac40db818f0086) (w 0xac606a8a5a8087 0x1c6439385f58616 0x2bc1a4462d8e4a 0x314330434982e6))) (q (q (w 0x19261b885e88c77 0xbf418280d904c9 0x1e6e062813e8d2f 0x2a4c2e580a90b59) (w 0x17cc4ee89830b5b 0x2a408947e58c2e 0x2364448814d0846 0x1ff415d862f1006)) (q (w 0x183c30088310fba 0x97418285250c1a 0x5cc057898a8227 0x22e43a808a9077) (w 0x44a464c6891341 0x974292860d06e2 0x1f742d641139076 0x24ae47d86f89077)))) (q (q (q (w 0x1e9a4aac6690f4d 0x2d84409495f94f2 0x13241d2498385aa 0x134621484c989a2) (w 0xa624c5c0c910f5 0xb0440e8ad71436 0x111c16e889b0a92 0x2bc4c2489b92b2)) (q (w 0x31c177828292b3 0x21860c08860939f 0x1e84379867f0e7d 0x201c33e89a893cf) (w 0x297a33ec7a10f4a 0x17f62fe86690fb2 0x2c0a3ecc7530a91 0x291e37c8a17815e))) (q (q (w 0x1eea430c30510c1 0x296e30787fd1492 0x256c3db4a5f86a6 0x256e2a5852515aa) (w 0x10c0b98a5f0e1d 0x297e16a86f505a6 0x9941828a5b0695 0x19fc3d14a5b94be)) (q (w 0x1edc256896d0e82 0x23ec30688311352 0xbac37a4a8d8086 0x1eda546ca8d0e1e) (w 0x26a630688311352 0x297c13284171519 0x12bc4394a5b94b6 0x297c13b884094bf))))) (q (q (q (q (w 0x2584395484194b6 0x6bc16482fd03fe 0x4b434a88730362 0x12bc48d8b6b018a) (w 0x6dc1ef41ff86ea 0x142426184cb091e 0x18442ea84ef0a0a 0x121a1efc6130b6a)) (q (w 0x296e1ba88e5045e 0x1cac580830f07bd 0x209c306883114b6 0x10c1a386e305f6) (w 0xdd439785250d26 0xbd41178872861f 0xd1c18781ff16d6 0x12bc397852508c2))) (q (q (w 0x1e920ffc8410e52 0x258c3a186f70cfe 0x1d941c482d704ca 0x15b452a84170086) (w 0x25d4394430f83fe 0xd2a0ffc1ff061e 0x1892187c6170fca 0x209c34e860f1076)) (q (w 0xb6437a43899502 0x2924265870f0712 0x1e34187867b11b2 0x44a1efc77b0d5e) (w 0xf7c13289bf0f1a 0x7fc089c7bb0086 0x19ec559891a87bf 0x88452481bf05f6)))) (q (q (q (w 0x1c123b2c26b068e 0x1a8e35186eb01b2 0xbc34880d90d1d 0xbf413286a30fca) (w 0x1d941a589bf104e 0x21ca017c6170086 0x26c401746a3836e 0x161c337867b1062)) (q (w 0xdd40ff84170a4a 0x6c4439402f87be 0x31409682c9001e 0x1d961ba84af1236) (w 0x13bc2da8a69091d 0x2be43e08613036e 0xbec37d8a5b104e 0xdd41358043068e))) (q (q (w 0x2e0417e8764891f 0x29435e82d90e2a 0xbd235ec3751236 0x2dac43986bd045e) (w 0x9ac1a3802f091e 0xbe1ef84af03fe 0xb744c78af90de9 0x285413243df85b6)) (q (w 0x240c02181ff07be 0x25d420b802f0ada 0x248c3e0402f805e 0x1834418895b03ff) (w 0x1ca44328ad3069a 0x152c1a3857712ee 0x123c16a8728891f 0x26a452887ae891f)))))) (q (q (q (q (q (w 0x1044247826512c6 0xd1c2bb804314aa 0x290c089854b005e 0x152c01783470aee) (w 0x2b5453c87a28227 0x17d43d4448f8a96 0xb6437646bd8e8e 0x21843d747658e0e)) (q (w 0x99425689630cfa 0x10c16b896d0b46 0x168e2088113005e 0x1ca233ec02f0f59) (w 0x256437845a38b46 0x21843d1483b8e16 0x10c1ef884184ca 0xf7e2d1867d0226))) (q (q (w 0x28c3d284ad09cd 0x2184403873d0c1a 0x9945c3853113ce 0xbc02182d705de) (w 0x256437240a38226 0xb7441d85f50e02 0x10c420818105b6 0xf7c051862d0cfa)) (q (w 0xbe089802f0086 0x1464051c53f16d5 0x44c208802f095e 0x93406e8920805f) (w 0x44e14f897900f6 0xa7c4d3897912e6 0x25ac3db43df92d2 0x2174064805089cf)))) (q (q (q (w 0xe5c1c88039012a 0x139c29fc4af06ea 0xbc1ef8411070e 0xa3a273c04301c2) (w 0x3543f88a0d016a 0x23843d180b58c1a 0xf7c02187410616 0x139c02180e1005e)) (q (w 0x23943fb85c48b47 0xf7c27384ad0b46 0xf7e017804301c2 0x123e021848f0f59) (w 0x10c24786bd0f65 0xbc07083870a7e 0x10441ef8b4f0086 0x2952247c3470a96))) (q (q (w 0xf7c24784e78aee 0x189a1efc54b068e 0x24dc26584590712 0x1a24501854d1502) (w 0x1edc18784ef0cf6 0x14943bd878d0d5e 0xf7c39487a308b3 0x2312247c04308c2)) (q (w 0xe4404a805108ea 0xdd44d2853f872e 0x3841c3848f095e 0x18ba2d1c4170086) (w 0x189c37a841d0d2e 0x2924265870f0712 0x1a2446c8a81126e 0x1abc358830f0cf6))))) (q (q (q (q (w 0x1184021877b0f1a 0x18b620b83df0e52 0x6c411584b70439 0x2b5c16182c1103a) (w 0xbf418282650457 0x12de472804301c2 0x12841fa80290c45 0x14ec274842713ca)) (q (w 0x183c41887fd0a9e 0x130c47285250c1a 0xd2c2568375090e 0x18b41ba8487096e) (w 0x105c01785a3095a 0x246c3ee8a8a8b47 0x2be41a586fb0c1e 0x239424381b7096e))) (q (q (w 0xdd44d2853f070e 0x105c01787bb095e 0x10c07083df0e5e 0x14fc48b44b78b46) (w 0x123c20b84af06ea 0xabc4d3838703fe 0xf7c0708347096e 0xc3c46441ff8086)) (q (w 0x116435787b708a6 0x1e8c292878d0ef6 0x139c1ef80430e52 0xc3e0ff854b068e) (w 0x254028802110e5 0x1461ba83970722 0xc3c1a2c4110689 0xc3e1a3854b03fe)))) (q (q (q (w 0xd1c2a583450f75 0x18fa0ffc1ff061e 0xe5e388830f8126 0xf7e0ff802f1471) (w 0x25b44bc811315f5 0x1cfa089c29f12d2 0x299222cc7af152e 0x17d43a1448f91b6)) (q (w 0x20c43d6848f0f4a 0x2b54247c34d0c1a 0x14225bc9770a96 0x2e1a028c411095e) (w 0x123c17e830b06ee 0xdcc2a484590302 0x12dc22380c707ea 0x104408983df03fe))) (q (q (w 0x3841c38051005e 0x226424043778086 0x12fc24044598a92 0xb04123845915d6) (w 0x152c17e830b170e 0xeb222cc1ff005e 0xdcc2a48661023e 0x273c09f83f5004e)) (q (w 0x59c4bb8447018e 0x1e8439f80b506a2 0xf7c1bb845903fe 0x38401784110226) (w 0xb58086 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,2150098839976533167854894152990724),(5,16711630906),(11,3246919720087865991173),(14,163419269004006344253384073222),(23,136901882273857),(25,1144037463540572287),(26,2424839),(27,459406197741830160),(30,12349530247),(33,8523358232),(36,1188963496839159812),(37,7969822190145161535621),(40,136904567210136),(41,1932121762221465617),(42,846779545894019228),(43,1121501872479477824),(44,1351122222429011997),(51,918828892655034500),(55,14942214005766452543494),(57,1121499123700441241),(58,983017480915911197967628943364),(59,16980484269),(60,103366643687583),(62,4612172439626294001684),(63,95668115996806),(67,237708063293524588113074257929),(68,237708969987889299084955287558),(69,29322792866428648423140415128512064095049897680902),(73,102815948365981),(75,8707800064226497896588),(77,163418361940661709762717597700),(78,1121519464799740000),(81,1157564209167114429),(90,1121495821541179457),(92,139653010686105),(108,7969849226587675009158),(110,10604445847),(111,65288783480748355504734344),(115,20771337609745775615846075549136060422),(116,193138595433860469253046665220),(117,10805772439),(118,208915598762029),(121,136904768495797),(125,977381735259152537),(127,12617996333166656741407),(131,4686022490505775341621),(133,15237708729900702588978),(137,9187451429593244147864),(139,8818602117611753029788),(151,53171067135856878346836620120562966534),(161,96725650673923516201844767),(164,210015244378174),(165,3501383072076922303766703468608220092350824471),(173,869299194237894807),(174,1139541013222129728),(176,729669461498568728),(184,10330573013989153996817),(187,119686534126683053747314694),(194,1947304454500553425822304321011718),(199,136897721016344),(207,169328750534701),(210,1117018614824018084),(214,124825391170226766032961571),(217,8486358061202238005398),(224,162730741014533),(235,125356406571173),(237,869298094726373530),(245,21103746033111262100430231726651916292),(249,100067236438181),(250,126455515504802),(251,126456052433063),(252,9335043405377858535468),(255,138555176247361),(260,2576128492272046993798200480104454),(268,71335294362908495644491939),(277,586853401097962522693218902168),(278,71636086715060426458071173),(282,1121502422638190758),(284,71334187369106840803901597),(288,10847185470978571690018),(291,12215214247),(296,11400484171913575448596),(297,1860056473280430127),(298,77078208348275562740187270),(299,97318457409695),(300,7084391994753176395920),(306,1523770),(307,1764762774112797123438590556241924),(308,7969822202789545296020),(312,869290396399935622),(323,136904298733752),(344,38386973832963681820270617),(351,584365431650461100515561529484),(391,8486344542155005001830),(392,170428262178863),(398,1582186424452580546205703156662278),(400,2555776747748960717202868393869318),(402,869299743993495686),(403,1031427680908771461),(405,869299743725060230),(410,136350314733717),(411,15385147560757058314260),(417,14093884498193163231319),(418,9372081033455117009088),(420,2398355981898612973593),(427,1157565308678693022),(433,58337570702943275355152518),(439,4685950429615417294919),(440,227057338966066),(443,1121522763200192577),(444,1031419432960991365),(449,21878194247),(450,21878325319),(451,1884359),(452,63140865294125578576088810452754309126),(459,8486344533357234012204),(460,1148554808674230453),(466,15053020595190753755202),(467,14648101939498054819846),(468,138554371768492),(469,4612122918173140279321),(470,1917132),(471,12986944728738331992096),(477,140754468577477),(479,125907840041101),(483,10604470301),(488,9150616505835381342361),(489,106115490029721),(490,209460656513044),(491,19865346086),(495,136904298192961),(498,123159329734800),(510,12618144956902229598278),(530,15237560095721850101786),(536,1630311),(538,208915598516253),(544,208915598368813),(548,1139536614571606173),(551,12618009845614873600070),(556,9187518980285360775231),(558,15034212510),(559,52178243294709244506054344116218904602),(562,3122224121644380055691916541647085032643395588),(564,1031445275443667077),(576,136905171460262),(591,77077544396103195135762582),(595,1121502422705283236),(602,120960775823493),(612,123315045777652445849600045),(615,1058471819668201636),(616,1010196855010560369844457848877),(624,1067482317055287450),(637,131407344877742),(638,1144042963783704774),(639,139654017630382),(649,227057339220018),(653,1148557009912398008),(657,1139547610493231257),(672,1589822351414583318),(700,76776124715046117282676924),(702,136354811117612),(703,732889520465330721990134472710),(704,14499438098204019703812),(705,1825580282690812405835944039596036),(706,14647012050793696116740),(707,1711504762967416957),(708,14610172612439680614406),(709,15089733908562725355524),(710,15089787958356128956422),(711,20737171488),(712,13023824702788266934294),(713,3481897),(714,3514653),(715,3547417),(716,9371810715761507786807),(717,1351139265396187178),(719,1582216129874555527191914881269764),(720,3219725),(722,3350797),(723,162731278049288),(724,14462598659850004201478),(725,1932097568133750796),(726,14648101939498054787078),(727,15827855906080555753498),(728,7261375016049396599701193009266694),(729,3481959),(730,3481969),(731,797232802361991302),(734,3449113),(735,3514649),(736,869292046472691846),(737,1058441031329284259),(738,1044962120432009381),(739,11437373172956055117849),(740,3547421),(741,14647012061240331747334),(742,3514711),(746,3449129),(747,56628540252196),(748,3547433),(749,3219755),(751,262472608100405034160608231430),(752,3416365),(753,2531629),(754,3481901),(755,3547437),(757,292763115253399572),(758,4686035995256739479588),(761,3547445),(764,3449143),(766,2576106208444387287362645962989590),(767,3547447),(768,3383611),(769,3416379),(770,3547451),(771,3383639),(773,563009333559304221),(779,3547457),(780,14499618272979467206722),(782,3252551),(783,208922041360492),(784,262472608100405034159400132612),(785,13355991172),(786,14610298737421724516418),(787,262472305979671133941301526556),(788,1711437685778554909),(789,4612235516962065096729),(793,10872717391),(795,139648849444990),(796,15302148228),(797,1008895387510153312),(799,126454709911654),(802,1040435979809480854),(803,3514721),(804,169882734321714),(806,3383655),(808,3449191),(809,89070643478552),(811,162734633574436),(814,238050777505821),(815,1135006623510863996),(816,123156175028320),(818,101167217803417),(819,1396149973036736550),(820,11437373172956055093273),(821,1396149973036736534),(822,119697676230353639839383581),(824,38388006895680451890389021),(825,1148521271623344298),(831,3210026235240525307929),(838,14647012061241271173124),(842,98966919217204),(843,65288377539778296238579775),(844,127008962420870),(845,175926222757905),(846,208915598630941),(849,15571132453),(850,1139516821349032090),(851,1148520721598988442),(854,2398342472200383283220),(864,1139531665762648237),(873,2576170582233198251804808091779078),(883,980563363679048010365646946333),(887,12986944727638819971089),(900,1121499673590669460),(913,26642923591),(925,1139540462862295213),(934,93700237207002643710795826),(935,1031427681110368419),(936,4726370958985652132023160198676616),(937,139104865853669),(941,5132063705111781436031400732532768),(942,108312969625734),(946,851283139212181532),(954,1139547610023395481),(963,136354273919004),(965,1116997173541781558),(967,136904567390356),(969,292763116192956448),(971,1351173903703449636),(973,8117414157133615825029),(975,88520887705732),(997,175926223003703),(998,106389051204313617468227613),(999,12618009843965538787359),(1000,1612345298024587311),(1001,12618009843414642122777),(1002,1396170314471628838),(1003,13209264933140576059447),(1004,1139547060536311996),(1005,139104865829085),(1006,3416373),(1007,1860020734655873046),(1008,208915598770235),(1009,3449141),(1010,8782597818727640525630596704313350),(1011,2150158270771006118228631549427716),(1012,169328482099220),(1013,169328750534692),(1014,15385147566806989709348),(1015,35736544083976),(1016,3383607),(1017,2398355982999265525792),(1018,463906499706937376),(1019,127008962568373),(1020,140754199969945),(1021,140754199961753),(1022,3416445),(1023,3121473),(1024,1031427131354554541),(1025,169328750534676),(1026,3121461),(1027,1441205211435089945),(1028,140754199945369),(1029,169328347856941),(1030,106390084249006641569308697),(1031,108210298332287598609088534),(1032,102816485245085),(1033,103366241058973),(1034,120959433679001),(1035,12482699315),(1036,125906229436550),(1037,106115154485405),(1038,10403119255),(1039,3449175),(1040,118477608307068424572575750),(1041,3137847),(1042,1139536612423999645),(1043,175926222757913),(1044,106390158035981836896362528),(1045,202318663221351),(1046,1860038329056813078),(1047,129757741818020),(1048,3383679),(1049,1441205211435089949),(1050,9298230999068846686378),(1051,1139516820946329748),(1052,136351589965989),(1054,25569378412),(1055,129757741351061),(1057,136904768422041),(1058,136904768397465),(1059,25569009696),(1060,1153058409308528824),(1061,563000536124104736),(1062,127558718529700),(1063,29058670624),(1064,20871389246),(1065,2150158270771006118235229424582662),(1066,911156513711635655143947747334),(1067,14093884496543291498551),(1068,14966554779),(1069,3800308532600990122020),(1070,1031427680908771462),(1071,314473645795076575262272897056),(1072,4685909891719199416345),(1073,1153058409308528856),(1074,1153058408301519029),(1075,1157524068602740788),(1076,1153060607593291957),(1077,140754468774108),(1078,105563988983872),(1079,15839592677),(1080,1031430429889437869),(1081,15571132580),(1082,2629941),(1083,136904567357624),(1084,628950013665680312976849469613),(1085,16644325508),(1086,136904567095449),(1087,4612235516958575198220),(1088,1396172513494884374),(1089,855786745148711066),(1090,131403183644834),(1091,9187491964736656031880),(1092,1139547609419489464),(1093,1387138925356941332),(1094,8560298175278307475592),(1095,16712007864),(1096,208915598639163),(1097,103366643761308),(1098,846776247359135892),(1099,1139510223138218132),(1101,9334908288042852917400),(1102,1148557009912398040),(1103,869297544769233046),(1104,1148524020670529670),(1105,3137917),(1106,12986944727088527310875),(1107,140754468479133),(1108,1153060607593193629),(1109,125908847100052),(1110,742854090684818957687584997388),(1111,123616244075262640916799494),(1112,1148521271623278762),(1113,1148520721666203798),(1114,1153060607593242781),(1115,140754468429981),(1116,14093884496543493054526),(1117,1031427131153162388),(1118,1148557009912299708),(1119,15705350341),(1120,9187505472237002457116),(1121,11585104753182225391642),(1123,139104932602009),(1125,208915598639155),(1126,1396185707433091094),(1127,16711983213),(1128,176479871082532),(1129,1148547663124029610),(1130,1148522920622030982),(1131,169328347815956),(1132,208915733127276),(1133,14093884486098132590654),(1134,3121463),(1135,169883070341228),(1137,8523265057397478129798),(1138,15504023716),(1139,25569009726),(1140,563009331411771447),(1141,562985691509088301),(1142,1396172513494884402),(1143,9335110950025413558412),(1144,26307379271),(1145,12483518615),(1146,125907840114851),(1147,1148554809278111897),(1148,140754200338648),(1149,11806488200064876650521),(1150,1157562001888608352),(1151,1139547610493231285),(1152,71334187369105191335133341),(1153,140754200355032),(1154,1445712109395959858),(1155,14966800539),(1156,103366442524829),(1157,103366442524825),(1158,140754200043673),(1159,26598323548540835505274888),(1160,68726725247056),(1161,2535568624824347401156394817609734),(1162,169328482099236),(1164,3210026235240525332505),(1165,123708212748436),(1166,1396146124611698710),(1167,3246919708542524112904),(1168,1121500773102297238),(1170,842272647731773588),(1171,1711436584387567645),(1172,1387141124380196884),(1173,96723215856862259134816281),(1174,169328482099245),(1175,1720506462113882234),(1176,103366643761215),(1177,9482747973347549380672),(1178,1396172513494884405),(1179,208915733127260),(1180,1612358492499787831),(1181,1058450378654703789),(1182,1058450378587480221),(1183,12752183431),(1184,209460522156052),(1185,855787295844180131),(1186,12215083159),(1187,1148547113166889158),(1188,1396149973036711983),(1189,846777897163530403),(1190,3023145),(1191,824258248618221716),(1192,229251731570733),(1193,9187505470039858184220),(1194,11438098252496061743129),(1195,1157564209166270528),(1196,2398315445103651692569),(1198,136904701575352),(1199,74958086852105015155736601),(1200,572024229798092862),(1202,208915598770227),(1203,119988322814689096440528900),(1204,1121499673590669476),(1206,1121523865061089461),(1207,1121526065091354788),(1208,176480005619757),(1211,1008892082800304153),(1212,101167352037528),(1213,131407546204334),(1214,1067479017849200692),(1215,1139536614571597997),(1216,9335083946570597957684),(1217,1117018614220103837),(1218,292763115857379348),(1219,119686534126683053747281926),(1220,869295345544568996),(1221,136351589875861),(1222,292766414929133588),(1224,128656552230976),(1225,1153058409375342775),(1226,633900562867675701213234724998),(1227,140754602672239),(1228,15906676909),(1229,1139539913710731452),(1230,1026915284114751629),(1231,1720444883153936415),(1232,1720444884832018526),(1233,3578961116714582089748),(1237,1139536614571606189),(1238,842272647731642501),(1239,210015244214319),(1241,175926223003695),(1242,1441187618846138393),(1243,1585320401054588960),(1244,3014735),(1245,869298094457921684),(1246,1261056276323049479),(1248,19864535045),(1249,1153058408301519001),(1250,127558718169252),(1251,16980459741),(1252,140204444229785),(1253,118479416146543790589607942),(1254,104465954168855),(1256,435574390970560120042609017885030149652486),(1257,139104932946149),(1258,162731412267043),(1259,983013854138461361278688575494),(1260,68912682833143240375648272),(1261,869298644078395420),(1262,175926222725137),(1263,1396172513494917175),(1264,973113960601628158516812464134),(1265,93096659790488950284918804),(1266,1071984270166646947),(1268,104465954168871),(1269,4612172460517820424217),(1270,1121524412400320564),(1271,1148554809747972280),(1272,4685909891718796730393),(1273,1121496924677243028),(1274,140204444524769),(1275,68727664672813),(1276,9482747944760381505580),(1277,169882935853115),(1278,4612235516959112183844),(1279,14093884496544365551703),(1280,2892057),(1282,140754468831466),(1283,1153061708111528111),(1284,563009333223759904),(1285,1058448727910678691),(1287,10330573015638689914885),(1288,9445881514501187559607),(1289,12064648055249806393410),(1291,614072667493403999133898088473),(1292,1153058408301600951),(1293,128654404575399),(1294,1153061707775795362),(1295,176480005865580),(1296,4612235516959917588512),(1297,3023169),(1298,4612046342135866564640),(1299,1441205211435089951),(1300,53171270007002193323556708665327542278),(1301,139653681873022),(1302,136904701288601),(1303,202326045212752),(1304,1715901697953677334),(1305,16980574310),(1306,125905692565638),(1307,1148557009912266936),(1308,139104932864188),(1309,9187487456735156240438),(1310,1148557009912447166),(1311,84628386437707053687554068),(1312,1031423831544217732),(1313,17181909221),(1314,140754200305848),(1315,614072667493813833298467880985),(1316,208915733127213),(1317,238047824592932),(1318,193138595433914521245473513481),(1319,169328347611155),(1320,175928370536473),(1321,419240837358325359305714266051415610802180),(1322,17181909223),(1323,140754200338585),(1324,1860038329056813126),(1326,855785096552341656),(1327,16711983268),(1328,1720444884026638427),(1329,27649753168),(1331,572025876515373101),(1333,29058670654),(1334,628940037776913478527738871934),(1335,2576170576490284032236265043787782),(1336,175928370536465),(1337,16979959965),(1338,140754200043703),(1339,136904298733751),(1340,38388006895679900658155545),(1341,9408681751338913300631),(1342,1067421837338091552),(1343,99516675170438),(1344,25502392427),(1345,14648160486293210636294),(1346,209463475183641),(1347,12617996333166656479257),(1348,869298637703053340),(1351,140754199961781),(1352,855784545655701656),(1353,119997251088368065554096134),(1354,1153060608666935469),(1356,1121523316177961144),(1357,140754200363161),(1358,973114565064546966433114931204),(1359,980563363679120083354257047618),(1360,1153061708312830135),(1361,208915598680155),(1362,7969862735736215904406),(1363,136904768495769),(1364,1139536612960870563),(1366,99517413482653),(1367,1148554809748234456),(1368,1720444885033402462),(1370,1139539363417817152),(1371,138553766813741),(1372,1153060608600219836),(1373,7121289991998451941527),(1374,136350314766485),(1375,169882935984220),(1376,208923115102300),(1377,84628386433217747979804692),(1378,1153060608599883949),(1379,163418362088262686699541307398),(1380,15436439719),(1381,980545228758610014862758363142),(1382,1396183508611162134),(1383,16644915404),(1384,1711436585126076493),(1385,1026920779121958975),(1387,1067482317055295675),(1388,56826413396900891879309452),(1389,10330613578821393367057),(1391,4686036004052832387092),(1393,125906229502109),(1395,154484940767252),(1396,9335119983066949877824),(1398,1878069770264682516),(1399,828762947824410776),(1400,75264192533137351372439604),(1401,1157562001888378944),(1402,140754468577468),(1403,1153058408301502617),(1404,292763115253375001),(1407,855787295844008087),(1408,115460902086188752681025588),(1410,14093884498192760496190),(1412,69827377815597),(1413,1121522213444591750),(1415,120960775856261),(1416,120960775782533),(1417,136355348521133),(1418,1040432681274597528),(1419,1153060609472676028),(1420,9150557942545605042333),(1421,140204712665245),(1422,140754468774093),(1423,139104127631533),(1424,139104127590604),(1425,1144053409278304382),(1426,128658431582372),(1427,139104127631589),(1429,16980435173),(1430,139102986404013),(1431,1148520721598955670),(1432,1139539913710534820),(1433,1031425481885556869),(1434,123159329734831),(1435,68727664918636),(1436,7969822188495894118545),(1437,95668116070537),(1440,1153060608666984621),(1441,8449617691592382234720),(1442,175926222970927),(1443,129757741424773),(1444,9150625496539814355076),(1446,1053963820920447028),(1449,571992890763812909),(1450,136904835498036),(1452,38388006895683750492110877),(1454,4686035973816061370404),(1456,136354811256997),(1457,16644481189),(1458,1116992224263086229),(1459,8486358061202238013623),(1461,16712040677),(1462,175928370536477),(1464,828761848245592197),(1466,1878070871991263261),(1467,208915598639149),(1468,1031432628711235718),(1469,2031813),(1471,1715941285204648030),(1472,292768064196681748),(1473,70427898873302284353347732),(1474,1860056472005361702),(1476,1144051206831939710),(1477,1035953820524650598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472781,get4 s2472781 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472781 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe14276852f1425 0xff42a988b9075e 0x181c4188647023f 0x114c403860d0c2a) (w 0x1cf439c87370812 0x1e8a1a8c0430302 0x2d41a88b2b0562 0x44c1bb849108b2)) (q (w 0x7fc017804301c2 0x20740d940b58822 0xbf418282650586 0x1eda089c04301c2) (w 0x183441887a311b6 0xac63d68043100e 0x3841c380510226 0x44e1ef8043005e))) (q (q (w 0x2be40db88e50f59 0x11921a8c7270de6 0x5c0dd86110b7a 0x1bd40578af9104e) (w 0x10243bd878d0e52 0xd444bb830d0f46 0xbf418282651136 0x2d40ff811301c2)) (q (w 0x121a186c04307be 0xc341ba88e50456 0x38417e830504ca 0x44c256802f0086) (w 0xc361ef87ac8457 0x1e8c2048453023d 0x20c432381490ef6 0x201c30686150c0e)))) (q (q (q (w 0x60411581130922 0x7e208fc043061a 0xfd405289811702 0x121c29e84d909b6) (w 0xbc115811f06ea 0x12b40ff80b50822 0xac2017c11314aa 0xf7c1c3805115a6)) (q (w 0x257402180e1005e 0xd1c05a802f055e 0xbe208804301c2 0x151a05ac4530bf9) (w 0x102405a4113938e 0x20e449240b581aa 0xb4c4a186b914fe 0xbc17e830504ca))) (q (q (w 0x52601787b8823f 0x7e60178a490f89 0x2d84472882b0f7d 0xd4c30985b5099a) (w 0x260c38986f902e6 0x1f140a48043023e 0x47e1828265005e 0x10c0fc87e50cf5)) (q (w 0xbc3ca86b70efe 0x24dc1d9838883f3 0x10c3f2867b11b2 0x1f143ca86b70efe) (w 0x7e438986970df2 0x7e6017840b0d72 0x47c4b086990f7d 0x1f140a485250d72))))) (q (q (q (q (w 0x299c3e2411f805e 0x21ea0fcc1f9005e 0x1c4c0d281d10392 0xbc0a4837503f2) (w 0x69408f872c834b 0x102433841a5805e 0x22a0ffc7a703f3 0x1adc3bf8353037e)) (q (w 0x7e453c81810f2a 0x1f140d287b10e5a 0x27fa045c043005e 0x1a2423888d90a02) (w 0x29e43f2864b0cf6 0x1dfc20387a708a6 0x60429287950d6e 0x1f1402181a50f62))) (q (q (w 0x1ec20fcc02f0e5a 0x10c0d287c503fe 0x22c3d341ff805e 0x1be458c8713005e) (w 0xbf4182826503fe 0x257c08f81f9005e 0x1f1402181a50f62 0xbc3ad408b805e)) (q (w 0x10c0b987a70116 0x1e9a08fc02f0f62 0x20a20d2c26510c2 0x109c3d381f98812) (w 0xad4577887a83ff 0x1d4c2468b610052 0xdd421d840b07ea 0xbbc08f86f88457)))) (q (q (q (w 0xbc04581490456 0x47e1a3804301c2 0x524115854b0af1 0xd1c02180e10116) (w 0x191c0ff82b1805e 0x60408f83530c2a 0x22c0a4822b0f62 0xbc1a3804301c2)) (q (w 0x99416e8a46823f 0x1ec40c087a710c2 0x22c0a4822b0442 0x1cb4021834701c2) (w 0x1e1a0ffc02f023e 0x1cb40ff82b1142e 0x6042998221023e 0x22c0a4822b0f62))) (q (q (w 0xbc1a3804301c2 0x136c0e7848c823f 0x1ec416d81a483ff 0x10c1a380e10456) (w 0x524045811f0e26 0x47c3898879005e 0x152c1a381490456 0x22c017804301c2)) (q (w 0x18343f88954823f 0x1be4185804311f6 0xb5c132826305de 0xbc08f87450116) (w 0xc2c05a80428293 0x696017811f0e8a 0x5240528b810e59 0x1ec420587d907ea)))))) (q (q (q (q (q (w 0xc2c04587a7034a 0x1ee41ba811f0e8a 0x175432b4149805e 0xd3425586110f7e) (w 0x2cc44bb886f036e 0x1f6c21d84470ea6 0xc2c021808b0292 0x1ee41ba811f0e8a)) (q (w 0xbc44954149805e 0x19a43f887d90c1a 0x10c4bf87a704ca 0x7fc396825b0616) (w 0x1ee41ba81490e26 0xbc08f87450116 0x2cc40db83488457 0x1cb411587db0f0e))) (q (q (w 0xdd40a4871303fe 0x47c3a2830b0f72 0x10c017808b0a66 0x10e03a8584805f) (w 0x16a03ac4bf1435 0x47e11382250036 0x214a061c0c3064d 0x2c4c389414993ba)) (q (w 0x8ae06a825083ff 0x52629485270291 0x1172128caed0c1d 0x7840d642b182be) (w 0x92c27d41ad8372 0x12ec1d641b9897e 0xb7657a85450497 0x1cfa182c5610ab6)))) (q (q (q (w 0x1cca185c75505fe 0xe52186c25b04ba 0xa642af849f093a 0x4f40468138864f) (w 0xd262aa8834811b 0x1fa21a8c9990919 0x2adc282422b8456 0xe262b38a4486ef)) (q (w 0x6f448a81c514a5 0x6ac10641bd922a 0x5241da82270452 0x3b4266853b0a6e) (w 0x6ae4b88a508293 0x10e13780a90085 0x14ec287842f0c4a 0x1ee2113c0ed0a6e))) (q (q (w 0x2c411343af8ea6 0x14a43ee87fd04de 0x2944315860f0a1e 0x1a340214227899a) (w 0x18942948a9e8087 0x89411d898687bf 0x116622283ac87fb 0x1fc43fe8acd0a6d)) (q (w 0x11961a6860d0c1e 0x16cc14685110935 0x123e31a86310bfe 0x139224dc4090f4d) (w 0xb742ac449f8782 0x28e4182833d08ba 0x200a182c56105ae 0x25e225bc891100a))))) (q (q (q (q (w 0x27ca25fc29f143a 0xa7c4bc81af07d6 0x249c3ff883289b3 0x2bc3f444e785fe) (w 0x140620480f089f7 0xce445982d915fd 0x14f626a84888a5f 0x29fa29fc0930cc1)) (q (w 0x73c45d881100aa 0x266441f405585a6 0x6f42f181488af3 0x2084184817d0bb6) (w 0x23ac5a2834b06a6 0x10c0e28a928293 0x6f642c82c88087 0xa4a0e2c3570abd))) (q (q (w 0x10443dc4357835e 0x168e1c387f70b0b 0x12c404c8091064d 0x24404c839508ba) (w 0x31c48d881b034e 0x168c07d80eb0822 0xe56223857a864f 0x4f40d782311339)) (q (w 0x15ec17788130a92 0x248414c855d072a 0x206c0aa815302b2 0x15720a9c0c71236) (w 0x4cc22e8709072a 0x206c0a9832707ea 0x15ea0a9c0c71236 0xfd422381330e12)))) (q (q (q (w 0x556063891b1036 0x46c04682ef0af5 0x3ec20881a707ce 0xd0419c881b02aa) (w 0x1ee207dc0c71236 0x204c5b080c70e12 0xf20aac0c70e12 0x56643d800f053e)) (q (w 0x7d63a88b3503e9 0x7d446981f10435 0x74c08483a912f2 0xa7c4f9896d0042) (w 0xa040e987b883e3 0xa740d586da83eb 0x1c4c3e281f50437 0x5640f8876f0f62))) (q (q (w 0xa040e587b882b3 0x1ec438987c50436 0xf9c1d681590ede 0x55416a82eb0266) (w 0x109c223843d088a 0xd220f8c0c71036 0x21941ab81b10396 0x5640f8829f13e6)) (q (w 0x111c213881b018e 0x4cc17582d5087a 0x11141d683e702aa 0x15ec508855a82ab) (w 0x29020acc48d0976 0xce440880c3127e 0xefc01640c385aa 0x122c0ac838f075a))))))) (q (q (q (q (q (q (w 0x74c1fa891b06fe 0x206c063800f06fe 0x11720e9c29f02aa 0x156c2ae897b00f6) (w 0x22fc246891b0af6 0x7c6063829f1036 0x5661ba891b02b1 0x54a0fac2ef0891)) (q (w 0xf0c09f80fb81f6 0xbbc2a480c7077a 0x54e0aa81f51152 0x4fc08d802700cd) (w 0x3ec45440278272 0x12f4339802703ea 0x54c2a483ad09ae 0x31c0aa82ef1026))) (q (q (w 0x235408d808c80cf 0x340d782990682 0x3ac033802b03b2 0x135c25e8673004e) (w 0x15240fa8153075a 0x55406382ef1026 0xa7c3dc4027853a 0x6d425e821e80cf)) (q (w 0x7c2046c33f0522 0x206c246808d02b2 0x74c0e580c711ca 0x30c013829f0d72) (w 0x19c1ba806715c6 0xfa459c80dc804f 0x6bc1a088d5052e 0xf4063828106ae)))) (q (q (q (w 0x9fc17581d9004e 0x31c01382810056 0xf4063828116f2 0x16141fa4067804e) (w 0xf40aa80671032 0x9e06380270502 0x41201ec2ff13bd 0x15bc381406781be)) (q (w 0x1d9a046c02f0e26 0x5d4325842703f2 0x1da42a580b90d9a 0x21b40e5876a8187) (w 0x2ec3a640df8052 0x224c17e87671532 0xb043f8873507d6 0x1dcc3a585e90ce6))) (q (q (w 0x143c292852b04e6 0x250429b40fb814a 0x13343b780fb014a 0x21b40e481b10e06) (w 0x1c7401481b70ee2 0x148207dc76b01be 0x151c2a283f30906 0x111c06186e8820b)) (q (w 0x266c57485488187 0x1c7413a85f30186 0x29406f876f1472 0x1dbc0828957036e) (w 0x21b2061c0fb0ed6 0x2ec15740fb8052 0x1dcc3a586731126 0x1f8c33a88d900fa))))) (q (q (q (q (w 0x2940db877104ea 0x130c0ae80df0e3a 0x3ec0d880c310de 0x12bc3b740c38ed6) (w 0x1d9a061c76b0186 0x8f42a740fb9586 0x28da082c3150572 0x4b43534153882a)) (q (w 0x32c0d882f5025b 0xa45b5800f045e 0x1dc415785870ee6 0x104405184af0a3e) (w 0x1f8c33a876b0d42 0x37c38e81b704ea 0x255a051c0a50186 0xbec2b685610066))) (q (q (w 0x28c05d886d0392 0x1dac06180df0052 0xcc521876a8067 0x2b2459740338ede) (w 0xdcc1d640a38d4e 0xaec0a685508187 0x18c007414d862e 0x6fc2eb41558126)) (q (w 0x576229840282b3 0x156a0e9c0930d89 0x7e20f8c2c10372 0x5d45ac41f58a82) (w 0x87e0578ac28437 0x8be062837f07e9 0x1c0c118c1bf03f5 0x137426a899084e7)))) (q (q (q (w 0xcc55a83f4852f 0xdd4437887309a6 0x79424c4299895e 0x15bc45342f589e2) (w 0xd2606a86ac864f 0x214a186c30d04d9 0x2a0434e84350d36 0xe3e184834a86e7)) (q (w 0x1a021cac0d50f45 0x22421d4cb0516ea 0x10cc5bb43bf91ba 0xf9e0548a4e8787) (w 0x2cdc13984ef0481 0x98400c85810b9e 0x9b413a891504be 0x21fc110869f0ec2))) (q (q (w 0x19ec2ec85f3037e 0x13343b985250a6e 0x8fc04340198ee2 0xd2c0fd8203028e) (w 0x14da043c5d90c2e 0x19ba120c53909a2 0x94e292893704a6 0x9ce3e189f50f6d)) (q (w 0x15bc2b688bd0171 0xdd4223881487d7 0x12c6031879a8907 0x1c4449388010eb1) (w 0x183c26687fd0f6e 0x10cc0bd83531412 0x9c37b829f09a3 0x134e3e0802f0f86)))))) (q (q (q (q (q (w 0x82442981110849 0xf6c27984ed133e 0x142c28287c307ba 0x20c42da84110732) (w 0xf0c266866f0cee 0x1db43c8877d0d66 0x1bdc38884330a56 0xb2c17082df0eb2)) (q (w 0x10963e084d30eda 0x134e3e1802f0ed9 0x54c51b84d9097d 0x1db401787c30ac2) (w 0x54e14f842505c6 0x1ebc53b838909a5 0x18fa0a9c29f02a6 0x9fc01480c115de))) (q (q (w 0x1efc14f815304fa 0xe26590854282a7 0x9f63db8b8b04f9 0x14943ac83290f85) (w 0x111c37b44258a56 0x1efc2088398897f 0x13ce14387be89b3 0x10cc229817510bd)) (q (w 0xb8437b84f30f5e 0x1d6418987a50a56 0x1f0c0a987430596 0xb8c3e086d909b2) (w 0xa1c3d744d984fa 0x1b643df84d90812 0x1f7c33742878f4a 0x103c08180cd11b2)))) (q (q (q (w 0x133413181a10182 0xb7c38882e30f82 0xb2c3ac8313050e 0x13660a9874304fa) (w 0x1ebc1e188a31609 0x54c3a1831309b2 0xb8437b82cb0eb2 0xb7c38882e30f82)) (q (w 0x1efa13ec7a504fa 0x9f43e182871392 0x186c0f18a9c84fb 0x78e2008385006e) (w 0x9f613e82a90f7d 0x142a143c53110ad 0x21443344385899a 0xbfc13186d90f4a))) (q (q (w 0x9f43b681530e86 0x2c2c3db44d98eb2 0x13663df84d90d6a 0x1fc430387cf03c5) (w 0x247c3068047008a 0x3540c0840914a2 0x78c13987ae83c7 0x1e943a1877d0d66)) (q (w 0x9f43b6802f02a6 0x1ebc26886f682a7 0x1b6415588f700e6 0x1f0c26c87c102a6) (w 0xc1413e876d005e 0x1db401787c309b2 0xe5a039c7bf04fa 0x27420a9c71100c6))))) (q (q (q (q (w 0x19d456041e394e2 0x29413a87e3090e 0x9f612e82bc84e7 0x209a182c0c5061d) (w 0x1cac3b68aed0c1e 0xa8c4e6430f80e6 0x16ec3a180f10646 0x1cc3958aed0456)) (q (w 0x1efc3d28409061e 0x2c7a187c1750866 0xc3c3e0873b11de 0x2fc01480250db2) (w 0x9618286f7014a 0x18fc3db81c90af1 0xc8c1604025804a 0xc3e5b6876c860b))) (q (q (w 0x1f043df87fb0ade 0x1f8c30886750786 0x1cc39581bf04ea 0x134605d86f7014a) (w 0x151a1eac3d50785 0xc3c26cc2d10ade 0x6fc13a87e30c22 0x1d0c3df83d50f82)) (q (w 0x1cac05d86f709a2 0x9438880a500e6 0x13460c08984861f 0x1cc39584d90eda) (w 0x9438880a50f7e 0x7c226cc30f0db2 0x14dc3e184250ad2 0x1bdc33a82cf11b2)))) (q (q (q (w 0xf543df87e30eda 0x1df435987e9044e 0xc3c36c80a50f22 0x1c4426c87c1099a) (w 0xf56039872b004a 0x1efc1518abb113d 0x16ec28087a4884b 0x1bdc0ba843315da)) (q (w 0x227c0668425059e 0x1acc113876d0546 0x1b6405287910efa 0x1c4426c87c1061e) (w 0x1d0c039872b004a 0x1f02012c7bf07aa 0x27243e14227918e 0x113c27685de861f))) (q (q (w 0x191c01b89ff08d6 0xc5c0bc86071062 0x2d64129866f0cf2 0x14c421989270752) (w 0x1bdc3e1822708a6 0x1df435980bb1392 0x89e3df80250eb2 0x2c6c37b81750455)) (q (w 0x28643a189f10f86 0x1044039872b0ade 0x130c5b587b68753 0x200c3f186750a6e) (w 0x1b641d487c10a56 0x294039872b044e 0x89e3df80250eb2 0x1cc39589a30db1)))))))) (q (q (q (q (q (q (q (w 0xf5621984b68753 0x263405d817b0ded 0x1cac113876d0752 0x943ac80a500e6) (w 0x10243d242278f4a 0x1eda212c6d90753 0x89c20387bf11f2 0x15bc2b080b889b3)) (q (w 0x2e41ea87c08173 0x1cc39580bb0dee 0x943ac80a508c2 0x89c21284d90f7e) (w 0x89e2668910804b 0x22421eac2e71355 0x39e181830101ce 0x9420a88ab0f6d))) (q (q (w 0x1443db40258f7e 0x9601287bf070e 0x1efc180ca430f6d 0x10961738ac4870f) (w 0x1cc39580af097d 0xad418282b2897f 0x13660fc87a48567 0x5d437b82cf16cd)) (q (w 0xc8c44f80cd01e2 0x17cc3f487430546 0x24dc2dd87590cf6 0x1f043e18aed096e) (w 0x1cac3df856f0ad2 0xe1c012842700e6 0x9421384d889db 0x94c01b44d98f86)))) (q (q (q (w 0x38c3d2845302ba 0x191c26c817f02da 0x24dc33786790c0e 0x1f043df85690f86) (w 0x9421384ed097e 0x14a43124037870e 0x16b426584c50a72 0x1f743fe87c10a76)) (q (w 0x29443e1860f0ac2 0x1e443be86b3005e 0x9421380730e56 0x38e3b687bf070e) (w 0xde07183a9006d 0x1184071c0b90ff1 0x2e452b87b682db 0x11843df80370db2))) (q (q (w 0x1edc52f87be8173 0x19ec2f9826d036e 0x1f0401284271122 0x1cac3ac825d0172) (w 0x6dc52f425380e6 0x1efc1d4c26d070f 0x12fe3db80730e56 0x1f8c33a8937061d)) (q (w 0x9421387c1097e 0x5b401b86d90f7e 0x1efc01b86d9055a 0x5b6039872b04b6) (w 0x1f743fe83a70dcd 0x13142658b6d0c1e 0x85c0e88236861f 0x1c440a9839705b2))))) (q (q (q (q (w 0x54e1d684c3099a 0x202c17e80d90e21 0x14ec33d85f314d6 0x109c35a844502a6) (w 0x105412d8253004a 0x1cac3df80370db2 0x2e43e087b700e6 0x28220a9c16d0eda)) (q (w 0x54c37b817b061e 0x1df435980b90f82 0x109c039872b0f22 0x960b6876d004a) (w 0xdc36c84150f7d 0x1d0c15287b710ee 0xdc36c87bf004a 0x15cc2b384d2804b))) (q (q (w 0x1efc18080250f5e 0xde1d38624804b 0x17cc1d3869b0b11 0xda039c3730cf6) (w 0x1ff434e8a81086a 0x1f7401b40b98fba 0x183c34e8a81086a 0xde535834b0cf6)) (q (w 0x133a0a9c5611485 0x2124012416d839e 0x94e24884fe839f 0x92180c4a10049) (w 0x128c012430f894a 0x7de24881f6872f 0x92250c4ab0049 0x12a401244a3895a)))) (q (q (q (w 0x12a627a8024894b 0x92255c4f90049 0x7bc012449d893a 0x12b6431802483df) (w 0x9225fc8e50049 0x279401244cf928e 0x13664b7802489a7 0x92276c8e30049)) (q (w 0x295401244f39532 0x13e6322802489eb 0x2c0227ec4fd0049 0x120401244ff8922) (w 0x140659580248903 0x92290cb490049 0x17140124541962a 0x6ce24881b28aa3))) (q (q (w 0x922c2c49116cd 0x240c01245a38d32 0x86624882188b8b 0x7c22e7c7f70049) (w 0x124405141f18922 0x9651680248147 0x18e20dcc4910371 0xbc31b856711f2)) (q (w 0x2400686b910da 0x221c01f80508923 0x1ae401d80390922 0x1034004800d0c72) (w 0x12bc31c403b8d72 0x1c401f8039111a 0x2401d86b90822 0x360078009801a)))))) (q (q (q (q (q (w 0x25a007c0af147d 0x1294245403986fa 0xfe004807e8077 0x2282038c0090649) (w 0x24195407f8012 0xc960048362812f 0x13b2195c0090b81 0x2412a43638012)) (q (w 0xdf60048a3484ab 0x9c2248c0091329 0x242db42718012 0x16de0048b0a89db) (w 0x21722e0c00914fd 0x242d145df8012 0x36600480d88b47 0x1d7202ac00900a9))) (q (q (w 0x240aa45e38012 0x26004881882ab 0x224a10dc4530435 0xa4a2fac2130126) (w 0x134e0f784d3125e 0x189c2f283b50451 0x6fc4058af90bde 0x16b22fec7790f12)) (q (w 0x1bcc336882710ea 0xce42fe870d01b2 0x1de43c486d5055e 0x143c540826b0d56) (w 0x14ac132853b083e 0xe9c0bb441f8a6e 0x18922fec5f3109e 0x1a7421a83731506)))) (q (q (q (w 0xc1c2fe867b1502 0x1eb201bc0370612 0x79c42d45fd91f2 0x17f620885fc8c37) (w 0x354466462d91fa 0xbc49985fc8c5f 0x106c2e245fd8c5a 0x1cfc18589348c5b)) (q (w 0xd4c0df80868617 0x16842ce40878c2e 0xd3202dc04900b6 0x1ec21a6c30302d2) (w 0x2b5c4e345fd8bfa 0x1916250886e8c7f 0x44a336c29d1665 0x10c40284113884a))) (q (q (w 0x2c92339c0e10ce3 0x133e2528551099e 0x19cc252896d0b9e 0x1ed458485fc8ce7) (w 0xaa427988710e1a 0x19cc3da802f0ed2 0x2442646738822 0x1a5e251851e8cfb)) (q (w 0x19cc3d646998822 0x1a865a187ac8ce7 0xaac3508b710cc1 0x1eb2350c6730daa) (w 0xaac06082810396 0x19ce35086730daa 0x17da350c2ab1215 0x1a9e12d870d12a2))))) (q (q (q (q (w 0xab436a85c70f41 0x17f4292854e8b8f 0x199c0ee839709d2 0x153e12d88ed094a) (w 0x153c3da85c713dd 0x20c43d888ed094a 0x1eb412d880b0bd2 0xd2c3b4870d0d4e)) (q (w 0x1c3440587e30c22 0x5640e7454f84b6 0x73e3b48af3055a 0x73c1848037025d) (w 0x8a446c823b0f5a 0x17943088675044a 0x6fc49685ef0fc6 0x153c3c487790d56))) (q (q (w 0x3842fe870d099a 0x2bcc521412f8f62 0x19d446c8149039f 0x6fc13687e30c22) (w 0x96c3c487790d56 0x1eb436a85fd099a 0x4be386812f0f62 0x1ec20a4c0af0455)) (q (w 0x10c1fe422b8822 0x17cc2f3834b06a6 0x6fc20f867b0c2e 0x147c51d82a30aee) (w 0x1aac3d684af11f2 0x1b5429987890ef2 0x17f4266873f0f62 0x107e4b2880a87fb)))) (q (q (q (w 0x4bc386822b07f9 0x4bc04e873e8457 0xa52097c7b10456 0x19cc3d8422b812e) (w 0x4be09783fd8e4e 0x16222a7c29b0501 0x171e4eb8201008e 0x1a9e10b84d5046d)) (q (w 0x7c229fc53f025d 0xcac56c46ad8672 0x9c6166818904e2 0x11643d681d10d4d) (w 0xb6433084b100c6 0xd4c3aa81670126 0xdc379812f0f96 0x1e243bc86ab0bfa))) (q (q (w 0x1ace26184d88d63 0xa143aa830b11d2 0x79c1eb430b8bfa 0x18c1bf803b005a) (w 0x1eb43d8830b0a7e 0x1fa448a80a5036e 0x18443f887dd0baa 0x1bcc358860d0c1e)) (q (w 0x1e243bc86ab006e 0xde1fe812f0bfa 0x14bc15885170ab9 0x4bc06c8883082a) (w 0x27436a42b18672 0x1bcc05c860f104e 0xbc39387b50562 0x1de435587b10ce6))))))) (q (q (q (q (q (q (w 0xdc39f85fd0f12 0x26cc1a68072813b 0xff4039c0b90c1e 0x1e243bc86ab0de6) (w 0x2e62fe809d0eaa 0xac6013802f0f69 0xc2e20a82a50211 0x14da1a6c3750919)) (q (w 0x14ac3d683d7919e 0x17f404e87550f62 0x17cc1c387ea8ce7 0x1ec433986ab8cf6) (w 0x2e415887270f5a 0xdc39f809d0eaa 0x6dc52f87ac806f 0x1ec204ec7b10fd6))) (q (q (w 0x19d429b84c316d6 0x14ac3d6809d0fc6 0x17d4330409d8bfa 0x2e620a812f08d2) (w 0x7740f382350e7d 0x14441c385ec846b 0x24dc337864d092a 0x4bc16680b9084e)) (q (w 0x17f404e8755046a 0x1da44e487b509de 0x14205cc7ad006e 0x1ff41eb42b18702) (w 0x1eb415884990c9e 0x8d42fe852509de 0xdc3b4809d0eaa 0xca40f840b98172)))) (q (q (q (w 0xb3405c87b515e6 0x1da4097809d0eaa 0x9c205cc7b1006e 0x55409f853f03a2) (w 0x4bc049863b059a 0x11641be853c83e3 0x4bc3d884a503e2 0x2743aa80370ed2)) (q (w 0x19d42c3409d8172 0x223c51d87e90fc6 0x129455386d5015e 0x17f404e86f30f62) (w 0x27605c80370ed2 0x1eb404e81cf0f61 0x26b201bc3fd006e 0xa643b5409d8192))) (q (q (w 0x1dbc097c4110173 0x1dbc1a2876a839f 0x23e43de41cf839e 0xbc0f8c7c70822) (w 0x9c605784d0846b 0x1fba11ac235039d 0x2c9c5b542b1837e 0xe1e3de834593a6)) (q (w 0xbc3e382350aee 0xe1c3e441cf839e 0xd143e342358f8e 0x15bc2b081ce868b) (w 0x12640f38738839f 0xf5e2048784870f 0xff63ca84af0f19 0x1e3222cc02f0ec5))))) (q (q (q (q (w 0x1d8c017879d13ea 0x3543c244958f2a 0x126432a85ff051a 0x1ce41e783cb03ce) (w 0x123c20245119432 0x96c288440583ce 0x1e5424a8a190e72 0x11643ce44958da2)) (q (w 0x11663ca85670ae6 0x116424a840d0f29 0x125606a8402881b 0xf2c06a848f0805) (w 0x1e14247c3cd079e 0x223c151873903ce 0xff436883d70da2 0xf5e20680370f2a))) (q (q (w 0x1d8c5288a231371 0x1b44206803707ae 0x1934152838687af 0x26e43c6865910fa) (w 0x1e541eb83cf0796 0xf5e53b8036870f 0x1e741c385610c59 0xff61568763005e)) (q (w 0x121c38380930bc5 0x133437682650912 0x141c5b687cb0986 0x17bc3f185b50c22) (w 0xe1c25283cf0792 0x4fc0318632881b 0x1bb43b284270126 0xd4c5b6853b02ce)))) (q (q (q (w 0x198c32d86170ffa 0x130c474850704ca 0x29438381b709b2 0x10343f4880b04da) (w 0x1e342528aaf006e 0x1e741fe8799082a 0x1ce43b1825b005e 0xf3c1e482a5055a)) (q (w 0x13cc3c643fd870e 0xff61fe8387082a 0xda071c77501c5 0xe1c34c440d882e) (w 0x16d45178b6a882f 0x1d8c52886130f1a 0x1b4401b83cf0792 0x1252244c45907fa))) (q (q (w 0x1a1c2e687850812 0xa8c3ce87391562 0x73c3cc84890ad2 0xf3c1e58459006e) (w 0x105c1fe86d1079a 0x1e540e7c38709ea 0x102e205803687fb 0xda20bc571006d)) (q (w 0x15b401b44598ace 0x6760ce80368913 0xda24ac56b006d 0x158c01b45118ae6) (w 0x106620c80368a7f 0xda21dc43b006d 0x66c01b440f881e 0x65e0cb80368337)))))) (q (q (q (q (q (w 0xda21ec43d006d 0x10fc01b43e187c2 0x10e621c8036887f 0xda22dc45b006d) (w 0x11d401b43e387c6 0x6860d0803688eb 0xda0c8c191006d 0x68c01b418b8316)) (q (w 0x11f623e80368347 0xda23bc477006d 0x11e401b447b88f6 0x1176230845c806f) (w 0x15ea1f2c46107c9 0x1184225447988c2 0x69e23081a68897 0x15da2b1c4610ae9))) (q (q (w 0x104c25a446188c2 0x536298814c896b 0x11f2082c5310209 0x151a2b3c40f0342) (w 0x128c47f456b8876 0x15b61fe87210f2a 0x128c3ce84111139 0x15b43b18795005e)) (q (w 0xf341e58a588adb 0x1b4406a84048ae3 0x123e0f3848e880b 0x219457b84050e71) (w 0xf2c3ca8489081a 0xe1c39083cd079e 0x106428e44058ada 0x101620287848ae7)))) (q (q (q (w 0x1e740d285230ec5 0xe1c39082ab0a36 0x1e5420287850ada 0x15bc21388688aeb) (w 0x1e740d2876308d6 0x1c841e683c90a36 0x15c43208795070e 0x10142ba86d10812)) (q (w 0x1ce20d2c56d0f0a 0x10240d2829f091e 0xe1c39085750da2 0x1e54202856d0f0a) (w 0x6942578794834b 0x193432c89b8834b 0x6960d2878c870f 0xf2623d809908ed))) (q (q (w 0x1ce40f383870931 0xf2c2068865095a 0xe1e1fe8721079e 0x22e3b1808b0f39) (w 0x11f21c3c3870f29 0xe1c3c643cf8872 0x144422c808a870f 0x22e1c381a50f2a)) (q (w 0x60406a8591136d 0xaa414f87630e72 0x73c39083cd0796 0x22e04584090f2a) (w 0x22c4ec867109e5 0x1ac03480e10f0a 0xe8c1d0839d00da 0x1e32034c7950822))))) (q (q (q (q (w 0x1c8403486d10b6e 0xcaa034c795039e 0x1ae1b3836d065a 0x32a036c3e30725) (w 0x1ec12b408b823a 0x69603483208197 0x18920e7c0690b11 0x1a4037425780d2)) (q (w 0xc8603485a880df 0xe92196c0690b19 0x1a430c436d80d2 0xe760348626870f) (w 0x272a1d0c06910a5 0x1a42d843a380d2 0x99e0348266874b 0x28a20a5c0690295))) (q (q (w 0x1a42cf43cb80d2 0xff60348a52879b 0x244a074c06901d1 0x1a4565440580d2) (w 0x11de0348a4c88d7 0x5da0c2c0690309 0x1a418e417780d2 0x123e03488ae863b)) (q (w 0x1f9a24cc06914dd 0x1a4264451b80d2 0xdce03483728993 0x39a0f1c06903c5) (w 0x1a412040e780d2 0x21e03480868483 0x1ca2b6c0690b8d 0x1a41ef407380d2)))) (q (q (q (w 0xf7e206851880d3 0xe2658e843b0711 0x2bda2b8c40d11f1 0xec402e45758832) (w 0x13c1b1405d8026 0x3040048280809f 0x15ee0d885e28aef 0x68c195807f06c9)) (q (w 0x24141a5407f8322 0x68e13182ff0323 0xd061a0845b0ab9 0x146a181c303144d) (w 0x1172087c10f0222 0x1324568458782be 0x66e0cd803e8993 0x18da2c4c43b0a85))) (q (q (w 0x11c100458d816e 0x5460a884768b23 0x28aa23bc4a5072d 0x2c4445459f888a) (w 0xf041d645a98386 0x1b0c0e981608b63 0x13408041618d96 0x25412c40bf817e)) (q (w 0x137401c89010472 0x18c01686a7075a 0xbca01cc2d906fe 0x10ec2a440958442) (w 0x5cc057898c8203 0x8e622e855e83a7 0xe4a12cc4531709 0x11644e142f387ca))))))))) (q (q (q (q (q (q (q (q (w 0x4341d043e58832 0x104c081410d8222 0x36c060829502ae 0xa741344157853a) (w 0x7340e3800c84d3 0x171e176865e853b 0xa5210dc4090435 0x10342e240eb81d6)) (q (w 0x17b6288890c8b9b 0x946219825116d9 0x1c4c017871708b2 0x13bc4ff870a8bfb) (w 0x13cc38746198e2e 0x18a433788310c32 0x15a428887170a4a 0x10542fe8703055a))) (q (q (w 0x30437f80a50e26 0x27e22fec0bb0dc2 0x2363898715011a 0x1c4c30cc4af0e1d) (w 0x175e35185d68c4b 0x1c3c42182a50e02 0x189e38988450dfe 0x130c2138abf1229)) (q (w 0x12fc43788ab036e 0x1c0438786270c67 0x211442186ff054a 0x105404685fd0c4a) (w 0x1c4a2fec6c50e26 0x1b142fe86251536 0x189612782928bfb 0x189e29384eb166d)))) (q (q (q (w 0x116431dca430e1d 0x1c4c381802f0e2e 0x19662068a188cab 0x146232fc40d0959) (w 0x195438985110c32 0x264a32ac713081a 0x23431d4661895e 0x1c4a046c7130a66)) (q (w 0x1294243463b8c76 0x1ac60f3891c8ce7 0x18663898619111d 0x14ea35ac7130546) (w 0x23438a8713119e 0x17f4528860f0ffa 0x1c3c35a87030caa 0x16b454080688d73))) (q (q (w 0x10bc37080270dfe 0x1f743fe86b90866 0x1c0c2308a510c1e 0x17f438286910d6a) (w 0x18ec04687150caa 0x1c4c338870e804f 0x136235ac5fd01c2 0xc0427e85510976)) (q (w 0xa3405480e88603 0x17fc2d4888b15b6 0x18d40db85f30b2e 0xc041c0815d097e) (w 0x35405a831b0e1e 0x1954382870b0812 0x1c042fe86ff04b6 0x1c4c2b48717004e))))) (q (q (q (q (w 0x18ec28a86b50c76 0x212a0aec7130c32 0x16b45408069085e 0x183c3ee87fd00d3) (w 0x1c0c27ec18114a2 0x1c5432a87050d22 0x1bfc0ae85fd011a 0x35422981f482bb)) (q (w 0x10cc0ba870b0812 0x23432a87150bfa 0x9e01387010e2e 0x9c4ed89090dc1) (w 0x1c4c32a84610552 0x9e046863b02ba 0x14ec2618b6b0e1d 0x10cc413860f0ffa))) (q (q (w 0x1c0c32a808d0e2a 0x18ec38980270ad2 0x9dc44740278bfa 0x2362578a5f0bbe) (w 0x57401386e1018e 0x22140e240278e26 0xb0c16081150362 0x9e013870e82bb)) (q (w 0x6c61fa857b0581 0x95a0e2c9dd07f9 0x10d434e83a71502 0x95e17189ba83eb) (w 0x1f522bdc53f1639 0x1fc43e881e9060e 0x155c01b41e98c9a 0x237c136403788fa)))) (q (q (q (w 0x12fc43781b70986 0xf740bc846e8aaf 0x11be21e847c82f3 0x112622384490f71) (w 0x2e620883270171 0x2e43b782e90891 0xc9e004834c8173 0xc820c5c18b0335)) (q (w 0x29820c1c16f0306 0xb5c2b5419b88a2 0x112618481ce869b 0x1444228c40d0a39) (w 0x16b64ff87248b53 0x162e1b681a90b15 0x17f65aa82a30a3d 0x146230ccb550a3d))) (q (q (w 0x91c160463b90ce 0x1a0c4ff84e90902 0x3541328403103e 0x1c944f884530812) (w 0x14441ae83590702 0x149439484ad0602 0x1b1c2fe87190a96 0x27b431d8619055a)) (q (w 0x15a428c4247868e 0x27b412383018e62 0x79c12c8724848f 0xc6439181ce8c77) (w 0x203c3eb80d101aa 0x34627781e71272 0x34432886830b59 0x149427781e70b22)))))) (q (q (q (q (q (w 0x18740e740d18d26 0x13fc1c184570632 0x1a0c49c8ab113fe 0x3442fd85f90b66) (w 0x149431d85d10b22 0xd1c34988670a22 0x1c640f382ad0d8e 0xc0427786190bfa)) (q (w 0x23e41238729095e 0x239c29d40d18e52 0xc060bd8a08848f 0xde61bc80930d29) (w 0x176c4ea820d023d 0x60c2f385d90b42 0x182c29d8a090cf6 0x109c1ba8814823f))) (q (q (w 0x1b8c1bc8027023e 0x10141ed83dd0c16 0x183208fc71f0d26 0x47a0c1cb4503d2) (w 0x47e0c181a30c4e 0x18442ea86a30cad 0xde4371817b06a6 0xabc08f84cd004e)) (q (w 0x1ca4257851f15e2 0x1c6401781a304ca 0x9a08fc0d10e3a 0x23e439441839682) (w 0x1cc408f872f0ac2 0x47e068871d005e 0x19c20f4c5a506d9 0x1ca4257851f054a)))) (q (q (q (w 0x11dc394411f823e 0xbc39885550522 0x4b40ae42918e3a 0x109c37182050f1e) (w 0x9c0d583c3044a 0x183c2f087fd12fa 0x6dc32284c314a2 0x1cbc1488729097e)) (q (w 0x27b444e8af10b8a 0xa94363802f0e62 0x47c068871d0d2e 0x4b44f5871a825b) (w 0x1b1c39486450986 0x1cbc34b8af1054a 0x1cc408f89ed113a 0x4b6068871d005e))) (q (q (w 0x109c21988150dc5 0x8e403d81f28523 0x20545a684a908ee 0x1a5c15789ed15e2) (w 0xbc39884bf06ea 0x47c09680d10e3a 0x8e418086e28473 0x19141ba84c30522)) (q (w 0x27b444e872f15e2 0x47c34b812d055e 0x34438e802f0e62 0x7cc25f42398e52) (w 0x15543948477049a 0x47c2e2812d0472 0x34438e802f0e62 0x47e166802681a3))))) (q (q (q (q (w 0x362068c41101a1 0x3a454e412d8672 0x1cb20f9c31b0746 0x10c41c8423981a2) (w 0x3fe22a80fe8523 0xb7c4a585c104fd 0x139c3d442cd8552 0xc060c089190de2)) (q (w 0x20ba1bcc0570d99 0xb3414e876b052e 0x24942fa85c0859b 0xfbc4f9438385a6) (w 0xe8e15586648723 0x1acc12344058dae 0x1b2227fc2ff0346 0x16dc36e84ff0722))) (q (q (w 0xe0c0058427080a 0xeaa1c8c29d059a 0x1fd43a343ab884e 0x1eec25784bf12da) (w 0xe440c083ab0822 0xb3414e83830016 0x66c369854c859b 0x7741cb84e90a0e)) (q (w 0x17fc2da8683123a 0x130c31a8631103e 0xe0421886730806 0x1eec229805106ea) (w 0x1aec154851501a2 0x102406a80e10f02 0x144405a83190636 0x1443dd43838f52)))) (q (q (q (w 0x3841c186970862 0x290c3dd43838822 0x12bc3dd43838706 0xe0c3a382a30a3e) (w 0x2bc57343838822 0xedc02d4391843e 0x16e11182250026 0x19d445680ed01cd)) (q (w 0x9d42f787e30bca 0xc00080150026 0x192407340018062 0xe3f5852b04ba) (w 0x141cf83cd1159 0xf2a002c3210bb6 0x4e12085290992 0x3b400181a5000a))) (q (q (w 0x176c000848f16da 0xd4c0b780310642 0xbc0d240038696 0xd2c2f789150fd6) (w 0xd4c0b78031037e 0xbc00140e794e2 0x1a3413687e30cea 0x17942ed8001000a)) (q (w 0x6fc0738321039e 0x5bc538834b16da 0x16a000c03106a6 0x1b3a002c1bf0bca) (w 0x146c3bf87370616 0x97c4658429085e 0x9b4052801504c2 0x19dc2f780ed11ae))))))) (q (q (q (q (q (q (w 0x6fc5a2823b000a 0x2944538834b16da 0x104018835302ce 0x2d4c4028002800b) (w 0x39c00085e50fd6 0x653881bf000a 0x9a001c0ed0025 0xb34013400581b2)) (q (w 0x564fd87ea8027 0x9a018c5b11155 0x13344fe405b8392 0x2334217814a81b3) (w 0x149418988910fc2 0x17a430087f104b6 0x1daa073c7e30cea 0x7263de816f805e))) (q (q (w 0x88e44785cf055d 0xbd2120c51107bd 0xe9423f820906de 0xf741ed845308ae) (w 0x3fc478420989de 0x14b424c8493070e 0x154c2a681e50a1a 0x20c40cd8209170a)) (q (w 0xf741ed86070c9a 0x108c0f440ff89de 0x11cc041805d0762 0x3dc092812108da) (w 0x5d42df85950c8e 0x14ec46786d680bb 0x1b340bd88470866 0x4964d580268107)))) (q (q (q (w 0x15120b6c16d004d 0x6f20cdc5470c7e 0xce4550855d0372 0x10ec03b85428373) (w 0x25c1b24077804e 0x7a622e855c837b 0x9a11fc23f0349 0xc0c235426194e6)) (q (w 0xc0e40e81b2859b 0x9a185c3d5004d 0xb9c08942ed85da 0x7d63fe81f48227) (w 0x66a173c9c5004d 0xa9c2bb419b85ae 0xc4e1a88026854f 0x9a1a8c2ff0b31))) (q (q (w 0x84401342338466 0x3a40f9828e8423 0xc8c2c240e995b6 0xa3e11082fa83e7) (w 0x9a16fc2df004d 0xb6401342eb85d6 0xb96172802685b3 0x9a0e8c1d1004d)) (q (w 0x71c01341cd839a 0xb4e1698026838f 0x9a16dc2db004d 0x88417c42fb89b6) (w 0xbde11082f685f3 0x75a15fc2bf004d 0x137c01341d78442 0xe1e26e802686df))))) (q (q (q (q (w 0x9a032c065004d 0x88410e4237846e 0x75611081d4843b 0x9a0ecc22103b1) (w 0x84c01342f185e2 0x18e03180268427 0x9a1cfc22109c5 0x135c01343a589aa)) (q (w 0xede11084e48757 0x9a10ac215004d 0x83c0134217842e 0x1860308026841f) (w 0x9a1e6c897004d 0x24ec01343d5927a 0xc96192802687b7 0x9a195c32b004d))) (q (q (w 0x954013422d845a 0xdf61be802684ab 0x286a1efc491004d 0x262401344038442) (w 0x108e47a8026880b 0x9a22bc943004d 0x2ab4013446b94da 0x11fe4cc802688db)) (q (w 0x9a049c093004d 0x20e401344919552 0x1d611080748927 0x9a24cc52f004d) (w 0x14f4013405580aa 0x135644a80268993 0x9a26bc5c3004d 0x55401344db965a)))) (q (q (q (w 0xa5e14b802682ab 0x9a24fc221093d 0x209401344b18962 0x1096212802689bb) (w 0x9a26fc579004d 0x17d4013406b80d6 0x27604e802689c7 0x32a272c6a7004d)) (q (w 0xe401340cb8442 0x13fe5a380268073 0x9a28fc6c1004d 0x1fc013452d952a) (w 0x576110815c80ff 0x9a110c5c7004d 0xa74013412d825a 0x9e0898026853b))) (q (q (w 0x722089c1c70bc5 0x44c140851505ce 0x14be206851107ea 0xfc40e383130391) (w 0x72229ec5110b82 0x10e41f683ad02da 0x14be288853d0a5e 0x14f604e84e30019)) (q (w 0x23e40e4454384ca 0x1144154852f081a 0x1fc12a452f8a5e 0x14bc22c82a905be) (w 0x924122823280ff 0x14bc22c8450848b 0x95647c876a8493 0x1fc206852f08b2)))))) (q (q (q (q (q (w 0x154e0e6800c8a9b 0x1e8a26ac4d50506 0x14bc22c840d095a 0x15602a87a28aef) (w 0x15413281a30e79 0x1534124829f0aee 0x68c47c874080ab 0x15de22c840d053e)) (q (w 0x15e62a6852f0492 0x18343f886690dad 0x98c17f85918696 0xa7c2bc84ad0e82) (w 0xaac2a68459081a 0x15602a852f0492 0x1fc444080d50dad 0x150a124c6570ba2))) (q (q (w 0x103412a405580aa 0x11642b8454388b2 0x15c60d187408a9b 0xb4c13285770a85) (w 0x1164228807f00aa 0x16443d145778a5e 0x15e63a082ff04c6 0xa7c2a18577095a)) (q (w 0x9942ba8451081a 0x116403f805505a6 0x24643d440558a5e 0x1fe3a386dd0302) (w 0xeac4e3452f8ac2 0xbb42a385450a87 0x1fe02a852f00fe 0x1a8415582210501)))) (q (q (q (w 0x22f203fc07f0182 0xbb42b0852d0a86 0x14b6169853c8443 0x1fe03f852f84ca) (w 0x14f600685c11621 0xb4c27145438822 0x99448c86f085a7 0xe8c361818105a6)) (q (w 0x150c0e3846d0dca 0x14cc18042d380aa 0x132445f4301823a 0x1d02236c03b094a) (w 0x139c36443018602 0xe8c180c46d0602 0xb4c03f8055038e 0xb4c2a9830088db))) (q (q (w 0xb4e236807f00aa 0x11b416985530745 0x14cc02a80130a5e 0x1504006407f80fe) (w 0xa7c1d189f30192 0x99203fc07f053a 0xeac1d642d38ae2 0xbac06384d48603)) (q (w 0x10c402882d285d7 0x254a03fc52d00fe 0x14ea169c0550866 0x18543fe805d098a) (w 0x29443bd89530c1e 0x1763dd82d300aa 0xb4e36e80830d85 0x294110805500ba))))) (q (q (q (q (w 0x1fc14e89f309be 0x10243d1405d868e 0x27cc26f805d0dae 0xbac03f8055053a) (w 0xe8c08983f480bb 0x4c02e80c1082a 0xa0a009c0550442 0x3202ec0c9039a)) (q (w 0x1fe176805d079a 0xbb403f83ef09b5 0x44e271826480ff 0x1ef40e6c4611485) (w 0xd1c017801300fe 0xb7c253401380aa 0x8840e681c88443 0x280456141cd80aa))) (q (q (w 0x732110c17503f2 0xbb402e41cd853a 0xf3202ec00d039a 0x136c0e6805d07de) (w 0x44a02ec1cd05da 0x3ec2dd87fd124e 0x37c37489690e6a 0xe6400683790ee2)) (q (w 0x29406480c70822 0x17445e801300aa 0xfbc26a405589aa 0x137c3b5405580aa) (w 0x4c02a82df04f6 0xb7c046876a80bb 0x4e02e801300aa 0x9f202ac2150981)))) (q (q (q (w 0x97430085130972 0x37e07e847c80bb 0xde21e818b006d 0x80a07dc0af066d) (w 0x164c30880018002 0x6fc13685ef0fc6 0x185c2ec800081fb 0x6fc07e88cb0cf6)) (q (w 0x100452586348003 0xe24780028227 0x3c20e6c3d50759 0x18da10ac0cf014e) (w 0x314063873113c6 0x16c189427b814a 0x1bec2ab86f485bf 0x96c27a84a30ade))) (q (q (w 0xa8c37282a901a2 0xbae37e802f0dd2 0xbac176c6710de9 0x15a411184ce85d7) (w 0x13d417684a505d6 0x1bea176c6f505da 0x1ff4521856100d2 0x1bd4528860f0fba)) (q (w 0x344375868f0302 0xa7c2a686c30dd2 0x1bd417682a305d6 0x1a452b86f480d3) (w 0x19d407683ca85d7 0x10bc3f1805b0c22 0x9cc13686230852 0x18cc1ba81b70052)))))))) (q (q (q (q (q (q (q (w 0x1bac3478873099e 0x116415286e504b6 0x1bd437d85150a2e 0xbc37e82eb0ac2) (w 0xab415580d10dd2 0xa9437285d700d2 0x34417586f50a2a 0x223c034c0690556)) (q (w 0x129444740ed894a 0x3b633880ec85d7 0x21f2176c4590ae5 0x1a637a80ed00d2) (w 0x1622076c0c109a9 0x10c0e743138a7e 0x26d40e24043830a 0x1fac0e181bb1366))) (q (q (w 0x1a603486f8838b 0xdd444782790915 0x1f1c3de84af011a 0x6760ce8068839f) (w 0x1a213ccab91645 0x6fc02c40c7818e 0xcde0bd898480b3 0x2c8a13cc2790a8d)) (q (w 0x256436f437993a6 0x5ec1bc83eb024a 0x1ef413c895711fa 0x1f1c0e787310a66) (w 0x7d63ee81f4824b 0x1b7c152858509e5 0x183c1a5882705fa 0x1cc206800b03ea)))) (q (q (q (w 0x1e0c35f834708c2 0x9e60e787310f92 0x73c39886ab1121 0xbac0f9800b0866) (w 0x9e43b98af30546 0x9e63e381250f92 0x209c22882a50dbd 0x1dcc0fa860f16da)) (q (w 0x1e0c35f82790cc2 0x1cc409287c90f8e 0x692092c7bd039e 0xa9443e4279828e) (w 0x2bc1ccc6df06f3 0x1d243de81cf0e62 0x90c0bb43cb8f8e 0xd2c1a983a70a0a))) (q (q (w 0x235c08f800a879b 0xf2c1e68773096e 0x19dc30b85f30b6a 0x1e0c35f853b0cf6) (w 0x1d2409281cf0e62 0x1bc30443cd8f8e 0x8ec0a38085063e 0x9f415d81210246)) (q (w 0x24a40e181bb021e 0xf2c30085f30b92 0x14ac448866f0cf6 0x1dcc08f800b04ba) (w 0x1d2409287830d7e 0x132c26681cf0e62 0xe62037c7c7098a 0x43e0fa860f104e))))) (q (q (q (q (w 0x1e0c35f83cd00de 0x1f1c3de81cf0e62 0x2bcc50c406f8e92 0x10cc206810f0ee6) (w 0x1e0c35f87bd00de 0x1d243e381cf0e62 0x233c3de406f846a 0x43c35587e0821f)) (q (w 0x43e0e787310f7a 0x43c00582cf03e5 0xa8c037806905d6 0x2e43e487bd0e92) (w 0x1f1c3b9806f00d2 0x2e65c487c68017 0x7b4087c20f0369 0x2e605c87488243))) (q (q (w 0x1f1a091c2f109b9 0x4962cf83a516d6 0x1d7c0a3c8cf0fc1 0xbf43e3840d000a) (w 0x1f8c30886750696 0x1cc409187c909fa 0x1a435f8783039e 0x9ec3c787c68247)) (q (w 0x1ef403481250246 0x97429580d88247 0x14ec1da839c824b 0x149c2f286750452) (w 0x3642f787e30a52 0x10a0e1c4cd04da 0x27742cd816b0476 0x17cc2f3834b06a6)))) (q (q (q (w 0x143c29b867b0c2e 0x1f2426684fd0386 0x48c0df87bd068a 0x1bc00580b90dbe) (w 0x73c39887830d7e 0x10e21e80688017 0x1be24484191385 0x1a205cc0630059)) (q (w 0x24c0344123916e 0x21f4156846083db 0x83e3e3841b11f2 0xdf431b806309c9) (w 0x1634235843f1456 0x1d7c3de809305b2 0xd2c2858351099a 0x65c1a386bf0112))) (q (q (w 0x2d1432d86df00d2 0x19aa044c00b0c1e 0xd4c0448309028a 0x1cc4005860f0bee) (w 0xb940344089839e 0x12b40ac82fa828b 0x2c0e787310f7a 0x103447e87c90b12)) (q (w 0xac12242358f8e 0x18c25883f50316 0xb64002800d018a 0x1ef2002c43d0126) (w 0x10f43e3840d045e 0x18345a283fc8477 0x2c40be816b0fba 0xd2448c85f70fe2)))))) (q (q (q (q (q (w 0x5ae17f825b0cd2 0x1fa4136801d1185 0x5ac04487dd0c06 0x1afc00687ab0352) (w 0x1cc4005825b0f06 0x1f1c0f88af3039e 0x47411d82350a56 0x140df81c2803b)) (q (w 0x1e0c08e801d0ebe 0x8d4206800b04b6 0x763e381cf0e62 0x19d45a2838f06e5) (w 0x5dc1a940898c22 0x1f8c0b5cb45074e 0x2c0e787310112 0x183a0bbc6bf0f06))) (q (q (w 0x1a40bb817d83ea 0x8d40f88af3003a 0x73c39887830d7e 0x255c486401d8f8e) (w 0xea20bbc7c70ee6 0x5dc5b6860f0fba 0x73c398800b04b6 0x74107801d0f8e)) (q (w 0x1ef4107801c82ef 0x1ef40bb80690906 0x102406a811282ef 0x96c25f87ab036e) (w 0x10c40e787310016 0x1b7c3de80510702 0x2e3e3801d02ee 0xfd400ec0bb00d1)))) (q (q (q (w 0x1422089c4270866 0x19dc32685b50412 0x23ca0bbc4ef0cde 0x55609c813f02aa) (w 0x2a240ca8937084e 0x18a403480bb154a 0x1ddc15684cd02ee 0xdd408941778d52)) (q (w 0x16d41048502839f 0x14d433786770c9a 0x1ddc2928177039e 0xab427984ef0d52) (w 0x14940e7853482ef 0x268434087fd119e 0x14943d184f302ee 0xb940aa4177855a))) (q (q (w 0x1a405d8195154a 0x320aac4270866 0xd0c34c41cf8126 0x7c6005866f1062) (w 0x149426681550a72 0x14d20aac2ad0016 0xab4005852503e2 0x4241c6884283e3)) (q (w 0x82615680bb032a 0x44c104843300d1 0x8240aa81f08413 0x14cc230800b02ee) (w 0x1fe4156825482ab 0x5560aa800b005e 0xbc3b341778bda 0x1ac41fd893883e3))))) (q (q (q (q (w 0x8241bc87348413 0x15c38e89a103e2 0x96c2ab41f1805e 0x13cc25282a50e6a) (w 0x17dc327868103e2 0x1a7c3b0852503ea 0xbc02b871d00d2 0x2c017876b0016)) (q (w 0x1364127825283e3 0xa5c1be84d700aa 0x11a445f800d0032 0x10f405d83f50392) (w 0x5dc02b871d03e2 0x14cc005802f02aa 0x25141634019882a 0x1dc414c81c882ab))) (q (q (w 0x1eea0bbc00b005e 0x5dc15688c710fa 0xeb200cc4150032 0x65c034417786de) (w 0x7c624485cc832f 0x1dba104c37505bd 0x163c405420f805e 0x8ee2d3872e846b)) (q (w 0x8d41a9850f143d 0xaec103810c848b 0xd5c2f1410d8572 0x1e8c3178740840f) (w 0x103423742538eae 0x9ee19f8a0684ab 0xd8a13ec3e10759 0x362025c2a10096)))) (q (q (q (w 0xe9427f40d9837e 0xae61be84be855b 0x3a2163c52501b1 0x190432587f10b2e) (w 0x203405680a70636 0x102406a8221016a 0x1732053c43308a6 0x133456f40ad8a22)) (q (w 0x88608f82c081d3 0xa0209fc13f00d1 0x71c33242e596ca 0x15f20e3c49305ca) (w 0x1ee407681c704ee 0x8e43f4874481db 0x1ee445e81c8838f 0x9de05788d68393))) (q (q (w 0x62172c26100d1 0xbc63dc82eb9392 0xbee295825d06e1 0x22c218fc2170981) (w 0x5f45b643438422 0xb5616a8068868b 0x1a21a4c7e30111 0xbfc144435185b2)) (q (w 0x78e0f187568513 0x161c03d821d0591 0xc1c4a4421d88ba 0x11c224866a860f) (w 0xc1e12d830701ca 0x39418389670519 0x74401c40e584b6 0xc1e29f800a8073))))))) (q (q (q (w 0x2cc21b1c4430a3d 0x17ac3dc81b706ea 0x2c2b086db015e 0x4040c1817b005e) (w 0xb6c1b183ad0756 0x1b5a080c26100d2 0x2c0e986db02a6 0x9841328069005e)) (q (w 0x1232080c0e10202 0x16c2f1426187d2 0x11fc26888fc86df 0x1e3c0528b6b1486) (w 0x11ca1b8c02f0f8a 0x191c22782290c42 0x5c25986070bc2 0x127c306860f0c2a))) (q (q (w 0x2be420482b90986 0x10c4243818114a2 0xe0447e81b70f52 0x1445218a5f095e) (w 0xbc3e2878101c2 0x1eec1ba8371084e 0x77417e8a90802f 0x11ec0fd834b08b6)) (q (w 0x6042c98611087a 0x17bc3f1806902ce 0x29413a8af90bd6 0xbc005851d055e) (w 0xdc61a380e104d6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4612122918173140230189),(1,517282369375199241873000070439670653394950),(2,972880334386102316),(3,2150098839976533167854894152990724),(4,15369412773),(5,2080894),(6,1327236),(7,84628386437720248095547414),(9,16711589932),(10,563000534916046884),(11,1134975280180797465),(12,17047691417),(14,10268876828),(18,136901345615974),(19,140754468479020),(23,1040449),(24,1067481769916956820),(25,105564190449728),(26,2424839),(27,77076990930726189945561184),(28,69218087564921276634013740),(29,1121522214451314790),(30,1396172513696243767),(31,11678236816),(33,14831845404),(36,1188963496839159812),(37,65289115526649130328825958),(39,869295343665225830),(40,136904567210136),(41,1932121762221465617),(42,1071986469458173996),(43,1121501872479477824),(44,1351122222965956637),(45,125905155678252),(46,15237560102866460778522),(48,86321394720812),(49,86321126219820),(50,112710479093804),(51,7969822202239789465736),(52,1277980),(53,77378373745326616365760556),(54,7969885260330617077856),(55,1139547607204569184),(56,106115691405456),(57,37781367125941306299490310),(58,131403116503085),(59,140754467684396),(60,103366643687583),(62,4612172439626294001684),(63,16980025388),(65,75262716505350839940128792),(67,130869762040908876253200408),(68,126941823042827803957633030),(69,810731505810702365),(70,136904567070868),(73,102815277228076),(74,7084401006900703100973),(75,106115691372688),(77,163418361940661709762717597700),(78,102816484991020),(81,9408681751337839542375),(83,2576175533993244645301422565564422),(86,136902150504544),(90,4685909891718998056985),(92,59243416400319520779051052),(95,972865490711134341),(97,1917125),(99,12147925020),(101,11879571501),(104,16711581748),(108,563017027187785773),(110,10604445847),(111,633891799004123795633074249824),(113,139104932528281),(114,421961102431421733911405480693460558200836),(115,51344007512726368946235315768919498780),(116,4686035973815725752340),(117,855785096552390808),(118,136351589802028),(121,136904768495797),(125,15385147560757058314265),(126,4612122903328927924269),(127,1022576859644963048274944081926),(128,1139446443409768473),(130,14094726672420039966767),(131,4686022490505775341621),(133,15237708729900702588978),(134,3501383071578177821898116451357111458084290566),(135,788221205262131244),(137,7969876229490519842909),(139,8818602117611753029788),(143,106115557187628),(144,824254950083420204),(145,140754468429852),(146,562982392571469860),(150,9408812357928002756652),(151,139104932593728),(159,8117414157133011845148),(161,96725650673923516201844767),(162,106115556016156),(163,1711504762967400507),(164,26599578012717786016751641),(165,427414925790639929054189556803002207272983),(166,14094726672420039966751),(168,235228557064783372919758856201),(169,140204713124069),(170,846779546498056343),(171,100617461948569),(172,56628540252205),(173,869299194237894807),(174,5213210692821157723432863246032941),(176,5608481266640972120088),(181,792374714866016684327458545670),(182,1058471819668267052),(183,15302393983),(184,10330573013989153996817),(187,139104127631404),(188,12986944728738600034321),(190,11843372681562394173446),(193,1153060608666984492),(194,237698391407338813264566026246),(197,95668317429856),(199,136897721016344),(200,463906499908263986),(203,88520954478620),(205,1153060605579976885),(206,106113677393948),(207,169328750534701),(208,106113677860960),(209,56629211390007),(210,311979932621640291905047756806),(211,7084274890716094791777),(213,4612122918173140164633),(214,1860043274912636963),(216,66498889928031742979252372),(217,7010609527556194615399),(220,9445881486460889301095),(222,77378373745326616365891728),(224,162730741014533),(225,309514026476224755825696342044),(226,792374714866016686526481768454),(227,1387245036887244820),(228,1139536064815825084),(230,918838790138863660),(231,102814874370092),(232,125905155432492),(233,292766414929109017),(234,810738653508698157),(235,125356406513709),(236,1026911435622481965),(237,869298094726373530),(241,435599316429449469932003657723487323308038),(244,1153061705091367009),(245,21103746033111262100430231726651916292),(246,102815276302364),(247,100616522457190),(248,139104931856480),(249,7121289991998519304295),(250,15385147543714628083718),(251,100067236438119),(252,106390158035981836828803097),(255,136355348521004),(259,887313592546156709),(260,15369265196),(263,16644571263),(264,102816082649132),(265,102815814148140),(266,84628054391811776824156179),(267,129205167022124),(268,71335294169250961680523367),(269,4686035998007800078361),(270,70730388551099425590353965),(271,84628386433217749590450201),(272,869299194237894700),(273,616564265711162133042049515622),(275,68725651406893),(277,869295895434412176),(278,71636086706040582014279724),(279,1031445275443699845),(280,162731278049318),(281,6936768498718703976492),(282,292763116193030176),(283,8707709972990349377580),(284,1474612),(285,10921607497706520289288),(287,311979932621640288056757059590),(288,136904768495712),(290,4612172442924828958752),(291,563009333223759934),(292,68914379992150865198112804),(293,16040960204),(296,4612122903328927752212),(297,11438008248681758711833),(298,9445854476406453674080),(299,1139516820879220884),(300,15237582618668124790822),(304,129757741785252),(306,1523770),(307,215421515808933400127878594564),(308,7969817698090406297748),(312,3578961113415510368281),(313,574473396463384167037719191588),(315,1387137825308385305),(316,311979932621640291905249083398),(317,1153061708111470767),(318,15705186400),(323,1720444882952609847),(324,11437274092114985500710),(327,9298023808193998848045),(328,1044953874766004327),(331,1067479018653614124),(332,9335174023512826839104),(334,12148056108),(339,125907034874009),(342,129207985283116),(344,292763115857379336),(345,74960337634153570848030872),(348,15368765484),(351,584365431650461091719334166572),(355,572025875709968429),(358,14611262511589399945222),(361,76171513979047245926637592),(362,103916399665180),(364,103916399468588),(365,139100906020908),(366,140754468855996),(367,125907236053036),(370,16978903068),(371,127558718095404),(373,16711688345),(374,1148554806526419040),(376,15302402201),(377,65289521422592536954863713),(378,196819494158383),(379,9298023808194401501229),(380,9298010295745849294893),(381,1860055370077528117),(384,139104127385644),(385,57430913249740346625294439),(386,869298094726373546),(387,141304223744096),(389,1139536614571647020),(390,1387210952025743396),(391,127556637737062),(392,170428262178863),(393,140204713017440),(398,158475367750253137817556353030),(399,1071986469458370604),(400,1765436344710070278),(402,7121285486198257819692),(403,15839568053),(405,106114751643692),(406,1841997538375368710),(410,136350314733717),(411,3578961113415510368276),(416,1153061704621613152),(417,1148521271623278636),(418,37782510828580774453944326),(420,93394131548521844359536646),(422,1153060605378601056),(424,103916398542876),(427,855785096552423587),(433,139101979770924),(438,1837526928123854914),(439,125907303178284),(440,633900563716050223339166531609),(443,1657463216639164461),(444,136904567087257),(446,15369281580),(449,9298280515568225189913),(450,202318528774189),(451,130307497500716),(452,140754468773984),(456,29319661106850701928275993),(458,125348016758807),(459,130857454321766),(463,1067481769849749549),(464,262470491963644309505084358662),(465,136901345706137),(466,130307900350508),(470,1917132),(471,16980574445),(475,1135037413930401837),(477,140754468577477),(479,170982447480891),(481,1711436584387452957),(483,10604470301),(484,9445732885817342435424),(487,9445705857621770371168),(488,9150616505835381342361),(489,106115490029721),(491,136902151168096),(493,1058450378654703660),(495,77380439803183068995649580),(496,14027432032),(497,14026940512),(498,1148554806459310176),(499,169328347652115),(510,51176616607988650182734148460234194948),(513,128654337433645),(514,869295345544495148),(517,1777760),(518,16711884896),(519,14563876960),(523,141304224292960),(524,136903761535072),(527,14020912673431214268461),(529,125907840032812),(530,1153060608599924780),(536,1630311),(538,208915598516253),(540,14832738400),(541,16980353120),(542,14832345184),(544,208915598368813),(549,1135028615823720545),(552,140754199969888),(555,855787295844098092),(556,141304358969440),(557,140202699120736),(558,14966571105),(559,52178243294709244506054344116218904602),(562,37782916652445147303510038),(570,141302076940384),(571,1121527164468248678),(572,1157563659343888481),(573,9445732885817342558304),(574,9445723876418527690848),(575,15906676780),(576,136905170927718),(584,1139536612960788524),(586,141304358510688),(588,77075920911479124547272748),(589,136345952133145),(590,131407277252710),(591,1135037413930541101),(592,15638241382),(593,16712015974),(594,136904835899494),(596,140203773485158),(597,140203772993638),(598,1153058409174204518),(600,8117414157133615767596),(602,14765203589),(603,563000534916046868),(607,15369273446),(617,945856314500794245990709149798),(619,1058437182904361004),(620,1121526064956604518),(624,1067482317055287450),(625,103366643703852),(630,97318457319579),(634,17181909094),(636,855784545454309478),(637,1387138925356883993),(638,37782510828580774453911558),(639,129757741097004),(640,16980418662),(648,141303955857504),(653,262470491963644302907209203716),(656,9150440845656489754726),(657,1139547610493231257),(670,120960776052898),(671,141304359002208),(673,136903963091106),(678,140204444524640),(679,869295345544495252),(680,1044943977416269926),(689,1157564759124410465),(691,9445723872019474489440),(693,140754468438112),(694,49182774619263036936384360137422422022),(700,1026920780799680571),(701,1148557008569999456),(703,732889520465330721990134472710),(704,14499438098204019703812),(705,1825580282690812405835944039596036),(707,14966546529),(708,140754468831328),(709,403600492662010000414735384580),(713,3481897),(715,3547417),(717,1351139265396187178),(721,15369412710),(722,3350797),(724,136902151176288),(725,1932097568133750796),(727,15827855906080555753498),(730,3481969),(731,136904567070873),(734,3449113),(735,3514649),(736,12148031637),(738,140754200232038),(741,14647012061240331747334),(746,3449129),(748,3547433),(749,3219755),(751,125906699329684),(752,3416365),(753,13221798050),(754,3481901),(755,3547437),(757,292763115253399572),(761,3547445),(768,3383611),(770,3547451),(771,3383639),(779,3547457),(781,463904850171019300),(783,208922041360492),(785,13355991172),(786,1076464776895717551),(788,1711437685778554909),(789,4612235516962065096729),(790,140754199715942),(796,15302148228),(802,15839567974),(803,3514721),(806,3383655),(809,89070643478552),(811,162734633574436),(812,1153058406758015072),(814,238050777505821),(815,1153058409173270624),(819,1396149973036736550),(820,11437373172956055093273),(821,1396149973036736534),(822,1031424932129742981),(824,136904566833255),(825,1121526064956866662),(830,127558718529717),(831,3210026235240525307929),(838,14647012061241271173124),(844,16711614566),(845,175926222757905),(850,1139516821349032090),(854,9445881487010913771623),(856,1396172513025105942),(887,12986944727638819971089),(900,1121499673590669460),(935,1031427681110368419),(963,136354273919004),(965,1116997173541781558),(967,136904567390356),(969,292763116192956448),(971,1351173903703449636),(975,88520887705732),(997,175926223003703),(998,106389051204313617468227613),(1001,12618009843414642122777),(1006,3416373),(1008,208915598770235),(1009,3449141),(1012,169328482099220),(1013,169328750534692),(1014,15385147566806989709348),(1016,3383607),(1017,2398355982999265525792),(1018,463906499706937376),(1021,140754199961753),(1022,3416445),(1025,169328750534676),(1027,1441205211435089945),(1028,140754199945369),(1029,169328347856941),(1030,106390084249006641569308697),(1031,108210298332287598609088534),(1035,12482699315),(1038,10403119255),(1041,3137847),(1043,175926222757913),(1046,1860038329056813078),(1048,3383679),(1051,1139516820946329748),(1054,25569378412),(1057,136904768422041),(1058,136904768397465),(1066,911156513711635655143947747334),(1068,14966554779),(1074,1153058408301519029),(1076,1153060607593291957),(1077,140754468774108),(1078,105563988983872),(1081,15571132580),(1085,16644325508),(1088,1396172513494884374),(1092,1139547609419489464),(1095,16712007864),(1096,208915598639163),(1102,1148557009912398040),(1103,869297544769233046),(1106,12986944727088527310875),(1109,125908847100052),(1114,1153060607593242781),(1119,15705350341),(1120,9187505472237002457116),(1121,11585104753182225391642),(1125,208915598639155),(1128,176479871082532),(1131,169328347815956),(1132,208915733127276),(1133,14093884486098132590654),(1140,563009331411771447),(1141,562985691509088301),(1148,140754200338648),(1155,14966800539),(1159,26598323548540835505274888),(1162,169328482099236),(1166,1396146124611698710),(1168,1121500773102297238),(1171,1711436584387567645),(1174,169328482099245),(1176,103366643761215),(1178,1396172513494884405),(1179,208915733127260),(1190,3023145),(1191,824258248618221716),(1202,208915598770227),(1206,1121523865061089461),(1208,176480005619757),(1212,101167352037528),(1218,292763115857379348),(1221,136351589875861),(1222,292766414929133588),(1224,128656552230976),(1227,140754602672239),(1239,210015244214319),(1241,175926223003695),(1242,1441187618846138393),(1246,1261056276323049479),(1248,19864535045),(1262,175926222725137),(1264,973113960601628158516812464134),(1268,104465954168871),(1272,4685909891718796730393),(1275,68727664672813),(1279,14093884496544365551703),(1282,140754468831466),(1285,1058448727910678691),(1287,10330573015638689914885),(1292,1153058408301600951),(1296,4612235516959917588512),(1298,4612046342135866564640),(1304,1715901697953677334),(1305,16980574310),(1310,1148557009912447166),(1320,175928370536473),(1323,140754200338585),(1326,855785096552341656),(1329,27649753168),(1333,29058670654),(1336,175928370536465),(1338,140754200043703),(1341,9408681751338913300631),(1342,1067421837338091552),(1344,25502392427),(1346,209463475183641),(1347,12617996333166656479257),(1351,140754199961781),(1360,1153061708312830135),(1361,208915598680155),(1372,1153060608600219836),(1374,136350314766485),(1377,84628386433217747979804692),(1379,163418362088262686699541307398),(1383,16644915404),(1387,1067482317055295675),(1398,1878069770264682516),(1412,69827377815597),(1415,120960775856261),(1419,1153060609472676028),(1424,139104127590604),(1431,1148520721598955670),(1435,68727664918636),(1437,95668116070537),(1442,175926222970927),(1454,4686035973816061370404),(1457,16644481189),(1461,16712040677),(1462,175928370536477),(1464,828761848245592197),(1467,208915598639149),(1469,2031813),(1471,1715941285204648030),(1472,292768064196681748),(1473,70427898873302284353347732),(1474,1860056472005361702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2472781 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9541ec89970a11 0xd4c17e806902ce 0x1844528834b104e 0x9562f787e30b6a) (w 0x2cbc42c80a30939 0x183c07d834101ba 0x4b42ae8069104e 0x200c1328aa10672)) (q (w 0xabc1b881bf04aa 0x9ac1a385190a3a 0xbc052800b01c2 0x1a406281ce84ab) (w 0x2634307826501f6 0x11640c08a51130a 0xbc00580a504aa 0x5f441341cf8822))) (q (q (w 0x235c24c826482fb 0x9ac15a81c71006 0xd1c070802f0016 0x8a41d8857e838f) (w 0xb7c2668385037e 0x16d4308834b06a6 0x17bc3f185930bca 0x5f40348abd038e)) (q (w 0x1dfc35b87b909fa 0x2e20e3c0a5039e 0x101c07b800d0082 0x109c03483f50126) (w 0x6dc57680fb0b7a 0x29442f5860f0c22 0x9940c08985038e 0x2a8408b83ac8173)))) (q (q (q (w 0x10f421c83390682 0x116422883f5055e 0x3de0058347081a 0x10f408bc40b07e9) (w 0x1adc0be8069039f 0x9ac05c80f70efe 0x9940e3802f01c2 0x1a40e381ce8173)) (q (w 0x91207bc0b9015e 0x7320e7c181099a 0x28820e6c2bf078a 0xb0417e880711a2) (w 0x6dc0e684c3045a 0x69c0488099005a 0x12c409e84ed00f2 0x3841a3800d00c6))) (q (q (w 0xb641a180930302 0x2c13280af00d2 0x3dc0e381cf005e 0x1ff4465402d8172) (w 0x29443c980798c1e 0x18c53e8237036e 0xb640498217001a 0x11141d684270302)) (q (w 0x294403c82348123 0x60401684270122 0x2e4057806901ee 0x26f427e402d84ca) (w 0x183430882fb0b7a 0xfd42038a510302 0x71c5428891084e 0xbf43c54079805a))))) (q (q (q (q (w 0xffc15d88c3019a 0xecc21b841d0842 0x181c33a88910fc2 0x17a43f1863d0c02) (w 0xad43d381c5065a 0x101c206877f0d6e 0xd1c034843d07ea 0x9740e380e104d6)) (q (w 0x26d44ee80790a56 0x45a048c02d1366 0x71c05784b7084e 0x98204cc079005a) (w 0x1f840db87b90986 0x1f743fe840d0fd6 0x24421e860f07ea 0xb40e3809900d2))) (q (q (w 0x1e65bd802d80f2 0xe140ee894d03f5 0x241c0968a0b037e 0x11f41ec808f026e) (w 0xfc428c84850316 0x9ec01f83c9001a 0xdfc1f6840d0682 0x116445f8451055e)) (q (w 0x2c1a3826b01c2 0x23e016802f00f2 0x216405181d304c9 0xf2406e808f00d2) (w 0x9ec1a0803f07da 0x103401684ad117e 0x1e422c8451055e 0x9ac017800b002e)))) (q (q (q (w 0x1a2047c34701c2 0x1abc3bd817d0316 0x1464016838b08fa 0x1144157827b081a) (w 0x11641a380e104d6 0xfb4017800b00f2 0xb404780c3005a 0x7a40054079802e)) (q (w 0x1abc3bd84fc811f 0xb203cc01700f2 0x5e03c801706ea 0x1a2016c2170589) (w 0x1e600b810104e2 0x5c03c844710d5 0x3944bc87448123 0xad411882b103ba))) (q (q (w 0x2442b0877f0d6e 0x2c4070826b068e 0x1fc40df85eb0152 0xd4c30885d50c1a) (w 0xbc00580170202 0x992048c7b90302 0x2442b088b50fd6 0x1f740df8079088e)) (q (w 0x5c08083530c1e 0x1e60c0802f0016 0x9ec51e838b006d 0xfd41dd83ad0976) (w 0x235c13b80a500d2 0x227418981010876 0x14fc22882af081a 0xbc0058079002e)))))) (q (q (q (q (q (w 0xde1a380e104d6 0x2cba048cb0f0019 0x6d4048809514f6 0x7ec2cd81dd040a) (w 0xdc2f785930bca 0x3842068451055e 0x14fc2b5843b037e 0x40413581d70986)) (q (w 0x1e4017800b0626 0xde3dc8347002e 0xc4c01b857b1641 0xbc005801700f2) (w 0x63c0a9800a802f 0x51c1324037802e 0x1e600b80370dba 0x28415e805d0415))) (q (q (w 0xc842e581bb0bb6 0xb344d9826f04da 0x17cc02ec14314e2 0x19bc33d86010c2e) (w 0x99412e852b00f2 0xdc36e86cf0d16 0xe40064079802e 0xadc04981610073)) (q (w 0xd1c04182d300f2 0x1e600b80370dba 0x3f4233850f13ed 0x1b7426682450002) (w 0x600b8079006e 0x97403cc52b01b1 0x116432f408384ca 0x140dc82ae8123)))) (q (q (q (w 0x9ac048840d08a2 0x2c0008459068e 0x198a002c017031e 0x13a408e8505010e) (w 0xabc3568aa1051e 0x13342068451095a 0xdc36e826b000a 0x2c0008459068e)) (q (w 0x4da002c017031e 0x48401f818b00c2 0x16c1f883410236 0x10f4117800d05be) (w 0x68c3648459081a 0x97429580d90002 0x14132807300d2 0x1b3c01b86dd0d16))) (q (q (w 0x197c00b818f0016 0x63c005800108b2 0x15340054001802e 0x19ca002c017031e) (w 0x141426184d906de 0x199c0ee847709d2 0x184c3f885b5007a 0x1ce17f834b0c1a)) (q (w 0x99444884270f1d 0x17400240918176 0xbec300852b04ba 0x185c2f985d9006a) (w 0x4048866f0cf6 0xde43a3403584ca 0x401b8073006a 0xde4000403584ca))))) (q (q (q (q (w 0x27c563823a80bb 0x1754144828b03be 0x2e0430686110fe2 0x1743a382ff0696) (w 0x97408e801704d6 0x1e0435d803504ca 0x99412e8079006e 0x24b43a34035806a)) (q (w 0x133420f405d806e 0x1763ee87fd00ba 0xc40ae813109c1 0x295c5b588731156) (w 0x183c1a582fd095e 0xd405d841500ba 0x5c0c7800b0002 0x174049803880bb))) (q (q (w 0xd400083470176 0x112a01ac00106f2 0x17ac05283f50782 0xdd44398487036e) (w 0xd4034817b006e 0x420d84af000a 0x1084265814a8003 0x5446187e10516)) (q (w 0x1fc412d82ff0a56 0x1f8c33a85e90c02 0xc0c24005922a 0x8a43c98309010a) (w 0x179412d80170696 0x18445a286750bde 0x3b2001c9150fc6 0xf9400c40358026)))) (q (q (q (w 0x661768018806f 0xb9a01cc413017d 0x5c043405d80b6 0x1e62b4800a80e7) (w 0x2a042c5610015 0xce400540878aca 0x24e2aa800a8123 0x2a04ac32f0015)) (q (w 0x12ac00540998652 0x28e19f800a813f 0x2a05cc3310015 0xcf400540bb8666) (w 0x37619d800a817f 0x2a072c4f70015 0x116400540ed8952 0x40624a800a81ef))) (q (q (w 0x2a08bc45b0015 0x157400541218ab6 0x4c62ac800a825b 0x158a005c55f0015) (w 0x4a403441378a96 0x45608a80688253 0x1a2095c12b00d1 0x194034413d888a)) (q (w 0x51e170806880cb 0x1a20a9c2e900d1 0xb3c034415d85de 0x5f6223806882c3) (w 0x1a20c0c19500d1 0x66403441858326 0x49e09380688317 0x1a2062c0c500d1))))))) (q (q (q (q (q (q (w 0x18c03440b7816e 0x4ce099806880c7 0x1a2030c06100d1 0x61c03441898312) (w 0x4e609c8068830f 0x1a209dc13b00d1 0x47408c4069826a 0x4d608e82f88233)) (q (w 0xbda0c9c11d0895 0x4741474195823a 0x13405b8108823b 0x17427f886c816f) (w 0x11d447c405d852e 0x1044439803307ea 0x104414884af06ea 0x64a0ccc4af06ea))) (q (q (w 0x21cc01983f50782 0xdd4257819916d6 0x151a0c9c4110532 0x161c005419982fa) (w 0x6e6048800a834f 0x12944b6822300a1 0x15e02b84110ed6 0x15c0468193018d)) (q (w 0x45416240578ed6 0x7402183f4811b 0x71e0488120838b 0xb220e6c4e909de) (w 0x64c3b541cf878e 0xfc4257848a8327 0x7da0e9c0330ed6 0x3426b8055049e)))) (q (q (q (w 0x1dac14b837d055a 0x15c38e873502b2 0x1daa02ac76b06f2 0x1daa02ac0550ce2) (w 0x64c09e41d7917e 0x10440eb83f51322 0x1daa02ac05503a6 0x314006419386ea)) (q (w 0xcc01d876a83af 0x1540c9841107ea 0x83411e85068067 0x8941cd85dd07b2) (w 0x44010825f0d1a 0x17cc2f381d51016 0x1fb433d81af0cb6 0x14ec2598481002a))) (q (q (w 0x130c01884bb036e 0x1dac322803b00ba 0x10443b0869f03a6 0x4bc3b880570e3a) (w 0x109c02a84a30326 0x863b780118066 0x1a2019c0610275 0x54c0cc40558236)) (q (w 0x17604a812080af 0xfa034c0950259 0x482097c0bb0172 0xb5414141938146) (w 0x74e063827e8333 0xb6c1b183010305 0x4140a683fc8307 0x75610882c0820b))))) (q (q (q (q (w 0x7a604a810106d5 0x18e2105c1ab0f75 0x752106c13f00c6 0x4c3dc40dd81ba) (w 0x59c5c1811283ab 0xd5a114ca25044e 0x4240ec8b3b0146 0x28c10340b7816e)) (q (w 0x61407c803f0726 0x10c411483d9016e 0x68c3a0815704d2 0x63c012841b108a) (w 0x640ea828101c2 0xaac13f815d0f76 0x9ac4608265018e 0x2dc09983f4804b))) (q (q (w 0x55c1ab85e30836 0x9417e82ff0e82 0x75414080e1031e 0x99406382ab04fe) (w 0xa4a012c26b1182 0x943dc40b780ea 0x9431586d6804b 0x3e629581d5099a)) (q (w 0x103407b88650af1 0x1ee4017802501f2 0xbf412484a281f3 0x3dc0d885190f46) (w 0xbc3dc8043081a 0xe5a099c1b70e82 0x17142518093035e 0x81416085430822)))) (q (q (q (w 0x17842ea82250cae 0x82c3078611084e 0x1d040db813314a2 0x99416a87090506) (w 0x31c29984cd01f2 0xbc0ea80250dae 0x5f40e440258f72 0xd1c01287bb02ba)) (q (w 0x24e0488294804b 0x1ee414f83570745 0x4ce042880881f3 0x179c1128205039d) (w 0x65426683c30cf6 0x9fc0db81330f76 0x3e431c80bd16e2 0xd3c17e892101b6))) (q (q (w 0x941a3801902f6 0x1ee414f81d5005e 0xf0c07187ba817b 0x6405e860f0ffa) (w 0x1ee414f802503aa 0x1eec0428a8e817b 0x7543dc802f0786 0x3dc22840f9804a)) (q (w 0xd4c30787fd01f2 0x9405e86d702e6 0x2f63dc829f005e 0x3e61e1865d0cf5) (w 0xaac00c80e30f76 0x38e0ea87b9004a 0x13a409082fd08c9 0x16d43dd84cd06ee)))))) (q (q (q (q (q (w 0x3540b983530c26 0x117416e81308267 0xb5c1a6819b017e 0x1d0433f82650266) (w 0x75407186d7017a 0x1eea05ec02f004a 0x2fe04280f70786 0x1ff405f80bd0f45)) (q (w 0x1b5c0b983530c1e 0x1ee4017802501c6 0xfcc444402583aa 0x20dc012876b0552) (w 0x1dac2b782a910d2 0x1e428e40bd804a 0x104434c850509de 0xaa41e186770b6a))) (q (q (w 0x4c26680250ed6 0x74a009c0bd0f76 0x1dac1548013028e 0x1dac15485a9004a) (w 0xcac0de4013804a 0x9603581890316 0x4fa035c21b0f45 0x482032c13d00ca)) (q (w 0x2f601f809f813e 0x1ee205fc4c3063d 0x2b0c3d140138026 0x4c0ac872881c7) (w 0x104450c874109ea 0x4ce4f887a28263 0x1ee450281310849 0x55c212817682af)))) (q (q (q (w 0x55c09887b882af 0x38e05780e28263 0x4c6098856f0f71 0x1ee4017808500ed) (w 0x60a03bc1310ed6 0x4c43b5802f010a 0xf431641578f72 0x18343f881570eae)) (q (w 0x1dc3fd874116da 0x5c36b87b9010a 0x1dac01780130e52 0xfd201ec2e50262) (w 0x1de1de83b901be 0x48417e861b03e1 0x162403b839f0976 0x106401783070876))) (q (q (w 0x1bc0df874104b6 0x5c36b87b90032 0x1dac01e80130e52 0xee41cd40198262) (w 0xbc042812280df 0x175432b862c80ef 0x6fc3fd87410c22 0x1ca400b86d7007a)) (q (w 0xbc3dc80850026 0x1d5a01ec1310ed6 0x2db41a5807705fe 0x1b5c3fd8741007a) (w 0x2140098729002e 0x1dac00c87b9005e 0x45c19540198262 0xf604c812d06d2))))) (q (q (q (q (w 0x13bc0f38b8514c5 0x11ec1ec844d09ea 0xf4206804308fa 0x1dac0ce83df0e82) (w 0x18c006403d86a2 0x10c00e813f09c6 0x5c36b819706a2 0x1ee40098729007a)) (q (w 0x10c08d8032807b 0x4bc08380ac80c7 0x14ac17e816300c6 0x643dd80130e52) (w 0x11ec0a283df0e82 0x1d5c206819d0086 0xa1c411825280c7 0x18c1b4832b022e))) (q (q (w 0x10c36b847b089a 0xf7c3a082eb081a 0x18e3ab8145033a 0x71423e838b0a31) (w 0x1b5c0cb84190086 0xf4031876b002e 0xf63dc80130e52 0xf407b851102dd)) (q (w 0xd44106403d8f72 0x1de062863880c7 0x454016406380c6 0x18c09e832b075a) (w 0xb63b5814506d2 0x62c0c480dd007d 0x51404c8457005a 0xbc43b540ad8ed6)))) (q (q (q (w 0x1dac0a28054818b 0x17a4085803280ab 0x29425b8803084e 0x2ec097806100aa) (w 0x1d5c295825d05fa 0x1eec0098729015a 0xce3b581450032 0x35421383bf0d61)) (q (w 0xeb43d1813901da 0x194090812d02be 0x643dd80130e52 0xda419580ad0eae) (w 0x17a02ac76b028a 0x16ac2d282030036 0x2a041d0836d008e 0x1fc42c986750622))) (q (q (w 0x17a42f885ef0fc6 0x12dc401842f0852 0xcac0a08055014a 0xf7c3a0803306d2) (w 0x51401e877b0d5e 0x1ca405687570ed6 0x1b5c00c87bb0026 0xf200dc7b9018a)) (q (w 0x62c0978189011e 0x1ee200dc76b0036 0x6e3b5801b00f2 0xf417e80b50f45) (w 0x84c04640338036 0x5141b4802d0656 0xcc3a0402d8ed6 0x31436b814507be)))))))) (q (q (q (q (q (q (q (w 0xb63dc876b005a 0xf7c02ac1330e81 0x6c3b58145007a 0xb43ab80c50dae) (w 0x1044159402d8f72 0x4a409382330362 0x8441b282c50256 0x6040a2801300e2)) (q (w 0x62c0c4803f0656 0x9202fc76b005a 0xf402a81450546 0xb40c086d70036) (w 0x1ee402f87570ed6 0xbac01986d6805b 0xeb410b82210ed6 0x1dc3b5814500ca))) (q (q (w 0xeb410b83050e82 0x5140f68063027a 0xf400c81370ed6 0x4da019c02d0036) (w 0x49c11981b10822 0x844162812b0252 0xd840c58189007e 0xf400c803306b6)) (q (w 0xb400d876b028a 0xaf445285828067 0x41400383dd02fe 0x191c0a689af0376) (w 0x12cc30088310be6 0x19ec33c80a90162 0x12dc00a83ad0cde 0x1dec35784271122)))) (q (q (q (w 0x97400d8525007a 0x4c39480330eae 0xbac36b80190f76 0xa8c11540078ed6) (w 0x1e8c40e89f10e82 0x1c09f813900c2 0x6c0a2803d00ca 0xbac36b80330eae)) (q (w 0x14c09d40078ed6 0xa8c040809714ba 0x26bc54087410742 0x20c433a80e7029a) (w 0x109c21784290c02 0x12dc2f485f10fc6 0x1b5c00380a51006 0xf43bd86af05d6))) (q (q (w 0x97400d876b028a 0x4c39480330eae 0xb2003c0190f76 0xf400d8007026e) (w 0x3ac3a040078032 0xd7c36b87a313e2 0x1c0c0876b06b6 0xf401680330eae)) (q (w 0x2fa003c01b0ed6 0x24c40c8824701da 0x1eec152874104b6 0xeb410b83510032) (w 0x1ca400380170dae 0xf6a00dc4270026 0x6c08181550122 0x7b41d68063042e))))) (q (q (q (q (w 0x105400e835100ca 0x1ca400380170dae 0x52c335401b8026 0x1fc430084cb1546) (w 0x29ac30688e90cf6 0xa943a082ff0f96 0x5c36b803d0ef6 0x4c394825d000e)) (q (w 0xb600c87bb0a56 0xc8405085db08bd 0x29c40f189b30376 0x12cc30086170286) (w 0x541d6866f0cf6 0x109c09e8891096e 0x1c01e877b0d5e 0x14ac009872904ba))) (q (q (w 0x5600c87bb0eae 0x42400a838d07e9 0x6c3ab802d1086 0x5c36b801d082a) (w 0x6e0098729000e 0x61c01f835101b9 0x5c36b801b030a 0xce0098729000e)) (q (w 0x6dc31c81dd021d 0xbfc00280230fe6 0x1eec3bd874100ce 0x1b5c00e83f50032) (w 0x4c3948007002e 0x28c312800a800b 0x105400a845d000a 0xfc0198757005a)))) (q (q (q (w 0x6c0b38185030e 0x1c00b86d7007a 0xbc3dc80130e52 0x6fc0014005800e) (w 0x1ca43bd86af099a 0x1400c87bb0026 0x1e3a082f10ed6 0x2e04c81610581)) (q (w 0x1ca43dc815909e9 0x1dac3dc80790026 0x1400386d7002e 0x1e3a080130e52) (w 0x96c00c82c70f75 0x1400987290e82 0x3dc3fd4007800e 0x1dac00b86d70f72))) (q (q (w 0x5600380130e52 0x5408086590f71 0x11740dc4015800e 0x24c59b80db09d2) (w 0x49407e87570a1e 0x643dd82a5099a 0x140df8015000e 0x4c39480170dae)) (q (w 0x1e453a40158f72 0x1ee400a876b000e 0x1a6200dc16f002b 0x5400382a31612) (w 0x6c00280190f76 0x183c0b540058f72 0x1e04481f50fc6 0x1eec3bd86af0e82)))))) (q (q (q (q (q (w 0x1400987290032 0xdc36b40158ed6 0x1ee40098729002e 0x1ac200ac76b002a) (w 0x1fc400dc4f5072a 0xbac36b84fb0bd2 0x40400280130e52 0x8e3dc8741002a)) (q (w 0x5401181010cb1 0x24414940158f72 0x17dc00d86d68047 0x1abc28881f505d6) (w 0x1400987290ef6 0x540b780190f76 0x1ee41eb87410f72 0x5600a802f0ed6))) (q (q (w 0x543b586af0689 0x1ca400c87bb000a 0xbac00dc77b0026 0xbac07186d6805b) (w 0x1abc3a081f50b76 0x5400987290ef6 0x6c00c87bb000a 0x1ee400d807914ea)) (q (w 0xb403586d68027 0x643dd80150026 0x7f2002c7b9000a 0x3940c9401393d2) (w 0x2dc1644015807e 0x661e381c70122 0x2a00dc2a10049 0x45c0b240258f2e)))) (q (q (q (w 0x4d40658018805b 0xa8404a836b06ce 0x19a200cc1010342 0xce17e8099102e) (w 0x159a01bc3e3079d 0x3b4090403d87c6 0x156043805680a7 0x99202bc14707a5)) (q (w 0x1d40dc405f824a 0x1e427a406188ba 0x1e404387c480c7 0x6e0a2801a80cf) (w 0x1012013c087004d 0x32c1b5406b853a 0xbe017802080e3 0x1203ac2a30d31))) (q (q (w 0x31c0a380778bbe 0x226063807680f3 0x23611c85a30009 0x12047c37d0009) (w 0x12bc0024093854e 0x2861ba8004812f 0x12051c48d0009 0xdec00240a986fe)) (q (w 0x2de1c38004815b 0x1205dc1cb0009 0x1d3c00240bf874a 0x32e2118004818b) (w 0x1206ec5010009 0xf4400240df8922 0x146028800481c7 0x12004c0090009))))) (q (q (q (q (w 0x9cc002403b8076 0x39e16f800481cb 0x12075c4d90009 0x12fc00240f79156) (w 0x41625080048207 0x12083c5b70009 0x1e3c00241098cda 0x43e33e80048217)) (q (w 0x1208ac3270009 0x1914002411b9572 0x49e18580048247 0x12094c16d0009) (w 0xc4002412b8ce6 0x16e02d80048063 0x12098c47f0009 0x7fc002413389fe))) (q (q (w 0x4e61118004826b 0x1209dc1d10009 0xae4002413f8412 0x600080048287) (w 0x120a3c2ad0009 0x2ec00640058712 0x2ee06081090a9e 0x28a084c4d70759)) (q (w 0x52e06183ad016e 0x142079c4a301e5 0x211407984a30272 0x43c4b640f38946) (w 0x32079c4a301e6 0x4ec43d41398276 0x40c0db8b5d00b6 0x1f143a2808d04b6)))) (q (q (q (w 0x28c05f83ac829b 0x16c3118550817f 0xe043e9413b8276 0x35448e81dd061e) (w 0x181c3f881050f4e 0x6dc36d89150bd2 0x1dba0aac08d0206 0x1d1200bc6db002e)) (q (w 0x41409d415582aa 0x4068413b8206 0xeda008c0110003 0x48c082840b00de) (w 0x14c10180410142 0x1fc42c987a70066 0x245408085e90bde 0x6dc3a280170db6))) (q (q (w 0x55409d808d029a 0x32019c5330206 0xc1c002406f81be 0xb8c08d8b1681bf) (w 0x1622033c7c500ce 0x1f1208dc3af060e 0x422019c0331466 0x32e06581ef00b6)) (q (w 0x1412084c1350245 0x97c058823103d6 0x16d413683e704ea 0x19ec33b85f30bb2) (w 0x1adc09184c311b2 0x1b6c0848285037e 0x2c6019808d0f8a 0x4261f6808f0145))))))) (q (q (q (q (q (q (w 0x15220aac1b70145 0x2c20a9c17d02a6 0x32058c77f1466 0x4c4065c1330196) (w 0x2de05b83ac82af 0xa4045819d08f9 0xeb424f80f70772 0x32a0afc1030816)) (q (w 0x1382065c033026a 0x92076c0ed034e 0x6fc2f985e704ee 0x2c2018396804b) (w 0x19ec28283c309d2 0x41407680250cc6 0x48c261812504ca 0x48a005c1bf012a))) (q (q (w 0x2c080805302be 0x1b6c00b80950196 0xcc046826b0f8a 0x42a005ca330162) (w 0xec0db80e9014a 0x3441db849f015a 0xd6456b402581e6 0x44012888f06ba)) (q (w 0x42012c4a301e6 0x992019c0f30706 0x17cc0cf84f5004a 0xcc29285370cf6) (w 0x3440a181230986 0x44031800b01e6 0x194a012c00b01e6 0x3ac015802500b6)))) (q (q (q (w 0x6dc5ae800b0256 0x344364825b01d6 0x4403a80250dba 0x4c2015c00b01e6) (w 0x1b74292802b01b2 0x1d401286c904b6 0x2c07980d10022 0x2c079801100c6)) (q (w 0x2c2b784f4804b 0x43c28c402b804a 0xac0178011010a 0x2e00584a3004a) (w 0x6e09b86290035 0x41408184d30271 0xa8400d866f1062 0x1f140a6800b0a4a))) (q (q (w 0x12c09f887a8037 0x53400d840f0342 0x13c1cd401b8016 0x284012c413020a) (w 0x149400589f707b2 0x83c0a687c50036 0x39407680308037 0x4140818113036e)) (q (w 0x2c05084130246 0x6c07e876f0132 0x1f14046874504b6 0x24b4046402b8276) (w 0xce475876e8063 0x110433d85f30061 0x1f143a2802b04ca 0xdc01f402b8276))))) (q (q (q (q (w 0x4b404f8117075a 0x4040d0809900a6 0xa018c00b081e 0x1d1426681bf000e) (w 0x8435b877f0f8a 0xac09d801b0062 0x45c05e4003811a 0x103c01e847b025e)) (q (w 0x187c00581a10202 0x6dc18687e30cea 0x1f1409181030986 0x6c0158003011a) (w 0x1d140198264800f 0x1f1400380030276 0x1e15085208007 0x2c00381350265))) (q (q (w 0xae001801b012a 0x227c06d806102b5 0x25400582a10046 0x27dc1ec80248047) (w 0x994003852b0152 0xac01180950016 0x1e3e2801b0006 0x7140a180bb0031)) (q (w 0x103c08080530186 0x6c0058095000e 0x2dc09940078006 0x55c0014023828e) (w 0x87406d84f8804b 0x11e4029812d08ba 0xc00d800b0122 0x1f12015c025000e)))) (q (q (q (w 0x94046802b0106 0x70c33d89648057 0xc60df84cd00e6 0x1a6c1188141047d) (w 0x183c2e983c70696 0xc408e81f50586 0x6fc09282650122 0xac35b877f0f8a)) (q (w 0x94046826b0042 0x6c0018285000e 0x1620b80048007 0x42001c0dd0005) (w 0xc25182eb108a 0x6ec0fd40038016 0x36c016400783be 0x32005c32b0232))) (q (q (w 0x51c006401b8046 0x1f74496801a8047 0x1e9c06a86b10bee 0x56409f40258006) (w 0x1b6c11c8745004a 0xc8c1ed40258006 0x58418181da8057 0x6fc02f83230006)) (q (w 0x4fa00dc01b005b 0x1f1411c801b005a 0x2fa00dc079004a 0x740328025811e) (w 0x6c0c081450142 0x4e0208012805b 0xe4c15080950bb2 0x14ec1ec87450cf6)))))) (q (q (q (q (q (w 0x2c24266822702b2 0x2840898431037e 0x8e401680030826 0x6c02b801b0f8a) (w 0x4fc0eb83f48037 0xb6050840b0086 0xf841f180150759 0x10c23d847d022e)) (q (w 0x4040ac87450816 0x1f1411c802d1612 0x56001801b033a 0x102c02180c701ed) (w 0x5600d8015005b 0x5400dc43100a1 0x5600a82eb0006 0x227c0d9835d00d1))) (q (q (w 0x3c40680cd089a 0x12dc2dd864304ca 0x254057843301f6 0x86c0a487450006) (w 0x8e43d381750812 0x3e3e280150db6 0xce49382631461 0xde04e845710f5)) (q (w 0x3d440684f102a1 0x191c4078881051a 0x19e43f8864d0b2e 0xdc5bb866f0cf6) (w 0x1dfc21982cb0132 0xde00181e702ea 0x102401b803304c9 0x1dfc05380d503ce)))) (q (q (q (w 0x2152019c0030d6e 0x191c3e6880d08aa 0x133433b86790b6a 0x5d43bf86b70786) (w 0xcc3a2806b0812 0x543d380030db6 0x802007c7c5001e 0x79c00389c10136)) (q (w 0x1ac437780d70006 0x7d42fb85d30c86 0xc82003c0030866 0x19ec2f989e102f2) (w 0xbd424b850d0a72 0x53c06b83f707f2 0x193c32186b1126a 0x10cc0fa80070bee))) (q (q (w 0x1d14001825b03ce 0x8e43bf86b701c2 0x24dc2298b7e800f 0xce00184330a4a) (w 0x28c099805b10f5 0xe4a01bc1350142 0x19ec1ec85d90026 0xdc0df83c3044e)) (q (w 0x1c1508033012a 0x8e421980a10826 0x3c00a87a70126 0x39a003c0030862) (w 0x3dc00680a511ae 0x3e20980a1096a 0xa003c0070f89 0xbac00380138036))))) (q (q (q (q (w 0x47c0154007800e 0x235c56782650e8a 0x12dc33d85f30fd2 0x4a4567401b8a72) (w 0xce41e8b768057 0xf841d68b09028d 0x3dc045801f0726 0xee001840b0142)) (q (w 0x8e400d80af0db5 0x149401d84270872 0xc2188007002a 0xf8412581208077) (w 0x1b41c980a3025e 0x3dc045801f0052 0x40420580a1002a 0x4fc011401f800e))) (q (q (w 0x9bc3f1867516ee 0x2bc567801b0a1e 0x109c21c82390db6 0x1c00a803b003e) (w 0x4fa00dc0030862 0x102c00d853d1612 0xca00fc003000e 0x10e4277802b099a)) (q (w 0x6c050801f084e 0x7da00fc003000e 0x6d402e81210172 0x8e00184bd0976) (w 0x9f41c9879f08f9 0x2406480a30046 0x102c05080f70a7a 0xd5409040238202)))) (q (q (q (w 0x2405182810976 0x2b3c1f780a100ee 0x7c08080230872 0xc00384310036) (w 0xc58480368013 0x7a4192800a8037 0x68415080950032 0x4fc01c800c8017)) (q (w 0x174c3588231019a 0x6600181e70bee 0x24b4136813502a9 0x1d1412d80190fba) (w 0x1c0d080a10016 0x54004801b0472 0x263e280090126 0x1c00480970481))) (q (q (w 0xb942dc821e800f 0x1d140f3815904b2 0x1c3d386db0472 0xebc0a940098006) (w 0x5c4298831c8017 0x236c4ff81e501a6 0x20c412c882d0b2e 0x114c27786410c96)) (q (w 0x9da00ac0030812 0x109c07f81270bd2 0x2bc00a81f908e2 0x114c204800b02ea) (w 0x1dfc3d386db0472 0xd1c00482850d6e 0xe42004c003000e 0x794133400b837e))))))))) (q (q (q (q (q (q (w 0x9940788231035a 0x11402385bf0b26 0x17a42f885ef0d4a 0x6fc13b8587121e) (w 0x2c3a2809500d2 0x5d405787a70812 0x21c3bf86db0472 0x1c0048055004e)) (q (w 0x102410a40098006 0x174418d83190ada 0x1e9c12c80b50b72 0x19c3bf86b703ce) (w 0x2240ba807f0a66 0x2e001800705c6 0xa6c12b80c51315 0x1c171800b0e8a))) (q (q (w 0x1a004c0090db6 0x260048005800a 0x2e00e817d07e9 0xc15082d103e5) (w 0x11740c68070802b 0x21c013809500d2 0x28c0ac808e8033 0xc00380a1075e)) (q (w 0x1ba00dc2390e8a 0x7e05083af0266 0xe8421581110b5d 0xf740868317062a) (w 0x1642828509098e 0x18142f385b5003e 0x27fc34486870d0a 0x994229825d0a62)))) (q (q (q (w 0x104c00580150f4e 0x1adc00480070142 0x13bc00d82390efe 0x6c15080190006) (w 0x240498009000e 0x148c0284005800a 0x140038431012e 0x2d8c4a740058006)) (q (w 0x260638198800f 0xba005c15d0111 0x140104015800a 0x284094814a8033) (w 0x5c11c401b853a 0x600280190002 0x118c54340178036 0x181c2da838510aa))) (q (q (w 0x6ac30686130852 0x1dfc35b87a714a2 0x2c3e28017099a 0x2e00180190002) (w 0x1f1400083af0229 0x294430787fd0786 0x4c00c80170016 0x1b6a005c0130936)) (q (w 0x2e005801b8026 0x13ac29e842d0b15 0x187c21a853b141e 0x16f42da82150a0a) (w 0x184430987a70ffa 0x5cc41384cd0c1e 0x2c000802d0816 0x1dfc35b8019002e))))) (q (q (q (q (w 0x8600d80130006 0x3dc413842712e1 0x101c0008017005a 0x8e00580190042) (w 0x146c02080cf01dd 0x14141ec84eb0726 0x1e9c21881c1070a 0x6a405284070142)) (q (w 0x16f43bf86b70b82 0x184c2da86110baa 0x2ddc21684cd086a 0x5cc1a9860f0ffa) (w 0x31c01080170032 0x4c00180010046 0x46c3e240018036 0x4c0058001002a))) (q (q (w 0x92005c0e10003 0x28420980f7027a 0x73413240138002 0x4942878b370e8a) (w 0x6fc07e84cd02b2 0xc3b7853308f2 0xd140094015800a 0x1adc3b78239002a)) (q (w 0x1fa2009c0050efe 0x94400e40158692 0x8e43b78013014a 0x22009c001000a) (w 0x1dbc0d1826516c6 0x2004c0050006 0x3e40044007800e 0x1dbc01a80070e8a)))) (q (q (q (w 0x1400080130182 0x408380108027 0x104c07b4011800a 0x7c3e240178002) (w 0x5a00cc0110026 0x440098787003a 0x110c179401b8002 0x104c00780810862)) (q (w 0x4c3e280490142 0x1f740bd82b10082 0x7842c0859d0c1e 0x2db430885d50462) (w 0xcdc05980ab0d6e 0x8e400d876f0032 0x400180110efe 0x1f12005c0050016))) (q (q (w 0x1da007c0110026 0x1d143fa826505ae 0x3c3b7817b000e 0x4400580c10036) (w 0x2e00080050006 0x93403d83c709c1 0xda007ca0b03ee 0x127c1fa40138022)) (q (w 0x4005840f0186 0x1d140ac80128033 0x4e00180110472 0x4409a8109002d) (w 0x14141218278802f 0x196c1a583530d36 0xc409281f50c1e 0xa1400b81bf099a)))))) (q (q (q (w 0x1adc017800b0026 0x443e2876f0efe 0x692009c0050472 0x6fc118807d03ca) (w 0xd4c0738169099a 0x174c1f8869b0696 0xcd400a81f50c1e 0x1f1400980a5003a)) (q (w 0x8e43bf86b7005e 0x400180110ede 0x2c06f4013800a 0xe4a00ac005005e) (w 0xfb411383d9009a 0x103c071800d084e 0x1f1400980350016 0x42188011002a))) (q (q (w 0x864061400b8006 0x1dbc0d182650146 0x2d8c06080070e8a 0x2c00880150026) (w 0x3600280010006 0x2c006800f0031 0x994004803516c6 0x1c3a2876f0346)) (w 0x5400980110182 0x280010006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h24 h28 h30 h50 h52 h56 h58 h59 h60 h64 h73 h100 h105 h107 h109
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u84 := (R u20 Z970 20)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2472781 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R (R Z2194 u41 41) u59 59),Z3589⟩,⟨Z334,(R (R Z1338 u89 89) u122 122),(R u57 Z2503 57),Z3882⟩,⟨Z594,Z1555,(R u56 Z2862 56),Z4000⟩,⟨Z777,Z1765,Z3319,Z4099⟩⟩,⟨⟨(R u65 Z64 65),Z1076,(R u37 Z2285 37),Z3661⟩,⟨(R u1 Z392 1),Z1426,(R (R Z2641 u113 113) u123 123),Z3910⟩,⟨(R Z675 u30 30),Z1579,(R Z3103 u123 123),Z4023⟩,⟨Z803,(R u37 Z1879 37),Z3373,(R Z4140 u107 107)⟩⟩,⟨⟨Z141,(R u7 Z1148 7),Z2371,Z3758⟩,⟨(R u106 Z482 106),(R (R Z1495 u89 89) u125 125),(R (R Z2748 u113 113) u125 125),Z3938⟩,⟨Z705,Z1598,Z3200,(R Z4044 u50 50)⟩,⟨(R u20 Z876 20),(R u101 Z1939 101),Z3439,Z4160⟩⟩,⟨⟨Z287,(R u57 Z1245 57),Z2435,Z3830⟩,⟨Z546,Z1538,(R Z2801 u120 120),Z3961⟩,⟨(R u71 Z748 71),Z1652,Z3291,Z4065⟩,⟨(R u20 Z921 20),(R u100 Z2048 100),Z3528,(R u20 Z921 20)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1028,Z2230,Z3611⟩,⟨(R u7 Z343 7),(R (R Z1363 u28 28) u59 59),(R (R Z2589 u113 113) u122 122),Z3886⟩,⟨Z598,Z1559,(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64),Z4007⟩,⟨Z787,(R u100 Z1850 100),Z3325,Z4118⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1102 u24 24) u30 30),Z2332,Z3670⟩,⟨Z443,Z1433,Z2675,(R Z3923 u107 107)⟩,⟨Z680,Z1583,(R u57 Z3111 57),(R Z4028 u50 50)⟩,⟨Z811,(R u101 Z1892 101),Z3384,(R Z4145 u107 107)⟩⟩,⟨⟨(R Z163 u36 36),(R u71 Z1169 71),Z2375,Z3763⟩,⟨(R u106 Z486 106),(R (R Z1499 u89 89) u125 125),Z2762,Z3943⟩,⟨(R u7 Z714 7),(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R Z3209 u122 122) u125 125),Z4049⟩,⟨Z897,(R u37 (R u7 Z1962 7) 37),Z3458,Z4167⟩⟩,⟨⟨(R u7 Z306 7),(R u57 Z1253 57),Z2453,Z3861⟩,⟨Z559,Z1542,Z2806,Z3965⟩,⟨Z761,Z1656,Z3297,Z4072⟩,⟨Z935,(R u106 (R u105 Z2145 105) 106),Z3563,Z935⟩⟩⟩,⟨⟨⟨Z35,Z1051,(R u106 (R u100 Z2263 100) 106),Z3616⟩,⟨(R u71 Z365 71),Z1372,Z2594,Z3901⟩,⟨Z609,Z1564,(R u57 Z2927 57),Z4012⟩,⟨Z794,(R u100 Z1865 100),Z3333,Z4122⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1121,Z2344,Z3721⟩,⟨Z454,(R Z1442 u84 84),(R (R Z2695 u84 84) u120 120),(R Z3928 u50 50)⟩,⟨Z688,Z1588,(R u57 Z3118 57),Z4033⟩,⟨(R u65 Z843 65),(R u37 Z1909 37),Z3390,(R Z4150 u60 60)⟩⟩,⟨⟨(R Z188 u84 84),(R u71 Z1175 71),Z2385,Z3787⟩,⟨Z499,Z1530,Z2773,Z3949⟩,⟨(R u7 Z725 7),(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R Z3234 u59 59) u64 64),Z4055⟩,⟨Z909,(R u101 (R u71 Z1988 71) 101),Z3508,Z909⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1312 u28 28) u58 58),(R Z2460 u64 64),Z3874⟩,⟨(R Z569 u28 28),Z1546,(R u56 Z2813 56),(R Z3972 u107 107)⟩,⟨Z769,(R u37 (R u1 Z1678 1) 37),Z3306,Z4077⟩,⟨Z961,(R u106 (R u105 Z2152 105) 106),Z3569,Z961⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1067,Z2268,Z3620⟩,⟨(R u71 Z369 71),(R (R Z1393 u89 89) u123 123),(R (R Z2619 u52 52) u59 59),Z3906⟩,⟨(R (R (R Z650 u69 69) u73 73) u109 109),Z1571,(R (R Z3099 u122 122) u123 123),Z4017⟩,⟨Z798,(R u100 Z1869 100),Z3341,Z4128⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1128,(R u106 Z2366 106),Z3739⟩,⟨Z478,(R Z1469 u30 30),(R u37 Z2719 37),(R Z3934 u60 60)⟩,⟨Z701,Z1592,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4039⟩,⟨(R u20 Z865 20),(R u101 Z1934 101),Z3432,(R (R Z4155 u50 50) u60 60)⟩⟩,⟨⟨Z267,(R (R Z1233 u84 84) u120 120),Z2394,Z3826⟩,⟨Z512,Z1534,Z2796,Z3955⟩,⟨(R u71 Z740 71),Z1639,(R (R Z3258 u123 123) u125 125),Z4060⟩,⟨(R Z913 u84 84),Z2011,Z3515,(R Z913 u84 84)⟩⟩,⟨⟨(R u71 Z327 71),Z1328,Z2483,Z3878⟩,⟨Z577,Z1551,Z2850,(R Z3977 u60 60)⟩,⟨Z773,(R u100 Z1754 100),(R Z3315 u120 120),Z4089⟩,⟨(R u20 Z973 20),Z2179,Z3575,(R u20 Z973 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R Z2195 u59 59),Z3591⟩,⟨(R u7 Z335 7),(R (R Z1339 u89 89) u122 122),Z2580,Z3883⟩,⟨Z595,Z1556,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4002⟩,⟨Z778,(R Z1787 u36 36),Z3321,Z4101⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1097 u24 24) u30 30),(R u37 Z2291 37),Z3663⟩,⟨(R u1 Z398 1),Z1427,(R (R Z2642 u113 113) u123 123),Z3913⟩,⟨(R Z677 u30 30),Z1580,(R Z3104 u122 122),Z4024⟩,⟨Z804,(R u37 Z1880 37),Z3375,(R (R Z4141 u50 50) u107 107)⟩⟩,⟨⟨(R u20 Z153 20),(R u7 Z1149 7),(R u106 Z2372 106),Z3759⟩,⟨Z483,(R (R Z1496 u89 89) u125 125),Z2753,Z3939⟩,⟨(R u7 Z707 7),Z1603,(R (R Z3205 u122 122) u125 125),Z4045⟩,⟨(R u20 Z878 20),(R u101 Z1941 101),Z3445,Z4161⟩⟩,⟨⟨Z290,(R u57 Z1248 57),Z2437,Z3832⟩,⟨Z547,Z1539,(R Z2802 u120 120),Z3962⟩,⟨(R u71 Z751 71),Z1653,Z3293,Z4068⟩,⟨(R u20 Z922 20),(R u100 Z2055 100),Z3530,(R u20 Z922 20)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1046 u5 5),(R u106 (R u100 Z2260 100) 106),Z3613⟩,⟨(R Z360 u24 24),(R (R Z1364 u28 28) u59 59),(R (R Z2591 u113 113) u122 122),Z3895⟩,⟨Z599,Z1560,(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64),(R Z4009 u107 107)⟩,⟨Z788,(R u100 Z1856 100),Z3327,Z4119⟩⟩,⟨⟨(R u65 Z71 65),Z1109,Z2333,Z3689⟩,⟨Z446,Z1436,(R u100 Z2676 100),Z3925⟩,⟨Z682,Z1584,(R u57 Z3112 57),Z4029⟩,⟨(R u1 Z817 1),(R u101 Z1896 101),Z3385,(R Z4146 u107 107)⟩⟩,⟨⟨Z178,(R u71 Z1171 71),(R Z2379 u109 109),Z3764⟩,⟨(R Z487 u73 73),Z1527,(R u56 Z2767 56),Z3944⟩,⟨(R u7 Z716 7),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z3211,Z4050⟩,⟨Z899,(R u37 (R u7 Z1971 7) 37),Z3469,Z899⟩⟩,⟨⟨(R u7 Z315 7),Z1288,(R Z2456 u64 64),Z3866⟩,⟨Z561,Z1543,(R u56 Z2807 56),Z3966⟩,⟨Z764,Z1657,Z3300,(R Z4073 u50 50)⟩,⟨Z943,(R u106 (R u105 Z2147 105) 106),Z3564,Z943⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1054,(R u106 (R u100 Z2264 100) 106),Z3617⟩,⟨(R u71 Z366 71),(R (R Z1389 u89 89) u123 123),(R (R Z2615 u52 52) u59 59),Z3903⟩,⟨(R Z621 u5 5),Z1566,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),(R Z4014 u60 60)⟩,⟨Z795,(R u100 Z1866 100),Z3335,Z4123⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1123,Z2345,Z3722⟩,⟨Z457,(R Z1444 u84 84),Z2700,Z3929⟩,⟨Z694,Z1589,Z3158,Z4034⟩,⟨(R u65 Z849 65),(R u37 Z1913 37),Z3395,Z4151⟩⟩,⟨⟨Z247,Z1210,Z2388,Z3789⟩,⟨Z500,Z1531,Z2784,Z3950⟩,⟨(R u71 Z733 71),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z3236 u59 59) u64 64),(R Z4057 u107 107)⟩,⟨Z910,(R u101 (R u71 Z1997 71) 101),Z3509,Z910⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1313 u30 30) u58 58),(R Z2461 u64 64),Z3875⟩,⟨(R Z570 u28 28),Z1547,(R u56 Z2815 56),Z3973⟩,⟨Z770,(R u106 (R u100 Z1749 100) 106),Z3309,Z4078⟩,⟨(R Z964 u84 84),(R u106 Z2156 106),Z3570,(R Z964 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1070 u69 69),(R u100 Z2269 100),Z3644⟩,⟨(R u71 Z370 71),Z1421,(R Z2620 u59 59),Z3907⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z1572,(R (R Z3100 u122 122) u123 123),Z4018⟩,⟨Z799,(R u100 Z1870 100),Z3351,Z4129⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1143 7),(R u106 Z2367 106),Z3746⟩,⟨(R u106 Z479 106),(R Z1470 u30 30),(R u101 Z2729 101),Z3935⟩,⟨Z702,Z1594,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4040⟩,⟨(R u20 Z866 20),(R u101 Z1936 101),Z3433,(R Z4156 u50 50)⟩⟩,⟨⟨(R Z269 u5 5),(R u57 Z1239 57),Z2418,Z3827⟩,⟨Z525,Z1535,Z2797,(R Z3957 u60 60)⟩,⟨(R u71 Z742 71),Z1642,(R (R Z3259 u123 123) u125 125),(R Z4062 u60 60)⟩,⟨(R Z916 u84 84),(R u56 Z2025 56),Z3519,(R Z916 u84 84)⟩⟩,⟨⟨(R u71 Z330 71),Z1331,Z2484,Z3879⟩,⟨Z579,Z1552,(R Z2855 u120 120),Z3978⟩,⟨Z774,(R u106 Z1755 106),(R Z3316 u120 120),(R Z4091 u50 50)⟩,⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),Z2188,Z3577,(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1023,(R (R Z2196 u41 41) u59 59),Z3596⟩,⟨(R u7 Z336 7),Z1341,Z2583,Z3884⟩,⟨Z596,Z1557,(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64),Z4003⟩,⟨Z780,(R Z1788 u36 36),Z3322,(R Z4116 u107 107)⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1098 u24 24) u30 30),(R Z2299 u41 41),Z3665⟩,⟨Z440,Z1430,(R (R Z2644 u113 113) u123 123),Z3918⟩,⟨(R Z678 u30 30),Z1581,(R u57 Z3106 57),(R Z4026 u107 107)⟩,⟨Z808,(R u37 (R Z1888 u5 5) 37),Z3380,(R Z4142 u107 107)⟩⟩,⟨⟨(R u20 Z155 20),(R u71 Z1163 71),(R u106 Z2373 106),Z3760⟩,⟨(R u106 Z484 106),(R Z1497 u125 125),(R u56 Z2755 56),Z3941⟩,⟨(R u7 Z710 7),Z1604,(R (R Z3206 u122 122) u125 125),(R Z4047 u60 60)⟩,⟨Z881,Z1957,Z3449,(R Z4165 u60 60)⟩⟩,⟨⟨Z293,(R u57 Z1250 57),Z2446,Z3833⟩,⟨Z548,Z1540,(R Z2803 u120 120),Z3963⟩,⟨Z754,Z1654,Z3294,Z4069⟩,⟨(R u20 Z924 20),(R Z2061 u120 120),Z3531,(R u20 Z924 20)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1049 u5 5),(R u106 Z2261 106),Z3614⟩,⟨(R u71 Z362 71),(R (R Z1365 u28 28) u59 59),(R (R Z2592 u113 113) u122 122),Z3896⟩,⟨Z602,Z1562,(R u57 Z2923 57),Z4010⟩,⟨Z790,(R u100 Z1860 100),Z3328,(R Z4120 u50 50)⟩⟩,⟨⟨Z87,Z1112,Z2339,Z3716⟩,⟨Z451,Z1439,(R u100 Z2681 100),Z3926⟩,⟨Z684,Z1585,(R u57 Z3116 57),(R Z4031 u60 60)⟩,⟨Z833,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z3386,(R Z4147 u50 50)⟩⟩,⟨⟨(R u100 Z182 100),(R u71 Z1172 71),Z2382,Z3784⟩,⟨Z493,Z1528,(R u56 Z2768 56),Z3945⟩,⟨(R u7 Z720 7),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z3232 u59 59) u64 64),Z4051⟩,⟨Z907,(R u37 (R u7 Z1973 7) 37),Z3477,Z907⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2458 u64 64),Z3868⟩,⟨Z564,Z1544,(R u56 Z2808 56),Z3969⟩,⟨Z765,Z1658,Z3302,Z4074⟩,⟨Z954,(R u106 (R u105 Z2148 105) 106),Z3566,Z954⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1056,(R u106 Z2265 106),Z3618⟩,⟨(R u71 Z367 71),(R (R Z1390 u89 89) u123 123),(R (R Z2616 u52 52) u59 59),Z3904⟩,⟨Z628,Z1568,Z3096,Z4015⟩,⟨Z796,(R u100 Z1867 100),Z3337,(R Z4126 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1126,Z2349,Z3724⟩,⟨(R Z462 u42 42),(R Z1446 u84 84),(R u37 Z2703 37),Z3930⟩,⟨Z699,Z1590,(R (R Z3179 u58 58) u64 64),Z4035⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 Z1914 37),Z3397,Z4152⟩⟩,⟨⟨Z258,Z1222,Z2389,Z3792⟩,⟨Z503,Z1532,Z2786,Z3953⟩,⟨(R u71 Z736 71),Z1633,Z3246,Z4058⟩,⟨(R Z911 u84 84),(R u101 (R u71 Z1999 71) 101),Z3510,(R Z911 u84 84)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2475,Z3876⟩,⟨(R Z571 u28 28),Z1548,Z2843,(R Z3974 u50 50)⟩,⟨Z771,(R u106 (R u100 Z1752 100) 106),(R Z3311 u120 120),Z4082⟩,⟨(R Z966 u84 84),(R (R u106 Z2169 106) u122 122),Z3572,(R Z966 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1072 u69 69),(R u37 Z2278 37),Z3645⟩,⟨Z386,Z1423,Z2627,Z3908⟩,⟨Z652,Z1574,(R (R Z3101 u122 122) u123 123),Z4019⟩,⟨Z800,(R u37 Z1873 37),Z3352,Z4130⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1145 7),(R u106 Z2368 106),Z3749⟩,⟨Z480,(R Z1472 u30 30),(R u101 Z2736 101),Z3936⟩,⟨Z703,Z1595,Z3198,(R Z4042 u107 107)⟩,⟨Z869,(R u101 Z1937 101),Z3434,(R Z4157 u50 50)⟩⟩,⟨⟨(R Z270 u5 5),(R u57 Z1242 57),(R (R Z2430 u107 107) u109 109),Z3828⟩,⟨(R (R Z541 u73 73) u107 107),Z1536,Z2798,Z3958⟩,⟨(R u71 Z745 71),Z1645,(R (R Z3260 u123 123) u125 125),Z4063⟩,⟨Z917,(R u56 Z2031 56),Z3521,Z917⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1336 u89 89) u122 122),Z2487,Z3880⟩,⟨Z584,Z1553,(R Z2856 u120 120),Z3979⟩,⟨Z775,(R u106 Z1756 106),Z3317,Z4093⟩,⟨(R (R (R u20 Z993 20) u24 24) u52 52),(R (R Z2191 u41 41) u59 59),Z3578,(R (R (R u20 Z993 20) u24 24) u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1025,Z2223,Z3610⟩,⟨(R u7 Z339 7),Z1358,(R (R Z2588 u113 113) u122 122),Z3885⟩,⟨Z597,Z1558,(R (R u56 (R Z2883 u24 24) 56) u64 64),Z4006⟩,⟨Z785,(R (R Z1817 u97 97) u107 107),Z3324,(R Z4117 u107 107)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1100 u24 24) u30 30),Z2329,Z3666⟩,⟨Z441,Z1432,(R (R Z2646 u113 113) u123 123),Z3919⟩,⟨Z679,Z1582,(R u57 Z3110 57),Z4027⟩,⟨Z809,(R u101 Z1889 101),Z3382,(R (R Z4144 u60 60) u107 107)⟩⟩,⟨⟨(R u20 Z158 20),(R u71 Z1167 71),(R u106 Z2374 106),Z3762⟩,⟨(R u106 Z485 106),(R (R Z1498 u89 89) u125 125),(R u56 Z2757 56),Z3942⟩,⟨(R u7 Z713 7),Z1606,(R (R Z3207 u122 122) u125 125),Z4048⟩,⟨Z895,Z1958,Z3456,(R Z4166 u60 60)⟩⟩,⟨⟨(R Z296 u69 69),(R u57 Z1251 57),Z2450,Z3854⟩,⟨Z557,Z1541,(R Z2805 u120 120),Z3964⟩,⟨Z758,Z1655,Z3296,(R Z4071 u107 107)⟩,⟨(R u20 Z926 20),(R u106 (R u105 Z2144 105) 106),Z3534,(R u20 Z926 20)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z1050,(R u106 Z2262 106),Z3615⟩,⟨(R u71 Z364 71),(R (R Z1366 u28 28) u59 59),(R Z2593 u122 122),Z3897⟩,⟨Z605,Z1563,(R u57 Z2925 57),(R Z4011 u50 50)⟩,⟨Z791,(R u100 Z1864 100),Z3331,(R Z4121 u50 50)⟩⟩,⟨⟨Z88,Z1120,Z2343,Z3719⟩,⟨Z452,(R Z1441 u84 84),(R u100 Z2687 100),(R Z3927 u50 50)⟩,⟨Z685,Z1586,(R u57 Z3117 57),Z4032⟩,⟨(R u65 Z840 65),(R u37 Z1907 37),Z3388,Z4148⟩⟩,⟨⟨(R u100 Z185 100),(R u71 Z1174 71),Z2383,Z3786⟩,⟨Z497,Z1529,(R u56 Z2769 56),Z3946⟩,⟨(R u7 Z722 7),(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R Z3233 u59 59) u64 64),Z4054⟩,⟨Z908,(R u37 (R u7 Z1974 7) 37),Z3500,Z908⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2459 u64 64),Z3873⟩,⟨(R Z567 u28 28),Z1545,(R u56 Z2811 56),Z3970⟩,⟨Z768,(R u37 (R u1 Z1672 1) 37),Z3303,(R Z4076 u60 60)⟩,⟨Z958,(R u106 (R u105 Z2150 105) 106),Z3568,Z958⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1058,(R u100 Z2266 100),Z3619⟩,⟨(R u71 Z368 71),(R (R Z1391 u89 89) u123 123),(R (R Z2618 u52 52) u59 59),Z3905⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z1569,Z3097,Z4016⟩,⟨Z797,(R u100 Z1868 100),Z3339,(R Z4127 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1127,(R Z2351 u42 42),Z3733⟩,⟨Z477,Z1447,(R u37 Z2710 37),(R Z3933 u60 60)⟩,⟨Z700,Z1591,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4036⟩,⟨Z864,(R u37 Z1915 37),Z3412,(R Z4153 u50 50)⟩⟩,⟨⟨Z261,(R (R Z1231 u84 84) u120 120),Z2392,Z3823⟩,⟨Z509,Z1533,Z2788,(R Z3954 u50 50)⟩,⟨(R u71 Z739 71),Z1638,Z3247,(R Z4059 u50 50)⟩,⟨(R Z912 u84 84),(R u101 (R u71 Z2000 71) 101),Z3512,(R Z912 u84 84)⟩⟩,⟨⟨(R u71 Z322 71),Z1325,Z2482,Z3877⟩,⟨(R Z572 u28 28),Z1550,Z2847,Z3975⟩,⟨Z772,(R u106 (R u100 Z1753 100) 106),(R Z3314 u120 120),(R Z4087 u107 107)⟩,⟨(R Z968 u84 84),Z2177,Z3574,(R Z968 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1073 u69 69),(R u37 Z2284 37),Z3651⟩,⟨(R u1 Z389 1),Z1424,Z2639,Z3909⟩,⟨Z656,Z1578,(R (R Z3102 u122 122) u123 123),Z4020⟩,⟨Z802,(R u37 Z1874 37),Z3372,Z4131⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1146 7),Z2370,Z3756⟩,⟨(R u106 Z481 106),Z1487,(R u101 Z2742 101),Z3937⟩,⟨Z704,Z1597,Z3199,Z4043⟩,⟨(R u20 Z875 20),(R u101 Z1938 101),Z3437,(R Z4159 u60 60)⟩⟩,⟨⟨(R Z272 u5 5),(R u57 Z1244 57),(R (R Z2434 u107 107) u109 109),Z3829⟩,⟨(R (R Z545 u73 73) u107 107),Z1537,Z2799,Z3959⟩,⟨(R u71 Z746 71),Z1651,(R (R Z3263 u123 123) u125 125),Z4064⟩,⟨(R u20 Z919 20),(R Z2033 u36 36),Z3524,(R u20 Z919 20)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1337 u89 89) u122 122),(R u57 Z2499 57),Z3881⟩,⟨Z591,Z1554,(R Z2857 u120 120),Z3999⟩,⟨Z776,(R u106 Z1758 106),Z3318,(R Z4097 u60 60)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R Z2193 u41 41) u59 59),Z3579,(R (R (R u20 Z994 20) u28 28) u52 52)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
