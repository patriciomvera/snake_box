import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s1724140 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 94902964506261946789871642) (lf 68726792478821) (lf 442392)) (node (lf 7748434236364146507923) (lf 6778691653) (lf 8523833451) (lf 14227767350)) (node (lf 10805829783) (lf 6107619411) (lf 3522841) (lf 139653010145376)) (node (lf 1053937981860438178) (lf 69825364451415) (lf 3211615) (lf 1053937981860438178))) (node (node (lf 13221601413) (lf 33539064504349) (lf 15906480301) (lf 10469425180)) (node (lf 116558702747794) (lf 1477237857751449668) (lf 139104127525053) (lf 548928)) (node (lf 53330676293657) (lf 12618104422856248672326) (lf 3375405) (lf 53330676293657)) (node (lf 3288719399) (lf 15101321437) (lf 3285391) (lf 3288719399))) (node (node (lf 24740957888517) (lf 1564735) (lf 16040960177) (lf 102266124582956)) (node (lf 1261025489527668744) (lf 7315529805) (lf 8523620417) (lf 15033983072)) (node (lf 29140078338053) (lf 14967087323) (lf 3522871) (lf 29140078338053)) (node (lf 1369121227842879504) (lf 15504007331) (lf 3539325) (lf 1369121227842879504))) (node (node (lf 1187857) (lf 140200551866527) (lf 2056419) (lf 1597492)) (node (lf 85837127663781805736280084) (lf 909391) (lf 3293449) (lf 17046683727)) (node (lf 15503581351) (lf 123709890977949) (lf 3244363) (lf 15503581351)) (node (lf 12550824099) (lf 108203214782563847118798886) (lf 1695879) (lf 12550824099)))) (node (node (node (lf 1597573) (lf 105015911211163) (lf 68726792429613) (lf 1597464)) (node (lf 46730922074131) (lf 125908377247941) (lf 16980599019) (lf 15435874358)) (node (lf 12819095707) (lf 14698602707) (lf 3326235) (lf 138553901154406)) (node (lf 59926672416811) (lf 140202833862875) (lf 3375457) (lf 59926672416811))) (node (node (lf 73735) (lf 68723839311925) (lf 9298226494919463764140) (lf 13087506460)) (node (lf 47830433718291) (lf 1477237857751433224) (lf 1139548160517701820) (lf 14227767360)) (node (lf 123156108132496) (lf 14967038163) (lf 3211569) (lf 123156108132496)) (node (lf 4228243495) (lf 1013431976714698912) (lf 3359091) (lf 4228243495))) (node (node (lf 95118293049477) (lf 69823350956091) (lf 15973613744) (lf 13892943916)) (node (lf 50031738724379) (lf 14027432133) (lf 3227907) (lf 16913031292)) (node (lf 10773348923200854310916) (lf 9224371956933029675162) (lf 3326271) (lf 10773348923200854310916)) (node (lf 1450157) (lf 13134568226422340206660) (lf 1105944) (lf 1450157))) (node (node (lf 5435957257) (lf 4362592317) (lf 1859763) (lf 14362001460)) (node (lf 8117414157133615939732) (lf 1958095) (lf 3211535) (lf 125358553464916)) (node (lf 1450149) (lf 139103322218701) (lf 3342673) (lf 1450149)) (node (lf 1387141674136125476) (lf 130857387704518) (lf 14362402902) (lf 1387141674136125476)))) (node (node (node (lf 1597587) (lf 9224227824150619963546) (lf 15906726061) (lf 14362001432)) (node (lf 46731190542357) (lf 6912925767) (lf 17114816731) (lf 13087752250)) (node (lf 1318945) (lf 1531274456545771588) (lf 3522847) (lf 1318945)) (node (lf 90673421238057828838834188) (lf 140202699612319) (lf 3375461) (lf 90673421238057828838834188))) (node (node (lf 1237127) (lf 33538661785629) (lf 13503584176538449985582) (lf 117658213859356)) (node (lf 84022336846697872777953286) (lf 1794253) (lf 140204578693311) (lf 15435874368)) (node (lf 6644097059) (lf 1843415) (lf 3424565) (lf 6644097059)) (node (lf 12819226795) (lf 6778806307) (lf 3539315) (lf 12819226795))) (node (node (lf 9961593105864873607174) (lf 34638576148527) (lf 974931) (lf 125355869110316)) (node (lf 120407194837147) (lf 15906480325) (lf 3350935) (lf 14228774996)) (node (lf 15369347237) (lf 53332555767885) (lf 3440961) (lf 15369347237)) (node (lf 3691421747) (lf 129757741859012) (lf 425991) (lf 3691421747))) (node (node (lf 14027202705) (lf 565315) (lf 8523800631) (lf 16912449588)) (node (lf 1302559) (lf 15101206733) (lf 3326223) (lf 123159664394326)) (node (lf 25841543503907) (lf 121510330736797) (lf 3490133) (lf 25841543503907)) (node (lf 34638307581975) (lf 7047274597) (lf 15436144742) (lf 34638307581975)))) (node (node (node (lf 2483101701) (lf 35738222026805) (lf 15906676941) (lf 16912449560)) (node (lf 46732801187861) (lf 5436399625) (lf 2072701) (lf 123157785346106)) (node (lf 53328528777241) (lf 14832804037) (lf 3178789) (lf 53328528777241)) (node (lf 8707709976289488486540) (lf 6510338141) (lf 3359079) (lf 8707709976289488486540))) (node (node (lf 1677795333) (lf 139100906021037) (lf 17114718383) (lf 138548935098396)) (node (lf 18143619768329) (lf 1794243) (lf 140204511576254) (lf 14228676692)) (node (lf 8338730055520019054755) (lf 6376104027) (lf 3359031) (lf 8338730055520019054755)) (node (lf 16040583343) (lf 15504023779) (lf 3219847) (lf 16040583343))) (node (node (lf 1433759) (lf 69823216672799) (lf 811091) (lf 442420)) (node (lf 1286173) (lf 15906480269) (lf 3514795) (lf 15302516836)) (node (lf 56628540203047) (lf 68725718556749) (lf 3408201) (lf 56628540203047)) (node (lf 3959873587) (lf 129757741613220) (lf 12483354682) (lf 3959873587))) (node (node (lf 1812111379) (lf 1630403) (lf 2056315) (lf 548918)) (node (lf 4228112407) (lf 1728595) (lf 3408153) (lf 139652339056726)) (node (lf 10994736874783114616866) (lf 1826911) (lf 3473751) (lf 10994736874783114616866)) (node (lf 11437512784544503578646) (lf 15906726059) (lf 17046757502) (lf 11437512784544503578646))))) (node (node (node (node (lf 1106053) (lf 94905178124558541550665770) (lf 59930565189677) (lf 12482723864)) (node (lf 1220629) (lf 5704818693) (lf 8523833403) (lf 14362001462)) (node (lf 12819112095) (lf 5839151123) (lf 3195163) (lf 126459138850916)) (node (lf 1417261) (lf 69825364418591) (lf 3244383) (lf 1417261))) (node (node (lf 11074183301) (lf 68723570860085) (lf 139104127590605) (lf 102265050841116)) (node (lf 116558702747780) (lf 1477224662940811272) (lf 139105000063196) (lf 1597504)) (node (lf 87046201075363972919820304) (lf 12618104422856248672278) (lf 3440941) (lf 87046201075363972919820304)) (node (lf 7449485359) (lf 15101321425) (lf 3309935) (lf 7449485359))) (node (node (lf 9887797112474236461060) (lf 35738356244535) (lf 15973843152) (lf 11543248940)) (node (lf 1269787) (lf 6241755205) (lf 8389402689) (lf 15302418532)) (node (lf 55528894341157) (lf 14832853203) (lf 3359035) (lf 55528894341157)) (node (lf 11879702701) (lf 15772442787) (lf 3359103) (lf 11879702701))) (node (node (lf 1140957193) (lf 105015844126878) (lf 2056403) (lf 647220)) (node (lf 85837127663781805736230924) (lf 1712335) (lf 3326217) (lf 17047347326)) (node (lf 1035923583015338118) (lf 139103053766869) (lf 3260747) (lf 1035923583015338118)) (node (lf 12550824083) (lf 108203214755541699262988326) (lf 14227767303) (lf 12550824083)))) (node (node (node (lf 1204359) (lf 7010609527555859234970) (lf 68726792233005) (lf 647192)) (node (lf 46732801122323) (lf 125908377182341) (lf 16980599003) (lf 16912449590)) (node (lf 14966579355) (lf 14430134419) (lf 3490077) (lf 139653412798566)) (node (lf 59926672416781) (lf 140202833862871) (lf 3408225) (lf 59926672416781))) (node (node (lf 188423) (lf 35738221912093) (lf 1957999) (lf 10469629980)) (node (lf 30238650343447) (lf 876635) (lf 139104060407996) (lf 14362001472)) (node (lf 1335331) (lf 14967038151) (lf 3244337) (lf 1335331)) (node (lf 7449468967) (lf 1859683) (lf 3391859) (lf 7449468967))) (node (node (lf 112711552966797) (lf 35738356211759) (lf 15839396016) (lf 116559775957036)) (node (lf 10404368998033204142098) (lf 14832771277) (lf 3252619) (lf 17046683715)) (node (lf 11611185315) (lf 1810525) (lf 3350935) (lf 11611185315)) (node (lf 11879686289) (lf 13134568226422340206628) (lf 10470088732) (lf 11879686289))) (node (node (lf 10805715085) (lf 4362592305) (lf 1728691) (lf 15033172020)) (node (lf 8117414157133615939724) (lf 1712209) (lf 3244303) (lf 126458065109076)) (node (lf 1351817) (lf 123709890863261) (lf 3375445) (lf 1351817)) (node (lf 1387141674136125460) (lf 130857387704486) (lf 15033171975) (lf 1387141674136125460)))) (node (node (node (lf 1597603) (lf 9224218816401005428890) (lf 139104127639781) (lf 15033171992)) (node (lf 29138736029701) (lf 963883583311200390) (lf 17114816699) (lf 13893058618)) (node (lf 35736342749209) (lf 1531274456545771540) (lf 3178785) (lf 35736342749209)) (node (lf 130303739076749) (lf 140202699579551) (lf 3391845) (lf 130303739076749))) (node (node (lf 1368199) (lf 68723570810925) (lf 16040943847) (lf 123155772080156)) (node (lf 84023517546408279781031942) (lf 1925325) (lf 140203773386943) (lf 16912449600)) (node (lf 6644129827) (lf 1843413) (lf 3473717) (lf 6644129827)) (node (lf 16040452267) (lf 7181492323) (lf 3252619) (lf 16040452267))) (node (node (lf 1187975) (lf 34638576148511) (lf 974899) (lf 126455380754476)) (node (lf 102814874558611) (lf 13758931085) (lf 3416479) (lf 14362001487)) (node (lf 15369281669) (lf 68725987057749) (lf 3522881) (lf 15369281669)) (node (lf 3959857203) (lf 129757741858980) (lf 1105972) (lf 3959857203))) (node (node (lf 7674638256168252833928) (lf 680003) (lf 7986798679) (lf 17046683700)) (node (lf 4228128799) (lf 14027432081) (lf 3211543) (lf 125358687682646)) (node (lf 32438747504683) (lf 139103053717661) (lf 3539285) (lf 32438747504683)) (node (lf 65425170161687) (lf 7449960491) (lf 16912449543) (lf 65425170161687)))) (node (node (node (lf 4630585349) (lf 35738222026797) (lf 15906676909) (lf 17046683672)) (node (lf 46732801122309) (lf 7047012361) (lf 14020088513050138345532) (lf 125356808634426)) (node (lf 53330676293661) (lf 14832803989) (lf 3227943) (lf 53330676293661)) (node (lf 8707709974640019669132) (lf 53332690051105) (lf 3408231) (lf 8707709974640019669132))) (node (node (lf 1677860873) (lf 139100906021021) (lf 140203773485287) (lf 139648446742556)) (node (lf 1261025489527685140) (lf 1925339) (lf 140203706269886) (lf 14362001475)) (node (lf 1351717) (lf 6376087635) (lf 3408183) (lf 1351717)) (node (lf 1450033) (lf 15772459235) (lf 3375485) (lf 1450033))) (node (node (lf 1695903) (lf 96114251527134608856825886) (lf 811059) (lf 12482723892)) (node (lf 15944730714125) (lf 663631) (lf 3522821) (lf 15436734566)) (node (lf 10846928735012479320070) (lf 68725718556701) (lf 3457353) (lf 10846928735012479320070)) (node (lf 3691405347) (lf 1892455) (lf 524295) (lf 3691405347))) (node (node (lf 1812127763) (lf 1728707) (lf 8389615723) (lf 1597494)) (node (lf 6375596055) (lf 5839167571) (lf 3424537) (lf 125359358771296)) (node (lf 102816082665643) (lf 53332690034775) (lf 3490135) (lf 102816082665643)) (node (lf 11437512780695877238806) (lf 16040943787) (lf 10469212184) (lf 11437512780695877238806))))) (node (node (node (node (lf 1204357) (lf 94905178124558541550665754) (lf 68726792478765) (lf 524312)) (node (lf 15944596496403) (lf 6778560517) (lf 8255266875) (lf 15033172022)) (node (lf 14966595743) (lf 14698586323) (lf 3244315) (lf 138553766936676)) (node (lf 26941055131685) (lf 105784551419033653416149022) (lf 3318163) (lf 26941055131685))) (node (node (lf 13221798021) (lf 35738221977645) (lf 139104127590573) (lf 10469507100)) (node (lf 1237015) (lf 1477237857080344584) (lf 139105000063164) (lf 647232)) (node (lf 123705863954589) (lf 12618104419007622332438) (lf 3457325) (lf 123705863954589)) (node (lf 3154468903) (lf 15101321377) (lf 3342703) (lf 3154468903))) (node (node (lf 95118293082253) (lf 35738356244527) (lf 15973843120) (lf 11543273516)) (node (lf 32437673631771) (lf 7315497029) (lf 3162371) (lf 15436636262)) (node (lf 55528357404677) (lf 16846135515) (lf 3391803) (lf 55528357404677)) (node (lf 1450159) (lf 8634112179769926238370) (lf 3383707) (lf 1450159))) (node (node (lf 2214731785) (lf 139650795946142) (lf 2056371) (lf 1695796)) (node (lf 121506572181645) (lf 1695943) (lf 3178765) (lf 117661971955796)) (node (lf 1368229) (lf 121510733455517) (lf 3342667) (lf 1368229)) (node (lf 102266595197074) (lf 108203214782563297027211302) (lf 14228185172) (lf 102266595197074)))) (node (node (node (lf 1335431) (lf 9224227824150620029098) (lf 15906726117) (lf 1695768)) (node (lf 15944596496389) (lf 954875284410613892) (lf 16980598971) (lf 17046683702)) (node (lf 12819095703) (lf 14698569875) (lf 3522845) (lf 139654889193596)) (node (lf 90673421238059478307651620) (lf 140202833862815) (lf 3490145) (lf 90673421238059478307651620))) (node (node (lf 319495) (lf 68723839311917) (lf 69826438324327) (lf 13892812828)) (node (lf 47830836387863) (lf 12175328519692063703106) (lf 2089087) (lf 15033172032)) (node (lf 2885984291) (lf 999917328870719638) (lf 3375413) (lf 2885984291)) (node (lf 12819243183) (lf 6913040483) (lf 3473779) (lf 12819243183))) (node (node (lf 253969) (lf 35738356211743) (lf 1007735) (lf 117659287601196)) (node (lf 10404369013426501148690) (lf 15906513101) (lf 3285391) (lf 17047249022)) (node (lf 15369281699) (lf 53332555817045) (lf 3375425) (lf 15369281699)) (node (lf 1450129) (lf 13134550210374361710628) (lf 11543085063) (lf 1450129))) (node (node (lf 14026940553) (lf 4362592289) (lf 137454121795762) (lf 15301640244)) (node (lf 8117414155484147122316) (lf 6510223377) (lf 3260687) (lf 138552693194836)) (node (lf 96768164659336) (lf 139103322218653) (lf 3391829) (lf 96768164659336)) (node (lf 1387137825643986964) (lf 127008761233574) (lf 15033491552) (lf 1387137825643986964)))) (node (node (node (lf 873787397950718084) (lf 9224227823600260169882) (lf 139104127639725) (lf 15301640216)) (node (lf 46730922074117) (lf 1035941177349128326) (lf 16846250171) (lf 116560715481146)) (node (lf 53328528793625) (lf 1531270608053633044) (lf 3277089) (lf 53328528793625)) (node (lf 6936768500368374268044) (lf 8265145767599913156766) (lf 3457381) (lf 6936768500368374268044))) (node (node (lf 1630343) (lf 68723570810909) (lf 17114718443) (lf 125354795368476)) (node (lf 86871553228934) (lf 1794255) (lf 140204511707358) (lf 17046683712)) (node (lf 87650737709102135901454371) (lf 15034138836) (lf 3506485) (lf 87650737709102135901454371)) (node (lf 12819226791) (lf 6913024035) (lf 3449251) (lf 12819226791))) (node (node (lf 1302673) (lf 69823216705591) (lf 1007699) (lf 138550008840236)) (node (lf 120407060603027) (lf 15906611405) (lf 3449251) (lf 15033172047)) (node (lf 1368103) (lf 53332555767837) (lf 3547567) (lf 1368103)) (node (lf 3557187619) (lf 125909249589412) (lf 442375) (lf 3557187619))) (node (node (lf 1204243) (lf 811075) (lf 7986798647) (lf 12482723894)) (node (lf 2080595991) (lf 15101206673) (lf 3277079) (lf 126458199326806)) (node (lf 32438613270563) (lf 139103053652125) (lf 3359063) (lf 32438613270563)) (node (lf 11437260579116744491030) (lf 7181459499) (lf 16912539772) (lf 11437260579116744491030)))) (node (node (node (lf 4630814725) (lf 68723839311931) (lf 16980484301) (lf 94568469331996)) (node (lf 117108525670547) (lf 5436383241) (lf 139105067180253) (lf 138550948364346)) (node (lf 35736342700049) (lf 990909030104334484) (lf 3309863) (lf 35736342700049)) (node (lf 8707709976289488437388) (lf 6510321697) (lf 3457383) (lf 8707709976289488437388))) (node (node (lf 9739988966106397196292) (lf 139100905906333) (lf 9372022478413690945710) (lf 11543150636)) (node (lf 1261021641035644936) (lf 1053962173398220994) (lf 8523849825) (lf 14362894422)) (node (lf 29140078338083) (lf 6376087579) (lf 3473719) (lf 29140078338083)) (node (lf 35737416622125) (lf 15369789603) (lf 3416479) (lf 35737416622125))) (node (node (lf 1695919) (lf 96114251522628260181950494) (lf 679987) (lf 524340)) (node (lf 51129237069845) (lf 647239) (lf 3547567) (lf 16912449615)) (node (lf 10847144907794593103878) (lf 105181121531399715726917660) (lf 3490121) (lf 10847144907794593103878)) (node (lf 3691405331) (lf 57731273252903) (lf 1105984) (lf 3691405331))) (node (node (lf 10403111059) (lf 1859779) (lf 8389615707) (lf 647222)) (node (lf 6375858207) (lf 6107603027) (lf 3473689) (lf 126458870415456)) (node (lf 102815948431523) (lf 69825498701911) (lf 3539287) (lf 102815948431523)) (node (lf 11437512784544503480342) (lf 9224444023324234498218) (lf 11543085080) (lf 11437512784544503480342))))) (node (node (node (node (lf 1335429) (lf 105016045559963) (lf 68726792429645) (lf 548888)) (node (lf 29138736029715) (lf 55531042086981) (lf 17114833147) (lf 15301640246)) (node (lf 10671579287) (lf 14295916691) (lf 3277083) (lf 139653278580836)) (node (lf 26941055131661) (lf 105785658228184424664121374) (lf 3342687) (lf 26941055131661))) (node (node (lf 7231862348606289805445) (lf 35738221977629) (lf 139104127393965) (lf 10469531676)) (node (lf 30238247673875) (lf 1477237857751449608) (lf 139104999932092) (lf 1695808)) (node (lf 123705863938193) (lf 12618104422856248573974) (lf 3178801) (lf 123705863938193)) (node (lf 4228243499) (lf 15101305041) (lf 3482023) (lf 4228243499))) (node (node (lf 112710479126669) (lf 35738356244511) (lf 130857723101360) (lf 13087637548)) (node (lf 32437539397651) (lf 7315628109) (lf 3195139) (lf 16912449603)) (node (lf 55528894275589) (lf 14832853147) (lf 3277119) (lf 55528894275589)) (node (lf 11879686289) (lf 1876069) (lf 196615) (lf 11879686289))) (node (node (lf 3288473609) (lf 35738356260897) (lf 1859795) (lf 14227767348)) (node (lf 6936696433977169445004) (lf 1827023) (lf 3162383) (lf 123159530176596)) (node (lf 1450151) (lf 139103053766813) (lf 3178833) (lf 1450151)) (node (lf 11363464594523139899412) (lf 131407143297191) (lf 14362001415) (lf 11363464594523139899412)))) (node (node (node (lf 1335443) (lf 9224227824150620029082) (lf 16980484331) (lf 14227767320)) (node (lf 29139004497941) (lf 1026932878448541828) (lf 17114816747) (lf 12482773050)) (node (lf 14966841503) (lf 1744981) (lf 3490079) (lf 14966841503)) (node (lf 90673421238059478307651596) (lf 140202699612375) (lf 3514795) (lf 90673421238059478307651596))) (node (node (lf 581639) (lf 68723839311901) (lf 69826438291503) (lf 116558702215196)) (node (lf 47832447000599) (lf 1679555) (lf 115457101795695841518534718) (lf 15301640256)) (node (lf 2886000675) (lf 1761493) (lf 3391797) (lf 2886000675)) (node (lf 16040468655) (lf 7181475939) (lf 3506547) (lf 16040468655))) (node (node (lf 385055) (lf 69823350956087) (lf 974947) (lf 123156845821996)) (node (lf 102815008792731) (lf 14832738501) (lf 3326211) (lf 14227767375)) (node (lf 11611185285) (lf 68725718605909) (lf 3408193) (lf 11611185285)) (node (lf 1466419) (lf 13134568224772871192612) (lf 11543830572) (lf 1466419))) (node (node (lf 11879587985) (lf 11806208975238779502624) (lf 8523800663) (lf 15435874356)) (node (lf 8117414157133615890572) (lf 12396644407632502292496) (lf 3293455) (lf 139652204838996)) (node (lf 1400875) (lf 139103053717709) (lf 3473749) (lf 1400875)) (node (lf 1387141674136010772) (lf 130857387475110) (lf 15301927012) (lf 1387141674136010772)))) (node (node (node (lf 872488965) (lf 1548349) (lf 16980484325) (lf 15435874328)) (node (lf 46732801155093) (lf 4765294601) (lf 16846119099) (lf 117660227125306)) (node (lf 35736342732825) (lf 1531274456545656852) (lf 3359011) (lf 35736342732825)) (node (lf 8707709976289488486564) (lf 1843297) (lf 3539301) (lf 8707709976289488486564))) (node (node (lf 1122313) (lf 103916399599773) (lf 17114718439) (lf 126454307012636)) (node (lf 117658348609670) (lf 1925327) (lf 140204511707326) (lf 14227767363)) (node (lf 15235063971) (lf 1794139) (lf 3522869) (lf 15235063971)) (node (lf 16040452263) (lf 7181459491) (lf 3187075) (lf 16040452263))) (node (node (lf 1433745) (lf 69823216672815) (lf 1007667) (lf 139649520484396)) (node (lf 120409073885339) (lf 14832738445) (lf 3482023) (lf 15301640271)) (node (lf 56628540137507) (lf 53332555702301) (lf 3375433) (lf 56628540137507)) (node (lf 3557187603) (lf 1062975421309026468) (lf 1105974) (lf 3557187603))) (node (node (lf 1543675923) (lf 1614019) (lf 7986667575) (lf 524342)) (node (lf 6375596059) (lf 1008921229322190992) (lf 3375385) (lf 138552827412566)) (node (lf 58827831877675) (lf 8265136760400524181660) (lf 3408215) (lf 58827831877675)) (node (lf 11437512784544503578662) (lf 16040960235) (lf 17046683655) (lf 11437512784544503578662)))) (node (node (node (lf 78582687194285503361908741) (lf 33539064504365) (lf 16980484269) (lf 10469408796)) (node (lf 117108525670533) (lf 7046995977) (lf 139105067180221) (lf 139650460008506)) (node (lf 53328528744465) (lf 1761367) (lf 3244331) (lf 53328528744465)) (node (lf 3288719403) (lf 12986944728738600452128) (lf 3506535) (lf 3288719403))) (node (node (lf 9731907717) (lf 103916332482716) (lf 16040960209) (lf 11543167020)) (node (lf 1261025489527685128) (lf 1679437) (lf 8523849793) (lf 15033172035)) (node (lf 55528894275619) (lf 6107586587) (lf 3506487) (lf 55528894275619)) (node (lf 35737416605713) (lf 15772475619) (lf 3441021) (lf 35737416605713))) (node (node (lf 927837191354318982) (lf 140200551866543) (lf 13651140118577370775602) (lf 548916)) (node (lf 85835946946058649289785356) (lf 778319) (lf 3383707) (lf 16913129596)) (node (lf 10847144912193109417990) (lf 139103322218715) (lf 3195211) (lf 10847144912193109417990)) (node (lf 3959840803) (lf 108203214782563847118798918) (lf 1597575) (lf 3959840803))) (node (node (lf 12013756563) (lf 1613893) (lf 8389615675) (lf 1695798)) (node (lf 86441664369572614550798358) (lf 5704933395) (lf 3490073) (lf 138553498501216)) (node (lf 129205167038635) (lf 53332690001951) (lf 3277149) (lf 129205167038635)) (node (lf 1531963) (lf 1941613) (lf 426008) (lf 1531963))))))
set_option maxRecDepth 524288 in
private def p1724140 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5213dc27b00290abe157801484ef09dc00a427d84fa0052000c54b000115262a585488a13152c28444e38a96138a028c58500a113862c284e08a3716cc28d45558b72157a263c5b9098d136e2db84da81ff155407f401f8aaa007a275c5bd09d515162de854489cf163c273455d8b1e15ea2adc58f0ab9145e2d3859c8a23169c2ad41358b8a04d222fc5ad08bd143e2d7845e89df16c422f44eb8b56117a09ac517026903fe28880fe89cf143c07f405189de014226dc4e700a1133e2758050803f136c00f4001899e00022cac02b0b291c6613a872a887b09dc3b9443184fa1c620adc1d90f1100b6016815a816300ac058415d805a05720afc02d02bd0e1e1708430870b0b7c1c242f785be0e1a01ec02900790bbe16d82ee816700ac059428d85d21f020b1c277051902d617182f6806300c405a40b7806202da019c03302c50a3e13b828e878b09f41e2439585ce0e52149c27905250fee174843c852b09e414a41b383660fea03ec03100f91d6617d80af06451196232805089e700043c884f2898f131c00045438b8a150a037c06f0eb11f762df849a8b5317142d4477b83961dea3edc49504191f6604d87d78196132600084c90a090d161a283410971158e2b181ea85af0b5416b81988fab0fdc25a47d3892a0fdc25b47d187060e043a34795886e1112289c05109ce16dc28945a1887612da2a3c15503ed13b612d854700a111962d084ec842310dc3ca87b484170844232820a8f6f05543db47cf85f60c4a3e6c2e905ca0fba3e5c033006a0fba3e4c2e905c611223e3c2fb06491f1621b84b48f870ee43da47c187720eec21e43fb87f606023dec15307a50dee0a5817d03290c06180837b064113162db84c500011ede12081f68f6b10dc1f447b383d61cec189456584521ad2156c56505591ebe04b87748f57106c1ec477581821d6e39f81ea8e7b074c10c81ea8e630bec14083150eb60f22395c3b3076a1c5a38ec35306251c3e12181d904de1cac2b045b583a21e8a2cac0ab014e1c9a2b8c1d103d915b6111873089af0a0426b456388ba0c4a2b0c0af08ee07e2293c29107c51406293805089f716d427d44dd89ba1402274c4e900a114e639f80c089bf121c0c486ef065e1be430d85610dc61224366871d0eea123434f84630d1a19cc35a81d9048602bc23b81f90a72137c27b854d01761d7c04181bb063a0b443d94561890e0624377861b0d6a048419987008a5f158415644d98e7a15b226bc3ad0791062624386cd0dc61dd420e818887370e6c05d44d3824202ea0c4c4870ce61edc24386b50912123434f86cd0dc61dd433985630f6a1c1c3d7863b0e1e12ac11e86570286074c0f5853509b215c429984d70b2a14bc269854f0a5a137c2a184790f7a1c043d5831508b20f3c30d868d0242090c3af818904051ebe2438489091a1a7c36686e30eea19cc2b187b50e0e074c0f5853509b215c43df87af0e011efe1aa87b88f7b0cc437c87bb85021d523dcc281062d1ede04b861a8f6b121c36686e30eea11841e983d102d21ece164844a8f6309fc18b47af8f560cc418a82fb0df11eae230827f05021eaa3d6c09706291eae1e887068ac71b8c36682170442087c31d86570e1e109c25544cd855a13342b147a98096067227fc58f09fd1c6623083bb0e32128a3d3c02b005a07ea3b9c773094a0b3c3ba47a186c61e823d2c09703dd15d62e285748f4708cc0f4425d80a209742a3c4ed0b42151a3d0c30506391e7e0a9828b07a90f9e1f3816c8f3b10d420784428f3710cc1df83e8838b071402f4799881a1e5e1dd83d08f2b118425b4763890e1d8a3c9c1d3043207a23c8c5b9098d1dce25584a7081e10743b9478f854a01a4150478d812e07ac22e83148f17120c101478988e209540fc455f8abe0ab23c3c1d904860812285c4d90a15086e10d869c8ebf08643af478584be098402f4783882e1aba3c0c38b09711dfe12a86b48efb05f4109477b8386017a3bcc23b094d1dde24384a68eeb12243b9c48b05791dc611282190c811dbe39d83148edb089411486548ed70ee41e84769882e0f4a3b3c1c9083e112a3b2c2d1059e128a3b1c437096d1d8624384a28ebf090c137475d8e4a0f323adc5950b4e15ba3acc1ad0206017a286c4dd0a1914962d385248b2716f42c94757883e12923aac2fb062914c60a8816c8a0716e428145238a6216d429147538392190a0f3c2270ea6079c389854e8ea7089c13746b98d7200523a8c5e50da2017a3a7c30701011a4634885d900291d3624384b48e9702ec3a4c5390b8a13da3a3c051055a13a42dc855e8b870dcc253458d8b1e16322a0c4dd0a81041e2e285c280fb041c03e80b48e8b0c14236453789ba14da3a1c43f07511d0605e873f8a5e1cf62de84f88e771ccc29a45a98b52117a278c0450339134602884d109e11ce61198737828607a239ac41b07a51cce26c85708e63074c0f5472f806e01ca396c2f5075116662e285988e571534394c5c50a711c9e0008051098e16e427444cb8002132626584c88e4b14cc391c5a70b291c86184832c8e3f07440f5455389ba154a38ec36306de0af238dc5bd0ad91c661af83690579015602a805704c51c5e00082ad099216cc2b044d589aa14c238ac2f5039a1122389c5bd0a5d149e27385b70a4d1c46093812500bd1c3e1b383750579) (ReplayFast.packedGroup 6 0x21c0f540b1885605541f2407780ee02c22cfc59f064d1a6e3a5852e8d2b0ee415984130f82139641e83d08087136c27280428bb310942ec469385f60c82348c2a107be16642ab45d982a21f02220c45907bd0e86057856108ba0c8a14ec68f07421a6414e84c109bd0a7633a865b03a21a4434783a10d32180c09085d908821a5c1978695012e1af411185350a6613fc399858d0e46134c052869309460d2c18987b9062e0be434d827f053a0f441cf83b906f20a54196469387fe107c20b86410d3619ee0a182810f5a11641e744418cea196c0e886910d1e0e8434c860302421a4c23b80af073620ec34a8641105208fc1b9880509461a6c207841d028619ec0f483050a5a14d439484ff0a5e07ec05d80bf0482093c0aa8083006e1a7c18e84b7051e1104012816c835f0f44164844b088606bc1fd428d8896110c0d7828c907b00940b1483b83a21a4434783a10d320484057839b0d2a20f411e8623011e20e63ad80ba8737074404b839b0d791fae14883de8d231a3c10b82270ee2188c41f84150d261a4421387ea90531a4c41c840f083a20a441d867a907f1a4c25584a506ce0dd441f40a38e761ee2050c0a1000a028a417c2fb06260c8438d85768fd70d9c33d47d58aba14d21d0c8410cea180c198869705f620bc3478477015e212c34d87eb05020e8434f824f0cb614bc3d687330a7d0e863498487094e0da41af83a10faa19ea425c417105d211604b85e0905f20bc420c3330d2920be417868f0d3621144204849822e0c4c423c4d90175211619886970fd6180a421c5a90a591fae14082fb0fd6188c04881170eaa15cc26e80bb015e19d23f5c217047a196c32081430fd5210634984a50956122c24483690cf520be3478693105e10c410b83330d2a0f4c19881510d2e196c11f836d0946062423786030cea207e0578097103d1fae3f587a4907f122433d483d90721a4420a88289077122c2534839894a12ac2448828906f0c8c3f080ba90531a4c1b18828906b121c2364833823202ea21ec417094a10f423083d090630b3c1ec459f8aba167a417c6931062122c244882f0cf60da42554831894e12941af882e9033206425a482f8d26104c211867a905b0ee41f6482b89be2012414c36f0cf5206e10e881a8f5f074404b871d0edf1cec0f5422382421eba0dbc2230d1d006e0da81b7096d00660498019018213e4389871b03da00743d640198032006c3b7482783c6034c10748258ac220542d9482388e2026441041c5839a0712410c227103f093c2f0478d8e261c6c3c6481d844e19c23b7c76f03d91c9e28b853c83bb02b4054872683b7076c0ee84c6903708a432d481988560f7a40bc31509b202f240ac55d0a7d204e1298251099d204617f831487930ebc1e446d183b202ac368480f886a123c25a4223843a088c32e480d8f4e1752405c30908d9202608e84ce900f06a40fd46d184a607e2351c6df0026002400885b0880f1b44203460d8916122430680090d45201620b84a29007122424586c08abf105c2af4801883a1b0236cc2f10751157e36c841d002600242af47ff882e19b23fec4170ca11fee244848b0d851fe60e986bc8fef096412b84e88d471834244848b0d451fd619c831305860d722bfc02b005202fa13ec27b04fa11b2266c55505870c4c161831486bb13342bf835c8fe709cc13883148fe3044c07d80ba86730bf419c83128e7b025c39e45138a26048a3f7c2fd069a0c4a3f6c2870e8d101e00484068d831a9c360457b801215ea3f5c5350e661eb23f4c02b005202f21e6c59707991b0e33286c28fcf048408b86328fcb19fc0098009002216b23f1c2fb09a60c8c3f0c57509ed1f7e048835506251f061dc83d28f230eb414083cc8f130d341a882ac873702bc17d852d0a6a15d427f873307351dce1d683e2873716cc1cd83128cf7002433d4759883e12aa395c5df03d91b360ba83b502691b26324841d05cb0024172455f8022157a362c6650956129c207841d09161b0e00980110012169a360c013002200242d546918d261a4235ec09703d51ae623084b489fb144427e46918d22129c25584890916109c00442e58022004c17246a3802600442d74691894e12ac244848b084e19ee00980110d2115ee00980110af5101e00984068cc315842d9824106f212e2323c283062d18a623881f68c1310ec1f445f1846e01140ca45ef8d7e1b542f587268bd30bd422544f1846e13c22c3c4d10b0d17960be87db002517860e8852f03d6177e389853a8b9f125c1a445cb877611b215cc1e303c20ae22e2c1d503ae132a2dec03f00e516e60f082128a5f07440fc451983a207da262c6d102fa05fc0048407802216720a4c4c5099614642978407029116de353817f00121a9c0be817f002216aa2d9c4770eb100562f680148b6317d42d845af8b9216ba2d6c5d70b5916ae2ee85aa8b4f174c2d3459d8bca1ae22c7c5e90b3916162f8858e8af7172c2c2455f8bde15ea2a5c5f90abd0b962e7854a857b178415e4279806a09e2149c2e505250a561728294857b177c15e401380260af2004c0090579004600882bc802b1b0400a45b18d9200522d7c609002916b633d80148b571a8c00a45a78cc200522cec6bd0029163e36280148b0b18a400a457b8d8600522afc6cd0029152e323801485730ae400a427984f2)) (q (ReplayFast.packedGroup 6 0x16c3c2437b80b610c202fc05b00bd097602d8710842703e412e40318e7e065401882330426065410b877d094e0f9c33b864308ea08c4358862506ce0dec36043e7842e129c3be8225044e18fc30e847506ce194c14a837b88762184172421383da08943bc41ed8c7e11dc3264195890e124c0db40318f9a06dc39f87cd06f611d4449885b0d4e085c198832f03da08a435686a906a6182409d86cd00b6084c00280030092065401886c08427016c03785ab03c6034c10987c50b6d07b637683e703da053c36641ed80b6114c228809700de16c40f1830b08da0ee438282b70ae614dc0f6813b0d990f9e02d85f500de225c2d88049029e06543518031871e0c2425c84b504c21e1401881c7007e0f9c196489783c6034c109817f0d461f161c787c491271c2411486b0832b10ec1df817f032a0faa1bdc37b0d15216e36d82290ef11f3610b87568f9319dc23a86b08ef7188423a86368ef319dc23b86aa8e7f085c33286b50aca089411382190cae18ec14e848d094e125c25286e386ce105442446df8c4211dc31846db8d1611dc37b42338eda1acc1198642836f0a740db82190d651a9e2bd8639045218922b2c5650e1919fe2538497094a064c1af81b1082a1872110c62504420a72269c09709a51996238846f0d060cc434284c10ced192625f868a8c13114c04b860908a2225a219c3bf092a10ca314c3090b9d182639d81ec8bcb123414e45b98dfe148e19886f685d3182420d865485cf1a2c34083730c410b8e1b9836306de06c215bc2810f590ad61e2846c84cb02bc422419582ce0652105c2910641016e02d82e305d2110a0fec14f1125066e0ab84c680b7016c0e487c880b7016c17182e902ce112202ec1d1049e18a202dc64903fa1b7c353805d00b60b9c174819b04c612fc25d86e283fb1f3436d82b5056e157c1ff86650d4e0eb40a183f10796165c29b822501d619fa0c6c5230319066e35384bf0dc6124c42d4109877a04220ccc48d0ef1064e1b684a682fb08ec0c94109829a0f4a075c1d103d1035e1988292819f03e405d406f81ae08dc006817d021207f40cc806f029609940cd80cf01d506660be819883fb035c11b800d02fa042410580cf0ef60666210819881af08dc006800701ae05f408480130b72033c44c800d000e035c208801283eb07f422981f489e71cfc05d43fd88de19a21e1c4c10dfd03ae16a80ea80ef026c04584f300ed0dee11486768213003400380d7046e012c08485e484cb00343bd837a832712342e1413983a21582084c17d001a001c06b823703c2012c02280130f0a0f0c2dc84950212099409c81b903260ff244cc77b03311df62438497894a0b5425342b986c60dbc3f240d7846e035c24b82b90ef9225e04b831285930f6422582c90169225622482cd08890a3614683d0912701240ce489180a2168a223c0b5088d16e624a85b8881b10341e947db82f60652107c0d7041d0fe61fc87da911f103c3f244f5881e1292059c46509ea02ca446c707049e1a1a445c419081a1a8a3a4c74903f1222612082430972124c14e4887837e1652442c42108221a8a441c0d701d910ce0bf841108660ff2440c35501320bec3d945cf81ae173a43ac46707a1208626f836309451fd63f987f489fb024427e41af883206ba153c03b054d1fd616f87f4874311dc1d041dd805607723e8c2df0fa11ea62388820888311cc2204539844e14e22f2c1e10bc91b3621087a883bf077c36644d787e2135a0dbc81b036d1b2620f86c88ffb105c3b54609883e1ff2172c3bf0c110a5632482e4806b00d414a48498dc6002443a472b83a2025c39581fa89df15842a084ee89fb0d6c42442ed8996204a153c2ed023e0a9c27e80be90ff05fc109487d88060e1a43dc5df0ac121e610c82430bc10fee02b83fa90ef02bc41948758dc6004c008854a90e70eb41f883ca888315d42cc844106490a4e01a829290e30dd4255486f81221efa436c1bd10b11dce1f887728f230fc43c8486b846e034c076452787e20eb42934869897e1862433c3990935143e2ae850e874b0e941d1807290cb11d414880af0b3e0f7a431c7b5086e0a4c430c32b0969217e08783948f3f1e7c145885f07760dc41b2800890bf1e7c04f84670639217625e86b490b70ba417384b490b311942838747019612141024857812600e406048558712124425c462d8132023c307457b846a089c35942798772054c0a6827907d906c6316857a827306c40da813890171244405427b857a0044009827b04f2163c1c580310659214e009801100120af40f2827c89930cf426480cc90a30ffc1a584aa8347068c0d083e090830dd420e84a88f5307243d44829871612d234bc437096a043c25b460381a20d2214ec29d0d3a180c40d868e8c071a3c14e869d09861a6442088290c0619d4198869708ee02bc17d865b03a21af429685350aea1ccc3e382970f5920a6414885106621a5a428c829053a1a74347881b0c0619d432d8741108120a614e869d10521a3a3a0c0af03a2025c3a086bc909f137405f484d85220c9a425c58105ed1c9e23a80af0522212c192845d08b207ec39383e2909711d42be85790a82145c0fd845b07c520fe22e8324907b11d405782910f8d20ee0448095098d20661bc88188a73023c08b853903dd20a626186988e9713a426784c70b8a) (ReplayFast.packedGroup 6 0x14cc39185350e66142c27f80ab014e07442f586bf0daa1dd442b803b0b2a119409e81570262141c37e87110df601fc14082fd079e03340c580de8e23201438887fc82e7085c30985eb0d7e1b5406c823b0d321cf4241824903a614b429a84d50e52150c27f87330aa21e2c102817502e61a1442286d10ebe04742ca84650506141c42887ac8ebf1d7c42b888690a30bf417f80ca85af1304309880110a2193c3e08757083e1f9c246848b091212ac34c828b0e7a09240e9852d09aa150c2a8878b04de05bc0dd82d690a310c442886129133093c34248519002025c37d814303de14cc39185350e6601fc1408459062e21441e74801844e089440086328a0314040e04287850e0c5a420c37506ce170a408c841094e12941b3840f0b8512a61ba842709511f6e0eb88108903115424087f484e309cc13886b70f5a181a3b7c08b0ede1f6a3aec75d01d5114e10b8452912f1ef40b14829819614243c444138776104c1e94811811620a23edc08b1021070e0e187da8c83195410e864090db0d9c118862490c715ac1884759847a1d62430c4a7092e12941b3840f080d1fee430863d0eae1b163fd86c490c308f431e485b9082129c2528367081e1b0a429c1e301a621fc008482985fe1eca40dc0990e3d1fee1ba87fa90031f043274425884a1a523f9c00902c51f160e987c48b3f149c148859e8f9308f40cb47c590861e4a3e0c23d0eae107c244848b09560dd41454695891a1a522b1c7130e36158a3cfc37510911e161488636805f00ac01783268ef7089c30e476d86aa02643e7473f805600bc3e385e68e230b3c38847218eda19c4116863c8e3b206c0db86708e231ff420b8163004a1f02371c4bf0dfd1b6e25e86b287fb1cec0f7410b8f260a72082c10b020a039a152c03107fa19ca01ec2a50f1e00f2332c36f0b87002400986e28b43123c2d0446f8e1a11bc37b43e9896a0cac1f443c189220e3c25a403180620f0430084750c2d0f0601886050b861b6c01883c10c32130c1988612878300c424384370d2e1f2c25a8863038a0e3c1df83c1112a1992371c0110b5d1b6e018860108ee184234ac239094909ee004827a8887121c25b4071888601c42224665802200242d744bb848210ac1bc84ba8c47130c30c45c38062186c23886008b73130c386458589821bc2229c227044a129c24b84a50c761b8c32b44518982184a110c221044e086431141298d5208a4376410186ce0dd43f240ed89220a241ea406b81d203b4080806b02510ae61b482b88847002400880130b1d0a2e008800900260052144c28b05120af4008801304ed10561b782b988461d8215bc437105109e6207880083e710e402f41eb8dca11dc34040d589be170a03fc6e7056e1bea037c4a7082a0d9c20340318cca114404b845300621af429a873300fe1c7403787ad04fe07cc198868508ea0adc37e87850df501fe06a84530062199435e85350e66025c0f5806f08a21ecc3d6834b04fe07cc18f83310b721a143b08475056e1bf437d83b90d2a0f540b28279105a0c2c195807e83e711441498711056e161439f83b9105a05941ea40d583d60e5c018806f08a6199422880970f660d2c19a80d5006a1b6c2438761094e1f2422884530d7a14d439987df0ef608ec24384ff09a6029415b82b90826108c21e838f0e4103560f58397006201bc22986650d7a114429a87330fbe025c3d9834b066a1eb413f81f30d6618942438761056e1abc1dc869508460f54360816504f20e3c18480d5069107ce018806f08a6199435e84510a6a1ccc3ef80970f660d2c3d6827f0fde0b0c3f984ff0fd2134c09082230f0a07cc15b870483e7114c35e84d50aa214d4399852d0a8611442438761094e107c15b803b0dae1a1c32881f30c691e161dc83d502ca1b7a03fc487084620d4008807f069119960f586810d5211dc37283310dce199426186ec8ccb07ac332868108ee1b940378487086e1a5c3e584b5038a218c1c78895077e101a3bcc6fd08ea1a1236fc43707d51b6e38484750d15199634084750dd507ae0f5867708ee194e19786aa889f05541e5c43707dd0ae638184750d0d07b6388858483d707ac261865283d701bc0188665089e114c329839702420cbc36d87110526121c15c8585042210dc34b87cb096a0fbc0e2839502c211141b1826307fe107c253823b03da1b7c04781eb0eea14cc391873f02860f3c14f83ca8e7f1a1c23b86f2826f0c641ec83d1026e11a41dd8011057a002413e471188ea1c422c2c68908ee1bd215cc32f052620ac3e1841706de0d8c18c810907b20f440a983bb0572004423a85848e2311cc3414653865e0ccc37884770d0901be332806f0e021a3423b85d986621be2037c6650bb201bc34645d98cca176432b86e10d9617dc018845108a6137c34686b508ee048437c832f0dde025c35e87b3044614b429a84d506960d441aa834d0076150c27f8551094e18ec26981f3847607cc05580a7053a21b413745d98062199422884530d1a1ad423a84770e161be4198832f0e021bbc26186bd0e1a14d42ec8733056e1c1a304c15107721cd2037c66508ee1be419886650e1a11dc37c803108a21c043d7832f0ddd016e02d806e84f7016c13d443d80b6214a21dc05b0f3d10c602d843c838b016c0e2400980b60022008c05b0021004e02d801287cf))) (q (q (ReplayFast.packedGroup 6 0x122424581450515169e256807f0ccd159e3fd861e849f093c2b3832f0b3f1964018805d0d01159e12784ad054a017426084db8d020ccc34244bf8eae1872205c7570c79064e11d8192879f100c1e7407d865a01f41a442ad8816101415640e7892a172a022c04501ce17c2237c4db0ace0bba1e1c4bf078612fc237857f86661bb2237c4ad00ba0cc4237456988320f422acc1510e6913be05787290aea13ba2a3c03100fd14be26186848a4f130c33545198842112a283c09d013e0052017c57f0fc200ba277c83f0ac110361dd840c88a317fc018805d0c1e0ccc22840f580960dc403dc3650081010e07a807b0085138e3a48078895f0024009827c81cb0264113871e80530724072401f811a007a00bc029002d03960a880e4850b11dc277401f850a007a254c0310f8903a611b80e8802f018c00b448388e62132240c4730b3d10be018869a885b00c42f041d783ae1dba062c17d0189099623b826487f700c443c43ed80621caa1edc03110890f3611e84a8841711cc10543b988e6149a020c23700810ebe018852e85d300c428c41af878e0ba2083c41f110902ce20b888a80f3045c04880ba80bb02cc187807900ba060420b820f02a6058c17880ef82d2112a02ec107016601e40d780ef0772182439080d7105a05540b283d504fe1e3429d805d0c9103be0d7810701660cc407786f50d12224c40f4107816601e4077861701ae20b40b2818110d103be03c80b3095a0c3c1ed81070302105c107815306f603ba083c0b30662041c434864903a2093c25f86f7069b158440a883c820f0f6c03c83c7016612b418781af0ffe083c1bd87bd01df05140b1407980f202cc1a684ad066219b437982d70c2a1a1c446826480f302cc1a6807905ae0cc407782810526041c04b878d0a760e1412781d10e3e0e0c0fb85350a661bd40aa87330e460fb418b83ab08c20d2c25183ff083e0f3c0a1864c870b025c34187bb0ae614dc39e87a5053a050c31f828d883e1a52083c0b306620a4c16b830f0c02185c308824f03a20bec1c180990bf6041c104823d053a17f42418143051a1f1429683ab0e52151c1f643838e3e0b0639d87ba81df02cc1a6833100f20b5c1d683f105020e0c04b878d0a76166c2bb85590e7e0b0412781d1107a21143ae81f70ede1b4c35d8147027e0564265859501de00ec3ba42c18e7e0a041f883ad0cf21a0c148873104160f7c3c782a1085a10bc16087d087070a041f883ad0c0218443ae8291028617f420f81c90ece1114175842b0d210e06104863080f302cc1a683310bfe197c2e886590cd2093c05782fb073a187c0b98209042e0a7424181d902b60e14412853b07620e041c185450e3608143dd8079012a1f5a1cec1170122211c3dd438583b213ba1a6c34d097e1c121a6c0b3072e12fc30c852305f619c404b868b049e07441a680af0ac2209427788230a760ebc1c2434d83a2093c1a68824870b1c6c3fa434d83a2025c0578561104614ec38d84808627074435e42ff842e05ca146c2d703de1e4c316828d05390b5e10c85e5042e089c112867e85670d7c0d8428d8bf608261b68198835f12fc3384145856606ba073c20901cd03be089880881d3016c07780e90092034c2d3401d803a1712020c853092a004200fc041028a00e400f83cc84ef0da4251420f882e0dec1e8420b85f6082a0c0c41706f61da202cc0590301065e19f82ff019902ce256830f032d01ae208828a8097034c035886b0102012c231830d10a500860108162808700ac0594017802e010a0d2c3670c51065e03f817b898219aa0b9c6c510b5041e408860d06ea1074255407f80fe1ab408386da81cb1b3402d85dd08361eac1e98197033a13c40b9846708d205ec2db804900be043408782090b9e09dc072808082e705441e986cd08c211a41dd820f0d81041e03f86ad0d521814083817305ae0d2c1aa862503321a3c12a867682e7041c03f86ad0c0a1aa404b812f0f4a19dc29a82550e661a3c246817306960d540cc862482e70c5c3dc827f0d5e1e0c40287fd07a20f6414682cb077605a405a83fb0889041e03f86ad0c0a1aa42ed86a10d4a041c09782d706960d541a8834d0c4a0664347848303a61fe429685350e52150c27f878b040a04b433b884503ee029c36881a501962164282811f02e50b5e097813b012e19dc38f85350e660c5c140827f0d5e1e0c1ec424989c615a2110c37506ce1b02083c07f0d52181435680970d421a9409787a50a5a14d42a1810709fe1ccc3f7822106960e741aa8399017618940cc868f0906074c3c58205095e0fcc07a807b10510886302812f0f4a14d4399852d0e52025c35086a506260c5c22e827f05060a0435787830ffa0f4414686770d62118442281f702b2055c40285950596018405a412f842e04bc246848b0912088413c88710d8104be10b84a70eae1294321886d04f1032628184e880ff01fc26086e2818f00dc0b6407f80fe130437340c5891a08ec430407f8982184c35f85eb05ae085c03f87c10472107c31987e70d321cf4241824903a614b429a84d50e52150c08384ff0aa21e2c102826f018a032406381bb088a1a14215826503ee12bc09783850b0605ce42b84ca80ff184c10b864f02e618cc3f3823f03fe123444c80970d0a0744422871f0a5a1354394855103ee09bc0de80970e3e) (ReplayFast.packedGroup 6 0x6961b484270ec101a613482f300ba09040c484b9088601a414e82430d060e3c1c985d7087210d402f824f087901a60c982f300ba09040c484b906f2110c04b81a500d21a0c2eb8781071e0e4c34283b7047618841aa85630b160e7c17584350fca10740bd41a5822e04840d387e70de2069411d877d094a1f4c14541a78f020e02034c193049a092c179805d03120904210809703a21dd401883130a5a1ca43d385350b1a1ccc28581ff048212e41bc8443086a069c36986f105b608ec31883550fbe0b641cf8069032d0b6e3be84a7068a108a0d3c241088610d43b183130a6a13fc04b80bb03e2029c0e88775006214b439487a70b1a1ccc285859903fe0de4215838f08a208ec0d387ef062a0d543ef82d9073e065c16d806980d2032218ac031036218ac18a8636834f025c0e887750dfa00ec0d34451888610d425384a506961ee42af442188861e0421a842085e700bc179824704861a2a179c269005e1a2c0c983130a6a13fc120802f05ba0bcc26981f1014e074411181210dee1ccc29685990dba17cc04b80310fde222425b838f085610d421b86a30e120c5642b82bf0e3203e216ec3130a5a15d439481d10cc1099e20e83750ec1064e0c9865883e70d2c0f9419384ce0c5412082430cb6064c33580af08ee01740c484b906f21f8c048861f047606641b382dc832702bc02e818909720de42d9857d09ba01e40c9861e889b12dc2538345092e12941fb82bc87c3125c44784a4857b0af41f043b7892e0eda210c855084610741b4876084cf099c121865887c3004425743b7894a0fdc3f24315805e19c2179c6f70f021bfa0d2c38f03490b763be84a50fa61b0a16cc35501c1099e120802f048e19a425c84b7071e0e4c21c84350ce2174c361805f049f1074179817a848f121c249869c805f091c02e802f0d1a017401786730062025c17d80e9098612642b286e10bee092c0e88313015e1ecc2968535069e15d427f85b301760bdc08e8586848f00bc02e86f900ba00bc26183310e01072e17981cb0a3108be39e81d30a5a14d43ba85750e661a4c14b8314843b0b7c16e4213863e1cfc3f087e881d303f407440cf81e6033a030c855097212dc1bc8437086a19bc03086c283e70a4441740618f0219a410585770b2601841ff841909ae19b2030c5d30b6d00be120802f043a11fc12282470486196433e86790baa14bc01880970e7a074c29a885509fe1ccc13681f3091e1f9419882bf10ae1a0c05d80c105f61f3c01d824f069e1d1c1db81dc805f09a4017852f049a092c14e84930482130c13684b9096e19ac2f6842b087210dc0e883130dfa14b439485750cc21bc41c9805f00c2069e189853509fe14b42cc81d1012e00c43ba80bb03e2029c07c8459076a00642f740f987ca0a6c1f040e981e603e441b402f853a124c074802f08ae113422a847b08fa090425c84b710aa0de41c6843503e6069c15f86c304f609b404b85bc83e712dc21b84b906f2196424a86890d7a139429641a7848212e41bc8781049609342f285a7034e16cc2be85370a820c4c406866308a1069e36984c0831b025c1898089815e13ca017c29d092603a40178241096e10d425c838d10aa09ac0d3824b0cb2175c3f282f1011205ee0e2844a81130ffc21084190c7e1a1c0a1818d0f4900be120829d09261e0425b843703da12e41bc826d01d2017401786590cfa17542eb8495012e07cc17d883700c2084a017c2410f0212dc21b81ed086a12e41c6837910aa09342e081f305ea01842cf81ed0b8207142f483ff09360d3c1ac835b045e0bec05785b3005e20dc2bb809701120254331865f0cde1c640bd84e8845f19a413d8631012e074416c81270e5e1dd2074c4930482099c117822d0452174c30f86590f0207cc09388890cd212dc42a837905f602bc23b84350d8620dc1b580e88bcb002c001800d0ba6163c04b85b30faa1c7a2e0c00b000600342e9858f012e0bec2dec0af106d16de25c838d03e607142f445a780c207ca2cfc5c10a6e16ec2ba85b3062619a22c2c25d06d61cb2039c04700e50b7616e86930da507ce25c84b7071a07ca272c5750415130635d85e70e8d12563c0868288e318ec3198637056e18c2228c65f0e8d007600e87a481d3020c04b861f01d218f21e1c2f50b790b4e24a887e843708bc40e419d8c8208b410d4021842e1c8420d8151039206743d582d300410dee27283d2841f105c1bd8897041d093e0e988430ad907de245835f1009076e26585c5027a1e8a0bdc1db09d505be0fb81f902b2055c2ca40df81860382066c0cd01bd059633584c30ce1051601d81dc80bb0174197805d049e0f0c2288293028a05942e7817b0b0a12b426086850b6e02bc40285e106e618ca0a2c05d049e0f0c228816502de0a74260866b1002074c0a281818de21bec34287c10ac2193c29d81430e2603aa0b7c30f018a05ec0a2c4c10de21a140a2863282cb0ccc02e4145815e178202ec1450b3e11c402e83310b4d051612783c3095a0a4c152805d0b4e05bc1078417030200941bd816502c620b40a245e1822e023c217416f895a0a9402e85a70cce0b5c22886e50dd217843178209053a074c34085610a761c4c2a287930f1604ec0a1816f0c96072420f87c88bc3023c34080af0f51173e3fe879b06320a2424588048b970c643cb45b788c2)) (q (ReplayFast.packedGroup 6 0x137428681d5105e215c2648062836307b434186d30d7619a437a81d10eea158c29d80f6834f20ac20b83d906961ec20cbc4d900f104761e2880a821b1e041c5874d0372203c15b80a7023a098c0868035065a11ac18482bc823b029c1c5880f0f020c7c130827b06be0c241a48207094d029e20e827681470bec05784fc80fb005c17c845d065a0294271401980fa00c400c801700ba028c313862b0c42074418982650a5a14cc31887290e460ba40aa811d005e18cc31b80f70445028e02e807d0032062400b8173014e0dd41b380a3036210d4407885f096d028e02e818902e60d9c1ba80a3087a10d4207880f096e0e4c0d340a386ce0d2c04b823b094a0f840cb80a30625029e00b801900ba062403e8173012e00c418784a7033208f414e81a50e7a14b429a84d50e52150c2ba84ff0e66154440681cf043a09c441581810242088c26987ef04de019c05382650eaa0a0434340a7802e1a0c32686f30156029c0de885906a20a1a0e7c01900ba0624068c1990ec2099c207843d07820c241c78349087212e4068826283631f94132842282e70db43b0820904ce103c0b9843d024a0e2442a826308721d320d2c1d103a619d20b9c36d0ec20824133840f087a0e243a1874c80fb006430f8267034a19ac02e818902e6159c11d865b00fa0d9c250843d086a203c25b810f034f015413181ad088d01f632c81d900ba04840c480170ec21ffc20786c3036210dc01a807d0cd21c3c0de81bf034d06c61e084b50cd20de441241a7866e19640ec865f0ba2198c3378035075a01f433482fb0ac22094142853b07320dfc242871b0fda0c4203ec309071e01f20d2c0190c3e0db43b085d304ce103c36183890e9a10e421f825d0751065e207855e832711dc27741038206098a08ec397031218c4238838b101e047431a84d707fe128c1b482b2823b0ae40fb81b080330064074c67101af035c34586ff00621b1c36e80170736074418986f7044614b439482e902aa00bc07b870881af19c400b868b04ca148a00cc019005602e600b852f098619ac18982650a5a032439482e902aa00be21b83ef07d60cac35c402b81ae10dc3da87cb04220fbc38a801d88c205841f3869704c5006600b80190a5e130c33587790dfa1afc36a85eb012e07441ed83130156029c29685350e52156c39980f705d21dd40ab8159023a17bc141802e8033005c02e8397066207b400e8113023a006432c86790baa19f431086890d06025c17d8291005614b429a85750e66082c3e3875505860ce417b80a905061c642c185810b8a155423d85a88057025c2eb87a50d7a1cf409d81cf053a124c074837907121a4c2bb871b0f1a1eec13f8687081a0f6420c82bc80330e5c00c809703a20f6c1898265005602e429685350da61aec37a87290ab61ccc0b782e905060564017c31706b211bc15483dd0545007619881ed072e005c02e802f0cb219e42ea86210d121a0c04b819304de15342a785510aea1c4c38d878d09f6082c35e8339003a1fc42c182f68327025c33e85d5072e01740dd81930a5a14d40cb857509fe1fc410541938bae064a0cbc29105f6025c29685350aea166427f873304161f1c42b80c10eaa0b0c19c80a900760a7c38c82f70346161a0c9c291012e1af439e81cf08b60a74074837907461a4c224857d0aee15e421584dd0f1a145c1ef829f018103a624980e8805f006404b81d10626063429685350da61aec37a872909fe215c060803b02dd00661cb861f0ba619bc334883d005e15f414e85410926158403081cf04be0f9c12e801909661c520c7c66f04ca1a220a2c3130267074429687750e5203de01d803902dd00be23b802e81d312d425c843907ce097400c40c989861bc2017c47f05f60c7c05781d903f22094142853b0a7e0b7c13a85450e36157410182050e7e00ba00cc01900d30d84396402f867a03dc1fa813305ee160441d84cc803312d421a82bd06d61b6200bc269002e045c02e80c900d219cc0c6868c802f01a402e863b03260ffc06482fb063e00bc38686cb0dc2090433982a5012e03a40cb823b047a1a7c32b82450e7a074c29a853309fe1ccc29282c304da09ac3ba80190176005c0c781750289065e0c484a7092e0d2c1b387b31092073c0e983f90d3d064e06482fb00ba00bc034870d03121294251823b069619cc34f80970203074c3d940e1814a01e2031c11701220382021c09109ba0304048811709ba143403c80e101c6018c02140c980ba01a4017870d031219cc229805d00d21a34017870d04861be4198867303a2025c3808121049a092c18982230a6a14cc28587330e4603241ff841f082e195c33d870681931a7c0c486e10bee1294251823b069618ec3d980e101c6065c03180c880d301a40c9805d04820bcc0c484b906f200c404b81a50fc602bc09082fb0886069c10b8101045e0a720d3c4a7068a0eda080c0690326017412082f3031212e41bc8031012e06943f180af0886069c1fb81010c4222043b681cf0ae6113429b823909421e94415863f02861a1a0d3c05d031212e41bc8031012e0484251834b0ac620bc27c858b01820a641cf4101820206620d2c26d00d2064c04b82fb0062017412082f3031212e41bc8837015e1a1442a82d7034e1f9415c81a50d0e18fc0a182c10f49069e1bc84430b420fdc34481f30945) (ReplayFast.packedGroup 6 0xc140348025015e04e4387803f0a7e06ec04184ff0f4202fc14780370009009614986f3028602cc29685330e521c8c174887302aa0f2c37a401b865e121c0b98180800f121c1b9817d00b2076412184a3066619ac090832f0cd202bc2b0870f0a7e06ec27f80bb017e099c2078083006e10f43d08305051e01a4002c005000e00940f2816d106a006c1e282630ec502de00b802b090e1b3c35b86670062074405b81210182034c37480b30a5a14d426a872909fe154409c826f0dca06fc01786eb10ae05ba069c017090e2014133841706ce101c209843502d21112060c4870482090c14e823b0332125c25283670fa6101a05bc017090e05cc37340b3828603aa02cc487100900ae015805909861a2a02cc02b00b2130c32a405980561c8400b84c30dda19c402c80b30e0a050c075852d0e5204e419786f6816719c40e880310be61b1c36e80170dda1c84090832f0dee02bc2b0803f0a7614fc39480930e2613fc2ae854d017e09bc149803b037a1f0c3848291064e0dfc3a5813d01d5016601880170dda0904121829d048e0164382814301d614b42ba832f0dee02bc051405988760cbc02c81e102120ef43a280b280b316c4183809d03c6034c3a780e7042a016405b40a38486091c1208889096e0de421b832705221c22023c6690cde0a440c9402b808e005c01580918dda0ccc37f402b802e136c00b87210112005c256811304da006401881d100561b9c35f85eb065e1bc414980af027210b429d853f010e024c389855d0e72076c37d85830f861bf414880a28057005c00c8333002e1adc2f18031095a0cc401586e50dd602bc09c8291085a14ec29f808701261c4c2ae81db09060c942c180908173050c43940b18b6a04f42da81410e95028e192832701230cec17b404781220a740ce80170112136c12181d9008e1bfc373847f0cd60cbc378870f027214ec38980a2808f005c26d8089008e15fc23c801700320ccc0ec8243002e00ac19886eb0dca0a443878139032614ec29680a38a8a16d40c282028123124c00b87210112136c02386ff0cd61b9c2f686bf0daa17ac19786f10526024437e84370d2e1f0c17284b5072a071415884290889024605781d100620a4441c8087012602440578031049609344448379064e15f429b84dd03b602fc01d84ce808f0ccc00b86ed0cce011c05140a786621b92051c031002e0cc401586e50dd60a4405780918272064c29e853f09ee14b42a685170aba02fc2da826f09060c9401b813b03760de422c816d016212d2023c017048222243c084b710aa0de41c686e5087210d421b80af0ea2101c37581cd008e0e942418037109e15f2044c64b0666193a03ec6e500f3022438f40198cce0ccc335401780ba005c00c8673044a195c2b281890f9901a61c8860280c301143bd863c808b08ac112861e8087017c12e81c70089010620786c8802f017400b81890032085c0208227044a12fc00c82170efa01740c48019042e129c1b38225094a107c20782948083005c020805d0312006410b861f0456102a020c01705fe006201fc0af085d00860f1805b01a60c2c16982b4802f00fc00b868b00861bfc0908671012e006410d86390e421c7410b8017061e072421780a5015e1bdc0108041086e10cc1e088950d4501060e4805b0bea00d4020846b03c60cb42d8838f020e07f2020c05b092601841f381cb00820aec08e40418392016c083804103fa09f2021c6710d1607440158523069a1c2201fc0190452010c2934027807e053c0134061892612e4106832902fe0ad2021c0190452086c30f871d0926010c0304063814e0c3c107401980ba006436586e10bee005c187868d0ce600c404b831303a20f6c29685350a66135405587290e661c8c2a882e902aa018c38081210986088c137870d006e019c0dd81a10312133c26885010a3603dc0b6870b02ba04ec38881310e0e1ee414083cf0f11018e00c805d002e1a3433982650bb1010e2e983e7024e0bd412f826102f61c541fb84b30b0a01a4361401980c60c3c19a801900c6017405c80e9031200be017843702ce0f041f4889508d20efc15e40198032018c1878334803300d4031831f0032028c03e80e10122010c38186fd0d121efc39d8312808700c40488117002e038c1aa85630a9e166c27c826f00f2030442b803b020219f434383ad0f7e0fc40d180430ae5040604883550ac614ec18981d105d214d43d9815702b21ccc139859510de1b5a071c0310d7e1b540a2868481c301740c480630032024406c830f105603bc1a5838f0612158c19684f901c101f602e80a3031200d403180190122045c06c8017061e1744331866f0cb219ac23a835500fa03bc33683ad0f7e0fc42b585730ade16642a984dd0a1a1c8c13780790182038c26b81a3015600ec0c5850081df20ac1bb80d7882e1d9416580ef07b101f61c7830900fa0cb43ef80a5032d028e031801902ca035c0188091022e005c1ad84c30a5e158c35f86d50dfa074429d80f70ee9018e02e806303120064187802b021a029c1078117002e028c0808659070a1a1a080c017015e09941ce866c814707b404886830da61aec33486f50266206a031c019002e00ac19880630d16148c132867080c707b40488117002e0d6c0d882fb0426028c0c787cf09fa19e432c8573015a02a408087b30522)))) (q (q (q (ReplayFast.packedGroup 6 0x1ab433b88770d55012e25584a7091609e2023c09d00b1010e17d81d1012e063413287410f6603cc032835b02450106129801981f60eba00ac2e111220e1a002c015000a0064015c28d090e12b420f81c90ec22084222836f086a10f200cc017090e00643ab841f04721d843b382cb074e0ddc05a802780aa0d1200cc23d079a01bc2524015804e012c0268005004e00cc0298293039200540db81a5053a060c121802b01b201042fa86ff0dee1c1409081390a761c4c0f4813b00321c2400ec21100aa0072020c2430062005c23f84c300821afc2f586fb015e04e41fd853b0a7e024c04387130a8a157402181e9040a044c09f8046804f0ccc0134015802a009c19980530056012e297868a8057013400b804b011e18e4261802a806707240a88559083618241de844b059201b402b80330a61012e3f386a700f2032437b4015804e0134029800500b60ccc030823703920054024c14f009207f4366804b0822002200ac04d000a009c199805300b6018402c8015098616c202cc23703c603d200ac333046e0054024804b029e0724366806b03f9012e1b28882802b08dc02d8059002a0dc40f1804a80c3141c04f8121010602742c785b10b5a02bc114804e80b308dc02d8507002a078c03d804a80a70cbc013404d8ce2009c1998526804f01f404180170dda1adc2f1800503061a0403086e503d602bc02c81290c5a024c04381d10c5e009c14e847f048604e429d853f0e2615142ae80eb0406081409680430226011e02387d68087090c09c853b0e2603ac0e8847f0a8a080c09684cb0a3e131c29482050e1e067c0bc81c1055601343eb4027802e1bb402c8129046e005c3728085027214ec26187130dce03ac09d802704be098402180530ea1009e24980270971021611b805b0926090444488270b3a01240138085020a0e52042c3451105009e02d8493046e209c2ce814f0092070c42a838d004e1d42030c01700c21bb2013c049029e071c27880270be20b44262407d802e1bb402c81290d020214044812100f9022600280170dda01643408129010a1b9405783fb053a1c7c2968729027209043738889071a01f424980170222045c317823700b6209c2ce814f0092070c3a881c70785021600b806189860cc43734059802e199a027c4f30e3d011e19f833d06450066057847705220fc400c872709ee055406380be807f023c38f402f86f20c9a00fc2890ad10066057857503260c9c1bc8888800b00fc0028017009e0064030863d0c9618fc044832f00b2193200cc117095a121c00b822b00321a0433c85d50cfa136c32c83970062023c19780350d061a1c0a181ef0a7214b429a853309aa00e401d859909fe142c3918551017602a4056801f048209bc0de81dd09a213a402881d507621694281851d004a1a240af84370d2e04d425a839502ea061c19b80cc804b0fc4148887310fa0f7a00fc4430ec610ac34483ad07e21faa00cc22b003e00bc00c822b052600d408b84ad090e009423b80af00b21744331865f0cda011c27b85210a9a16242c88877017e020c0468085006e00ec048826f037606f4051866f086e1e6c1f78445112a112425a815507fe1b0c175837903ea0cdc3d0839f0a7e09fc1ab80dd0aba139c193874705360f22051c085011a02bc23b83ad07e20a44393815502ae05b400084cb02761694267837f064e21942be838701fe100c1f980db0321024632f86630ba20904125824d11121d8c27483790cde131c0ab8480808f02bc14987290aea0244023844f03e9024623b824111121d8c1bc884d0cdd009611581170cd21bcc36986bb0062074404780b3028614b429a87750e52166427f8039007602ec04881e7004a03dc0dd83ff0f2a1bd2048c6bb0da6090412581f108861d8c2ca842b0dea0ec407c4059811e07443ad8876806b105424384ad082e016441081368033005c00c402f822e005c33386e503a2023c0578838803f0cbc00b8091072e08ac08b84870d9e1adc333802f0062074404786eb006a028c37480b302860eb41f8801e8147121c256805901de0d0c1a28341065a090405285e081230cbc243810d0dcd013e00b862f0c3a1884030861f065e00c431880af009e18d4059852d0e5215d409c824111121d8c1bc8785064d013e20b80590b960b8a00fc52d0a6a007c3ba875d0e52166427f803b052e05bc05d81f10ee500fe0028017009e048404886ed0d1618e4338832f0062023c37b803f015e21dc3f080a281230014261804f802e022404880170056136c11680198032023c38f853509fe045c00b804f015e02ea033c0a50859013e0208333014d0106373832f0de100ae31783330c65007621b82110f6a00741f7401b88c203b2003c4750afa15e42a0851703f6116c1f2400581b2005c0158487000a192c31f85cd0c8a18f41b9817d0ee20744251829d0486001c328832f0c9a02bc09c83fb0a7614fc04980870e26151427f80eb027e132c29583330c9e04843878041017e019c0e08337009e067c3eb8200800f12640d74005802e00ac24384ad0932036400380050d020b9c32c817d09460a741ff80590d0e0cbc0a187930a661c8c14988730d121d8c21b869704c606d41f74007842e089406a8666800b00ac05b837302fa0a7402c80070486076400d8121090e0dcc19784a307fe05f4133840f087a) (ReplayFast.packedGroup 6 0xe001817a8087000c0e2403b80060f9a01bc00300bd00ce02e80050a95007636f801c805f084400e402b8ec60072014c6970039008e172801c8043058400e400d87de0072005c4370039000e0068003001600842d5805d0bf100860068003001616ac00285c8803f074411380990f650076358805d0e16001430b401b834a07a2003c017000a1bbc19786f88003197401886770c0a176c35286a100421aac14980af00461acc00e86af005200ac35683350066190c25e86b50f861ac414880010d1e001c120825104a6006c2968575064e0de425c880f08c2124400f86c0803702bc01885b5016204ec01d840d09ee006c2ba802f0971001e23f80af03a200c41d7842d032614ec29f808f010e024c29685450aba076c1028327060214141bf80ca80031f0c3588291015e00c42ed86a50d4207fc02380870126001c1d781930a7e14b42dd855d0b6a0c9c1928301027a115400082ad10cd001e24986a10d4a176c05781ff008e024c04387c30d620a440188241008612dc25c842b06f20c9c2be80070a6e13740ab85b503b600ec263813b048202bc2ee85db0d4a1fdc35a84930f8612dc25c86b108560de414883270afa001c26e815502b202fc267803701e207140b64043848202bc0e880310bb61a943508115023e010c2da80b10276095c0d4840d0d6a07ec00d87c30a7e12e4358855d06f22132023c1d10062013c38f842d022a047c021c52d097a1ca440384ec805702bc0e880310bb61a941cb83330d52025c027871f085a1d04021806501e614b428a8729100e1192014c0290d4d007632e802300420a4c35586770c0a00ac00e8047072e0ccc354806b0705011e35986050d5602bc14986ad066a012c0248046803b1acc33b80af0d1e06dc00e877f08590126024885c809718943538119009d007601886770bba1a3c00e856d0d6214b414883f100c100ae32e80230d66181433b80210d5602bc14981d1006217742ed86a50d42025c047808701261aa431283330d5a00ac35a8049008e1a3c0db847f009614ec29f87130a8a13fc2ae81e9027e132c01d8813040a00743588291064e0c041bf87d6807700ec08f80be809702bc0e880310bb61a94350813903f6090410886b105220fc40ab82a705d901260e881430e72102429685330e521c8c09c887304820844358402b8c0a025c3548333097a1ab2011c6050cee008435580af0cba04bc01586b500921aa419986ad00961abc026808f0046189406287590d1e190c02a85df02b50136027842d0232095431280c50d1d012e01086ab0c0a1974097802b0d6a19dc02486a906661ab41be80af052600c42e786b105220c9c2be84dd0a82056c347848d02fa01b440240498d561814187809704ca0e0c19a82550d5e1a3c2468062804319dc302865d065e0cc435486ad0092025c256802100a604bc18985350e66012c3dc886f06960344312404b8d52025c3578783100a035c0d3804b02a6058a010c32f0cba0cc402484ad0c0a1aa404b86ad0cee07442ed86a50d421acc1a980210d5e00cc32182330f5e0c4c2b187db08aa116417e852d0a6a135429d87330b7e0c5c037849b04fe0b141ff8405055a01343b587170a9204ec3588157026a05c41f681df05d202ac12d402186621ab419786a90d660d4c32e8605012e012433b81d1078e1ee42b585730ade1ca42ba85370e4615b418985710e721a3c10b80590d4e065409d87530d9a014402d86b10042135c2d583ff03f901ae2bd806a80f3023c43b402b8d5600c4243867703a20b7435480790a5a00d435787370056190a03cc0af090e1ca42ba8561048212e43b18379109a1ac2037c0950c8d01b601188770c49014621b843300a21b02035c1d100620a0404b85db0d4a0bec3dd80af102e15ac2b9803b0e52137409c81fb0176033c0d48512808f190c3a9804680c302bc2ba8193088212ec1934059825e08ca014c217025e08cc01481b6809b0d4c1ec83ff0cee181438f87af09aa11543ee40498a8e1ad2023c05b046e011c02680490b55015e1b1866480ab074c0a1821f03d1014624984b7096a0f0412083790d560e8433b404d80b6011c04f85aa80971aa404b834b0ac613e4026804b00a202944198624809b0e5c02983750c4a028402640538062137c243807e8097200c25180510142012a028c803094608841dd837a80970e5c0258376809b046435484a30046129410b834b0ac613e405d80a50bba042443a83d107b219dc234813b02a615c415785350102142c06f404b868e0d0c08483d107b211a40a980810b5500e602e86ef004b005c30d4023812e023c35483730c49003e0258023001e053401c86ae8047008c2d58025042e197409d808303de14d427f809d0c4a01343024025804a012e19986ac804b014c3578025097a1acc18d804a80730094302865d004604ec2d5812b010619dc2b8852d0a6a1ca42ba84ff0ca6074401880830bb61a94350837d015e04e419181fb017602f40d482590606047c267803909950096302865d0062008c041813b0bb61a9435a8333065e1ab433b86ab052607442b880af0a5a14d429987290b3213fc391813903f621dc05d82410352033c312811f0422014404e86b10b4616ac1d680250296190a029c65d0046020c09d8151029a190c2d5809d0c0a189411881ef0a6a13fc026c333065e)) (q (ReplayFast.packedGroup 5 0x1ba2004c011001200ce01985ae812b0bec1d68281013e218a045c0a50d5d020e0c180a881030a3404a407d8eae0252036c7670129019e11e809480cb107c04a405581161f6200cc0fd0031014e287832080470eb4011404f8e4a0152021c0430c36017430240438086013c03e879c8087121c40286150ec2107420785c300de01341d683ff00c2017c308860f07e2008e26b809f0b2100760058023009a203c23084910b8600740b38894804712c4021806d00de012c16680230b85013e04180650b8501263bb84f51081007e0e882fb003e013c1a588050c31003e2fd80a10c0a183c05580a301320d2c2128095001e08ac300801f01ca0be417d8535012e1844285873300c20c5c08d827f05b2030c20b804900a60f640d9846902a608542d7824100ce0202055c00f100902a601c805d001e105c4158431009208fc21a8840814f0dbc3b040a5802e1852051c0890ce6017432e409f88e60a442ba85991032082a044c5ff000a197201ec2ef049200f2016c5110a2e00b401e84e10a39021e21a8089101d00de0438036812f0ef40f0846c811312dc0878088808f01ec023402d87be0f8c0d5802c812b17f4321805d000a195a01fc2c30672027c42540238526008a012c227007d006e00d84df09460dcc01c86b48037103c04a87590cae025c04a867310561c1c0a1869f043e1ad4339869f03a60094377832f0df21a3400d861b048621ea04bc199012b0d9c3cf40638972040c023403780c600da021c0710966010c224405980c20a4a029c3d107a609fc09d83fd062d003e24c846108f21234244848b09be003c04a813b082e017414e81510cba014c35486a10c860f440e982bf043e09fc16784ab03d219dc302823f0a5a14d412a83db012e03642a187330156080c10287ad062e05dc17e885100b21424051405980b20d72051c0590f11027e02c8554813b01640a44095891612241e3855f001e0254245848908c20f5c25582cf0fe50256230849f07a5014e02e86c0801f1224245828909be118c23083d107aa127418e805d001d013e11a804e806b00d40294093844a02ca048c39706ed023e1cb8334811b0e5c05a4089872e0e52023c3a9008d021e0928046810b0d84023408386be011a03fc3a3008d01f61d3804680f70bd40234071871a011a037c389008d01b61c5804680d70bc4023406586d2011a031c127008d0186198804680bf0ccc023405b85aa20c202cc60b0d4a017400286e080a720ac1b7836306321e64424405185021d72027c09906b61eca026c00b0969012e0058049896e12d42228071021e00ec0d68262808f011c02e86ac808f1ab438080050c25) (ReplayFast.packedGroup 4 0x18c21f806b07a610f42338068800701bc03f80710b8610640014033896a12e421c803b006e011a011c05b010a170a00cc30f0002022400a80050116181c00884ad007a08a417d85c70276008c0a9814d08ae11ec23e803303d201d429685350e5215d4399820b06f20064444803f05ee0ba404d819b0b01008e2568001011200142e38015007a04ec011829d045200b417d830f006200440b48153029a05ac045803303a2007c07581e30bf614b42ba85a904160eac1bc846d101e12d425c830d087200ec15e803700f601ca011c22908fe008a01ec0430c3100b618784ad08f2124c0ca802d053a04ec011402d891e025c008402385f60a4401884a90f2609d41da83b30a5a14d42a185750e66082c3e380fb007e026403b8787067a015200ac3ad07e200543c885910b2e027c29b8493021500560028147002a008c243861880470fc414083ad0522025404f8023058e155c3c7803d0541005614080050b8e08a40eb813f028e0fc414083ad05f60a4401884ad013a11e4249829d03a6117c27580530a221c8c28b802d0a7601043c784d707720f7c20081590029027609f8143028e0fc41d6830f012a027c011834f0ad61004138809c812f118424883d507a60b442e140138576123c043400980260022045c6770d02005c30040118116))) (q (q (ReplayFast.packedGroup 3 0x4c14e8003095a10c4047823b063e001c0074015895a20840538008802707fc2438003000212b400a8035065e004c1498089003a002c0158029001a0084131401d800a185402b876107fe019402780b8802b006400081ff0112086400a80050c1d006624380030002012c026808f081e10741c78008802b02240458001090e000c00a806500fa01b43b0806705960244013808c802b005c041801102860fc414083ad0eb9000e00a8001000a000c02f860e802b00040028059003a00ba001c001000a000c030861080070c3c00080050b8e022400a802d0022022c00c840d003e17ec0118003096a12e4019843904c6) (ReplayFast.packedGroup 2 0x5414986010c2a074404981430a5a14cc394872310e6002c01587b700190056002800080130004009829d0022003c00b8015083a002200bc00100260a74008800f090e000c19780868023121c11d80c5002e0122007c019001e00441d6800107e2004c14e8081011201140a180050c1e0144300400f8002)) (q (ReplayFast.packedGroup 1 0x2600280010006017400d85b8800b0004001805f0071000e0008005000600043118001095a004c14e80810022003c01a80890062002441083ff065e) (ReplayFast.packedGroup 0 0x3000a000402e861b001218ec051868d004a14d427f8079000d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724140 : (runProg 6 (evenMask 217) (s1724140,get4 s1724140 0) p1724140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h36 h56 h58 h64 h84 h90 h100 h120 h122 h123 h124
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u124 (R u120 (R u84 Z2691 84) 120) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u108 := (R (R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124) u128 128)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u124 (R u92 (R u84 Z1429 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1438 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1440 84) 92) 124)
  have u44 := (R u108 Z2223 108)
  have good : Claims4 f s1724140 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1468,Z2758,(R (R Z3943 u76 76) u91 91)⟩,⟨Z436,(R u36 Z1726 36),(R u57 Z3116 57),(R Z4041 u91 91)⟩,⟨(R u71 Z736 71),(R u57 Z2076 57),Z3439,Z4152⟩,⟨(R Z1072 u69 69),Z2394,Z3752,(R Z1072 u69 69)⟩⟩,⟨⟨(R u65 Z68 65),Z1506,(R u120 Z2795 120),(R Z3963 u91 91)⟩,⟨(R (R Z489 u76 76) u90 90),(R (R u36 Z1839 36) u44 44),Z3204,(R Z4065 u96 96)⟩,⟨Z777,(R Z2191 u44 44),Z3527,Z777⟩,⟨(R u7 Z1135 7),(R u108 Z2462 108),Z3823,(R u7 Z1135 7)⟩⟩,⟨⟨Z264,Z1553,(R u120 Z2889 120),Z4001⟩,⟨(R (R Z572 u28 28) u44 44),(R u37 Z1908 37),(R u64 Z3274 64),Z4090⟩,⟨Z881,(R u101 Z2304 101),Z3579,Z881⟩,⟨(R (R Z1205 u20 20) u56 56),(R u121 Z2529 121),Z3879,(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨Z334,Z1595,(R u121 Z2939 121),(R Z4021 u90 90)⟩,⟨Z675,(R u37 (R u7 Z1974 7) 37),Z3357,Z4130⟩,⟨(R u84 Z950 84),Z2359,Z3665,(R u84 Z950 84)⟩,⟨(R u121 Z1279 121),Z2616,Z3920,(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1487,Z2771,(R Z3947 u76 76)⟩,⟨Z444,Z1755,(R u121 Z3136 121),(R Z4045 u91 91)⟩,⟨(R u71 Z745 71),(R u121 Z2102 121),Z3449,Z4160⟩,⟨Z1080,Z2411,Z3758,Z1080⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1513,Z2804,Z3967⟩,⟨Z497,(R (R u36 Z1844 36) u44 44),(R Z3209 u122 122),(R Z4070 u96 96)⟩,⟨(R (R Z809 u76 76) u96 96),(R u108 Z2197 108),Z3546,(R (R Z809 u76 76) u96 96)⟩,⟨(R u7 Z1146 7),(R Z2485 u128 128),Z3833,(R u7 Z1146 7)⟩⟩,⟨⟨Z290,Z1557,(R (R u120 (R Z2910 u116 116) 120) u128 128),Z4007⟩,⟨Z609,(R u101 Z1932 101),Z3321,Z4100⟩,⟨(R Z887 u20 20),Z2325,Z3612,(R Z887 u20 20)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z2562 u58 58),(R Z3896 u76 76),(R u120 (R u84 Z1221 84) 120)⟩⟩,⟨⟨(R u7 Z341 7),(R u64 Z1610 64),(R u121 Z2943 121),(R Z4026 u90 90)⟩,⟨Z701,(R u101 (R u71 Z2000 71) 101),Z3384,Z4134⟩,⟨(R u92 (R u84 Z1007 84) 92),Z2369,Z3696,(R u92 (R u84 Z1007 84) 92)⟩,⟨(R (R Z1310 u28 28) u58 58),(R (R Z2641 u116 116) u123 123),Z3924,(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1497,(R u120 Z2783 120),(R Z3952 u76 76)⟩,⟨Z453,(R u36 Z1773 36),(R u121 Z3143 121),Z4052⟩,⟨Z758,(R (R Z2138 u44 44) u58 58),Z3467,Z758⟩,⟨Z1101,Z2424,Z3775,Z1101⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1517,(R Z2830 u56 56),Z3972⟩,⟨Z514,(R u101 Z1891 101),Z3253,(R Z4074 u96 96)⟩,⟨(R u1 Z827 1),(R u124 (R u108 Z2255 108) 124),Z3566,(R u1 Z827 1)⟩,⟨(R u71 Z1169 71),(R u57 Z2497 57),Z3841,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1564,(R u57 Z2921 57),Z4011⟩,⟨Z629,(R u101 Z1937 101),Z3328,Z4115⟩,⟨(R u84 Z903 84),Z2340,Z3616,(R u84 Z903 84)⟩,⟨(R u57 Z1239 57),(R (R Z2588 u116 116) u122 122),(R Z3903 u90 90),(R u57 Z1239 57)⟩⟩,⟨⟨(R u71 Z370 71),(R u37 (R u1 Z1666 1) 37),(R u57 Z3012 57),(R Z4032 u90 90)⟩,⟨Z705,(R u120 Z2051 120),Z3390,Z4140⟩,⟨Z1024,Z2373,Z3713,Z1024⟩,⟨Z1358,(R u36 Z2650 36),Z3930,Z1358⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1501,(R u120 Z2791 120),(R Z3958 u76 76)⟩,⟨Z459,(R u36 Z1825 36),Z3158,Z4058⟩,⟨Z771,(R u108 Z2154 108),Z3488,Z771⟩,⟨Z1126,(R u64 Z2438 64),Z3784,Z1126⟩⟩,⟨⟨(R u36 Z156 36),Z1535,(R u120 Z2841 120),Z3978⟩,⟨Z551,(R u101 Z1898 101),(R (R Z3260 u123 123) u128 128),Z4086⟩,⟨Z859,(R u37 Z2278 37),Z3572,Z859⟩,⟨(R u71 Z1175 71),(R u121 Z2516 121),Z3868,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z330 71),Z1572,(R u57 Z2926 57),(R (R Z4017 u90 90) u91 91)⟩,⟨Z652,(R u101 Z1941 101),Z3337,Z4121⟩,⟨Z935,Z2346,Z3653,Z935⟩,⟨(R u57 Z1248 57),(R (R Z2593 u116 116) u122 122),Z3908,(R u57 Z1248 57)⟩⟩,⟨⟨(R u1 Z392 1),(R u101 (R u65 Z1698 65) 101),Z3105,(R Z4036 u91 91)⟩,⟨(R u7 Z722 7),Z2064,Z3433,Z4146⟩,⟨(R Z1046 u5 5),Z2382,Z3721,(R Z1046 u5 5)⟩,⟨(R Z1364 u28 28),(R u101 Z2736 101),Z3938,(R Z1364 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1469,Z2760,(R Z3944 u76 76)⟩,⟨Z440,(R u36 Z1727 36),(R u57 Z3118 57),(R Z4042 u91 91)⟩,⟨(R u71 Z739 71),(R u57 Z2080 57),Z3443,Z4153⟩,⟨Z1076,Z2401,Z3753,Z1076⟩⟩,⟨⟨(R u65 Z69 65),Z1507,Z2796,Z3964⟩,⟨(R (R Z492 u76 76) u90 90),(R (R u36 Z1840 36) u44 44),(R (R Z3205 u122 122) u128 128),(R Z4066 u96 96)⟩,⟨Z782,(R Z2193 u44 44),Z3530,Z782⟩,⟨(R u7 Z1139 7),(R u108 Z2466 108),Z3824,(R u7 Z1139 7)⟩⟩,⟨⟨(R Z269 u5 5),Z1554,(R (R u120 (R Z2906 u116 116) 120) u128 128),(R Z4002 u96 96)⟩,⟨Z599,(R u37 Z1910 37),(R u64 Z3280 64),Z4092⟩,⟨Z882,(R u101 Z2307 101),Z3589,Z882⟩,⟨(R u84 Z1209 84),(R u121 Z2532 121),Z3880,(R u84 Z1209 84)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1600 u91 91) u96 96),(R u121 Z2940 121),(R Z4023 u90 90)⟩,⟨Z678,(R u101 (R u71 Z1988 71) 101),Z3359,Z4131⟩,⟨(R Z969 u91 91),Z2361,Z3666,(R Z969 u91 91)⟩,⟨(R u121 Z1280 121),Z2618,Z3921,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1494,Z2773,(R Z3949 u76 76)⟩,⟨Z450,Z1758,(R u121 Z3137 121),(R Z4048 u91 91)⟩,⟨(R u71 Z746 71),(R u121 Z2106 121),Z3456,Z4161⟩,⟨Z1092,Z2414,Z3759,Z1092⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1514,Z2806,Z3969⟩,⟨Z499,(R u37 Z1885 37),(R (R Z3210 u122 122) u128 128),(R Z4071 u96 96)⟩,⟨Z811,(R u108 Z2201 108),Z3547,Z811⟩,⟨(R u7 Z1148 7),Z2488,Z3835,(R u7 Z1148 7)⟩⟩,⟨⟨Z293,Z1558,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z4008⟩,⟨(R Z621 u5 5),(R u101 Z1933 101),Z3322,Z4101⟩,⟨(R u84 Z891 84),Z2329,Z3613,(R u84 Z891 84)⟩,⟨(R u120 Z1224 120),(R Z2563 u58 58),Z3898,(R u120 Z1224 120)⟩⟩,⟨⟨(R u71 Z362 71),(R u64 Z1615 64),(R u121 Z2944 121),(R Z4027 u90 90)⟩,⟨Z702,Z2011,Z3385,Z4135⟩,⟨(R u92 (R u84 Z1010 84) 92),Z2370,Z3707,(R u92 (R u84 Z1010 84) 92)⟩,⟨(R (R Z1311 u28 28) u58 58),(R (R Z2642 u116 116) u123 123),Z3925,(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1498,Z2784,(R Z3953 u76 76)⟩,⟨Z454,(R Z1813 u100 100),(R u121 Z3144 121),Z4055⟩,⟨Z764,(R (R Z2140 u44 44) u58 58),Z3469,Z764⟩,⟨Z1121,Z2427,Z3776,Z1121⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1518,(R u120 Z2833 120),Z3973⟩,⟨Z519,(R u101 Z1892 101),Z3257,(R Z4077 u96 96)⟩,⟨(R u1 Z830 1),(R u124 (R u108 Z2261 108) 124),Z3568,(R u1 Z830 1)⟩,⟨(R u71 Z1171 71),(R u57 Z2499 57),Z3854,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z319 71),Z1565,(R u57 Z2922 57),Z4012⟩,⟨Z631,(R u101 Z1938 101),Z3331,Z4116⟩,⟨(R u84 Z906 84),Z2341,Z3619,(R u84 Z906 84)⟩,⟨(R u57 Z1242 57),(R (R Z2589 u116 116) u122 122),(R Z3904 u90 90),(R u57 Z1242 57)⟩⟩,⟨⟨Z386,(R u37 (R u1 Z1677 1) 37),(R u57 Z3013 57),(R Z4033 u90 90)⟩,⟨(R u7 Z713 7),(R u120 Z2053 120),Z3424,Z4141⟩,⟨Z1025,Z2374,Z3715,Z1025⟩,⟨Z1360,(R u37 Z2716 37),Z3935,Z1360⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1502,(R u120 Z2792 120),(R Z3959 u76 76)⟩,⟨Z460,(R u36 Z1828 36),(R Z3183 u58 58),Z4059⟩,⟨Z774,(R u108 Z2156 108),Z3501,Z774⟩,⟨Z1127,Z2439,Z3786,Z1127⟩⟩,⟨⟨(R u36 Z159 36),Z1536,Z2843,Z3979⟩,⟨(R (R Z569 u28 28) u44 44),(R u101 Z1901 101),(R (R Z3262 u123 123) u128 128),Z4087⟩,⟨Z864,(R u37 Z2287 37),Z3574,Z864⟩,⟨Z1182,(R u121 Z2519 121),Z3873,Z1182⟩⟩,⟨⟨(R u71 Z331 71),Z1577,(R u57 Z2927 57),(R Z4018 u90 90)⟩,⟨Z657,(R u37 (R u7 Z1962 7) 37),Z3338,Z4123⟩,⟨(R Z938 u20 20),Z2348,Z3656,(R Z938 u20 20)⟩,⟨(R u57 Z1250 57),Z2594,(R Z3909 u96 96),(R u57 Z1250 57)⟩⟩,⟨⟨(R u1 Z398 1),(R u101 (R u65 Z1703 65) 101),(R u57 Z3110 57),(R Z4037 u91 91)⟩,⟨(R u7 Z723 7),(R u57 Z2067 57),Z3434,Z4147⟩,⟨Z1051,Z2383,Z3722,Z1051⟩,⟨(R Z1365 u28 28),(R u101 Z2742 101),(R Z3939 u76 76),(R Z1365 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1470,Z2762,(R (R Z3945 u76 76) u96 96)⟩,⟨Z441,(R u36 Z1728 36),(R u57 Z3123 57),(R Z4043 u91 91)⟩,⟨(R u71 Z740 71),(R u121 Z2096 121),Z3445,Z4156⟩,⟨Z1077,Z2404,Z3756,Z1077⟩⟩,⟨⟨(R u65 Z71 65),Z1511,Z2797,(R Z3965 u96 96)⟩,⟨Z493,(R (R u36 Z1842 36) u44 44),(R (R Z3206 u122 122) u128 128),(R Z4068 u96 96)⟩,⟨Z788,(R Z2194 u44 44),Z3531,Z788⟩,⟨(R u7 Z1141 7),(R u108 Z2468 108),Z3825,(R u7 Z1141 7)⟩⟩,⟨⟨Z287,Z1555,(R (R u120 (R Z2907 u116 116) 120) u128 128),Z4003⟩,⟨Z602,(R u37 Z1911 37),Z3317,Z4094⟩,⟨Z883,(R u101 Z2310 101),Z3591,Z883⟩,⟨(R u120 (R u84 Z1215 84) 120),Z2537,Z3881,(R u120 (R u84 Z1215 84) 120)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1604 u91 91) u96 96),(R u121 Z2941 121),(R Z4024 u90 90)⟩,⟨Z696,(R u101 (R u71 Z1997 71) 101),Z3372,Z4132⟩,⟨(R u92 (R u84 Z998 84) 92),Z2362,Z3670,(R u92 (R u84 Z998 84) 92)⟩,⟨(R (R Z1282 u90 90) u91 91),Z2620,Z3922,(R (R Z1282 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1495,(R u120 Z2780 120),(R Z3950 u76 76)⟩,⟨Z451,(R Z1760 u100 100),(R u121 Z3138 121),(R Z4049 u91 91)⟩,⟨(R u71 Z748 71),(R u121 Z2109 121),Z3458,Z4167⟩,⟨Z1098,Z2418,Z3762,Z1098⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1515,Z2817,Z3970⟩,⟨Z500,(R u37 (R Z1888 u5 5) 37),Z3211,(R Z4072 u96 96)⟩,⟨(R u1 Z817 1),(R Z2222 u123 123),Z3563,(R u1 Z817 1)⟩,⟨(R u71 Z1163 71),(R u57 Z2490 57),Z3839,(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 Z304 7),Z1559,(R u57 Z2919 57),Z4009⟩,⟨(R Z625 u5 5),(R u101 Z1934 101),Z3324,Z4102⟩,⟨(R u84 Z894 84),Z2330,Z3614,(R u84 Z894 84)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z2565 u58 58),Z3901,(R u120 (R u84 Z1227 84) 120)⟩⟩,⟨⟨(R u71 Z367 71),(R u64 Z1616 64),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4028 u90 90)⟩,⟨Z703,(R u36 Z2029 36),Z3386,Z4138⟩,⟨(R (R u84 Z1019 84) u116 116),Z2371,Z3708,(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z2644 u116 116) u123 123),Z3926,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1499,Z2788,(R Z3954 u76 76)⟩,⟨Z455,(R Z1814 u100 100),(R u121 Z3149 121),Z4056⟩,⟨Z765,(R (R Z2141 u44 44) u58 58),Z3472,Z765⟩,⟨Z1123,Z2430,Z3780,Z1123⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1519,(R u120 Z2834 120),Z3974⟩,⟨(R (R Z540 u76 76) u91 91),(R u101 Z1895 101),(R (R Z3258 u123 123) u128 128),(R Z4078 u96 96)⟩,⟨Z833,(R u108 (R (R Z2271 u76 76) u100 100) 108),Z3569,Z833⟩,⟨(R u71 Z1172 71),(R u57 Z2503 57),Z3861,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z320 71),Z1566,(R u57 Z2924 57),Z4015⟩,⟨Z632,(R u101 Z1939 101),Z3333,Z4118⟩,⟨Z917,Z2342,Z3620,Z917⟩,⟨(R u57 Z1244 57),(R (R Z2591 u116 116) u122 122),(R Z3905 u91 91),(R u57 Z1244 57)⟩⟩,⟨⟨Z387,(R u37 (R u1 Z1678 1) 37),(R u57 Z3014 57),(R Z4034 u91 91)⟩,⟨(R u7 Z716 7),(R u120 Z2057 120),Z3427,Z4142⟩,⟨Z1028,Z2375,Z3716,Z1028⟩,⟨(R Z1362 u28 28),(R u37 Z2719 37),Z3936,(R Z1362 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1504,(R u120 Z2793 120),Z3961⟩,⟨Z473,(R u36 Z1831 36),Z3192,Z4063⟩,⟨Z775,(R Z2168 u122 122),Z3505,Z775⟩,⟨Z1128,(R u64 Z2451 64),Z3789,Z1128⟩⟩,⟨⟨(R Z162 u20 20),Z1546,Z2858,(R Z3999 u90 90)⟩,⟨(R (R Z570 u28 28) u44 44),(R u101 (R Z1904 u69 69) 101),(R u64 Z3267 64),Z4088⟩,⟨Z869,(R u37 Z2291 37),Z3577,Z869⟩,⟨Z1184,(R u121 Z2523 121),Z3875,Z1184⟩⟩,⟨⟨(R u71 Z332 71),Z1579,(R u57 Z2928 57),(R (R Z4019 u90 90) u96 96)⟩,⟨Z659,(R u37 (R u7 Z1971 7) 37),Z3339,Z4128⟩,⟨(R Z940 u20 20),Z2353,Z3658,(R Z940 u20 20)⟩,⟨(R u57 Z1251 57),Z2604,(R Z3910 u96 96),(R u57 Z1251 57)⟩⟩,⟨⟨(R u65 Z424 65),(R u101 (R u65 Z1704 65) 101),(R u57 Z3111 57),(R Z4039 u91 91)⟩,⟨(R u7 Z725 7),(R u57 Z2070 57),Z3436,Z4148⟩,⟨Z1054,Z2388,Z3724,Z1054⟩,⟨(R Z1366 u28 28),Z2748,(R Z3941 u76 76),(R Z1366 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1476,Z2770,(R Z3946 u76 76)⟩,⟨Z443,Z1729,(R u121 Z3132 121),(R Z4044 u91 91)⟩,⟨(R u71 Z742 71),(R u121 Z2100 121),Z3446,Z4157⟩,⟨Z1079,Z2406,Z3757,Z1079⟩⟩,⟨⟨Z87,Z1512,Z2799,Z3966⟩,⟨Z496,(R (R u36 Z1843 36) u44 44),(R (R Z3207 u122 122) u128 128),(R Z4069 u96 96)⟩,⟨Z799,(R Z2195 u44 44),Z3545,Z799⟩,⟨(R u7 Z1143 7),(R u108 Z2472 108),Z3830,(R u7 Z1143 7)⟩⟩,⟨⟨Z288,Z1556,(R (R u120 Z2909 120) u128 128),Z4004⟩,⟨Z605,(R u37 Z1913 37),Z3319,Z4099⟩,⟨Z884,(R u101 Z2311 101),Z3610,Z884⟩,⟨(R u84 Z1220 84),Z2541,(R Z3895 u76 76),(R u84 Z1220 84)⟩⟩,⟨⟨(R u7 Z340 7),Z1609,(R u121 Z2942 121),(R Z4025 u90 90)⟩,⟨Z699,(R u101 (R u71 Z1999 71) 101),Z3382,Z4133⟩,⟨(R u92 (R u84 Z1001 84) 92),Z2365,Z3689,(R u92 (R u84 Z1001 84) 92)⟩,⟨(R Z1309 u28 28),Z2639,Z3923,(R Z1309 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1496,(R u120 Z2781 120),(R Z3951 u76 76)⟩,⟨Z452,(R Z1761 u100 100),(R u121 Z3142 121),(R Z4050 u96 96)⟩,⟨(R u71 Z751 71),Z2117,Z3465,(R u71 Z751 71)⟩,⟨Z1100,Z2420,Z3763,Z1100⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1516,Z2824,Z3971⟩,⟨Z503,(R u101 Z1890 101),Z3237,(R Z4073 u96 96)⟩,⟨(R u1 Z823 1),(R u124 (R u108 Z2252 108) 124),Z3564,(R u1 Z823 1)⟩,⟨(R u71 Z1165 71),(R u57 Z2493 57),Z3840,(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z314 7),Z1560,(R u57 Z2920 57),Z4010⟩,⟨Z628,(R u101 Z1936 101),Z3327,Z4114⟩,⟨(R u84 Z902 84),Z2335,Z3615,(R u84 Z902 84)⟩,⟨Z1235,(R Z2566 u58 58),Z3902,Z1235⟩⟩,⟨⟨(R u71 Z368 71),(R Z1627 u28 28),(R u57 Z3011 57),(R Z4029 u90 90)⟩,⟨Z704,(R Z2035 u56 56),Z3388,Z4139⟩,⟨Z1023,Z2372,Z3712,Z1023⟩,⟨(R (R Z1314 u28 28) u58 58),(R (R Z2645 u116 116) u123 123),Z3928,(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1500,(R u120 Z2790 120),(R Z3955 u76 76)⟩,⟨Z456,(R u36 Z1822 36),(R u121 Z3150 121),Z4057⟩,⟨Z770,(R (R Z2143 u44 44) u58 58),Z3477,Z770⟩,⟨Z1124,Z2435,Z3783,Z1124⟩⟩,⟨⟨Z141,Z1534,(R u120 Z2837 120),Z3975⟩,⟨(R (R Z544 u76 76) u91 91),(R u101 Z1896 101),(R (R Z3259 u123 123) u128 128),Z4085⟩,⟨(R u65 Z847 65),Z2276,Z3570,(R u65 Z847 65)⟩,⟨(R u71 Z1174 71),(R u57 Z2506 57),Z3866,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1571,(R u57 Z2925 57),Z4016⟩,⟨Z635,(R u101 Z1940 101),Z3335,Z4120⟩,⟨Z932,Z2344,Z3652,Z932⟩,⟨(R u57 Z1245 57),(R Z2592 u122 122),(R Z3906 u91 91),(R u57 Z1245 57)⟩⟩,⟨⟨(R u1 Z389 1),(R u101 (R u65 Z1692 65) 101),(R u57 Z3015 57),(R (R Z4035 u91 91) u96 96)⟩,⟨(R u7 Z720 7),(R Z2059 u100 100),Z3432,Z4145⟩,⟨Z1032,Z2377,Z3718,Z1032⟩,⟨(R Z1363 u28 28),(R u101 Z2729 101),Z3937,(R Z1363 u28 28)⟩⟩⟩,⟨⟨⟨Z61,Z1505,(R u120 Z2794 120),(R Z3962 u90 90)⟩,⟨Z484,(R u36 Z1834 36),Z3193,Z4064⟩,⟨Z776,Z2170,Z3521,Z776⟩,⟨(R u7 Z1132 7),(R Z2457 u44 44),Z3791,(R u7 Z1132 7)⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z1547 u90 90) u96 96),(R u120 Z2888 120),(R Z4000 u91 91)⟩,⟨(R (R Z571 u28 28) u44 44),Z1905,(R u64 Z3268 64),Z4089⟩,⟨Z873,(R u37 Z2294 37),Z3578,Z873⟩,⟨Z1196,(R u121 Z2525 121),Z3876,Z1196⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1594,(R (R u57 Z2929 57) u58 58),(R Z4020 u90 90)⟩,⟨Z673,(R u37 (R u7 Z1973 7) 37),Z3341,Z4129⟩,⟨(R Z942 u20 20),Z2358,Z3663,(R Z942 u20 20)⟩,⟨(R u57 Z1253 57),Z2615,Z3914,(R u57 Z1253 57)⟩⟩,⟨⟨(R u65 Z430 65),Z1712,(R u57 Z3112 57),(R Z4040 u91 91)⟩,⟨Z728,(R u57 Z2074 57),Z3437,Z4151⟩,⟨Z1058,Z2389,Z3746,Z1058⟩,⟨Z1447,Z2753,(R (R Z3942 u76 76) u90 90),Z1447⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724140 ok1724140)
