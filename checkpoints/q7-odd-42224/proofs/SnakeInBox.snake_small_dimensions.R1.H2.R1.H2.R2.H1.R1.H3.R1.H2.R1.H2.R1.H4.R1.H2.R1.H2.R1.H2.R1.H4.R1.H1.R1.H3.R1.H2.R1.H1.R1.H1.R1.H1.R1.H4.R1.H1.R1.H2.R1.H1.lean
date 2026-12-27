import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2295883 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138548935098396) (lf 57349) (lf 57349)) (lf 58827831894059) (lf 1531270608053633044) (lf 3187075)) (node (node (lf 9731940489) (lf 105565599039546) (lf 9731940489) (lf 9731940489)) (lf 132504104607917) (lf 105181121517887267174711324) (lf 3309873)) (node (node (lf 10404368998033204142098) (lf 16644735060) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 69823350956063) (lf 128108608430249) (lf 3408225)) (node (lf 2885984291) (lf 647245) (lf 1007735) (lf 12080701492))) (node (node (node (lf 581639) (lf 16644374568) (lf 581639) (lf 581639)) (lf 130303739125925) (lf 12618104422856248573974) (lf 3227913)) (node (node (lf 46731190542357) (lf 13893107776) (lf 46731190542357) (lf 46731190542357)) (lf 12148048020) (lf 8265136760400524181660) (lf 3277119)) (node (node (lf 990879889489084556) (lf 138553901154406) (lf 990879889489084556) (lf 990879889489084556)) (lf 140200551833759) (lf 7584194667) (lf 3506535)) (node (lf 24741763391493) (lf 6241787981) (lf 8523833451) (lf 14362402902))) (node (node (node (lf 110511187435657) (lf 16644407340) (lf 110511187435657) (lf 110511187435657)) (lf 12819243183) (lf 123709622493385) (lf 3375385)) (node (node (lf 17044108140563) (lf 2031683) (lf 17044108140563) (lf 17044108140563)) (lf 104466155389082) (lf 53332690051105) (lf 3408201)) (node (lf 12819095703) (lf 5704851525) (lf 139104127393965) (lf 3359091)) (node (lf 56627600613411) (lf 647239) (lf 14093884496544902529086) (lf 98966247473176))) (node (node (node (lf 1302673) (lf 138550545711156) (lf 1302673) (lf 1302673)) (lf 62125695672337) (lf 14967087323) (lf 3227943)) (node (node (lf 10330320810210796666888) (lf 14362992726) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 4362510365) (lf 195720318058532) (lf 3424597)) (node (lf 53330676293649) (lf 1035945575865442438) (lf 9372026984762365821102) (lf 3359103)) (node (lf 10920688686960707141640) (lf 101553310987325458780586000) (lf 16980582641) (lf 92369446043676)))) (node (node (node (node (lf 548883) (lf 12215189544) (lf 548883) (lf 548883)) (lf 102816082665643) (lf 990910679573102740) (lf 3260675)) (node (node (lf 11879587985) (lf 13893058618) (lf 11879587985) (lf 11879587985)) (lf 132503030800529) (lf 121510733455517) (lf 3473717)) (node (node (lf 119857371906203) (lf 126458199326806) (lf 119857371906203) (lf 119857371906203)) (lf 106115691405495) (lf 136904835670185) (lf 3514795)) (node (lf 11208532131) (lf 876623) (lf 1007667) (lf 12483354682))) (node (node (node (lf 1630343) (lf 12215222316) (lf 1630343) (lf 1630343)) (lf 1062946280693907620) (lf 122060287959190) (lf 3162383)) (node (node (lf 46732801187861) (lf 126456722931776) (lf 46732801187861) (lf 46732801187861)) (lf 12752183462) (lf 69825498701911) (lf 3440961)) (node (node (lf 2214846487) (lf 139654083887216) (lf 2214846487) (lf 2214846487)) (lf 4362592305) (lf 7584194637) (lf 3162479)) (node (lf 2751766533) (lf 7315497029) (lf 2072701) (lf 15436144742))) (node (node (node (lf 900803498022609030) (lf 102266661453876) (lf 900803498022609030) (lf 900803498022609030)) (lf 12819226791) (lf 119311307448473) (lf 3490073)) (node (node (lf 10256777031044682629126) (lf 13893173320) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12550750362) (lf 1585320401457250336) (lf 3539273)) (node (lf 53328528793629) (lf 97926090784102505085681668) (lf 69826572574827) (lf 3539315)) (node (lf 100616656707747) (lf 1695943) (lf 17114718399) (lf 10201096216))) (node (node (node (lf 1433759) (lf 1491011) (lf 1433759) (lf 1433759)) (lf 62126769446929) (lf 1810525) (lf 3408169)) (node (node (lf 1261025489527668744) (lf 16107044943) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 8389140509) (lf 1612353545167495206) (lf 3359063)) (node (lf 106113677910169) (lf 44535120437257) (lf 62129856716849) (lf 3473791)) (node (lf 1333091880732491784) (lf 5839167571) (lf 16980517057) (lf 102265050841116)))) (node (node (node (node (lf 1409359877) (lf 109962437656616) (lf 1409359877) (lf 1409359877)) (lf 102816082649251) (lf 1761367) (lf 3350935)) (node (node (lf 3422740499) (lf 126456320278586) (lf 3422740499) (lf 3422740499)) (lf 3557187603) (lf 139103322218701) (lf 3391803)) (node (node (lf 6241361941) (lf 139652339056726) (lf 6241361941) (lf 6241361941)) (lf 106115691372719) (lf 1925227) (lf 3424613)) (node (lf 1368227) (lf 1794253) (lf 8523800663) (lf 13422362631))) (node (node (node (lf 40134925950981) (lf 109962706092076) (lf 40134925950981) (lf 40134925950981)) (lf 1433647) (lf 123709622509781) (lf 3293455)) (node (node (lf 117108525703317) (lf 139650862661696) (lf 117108525703317) (lf 117108525703317)) (lf 104465886920854) (lf 69825364418591) (lf 3547567)) (node (lf 4228112407) (lf 12953575585) (lf 8389501005) (lf 3342703)) (node (lf 95119098552483) (lf 14832738501) (lf 16980476124) (lf 2031751))) (node (node (node (lf 95118293082253) (lf 12080242740) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 136903761928345) (lf 3277083)) (node (node (lf 118209782210711) (lf 126457259802696) (lf 118209782210711) (lf 118209782210711)) (lf 4362559517) (lf 1892515) (lf 3260747)) (node (lf 18143888220177) (lf 1630279) (lf 69826572574767) (lf 3219847)) (node (lf 127005875298467) (lf 53331750395977) (lf 17114833137) (lf 116558433779736))) (node (node (node (lf 1187857) (lf 14228570196) (lf 1187857) (lf 1187857)) (lf 106114751783085) (lf 68725718605909) (lf 3522857)) (node (node (lf 119307280507017) (lf 16912449615) (lf 119307280507017) (lf 119307280507017)) (lf 8388976669) (lf 15638257831) (lf 3490135)) (node (lf 106113677861009) (lf 1477224663142154248) (lf 13577312605488510795824) (lf 10201653272)) (node (lf 128104447385737) (lf 5839151123) (lf 16711950529) (lf 10469629980)))) (node (node (node (node (lf 1105927) (lf 117659019165736) (lf 1105927) (lf 1105927)) (lf 26941055131685) (lf 65427317907479) (lf 3514795)) (node (node (lf 46730922074131) (lf 139650460008506) (lf 46730922074131) (lf 46730922074131)) (lf 3557072917) (lf 121510330736797) (lf 3244349)) (node (node (lf 121506572230805) (lf 138553498501216) (lf 121506572230805) (lf 121506572230805)) (lf 105015911309471) (lf 15906726059) (lf 3359079)) (node (lf 2751766563) (lf 1925339) (lf 8523849851) (lf 1695879))) (node (node (node (lf 40134926082057) (lf 117659287601196) (lf 40134926082057) (lf 40134926082057)) (lf 4228243495) (lf 136904298930391) (lf 3211543)) (node (node (lf 116558702772373) (lf 14362001475) (lf 116558702772373) (lf 116558702772373)) (lf 4228341787) (lf 9371954918371161129118) (lf 3211591)) (node (lf 12819112095) (lf 680003) (lf 139104127639725) (lf 3457393)) (node (lf 94569275629730) (lf 14832738445) (lf 69826975227967) (lf 17046757502))) (node (node (node (lf 647199) (lf 123157382692916) (lf 647199) (lf 647199)) (lf 62126769446959) (lf 1794139) (lf 3359011)) (node (node (lf 18143619768341) (lf 139651399532616) (lf 18143619768341) (lf 18143619768341)) (lf 8389091381) (lf 23891640388) (lf 3260753)) (node (lf 53330676293661) (lf 98531217821735768159698950) (lf 110620845065368920025317422) (lf 3441021)) (node (lf 1384489) (lf 62128917192777) (lf 17114800353) (lf 131951596797976))) (node (node (node (lf 5435957257) (lf 16107618416) (lf 5435957257) (lf 5435957257)) (lf 106114751766697) (lf 68725987057741) (lf 3522861)) (node (node (lf 972865490711134344) (lf 117661971955796) (lf 972865490711134344) (lf 972865490711134344)) (lf 35738356244527) (lf 1071984270166769830) (lf 3178845)) (node (lf 8265006124671624741008) (lf 7969930299079227113608) (lf 16175194289) (lf 11275395112)) (node (lf 1044928033423917192) (lf 46734814781461) (lf 1144052860462039232) (lf 123155772080156))))) (node (node (node (node (node (lf 155655) (lf 139648446742556) (lf 155655) (lf 155655)) (lf 10994520702001000833058) (lf 12544200348022960848916) (lf 3195139)) (node (node (lf 10805715081) (lf 12482797626) (lf 10805715081) (lf 10805715081)) (lf 132503030833297) (lf 139103322218715) (lf 3375413)) (node (node (lf 10404369013426501148690) (lf 138552693194836) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 69823216705583) (lf 136905372803273) (lf 3440993)) (node (lf 2886000675) (lf 630851) (lf 974931) (lf 1490951))) (node (node (node (lf 1122439) (lf 138549740404776) (lf 1122439) (lf 1122439)) (lf 130303739125901) (lf 119311441649815) (lf 3326217)) (node (node (lf 29138736029701) (lf 116561118134336) (lf 29138736029701) (lf 29138736029701)) (lf 12148048020) (lf 1826911) (lf 3350935)) (node (node (lf 990878240020267148) (lf 139653412798566) (lf 990878240020267148) (lf 990878240020267148)) (lf 9371810785588751483038) (lf 8389501035) (lf 3359083)) (node (lf 3020234789) (lf 7315529805) (lf 8523833435) (lf 15033171975))) (node (node (node (lf 110512261177481) (lf 138550008840236) (lf 110512261177481) (lf 110512261177481)) (lf 16040468655) (lf 136904298930389) (lf 3408153)) (node (node (lf 47830433718291) (lf 16912449603) (lf 47830433718291) (lf 47830433718291)) (lf 12752216234) (lf 53332689952801) (lf 3424585)) (node (lf 14966579351) (lf 4899512325) (lf 1080994218401956012) (lf 3391859)) (node (lf 56628003282983) (lf 778319) (lf 14093884496544902398014) (lf 12215058456))) (node (node (node (lf 1433745) (lf 139650057355316) (lf 1433745) (lf 1433745)) (lf 35737416572945) (lf 14832853147) (lf 3309863)) (node (node (lf 1261025489527685140) (lf 15034081376) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 8389140533) (lf 195720318058532) (lf 3473749)) (node (lf 87045020344130017658339344) (lf 1646665) (lf 1974385) (lf 3383707)) (node (lf 1333091880732508196) (lf 101553901283135817486237712) (lf 16980582625) (lf 94568469331996)))) (node (node (node (node (lf 9518817198302440767492) (lf 102265856147496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102815948431523) (lf 120960776315028) (lf 3285391)) (node (node (lf 7674638256168252833928) (lf 116560715481146) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8855301943827497320592) (lf 139103053766813) (lf 3506485)) (node (node (lf 119859250970779) (lf 131955757547606) (lf 119859250970779) (lf 119859250970779)) (lf 106115691405487) (lf 1117024664621465800) (lf 3539297)) (node (lf 11476967587) (lf 876635) (lf 679987) (lf 12885426183))) (node (node (node (lf 1122313) (lf 102266124582956) (lf 1122313) (lf 1122313)) (lf 1062946280693907596) (lf 118761685827734) (lf 3211535)) (node (node (lf 46732801122309) (lf 131954281152576) (lf 46732801122309) (lf 46732801122309)) (lf 12752183446) (lf 53332690001951) (lf 3473729)) (node (node (lf 4228128799) (lf 16913465468) (lf 4228128799) (lf 4228128799)) (lf 4362592289) (lf 7584194605) (lf 3211631)) (node (lf 3557138469) (lf 7315628109) (lf 8389501021) (lf 16107044871))) (node (node (node (lf 900812294115631238) (lf 105565196386356) (lf 900812294115631238) (lf 900812294115631238)) (lf 16040452263) (lf 136903762026649) (lf 3522841)) (node (node (lf 100615985504407) (lf 116561655005256) (lf 100615985504407) (lf 100615985504407)) (lf 104466155389082) (lf 1585320401323032608) (lf 3162443)) (node (lf 35736342749209) (lf 117111747322053) (lf 62129856929839) (lf 3252619)) (node (lf 100617059377319) (lf 1827023) (lf 17114587327) (lf 109961363914776))) (node (node (node (lf 1695903) (lf 13423263816) (lf 1695903) (lf 1695903)) (lf 91880723694654925561987088) (lf 53332555817045) (lf 3424553)) (node (node (lf 88520954929301) (lf 16107823216) (lf 88520954929301) (lf 88520954929301)) (lf 3557138461) (lf 1612353544697462822) (lf 3408215)) (node (lf 88521223381137) (lf 1477224663142154308) (lf 62129722499121) (lf 3506559)) (node (lf 92919941079177) (lf 6107603027) (lf 16980385985) (lf 105563585773596)))) (node (node (node (node (lf 2483101701) (lf 11274936360) (lf 2483101701) (lf 2483101701)) (lf 129205167022243) (lf 47834326425623) (lf 3416479)) (node (node (lf 82814444134824463330082835) (lf 131953878499386) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959840803) (lf 123709890863261) (lf 3506491)) (node (node (lf 85837127537679366701088780) (lf 126458870415456) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 106115691372703) (lf 7449976939) (lf 3457381)) (node (lf 1400995) (lf 1925325) (lf 7986798679) (lf 13422878792))) (node (node (node (lf 22541666230281) (lf 11543371820) (lf 22541666230281) (lf 22541666230281)) (lf 3288719399) (lf 119311441764553) (lf 3326223)) (node (node (lf 117110136316053) (lf 13422362691) (lf 117110136316053) (lf 117110136316053)) (lf 1531963) (lf 123710025195735) (lf 3178821)) (node (lf 6375596055) (lf 106115624206496) (lf 8389500973) (lf 3375473)) (node (lf 99517145063587) (lf 15906480325) (lf 2089087) (lf 16912449543))) (node (node (node (lf 112711552966797) (lf 13893009460) (lf 112711552966797) (lf 112711552966797)) (lf 62125695688749) (lf 9150593986187843240136) (lf 3391773)) (node (node (lf 819742003801809030) (lf 131954818023496) (lf 819742003801809030) (lf 819742003801809030)) (lf 8389140539) (lf 1925283) (lf 3342667)) (node (lf 35736342732825) (lf 56630687899719) (lf 69826438324327) (lf 3375485)) (node (lf 127005875364007) (lf 62127843418185) (lf 17114833121) (lf 117657945423896))) (node (node (node (lf 5435957261) (lf 14362787926) (lf 5435957261) (lf 5435957261)) (lf 132503030849709) (lf 53332555767885) (lf 3195179)) (node (node (lf 720660063086346376) (lf 16913129596) (lf 720660063086346376) (lf 720660063086346376)) (lf 11658900736126495326236) (lf 131407277777095) (lf 3539287)) (node (lf 123705863905425) (lf 1477224663142137864) (lf 13577312605488510795824) (lf 10469212167)) (node (lf 792726454291169416) (lf 1744981) (lf 16175079617) (lf 13892812828)))) (node (node (node (node (lf 73735) (lf 123156577386536) (lf 73735) (lf 73735)) (lf 3288703013) (lf 12618104422856248672326) (lf 3547567)) (node (node (lf 46732801122323) (lf 12885450816) (lf 46732801122323) (lf 46732801122323)) (lf 1387137825643986964) (lf 139103053717661) (lf 3277117)) (node (node (lf 121506572181645) (lf 139653010145376) (lf 121506572181645) (lf 121506572181645)) (lf 140200551866551) (lf 16040943787) (lf 3408231)) (node (lf 3020202019) (lf 128657491869900) (lf 8389615723) (lf 14227767303))) (node (node (node (lf 79790579942186610048679940) (lf 123156845821996) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7449468967) (lf 136903762043081) (lf 3227927)) (node (node (lf 116560313385109) (lf 15033172035) (lf 116560313385109) (lf 116560313385109)) (lf 8254906427) (lf 9371954918370892693662) (lf 3227975)) (node (lf 10671579287) (lf 1613893) (lf 139104396091597) (lf 3482023)) (node (lf 98967322140834) (lf 15906480269) (lf 69826975096895) (lf 85772107743256))) (node (node (node (lf 647215) (lf 126455917625396) (lf 647215) (lf 647215)) (lf 35737416605737) (lf 6376104027) (lf 3522851)) (node (node (lf 13745439023113) (lf 14227767375) (lf 13745439023113) (lf 13745439023113)) (lf 8389091373) (lf 23891640356) (lf 3342673)) (node (lf 35736342700049) (lf 127008023060679) (lf 132507192058031) (lf 3473789)) (node (lf 26940786663461) (lf 53331750363153) (lf 17114800321) (lf 16644243480))) (node (node (node (lf 3288604689) (lf 2031798) (lf 3288604689) (lf 3288604689)) (lf 97318390276241) (lf 53332555702301) (lf 3457327)) (node (node (lf 972865490711117960) (lf 123159530176596) (lf 972865490711117960) (lf 972865490711117960)) (lf 35738356244511) (lf 136905372803303) (lf 3277149)) (node (lf 8265006124671490523280) (lf 8560262138234951729288) (lf 16175177961) (lf 11543085063)) (node (lf 1044931881915957384) (lf 51132995510293) (lf 1144052859925168320) (lf 126454307012636))))) (node (node (node (node (node (lf 286727) (lf 94569274638376) (lf 286727) (lf 286727)) (lf 10994736874783114616866) (lf 1531274456545656852) (lf 3227907)) (node (node (lf 11879456905) (lf 109963645616186) (lf 11879456905) (lf 11879456905)) (lf 106114751733905) (lf 123709890977949) (lf 3391797)) (node (node (lf 102815008792731) (lf 139652204838996) (lf 102815008792731) (lf 102815008792731)) (lf 69823216705567) (lf 136905372803241) (lf 3473761)) (node (lf 3422871587) (lf 876621) (lf 974899) (lf 1491079))) (node (node (node (lf 1237127) (lf 139649252048936) (lf 1237127) (lf 1237127)) (lf 130304007577765) (lf 122060287959238) (lf 3178765)) (node (node (lf 46730922074117) (lf 117660629778496) (lf 46730922074117) (lf 46730922074117)) (lf 105015642742935) (lf 53332690034775) (lf 3375425)) (node (node (lf 990879889489035404) (lf 16644964464) (lf 990879889489035404) (lf 990879889489035404)) (lf 9371810785588483047582) (lf 7315742765) (lf 3391851)) (node (lf 29139809902597) (lf 5436448781) (lf 8523833403) (lf 15033491552))) (node (node (node (lf 110512261243017) (lf 139649520484396) (lf 110512261243017) (lf 110512261243017)) (lf 11745452199) (lf 123709622493337) (lf 3424537)) (node (node (lf 47830836387863) (lf 17046683715) (lf 47830836387863) (lf 47830836387863)) (lf 12752216218) (lf 1585320401457348688) (lf 3457353)) (node (lf 14966841503) (lf 5704884293) (lf 1957999) (lf 3424627)) (node (lf 10846892702916925472774) (lf 909391) (lf 14093884496544365527102) (lf 102264782405656))) (node (node (node (lf 1695889) (lf 12483739706) (lf 1695889) (lf 1695889)) (lf 62126769446953) (lf 14967070875) (lf 3326247)) (node (node (lf 1261021641035644936) (lf 15435874383) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4362444829) (lf 1892455) (lf 3490133)) (node (lf 88521357631641) (lf 40136939708425) (lf 62129856946257) (lf 3408255)) (node (lf 1333088032240467976) (lf 123709085524113) (lf 16980582593) (lf 98966515908636)))) (node (node (node (node (lf 1335431) (lf 105564391079976) (lf 1335431) (lf 1335431)) (lf 129204227498147) (lf 118761551593620) (lf 3293443)) (node (node (lf 1543675923) (lf 117660227125306) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 139103322218709) (lf 3522869)) (node (node (lf 1286173) (lf 16644751446) (lf 1286173) (lf 1286173)) (lf 106115691405471) (lf 1080992019110232232) (lf 3375461)) (node (lf 1351843) (lf 12175328519692063703106) (lf 1666398940255895602) (lf 12886007872))) (node (node (node (lf 22541666164741) (lf 105564659515436) (lf 22541666164741) (lf 22541666164741)) (lf 1062944631225090188) (lf 999917878962077846) (lf 3244303)) (node (node (lf 83418980840616371454885892) (lf 16644571200) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12282282134) (lf 69825498701855) (lf 3506497)) (node (node (lf 6375612447) (lf 17047683198) (lf 6375612447) (lf 6375612447)) (lf 35738356162593) (lf 68727060930637) (lf 3244399)) (node (lf 3557072901) (lf 14027432133) (lf 1711436586065690716) (lf 16107233392))) (node (node (node (lf 9887797112474236461060) (lf 12080144436) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16040583343) (lf 136904298930377) (lf 3195163)) (node (node (lf 118208171548823) (lf 117661166649416) (lf 118208171548823) (lf 118208171548823)) (lf 4362559541) (lf 15101321437) (lf 3195211)) (node (lf 53328528793625) (lf 13691846853) (lf 69826572574823) (lf 3449251)) (node (lf 127005875314855) (lf 1958095) (lf 140203706269886) (lf 10201194520))) (node (node (node (lf 1695919) (lf 1491023) (lf 1695919) (lf 1695919)) (lf 91882494582086001678942224) (lf 68725987057755) (lf 3457321)) (node (node (lf 84122774184073) (lf 2031695) (lf 84122774184073) (lf 84122774184073)) (lf 8389042221) (lf 13208400242012120989734) (lf 3424599)) (node (lf 106113677893785) (lf 12101424440460528091144) (lf 1657386792662171728) (lf 3539327)) (node (lf 128104447402149) (lf 5704933395) (lf 16712081633) (lf 10469531676)))) (node (node (node (node (lf 4630585349) (lf 13892911144) (lf 4630585349) (lf 4630585349)) (lf 1053937981860438178) (lf 65427317907527) (lf 3449251)) (node (node (lf 1220629) (lf 16644522042) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 139103322218653) (lf 3522875)) (node (node (lf 88521223397525) (lf 131956428636256) (lf 88521223397525) (lf 88521223397525)) (lf 140200686117047) (lf 13355992209000642732074) (lf 3506533)) (node (lf 1351717) (lf 1794255) (lf 16712016089) (lf 1695751))) (node (node (node (lf 40133852274697) (lf 13892943916) (lf 40133852274697) (lf 40133852274697)) (lf 4228259887) (lf 136903762043093) (lf 3391763)) (node (node (lf 117110136348821) (lf 1695811) (lf 117110136348821) (lf 117110136348821)) (lf 4228341811) (lf 140202699612375) (lf 3227973)) (node (lf 6375858207) (lf 565315) (lf 139104396091627) (lf 3408241)) (node (lf 99517413499043) (lf 13758931085) (lf 69827243663423) (lf 16912539772))) (node (node (node (lf 253969) (lf 116560312827956) (lf 253969) (lf 253969)) (lf 35737416622121) (lf 8265118743802991411352) (lf 3522845)) (node (node (lf 963857191877664902) (lf 16644636744) (lf 963857191877664902) (lf 963857191877664902)) (lf 3959857197) (lf 15705358498) (lf 3178833)) (node (lf 53328528777241) (lf 98530627489893313900199942) (lf 69826438324271) (lf 3391869)) (node (lf 8486285992611741450374) (lf 62128917192781) (lf 17114833089) (lf 123155503644696))) (node (node (node (lf 2214731785) (lf 15033876576) (lf 2214731785) (lf 2214731785)) (lf 106114751783081) (lf 68725987057749) (lf 3260715)) (node (node (lf 972865490711134356) (lf 17046683727) (lf 972865490711134356) (lf 972865490711134356)) (lf 11658900732827557789724) (lf 128108608413863) (lf 3359067)) (node (lf 8265006124671624773784) (lf 128106595147913) (lf 1657386792661942320) (lf 10470088732)) (node (lf 1044931881915957412) (lf 51132995625029) (lf 1144052860462170336) (lf 116558702215196)))) (node (node (node (node (lf 188423) (lf 126455112319016) (lf 188423) (lf 188423)) (lf 90673421184014633310388236) (lf 12618104422856248672278) (lf 3178761)) (node (node (lf 15944596496389) (lf 109964048269376) (lf 15944596496389) (lf 15944596496389)) (lf 1482916) (lf 139103053652125) (lf 3309885)) (node (node (lf 720662262378037388) (lf 131956831289446) (lf 720662262378037388) (lf 720662262378037388)) (lf 140200551866543) (lf 1925291) (lf 3424615)) (node (lf 3557072931) (lf 1679437) (lf 8389615707) (lf 14228185172))) (node (node (node (lf 79791760605864921497911300) (lf 126455380754476) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449600047) (lf 119311441666201) (lf 3277079)) (node (node (lf 116560313417877) (lf 15435874371) (lf 116560313417877) (lf 116560313417877)) (lf 94905178124557991190806554) (lf 1843297) (lf 3342663)) (node (lf 12819095707) (lf 46734412161093) (lf 139104396091565) (lf 3506545)) (node (lf 1368103) (lf 1695823) (lf 69826438225983) (lf 92369177608216))) (node (node (node (lf 9961593105864873607174) (lf 131953475846196) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62125695672361) (lf 6241869907) (lf 3309861)) (node (node (lf 18143619768329) (lf 14228774996) (lf 18143619768329) (lf 18143619768329)) (lf 8389091357) (lf 195720318058532) (lf 3375445)) (node (lf 53328528744465) (lf 963883583378350214) (lf 140203773485287) (lf 3506557)) (node (lf 22542605918217) (lf 62127843385361) (lf 17114734785) (lf 138548666662936))) (node (node (node (lf 5436088337) (lf 16912924796) (lf 5436088337) (lf 5436088337)) (lf 132503030833321) (lf 68725987057693) (lf 3178801)) (node (node (lf 1269787) (lf 126458065109076) (lf 1269787) (lf 1269787)) (lf 69823350956091) (lf 136904835915977) (lf 3318163)) (node (lf 1335331) (lf 8560262142083443769480) (lf 16175177905) (lf 11543830572)) (node (lf 1044931881915941000) (lf 1531274456545771588) (lf 1144050660901912768) (lf 131951865233436))))) (node (node (node (node (node (lf 286739) (lf 98967321215016) (lf 286739) (lf 286739)) (lf 10994736881380318609451) (lf 120960776315076) (lf 3252619)) (node (node (lf 14026940553) (lf 12482895930) (lf 14026940553) (lf 14026940553)) (lf 132504104607913) (lf 139103053766869) (lf 3424565)) (node (node (lf 120409073885339) (lf 123159664394326) (lf 120409073885339) (lf 120409073885339)) (lf 11732417495893935505438) (lf 132506789159081) (lf 3490145)) (node (lf 10699336765825203077155) (lf 745551) (lf 1007699) (lf 12482723847))) (node (node (node (lf 1368199) (lf 98967589650476) (lf 1368199) (lf 1368199)) (lf 792728653582860428) (lf 999917878962077846) (lf 3326221)) (node (node (lf 46732801155093) (lf 123158187999296) (lf 46732801155093) (lf 46732801155093)) (lf 104465886920854) (lf 69825498701915) (lf 3408193)) (node (node (lf 1302559) (lf 138554572243056) (lf 1302559) (lf 1302559)) (lf 1581121) (lf 8389533805) (lf 3457387)) (node (lf 3557105701) (lf 6241755205) (lf 8255266875) (lf 15435874311))) (node (node (node (lf 756688309946753158) (lf 12215287860) (lf 756688309946753158) (lf 756688309946753158)) (lf 16040452267) (lf 136903762026697) (lf 3473689)) (node (node (lf 10256524826167014998022) (lf 13422420040) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 104466155389082) (lf 1585320401457348640) (lf 3490121)) (node (lf 1318945) (lf 5704818693) (lf 62129856929895) (lf 3473779)) (node (lf 10847144907794593103878) (lf 1712335) (lf 14093884494345342271550) (lf 105563317338136))) (node (node (node (lf 1302663) (lf 12886392896) (lf 1302663) (lf 1302663)) (lf 62125695639569) (lf 122060556427418) (lf 3375401)) (node (node (lf 1261025489527685128) (lf 15436734566) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 8389140525) (lf 1612353545167495238) (lf 3539285)) (node (lf 106113677910173) (lf 44535120453641) (lf 62129856946225) (lf 3441023)) (node (lf 1333091880732508168) (lf 8855446076609906966672) (lf 16980517089) (lf 12215091228)))) (node (node (node (node (lf 1327238) (lf 11274838056) (lf 1327238) (lf 1327238)) (lf 129205167038635) (lf 120960574849172) (lf 3326211)) (node (node (lf 1812127763) (lf 123157785346106) (lf 1812127763) (lf 1812127763)) (lf 3557187619) (lf 123709890928797) (lf 3359035)) (node (node (lf 2214830101) (lf 138552827412566) (lf 2214830101) (lf 2214830101)) (lf 140200686117051) (lf 1117020816129196200) (lf 3391845)) (node (lf 11476983971) (lf 1695949) (lf 8523800679) (lf 1105987))) (node (node (node (lf 40133852209157) (lf 11543273516) (lf 40133852209157) (lf 40133852209157)) (lf 1062946280693858444) (lf 122060220711062) (lf 3260687)) (node (node (lf 99516339658901) (lf 138551351017536) (lf 99516339658901) (lf 99516339658901)) (lf 104465886920854) (lf 69825364451415) (lf 3522881)) (node (node (lf 2080595991) (lf 139654889193596) (lf 2080595991) (lf 2080595991)) (lf 1441187619047604256) (lf 68727060930605) (lf 3285391)) (node (lf 88253503491431971867082756) (lf 15906513101) (lf 16980484317) (lf 2031623))) (node (node (node (lf 9887797121270329483268) (lf 109963242962996) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8781505959783715651750) (lf 136904298930329) (lf 3244315)) (node (node (lf 118209782161559) (lf 123158724870216) (lf 118209782161559) (lf 118209782161559)) (lf 4362559533) (lf 1925351) (lf 3244363)) (node (lf 53330676293663) (lf 14228750533) (lf 62129856897071) (lf 3187075)) (node (lf 100617059360931) (lf 1712209) (lf 17114833145) (lf 13892780056))) (node (node (node (lf 927837191354318982) (lf 1695926) (lf 927837191354318982) (lf 927837191354318982)) (lf 97318524526761) (lf 53332555816989) (lf 3506473)) (node (node (lf 119307280507029) (lf 2031823) (lf 119307280507029) (lf 119307280507029)) (lf 8389042205) (lf 15638257863) (lf 3473751)) (node (lf 106113677893777) (lf 1477220814650114056) (lf 1657386792662171696) (lf 10200743943)) (node (lf 128104447402121) (lf 6107619411) (lf 16712081601) (lf 109961632350236)))) (node (node (node (node (lf 4630814725) (lf 116559507521576) (lf 4630814725) (lf 4630814725)) (lf 1417261) (lf 52232641372183) (lf 3482023)) (node (node (lf 29138736029715) (lf 138550948364346) (lf 29138736029715) (lf 29138736029715)) (lf 3557187621) (lf 139103053717709) (lf 3195197)) (node (node (lf 88521223397517) (lf 16644833376) (lf 88521223397517) (lf 88521223397517)) (lf 105015911309487) (lf 1941739) (lf 3539301)) (node (lf 29139809902627) (lf 1925327) (lf 16712007896) (lf 1105999))) (node (node (node (lf 40134926016521) (lf 116559775957036) (lf 40134926016521) (lf 40134926016521)) (lf 7449485359) (lf 119311441764505) (lf 3195157)) (node (node (lf 98966516727957) (lf 14227767363) (lf 98966516727957) (lf 98966516727957)) (lf 4228341803) (lf 8265145767599913156766) (lf 3162439)) (node (lf 10805829783) (lf 581699) (lf 132507057873069) (lf 3441009)) (node (lf 99517413531813) (lf 15906611405) (lf 69827243532351) (lf 17046683655))) (node (node (node (lf 647185) (lf 117659824472116) (lf 647185) (lf 647185)) (lf 62125695688745) (lf 9150593986187708924056) (lf 3178785)) (node (node (lf 1253401) (lf 138551887888456) (lf 1253401) (lf 1253401)) (lf 3959857181) (lf 7315431461) (lf 3211601)) (node (lf 53328528777233) (lf 98531217785703672605851654) (lf 69826438291503) (lf 3416479)) (node (lf 8486322024707295297670) (lf 53331750395921) (lf 17114800369) (lf 126454038577176))) (node (node (node (lf 3288473609) (lf 15436529766) (lf 3288473609) (lf 3288473609)) (lf 132503030849705) (lf 53332555767837) (lf 3309867)) (node (node (lf 972861642219094152) (lf 17047347326) (lf 972861642219094152) (lf 972861642219094152)) (lf 1564735) (lf 16040911015) (lf 3391835)) (node (lf 8265006124671624773776) (lf 8560262142083443769540) (lf 1657386792527724592) (lf 11274616839)) (node (lf 8560081976655523119240) (lf 51132995624981) (lf 1144052860462170304) (lf 117658213859356)))) (node (node (node (node (lf 319495) (lf 131952670539816) (lf 319495) (lf 319495)) (lf 97318390292621) (lf 12618104419007622332438) (lf 3211529)) (node (node (lf 29139004497941) (lf 12885549120) (lf 29139004497941) (lf 29139004497941)) (lf 1482900) (lf 9298167940976811344076) (lf 3326269)) (node (node (lf 990879889489084564) (lf 16644882534) (lf 990879889489084564) (lf 990879889489084564)) (lf 140200551833775) (lf 1941613) (lf 3457383)) (node (lf 29140078370853) (lf 5436448837) (lf 8389615675) (lf 14362001415))) (node (node (node (lf 92919001391241) (lf 131952938975276) (lf 92919001391241) (lf 92919001391241)) (lf 91277957943850287122169894) (lf 136903762043033) (lf 3326231)) (node (node (lf 1237015) (lf 16107044931) (lf 1237015) (lf 1237015)) (lf 105015911211163) (lf 53332690051153) (lf 3375433)) (node (lf 14966579355) (lf 5167980613) (lf 132507057627309) (lf 3539313)) (node (lf 25841275035683) (lf 663631) (lf 14093884496544902529118) (lf 94568200896536))) (node (node (node (lf 1187975) (lf 16644472884) (lf 1187975) (lf 1187975)) (lf 62126769446957) (lf 104576584825608357357961242) (lf 3211559)) (node (node (lf 18143619751945) (lf 14362001487) (lf 18143619751945) (lf 18143619751945)) (lf 4362510381) (lf 23891312676) (lf 3391829)) (node (lf 53330676293657) (lf 1035941177416278150) (lf 9372026984762366017742) (lf 3539325)) (node (lf 26940786663433) (lf 62128917192721) (lf 17114603713) (lf 139648178307096))) (node (node (node (lf 5436219409) (lf 17047142526) (lf 5436219409) (lf 5436219409)) (lf 106114751766673) (lf 68725718556749) (lf 3244337)) (node (node (lf 10404224882845128286226) (lf 131955623329876) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 69823350956079) (lf 136904835915945) (lf 3375457)) (node (lf 2617548835) (lf 8560262142083443753096) (lf 8892402629997261095088) (lf 12080021511)) (node (lf 1400875) (lf 1531274456545771540) (lf 3162371) (lf 16644276252))))))
set_option maxRecDepth 524288 in
private def p2295883 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c160d8820b044d010e02181fa96070fbc252841a96031d642d64aff8b32170a57ec05102d604922ffc74f0bfe002a35ac74b0d692bee02281fa95f302fc1a8841e8c431d2c3104af788a21424022837e8ddb131c30ac6150dd92bd6282859695e70b8c45846d38da60e32578c59715df140c2fd4aed834e07a2575c2df108927be15682ab049227ba574c70309951c4e38984da95cf0fa41a0840113f21362572c54712812b8e23a83fe86fb0df427c8ae180562b5a56fc58707fd2b760de82ac95b70d0426c49e58536162c1ff466d93ca19b256cc1c109d52b5e0de81e695ab07244cf42c1820a0b02569c35309d52b4613f827100dd19f6135867d00b92b3e38984d8959b05542654a018b5a1c4e50087128c971c0c55a46458e9a191230dc61b0c9518ae315805c959724fc3604ac986a6139a563c0b5053d2b16029822c9587184c35346178c2e19b2560c05d0daa1d3c314470f839a0aa2309c6130e1d19ae3a6866a957f028454a46499332132a30cc1bd0c92079c30c866e957b178c48d4abb83d20cbc4a6c94d0cd52ae61ec815f06e60cbc55bc94d0d852ad61ec84ca8d9f1b3c1c649cb93962a5a559c15f04ca00e4558c1e9155f03a44b4c66d0e76191a36fc9690dbd2ab64ee86689557033c2154aa98682138a553c1bd03c52a9601581e89547057c0714aa1887e165a54fc0a9153b11dc54b4a9b8a56136a54cc341139d2a5e1a08404952b0554549c03901d12a4606782aa951f029c20046d183920aa20d0c1a103d1182e1c6860b0da12a363848648951725343224a89841e08b2543c3d906e12a1606782ac8e1f1c3c26d46e98ec61ba2541c30905892a0623181088d4318bc39786a094ff032c0374a7d84ee01ba53dc4d1001d14d629a853b07351b2e1ad84248c031804365838c94f30fd426c4a778a9a12a42e24a758ea2180a539c26902f70f7c2bb417582ea01840bd4a7180ee01d41974a6f827e119425c4a6d87d210722e3c58f09d117162e385810b8929ae2c285890b8529a60d3885e8497092c12181fa94cf1d64370c74d0dc1299613c8a4094c70ba43f04a6184160b0a52fca4900de29760828319058929261048a4894b717944064a59896a119a52bc54d0ad9295628f85b094a70d6c2174a5181720a7a527c6130e1e137a526c6cd0719292e05a8a1894930c5c1614a478f1a2612522c2cf112d290e30986df080129060d881f2947f04141644a3d84160b2251dc0b1143128e618c82aa8c2318fc1c686110da50c362a6857486170c2c1864a378952170a4afc95f058528d64af82c8946709bc0374a31815e0a7a18ec31d058528be0e58a2d862e0a9a515c5e511ad28a63ce8984944f0b7c166882a944b07ec0c481fc9347268c38c4a2386120aaa510c9670801287e17187dc943b0c6c1554a1b85be0b8c4214a198936102a50bc4d30735285642f8a1385c624aa508c2df1081283e2f28822941b06d41514a0b836a0a72329c7570ca528260c8800e84fb09f40fe4a0792760a82502c35b0855280e18a82aa94031cec3ad49ff888e165a4fec68d053527ee0e4800e861b0c3403749f98e261cec37149f790be27d63d8898493e7009c00749e9839627a24f8c24113df04e403749ed801e27ae0e482ac93d30c4415349e784ea072c0fd49e58c2e1a224f1c3c707920df232ac61b0ca9278613a806e93bf1cd44eec7570e1d276e0d9829c93b3138c4ebc70f0c261cd42bb49d588a2274e284859693a311442cb43ad86fa0dec1d6834e8c2b185438149cf87d21002326c7510c991eb63d6800e939b1ec400749cb899626564ca86de939311a420549c393860a6a4e3c1b1138b1e0400749c38d12185c38984de938311a4203477d8efa003a339c7510ce526fe37189bd8c2e1c4c27049bb88a2112448049b98f1a003a4dbc79312751c463a68710936b1e2400746758e5e19d24d9c6150dc210124d8c84b10c2179442f49af88a210f448649ad8b7e26ae4c386fe87630ec41a649a9801e269e0c6829c934b062400749a38ec61cca2a7c54f0a8e268602e838d0c561d44366499f85520ab40a080d4933b0cec206499b891e102a4ccc6ad0e0f1c2438349978896165a3aac755132b1d5c380499392aa1cd24c8c56f131f16fc4bbc9870e6525ae197876192d61d82357c6af12ee170a38ec74d0e392636059829e931711dc0ac84c693131c344c3c7630ec1261649d829c9307064c007498185ee13c4154497f8e3213a24bec10708cd25ee2a6856e92f312a426349778c361db24bac49b0b6125ce0e682a909f2133c126856092e310744b7c76712db1d34376496b8ec61a92346c61b0d191a1634289698eae190a4b3c6e50d151d063a0858c92cb017401e86290e9e18724b1c0b5054525860de84e892bf082c007495d80a208ba4adc6bd0c670174308863283af063c0eb4959812a0a7a4abc43f11991b9630c86e492ab1d5c3aa49538e1a25463b18718929f063426a494d8e9a1aa2303c00b00ba180c3a8862a8c0b002c30386049297136c34489498e761c4a4a3c61b0d5d25163ab86de92870254151494180160e34302874b0d9d1a1e30a86868c1f002c308860e927f1d5c342493d80ba09b433ec6290e9e19f20dbc1b7053924ee0d9800e92732214445893786820ff249ac18b001d24ce245849d073524c61ea847b0995) (ReplayFast.packedGroup 6 0x178c43a887f02be169417e832f0d4a1aa435586ad130e191433586c30e3e1c1c5e88b7f10ee21ac1be8be5946e21ca1bec4fd08760d6c52a856f0aee15141e7837c97c700ac1bd8bdd8676137a5edc7c517ba2f6a5f0c5bf12de106a4ecc25d0a560f644ec4bdf88d611cc3694bdd8bca0b343e34bdb8f821f0c3e285e50bc6173c3e387d50fbe169417e8bdb0fa6164425485c30ed61bc453680bf05560ab41248bdd09ca07540c4829c97bb1f0c3eb81d10e912f6e2f285e10b9e2f745c18bda97bb1f1c3ec82650fbe15345e887690e3e29542b74bdb92b2178c3ea85cf0bc21f5c5ea87cb0fb210443ef87cd0f920d045ed871509bd2f6e1a083d90d8e1b941b58a9709be10041ac846b08e61c342c186b9130e17045ecc5490e112f5e19d835106d528de2c88a3697ab10ec5e9c4fd0b2d2f462c7854d0b812f3e0da8748979b1b0c39b4bcb837a07925e4c1a7178f0d0426f4bc5927e2f025e1c68d1783069c14d4bbf8d861d9a5dec64717771c7c2bb420580ba18bc33b8651040a040415e4bb9894e12b44d04bb7806605740744bb5807207a2506ca0d13992ece1f683fe95970a6c5658372976317945d7c5cf11612eb621d889c975722945cc88a8975319c43644ba788e6132a5d2c52b15512e8e4908ba189a21d2a5cfc03904ca2ae25ceca0b0e952e6e3628646973310ec3654b9794161ca25cac85d1727282c3d64b9190b22e3e505874c971b282c3a24b8b8c8e1b141b74b8987aa26825c3c6c30e0e2dfa5c2c15f16fd2e0e0ca829c97030b3c4134b7f80720f645498b7d86e60fec2654b7b8a3e15da5bcc2cf107620fc0af8265065d250e0ca894296ef282c3a44b75941626d25b9ca0b0e752dc650589cc96df2c242634b6d80722a1a5b5c5e516d3178c4534b678346136a574c64515d12d9612e857696c715dc335873696c30f044ad835896bf068c54d4b5d84be15da5adc1a303d12d66409880f0c0d2c3e0288226949b1bf439286068f3b06c40e482ad0552032c18b806f007e09ec0f9479986120ccc5878ad08f2f09e4199478f820e2a0a3bac28f052218121dbc3b70766103a3b8c10506320b1a160c31b058509c6138827f05811d8e293881e85830c2c160806e8eaf069c3f04751845614dc1cd474f841626e23a6c7a5001d1d2e3da800e8e931dc400747478f0a003a3a2c79d001d1d0e3d0800e8e771dd400747398f72003a397c779001d1ca63c9800e8e4f1e641cd47258f2e003a00cc019001d1c8e014800e8dfb1e3c00741d7804e075a1b0c3c906c10d761e4835c86bf0f241af46a38f32003a1acc3c106b10d5e1e0835686ab0f041aa4359866e0d621abc33706ad0d5619b83548d3f1a8c34f46658d46199231fc6a30c7d189e35186268c471a8c311405d8dfa0172005c6fd0015182639786088db31cbc36c46618e96198231dc74b0c751aee3a586ba8e131d4452646038ea2180a34bc7510d2d18de3a886368c531d3c31446b78e9e1ca2358c74f0d6d061e35881868ce31ac433846798d6219e233dc74d0cf51b0e3a686c28cb71d5c32d46358eae18d2318c7570c61024e3ab80928d231d5c34846f18e121bc2363c7090d8d196639d8658847f1cec11f471f8e761ce237bc73b0e3d1b1639d86c48a2b1d8c28a445f8ec6117a316c7630c5916363a3858c8deb1d242c6467b8e8a163232dc7430b19145639185148cb31c9c28a46358e4a145222fc6f508bd18c637b845e847f19ec11f41878cb6061a316c659030d024e31a809280bb18c402e46298c520172306c62d00b9002e306800a8c131824005438d878a0e324b2c01b12c92d5e21d8a04951314e454441c7803e071a0e2c01f0389031e00e80c687c70efc1f14559878a15621a4c335069100f600d803c8077006c01d435980420d621abc02106ad0d56010835487c30efc1f040c9803a03225aac31b0b99012e011804a808f008c0234049804601221f3c3c707cd035601280d481a7009406941d7848a075a0eac02703a912e61e584b88abf0f342af4561879a158225bc3cb096d12ee1e584ba96a704645404a6f879629ba5a8c63d0c5f18bc02e4a75801629d431c46a18b8215bc12b85bf0ade04d413383078d420c1a5a7cb4f164d180e301800a93e315b42bb854904ce268234ac6b10d291a3e3b1868e811302244f84b4f80a202ec0924273850609cc03747418d061b363b18740871b0e342ac86cd0ea21caa5a6c4a308492d2e06882aa87730edc1dc822a96431e3459047198ec61c642734b49819e109a552c09505322a9407d4b47804e009418482b0968b009401382a696870b6444244b1861e0b0a257c4b1095e268232bc3f907f9058e02e81630c521d3c32b4b4185de0b643f44b3f8a9a13a2216c35b08592cf630086b29677149c2d646a18d420172317c72f0c5d2ce64478899095222324bfc76312fd2cde10782c2966b069c599c94b05352cc614d866d03c50fe61fc84de965f0fa41ff4b2d879a0f2427c47a98f52003a595c46108492ca605f82ae964f0c4c188806e964b0cec1bb4b23804e00a427c49e1850a2782590c9fb05510c8618f832100dd2c7e06780f8811700fc0454b1d86422c3a58dc1ab09b52c661f4841e962f0aac58ac025001d2c4e1ec857696230aa40e5806f161f032c1554b0d819e2c2e0e682ac961302fc583c4a30851)) (q (ReplayFast.packedGroup 6 0x1b9430b8c170dea2bb45da86cf121e00b446b8bfd08762f4c49046f58b4a1bd2186c30d112a302c60946f587d2164437a4c1f8a9a163c2df4c1d8992306e2b485c49833148426d4c1787d611ac1ff4c158a9214842b74c1392021f6c42f828d014e16c428f8a691665304618285c2981f08ec0e34c0d8e0e19ba605cc0b053926462a68990981706344e64c098a7a16c25edc59112192e5e4bb856e86fb13444e6430d861a222c438837d10aa179416688a286fb222c1be87d0967b2cf41a4437d8bca178c2e785e1114623ec48288ff02be0bf4132832f0d4a1aa44c386450cd62fe45f688f911fa2f544658039172d0c365ed830d06f9301e26f87170e2a1a34372829b0b162a3a601c14d01c52ace4a48bc68847108c156460991420e6a1f3c01d00360392186c5e50bc20c3444982cd11550c362f280a70c122dac5d8878b1136227c44085a5051a0c3412b826707ce069c14d86830d12261c4a484df06820d1444e84fd115215342c78c0281a3034421543e78bca0c3412e882d04ce095c1468bb10b4a029c0d3829b0d061a244a484df06760d1c1a08ab30bca2274146829b0d06261c5d885a5113e226c3c585e10bc6104421d83e711522f445fe83050c190f9e1ad837b06ee021c2d8854107cd2ff62a6858f17f90c361468bb10b4a2dac2f2889f11361e2c053830d034e0a6c59886830d161a244c38a8d0c2e25245db8aed09be00e41a2889d09fa22a42a6858f0386300e26d85bf0a422ee25b7c1bd16510c361468bb10b4a179405381a705361a0c344861712921c7c57684df005600e419d889d061a2ace45283e90b221b32186c43b06f60dfc1ad83cf061a22a2557cb6f01c518262e785e3014e0b343c38883110e223c44c8609167222342c88bf507d2030c062859102be09940d38aaf156600b40198c03180218341978551180b1a944c385c498071aec3ba860505362cc434181c10dd20d5c20d460982be221c441878704ca029c2088609034e2abc559802d0066221427e88910a9a163c5fe8c01065e1a943538987127e2f442c4829a97fb1aec3ba83550536139c37b86888c1310440af888711061e1c13280a7155e00b40198bfd0b0a162414782910eea182431e8c01065e1a9435489870c8a170c55184ad0191300617f83010c192ff6053826502be2abc01581a71566221421d829b0d161a2454689490e3e2a8c26f80bf06762d5c1bf8891079e0c32557caaf15d9293e5278668957f028423b8bfd157d2ffe4ee86c097fb190c4a28a9697f719c430d8b9697f3169417e8a3697ef214c1cd4b9783d2079c0ca81bd05420ab404a80bf01c92e5615482ad028203525c2cb9710612de60af81530ff12a6e437839a929b09940af8b85065d0df65ed85e50bc6173c2f0837d112622ac49489150b4a0bf454d890b146e1db44a3894c953722ac49482fd1536234c5ea891d0b1e245417e85a510ba1eac47488bf053a0a7c0ca8095129a1a9435386a9130e277432285c30b82137c26d8bb70aa6155c1d48bb8953724540af885d053e02545498a8d0d5a25365ca8b7886fb173c2f185e517b60df443288811092223c44c8a9b111a2ce42c8826502be0a7414f8195012a2fd405f82ab055a0bdc0de832f129a078a5fac3e915462f9e20e86e90c812a6e2f288810bc6223c5f3829d053e065404a8a9b17e70aac156824917df06240ea4a9b817e2a8c4da86431416277454d882a970f0f642ba873f0e6e1cf430d8b8697cf2204447815f04ca2f544428b85065e0bdc154876183a226d21bec5e517b60df44338bb1136216943b085e517ce22a25f4c9df0add2f9e5d885e5053a06545f38bed05ee0aa40c489b897cf2fcc3b240d181a212e42124b7f8e0e1cf23b0cb6b176217943b088a517ce28dc17b8b7f05512f9e5d88b6b095216442f2876b0de229b405f82ad16ff07444dc47a1814211dc1ff4761970617945ea8761007222723b0cb6b0bca2f5444e86af87b20d041b98a4f0d810df65ed826506fa1d845bf86af17061e825c8c24903a91e861328b7f0b9e178c3d08bee8d5f09943b08b7f17061aba57cc5a5146d1abe132876116fe173c2f186af0f430bdc17e82ab0552246c05f81bd03c619bc5468be88d5f09942e78be70d5e13f45c886a50d521ba44c3866b0f420fa457c87b917e92be62d285910b8215140f181bd055a2be427c47a18f422fd60f181bd133d1abe2e785e3119a233c35788d896ff173c2f1885910c6215c357c5a505fa164425486af17211d865bf8761170609945f782f7055206f40f1866917e727745f8ca5509b52fbe3b082650b9e178c5c886a50d52261c322866b03c606f415680bf17de2fb45f4891a97df2fa44894bed8b4a2f425f5c43b0b2d1d8613285cf10c6216c2c7854d0b4a0bf42e0876117212dfe13285e316fe06545f68bef170a2f545f54bef8b9e2e4417e829d10c52fb60ca829d10b12e1635687070d521b0c3228b8497d7065414e884e96ff09942e785e30bca2f9c5bf84fd109e233c46c815f05fa0cbc35486450cd6078c0de82ad017e2fa614f809515452dfe5ea8b7e97cf09942e785e3007207a43378617151a1b1c38386ab17220bf45c2891a972317842f18b79065e057c5c84b7f84ca233c46c815f05fa165c19786a90cd6078c0de82ad055203442118323049a13e21bec2650b9e) (ReplayFast.packedGroup 6 0x1a741794d1d928a3472693c3e907fe106c692c9450dd5348e1a08c069a4313644fcc9f907f9347e29c839a980f029c6034d1d87d20fcc49c4d1b82be099401c83d901d2191c322871f0d521c0c2ba832f0b7a132268cc1910b2e07d40fc8447010a012268bc15501c5345637887209a2709940af8b870a9a173c44c4d1183d225a40734d0f972e33625bfcb7f0aed343636287049a1709945da43b18762102a684c3910699341e17182d31091336e1698cda817b03e407b816b0179341638f86aa9a07309416688609947220465182db198620b2680c435084933fe35c8354937f0d044df8a9694fb091453e4a21814628840748643127e251414d8017151d33f60d6829a9443004c00a8a2095cf29843a54a7d831e0852144c28914f9273e1a0859306a62b9c4e786dd0dc6254436284e70aca0daa572cae50be222bc67e82e110c133f61f9810d19f7035c5284cf986760de267bc32f0dee1aaa67acc8309b12886510829a99e70b844574cf18d761b3a676c1991905301e0d38c0699d713a427381c319d92b9648c847702aa02845728ceb10452b9648c8595157e235c281892709fa24840aa847701422b943d086e10e06131c25186e70c36038c05f84cb01d21b8c4a486dd12a21ed467885930852243a678c3cf005633c419d837908520d82678c4df09b207742b284e895cb23c446187b30b060fac1f683e9121e2abc390871515ca137c26c81a9033214a4290894095cb0d1c1a28ae506aa1ae4301819918512b9627584e703822b92677c29b0d162abe5468707155d33b64ad835499d7141428489271856235a674c0b1081529fe1a68406813b00b404e80e88a4b2c9c15482ab03a629fa1f8c52516cd0fbe1f783f11281181e06280c30c0d339e2df8ce592ee15b2662c5db0be22264447859908ea3384662888499c7128c2128b3899c3166427e88910a4e16b43a987590eb625443888cc18e3e330426d4cdf85ee2d3a66ec6450e05336e17182e7196a212266cc591095216fa66bc0e701d202fc04a82ad054206f40ca81e099ab101460b833d1341334e2998b6699a31b7c0724ccf8142054c5494ccd92ee15d24d6c9ad0989332e1f484750b5a1d4c3ac875d0dd21b8438383ff198e029c43149b388ea26cc2d64cc98d8a1b8a2a7c5770ade0f7c1ea854e998b149c01c83411989331e23a83e90b2212a4571841d01b2131a618c3d90b5a1d643ad875d0d861c7c3838a870aee15b4262825704ce15346184c7d88ea16b43ac871118f9331623a83d90b5a0dcc361875899870a740da89b8998315342c7856f03b613a265fc84f09fa216a4d9c9b30eb132f64ac8ae29977233c1ad890699730fb42004cb793ba2d9a65acb75105532ce0948133098d32c60a680e6847708ec11b81e2995f0a4c32d4cad846e0e32655c7730fda2682654c9dd194f0d1c0d484de994b144c4d04ca385a60b644254ca18aaa170264fc5490b8132761998b4b15a114b623f852d0b59326e1df83c30989326619c833507f9325e1df83c50ad932561f38c491341324e01a80e8992306546144c8f8a8e139a0d0c02d034132360ad860c96df2dbc0734c8b805a06a40f44c8983d205fc0f34c87806632160e381e696df2dbc0f34c838a52148426b86d30c1e0fb404c840095832b041f04c8191e60e6a63fc4a30b8531f65c184da82a300cc0a880e898f714f42a08c7991d60e6a63bc03303d131d605f82aa98e714e45fb4c7184ba09944164c6f834e136a636c19909b531ae019815b01d131a608680b897b315dc5ec83df0c55319e17b87c3053a1d24632c1890551152e30186050c56152c3674c6380720792630c46b098d317e00e801b01cd31761f184ca98b70efc1e2857498b30e841cf840498af095c11c823d03c6135c2b74c5584ae15d42bb823b09ae078a34ec00b0d39314e1df83c3099131461ea84730989313e1ff83a70801313632f81c6989706241564c4986720cd42004c118b4a04b460880e2988f12a40644c4587d611ac253845e98870fa41f68a75019130462d28133182104b6095812d0b8531061e283c30b7d30fe2d284ad18212f662bb856f07aa2f6261ec5a5060615442e04c299832137c1a28708861b0c344118c29104130ee40a839a98731da437b84e68cf719ec3b34c29901630a4403880b0bca203461bc2cf186b2014619ca0b0e5d30c62568b60985f14a43674c298bca0b3440646f585fa2fb2357c1ad09bd0c36186889712561abc49386f510c217bc61446f5924e17bc59a46af90fa225c37a86af120530b65bf85748d5f1abc49785db18511abe357825d182530ae1ec89ca8d5f1abc614cc25115d309e2268bd2984b0b3c609c29d108606d43a546af8fba17c448c8b831826235c01c86ae98271ed4609899f18470a74610c1890e95304e2f889190b4a23c446187b30876165c27e89210a9a163c61081bd09d21c6c4a886f713ba1ccc3b48c1909b615d460985bf0a520f7c1818bb8984317c448c82a905ee304c14e876513ba1d2c26d81b50a56210a609c5a517da28dc4908bfd97aa243a5a7c1bd05511bd643088970dea24bc2ed8b348deb218444b86f5166b0b3445746f5912e218443e87b511e61bd4128825d10860b5c1998b4f10011bd644b88610fba240c2f88919051a029c47888c30f66069c59a829b0a52148434586890d1a))) (q (q (ReplayFast.packedGroup 6 0x10ec21a888511160d0444388830f0e178c44785e11126173c44c8031167210ec442843511161794440843f0f8a057c2ca809108b60f6425384ad0b6e344c40581850d8a252438f83730aea00ac128825903fa324431541858b1e0f640af87871106221c35587050ed21a5c265860d0c5611cc33087091056168417b8865030a13a44a887331571061632381bd038a0abc0c280bf0b1a0fdc07145b7910e220c3c3845b07b212b425485b70d561c1426584730d2e2d845dc836b0d861cdc55cc5210ad91a5e17f8259065d16de362871f06d615d412c8b6088b70f6425684a90a9a15442a48b61177211cc19e84cb065b34341b5409187b2057c1348035012215d42de83411571024639f87370e7a186c361870716fa03a2018c5e30bca22042f085cf1132224c44787871106221c2cb80310122221427e85091122202c2a6858f04ca0cb425484a708b60f7c6a1857506aa34e435d8521185d116e132858f0a9a0bfc1808c0119d61aec4a883550e66350c60a8b88865b179444085e11126173c2f1859701222214284880b04ca226427e88910b1e153401882ff06020bdc432888f0f0e220c443832d08b62e242d085211321116e2c785a30b7e35143b4432d8bc6223c2f288810bc2224c1f882650b9e226417f83010f0e220c4438575065a1cd42df89dd0b42168c6a88d2e87e30f7c22d40918062173c2f185e5110217842cb88991126223c1ec8697112213fc405826507e202440b0803709921c2c38187050ce21b0c38f81e906e6135c2bb40918b9e22642f088930bc6223c2f288810b2e00c434b889109fe202c1f8826507b202443808735098a16d62bb836588d22952048c5e51102173c44c87870062221c2f1888f0bc2224c2cb8697112213fc405886507e216dc2dc854904ca0f6417f830105ee220c4ee80910aee14a44d085b509921bfc38586e90ce234b426f8bb503d2078c3e28365037a2c0c1578c2d819e22322dac5e511020cac01840918bca22042e788990f0e00c44438c010c761aec2f1888f0bc2224c2cb8697112213fc40583f10b6e16e42a485b507b20bfc18087330e6e1cf437486c30e0e1324262814702be05643e287e919ee02441ac4a87805603e2048c9dd0f0e220c4438d2f0a52268422e865b083a024406345b784ca0f6417f83010f0e220c4438d41065a116c39a87370e7a30044ee86c30e0e1aec264814702be05643e287e919ee0d6466c85a10b4626842948cf887e3099417f83010f0e220c44385b70b7a3504399873f0e6a1cdc33889dd0d860fc401b8aed03d22e0c42443f187b218ac5ba867307e2148428a89c198da080a34bc3630b9e22642f288810062178c2f08893111e1e24272835f19c6163c2a683d905fe0c043c38883110e0cb42df85a10b46116c34b89a088b705841348c2d09910cb63b587690e0e1c7c264832d0ae900c62e785e30bca22042f085971132224c44787890f0e220c4438031101613fc284889106be22142a6858f07b230e422d826904b21a5c415876b0ed21c1c37b871f09d215b40de85211a9e2ee419d8341098a2704445482b8a9a2f442e285a117711a5e1ec8529067e295c4ef84d888b722141ec854d0aea1ccc39f8735130e251c4a28bd10b8a0cbc2c384a30982340449c40318bca22042f0889304ca21942e785e30b2e226444785a90f0e220c4438031105615342a88549112213f444283d90d2e0cbc35486ab0d5a1b0c38f87070aee132c264852908b612a42568a8716e9351e2d189a08d2f221c2f288810bc6223c0a785cf11321784449859710ca16a4018882b0aa21e1c0b0862b0d2e05643f4815f0f8a051c2a6889109fa22141ec854904ca220c6a385770a5614a417a8bb91342069c53585a3146e22345b080cf19ee03d46aac6c9012a27f26a3c5e51102178c447814f0f0e221c0b0860d0d7605643f4815f0f8a051c2f0889307b2173c44c88830e6a1cdc39e89dd0d861c1c5ba84c508d233dc1ac8a370b4616c44d0851f19f30cfc26c4cf786d60dc41a0802b111602c407d4b7589522ee45b0833f06d520ae1328899111e17142518b39105622141ec8d410e7e1cdc4a386c31a6e0cbc3e28147019e109c07c835100560dc2415c4ad095209943c3888706c613f4448858f105615d4399873f12a2251c6758161065d20ae13283df098633dc675403184ca1db43b28769128e1a3433889dd0dee1c7c69b832f0f8a051c0a7815902c200c42ba8d410ade0f3c442852b09fa20ac4488b750b1e21246a381a715da137c0158cf880631e1c44188870a9a1544448860d0c5613f434b888507b215dc29582f5034e2bb455280310eea0a6a6a9c62b0d2e0bd2543c6cf006e1aec1ac8a869aa314a44d04d4f8eca1dac3b489dd0d8e1c7c26f83730aea06546a6c02b04a207ca61cc8990a9a223c4468a7706a630e26a5c487081535262d185be9a8f22441a884e6969f25445a74b8987be2e226a2c6f7169f2d3c2744d439a6a15d24ccc999065d35061ec85749a7f14ac2b74cb78aee32dc39a4d3d8e6a277456d4d3b928a0ffa69cc73513ba34ba69bc15f065d34d64d184e683bb1bac37789dd0d8a1bdc26f836f03ba13aa699c4e70e421c743788767083634c62c38cd89a5f136c696c195034e0a744244d2b87b2272e050815508ee272a50cc435143134a62b384da8d3b) (ReplayFast.packedGroup 6 0x1d603c80750991359e4ee8cd29acb0f644b24d63886a165a6b0c25103f5357e21a840a97cf05342558be701cd2ef60ae8267177a039a6aec71f0c8d356e1bb8d598676355e29384d89aa3057c23a84c69a9f057c51b80e70c361db25c5cb8b01cd351e2e189ab098d351621a8ab89a87148c0cc8940972f2e5c2e04d3b8eca277426c4d39813202943014bcd8aee2f341b94d2f816a266a008c01110c934b65e8854d0a4e2e5a68ec4d917ff2ffc1b54d13837a06540fa4cf989fe165a671c16d016203d2666c2f7028e0cca30ac6150989129625584a51341332637b86e2998b2e0c26f4ae98a4e31ba4c4c0d5055524e657480e8830b069c0f140118022225c0c2888f0be233323c4c2ff060226823b0c447081506163b0818510151e1e28489fe830b06143c447618022225c6898ce3110217bc44987870ec21e223c3c5ef11261e1c25485910022225c2cc89390f8a16fc3b2876b128a1bc43838cc71116262444283d9098a16ac6734989931227fa648c5510a9226824c4c011112e166427e8989112130c61ec8a568ec315343b088908f1324e43c384110f12267a4dac4ff09f1263e07480e7013203223c3c011112e1e1c67c88928f0f1e1c618888a910f33241b947878022225c4468ce31102176c44c85990be2223c3c484350b2e1e1c44283d9110e13fc448835f0a4e15342c7842514ae128c4c74887911a338c44085db113210d42cb87870ac626d428647878022225c2cc8787110e2ce427e880b1122149c2a6858f1a5e1c3438889870e6e1a82618c88d19c6220449c87c50022225c618888508762ce42cb8cc5101530c6008889719c622042f8888f0bb622642cc893918621f1263acd3b0e0130c600888970a4e0d044d98c7d014e212259cc43b13a52a1e0ca8d0a927324e42f88ce3110124e60088897111e24e4228843f08962214446888b08ea338c44085db0bde2ce444983d9098a347438040c7811a031a49cc5971922033c208888f0022225c3c38cdb1102176c2f788990856224c2cc8c75127213fc27a8885101634e4157852718620cc45434c918b2e223c00888971922224427d84fd09fe224c44283d90a4e34b466d88810bb62ce469c87558b5a1d542624d3988d211f423a87e9111602c40b680fb024a02040254d2d8022225c2cc8d139132176c6664c918b2e223c00888971a26224c66d88811272176c44288990b32324230ac6150835344e008889719f317bc6664cf789f6165a67ac58f13292b262c8854d1591338e0088cdb112d30b621485cb0555280e1c8846114fd24e644084fd112224e45018c2c99c3140c2cb49898a4e153469789890b7d333666d8880998302d42054c91897a176c49c88990b1e153405f80cf111a2ce41a98cd912de1082501c011112e164c293850910161e1c44388811a5e1c3438889870e6e280c2ed8898940715342cc86a09273004444b84e518ea22342c989390a12202c29385f10bb6226459c854d0b3216fc3b2876913ba1bdc660493991121e2449c817113dd24e62728c75111a22141a985930022225c648844f0896223c44583d908ea24e41b8802b01e602546938a03167124e60088897111611d41f486c1128a24e2648c3530022225c07c85f10bb600ac447889907b215342cc8371177e336263ac43f0022225c3c485f10bb6223c215889906be0dd428480f9101605b4670847d0fd130e60e882b0936b13444da4c2f9a2a108260dc3eb19e92df61ec84c8957310ac55c84249607101c1a685410b612b7631087029573050c06949958a9a139a4b8c569171216842e0495b89362952441c6a90e061cdc3b3832f0b8a28dc0a781610aa215242d189a117b22e241d584c48c4319ac32280e9053207a20c2c1c9136902464ca84c680770aa415682f7017e25c42e24031865e34142b94011806216542f185e5110217842e788991126223c3c38883110e02440c2814f02be05640b087c508a210fc2258885111a222c1ec83e90b1a171c306862b0c421934008803b0e11171e17f855104b233342e2458d88e60cf462883f1932a0ff201dc5910b4611ac26286ff0dd23114536808f01fd00461f483d90b42152466c87650ed61da44a286c70e3e15d41a0826506e61004008803a830b1e1c4418887030a0f641ef83d5110a10ec223888d11160fa42e386a50dfe1a5c263846b157216344b6876707e20c0460d832e87e316441f889a106ae16842a48be08b1b221421d888d0b22111c44584510f8a1e1c443858d14da0d5c062895a957316443c38883110e153455c876b0ed21bc437b8a6d10ca02fc56e84e89573153453b8cd9060216844d045c787b2221421d888d0b22111c44584510f8a0f541ef87871106221c37489870b1a29b406283f106ae153453b8cd905fe16de2d08d4687e31af435d8633180215442e2418589921bfc38587030dd219c436181850a8a153444885b7037a0fc440582651a5a078a2dbc78909f20d442c6888506ba0dac21a83411115163621d8447111a222c2c8845b87d2106a1f8c1cd10c90616264870b128e1a5c382871f0e061b0c30d86ff130e25441f885c50aea0bdc180825104ca219440581850056116c44284510f8a31d4073445b8ada1e1c441888706e60ea41a0888b086a148444689a10b4633620c2c1fb037a07342e38890812300c42f185cf1672)) (q (ReplayFast.packedGroup 6 0x18bc31e80c8930710ac680802514de260c1654e4b9bf629ea724c50313fd36d66da829c9b2b2ab455441f7810607da4a1c6e70e2e250c20045378a7e14dc6404971877e25c25dec033177927660d189d898870ce4621479d801a1e726c4c4ff1b11220e25488828d43310435049f1992e27c22b5c3bf0ad533566ca8cd4977b0f7c5de454f98b6153a2a5c3c50a951c862c98720826b314c09a4d19831a346220fc593083d119e2c184669c1716447054c91878a32425c4c3bf171112961e184a48c0f007430349918b1e2642257c3c3095d2f862c88be0949b00645264bb987862ee2359c3350d650fbe19c83ee988700746214cab8fe232aa723c1d906192d663bb8b5893df37ec4f74ad5801a2b52651ccdb194531162d18c449a070b4c6814b6180422d826cfcdb11b3d391605a87449c8702bc3a44c7b8a7231ea444c88907353906477839a9647009c591436180520d821afc02906bd323e1f583ed0c1e323a71fc18f03a9323e35e86d306aa323a0f0c0e712d20782664c3e906a60d042758cc90801107e1a983e90682137c38687150dd21b1c372841f06de100405f802b012a03da71ec095133938ee10782c89c730f641b54e3780562f32545ca8b01c5373e0da87388d5f09446e7434386861aba6c9c84f1c22215a2b5c56b1b252fae43f85091c6e2fac4884e3781ae1ee42088ad50e7138d6354832e9c67276c39c489585b238cc18488949c670bb41998279108138c654085b09c5f0df448f4ce599ca1712716cb3709a938ae0e489cc9c5325542d64e278e0e388c2654d0996ea208c2438497099e30ea5bac3d90b32149c2d687550eb21d6c3ae84ad0d861c7c383856d099615242a8815d16e92f5e1b184351a122f5c2034d09886a034468484069c4b0094014842a9c4711a42d84d83833a360a710c52b1af6277c52b4a8386122a0a4f3c1cd17290d76014835c8093018c02489e696972c9c5a5806e9c3f0c241544e1d83960c5c1544e1b880e11d442a4887910e0ff270cc4a916f9385e4a8898709d2337c53b4e159ac610d427f835f1c27340450180d09c2315346994e0f894626b2704cdfb001d02160428e089b1336242cb43db87b605842654e0d87b61322705c4a9146e161c20d4e09809207e20a0c2ad02820aa2703c5990b7d38160248a249c07276c3d44e0193f60ab26ffc6f10e2937f64ed874a9a6b34d42b64d159a2a139a1d8c3b1081937ee012802705590a2e0fa8085051537e61a086e10e222a5c4a1c94309bd37de2c9858709d6345420f4df5858a363c1554df38da227126f8c9a30add36666cc82ac9bdf15340e24ded80a204826f5cde910c20b544214de985b20b6c41349fb804e27ea541c2ab1b1e2a0a142c30905560aa40e58dbd050a01bc09d8a82969f163c2a685271a5a15bc17b8b4f0e6500ee2c8803a9bcf149c23a856f1327264c2d64d0f8a9a343a0e2c65b0eca33620c1c183038937962c782ff0aae170263ac15908ee31d2696c5991a59378e23a84a90b321d6438187670b5a13142b28cd89bc3276c3a64ddf93be136a6eecb8d106d36766ce82a89bb706cc3a14dd9853a06cc3a34dd78eb2375638884e09b37366c1544dd39232178448a4dd183661d326e7c02b03f9373649385cf1251372e2f087ac9b93240c2f088fe9b8f229412f88389b8b0fa46db4dc39086173c4224db78b2612a46db854d037a00ea6e0c8a304be20da6dfc8a904be20f26decd6d066536ee0e687a89b7328944dc4db78a9a164427487210e3a02fc3b382ab05ee29da6c3c509039a361c0fd4db598420aa26d9cdb30bde17944934db3915617844574da19b4222c42eb88aa9b6317b42f888aa9b5f24742f788a89b5b22942f7890a938f271c413424f8666093c6b64dab914617944814b6b96d624626d4c023004e07ea6d3c52709b5369625685c298eb31d426345698b3212a46d28cd90ad2159c3aa4da58eca1dac4aa87070b5a15ac2624d318a4e16646984da38b1e2cfa6d0c5db0bde24a26cfc8a70bde24526cec1c90e85366e0e4874a9a6316b42c78d309b3307244e24d318a9a25fc3a947218952153427487210e3a1bc43b38d3108390d3e1c783c707920d3c1bb4d978a1201140fe4d9586720cd42014d93971215a428a4d9182be2a4a6c7c13b01a936360588449081100be051802f01d1362e0e882ac8097012c07c4cbb8162357a591c4f506bd267e65d87d511f6348c40d408583ea02140fc424b839a092c15484ff0b2e267c126c24d0af3073427f85c91b0e15e40fd499f839a13fc4da8b2306ba11444cf4cf385de33ca125c4ff0b2e36240e68d8703f6092c2bc81cd0b93133c15485c90ac136260e684231369361e0118a7a8fe71fcc1cd43f187e21312699c3530b2212a46994c7f8862123453f453591de14d2233c58718fe119a393c727001d36160d38291012e0a6a6c1c4d719060fac200446f88de129c2634d8187b213126bfc5b10a3e136213ac28504ea2c9c03782af81960aba6bec0cf086e10aa6bdc52b1635043e0878111099535e623784a709892f765ee84068d6717fc35983489aef03ec09b80f69aeb137c26d83a9069104d611a84cb098e01fc09a860c9ae719843064d71833a18126b7c1a709c514ee24e853b0b6135b60b78d6c8d631ac436a4d6d82ce01ba6b5c011112935a603b80790aed) (ReplayFast.packedGroup 6 0x68c0f14ccd895228dc66684c693c70194223804713c5346623a8a0115b522262f788a08b3f0e541cb83cb071e0f342cf859911122d5447b4c2b85c622825d7c04513c52aa60e6886e87770b8c42943af806a0dca0fbc56f0ad615b205dc4d11cce02ec0fb85e5114107de2f28baf13b600342f2884b1136227c3c584b1105a22a42f188a70a9a0ebc0e48a170da201c417b8d7b17d23884386825303ed0ebe2f2886683ef261c72f40bb9cce13440428e768113122c4be40858bc6276c04285b108d2126c24e80bb0b660c9c035806d10a6239c47188dd03ee07246e288e1150a2ce43e788c902be029c615408581120214473432583260b0a042c5e311c6276c429806d00d616cc193808503ef0c9453082df106902162b1838f072e07dc1e483cb039202144708e111b8a23243c388dc810b10945428b390b2a02120fbc1b10a85022604480bb89a63a32044c4b113b612742f185b10a3e0eec1d983af032206340c982c30592041404484070b2a112c68c4089864e2aa4006850915ee02ec0928179011207da554c327155215346df825f1b8220c456d87110e6e30c441d4dbf8ade1cd44ee8dbf17d220dc56d88309b7f215456d884e955320f442d8dbf11fa244c46881ab1552275e1ec89d69b8f15346e3885910763a4e12f8be89b8f15346c98dc717d23a4c41c4dc7864e097c6e38e939c2220c2746c39b020e064c1644e779cce3a142588e769d0b173c47b4e779cce276c2e78aeb10c52fa62958be89ccf276c43088f30962210c0c982c305be22bc184887c97d32fa46bd4e5f87aa20aa519cd6313fe0d7250bc1411c3a01ba3b8c44d08720d722afcaa90e221cdc29fc3d90ad912c6268824e876f04c407143939cbe136a127c00d041639dc50b84b10ee20e4c746824e872709cc29f822a849f39dc10584b10ee228cc1608a1707260894006855f049e282c73381951d3a089c12883b71d4a3a9a733ce671d423a42127c309049d399e4548e97115512c650b8393044a00341058e771cce09c4258822b044e14fc0ca855f049e0bdc7498878849f082c73b800d04e2089c0c4824e876f094413983b69ccf282c1128e8510cd285e7338a169d4f06541138271034e212a749c8771d2621fa752cea305c634b44314ea3834e216a750c3271d2e0b8c42d44e383520d1c2714e9f928e34da4b4c03903ce25a4072437f889a13f41bf4e9583a20aa2740cc190c1539fe05384750b5a1d7c3ac868d0dc2279251fc59110ad14de2348a00844b39dc1058e67044a14dc73f4225841639dc1128e8092f7397c63742259cce082c73b8a751a3e147c1128a3f04a2249c4bd829d10c139e621d835b09fa0eb24bdc20b034e136c388873709a2248473c897b125d3a3617b8a609cfb25444c38cf5183e0d445a64e79858221f2121c2430ac117fe2ff861c9ceb029c3ed45379a3e14da53ac20b1cee39fa063ca75018d28fe4118a3f146528f62688a3c9ce70b8c4334a3d947a2982519c00d160a09ec5194a3d9cee082c7408a3d001a082c73c8e731cea094413887511d1a3a5251ece77001a2c1413d82411cfa28f2746ce9d1d1a0bdc0d3886110b634b4431831b108d3a7640f81a710b93a6e492852712553a5617b8e9506363a1c4334e9985c622a274bce9311620b8c4314e95925a247c492892b1d2716645e8876513ba369a739c119088e39ca748c2e310b90ede40f88251a5a20721bcc37f06f213f41b04119876e110c08c43b7876e112c08c4e8f90ba09944034e8790fa3a1617188468ea3082c16182c9027a39dc0068e6704e61d421dbc3b714c13a0e40d826512290ede73b820b076e39fe0c6822c958b1f044278bb5100d0ede741800d147a04f4139824100de09ec105827104a20bdc7488e791cea399c73f82c109a22b1473d8e8509a602541db839a9d0b3a1c74286a50d52261c3228e8f1d26208c46b8d910fb93a4e74482e310ad3a3e46c88251b221f7a744c599146d3a1e48c82e310b139fe006851f1d0628f409e8273048201bc13d820b04e2094417b8e791cea3a2404a8e8f1cfe3a1a747ce8f114d3a4621a8e729cff3a1435486ab0c8a1c7c7488b131cfd3a4640f87d91b22234a747c8791cfe0f642bb873f128e219c742ce85065d3a364038e8b90460b8c4064e89801a3a0c0448e771cce049424c8a169d0f246442c82e3114d39fe73f88d69d0b057c50f87c09d0739dc1058e81831a089a73fc84f05c6227273bce671ced39f609e806e958b243c56288569cf7229c455889d116238444544e799cce126c2d88d1f8a82347a73bc053142d1d46115853f0ea139d60da89629cd3206c40888191cd22072739ce67023239bc50b4e7190ba2f4442d4be597ca21d2562c2e31149046610583b1158a101c08c82c8958b082c1a683b3031a2b12271c52709c539be1a58499080d39b621f845106b939ae45885d9114d39a640f8e111049399e0838a3c9b07029c67e8d830535399605383fe9cc702645d94e6184ce095c5dc45658b46129c2df85650989030e06280c30a9531363018c4c9cab395414e4e5f8a9a2fa24ecc34113b139364148e4d053939766ec88089cb7170c11e85be9cb325144f24e5783261d1a72ac18d0e8d394e2f7887a9ca3062c3a34e4f820e0b1228cc519058539360da874681b70fa45978a6d07fa036c26b81e88c7b)))) (q (q (q (ReplayFast.packedGroup 6 0x1cac3028673030d18c625384ad177232ac3d9849b0f3504be2c785830b02317c0738bb9098e1bfc38089870b8a32b42ac86310e5604bc32680fe8cb3230445c87ed116e286446143cb879a0f241e58900879b240c4008499091232021e5cdc90793126c24384970fe50ef61dd83971b9217846af890a877724ac4208c0912490e5e4878d5f12050e56629861b18be1644306862f0c520174315863b0df61b5433b80c901ce00e40ef820707c6132c26484a70901081e2c28383070a180c0c3c207030d0d261d0830102be317c4ee859118021ad431d80c901ce00e41a484de86f3186c4a382ad055202fc17b80e7065e00ac6b041af89a210cc58a8a0483070d04547406b923e141448e4047808e23bc32e858f06f1011e47783bb11e61a8c1cb83c9079a011c0d788e680cb13fc4cb404780ca19741cb88891c222324284804713fe2372023c7131142222432e80651c2223241ca87cf02be15342548047116a1e541de83e900d629dc1e5876d0ed61da428f89470de21c1c37b832f0d2e107426484c700fe0314235860d171219842d08659030613a2035c8890cba019470888c9072a21bc208806b05ee26221e5c8890cba1c4c45080651c2223241ca87cf02be12a41dd88f314ee1dac3838e23098d0e561cb850908a22eba032c3c907962384032843f084901961e483cb11c2340446e865d077623cc1cb83cd00ca21bc6c488e7167223241ca86a38bc6238a1cac8890a9a147c1ec80d39a7a15b2032c8e10cba222438988a106f215340698889077623cc2f188e3072e2ce446483d90f9e057c03282510aea389c39e406587920e5c1dd88f31672178c32e85b3072a019406885951c0a1a8a429c8eb065d20564ee8d7a86cb0d94265471387761794479465d87763a14479442f802a25921e3c01312c90eee47783bb114210bc1e385f111c5167e4a98ada885f0eec21788a0878f22241bc839707920f1c2cc854d0b3e23847088cd911921d9428489dd0cba23742238d5a8cbb166444483790a9a167c4708cd90ed61c1c3788765128a38444648397078e0fa423a8cc707fa1f3c19d8af68b3f0f241e5842507920f2c68088dd0b32222421d88c90a4e34621bcc8e706f221ba217c5db11ed06be55489b48017002c32e81ae872f011c40a438f86a6106a1bcc047102a073427f8b2c869f34a42e2412982da0cca06dcd73038d011e02388ee80db158c2fe404790de01b4429842f00da214c02383970f9e0f241e58d0111ba036c45085e511e6167c09481a71cfd04a606d88a10bca1c4c47940db808e0e5c3e783c90796340446e84bd00da214c06d88f7014e22241ca8d1b119210ec06840db8b9e176c615404787960f345a488e102520e3c036885303b201941e3895b01b623241a781a709fa239c4f1804706f1278e25488890676137c3868db7130e161c60f434f93c60d3a06dc38f0952164409487cf01b601b44298889116a1e541de83d9106a22842f288f3034e167c23684790a4e339c2a885490e122b74385873f0eda132409689f095bb00e44448795077a186c3388bb504ce18ac0628cb092b70e3c06d806d10a604a43e781d9111216544ad8add13c6232401c8e1111ce2cb40de81a709b62ab40f24add871e12a42c881290f9e036c0368853111222d43ca88dd014e11d4235847311e61794450826517ea02fc06282ab05ee34dc35286a9130e19142e28c6b1921256e2348e66906b057c132803915ba2df2389c52711110e3e036842f10a5036e0368853085e036c0368853034e0e3c479859f0b1b1c4c2d6438f80da214c0d381290f9e20d447b84a901b61794450815f098e184c38040db82521f3c1c788890a4e23cc2f185e50b9e238c45088f704ca057c2c884a9098e1bfc38587010dd219c44a280db12b510be47185e30be230aa094c42f08a2112c22788c911ba238c094883511ed04a61f4806d10a622241ec88b50f2a0ef42c884a90b1a069c1a084df07e21c3438a846908d6399c37486c70e0e157c20e8373099215442a4812900ea2682733c8890a3e149c2d888f2906b0f2c1e68834885f0f2c1e6842f169323dc41ac5cf0bb62d5465188f2885f10bc47985970bc6238c44485e5114209941c7806d10a620d46e2897b12b7256c46e483580da214c2f288a10bc6238c44482650952164445a8795077a239c27e88c907b2171c41a84c9098a0cac0b0814f08d2220c30685b10cd61c44330851f030a31b40e348358bc6238c44483d900da214c2f288a104ca0e3c37f870b0e0a1ba4338871f030a15dc0de851f055a16c405f849b14da2372217c38f00da214c44482e305b222846b5816d0612387c1998251169e239c0e886a2872f0f241e5843f16910e3e0368853071e0e541cb87f3085e0bbc479442f871e0e541cb87f300da214c2f282e1114101b673b88a1085e20d473385cf085e39dc0ec886f072e0e3c44485630a8601b4035829d053e06e40c5818905520c8c1648b530b613a5e1f484a918e93a360c681b89cef21bc2f288f303b20a74217883505b606e46b581891c3d370627e8bee9a0b0d0429383fd14cf299c2d648eb9a0a15d2444c8ef11d637044444e6785ce23ca6e0c3bb1cce23ca1ddcdc10775399e47785e111d530ae61588f29cbf0a6c1fd84de9b830b9c41a842f94161a8a069c3c900d60f2c069842e9b7f) (ReplayFast.packedGroup 6 0x208a277c5b30b1e001c2c886850ec20d8c277881d06be10ac0128e1489df163c2c880070d0a101c2d9876106c60d341c880d109de163c2c880071ac61a123b0c761103a1e1c46847618b2e1a1e27f84fd10211a1640c8cf91211081e32c8d6a800f121434280070b1e081c34387cf1b5e1d842f788788ec316443b08dac8f9f16442c788a9114a069c35982ef0fd6122424c878f899e1822359c4350b0a357c20380950676270a343c6b30d0a081c2c086868ec316cc2f88d630fe61cb616c8d6a8d6716440038685040e1cac2c7890910e61acc01c86b711991cae2c088a50d0f069c36c8527012a136c29bc5371abd081e0038db3000e081c34385f116d51a1e5b488ae840f035c00386850b1e1cb4395803907e60f643b086870f9e081c6a281bf06a2027c54a863197362db2103c6850b661644003858f0e5a1cac01c876107b21a1c3e784350f1e12f42f281a70fe635ac16b88c308d20f6425e83f30b66081c1e680d10a220d445b686c90d821b0c33889dd0e062ed426f84c504ce095c19f86308fe710d470f830909ea260a3e7c6850b22035c439890f09362a0c3fb879585ae35aa343c5850d0e10d46af8407012a0cec1b98bc30d911a1e2c886868f1f358c34347618b66164400386850b1e1cb439583d9097a161443388a5115e10d40d3876108d2126c3f5809f02aa33ba3b0c58517ae35546af472d8e2622a2395c6b50d6f13f44ff46b594562272343c5e5121d0cc619882aa8d0b163c34386b50d6e1a1447e80a70db21c4e2f289208d0b1adc343868510e2164447c86b5000e2f5446580391b561ace0d3852709b60b6438b8d6b0ce22f2c70f4685814e1adc35a86870b221a1435985e517fa1b662c281a70a4e2cca359c6b70d0e348c2f888ce8d0b029c2c28bc1097a029c35b86870b2216cc2c1868b151a1b9457187a11cca11a435985e50d0a243a359c5e50d651a162f2843b10fa1a1440046b78d0e001c2c8858f115222944518d2317aa227235ac687000e1ad445188ab0bc222bc05385830b0a069c14d868b0bda1b9457188a68d6b1a1c003858f1b5e164434386b5121623fc6918bd511a51ad62f786868d67069c2c18585014e348c14d88d7119e1a2c3728ae28d47259c14d43bd877a234a343c29514d224042c18585014e0a6c34586e51cca11a434489490cee2fc4495468586b6035c0688a050f1e02fc723814701c519de16c82ef05da35ac336c7ff0cc3210432cc047096227321cbc1d11399001e171800686b313443d64007800e16442c7858506b219644958919121e24841e585ed124e09940d383970536198434488d70c2e25241ad84fd17c62bb21cbc095014e0e5a32cc4850b1e196400385e3122519862c2829b0cda342a32ecaad1a15196600385e3092713443a644858b1e38ba1acc0070b220d641e58485122e1254248c2e10ffd12160038591090a241c21a843b11f6348c467448588721254241c2e10fed0f2e49589190872243a1acc58f06b20f2c49082e11002124c24284cf19010f2e24884830b1e178c48f84cf1c810ef669188fe87430b843fd4359800e07642c8858f0b66035c489891910ea0d6417087f90936241c4cf80d0872b160c0538cd11cc90d66245834985c21fe2103c399090e0f32097c15f0b06399437386e1128e1c0c1ac4007834e16442c78007012a029c04f82e305be04bc1de838b0796081c6e4849b03bd081e267892083bf17843fe41bf90fa21c424d87e6825f057c0ef812f000e029c04a8207069211a46858007012e027c053809502be077c097859115da061400d803305c619641ca8d370d4e1ab44ee870709be306426584c7073e1acc0df8bb8872b16ec26387010e0a277438f8d7518b61ad46004359898e16ec19743499a16158c25e83270b22163c2d98aed005617f41a488f90ec223321a4cd5f11fa39e44654207800e025c053815f03be04bc334866f0cd62a3438386a918a60cbc2dd84c709920f7c1a4400782be077c09785910b1e161414d868b0d121a1c54687070c2e1aa462f80e3176e314c19782ff0602300431d86610192001c0e3818483bf161401680a301d21a1414d412f84c6099412a825b02be04bc17182e1059a0ca41ac84ad03be0e8c1cf8207014e025c27087170e2a1c1c1ca438b92021ffc24d892a840f161414d89bd0d11077e0af825b04aa0994131812f05c60b341948359095a0e042c1858503be0a6c3458689151a1b944a48c5f1b22313c30686b51ae9077e1c08591012a029c04b83bd08d2132c385861b18be183402e862b0c7619dc064820703be039a1acc3850b22163c2c281870dfe1c2c3808703130e1a3430d89dd0d86171414d8c5f0ab2029c04b872d0e561ad435d867306b2081c0ef8d7507a20dc20c3c4c707421322097c26304ca095412d815f0b22163c2c1858505c60b841668329025e0a6c341868b0d12261c54686e50e0e252462f8d9101c602fc0c3838b0cba399423486a30946136c28f85b11256243c49088d7085b10ec21646a38b8a144e28984da8cbb19742568cb3099212041f186d90df51976629862f0c521bec36a848118b9061e6298187095a2ee430680090c7603220c3c4c90b8a0f8c2ac86b70da904be2c8858f0b0a02540538097077a11a41e585110cb218c426386ff0e16261c30d85c518be04bc2ac81df0e5a)) (q (ReplayFast.packedGroup 6 0xe5455e8630872b10542d485370c62176c27882e308ea227440688f700720c6c15580bf072913c631885db082a1abc2d482e305da23dc416831b0582292415484f11c7d1abe06b86310bb610542d482e311ee228c18d8d631be918c620a8007083113ce2c98910883316a416c82ef133e1abc6b544158a6e001c36c86b30b9e176c2eb88af1046235c6e6815f106a128c20a890f08322c9c4a68a1b11ee0bdc4794419886a358c212835f09e62d5447b44158072106420a863101cd1ace00386d90a6e209449786b311b217845d88b27007237340af82e104ca0f64401849b0c4216c439b8b7a8a6f001c29b86d90e562af62ed82e31cd51cae36c85a9123617c447546d98db22af449746d98b9e176448c4537800e160c2c08537014e1b6423a8ae30dc20b8c3ac8b3b1b411b6629b86b30b9e1b642ed88af09fa23dc50d831b0582292471f82a88db3035c2cb843b0bb623dc18d8df48d67029c0038585104a24bc2f08bb11b9a099416f88450b920bdc69b8bc50d4d14de00386b3165a13f428185370bb616a44f182e30b263684451872b101914de0038581104a241449489230a4e1b642c98ae9012a14dc4884b2d800e27fc48285db05c6228a359c007164e27fc27e8b2d0b9e176c457882312420b842c981a7121e286c47b86b306362cdc1e64b2d800e209449789231762069c2c982e11222200c24d86b2964f24142e78902962b22942c988a89623243c2c98920960706ac0d3880495ef0d6c5a64af39ad62b76258874695a312c43974aad89362c0a554c4070a820d32499c4b10e71011e0238932942f011c50b44b1808e12c2127c047049d278602389e0952b011c68f4751808e1d4208cc047023129d60238a74844b011c1124a3d808e28f2541c0471b7909d60238274850b011c1424a67808e2d2a52fc0471ad9149602385248513011c1444a5b808e2b423cec0470f3909c602382708737011c1cd4799808e1e62515c047164d0c8602383209443011c5884273808e09ca4f7c04713dd28660238a5e8617011c1854973808e25ca037c04700dd27c602384b1001d279e02384b11371278e74c89209387160c2c084751a0926f602384b10e9526d6739887c933f2114176892e9307047409284630215257e530874692b7286c45782ed105923de6b58ca3166923ce1718ae691df33cc40082e30fd523ae579892e8e270b546b546af808e200c25887388b930b346b58b4512bd13be19d84088967029c551446185c60b6447388ac825f35ac16f82e110821ffc24a85b10a72150472084b312f9001e003848481a3121c24b8e40800f001c068812f10f9034600380d10b2221cc21a8871014e10e443a85830b021182097c00701a21644439843b10d610e443a843510e221b42c185e50bc2219c43c812f08d213ba003c0070b1e172440e87130d5e2482389c0470b1e0b8c17782d911521fec6b58dfb05091abe023858f0b9203442c889090872244c21a88fd11ca179445485e1123a0b3416f812f1ad620f423484770b621fec29c824f09a9172606880070b22035c2e4843913ce20622e4c713039a13fc35780d10b66035c475843b1b1223746b582cd0b92158c16c8db28b9307342fd80490b9123ae2c8890f05c622d445248e79c3e35aa471cdad11c30b8c48748b59c3e1cb2389c0470d5e001c2c8881910460b8c17782d905da20343f0880b100a387c1848dfb03a635b464e46af8b2216a438985e10d5e242c6d988dd10df0b346b546af81ae034438984ff039a1d8c2f285910b06161443780a7116a10ec6c4854511ba35ac16688a7113a0d041ec81830dce1b8c34686c50e3e0a6c1b98575032a1aba46ecd891c3a15e245ac0470b22034438985e501ae07343b18455114a361c16682df1ad620e470e827b1bf60504037486f89fe073447c88db0f3622dc45188fb087636240af88cb0a8a0f641bc870b0e7e2df42ba856d094e12b412c82690a5214844d04763886a2e52389c00710361c4c3b0c5e1103d1c4e00380d10b22206421d8435102e296c0038813025e11a43b0446188ea2b8c37082e30eb2219c2d68e530a4e21e2068c58f08c203442f189210be2163c74c40d18b1e1184068891d0bc224841718dae8d0b299c57140d18b1e118448980d111fa029c003881d0b2224242c18b3911a20d7c1a0818308561b9c37180bf0c36252455184d91152149c38944618d0a001c23046858d0a178c00386850be221ba342c58f0b22001c34280d10b06160467c8813102e206c3b18469025e20342f28bd510463414408412f8b06399437087030dce186c4a380a7000e16140af8697154604bc51080e9099632cc1348d648ec7001c67c80d1102e158c2c185970d0e13f40c183410dc6252426c87630ec2208a450c2cd10151d86408858309df060c1a086e3129235fa266c4d10e8d034606880070b1e133440e806b0b2d133600380d108c333e440f85e10bde3a2a068c58f0b22001c34288a109de163c2c880070d0a16cc3b08363116a0d7c6808461099a034245ac4ef000e33e445a85f1091e2034464c2e10fc122d667c858f000e1d842778469000e163c409880f0eee342440d44ef8b1e1644003868509de228643b880909fe358a444c3b30b6113be2c784ef0be2222445485e305c62482444c4ef0be2001c2f1886f8b2e13fc74547cf85c6) (ReplayFast.packedGroup 6 0x21e44da82d9002128063ea87d117aa270c3e5499f819e10ac5918a848fe717c42f28007004e267c16c80110fe61f544da88748fe717c42f28007004e267c16c80110b2e13fc5ea87f3136a160458688090a4e280457449b5819e288a3f9c5db0be21f0c3e587f313861f424cfc59709fe2f5400388230fba246446b81a707b221f450f80cf120610ac5e3834106a22ffa359c91b0b22241a013c5db0bca18c400387b704760b6417680111c3e009c29281710f32267c2c888388c6324bc2c8890e825f04bc45682e105be0b343ff88411ad604bc32c44f781620ec2097c12f09ee173c4da44f7800e13dc3ed86b30c62033c588ce2b05592af61ec8d1c948309ec52089cc8d6713dc456812f0d662c4400387db019e0b8416f82cd0ffe21046b5824f1492075455e4b1189ee0df2359c4f70c630df45e045c99bf60c8451044f7825e176409784f70c62173c35985c8940b10fc55546b3819e10fc6164631962a173c1718b1089ef04bc00384f70c621f1c453843f019e287c45185cf115e16cc50286b31b4118c609785cf0c61329628884a48c6323dc4ad82e30c6132060208c80993b01040374c8182d603ea27bc12f0b9e172447b88ef0636287415482c50196041c27b8c6b896e173262ec2651a8104be0978c5c926f160c49b4c5d899a30ae43f858f10ed2c36234847508fa21c465d87e6847721fc2c88872825f001c097823b125a1f6c2c78591123e2c34486424d849613ca11dc0070476093421f8beb819e10ac593c597154b13fc284835e849b001c1258bf4847713cc27f81cd0f6e33e473684f9049a0aa2097c23b115a2a94509892d0b222434166812e954b08ec4568a13047622b4141c5fd037716a43d8829505c20b7c16687ff108235ac112853d14320a0c0dd895c847708ec458858f115213444dc423b8476238a50fcc5d1ac5238e47b88ef12b6231617189bc8477178c11d47b78fbe16443e945c9800e172211dc007047617ec3db87b997ea13cc21f80cf085633841af47b7847617ec27d85fb0ac6001c47585910b922a8447145c9943e1f1a11dc0070bc208ec5fa84f3087e033c2cb842b0a1a0dd401480f9000e2fd43db858f11620b8416f82cd100621142e488988f6f22a417082df059a1fec41e80110b9305ac50c4585901a36ac5b58db3113a2764416423b8bc22fac615823b18d613d621f80cf0b2e13d4215423b97d630ac2f085a90b0616443db88c511ea1ee4458882512362c9c49482e105be0b3413281a71006211444c85c914320bdc038816b0b0a114446c83d90682137c38b87150e22251c33886e50e6e0cbc1fe8d410aee053c239846b047632922c2c929034e22c413285850b2e13f455288d898d7160c2c288f91032229417082df059a069c3fb8839002237ec50c816b18d61144466834109be1c5c38a868d0dca0a6c1fe809508d22bf2635c90b034e229413285850b2e13f44668aa58682137c38b868d0ce22a9414d4c2b8896165c6158591181231766be84f589ea2a12615c7b911620b8416f82cd1006211444c80b109362bf450c4c09914a0b8416f82cd0fee20e400880b109362bf45fecdfb14312fae0038bea89e713cc2c7859112112fd63ef858f0fad2fae3e38be385c20b8c16f82cd0f761efc3e28bd7844a1d225e2c541093a16c244bc95b115e0b3444b4b47915a0b8c5a34395872a0b8416687e8968f2d1c456488d921e0b644464bc392060b64445489795ce225a3b1c8a305c6240a230c8a3059a222a1cac88105ae1faa003c763000e0e5443d8bc308c222b25e1c39516d30b8c5a3c2e105be0b343ff88411ad6297e11289cc88c311845b44895891612747204285968e0a12230c7b105de225423087ff0396297a5e0c90d0b26247a113c2bd03fe089a5d7c97d18f52af618d82b0879b0fcc1e483cc91e710cc7374007957a23cc00385df0ec52dee16b8800947b394c43c4007872a245c51e80a7000e0e5449688f3052a160c2c28a6905361a2c3728ae316d317544954b4d85d61ffa51ec39511e6240451e8007072a17544964a3d92560bbc16c82ed0ffe35ac51e88409697198c0e34b4983a22e5259dc4b11c1123ce4798395052a160c2c28821115a240405382e3125629a414d868b0d121b944a48e65166b11a45f84b3385c62462596ce25001d23ce4798395142622b251eca3d13992af61ca88208f1f125c3c748f38ec60fcc1ca88ad10f616a41ca82e10ffe0e2c16f82cd0b6221046b585410a720c6c7278e408ec7001c1ca892c8d0b11d4342472b925e2414494891b13862362357cd23120513c646c850910490e5600384f1072a1aba359c9c311391abe43f85db10cd105609880e6872b10542d483950bb613c42e5c2ed11de23dc29bc9e710590e5620a8395000e1ee427888b105b235ac1778285100513ce279892289e30b8c20ac5cb09e2001c36c8415164e14dc1ca45cb800e105459383950b96173c2ed88af05be370c47b863186362b9a2e5c0070db214de2c18beb125e23642f08bb11b9a0f640af81830dc61b844a4870306ca2b6a20ac007082a13c443f441581ae001c1ca85370b9e10544908593121e1e1c1af8d010b96366a29bc7870db212f43dc8e151222164c491841599f207343b14395882a176c29b83951ce514de1ca841509e3173c43e4415800e21fc1cac007082a))) (q (q (ReplayFast.packedGroup 6 0x1d2a6fbc0cb004a02fc2548a6d12da1d9c5fc8d6b1c3a01bc07882f7054a29dc2ca81fb051209ec42e82df107d367607880cb08a210fc2ca8d9d0483009415281fb04820a24037827b145d03ce0a789eb01e626e2376c857109e21543f284a90dd937964658dd19c2223fa325c4770c962a7a6d4c2e111de37dc3fa4d939b262172079c14f042227ac225843f01e634a2682c85b11fa242468287fa9a5327143a187451a0a1cea65dc2d1059a1f92079c14f13d6392c3d48211029e03cc00889eb0896114421f87430e8a1ca4628cbf906a61dac378845a966738443d64a2f9b8e242a079c0f3145e0aac18c8dfb00dd08460a78211166632ec0778c509a2b0a240fe4cbb842226ec0a74c519ba20a82599c211029e28e642c88a714720b344474a39914e0b7c41d879d8f3a1d324ddc9eb0e9915ee0d9874489db376c1504211966622b4725821110be247c48089bb086e235457e8353095213b405f842112da1d9c5fc8d6b05c21ffc65d85f889db17e4480857b1c7d08ce11984ec8af7053c2bd886e8afb0a2451287448af702c4079849b145e28e42d885fd00de15f42bd8da881e700fc0b580f288a70b8417488608423053c72584531a2a02fc01280cb123e26bc2548a6d0dd225b437f876717f235ac628806f062e0b0c10889cc98a312a43d788c111da01c4013892514ee307c6288d28804f01142838289004d07e60ca81f89a5316842d187889a2b38040a745538b8237942a98bb888a7053c1f98453019e3802625c2d11ad527e61a089f909bd1bb61a9815908ee1bb422d4b91887e0a7c14e80ef18961d0a575c92b05d228c43ff414f829e392c5754b33853e0a7407788ea95d70a7c14e80ef17e523ae15681891c11053e725814f109622b4458880d114e22a421f84510896229444e8e851145053e725814f10b2246c599891710de16a44898451119e10fc4838353089623ec17082df0ff220ec11285e103aa245405f854d1a2a2c620a7ce4b029e217c431885b100e10fc228844b0377215c427885509520fa41a981bb0835077623a8e6e837721541a081dc829f392c0dd814f11d507561568b910555053e0a78a1308961d8a0a7ca1308a2278c47b814f05c6235a0a7c43f11c234cc1e282e311de2e0446187b3029d06ee72581bb125a10fc228844b12222364482886f1a522bac2ab8317104a248c1a9824f03aa0ab405f8e79163106ee72581bb104210fc22885e11cd106ee72581bb1bee38fe17087ff08961fd26fbc2e10ffe1fec21f84510fee347470881de997732ec2294afd921a112c47c455785860aa4122c2451c7d06ee72582cd05be35ac141843f0aae06ec57e801d0042006c00f879f1b361bcc4b686710ece37dc0f38329146d155e2258837049e1d120ddc2cd1ad60b7c72581bb15fa0a0c2ab84511cee0f1469988c695fb20f41278e088aaf392c0dd82cd1ad60b7c14184510aae0cdc19a88b303ba39aa2abc3f308a639dc745814f87d212a46fd824f149228640ea807105520ab401d82f7017e03bc2ab8a6d15fa1bac374896d08d2251437f8767098a131c1fe8a37073e053c2db4e8b90623a161a9845b1cf31edc3754e779bf6233441c824f149228640ea8051055a03bc57e8469091612741cd8a89032a17846b2890b0e6a153462e41bb887e10f448f81bb11aa249413283d90a9a15d43db87349ce701c450c4e6f95fe39b619584c69cd70cdc19c88b90952106a733c24f0e95388e2d2828d0d99063e0c78e228907120c42b4c9d80463272729c2df106d063e158818f0585389e245811e9c470ac4161824503a9281e6fd8a069c1b11dc0548b2e82af055c7064e1590763816258874c9b7b131c0c3846b0e11116e254845a9b6f261c37483371c1622e26cdc01d00422c643cf4d8785d21f92600c60d18020954197412f890e04ba6bfc4691ae535d625887449ae716c429e85fc9adb02c43a24b819436218417388268f9f1f3c4034a27944e2e044244d65868227744a28657152d35860a784c69ab7341c47b8860914322844034397819e0e5a6aac3e908ee0d041ec83f09a83256463a496f89522be44b78a6c9a7b12a45fc876b0de229b448182e7106d192e370864a848713e426782429a530b844014d1f85c21fd268ec8cd1a0a1fba684c819102e1f84682c4a919a132c640c881707d2341465880109a0b37ec4f882df100933ce2a48bde99df0b340084ce1937a210a668c3e90fe532ee24d85fd14ba16c425d897d0a6932ce6b58cb18b4a0a3433d8bf8945b074c5164c2d836627325ffc59709f617ea5edc48909322fda5c3ca0b13b21efa2dcc15f000e201c42e8e8f129a16e45c34bc9920a164447c4b2391b216444664b15900616443fb4b0d8e7216443a14a3f97b624b2500c007147e218a4e1c7231af91fce0548c748f6f27745e4412f892e133c1cd40db803e036a013ca251399001e00380270fb604bc3db8bc1123e163c496887b062a2a423dbc02706f90e5e1cb82ac86632a44486416982e205a40374029925216444854027825e001c2ed802717ea13cc615843f019e10ac014835f05560cc4515804101f11cae497858f1241009e003812f0bb617942f785f1064e009c395843f086a1f6450087dc8e571edc31886b308a2112c395859111f236b44e188cc804f04bc00385e50bde009c3f987d9124e) (ReplayFast.packedGroup 6 0x28e44568a15115a392c013478f8a9a3a4a3a8c28903f516be21083531195009e42f8491007616bc6fd80850b0a28ec42f891f121a24041f48cb31b8a297401389248b5f217c248803b010a0d7c5558dfb1476217c48f88d5121a24041e48e11083e3874492819503562974144884100de14f44ae4585819e2aac4f58722879323544808c511ad508466c9885a83f3282441e403b817a00ea0e2cb8f107500ee01d88a710b20b843fc82cd05be223c59d883a837702cc1d841918fea2bac3fd403b807602f64d38e08807700ec42580bd0bf6256c47b884b0f1a23bc3a8800e817b00ec4258191010a02f40dd859709fa28ec3f581c50b5e2aa4175882c838b16c4243878e837700ec0428191017a07e445284a90b5236cc425880d1152069c0dd88810b4a307c3b289dd09b6147c10841bb915220340d388bd0e1a136c6bd84df0a3e20b419d85570b620c643a782c916a6103205ec191010a165c2d4803b1b66212c406878b113e035c45180bd1102169414681bb09fa22741a083d90f6e267c36087010eca22941b98c3f187a12a401b8b7d098a11dc0b141bb810a16a46d988a90a9a06ec45283e9038906ee0678aab06a233d438e8767160e307a08cc35f1cf62aac45240bd8076212c4518191010a165c2d48db30f1a203405e84fd113a16143db83d90e02267c45289f109521fac23b84c4817b228c2d48db3115202f46e288a4807706440dd803b0bf639241e4886105ce209c17487e51ab604644e243c99ab60f24477449795a60d4c61743c997020b8c08c874a807706ec01d8807010a28ec464403b810a06440dd81f90bc200ec1e488571d1e12a42f0885d09ca265c65f83d914761f940ac8b7d0e0a1c7c2bb851f0b62121c24b84cf17ed0f260c881bb010a07e401d85e114760f241f7c2e10ff90f26042819103f2265c60482e114761dcc3f887ed0eae260413288830e22133c1e48bdc8077178401d885b10ae3a3c42e84a907de00442d289910a3e25d465d48bd8a9a385a1f7c5e110b6364c47087e510ba153474788570f020b942ab882705ee0c6453b87690e3e15bc28f85b1150228d201dccef117a178460488e109520b842ab87730fe21fec3fe875705ee09942a68a7712f61db43b285210a5219c44ee818515da137c0de81c1002a0fbc01d48e19bf602c452e8c810aae0c5c03748bd8bc214344cb47f38ff61ff470887ee86eb0b7c67041bb810a06440dd837517fd06ee1ba87cf010a06442cb819106ea2bbc0dd47a784ca2d3a0ddc08503220dd43d38d5b0fe606ec42d47f38fe6240c17388371aea347a3f9c8e113c60b8c46b81a7083d1e9e2cb8aab15de0d7a1bac191010a165c1ba88070f4e13f44cf8cb11a111e9e2f0881f102e20743d38dc510311e9e40e85e1103e02f4555801106a21bd43d3876886eb02140c88e4b06e91e9e37b8cf486eb17841ba896b0f4e22f4472885b11fa247448482cd07d2099425480110fe61fec6fd8a5d0aae0bdc18b888300de19ac4b6816b14da02fc1568ae101f125ae2f08a4312d6284c2f084831a3e12a41f487f315d737143fe4a4380220b34509496b8bc225ac509c85510ba371442b496b8bc20b7c59d8839107e371441b43758bc2165c06780bd155600441af83750b4a0bf407c8147059a3a3c4b58e70941320e44188e11107d04c6098841c940f30e44dc4191832238ba4ddc9c509622e024cac84917f2215a46cc9e310b51c6641e8283849e1ea20e7c74d059e282c41d4191922e22b40c881cf016602c4248885e83f3033c1568dfb1411073e141892b053e0b8c42f4191839e1c644808d6b032224342548bf90ed61c1c4c587ff015e0756166885e8323033c4e681910559073e38c8095010a07e4480892b039e284c486885f09520fa405788d8839f1ec427280cf08560ab415581d506be073c18c806f193a03e40b582e90ffd244617487f483f31c6404a84e5010a02f4486890109520fa40fc8a3111b331d43ff40bd819e10ac6fd81d5055a0aac1af81cf03120c640378c9d053a02f238cc28314262bac42f428385060a7c42f46ef819e03dc07a808313dd08464ba839483f30a0c42f414f894e3182079c54d0e310216725814f010a246c49182111222265422888d906a6112c48280f3017e03c458c86eb0dde277436286f713760d0456984df037a07e24ddc50512520d0471c4995810a24b2137c1b103e609bc13d806e8423033c079c9eb0e7102161088085029e392c48980f313751bb61f480ef0e360d0452140f3887e241c22888cf06a6112c47d87a5017e032c0788b190dde1bdc07780f30512265448a40f3944a1d32077c50515922452042c14f010a281c6fd80ef13d90216108814f1c96021407789eb0f52112c22880f30afb12a404a87450e5238441a987ad1a4e178423a874a81e710fc3a140858422114421f814f1c9603cc01280cb01e202144528e7b0a0a0a246dc40858422112c21f8e4b010a34142258451087e36a437641dd8a0a379425483e91a3a1fcc70887fc810b03cc05f8211089610fc0a78e4b03ba216c47e890907d2278c254841d12da1d9c5fc8d6b0bc2247404287a883bb03cc07880cb004a08442258451029e36740ee88cb1c2223fc282857c83bb12a405f845114da1ba44b686ff0ece37dc36881dd0e52384470041dd89520772700c7ad0bc2)) (q (ReplayFast.packedGroup 6 0x26ee17487e51376341a536c87710f221cc708886a87232c9c59c8d010856050c25c8391090e29fa522c38b04ed290e477895b13e223da51dc2e7106128e617482e5108528d640082e70fc528be4528b391139285e29583d916b9284e42b8b39109d282e3f78b390fed138652a84e0941312b46b04967865e132c11b826c815702ac1a389ed12ce10120b0c161065e01fc26549ed815633f24f1c2e50ffd275e39d82e50ef9026e04d8cb89387297c3ff499f878a0f0c2e249998a9a2fa24c8c52b04be275c5d2498189523602398c2e90fcd1566169801082130b0c08482c887af0ecc2a1438d971215641c6873107ae18ca4bfc92b040f0ba410387fe83f30b9c5224027804e07e24b8c54d12fd172e2e588ae92d7212c4afc78d135124ee4d4800d0e5d239623b81591a8e161c6a048e1992216dc2e048d18b8a170c2d18c909193307419748bd81362eca0e5c83d14161ea209ecb93107d009e01381ca821304f408447a58a9a099425484ad065e214c35283d907be25446754027804e0b843d2884690cb03bc1618e5105391e963c282e504fa20a23cec2650a9a3014197475196e61f8a390c1b50e75192e518864a8e3b20fc376c4b10f591a0627e89d08cc3178442e464b904e16be25889c483df178441f41cb8396009c0f787e68b3f178443c41ef804e07bc16f82cd10522b740084073899601cc08945858d9622a21fcc3f90cb509b603f805d12e21a04136457d8952262a276c2e110bd125e17b80ef05ca0c8a20fc5350bf9106e3308d6a840f0b9c42082d3040d0f261698d7511150e8603c84ca8647257c414428984ca26645be427d9416003a13bcd7310810906568880483f3009c43341ef9462211a0eec5990a5a32420e5c02710f506460838e26826703dc4184119836a273207bc4b10e5103be17e8864818f1b041b74027817a009c43188b1010b0b7c170803b9006211416689331131009e042803b004e03b406389d319f2165c1af8505155604642fd85a9036e28c407b891311f6233c483883b1ba603bc295859e81ef14140fc80f70952064409988fd11a2355403541338266232c7088dc8826712a423b898b1b8a1c0c6fc88d281ef242447c88cd121615341ec852b01a503b609980f6818f22b4013803b010a031c011813314f603b2099c045037503b6042803b018e01141af8aab004e245c022803f004603b448f83c9139a072450b40ed8e8627ac07684ec818f009c01d808501ee392c06340f7816603dc15080251275031e0638085007616141b08133122e243448f89011b8a2492099c5070759031e48b808500760d7c5558dfb004e031c48684a9026623f4468891d07d20d041ec83f108ee28c43fd41338266232c6e288d28267384449240c7923e243425488d5026602540e580bf0196125c14480c683970ab44f581bd19921d12099cd7701ee0a2405f8497018f06f40f98195083e15ea013c03b010a009c67c81331152226c3c5884b03ba228c0e5802b008a0d7c44e8aab018e22920eeccf9132e1e1c28281188397274c67c8beb114a228c4548119113a107c0ca81ab03ba20b2099c0850076009c67c8dfb039622ec3d1885912262fac4838241005600fc02288cf018e23ec4cb850503de03bc48a871d0ece1bd450b888e818f0d4c06b83e90682107c1b7819d035a1afc36086e9128a2c6420d8401026602340634241810a00ec0138cf903962fac4838859122609044cb87870a0a233c48a80ef1b8e1c743b386f50f3a223a120c8fb0482274c467424199f22fac48389130b2e1bb404a87a501521fe20eec50504f9072e013803b039609040ee802b007e011413b4241932e1e1c45e8505042107760e5803b004e37ec0428beb13a6215442b885b109e084420f850513da06540658d14839700ec0138085064601140e5899703de0ab407683b083970214013803b064601141af8aab007e09046fd83a1017e032c694806f0da238740e582f70022165c32581dd12de23f21d0c9eb1a510c8e120803b004e37ec19189970f0e22f4282857d017e032c2d783a107de38443908dc70e5206f413745af921228bc3a181c904dd15f64f587430e522ccc3d443238076009c0428beb06c20c8c28483ac864700ec013808504822fac6fd8323019616bc2cb857d0c971fdc47c88cd1216056432545af8ea2072469443238076009c042824117d603dc1568095037a2bd42cb83230afb12a40ee88fd19a21fea191c7f7121223e4466890b153a15344bf86dc848300ec0428241005600fc0228277008a13da13bc085007616140138dfb064602fc065806f1c3a004417e81cb0b5e242447c88cd12160d041ec86f5177e0dca0e5ce1d00220bf42d281cb0bc2141413b81f50afa25bc69e81b10e8915f647c88cd0e86243c0d88d190a6620e2191c9eb064627bc07a43238e8615f43d44241810a00ec0138241132e141451d85fa8483021401d802713a6021401d80271bf616144f680cb017e2324037816b01f6090447087a903921b441718751064602ec48e48e18afa0724137875105be07e2464c1cb1c3a004417e8751119216be2548bf912de1dac47e86f10b5d23264848a2f04de1d0a3a8c5050ea116be53685ae8483032c484874303921b4413782410a0a28ba3d2c7a51aee03ec0b582cd00de387444748bd819e27ac4e140278076) (ReplayFast.packedGroup 6 0x2ca200ec2cd00220bdc17f8301003a020e5e284b1166e0b140838726803b0b340088945014e16a441988290c660b0c52e81ff003a069c40280bb1c3a0aac10a80d50a222ce45ef8cd5106100764a28c17127e2c1c14d846908e62f7c2c485b11922147c31a400996d2088c0af80a705c200243b987ed0bc21ff400e876d0eca1da44a3861b0dee0cbc1328269176606543f3832f04ca1f841258ad30ff606f459f401d82be17843fe87ed0fe21dcc00e86a70e020cbc0a782690c8d00762f087e70ffa057c053801d04d20f7c19786a90d5a191438380e9176e132401a87e10952282a00ec0a7128a305c49f87fd0fda1fc43b9815f16e6065c3f0824b0ff615345e88a770b8a161c2d08a0b095a313c4d083d904b2214a004cb6904460b34008826d0bc2002400e876510f227742f08295030606540418e9c830727740538055966a2c1a00ec15f014e015400e86a70c86232202ac26d0bc20b7c00e887902be029c32180e900562a8c05f86a7065e094438082cd0022178447488bf0f560a5402a81951d3a069c04187151bf60aac0fe86e5143214245778b0f12ba234c23482bf18f6119c0c1405582be1c040a780a70c862a8c353832f0bc223a445f87ab034a0154373868d053616241488a6b0b8212b431f896680ab057c16680110bc2207c053864301d22a8c38086a711d222fc3d58aef00aa11a414d85b10d1231ec4a481070106088416441a582be0cbc25984690b62147c4a580a705363614575401d859a004413685e1014e0a544ee801d032a3a74041887882ff0d1420240838bc237ec50c805104f608bc28f8c7b0916041c56d812111a6020c28481fc803b24fc583829b08d229ac2d884a3175d00265b4822302be0b34008826d178a029c01380090f0600743b687650ed61da44a3861b128a1c1c19780e90672099403b8bb3052e057c05380e918a6305c551878302fe11a423985b10a722a2454d401d8446057c0048b69059a00441368bc5003a09a41ef832f0d561ab438f87070b6a132a00ec78310d2267c0af86c505be029c49f894516e60a5c0cb80a7182e267c0af801d0d521aac35686450e0e2a8c074817f08d211cc2d8851f0a720a2c54d84ad034905fe00980a7171e18f40c0817f04b2154411f401d832e029c60b899f02be1a5c00e846908e616c44708539095a258454d41a5820e17fa00ec15f0d2e267c0538aef07fe10143858587002e186c2e085c301d215242568cd512c900265b4822302be0b34008826d178a12c40538027003a0694004876d0eca1dac4a3861b128a1c1c34b832f154603a419c8c5304a209945d98195052e18f423484730b6214e45a880a7182e30ec544c1070bfe128c4be463d82be314c5048af4834b01c45fe4009933e057c05381a5066e002462486dd0dce1b8437489470c361c0c22d8697065e2a8c60e84ad0c7906964cf815f034a1b163538701029e191e5d3836d88e60f5426541a5927e25140d2401d8042006c00e86410c8e191437486c50d52366c19782650eee2ce43c883d906820db20d2c0a7059a004413684b116e6065414b8197034a37ec50c805104f62a245a8c4d509fe07340fa41a5814e305c4cf8bc502be069423484730b62147c29c828b187612b44b0c1070c3e17fa0d2c3ff080a161c2e085c30aa215241a28bb8832f029c60b899f02be09940d281971a6e1aa435586ad0c8a1c7c3838aa3171e11a423985b10a3e0a2c2b780c116a109b616f81ef05be2e941368828851732444708bbf11a109b640285630ef620bc0af82cd0022029c52e8dfb1c3a01bc038826d128a2ecc0ca828b107a15345a9876d0ed2251c30d86f712c22b4a5a9c8330ef620bc0af8b5308d211cc2d8851f17ad0a2e27f81cd05152f5e2a6882b0b8a2efe12c84bf00612e9e34b832f11c212b460e4b5387fe2cbc2c3883917a217045a9883c84db20cc3bd882f0d4e1c043b28697065e053c60e84ad11c209b45d34bb382be029c49f894505362dcc3b6876b0c361c1c551805501d12e9616f877b105e029c1328d370d4a1a9c3548987127e25143228bb7034e2dca5c7ca0918860ffa5b9cc17053627942c48a6b08e617045aec4ad19212d4e2a28d8896a3183c67946fb8b6e2684648863484471bec5b44139820e06440918051044605e409c82c6964f1c2c26546fb804e0b3437d8010960f24fc72c46fb85c21eec16f86fa95eb004c0538e65080a132c621836900f2065c4b24aef814e305c0af8e651412161c57048c994e203a230fc6410c8a261c3548703119117fe0d680a702be03a42ff86a5130e119c30f45ff82be029c0748aa3035a0674197869715de1dac3838b7d12ca00f406085fe95df06b42338c1d0c3e1bfa575ca6b095a18fa570c9670b812b4e0748d4d065d1bee56987be8aab2aac24086fb0c1616842e185c1095a1554317463f8c7e28dc2e080c9046e2d4231fc4730b4216dc5ef82370c7e311c2e2461f830600f430f86cd0b421c2202ac58b051e0a440c18a8f068e180c30f8639007a0154623807495a716a45eb4aab8b46129c2e1433986720cd445b8a8f0f9112ce053815f1412131c60084a90c762aac3738e6313ca03243458a8d09652aae346861b1b0a0324259401d803a1e6c259876e9553168c2538e6d0b852a766e7829c950329fc42249339266211253fca610e71))))) (q (q (q (q (ReplayFast.packedGroup 6 0x146416181ff14fa0ac405f8bbd17b21bec39a41e390ba0764747815f10a21dfc69b894d0d4a1aa442786e9130e19ac0c8885b197e09ac0f181bd09f2151442984bf0b8909ae1a8835b08b6215a11cc0270012216402a815f03b205642f0822f10ba3a3c11182f705fa211c00882c501060b0c53788270a560e4c42d8b991b1e133c61c8a2d042908be42e8e8f109e2b146068ab4844721740ec8e8f02be2144426877f1a6e253435286a70d5a213c4c389450e0e053c26584c7079e0f541ef84a90f4a096442b885b197e161c21d835b164a0ff20acc00910bd01b614e87d51c8617840c481b50fb22e543df8c71170e14ac3e58393045d015601380550fb2178401387da80ab009c00487c10faa319c02a84770f76088c4d38e4280ab002403680270faa1f043b787c90f9a088c04a80550f7a08e43dd815911ca129c25684a90fa62ce43e58ab50dfe1c2c3808987128e25141978697080a09a411fc33d11c108e64ed8e4280ab088c04a800900da009c3ea876f0f921f343e0826504721f4c02a87cb053a09940138bd50fae0e4c2958bcf0f7d01564df852900a908e61f488830dc20ffa117cbd50fad088e0048027053e1f0202acd650d4e1c0439a876502c228245548c9118b9005e2c3834504b1002600485cb00aa005c00481a7101a219c17b8b20817702ec40642018a8218220c1c23909d101560c185a9001201520c1c0091146009c453820100da11dc3f584690f8e029c0c1880d04da2204146829b0d1225245f841838012228c1008017004e1f1c0538c0707ea060c44085a5051a1d0414d4183804e1f1c4538c07068e11ac239846905ee029c3c5889b113e0acc2d881830a3e1cd43b2822f0d1225246bd8222845f0a6c2c487750d42152436742018012005c01388a711461f1c45680a7160e1c04100880d045e1fac0aa84cb098e0f642548a2e845f1f1c45680a7045e2204146829b0d161b945978a97145d08be13688ac8403228c3e388a7014e2c1c3218bb70eca1cd438086690f16226c44f8d23180e22741a3834518ae080437386e30d1a252414d8c190eea136c2b286ce840322b4053878b1136227c60b89e5165e1a2c34488a5129210ec6148aaf029a18aa00bc5a90012005c02acdb3001222b2016c405099603a403c8c5906d20f8c01e86230db5005e0368009114e009c01688a30f8e0a5c00b81a7101a080444085a500aa1d944a2880d0b4a06740d680550eca2774235878b1136227c6418a790cb50806453801708ee09b43f54017914e009c3e381a7101a08fc44085a505aa005c36e898700ab08bc43340178b4a029c3c5889b113e305c2028e63165e015400b88a50eca1dac3b4871f033a2a5c64183450c1e181444e86d30cfe10ec2a48635182a2abc100815d04d508fe01387c7114e069c40680a70f16226c44f823f0dba1b9c37089870c361c0c13687eb02aa11bc07484cb1262004c1ef83d904f7096401e85a10c021872136c5a9017508fe01387c7114e029c2028e63165e005c45280550ed61c1c11f87eb02aa132c55783d9175908fe15985a90f16226c086819d03561a7202ac405047e0d0444e402d8012228c45685a9005a36cc01387c7114e22b405380550d061a2c34489870dca1c1c4a48b3504d902ee05d89b884db305c3c5889b113e0ffc2c385c30b8212b42a88549047e2e2444e84cb02ba335202ac80d004e1f1c45388ad014e0a6c2c48867045e01543b2422f946e17045e888a50a8a3624454402d801222b42d48db30012009c3e388a3115a029c433802d04ba08bc14d86830d161a244c386e50c2e25245da889d166a08fa12cc5c116ba170a11fc3ff165e161c45285c317a210ec2518584845f0024451825d004e1f1c45388ad014e08bc02ac9dd00a908be2c486690eca2ed45358a3717a222742518baa805b009c3e388a7014e1e2c44d802d11021694146829b0d061a2c4c38a8d0dca30fc2e08bb7182e32440bfc47302fd00b6053889f056600b414d86830d161a244c38a8d0dca25245db8c1704460ffc20285870b82170c2a88549095a0d1464a42238b52226c44f847708e60bcc0bcce810d3500b641680a70f1a05e450c87eb02aa11dc0168b070c8605420bcc82d0f1a01c4016815513e21faa016c2b30b521e2c44d802d08ee0bcc0bc8698805b0a441478589014e2c1c6a386430e021d9425384ad01d2132c2e0802d07aa152a110c2e90ff1002600488e283bf00b40744179814e162c3ba802d068e03a436f8a8e801300240bc8d1e83231e943ce41798012077c2304123820e0644091805102f1077e0ef80091ae907f635687070d4a261c0c38555098d07be2d184df09b614a459e41df8012394a0d2c539041e08a2004cb6900120b7c41d82e1059a00440cbce050ff1007623b81de8013002417b8b69059a004417082df003a077c06ac08303dd007600482df05c20bdc5b48223059a0044053801d0c862a8c05f80d505561f9a06ac2f701060aac414401d80120b7c17082f716d200743f182cd0022298439d401d80120bdc5b482cd00220074041877a803b2da411182cd0022002417b8027128a0ce400e83df010603520c1c945182e24fc583829b08d211cc2c487750b620b0c367851f03fe152431a40d5814e20a416180d508d216c428c8a7d055103560af84cb0e16186c28e8aa314fa) (ReplayFast.packedGroup 6 0x3a2089c26907be19241974015866a00541328c91067a00f203bc13b00ed031e4ed8723170a1d0c21d842680ef01dc00880bd02be044c0af80c7065d044e2d28d47095a1ab43838959020502762d28d47094e0db464c825880ef057c04e895902f2084c089807f00ee24e2119ccdd01d1084e3bd81b70bc21ddc13287aa82f312b45048d470e0205464a28ade8227027408980c70277276c0db877c822702746fd8985053e25640af813b0dfe1c2c38089870c3625144cf80e9080a2b7c19a80151a8e17042538113046e259411f893c82770a7c4ac815f18a6053c0818113101e178440f836d05e5044e15985a904aa18bc34d8c6905e9040e265814f0d4a1a9c3548987128a191404740c7901209942cf409d82be0cbc35286a70d521ab44c389450c8a1c1c50484cb013a01e44ac80e8813b132c0a78959011f317c4cf80e9080a2b7c62c8335011d01ce4fa8820809f0b142d88107083d00b6027802d05fa0bdc6b582c3058a0b943ff81070bfa14ec72082131399013e09d805502be1ebc01682ff06020bf417b801711da35ac4208b37058a35cc07e8463112a12843ff839d014217f42b181b710422afc02781510c861914329870300e5013e31986290db618941f18b270c36195404e804f022500b606387ff05ca00b2047c36904b205e2016c0c70ffe11dc02a80a111da057c0168925011e1db43b2876b128e186c4a28707065e1a5c07484051412058455a8265085d023e01689251082031c3ff847700aa02843d788c102be005c04786a70d521ab44a286450e0e2b7c074814f1412132c1b685c100f23242047c15f065e099419c402d818e1ffc23b805501421ebc476815f0ac6023c3b687650ed6251c30d89450e0e0cbc07484051412132c0b0801518b20da41f1802d0daa0954314408f8ac6031c3ff847700aa02843d788c111da057c04786a70d521ab44a286450e0e1014074814f1412132c03c8c590591023e06387ff08ee0154050815f002e0cbc047870b0e02186c4a289dd01d210145388adf1a8e0d1425385c10ac61ebc46085530a2632b2047c7ff05a2057c197847701421ebc476814f131615f450484cb02c2128c486838307a20e9462c88d50dba1b9c4a8861b0caa038c08980bf011e040c529864f0ca2247c35d862f06aa08dc119438382be11dc26581611412053c42085630f5e23044768179157e0ce60db882085930da40bc40c78bfa005c4fa882100aa057c06386ff0e161c044c38947128a2774197825b04aa098c4208d7f00aa057c3d7800905920d1432b84048593210429e88c1133e04342d481591a8e2ee42d88511112905662d285a10b460bd434f86d2818f01540af8017018e1a9435386a9128e261c4ee864502b20b24234847306722edc1fd84e0867323042b18339094616c46b98535108202241a7c2cf1ad50ce662984c90b860f8c2d08dbd0dad0b2602a8017018e251c35289870d5219140ac88c102be053c62987af0ac6282426582c904c60afc0bc42c980aa031c354815f0996282400b89470d4a261c322866b02b223040a78c530f5e158c15f8c7702f10afe1cf83a31ba905e61f186d70daa1c2431485a1194105660af802706c600e46c8845701ce02fc0ac84c707ee0fec4a14159894612a4214890c818f01540af8009065e096c063813b88d209da063c15f065e098c12a825b029e314c3d78563021a16a450484c70996183431786290c5612a435d869b0daa0bd42d280c707c60d541c18385073e0e8c09d838d0b8237543b3413b89ba1c3438a89510dca101456c8d38818f057c3d7832f04c60954306863b095200e4063876d0c36263a063c8c10b4a0f4401c87af04c60954254855316c20d046b280c6802f0564004813b100e216402a80270bc2217400b82f705fa211c00882ab058a363c2088a1307b205e44e587e482f3104450980831322209a00bc00910b2015409d880702b2178442e815f109a1dfc0bc87e5014211dc14b86ff0e161c044c38947128a0cbc20282690f42305c00b429788ee057c2be8ab5142505e6004885900aa04ec40381590bc221740af8851109a1dfc14b847308d605e437f870b0e02261c4a389dd065e1a5c13482c911c105e6004885900aa04ec40381590bc20a5c235847308d2043442e815f10a221343bf82bf109e05e400881e30eda251c59c885712de0314179417990b22174428884d0efe16a415985b10a3e2b0c0af832f045e097c3b282f513ba05e215fc00910b2015409d880702b2178414b846b08e611a442e815f10a221343bf83d916fa128c25683411322209c15f80110b4a0bcc35286a9130e1b0c1d7825885e70cbc34b822f04d226843b289dd18310afe2d88089178a31ca14bc10d10ba057c428877f0b520a5c37f870b0e02261c4a389dd065e09a415f836303c60acc11c82c9895a0d3a15fcd65109d0a5e0af826d898e2ad4135c4a9142508e60af832f0d2e097c6a9422f865e09a45d341e3909e00444ca85a505fa10ec7388af70b8504ee0ac805503b2002442c815f004e078c3f280a108ee1784747885d045e088c17b82fd108e00441628a6f1d2e215c21d86cb058a216c0c783930276147c71842238012088c42c41e382b201540ec800910b22144426877f0bc23a3c42e823908d211cc23581e305ee0bf418082ff108e004404185b10a3e)) (q (ReplayFast.packedGroup 6 0x401387c101fe2184106821b0bc221740a887e502be2144426877f05662f1404e846908d611cc2d8851f0a722fdc08381010d4a1a9c35486ab130e2514322871f08ce03a42008013068229cc13d410182be0cbc34b82f502b209a434d82590cea182c3b285490c6a0604101409d82be05e408181130471002e03c85b3064e0fcc00488270002009c3e080ff10c2083410d85e110ba05440af8851109a1dfc04a8099014a048c00885a5013a11ac23983f7001632bc35387010eca08ba04ec15f0226040435286a70d5a261c4a28707013904062d2815f1a8e129c256811301321a5c315864d1a7204041498181057a1a4c34887070eca08ca091c0790b660c9c1f980090002009c3e080ff10c2083410d85e110ba05443f28bc5024611a42d8853902722fda091c0ff0b660c9c1f9800900f2218400080270f82083410d88070bc221740a887e5178a057c0ca811302461ab4383826c82470acc3f287c102be21443bf8861064e0cbc11c8251024e06945fb848b02450546403815f10a221343bf80a108ee0a5c0bc870102a2005210dc0790b660c9c1f9800901fe218401387c1000208340ec815f10a221343bf85e110ba3a3c69b86a50d521aac11189870c8a1c7c234846b08e6077c2d8851f033230545398bdf0516183c060c09901820152106c20d108e0bdc6f98806841b068c17b82fd1092046e4138a611389040e0af8102818f057c10d832e802b057c08980c70d2e18a430e832f1a8e129c08d86ff0e161c044c3861b128a170407480150809046e0af8113018e1a5c55a836d045e1db430d83c701d1011e08d848b008e2a54106822c83c326ac5be40b987e602e207fc3270b660fcc0048079011f16a44dd407f85ce0ba41204079970600062d9832707e6005c0008079104600246fe83a080f316cc19383f3002e00041c18009074201e4612801080f316cc19383f3002e00241d08001004e1f7400c815f00f211dc4008c23053e02543a582251086096c02a80bf055a21f203cc5b3064e0fcc00480170742000401387dd0032057c03c870b128e0cbc12d8c1280f316cc19383f30012005c1c183a10002009c3ee815f098e12a4487808f11ae0a7c6b280950c862a4a00cc2f71b6a21f2002c2e705d2336c09d8160800316cc19383f307c616cc19383f30706000418084750012005c1d0815f000a354426584a9003201fc03c83db03c203fc1738839011e20c20f0c29f012a2ac200cc2e705ee006407f880510521b443be40ff836e30ca00ccd510952057c17b85b3064e006441c882905560aa405f81bd011e20c401c832903c1023e21d8af080330a740da86fd06520bcc14e81b502be314c18082ff00320afa002c4750b321bfc3858701130e186c4a289551882326473185ad053e025460b8b2f1546101406483a90a461842001c2fd13e235aa000c5b3064e0fcc1f182e908ea16642d9832707e6002400b83a102be0b9c6a382d3078612b46b5829f053a025420f813b02c20b2400080c70e1634dc30d825504ca0f9c07f400188ea057c26582e70b320a7c20f80951a8e129c25683c30592023c69b825504ca0afc0008003000a1dec0da8a4c883f20bc0da86fc87f712c437e41df814a077a047c6a90c8a1a9c4a286a5130e057c164808e87c7005c1f1838286470ba43dd82e719b60a7c19187be87c7009c3ee82e90f761f7417382d30f7e0ebe00883a589621d221d0cd5b073f21841cec2e7104e0e3617483858b5e1f921c1c0170bf10da60db8840867b26f440043238962390a07fc4750b3218ac32682bf0dfe1c044a289551cc616b407f85310a4631144d042bf8c661b6c23a8599029e132c15f89a107c6148c1a08dd70b590afe29882bf16010bce23a85990a4e16b46f3875d0b7a1c1c6a8423394122b8203bc011003b01dc1614017803a005c109c29d031a1d3202aca8b065d00c600e8916805b04ec61a401d805a015400b801d0062064617b82fd00220b0c03b8e568207084c0634031853e00c42cf82f3012a057c3b0825b065e1aa432280e3017e040a018c29f012a057c12f832f0d52191407180bf0322044c1ef82c908d216c428f80310a9a08cc4ed87a916161d1a119c103101106460af80950d52191407180bf0d5a1c1c1b6814f18be1a944c3899f018e11a42d8851f0322276c37e8dd917ae36ec156419188d216c428f80bf133e057c081886910120644145894d10ee03144358b5710e5040e475829c818f1ab4383815f02f2040a00ec02d002e007417b82fd00220b0c1918077853a37ec49a401d805a015400b8009004e01dc119801d018e0a7c04a82c90ec20bce4ed8dca8593057c5db82630c8a38d2063c5a502be09a419786a50d52261c3228af90dea170c251895901d2038c5db8035017e031c408881d085a206200ec0110bc2007423485b10a3e057c13483df046f0cbc5dd86aa8467009c0048055002e00b403b846b08e608cc11b82c9017a167a164c5a505921a9435386a9130e2514322899f187e170461e854919290b260af832f04ca04ec61b42378022178411b801d8e3a007211bc01108ee057c11b8477048320a456e87e6846f04ec11b8265065e1aa4322866b01c602fc11fcaa7055908de3f08b3b100908ce4ac801682c309043f0407782be01dc4ac821314e208cc0b042138d521ab432287070742) (ReplayFast.packedGroup 6 0xc9c6ad428b876a0d32141c27b044a006c13685a90ffe28c442f8a5f142109ee00d82e105ca21045b8885e84db006c3ed426b841e042208dc49705c2046a134c56f0aea0e8c1f0411b85fa046c42482e51969046e17b801d05ca046a12cc9350539093e0ad8269065d08e669d8bd0846f1ffc518885e84672d14510422f86ea2002116c139112108962d9801b064e17da10dc01b040d080e39087e28247054c0508054803700042f181230406006c74889268037080c1938d5b0406006c000821b01ae044c4308225124201d443e4225803600043c7884309ca029c25e822311ae273c1e5859715ca399c4004223889a274a10dc01b00020c9c08987dd10c2113c67c89210f1e210c73388ee841b276c3d64203803637f40f1c2e70275006e00085e30035071e46f83e907820f141e18be0838b0e145c041398e321fea00dc01b024717b400040db94621cc200dc1390036208c49380db038a048c16f884304ca1ed447888c30f6600041f983270d5e235c166801111de080c576802b038e078c43e4203834e029c13286670cd219ac4c3893f13ba361414d8589051e170465386050aa238d40a58c8c83c70f9450c4123838a006c09141dd99123212091c2fd00221ed409141c786fe0cec60341c58036000409c882301b621840b0887c83030d045278d0a82c3249c1328c2711ae00e41a08bfb0e2e331200cc01910c1036e00d83270fba036c070c295143623bc4de8d5a81b7006c4308a31018320041728c12803704e400d835880bb1bb43fe401b82c21664132818105c6078c09c84e501c20b9c169801100ba149c2cc82e904ca2e5c2a485511052006c29685ad08e20304197814b02b632ac1fd878303b9030635389dd034a1e0c13286ab0e3e15dc35389dd18da138c354866b0b322e5c2a8801b0b5a11c42968549000212f406086d30e12199436b8c8707c1006e1328001097a1d7c3ac875b128e19c437087110e3e0cbc63685770296056c00d80db03cd069619a84d880bb04e40f180e10a4e0b4c00882e70b320ba413284e5000212f4099884d0efe2e043f28b970a92154402e852d0b5a11c40d281c5035203020d2c84d0c021b543bf878104ca39cc4d083e1029608da02ec2650ebe1d644a38711065e31b40a5815b00ba2d2c0d240c18b3209945cb85510a9200e41a081c5179a06641e983dd038e16b423886cf134218140a580c0838f1d4c3af8759130e251c3618aff065e0dbc257814b16c104ce14e8c27032a071409987ee838b365468540e183c60ba409c82fd00220b9c120852705fa004419582e706020bfc17b859905d209942728001097a080c42687810efe2e043f280e10a5a16b42388e73038903863af8759034a186c38881bd18da0ac40e380bf0cbe198c69c805d006603820d2c75f0eb21d6c33886e10e221c7c64581e718da15dc01981a50c5611fc1a28d390c060fb4201420385560a7c1548c27017e02540de81d101bf25a4394401b8036037c62c81a483c7078c17182e705a60ba4008864b0ea21f920f1c2e705a60ba43df83af0f75071617f83010c5619cc17e82650f12324460a87330e6a14544ee89c082c30ba417382d302c200420d2c03300722b020c0cc4112ee316a09cc13910fa060409c8e87034a0ba43fe82e7107e156412787ac834b069417487fb05ce20f41418cda834b09942938b83072504e609c819b9046060600287ce82730c9c09c892111b205e614e87a9036a0b9c41e41398272056649381519d222e4c173883e827309943d3813910c209946818011064e1e3c4bd88430a3e23bc53a874a8273005c609412785ee0cac154861901cd048e16f884305c227c4400411397020b8c1c640f781ee1fba081c1890e750406002882281ff0c8c3ee40c784be34fa052c5970bda143204ec33709cd01e61f4838e80eb073467c8439172900f627f8cf90ee225ca018c18b0585005e0d1852b0725005661688208027046442040018002004c40d85b3064e0fcc0048de110b1004e19385b300020fcc009801505ce24640d18030802b0c9c2d9800107e600240e28858802700042d9832707e6002442c8b83000216cc19383f3002e24642ac83270b6600041f9801712320b9c2d9832707e6000400b89191c2a0882005c1890e9900062d9832707e6002403c885f064e16cc01383f3001201e43e0815f10a221343bf80ff10c20004106821b100e178442e800b018e1a9435486ad130e1914383814f06da09b42348a55002a03a4009803d006a09ac03a403d84b20a2c2d084ad0c022df430e803c802b0c9c2d9802707e6002403c87c1014a02640af80ff00022184106821b100e178442e800b018e1ab4383826d0d561c7c12f8851109a1dfc04e83df0ae6152400a409d864e16cc01383f3001201e43e080a50132057c07f800110c2083410d88070bc2217400580c70d4a1ab4383826d06da053c4c38851109a1dfc12c85a1002b2f7c0cd860e801701e42d9832707e6002401380ff10c21f0410d8001041a178442e815f10a221343bf800b013a00442d2801508d611cc08086a50d52261c32281e319260962080c5a5100e057c428884d0efe0cbc34b826904b21db43b587690c361c1c38f80e301d2004c08084ad018a2df45094101934232444b285210a7d00560af81790029027600580790b660c9c1f98009104e))) (q (q (ReplayFast.packedGroup 6 0x160c03a80f7104621f446b803906822e74421825b17f6250a126c82915e61f9a07bc269049a0ba407b8cda849b0d04126858312b21002134ca3b05ce20ec23a8937049b0a743718195156508fe00d8903044b0b9c41b82e907921fd20acc5ed02b207742c78029087201ae2cb8cf911fa005c03541dd803621540f1890282b301d42f68158839f0b9c6ee415982b2073c00b885d103e068c09e41cf832a21544818817034620dc16982e911161fd415184b11c8905660ac80171196240c40b85270cba136a014c5b31792005c01440b98f621e3c047ca7b123d01d603a80b910be21bc04780750172217c2d482df05c2270c420408f8172285403ac2250172073c03a808f064e001c2d9802703ba0b842f188010162266a112c0b9039e01d4171808e84430254277408f8b660c9c1108027011e178c43042218b66163c500885b143e211a089c1131a0d01d60e78075000e006c19385b3004e0b8c2f18902843720dc6ba87f480eb02e403a885483bb10fc2278a01004d073e05c81ce83ab2a9455c41cf97c61f020e5c26514aa0e4a07fc3a50f8902e605c898d052a01d405ec0bd10e102e605e87c28043008400f84ea80eb16cc0e5858f00ea1f6c1918a3e80eb072c2c8858f002e16cc03a80b90bc2073a03ac1cb0b1e005c2d980ff0f822174500807510b503fe0e585910b1e005c2d980b9039e1ee427d8597172203fa0e7c7d9121613d448e41cb8036086c495801b03030004079c01701b7179c492401380260a7205cc7c310f630ac11d887900eb10fc67b406d921e033c3ee4017802e036c43740178302005c03680d70b66217c00d858f0b22280442d8847017201d40e68a1309fe362442c83d90a8a057c429825104be271c0fa40b9802e217c00d858f10b616cc500877f10a221340c0806d0ac63a3c40380b910b2057c2dc8d37197e213c35386a90d5603cc35640b9802e217c2f180b88303036c17e8d6a81b7005c2d980db000e163c500885f108e216c46e806d01b6001c00b80b910be178c42c858f10b616cc50085630b722f5442740db81b6005c00d885f02c309ec3ff40db81b6005c170885f0036163c423824b10b5036e00b80b909da006c003880701b604ce2f1885881bf0b0c28e819309a901de4ed8b16805b29f41534017805a005c72e402d805a005c039402d802e02e42b185b30036163c2c885e300ee00b414e819501be2f5409984ff039a33e421189728267206c4c8881081bf380c40e4077849a206200ec2f705fa01da00bc01700da09942d9801d0002163c615823b10d21e0c436887b10ea057c06f894d1a6e21ac35386a90d561ab427e80f388760d6c4a289dd0c8a19ac38f870703be0db40a78c150e12197c07984d919da137a079c33b06f60ddc01583cf18aa077206fc01705ee219206dc06d0b06099405087a118ea1b9c2dd8e9e803b005c05c85e310f5005e00b801d0909005e0b080df000200740368265017216a406b83f3123e005c6b586f50eda0b444a387ff065e12540a38e46802f007448f87b101be00040c0841101b60c6418b806f00e223b446087af097a099400b866d0a9a01b4132815302660cbc35286ab01e61c7c1aa86b104d1060600e891f01be09944868181002e19b20c0c06d04ca054c050832f00aa1e74352841701e5037e06f8161803a0df2099c0a10682333c0c08643033206a44a289dd18361002080cd8f187227cc15840df85fa35ac17b80db803a099448f801710822984716401d80da02e42d9801b0b1e00746b582fd01be036c5ea8101059e2e12080c0b90bc616cc036801b0b1e00746b582fd129a073a06dc5b300da02e400d858f003a35ac17e80db01bf09942f189131a6e1a9c4ee8b5f0395007613281d9053a0a7c0ca809501be036c2f18bd5003a0bdc1328181119e057c69b80550d5202fc335823e81bf155c2f182f71226057c02a80bf17e502e605c82930172158c1128007073d02e605c887d19b602e403f887c8173158c112858f1c5e158c2d9832701be02e401e810081bf037c6818d6a81bf02e40368563044a16cc06d8bd501be0a740ca818111ae1ca417384b11061037e2d9806d0ac6089405c80df02c2036c5ea88010fde0b9c4a682210a4e04ca0b0c563064e0ba40b085fa81bf02e42d9806d0ac6089406d8bd504ca0bdc15582a9017e06f40e8829f012a037a06dc0d716922c3205cc563044a163c2d981790e5501b62d981d5000e163c03680b910be211c42d84f5140102e605c806d03aa16cc05e8c2b047621ec21f85e319f22f5443a880910d6276472640b980da07542c780070b6602e442f830110f502e603681d50b1e001c2d980b910c2211c42d8a01019e10fc6c586ef052e361a05cc06d0172036c43e40b980da07542c785b3050501b60ea85b30f862fd43ed80b903aa1f0c00387c10fb601b40ea800701fe1f02191c91f072e21ea05cc24b0f7901b6193829d053e065405c85e300d902e605c829e86030a0c51f8397123d0a0e5188283162a13d43fd42839c960ba4395403d807a17ea13dc659142109b64ed873a83ab0a0c13d826d003635ac3ff8a3103a90a0e2b1828285eb0fa417a42ff84ba005a17ac583191d0bce4cf88e0857f03145f342bd8b1e25c2079c58f01e509be21a8390807b17b401e400d801a09ba03cc59300f10a5e05789c48527) (ReplayFast.packedGroup 6 0xb60028083014a00b42f185b304dd00b60888083005a001403a82110bc201ac125886b10f216cc12584d1140205643a6815f07b212a45be861f0dfe1c2c38086e9130e36dc4a389dd0b8e267c5f285c5108e093c1978587005e052a0acc24b10e501ae0ac80d700d5044604180a5036e276c56389d6814b00140888083000a17840db89db053e029441b8e4505ca1fd2052c017003607142c7824b1239026600b80a50035020e00285e10106001404c85e30b660c9c0f18807000e002421a82e104d21f820f1c0991275078600b8760813300142f080988323215400381fc814b001c330409980ea020c0168005042209540c8843504d20264052827b10b902965bc8265065e1ab438381e1014a2df41a881e283c30d2442c4191832208fc0f0425584aa10d4131ce25135109560c8823f122a23fc0af801b0682160c14f8943012a186c549423f8072005c132879b116e23ec69b815f07b22e7c3558abb0512214c19f84d70e3e12b42538a73192108462f1800483c30ef442e41919196005c469415994da21d2041c02d000a01d40418d6b02b20644166884e832306440ac856303c107f62d9800910a9078616686608323056404185e302b62284166819082b70b3442e415982b2056c1688ac70fdd056e2f085e302b6206440f881b09522fe40af81e082b7178c0ac8ac7007216945bc815b065e1a9435489870c8a19ac66b8be482b7099416887fc82b3056c2f1815883cf1acc00d88fa82b3178401481330036205c47c815911f5056e2d98b230036232a099c029003623fa041c5e10105026611f884e8107026404185e30b6628041f985a90266204442788c711661e4446688d3119e09940d384a902be34dc1708abb006607f2099c5b30266217413d82df10f2126c52e883f0b6212ec5d741338b6628040998813101e201c40c881b0952057c1ec861f16fa171c01786ff0e161c043748987128e277451b85c5065e093c2c3814b8ace136c20e819d0c0d04ce2d98a0104ca00e4099849b0b62147c0c881e70296056c0af89070f4622ec0d38aed0cce19a4335898713ba1cdc6b78c190ade0cfc2a884af11a1079e01c8265065e1884354419190ae21640acc4a902be0a22099c03904ca2de41978abb0d521ab4322870701d20a6442b8e1910b1020e2f180d701062024435887310ea057c25482890b3d02662d983270266280400d80988267035c2d9808301ab08ec00d887081070a746fd89a5172900b6002807505fa35ac2d98083032200b408885e304dd00b617b80d7005a37d4435402d8b66020c0c88a0100360bdc06b815902660ca4195826305c2178c0f3849b005a03542d8887310ea0f6428f84a916fe13220f3c5e10fee1f9c3fc824b0fe504ce42385e10e1e084409941598b660644500801b064e02660f388548107020c0c88099109e001c00d88cb086a1784134823e8133020c0c88111086a178c2f0826916f20ca404c82e104aa1f843ab87fd106a00e45848d10813310d42d98847100e216442e87e501320f6468d8351021e056438142699c4a126c556800f0b6209a4203427b8bc20fba134c4d307ad04462d983270222001c0f3c5e30011044642a80170cc1020e17b80d70b660ca419581911402006c041884f119621ac170802d0fdd020e06b85b31402006c13183270222178c00481e7010603520f3c2e1090609543f084a90bc220d43fe411181ae211c4038855005a00e42f082c50fca21746c782b1037a079c3378a8d0e0e03a40888ab50265098e16f82e5108e215401687e4810700b443a880910e612a441a402d810600b212ac5e30ff108fe17087ee805b126c16285b10586363c28c802c800b00144bf422f8516103a101c0170bda249a035cdfb00d5078e2518d0083bb001c00441c5802e21e20d4c8551402006a093c1bd1b4500160028127059a0b841178d6a824f0b8c002407f900a27c43f0403d877e0f0409c400580ea035c01e807f000a21840938d4517420d7a0acc0390c8a1b0c6c88e3d06dd049e21a85b3064e0564060cd2f018103de6fe882280ff001443e800510c201d406b829d18422e52035cad5001d00161698d6b00d60ba400281c480d70b4c6b5806b00fd02961328b6d156e34da035c2d31ad60ba401e85b300d602945c080f70fc9040e50184b881ef10d42588b2c814b10d417482e7064e056414e8d2f040501ae1698d6b00ea0ba401e80d701ee02940358103109a214442780390952057c2c88599024e3a246a38d4f0eda1d942d580bf128e19c44ee82ad065e31b40de825504c607940d48606824f0bdc19482ab017e049a09cc4c91a1a0dc2081c2e9053a2b1c0818b94814b0ba405281c505d20b9c09c8b49158e1cea052c44303b213940524159886a02645ff835e81ef215c56387f6813310d4709406b90b22b1c3fc403d864e00f4003801b0ec500f603a8159013200f442a8861109e216400b801b068211d40af885d0b06163c1fe850510b6211c37381cd06f100f604c815900ea035c2d9832701ee163c035845503c623f443881dd0079078e2c7801703c6248443e892703bb36242ad857881ef077404cc15900ea08fc2c180f710aa1dfc426885110c2213c403885900720d0423a815f126e221c37386e30dc20f4430d89490e0636440ef8bc709b2053c04c8d4281ef03dc0e7890281ef)) (q (ReplayFast.packedGroup 6 0x2a5408a8a58805b00b46b5408f811e31aa016c2f7064a00b204cc3df06ca29ca00cc02f0031023e1618e4f0a36091c0c98215178a0e6a044c7af118211a444a8ca5098d020e1618193139901fe25a808880f32b9c421407582560eda034ca991a4a01e202ec5a9022500a646f8028805f336c17b802f05ee0b0c17381930ef900be530802d962e1d1a014c8b90f3e268200dc1890e71005e620859911e100165c0833d0525000e1d584d88003000c43d800900020fcc2d480030b660c9c00b838b003609dc00180a50006005c3ff801b001216a400083f3071600142d98327069e02d452e85b10bfa14d46a5897d086612ea00dc003002e1ffc00d885f0052210432c886e80530024001801b10be179c05c89248037001400180010882006c00bc0170006002400087b10b660c9c17288411ae603cc06840178006002406d8003002e13b200ec0b71a95005e001801704ca097c1b48820802f000c08d80090002123403a81530f620cbc355871f0b62147c2b7854d011d00060018901002e249400485e7090a000200dcd2f0ffd0026001892b040e000e001800916720012004c009000a111c4e98002801316cc06a80030496001400187870b6613cc00d801d005a178c5148008803b16cc279801b000a000c3c3807501ae2b54111800901060a7a001c01d0052001400185e1088e06bc017893b100e001403a80d700fe21ba017c0750182001400180290bc2007422380d7005e0174034807f1ad616940ad82651a6e1a944c382cd1ce101fe712807f093623cc2d8800f0a2e12c42a1407f80fe13540c980b71a96042203fc3990a3a042202ec01d005200142238262809f06343d4402f85ee0bf406f8d6a8053001400e844717a6000c00e8029005e20241f985a9108e21dc0d382e1037e072c2cf402f805200bc45088070ef20b7c170807e805f000c2f0802900ba026400280c500ea099469b86a5130e267c35687070d561c7c374815f005e13941b18c1501c212a47058a371b6e061c027835681c303140028003003a026403a82651a6e1a9c4ee8029088e215c24181a709362f72062c02f0182124a04cc075005e035c17b82fd1ad60404162402f8182000c00e85e1005200bc04c8779100e207440f878f100a0b843f089f1114102661f980690132017642e815b05be35ac41f82e100b902662d98a01000a0d8c03a82651a6e1a9435386a90d561ba44c389dd0cd61c7c4cf809914ee28dc7358ea30b42322c0f74099933e22e4484885717a2069c6458c1503dd01a648a8e83122621644bd851f05c225d43fc402f80ea035c17b82fd1ad60b146c7818e8053001400e844700ea035c0148809099a00ba027c5a319e100be00185e1000a00742238003149601d406b8005003a111c01480c116f221d4017887310f221dc254879c805f0bdc06f80ee80530a742cb8b9500d2370200ec0c100060c9c00e809903210076002801d000600bc2d485e117aa00a46e488fd171a0bfc41b4029802e006c2c7891c803b01d400180c10b66013c00480d502be00bc06b829d003a0a7c04a8b95059206242f080290266006c13288f90f3622dc7228d3700aa12a43fa86a50d5a03144c3870712622342060c5e300070c9c00187b50182290c43040c1800a038421d85b3064e2bc4001800501c210ec10180c1120503ce269800e8007000c00280e1087616cc1938af080070014070843b01e617b47128bd505c60ba45c0885d1d1e216c3f280031a5903ce00280e1087617b416982e705d205446b580f31a5e1f841328241169e2f540bc40f38bda054400b81ce81c30c9c079811101c22182088c11301e700142d9832701e6111c578807501ae0014088887d02730b4c17382e90499044614e8c27172a01a45f740f3805a03cc2d9823b00360892079c07501ae0a745ca81890e8a16cc586801a810739144884069972a01a41248988801316cc1938a01001216cc0d4404f8b66079a017c1e1102d00b62d989030c62006a002c00501060fcc016804f10be00bc2d485b3064e052c0798841027235ca079c02d009e0292041c02d009e217c00380050b660c9c48080f30011013e041816107e600b446a8075104200e40ac891702be00142d485b3064e013c4208111071635ca088c3270b6601d4002802d02b2058448b815f1042235401c83f3009e21046258d73090e034424d826a809f16a41938111059e0b9417b8d6b0ffe0e2c0274161805a056446a8075120200042c188210072245c0af83411286186c3388a93012a0a8c0ca811903d2096c4204159805a00142f38925002e2404017814b88621234203888918fd04e6170838a814b0b7c42f402f805a00bc42f886f005a00bc42f82e102c100be0178083805a27d2035cc2d12c500be016806b000a16cc51f802f07e616a419380831ad60b441678a44810700b4410806b122e001403a815f121a23542d98a3f005e12a40418925007216a4052811110820eec29e80d1099e12a446a882100721ec448f850f06a634cc43d81390a8a0f3c2bf8b37063209ca088c25b03462aea052c02d00ea1ec406b82f7058a21ec6c7818f1872003a041c07502be00b441088d51a3620d45be809510be1c2c1518671150d01ae00285b3005a28fc017848d11aa208448685e70b62249428f82651c5e2b242a68df0805f00b400281811201) (ReplayFast.packedGroup 6 0x3462f280d082b30c24161404f809e2482097c3090251013e027812f10b5054e21b840a82a3167423685ac829709740d0413988ee2b32077c6e101dd013e027829c8267248c00088a8825f0bb417782d9045904ae2f285e301a1031606f84bd000e085c062895b01a3173c01340c58a5609743e38007042e1e2c44d8b670e1a1c5c38889870d1a19c439b8d8505aa03140d088ad01a2162414786030cbe04ac5d8895a825714ac17f8c0f0d4103462958b67115a1c5c0cf87c70d1a085c4ad829b012a034405385cf114622c4001840a824706cc4b1411b89320d2c6c6411981be22b2089c0071c45040e08185ef11fe044c35b898d10ba0c9c43c8db305b2224c08ac3090aad044e2f28927089613dc08a4103864e044c22585db00ca36bc2f78db31b62367c08c8dad1ac62ce4552842b084a03340814119864e112c6d08e890ed61bc408d811911a5046e22589d28233163c1b1835301b602fc671811587621ff405982ef10b9044e2f788fe81ff03fc5a08b7a81ff218416e87e481b303dc4164003897a16cc071844701fe0d742ca889d01be229470888a90ac617ec3e380030ce21a3408980d90a3e04bc2d8411381be384445485b30ac606540d3880d10ce073412181f481b3037c70888a909520f6400380d919ce151427c8867037a0734631880c81b3001c2c485870536136c38687150dd21c1c20e80d916f904463388bca8203178c2e780e281ff10d421c80e281ef14e410040f38a6e1faa077c70312f1038e0ee88b081bf037c4558db30bc2328c4af884b13ce23ba06fcda11b66367c41680df05e21fac5238ac7101a20b42cc88a301c311d429985ad0eb21c445b340df915617844ad884a80cf2b3c2d6405f84ce095c4d040258b36148c2d64023817a139419385d914620a740ca80df0316003c39d874d004a008c02f806708ee05dc07c843f08a21d0c3c983e913f1037e14e8a3102120e644a740db8952108206ac7bf01fe1eea068c0a7013e228c24d87ea818b09746df40c392a2261c6d18cdf17a103062df85c5046a16da001c4a90b221c2c379889d13022df40a6815d0006030420e40038eda1c5c3c5889b0b0e11742df8c91074e000a060c4a90e1622745be8e11115205740a6898107b216443b686c90f16226c05f80dd10ce281c17b88d1074e0dca006c1c9001902e600088410bca20b205bc449081502666fd800f016a0262052ce8d12c502660c682a281070c6c184892f000222ba035c17302d2009a02ac12b0829011e03585cf008e208c66d8047104601545688a62808f011c19388f7008e0c9c4778055118a011a03fc4350105011e02a807f008d024e6b184a3154a340203fc07f19b5020e0ea8d6280ff01540db838c80d70154035885f10de1964248406b8672015602a85cf00d5015602a8a39146901ae02a89e31081015602a85cf00322084480884105be01ac42f40559702006403f8055100901fe17380f680ef14cc58d4055853a2b1c2bd402d835a35c200cc02d00020064042886280330004016805511320b4c4978019125a38cc2f086d91b9a20940af807680ab01541f98cfa80ab00040168019125a015471985e3104a246c0af85e1125201de132832f0d4e27740494055805a000449782e71265011e0db8860805b00b42e780a5005a006441080470ffe0b446b585d1124a099403b8122808f011c1668d6b014a029c410802d0032174c2e88917124a057c132805500ef02fc50e887a808f0294410802d00320fcc42f85d30ba2245c492815f04ca0cbc35386a90d561ab44ee86450e3e1c1c0ef836d00fe21ec0418d6b059e210404c80470ba201dc49240838636020a03fc02d0b52029442f83f301ae01fc6b582cf016e210203fc10d0cda00b403f85d3122e057c05288210ba2249400c8265065e1ab438386a713ba03041cd80b908d2131c251887b0582146c5aa40c1893a02e652a8b66814b00b42e78b6913ed00b60168005022600b60528d03005a35aa052c87d05a635ac0168138800b114c0024093904a24a45af808f953a2112044caa50855011e08c8047054501de5e281d90f5e23042d480d70b62147c29c856f18da0e6c22c8a0d012a196407180a501862432023c047139900b66fd831b04b20b0a00dc31b0551006600c800105ee006c43182df059a211453f88988037006400082f7005a0a7400d82a8805b0064000887e803300642e7802c80332da400c402f8b4e1b32016c02f00320bdc1938896803302e400c85cf005a01da041c2c51c9e0414047402d8032174c17b85cf005a0cac194891711da23043d785d1124a020c6b582b905760adc16782b505f20bec420887b036e208404486ff0e161c0430d8671128a27745b780330c5618cc04988950b62147c50680950189024e0db88210f5e2304476851117be0fa41ff83fd1a7206641a28c29094a117a044c1b710422f143d788c111da0db404485b10a3e14e41cd8459141a02544e6817d012602646ae8bb681270fa44d080c50c82190c28a8ca90a96030404940c583be2a8c060c0bf0c0e0ac46368199037a18b4386408988d202241ef84ca81070bdc00c85cf010500b601680b98032173c42f402d803200b42e780778ffe0b94009402d803200b415982cf005e0bdc72685cf07e6035c486884100ee02de50680a5939a06d402385b1061a)))) (q (q (q (ReplayFast.packedGroup 6 0xf62f28100806730f461f83d906d60dcc01b8b60803b00742f285ef108604f42938c7c803b02bc00b801d198500a6338861b0066039407480bf00f62b5c156401d815e005c00c8b76802f1efc00c882c801323b400e88db018a23c41e28029118e00f402b800908ea038c64d88130dfe1c144c3871f002e23d42ed85d7113e317447440578012160c01488c7018a23c400e88db07860efc23a8172807b097c42880c511e2007446d800908ea326c3808945007a160c65e403d803a236c06288f1021203dc3e64029803a236c06288f1005200f408489d10f9900f6014801d11b616044e885970f9a10ec00c81c7032d00a600e88db018a23c400484750a0606bc47480d90a4e16044c98c96803b0f0c1e0802900120acc463803d11be23b406280570f9a07dc21088f101a20efc1b8803901ba204c6298215003a1bfa02bc2b311da097c42880b308960ec201ec8ed086a0acc463825f10a200241e083bf007a02cc0a9840d08d20cec1968c9a807b23b421a8029018a23c43e6803d1026038c2cb403d80520acc46380390566231c47680c511e20f041df80d106e100a615988c711da097c4288389070e0e0402d805900ae26343e68099057200a421a81e3102600e415988c7001223b412f8851131a1f341c483870702016c02c805707862b1c655815500790ae6476825f10a22634208886d040e1c9204cc8ed04be214406288f107120e1c1c0805b00b2015c2c7886d11ea02642ed8cab05d2227a159c8ed088e09c415988ed1c92036447442b391da111c12f8851018a23c41c483870702016c02c8057057200a4159889f05d21fc404c886c8573164c13842b391da176c47a858f03a9002606288ed050e09ec44f800911e9036606288f1078a0f041df80d8818b23b42e788f50002031200ec593003904ce293813281c7038c0db40db8b22036a013c507004d01ae244897c80c7018c03540ff856603fa001c5e900050ade25e85fa856b12f42fa42b1897a127a0bac4bd02e90a8e25e84b8853312f425b400b891e002a14bc5f300150a4e222800a8517113c00542898ba6002a143c5f100150a0e2ef800a84fb110c005427b8bb2002a0e5c5eb0015000e2e885e700050346068800b07860f1435f86c3130e1c0c70381cb18a509de226800a84bf097c13b88e90bae23d400085ef113d09de00382e3113e149c13b85db11e909de1e183c5077e1664673425f91e208e62e785e50bc6000a10ac5a9042a042446d4215836e0f0c1e08d6311be07dc21080bf042a21b20fbc0d100161ba44b686ff0ece314c00b81cb82be065e47a85db113d0426068800b0b52006423a889f1936176c37f88f5130e005a07bc59707860f041df844b087e113c46d88df001611d41f4861481c70f141e083bf0a0a23a406cc5271a69034647685d90be223d4000889e818b179444f40bb8bc60342042c5e30015009e1438afa803b25441e083c509cd000e00180010109000e00188ad01be158c2fd40038b5222b406f800b00060b541758d6b0fd6031405d4003801622c445680df01c6226c3c58007004e20b400e849b13ce35ac06c845912ea000c28f8407001e0cec2d281cb0a9a08e426c82b7060a0c0c38687110e6e07da06cc0e301b225d200ec82d01c622b44588007004e0a540058395021203dc001801c8213038c2d884870e9e042203ac0751b49021e2d488ee8017021c005825f05b2223c177819684eb358c5ca426f807e1722005c25f1076002c17388a6801720ec12f800b05b6223a005c26f10b20a740058e1f10e909ce0b881d284e306bc2cb426f84be0bb441d404b8196012a135cb5b0427359c334408b83b2011a043c21310b102060e486d104860c441128a2502d20204043808a84d305a407c41278402049c154425f84be245a131c1130e1a35ea12fc6d900022daa12dc8150e35096655a8d0d16d9022621a80891ac50836106885c849f093c3d64255894612a4680890a849f0b6444982ef05da1ff4258883e831722ac2f289248207249408187d88303062c0c04177831605da035c18b00d509360c589f08497062c13e4211831608420b4c18b02d1091e0c589e0848b062c5414243831609d2120c18b14cd074e0c581d2847f062c52d423b831609c2116c18b0f3108960c58a2a8447062c190422183160c2a037c18b00dd063e51e8866825b12b409684c6813f027c68b400f8316003a033c4750682149c0c7858700cd04562728114809f1a0402742159616013a108ca7b009d081e5a4804e840713945e042018e1e013a0fec4e509e507d650f804e83df1a1c027406580ca013a0f4c4e50489079e74a804e83c733e402741e194a6013a0efc579009d07766c4804e83af092c02741d597aa013a0e9c525009d07460e9804e839f074402741cd8aba013a0e5c4d1009d07160e6804e837f139428641b789fe013a0dac501009d06be27e804e835313940eb41a189f2013a0cfc4cf009d0666272836083271394285419189ca0d7a0c7c34108ea34820c6c0a319f9062e6fd8784830f08841b94181808a033c0ad89e902d105e6293858c82ef1e64524816882e70d041f8416187be099c2bb41338e2a136a027c04f123e17942e7813281a3001c06841578c1a05844d0414987b235e44c084a908f613240ab8149192203042ba4161805a30620adc43d163d) (ReplayFast.packedGroup 6 0x33c14f801d0046035c52880f18102210c078829d158e1df43f1818905d20b74473882c81e32104047883f0102210c4138de912b60bbc6b585db0fc60a1470f8845100a03c406dc5990a4e38a406d40f1811e20fc4208081104e256c2ed884510860bbc3f18de91ad60a144028e1f0b562c0c30980db837a0c2438d86691b4606140e882510489031e2cc85691a1d02e639f80b38ce22bb202ac055162502062d480b88047210404080b91082008c41685db108a16643df80b3106e11d4047883f01b6201429380670b5a20c43a987590eb611444a887110e3e09c42a68da31b4e076c2b740238f7e02e42d4808f064e0adc41f80b3106e210403382d3106235ac5c08023009d02ce3df8841017216a405988450bb603f441640b3811e20fc05c80b31082036c000882d018e263441340c7850e166440280f1018e1c3457440c7800e16cc4c380c7105103c64cb81af0a4e20c41ec8829089616640fa8839095227243aa40b99082210c05c8dc2811f023c42040b381621f8c05982ef104d031e422854d018e336441c40db9082036c2828509107e20c407888450bb609ec6e185cf105a019c41b80fd931a2e02078c00101e1036e42080db0b9e02e442240db81b603c641680151051036e4218841019e000442285d7132e20fc41b806713aa20c2067c841010309ec1438080818f033c21b8d7d032210a45488a8500c609240a28c9c811f175c2f78081908a0004416407788223844103401b904238ac00d404785b20ccc1848d6a8037011c00d8e2f00e601dc480885f00b20aa43ed808105ee0c541848d6b0006249449685a510be0a3400387af1182072c5f6876d0eca1da4346894513ba196c37b89ed053605fc0e3819d15b607da040c85f061235ac16c892a80ef01cc410804700ee38bc04782a91256217c001885f061235ac1468315125a169411282f712562494040876d0d2a031c42082d70ffe014406d89cd01fa06c411340db893605bc6f640c786121c4a047c07310be22d4023408185ee0c545f6892c80ef208402382471c560502023c8ad0036011c3ed4043838a06d41008313044a091c02140478002011c496401b80ee20844208015115a0d3c00a88ad000224b4715801a80ef20844e68015115a0004496826f039229042e440698002032c1558b1d06322264167808e808b35b43fa403f8a56136c4ef80c680630004431400d9b3237cc15289c5006200fc6cc800110c6032c006801b144d00c60008863044637ca013c313055d00560f98069002a009c018884f00ee011446589970bca07b446b8e1f168501de0f981f103d603c42cb4045802a0114067843f13d209a2022c015004e01a446683e90062213c0f981d90e5206240d886d10102387c41885ef062a13c4442826311a500c600a802700d226dc0f94027842201140c085090f0e11440cc83ac802b01a446a803102da00540588122802b07640f9801510be01a446a8181121a24041f489cd031206c40138841124a35ec3868077062a0c2449681131ad501de36889cc806307640f9801510be1ffc3ca89cd061200c40f9406980d2033c4f481eb13d605a415d80f880d30d8c0f981950422076415380bf0196091c03480f1021e2434101801506a6217c0978901052627340d88a251082064c2ee892d01b61bac4ee80770bd224aa087c2a700d217bc10885db03fa0a2c22580bf03e6065408782c9025f0d4c58c8dff178d043e03482a70196091c14581f3032a2bf46ed834110ae137c38a86e5153e1fdc09785e5111901a615c806902e208ca034c2a70196091c1b1821103f601a408789cd03262892087c1fb00d207cc07d82a70196091c10885db058a07b470f8d6b021e02bc2f282c1036237aa087c1f3021e35ac2f280fe858b2894160406981f617742f7821103e602540ec890d002a2734496885f036212a44208069120202c45a641fb854e032c12382c5054a07ec14b836304220a1c0c942c58196091c19942a793d205a40f580f916220b1414541eb83e607ac01f8225054d0b162f785db05890b266e88904858b27ac10882c18e722ccc3a142bb887e2732121c9af12ae23520f9c9fb048607cc15cc03f04670894119402d805a04d2005c00b19d109963e082d90fb906ce03e8163098d01f603e84c6801300240b18b7c8247011422480fa821f06cc00740e78246003a064c9db001d01f603e84c4811b24bc36c808d104a38cc11c8862811b17844948bb10472218c064808e80ab00e413283d90e7e1cdc39e89470c3619c436187071a6e36440738c8b16da132402a810f082e0232064c9d9142e068c482873f131a19c468587de815b071470f408d811a032431c8637015900960128c6d09b2329c1a2825e82b711d40538e7f0b121a8c56f406382b6033c03189ee81c7120407186f880c3228c00089050b9e1d8a025c06100950ace020822515210ab623282a282932ed45d48b6c80f7181403d4009801205220abc00902ad017e004805e81830024060425f8012250210ac0090b6d0816004830682c700240b141f780120bd20e3c0091b05065e004867c82e700245ba4153801220aa084c00919d5040600489a081ef002464a40e38012180206ec0090e11036600486d281a3002431940c5801218aa04cc0090d9d01ee004860c80b7002410240599cea240202bc2250555)) (q (ReplayFast.packedGroup 6 0x1eec02787ef01161fac00088031ace09ec39a8b128117085401880250f76013c3f780df0ffa0a1c033898d0fe9009600687e1042a00c40b481a301be1ff429787ed0ee6022c3f7801d04e207543fa82770fee006401287eb02661bac38085db0dca053a045c00d0fc2085401881690346037c3fe825d04262ed2006c1410fd60004401808b0f76051422581d701da00320ebc1410fd6000440185cf11dd05160a087eb028a0004401808b0f761fd40eb89d50fdd075e06f87fd00ce173c400414582821fac000827b100505061438145047e1fbc06f87fd02821fa429387e703ae0c242ed8803024e268c618423f847e075c3f3423f81be1ff40a285270a120d8c50585db100616642a6823f19b209443b2876913ba1bdc26d8d131b4508fe2cc85271a1d08f61398202842b16a439d87e705da0b643f488ef06120852102caab094e396c102423385de21f206fc563046617bc06f423b845635aa119c23305ce05a417180308467175c00085e1125d08b620c892e84570b6416d8169006108a61738168844f1f7400c8902842f06d440f40ef81de2cba0bbc1eb001d000e10b8002802f05dc00b42239c76005a10fc21712b5086e2588016842b298400b420f8f2e005a106c23f002d082e11d801684130ee400b4203845a005a100cb05002d07f659b801683f7292400b41f394ca005a028c051002d07c610f801683db083c00b41eb8416005a0f3c279002d06e610b81b883b708ac00b405380a6005a0e6c229002d06c60d88016839309fc00b413d853a04f40da82171d19070e1438924836b06d449241c19c9e31e20dac1b511560704171820c838306d445580011b9906d610683270333093c6d9419384b6368a0c8c209002d024623b84a90121062e2d08c9e83130bb410d4187817a21520b1c16306d905ee3ed85cf0bca05ea0c1c25d1a7d05fe2958b6482f71f7c00087c682e715341ec83df07aa1ba44a889870246042415e85c50b7e070c2c385a1042a139c06e807d19fd04262a683d907be12a4256810882e3093400b41698496005a046c87d03ae05a42828509124e235c14385db1c220232048c0911c1905a60eb83270bb60a1c6d9892f1c22235c4ff8dc5120504c633d8c1e818f149c063407f80fe17bc3ec407f864e01fc3e98b3900ce1f2a03fc3e91bc61b8403f8ae312b21f0203fc3f305de1eec3e887c7052a16a403f828504ca004203fc5db0fbe166423a85ef0fb2149c2d687530eba261c38382ed002e09e466687d30bde2ce43ec87cb00ce01fc3e840c5954a358a03ec4ab026101de72d807d018901560e08b3e806300c40bf885c80630034431800110960a1c0b880770f820154018844b02d105c60068863000226c203bc00d10c600044d8805500ee05a6033885480ef211c006886302d2215c02a80d700ee27120b4c4350061057e23a85ac80ab00344318001136205a4427843b10ae111c42a815f0f8209dc00688630002212c2cc8ccb0a4e17bc42e400d80aa1f0400680550f82057c2e788610bae2174033827a82bf213c2288168801b2154225800c80ab176c425801910aa00c4223884f00aa09f2078c281002d00c6018884702d205ec00687c100aa212c2ed8863109a1dfc0bf885d0a4e1664033885502e205cc236847908d20f640f18807007203c40af814d02ba324467282f703ce003a0afc03907b22df438587030c361b0c0c38a9281e311a40b484a30952215c2608d010852101c1a880bf06762e2a02ac17b02fe217403385270b520c9c0af82b70116201c7478054801b05a41b188470b2e05ec0bf885d0a4e00c403388550306176c425800d037e3a3c58987350e7a277438382e90fca02c40c484a31ab210245ed80f10636336a0c4c3d9098a13242348147081203ec19d8e36830705a40bd817f10ba00c4033885507b2149c431859902e207d442b84a90eaa11a423e8ce90fc900c6143827b0061060650182a282ff17bc2eb80318062212a0bdc8610b9e26c4000808c82e321740b483631862364c73e873282d305a4425800110c6173c430839d02d2212c00088630b9e328c43041698bde05a2012c475128a27744aa8e6302a200920b4c84710ba165c65f85e510c2176c14388630b32149c061870d0ea613642d6833b08d2386a0a0c26d0281053e663880282831ffc0a081458bca20020a0c2d90fc9048e2538d4881cf08f40c140a59256078c411408584c205ea001c017014a02144568e2f0e2617540018925125a039c410825d1331039e142887a810b048c04280170bca227406f801d088e173c45882ff13a62032052c1230936021405281410bca330442540a58246217c07380a48283111c2f2889c810b0214091c9010b5236aa042c1230bca0214563885e827f2d8c5da4085824617940428017000625d40c5851f07b206ac26d87110e6e15dc12e812f803621ea091c123109608e44564123893602d4207836312ea0ecc1a6408583960214456410f897e15b207ec465027e0a62078c1cd0b99036e09f82ac819f04dc037408f837a13a40e24081934e003a011c4a70b46053c72d807d025a058a00bc017105100762238270802f023c41f80811086033c01180d7108203c441b801708ea176c422801d104e37a41778d6b0fc60a1470f80db1009007604088431082008c06b80f1106e005c2ed88450b32) (ReplayFast.packedGroup 6 0x59e0b3800c80a30144006416f82de00320b5c16b001905b60b6800c8303126c00640af815e0032029c053001905fe24c800c820f041c0064105820a003208bc117001905f62d982b482e716cc15141718b661582012c5cd0049053e1418024828b09ec0124141863e009209ac30f004904c618d8024825b1774012412b8baa0092094c5cf004904962ed80248237163c0b941098b1e042208ac58f026101ae10f806a80ab163c02a4049802a0122030c0611b5500262ed8008821f018445141039182037c45f40b585c2003416682df016903fe176808881cf0b7c04440db81b60092030c06105be061a06dc19106390186193890102d2018401840cf85120092066c1250019032e04f87da818f003405ac1711ad502c600682d908350296244800c8137089c457408d85520aac0e880ce811300c442f4087842e208c40b8067102101de00088ac80cb2084031c0df042d012e05a800c807b269c14e81b902d1002e2ed800a80670bb44954009804a002400580310002037c0cc400b81be04f4004c00b07e600940008009007a17944b5402b846a15ba004c00b004a00040258031000e021c00485990a4e057c3a987590eb625444c387110e3e00ac2a68d7b15d2008460f8bd114ae15bc25680e707be065a015c025010e0024293800b0b32057c3ae87070eb21c443708753130e1ba40338475009600c4003802b0066165c0d781ef034a1e4446684e318da12a445e812d0c0601da019c0070002035c1218d9b025a12a47068e5b036500ae01280870012002c02580311542149c2cc815f0eb21c440338c6f03dd002601280870016002401580331046276402788d6806700ac0278065006500ae0258031035614ac2a6819305fe2fa42af81bd1046094446b850915f500260128001115e230c3d980870016012c018800700122e8c2a680630b2e142446b83d90682034c28f85210a52022401583730e961afc360817d130e25144ee812301360d0c12f408983ce00543a581b103e606a40e6406388a210fc01d4033921e10fc0f1400980c6274443e8087004a002c02580310f66230c41188d70f6e1b041a083d906d60d443b287350e02000445780070012281401d400987b20dcc01b800101ae08f46b58033187a30fc0044063804a000445780631ad602c400088af022a21f2031c0250016021c4118001115e012c018800701be035c2d2828d011206fc43e806307d237ba031c90f0566018a044c8c30f66001c00081af11ae1edc1ec83410d821c0439a876506e600cc61e8c3f006e00262548008810f0a1c012800b009600c400085ca809700044af828702d214ac043859902be1d4c3ac875b12a2261c388871f0096013c2c7854d09b6295c60f8bd10042027407381230ade0864256856a809705a429580870b32057c3ac87110ea6012c03382430b2e02245af81ee8113030c4354087809605a4295890f087e021c46b83d913b202942a680d2810f021c0b4404b82d2012c032808793aa013c17f882280cb104401d8ba28017021c005810e8077235c708890e8017021c01d800b06c6112c27b400b81760a5400580ff1ad5002e01d8065004a000400580bb115e0a1c06f89270112243c708808d016308f443e408d87b2069c2958ddf02fd022600580bb004a000445789b510f900ee043800b004a00ec000801d0d6900ee0058025000236cc01280010016001c01d812b115d00ee03281d9010e002c01285e510fa0bfc08a8d6b019600ea043c00b004a00046d54065801600940008dab00160094000810f00ca02ec45740658bca002c411844b00160a1c046890f1672022406280cd0301007e4878b3911ad002e01280df00161144225843f0516232c47f8afd1c220842005c0250002007c03288a300160094000895f010e212a035c8f702e223ba032c287003f007c1158d6b00ca0bbc0c440658062012e0b4804794620bc4006401f8b52037c15b80d7003e040c17b80470476037c4c6803105da012c06d82ef0446003408d81c0808f037c02388788097043c06f82ed05de00340b68ce900d612641998c7903da082a023c0df042e16a415b8065018e00944cb81bf025207d4018835d04aa011c3808d6705de0b640068d6b02da080a023c4c7028e012c02382ed0419007e0328025003e04a40188599018e149c2d687590e2208ac17782ed1ad60034058821b0e5e26746b74129803a06ea087c98d0061031e234847d19d20032032c0df004a06d400f8064818b0314680401f8a9a163c2cc8527003e13643868711130e1d6439b85bf021e16b200fc1410a4e15342c7859906760cd409485ad1a621d4c3ad875d003e25444c3871f0e0e031c09684e70b7e2f44091856d0a9e0d5426186bb02690506293859918621cd44ee89551aae16b419d812988d211f420480f581620032076c15d1ad203a2001c2df000500ee16b800c80070bac001800c804b03d40768129004a00ec4314129804a218c16f80f5925a00944318bb10459032e0b680b1089603d4065820d130604a40288224826707a415440ed90fe009443182e105ae0bac458889906122a02045c171001900964d38738801f073c007400d8ffe003440085e50b9e200c00087ea801b037c3fe800d0fc208540188169004a0bfc40182e70bb61faa012c00d0fc2037c3fe8215006205a4297825d004a))) (q (q (ReplayFast.packedGroup 6 0x29c00387530ebe1d6c0ad89b30d0a261c30d871f035a06741a283eb07da01d4076825f16b2062c11a8c148043007c00a800500020624001812f02d2018c044802110e200ac01680ad0e5900b60038527000a16a42a68c310e662f0c4a8808f1c3d00ae01088cb008600844658007000a16642d4854d167223e466c87690dee023c70f8bc28043001c29380050b3201fc0af80a70ea61d7c3ac875b13661a144c3861b0e221c7c19a834507d60fb41f3807501da32440ab802b0b81007e00280010312011c001812f02d2022400f82391745007e001812f02d2022400280630002005403989030fba00840aa80911a56007a010c00302d202243ee80a7000a230c3d9854d031201741b1834107b2034c01d85290a4221f401a80211ad6020c70e820f02de0902010c007000a0a340168c3f187a008201ac03502ba011202ec00302d2022443e805d1ad6020c70e8a23041e04dc0a0405d91ae029c00288c30f66153400385a5051a01743b28769005a196c37b834507ea02ac583819d03ed017600285a519b22ce4487404581d22e6c1b9402d8eda1d94346894513ba071c26c40218246040200ac005000605a404480210b52166400a80651042203c3bb88170ac6149c23a815f010e1d4c3ac875b0eba013c4c386e10e221c7c3838a570a9a2f4460f8da70ade130c45e802c802b00840978063000a00040c4800303ce16a40b48089002a0bbc0b68bc3041e088402881210402011200ac5270312005400181e7000a1664033815f0eb21c4402e8da680c301844804021800a00040c48021008f283c4104021800a00040c48015000605a4044812f017621f2007c6b511a9000e001800500020624143807d0042061c023807d001e019c05e8020801f011c002807d0b32008401e800300020624007852b1196057c3a987590eba1ba44a889870dc21c1c43580150f96049c66382f7062223345e881df03b901f6002800103120084001803d0bca37f2010c0ff000a00040c48003050e0224007807d0042235a03ec00300e70014000811c8043011c00283d91c422e8a001c047001e000c039825d00fa0224010898d11aa1f6c01c826a80fb0bb4001407380e603fc001c0050002062449581cb008e14ac00788d507b2000c12e8cb68007008449583f300e6000c0444077946e26ac4c040218422003c46a8901008e0014295854d15b61c3438b871112a219c439b8cf5025e09742b8836716b5003e007802100f9003e0028001031201dc023809b010a0bfc16d8d6b1caa003c70f409b81fe01da042c07700e603fa03bc02100ee01f60028001050e062203bc00500020624010806b839624aa010c08100410136103874a80430d8c10880890356001c00280470a5638842a684db13320f7c1ea870d04a61ba44a8898719ea008404e812302a601341aa84a919b203042c3807c809b1ae435e80dd01a216842568c1e808f013402380050002070c0c4404d808e0a5c06f80770009011e023813d009a0bc406f804700d605d4480406b80d60014026859901c101ae02380df00e501360028001023217a400c4027837a009a023c08905da011c00280011b65011e002800102320064005c5e9124900160058169000900ce08b82c6800b022401982ef0066002c0028125016100ce0028125025624aa00cc92b01be249a005c21100d600cc0058005019e006402381a3024a23043ed892b1d36249466982f104ba1c5c38886790ce21d6439b82db02a2060c04285771ad6151c1ea8135058603640ff8627043a052c0264047824a01ca005c0050066002c0358047125501ae0958004806700140448125025600ca034c5e510f500660968005800a03240c480e7003200140ec8129025d01760ca805c8033042c00c405d83b204bc6cb886a807f05fc052839a8033001409d88af109623dc42582ef01e50016002818902ca0b940c48019021e02d40ba8088800b06240b282e5000a053c14a8129046e1f6a002c177115e00141728177115e02d40b48860800b05dc00288af01ae026c05a817510c10096223899c800b062401281770fba2634002402580d200943de880d10460b9c169880b05d2036a012c197031201a408780cf00ba026c0c981691256068c06f813d13b2235c027803f0a8a00940fc405d85ce0174169806b021a0352035c06b13de03ac14f406b85d205aa012c083026604c401282cb152203f2034c1890336065c0c4810f019e01ac04481690452026c495806901be04f44ec88d708a20b9405780fb0541065e0a78867045221f20a7c06b0111033e0a780ce828b05a404440cf819e05dc0a2892a82ef0594173818882cb0624085c169032501ae5a380b500d5036e0b5816501b5041e083839a801b033400680a50215036e06d806e82430144066800d020e0ac40bb8208820b0414090415982ee05620b1c32705ee0894038816305e5014e0bf8053019905060b7806e827f0f6409f40fb81f606e464e814118c901e6028822100f1064e05a8088823b179408e4121824207c41634189915a01ae4af884b023a01aa0c3c2f102eb012c14f402582620092072c28d0072069c14d86830d162a3436380e516da104c0894173886a357c203809506762b2a0a1c42b028605ca08ec95f0472212a086c10d02e9003608e800c82430484006411f823e00320b2c1650019) (ReplayFast.packedGroup 6 0x4c00180150002003c4818169125600c400c80070046009c41181a7000a147c014800d11ae00442d2828d01861a0c386829b09be0254012401380060054000800f120605a44958031001200640038023004e208c0d38005005a1ecc00e88d700720f640148013027e094412b801700221694146802f086a05cc1e680210a220d4412c8b6d028e053435f86c90d820ccc34789870d1a277417b8d8518da2aac02d402f805a0014487807713020bdc3858111055100a6016800f00320f6400480151256000c000890302d200c40038023004e208c01c81a7000a1ecc28f85290a42003400885a5051a00a4487843502e600841a881490ace39844d64029805a0f640038005095226044d6870b0ace02ca006c083001a07f41e64027800a00b40008903007a1e1c013801111ae00ec2a685a507b2383c0624023800600540078169125600c400c87b3005a001401180291046069c017803389b61c3438887370236295a017c003002a0004007890302d224ac0188019004600a441181a708d2002401680d7003a235c01c83d9027e094400b8011051a05cc02640178106005a014c007000a00b40008903007a1e1c00888d70b4a0f64013854d0076024c67340278f0e037c013402388d2000c00a8001001e05a4495803100120014016801901ae147c1d5852101c6168c253845d0046208c0068011051a045414681a7000e001401687b30002240c00e88d700720f640b9890f01ca0afc04b80a300522ed40f2825704ce159c62680c1195e1d92014c0050226199a006c0830019008e0028001120600f4008828d022a06dc0e28274802f0ccc0b7808c801b01e400680430e9607ac0ed401590fa003e0078081011100360b3816f041a088403781910066076a004c00902f6008c00f4009802a000400480170fa1002600a8003005a00140b682030052002407a800c8053000c00a816d0406000400181691786022200ac7c3002a00040118870802b1f0c0048327005a005400240178fba000c00b804b04ca035200bc003053e1f0416c87c5061207f400b816702de07ec0374027838a06dc0248a330342067c0b8400d82fa03c41998225062601440064023830205b407a80cd045e03d40c080b6803f16a40008060802f00fc0298107023d00560c7856302f9003e16c800e802700b41338161006e02e2007c003018d000600a80050002004c6d9802d07e6005400f8003002605a401881a7000a00040c4800f08ee02a400b8b070c86027c05f82d71ad6009c5118022804f001400081890bca004a00bc013000a00040c485e5004e000c00981690062003c00a80050002062400b87dc801f00b41f98015003e0014001801302d200c40d38007000206242f287b31186003c0538c07068a00a4146829b0d061a2c3448987151a1b944a4802e805300b400783f3002a007c001801302d200c46038347068a029c00280010312009c2f288c30f66069c6b58e1f144606f405f8029006a16842908c19008a1c5c2c589fc806b02643ba829b16621a2c02f8a8d180500a6013802d07e6005400f8003002605a4018800f014e001400081890bca1ecc0d380070b4611ac60b8b070dce190c3b2802900ea0812007c035000a000c1f980010312004c01385e5002a1f740b682031ad61694016801f02d200c40d38041001e2f1c061870c8083001400081890026009c2f280150fba05b4228804701f2010402b4047802a00b40028dc500d900d6001800507e600040c48013004e179400a87dd02da080c6b588c30f6600b40b48031000e007c0e9804f0392003c19987b705ee1c043b28aab187a30fc0b1402f987a30fc5db8c1718320402013c013000a00040c485e50047005443e4013802a24ac00280010312002c0018145005a008c0098d2b11aa0fcc00a801f02aa028423b800501de243406b87af034e2c1c38d86430e02032c09c84c7017e128c08481e0802700140008189002a24ac0058023005a0fcc00a801f0006001400081890026035c044805914d219b46b5828d05361a2c5468bb7000e1a0c4c38c110dca301c013834507ea11a42358e4702ce05bc0378231005e03da013c02d07e6005400f802301ae00140018007034e01646038b07068a190c3b28bb70cda35ac1468c11187a0a6c34586890dca252460b8c1901ed008e00181690112008c3ed80050002062443d8017802e1e52011c7db000a0fcc000818902da00b400a801f000605a4534808912561ebc460887b002e17a46b58925051a008c2358473004e24fc4ee8e5e804f001c01680050cd21d9461e8c3f004e0ccc17b822500e20bca013c00304a208340138184804700b41f98015003e1f6c0028001031221ec00181690112005c6b5828d0b4a001c5348023127e277401a4023802a24ac3ed8003000a00040c480171ad605a40448007005a1d9461f85e9124a30f438087af1182008c0d9816309520cc200ac05d002a000c0b48031034e037c0168475008e093a02ec6771816022200ac3f3002a00b2023c0050b3205e2022c00509b61c4439b870d000e261c366828f0522097c2a486a080870414106403587f20a6a016c0050056000c0a2802d05b235ac01a803d8006022a01ac2ef005b0a1c035402b80020622010cb2b0286109200ac005002a007c2cc802100ca00f44078777102e1ef4293808902be)) (q (ReplayFast.packedGroup 2 0x240068011003e002c0c08169001e022414680070bca1ebc00d8a690026295426d897b0e1a1c5c12b826712a2261c3468055187e06346c2807a802700342f28e2e802301a4006400b8bca002a007c3271ad60474336400d805a000c0028015001e1ecc495801902d200c40038023004e208c0d380130066) (q (ReplayFast.packedGroup 1 0x224119807310f50006002802b000a001c19b88c1020617944618527000233d44a981a48003000445b8335066e00b400e8abd1165001e001802d000a) (ReplayFast.packedGroup 0 0xe000c002802b02b2000c0b480890f2a0002003c0010102)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295883 : (runProg 6 (evenMask 217) (s2295883,get4 s2295883 0) p2295883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h28 h30 h44 h50 h52 h58 h64 h66 h73 h92 h113 h128 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u60 := (R (R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2295883 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3978,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1038,(R (R Z2141 u44 44) u58 58),Z3318⟩,⟨⟨(R u71 Z361 71),Z4050,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1223,Z2354,Z3550⟩,⟨⟨(R Z621 u5 5),(R Z4137 u60 60),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1563,Z2683,Z3759⟩,⟨(R u1 Z817 1),(R u37 Z1873 37),(R u57 Z2919 57),Z3904⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3996 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1109,(R Z2195 u44 44),Z3353⟩,⟨⟨Z453,Z4069,Z453,Z453⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2377,Z3610⟩,⟨⟨(R Z702 u94 94),Z4160,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1598,(R u50 Z2754 50),Z3791⟩,⟨Z876,(R u37 Z1907 37),(R u57 Z3116 57),Z3924⟩⟩,⟨⟨⟨Z185,(R Z4014 u60 60),Z185,Z185⟩,(R u71 Z1163 71),Z2260,Z3432⟩,⟨⟨Z494,(R Z4097 u60 60),Z494,Z494⟩,(R (R Z1494 u89 89) u94 94),Z2439,Z3653⟩,⟨(R u71 Z748 71),(R u50 Z1726 50),Z2799,Z3833⟩,⟨Z921,(R u37 (R u7 Z1971 7) 37),(R Z3233 u64 64),Z3942⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4032,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1198,(R u101 Z2304 101),Z3501⟩,⟨⟨(R Z567 u28 28),Z4117,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u30 Z1512 30),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3710⟩,⟨Z778,(R Z1817 u97 97),Z2856,Z3880⟩,⟨(R Z991 u28 28),Z2033,(R u128 Z3301 128),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3982 u27 27),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1051,(R Z2165 u105 105),Z3323⟩,⟨⟨(R u71 Z368 71),Z4055,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1227,Z2362,Z3568⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4142,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1580,Z2693,Z3763⟩,⟨(R u65 Z840 65),(R u37 Z1880 37),(R u57 Z2925 57),Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4000 u27 27),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1124 u94 94),(R (R Z2219 u105 105) u123 123),Z3382⟩,⟨⟨Z459,Z4074,Z459,Z459⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2388,Z3616⟩,⟨⟨(R u7 Z710 7),Z4164,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u30 Z1608 30),(R u50 Z2765 50),Z3818⟩,⟨(R u50 Z880 50),(R u37 Z1911 37),Z3158,Z3930⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4018,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u71 Z1172 71),Z2264,Z3437⟩,⟨⟨(R Z519 u27 27),Z4104,(R Z519 u27 27),(R Z519 u27 27)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R Z2460 u44 44) u64 64),Z3660⟩,⟨Z762,Z1734,Z2808,Z3841⟩,⟨Z945,(R u101 (R u71 Z1997 71) 101),(R u128 Z3246 128),Z3946⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4036 u27 27),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1202,Z2329,Z3509⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4124,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u30 Z1516 30),(R (R Z2616 u49 49) u52 52),Z3716⟩,⟨Z790,Z1831,Z2869,Z3884⟩,⟨(R (R Z996 u28 28) u52 52),(R u57 Z2067 57),(R u128 Z3305 128),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3987,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1060,Z2170,Z3328⟩,⟨⟨(R u1 Z401 1),Z4060,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u57 Z1245 57),Z2369,Z3591⟩,⟨⟨(R u30 Z671 30),Z4146,(R u30 Z671 30),(R u30 Z671 30)⟩,Z1584,Z2700,Z3778⟩,⟨(R u113 (R u65 Z853 65) 113),(R u101 Z1891 101),(R u57 Z3011 57),Z3915⟩⟩,⟨⟨⟨Z157,Z4005,Z157,Z157⟩,Z1129,Z2250,Z3388⟩,⟨⟨Z479,Z4078,Z479,Z479⟩,(R (R Z1393 u89 89) u123 123),Z2401,Z3620⟩,⟨(R u7 Z722 7),(R u128 Z1642 128),(R u50 Z2770 50),Z3825⟩,⟨Z891,(R u101 Z1936 101),(R (R (R Z3209 u94 94) u122 122) u125 125),(R Z3934 u60 60)⟩⟩,⟨⟨⟨Z287,Z4023,Z287,Z287⟩,Z1182,Z2269,Z3446⟩,⟨⟨Z538,Z4109,Z538,Z538⟩,(R u30 Z1503 30),(R u121 (R u113 Z2529 113) 121),Z3666⟩,⟨Z769,Z1765,Z2815,Z3868⟩,⟨Z958,Z2022,(R u128 Z3292 128),Z3951⟩⟩,⟨⟨⟨Z334,(R Z4041 u27 27),Z334,Z334⟩,Z1210,Z2335,Z3515⟩,⟨⟨Z581,Z4128,Z581,Z581⟩,(R u30 Z1520 30),(R u113 Z2624 113),Z3722⟩,⟨Z801,(R (R Z1843 u44 44) u52 52),(R Z2882 u52 52),Z3896⟩,⟨Z1012,(R u57 Z2080 57),(R u128 Z3309 128),Z3969⟩⟩⟩,⟨⟨⟨⟨Z88,Z3991,Z88,Z88⟩,Z1077,Z2189,Z3337⟩,⟨⟨Z444,Z4064,Z444,Z444⟩,(R u30 Z1305 30),Z2373,Z3601⟩,⟨⟨Z685,Z4151,Z685,Z685⟩,Z1591,(R u101 Z2736 101),Z3784⟩,⟨(R u50 Z868 50),(R u101 Z1901 101),(R u57 Z3106 57),Z3920⟩⟩,⟨⟨⟨Z161,Z4009,Z161,Z161⟩,(R u7 Z1146 7),Z2255,Z3424⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4087,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R u30 Z1450 30),Z2432,Z3644⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1677 1) 37),Z2788,Z3829⟩,⟨(R (R Z913 u66 66) u114 114),(R u101 Z1940 101),Z3229,Z3938⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4027,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1191,Z2276,Z3477⟩,⟨⟨Z547,Z4113,Z547,Z547⟩,(R u30 Z1507 30),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3692⟩,⟨Z774,Z1791,Z2829,Z3876⟩,⟨Z970,Z2028,(R u128 Z3296 128),Z3956⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z4046 u27 27),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1219,Z2343,Z3534⟩,⟨⟨(R Z597 u92 92),Z4132,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1555,(R Z2645 u123 123),Z3742⟩,⟨Z809,Z1866,(R u128 Z2894 128),Z3900⟩,⟨(R Z1020 u92 92),Z2126,(R u128 Z3313 128),Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3979,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1044 u5 5),(R Z2142 u58 58),Z3319⟩,⟨⟨(R u71 Z365 71),Z4051,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1224,Z2358,Z3563⟩,⟨⟨(R Z625 u5 5),Z4138,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1568,Z2690,Z3760⟩,⟨(R u1 Z823 1),(R u37 Z1874 37),(R u57 Z2921 57),(R Z3905 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3997,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1112,Z2205,Z3359⟩,⟨⟨Z454,Z4070,Z454,Z454⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2382,Z3613⟩,⟨⟨(R Z703 u94 94),Z4161,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1603,(R u50 Z2758 50),Z3801⟩,⟨(R u50 Z877 50),(R u37 Z1908 37),(R u57 Z3117 57),Z3925⟩⟩,⟨⟨⟨Z186,Z4015,Z186,Z186⟩,(R u71 Z1165 71),Z2261,Z3433⟩,⟨⟨Z497,Z4099,Z497,Z497⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2444,Z3654⟩,⟨(R u71 Z749 71),(R u50 Z1728 50),(R Z2802 u114 114),Z3835⟩,⟨Z924,(R u37 (R u7 Z1973 7) 37),(R Z3234 u64 64),(R Z3943 u27 27)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4033,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1199,(R u101 Z2311 101),Z3505⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4119,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u30 Z1513 30),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3712⟩,⟨Z779,Z1818,Z2859,Z3881⟩,⟨(R (R Z992 u28 28) u52 52),Z2034,(R u128 Z3302 128),Z3961⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3983,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1054,(R (R Z2166 u105 105) u122 122),Z3324⟩,⟨⟨Z386,Z4056,Z386,Z386⟩,Z1232,Z2365,Z3569⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4143,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1581,(R Z2694 u114 114),Z3764⟩,⟨(R u65 Z843 65),(R u37 Z1885 37),(R u57 Z2928 57),Z3909⟩⟩,⟨⟨⟨Z141,Z4001,Z141,Z141⟩,(R Z1126 u94 94),(R (R Z2220 u105 105) u123 123),Z3384⟩,⟨⟨Z460,Z4075,Z460,Z460⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2389,Z3617⟩,⟨⟨(R u7 Z713 7),(R Z4165 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u30 Z1609 30),(R u50 Z2766 50),Z3820⟩,⟨(R u50 Z882 50),(R u37 Z1913 37),(R u30 Z3178 30),Z3931⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4019,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u71 Z1174 71),Z2265,Z3439⟩,⟨⟨Z525,Z4105,Z525,Z525⟩,(R (R Z1499 u89 89) u125 125),(R (R Z2461 u44 44) u64 64),Z3661⟩,⟨Z764,Z1749,Z2810,Z3854⟩,⟨Z948,(R u101 (R u71 Z1999 71) 101),(R u128 Z3247 128),Z3948⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4038 u27 27),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1203,Z2330,Z3510⟩,⟨⟨Z573,Z4125,Z573,Z573⟩,(R u30 Z1517 30),(R (R Z2618 u49 49) u52 52),Z3718⟩,⟨Z795,(R (R Z1839 u44 44) u52 52),Z2875,Z3885⟩,⟨Z999,(R u57 Z2070 57),(R u128 Z3306 128),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3988,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1067,Z2185,Z3331⟩,⟨⟨Z410,Z4061,Z410,Z410⟩,(R u57 Z1253 57),Z2370,Z3595⟩,⟨⟨Z674,Z4148,Z674,Z674⟩,Z1585,(R u37 Z2703 37),Z3780⟩,⟨(R u113 (R u65 Z856 65) 113),(R u101 Z1892 101),(R u57 Z3013 57),Z3916⟩⟩,⟨⟨⟨Z158,Z4006,Z158,Z158⟩,(R u7 Z1135 7),Z2251,Z3390⟩,⟨⟨Z482,Z4079,Z482,Z482⟩,Z1447,Z2409,Z3632⟩,⟨(R u7 Z723 7),(R (R Z1653 u92 92) u94 94),(R u50 Z2771 50),Z3826⟩,⟨Z892,(R u101 Z1937 101),Z3211,Z3935⟩⟩,⟨⟨⟨Z293,Z4024,Z293,Z293⟩,Z1186,Z2270,Z3452⟩,⟨⟨(R Z540 u73 73),Z4110,(R Z540 u73 73),(R Z540 u73 73)⟩,(R u30 Z1504 30),(R u121 (R u113 Z2532 113) 121),Z3670⟩,⟨Z770,Z1773,Z2817,Z3873⟩,⟨Z961,Z2023,(R u128 Z3293 128),Z3952⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z4042 u27 27),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1212,Z2340,Z3519⟩,⟨⟨(R Z593 u92 92),Z4129,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u30 Z1524 30),Z2626,Z3724⟩,⟨Z802,(R (R Z1844 u44 44) u52 52),(R Z2883 u64 64),Z3897⟩,⟨(R Z1017 u92 92),Z2117,(R u128 Z3310 128),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3992,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u30 Z1087 30),(R Z2191 u44 44),Z3339⟩,⟨⟨Z450,Z4065,Z450,Z450⟩,(R (R Z1312 u28 28) u58 58),Z2374,Z3602⟩,⟨⟨Z696,Z4152,Z696,Z696⟩,Z1592,(R u101 Z2742 101),Z3786⟩,⟨(R u50 Z871 50),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z3110 57),Z3921⟩⟩,⟨⟨⟨Z162,Z4010,Z162,Z162⟩,(R u7 Z1148 7),Z2257,Z3425⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4089,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R u30 Z1451 30),Z2433,Z3645⟩,⟨(R u71 Z742 71),Z1712,Z2793,Z3830⟩,⟨(R (R Z914 u66 66) u114 114),(R u101 Z1941 101),Z3230,Z3939⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4029,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1193,(R u37 Z2278 37),Z3486⟩,⟨⟨Z548,Z4114,Z548,Z548⟩,(R u30 Z1509 30),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3696⟩,⟨Z775,Z1799,Z2839,Z3877⟩,⟨Z971,Z2029,(R u128 Z3297 128),(R Z3957 u60 60)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z4047 u27 27) u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1220,Z2344,Z3540⟩,⟨⟨(R Z598 u92 92),Z4133,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1556,Z2678,Z3746⟩,⟨Z810,Z1868,(R u128 Z2896 128),Z3901⟩,⟨(R Z1021 u92 92),Z2135,(R u128 Z3314 128),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3980,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1046 u5 5),(R (R Z2143 u44 44) u58 58),Z3321⟩,⟨⟨(R u71 Z366 71),Z4053,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1225,Z2359,Z3564⟩,⟨⟨Z628,Z4139,Z628,Z628⟩,Z1569,Z2691,Z3761⟩,⟨(R u1 Z825 1),(R u37 Z1876 37),(R u57 Z2922 57),(R Z3906 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3998,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1115,(R (R Z2217 u105 105) u123 123),Z3372⟩,⟨⟨Z455,Z4071,Z455,Z455⟩,Z1384,Z2383,Z3614⟩,⟨⟨(R Z704 u94 94),(R Z4162 u60 60),(R Z704 u94 94),(R Z704 u94 94)⟩,Z1604,(R u50 Z2760 50),Z3803⟩,⟨Z878,(R u37 Z1909 37),(R u57 Z3118 57),Z3926⟩⟩,⟨⟨⟨Z187,Z4016,Z187,Z187⟩,(R u71 Z1167 71),Z2262,Z3434⟩,⟨⟨Z500,Z4101,Z500,Z500⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z2456 u44 44) u64 64),Z3656⟩,⟨(R u71 Z751 71),(R u50 Z1729 50),Z2806,Z3837⟩,⟨(R Z938 u27 27),(R u37 (R u7 Z1974 7) 37),(R Z3235 u64 64),Z3944⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4034 u27 27),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1200,(R u101 Z2317 101),Z3506⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4122,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u30 Z1514 30),Z2594,Z3713⟩,⟨Z785,Z1822,Z2862,Z3882⟩,⟨(R (R Z994 u28 28) u52 52),Z2055,(R u128 Z3303 128),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3984,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1056,(R (R Z2167 u105 105) u122 122),Z3325⟩,⟨⟨(R u1 Z389 1),Z4057,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1242 57),Z2367,Z3570⟩,⟨⟨Z652,(R Z4144 u60 60),Z652,Z652⟩,Z1582,(R Z2696 u114 114),Z3775⟩,⟨(R u113 (R u65 Z847 65) 113),(R u37 (R Z1888 u5 5) 37),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3910⟩⟩,⟨⟨⟨Z155,Z4002,Z155,Z155⟩,(R Z1127 u94 94),(R Z2221 u123 123),Z3385⟩,⟨⟨Z465,(R Z4076 u60 60),Z465,Z465⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2392,Z3618⟩,⟨⟨(R u7 Z714 7),(R Z4166 u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1614,Z2767,Z3821⟩,⟨(R u50 Z884 50),(R u101 Z1932 101),(R (R Z3179 u58 58) u64 64),Z3932⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4020,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1175 71),Z2266,Z3443⟩,⟨⟨Z526,Z4106,Z526,Z526⟩,(R u30 Z1501 30),(R u128 Z2464 128),Z3663⟩,⟨Z765,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2811,Z3861⟩,⟨Z952,(R u101 (R u71 Z2000 71) 101),(R (R Z3263 u123 123) u125 125),Z3949⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4039 u27 27),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1205,Z2332,Z3512⟩,⟨⟨Z574,(R Z4126 u60 60),Z574,Z574⟩,(R u30 Z1518 30),(R Z2620 u49 49),Z3719⟩,⟨Z796,(R Z1840 u44 44),(R (R Z2880 u52 52) u64 64),Z3886⟩,⟨Z1000,(R u57 Z2074 57),(R u128 Z3307 128),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3989,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1072 u69 69),Z2187,Z3333⟩,⟨⟨Z440,(R Z4062 u60 60),Z440,Z440⟩,Z1288,Z2371,Z3596⟩,⟨⟨Z679,Z4149,Z679,Z679⟩,Z1586,(R Z2722 u49 49),Z3782⟩,⟨Z864,(R u101 Z1895 101),(R u128 Z3095 128),Z3918⟩⟩,⟨⟨⟨Z159,Z4007,Z159,Z159⟩,(R u7 Z1137 7),Z2252,Z3403⟩,⟨⟨Z485,Z4082,Z485,Z485⟩,(R u30 Z1448 30),Z2420,Z3635⟩,⟨(R u7 Z725 7),(R u37 (R u1 Z1666 1) 37),Z2781,Z3827⟩,⟨Z895,(R u101 Z1938 101),Z3226,Z3936⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4025,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1187,Z2271,Z3458⟩,⟨⟨(R Z541 u73 73),(R Z4111 u60 60),(R Z541 u73 73),(R Z541 u73 73)⟩,(R u30 Z1505 30),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3689⟩,⟨Z771,Z1787,Z2821,Z3874⟩,⟨Z966,Z2025,(R u128 Z3294 128),Z3953⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4043 u27 27),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1213,Z2341,Z3522⟩,⟨⟨(R Z595 u92 92),Z4130,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u30 Z1525 30),Z2630,Z3733⟩,⟨Z807,Z1854,(R (R Z2884 u52 52) u64 64),Z3898⟩,⟨(R Z1018 u92 92),Z2122,(R u128 Z3311 128),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3994,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1099,(R Z2193 u44 44),Z3351⟩,⟨⟨Z451,Z4067,Z451,Z451⟩,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z2375,Z3603⟩,⟨⟨(R Z699 u94 94),Z4158,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1594,(R u113 (R u101 Z2745 101) 113),Z3787⟩,⟨(R u50 Z873 50),Z1905,(R u57 Z3111 57),Z3922⟩⟩,⟨⟨⟨Z164,Z4012,Z164,Z164⟩,(R u7 Z1149 7),Z2258,Z3427⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4093,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,Z1473,Z2435,Z3651⟩,⟨(R u71 Z745 71),Z1723,Z2794,Z3831⟩,⟨Z917,Z1958,Z3231,Z3940⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4030,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1195,(R u37 Z2281 37),Z3495⟩,⟨⟨Z551,Z4115,Z551,Z551⟩,(R u30 Z1510 30),(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3707⟩,⟨Z776,(R Z1813 u97 97),Z2843,Z3878⟩,⟨Z973,Z2030,(R u128 Z3299 128),Z3958⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z4048 u27 27),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1221,Z2345,Z3545⟩,⟨⟨Z599,Z4135,Z599,Z599⟩,Z1557,Z2681,Z3756⟩,⟨Z811,Z1869,(R u128 Z2900 128),Z3902⟩,⟨(R Z1022 u92 92),(R (R Z2138 u44 44) u58 58),(R u128 Z3315 128),Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3981,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1047 u5 5),(R (R Z2164 u105 105) u122 122),Z3322⟩,⟨⟨(R u71 Z367 71),Z4054,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1226,Z2361,Z3566⟩,⟨⟨Z635,Z4140,Z635,Z635⟩,(R Z1574 u27 27),Z2692,Z3762⟩,⟨(R Z833 u49 49),(R u37 Z1879 37),(R u57 Z2924 57),Z3907⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3999,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1123 u94 94),(R Z2218 u105 105),Z3380⟩,⟨⟨Z456,Z4072,Z456,Z456⟩,(R (R Z1388 u89 89) u92 92),Z2385,Z3615⟩,⟨⟨Z705,Z4163,Z705,Z705⟩,Z1606,(R u50 Z2764 50),Z3806⟩,⟨(R u50 Z879 50),(R u37 Z1910 37),(R u57 Z3123 57),Z3929⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4017 u27 27),(R Z188 u66 66),(R Z188 u66 66)⟩,(R u71 Z1171 71),Z2263,Z3436⟩,⟨⟨(R Z514 u27 27),Z4103,(R Z514 u27 27),(R Z514 u27 27)⟩,(R (R Z1497 u94 94) u125 125),(R (R Z2458 u44 44) u64 64),Z3658⟩,⟨Z758,(R u50 Z1732 50),Z2807,Z3839⟩,⟨(R Z943 u27 27),(R u101 (R u71 Z1988 71) 101),(R Z3236 u64 64),Z3945⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4035 u27 27),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1201,(R (R Z2325 u105 105) u125 125),Z3508⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4123,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u30 Z1515 30),(R (R Z2615 u49 49) u52 52),Z3715⟩,⟨Z787,Z1825,Z2863,Z3883⟩,⟨(R (R Z995 u28 28) u52 52),Z2061,(R u128 Z3304 128),(R Z3963 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3985,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1058,(R (R Z2168 u105 105) u122 122),Z3327⟩,⟨⟨(R u1 Z398 1),Z4058,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1244 57),Z2368,Z3589⟩,⟨⟨(R u30 Z664 30),Z4145,(R u30 Z664 30),(R u30 Z664 30)⟩,Z1583,(R Z2697 u114 114),Z3776⟩,⟨(R u65 Z849 65),(R u101 Z1889 101),(R u57 Z3010 57),Z3913⟩⟩,⟨⟨⟨Z156,Z4003,Z156,Z156⟩,(R Z1128 u94 94),(R (R Z2222 u105 105) u123 123),Z3386⟩,⟨⟨Z478,Z4077,Z478,Z478⟩,(R (R Z1392 u92 92) u123 123),Z2394,Z3619⟩,⟨⟨(R u7 Z716 7),Z4167,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1631 u28 28) u64 64),Z2768,Z3823⟩,⟨Z885,(R u101 Z1934 101),(R u128 Z3198 128),(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4022,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1177,Z2268,Z3445⟩,⟨⟨Z529,Z4107,Z529,Z529⟩,(R u30 Z1502 30),(R u121 (R u113 Z2525 113) 121),Z3665⟩,⟨Z768,(R (R (R Z1763 u66 66) u97 97) u114 114),Z2813,Z3866⟩,⟨Z954,Z2011,(R u128 Z3291 128),Z3950⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4040 u27 27),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1209,Z2333,Z3514⟩,⟨⟨Z576,(R Z4127 u60 60),Z576,Z576⟩,(R u30 Z1519 30),(R u113 Z2623 113),Z3721⟩,⟨Z798,(R (R Z1842 u44 44) u52 52),(R (R Z2881 u52 52) u64 64),Z3895⟩,⟨Z1006,(R u57 Z2076 57),(R u128 Z3308 128),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3990,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1076,Z2188,Z3335⟩,⟨⟨Z443,Z4063,Z443,Z443⟩,(R u30 Z1293 30),Z2372,Z3599⟩,⟨⟨Z680,(R Z4150 u60 60),Z680,Z680⟩,Z1590,(R u113 (R u101 Z2732 101) 113),Z3783⟩,⟨Z866,(R u101 Z1896 101),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3919⟩⟩,⟨⟨⟨Z160,Z4008,Z160,Z160⟩,(R u7 Z1139 7),Z2253,Z3413⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4085,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R u30 Z1449 30),Z2430,Z3642⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1672 1) 37),Z2783,Z3828⟩,⟨Z901,(R u101 Z1939 101),Z3227,Z3937⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4026,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1189,Z2275,Z3469⟩,⟨⟨Z546,Z4112,Z546,Z546⟩,(R u30 Z1506 30),(R u50 Z2560 50),Z3690⟩,⟨Z773,Z1788,Z2824,Z3875⟩,⟨Z969,Z2026,(R u128 Z3295 128),Z3955⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z4045 u27 27),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1215,Z2342,Z3524⟩,⟨⟨(R Z596 u92 92),Z4131,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1553,(R u113 Z2633 113),Z3735⟩,⟨Z808,Z1865,(R (R Z2885 u52 52) u64 64),Z3899⟩,⟨Z1019,Z2124,(R u128 Z3312 128),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3995,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1105,(R Z2194 u44 44),Z3352⟩,⟨⟨Z452,Z4068,Z452,Z452⟩,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z2376,Z3604⟩,⟨⟨(R Z701 u94 94),(R Z4159 u60 60),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1597,Z2753,Z3789⟩,⟨Z875,(R u37 Z1906 37),(R u57 Z3112 57),Z3923⟩⟩,⟨⟨⟨Z184,Z4013,Z184,Z184⟩,Z1151,Z2259,Z3430⟩,⟨⟨Z493,Z4095,Z493,Z493⟩,Z1487,Z2437,Z3652⟩,⟨(R u71 Z746 71),(R u50 Z1724 50),Z2795,Z3832⟩,⟨Z918,(R u37 (R u7 Z1962 7) 37),(R Z3232 u64 64),Z3941⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4031 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1197,Z2299,Z3500⟩,⟨⟨Z557,Z4116,Z557,Z557⟩,(R u30 Z1511 30),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3708⟩,⟨Z777,(R Z1814 u97 97),Z2853,Z3879⟩,⟨Z976,Z2031,(R u128 Z3300 128),Z3959⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z4049 u27 27),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1222,Z2346,Z3547⟩,⟨⟨(R Z620 u5 5),Z4136,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1562,Z2682,Z3758⟩,⟨(R u1 Z814 1),Z1870,Z2908,Z3903⟩,⟨Z1023,(R (R Z2140 u44 44) u58 58),Z3317,(R Z3977 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2295883 ok2295883)
