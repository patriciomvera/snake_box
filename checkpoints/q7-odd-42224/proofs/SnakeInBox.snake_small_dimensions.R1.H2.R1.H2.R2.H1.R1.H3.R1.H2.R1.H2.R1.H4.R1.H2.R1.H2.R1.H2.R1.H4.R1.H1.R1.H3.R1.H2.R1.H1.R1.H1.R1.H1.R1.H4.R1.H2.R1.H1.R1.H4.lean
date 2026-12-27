import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2222193 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 117659824472116) (lf 286725) (lf 286725)) (lf 99517145063587) (lf 3984911095072614285324) (lf 131957302051020)) (node (node (lf 5436088337) (lf 17046683727) (lf 5436088337) (lf 5436088337)) (lf 16040583343) (lf 51682885648454) (lf 8523833435)) (node (lf 13745371906056) (lf 4228341787) (lf 51132995575837) (lf 3277117)) (node (lf 53328528793629) (lf 106115221553312) (lf 1013431976446263456) (lf 15435874311))) (node (node (node (lf 1122439) (lf 131953878499386) (lf 1122439) (lf 1122439)) (lf 1035923583015338118) (lf 1695943) (lf 110621361574202983892762670)) (node (node (lf 5570207763) (lf 131956428636256) (lf 5570207763) (lf 5570207763)) (lf 62125695639569) (lf 123709622509769) (lf 69827243532351)) (node (lf 10404224882845128286226) (lf 8389091357) (lf 123709890863261) (lf 3178833)) (node (lf 87046201075363972919820304) (lf 1630279) (lf 6912786470) (lf 10201194520))) (node (node (node (lf 92919001391241) (lf 13422362691) (lf 92919001391241) (lf 92919001391241)) (lf 8560118005452542083208) (lf 132506252353741) (lf 62129789829200)) (node (lf 46732801155093) (lf 1482805) (lf 9150593986187843240136) (lf 3252619)) (node (lf 88521223397525) (lf 4362592287) (lf 69825364418591) (lf 3244399)) (node (lf 123708011454609) (lf 40136872591368) (lf 1080992019110232232) (lf 10469629980))) (node (node (node (lf 1302673) (lf 136352864600136) (lf 1302673) (lf 1302673)) (lf 892965) (lf 46734814781461) (lf 1007699)) (node (lf 1677910035) (lf 34088216215574) (lf 14967070875) (lf 3227925)) (node (lf 4228112407) (lf 140200686117023) (lf 1843297) (lf 12482723847)) (node (lf 1351717) (lf 876635) (lf 7584194667) (lf 13892911144)))) (node (node (node (node (lf 1409359877) (lf 136351522422836) (lf 1409359877) (lf 1409359877)) (lf 2751782947) (lf 14832738501) (lf 62129856929895)) (node (node (lf 11879456909) (lf 126458065109076) (lf 11879456909) (lf 11879456909)) (lf 7583703087) (lf 122610110881943) (lf 114248139091603012690067514)) (node (lf 119309428007063) (lf 12752216218) (lf 105181121517887267174711324) (lf 3350935)) (node (lf 18143888220177) (lf 1613893) (lf 1925283) (lf 16644104312))) (node (node (node (lf 1122313) (lf 12885450816) (lf 1122313) (lf 1122313)) (lf 26940786647049) (lf 53331750395977) (lf 132507192058031)) (node (node (lf 3025491222364862709779) (lf 131956831289446) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 132504104607919) (lf 119311441666201) (lf 69827176415294)) (node (lf 120409073885339) (lf 532509) (lf 139103053717661) (lf 3227987)) (node (lf 106113677910169) (lf 98531217821735768159698950) (lf 136905372803303) (lf 123155503644696))) (node (node (node (lf 756688309946753158) (lf 15033172035) (lf 756688309946753158) (lf 756688309946753158)) (lf 7181033515) (lf 132505178546321) (lf 62129655382064)) (node (lf 83417800140907063963435012) (lf 12349513892) (lf 9150593986187843141784) (lf 3350935)) (node (lf 121506572181645) (lf 4228341807) (lf 123710025195735) (lf 3252619)) (node (lf 8265006124671624741008) (lf 128106595147973) (lf 7449976939) (lf 123155772080156))) (node (node (node (lf 1433735) (lf 14228774996) (lf 1433735) (lf 1433735)) (lf 3288719399) (lf 46734747664404) (lf 2039929)) (node (lf 5838659603) (lf 101716973658265) (lf 68725987057755) (lf 3326231)) (node (lf 10805829787) (lf 1144019871287591070) (lf 53332555735073) (lf 1105987)) (node (lf 3557072931) (lf 1925325) (lf 8389533805) (lf 126455112319016)))) (node (node (node (node (lf 4630683653) (lf 12482797626) (lf 4630683653) (lf 4630683653)) (lf 6912548903) (lf 14832738445) (lf 62129856897071)) (node (node (lf 14026940553) (lf 139652204838996) (lf 14026940553) (lf 14026940553)) (lf 4362477609) (lf 122060287959190) (lf 16980476124)) (node (lf 6789122479188201341064) (lf 532539) (lf 123709890977949) (lf 3211591)) (node (lf 53328528777233) (lf 4899512325) (lf 884772) (lf 17046757502))) (node (node (node (lf 40134925950981) (lf 116561118134336) (lf 40134925950981) (lf 40134925950981)) (lf 26391030841352) (lf 62128917192777) (lf 140203773452463)) (node (node (lf 46730922074131) (lf 136355548954736) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607889) (lf 123709622493337) (lf 17114579134)) (node (lf 18143888236565) (lf 1024053) (lf 1826911) (lf 3244381)) (node (lf 106113677893785) (lf 1035945575865442438) (lf 136904835915945) (lf 138548666662936))) (node (node (node (lf 112710479126669) (lf 17046683715) (lf 112710479126669) (lf 112710479126669)) (lf 129205167022243) (lf 8855446076609906966672) (lf 132507191877809)) (node (lf 117110136316053) (lf 4228276263) (lf 6241869907) (lf 3326217)) (node (lf 990878240020267148) (lf 69823216705567) (lf 140202833862815) (lf 10200743943)) (node (lf 3422871587) (lf 8560262142083443769540) (lf 16040960235) (lf 138548935098396))) (node (node (node (lf 927837191354318982) (lf 15034081376) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243495) (lf 990910679573102740) (lf 16711876792)) (node (lf 86871620378758) (lf 136902151184553) (lf 68725718605853) (lf 3178785)) (node (lf 10671579287) (lf 4362477601) (lf 53332622835744) (lf 1105999)) (node (lf 2751766533) (lf 128657491869900) (lf 7584194637) (lf 139649252048936)))) (node (node (node (node (lf 73735) (lf 116560715481146) (lf 73735) (lf 73735)) (lf 96218610196643) (lf 647239) (lf 69826438324271)) (node (node (lf 7674638256168252833928) (lf 136353804124246) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7583834161) (lf 123709622509781) (lf 16980476124)) (node (lf 7969822190145161576584) (lf 3959857181) (lf 123709890928845) (lf 3195211)) (node (lf 53330676293657) (lf 97926090784102505085681668) (lf 1892455) (lf 102264782405656))) (node (node (node (lf 40134926082057) (lf 131954281152576) (lf 40134926082057) (lf 40134926082057)) (lf 128105521160329) (lf 101553310987325458780586000) (lf 1974385)) (node (node (lf 29139004497941) (lf 139654889193596) (lf 29139004497941) (lf 29139004497941)) (lf 417827) (lf 136904298930377) (lf 3187075)) (node (lf 51129505521685) (lf 1564735) (lf 69825498701911) (lf 3277151)) (node (lf 123708011454621) (lf 44535120453641) (lf 132506789159081) (lf 102265050841116))) (node (node (node (lf 385041) (lf 117661166649416) (lf 385041) (lf 385041)) (lf 892971) (lf 6107619411) (lf 1085498367919587504)) (node (lf 116560313385109) (lf 4161159206) (lf 6376087579) (lf 3260687)) (node (lf 4228128799) (lf 106115691405487) (lf 8265145767599913156766) (lf 11274616839)) (node (lf 1351843) (lf 8560262142083443769480) (lf 16040943787) (lf 105564391079976))) (node (node (node (lf 2214731785) (lf 16107823216) (lf 2214731785) (lf 2214731785)) (lf 16040468655) (lf 990910679573102740) (lf 8523849851)) (node (lf 13745439023113) (lf 1116998273120764072) (lf 68725987057741) (lf 3227943)) (node (lf 14966579351) (lf 106115624272048) (lf 1013431976714764496) (lf 14362001415)) (node (lf 2751766533) (lf 7315529805) (lf 8389501005) (lf 109963242962996))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123157382692916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11275640994) (lf 14027432133) (lf 138554371817676)) (node (node (lf 5436219409) (lf 17047347326) (lf 5436219409) (lf 5436219409)) (lf 1450033) (lf 51682885648406) (lf 8523833403)) (node (lf 17593863946248) (lf 4501284809600976371738) (lf 68725718556701) (lf 3326269)) (node (lf 35736342749209) (lf 565315) (lf 1013430876934635680) (lf 15436144742))) (node (node (node (lf 1237127) (lf 136351925076026) (lf 1237127) (lf 1237127)) (lf 1384489) (lf 1827023) (lf 132507192090855)) (node (node (lf 1812127763) (lf 136354475212896) (lf 1812127763) (lf 1812127763)) (lf 62126769446929) (lf 136904298930391) (lf 69826438225983)) (node (lf 10404368998033204142098) (lf 532533) (lf 139103322218653) (lf 3211601)) (node (lf 88521357631641) (lf 56630687899719) (lf 16040927463) (lf 13892780056))) (node (node (node (lf 110511187435657) (lf 1695811) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034123400) (lf 123709085556881) (lf 62129789829168)) (node (lf 46731190509573) (lf 29140413874196) (lf 8265118743802991411352) (lf 3260675)) (node (lf 121506840682651) (lf 8523358271) (lf 105784551419033653416149022) (lf 3285391)) (node (lf 8264866511433774596240) (lf 43985364631560) (lf 1117020816129196200) (lf 13892812828))) (node (node (node (lf 1433745) (lf 138551887888456) (lf 1433745) (lf 1433745)) (lf 892941) (lf 51132995510293) (lf 1007667)) (node (lf 2080579607) (lf 106115288703145) (lf 122060556427418) (lf 3277077)) (node (lf 6375596055) (lf 140200551866543) (lf 53332690051153) (lf 12483354682)) (node (lf 2751766563) (lf 12175328519692063703106) (lf 8389501035) (lf 116559507521576)))) (node (node (node (node (lf 2483101701) (lf 138550545711156) (lf 2483101701) (lf 2483101701)) (lf 56627600613411) (lf 15906480325) (lf 69826572574827)) (node (node (lf 14026940557) (lf 131955623329876) (lf 14026940557) (lf 14026940557)) (lf 35737416622121) (lf 122609976533143) (lf 2072701)) (node (lf 119307280490633) (lf 104466155389082) (lf 105181121531399715324264476) (lf 3178821)) (node (lf 35736342732825) (lf 5167980613) (lf 15705358498) (lf 16912449543))) (node (node (node (lf 22541129293829) (lf 109964048269376) (lf 22541129293829) (lf 22541129293829)) (lf 216195324652584968) (lf 62127843418185) (lf 140203907735727)) (node (node (lf 1220629) (lf 136354877866086) (lf 1220629) (lf 1220629)) (lf 106114751733905) (lf 136903762043033) (lf 69826371108926)) (node (lf 119857371906203) (lf 1024065) (lf 139103053652125) (lf 3277139)) (node (lf 123705863954585) (lf 127008023060679) (lf 132506789404873) (lf 126454038577176))) (node (node (node (lf 900812294115631238) (lf 15435874371) (lf 900812294115631238) (lf 900812294115631238)) (lf 3959775267) (lf 132506252353681) (lf 132507192107241)) (node (lf 83418980840616371454885892) (lf 12349513876) (lf 9150593986187708924056) (lf 3178761)) (node (lf 720662262378037388) (lf 4228341791) (lf 140202833862875) (lf 3187075)) (node (lf 8265006124671490523280) (lf 128107132035271) (lf 8255299691) (lf 126454307012636))) (node (node (node (lf 1433759) (lf 14362001487) (lf 1433759) (lf 1433759)) (lf 4228259887) (lf 50583239688212) (lf 136904835801273)) (node (lf 5838725143) (lf 136901614280873) (lf 53332555816989) (lf 3195163)) (node (lf 10805829783) (lf 1144019321196232862) (lf 53332622934096) (lf 13422362631)) (node (lf 303139) (lf 1794255) (lf 7584194637) (lf 131952670539816)))) (node (node (node (node (lf 4630814725) (lf 109963645616186) (lf 4630814725) (lf 4630814725)) (lf 6912532515) (lf 15906480269) (lf 69826572574767)) (node (node (lf 11879587985) (lf 123159664394326) (lf 11879587985) (lf 11879587985)) (lf 3288670225) (lf 118761685827734) (lf 2072812)) (node (lf 7969714099905612644488) (lf 4362559517) (lf 139103053766869) (lf 3227975)) (node (lf 53330676293661) (lf 5704884293) (lf 7248314404) (lf 85772107743256))) (node (node (node (lf 22541666230281) (lf 117660629778496) (lf 22541666230281) (lf 22541666230281)) (lf 26391030824968) (lf 53331750363153) (lf 8855513644349823500462)) (node (node (lf 46731190509587) (lf 138554572243056) (lf 46731190509587) (lf 46731190509587)) (lf 1080961229026295952) (lf 136903762026697) (lf 140203706269886)) (node (lf 2214830107) (lf 8389042205) (lf 53332690034775) (lf 3277149)) (node (lf 123705863938201) (lf 1646665) (lf 128108608430249) (lf 139648178307096))) (node (node (node (lf 13691388045) (lf 13422420040) (lf 13691388045) (lf 13691388045)) (lf 128654538793122) (lf 5839167571) (lf 132507057856689)) (node (lf 117110136348821) (lf 4228276247) (lf 8255152219) (lf 3162383)) (node (lf 990879889489035404) (lf 8523341871) (lf 140202699612375) (lf 10201653272)) (node (lf 225203073663139875) (lf 7969930299079227113608) (lf 1941739) (lf 139648446742556))) (node (node (node (lf 1187857) (lf 15435874383) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 120960776315028) (lf 136904768684216)) (node (lf 117658348609670) (lf 136902151184537) (lf 53332555767885) (lf 3277089)) (node (lf 12819095707) (lf 35738289045536) (lf 53332488618016) (lf 1695879)) (node (lf 335909) (lf 1679437) (lf 8389501005) (lf 102266661453876)))) (node (node (node (node (lf 188423) (lf 117660227125306) (lf 188423) (lf 188423)) (lf 127004935774371) (lf 778319) (lf 69826438291503)) (node (node (lf 1543675923) (lf 138552827412566) (lf 1543675923) (lf 1543675923)) (lf 7583703057) (lf 119311441764553) (lf 2089087)) (node (lf 7969822190145161560200) (lf 8389091381) (lf 139103322218709) (lf 3244363)) (node (lf 53330676293649) (lf 117111747322053) (lf 61029808136231) (lf 105563317338136))) (node (node (node (lf 79790579942186610048679940) (lf 136352327729216) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 6789194545579406164104) (lf 101553901283135817486237712) (lf 62129856946257)) (node (lf 46731190542357) (lf 417811) (lf 123709622395033) (lf 3195139)) (node (lf 6241394717) (lf 4362592315) (lf 53332690001951) (lf 3318163)) (node (lf 106113677861009) (lf 44535120437257) (lf 136904835670185) (lf 105563585773596))) (node (node (node (lf 385055) (lf 123158724870216) (lf 385055) (lf 385055)) (lf 401445) (lf 5839151123) (lf 1085498367919390896)) (node (lf 116560313417877) (lf 4161159190) (lf 4501428942933745877018) (lf 3293455)) (node (lf 6375612447) (lf 106115691405471) (lf 9371954918371161129118) (lf 11275395112)) (node (lf 11476983971) (lf 8560262142083443753096) (lf 1925291) (lf 11274838056))) (node (node (node (lf 3288473609) (lf 16644694136) (lf 3288473609) (lf 3288473609)) (lf 12819226795) (lf 1761367) (lf 8389615723)) (node (lf 18143619768329) (lf 1116994424494424216) (lf 53332555702301) (lf 3309863)) (node (lf 14966841503) (lf 106115624272032) (lf 8302034753247350751392) (lf 14362402902)) (node (lf 434213) (lf 6241755205) (lf 139104396091627) (lf 12080242740))))) (node (node (node (node (node (lf 1335431) (lf 126455917625396) (lf 1335431) (lf 1335431)) (lf 12080947362) (lf 14832771277) (lf 138554573168844)) (node (node (lf 2951695242168969035784) (lf 117661971955796) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 3288719401) (lf 47834259308566) (lf 8255266875)) (node (lf 17593863929864) (lf 104466155389082) (lf 105180088500219139439820828) (lf 3211583)) (node (lf 53328528793625) (lf 581699) (lf 1925351) (lf 16107044871))) (node (node (node (lf 1368199) (lf 138550948364346) (lf 1368199) (lf 1368199)) (lf 22542605918217) (lf 1958095) (lf 140203907735787)) (node (node (lf 3422740499) (lf 138553498501216) (lf 3422740499) (lf 3422740499)) (lf 106114751783081) (lf 123709622509721) (lf 69827176546398)) (node (lf 10404369013426501156891) (lf 4362510365) (lf 139103053717709) (lf 3244369)) (node (lf 106113677910173) (lf 98530627489893313900199942) (lf 131407277777095) (lf 116558433779736))) (node (node (node (lf 110512261177481) (lf 14227767363) (lf 110512261177481) (lf 110512261177481)) (lf 8560118009301034107016) (lf 132506252353737) (lf 508967238280806448)) (node (lf 46732801187861) (lf 101716973625493) (lf 9150593986187843240088) (lf 3285391)) (node (lf 86322065875085) (lf 69823350956079) (lf 105785658228184424664121374) (lf 3309935)) (node (lf 8265006124671624773784) (lf 43985364615176) (lf 1117024664621220008) (lf 116558702215196))) (node (node (node (lf 1695889) (lf 139651399532616) (lf 1695889) (lf 1695889)) (lf 486415150853947404) (lf 50583239802948) (lf 679987)) (node (lf 5838675991) (lf 106115288703129) (lf 1810525) (lf 3211543)) (node (lf 6375858207) (lf 140200551866527) (lf 53332690051105) (lf 12885426183)) (node (lf 29139809902627) (lf 1695949) (lf 893035) (lf 117659019165736)))) (node (node (node (node (lf 4630585349) (lf 139650057355316) (lf 4630585349) (lf 4630585349)) (lf 3154452519) (lf 13758931085) (lf 62129856929839)) (node (node (lf 10805715081) (lf 136353669906516) (lf 10805715081) (lf 10805715081)) (lf 62125695688745) (lf 122060287959238) (lf 8389501021)) (node (lf 119309428007061) (lf 12550750362) (lf 123709890978005) (lf 3195205)) (node (lf 53328528777241) (lf 5704851525) (lf 7315431461) (lf 16912539772))) (node (node (node (lf 22541666164741) (lf 12885549120) (lf 22541666164741) (lf 22541666164741)) (lf 26391030841380) (lf 62128917192781) (lf 140203773485287)) (node (node (lf 15944596496403) (lf 138553901154406) (lf 15944596496403) (lf 15944596496403)) (lf 132504104607913) (lf 123709622493385) (lf 17114710238)) (node (lf 119859250970779) (lf 8389140509) (lf 8265136760400524181660) (lf 3178845)) (node (lf 123708011454623) (lf 963883583378350214) (lf 132506789404841) (lf 131951596797976))) (node (node (node (lf 1155085) (lf 16107044931) (lf 1155085) (lf 1155085)) (lf 7181131819) (lf 8265082710607389065360) (lf 132507192107185)) (node (lf 99516339658901) (lf 101167217803412) (lf 1794139) (lf 3211529)) (node (lf 990879889489084564) (lf 8523341883) (lf 140202833862871) (lf 3219847)) (node (lf 1335331) (lf 128107668906181) (lf 7449960491) (lf 131951865233436))) (node (node (node (lf 1695903) (lf 14362992726) (lf 1695903) (lf 1695903)) (lf 7449485359) (lf 121510330671253) (lf 16712007896)) (node (lf 84023517438318590189256710) (lf 136901614280857) (lf 68725718605909) (lf 3244315)) (node (lf 12819112095) (lf 1581121) (lf 436900847076114464) (lf 13422878792)) (node (lf 3557072931) (lf 1925327) (lf 925805) (lf 136350717116456)))) (node (node (node (node (lf 2508919334607006007301) (lf 12482895930) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 6912598055) (lf 1695823) (lf 69826438324327)) (node (node (lf 14027071633) (lf 126458199326806) (lf 14027071633) (lf 14027071633)) (lf 7583703081) (lf 999917878962077846) (lf 2072796)) (node (lf 7969822190145161576596) (lf 8389140539) (lf 121510733455517) (lf 3342663)) (node (lf 35736342700049) (lf 46734412128261) (lf 557092) (lf 92369177608216))) (node (node (node (lf 40133852274697) (lf 123158187999296) (lf 40133852274697) (lf 40133852274697)) (lf 97318121808009) (lf 62127843385361) (lf 9372026984762365821102)) (node (node (lf 46732801122323) (lf 139654083887216) (lf 46732801122323) (lf 46732801122323)) (lf 434227) (lf 119311307448473) (lf 140203706269886)) (node (lf 18143888187405) (lf 1024029) (lf 69825498701915) (lf 3342685)) (node (lf 106113677893777) (lf 44535120453701) (lf 136905372803273) (lf 92369446043676))) (node (node (node (lf 13691486349) (lf 13893173320) (lf 13691486349) (lf 13691486349)) (lf 401451) (lf 6107603027) (lf 132506789224625)) (node (lf 98966516727957) (lf 3422871575) (lf 6376087635) (lf 3211535)) (node (lf 1302559) (lf 8523341855) (lf 140202699612319) (lf 10469212167)) (node (lf 11208532131) (lf 8560226109437932765320) (lf 15906726059) (lf 98967321215016))) (node (node (node (lf 2214731789) (lf 15436734566) (lf 2214731789) (lf 2214731789)) (lf 7449600047) (lf 118761551593620) (lf 136904768684216)) (node (lf 1253401) (lf 136901614182553) (lf 68725987057749) (lf 3326241)) (node (lf 14966579355) (lf 106115691389105) (lf 123710025212121) (lf 14227767303)) (node (lf 29139809902597) (lf 5436448837) (lf 1024109) (lf 105565196386356)))) (node (node (node (node (lf 319495) (lf 123157785346106) (lf 319495) (lf 319495)) (lf 127005338443943) (lf 909391) (lf 110620845065368920025317422)) (node (node (lf 1812111379) (lf 139652339056726) (lf 1812111379) (lf 1812111379)) (lf 35737416572945) (lf 136903762043093) (lf 69827243663455)) (node (lf 1269787) (lf 483357) (lf 123709890928797) (lf 3260747)) (node (lf 87045020344130017658339344) (lf 13691846853) (lf 7382818886) (lf 10201096216))) (node (node (node (lf 79791760533807327459983364) (lf 138551351017536) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560118009301034123428) (lf 123709085556937) (lf 62129856946225)) (node (lf 29138736029701) (lf 3959840803) (lf 136904298930329) (lf 3219847)) (node (lf 6241361941) (lf 69823350956091) (lf 69825498701855) (lf 3342687)) (node (lf 123705863905425) (lf 43985364631620) (lf 1117024664621465800) (lf 10469531676))) (node (node (node (lf 9961593105864873607174) (lf 126457259802696) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 892977) (lf 102157552558725185994768402) (lf 1085498367650955440)) (node (lf 1237015) (lf 3355754518) (lf 14967087323) (lf 3326223)) (node (lf 2080595991) (lf 140200686117051) (lf 9371954918370892693662) (lf 12080021511)) (node (lf 1368227) (lf 745549) (lf 1941613) (lf 109962437656616))) (node (node (node (lf 5435957257) (lf 16912449615) (lf 5435957257) (lf 5435957257)) (lf 16040452267) (lf 47834326425623) (lf 8389615707)) (node (lf 18143619751945) (lf 1116998273120665752) (lf 68725987057693) (lf 3326247)) (node (lf 1318945) (lf 106115624206496) (lf 1013431976714764448) (lf 15033171975)) (node (lf 303109) (lf 7315497029) (lf 139104396091597) (lf 13893009460))))) (node (node (node (node (node (lf 1327238) (lf 131953475846196) (lf 1327238) (lf 1327238)) (lf 1368103) (lf 15906513101) (lf 1957999)) (node (node (lf 10805715085) (lf 123159530176596) (lf 10805715085) (lf 10805715085)) (lf 4362477615) (lf 51682885550102) (lf 8255135803)) (node (lf 88520954929301) (lf 12752216234) (lf 105181121531399715726917660) (lf 3277119)) (node (lf 53330676293663) (lf 680003) (lf 1892515) (lf 16107233392))) (node (node (node (lf 1630343) (lf 139650460008506) (lf 1630343) (lf 1630343)) (lf 26940786663433) (lf 1712209) (lf 140203907735783)) (node (node (lf 5570224147) (lf 139653010145376) (lf 5570224147) (lf 5570224147)) (lf 132503030849705) (lf 136903762043081) (lf 69827176546366)) (node (lf 102815008792731) (lf 8389140533) (lf 121510330736797) (lf 3342673)) (node (lf 123705863954589) (lf 98531217785703672605851654) (lf 1071984270166769830) (lf 117657945423896))) (node (node (node (lf 110512261243017) (lf 14362001475) (lf 110512261243017) (lf 110512261243017)) (lf 1400875) (lf 123709085524113) (lf 62129789599792)) (node (lf 46732801122309) (lf 101167217803412) (lf 9150562459341049888920) (lf 3326211)) (node (lf 121506572230805) (lf 69823350956063) (lf 105785658223678075989245982) (lf 3342703)) (node (lf 8265006124671624773776) (lf 114912455614661) (lf 1925227) (lf 117658213859356))) (node (node (node (lf 1302663) (lf 14227767375) (lf 1302663) (lf 1302663)) (lf 1433647) (lf 50583239802900) (lf 8187953202)) (node (lf 2080563219) (lf 136902151184565) (lf 53332555817045) (lf 3277079)) (node (lf 3468267126628559306774) (lf 864796144299262110) (lf 53332689952801) (lf 12886007872)) (node (lf 2751766563) (lf 1794253) (lf 8389501035) (lf 123156577386536)))) (node (node (node (node (lf 2483200005) (lf 105565599039546) (lf 2483200005) (lf 2483200005)) (lf 56628003282983) (lf 15906611405) (lf 69826572574823)) (node (node (lf 11879456905) (lf 138552693194836) (lf 11879456905) (lf 11879456905)) (lf 62126769446959) (lf 999917878962077846) (lf 68727664902236)) (node (lf 119309428072601) (lf 4362559541) (lf 139103322218715) (lf 3227973)) (node (lf 35736342732817) (lf 46734143692805) (lf 884804) (lf 17046683655))) (node (node (node (lf 40133852209157) (lf 13893107776) (lf 40133852209157) (lf 40133852209157)) (lf 22542538801160) (lf 53331750395921) (lf 140203773485231)) (node (node (lf 29138736029715) (lf 139653412798566) (lf 29138736029715) (lf 29138736029715)) (lf 132503030800529) (lf 136904298930389) (lf 17114710206)) (node (lf 1286173) (lf 434205) (lf 9298154428528259072156) (lf 3195229)) (node (lf 88521223381137) (lf 1035941177416278150) (lf 136904835915977) (lf 136349643374616))) (node (node (node (lf 1946263557) (lf 16912449603) (lf 1946263557) (lf 1946263557)) (lf 102816082649251) (lf 8855378520966094717072) (lf 132507192074417)) (node (lf 117108525703317) (lf 12148048020) (lf 6376104027) (lf 3227913)) (node (lf 990879889489084556) (lf 69823216705583) (lf 123710025162911) (lf 3277179)) (node (lf 2617548835) (lf 128107668971721) (lf 549499634927362090) (lf 136349911810076))) (node (node (node (lf 1695919) (lf 15033172047) (lf 1695919) (lf 1695919)) (lf 7449468971) (lf 120960776315076) (lf 16712007864)) (node (lf 118208171548823) (lf 106115288604825) (lf 51133398294557) (lf 3277083)) (node (lf 14966595743) (lf 4362592289) (lf 53332622934048) (lf 1695751)) (node (lf 3557105701) (lf 1925339) (lf 8389533805) (lf 138549740404776)))) (node (node (node (node (lf 1105927) (lf 13893058618) (lf 1105927) (lf 1105927)) (lf 88859811084653856798556166) (lf 663631) (lf 61030076833839)) (node (node (lf 14027202705) (lf 131955757547606) (lf 14027202705) (lf 14027202705)) (lf 4362477585) (lf 122060220711062) (lf 16980476124)) (node (lf 7969822186296669536392) (lf 483381) (lf 139103053766813) (lf 3162443)) (node (lf 53328528744465) (lf 5704818693) (lf 7248314404) (lf 98966247473176))) (node (node (node (lf 40134926016521) (lf 126456722931776) (lf 40134926016521) (lf 40134926016521)) (lf 128104984289417) (lf 62128917192721) (lf 9372022478413690945710)) (node (node (lf 15944596496389) (lf 138555109113976) (lf 15944596496389) (lf 15944596496389)) (lf 483379) (lf 136903762026649) (lf 3162371)) (node (lf 2214830101) (lf 11658900736126495391772) (lf 53332690034719) (lf 3211615)) (node (lf 123705863938193) (lf 40136939708425) (lf 136905372803241) (lf 98966515908636))) (node (node (node (lf 253969) (lf 116561655005256) (lf 253969) (lf 253969)) (lf 352293) (lf 5704933395) (lf 1085498367919587536)) (node (lf 116558702772373) (lf 4228177943) (lf 8255168603) (lf 3244303)) (node (lf 2214846487) (lf 96114251527134608856825886) (lf 140202699579551) (lf 10470088732)) (node (lf 11476967587) (lf 8560262138234951729288) (lf 1958123) (lf 102265856147496))) (node (node (node (lf 5435957261) (lf 16107044943) (lf 5435957261) (lf 5435957261)) (lf 12819243183) (lf 120960574849172) (lf 136904768684216)) (node (lf 18143619768341) (lf 864792845361676440) (lf 53332555767837) (lf 3211559)) (node (lf 12819095703) (lf 869299194036617376) (lf 123710025212113) (lf 14228185172)) (node (lf 3557105701) (lf 6241787981) (lf 893005) (lf 12080144436)))) (node (node (node (node (lf 581639) (lf 126456320278586) (lf 581639) (lf 581639)) (lf 783718705347707014) (lf 1712335) (lf 110621361578709332567638062)) (node (node (lf 3422724115) (lf 126458870415456) (lf 3422724115) (lf 3422724115)) (lf 62126769446953) (lf 119311441764505) (lf 69827243663423)) (node (lf 32437539397651) (lf 1024059) (lf 139103322218701) (lf 3342667)) (node (lf 87046200935750735069642768) (lf 14228750533) (lf 7382818854) (lf 109961363914776))) (node (node (node (lf 79791760605864921497911300) (lf 139650862661696) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560081976655523119240) (lf 132505178579145) (lf 62129856716849)) (node (lf 46730922074117) (lf 3959840787) (lf 136903761928345) (lf 3227907)) (node (lf 3394345040695296950284) (lf 4362592303) (lf 69825364451415) (lf 3211631)) (node (lf 123708011454617) (lf 360328107062231048) (lf 1117024664621465768) (lf 109961632350236))) (node (node (node (lf 1187975) (lf 131954818023496) (lf 1187975) (lf 1187975)) (lf 303117) (lf 1744981) (lf 1085497268139327664)) (node (lf 17044108140563) (lf 4161060886) (lf 14832853147) (lf 3195157)) (node (lf 6375596059) (lf 140200686117039) (lf 9371950412022486253726) (lf 12080701492)) (node (lf 1400995) (lf 876621) (lf 7584194667) (lf 11274936360))) (node (node (node (lf 3288604689) (lf 16913129596) (lf 3288604689) (lf 3288604689)) (lf 12819226791) (lf 52232641372183) (lf 8523833451)) (node (lf 17593863946260) (lf 1531963) (lf 68725718556749) (lf 3195197)) (node (lf 18144022470681) (lf 869299194036617376) (lf 1013431976714698912) (lf 15033491552)) (node (lf 3557072901) (lf 7315628109) (lf 138554573168874) (lf 116560312827956))))))
set_option maxRecDepth 524288 in
private def p2222193 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x169a566c14b0822014a565c2b514012b2626f8308958f0ce4544879112ee209a562c33906f92b0e01180210eae26dc3a94ac18b56189c32e4abf83ee1642297c12f0a5d2af6177838095770ce4183446188c2165255cc4250842169a55bc783000d2ad632e865f081e17441f84ab382ee01c2558c4dd09192abe204840507a125ce1bd838102ee25ca556c25106192aae01280270b4d2aa61ae830906fa049c4f94aa78a9a1232552c0c5147d2a8e15589729543010404c48d987d2236254fc425083e197254ec1fb0b212a6e33084649533114c2424a9788621922115c02904552a5606e84909527008c01384968ec71d8c0384a9181ba14c42484a8f8bb2094a546c38d0b292a2e22c853309012a2633c86a88d6f1d2c35b80028e1f1d243874a87818203140ce46cf8e921b3a542c0e509052a0e2fe86908cef16dc33b4a8185c60b1a38fc71f07c529fe2da898694fb26544134a7b85e219da53cc2b505b929de24d847294eb10cc1e14a73815604121ebc04707ad29c627a846694df16d4536c4b90ce929ae330846694d3038c07088e294cf07dc4bd4a65871a163a51cc0391471298e161866508cd2986298849694bf128c3384a5d81ca0b6a52dc35b060b049c1824a598746168252bc18d0ae51b5636a805c94ab0e8c2ce4a5385e623ba528c2f511dd293e06982ca949b11dc1c483c0949705d40964a498b5e19b2523c4b90ce1291625f867094870174390874b0da52906173866e947f114c2334a3d85c60b2251dc0bb143528e621883c4946f10c42b9471b8e360f8a51ac29f146700e41194a3188a61192517c56501fd28b61c685969457066407f4a29818a289e27b8a20944b17b42c84a23871a2582510c38d08d5287e1798a1d895619c250dc18d143300e40824a17897a19c250ac0c108d1284e1418376942306c434b841302a5283e2dc865e941b07c4119471d8e661b161f186c50e39282e06e8980941308341a482d8940f08442d04a0580720402484c1ab1211280e21883c29403084416c48fb86f20e041b088fa93ff006c00e82dc93fb084411649fb842208ba4fcc51308ed27de26f812a8d730204116823304e2017436986b90de21c840cf803908711c1e36c87430e0d0a9e153807093eb161c00349f385620aa403849f186be1aba4f7c5fb0bfa0fc24f6c3ab0919024e049827900e11c5e35c871707c527ae30785390d5527a615189e7886e19224f2c5d10c6a0a0413e83068397183c46441c5838a01840e549e380f601e41b949e18b92163a4efc17509c2156a4eec4530905276e33186a893b318ac153865c93af0d3416d49d5837e0e024dbc4bb136d2336466830693a7183c32049d18bba1a624e7c0d70595273617885bb0cdd272e291879293931c641f149c781a6265a4a8c76712a127162d9883693870c4441249c1865622924dfc2e9059526f61b1836500e126ee2a686b09373033c4cb49b78366044a4bbc35912ed26d629c86a8936705a44c9c309061a05b44c949b185d226be06682ca935b139434a496985ea25a24d5c32b0fdd26a60678112934f16d433649a58a461a524d1c8d5059d26863bb8950933f26241cf48d38b76234a4cec43d0b05266e1af836100e1075612181d50489266625b80cf022d265e2948472932b0ce4184499384f601c24c8c4bf131f0bcc338498d8bba262e27286909313102c2048690930f12e433649858c4e1aba4c1c00b001a16524c0c3ab092525f64be896492ff0b8c48cc753123125f61ec83d7073611424bdc2b5058525e60df84bd023125de1ad807092eb107c21083d892e70a94038497184020b224b7c35d061125b619a896b863a20924a8c8d512a125a625f89678b7619ca4b2c3d907ae100c1cf496381b6044a4b0c45308d11bae3a686ea92bf1e1c003495d8ece23524adc789000d2566272847292af1d7c003495589ca11ba4a9c4f708d5254617482c8929f0ba417787f4929b0b94164494b897e19da4a4c2f505d220224a3c2f505de20ea4a2c77710d201c24a1c767000d25063b1800688f3034423c493f855a090a49ec2e505d21f6249dc2ed0ce124e60ba812a926f10241ce4935893a19c2499c00712630764164492f869a1aa2308c6110c1224b602e83e30daa24ae3a6871892530e2423a49278a3a11ca492c5290d29248e19c85310d61248628d8472923f12dc339491d81a20b2a48dc4f7032615ba48cc8d50591245e183891583be001a489c17101e1244609484e2921f14e42b7490d8a521a62485c5dd0d2524260de8070920f0bcc337490580ba00fc369874b0d95240e09383089203034c16748ff89ca1a3a36ec7150d93017436486dc91fb13f42b748fb836a01c247cc7dd11ef0bc447248f581560b2a479c5f50b2123c62db88ea91df12dc33848ed889615fa475c2eb0cdd23a60f9859091cf07642c548e58b6e19ba471c00300ba1aec3a686d48d83000c35fc6c10d7d2386289852507e1237e24b80dd05b5237605582ce91b7000c1f186bf0e921c6a46cc3ef0a5d1b1e00186c90d8d069e0db81a700e1235e31586ae91ab080400348d385d619ca468c8131032233e1c68464919b075c00348cb8daa1af635e86bb0412000a464c2110b3d231e0728484918b145c29583f091870854308859e918303ac29d8341117f120c33282da917b10b445dc4fb0ae5) (ReplayFast.packedGroup 6 0x58407f4c11832a0412607c12f01ad2e1e3248b87086e1b52606c2bf1255302e5ea84670a0f2f9c2834c09845a002c118460d8d761b0436a860d0e35301e11980fd06e5301601c822e98070adc5e64c0189ce15ba5ffc01b0032040a5fec23317f707841674bf9882e10743234bf787ee0fd423546218e8a18825fac29f06e52fce0cc8bec97e3092c3634bef857a199a5f6c417083615c25f5c02d002608ca5f4c42d09e615aa5f3c46707f611a2283c6c50e66141a396cbd50da61b6439687390a86114c4b0846707f6141a5f2c73717c12f8e2f2872884df1a0c5e7834d140209ba5f0c683069a29743548bdf97aa150a5eec387070611a25edc7370a850d463418bd106a203fa5ecc29d032a0dca5ebc18302c603fa5eac455099e119a26cc45509ce14d426d40a389b2028a1a8c68302c60d425e9c92b0d812f460ac815b0d511afe37881a08147028c35f4bcf883a106c3524bcd870e199a5e5c6830a7a0d425e4c4610ccd2e1e3248643085a2e1a1a7c683069e2f1e30986a6978b079c0fc892b0d752f0e34a87ee97831f841f84bbf87a202440244bbd8bd61c6a5ddc1ff0b292ee621d8570976f183c3524bb5861e20ea31fc5710c7e1aaa5d9c5df0b212ec622a84e708cd2ebe32385670d550d461a886a8975b161c4ad4bab8c0e1aba5d4c82f07e12e9e2298b92974b006c00c8100969b2d3407f4ba3868a0d1c361471788761c5c3904ba18bba23a25cfc7fd07e12e761c683c4973706640c587c897330a7c5cbc19906e52e562188646972702ec27b846697231a0c4da4b8f93a216425c6c68317092e2e2f685969713139c279871e970f182c3944b858c1e1a9a5c1c6c317031c4c1d34b7f8b6a2d925beca8d10c52dee06082c296f307dc5464b778a6a14f44964b758066065c0824b73820a03fc0198a6896e3092c0e94b6f88ae03840544b6d88ae119a5b5c30f10492da6251866c96cf17b45164b65894e19b25b1c8ad16c3161c55a426f8d061a9c181826f0b9a2d7e02e87450c392d763d5858713912d6e216892c96b316a43374b5783c20b225aac3af0b0e1cba5a9c1e111b92d3e1a682b7169e275a5a8c89b094e218a5a7cb4705b12d36548856e940700e45014b4b863a1e4a5a3c20d168d2d2619c86b0924729744918b14968f08245344b4590162d0e1738670968307cc4fe4b3f8d2a209259ec2950c912cee10481e3045d1b7620c86dd07512ce60f98a24966f0a643244b358bba1642599c32906221ee2598c5a90cd92cbe03082b2965b07cc1194b2b863a1f12471c7df0fb6238a0b8c17101e52ca6424886f0efa238a3a1c6c90e791cae395874311c52c9e2068476860b25dc1828070964b07dc3da4b23856a0b6a590c2b505b11ae60ac86b89367019c4d94b1f8efe001a55ac78d000d27263a980068eef1ddc00347738ef6001a3abc757000d1d3e3c880068e9b1d6c003474b8eda001a3a4c77307e11d0e3b880068e77005c003472f804e001a395c769000d0ec621083b0875b10841d643af88420eba384c773000d0ea620c83a8874f10641d343a588320e921d4c38507510e9e1c283a6874b0e141d247038e121c0a37ec7090df91bd638486f48dd31c2437446d18e121b4202ec73b00b9000e3a1800288bb1d2422e46f98e921be2370c7490dc11c4e3a487128e531d344e446bb8e9a1aea386c74d0e5d1bfe3a6870c8dbf1d3437f46db8e9a1b7a369c74b0da51a263a7868888bb1ca422e46d78e56117202ec6db00b91b4e369805c8d871b5c02e40038d86000a35cc4170d7125ce0118972953f2a7c55a4a69803629a238cc41d0e31279621289e4936701b44d9490580322412508c52b1421275e15b89d692f30bcc4bc4217803a085a22ec38708b9187e20e861e8877105c21d461d883a1872310c41d0c41151e20d85468a87106c2a14545883615121ccc383073100fe00c803e807b006401e403b803200ea1d4c01f07510e9e00f83a6874b007c1d24439882e10e2076c01b01d92b5620f8ad481271094049404b8042012a024c0210091113e20f844e889b107c2264451883e1142079c02301e503c601180f08c671094319421f804a087a110c0250441156e211855a8c6b109431a455f8846157a2acc4230ab11576211855c8c6f109431b4a8f84fa2a3a58ec14713ed277e21189de9227008c4894b1b888e01c258cc42308422c5e24b886c962b114c54243d787560f5a36cc6d900b9232e10688ca9257115c33343e38a860f8c49587368d771aec0014b13871a0f02588c0dd09252c3e055897a961b13d434746ed8a9a111425085788ca315442bf86510d651afe09180030d7e1bb238cc3e30c3a1c643a6873e96170fa41294b098a621232583c4dd0d611d8e40b8762960b011c08d4b038c4a1aba580c6790d1d2bfe0608a6295fb17443574afb82560c2257cc35d0d652bde0f0859095eb0d741834af38a8214fc49648cb91960172578c5dd14c92bbe230846495db14c430386b495d7181c32046f18de20172574c56b076a1202573c77b0a62123a0cec05d033a1bc6369874b0de12b96031806106d52b8e31686ae95c3181c3234adf86660c6c3dc4add8c1e167a24ac3ab09292b6e211841f0b012b6633c85e90d1d1c1e1ab870700b91b663a186d895af11fc2d04ad5880a1142569c0c114cd2b461038acf8c0e)) (q (ReplayFast.packedGroup 6 0x190a670c5130d29336e2598a4899ab1a4c2e98639198b1804659c40f0d2923866628cd50f3232cc41088e1103e16c42d787d710262cfe14a899783e628ca470ccb31042238463c87d691c3265c66d86930bba32cc4108cc5167e20742dd88130862274c41386950a2623842e886ad0d5e0d842ac4cdb932e2cfc66a8cc519b61f5c2dd82f1098619c266fc0c119bb26b451f4cdb998a2cfc4cb8cd51966336c40985af103e31e44104cdb90320ecc1c684c3191633665a187f29967265c40d8cd50f3233142db85b50b521f5c409881f00720e8c6598b131031335e485859099ab263c25b8819097e265c40d89ad1975334e1c68431077b0e8c1de4cd18cc231a24cbc997143e1e624cbccc5132e1f5c2dd82f1102624d46618818999f17742c74ccd8176289a665c1b5198f0aac1c04997932e1fcc1738671126a129c40c8813198e332634a84e51441331e17388f4932f299c05580b901821ee440c849d132d331652087f30cda19bc17887d7198a206c253849d10262de440c4cc58cde0bc43eb82f30f3219b452087f301ca2b4c40c84b3102600e40808695096e14a43cc80b90f7132f6178866e967f2cfc40c8cbd0972204c661c90b14c932f63388cbd167e2064179879905e21f5c1738ad30fe52cfe28d868b167d3306257866c997f0a445a04cbd8d2a203c2918b329977114c22f88d0997312f43364cb7895e19c265ac4f70862064c2b94cb38d2617ec47086949963084416e4caf918629a2470c81711c132b60c680fe99570e8c5034ca985da285a653c5d10d2532961008940926f24dc2394ca393120e72635cc6b0d59328628d8694862b0c9c18a87f2993f12742464c9d83fe0b0a64cc00b05850a9e15782a696a319b42d485b5075d258605d8b5112c21fbc2dd88631446226c52f82eb05e2326264ac4a30919323e15a834305b532362518aa68c7718ec1de4b4587120f4a4b0cb51168a22b42d78863071a322c05d8c6512c220f4646889a968b088c64788b316a202ec2cc85c10972325441e8a6716893236646880a992b0ecc64a8397017621f4427818b1936079c4618b7299370a7c4fe4c999016325e192883c992b21f442780bb042211ac4b0850109de167c2d0860919270e94648c7130e35323e5a880bb0b6e16d43f7886300720e34645880b02023194072883d113632361738a5e991707dc2ca4b51914a2d440c684f701762e4c2298b4d11352d4645284f701762d42644c16b01e12d4651f8a2116a1321e22283da990b0e742374b1b8afa160c2a88b1a990714342a5857c990300b405b810498ff198c3534c7d8bca23a263dc45908b6236a63cc1f3052a27f263bc2b905761aea63ac3990dfe1b32639c0e505bd31c62f48a648c5f18bc3574c1f8422167c3038c1f05b131be33c8c6d86861aa2635c6070b3931a629c86a498cf111425c858298cb02ec0c58a188c2319243218437085a1842631c34d172131863fc85af1009317e15b8c5d869a28021a5c57f079e15f21a4c34b06921b0a62dc4450942160a62cc3310fe503e607c8c578bea23a262ac15702c615ba629c27304da08b2504c2b71411314631286ac989f07842ca4c4d97f61652624c2d7046131063948c1b178e24b261ecbd11823038c07f4bf1872e07e42ca4beb862a0c6c3fa4be588aa11925f0c6190d4d2f1614186429787061407181028e3b1c742824b4f882e106c2b54651870e0e0c232435195ee0b3a137cba517ba24b207cc0f91785089e4f18c10824718242ce40f98d2a1ec44478825188230fc07c822706a2048a113c6830c7221f4427878b015602ec05880bf0fa2053408e82b7069a2d3c1818a010d4e01645f885cd0e8e1872091c6830c7221f4427878b056e0d344eb86a905b203842988209024600cc5ba8105114a2f9403f80810afe1aec5f58445078a218a091c2b7069a0b6410682090d061aa45ea89d701c209bc53486d50db200b43758739020a048c0c68be081f320f43d8878d10fe21f442780f900ae05544f98c4906fa02fc19c82b7189503e645c883d0f1a21fc43e884f0f16089c05880bf056e194445280f900e600cc0cb899b02060df4072828313e6226c118855704221acc31388ac81f30adc625833906920df4361828301f21b02113c227117123b65e98a0d0d81089e41e887d109e1e2c15b8651114a2ec45ba8bc505060df419c82d905b609a411380e10daa1b2408286eb187a06340918255060519463c6887f0ca20ce44cd8a5d11da153444d465186fa19444f94bc58f16213c43e8b7517892f4e0f1820904592f1615b8a0d18960d2436186d50d9230f45e2822d04122f4a625c2d9168e0b6a624c0e301fe056415b82da97fb00e45fe4c47832a1b0a622c71318870e942d04c418d2a270a61fcb39116528360168a0c987b1984342868717ce1c7a61dc233039e08c261cc36d05f930de1a686a6986b038c15b834b05b5037e05880df01fd17ae2f585df0b1a1c7c3638457016211a2521c6430c9209cc52184389867162455a4c3190fe0fc2617c0ab16e930b643483f098570a4c1194c29975217f441c4be38daa2f8c4744c27806606240824c2590f20fc2611c4450afd3086141837c983f0ce43574c1d983629a436a853d030a059a60dc35506a61b5207cc20905720b7407c82309833177455f4c1783ce164260ac1851827) (ReplayFast.packedGroup 6 0x28026fdc66d0b6a16a41d78dfb101619c41768d089bf719b42d488ad0b6e1fbc6fd80dd1bff0ad46584dfd9a6616526fdc9a71bae124a6fccb530b29375e59883ae9a0b12f417a867694870074521448b80c6122a649c03319b1302e5ee8c0a971707cc5c54a75806a29d25b7c385192518160588b6e8bff17fc1f48604988314e46824bf9979e3102521cbf914851cb620d872c8917009c245461197f21842605c41b1815183620e860c9aa70ad45bd4d258032354a674c3831bad326620e8d2496b7105c5ad48cb803a232a5bbc38719d12c6e0638c9895e7106c579473b95b62c6a395c73b0e5525f620d8b7692eb25d44be4c938836324a35bc3830d6d31ee1c38c7a91c71d644714c678b6a319a5a8c02716a12dbe15d8b6e89b31a0426c46dd803e1b724d9c061136537de06987769beb03344e44df3902e0fc243dc87b07e1340e0138d028763009c1d843af804e0eba411c7611045048e22a84570d8e1c5438f83a50245354e019802d1aa51a1e34386669be305ac0794cad81ca32b26f7c2111ab537b6030804101e604625ddc391177537ae44183f09bd31fe468a880091b325c43a7448b8c660ebc22385810af206dc46c4489891612241e94de786b20c340eb82529bcb0aac6cd48ab975a22aa649c5390a6a324a144c5ed0512190a6f1c67909f213a469286a49bc3008c01384928b1b07b42c643ad804e0eb26efc37906f60a946b64ddd8866066c2b94ddb886615c26ecc4330789375e1c5839111b5375629c89b50cc212026e9c6790d49368632f8da10cb9374610985a08c13182412685ce9b9f0e041bc835f1ad937363568281194e18ca6e5c971156937262d286ac9b8f1abc6e2c6ad02f6156249bc93708e9370e0f082cc9b830c7c18b880a9b7f0d1430d86a69b7b19e45c24dbb81560b326dcc201139136de4ae82c89b6716ec6d94db592e22c7a6d9c4b914f536c610087729b5f08043a74dad8402257a6d5c201163d36a614c88309b4f080455a48d786be235a6d2cc1b0daa368e29e86a89b43174431b4d9f873e0f426cec0470489366e02282449b33033c25a84709b2f012c08c4d958a0628fa64bc333192d364e3e183f09b23126428d8c8493df21ec4f74d8f8b660eac2d34d8d80da01bc1b54d8b8842108c24b4d89800e1dcc3978023092d361e21284230d5926464c882dc8bd729ac347458d8b1a17ac22a84689b0b13ac29a856e9b071c6c36b8d818cfe199a6bfc4310ad5333e66786989afb349c2ca4d7b8bda2a72494c4eb0a6a15aa385c9290b291ade35b870b073127c62f485908c6318c44f84d79840e08fa0b5c11b02d6045a6bbc1ed0d8135d60fb85969ae714ac5414d718c4e35926b6c1b51ad935be15682e3047935b60d280709ad7126c2464acd959a05326b4c5fb0d25359e03d807d0c912af60d88abc9acb15343564d638c4e1ab40bd86ae997701f403c8570994b198c52e48e1817628fa3b0ccbb11c220943b087d705e20cc43f98ca5059135860dc83809a5f02f405786ba9a27038c0ac81028a8b1cdc2a24cd9832e040a40fc4e51a4d1d863b0881e9323089408048138a3a06e4237858308060e723b0cd2f101e2384412899110261d8425c881d09662064253881b1a461fcc1738d12902734bc4078cd911c220944098d2b1041204e15a82111322204c40d8d5f81ca0b72409cb7f0ec334bc4078991102600e43b0867105ce1fcc0fb89fa8ec3264410888131ab6206c24e84a30ec1357617382c89ab703941d184850cca0b726acc5a91aa1355e22988c69aab13d42b74d5398ee1b52633c4b9088a0f64024808d011e319c2c084dd153d354631389850b4e161c13f821e9a9f03946a6c21105bd23463328484902b12746844761903a2384412881909ea26441d987611022205451088d114ca02fc058845508c217cc6a5c5e303ce236a686c0e507462a6240fcd0d103d35260808d47816202fc35d4d459892040a6a1c0ad0d81350606989269a7f00e41184d3d87ea24b269dc663140134e606784709323264465dcd2f101d26463cc8cbb1322204a69bc2f50ce134d62d8867299771e64470882519760bcc1768315101d34ce10889fb076e168265dc7991976287440d4d31867205f41bb4d2f91c20cac4124cbb8ce212f440e84b71032238441283b3197531ae2988c6a997713d465d4d2d8966269a695c5e9157d34a61a283471259349e1c484769a4b184c305892c9a47114c0608a709a4310c44e94d1f831a23f268ec5b10b4d259e25389669a37078451a4d1987460f0a68bc5a90ce534563078a549a27114c56987f311ea29c2688c1990205172e2e586669a1f03441664d0d8b0e2502685c4310ae13426249848d02f203c2683c60f0b3934161b986ab136a061c0cd86130c161a044968b8716b60ffc2b54d038762129c1d74d0185460dca67ac67f19e933fe38a87130d922e8c30986aa99fb114c2404cfb93b60b625dec345051e0dca2efc5df177933e64c6864899ef183c5c286ab0cfe2dda67ac68112592d162ca8029168933ce54a82da99e303742474cef8a2611ca676c6810d492d6e21b8b5a99ab039452e8665090509e632f865704f218da470ccd51042238440788170d261a542fd85fd07e2145c5994ceb8742121a674c66518950ef61c683bc99cf16c43374ce58d5a14c42b84ce38bda))) (q (q (ReplayFast.packedGroup 6 0x2bcc63689dd0d0239322e2c21f03ca0a7c111863903c208b410385c515711c260be821f06da088c17e80f9060e0b240eb870895b7087c1b6822303ca2e4425087a305fa2e2c42a4a4787d60fb41f284e50a46364c09b818b147e39ac3d14a458cc22eda43cc539123510860ec8202843f396410f842110e1087e522882f1cb20d0c0f283e507d60fb410f8d93193e1ff465487a303162fd210fc21f10e23964210ca45105e0d0c210886d03ca0a7c421876f082a3102210c1e5148a20bc211842510f212ac3d18e7d1731087e2108423043e3254436421f993e1ff452382ed0f46291472c882f04462b6c25c866b10aa087c6f7887495b707941a1829f083e108c2c0817d06e5291e522882f193e1ff456d81b30f46346c523885495b7327c3fe8a45105e2b6c25c84bd10aa1e8c68dc1e51717346c1644a45993e1ff411181e50c720fac037806507da0f941738b8b148a364c1598d60948b29143d18c9f0ffa0b9c5c58a5f10da34bc43480e50176281452287a31a5e21a405d8c9f0ffa0b9c5c58a5f10da107c2118855097215e42728a3e9a5f327c3fe82e7196e2e2e52287a3193e1ff4173822303ca18e4037806d00ca21c472c8b8b10da39dc4348a4f03860acc1c04b8b81e2291664f87fd05ce2e2c522885497172e2c529886897172e2c0f24c9f9cb23a444178c9f0f46287c43681e51d1a21c41798e9d10aa252c2d781cb10e9327e74b8e591ce6327c43884b9095e3a6264fc35506a6327c01c8855094e12cc4368e7710d1327e15a88430ede105464f80e505ba08246974c9f8842108c64f886c9d333a644344e9f85060de2739c2b50842108c246886d1d3e39ca750c0ab02013a7e0728cb09d2f10842118e97091a10842118e97193f327c43484a71d332de442a4e9790da3a5c4388e990f463a4441782f31cb23a7442a894b0b5e2b2c43a4e9d85e614e40f2843111de21a42b584e509ea3a6e34a887e9d3338ec4364e9790da3a444178e8d1c761e8a74acc190d253a4611183eb07da0f9472c8e9110ea087c2d7885503ee0c9c192887f1b26249434988691d2717745164e9186862b2a747c65b050627f2746c4bd1cf53a2e22985391d130e8c2404e85819a0b3a735cb9110d921e62108423091907960f28e6b10f2107c21286569cfb0ce41a186b31105399e52e88df10d9399623185949cc70dbc35441e583ca21fc73586929c1701bc03683ed060e0c241298b1d03ae0b3a6a2c03d0d9e1b0a617c49909192e462108423094a12325bac19b0d9107961958e6b10f2107c212882f03ca1f84156865a9503078454041e5905e39ac0f288711cfa17d46c38e67110507967358e7d105e0fac1f683e5162e37cc73188830cf22e4474287a31d0e0394417887907da0fac1f28b171be6398c44186791d0a1e8c743886d03ca1a9c46f8b210ffa2dd430d826d10ea08c42d5803910a92dd60718843082a349411781e103e20b3c6178e8883cb3a143d183ed07d60f9458b8df311e620bc73188830cf23a1c169835301c2210c3b7841503c207c47448b75032e00cc0558d45010615cc16784e909f213d43fe81e51c163992744c843082a079c5344e8790861dbc20a82dd05be324c1a983551b4a349463b822f001e0402742c82f06621ff417283eb07da0f944d783351b253a0e19887fc9d0311f42d04b91842239ca078c42100da108c078849691bf108421188de962f39642108423069a275c5c88b169cff18543944e7d8d2621fa57fc98b15fd34c629c89b51a6215ba735cba11cd538e628d8e38962f037458b4e39883e108c2bc857f093212c40be886d1c721e8a73dc1bf15b5087e0378ab90b0e087a73cc1f7045d39de29c8b149ceb02ec5114e7390ea161c3844e7181360b72735ce6b0fc139b615a834305b139ae73583ed07ca180a735ce6b1cda205c7388311105d39c640b83170ffa39be72e87089cdb177454e87fd061a39b410087089cdb01b41678b1d0d2939ae03783ed1cd3077c1294e678cf20fac1f6841f08460f94347833509ca364c0dc857e9ccb000c6c14e638846109457c4e618576038416e4e5f8372148c2bf4e5d85c625c272dc5171221396621284230d5a220a6efcddf0c7232cc34985890c01377e72a8d7b1015332e66589771bbd395e25c84a30759395617589709ca70e842d04e51819a0b1a2bac5750d59393e05585ea9c9b055c4964a9195221aa2725c0c10f5d2ebe5d783729c93026c4654e478fd607dc4034e4587b60f4c2d783b09c87201c14f87d49c831f9c14f88a09c7f19e44da4e3d900e38ee15a8a5c9c7303947064e37907220ac41f8d15106d38c63ee87e51c621fa271ac4ab097e0eb2719c2eb19cd32ce65986929c631fac68a87f09a5f324c0808d2f0da916360608c9d0b1a0b0a717c0b116d92e2e1c68b8a9c5b100c2384e2b96de1672714c65d080e1962713c129029d38962fd86969c4718943594e2185ca0b2a70fc6a904ea1a9270ec05d0e89386e1c0837b0562266a70cc2f11c29385e53782f318cd375e24e88151a5a375a70ac2ad0701384e09483089c2317541834e0f8a2e1a52559c02107020dec13b808f1565383601c81029c1707d40f286c09c13169c2c38631043d1bc601e86d10e29067e378819e9c0f2de44054aa79b922a9a702c291165925864b087d09c07297444d4e0193b6) (ReplayFast.packedGroup 6 0xca43db4ed38a2e0532096c12d02e6052a768c757065a2ad2767c4f715493b362c389569bb706446ed47358e6a1d1c28483e10c393b2e29c8cfc970710645c14ec9870a37544234c918a7226d46ea8a310ad619fc34083a707ea3242763ce9b0d293b163fc8193101a1fec3fb875d09ee37742b7853d1d7e3b0e27b8a2715de02cc0618ec183ce1b0275fc6c317460a2c1b94e9b8a263a6a75ec5851bd53aee2ad84969d730c8c195880a90ab21543ea4eb786463ad618887f295df0e345778a2096d7061c2b74315862a2dac4054eb3923a2232758c06102da012c0884eaf865a2292756c3250f893aae70f87190d493aa63fc880b16b2390c403843119f215aa749c8310a7220ac5ac8839086207dc2b584e51d261a6274cc5170a563a62753c20112b53a9628a8527173d3a8e4b8895a9d233a443584e9d8a5601440a94e9b8a4a3a662c283f09d2f155c3594e918aae01c2746c1bb035201c2743c42707893a0e2a986ac9cfb127c4dc41af835e01c269cc5291a7139ee2c4887a9ce7195c04bc0970cb139be28c887a954f128c2a68aa716d12bb619c8aec9cd7010c0384b95853e2e52733c2f51a69397e28b8dea959f081c1d08ace9cb320dc726c587128538e6191883e97d706e43e749d993b201c25b5c2c116d62fac193880e96d72dac41e4e1b9c360c9418787b89037226c18d881a9c5b20c4193888e9c37203c18c87ba9c17154c1f84df38a4a21d26f3caab13e9373e22f81ed043d36461e88d8d87360fc26c5ce2d0b05267628c84ad1339361e18c87d09adb10ec2b5487f90fe1a526b0c4a113d934be2a684969a372264617c54d185d332e31385ab0cad30a641c85fb1851328e4d6856e8917122c0384c9f90ca16ec3f84c97910e148c3e24c958a2e0fc261bcea108e92ede06a84749723144c43a4b8b8a3621d2462c73d0a8d019603288c4963301946654ab380ca2aca551c06515452be60328dce95b7019470d4ac780ca35b2153c065054d0c16032830487e301941f849bd80ca26f24cdc065133525ce0328972955301945544ab980ca2b1a4f9c06513e52426032890891f7019447d499380ca264a4bbc06512ed01c60328070834f01940d34a1597d620f24eac331117104b60a5815309be04b24c4c323066220f246fcc970fa20c9c3dd4883862e208a409c81301aa24da43fc5130a4a21ea43acca308dd21c62c3877690db0c9c44d48698122025c1214855864e1fba421c31b10451dbe28d876f08dd20be34a88ac902f144448847fd8b6a19d23f0c9a50f891f0e44287a396f221623b7c9891b2110962c38b1e88470c943e3441f916e2294251889a882b37ec45943f78b0a22b21f6c88d0f9e14a445b43eb8ade0fdc2b843e58b92164210fc88f0fa2149c28a8c3083db14a428985251b2507961c68a1481e312ac246406f8d0630da032c06501e23a6a032c1ed0ffa01bc41780650622205a032c82f03ca0a64078887f00ca382c19c837306521f0c2918871033226c43d141ed80de0c8c417406f9cb201bc0f6886d07ca1ff419c8425164507b603781ed0672087c3d180e516460faa10fc0f110fe108c20f8e5f0f860f9473d821f0ffa12c4272886883db0794037833901e221fc03288430ede21c44da853913d6198433f86810d5621d4241861301d603a45ad856b09ca0f943fe8b21040e2ae42d9885513a21dbc20a85910b1e07b4674406f8fc2205c03783ed1cd20c1a434caa510d11f861f283170ff9109606e8d8a87d71ff41f2ce6f00c9087e20f8423037e15fa078c32b105e01947378e8280cb01943f0406d8712165a032cc5707d60fb421183e5084a087c4178adb0ffa019443888df1be62be444189d500da1e8c7338663136a21b4078806d87d601b41f682e5135e0b240958b179bce0c224eacadb0ffa0fb41f583e511be37cc10f882f00da0ce418489d50f460b944d7812a93ab0fb41f583e511be37cc19c830901ea244c4ea8b19162e0b7258cc3ed07d60f9446f8df306720c2407a8913043e20bc212842315f2220c1a9835503ca019443888430ede105410882d71926362c361886d0e2614e42418487074e116c2188039140a0f1400888ca962f039458c49d5843e20bc212842307da0fac1f288df1be62be4441806510e2198c16882d31d0d237e0328b1710e1019610f882f1b0e220c0328817056e2e441a681bf1cce1e8a032c87f15b61ff410f882f171621a434a84e507ca0fac1f68423083e397c6c9822300ca1e8c05d8a3f08ce21b470586650672237a032c1e50c7201bc03282e5056627525c8c69b043e20bc56d87fd05fe0adc1a68d8d1cce0dec17287a2971721fc20f84230a3615e42568e3910a904f6172891c826f04f409b856e95b70794523c1f714491c2630086988b8b06c41bb43e38a4627421cac67f0d020fe41f1421f86da21fc037806d06461ff46c3888306d2087c438834303ca0a7c421876f082a17144348bf50336061c5d78c410c26182c43686950daa237c272866513b631dc232839512f9171643881e507d60fb41f289251b26064c5fa421f8686087c0f2829f06da088c20f842303960dcc43a817d0e1221a428d857b096212b417e85c505911c261a181e5053e0dcc0be841f0846117c523857b15b621b438484bb10aa27440f2829f10861dbc20a86490c86020421586130c16)) (q (ReplayFast.packedGroup 6 0xd0c7648ad71dce230471f89b51baa276c355887d0cfe1a0443682d89d27127c718c32b113521b662087a3841a2d7c0cd8ee2821b2494084c10d021226bc7958802821b043425f84ab02121e8c3ec834310da1f743f283431c7e1fbc5ac87eb086238b629c89ad0ad521b63f28e3f1c621fba3d1c10d0956042409780f50f4620b43b28831106614e4436883d0cf213d477b486d821a12fc08487a309563dcc4158833106221b4745883690db3a4c41947a3897e12ac3d189af10da38b41a18efd1c7e202a3d1c4bf095626bc1a187a30eea2114433888510ae32ac4448b591882222a3d1c68b0f4614e419187f919563aa4402410d821226bc0868f5c9ee30d0c3f183b309521f9477c8c909ebb1f5419187d8821b04247ae810d1ee23dce4d787f49ee30d4c1aa88310eca20b409780f50ed612a441985391dea07dc7328a669deb15bc77a856a9ebb0d0c086c109135e0432423c0dd117d0436086882d10521fd44188acb0ed60ecc25488331d960e9c38887130e823d723b5c83116f220aa086c10d0b321dac1d984a9108e1ffc3ba884510ce221429c8c6d188219fc3408b2111823b84106886b83362d7a423c4a90ef30ecc2cc80f5192220044358779108e3dbe590820d04123dba3b5c76b1ebd3dbe0fb8a671e8602d4063829d053e0dc435d88cb1802369429e867f1dc11dae3b5812f01ea3bf43ae87f70ff23db640584f51ec53bf65bc8efc8ed703d466187f90ed621044298b23164207dc53386951e8602d406384e5053a31544654f6b935a3d8e1c68aef144211940f381f908ae381e00186e30191043608683b30952381c74c8edd11113d260cd86c919ea2e242b583f508c93a6676e8c909c0f3d2444a410d81ea130423d810d1e822222086c4c108f603d47a0880516f22172084c109106a043425f82ed1006221c42d87e7071a0c9c4528d758d2617746ba410d81ea0434084888705f2381c25488931ec61f9c41a877d10923a6445286791ed20d0c353860708a63dac1d08a9905aa199a7b5c34315ae227c3be88490b4e081c7b4c2cf03c23d9274cc4a91d32224a7b3c39314620ffc2cb4f6586860b647b289da9d331f9c74c88349da704a47694f6586860b6411686630b22165414e828b0d4e17241c98af29ec71f9c41a834315ae227c3be886f025e16ac72088a106e63a6445286790bd21a9c5e886490c263cfe040819e9d330d0c56b889f1d321a5256bc2111c022b5c6a64e0790b63d144434163868608445008e011a9a232415c82bb02c6186c07686e50dce3cfc35d4109821212ac25f82ed1c0e1fd4418882b16f21f62703ce070fc61f5419387ef19861f72718ce311ec31a5465986930a2e17ec5e04e079c0e3d7e19187fe9c0f0d0c3d18e0706461fe2703ce3f1986381a3d1c7a310013c6e03f8f1a9ebb14e44da89db0d5619fc34082d90e5208345f4861c9eb7054c34c841300a53d6616c82db01d2232a3c0c78108cd324623d8ec91d9626d420c83a70cfe1a04648871109e61ca2724c1f3151904260848e4905f13d5e14f8b5e9eab31dc16c4b5f98da276c355867f13fe10745af4f5383c23d461488f4386e608b411981870336083436186cf17e200f2724c10d059e161c10148738ca21aec63b845705b6026c2334781969e276c2b782d905b6061c0cd8e488213042423d853909820ecc7a18781109621cc3f4883711120d0c6368c911e9f3104331867f0d0213cc35582d91e9b083438c4f43821214e47a187d9106208442298e0113ba0b4c7a5c6670d3e167a7a1c1091df20d0c76e4ef98a721f8c1a18c6d0cc60b64765859b0d553b7629c8e0082130424087810d1e8620dc44a888909520d0c1d7885d071a3be423284e51dba05327a1cf431e9220ac25488329e9303d47a484a91e8e1f927a4c7dd1e8f0d0c7a04f4385f204347a18f4510613d0e7a187e31e8b0e346264f43868603d47a0c2111402353446485a10576276c00d841d0c360e1429e80ed0dca1b9c63b8f3f8db20a7460448d591aa3cf60238f3291ab034408b82cd0046235279dc1c7023136c60668db0948b29142414f398042045a79bcf1110093cd629883390d513cce06889369e63144c2928585173d3cbe3e587cd1a2a1efa796c53912363b62795c32310693ca665d82309e4f114c5748a309e4b0c8c4024ecd9d9a2012791c2931de13c8619388089e3f226c19687c69e3b0c244fb84729e37020c2b84f1983da1f12600c53518013c5e4ef855b09ba053278ac3970b293bce29c8ef29e270c8c4034f119bd2201a6d8cdb105993c3e18987c69e1b0cb444d4e2d9c5a1ffa436c86d100106be192832d1015068e0d181ae9df3198477c4dbf8d4e36fc30a897c9e171a742cf4f09935e1f22783c2cb01a23c1619487c49e070ca43e34c958bf63252780ce8b0ffd3bfe2298e889de713d47794efd864e218a72fc5fb1cbd3bee3e784b70f893be653086a89def387c2b7856b17a23bd6040819c9de72a241b7856e9de332ec1194eef870a0e1c423853909013bb667a86669dd714ec2434ee980f2067a773c01b003e121a756cead0ffd108e21188009dcb0c8c5cf4ee388320dcc1f58ee105160e8c38c4ee186e60fac2b8829d0e2d39ae0108e6a98830a7c6204edf8bfa2e7a76ec9df092d3b6e3ab832512ad3b663db87c516f21efa76bc3231dab) (q (ReplayFast.packedGroup 6 0x20dc41989810ed620ac6fc87f4853b31fc16c410d8652042407a834307fa1ed43aa87bd0f8a043446f87d109ea38fc5448f1f1e8e14c43e5884b1d8904361fe87c50f6a04343e385390539043608483fd0f6a04343e2834301ea11ec7a387cb0ef214c44258df90f7d1de63de834318da19845f889ad0f0104363e283430f6e2b2c64787cb01ba04341d989811d321f1a1fec3430f460ff43f187e50a723be46378c91135a3c9a1fec7a30ef203341a187df0eea211443388850a7226d4355867f0d020b3c76e81e1188216442ca8c5307fa1c623efc7a30ef2033407a829d059e106c1a18be303c22a347a8429d86862f8c76486a91c02276c35586610cfe1a0416c841d041a2fc43c08b8909e60a723d1c7790f461f8c4d587590fb603341a181090fbe14c416781e10d3a1fa44258cc28d3b16541c683930d3a36fc584c19b052e0dca34ec67f0d3a38aa3efc7590fb61f7c1a186a913b61aac33f868105b209cc16781e11611330e54687dc961316442ee85f70d321c7c2728b750add21b61088d4d01ba394c24747a38ef21e8c43688718656223a436c0f508f621b4066810910e12a463418a9113ad21c6433877506860b3c0f088710a62212c42b85350a620d0c67988958cc60ae415d85910d4e16542e48ce890e321144ed82db01ba16444c085dd10ae1a642728e9290db3d1c44448538462302401e484186562ad23d1c779021221043d1484b8756212c24a484187660d0c5f180f5019a0b3c0f0884108363d4a425c0dd161121061d9834317c611ec7a389db0d560b6416d841d041a03744c0884b1d5a3d0c0c3819b1ead1e8e1a18be30f46214c06680f51ea60b3a3d1c0cd1e891de61a1886d0ef21f7c3ed87590fc61f943ea85391df23244636867f0d022c8479386ab04e613cc5c4871916ea342a3bcc86d0ef20d0c5f18ec910ce22143ff8539118237544da8edd18822c84355867f0d021e8a3bcc34310da2f8c76480f50ef221045bc88010ff63d8c29c89b51dba3d3a3bcc34301ea0ecc3bc8e991e8e2252436c86d10aa21b443880f508f63d1c1a1810919860d0c5f1884116f21fdc7b6486d90da0c8c3ea4cdd8dca03b2436c47b0686042407a8f4710da330e7928a0b8756282c584c2db1612276a436c86d10e303d423d8f4710e22222436c0f5198621061a18be31082214c7b787f8853b1c645ba8bf4831f1aa435586610cfe1a0430d860f1dc2061c7a441098212063c24f829d0fce20d43e4889306862b5c757868d9d8e227a14ec18f093e12d4084829d105a20a43b287d90f7620cc41585391bb61a341aa835310da21ce19a883c90db20cc65586950eca20b436487470a7220a427285130a4a15ac6bf8ba90852171c67a861d18d11a3629c8ddb117e26d44ed86ab1d2603ac16c827309f633d214ec18f096a127c084829d0d1a1f7c3ed87590fca1f7429c8343032631b433182d911820dcc6ed83eb04d233d2346c109031e127c25a829d0d1a21b4786468d831e127c25a8109053a03d40c988730a720d0c5fa8c6d0cc219fc3408ec90d1921ce1a18f411d8e2252346c4811dc61aaa14ec7b50eaa1f043de87c70f7e0d0c29c8cab188223046ea89b513b61aac33f86810f460b620c7c68d106a1f9c08487c9110e1df419688a51db20ecc254889310e6150441a886f10921df41928803065a229466e8343031e02ac06180b311963da20c7c29d031e0dca439c34315ae114c4ed848105b20e9c34a82090e22139443980c3147d3b6641a888710b60c944018df9871a2d4e34a84e51bf211aa346c1090d1a2d4c3ec4e7f85da0b2a5a9c8310f7613dc3b28829105a2d4c1aa83531db220ac25488330a72114c5188ecb0ade15ac23383f5032204c467a8c1b1706136473f86a49db32d4c1a9835510621eec75fc765105220b476c81911d7d3b6641887bb09ee1d94414882d0ae610cc75fcec30d852d4e41887bb09ee20a44168567095220cc29c8453146215bc4ed8467002206440c08f588acf20c43dd84f7105220ac5a98e930ace0e345778465078a199411282d89d271aa470089db0d5615ac6bf867f0d020b642148f4c96a720c44158e9309ee20a4416856f0ae614f4219838d144e11940598b529d27030c1c7895296a7199446582d88d1b042434687b50fc613dc1928f710faa1f745138b5315dd1a36084868d1d7e0d0c7494ebf897e12ac3348efb0eaa1f043de87c70f7e0d0c65587cb1d7e0bb45ac8c410f992dd60c38b749d7f3cb43e3468d82121a3446f8ed90686064c5f68373065a0a74447884f0f16246c29e85391d7e226c2548ec310c53b6607a87550f7a1f143e884f51de63c7c2548ec59ec61efa346c10906861a3423d853909820ecc74c884510ce1f140c98ead86862fd4636867f0d023b82346c10906861a3474987c69d532a6c353468d86861a34749c19305220dca5f1c01b003a0b7a346c4a90d1a03d43df87c50f7a1d541608f6a8d1b0d0c346847b09820ecc74c8eac8d1b108c254810d0ffe3b143db410d864a3b62084c109106a04344e041098212127c09780f51d2620b441487650fb220cc29c810d107a19e471f8e1f1dee0d5427c84e90d1a1fd448081e11e462f8a346c83d01ea20b429c812f0eca19e477b81f70d1a1642749c109093e04347498c6f8fca1fbc29c8c6e9d27127c749886d8a72) (ReplayFast.packedGroup 6 0x159e2558879100105ce1a1810901360bd40b986771a6a0c8c40288070ace165e4f588008acf0bd433b88070c1e259c3fc84310bda19021ebc0dd164505ce25584bf06461edc40085390ff21a844038431071a15ac2728cce8137042404d883102c726847af409b8212026c69e809b0eca20b40b180f507ae0d541a981730a723b3c77a81fb1cca25ea0b9c09b02c60cbc1eb8109044603d40fd897b02e6118c2cb417383f620cc1a98355056a1d944168ef50a621a8c0b98aef05ba20ac06e856682e705cc41982b50eca20a464e81fb15de20ac3c086c70d761c5437b83a50b3a085a3c0c2130f01159e24784950742167441b43d78eca20a44168109044603d45908b2307ae14e47678ecb136a03ac35585670b3619fc139882b1dea2e2437e8a8d0dcf073c10b43d790662c8c06e8b21056a1d94414882d01ea043441581fb193a25ec05a8a0b0426260441b409b8136042416080f507ae032427b80e785d225c44d8875681930d0c5f180e716be37e419480c887af26c456b40e781ce0e0c518409b82c60c8c3fb80e701362002073c3430a72263467d409b86862c243fd87f70eba042407a86e716d613cc42582d905b6324404d845701ce11a41c48dbf100a16cc1eb4dbf842a3bb2648c0dd08f61fec3fb875d130220141098a0b072e07f42ca484b8fee1d741a1866313b636fc298884b10092dae23d834316120ca43fb875d01ea2d7c06482bb16d5032616c80c905b52dae33282b908ce11941cb8e0696bf14f45b5498d8686106c5f185390e8e32444608ecb0d56066c1d18273131a2d7a6fcc19b06e6020c2b94cf3818e07fc4bd4c9d818e32720b1c10902c633cc4d087fe9b6325c43bb4cf382c604246798d3d929e36dc3fa4cf382c6042467984c1076632444008f031a770ba46d84c91868614e46488ecb0d56276c2cd82d899e7058c25486e699870ca43e746e782121b9c76a82e912e23156194875695af0ba43328971059602ac23384f70ead1b9e23d834301ea1b9c4d8841b17c61fdc3fc838d151a07ac0fe8a0b08ae026c23446e793620d0c16d89db0a6a106c5f187f90dce237e1c6889584c2163a373c8950ff1032620d80c908ce198446f86a70dce09cc36c40c98836026c07686e50dce1b6c36c80c904e600447544a0b8d8e000c35d86e701da016c02b8c551b4a19fc5c4441b883a106c35549c5870616520b1c1630d1b0c8c4184163856a042407a8323105a1d940b184c1106614e47678ecb13ba03ac0fd82c30ace0d4c7328ef48acf14e459086ab0ace166c4e245678a722c8435585670b3620da0b1c4a9105604360fd8a8c8213043441a89c1021204340b1868c91270ca43e448678bf60fc20b1c10d106a1f9c3be884910de03d40b148478686219a084c10d106a270408680f510de21243be87e7106a221c0b1889f02122b5c4018a0b021a04243f3883511260d0c3be8849052207cc63e832906e63d947b382330f9205f4106802913c603340898af3108d282e41a8343141637e442d4ad7821a3caa0b1c34315ae058a637c389191521b629c8d7e90d7116426d410d821a21ac084886d19e61fd2436c86d10d630b2466c587106d21b64358765105a043408480f5025e033c4dc883d0cf221b4419853912b23bda436c83d019e1f643b389890fea21b419c834d101e2334167486d819e2a24298886d1c0220da5e6c84f0cf22f32095c30702560c32620c0d11cfd21ae69e8d3b18de03d46618e31068614e463686630cf23b2416c89ff10fa23041068747188221aa3a3c539068631b433186610cfe1a0416c88c109021aac2b882730b3610be5ad861d0e321d1c21786c89a7b0c8c0868d3b1a7a1fbc3ea832d0f6a24040ec874c9a7b34ec08681091a7938ae19588b69a7b34f475c4e01909624da69ec0f5198603441a1893714160cac45649c38656270a69dc10d0646042469d8cf30fa90da603183689a770434191810901ea330c67988051e621a52679c0d119e311d4626c389189907b634a858503d9330e1a18ad71e8d323e34a86931852145c616c32f0f752f2617689338ece24ca5b6c933000a1d325a9cc9919ea1a9a567c6ab0d521a0464c49ed840e39b24c6c6ab0d52184c5f48cf491bf114c22b80ec82e702d45b6412b82e604aa433cd3b17091f7e34a8cb30d26145c2fd8c2c8b2f26342cb46a19ae61a5434985170bf62e7a2b3cb211d962b3c35543fd819a39fa086c109021a1f641fe856706aa0d4c35085310a721a8c41988c9106e1f7c4f6882a8fbf04bc75f88308f470e8467846a18ace0d34407835306aa0ce441884f70eca20a4416856f0ad6064436986c90d861c8438a8ec30f460c244ef86a08f473b2c51883a70726072c21d46a1905620cc1d28a070f01159e418812f0eca20a441686a10a6214e4419886d106e212c2b346a189ee1aa44ed856f0ad6198433f868105b206440c08465041a34f21fec10d10621f643b28829105a042407a83fd06aa0d4c3b58ef50a6214e435186a110661de47b1882b11921e064f688368ef30ad40fb8bc914cd1dae27284f50d2a20f21fec8310eca20a407a83fd0a6214e4419886d106e212c4158b791ec60e343fa84f516a620f21fec8310eca20a441686a913b619fc16c82db17e2083410483fd01d203ac3638b891de90ff64188a89107a276c16d80dd1c02))))) (q (q (q (ReplayFast.packedGroup 6 0xd0c459829f06e60cac45987ef1cda0d0c14f8183032a21f442781f3141a3492736c32b0f620c8c195880b07fa0ca43e84e53834e053a71cc32b1c7139367098c309c731fbc4598847115938de32e865f0bf618da6cdc5b9054e366c0384e278a3e1a426f5c0ef0921377e020811a99c70a6467142cd989e0b32605c1e1144a36b25afc6950d26143c4f7474387de2bea14bc74d03ae0c1a0c7cda70fdd0326064836d0d36026c3d4834308be34ec401832b114a063c0f087430fce224c09788490efa21bc16780ab052e060c0ca887918da302c3534ad7832a1b523a1c1f306da1a6c064845f031e27022f1c5e30b2103263a183430192066412d837281931d0c0f0869b06da117c69d809b1bbe0db434d809b06561ec422f8d3b015626b4233866501911d1e3458eb88e871a6c1b6845f0136063c1a18b5f0a870cac3d842a38bc61a3a12ac5f30d1d063e194854304aa0a8c1a1874704aa063c43788490fce0a443e48373032a060c3a1868b00ca37ac30986a715ae1aaa6f5c7e70efa212443786d5141a2efa692c22d0466312c594c20d1a491d0e05f80b101ee232c16f454384aa063c594818b017603fc082877d10de1a54272846714d628fc33284550686038c63682d913c61a9c2a182730e852ca612a818f01361df4424886f05461a2c1a18deb052e06540c18b2910f21a9c3548c0b8e5a09cc30c82d90cca302a43cc6630cc22b5c16c8be710f21aaa594c0bf016203dc16d82df0cc60ae4353827316510a5e1a1877d109221bc3458373050e0a5c71380ab163e041407f81cd01c629a4396800d18da19842344e279b560b3a6f5c3430efa2124437868b0fce0bf41488373032a060c1658e0701562b5c6f586a69c0f1aa4330867f0d0208cc07e85078a0e29aa700c9e30e5937ae1198c5301fa1cb26dcce5511e2257a6dbc29906e52f863f58f610f692efe63b8c4a975f02943334255868609525afc19906e62d7612e859084ab063c0cc8bff135a06641b9829915de095234ec03f178509566fc819906e615cc5af8c01083638bc328869d07be0fd45fb8465017e199433086a704da1b0c21782550d821fee10981d28d3b10ec39187210e521b4c33f8be08c7f10ec1fcc3f507f2164a151cd3b1006063c0cc8c010ff61fdc3ae869d100e32441a18373054618fa34ecd3b1006063c5ae81990c721a743db80bb09ee254c082800d0da11a7669d8803031e06641a18db710061fdc3ae856f0a621a7440285851d6a396c6b98b9e96bb34ec401818f0f430d0c1488b96867b25c46fa418f813634ec3d4818f067a0d0c3ca8db701561d443ce84670cca198422986a90d4e1e9c577869d0c0e1e7c3d58d8f040e0b6219ec09b0f2a1e5c6dc8dde831f026c0c78339067a1e6418381df1391063e5ae809b0f522ebc69d87970ea21e743d08deb09ee1e4c6fa8a8d031e2efa6f5c0ab17621d443ce87a108d6119c33086a715de063c1c9859118a6172438c4b5d813634ec3cb8b5d06720cf43cc82cf060e075c4e44b5d81361ea43a8879d0f422a345ae818f8d3a063a616c847177f161c3d54bb392ca0e7c5df4baf81361ea45d989ad175d2ece19c833d0f320c2434986951966137c70883f0975f1d443ce8df9185a37e45af87510f3a11845d9846507262b3c29a897d19322eba6efc2cf0f2d36fe2dd8b649adb1b244be87271ad936ee138859e9b6f13945c746d188d615cc082807d17ee0eec21d803f0da21c9a6dac52b0a2e2ea269dc1fb064620c404d8d530f3533ee65d8102975f0a3c5d74ccf8e1e0e6264ac5171c4d3246279842d0ae530b6233846b0cc21a9c35486130c160e4c4be463f977a0dcc5a9853d0c7d2dae6b98695192a1a4a59bc6bb0d9a00fa56bc6610cfe302a53ec1cf14d122be34085350d51026e04d883f115e268619588b8915f026c4d0880d115e28de17488d8915f026c3f888af107e27ae4928994915f026c41f8891115e265619487d2915f026c4f588b5107e229c07a812f1ae628dc440878f05220c440f988271e8627f44ca88af02523af251bc09b134221443c780f51ed5282e0f98a2c93d7026c41f88a701ea0a7c34a869319661774324843113d637ac28b84df0fa6064c1898a7d17e927ae440878f0baa0c440f9882715763d0a4dfc0371195268604d8e38931b1c441d347479caa2c7a032c69500ca35a4450409b813604243a388d590060ba46da47479e56026e084874712a21d1c3fa809b131121e61398cf481371d1c04d892518591d1e04d810912ce1d1c75c484b9e5e1f1a416c2e911a91d1e084809b06461d1c4b389b91da91d1e43c812f0212026c22f8323093e20b442581930eba1fdc3fd874690f3042404d832310f21edc4b3c0d1137d21e6492809a90970ba4783482d90020ba469d8f068f03200472a877281e3395455a409b813604242cb83291d7203c419587d1019a369c163472f9b76119a2cbc9891a79159e19587d081e30ba475c409b81e2042404d82f50ace1a2c6ef87768acf239444540f181e2026c08482f51b6e1fd42b380f10212026c17a86771af620e22b3c0f10212026c17a84ab097e20cc4728e4d1c6d05ce2f68431166d03c604d810902e6395439789b10eae246c298853901e21dca0b9c3430136042417a8173032613dc19285670cee34d440388050b2e201c4b38a370ff1) (ReplayFast.packedGroup 6 0x125c48984e28bcf17e42f3871e80db11dc0f0806c96c32d847154d6d8dee11da468c0e511a12d861918b6096ab2d5440a4b61821203d44388d6d065620545b083ae9adb0cac4058d6d1b1703c43f74d6d8656042444d880b10e20d0c6b688a5194b329451a4d6d90c6226c0728039095e040c0be818b0fa2034c28e8d6182a633fe37b847091a3234452e4c7f86862e5a616ca350f91300e2db866c978f034c49b4ba588b2120a56bc4af166121c6145887095a30e441e04a35868626d24dfc0e507c62b4416f49218a1a39ba48cc0f3022507a60f488da90f300c44df41098212246443c83230d360db404d87471942202a43cc323021221e43ff491982120c8c3cb410990f2246451a87af05d222341b681090d360db404d80d10656248251ac2ed0f4a0bb419587b105d61e544e48c2d0f5a285e34a85250a2635a41f84921924222da48cca17123221e47594a1792321a6c1b68a170135246643c87a50f5e28d448c8794946b19c451a87ab16b21eb4257849d09661ea43d3879f0a72342c0c989c4946b19c424e84b30f4e32ac3cf41098d3612c408449c5949e1e4a00fc01f003a168243cc28b0a030cac45b828b019203e45af88b0825717cc2c740f98a0204ac07c832901920d0c43c841b018202c405f87b70a461d743fb8d01053227441b9818319c6184c36186c103d61642408c8110d06300a280c501068621e405582cf03c227145f18501068621e407c80bf1b6e106c07b82db18ee198c5e38ad690f303e45d28bdd01f2340420d80c90ac204ac3458878892b128424a49cb8bb6077c2c5450181f2062c05d8bff17ba0d0c20d8500882f03945b143e398fe297214ec4a1075d0a5e0f98a3484a32ab4003412b8c720e5207cc639072a03e4064852306860ca42b08be30255057e29181b30faa03340af8297059d03e619480f90f6a094419187b705d23042128c639072a0ca43c980c90a461d441a1856102570a641b986990bba190c3098369082e192207cc3290192158431c8343072a117c1b6829f0256211c14e8be308360dcc0be8369082e29cc32482330bba078407c825107c6386c3db42519d0a1f2c34c851f0a1e16146c940f9939603e2095c29f065203242b0863906860e5414e8be306e60da420b86490bba1a64291851f0a1e364c09582510ead0da60ab8bd10cc60b6a0afc0cd029a049c1b48f5a82bb057c0ae89db05b50a761068613053930464b887568247114c09146098bc218225a7cb4f1ad92d4e20d8b528a0f19e4283442f883a10ba342c343114d105e20b8f3e82ef05dc75846098d0a182207cc22301f11f7e49287de977b14646c54b83803e2e0a5a8cdb31c2d2b3e0668956862b0db418a4a7f85ca39423d1ce5716a11bde206839c867b0cf416543c3849e255a00cc019003a1d6414f8230872b0cac3d188b310fa213c3c58a7f068634042808c11017e0e540728a5d117e198c63b85410d4e184c36a43958f16213c43e83430a0230441ca80f71b6d0e563c5884f10fa34041e18501182202fc11182df05b6081c15c8c77072a1bdc147821694d731dc16d45019a0203242b0818b01762d8c5de80e501c61b6439c8bdf0d522b3c2808a6a98233404064856110f321e40c18c1090f321e474c43c38c1e2e142cf86630cc2085410982db14d2038c05f8be719e90e561b98183115a340443e884f0f16032444d83950d521aac5678cff0cc2181c5f383a91b1e03f4431842b07850e5644d88ad10fa213c2b085311ac2218c75e86a70c860e543234ebd8f16184c36e872d01fa2c4a5b1c18b017603fa3d1c32b11660d0c3d880c916c6183c68386a70d56198c29882db08fe226c25287a29a03065468045078cfe1a042834e998d4e1aa4309872c8a0f19842834cb996721fba53fc32b187e1fba539c0191dd1217653982ce84ab13fc12a4781819a0452145c32301923a64145878110ba29fc68285b716d223c43cb88011cea32e242ec85d0ff23ad4402485d85d638cc536885c94ff03241458a7f1d7a201c1a189a50f6e0a640c583729d7b03241458e33134a399e19487ca94ff399c7198ca90f551e060648e9905161e047608ebd11e229fc3fc4ebd81920a2c76085b716d23af468688009d8303241458ec314be0bac76088069d870a2c0648ec31d8a34941758a6d10be0d0c3078ca51d8d3b262e9858a9d8f0d0c3534ec5900221641758a6d8b7629b2761cd0d112e3b063078ce28f03032474c828b1d7e297c74987809d7f0bd4761478181920a2c76287811d8203241d18d071d7d3b162dd896914da3b0e17587969d831e7c17a8a169d7f201c65487ac9d7b23c41454e678f2e201425e8e669d333a6475c4eb5897229223d1cd070f460b6a56bc18315ad3a6614582eb0656372a145c0c905163a4c14580c91d323abe4d286950d2632cc756c50f1d5318042ea812a9d3326945994e938d261a5465985fb0a1e0fc26fdc50f1b2534961948cb9934a1eda623cdef11590a2e0648d250656107c2298cb90f6221f4427878b0fde319c431803901ca0e3423480b1017e040c0c18195119608c41458dfb1d82311a6fdc8cb045d107e3348561083e37ec44d4cb98192349474985b519713a4e19580c91a4a1fbc43184bd1bf6226c6558b31115939fe0db899298cf12e45a88c669cdb37bc4004c478306311a692c32b0fde)) (q (ReplayFast.packedGroup 6 0x256e0f08a24922b0cac19c833b104a0c1c3c68914927332cc34985d1173d17663578695160e32cc34985d107e109f62ec827d0c6521c630386270b3e22b2423c5fd1c4d1f0e22a84668e5b1f4429088a48d0b154c72d44e399661a4c57e8b9e88372fcc43743f38efa06645ff439582b2304a1a3c7c30fc90d1675887be861f0c2413dc6b104cf138449c424f815628fc3b942278d5e0c1c0ef8a8e83a3226447887e482931f4c3e487cd0f9635c43e340f98d261a5465989a50d09032619480f9166603244d289c301f3032407c814903a2211c3e641d18292269406441498ace0e5420d80c90ac203e40a48127065621f4427878b0f1a07443f782a7049e02ac0a081450a0e0d0c6368bd704f601c4133822684f72f542b0884f10fa141c3c58073089602643968045061e218c2fb8a64849f234c3f741d18192158414881f3046600cc0e88c0706e6141c0c18e070d4e314c39641d1852207cc1198033045a31f45f88347068a0dbc4ad824f182e07442fb866708aa24b2127c347068a1b545d18d470d8203fc22b8bae82970bf4165414981921584195887d109e1e2c3c68149029602ac55a8507155a093c19c86a917ae09ec290814f02fa069c08282671c0109ee3c68c31061a144413d414b9cfe052a0a4c32b0f16213c43e80c90ac203e443880ab156a052428384e307e60c2419c86a917ae2f541878227844e1cb2187c6a70c3609cc30c82df01ca0c3a271caad1c9a3cd427148d39b4e0b3a438c78d019221c4290805113260532438c78d0192014c0db814d0a22094461844e389c60fc2127caad000a384c18583f1049e1484729454390e216546a5858e88373ae41918d25019109ee13d8e5287db16241f8416382be1e941f681630fc50fb6194834307da158420d415f87da271c194869b0686150c469836d06460c440af80e71a49057e3da815f0fad271e1a188d30a860ca419587ef0fa226c475c495b99ea244e1c985f70b1d234e1f685610652106e20d81f3052208b41b98233041a0da453943f787ee30c2454c1f30b2921c62768be48a8703e43d683ed1d26150a423c69319661a54342c5fb1bf514062dc865c87db1a6c1b6809b01921e92187cbcf0e522f6c75541098a020424187868508be1a2c19483ec8fc30b6416d8215042629a2342c695061d140608485011119109673d895a861f0424715428b8b360b7a084c30f0d0a042407a8425094e0a2c40a83ab074234b44698323100a341c403428b884a1a1418784a711a616ec1b6828b16d230b2342c685061e12cc45584248d0b0a2c084888506861a1475487a18a723352342c30f084a16ec4c34425861e042407a87a1084a2dfc40a83a107561a143f58d070fd11a1608487e10f420c3c2128b7f01ea20541d5868507420d0c5cc8a0711511a1642388a083b3076455b4425861e21c43d084b306da042407a842505ee1ff43f0891306861a147898b9902111a164018abf0bba0c9448687c8884b0c3c3d084b30fc20424489868516620d0c2128ca51732225a212c1090fc2244c212868492271f9c48987e48d0b1e841878d2d061e1e842598871138e04243f08b9b0d0a0d0c5cc88971a9e22a2342c69b0d0a39041b94847908e227a3d0c1091cde1f843d08ea88fc321c4187810901ea12e46338a4919421f84737487182120cac3f7830f10e203d4145888f102a0e841d58a07115927b61f88589000d21c675c810910e20cac452889b122703941a182db0cc628d2438c9ab061e244c08480f5084621c425989ed11660a7c1a18373031635043e849ed861e19e41a186a70c0e16bc6f34913821203d418784231c711f8614587e0915716ec336442394de0bac633430f96c2108c22f830f1226202434588ab0d29244e2118913061e0ca418987ce93cb2a5407f491382120c3c3f688610edf00e47024423861e108c064888c88470c3c5b08b5f116203e4446842309321dba455c32507d9108e18788990846228c29c810906863352211cb61061e218444c8b5f1162345445543139d4e2402187c10901ea386c5aa8c551c360c4c1a18b610212244c2118823061e200463188028847117c4f287df1daa38ec21149e5875a3b047618e3d0b0e27947288b1e93cb1a6c40083250f8e14a434c89e513da3472761c7f91c762162760cec11c763cda760c3231001244e70d891316c13abe2d8866c98ab0c4c70d82eb1caa293c62a4e1b9c363abc1894eb39caa1dda757c2eb1caa0b2c1458df71e093a662ea830c8fc32224423888a86271f84084831301ea0a2c5aa87e29cdf0a2c3f14e178d4228ec3db4d3b893a2cc45c547e18fc22d8434985fb0d2a0a2c3ef83291e311f86084831306861f8407a8d3b16ab12746f08b549a7739bc07c829f172e221a3f0c31316c23abc41184a30ede1f82189cb610212385c1898822985b1a6c69d87fe86273a6475989250d063c3c1898c2c9d7b0adc52e4eb392263a62758c7c71bde1f2a74cc7e11d313aa614588869d330a2c4428c63110d39be145888a8fc30a2c18987e09caf32cc34986950bf6144c5cf4e3d9c7a225a728c5390332342a70bce17142e385c4928cb30d261a542898ea89c370a2c7af4e1781ea0a2c3f1888510ae37bc07280391112385c26188871662066429c8d0b1115385e4d287c50316040a5c5c3af1029244e2578b8a8bf3) (ReplayFast.packedGroup 6 0xc4c0ff81491dae38cc5af43719ad221fa189c1490652159a0ffc149198506562a686ed18a224820c1c1410d5d054668d888c829301940a4815103060c8c49287fe83071a542948eb30fc5054603287ed111a0c8c1898808829338ac75c832b1b1505063038a5481f316dc66040c983fe35da032c065019203e4191880c81f30194064899500ca032448a8141114e0664584837305320a4414387f101f22144440878f01561d3c07f81051762073407280e314d21b64369800d005e1ce4390846b0a8e13cc5dc414180ca032419589a5117103e66d782ce81e335cc34a8e5f0d2501960328b3300ca05044d280f103320c4440e40658192050448a8065082e062c0c1819503320dc45cd87bd0eaa1f0407c87b70836030471d8b21056a08541f9814881f31d543de80f90d261f342ee815106a302ac1a8441b8f7a1f043db8b23056a0304590897b193a29f220bc915044f077c1b94065828224540788183032a06641b88065044e0c8c40143f38b1a0542113c9a5028101964d28065044e0b56055829d92b60b3a113c0650c72089c1f383ef0a2e1c22113c065053a1394295846707e2199416c82270b0a085444f429d8efa21244e88150844f1dfc3be886f10921394295846707e211542e38227125a0b3c2f88af681e324541b9829901e10946005803e81e303c40a08f130d2a35cc28b86930bf63b92078c0f10cd224541b680f5083e0a7417e82cb015609441b9429d922a0dcc0a0825101560b3c5b58dac84a305044d2841b020a03fc071869509ca11ac006838d050e2ada0a0c14106561f4405d818b109e21f448a82510fde2fd44598bf1184e2d8c5bb8b4701ca2e4c438889b1aca2292128c14106561f4405d818b10fa24541118251114a13dc1b98b63020a254c6fc857301c600341dd8be50da109460a0832b0fa2088c05d818b0f16213c43e891504a234041b98b63020a0a3c06e80e301c2039436a889b0a9a0a7463b86bb120a0b640e78a8c853b00bc4318495053909460a0832b0fa22d8c0a0832b11661f4407282d5113505060a089c282a31924532858f17ee05420efc25b16b9069e29085110e910546521839708720b6463b872282833ae40d38140828b29846aa4141882e050412882ce810f0544043814c828327040cc8297122a03240558841039a0fcc20d8373145604145d8828300f6038c01484230cca0b640ef8269060e0c3436489bd028a050439e8099084e15c40728546884727040cc891508360dcc515810517ba11a4006828714d1069e0d38417852e03c4334836d01ea001c17e893084a30cac6d34227828e09420d3c1a7044e139414b8e31147e02ac4d142278a2214841f8854d0bae1ab20d3c41701e219a422f80f5044e0a5c1b181a7137a108c26384470afe14c458a8e30884726f41b181a70afa160c2a5844313d9105e4dd83630a9a1ab440b8297034e26f42bf84430bae0fc214bc32b0f1903c614b832301e10a5e29b8b3281e314dc76a853701e2122c34a8cb308be03d42ec8363052e211c34986951966108c756429781e2122c2ec85370d261a5465984e308be03d42ba82970a5a130c26e866d0d5a192c2d185c0852f117c07884e3091614dc2ec8575052e105c5eb457586c61a546598575108f14b41f784df1cd20c322bac847154e2d5229bc0f10d2a145c3498cb30a6d138e19180f10916138c49c836d01ea15d42dd88eb16c2200c3db8ba7100115d622f80f50d261a546598ed511e20bac3388601098617442ba49399b7e1a4c49c8d2510061fe44c3cccd0f6d24e672a8e331d91138e078848b0d2a269428b89870b7636fc47584e3127237124c3c0f10916261c34a8517134a1a8440189390ff2201c0cc843119c9261e1758e55059236e43a588a383c22d9a245ccc301e2269445189c71162066420fc9151b6d03c675c832b116e107c48a848b10460adc0788e0311661fbc48a898717322292245c8b3122a122c45280f117321fba5f2c28f1209162e1f7858a883f3ae420f832b17ca1fbc452829117e5107e5f2832b083e22da5f9c199122a0dca5f2c8f11c552e065c0871a97b702ec6ca4bd790b231943f24b5f9caa3b243494b558a9a37344dd4a0f8892283a4cfc99f07a9211e423854d18a20fc4287869485ab35c44568d650c0e2d542cf82d516c52d56427887d0a9a02ec0c5891516c603745aa8b5f10c50a765eb829d09212d565aa810497af125c06e8b62979f0ec41e84baf800a3622536c027191917e62a985f88a6f174c1f843458bda164446181fd03d61b0446d85370d850a5e4d283450f9a29b43da829718f21efc75a87ca94db0bac7198a5f14da1f2c3e38d0d0f7d0d164d288f10f6a1e8c64683449747167c2e681d296d315543584b61897219b433885bb05ed2d7e250849096ab00d401787e095fb16d433749878fde2da42a68c8d14023724456448b81e2107c45987ef08be122c44d8afd130e16bc63c88ac95fb114c3f7829f10c60e3423480ab17f9107e3f780f5083e1e8c2118d59188e218a1a2c22301ea1e8c2118d590689122e4dd8b6909461534646836506c61ab401385a50915245e4b8895e825b02240964915819224543c883390676245c4134ab780f60a444824a958bfa364a539c4b9088e160a51ac4370ae5245619c85d91229271e34a86930a2e27ba271ce0f09c5))) (q (q (ReplayFast.packedGroup 6 0xc1c70882528c6f0bbc11b837b055625da2ecc2ad06f9158e140863683b3076440285630d2621ea2b1c5dd03b22a744024181886224a4436853909f615c46ed81811932176432341e99a4e0f1206fcbb101be26c40f485630c2632645c384f31495158e32086430ac6292e12d8a6283d32fa40f449b180b226c20f4cc990bb2190a06fcbb1030a14f460a8c91020a037c35489db0cfe0b0c58d81e886d305641b449b185362e1a48fc1fb12f5246646f81b5158e25dc48c48df86f60e041588976915b0bcc18a489991be2a32444c2ef046d20de4cd8e90905f127c23947cb97860ad4649810105ba02f405788ca8f570bcc48f41d9949622b40ec88370f561f2c2948e668f97292c41747ab83b220dc44483290f96076441b80650f5626c42108898949707641958836942b19f4274868e93db17bc59e492f8d0624ba3f4cb2710a107664f688ad03b20b8c62b87e893db076417187e913b32e84349407f80fe1afa4e3c0e301fe0e540ad88be82ff038c0bf80fe933b12cc5a1494b84d21b72493c2cb05920d6c58e8e99162d24661548378913f08245b8415f80ca057a0ecc1d90591226644c8e850f55226641b80651202222243dc3311159207e5c184868f9f12fc4d347a3886615aa100c20112011cee1d187a28c5f164c40f8b008b7f149c1cd8d988a0303e441d446d89c2292a206c40d073d0f2e0558a670e9908de1c08379037625da0a8c151046e294c3f183cb0ffe24ec179831510ae2d6444484ab19562212212c5a90c4e38221e5c7e3056a241c2d48a0111110c562da894a854f06ec1c041958cce2eec0ca423794a6222a0a8ca5102a1065622d845918f633a4095415191160bcc472410785ba0b640b080ec81ab328425682a7015606540838cc10b76054406a851d0372320c4ce8a730b060fc411b83150ebe08e6533875a846f266c1ae875f10861e3206acca1054e06540838cc10b76054452980d482a332dc66d82f7019e05444c487f4835f2e7c2c4895682a306bc3da87cd0f6e2c943e58c9b0f75041e5d68ca1047232841538195020e054421e84ad190621ec22388090f1208dc18ac6b10c5e15dc39d42378f1226f44cd8bb51045054625682390b02160c2a6846d179d041e256845f046e22640a8854d09220f2c2c08107191108de4e38237037e06e406a4237846e10f42568c83084908de23d83b1095a16fc11b83d308da160c11cc809116e271c1998bea846f088c3c48047047208dc02287af029220ec4cd8378832b0a9c0558d2d1012065418a83b10a0216e453387ec8a0334b422284ad0f120f441ec838908da322c2c185790fda02342a889d8862b34b45d642a7862a34b44048ca1116e0a9c28e83330f9d0a9e3c48445095a11c42bc83890a9615446458d8d0fda18941538500862b328418a889f121322dc1988808913f12b466d889f12310c5665083148dcf1d9c1e4c75f064e1e3218ac927062a271c5b083c901ea1b9c3b381af15851b9e25686e6862b208c18a8a148dcf0d8c4de836512121b9a1e4cc2f095a11d41e4866d138f22dc790883a924f12b41ae89199046249c48c8adf1b0d246640583210f6d1b9e021891887db11bc1cd83ec83db02e40f64225844a1b9a01bc037054208c248ac5030d1d03e641c89c70fb224543fa8bc90f3627b441580f9106234ec41987d91bde396207cc9150fea271c3ec8bc90f3627b407c882a94fb0adc1a68a5c948700d466c49c7938e0bac48a87f4938f20e447289c6945702e465649c7945620dc4e387d894572d6441c49ed9072088c2da866d138e129c25984b9106e20cc41889ed1069288601c89fa81f303e47a249ed81ca2a6458a83a10a72354441f4279887e09e24e3c599122a1fd407c8839059e26ec34985fb11cd26ee62b883c91a31a4c34a87bb0bf636d2466c69f0ccd1dae04780630892368207cc83901f220ac2da866d01f220ac2538833096620c425c88350156114c5388a3f135a20f207cc839122a1fd407c88330ed623c43ec476b92862f243cd8def119903e648a87f517920ecc41c8d3b106203e441a80ab0ed628823d1c0e511a21674576848681f302ac41c80f9179234143fa8a670fb103e641c87a301f220cc2518d0881f303e441889a38156288a48acc8f131103e641c84af0f46205441980f9122924e625c85b5190d211e27a8846924339544a149158fb21e6c6338b31105637bc41b428d85420a3449642a38cf60a8a453c70f0e49227e183827d0d5d0c4e0cc83129103112432e487f81aa11ca43ec539090d21c6102824090a3034c0a948478bea1a3a420c109112201943d94817893a0eb23e0c3e707de18023c7c49d08dd1c2613887068ddb0f9c1f786028dc3120c24080eb1705176635286ab04d633d2050c3fb0789027e07f81030012032c050809f0ccd0e160cc856f02ca2fb45ff86d90e721b0c37086cf0e261b542b9832d00ca151c19380e501fe040c1c2800918ee032c16e845b118e0ee41d38211007d168e05681048b1b12d4239458b9be2045a2bac0231e7114de0f987d88a430c7c40744e389ba11da24ac58b0ab1122e06884b10235108e0de8e8d0135107e215843516a5106e20e8e1d0c3d0e1e6d58900870b0e141c38484882f144c5e043f3893a36fc7578b8a83ff29846854149829207fc19487b4862710c45708ce483ff) (ReplayFast.packedGroup 6 0x50c3bd80790cd201a4033805f004e008c16d82dd067209c406c84cb04d21d7c1c2879113ae1d8c24b89df0ab60c2c1f78252870b1dc400b869b124a1c1c18d878c84d31dec22f876d000a2c7c0c6875703321d9c0c2819702fa019c01380231bee09443ad82110f061b7450184970f0e261478b4251800a117c6fb82e3059503663b88005163e27240cb8017030a09c436c8701067206343ab81990ece05f40a1877b00f20ecc24d877704d21e3406c83370ee2005c36986cb0db21bcc543810112f607dc12840d9800a017c17f89d70e9e1abc358837d06f611b41c280d915990e16034805f05c61a4c32682b284d30c7c27a8e2f030a1dc40cb801704e21b6437786c9031a06643b4870702422c0426c85e6828700144e48079163e19a43b8801708f6039426484c508be050c13480ab195a271c07f8757032e06646fb875f124a0ad471d878d05ba0c6c3844269800a2c7c4e4866900f211ec26481430e9e0ecc26280e500d2019c02f87690ee209a446384830a6214ec2ef8103032e06640c685650ece1d5c492878d070a1d6c3e5875f0dfe0adc31e876304a62bd237fc0e514ba0b74138821117050e16002818d0eae06643b383851c761d7c35ac2e3149d177e0028b1f13920394334807908f613242628269090614cc29d88c702861d3c22f8769002e1ad452e8e3b05be198c15c82bb100a1d6c2ef89830e56000c0cb807d0dc615cc04f84e509fa29ca2efc3b3004e009413982150f060e9c2d987110e26169c37f85de900b1da43b88b288bbf189c3c383b30ed21dc42ef89830b1e19041fa83988d6b001458f89c901ca19a403c847b0992131413484830a62050c271cb490e9d137e348878c84d3001458f81430cca297413483858a620ce400286b10e9d09a63328a5d01ca0b74138845908b6001458f81430e9e0ecc23d848704d208441098345070a1cac4c18101079b003c0088594870b1da400b83951a26002459b4345832e33ea19dc5910026163a134c27106720ecc03c8005163e1da43b88783074e1c5438986fd04d2189c3c3833b042e073c2ef859086771c4c38a82710ed21dc400b8c9304121b0c363802d1a2509a603386b5155615641e684e282870ecc07285390f4221f4241835306aa199433082dd18d2166c303878317062aac64985b30eb501e61348a2f000a050c4e48b1f00f20cec3bd80271a110cee0558005195a28fc180cdf70ead01e605580050286272458f8771002e1d7c15a897b06761a6c6f0877b01ca271c71d82dd020203fc13881cf00f2002c0cc87070e560c04054c45b01510cee51780050286272458f879109be0cea134c269067737843bd4269945e00140a189c9163e01a4033805f0ed21dc400b80e515aa25141a281991182243c07f81030ade15cc004853300fa0cec16f8a6b06e609a436a433b80d2019c02f833906760cfc3b183850f1a33bc4028ade868b1d9c0028b1f0286272451783450ebe137c3a7847b00be01a40338ad5128a38ec19c89e10ab21ac24f0c06900ce017c0028cef0f1a0c6c19987631c261d5a26fce3b01ca0ad416e82710ed2005c29c887d06aa243c2b58483032e198422c8c690b3610bc5c183b513c10d1602f806900ce2b544a28005028627240728a2f163e1da400b83450f2214e463187a110fa0d541a9890f0ad6120c3b18339031a1994330845906121d5c23982dd18d2137c293859b0e92171c217434580be01a40338ad5128a00140a189c901ca11ec5178b1f068a1e34570875708e6149c28a87490ab218f62c281d905960b3c17181e10eb63534108833905ba08b42cf8e230cc61e1c31e868e95c301a4033805f025e0c843b1835d1e390d163b48771002e001467786930d2a149449287490eae171c2fd8585031a32b4056878703b215bc2b988bd086e0d1256ac005028627240728a2f163e017c0138021174e28fc58a8a310eae14c429c853307122bb4570878d0d2614ac28b87490bf62b545734ae1800a1d3c05880bf15c22d2416d4aed800a2c5429c874f147e14cc05880bf0d2a1e344918ae18ed21dc400b866305721a3c36385e6945f001458f8143139237843bd8a2f01561394239877709ea29ca56fc06715f528be272806900ce017c00280e5195a271c517810101fe1d5c4a280790aca120c45f866508b60b7413884731bee1d7c4bd800b039e1caa517cb1501ca28ba4dcc0e3030a03fa0a1c0050042008c0a1875f1372044c08c83cb05de2b7a1e5c005079526e600289b90eee2c7c0138021004605f4570856f0ae614c4213848f0ef628c41c48ae787a60e343b64ae1800a26e43bb8b1f09ee1d5c0d88adf9286050c48dc3230ebd050e00289b90eee2c7c010802302860b9408c857502fa06c4055875709ee009c0118a3f15ce15ba0a1c2c1000a26e43bb8b1f004e008401189430286044c0558acf0eae246c27b8531147e123c3bd4143800a250c160806900ce017c0be81c7159e15d4174875b052e0a4418883730ec60ce418483070286094c2ea86989373019c02f8021000a008c4dc80d10aea044c1728943038e11cc2948296958700141018900956f05f465149b98ebe00144dc8aa7865e1d5a4dcc0210046033c4dc811303621b9a539c6950f19292e05580c5022206c43ab49b18a4a1d22494c32d0ead21ee002815f0eed20160348005121a)) (q (ReplayFast.packedGroup 6 0x5fc16582cf05c607843ad8c27140a038401c87690ee2037c11783c1071e232a065c021004612940df82e502310326064878d0d261a542ee84e506a228fa064c0050192250c032832d0eae37d403c80cb1e8a1db2065c065000a24a43a98021000a008c6fa89b68193114c23d845f058201e4334800501921d5c0dc81ef1392039458a84850a62032c4d2878d0afa15fc26383cf076603ec58a84cf0a621db4611878701ca114c00284ff021e1d3c2bf84270bd219043038aab0d66076419c828a821f1e1c0348027004a1da43b8869b0cf2043c1f181430f060e9c2d387110c6a171c39441438b3e0b44333410f8ed21dc4305860f170103ee03c80cb000a0b04064875703de272458a853103721db423d824f02a60d2c51883890eda01e402f802700420f5421e8052819701e416080c9000a1d5c0f789c909ca069c51885230f1a032c3c3847b049e315c2f4875b15021642065c38901960e343b68c570b721d6a065c027004a03ec3b68d0d01961e0a07dc027004211141ea40cb8c46169a064c0c90ea601e40df802100460b9408880ab08a6119c6ca80fa8193114c05d8bdb01f6119a03cc00501961ddc58f810f019201e40a1875f1d9e1dec2548a290ed9050e0028b1f01961ddc08784f7019201e40a180ab147e1dec2548a270ed9050e0a18e210191050e002810f0652250a087c143019200143ab81ef021e09a20a1c00512860a5c087c0050eae03240a1810f159e00141918942821f050c0028943019201e4128810f0596246a128c66901920084011811104ce094416782f884a30324010802302220014128894284cf03240108023022200144a181ff04a30ba448d41ff800a080a0a1c0050eae032c3bb80c900f207bc0a1877b09521db40ff82ef16f21d6a0ffc0c900f212a43b681ef0362001458f80250042008c08880ab12f607840ff846d047507fe06483cb03df06c4010800500461d7c56782e502210726116807b045d050e0a180ab123d050e06580050eae03240d8836d0d161ddc07a8b1f00421da43b8801700460444177875b062e07bc4bd80c7016a31f47b38e65028627742b78f2301d6067446582850459050e3b487710a7214cc36286890ef1032e0a1878d01961d7c0028925154d050e06583310ebd03de192875681970324033805f0042008c06880cb01ee0ba408889af038d03de0658005128603240688079093e1dec25a876d0eb632ac3c182cf03c22b0c3ab8595071211dc74d832d0f19036628a85270e91032e09e80c9800a2c7c034806700be009c01189c902861dec0648665056a0adc3af876303921d3c0658145128a125c298855303fe1e3468f87571202036457a83850bb605f407b874881b3019c02f806901920ad43af8005163e272433280cb028a25144a1819901b107fe298800503fe250c0cc8ca283ff25bc4928266828b119c53880fa8197019c02f806901920adc3b1800503921d3c0a1877b139201e4065849b0eee01943b38af5000a01a42ed82528197032400281430ef60ad415d82b9139201e458f8669004e1da400b80230996117c24b8531079a000c37180cb031a23f40a241c980ce017c03480c9056a1d7c15d82b90cca198c0a1877b000a272403c8b1f0392387c354835505a60d1439581ff017e02dc00889450eae313c48041ff80d2019c02f8101005e00343b68469093625120e4c143039105162b780fb935a1e32064c005163e03ec3bb80c902861dec013802303fe05143c641ff800a2c7c0648143135a15bc0e4c531175d03ee138875f02861dec03c849b0eda03240028b1f03fe03ec0e487870bf617f43a4839d03f62c3c4fc40fb82861dec0028b1f004e008c07d869883ff09c4134875e8393009c01181fe81b3019c02f81c902861dec03c849b000a272458f80270046094424b85310d2a1e3468f80d90ead09c60a1877b019200144e48271070a001458f80270046125c29886950f1a347c4808756870b09c40028b1f1392050c3bd80270046078424b85310d2a1e3468f875701a635f2138c005163e050c3bd8251804e008c07dc4e514c215ba06fc039146627ec4a5822e81b3034c13840c9800a272403c8b1f0cd205f40c6875701b203ec064875f01be132c06982510a2a09c66b6885084a319a40be800513922c7c0cc8767031a1d5c03c84cb01ee09443ad8749120207844fd85850f0503de06985270fd1037e064875f000a272406c80fb01ee038458f81990ece06140cb81430ef601e43b4877109361ddc06f875b04e22fc40f388cb189629a4135823084e31da43b8822f17e22d1a06fc02500420b8c06f823b048616e460540df804200941718bb105060ab43c380df12b6090206fc769002e16cc0ec85ed0c21032600289c901b203ec07b8b1f03321d9c0c2819702fa01e4334802500421da43b8801712f6078413887770996032459083850eb615943c385df048208fc1ba84c50f22098406f45df8ed21dc42d981d9193a1f822b2c025004216e4156823e819300144e480e105ae0ce44bd82c10cd21da43b880170aca13143c8835301921b0a2b2c75b05f6284c11844c586fa1abc14182ad0c0e1e1c130864284e300144e48b1f031a09c43ab446d85060ab43c3843104c219221c2c7690ee207d45a34271924a09a6198878c81b3001458f89c9031a1d5c0cc8185032e) (q (ReplayFast.packedGroup 6 0x336c4ce84b3092618cc06a8dc685f30a2c3b680790f12008417c8321097210f45a18e4518de1d7a190c3e9021e050c145876d05f201e43c483e700d22b4c3af82e70cde16bc3198dc685f301e43c480270046129c249428b821e2cfc3c34279852a28ca138c35d0d5d08e603c878916861d7c01c806900ce017c00280fb0ef603945bc8945020202ac05c8bbd03721d5a0a1c10f0f0e0f9c03c878900d2019c02f814304721e0c2d7876d04e20a2c13c867105ce1d7c5bc881312890a2e03c878904721e0c2d7876d000a19ac13c8a5f196e1dec3bb838d16f2114c23488f50ebd09e6002827113921e4403387690ee2005c58f855b15261dec07285390f420d54349878d15b2324c6f1427180f21e243c88067004200140118979163e156c2188a930ef614e412784b70eee15ac27284f509bd093e03c898f0f1108e60e58790828701a408783e90c6a009c01285a703b21e440e58786821f01e43c4806900ce017c0878239128a093c138876d00f21e4408487670f12294c03c879102121d9c0a1875b04f60762127c0790f12017c034806704722514087879102121d9c0a1875b000a0fa466d85a916622d64529876d093a272401c877b01ca093c32f840508063a8423b424f80f21e24173875f00d200141ba8253060e0c5c4a0423980f2043c3c881090ece050c3ad8789004e008411c87830b522d64173875f16f2322c3b68389087e0f5211cc0790f12043c3c881090ece1664138876d04f21d7c11c80ab01821d4c179824e8473050c11c4279821e01e43c4879102121664138876d0ece0b9c0a1875b04220f9c0338027004629643bd8a5f1d7509c61f485b504f1093e03c879102121d9c3c480050042008c4bc8575163e12ac745877a821f01e43c48027000a043c58f81ff0eb635640ec8211049e0a2c3b682f914a61ddc190875f04e22d0a190c0790f120bcc01080050046292c53342f9800a043c58f824f05161db40ff875b004e01e43c48d5903b2272414bc1f314410a2e0ff875b00f21e2400288ad1a5a10fc13389c90eee129c3bd8ba718ae1d5c6b9878c849f01e43c480051286093c3b68d2d087e099c3bb84bf00ca2722127c24f004e01e43c481ff1ab207643ad810f000a250c1f380790f120a2c3bb80650ea60bb4134428b80f21e240338027004609ec17684b70ebe124c15a85591692280213dc0790f12009c00289c9102a37bc3bd424f800a250c01380790f1207fc6ac81d90eb601a4033805f049e16d43b6827b139237bc032877b1bae251213dc21100f21e24134893b04e312ac52c877a84d332cc373424f80f219bc3c441ff80f21e240128021000a088c47885b70286250c0a4875305ea21c20a1c0790f1216dc012802105e224fa087c0790f1203ec3bd8143166207640ff844104ce1db4128875b000a250c0878531049e052417a875284cf01e43c48027004216d41ec4251800a250c03c87891bde1d4c654891a849f01e43c481431662076407d877b000a32dc53787771dfe1db20ffc0790f12009c0108005004625e45a889c90eda37bc3ad81a185e219da0a1c0fb0ef601e43c480250042001425784bd09721ddc4e4876d00ca1d9c0a181d91bde1d6c17882ad0b6e090a0a1c0790f12009c47b8d58821f03ec3bd844100f21e241f48005021e12bc25e84b90eee27243b680650ece050c2bf81b91cea1d5a0a1c00500f21e242578777097a27240d380cb0eae2f6c3c6410f81f61dec22080790f120084002857909ca146420487771272114c467876c81f701e453687888197143c28f874880ff144c4d8407980fe1d7c0028aa700fe1d7c03c89a504d1032627687c280ff01e402f806900ce03244a2807f19420a5a03fc05f00d2019c064894500f201fc650878c80ff032c3bd8005004201e402f806900ce03244a2876703422724072810f0a6201fc15b89d709c6297203fc07900be01a403380c9128a050c3b38561000a00840d089c901961dec072810f025e1dc400b87631202293c07d81e105c62bd4183875b0f220ce42a08a5d07c60b7c6298805020601fc1194143800a0cd43ab410f800a01e402f806900ce03244a2810f1a8214740dc8df710a212b46b6410f800a043c3ab8321028506860df82e50915050e034806700be1d8c1ae827b12dd043e02f806900ce03244a28079000a1e44497876315720c1c07d874304a503ee034805f000a14740dc88511616014a065c05f00d2019c064894500f212646f040c980f2009c011845f01921dec06580650ea61294247854d10f61e42065c767019602ac16582cf05c607fa065c00500f203243bd80270046032c697874e81971d9c00280fb0eae01e4064877b019627242b087690ee2141c08789a506721e345448c3d00f21dec01380230a62123c250876d0ac21dc43b485070d4e005c5ef87370e721cf437a814303421b640828273005e3d520a1c0790ef6009c0118531091e12843b68035020a02045ce410f81f601e4002875701921dec0138023134a1e3424b80fb00f200143ab81b901921dec298810f0eda12841be837b05060b8c3ad814303b2072c1088787045a316c27282611601050e0118980821f03ec03c8a89000a1d5c0dc80c90ef6032c4e4837d06f60a0c171875b0072312450240fb80f203243bd80050196272422f812f01ae02ec6f084a10eda) (ReplayFast.packedGroup 6 0x1664034806700be009c010800500461d34065897901aa257c5a8874b01f61dcc40a828b128a0b9c5bc895681f7001406580270b3203544af8b510e96008c010897913921d346f785c30472176a06ac0050b32008c01080cb12f227243a680d50e9600e407b806900ce017c013839d1686255c5bc8945102a1dcc0728101015602e4238851d0ead03562cc80cb004600844bc80050e9a03dc01380d50e9e072c1e5856517650356002859900460084065897913921d3403c802701f62d0c3b9895701aa03944b28a7904220f2a065c0050e9a1664013802101961d2c128895f034e0f2c2b2896484a3111413341a7800a31e43a640cb800a250c31683b301ee017c227807902121d3c07d877304a20dd43a4854b0af2069c0658ed08c5b001403c894302121d3c07d87730b320944271459980f21e220ffc1ff0f0d158e2cc85628c5316644e544958b321daa13ec59904f907b62cc849483b307b40ec4425884a0762313c5991d61188e75781d88bcf26fc0ec45df8b3238da2edcd1703b1170e56b81d88b8329240ec45bd8b323b222d9cd3503b116c62cc884a8b5f27d40ec45ad96b207622d5cae303b116a666581d88b4f38cc0ec45a59b1e07622c3c63103b116162cc8d028aeb35440ec456599b607622a9cce703b1149e6b181d88a0f35640ec44e39662076226fcac103b1132e4c081d8843b08740ec421b843607621d5c3ab03b1131631481d8892f18b40ec448f8c460762245c58703b111b62cc85c0882716940ec440b8b5a0762204c5b103b1101e2d981d887c716642e143cb8b5e07621d8c5ab03b108862cc8220875f169c0ec439b8c4e07621c2c59911cd0dd62c281d8864b16641d842538b3216f20a1c599075d043e2d481d881ef03dc002814300f21e2425e89c9095e1ddc032876709461dec22982530eda043c209840f071a11a405580bb0eae06e40a94239800a1ddc032876700f21e2417882e70eb62de43af40f78286043c203840f000a08e44a18583064a03dc3bb4325821e102c207846e81ef050c00280790f1201943a98ca9036603dc3af4239828601e43c482390eb60c06178828b0ef60f2c180428b80f2297c3c4423980ce0f9c0a1810f080e103c03c8789000a008c0108979139215e4129876d047237842af42538286043c203840b00f21e24013802109720f4a0a1c10f080e102c1f483e700f21e240348067004e008400281430eda0f4c1ea84a70b7616d42d785590eb61e1c0ec863304222b741c24143821e103c34a8142840b00144a1824100720dd20a1c1430bfe043a0a1c0790f12017c034806705162514087840f08161e3c3bd814301ea001458f83e9004e07fc3ad827b04a61e0c6ac87910f42318c19c83070ec5050e002875302861ddc102876d05172bc40874205821e101c20580790f12009c01084bf07a5050e002810f0816103c03c8789096e11c406780d10eae1d7c0a183251285050e03c8a530f11043e1f483e700f21e240348005021e050c3ad839b040a250c084874f04821d4c17a83cd0b6218cc14543cf80f21e24033805f0042008c25b89991e750a2e1458670879b01e43c482f50cdd090603c8148840b050c3ad80790f120f343b685bb004b009401080790f120bc4120800511d608121e6c39b07ce019c1e685590ef6050c3ad80790f120bc408783e900d20f8c1e786330d590f8e3c380790f1201a401380250f2218d468a8d1d0f050f360a1875b0736043c1f183cd0ed90f8e03c878900be009c01085bb094e25d21e7c07919ce1e221e6c10f0f0e01e43c481430eb60bc4002893506421dda1cdc1430eb601e43c4839b01f61e44084876705e2297a1cdc1430eb601e43c480050ef60e6c1e5894314a205244e443cb80f21e2425783c985e219c21cdc0790f1200143bb8301097212f43b689c904d21d7c1a8c0c1144509a63b680790f1238cc13443218bda2992180c0050eee01e43c480210046036c3b389791b6629ec4e4876d0b6209a668681d881b700143bb80790f12008401180650ea60bd465481190aea06cc06d4143821e01e43c480050286250c18083210ea60d44654826886a301e43c4800512860c843a984bf07d201a402f80270042008c4ba85af0c66124c1f38350870b1ab43a7432180f21e24034806700be009c0108065128a0e6c25983d3080a11ba180c0790f1200140a18943044601a4033805f004e008c3b6832101ea019401c8945070a124c180877b05ee0dd465b877e870b017c034806700ca251403c8789000a12bc24e8b1f06ea1dea180c05f00d2019c002814312860c8403289450eda00e4013802309261dec07283750efe040c0be818b06022ef21bac0e51a210c8600280790286043c3c4806700be0084011875306420dd465482ed023215d46fa81c686eb043c0a1832102860fa4033805f0042008c1ba86910a56032c29281c712c50dd600281430792250a190c78706421db21a8c00500f2250c0848dc70e9d0c8600280790f1212f458f84b70eee09a403c8789000a250c1fe824f996a1d5a0a1c0790f12050c3a9824f097e12ac190876c8697008401181190aea2d0c0d880da864301e43c48023004225e43bd8005163e294c3bb82f919661e3217cc45309ea233a145c4ab1b8d050e145876d00f21e240a1810f07d20f9c034806700be009c01182f9128a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x75c54744cb84460522228c5d30d25108e0d4807084d309a43f389d911490cfe1cd86ac84d30cfc13488d4870f18a4183433f884620d44498423106a1ea4032888704d20e1c401428f851e0cfc1b9444f8936132a211c2691006397458f431981262da40134269863209a445243fd893611ba1e7c3ab1a110c6618c8f2a86cf1abc35686591ce605ec065827706cd0f3660c898b14c50f2e02f830886330c6444383bd8182247a18cc7a9077a1f9c18c80fb0352001418b881c86330bbc55e87c90632076440e43bd9d2a22921a5c0930d610986130825b0c850cce21a86dc860b0ddc184812701f50c0619c8e3a85170304664427b862e1d82135c2f10aa509a6492832f0f91099e52f880282c3034441740c78582391c6a982c11c8e25ec1608e47151a031c3f582c11c8e21dc3c2807b84220ad416e8acb02c227f473c826b00f63512128c2ab1541093e117825b046108de11b85fe84830cc440342378ba61a5410dc5250a263092002c0050c6d0816002891883ff001446f41ef800a22220f6c005106d07960028422834700140d141d9800a08da0d3c0051b35064e00285ae828b00147464117800a2c6207dc005154503de0028af881b7001456d40d9800a2b1a06ac0050609032e00289bc812700144cd407f800a2aa203cc005012501c600289f280d3001447d4067800a264a02fc00512ed009e0028070804b0cc4459402384360eba010c53d17a215ba00bc2e30701001e0038005802e166400280cb163e07fc01085bb0e9610c401180250c1e017c3204025804216640028017004a27242dd874b00461d3c01381450e761dca02fc5dd0bd21a4c55a4027800a005c2cc80210b761d2c02f806900ce251453280170bda07fa012c00501962c7c00b81ff0b3200842dd874b0862008c034806700be009425584b70ee60ef44a24025802e34dc2cc4021802e009400b8223000a0082011c017044600142cc8409004a00864a183cd0482272200bc599000a035400b874b0aca00143a6821100f20084084894301aa166400b874b0966008c4ab82e70cea16d456e895e804700143a68079004204244a18599002e1d2c01188ad0396257a011c2b5000a1d3410880d5028a1dcc6af89c8804303542cc8005002e1d2c0a287730e9a00844e480e50aca08440118943133a29e44ab4023800a005c3a580d50b321d3c2b281450196019c01181ed1691008e00280170e9603542cc8d2d12be032c58f874d053e00845cb89c8804300142cc80cb01aa294c1e782ed12ae250c00b874b0e9a1594696895f03ee326a00bc00501aa1d342cc80f7004e0ecc00b895f00422ad4011874f0a0e0e7413d8a53096e31044a18d391db5008e00280d50b3201e408489430046294c4e44023800a01e4084894300422ad400b895f01aa05143b985990e9a00e46f780e50b5a0b9c4ab81d902010086002801712be03540a287730b321d340658b1f01ee01e4033807f0d3604242ae8943004227246f78c630b5a0dd441182e70e92255c199875701b22442010c00500f204244a185990042008c25b82f31332045c3ab80d10666255a03fc68b000a005c4af80d5028a1dcc3a68599004e1d3c2838def1392294c62086e6802f035400281450ee616640658b1f00f210c403f8ab501b6250c00b874f14a627242f480fb06720d7475e882281f72bac3574017800a032c58f807f156a036c4a180d50e9a05143b985990ed21dc400b86790a72294c2f489c90d1e1a9407287a109d213e4305861319260d54496407f800a03ec4a180d5028a1dcc3a6859914a627246f7837500fe1a5207dc00501962c7c21880d50e9a01e408480fb0e9e33943038b94828b16640138023093a124a06dc0db01a903ee00280cb163e1664010802302fa064c0cc8757139212dc4d440db86da1a2c00280cb163e1664013832d0dce1d5c1fe89c9102a08143b940d58196166407b805f004e008400280fb1392036c3a584bf073e035206dc05f00d2019c4a2800501f627242cc80db05da255c5bc874c81b7001407d89c900be01a403389450b32036c3a58145034e28743b941a7800a250c3a681a712ae32ac0028079128604243a780cb163e1664013850712be26bc12741a7800a1d341c683271aea2ad20a2c00501f62724002805f00d2019c4a280db0e9616640a284ab0ee607940d3895683cb008400280231496288a0d3c599000a12ac3b98453071a032c58f82c103de1d5c27b8464828b0d2c2cc40db8b3203dc25f839f01b503ee002874d01f61dcc0a2800500be01a403389450b3203dc1cf81a70e962de44ab81e512be08e62d68b571441079600280cb163e0e3451c41a78b32129c06d4145800a03ec3b9805f00d2019c4a2806512861d34065859901ee009c01082e712ae0e7c5bc874b094e035606a896481f7001402f806900ce251403289430e9a166407d82e715a6255a07dc00500be01a403389450e9a00140658b1f15a6255c22982cb0156051206dc0cb0b3203dc02f8027004219d406ac3d30b6a1142065c59900d2019c02f80050196128c25784b9097a1dcc4a2874b1392114c11c80d50e9a0e345bc846911ea255a06ac599000a032c25e89c900be01a403384af128a12e43a584a30ee6114c13481e512ad032e2cc80050196088c06a89430482036c52889c881ab032c18085988197) (ReplayFast.packedGroup 6 0xe0222ec7e307770b8c6d8412d911604b417f434f85c60de41bd81ad01f50bfe2f681f3052a08cc2c986491ace00341dd809a825b04b411ac311106104b61a782ff05ca04b434d831d0f8a06c40668a7f07020dec13b8ae5056625cc11a8110825b0d3c17f889116560b940d880cd01ee0dec0968092869f222c3d287cb0f8a0c44418831f111e11741a788910d2a1a4c65984e50c0215bc2e885310d66024c0da87e0869f1dd4422834f17961a0c2f682b7069a24bc63189d7170a0b6429a80e10e920a5414d86d900ba1b5c37d8bef042d117644587a5062220c418f888f0bda1dd40c281970fce1a0c1a7805d0d861bec15b834d125e318c4eb8b8505b223a429a80e1042e11745f747e782fa222c4488693196618042e886af0fc317b41b088e90fc603ec00b47cb825e0c7c44787c98d2a1a4c659860107de14b23c8c7910f891ea60d681c1004d1e463d480cd06560b3c0f087908f530ce41b6812f0f4a0cac44787df07a2176c5cb4791911e1f7c512888a8f1f035c108822307c623243038ba10cb20a0c0f9822c8bc715342464495842200e45108d3f167607c414282930e490f663ef87c481b31114024c3d9092a012206bc0d70bc6223c3ef80d88bc70cc406b41958bc60652335c07103520dea06cc32f0f89035e06b88190f1e16dc3f187ff05ce16b406c8c5f1121035e3c785b510ae16dc3f187ff05ce08140ff82cb015619ac03881a901ad19ae0be81d914321e9206cc0d90cd61e3e52087fe8cd70c3c18b881881b316dc08785b50fc6215c0a180d905e60b9c33587a50ffe37bc6ff8b111109036618780db10320c743e280d9055203da31bc5b90c6d08fe022823e8f1b1a4c44745618972128c1d643d18ac21a52033c12900cd0e7e22283b109420eac26283d10b062abc1cf44c5838206b426243ed87da001a2a4c3ab1ad60ec42a4478983820ac41be478787321c3c38d478398ea00fa3bfc4bd12751df6257866c890b0e8c2188d19090a121c017845b0a76108636086c288331064210407b883201ea0c0c41903010a3620c828c832b10640ca471788321c5a2a1c4190a851dee20c88da8ef310643f04777883234a23b9c41910f11dc620c8cf48edb10645ba419d883206720cfc419033d048e20c81228ed710646c14769883233a23b3c41917111d8e20c8de28ebf10646d2475b883233da3a9c41911951d3e20c8c7a8e0f1064383474d883232ba3a4c419170d0d2620c83488d7f106435f47438832307239ec41918951cee20c8c1a8e731064496471d88321c72137c41904dd1b1620c86c48e531064394471f88321c7a364c4190d911b6620c86d88dab106436a405d88320172369c4190da51c6e20c871a8d871064361472b88322dca392c41914d11c2620c89048e03392c44646f58882160a379c06b165d1b9e15683788dc7111c0e0805887a30eac25083d08a931114256854907560dd46c846dd875635aa04ac57d012a15e235cc2e70d13128c33846359ad218d233bc64b1d0518f625e86708c6f111432f44198832064a31ac6950c6732cc28783f08c63146c34a44c5804e01c4262865c8c5b12ec0df85828c5307ac44f430f86ba0c3a2c0c2ef0c5909460dd825083cb018c0f245618a36325a260c5610981070e2b081c2838f15840e3452d8ac214b2264c5610991130e2b084c2889b158422641c58ac207122adc5610ab515662b0855880b3160402c457b8af601622bfc57f00b115f62be80588af315e402c45838b0601620dec1bd00b107060e08058835706ac02c41ad835a01622a4c54900b1144628880588a1f143c02c450d8a1a01620dfc1bf00b1126624c8058894b129402c44a18942016225dc4bb00b1110e22180588897112c02c4447888e0162222c44500b115de2bb80588a9f153c02c45518aa201622a5c54b00b115362a680588883110402c45198a32016228fc51f00b110f621e80588a3b147402c41b3836601620dbc1b700b1148e2918058896312c402c451b8a36016225ec4bd00b1128e2518058895f12bc02c41b983720162256c4ad00b101fe03f88d701b1183615681ee897312e402c441d8286205220cc419083a16722edcda91115170e2b288170cd916262c48006872b0e546d145998d4615ba134c49f126d021e59a8a0e80cf021c033814c81ab0bd447240c98b72367202cc26900b20cac41a40598b32200c064888700b209a42e182e30bb617d440e833514ca16443e48b1f10b607842dc8de51ade076c10c80d48b871f9c62b8268884323b411880330d850c3e46b85c3061d03262cc88030c521f244808599100618a43e486b50841026e1fa8399114e10e202ccb1f04d2166440188a10bde016442d809b0fce36ac31487c912022994443409b81362cfc3d4405984d222842f78af70766228431486310fce026c3d4859910061f24424886f04d2240444382950bde190c4f68a0d039a1df416780ab17ee03243198b7301fe016402d80e10c1918ce506808108721c9439188ed177e31dc07089910d7118c62cc880304d21a2c4e08a3d106918b60dd8dde8abb036c1bc81bb0125026e04d8599100609a4345831f066a270440e87c9106a157453f4629866a09a22ffc4b51059026e2cc880301360b9413483351e11176e18f82688b87036403f45af85de17122ccc33104d115761ae8af50d5e)) (q (ReplayFast.packedGroup 6 0x2ac3da8a1103623b4c6b48bc082d31f6434a893d061226bc4fb816903fd060629c800106720d0c1c38077001600c40fa8353030234f40fd897b026e1eec49288311cca0c120c0c53900020ce41a1834d070e01dc005803103ea0d4c1aa82ef030214e4773847b1dde1834150856b010201743a28305111608dc34c821b0b8e187463486610ee210a437043058102114c2328ae90dc10a8630684e5060a1f3427b888b046e1a620fac79b0f2a1eb41568ab706f900c603b838700020d4c1aa83430a7200c44288081086e33e20e9c2c9032324f43cd82e30f2906063eb880f0dce2082040c0810add04de09b897a8143081c16b8ceb075d002e23d8eef00ee0e1c345800106a60d541a18539001600c442d82a1086e0b5c323856b0c92277424185c907fe11643628733014100c629c8ee708f63bbc0188b830dc22a2c668813b8c1632645ad83eb0ad613ec0ce40318a723b9c23d8eef0302067468540138a723b9c23d8eef00020d4c1aa86610ee21b841ff886c801700c429c8ee708f63bbc03b83870d1600041a9800b10b632ec16b820913ba120c243866108b631a407e87110e7e0e9c30e8ddb0f4637641ef873500261b1a07ec1f10d7502862b5857103221422005c53905a63b9c23d8eef06a60d541a1873b01fa002c241848101d20b5c05083b90461002e22d80a1001608c40f887528017116c0058bd30d7503f61aa83530da61b2c39d853917061b8443e845b05ae214c050c22903e22cec35d40318a7200041698ee700ee0e1c345835306aa0d0c0fa873b0da6017438687210e8a04ec16e822f01d200c45c186e119fa2a2c3308c690c3a0f7c050843b01f900c629c8ee700ba1d1423d8eef00621aec1f284810cc231a40e985cd0c390f9629c8ee708f63bbc23e83b9877215ac2b8819d09f60cde3b88666827700041a983550a723b9c0fa805d0e8a11ec7778077070e1a2c16b89dd0906121c330845b08b231a45c1861d07be04ea0fac53910a23bc209dc00106a60d541a185390ee608cc428873b0ea61c34050804f026e00541da80fd8ad604ec2b840a1833a14242b74077870e1a2c000835306aa0d341a1853908f603947778ee705a6120c243834505ba116c39d8b830dbe01dc3a98a0503ea02dc19b40778a720394243800105a60b741c384830cc231a41a983551dce0d1402e87450df61cec36f8b8308b211ec777868b069a0d0c10b81cf07ca060468580a101fa01da1f2c3e50c390e1e0008539070e03941698483090e0b74330859b18d10e1e0008539070e1c0e10886ab05a7199416984828d570b747408f4a870f0e1c22980010a72277416982d71e950c1617781b1060916be00085390b5d0e1e000834d06860ce429c86ab070e16be52282d715b90e1e1c387d70f32203c41082ad0b5e0cbc3dc44178d261a5465985fb082d1aae000834d06720e1c355438f8f2e1f541c787f48d571fcc3eb881912ce1e621c7c60d100d0cf6073833d0f25093e02384b50235080672e800681d7372c3f740578402001a01dc971000d00063d0853908f62f8c77788bf136a1aac4ed80eb01d21984340867f05b21204139859b085e15ac02b86d300ba1b843b886cb0df60fec1e287730076000410b40578a7226d43408be308f63bbc355867f117e03ac4ed82d904e61984240859b085e15ac2b880e91c7e318c02b8cbb0322066c1e283fb0e3e1b1438d87030e661424231838f0d82073c03bc97b066d01d603a80770ae10206040856a80af015c29c847b1dde26d435588510cc21a0433f8481085e0e9c2b587110e261ca43a083ff0c921872015c5390eaa1ef4655824f136a22fc35589db0d0219fc07580e905b209cc1048773085e15ac1e283fb0ee21dec38c80130055093e3aa87bd195614e41aa8353049e120c4ee86650cc2116c22c82dd18d208243b9886f086621443d183c504660fec009877b0d8e182c62b873490df1ef43b9875500ba1d140508c7d0c3902862188d7f01423262127c34306a60d543aa87bd195614e407280e905a60b5c42d819d00ba1b0c68583eb0e8a1dc4634861d0b9a093c01886c103c6074a42dc53910a23ca242bc1bf06fd214629c8f1a8fcf22e41d984af0fcd212e34589d483eb07d405e897a909303940718c450d851af663b8a6b05b2038435e48378546305c2c78bf107261dea41ac145023520be5e18752905b0c1c186835b13ed207645c83b313b21fc464f8cbc90271c946a486d4900b20144094817888a2a7a409c83f1026224419589eb11710f2e07d82ab024e0f2a409ca370f66019441f880585c62362401cdc30b211fa62fb85e50fd1030e232846b08aa115c06184610fd307ac3bd47e78a3621d23f0c51b0d2117e655885f88f971534251848c80570a8401582328f2314c421385788f1b13942bf474f867e149c2ac43d98e2e15ca1ddc1ad0a9e0162096c74f0fc604b41dd88310656223c19483d88e9f07cc2c885dd0bea1e322edcb45046511760398778825b222c096881916721f8c22e88910e9e20c42ed834302c60cac1b9888f065206641e8474f85c6045c3e286d7066a223c36cc693124e1a5236bc2e306f20dec4d980fa88bb222c59c87e30bda1174418896f06ba0b8c358837902ea03ea22ec88b0532190c5d583290f2108d63a78482825b08d4096845c8b270d8404980fb0382) (ReplayFast.packedGroup 6 0x8f2029c539086e04ec3b88c68806f002c0008343107a00ac00983390a72014c01b87d1026e0dec177807583ee1fba029c00b00020d0c41e809f005500de01b802b019e14e4000834306aa0d4c00982b513fe03d4097807509ca054c005845f179a02840398cbb00a6218c21981e880a716fc02940a18a720d0c1aa835300ea1cec02e819d0e1a1d141f585090ee20f8422c8c690dc2342c30e4075810206742b740378056004c15a89ff001600041a98355068614e403a883d111e3b3c4ee87d105ae06c4050830508a6360429c8cfd179a0ce427984e701d61ce401b88b300ee216c3f74037806e1fbc177837a81d723341d38c690e2219fc39440a18056002c000834300ea20f4009888f1d9e1f440d8809f867216bc01888b30fde01de177823480eb0cc4009402b80260cc400982b513fe002c000835306aa14e423d86690f62039458a8a2b068a29e42418487111e017433086fb0e8a31a4099859b076613240158473015625ec11281008057139410f886d0b8e1872009c53900262c540008077068600ac005833919fa277403a80dd05ae20f43e887b114fe06c404f80cd05ca369c0f08111050608ac3f74013805601dc009800b00020d541a1853901d602840c880fd01ca01d443e4191935e24743e24181824e01c207ec9c50f49028629c800106860d540058077002600ac075835308f63bbc7738dd3026601d443e8a8b05ae06440c084f910b607d203ac5391ba60004169847b1dde19e403b801306a60284040807510a213e427480fd08fa199a0e7c7130e3503f6773848305ba116c2cd83a70e221c5439486fd0b9a172413281cf01fa085a099c53901ca0d14050848681d720f43e8888f149e1ad417287ef0f6203941a2848705a61bfa015c0770026002c000835306aa0d0c29c802b01d613f441e888f02660b2c17282e30f621fbc0728031068a207a099c0ab01a232b43d840eb80ee00ac0058001068614e42b7818d01d6374c41e87b1027a223a075c00106aa14e403b8ee706a6020436987210ade06342b5847b1dde004c1a180a110fa2a2c16b813b08760f7c2d0842e814314e4169835306aa2e0c2cd86aa805714e400082d31dce11ec777835306aa114c27b8465010215ac1fa8336802702840098539005613dc79340a18026002c000835306aa0d0c075883d05ca0b8c3d887ef01ca0634706402b8026002c015888f108a1dd4000835306aa14e4050402b8026002c01581330fde0b2c05580d114361ec2099c01300020d4c1aa80eb8a7211ec7778ee7014304cc6e9402b84460cd40754013875e004c608802a80270ebc52783af070e000400980a10d3e002c19c8539054208d415681b11a6236c458a84f50f610a861d9847b0cd213041d78387001614e4150888f162a27743d880dd03621e02150c5391dce11ec77783af0026028431c800106a60a8427a84e909f205a40188c7d0e310ebe1c380130142002c00083530a720b94171802b075e0ee458a8eff0f6213d4182402b80561ed21dcc53900020b4c773847b1dde002c1aa888f0fc61e94150803901ca0404081834509060b742b4845b078a00443a943af8cd20ecc23d838705ca13245e343878002004c05083b300160d0c23d86690eca20a441e87bb13760e1c49e879b099239dc09682a101a625621c3c0010686002c41e8a4f05f220c211ac2ad06ed05a63da8a4f0fc50286000834d0686002c19c853918d2374c330883d104a1f44184812700e2027c54287b0813f0b942e24013801614e404f80a11a2a10c463486470c82214400940a19ba622ca04fc00b0cd2027c3e6884d0f0a22cc000834310720ecc23d82a109ca13d40968a4f01a60b942648472813f000434f886d0c1614e4685817d1dce11ec777800b00020d541a683430672027c407882506f60b9427484f90f32065c5fc409f8a72342c0be8ee708f63bbc218800b00020d0c19c809f107a0df436b837b05ca0a0c3f787b10c9200e461d80e507fe283411a409f80020d4c1aa84e909f2027c5fc4077801600041a983550fee1d74405867902d21fe403b880710da13a427c8c691932027e428838680ef002c40587f70eba05a43fc867918d200041aa835302660a8427a84f909d21edc1a687f3068614e4050857108661cec39c86db00ee1e5c072809e80ef1fd403b8c7d0fa90286005880b0fee1d740b487f90cf231a4000835506a604cc15084f909d21edc29c83430fea0d343f980a1197621440cb879700ee2cb43ea40a18c0e0b4c3ae87f706a60d541a1819d0e72039430a82dd0142102c62b87d4854300041a98355068614e4580856f010215ac2e4819d085203945d28738826719e429c84fd11fa376c580856b02661724214886b0e71086e152814482d31fdc3ae800b10160ecc0b487ff0cf200041a98355068614e4634818109ca13f427484f90f6e07d442882a104360e1e2f4874884371fdc1a9880704361c62150c53900020b4c35582d70b36121a10dc34d0fe6181c16985c70c2a0ec405082dd01ca1e5c6cc80cf00ce36320fac5390da61b2464c87390e421c5430a843b074e15c443e80e5033906061518b01010217a42f98b4e82d319e4000853908a60b4c3334077929e045a018c0010a721c0a005c001069a0d0c19c853900ee002c01881f503021f643eb87eb02d21f540fd897b026e))) (q (q (ReplayFast.packedGroup 6 0xf7c1d98b91093a39b21e2cb9f1a7611f2189c8071c860c4a1dfc4bd06810cce19984a3095e20043ff83b588a60e341d7c3af09ca11921d7c69510150cce405863110161ffc34a83410f2e0e3440584e50a461edc05d846a851b0d043cb82a5076a1f5401c86690fee1d740e585e90792184c3058333051a2a2429883af1002150429f841f07890ebe33c81090fea0ecc1d787ff122a1edc0dc88ff0af90ebe08487f5075e21fc286851906ea2e7a146c1090fea0ecc3fb875d07120e343ff828d10020ebc5db428d871617a454485410a7e2bcc14684350c910cce1e481090bd219e43cb803906660e241c687ff077e200447f83fe877f039461b43338d460d5419c860b0c2617a433c879700721fd43fb875d066620040728103020205f46108649084e10d421585830e721afc27284590262136a199c47b06aa182c30985e9039619e43cb803907661fdc3ae83330ffe34241d783a10f6e0efc21a842b0e7213c4347433380722c4c19983c4879317a433c868f0c821a942728790876b19a408483c90fe906a603081a902f2365a1a0c0f5054a0ecc1a0880b0cda19c41798ebf0fea0ed42368e43100e0a9426a890b152d13561ba8cb30d2a143c5cf43b581ea19c475f87d503e619c417987f501ea3afc3ea84e3052227f21a0c747131e1fd2152c2a50ff20d043fa89a7076a1f547218b4087c3181c46443b58cd216ec2658ebf0ce50e3e315865d04ee1aba1a0c7f9134e0d02169c53901ca084416e82d31a990d2e63b873a8683201c33882f10faa31e415242d98dc60d2a16bc5e909ea38bc50a8836854b318433642878cf2211a034c7d5147601a43db414585de0a1c0a2835f054a0de2168c2e5037e0dea091c38d0726048a143c37b07020d8407d4187871e1fca053c5e50bee1ca202dc3290b7e0b4405382870b020dcc0cc805b07220e0c00f821505be0b640528c7719b9029e2df838b071a0e0c00f80a70b3a0ed41db818706de15cc0cd832b0a121ccc36285e50b22077c12f8373010a0d0436a419b85ae15ca0c3c01f0b7e0e0c1c6838b05a2029c2ce83b5030e0e4463b866707c21ca42f285cf04ae16420c3c70d03361ca433d867f0a1215cc2b581870eda23121f0c4d509a215aa0cdc4d709a615aa053c173003e029c1f0853b030e066c20d85350d02398a29dc173044e14ec1f0801f06820d0c20d453b9bba10cc16bc4cf0ae1029e0b985bf07060e2c195838d003e077c05387290d8a1cfc1b787330c3e0dcc28485c0814f16fc1c682d107160cac0ef8391003e179430a859103d6097c053873706de0dcc1a086d50a8e0b5a1b7c18703361b52053c6150706007c38686bb0a12377429d836f014d14ee2b7837302ca1b2446240a798ee29ac05385ca85af10cc65d808485a30cac0b9801f0b7e0e0c1c6838b074616745458a5904e616642f2859103d60e440ef82d70a760b4435d845b88b60aec2e542d184e61b546ee819b0a120dcc39882d10b861b0216bc3a31d12121c22d86bb11820b5c58486d48b331ca4362871f0e7e1ccc3b6861f0a1216646ea45c388b6172a2e0cddd0eed16fe44a85948b63139c23245af8fde1f943ca87b51cfa1f8a2cdc9250f25160613a8dba818717dc2f2838d0ca2030a23ec62508fa31421b3c527073619640388366812f025c22645758536279a2b1c8e90fa910b64928563025a35ec3ff40838c1e0e9438a87130aea274c3218083085a1b241aa875a8aeb17842f88b6f19da1c6a2b1c7df111515160fd8cd68a7b348476644fb8d5a1abc1b0855889e70dd410dccc50d2507be0628a66800b07bc10d800482bb06141aa815c89d712ec0df811a89bb13f452b44c798e60b4c16e41e7831a320410888c9140e39841d287110d7a1aec63b827503ce0b740e4884887af3204395404385ca0344021883483d31ea42be85830aa207a21e0c18706820dca0b3c19b14690576071815d0a7a059a127c0d105d2093a1d4c3d702210ae6000897d06a614d4353871b04e6186c3898e6105b20ea415c86c10ed200bc1e044c18df21b0a240c19913d21c9407f43af89320eba23ec6af02f61562095c67b0cfa1c6a007c4570256150a004c009001e08ba220c2bb1ce110ee28185ea886f01c4562442f857624aa214c07106f9102e1bd8379035a01c2201c60f1a0e163c1da864087ff126423743e7895a11ca0cec5350d02300470f8081004206721f2c5e9152d0f7e08785c30ae90ee648589d2875f06e428e846f190a100c2c143a7837238621c3cc6b1dfd0d16289846e866f12e42e043058fda0b8c75142a18f520dfa11ac499092508ae24c848c83cb197432f85d10ac5071e0f281c6844b2f9c5ea87290a8908762d887d28233011c25d811883eb13742ac41bd8932178a0d5c1bd0356009a0f4c447004d064622380588303148c34a413b8afe15f422284c6826f06040a64133895a03f6222858281d70f9c220857f02f6157a074c4c50afd028672e8756813f12ec582407586561eea029c58100bd00de0df82ef1c2900c619887d08027111432b400180260cc4000402b88b603a42414001806e002c0008343107a00ac07a8013056a27fc5e6835306aa14e40be81b1028a15bc1f585710fa213ac09b81e100a622cc154807500621fbc17780c910c60e8c52c82d710f901d645981e100ea0aa4177840b043a) (ReplayFast.packedGroup 6 0x1a440681090fea02c440380bf0b5a0bcc3cb8a7d0162201c05f866900d2203408487f50b5a0bcc09b879701ca025209bc2a10cd201a440681090fea02c440380bf04d61f542d682f30f2e00e427187ff095e12741ba880101ca040408180ab02fa06343db8ea50f42318c19c8823026e0df205fc0b1100e02fc2db87d503e60a8413387970162201c05f85b714421f52133c069101a0a8433481090fea0efc50f8341096e099a05fc2a100d2203433481090fea02fc3cb83bf143e1eac133cf01100102fe05888070cd201a440681090fea0a8447b82970fa902c61508069101a02c4199828d095e02fa058c2670cd201a440681090fea02c43cb82f3054223bc05f42678cd201a440681090fea02c43cb82a10862202c50f8e2d100102c6034880d054210c433481090fea02c43ea826710160ee413540b1854200e405887ff08622e72133c2a1016202fe63887fe816302c440080e5017d02c6058849d00d2203415083b30cd204243fa80dd09260e840a1826b14061f5205fc069101a0a841d988011bd21e8429c8355054219a4034880d02121fd413587d500721fdc3ae8a43020606343db892510161d8c56c40b180d2203415080f50cd204243fa80b114061f5417880bf0b66127443e8800817f18e415083b300d2203420e8f10816318e407a82a1076601a440683a11d9a20547884095812a19a441182a100d2203408487f501621f541528986816302541508069101a1fdc3ae80b0801f202c27a800e816300e45218101178602fc058875305be0d2c16e40958cd209f440082a100d2203408487f504ce0bc43ea8039012a1edc05d8100812b0a843348069101a04243fa827d1002099c17887d509460604405809505421fdc3ae800e84fb0a84229827d1a1a0e3423480bb0f6e0b5c0c0880a85af19a4034880d02121fd417b82a0854b0bc408b42a1854a1fe4253880109661ffc16b8797097209f60348e771019003e1c68bf1001d025601c838d09ca140c3db81b91d0e160a007c00f08c901a604a879705ae0a843fa8069100e0d0429d84b7100209f43ff42d78ff212fc15242a1812a1e5c52987ff00d2201c1a084bf09561fe4400827d98e20ed204ac069100e03d4150827d054a0b5c4008095086219c417887d500720be440a8b9d0ffd0be613e82a50542025433882f10faa01a440383a11405025615082d710021534358809304fa070402c8095080a1ab407a866d0ce20bc43ea84f10826125c2fc8b9e85af09f415282a100d2201c23d82d70ffe19c417880e50faa37bc17c8315070e161c2d586b1075e15442a5802708862e7a1d7c5ab0b0e1ac43d4854b0b0614645cf4315807210c418a84dd0f6d0c561d983150a2a3a9424b84fa862b040408180ab02fa358217cc27d05420a9416b867105e21f546f787ff08f60ecc4058333172213ec24b8df3173d0b5e13e82a50542114c1c682f905e21f5416b83ae85f319c413ec27d09721fe4199827d0946200425c87f9095e1ffc68682a104fa128c40084b90ff212bc3ff82f784d61f5416bc38d08a61fdc3ae8469017e02c41c6845308ca13fc2a1427d85ee1fe425984a7100209f41ba87ff05420b5c405831505f21fca18ac35d0d2a32cc5838b9e85f30adc49142d798c20a8403488070fee1d7433782f105ae1f5213ec2f70ff2129c25982a1139a20043ff82a100d219a43ea82f904fa03941088ba70f6e0c54411835d14b60c2c35884e10ab10c5615b82dc85f31f5440082a104e21fcc07282b719610bde17b82a100d2201c17c826b052a1f5217cc2f90ffe127418a438786720d7416d82b70fe50c564008069100e1fdc3ae8313874629d46ad80e50426085424242f980d2201c6388a651216202a17bc069100e0a8421883e51016242c17b8a650ffd0bde24e890b0c8a181c67084fa854301a433487f500ca132c3ff82a1095e12cc18987f8854319a43fa84cb01ea0bdc33840698cd201a41a08797054206841e442a18faa315c03483410f2e300c26b87d480d310ac18a87f5070e1fe403484d511ca1e5c3ea83c509b501a621585ad070e1fe417c87970b020be43cb8525070e1fe421583150fea0a8440084a30cde239428388d700d1141e038864f1d2d0a8622f82f90a4a0e1c18a87f5085611ec26185070faa0ab446b82a08a0f0be41c387f90856141c2d642f9870e1fe425b84ab097a1ffc17c88008a4b10ac1c387f90b5a15843cb84ab100232ac2924561870e1fe421585ad0ac216063ff88e5093a39b43ea4561862a1fd41ae87f3056e024c158835f067210ac1c387f914ba200425188e500d10e1e2158afc862b10ac2d6842b062a1fe41c3852591ca1f5218ac4b3062a14921c3c53b10020e1c283cdef0f2d10ae21584d50f2d10ae28380f508560bda29dc49d095614963ff80650f2d141e47b87d505e61e5c62b84d689e30a941d9879702861f2c73644d79016135c27887ff095e34b43f08b910bf63b7a278c4d700ca1fd40f984db054a288427144db844612e425185610ff220046f7842489af202c1e287f9054a12cc25387ff10022e9c21a44d58cd20e1c3ea894911c90e1e1118341097e12dc2558e350ff21ffc400850707460e1a1e2c80b08561f541e28e170ffd10d635087b6885719a447b83c989961fd21e2c0f510160ecc1e483c5083f149454143c98446)) (q (ReplayFast.packedGroup 6 0xc6431280150cd20fc404982e700d20c3c65988230636218a049c02f03de013e00a804f11f216d43378d2d01ae027403488d7012622b402780150c720bc43ca82dd0fca348c7678be10fdd02761738afc812716d425c81e904f2205a027c02f07c20e6a017c0150cd209c4357882306720d840498071009e00bc15b844b0cba16dc0878a010fb9013e2da8880805f19a41388823005e0c5c034402f8d5e0d84038866904e2208c356801511e20b9c57e80c503ea1a5418f8862802b036c46b8319056200bc3568e830a960a3400a402f83da01a4173866f0c960b0a00ac01503da01a417380db0cd20c3c41185ad16860ecc2618ce1054100560f6806905ce16b406d88d706320ac407b80730cd20c3c41188f103a21e543da83a306ae374415b80e50306027419c8eeb05c2085447180b7072207f4017804f00290d5e0f6806905ce0d5a06dc1ed00d20b9c33788d7075a192c1dc84fb0f52036a1dcc1ed00d20b9c33783ad0ca623c406243ad83da01a447882c30d5e0d8404980710cb6112c06284fa858707b403482e70cde23c4327828d018a1a4c16143578772036a161c66903da01a4187882305ce16b447883b305420c7c3f742a1863e078a146c1ed00d20b9c2ae41ef8c9e19ba0f6c1ed03de0ecc1d68223084a0a3410882b503ee280411683391d3d0a361d981ed075a07bc111842505e6084414681ed03de0ecc1d68223084a299c6ff82f30c722de407280b905ee08dc492807f103507b615088d703da0ac406242a1855a0bc42db85ad11ae07b4121808d1c31090e150824283df23dc1d983ad084a1f940f7879514a6043406b41ef8602060a062ca1f06ae0b0c17380691bae035c3ca8669018a07ba1abc2c305ce01a46eb80d7021a0d5a1dac3310fdd0d5e6eb80d70182299c16ecb7f0fb90b0e16e82c2818b03143ca42df894e1ff2062ca67018a1e4c03f884283df1ec45b581ef0f250b0e0348dd701ae2dfc0fd8a8d05850b766eb80d70cd21ae4337830f10460c7c07b82dd12c22d2a16ec6930cee0ed2161cd530f3d0afe1f7847c83cb07941bf427580161faa059c4570166119a120c5690c91048e1cb812283c7078c3d842378f7e07c6313879283c7226c6f78862839312e43fe414593460b2a098c7b3021e375c6f7889c8243045c05688b2823f393c4014117801627643f540678a2e019a019c033185500b61088e611192045c090822f0392314c01688491a9a0b7463b811e8243084473081f103c61aec388812105be168407283a48243078c1088e6103e21aec13a811f05ba038c39282930831047e13a87050e22019415b85a1074a2c54351816506ad045e10880391442125469f8b3b03e2353414982850d82344c361410b89423422056c00b18ae1faa054c2e903b21b5c155805e812b0ce422e805e8017025400583290f99025641c800b0f9a0254197880680af0304056400b80ae002c3d6810b1116019441c80a9100e045c098410b80ae24944598a4f048102a648b805780ae0b8c403800b0f5a02a41de888a815b07ec16140a980ae08dc48688b305c6090202bc8390646201c00587ad00ca015c445400b80160ba4177811e801702a40668807064620e415a80ad066222cc0558145116a002c44b82c303c2048419c8b21040e0afc11d80410216017c5488820857f0c8c41c80fb06b604c2090c0a9019a201c191883903620ddc18b83cb104102b605480cd100e060401240a9815a20e405481b102420ddc07d82ab159a049c098c3171041048619c83a9062e010402f8820823f3c4c41c40ad864602a64038dad058d027615f811f015a02a204ace5d12bd020611d823d008e094a03dc2b513fe084403d8a668043115429a86810d4a184c26c8021012a2ec42d880810ade1b0c3758011026202743608bef02411016298854f086e1aa21f2c26b0f610f2614a83c8879f0adc60f43c98526106a1e2c79301ca1f1a09ec13d077f04b43ff407b83ee002403d43b991ae1ea2135c6930bba23a413543b58d2a32cc29640839a0e230c041426b92fe1e52061c38d0186163a11fc26b0f3501ae031806b0385021e2dc808703c208fa1d7c593069d0e1e34a84510c650d2e1918ebe86830d0431887a4868318d43d683410f3e12e419b866d0b7631e43ca43418c6a0c843d64333888a0ec4262425587262a6c12a426b86561ec40b183290b35087634584c90d2a1a4c19787bf0f26373c2fd87cd043a09ac59f87b4817f111405f42498c2e09242e743158a2206aa17cc49b079d0bde06b888a85b3111431642798a960b620e5c7ef04f222cc59f88630396159213cc7ef017a218c5bf8048817b03d43348109107a0ecc69d889b017a09e2024c86309661a6c44d80f50fde15941928b39116616d402482d3088909e60f98def0b5a09e445940bd8072213c173800f01ca040473c80bd015e324c417404b811e012a16bc607054b19747148091889a21a403180910543075411042978cd204243d9822307be375c108828d94b21e9a13ec1490f29099e5e4879a835706ac28f872c835730c42918d9282b70cac3fa413782b6055c45f40bf83560162058c51b08de153424683c70af1025670f80810da9003e3348069101a04243fa80b1100e02fc13587d5026e16b415082f30f2e138c04a8801094628ec3db87f70eba1a8400740958cd2) (q (ReplayFast.packedGroup 6 0x13e024880d100a23a43f84049909622e4078832f0fa5005600a86690c72012407c8109132a18e402480f9002a19a408480f10cd204244d0404980d20054173800f0132012407889d4809301a4173800f06620264048845f085a013c0348dd701260bc403587b1017a012204cc0990122013c0348dd701260b9c00782f100d6005415a87930fa61d5459287c7078a02dc11b87bf09c600e473c820901ae08743e840d78cf2065205bc06905ce003c04880931bfe1592048c09300d20b9c007804f0c720bdc04c809115a61e4a048c63905ee024403482e7001e2b4c049409180d20b9c007804f16d6024204cc06905ce0cbc007409380d20b9c00782f1076a01a41788093082e035a049c06905e2013c3ca82e7077a003a035c04f002a19a431c809900d603e408488410fce34b4432406b81b2036c04985b500d62dfc192409381b601a4173800f0126013c0a180b701ee043442c8ad3102a035a086c0f701b601a4173800f03f6288404940f7816e036403482e7001e07ec02786390fba1f9469d8a8d05ed02de06d80d900d20b9c00780990126013c23d80b701ee1f74686842d065e1ed207bc04f00d2036406d809908f602dc173800f01260cbc569842d046d036e27184a300d20264173800f0c72036c17b8337012603641ba834701ee0cbc34a850f035503de1a8886281b712bc271409981b201a400a86690c720cc400782e701f2042404c40d980d2013c00a86690c7216dc17880f90efa210205bc1e30fdd01ae027801500d5024e03486390cd2005402787b3021203e4173800f0682024619887b080d712e406c406980d6024431c806901f203dc06b8a4f00d6036c05b84fd0c7201a407c80f701ae24d404985ad0766013c3e38a550c0e04340f887b50b6e0a92086c06b01b602dc27e863900d203e407b80d7126a16b404983b3009e0ab411b87b4816f01ac2fa8b01016d03de035809301d717d453240db80d618e403480f9063e102c3b080d580be07040ff40b78cde01ac00a85b70133315c3f8409395fa01ac31c806901f219a419a87bf040a0c7c41140918662003a035c63900d203e400a806b03920244431868901261efc338809100d60724027812f0c7201a407c84af05ee23943cf87dd15a6036a049c1b90a46383c2058e2501d60fc2048c67100d618e403480f9009e12bc25182f701220e1c3d88e751135024603584a30392013c048809303c616b2049c06b070d024631c806901f201ac04888e503021ed2048c7d1074e1fba035c0b70126026431c806901f2035c20b863900d203e42d6804f002a16dc0d082ad0966249420f809103ca01ac2ef40998c7201a407c809301ae16b449a80b70fde226c2db82ad139a218c16b8a54812702dc04988e50fdd024e4728639016e024c04c8be1199a1f7416f8e770fc9024e05b804f012502de02780b70f6207cc57e879f151a285c3d240b7813202dc06a893505be03dc334863900d203e43df82051046317c2d640f7809e04bc19780db939e003a06acafd01aa003c05b8863065e1efc569842c81ab18e403480f9009e19a42d680db025e19bc2da80d50139036e31c806901f216b404c866901b6081462f882281b70b4c3e340b7816e08e400740d584460b240f186950406075c41640b7813218e403480f9009e2de406b85ad126a2de41d98223039610b41978236813318e403480f9002a22e447285ad0cde207400a886501e21f4c3f8804f0f663334098878e80d30cac00a8669021222e40788994809f03543e780150cd218e4034809905e602dc06d8823063e218c02788b9069a054474585ac81b70264179802f805e0764158805e816f0264529863901320bdc17985ad002a02dc00782b501b62de44328c5d0ec2081419787be81b704343ee40b785e618e417b8a1f13b21f940a287dc813b0c744114099802a19a431c80f902121fc4191800f05da32fc2d6406980d21dfc0078639013901a625e82f3037e19d41c081bf00e219540d48058805f0dec21181d8802b02dc034801505da00bc49d84ab0b5a0afc1c282c8809f226c2558414808b1a341df40158c72005407c804f008a0cac0624045809e18e400a80f901321ec402288e5064e3afa022c0990f2a18e400a80f90132011414b879e8133375c02780450c72005407c866909960f7c13e832b03c5013e5b58a17009e005431c80f90cd23b5c4788cbf04f9013e022802f021e138c1b3833f098617ec2fe8e0a808b011400a8639062203e2022c045087e11243b080cb16061abc35883f10c5615540134045808a16d41c780270cda12fc33785270c72005407c8669197e05241a5827c808b16d4696802f002a269c25f84a7057e011402780db0bfa0fc407b84df0b0a0f5420680991c1e071207bc02f134e129c02780db00c2193435681f50d29036e2da804f008a269c69685a90b0a267a027c639002a03e40278eb8818b1ec4032888e809f34b44d384bf002a129c017863901f223c409680650f2a0a440f989fd0b521bb43a74045811e137c31c801501f219a465f806100c639ac022827c805f00bc0278069016f18e400a809d864603e2049c8e50f29013e0278639002a0cac07c404f870e1dfc4788639002a03e43f787b100ca04b41ef84af028634240f1402f8972269a00ac015013a01a4187827a802b00bc02782b111ae) (ReplayFast.packedGroup 6 0x1ebc00a87ac8037006c00e8a7880a30c8c75b809303da01940b1804900a20d8c033405183da01940b180490e8e202c3cb806100a2068c64a81af03da01943cb81a30e8e202c3ae87f70a563a740558bb1010e17742fe812105320f043088192810f1d1c34b880a80c3009c065890280a307b4032808700a20184093830902c6032c024408783da019403181630092032c033c3c3060d0146013808b011201440f680650f2e1d1c4058163009216245cf86851c26019c0948801067202ac567830d147e288c0ed87f9010e048414c85ed04820dca043c4df010e32fc3ea41ed86460efa0f4c1e1045221720f2c54d009100862738020838f19e422581c10f12101419c857f0d4e13943038b010bba071a04bc0970cad078e742803082a7054c018402f85ca00ba0e8c517006105ae0b580308397145401841c9818a20f20e3c44b0562196a0e2c0bb01721ffa0dec32f0fe906e60af8a65105506ce29b85908357092c126877a83531d9441485950b1e069e0fe87e8834317942c841958fb201943f141838a1e147c5d4400f801e20220c0c3310fe905ae097831482af0a4414a883882a3056c405414993761f620a2c7ed002a09d2069c0d3006101fe3f7879500fe01240a2810d0fda19e43ac87db02a2063468f84dd09fa361458082a30bd217cc0a4871700fa21720a8c6790062240442387e2829310cc15c4145858a078402486790bea2c3431787e280ff05143ec87ef066a00c40a487e309ea0c7c3eb807f04ea17bc16a85ea8293034c0a4829d04e905263f7830f063e1f5a0a2cc39021b04341768130821b05243ec89ab028a1f8c0a487d900ca1e54334810d002a09d43e48671019a12fc16388a30fb9052649882031ab905166208b6d026319a4173827d0fb1047e0388856821b1fb4032877f0f2903f605580cd147e13dc01840f1866222da06cc1810061033e0d98030817b2acc08a409182e20c3202bc0cf00610126024880d056a02443d9805701b202f2076c7090201024604888b900922034197803101e222d40768a470fe103b6024880d064603b441f40f7924a00c2076c049101a001418b882681b3012440680d5865e10b401840bd8092275440640b78a3a00c2048c049012102c60f08901006102962fa8a0a814312b419980fc813306e40184049900a1fc40248b391169024e194803080b70db4177893d0fa900c601887cd0bda024c3db805b0179024e0188d7b0f9900c601883310f6e016c62b87b480b7028402d403180621f143e88d691b9e1a5203ac5b91101017606a840a8087018c021405b8f760cac3e8805b0062024a02dc1df0f7601743e9805b18fe1e4a02dc1930f7600c402d87bf06461edc3e2805d00ea32fc3da407581a212d4174824f008e05ac0e3405d8f760cac3e8890b00621f143dd8075014a0cac0c9805b0f7e1ef454e88e90b22163c3db87b503fa0e2402e8dcf0b8e02dc05887c70936026205bc0310f8a05f40cc824f0f2502c62b9856f07ea14cc3c3409980621f1423a80ab01a21e4c0cc8b4c80bb064c3dd80a50b1e0e2401887c500b61efc1fe80a50f76064c02d87bf0b2207f42c788e900ea00c43e2805d096a1e4c1e28199020615cc1fa807d0f0501763dd80a5153a1edc2c783890b2207ac0fe832b0fa200c43e287bd08e20d1405580d1013201743c940a58f7600c419583d10fa101d62728075016e02c427281930f7600c43e287bd0eaa16442c7833b03d60e241fd80a507fe1c7428287c70e62295422d86c08163064c3dd803100b616442c781fd014b0fec1cc870f0e620cac284407580ea1f4401887c50f76064c26684e5014a02c402d87bf09360fb2058c1bd093202c40a140b78bba17d434887d0814b134426981930cce133c1ee84e500621d543e38e89016e13a43e88483014a274406bc5910b1e07f40f586b6816f0f7426684e50f7600c405b87cd0bda164419581fd0a161cc4667858e816f1eec2b380998d2217ec54a405d8f9a06641478480807b01743104031832600f401887bb00ca1e4c04c8ed6807b00c43dd87b50f7a1d5405b8291042230241188a0118ee1b9436682bb1a9a01941b989e302ae00f465580ec816f232430380310f760ce41a186af0fa50266174833c80631ef4018809901ae1eda04cc0f701b202643e880b70cf22c340df831f021a1ee40ff87cc821f0eec038410d8c1e2e1419c8bc506ed03de04c87d1016e03643c987bd0eaa0c7c01687b90f6a03dc2c88a6506720d641ad81e10f7e36f40d387cc81ef036404c87d1016e19e4586840b0f9a036e307826113e1036604c85f50fa102de06c87d3016e02643e884f500621edc2fa811e81b300c43db87bd01af1d5417182e50f6a00b43c940b780621edc04c87d1016e0b8c3da831f11921ee43038270816f00c43db80b7075e1ed205bc0b70f261ef43aa802c816f02643e881bf063e1ee41ae837a806300c404cc0b701321edc06b8005077a1e4a06bc0990f6e2c9466b4099816e02643e686950d2632cc2ee85fb1b262b2449382e3017b23a43da40b7816e1ed43dc86930bba164418b81e1147a1eda05bc7b9016e0f3c3e940b798be1ee204ccc790f6a335c0f08a3d03f61eda049c6310f890246425880c80d712641ff858307123a1a027c25d14290126024880d100a1fc402785f513b222e2034c49b0e15))))) (q (q (q (ReplayFast.packedGroup 6 0x24bc0378143151a0004447849f1135050e25884a5006e223c44d88b3071a28b423f863a817325ec05582ef008e13ac000889b0952046c19781b080d302e405582b5076611ec0a1873b006a054c0cb84331bb2066c0344153816e126404c8cff02a5050e23d82b517760ecc0a1877905b600d406e8235115e3764034c38b0ed500ee01d80691d7105060a0812882d70fd40d7410f895a0ba406880470b1500ee034803a80db034c03682ce80d3024c19480f68077024c01d87ef021e218c034816b01a212d408483290396000465f826d113505ae07a878b052207cc119822d06860834194837313c605aa034c10f10c600ec3f780930f6201a40c5817511360ca406980b714ed062e22f82fe82eb1ec423d88630fde01a425688b3088a0d0c0cc837302fa062c06980b7039615ec0a6817504c1066614887ee80d30d0c0cc8863109e2f645cb8bf5033e226c24d81e900d21654055838912aa2d320cfc8af0a720a944da410f80761fbc087876f0f61043e1d9810e82d70da40cf410f821e0b4c049410f81260344084800104d2226a01dc093021e077c1a18373007605f417487b10332062c06980b702bf11dc0a0c6f702a5043e049803b05d20d0c11387b1021e066406984ad0281043e0be818b049e1ec2009c10f0c6a1fbc009815f10c6392444784b1002a0f8c31a88630fde0b541618cab0c0e226c32b86590aee37ac038415f876605aa087c63502be016444785190a1a043c2eb8c3082bf18d43f788631c92223c31a87b100261fbc0f982c30c0e043c5108862821f0b54222815f095a043a0b5c63510c6016444785190a1a30c431a8c3282bf004c19286350fde07cc02c888f095a111416a85db05060bac32d40598c6a004c427878b05aa117c02c84bb03921ec40af802d0fdd016631a845f02d60fa41f7852f088a004c16a82d705ee0c9402c815f041d016631a883d0392024c06781e500b10b5e2dc8445041f18d43f781f31d1e18d4175416b88be1114009863509ca05ac10786070b3a0e8416b82f70b720b0a16bc4bb09420b5c3d842f7955e367a107c4e505aa0bdc31a816b002602cc222884f0f1618e432b865b0b720a0c3f781f311d22fc463e822d0bee082c107877b0d761f0c39f80bb0c3e1ec42ce84bb0742176a17bc45f088a004c31a82d5012620f40af87ef03e63a3c175c6070585004e31a878b05aa139417b888f002607d42478093107a05ac0618863088a0ec40ed815f0cbe226c3f7828303e628fc55280ab0176202c3d882e5046600a427540138c6a0bdc447884f0f160b54272801310c60bac1c6846508d6115422b81a708c10bde31a85190a1a0fda087c10f0cb50bd6197880a85db092c120807085d7218c532888e8457079411542e183ca012216fc2051c210b76102825485af238444d42d5881e18d42e9860285a712c479942c5919207d2161c8c90fdd0afe04c8380857b08a411280268553046c08884a501e502fe0df840b07020aa4038817b017e03340bb42bb90460c5c00742b195622abc0a742af981e0b2a152c57107d619fc38b426d889e09b436e42a1855a0a7617781b107010a5e27b80c281471a0c18180a30d510a5641c863510790a3e24c81e509210a2e254832484cf099c34c40138762004a13cc4b1025202dc37a81330739099e0e88279052d072e0e58472828302dc239412980ae02dc23840f9851e1fd44c4829504ce20ac14580450aca2f240a080f915ba0844094893284cf2f240a0828b008a03e41d982670286205468a883284cf099c2d387d9167e03e20abc6070a6201220a0c1410fb20a2c022801502ae0a744158b410ac90a76334829d001e05043ec8537002a055c5198266828305044758295853a1fd20a0c40902820a2c02284af052a1e6c1f98833054220ac07c88290eca0c4a0a0c28b008a0a543cd83f310660a8441586710c460bac3fa830102820932150c4b311550a7614580d4852b19a44a388ee84db05e4136428b85161f6414787f501f22afc6958294852f0dd45d44295921620f2145c28f0fea0a5441580f918e220f43348297128e0a2c3cd4297852e287414787f5077a1e6a14bc833052a20ac14787f506a21e6c07c808919a6154a14ac969051e1fd407c8297107a17a414a84f50f3603042f542978b760a3c3fa896916ca1e6c66f8832852b12e4455428f9cb20a3c49087d8851f00541118157042214dc116428d87420eac6ab883284fb297441941c383fe0932097c12f0385053e097852c80ab04bc02a4031829e00c20a6c14d006106de0db8030834b06940184147828e00c20dac1b5006106c60d8803084f714a401840cd819a00c213cc52b0061049e093803084e31a6c1b5426d8d36156a130c69b0abd0126356804884ab1ac4024424d8d5e0122125c6b3009109062a880488473125c024423786c60122118c365009108a61b08048844b0d7c024421d8aae0122102c35d009107fe315804883eb0e6c02441f197ba089209dc015027505665f18a6a826f056409b41ef84da0f220f6c4ff04a9076e2a4839e835f0e0c3c340bf897602fa0d1c00d0f05031e00580c682c70af43144075855e01d20afc2ad0c6d04c600a837082530bac0984117802a27ba065c2f70089024e0af81ec81170394263408985ea18f2043c4b108f1019e31a811680c3218400a885e803b) (ReplayFast.packedGroup 6 0x28ec0c68c27176206841ec40c18182052a09dc69519661a4c0e888668257234441c40198096006407a812b0fb21fbc0ca83230faa01fc165832d01a504ae62b883d0652315c00c883d0646202c02580f50392034c14889c3059e2e5c19c830703ae080a06ec03901c6040a01eca150ae60a8c0b5858e8033006401e87ef0f2a0374068811f859e078447940dd8292215401ec1490032315c3d88eb9065203440f98cbf08be0dd410f8d7c8033012c0a48019135604840228c570f16213c0a9829103e631f4116820d049a012419c853116120dcc3b687270ece2bbc31f856a8033012c0a489ab0292011414f80190f160f042f68ce303e632fc0d089e918a600f200cc29f09ea31c42f481ed003219441518b0d142a059c321812b0e521b3c42982730e720dbc2b7816517e902c6653821a80970e1c025405591d21f92025c0550096037408f80b102760cbc1a7880a8163047c02a80b10095047e06e805500960b8c405814d065e047a0a6c0dd00aa012c171817681bb03740258055066a047e02c80fb0482095206ec055057a012c102814305c60c7c62c40b182860af2039c2ef1bd9012e02a804b0162037403987ee81bb012c05887ef109e1e2c29881e51136022e63e81f301ca00ac045848709060824108845911d216540538769131901ce12a884f0672081415e882500e60adc52e889b0e7a0b6c0fc8f1501ba0a3c44740b18096315c02a80b1063e0b743eb40b18a6207943f285f506622c543ea87e3066a02c42c8405981320df2025c055029a1fbc0e0804b00b206044598153023e0b9417a4181829a32e202cc14d00aa08140e0896d009701540df87ef009605dc65c88b302a601620bbc2051b8220920a6c05518ae1e540a683350095053619887d4821f146437a40bd865e1fca02cc2ed06f9012e04c80cd05ca0afc05e837b02ee012c154405580aa18c4087832900b2043c02a814d02e30c8c40580d311a501561c38054813f084c3bd4055821e015402280650656070202ac0550089022606780cd013d015608780590112053475c82e900aa05c4431809f0652033a0b8c38d0599022602c814d011222da0a6c32b021f0534318810e829b21cc0878631107a043c02c83310fea04a6069811392ba0b3a087c059008a043c31a800b022604a2087c10f0f36011441e85f5025202ec21d4113821e1e6c05d85ed0b1e0e4c0bf8635022620ac0a6883301ca114c58a8a3f01fe14c40f884e502fa171c34881e90afd053625082e10d2a079405d817f09ca060c3e189e50b8e08e40c488c304dd051e0f685f51c5e163c2c882a30d1e0e5c0f5867d0ef504a606c810f0f360114089882b107a04a441985f5063e2c54407853104aa0ce411b823114ba009c33181b7088e1e34347412983ca1284094819f0a4104a60db8190822703ac41e8cc901760362087c18100b2069c094847b02260cbc08787f48227011c25880b7019e015c0898171029904a60d3818100b220cc0f2822b03c612c405b80cf028e04a20d3c18100b2069c0f1c32f0fea253c0c0805912ba343a0cfc1e505c2067c12a4181808a01640c0883d01b20cbc69e418180b20cd4075882b03c60602107c0cd127a0b1a0f1c223019e033449e809e80b3078c02c87d883c7078c02cc32900b107a621e860083c7315c41e8635167220e20ecc2fd1265052e0fb83cc80b307643ec80590f2a0c8c3ea810d032a034c0a541d980b207641488c5703820c8c0328045016e078c31a880b01a6265c1f3886283b3315c06c883c83830e1c3d84059838207640e080cf03c6016413c804480b307a425d844500b2160a0f4c63503e62df20f1c0d9038230fa0ecc0d90fdd03e607c883a83830cac0e041c38b2207840f141c198ae1f620d3c0cf0221066602b84b1033211c20cfc2810462009a0cdc2370385066637a839c828f0f1c2bd4141857a0932088c0b70962015c0a0408f840a0932003c01505e606c40ec837b04ee0acc0478111028e2ab4003418b80e20a9a05ec1bf097602f4275417985ca05e2021c4b5008505e606682ca82eb0b940d8837b070208a4038411f8496090408f404f8e36013c142820d1cc223b2027c04f141a2f4c39c877b01c2324a027c293009e1ce20b1c24d02a7181c1624127824e0264214414f836a009a0a1c1c1198d04ee04c837a820f0aac15e40f38d2a1a4c65987c1029d03be31882e70c7a0aba064c339151214c42be857f093212c422588010f2e017c53e87f280cf1ffc272880700ce04ec40585030131002610884410012310c388871518ee1ba408340c38892196a02ac055018622ca02ac0c9107a0ba455a80d1111e033405580ef00aa226c51f84e501e6288c43140f3837e12ec08c80f302f215f2077c1cd109e1e2c27b895308ce048c2454055819220f46d380d1156a03340618121028612940df82e90cd2011c08c848b01de03ec0408219004e111c1288055081a1044244857a8187032441e82e9055a030a0a1c0d1111e0c8443140c985d2369c0a140c39b4e034444780cd0156213c3c580c910c6030c1c684ef0b2a11a422b81a714c9050e19480cd058d038e01c80e101c6039411780df15a21d4a08ac1f31412058c01983d70e7a350c1a440b983ea0932037c2ef065e06c41bd80b910c625ec05582b505de0ce41d482db0082037402f8115104a)) (q (ReplayFast.packedGroup 6 0x1fdc3cb843504ea17b42c88575067607ac07b83bf14ca055a015c33b118630d415b86c90daa1de438a86bb0672093412a86070a621674320802b08620e92013c1fb004e054406a40279af609d43ca82ad062e01043cc4025801e009c0788d7b0049009e007832f0016009c02d8c790087008c4584027801e010c01383b480b7005405880748087002c013800f12120bc44418205011e09541bd837902de01e2020c20503360df412a816f029d009e00c802704ea35ec0074027801e04c400a81fb0e0225ea011c6930d2a074408b401980160064020802303e62ce447988b302ea00bc4b5402380820064005836d004e1fbc2fa83350045009e02186690082002c00c82e5004e012c03082750bda025c218859103c2299432482830102081c52c80a9066a223c02d889a81530db4107409780c209d42f680410032009c431833501ad01860058041003205d4017896c80b7127c79940438032010c028c10d0fd9010e0058019008202a44b682e503620dec08383808083002c00c82e50082010c63c81208087006400582e500821a4c2ee836d0096008c079859101a2370a020c0c70cd60de200cc0270016012c00c80410bda35ec3fc880b152e0c7c59c833505061fcc02d81b10245010602081f3008623cc4054043808207cc1988dfd10c5010613a8041076a1f52020c04310160cd4150401980c219a4013800b0096006431c85ed1af6094c3fc8431167216443ea805b03c21924141823d048a081c0208a59057a0144400401980c219a4013804b0032088c1f185450ff2201c72488e902a61ffc2ee841f012d0066005802701ea0db400c80bd01cf0c740c340c59cae1ffa05ec00b004e0cbc00cc0190fba1f540fd8a8d01a9018600780611af6003c03ec0f1004b0054012406180fa088c01380c518f202f403040c58016005406240bd801e22c40988b79111901f603e8639004e002c073800b001e01f40768005062e02f2076c639004e03b2091c20506fd03b6005801901cf1fb4062c46d120d01f6007800b028a09d4021c2ad065e0a72013c0c50bda23a401380430fde0cd403e80c50bda035e005836d0045010e03e804b018a17b431c800b06da02c401180f300860502062c07d0016031406b81f319ae030c19a88b281af009c03e80c501ae0cd43f740d7801601f434985dd15ee253204ec02f0139031e114818b057903160058175024101f601380c500fa031c005832f100e030e0a981f30b2217741268229057a01c406140c7804e01f419787d480fb009c03e80c58bda35ec2b1407d804e01f440380b9018e03dc445407d8016009c0d8807d01721f5462b880a817307ec2c885f504ba27f43f7407d801615143ea81f302a608442c8822d0bba0a0c1be865b08920af203ac24d040a0aea013c0270402002a039c3351015014600582ef049a0954303821d0b3e03ec1038080804f002c0258223004e09d46bd85ed0032011c00280bd056e01443ff84b500ea078403e83250b1e0e241e984270c82181c0a081bb00e501f6005896905de01f404081dd12ad01f615580fb057a031203ac223004e289413a40519af61fdc3ae85ed09ee16440f581fd0b1e182409180b307261a1c3bd40278016011c17782ad0b72090c0ea81ff0b7a1962011caf7041d00660d882ef06f6041c14e400b809601440058019105610c42f681df0c9100660288023066a20f4028814b00a2002c415876500460a5c025400b80a2008c00c804b0016064c1d988290eca088c02480270f3501262f6818d0b2207ac2c788bd0aea012406b81a30b4501260918b92804f35ec3fa88290eca253c07385ed09ee16440f081eb0b1e048c397400b80a20064076879b00fa002c0fa80b900ea012419c817b004e08dc13f880f0b4a0adc13e407d80a2008c4398051029600640288023076603b402582230f3602ec27b818d10521d945d3895307260e5c082817f0166119c5d88665007e1aec39481eb04262e8a01fc6cd0e6e00fc2a3807d0ad903b600c805112a201440de802281cf17fc02240c5843a0952036c3db05160f52028c3290047031402881290fea04ac2f6802300da0112011c0c500a204ac073879b0032012c0b28a2503d607f419085ed0aea20a43b2822310560a34011872501d9008e20382890c0e008c4a141678e12204a0b2c5ed0f3620a43b282230b2229940f581fd0aea055e461874d01db03b46a386cd0d3a1b52076c9b901d905462c885dd15fd014607380c50032088c0258051027609d42f6815100db09ec0364151844604ec13a82990bda0114032879d0ea20f040c985910c22078446e8bb080a3012c06280f700a1039e00c80e712a2039c3fa81298a8a0312073c01901ce012c06280190446014413d8057025209d46bd81730b1a1fe2094c0c50096014413d80570d2217f42fd8477073a015c25a81cb1b19031600c812902a20cac0b880c482a3006409480e706460542094c0190096055c4c487f50252011441e879b09ea20a43b2814682af165c00c414d8862342c0ab86408033053400c87d906461f54086806501ea0ca417e8168803305343ec801900961e540b38165082e09d20b2c7951af605943ea41678fb201440b282750d261a5465985fb17820ca40e841658bda0ca40e1414d93b200620a5c0450d263384614414983e602ec2ca839309ee) (ReplayFast.packedGroup 6 0xc01f884f01ea00b401582ca8047009c00b8003007e03d401181e103e600ac1644023956a07340558bb1109e007c005891302ba008a013c003004e2fec66b40278006002c00b801f122600fc0558bdd1762335c0f081f303d607f40ae802700620b242f2867f0c2a006c17186a7048e2aec3eb403f800e005c005803b000620f407a866903b200fc02280d304f6313423b403f9cb2044c005891302ba1d9441480ab12862ec40e6802303fa009c40780310cfe18543538339060e1794123801a80631b143bd86ef024a1812013c683056e0d3460689d70356028a011c00b03423c54362877b0dde181421786830249005e00b813b0f61005e0018179002d00660c782c6802f002c01d8007000620f4414823f0eca25443ec8537000220cc0d08017008a244c00c85dd04ce00265468a0700120e945d881ce803325440d9401784f60582003c0070241005607b83be800f001c62b80030016042428080150609001e003800b000600944ec802502121404011814500230b8c156801706f21b640b6827100c604ba003c121000e002c0848501013a000a003c003001604240bc85008007000c0038011100e18d4039400780060cd400880190f2e001c00581930fee1d740018001004e1f540f98a2103cd009e008880b0446335c00888071016000c00c879703fa031400ec18d09ee02ec368401981ea001c008800b0326000400c87d503e6084450389fd0b2a37f411783a50526003437840198022002c07a803b0006088c0734011865e000e00c800b002217d40018807003a2c0418f84e50fe60cac3fa8099004e016409385d9050600c418587d5009a091c0f98264804f201c27283390192017c54481c70a62019a00ec5f50016033c580832b09ca1fd401b82d90faa1fe408880a50ffd006600885f511d200442fa80070016000c00c8797160213e42748679161a1ffc3fb875d00020574400801d05f21fe42c881eb03fa096c12f8257004e01042e78619007e1082020c197006a10cc042403f9cc2038410b8a430981009e0058eab0ef60ae40708a42803b17d40058b0109f213a418f8679161a23cc19d858f03d6095c00d86c50e5206bc3bd86ef1cc20384092821514861d0a00dc6150b9d006600380030022056c00585f5100e23a433c8b0d0ffe015c0d887d5063e00043f98801093e014c03b40118006201c21a880a80070cc400580070076004400182950036007445986310031007611186690c6a0c5c41282fb00b9006e005803b000e0044001829500360364459401b819e088c31a801305b2218c5bc8199111d000e0c981fb004e000a008c193003a09d4005803b002218d40e0883d0fde026431a884f03f60ad45bd888f016e04cc43183170b2a20941c880950bb10046003801d03f6000e020800b007607ec15a80010b2225ec2ca85f700220e0c00d8259007e03543d8889b111e02bc3fd86b70d76000c3608068807f0ad40fd8b7b007d0106005803b19ae20f200ec007032609d400e80410c6a0a843f7404181ea002c01d81fb000200fc2d780d500dd00fe0fd800b0b2a0e0c679801f0b2217942fb82b512f602d42318259033a1fec3bd401d801600ec0fd883d003a011413d8b8e803b18d43ec88290eca03d40fd85910bee17942ca8a8d071220ac2dc804700da109c0058cf3056a25ec05a846108c6199c2b5819d013e3c2a003c00f065e003c198800701ee0092003c00701962232003c00b02121404012803f0446003c021801505761a4c34a821b0baa001c569801c800f0bcc50e8091000d00fe007807d004609d2015c2e300fd009e0fb80f51bfa01ea012c8b7002a22ca00cc7ad0182222a005c1930016012c00c802b004a009c19a8c3f004e1e2c3d8884f007e20941028162807f063464082b70229009e0f9802711e630fa013c1f311e6084446481f30f161ec4474822d0bca0a0c0f78041186a2092012c04b00160064012802b004d00f61718dca804f009c19a87ef007e00f4412403f863a009e01387db0eb21e543f7807f02d213d40a3402785c6009c15580fb057a06941bd403d840a1b5a013c379004e0e02015c6930bba23a4005802519661a4c0258019007a180401e82750d260b7c2ee82010fb61d643ca87d70b2207ac2ba802a807b1a4c2ee88e90d2617ec34a84e50bba32cc01e826b031a01243ed8759178213342898591025a07ac0fe80bb174e33340bf81051c5e00fa024c6930bba0b8c72e82ad002e0de415e8225011a088457b823a807b1a4c2fd8cb30d2a07445e082e3055a005c1bc8027836a0af2012c0190016012c012802700921d743fb8797101617d44798335063e07840f981eb03fa1fcc3ea805b04ea15d413a858f009619a4005836d11861d34030807502aa06145e180fb007a00a41d983b704a635e42d040758e0e056436a403d807a040c27c81a280c331c40ab405b855a0102024cd7b06620c5c412832f1166010415680b8804f002c01381f30a8a2ce4403859503e634cc06187f8804f002c00c804b004e0cbc3ae87f70f2e063402d82750bda0534024405b809600640058027065e1e5c0c6805b0bba0c743f982050612395c34b811d038a1394131813e80b7012c0058019004e0cbc3cb818d0fee1d742c881eb03fa395c1df81c509ee33345d380b3176204140bf803f8d7600fa013c0270eba))) (q (q (ReplayFast.packedGroup 5 0x484005800700760a540018635001a004400987ef002a04b400480a110c6002c63e899705260a1401c81f3109e1e2c01d80dd01c605f4080806b113604dc04586d50d7e14fc57981350272029c1c583f9080100260018007001600ec14a8015025a18d400887ef03e6003400480130cd2005c43183e30b2216544cb85dd07120a0c32c83ff0c0e295444d40178006001c005803b052a005409680110c6a1fbc0098445026606b403881f31192181c59a865a802b001c31a80110fde07cc5be8015001a001c31a80110fde002c01d82950026213c3c5844503b60ec4074889b0a62022a00ac0070c6a00443f7800d109e1e2c0164011800e000c005803b052a0b8c02e8635055a25b415f400d800e002c01d8295000607040df82e5001a04b425880d1021e046c79e801305b20e74043400d8016001c31a803b052a070401b801305b2218c1c688a90fdd0026003800b00760a5400180250c6a22c407780d9000f048400a8335001200540018017000e04b4008819303e60634005801f1b0a32042ca83830019004620b87ee801b31f447485950bee1c6c0d78c051436082c6a14007802e000c00a8007007a002c07a8010800f002c01d8009002a005c00380030326044c005818d1b0a000441987651052011405580ff020a250c0708029039a06a400686bb003a20ac3b480350bca19fc124875e803b0e241d985b909360f6c35b84271175005e0048017003a1e9450b87b0803b000c00482c10279005e0018009001600ec0038045047e034400580011066127c67840098012005427b865102920072004c015066a005c00183e5002e0054001820105ca064c01782cb0016204407e801f12260c743eb81f318fa002200bc00b08be024c00a88730016117c0498829002a005c01181490fb1008e00a80170446007605d8953072e007200bc0030016117c0498007002a20a43b28297105608fc4a885370fb2244c63e8001001220cc1d883ab09520ac434a4015800600543458017004600ac07a80310066009c47940338006002c33c85f50156034c42287750fc62c0427484f9072a31f402740318006008c17182cb0006008c171801701a636c2015c0030046005c00a85f50d16002c015803102f2009c31740318006005c01181790f4900ae06680d30f49008e00b80150033000c02280d3023d005e0058287002b002c0038003002e03d401f8023002a223c06980011136009c015815d003200cc17c837510c6373c01c80df149900ae0058001113603d42ca838908ea126c1658863144200aa00ac2c10029006601580188047008c0c9402783c207cc01582c68047008c0138017003e) (ReplayFast.packedGroup 4 0x183c2c88643002e190200ec63110150016003800b0076202c3fb875d00360014006c1c1001a0046001800b0bda183c2c8833b1186190c320858f03d60a6c1fa84390e9a059c391835502b100163ea87f5000a1fcc00881928037002c00480010006001c3ae87f70033020c0c9401585ca005436c82d08023002c1a68010802f163c0fe829b013500560df82e505a20e04379827704e1004e51280028023000c5c6800a801f2ce4001400d800618e42794009800600240068b3900a100360058109040203e2004c00f000f35ec001c009015a002419a800d0012002c00380110bea000c1608099160213940098015077d004e0068009000e000c00880130bea23a407587dc802b034c0af400d80120cd4004800b000e1114008800d0bea000c04c8013002a04b458084e50b0615fc2508531162a015200ac099016e04ca009c2e3055a0afa008c00900220cd400c80088023003400880651cb10046006800b00ca1d9441480090cf217d42c88b0104ae07ac0fe84ed09fe006c217877a801b0044006879518ae0022006c009000e000c008800d05ca0cd405f401180120034003800305c60ab419a82be801b002c11f80090bea003419581b2801b00242fa80070006003400882d300890046005845f0371003600182e90012001c19a80888013)) (q (ReplayFast.packedGroup 3 0xd3c02f8339001207044088be3002213ca004c2e3028639740df897302321d2a003c001000e005c0c940078006002c0038001038200ec3ec882b0eca20a42f68011080e0a340858833162a03942f385410d462a641a9864305362e0a003c00b007600144a887d88003003c00580090002000c2f68019000e1f743ed87590fca1e54041815d0aea0be43f180130042244c0f581fd19320a240b34007800e006e10080048033001407a800b0076004c0f081d2800f002c00480010076000c41487650031001600280071016006c44c86310ffd006e00185ed0a7a002a002c00f000e006c002801d0ffd005e00580030bda) (q (ReplayFast.packedGroup 1 0x2ce400087ef0036001a000c001000a0024318812c8013001c0008005000618e400580090fb61d6400a800c8013001c00080050006002c31c82e30286) (ReplayFast.packedGroup 0 0x1930016000406d8002800300040c98003001617b420140018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2222193 : (runProg 6 (evenMask 217) (s2222193,get4 s2222193 0) p2222193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h27 h28 h30 h44 h50 h52 h58 h59 h64 h66 h73 h113 h128 h188
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u91 := (R u27 Z1341 27)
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2222193 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4026,(R u1 Z6 1),(R u1 Z6 1)⟩,Z892,(R Z1931 u166 166),(R (R Z2802 u86 86) u114 114)⟩,⟨⟨(R u7 Z343 7),Z4130,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1175 71),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u30 Z1450 30),Z2347,Z3602⟩,⟨Z762,(R (R Z1658 u94 94) u128 128),(R Z2486 u128 128),Z3929⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4061,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z969 u91 91),(R u101 (R u71 Z1997 71) 101),Z2832⟩,⟨⟨(R u1 Z396 1),Z4149,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1201,Z2254,Z3227⟩,⟨(R Z620 u5 5),(R u30 Z1510 30),Z2370,Z3689⟩,⟨Z782,Z1765,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3949⟩⟩,⟨⟨⟨Z184,Z4079,Z184,Z184⟩,Z1020,Z2051,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z456,Z1288,Z2270,Z3322⟩,⟨Z679,(R u27 Z1559 27),Z2401,Z3821⟩,⟨Z804,(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2696 u114 114),Z3969⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4111,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u30 (R u22 Z1094 22) 30),Z2126,(R u57 Z2924 57)⟩,⟨(R u27 Z496 27),(R (R (R u27 Z1367 27) u59 59) u155 155),(R u101 Z2317 101),Z3415⟩,⟨(R u7 Z722 7),Z1589,Z2435,Z3907⟩,⟨Z864,(R u37 Z1885 37),(R u22 Z2757 22),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4031,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u27 Z919 27),(R u101 Z1936 101),Z2807⟩,⟨⟨(R u71 Z363 71),Z4135,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u22 Z1186 22),Z2203,Z3129⟩,⟨Z582,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2354,Z3613⟩,⟨Z769,Z1712,(R u121 (R u113 Z2532 113) 121),Z3934⟩⟩,⟨⟨⟨Z141,Z4065,Z141,Z141⟩,Z982,Z2022,Z2839⟩,⟨⟨(R Z410 u137 137),Z4158,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1217,Z2258,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z635,(R u30 (R u22 Z1514 22) 30),Z2374,Z3701⟩,⟨Z790,Z1791,Z2678,Z3953⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4089,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u22 Z1027 22),Z2056,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z461,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2274,Z3328⟩,⟨Z696,(R u27 Z1564 27),Z2409,Z3854⟩,⟨Z809,Z1847,(R u37 Z2703 37),Z3973⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4115,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1135 7),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3052⟩,⟨(R u27 Z509 27),Z1434,Z2332,Z3430⟩,⟨(R u71 Z733 71),(R Z1604 u91 91),Z2450,Z3913⟩,⟨(R u22 Z869 22),(R u101 Z1892 101),(R u50 Z2764 50),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4051,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u27 Z926 27),(R u101 Z1940 101),Z2813⟩,⟨⟨(R u71 Z367 71),Z4139,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u22 Z1193 22),(R (R Z2219 u105 105) u123 123),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z593,(R u30 (R u22 Z1502 22) 30),Z2359,Z3644⟩,⟨Z773,(R u50 Z1728 50),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3938⟩⟩,⟨⟨⟨Z157,Z4070,Z157,Z157⟩,(R (R (R Z995 u28 28) u52 52) u148 148),Z2028,Z2850⟩,⟨⟨Z444,Z4162,Z444,Z444⟩,Z1228,Z2262,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z653,(R u30 (R u22 Z1518 22) 30),Z2382,Z3745⟩,⟨Z796,(R Z1817 u97 97),Z2682,Z3958⟩⟩,⟨⟨⟨Z288,Z4101,Z288,Z288⟩,Z1067,Z2061,Z2895⟩,⟨Z482,(R u27 Z1352 27),(R u37 Z2281 37),Z3359⟩,⟨(R Z703 u94 94),Z1569,Z2418,Z3895⟩,⟨(R u1 Z825 1),Z1865,(R u101 Z2729 101),Z3978⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4119,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1146 7),(R Z2165 u105 105),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨(R (R Z540 u73 73) u91 91),Z1438,Z2339,Z3469⟩,⟨(R u71 Z742 71),(R u30 Z1620 30),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3919⟩,⟨(R u22 Z876 22),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u22 Z2769 22),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4056,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z944,(R u37 (R u7 Z1971 7) 37),Z2821⟩,⟨⟨Z386,Z4144,Z386,Z386⟩,(R u22 Z1197 22),Z2250,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨Z597,(R u30 Z1506 30),Z2366,Z3663⟩,⟨Z777,Z1734,Z2594,Z3944⟩⟩,⟨⟨⟨Z161,Z4075,Z161,Z161⟩,Z1016,Z2033,Z2859⟩,⟨⟨Z452,Z4167,Z452,Z452⟩,(R u57 (R u27 Z1250 27) 57),Z2266,Z3318⟩,⟨Z665,Z1553,Z2388,Z3754⟩,⟨Z800,Z1825,Z2692,Z3964⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4106,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u30 (R u22 Z1085 22) 30),(R u57 Z2076 57),(R Z2907 u128 128)⟩,⟨(R (R Z490 u66 66) u73 73),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u37 Z2291 37),Z3386⟩,⟨(R u7 Z713 7),Z1581,Z2430,Z3899⟩,⟨(R u113 (R u65 Z847 65) 113),Z1869,(R u101 Z2742 101),Z3984⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4125,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1165 71),(R Z2169 u122 122),(R u57 Z3106 57)⟩,⟨Z548,(R Z1442 u91 91),Z2343,Z3501⟩,⟨(R u71 Z749 71),(R (R Z1654 u94 94) u128 128),(R Z2482 u128 128),Z3923⟩,⟨(R u50 Z880 50),(R u37 Z1908 37),(R u22 Z2773 22),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4027,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R (R Z913 u66 66) u86 86) u114 114),(R u101 Z1932 101),(R (R Z2804 u86 86) u114 114)⟩,⟨⟨(R u7 Z344 7),Z4131,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1182,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1473 u157 157),Z2348,Z3604⟩,⟨Z764,(R u37 (R u1 Z1666 1) 37),(R Z2487 u128 128),Z3930⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4062,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z970,(R u101 (R u71 Z1999 71) 101),Z2833⟩,⟨⟨(R u1 Z398 1),Z4150,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1202,Z2255,Z3231⟩,⟨(R Z621 u5 5),(R u30 (R u22 Z1511 22) 30),Z2371,Z3690⟩,⟨Z785,Z1773,(R u113 Z2621 113),Z3950⟩⟩,⟨⟨⟨Z185,Z4082,Z185,Z185⟩,Z1021,Z2052,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z458,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2271,Z3323⟩,⟨Z682,(R u27 Z1560 27),Z2404,Z3823⟩,⟨Z806,(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2697 u114 114),Z3970⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4112,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u30 (R u22 Z1096 22) 30),Z2135,(R u57 Z2925 57)⟩,⟨(R u27 Z499 27),Z1431,(R (R Z2325 u105 105) u125 125),Z3417⟩,⟨(R u7 Z723 7),Z1594,Z2437,Z3908⟩,⟨(R u22 Z865 22),(R u37 (R Z1888 u5 5) 37),(R u50 Z2758 50),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4032,(R u1 Z38 1),(R u1 Z38 1)⟩,Z921,(R u101 Z1937 101),Z2808⟩,⟨⟨(R u71 Z364 71),Z4136,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1187,Z2214,Z3158⟩,⟨Z587,(R (R Z1497 u94 94) u125 125),Z2355,Z3632⟩,⟨Z770,(R u50 Z1724 50),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3935⟩⟩,⟨⟨⟨Z153,Z4067,Z153,Z153⟩,(R (R Z991 u28 28) u148 148),Z2023,Z2841⟩,⟨⟨Z440,Z4159,Z440,Z440⟩,Z1225,Z2259,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z647 u69 69) u73 73),(R u30 (R u22 Z1515 22) 30),Z2375,Z3703⟩,⟨Z791,Z1799,Z2679,Z3955⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4093,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u22 Z1028 22),Z2057,Z2886⟩,⟨Z465,(R (R (R Z1337 u89 89) u94 94) u122 122),Z2275,Z3351⟩,⟨(R Z699 u94 94),(R u27 Z1565 27),Z2411,Z3866⟩,⟨Z810,Z1850,(R u37 Z2714 37),Z3975⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4116,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1137 7),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3098⟩,⟨(R u27 Z512 27),Z1435,Z2333,Z3443⟩,⟨(R u71 Z736 71),(R Z1605 u91 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3915⟩,⟨(R u50 (R u22 Z871 22) 50),(R u101 Z1895 101),(R u50 Z2765 50),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4053,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u27 Z932 27),(R u101 Z1941 101),Z2815⟩,⟨⟨(R u71 Z368 71),Z4140,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u22 Z1194 22),(R (R Z2220 u105 105) u123 123),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨Z594,(R u30 Z1503 30),Z2361,Z3645⟩,⟨Z774,(R u50 Z1729 50),(R (R (R u50 (R Z2564 u49 49) 50) u52 52) u178 178),Z3939⟩⟩,⟨⟨⟨Z158,Z4071,Z158,Z158⟩,(R (R (R Z996 u28 28) u52 52) u148 148),Z2029,Z2855⟩,⟨⟨Z447,Z4163,Z447,Z447⟩,(R Z1231 u86 86),Z2263,(R (R Z3262 u123 123) u128 128)⟩,⟨(R u30 Z655 30),(R u30 Z1519 30),Z2383,Z3746⟩,⟨Z797,Z1818,Z2683,Z3959⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z4103,(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,(R (R Z1072 u69 69) u86 86),(R u57 Z2067 57),Z2898⟩,⟨Z485,(R u27 Z1353 27),(R u37 Z2284 37),Z3382⟩,⟨(R Z704 u94 94),(R u27 Z1571 27),Z2420,Z3896⟩,⟨(R (R Z833 u49 49) u145 145),Z1866,(R u113 (R u101 Z2732 101) 113),Z3979⟩⟩,⟨⟨⟨Z334,Z4122,Z334,Z334⟩,(R u7 Z1148 7),(R (R Z2166 u105 105) u122 122),(R (R Z3102 u122 122) u123 123)⟩,⟨(R (R Z545 u73 73) u91 91),Z1439,Z2340,Z3472⟩,⟨(R u71 Z745 71),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3920⟩,⟨(R u50 (R u22 Z877 22) 50),Z1905,(R u50 Z2770 50),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4057,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z947,(R u37 (R u7 Z1973 7) 37),Z2824⟩,⟨⟨(R u1 Z389 1),Z4145,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u22 Z1198 22),Z2251,Z3211⟩,⟨Z598,(R u30 Z1507 30),Z2367,Z3665⟩,⟨Z778,Z1749,Z2613,Z3945⟩⟩,⟨⟨⟨Z162,Z4076,Z162,Z162⟩,Z1017,Z2034,Z2862⟩,⟨Z453,(R u57 (R u27 Z1251 27) 57),Z2267,Z3319⟩,⟨(R u30 Z668 30),(R u27 Z1554 27),Z2389,Z3756⟩,⟨Z801,Z1831,Z2693,Z3965⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4107,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u30 (R u22 Z1087 22) 30),(R u57 Z2080 57),(R Z2909 u128 128)⟩,⟨(R (R Z491 u66 66) u73 73),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R Z2299 u173 173),Z3388⟩,⟨(R u7 Z714 7),Z1582,Z2432,Z3900⟩,⟨(R u65 Z849 65),Z1870,(R u113 (R u101 Z2745 101) 113),Z3985⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4127,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1169 71),Z2170,(R u57 Z3110 57)⟩,⟨Z551,(R Z1444 u91 91),Z2344,Z3505⟩,⟨(R u71 Z751 71),(R (R Z1655 u94 94) u128 128),Z2483,Z3924⟩,⟨(R u50 (R u22 Z882 22) 50),(R u37 Z1910 37),Z2781,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4029,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z915 u66 66) u86 86) u114 114),(R u101 Z1933 101),(R (R Z2805 u86 86) u114 114)⟩,⟨⟨(R Z360 u136 136),Z4132,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u22 Z1183 22),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3123 57)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z1494 u89 89) u94 94),Z2351,Z3608⟩,⟨Z765,(R u37 (R u1 Z1672 1) 37),(R u121 (R u113 Z2525 113) 121),Z3931⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4063,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z973,(R u101 (R u71 Z2000 71) 101),Z2834⟩,⟨⟨(R u1 Z401 1),Z4151,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1213,Z2256,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z623 u5 5),(R u30 Z1512 30),Z2372,Z3691⟩,⟨Z787,Z1787,Z2626,Z3951⟩⟩,⟨⟨⟨Z186,Z4085,Z186,Z186⟩,Z1022,Z2054,(R (R Z2882 u52 52) u184 184)⟩,⟨Z459,Z1328,Z2272,Z3324⟩,⟨Z683,Z1562,Z2406,Z3824⟩,⟨Z807,(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z2699 u114 114),Z3971⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4113,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R u22 Z1099 22) u150 150),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨(R u27 Z503 27),Z1432,Z2329,Z3424⟩,⟨(R u7 Z725 7),Z1595,Z2439,Z3909⟩,⟨Z866,(R u101 Z1889 101),(R u50 (R u22 Z2760 22) 50),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4033,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u27 Z922 27),(R u101 Z1938 101),Z2810⟩,⟨⟨(R u71 Z365 71),Z4137,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1189,(R (R Z2217 u105 105) u123 123),(R u30 Z3178 30)⟩,⟨Z588,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2356,Z3633⟩,⟨Z771,(R u50 Z1726 50),(R u50 Z2560 50),Z3936⟩⟩,⟨⟨⟨Z155,Z4068,Z155,Z155⟩,(R (R (R Z992 u28 28) u52 52) u148 148),Z2025,Z2843⟩,⟨⟨Z441,Z4160,Z441,Z441⟩,Z1226,Z2260,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R (R Z651 u69 69) u73 73),(R u30 Z1516 30),Z2377,Z3742⟩,⟨Z794,(R Z1813 u97 97),Z2680,Z3956⟩⟩,⟨⟨⟨Z247,Z4095,Z247,Z247⟩,(R u22 Z1032 22),Z2059,Z2889⟩,⟨Z478,(R (R Z1338 u89 89) u122 122),Z2276,Z3352⟩,⟨(R Z701 u94 94),(R u27 Z1566 27),Z2414,Z3868⟩,⟨Z811,Z1858,(R u37 Z2716 37),Z3976⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4117,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1139 7),Z2161,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨Z515,Z1436,Z2335,Z3445⟩,⟨(R u71 Z739 71),Z1606,(R (R Z2457 u44 44) u176 176),Z3916⟩,⟨(R u50 Z873 50),(R u101 Z1896 101),(R u50 (R u22 Z2766 22) 50),Z3996⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z4054,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u27 Z935 27),Z1958,Z2817⟩,⟨⟨(R u71 Z369 71),Z4142,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u22 Z1195 22),(R Z2221 u123 123),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨Z595,(R u30 Z1504 30),Z2362,Z3651⟩,⟨Z775,Z1730,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3940⟩⟩,⟨⟨⟨Z159,Z4072,Z159,Z159⟩,Z1008,Z2030,Z2856⟩,⟨⟨Z450,Z4164,Z450,Z450⟩,(R u57 (R u27 Z1239 27) 57),Z2264,(R (R Z3263 u123 123) u125 125)⟩,⟨Z663,(R u30 (R u22 Z1520 22) 30),Z2385,Z3749⟩,⟨Z798,Z1819,Z2690,Z3960⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z4104,(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,(R u30 (R u22 Z1078 22) 30),(R u57 Z2070 57),Z2904⟩,⟨(R (R Z487 u66 66) u73 73),(R u27 Z1355 27),(R u37 Z2287 37),Z3384⟩,⟨Z705,(R u27 Z1572 27),Z2424,Z3897⟩,⟨(R u65 Z840 65),Z1867,(R u101 Z2736 101),Z3981⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4123,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1149 7),(R (R Z2167 u105 105) u122 122),(R (R Z3103 u123 123) u128 128)⟩,⟨Z546,Z1440,Z2341,Z3475⟩,⟨(R u71 Z746 71),Z1637,Z2462,Z3921⟩,⟨Z878,(R u37 Z1906 37),(R u50 (R u22 Z2771 22) 50),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4058,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z950,(R u37 (R u7 Z1974 7) 37),Z2829⟩,⟨⟨(R u1 Z392 1),Z4146,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1199,Z2252,Z3225⟩,⟨Z599,(R u30 (R u22 Z1508 22) 30),Z2368,Z3666⟩,⟨Z779,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3946⟩⟩,⟨⟨⟨Z163,Z4077,Z163,Z163⟩,Z1018,Z2048,Z2863⟩,⟨Z454,(R u57 Z1253 57),Z2268,Z3320⟩,⟨(R u30 Z671 30),Z1557,Z2392,Z3757⟩,⟨Z802,(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2694 u114 114),Z3966⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4109,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u30 (R u22 Z1091 22) 30),Z2086,(R Z2910 u128 128)⟩,⟨Z493,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u101 Z2304 101),Z3390⟩,⟨(R u7 Z716 7),Z1583,Z2433,Z3903⟩,⟨(R u113 (R u65 Z853 65) 113),(R u37 Z1875 37),Z2753,Z3987⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4128,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1171 71),Z2185,(R u57 Z3111 57)⟩,⟨Z557,(R Z1445 u91 91),Z2345,Z3506⟩,⟨Z758,(R (R Z1656 u94 94) u128 128),(R Z2484 u128 128),Z3925⟩,⟨(R u50 (R u22 Z883 22) 50),(R u37 Z1911 37),Z2793,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4030,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z917,(R u101 Z1934 101),Z2806⟩,⟨⟨(R u71 Z362 71),Z4133,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u22 Z1184 22),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3124 57)⟩,⟨Z573,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2353,Z3610⟩,⟨Z768,(R u37 (R u1 Z1677 1) 37),(R u121 (R u113 Z2529 113) 121),Z3932⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4064,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z976,Z2011,Z2837⟩,⟨⟨(R u1 Z402 1),Z4152,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1215,Z2257,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z628,(R u30 Z1513 30),Z2373,Z3696⟩,⟨Z788,Z1788,(R Z2645 u123 123),Z3952⟩⟩,⟨⟨⟨Z187,Z4087,Z187,Z187⟩,Z1023,Z2055,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z460,(R (R Z1335 u89 89) u94 94),Z2273,Z3327⟩,⟨Z685,Z1563,Z2408,Z3825⟩,⟨Z808,Z1845,Z2700,Z3972⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4114,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1129,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185)⟩,⟨(R u27 Z505 27),Z1433,Z2330,Z3427⟩,⟨(R Z728 u143 143),(R Z1600 u91 91),Z2444,Z3910⟩,⟨(R u50 Z868 50),(R u101 Z1891 101),(R u22 Z2762 22),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4050,(R u1 Z43 1),(R u1 Z43 1)⟩,Z924,(R u101 Z1939 101),Z2811⟩,⟨⟨(R u71 Z366 71),Z4138,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1191,(R Z2218 u105 105),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z591,(R u30 Z1501 30),Z2358,Z3635⟩,⟨Z772,Z1727,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3937⟩⟩,⟨⟨⟨Z156,Z4069,Z156,Z156⟩,(R (R (R Z994 u28 28) u52 52) u148 148),Z2026,Z2847⟩,⟨⟨Z443,Z4161,Z443,Z443⟩,Z1227,Z2261,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z652,(R u30 (R u22 Z1517 22) 30),Z2380,Z3743⟩,⟨Z795,(R Z1814 u97 97),Z2681,Z3957⟩⟩,⟨⟨⟨(R u22 Z264 22),Z4099,(R u22 Z264 22),(R u22 Z264 22)⟩,Z1060,Z2060,Z2892⟩,⟨Z479,(R (R (R Z1339 u89 89) u94 94) u122 122),(R u37 Z2278 37),Z3353⟩,⟨(R Z702 u94 94),Z1568,Z2415,Z3870⟩,⟨(R u1 Z814 1),Z1861,(R (R Z2722 u49 49) u181 181),Z3977⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4118,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1145 7),(R (R Z2164 u105 105) u122 122),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨Z526,Z1437,Z2336,Z3446⟩,⟨(R u71 Z740 71),(R u30 Z1609 30),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3918⟩,⟨(R u22 Z875 22),(R u101 Z1901 101),(R u22 Z2768 22),Z3997⟩⟩⟩,⟨⟨⟨⟨Z88,Z4055,Z88,Z88⟩,Z940,(R u37 (R u7 Z1962 7) 37),Z2819⟩,⟨⟨(R u71 Z370 71),Z4143,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u22 Z1196 22),(R (R Z2222 u105 105) u123 123),(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨Z596,(R u30 (R u22 Z1505 22) 30),Z2365,Z3661⟩,⟨Z776,(R u50 Z1732 50),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3942⟩⟩,⟨⟨⟨Z160,Z4074,Z160,Z160⟩,Z1015,Z2031,Z2858⟩,⟨⟨Z451,Z4165,Z451,Z451⟩,(R u57 (R u27 Z1248 27) 57),Z2265,Z3317⟩,⟨(R u30 Z664 30),(R u30 Z1523 30),Z2386,Z3752⟩,⟨Z799,Z1822,Z2691,Z3962⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4105,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u30 (R u22 Z1081 22) 30),(R u57 Z2074 57),(R Z2906 u128 128)⟩,⟨(R (R Z488 u66 66) u73 73),(R u27 Z1358 27),(R u37 Z2290 37),Z3385⟩,⟨(R u7 Z710 7),Z1577,Z2427,Z3898⟩,⟨(R u65 Z843 65),Z1868,(R u113 (R u101 Z2738 101) 113),Z3983⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4124,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1163 71),(R (R Z2168 u105 105) u122 122),(R (R Z3104 u122 122) u128 128)⟩,⟨Z547,(R Z1441 u91 91),Z2342,Z3500⟩,⟨(R u71 Z748 71),(R Z1653 u94 94),Z2463,Z3922⟩,⟨(R u50 Z879 50),(R u37 Z1907 37),(R u50 (R u22 Z2772 22) 50),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4060,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z964 u91 91),(R u101 (R u71 Z1988 71) 101),Z2830⟩,⟨⟨(R u1 Z395 1),Z4148,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1200,Z2253,Z3226⟩,⟨Z605,(R u30 (R u22 Z1509 22) 30),Z2369,Z3670⟩,⟨Z780,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3948⟩⟩,⟨⟨⟨Z164,Z4078,Z164,Z164⟩,Z1019,Z2049,Z2869⟩,⟨Z455,(R u57 Z1254 57),Z2269,Z3321⟩,⟨(R Z674 u142 142),(R u27 Z1558 27),Z2394,Z3820⟩,⟨Z803,(R (R Z1841 u52 52) u164 164),(R Z2695 u114 114),Z3968⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4110,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u30 (R u22 Z1093 22) 30),Z2117,(R Z2911 u128 128)⟩,⟨Z494,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u101 Z2311 101),Z3413⟩,⟨(R u7 Z720 7),Z1588,Z2434,Z3904⟩,⟨(R u113 (R u65 Z856 65) 113),(R u37 Z1876 37),(R u50 Z2754 50),Z3988⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4129,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1172 71),Z2188,(R u57 Z3116 57)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1447,Z2346,Z3599⟩,⟨Z759,(R Z1657 u128 128),(R Z2485 u128 128),Z3926⟩,⟨(R u50 Z884 50),(R u37 Z1913 37),(R (R Z2801 u86 86) u114 114),Z4025⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2222193 ok2222193)
