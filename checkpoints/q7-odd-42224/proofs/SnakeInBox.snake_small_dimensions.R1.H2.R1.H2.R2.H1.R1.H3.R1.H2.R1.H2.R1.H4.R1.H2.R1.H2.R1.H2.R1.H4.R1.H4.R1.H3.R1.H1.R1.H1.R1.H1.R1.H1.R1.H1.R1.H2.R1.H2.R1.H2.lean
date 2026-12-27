import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2080779 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138550948364346) (lf 57349) (lf 57349)) (lf 127554490237064) (lf 15101272277) (lf 3219847)) (node (node (lf 1695903) (lf 16913465468) (lf 1695903) (lf 1695903)) (lf 16174686383) (lf 141302345490653) (lf 3350935)) (node (lf 6715326495144419672198) (lf 139100906021021) (lf 16040943787) (lf 3219847)) (node (lf 35736342732817) (lf 1794243) (lf 811059) (lf 13087506460))) (node (node (node (lf 2483101701) (lf 14227767363) (lf 2483101701) (lf 2483101701)) (lf 1053944578930204834) (lf 14967087323) (lf 3211535)) (node (lf 10134659219) (lf 12282388643) (lf 15504007331) (lf 3244363)) (node (lf 972865490711134344) (lf 4228309039) (lf 139104396091627) (lf 10201653272)) (node (lf 3422904355) (lf 778319) (lf 17181909208) (lf 11543314476))) (node (node (node (lf 581639) (lf 16107044936) (lf 581639) (lf 581639)) (lf 8707709976289488486564) (lf 68725718556749) (lf 3391773)) (node (lf 83417800140907063963435012) (lf 3691405351) (lf 108203214782563847118798918) (lf 3440993)) (node (lf 18143888236565) (lf 1614019) (lf 7449960551) (lf 15033491552)) (node (lf 10773132750418740527108) (lf 132506252353741) (lf 16846119099) (lf 13893009460))) (node (node (node (lf 1155085) (lf 16644735060) (lf 1155085) (lf 1155085)) (lf 12819226795) (lf 9298167940976811278492) (lf 3375413)) (node (lf 6641530511650192507012) (lf 1531963) (lf 132506789404901) (lf 3211631)) (node (lf 6375596059) (lf 12027736546106338197510) (lf 141303419363565) (lf 13087473688)) (node (lf 1368103) (lf 119311307415701) (lf 1153060608667254972) (lf 123157516910646)))) (node (node (node (node (lf 1204357) (lf 647232) (lf 1204357) (lf 1204357)) (lf 32438747504683) (lf 15101272217) (lf 3285391)) (node (lf 5435957261) (lf 1080961229026328720) (lf 8302034753247350751392) (lf 3473729)) (node (lf 2214797321) (lf 139100905906333) (lf 62129722712109) (lf 3441021)) (node (lf 53330676293649) (lf 1679437) (lf 2056403) (lf 123155772080156))) (node (node (node (lf 78582687194285503361908741) (lf 15436636262) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 59926403964965) (lf 9224371956933029675162) (lf 3326223)) (node (lf 7748434236364146507923) (lf 1482805) (lf 13134568226422340206660) (lf 3211601)) (node (lf 32437539397651) (lf 105015844192430) (lf 132507057823949) (lf 12080021511)) (node (lf 15235063971) (lf 1827023) (lf 1024123) (lf 125355869110316))) (node (node (node (lf 1630343) (lf 15034081376) (lf 1630343) (lf 1630343)) (lf 1433647) (lf 139103322218715) (lf 3522845)) (node (lf 117108525670547) (lf 105015642742935) (lf 128108608413863) (lf 3539297)) (node (lf 10478164982626875817996) (lf 1613893) (lf 132507192090855) (lf 16107233392)) (node (lf 99517413499043) (lf 5704933395) (lf 208915598884972) (lf 126455917625396))) (node (node (node (lf 86321394720901) (lf 131956428636256) (lf 86321394720901) (lf 86321394720901)) (lf 8781505959783715651750) (lf 6510338079) (lf 3522869)) (node (lf 7822230220957885309060) (lf 138001528627387) (lf 16175145191) (lf 3441009)) (node (lf 14966595743) (lf 44535120437257) (lf 9445818464107210014896) (lf 116558433779736)) (node (lf 11745419427) (lf 14564352199) (lf 1720442135784570942) (lf 16644489270)))) (node (node (node (node (lf 1335431) (lf 15301640256) (lf 1335431) (lf 1335431)) (lf 10994736874783114616866) (lf 136903762026649) (lf 3416479)) (node (lf 82209907429036952849055752) (lf 3959873587) (lf 7181475939) (lf 3227975)) (node (lf 119307280507029) (lf 35738356244535) (lf 62129722662957) (lf 3359103)) (node (lf 123705863938201) (lf 5436448781) (lf 1728691) (lf 16644276252))) (node (node (node (lf 13221601413) (lf 2031811) (lf 13221601413) (lf 13221601413)) (lf 11068532859376786292772) (lf 68725718605909) (lf 3227927)) (node (lf 46732801122323) (lf 103915996995733) (lf 13134568224772871192612) (lf 3424597)) (node (lf 10404368998033204142098) (lf 4362592305) (lf 139104127590573) (lf 12483354682)) (node (lf 8338730055520019054755) (lf 62127843418185) (lf 1007707) (lf 138550008840236))) (node (node (node (lf 40133852209157) (lf 2031695) (lf 40133852209157) (lf 40133852209157)) (lf 7449468971) (lf 139103322218709) (lf 3227943)) (node (lf 117108525703317) (lf 100617260679318) (lf 1044962122311188646) (lf 3457381)) (node (lf 121506572230797) (lf 55530236715013) (lf 1076488969238724782) (lf 16912539772)) (node (lf 15369347237) (lf 1728659) (lf 141304224768237) (lf 102266795671606))) (node (node (node (lf 253969) (lf 131956697071716) (lf 253969) (lf 253969)) (lf 62126769446959) (lf 1843297) (lf 3211577)) (node (lf 10256632915856606773254) (lf 9224227824150619963546) (lf 16712016101) (lf 3539313)) (node (lf 14966579351) (lf 99135754527527676485861384) (lf 1007735) (lf 131951596797976)) (node (lf 15503581351) (lf 118761350283414) (lf 141304224751857) (lf 12482838586)))) (node (node (node (node (lf 873787397950718084) (lf 16912449600) (lf 873787397950718084) (lf 873787397950718084)) (lf 102816082649251) (lf 6241869907) (lf 3522821)) (node (lf 1204243) (lf 12550840499) (lf 15504023779) (lf 3424585)) (node (lf 119307280490633) (lf 4362592287) (lf 68726792429613) (lf 3473791)) (node (lf 1008894837821472912) (lf 13758931085) (lf 7986798647) (lf 102266124582956))) (node (node (node (lf 7231862348606289805445) (lf 14227767368) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 130303739125925) (lf 53332555767837) (lf 3522841)) (node (lf 46732801155093) (lf 99517749035156) (lf 1044961022799544484) (lf 3359067)) (node (lf 120409073885339) (lf 565315) (lf 7584211051) (lf 1695751)) (node (lf 55528894275619) (lf 53331750363153) (lf 16980599019) (lf 12080144436))) (node (node (node (lf 9731907717) (lf 123159530176596) (lf 9731907717) (lf 9731907717)) (lf 11879702695) (lf 139103053717709) (lf 3457325)) (node (lf 99516339626117) (lf 4362526745) (lf 62129454243941) (lf 3408231)) (node (lf 8117414157133615939724) (lf 954875284410613892) (lf 13577312605488510992464) (lf 100065759117336)) (node (lf 99517413499013) (lf 12544200349672429731860) (lf 1153060609606910172) (lf 12214403126))) (node (node (node (lf 1695889) (lf 16644882534) (lf 1695889) (lf 1695889)) (lf 62126769446929) (lf 12986944728738600517712) (lf 3440955)) (node (lf 10671562903) (lf 103916399665309) (lf 109412288176133265261609002) (lf 3506547)) (node (lf 35736342749213) (lf 1794253) (lf 1007715) (lf 98966515908636)) (node (lf 15637733541) (lf 53332287332425) (lf 141304157634800) (lf 125356808634426))))) (node (node (node (node (node (lf 155653) (lf 548928) (lf 155653) (lf 155653)) (lf 127555161342088) (lf 16711885013) (lf 3227907)) (node (lf 1695919) (lf 11879686289) (lf 141302345490593) (lf 3375425)) (node (lf 1253401) (lf 103915996946589) (lf 9224444023324234498218) (lf 3375485)) (node (lf 53328528777233) (lf 1925315) (lf 679987) (lf 10469572636))) (node (node (node (lf 4630585349) (lf 14228676692) (lf 4630585349) (lf 4630585349)) (lf 1417261) (lf 14832853147) (lf 3244303)) (node (lf 10403094675) (lf 12282388627) (lf 15772442787) (lf 3260747)) (node (lf 972865490711117960) (lf 4228309023) (lf 139104127639781) (lf 10470088732)) (node (lf 87650737709102135901454371) (lf 909391) (lf 16712007896) (lf 13892943916))) (node (node (node (lf 1122439) (lf 2031688) (lf 1122439) (lf 1122439)) (lf 8707655931444491223180) (lf 51132995575837) (lf 3440925)) (node (lf 86321931657363) (lf 4228309031) (lf 108203214782563847118798886) (lf 3473761)) (node (lf 51129505521677) (lf 1630403) (lf 7449960495) (lf 15301927012)) (node (lf 11611185315) (lf 132506252353681) (lf 1135045110511911098) (lf 116560312827956))) (node (node (node (lf 24740957921293) (lf 138552693194836) (lf 24740957921293) (lf 24740957921293)) (lf 12819226791) (lf 9298154428528259072156) (lf 3424565)) (node (lf 7822122132367603810436) (lf 11585104751532957909034) (lf 136904835916005) (lf 3285391)) (node (lf 6375858207) (lf 1035941177349128326) (lf 141303419363505) (lf 10201137176)) (node (lf 56628540137507) (lf 990910679573217476) (lf 8255299679) (lf 125356540198966)))) (node (node (node (node (lf 1335429) (lf 1695808) (lf 1335429) (lf 1335429)) (lf 32438613270563) (lf 16711884953) (lf 3293443)) (node (lf 2214731785) (lf 1466419) (lf 9445746397715736690848) (lf 3506497)) (node (lf 84628054144109948558278664) (lf 1135011022429913260) (lf 68726792478821) (lf 3473789)) (node (lf 88521357631641) (lf 5436448837) (lf 2056371) (lf 125354795368476))) (node (node (node (lf 10000343173) (lf 16107044931) (lf 10000343173) (lf 10000343173)) (lf 26941055082509) (lf 1810525) (lf 3408145)) (node (lf 1220629) (lf 3557072917) (lf 13134568226422340206628) (lf 3342673)) (node (lf 50029725442067) (lf 105015844192414) (lf 132507057823917) (lf 12080701492)) (node (lf 11476983971) (lf 1958095) (lf 8389615707) (lf 126455380754476))) (node (node (node (lf 1122313) (lf 15302516836) (lf 1122313) (lf 1122313)) (lf 3288719403) (lf 139103053766869) (lf 3359011)) (node (lf 117110136283283) (lf 855784546461073558) (lf 131407143526599) (lf 3375461)) (node (lf 10478164982626875768844) (lf 46734412161093) (lf 132507192058031) (lf 2031623)) (node (lf 125906229436579) (lf 1745107) (lf 208915598884956) (lf 131953475846196))) (node (node (node (lf 95118293082253) (lf 16644833376) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 15101321435) (lf 3359031)) (node (lf 1237015) (lf 7010609527555859234970) (lf 16712016103) (lf 3457393)) (node (lf 12819095707) (lf 48933703852041) (lf 9445818464107209818288) (lf 123155503644696)) (node (lf 12282290339) (lf 14564253847) (lf 1720442135784439870) (lf 138550679928886)))) (node (node (node (node (lf 1335443) (lf 15435874368) (lf 1335443) (lf 1335443)) (lf 102816082665643) (lf 136904298930329) (lf 3449251)) (node (lf 10805715081) (lf 3959840803) (lf 6778806307) (lf 3342663)) (node (lf 88520954929289) (lf 4362592315) (lf 68727060930605) (lf 3383707)) (node (lf 123705863905425) (lf 5167947789) (lf 137454121795762) (lf 138548935098396))) (node (node (node (lf 11074183301) (lf 16912449603) (lf 11074183301) (lf 11074183301)) (lf 11068532859376786292748) (lf 51133398294557) (lf 3277079)) (node (lf 29139004497941) (lf 103915996881045) (lf 13134568226422339960868) (lf 3473749)) (node (lf 10404369013426501148690) (lf 4362592289) (lf 139104127393965) (lf 524295)) (node (lf 1351717) (lf 62128917192781) (lf 1007675) (lf 100067638165556))) (node (node (node (lf 40133852274697) (lf 2031823) (lf 40133852274697) (lf 40133852274697)) (lf 4228243495) (lf 123709890928797) (lf 3326251)) (node (lf 99516071190661) (lf 104465886920854) (lf 1071984270166769830) (lf 3506533)) (node (lf 121508719763613) (lf 46734412128261) (lf 1974385) (lf 85772107743256)) (node (lf 12148056197) (lf 1744981) (lf 141304224653533) (lf 12214337590))) (node (node (node (lf 9961593105864873607174) (lf 16644866148) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416605713) (lf 53332690051105) (lf 3227961)) (node (lf 87421443301523) (lf 9224218816401005428890) (lf 16712081641) (lf 3359091)) (node (lf 14966841503) (lf 12175328519692063703106) (lf 974947) (lf 16644243480)) (node (lf 15503646887) (lf 122060287819926) (lf 141304224751841) (lf 13893058618)))) (node (node (node (node (lf 1089541) (lf 1597512) (lf 1089541) (lf 1089541)) (lf 129205167022243) (lf 6241869851) (lf 3547567)) (node (lf 1812111379) (lf 12148170915) (lf 15772459235) (lf 3457353)) (node (lf 720660063086346376) (lf 4228341815) (lf 59930162339885) (lf 3506559)) (node (lf 1335331) (lf 15906611405) (lf 141303956185305) (lf 11543248940))) (node (node (node (lf 73735) (lf 15033172040) (lf 73735) (lf 73735)) (lf 130303739125901) (lf 68725987057741) (lf 3195163)) (node (lf 46731190509573) (lf 846776247694688404) (lf 1062977070777794724) (lf 3318163)) (node (lf 120409073868947) (lf 581699) (lf 7584211047) (lf 1695879)) (node (lf 55528894341157) (lf 62127843385361) (lf 16980599003) (lf 13087703092))) (node (node (node (lf 10268778629) (lf 125358553464916) (lf 10268778629) (lf 10268778629)) (lf 12819243183) (lf 139103053717661) (lf 3522861)) (node (lf 117108525670533) (lf 4362510361) (lf 57731273498697) (lf 3457383)) (node (lf 8117414155484147122316) (lf 1026932878448541828) (lf 13577312605488510992432) (lf 102264782405656)) (node (lf 125906229502117) (lf 12544182333624451366932) (lf 1153060609606910140) (lf 12214460470))) (node (node (node (lf 1302663) (lf 138553901154406) (lf 1302663) (lf 1302663)) (lf 11215908654132681342992) (lf 12986944728738600517664) (lf 3473723)) (node (lf 12282175639) (lf 139100906021045) (lf 16040960235) (lf 3252619)) (node (lf 53330676293663) (lf 1925325) (lf 1007699) (lf 100066027552796)) (node (lf 15637733513) (lf 53332287332377) (lf 141304157634784) (lf 126456320278586))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1597504) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127555161325704) (lf 14564368537) (lf 3252619)) (node (lf 927837191354318982) (lf 16174686381) (lf 123709890896033) (lf 3408193)) (node (lf 2214797333) (lf 139100905971885) (lf 1941613) (lf 3391869)) (node (lf 53330676293661) (lf 1925339) (lf 13651140118577370775602) (lf 13892812828))) (node (node (node (lf 2483200005) (lf 15033983072) (lf 2483200005) (lf 2483200005)) (lf 26941055131661) (lf 14967070931) (lf 3260687)) (node (lf 14161191059) (lf 12550824099) (lf 1876069) (lf 3342667)) (node (lf 1269787) (lf 105015911309487) (lf 139104127639725) (lf 11543085063)) (node (lf 11208532131) (lf 1712335) (lf 140754200363224) (lf 116559775957036))) (node (node (node (lf 1237127) (lf 16912449608) (lf 1237127) (lf 1237127)) (lf 8707709974640019669132) (lf 68725718556701) (lf 3473693)) (node (lf 99516071190675) (lf 4228309015) (lf 108203214755541699262988326) (lf 3490145)) (node (lf 10477894764999764770828) (lf 1728707) (lf 7449927727) (lf 15436144742)) (node (lf 12148056227) (lf 1728595) (lf 2072701) (lf 123157382692916))) (node (node (node (lf 24740957888517) (lf 125359358771296) (lf 24740957888517) (lf 24740957888517)) (lf 16040452263) (lf 1826911) (lf 3473717)) (node (lf 7822230220957885309074) (lf 11585104751532957909018) (lf 15638257893) (lf 3375473)) (node (lf 10805829783) (lf 40136939708425) (lf 141303419347121) (lf 10201194520)) (node (lf 56628540203047) (lf 990910679573217428) (lf 7449862207) (lf 126456051843126)))) (node (node (node (node (lf 1597573) (lf 14227767360) (lf 1597573) (lf 1597573)) (lf 58826892337187) (lf 136904298930389) (lf 3326211)) (node (lf 3288473609) (lf 3691421747) (lf 1859683) (lf 3522881)) (node (lf 88520954929301) (lf 1135011022429847708) (lf 68727060930661) (lf 3506557)) (node (lf 123705863954585) (lf 6241787981) (lf 1859795) (lf 126454307012636))) (node (node (node (lf 11074084997) (lf 16107724912) (lf 11074084997) (lf 11074084997)) (lf 59926672416781) (lf 53332555817045) (lf 3277077)) (node (lf 46730922074131) (lf 1387137825643986964) (lf 107598382910851810972958756) (lf 3375445)) (node (lf 50031738724379) (lf 105015844126878) (lf 139104396091597) (lf 12214255623)) (node (lf 15235080355) (lf 1712209) (lf 8389615675) (lf 131952938975276))) (node (node (node (lf 13745036271621) (lf 15436734566) (lf 13745036271621) (lf 13745036271621)) (lf 3288719399) (lf 139103053766813) (lf 3457315)) (node (lf 86321931657349) (lf 104465887019174) (lf 1071984270166999238) (lf 3391845)) (node (lf 88521223397525) (lf 55530505183301) (lf 1080995317913600174) (lf 2031751)) (node (lf 12148121765) (lf 14295916691) (lf 1711436586065690716) (lf 16644472884))) (node (node (node (lf 95118293049477) (lf 138553498501216) (lf 95118293049477) (lf 95118293049477)) (lf 35737416622125) (lf 15101321375) (lf 3408183)) (node (lf 84022336846697872777953286) (lf 9224227824150620029098) (lf 136905372803301) (lf 3482023)) (node (lf 14966579355) (lf 99135754527527676485877828) (lf 9445818464106941382832) (lf 125354526933016)) (node (lf 15503515811) (lf 122060287918278) (lf 1720442135247568958) (lf 12482773050)))) (node (node (node (node (lf 1597587) (lf 16107044928) (lf 1597587) (lf 1597587)) (lf 102815948431523) (lf 1117015867454554264) (lf 3482023)) (node (lf 11879456905) (lf 3959840787) (lf 7181492323) (lf 3375433)) (node (lf 119307817394327) (lf 4362592311) (lf 62129722466349) (lf 3408255)) (node (lf 725166411895472272) (lf 14832738501) (lf 974951) (lf 98967589650476))) (node (node (node (lf 13221666949) (lf 16913031292) (lf 13221666949) (lf 13221666949)) (lf 11068532859376786243596) (lf 53332555767885) (lf 3408153)) (node (lf 46731190542357) (lf 103366241173668) (lf 1062977070778040516) (lf 3490133)) (node (lf 102815008792731) (lf 4362477601) (lf 8855504637150434525356) (lf 1105984)) (node (lf 29140078338083) (lf 53331750395921) (lf 8255266875) (lf 102266661453876))) (node (node (node (lf 9739988966106397196292) (lf 16912449615) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7449600047) (lf 139103322218701) (lf 3391789)) (node (lf 117108257235077) (lf 4362526773) (lf 1071983720075411622) (lf 3539301)) (node (lf 6936696433977169445004) (lf 125908377182341) (lf 62129856913457) (lf 94568200896536)) (node (lf 15369412773) (lf 46734814781461) (lf 141304224653501) (lf 12214362166))) (node (node (node (lf 1302673) (lf 138553766936676) (lf 1302673) (lf 1302673)) (lf 62126769446957) (lf 53332690018337) (lf 3359035)) (node (lf 100615582834835) (lf 9224227823600260169882) (lf 1117024664621465828) (lf 3391859)) (node (lf 1318945) (lf 1695949) (lf 974931) (lf 138548666662936)) (node (lf 127005875298467) (lf 122059885166742) (lf 141304224686305) (lf 116560715481146)))) (node (node (node (node (lf 872488965) (lf 1695811) (lf 872488965) (lf 872488965)) (lf 1053937981860438178) (lf 6107586587) (lf 3178761)) (node (lf 3422773267) (lf 12148170899) (lf 15369789603) (lf 3490121)) (node (lf 972865490711134356) (lf 4228341807) (lf 68726792233005) (lf 3539327)) (node (lf 2617548835) (lf 663631) (lf 140754200363224) (lf 11543273516))) (node (node (node (lf 188423) (lf 15301640264) (lf 188423) (lf 188423)) (lf 130303739076749) (lf 53332555702301) (lf 3277083)) (node (lf 46732801187861) (lf 103366241058964) (lf 1892455) (lf 3375457)) (node (lf 981871590655615122) (lf 680003) (lf 62129856897071) (lf 14227767303)) (node (lf 55528357404677) (lf 62128917192721) (lf 16980598971) (lf 12080185396))) (node (node (node (lf 10268844169) (lf 126458065109076) (lf 10268844169) (lf 10268844169)) (lf 16040468655) (lf 139103053652125) (lf 3178801)) (node (lf 117110136348821) (lf 171528109342772) (lf 62129454243913) (lf 3506535)) (node (lf 8117414157133615890572) (lf 1630279) (lf 13577312605488242360368) (lf 10201071640)) (node (lf 125905692565637) (lf 12544200348022960848916) (lf 1153060609606779068) (lf 13893025846))) (node (node (node (lf 1433735) (lf 16644964464) (lf 1433735) (lf 1433735)) (lf 11216124826914795126800) (lf 12986944728738332016672) (lf 3506491)) (node (lf 12282159251) (lf 103916399599773) (lf 16040943843) (lf 3449251)) (node (lf 35736342732825) (lf 1794255) (lf 1007667) (lf 102265050841116)) (node (lf 96768164659336) (lf 48933972287513) (lf 141304157569248) (lf 131953878499386))))) (node (node (node (node (node (lf 1106053) (lf 589888) (lf 1106053) (lf 1106053)) (lf 1400875) (lf 16711950553) (lf 3260675)) (node (lf 1187857) (lf 16174686353) (lf 141302345474209) (lf 3440961)) (node (lf 1677893641) (lf 139100905971869) (lf 62129722712165) (lf 3416479)) (node (lf 53330676293657) (lf 1053962173398220994) (lf 2056419) (lf 116558702215196))) (node (node (node (lf 4630814725) (lf 15302418532) (lf 4630814725) (lf 4630814725)) (lf 59926672416811) (lf 14967070875) (lf 3293455)) (node (lf 14161207443) (lf 12550824083) (lf 59930162274341) (lf 3178833)) (node (lf 32437673631771) (lf 105015911309471) (lf 139104396091621) (lf 11543830572)) (node (lf 11476967587) (lf 1695943) (lf 2056315) (lf 123156845821996))) (node (node (node (lf 1368199) (lf 14228774996) (lf 1368199) (lf 1368199)) (lf 8707709976289488437388) (lf 123709890978005) (lf 3490077)) (node (lf 99516339626131) (lf 93696104730988573316399126) (lf 108203214782563297027211302) (lf 3514795)) (node (lf 10478164982626875818004) (lf 1859779) (lf 110620845065368920025317422) (lf 16107044871)) (node (lf 15369281699) (lf 6107603027) (lf 1711436586065690716) (lf 125356405981236))) (node (node (node (lf 42334217805837) (lf 126458870415456) (lf 42334217805837) (lf 42334217805837)) (lf 16040583343) (lf 6510338139) (lf 3506485)) (node (lf 7822230220957683957892) (lf 105016045559979) (lf 136905372803303) (lf 3408241)) (node (lf 12819112095) (lf 57729796874311) (lf 9445818464107210014928) (lf 13892780056)) (node (lf 10846928735012479320070) (lf 972894631594852500) (lf 1720442135784570974) (lf 131953610063926)))) (node (node (node (node (lf 1204359) (lf 15033172032) (lf 1204359) (lf 1204359)) (lf 58827831877675) (lf 123709622493337) (lf 3350935)) (node (lf 5436219409) (lf 3959857203) (lf 6913040483) (lf 3547567)) (node (lf 84122774184073) (lf 1564735) (lf 62129722662989) (lf 3539325)) (node (lf 88521223381137) (lf 7315529805) (lf 1859763) (lf 131951865233436))) (node (node (node (lf 13221568645) (lf 2031683) (lf 13221568645) (lf 13221568645)) (lf 59926403915789) (lf 68725987057755) (lf 3211543)) (node (lf 46731190509587) (lf 103915996995749) (lf 13134550210374361710628) (lf 3391829)) (node (lf 10404224882845128286226) (lf 105015575691422) (lf 139104127590605) (lf 12214919222)) (node (lf 15235113123) (lf 53331750395977) (lf 1007723) (lf 16644407340))) (node (node (node (lf 40133315338245) (lf 16107823216) (lf 40133315338245) (lf 40133315338245)) (lf 7449485359) (lf 123709890928845) (lf 3309861)) (node (lf 99516339658901) (lf 104465887019158) (lf 1071984270166999206) (lf 3424613)) (node (lf 121506572230805) (lf 55531042054213) (lf 1080995317645164718) (lf 16912449543)) (node (lf 11611185285) (lf 1794259) (lf 208915598770268) (lf 138550545711156))) (node (node (node (lf 112711552966797) (lf 126459138850916) (lf 112711552966797) (lf 112711552966797)) (lf 62125695688749) (lf 1008928926708908190) (lf 3506487)) (node (lf 10256524826167014998022) (lf 9224227824150620029082) (lf 16175145189) (lf 3506545)) (node (lf 12819095703) (lf 99135164195684672269221896) (lf 9445818463007429755056) (lf 126454038577176)) (node (lf 12282355879) (lf 122060287918230) (lf 1720439936224313406) (lf 13087752250)))) (node (node (node (node (lf 1597603) (lf 2031680) (lf 1597603) (lf 1597603)) (lf 129205167038635) (lf 1794139) (lf 3514795)) (node (lf 11879587985) (lf 12282405043) (lf 6913024035) (lf 3408201)) (node (lf 119307817394325) (lf 4362592303) (lf 68726792429645) (lf 3441023)) (node (lf 1008894837821505680) (lf 15906480325) (lf 974903) (lf 100067101294636))) (node (node (node (lf 13221798021) (lf 1695816) (lf 13221798021) (lf 13221798021)) (lf 103915728511147) (lf 68725987057749) (lf 3424537)) (node (lf 46730922074117) (lf 103366241173652) (lf 1062977070778040484) (lf 3539285)) (node (lf 102814874558611) (lf 1441187619047604256) (lf 1957999) (lf 1105992)) (node (lf 55528357404707) (lf 62128917192777) (lf 8255135803) (lf 12080119860))) (node (node (node (lf 9740205138888510980100) (lf 16913129596) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879702699) (lf 139103322218653) (lf 3440941)) (node (lf 117110136316053) (lf 3691421721) (lf 1908841) (lf 3359079)) (node (lf 8117414157133615939732) (lf 1026937276964839618) (lf 62129856716849) (lf 98966247473176)) (node (lf 15369281669) (lf 12544200349672429731908) (lf 141304224522429) (lf 13087719478))) (node (node (node (lf 1433745) (lf 131956831289446) (lf 1433745) (lf 1433745)) (lf 62125695672337) (lf 53332689952801) (lf 3391803)) (node (lf 10268893331) (lf 103916399665325) (lf 7449960491) (lf 3424627)) (node (lf 18144022470681) (lf 1679555) (lf 974899) (lf 94568469331996)) (node (lf 8486322024707295297670) (lf 1777753) (lf 141303956250849) (lf 123157785346106)))) (node (node (node (node (lf 1409359877) (lf 1695939) (lf 1409359877) (lf 1409359877)) (lf 1053944579064430763) (lf 104576584825608357357961242) (lf 3162383)) (node (lf 5570256915) (lf 12550856883) (lf 15772475619) (lf 3195211)) (node (lf 972861642219094152) (lf 4228341791) (lf 132507057873125) (lf 10200743943)) (node (lf 2885984291) (lf 647239) (lf 17181909224) (lf 13087637548))) (node (node (node (lf 319495) (lf 15435874376) (lf 319495) (lf 319495)) (lf 6936768500368374268044) (lf 68725987057693) (lf 3375389)) (node (lf 46732801122309) (lf 1499191) (lf 61029942616135) (lf 3408225)) (node (lf 1286173) (lf 811075) (lf 7584210991) (lf 14228185172)) (node (lf 55528894275589) (lf 101553901283135817486237712) (lf 16846250171) (lf 12080242740))) (node (node (node (lf 684626317392527492) (lf 131955623329876) (lf 684626317392527492) (lf 684626317392527492)) (lf 11745452199) (lf 9298167940976811344076) (lf 3309873)) (node (lf 117110136283269) (lf 171527438237720) (lf 62129454227529) (lf 3457387)) (node (lf 1302559) (lf 12027628456416746422278) (lf 13577312604388730732592) (lf 10201096216)) (node (lf 8412526040113556504708) (lf 12544200349672429617172) (lf 1139548160517701820) (lf 116560447045686))) (node (node (node (lf 1433759) (lf 138554572243056) (lf 1433759) (lf 1433759)) (lf 11879702701) (lf 12986944727638820388896) (lf 3522875)) (node (lf 12282224791) (lf 139100906021037) (lf 16846282987) (lf 3187075)) (node (lf 53328528777241) (lf 1925327) (lf 811091) (lf 10469507100)) (node (lf 127555161342116) (lf 53332287234073) (lf 3195139) (lf 16644522042))))))
set_option maxRecDepth 524288 in
private def p2080779 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x95e12b821e928307cc16644e189c212da49fc5f1113124f61db847e927703f416846a18d420dca49cc8cb125124de24784a8926b03ec1f84933869e137c25949318816168a497c0bd125b10e4494492b895e15fc1ed492987f20d3c1ef4927861e0b32492c40b0b41248e20985a0924303ec167491f89ca12da448c52f096d1a8e0f582cc8c130dcc30486a28bb3161c24d88910bb1244e17f8217048922ae24c84e51155064e48981d70325247614b82d08327080425b84b9072e00bc1ac418d831a064a48dc0fb05a109062d6831b0b2e09042e44919895615e42e449178146108c09e491589e2075c100491383ae0d5425c490d88da03e41f748b788d60f3c1f648ab838e12da367c4ff0b251ac61408084884f16a42e4416d82da109c23745ef83c207cc43c848f0b2a130a2f6c5ef0ae217b232bc5b305c5191e132825d040519062e5889f066d18ee38486178dfa1ac2307c60f010a04d419382ee8c1f084c307404f878e10c41ee404d8a761562000c04d0002013c3b14613893a12da308c69f06e5183e19282ec8c03185c32344ad83aa0ae220ec297056d106e10a82f2858b034422d83cb07c9022e30786a4804714ec2ae401f85de0bcc0b38912803b09fc0424001800203ac046808b009e007c00e804b0036008c20d88070f06206c39b88b7028a1904308868501d60cdc18782c5059e1f62011c0eb009e021c025801b0046201c3de88430e6e20dc40d82d50fb2102c090811f0316030c042801903de2432011c0010116013c010801f004600743de87831086195c0a284d709e213ac321883d107e184c24786cf095d0006027804d0ec6000425680eb009e012c3c1841b819e047c20588428003013c0008806848317ac097c8bd0e0503b621b847e80e307bc0424001895a03ac027804d00961d8c3de87831086000441c841101a2047a001c21504810006256804d00e2008400f80230006000416a80ed0c5e180431d8131025e107420d828f07ba22ac156491384c20212481c1c90c2923e63838640895b013c02684ad0ec5238629384b6910f0734331c2850409185618282b4895b013c421866309ae12b4045804f009a01c4010801f00460074001800109e213ac41e8615107d198e02784ad0116008400f8023003a210c32bc657119e20e232bc6631206111441d88450826195a30ac48f095e1b3c36886130c2a190c332814b055a106c146828f026623e407646458b5214642e444ad811a013c0108023003a012c00d86450e6e135c075881b0f7a210c47088b709e213ac443883d107e123c25684af0f421b3c18282f70c2621143f8870912131114453c5ad0b951916075808b009e007c00e804b00361cdc322881b0f7a238445b81cd114e0ad41028305050a211442084450a1a24240a549018af6172a322c01b00960074011801f010e013c04580eb024a240409f808d0042206c3d087bd1086238445b8887114e191442289130566046c08f8413032e167c03f85f10511244e1008259051217c42cf48a7914e1ef2480c203040a011c0d2881b0f7a210c4708019116e031408f80a907ee104c1e2883b087224041ed48e5846a23942e449118dda1c2a487c1eb121b0a84168490b8da21bb435944ad89e213cc275883d108212b441f49098b9e191c363870c920f096c482c1670109240e21c86638296190c30986630d620ab42c183dc92031adc0a586498c361922472c70b0cb31bb432c48a7907a239445382b891ff1b9c366c7070d9923f60e282b48c8b14642228645046923ee14d82b48c8b052c32c86ed0c8923e631788f78e0218ea32ac7070ca923d61fb85a2919711fc357c8cb0d5d23ce14e88f1818a0ada450c8a10d9923be3cd8285102923b629885da91d71b3430886e70abd23a614c82b491cf17c42d2482390460062470c7bd11c220e2472c7bd03aa20f232bc5f30b4912b6247851109b208d4256865711c71bf436747ef8fde1cc400c48e191c2104442148e181ae047a46fc711066d23762f388db917a1af246cc58f0971235e24e84b891ab100c2d048d380e60dcc31087010d3d114e22983e491a31a2c362c6c70d89233e20885a2919b11ec382c70511971c1c35f48c987960fc2463c89d0dcd231645e86e491870a7406582b6915f163c2ea82b48e2322bc38848c189e212da45fc439030a11ea45ec7130e2122ee14b82ce9173126427284ce916f0a7414d8018916b14ec2ad48b3852e07cc16684d109a6127c133854c9163100c2d148af8e261a0a334c61b0cd122b61e583ec8de716142e586f30e261c0a455c6b50ccd229e39b881b01ae034c0628019093a12e445384b6915311142e548a7872e0d620c9c19301092296379858480af01cc02b861f0dfe187215dc0dd05751a4e349862980e6183c31448a386920f6a35ac6170d6922863838684913f1a1444ec7070e09226e20885a08daf1c4c36b466b8e2619aa44cc4f30b3d225e0a5814700ca04a40938605800a01cc2ff87010c41180e00286050c05225637686d08d1b186c34648938e0e1aba448c44908aa0e1a447c00506e6180c37d86a0911b184c331488b8b5a172232ec61f0dfe1972444c4e903e6080a29ec7f10ff21fd41a783d687070e0c00c41e583ca14f4261443d876610f423f4887856a0adc06280d3038a0062442c2d50f99220e16a82d90ead) (ReplayFast.packedGroup 6 0xa7436f49f5867a0ce41eb49f38a1e141c25386a50c1a0f2405683da93e3215c00b800d002a1bb24f7c4650bd51f5e2dd85b90ece00343eb49ed8b7216ec418432186460c8431049eb818e27a606c87ee8faf1d9c2dc85bb0fad279e06380d90dd52796216847a93c70c1c3bf438d871a0e2c1ef49e1860a0c1c3bb49df868a0d1c2c949dd818e00624edc33d06720f6a4ecc5310bbd107e1e3842d08ce107a4ebc3a30742179a18fc5b308d20c7a18ec5b3063a275629f85e893a7143c35049d1862626624c5c17f08720edc4c549cf876e24e24e6c5110f61272e29d85950bcd272607582d0938f11f42ab85ec938b0f1c21683d8863f0c7c2f549c3824a119421449c18a762664462c8c50ab526fe2dc85230bbd26f61f582d09063202c41849bb880e0fc24dcc407101d1e060068780934b26941f849b7862e0c6430549b58d9a1a5a4d9c34f0d66225425749b18daa12ba41ac52f0a461f0441a49af869e0dc24d6c18702fa1e224d5c7dd002e003400a86de9353224c1ef49a791fe156a4d2c0ff134711bc1f6498b931615724d0c6c50ddd267e06386da933b0fec05a843907b1266e24c84e3096d26662d98986932f0a5c15a4265899a1344132854c932b0d3c2574993885a10d435249918e22261a4c7c6cd0dce22d24c6c3b9075e25e24c5c6ef0d8a11fa4c4c35d06d9261e2ca853b0bd11e7e006879e930b214c2f085210a5a1d842dd85dc8ec300343b0497988ce11a446941a38416125c0d1496787920f6241ac017002a00343634831802e005400686da905b036406386e28b3b101c2ce47bb8fe61eea414c5111265208e14d81c905691eee41187ba904f0a7406382b6904b0ecc46948238bba17842dc85bb0a66003240fc5f11037139c2cf4805917a17a23ebc017002a1baa3ddc5dd0bc216e42dd85330f3f005c00a87ee8f03005c00a869c8ec3005c00a86e28e9317cc4074727841608243024723873e1a4c1b0471389c61264383c4b9096e1c061cb83588dff10fc0c281468653085419480168dfb0a9c15283808def170437b82ee8df70a9417946f9854e0bca37bc13b0701084e1098215070e0212108c2fd042100663a480188deb1d0437a46ed8ea21bb2375c7210dd51b8e3a686e28dbf1cbc36f46db8e6a1b6a363c72b0d8d1aee39f88228d731d1435d469d8e461ae234dc7430d391a46393869a8d031cdc348434380920d0a1b1c3a706c50e1e39d868086c30e7c1b0435f873e0d7a1b0c33b06c10d7e19d835e802f005c1c3400d801a0e1a00ac015070d006641680188deb209400c46ed906a0062375c76100311b8e41880188dbf1f5c00c46db900a0062363c7bb00311aee41480188d731e0400c469d904e006234dc79f00311a4640d80188d03207c00c4381870200621a1c34300310d161a2801886ef0ddc00c4341868200621a3c34700311836340860c80e71aec03940058d760012303c6e30c0d19ce37d86728ca31bec32846318df618c2347c6fb0d21184638086108bff1c042ff460f8dfe183a014c68f0051196e347865a8c471bf431146998dfa1a6230fc7070c3d19de38386768c9b1b1c34e44f98dda13e230cc6ed0c31192e37686ea8c571bb436d46278dda1a6a20fc713083d068e38981a28b0b1be42c246238dee161230fc6f50b0913e636f84f8883f1ae420f41a38c96068a30cc64d03450246315809080e7189c039460f8c3e01ca305c62300e500a630c8028800b182c00246078c0e0012306c60d0009064e006819284230a7c30740578746084201dc03b00ad17661a385d883cb16640f24957831625e2489c5251225079e01f81e6877f0e741df4055807601521b0c04106c10d7e020835e81e300f407840ef807a03ba48bc3ab12cd240e02189568aa30a6c481435986820d6202fc04300bd0406022810083ef011c0fb446f875211ba1abc34106ad0d6e1a0835a8a9b0eac2a6454f8756153a244c3ab0aa10d8e1a18362829f053c48b416d875205b21d2c3a9074a1222483c53b091e130a452c94f0b950bc617880728bff17fc00246e180b207f2244c489109119fe347867e8ceb1c4c33a469f812e241a329c49d0361151e07e82ce86e71c4c452432b842a0bb2194c5bf05d901fe195807f065108461b985470d3e1c04370408b84220dcc04586529307179c4c0c46507d925fe07f82ce81cf003c02280070086039c08d494b9296172a4b4c0fb07e50b2e4b48085053e011402382ca92d31fcc4b4452b8a5612ea4bec3c7111d0f561ea83d692f714ec3fd46258b52172a231c37506fa118a178c6e30c490bae178858b05d525e606180f3023925de1a484ba92eb01b40e7824487ab15fc1ea84ae92e703dc1f7497187560e9c269496f8b9625b62bd83d692d71464289887092d31cc404249678932126c2a8496583ae12da11fc1c3042a08fa4b1c7090b8d25862d485ea92bf0fc41f983cf08dd257636b870291cf13cc47346a58d4a0dca482c2d1059e098c482495b857216441f349598d8211fa4abc02f00bd255602581b303f9254e36884aa92a310dc1ec494f8af60f6249bc34f126d253618182b4929718ec1ec4949880e168232ec5c9118e157a13dc27b0cba01ca4a3c6d1095124460bf847e8da3244436846398a1a172231bc6fd0c6d186e30d86388c4318840394945891e13024a1c68d066d)) (q (ReplayFast.packedGroup 6 0x2a5e38285ce950f11b451cc4070b451fbe28683b7126e03b436286d288db116440085a908da0c3c27584f10ff61fe44c3850d0da111b63988a970efa1d6c23682cd052e0b6c3da46d1825e109a236c59b08b2154c2fe846d01fa1fc436887f5115a0f2c24083e307ca00d40f587ee8da3135c22c880109d613c43fd87f90a1a109c36889368efb1df42098a9892bb2574213477d88161fcc39885a301f613ac54340d1885610fc1f280d10ef9260e39889830ffa17dc3fb8a9b0fe20d8c51c4a9b87ee2a5627385a2928b13642ca853b1289241e26c890693072a543fb89830eb60fdc54cc5a301f611b654c83f107e6164423682cf05a2098c1964a998e622a5e2758362952b154c22c8a9388e217f2532c50d0ff1260e53287fd07ee116440089830a1a1fe4548c4f10b45260e53287fd07ee116440084270b461c0c45e898294cb17dc53287f69307116440085a907ee1cc427587f106c61fec1fe85950a76260c3fa4a8f8da2173a546c43f0c49235e27688d695170d242544a898a7628d2543c36313d52a161ac852f072a2a0e2ef8587096d2a0624e84b9096e14bc1ac4a7b876e11f24bdc3f107da05c4050810091e3155c41285af0bd1116622c85f10ffa1fb452687f70e6229ec3fd897b09ae1fc41b183b715021f4416c831505aa1d6c3da84f10ff22a0c3cc81cd0aa20c1447882bd053a034c3f74a838a7609d4288855d0dca1b9c45e86cd0bda24dc23286b10fe92a0652687ed08b217c43fe8a7b0ff625ec26b87f10fee0edc39883630b3614ec3f98a3913d603ec07e875b030e0b6c3da89a1052e185415a8799060e09d43be855d13161bbc3fa86c50d6229fe232847c93d70fcc1f8895f0b2205cc4bf497b8fda168c53f87d113d61ed416d897a94ff0b644bd49eb94f61fec2d187f1052e27ac16682d102de0cb407e825b134207fa4f5c29708b217c43fe84dd07ee14ec3f68a4d0fee07ac4f5877d0816100c3ad87f5131609d43cc8a7d839a18524f5c30713d60ada53dc4590be21fb453a859b14f225ec16d87b50fe60b6445987d094f30fac205875b05b20b6c3e887b514ef07cc48e49e9933627a425a4a7589d6168a478c61503b2154418288f10fdd29ce1f584d094e31abc1eb45b18b5e16c234ac36d09821b5c34a49d38d1e141c4e94a6f87960f8a52bc53b130e17b42d78978869b0edc247850f069a295a2d8c5b111a529b64bc8723069a0db2535c7150e361c64366864d0c9612bc1b8855d0366012c13581fc94d303541f3802f023d28e61fb83ff07f21d6c51c87f494cb0ffc3f84825877a209252dc26b0ab9116622c88990ff9292e2bf84b08acf15bc2b3825d091127a601b835888b3168422c897b88161d6a22cc59f09e21fe43f887ed12f609d43cc8a4d0fee29943da81cd060a27a422c877d12721fd24bdc7f114b61ed453387fb09ba29343fb83b70b3e168427883f70ff224943ad897b0aba1b9c36688d50fea262c49b877d0a0a0c1c5254a5b94ca296a4bdc97b14cf13ac2cf4a6585b61fb2531c3b714bd2986288855a94bf0fe423f4a5d91260f6252dc9250eb529661db8a55126d295e2548a5591c61ba40264a4b8fe617842ed844d08ba292a49cc3ff076e03a605a817f087224e2072c0e5001203a2529c5b90bb529462548a4f92160f5a526c5f31291292e2dc879e92b710342d047bb88720edc1fc818512b5116652587bb0a4a1162525c5db0bc216e422c459d8be616724c1c3cb130506b60d68a4983fe080404a805e88b31fcc225845887c312ec1f085a29343074c0e287ee92b711fc4d0855e86ab0ae44ad829d05360d52523c49909a1116622c879e91c313bc470435586aa0d0251fc3370abe192c344489f84ea144c19b889f0b9120ce4cf879a8e9f075425c46b1880622b212fc25f0d610cae152832a8d6306ac10e4287850e1ac220cc84509e221d41a784eb10f6123c1fe8a3f10fe02d426b881902fa14ec16d87cf08321ec42888275134e12a220cc48f10aa20cc3a78a4510020c4c4e885b30e3a1c54346867f11261b3419b83db07be12a413882790b061064221850705ca049c4694a45839a0a6417b82b4948711942454a3f947e29062fb8948947f21b421c817f016a28fa349c69306bd28fe1fd84f309e221fc42289cf10e924362c8890c947b0f8c1f28a3b806a0d6a51cc0fb119128de10d81b0946b109c463855a9467225438585c8946317244638558945f0fe41ef89c50696234a508c0b5088a28444844a2d83b614aa515c4a90afe0f5a514c3c70862283c2e54a2793361c0425c48dd91ba11e23bbc777104e1a42512c78d01b22832511c77b01b21b7a510c3fb086e28442e34a1f852e0ae250ec6270d65267e181899e943324243828a1894370a7414d86e282ef049c0bb814694330ff41db817f01d9285e21b83b70b8e0dc434c8708933f0a5c4cb82b7006607244cf49dd852e265c15b81d90392277250ac3fb12a1284e44e85ca883f04b420f4a118e12185c1ef4a0f8e12185c1eb4a0d8f1a031c35c4a0b87920f6a504c43f0f0d0a5614a83c90c3d281e24884a8940b1a84249860293ab184419089d511a527a615a82bd053a0a6c4f44a03853a1baa47bc8f7026128061e383d68a87150c2f449ff8f1e0c0c3d649fd8f120c0c3d349fb8f12031c06c86f493f30e741d0847893ef) (q (ReplayFast.packedGroup 6 0x10dc55f4b238f922c8616d8812963f07cc26782cd05a21cc60b78730953f165429d850d09b22a7c2ad830f0dca2c7616686d7163707845664b198f8e0b6c4084071810e062419b830f059a25fc0384b178b2a0c5c2a285e892ef061421c8976953f16a42868a9e94070af415b81c503a6280a58ac5ad01a12c4e4138b070dea23f614d88fc960f03645834b118a1a28d2587c2f9056d2c3605a844512952c2e433899193220cda584c69b018e1e2a582c5bd05320bec1774a238ef60c1c4138b0505361b7c5118b0783a60af2582c77b104e0ad415b81c514452c0e43685f110d12c0619988cc95ff0ae406e85cb087e1d4a57ec8630be2217a57dc80d04ea1e9257cc81304ea1eaa57bc81104ea1ea254dc50d15362b8a57ac583157d2bce15082a30db52bc640a85f110312bbe2fb8814957f2afc15649c99392042a576c715113a171a575c3e507c6032c1a04ac985b22b22574c26104392b9e021804704052b9616d880c95c7143456f4ae183aa07343b686450ea90c862cb83210c4211a42f54adf891e136425542c38586261a4bbc97708f5220e441875895af14342d48ad695bb16544834adb902a0b6c3e54a09818e282256cc2db10312b5e2e38acf8b2a2b3a56ac29d0db52b4e18182bc95971f0416d880a85af2b2c16b87d295970b6c5654ad18d8e0b6c36d4a2181562882567c53b0e061b5c56642c785220c6c163495d9032204c286853b12ba2b3624784d909850b5e3db82d70eb92b2e44187b295931e5c13a87e6867b0cf419c83dc8b6b0bc431e88d3026216d417247ff85f61ffc1898816958f0a84562c1f505a12b0e08e802b02412b062648362900b16a42ca853b084e28d4381833110092afe333888d0d6a1c244524abd85420d0a04ac1ff012a0802059c0bd01661da255dca6703e613ac2658a87155a158c10146cf887e2332053c2a3059a099c16880a7150e1b3c2a64aab83e62aac49dc2a312752aae27585a31572299c0f98aab0402080c323856303e62a1c26883eb05a20b4c150829f06861cc40e7807505112ae60f984eb09a6133c1f5858f05a12ade24c81d7038e2ace1a184d0955f0d3c26f855d0dce224c366892a955713ac2d184070816100c55583f714ce07cc55683eb05a20b4c2c782a1053e0c3c267834301a214dc0c9802d03fe09ac2b18ab3155e1d4c55ac77f05b61de2557c5b3155d2ace3b58ab1901e0b6c3e24aaf955e061419b86830d0a22f444985e90aea2ac43ab87690ec624bc3b64ab1933a0b6c3e14aaf902a20443ae8807101a137c4c54aad808607cc275897109a613442c3858f09420b4416689df02de099c02c8084955713ac2d181f312e20a5c16882cd008a05bc55583eb09a613441338587094222cc04289df050e01644444aab83e60a5c49d47818f0a1e02296c8530a5a14843b049f18b7a17044f848fb84c2098c0d841cb839623ea15dc30305752aa61ed89f38afe12a2253c4a713e60f1c1ed4aa783c207f223cc3b708f128162488a0492a703ec20288c88a93254c32241658246059408f424d849e0934261449f8a92127c26740ed8ffe034607687d101a20b643f64aa5857200ac02f4aa389ae167a550c3cb08060f9254fc4d908b129960ff8203005a017a50ac50d084d240644e8893086e240450a48c780ee017a462c17102011ff62f588db08f51fee1e584030d6223244bd817107ca1084237445381ba114a3f8c8c50bd11ed605680b70bfd11664c3853b118903463f8875b08b2200406887f70826168c26b84eb09e61ed43fd87fd0b52231c2e48a350fda1c0c19888bd130d034606887fb136b13ac49840d181a21fe6278893081a31fe449884f30f6a1ff420583b708b2200426d80d0934326d41b645cf8b9e15fc4a347b588b2200427984f114ca1ff2068c0d10f69231e27584f30ff614ec3fe47f5886e172a3dac5a90b8e231c02640d1886e1fd41e580d08a7b138c2d140ed81da22643fe853d0f6a03b453387fb0b3e1fc454e87f908b2200428684d7153e1fd449b86d30d6a0d3c2d08297154202ac50f81f91276268229ec53d0fea2a7e07688d48a7b03b429e87f9153b13c42cf453d8fe211644008a9f0ffa143454e83f7069e102c203875b0fee02e429e857b144114f61a784df0a1a12941e984370a7a1acc30b88950e1212a42bc85c6953f13cc54f4aa187ee116440083df086e101c3fb4a9f81da167a54ec0ed0b412a6e4718a9a9367123c4d94a9b8e12109a54cc53f0a72234a466c8cd0b952a1e24f854c8e0b1c142e54a79805600cc1004983805e00dc10048a1876e1374026477d91420cda269c4eb09a51cc6133832c81db1df43ad898308b2200407687fd0bee1fb43fb81870b521fc416d87b509e6168c20187f5086e172c38787090e1a186c30b86c508fe11ec23283690e622a1c1fa83c507a229e41ec4a8781d603f40858a79934202ac50f47318e6229e41b1436986d2041c1ef4a5d875e234a50eca1d06e1285e286834f09be28840838a1681db03b43f6497794ba1afa3ccc50d09be1972236c34b06d903b623680ed14721fda076ca870ff211b43be875b1306168c0c384591002100c3f887f5076e10dc07686bf112622742e785cb0a0a144c2bd879907ae07444bb4a8788da1164400877d0eb6260c2868a870fee061c2d184030fe21fd41db843701da) (ReplayFast.packedGroup 6 0xb429b8b650746012c1fe85a91162226421785950a8a15042f581b5054207ac5ad843b00220ff4441828703fe06cc0e381c316322bd43ca834f09b614642e641b588ce10dc1fe85a90bee17c4279855305ba2b440da82db030e1ee4394898d0e0a11fa0dac01b08ce10dc1fe85a90aa6200c39987b7036a23bc3cd898d039e2874102802f0a5506d605c83fd15ea172c4a581b50e120f2430186170d420d2c1ef42dd857e0aa4244880305ba1b6c33881d300aa184450f88ef069614745104489852e2cfc21b818708ee0d1e21b83470682172c3848b330e9e1a6a23bc05504d61902217c04b09e62c8c4268745052e10ec21786b9078a2d6402a443b852e10ea016c04b07fa16a444c84f30bda17a423285750b2a00b45b28b230e8a0a5c1b1836f085e10ee0e281eb012a2a92217c6b903a6287c5868a2486df0f4407e83f480ab074c1b7402d8b2a13cc2b18ae700aa2c8c14b802d03de07ac24484ff09fa164c1e886b9152e0dbe50f802b040900b614b81ff04060b4401681c501fa1ae202ac5a907fa15d402a84f303e622240ff802d06de24ec1fe86c7156e070c58c8795069e283c322436f83e60a5c2d182d101fa0fac55640558172252a025c8990bee17c427987630eba1dd43b585a900962b843ab8aff0e061c2438688bd0d32185c47186c5085e10ec232899511621da402a85e90b2a245c3b7856116c901563b188f511621da421b8b6108d211942d4875f0e3e1d9429b8b650ede1c8458b854108ee183c4698a2f0c3a0d2c05f805506de12fc1b8491789e623d421b89168e4316a43b1875f0e421c7c3b2876f06c6165458b86b10bd21da42a0843716c2297423f49958ec61d9c39084f3061e0c4c35180d1053e0b34167897f03e607bc07e8287010a1dbc1b186eb0d6201643b482050366075c3b684db091e265221dc42f09e61d8c44c85f70ed6012c47a8aff0e1a1b1438188bd0be21dd42d4875d0ebe1c7c3b28b6916d60c3c189831906660c5c068847b08fa0a7c21d83b9059a234c0f98b6296d72da429b8b6a885f13cc44c85f70ed6012c47a8aff0e0622f42f887750eba16a4217846716d214dc466833316d717ac2ca8b650edd2da62f685e7061e0c4c2ca80d10ede2d9e14f894096cb2ae42d14b618772062423f491789e6168c2ba859507ae1dbc1a4834f1572152c3b6891709692bfe44c85f10eea16a42fb876b09e6172c21b88b10ed12b8602582bf113217c43ba85a90bee1dac3ae82a9052e0b7c338867316ca2d8438a889d15c2172c57f84370ed12d9614b87670e421c7c3b2830f136e22ec166808703de03fc0424b6189e6168c1fb85f10eea16a42fb876b0ec61d7c3b284030ed210dc2e587090c2e2d8450f80ab12520f7c4a889c50eda0d2c2ba86970c2217a45b1c5410edd2d8614b81c503a60754375876d01fa2ccc16881f30edd012e44c85f10eea16a42fb876b0eba1d8c3af871f09e6154c16b8759062a165c025876f0b460fdc34b876d08061da41a784371452172c4b787030e1219b435f87150cea185c47189610bd20f5c1ef84690a6e160c2bf83c90156280c5b087550a3212c40d981b7037a0ae42ff858f053218bc26780d101de07841634b618ebe291418180d10ea6195c0c284f704a211fc1d780568d2f13cc2d181d5133612642b2852909720814017840306b1012e3ae88990be21dd416b85f70ed61c8427984bd06c6012c3b681d5151e1fec25e87590b2e0c542d48769086e172c38188bd12c217a458b846708d2150434b4a8f840a080414085650c2607da34bc1d509e61a5c443c02b005e236415c46978ebe1c7c3b284f300be021c03b809511a607dc1c4835911ad012e39084bd06c61d642cb875d062a22642f8877505ae16a42fb876b0ec61d7c38f876509e6136c3fd85a30ed20fdc1a78a8f086e145c28c850b12de1d5434b8715110e258458b804b12f20ee41b84b5f8e6a1cbc16c872096bb202c3b382d90fb92a96552820096b70b440b782cc96832d043904b5986c60a1c07f897f159705cc1fa488395961d9a16bc2d711061d725abc81105b21f8a50ecad916622c645588b2315ca0d3c21b84db143a11fc35f86c111261a64494810706e128761a78109020a28725aacad916622c645588b2315ca16a41a7843709b61732528c50d166a2ce45a68437142e0d3c2bc857b14a12c5617c8b1496a7204c16c87e496a3238c30b834f016a2aa25a7cb07070d2d363f082d9101d2d2e1a783b7143b28744944b398fbe0b644064a3f830e0edc51f4a2b87fe0edc59c45cd8b9a1c2430b88e314552d2626f834f0c2e238c55482ab12652a3e21b8a8f126d2d1e1e68a970b220ae254bc1c503a60d1221fc43f030a2a5a164c2c907e925be449889d12dd2c5658a85c8968b0f9c1f2834908562a3c2544b4387ce0f941ca835a95b32b643e74b41801e001c0088ad0967f011402382d0967b0af447e82b50b1e0a7425c80350dbd2cee14e80c705712ce60bf843f152f2a5c23f4b378fd60b6440c4b35900e0b643ec428983fe02541444b3389b6123c1a7861711c624a425780ab03660ae2598c80705b61ef2597c50d14662b8a596c1ff005a080a595c28300b2073c10246a385421a8a594c1f305a12bd605c8af512952c9e1898187066d2afe1fd828f157d2c96289842695cb2b943e14abf8172)))) (q (q (ReplayFast.packedGroup 6 0x1c220dacb5316be0d8c59a804b00aa0b5c2d981b50fa6274438a871b113a1b1431c87eb0be6288c5a687fb02fe0ffc1db8b39087211fa0dac5b316a6123c02580550a7616545af8363166a137c16c831b130e1c5438c889d0c562b340f08639103217cc3a487fb07fe0edc59c834f14d50296025805505ae2cd45af81b50fa6165c2178b370bfa02945ab84df0a1a0b0c068831b07c21b6c14e84770b4613ac5a989990e2a1c5c366843d03662b8a23bc50d07ee103459c834f1422016459d8827162a06cc38488e312650f862d485c90e0622f44cc83e10bd10b0e0528b57166e16a43e985970096015416b8b35053229143cd84770db623f40e282f9057219140718703117a22c42758b530586257223bca450f360a6428684df0b52191438488e3087a06cc597893316a62ce4275840d0b4510f615c8b3b0196016459c83fd16a10296025805505ae2d7c27881d5087a12fc14c82b908ee032c05080a508760d8c4dd447785ae0a6423b44bf85ae10f402c8b370fa62d7c068831b09fa10341aa80cb097e1b6a27ecb3908762d4c48484f9825e266225fc2d700260a6c23bc2b91162038a21ecb3b0db60a6c24e82b9097212dc06e8700885f012c16b8b5f036a015459a874909fe1e6c217826f04ee12fc36d88fd038a175417d89e301a211dc3e9831b0b6605fc1ff859710121ccc401851109fa10f453d89790a72083c24885e909f21c6227ec6bd0d8222f434c84fc897f2cd402580550e920edc3e9859705ae12fc5ab84df0a2214742eb89e30a562ce40658aa08a5705fc1ff843916a2256228ec29d056e0ad441388c3015606cc02c8b39125a242c49944ff8aa22b5453e442f966a012c02a82d716be06d43a483b70fa6165c21786db053a12fc5ab84df0a22157c37286e70dd222f4449869909fa034417d8827056e230c02c80ab125a2ce227ec4df076e0ffc3e9859710121ccc40185b30636266418e831f0bd217ac5a9853909d622c45368b3900a626ba25fc2d7053a2cd40258055076e0ffc5af81d516760ad415c80590baa0bec06580a1014a266c0688b3906c62d4c2d9843907ea14ec23288dc885f165c47e81c50baa0bec06885b3063610bc23bcb5709e2184a217c4df0a2211643f883e196a614dc2758347894207b426741b580aa2cd416c834707c217f45a6842f16ae137c23b8ac90f2e144451f81b506261b7c068848985f623f223bc55113ee29f2217c2d900aa13c459e85d5060a0bec4cd8ac901a22d4c4e88711164d0f8659a85f3166e10bc5ab84f108ee2ce420683550a7a0f845a9850509ba201223bc4f105b22cf459a83d307fa10ec5a984dd100a141428984bb0f2e0d24522830301a2284402c443b8932289a217c5a905b21f5439687db09be143421388050e121f9430b88e309d6168c1fb840d167224cc1a78aa9004a28a450384a90b9a02b42498441111d0d1e16c8055036607140ea81cd0dbe2d5c564879709be14440da8b4d0be62cdc3228a9b0e121f9447184eb1266168c2068b38836b0b6402a8471147e17f41898a2301a21eec17d88c3167101563f382d91029012e27988990be217dc025802d05ae2cd459b8b4d11622ce40da805516ad06d627981d50d2e2a3c44384f300be01dc04a81f7093a235c25b852906b101561ff84370b52172c38686c513f21c2430b89f50e1e1a343818675069e24a451483d7020a02d40568583119a11fc02c8469075e0ee40da88fd160e209c02a41b580b20c0c17c80d1036a1ccc3e9879b0636195c10485b4836b0b641898b270e5a1e5c13685b480b31dec16c877e80ab1b7c16c86da805b012c44c85f70be213cc2a988b1005a20e457e880d10b21cfc4238ae50b52061c1ff82970876015435d83d101fa0b4416781f3061e0d8c42e836f0b2a11940b687fd141202a2016c04b113217dc2f884f30aa600b4581884515b220643a8885707fe10ec14b818700aa1bb41e880fd05a20b3c0f9830f06c621ec1b7859508ca05b405480ab018e1e4c21c87fd0af625da02ac29709e6074c02a8997143e0a1414380d912fe0c9c186402d89e622c402588990bee17c42d4802d061e1a8c0da888316822ac45988347059e016407e8ad0868f10dc1ff85a90b1e0a7c06883130f6e172c05c8abf0e1206cc30b892907be20441a484b880b32ac421b8b3107fe0c3c166897f03e607bc143808500b22cac10281b303ae2bd458c87950a322d520dac02d061e1a8c2d488990bee13cc14b88bb0b462cfc166897f01fa0fdc0f9842f08ee0d1c42481b50de90d1e14b8b3f09e60d1c21b8297167e13cc0e98055143e159414380350b9612ec3848b33109511de14b8b3f09e620dc34081b5850e0152016c5a9009622642fb84f3005a1cdc598883b100e0a5c1fd8437030e10ec23b868101fa0b440f98363107e0dbc2ca84650ff900b602588990bee13cc0da8ab1052e10ec01684450f1227ec50f82b703a60be437a83d101fa0b4416780a903de0b760b5832c805b22642fb81b5101e012c55884f308761d042d485cb0e0622f4016853716ca0d8c43385950bd611941b786f503a611dc50f817d13f506d62d48437036a284c38a41b5886e012c1fe85a9113217dc279802d0a6e2d940da8009001e004c15183d101fa0d8c1fa846502da17ac05485750b2a02ac4098b2312ee28320dac4f3086e) (ReplayFast.packedGroup 6 0xb0e27985f70b4906fe1a881bf095d09962068358843b0f2c430413b82e61094237410782760a9c0098009070a1bdc57482f280eb00bc03a80e585b6205a053c2a30dc502960e786e080e314ec26c8477069a1b2c47183bd0dae1ba44a280710d2501d601787cc80e31444137855a80a71394523402f80e2029c017803f1662137429d859500ea014c16d83b707fe0b0c23881031682200c4048b1904ca123c1a688190f3610bc40680b9069e03a40da8ab50612039413580a5009a141408386b30c4e22541b88955095d041e1a7892907b610ac2bd85df130e162c49340a58dce1ba444986cd0d3202945a440e58172157455786e70dd206fc0dc8893094e2d22053cb3109ba14ec03a805305b60edc16184f1116224ec40680b901ca09ac2ae80a7061e1a8c1668ad10b1e064a072c1ff165a071c56840a789ba14ec2ca83ff0dca1bc437386d7117a186c44985e90bda26642bc857b01a213041ec83db053e0d9423989c8805f0b0c03a8b3100a6029c072893b09e222c454e84dd05b60edc1ff84710aa617f440680b9005e2b440e38a8081cb0b6c39a881109ba14ec2ca82db076e0ffc2388acd0db21b7421786cd0c9a20340528936814f2cc426e853b0b2a01d402982db076e0b0c35686b30dae22f43258acd0986013424685790a0a17a418786a3059a0b4c1518045102213c40c98341096901d659883b70586078402381f303d60d8c03885950a76137405384f100ea1ab435986d7117a192c261804d091a15e428285e712ca11941b78ad080eb014c16d80751032040c44182c3014e11c45988047085e203405c84f100e213740f9836303d607bc0f083b707fe041c0178ad1054603f41b783d1059e11940b6817308de11f40548085065a0e142dd842102ea039418082f302b201ac10e402f8a7616540eb839f09861b5c372804d0aba1414135802f09750e7e246857f114612e2083c53b0b2a1af436186d70c96130c026848d0afe141445184b4814f014c16d80a71021029624784df01720d3c4ed869506e224ac020839f0149029e0298b3109be0b0c0f9804703c20b6c1db83ff08e2200c39988091646165429d8acd085e1b6436e880d11261b3432680b9069e24dc1b8892b014b01440dc84a680eb0b0c0f98b31076e13fc5918b1909ba0992038cb23014a014c16d8b310586154c25e84eb03e62d9403885a3014e01d42688aad0c8e2a1a03ac53707d60b44169829f04ce22c41db83ff02062c64406832d020e01d43748a5b14c90d362888a5508ed099629d85a90a1a28c2052cb3109be029458c410989321334132837b09f627a2052cb3109ba135c161855300e301c40f98b2280e32c8c458807080a72cc4161855300a6135c26e84df11621f243e381f300e312645b28193014e2adc21d405380e21f1c214848f0b2a14ec02984c303c20b0c59887c10e561ca43dc87bf076e0ffc238842f0f8602941a7834d0f9e06d43db818713a2034414f85bd064a0b345ad830f010a261c2f680870af616bc4bc82710aba1b9c28e86cd0a0a24da029c4290a7601c43e382c316621cac39487b90f7e0edc1ff84710dba1b5c32686c50dca01342ae85070a1e10bc3e1834f06e2014c0848a7b0f6e09c44bc4325853e07bc19282cc885301c43e382c316621ca43dc87bf076e0ffc3e484eb16ca22c429b87c3020e1b0437487170aba15643db8271066209e419a85070a1e25e44e3407185862a742788b31076e0ffc2a988b10f8601c42d3857b0b5216cc3db87cf01a2061c214852b164614ec28e855d04d609d43ca81d105fe12ec542802f805e081228ec6e70dde224c362899d08fe2ad421585448853061c1db83ff0a0a174c41a8531079e1e5413a87bb0abe2ad437781390d8a29fc214407189e222c43e18a9d16620edc1ff84ff0f6e1f3c0c380710a3a174c2e888350a620f3c3ca82750f76157c55a86f10dde1a34362847d08ca10a409c8b2701a114760c38b31076e0ffc16185530a562c8c026851d0dca11fc45e842b0872274455a80d10b7a151618085de8a572a44278852a80e30b0c2788a910aa614140388b230a5707cc55c84991156064c0538ab280e3141416184f111621f0c27f87b7030e1f3c3e0872b0e521ee43df8b31076e0ffc29d851d08fa11fc2158439086a2ad4295879504ea14242ae86e50de222f434689d1162e03444bc829f00e114ae0e883091505147629d86bd0d8622f432589870662157227fca9d08e2154c2e285fc89fb0b3425fc59107d911de0dd851115bd10be45883cb080613c4275836306c31ac44d2837908422a8451d83e28587040c16b41b5891e1c64535862b163502961ff85a9142d015602582d7166a01540528a6716a6137454e8b5712922d341ff83b711aa2ce452880e9166e288c02c82d9060e23f441383610db5029616b804b014a06d45ab84f1085e0b0c51c85fc85871754161442f89e2074c15e82b5006a2362161c1d312ca12ec2c78035057106d616b80a50096015459a82c301a206d427585a307ee10bc59b85f3169a0edc1b080e911622ce21b0ca2305b20d8221ec0b512590d8602c89e3160d041e1a783b709be1a6430b88e306e20db4083833b073e0d8455489c513a510be27585a30b8a0f8620385fc8587137c0e98299056a0ae417d82f901be2cdc02c8b390b52143431c83fd16a2)) (q (ReplayFast.packedGroup 6 0x214a09acb3b0269087e302829703aa0ae415a808306fe0b4405082370606036410f8653070d08de14b81d505720ad418682370c2629e211bc29703aa0ad403c8387093a06c411b805f03f9181614b81d505720ad406980cf018a0c341c381eb093a06c41688237021e07f21c4c3891099179e12485a90a1a172438188bd0b7e2744426458d813618120d5c7c10356179c3f982490b1a27422f3c5e7061e0c543ee829f0b7e21342ca82490a7618ec425850d084e2c74381463b849217142a9885307c32a741f08a908c2713c442945e78f8216a4124858d130e06ae42681ab0b7f153c429458d8b5209242e285530e2a22742e488830a1a214c4258a9d1522104c2fe454f83e613ac4b84503819e1072267c3a70752102c4b444cd8626128e46f899888b70f341a2445781a60af21c4c1b3165d084e1a7850d07ae18ec2e3414f8e76020403c80cd0186053c10982f286530a642f3432385f60ada152c1890c5109de0e682bc84cb1b3428e4249909e214c10dc4f31262012a0fbc3a701060eac2c78297053613340fb4215874e0ea41b741ab85aa1f720d4c0c501a60e1a09ac0d9070d01c619482650352202c34b80110f6e200c4048733003a1e6c40985bd0602115c40782a50aa614ec03881eb064a106c35186a1010e0c3c40884d908ee133c1a686cb04de0852038c8130a7616f41808457101e1a5c3db880310121ccc00e879b0aa61f4c09a81ab071211742ef852f1022136423b84cf069a1b2c13b826f076e22f4038832314ad04d6409853b1006202439983010b7a0a942a984a30436184c1768135061e153c1978503049223ec28285230366204456f84d9099e1b2c1a68277042b22f42df41a984ca0ca42de830108ae1a5c15285530352177c215845b08ba11342ee82150356128c10d85030a9e0bb210ac2a506fe1f044248847109616340f582148bbb1274349421592361d9c41b818707f602e44e741a98b7a0c0422b850503522134424821508b6174c4238a9d0b3e212c26b8a59106d08562de83010d2e1f041be837f06ea177410a858d85aa26aa10ac55306ea0dfc37083a701060ea4152800b03d61b7410a81b10b1a0fb448d859b14911b760f586dc8dc3071c0e1853488af17cc22b85dc8a9f099c2a745c18f8e0b543f141a98aa606a40d58523054a16f425185930a0a007437b41a9803a0c042de8697054a170422e85f30bbe141429783970dee164c0d782ed05e605b437083e30b3610440d446e1861e0d8c3708af710de219441e84dd147e0fb4205876c8def1a5c15283cb0dc22bdc3e3886f10ca20f429d859509ba156c37286d70dee116451f85790eda0b5426187e303c2246a37bc30f0d46118a370c6e109b214ec37b827515f61e8428e88e30dd21e9c1db804c8def13642ad86e70d9a1bdc26787a50a3a1e8237bc7c30a3a1ef2370c7ab0f922be442e8867107e06ec499821989be0edc47541ab803a0c042de82a5002e04e422682f30bbe06ac10c86dd8d4214d2361c2d50fd5133e28886c284cb1a5c3e78857003a1ec4194887b04ca127443a84cf10310996194887b0d2e1f3c42b801d04ca1ec234bc2f911f9099640c82750d2e154c005853b0d8621d40e384f1153a2a4425b84b90bfa0e5c13246c388ee13644d346a1838e13c414446978a0a144443a8693838e23022dfc3b314ad133e23b88e30dd2136428882751169106e5ad832501090ca62a9832887d317f4533439b9266137c47186e9076e1562194c4a103da13ac26884cf054a168c20583e90b2616fc194825d00ee2992037c98f15bd007620d82fd002208540378693047e1a7c0e1801d048a04d41cd469385fa0854037869305d5106e17e806f042a0044005841b002e1a4c30946958cca223444a8709123105ae17e806f047e0bf4008821500de05ac152801d026a0bac179869f084a0e6e1cd81588a9b1b5c45e894513960d744c043298b7e153212ec25d0a9905ae10a806f05fa070c122406f8022002c20d82fd00de05ac1944693826a007211ec53b16210076008823f05060072108c87310fa1434440416b842a0044005841b05fa0a94037806b002e128c30985bf02d6084419788fb04ce08f428142bb83920aea338c7cb130e1f22323c50d096517062ed839b0bb9106e17e81390b821bf420d4641815a259a30ec29b13ed184e2df86fa8b870f444b940f185e218cc0784463862a1f8a1d2c463074909865ad82cd03620984196438393be0e0c1c085c28bcf033c5874101904e23f458386ec80130f2c456897b02e22d0c00481008587104c16145d7873a23c22e6c5970b9906a600581a88b6b0fe42da410789d62d92007c00f020d13fe25184fe8b9b275c4ea433d867a28ba0d6c4dd0fdd06a60d481ac8b6f0ff44c545b589be2d2a2d5c3a113190e8e1d18a988b4b0e74412436b874225e2074c3fd01d10da61b583688acb002c5404329854a0ca22b0cb3f120915162728ab68a570c0c4ee441f8b5628a2149c5b7083d068e14981a2820f170408340a58506029228ec4db126d0b1e2cb82c680ab040c02a44e18932138227fc2a5146d13ee0208722894f2bbc407448d8812243223ec0cf13cd10ee3f9879e885f214c3b04429808e2b02212c5bf13e10d8e024836287d7016c48a8259840a09640fb438581a6074c15c43658d9612ba1a8c21705e5) (q (ReplayFast.packedGroup 6 0x6143a681f307ee210c07d82d1014e014c20d887309d224bc43e86170d8224f21bec40b10c221ac3a681f307ee03ec16982d10c76210c2c780a70542014c20d805b0a6a21cc26b84e902360d3c43e818b06fa0edc04281fd04ce06cc0e784d50f5e0d744d088288213138c0844115822a189a327c13702a918ee06180cd014e2b143714627831e0dd2309c3d101fa02a40b6836e8c0b07140e986e28bcf0ae40e98b428bb3168c2d084e70bf916fe0f9829709420714130457791fa0adc2bb82b48b6f032c06f89de8b3304dc05440538b1e07cc24180528a9f02f44bb42478a66091a00bc00d002e153a2bbc0330dc5117e1ca845e85a707cc16945638b2e1f9a2b0c59510f5153e00a86ea8a8f047409180f900ba02122a2c5710fe914d60c7811b019a030c371444f850e22221d4c74d05a20b4c11e80a68737113c217417387360ea2072c17301ca165c3f440e586da03944da81fa8a0715d41a783f907ad0db62ca85970fc9092e2cb87d283f7165c3ac417381ca07ec417874b0e9a1dcc2ca887903e603ec168808305a6163c2c880a701da016c421823d07ee1014430848310e6106c26b84e910fa05cc204886a82e70d3c1878575076e092c0d981fd04b60df4196811b02e602ac1fa83db06ba1acc313836c84970edc1a78573049612bc29b86d309aa19344c4441b80b607cc16982d1083629e41be811a890713940c9423d80b62b0c08f837d006607f20fdc0e503f61d742ca89b5102507ee11e85030243104c53a80fb0b4616841b1893507e61644241891b03f60482281c23d01ca10ec280c4eb14710e6e1a78946847b08f420580fb06fe09762d1824589d60d8a11ec0e5087613ac0f981071276140c533824901a20c4c11e854b0ac62aec20d814e847b039421d850309d6299c12480d103e624ec11e876d0ec60fdc4588769020e14dc555876b0e3e1d7c2fe8771049606cc0dd81ff14921d5412e806d06121494280824484970edc26f834f0ae615c42bb839b095e143c28386cb0da6238c33a88bd0c9a1ba417185ed06e21574125808d811a0daa281c0e514ea10ea269c91b099224d21f1c0fb07c622c2268ca0f0c490f8e1e5895314d213241f1891a899f03ec1b1837e887716543b74425814e151c371441b8b1e07cc2688b2d07c5014e0f983e300a50bbe18082ee87c70a8c55e43ab893a164a053c2a1014d0126022804907e10ea62b88638874f011402382d2874b219428e8866871304b44694009879600241f84387918a0fb2017c02f08350076017801c82d700bc0b5437f805e27aa143c02f050d0036017800c802b00bc00a4017805e005a1bec02f0d3d0b2e01782ca86eb00bc2b0432f805e257a195c02f0bb10636017818c803f00bc00f4311805e22ca042c02f010906d6272823c81cb06d4072421587c600d41f241b5836a085217fc895095106d62ca8b21036a101c17f810314ce00b42fe42ff8b8a13ac2cf82ff05b62bc217fc2a905b601d4407424983e624ec08384eb053e0c9455d814e847b12642a281931491085608182a905ad06d653a85951641054627588b0829f29cc168413d8b7a177a041c29f05a1020643c84f310ed00be01788530b2a165c426854f0fb900be017885280f313ac467402f8492202c03c8857074e0df4041808107520dd43588847005e133c205832f0b422a442d183f307da20dc2f9884b06ae135c27580f70b221624424834f109a0edc1fc853b036a27443f9809f0a0a14443d182ff06560bbc2ef8387027a05440a781cf00b600e204fc51d11fe1562017c07910ae0eac0178b5d020e213441b809f149a212204fc24909ba14ec28283b70ab21b9445e809f042a220a017c07910ae08f42f988490ece0e9c1d486b1108e09244058837062214ec26e8b5d06de00bc14b8a7d0f4609d42db8785060e23f45a74311909a153c5ae423d8ece2524424823d14ce213211ec83704920edc26e83a707521ac442383fb0a76202c03c885706ea2a74425834f01d206d43c289d10fe6109418085da846f17cc2d0421f84f209c4283850f06d5085603c885705f60a64124855306fe0dd452282b503aa14d20fbc3070a05027e3f9880b0492020c04089d1065a027c42641c18ca226da0d5c29f124106a60e98456813f0e9c1d581f3059a163c26a40799016092404f87a304ea18ec4258079109a065626c823c80f306ac4298079074e0eac26981ed032a06a45ae409f90a601e412485c50aa6085403c87dd035629143f983110b5a0a4431d884b049214342e487030cea0b8c172870911c6088c154881d0e72123c26c8ae30b3212a41b98027033e027c002c0050c9e07020cac1ab032a212c42981d509e20ae42c7829b053a07dc0c98386832b06543f985ad00f209242e285530a1a172438188bd10a6274410ac84d09d6299c2d185fd08262d720cac5a903560a640ca84ad109506560d5829904920ae41c481ab05320df41bf8375056e291417c87a30f02092403c87dd062a227c5ae8853030a13ac2d18413109101e6124807909ae065442684dd106d06560f9897080f301e42df884c80f309240d5837f06fa0dd403c843b148a1e8c09ac51304ea2a2203cc5c503560b842f3884b0c0a1d9c14b81d5057209241be808100f20dfc1ba821f03d604d43c08195042a0e1c06f8837108e286442483a5080e) (ReplayFast.packedGroup 6 0xcdc34586c508fe16ac421413784d609d40fe81ff04d221f402e808509d204da116c885037d089e2348652829311fc1278072822f045c430411b91fa23cc35d811b08ad045e08b8816823323f447981a90db5045e1ab81170f9a0c1426a4117837e1d3444287af09aa0bec07682910b66108c3c88439030a1d2c417831507ee040c421842d10fa045c439834f06a211a40a48119044e078415782c70a720cdc341868b0cea08b229cc74b10a209ac139826d040a182c274863110f214e424783d70b0b1ad42c242af8cda19bc33b822d8d8a195c23f8209041e16aa113c1fd040209ac14384e9066e03e443c83630d06123c45e822706e5046608c805b14360ae20a4c1b30c0a0acc15783d101ee02a409282e50cf219f433a861711c6180434183d702920cdc2bf822d0961135647e8627057a0adc14e8604885b09d426a411783aa13bc47085650b1e045a211c307019e209c30282bc86af0a9c40b432f8162282a153c2d5037d0a4e2168a04848f0c0421141bf80fa1f4c3ef8607037e1ecc34c8a2301a2166420588e70fce091c13a879714fa073418284570c39091e21c8185066e1a0c45e8293063e0a9a0dfc60700fa1f4c3ef81bf0f2e102c47387e715221f643f181bb0433144413a8219105106fe303807d0fbe1f4c20588e70fce2a443f181bf0ef6061421c87d9125e1abc53141c387a203dc2d1824507e106fe03e860708162a443f188e70fce1f7c3e9872f0b8a0cbc0e180390dbe066c03880d10b320a3c2d987db0faa1cb42d187d909ae13ac1db87e50a762664247809f0e2a0a54283850f0d9a063e30f81bf12f900e61848a9100b603340368165024600e40c7808504fe091c1ab41c3839e070c36f432f92ae03dc2d18245065d10a602d8385040a07f421484be8d330bec14c88fd06460e1406286de8cbf07140e986de8ca312f41b145cd85360d0227dc53d0fc911e61fc847888db16cc148831507f20edc53186bd0d921b0433a88bd0d1a1a6432b89870bd20c7419b84f704f2173427d846c8af710e40c287fd0af619422d8c3a30b6217a229cc3c901dd11ee058896686a31ff423d857b14e10a9e2d987d50e5a0cdc341868b117a1b142f4831d0a72169452f87d883bb16f414c82fb06460bb415a80c501a6069c36f413786c603e41f94015854e04dc1a88014801b16f418089d9089a117403681dd1226003213ec5a9160209f22ebc3f90fb109f64b08715113a1892039c08f00e6175c32f827c8007072400146638b6603b222fc8850c0d030e061845e8ca316cc4bb80d1015612aa152c17b054918b60ed82b48c0f01f43f4457980620d6a084c81f0211117e153845e89570a64191445f81ee12aa060c6070c5a0302211c1390d3d0bfe359857905fd0556036815d02aa00e4211845e8b330c5418987d089570f442cc4037968600dc1f3445b8a760edc288809e81eb0a5c17380f5023d0b9e02d804301ae0ae40e281d508b62d0a08fc0d7023e0ae41c28045038a2a5c1a083e685a7075427782b901a61c1a11ec1eb0d46127413082e7036103d606280f5023d029e2798662810707841be407d814e12ac02381f301f6194449d82d3121e08f41a1407b86b212d2023c045008e01ec03e83a701060cb2328c0fb06fd178e14b80fb06ea0dfc56380c501a60d0a2a7c29701f60dd456386268a6b0bdc3d844ab814e133a20dc2fb05690dd607d811f023a024c1ba43f587f2210a1c8c46713c90df60e181fd04fe0a0c04240a78816029a151c53b0aba1b9436b88bd098615e44c340a7814e21aa0c5c287040904460e281d30de9039e0e281d30db5029e05382970222039a08dc1c503a61aea073c0a706fa039a08bc627057104563ff888081cf0d8c14b890f0c4e039c32840a7902e029c20d40e78546184a053c0fb06fa0d8c1fb80a701ce164414f83f508ca1f343c880ed06260452073c3d306fa029c08d811701ce046405580fb06c60fdc16782d1061e07840f587cd105e1d2c43c88430f22061421c811508ca0fd41b783c5068a0f6401986ad0d6e185c36b88bd0d1a19243608337029611fc5b0826b0722080c10284d70315089e1e2857b13de0fd208dc37d014e03ec1b183f70236164415182a1053e0fd423286cf08721e4208dc37d014e03ec1b183f7059e0b44309830f03c207ac3e6882f0e9621e442186e30f22016c0c28439017a046c1ba8087022a11941fa83c507b21ab435b86170dae22f432486c1029611fc1c882030af2178c0c58367098d080e2f48b170a820daa0c5c5790bc6130a08ac439030a1ff42bd854e814f03ec08a80c3019a029c16881eb0dc5045607d836307ee0454145859105460a8414f83f508ca21e4421874d0dc603b402d85b30626046c29a85eb02ea062c38e87150e360214346867f0d9a1b140f7833705c629ec135887d040607f427784d70366073c43987af091e089c25546cf8dc603b402d85b30626046c0ba87fc822b03ec59f82cf05a2045430981eb04c6046c02d805d068a2b2c04246a1891e0d3c52784ae8d3f11340ab4697830a1b3a349c1790302182a1eac34f0d9a224c1ea89288ca705ec23d437d86fa0a5c0f9840b123a044607a81110ca3181415c463b86462202313c0c501a61b8a26ac93d12861b2220dc40510c10df62058817080a102c3e6837d0f22102c43588610872))))) (q (q (q (ReplayFast.packedGroup 6 0x2324548817108de0de42258a3c81370b54303401d880a000600e8001012e218200ec001003a025e20585a10b4600e627985fc803b0074000807d0bf6205c1fa803880e7048c0b28097032d00e601c8881086e189438686c5044e1c2430b89f50b521c0c45e89d70e1e1a343f4831512c217a4233809b0446029c0c2833708fe093c3a58072814f22141818790813710dc3128703117a16a418a85e90a6e2584384861713ea1c34362870f0d1a1f3404d8185066e11fc3a588430f5e09ac0478275075a0ebc43e82030ada13a443c409b886e189438188bd062a2584233870d0d8a089c2d489d70e12185c33a874b10861ebc3c88b6105f203b4148865705ca0824107809a80730b543f4401d8182007408c87b6803b030407780010072030420588191522204400e8a8d0e12185c4978806803b030440380c10efe000401c807d0fa6102c5488811051a206421b85a9100620241a78127014e00743f6831b114e25bc20f87030e121c5433a861711c617a418f865705ca11ec1eb892909ee04c42bf82ab0c7a12c428b8608803b030c00e86da814f206402d80cd039e05540538175102a29d40d68812824f20643cd81bb0a32191408bc0bd0e11030601c80010816045c18a80c107f20b540468437024e2a3438188bd12c211942e187bd11fa05b2093c141024e06fc3de4127811a16a418a81370c4a1c0c45e896108ca11d42e1889f031e1ef2060c0010072102c08b8315024e02342d484370182061434b8a8d08ca0e8423384690e061c3c384870d117a1a3430b86c51522170c2f4833713ea11fc047824f0aae063c3948183044601ca0c7c8fd0352168c2798018830710dc30b89f50b521ca43ca87bd0f8e0c84496834f0a3202bc05d80bd036e17fa060c127000200e42058a91028203040df87c70f7e023421b85a9022e0c540c187bd01a20d3c148862512de107c381870904fa1afc38a86750c2e11a42f4865705ca094427b818e837f033c13b418f8e521ef45b0809b867a0c8404d88f683072a440468a45018600743de87c70d8e016c06681cf02aa029c0ba8a750f9606b43e440c18282045c18a80c082831de447e81a911e61a72060c1371522023421b81030c4a1c0c38488bd12c211942e180c111fa06a406782b7068612fa060c4370c2e27d439487bd0f8e0d3c494851907ae02f41e48025036e030209bc79511fa06a43bb4127800200e420582d5022f01f42eb807d0fd601f421b86250e12185c54887e30fb20d3c1eb83c5022e119413e411784ba0fb205ec8e30c2e292c1eb408d8f9e23f40d488f30dd900e603e88170fd20b5426a87cc800306fc01c880d062a0004046840b11ce217c53a885d017a1f0c18382fb060a1e1c0688afb030a128a05ec2d5101902360df8039101a046c16a87c2807300040df81171012200c399808d026e239c01c881514ea1edc40982fb060a278c29d87ed0f3616cc18d8291130e1c7438a871b0cfe224c362865705ca0824105820f024e04a409685a5017a03be1fc8806817b10e446e847f030605041b5860b07be0d4c301408d822e04643db81370073045c00088e7102a29d4409853b0e66200c0df85a31522201c26b8811076e027c247834d0a0e143c3cd80390efe10e405e892f0b6a1ab435986170dae192c36081e50aba023423c403991ce29d44098a911022123c2d184d7100e070c40a828d0e6a1ccc401880901de00e43f686db0b660c6c0cd89870e2a1b3414a818e826f102c0004117800206fc18a8137022e0fdc1fc88e714ea0b543de82fb060a03442d985a31522210441f87a109ae20f429d813b84ea14443f84117826e06fc0008117081629d44738315030a0b5421c81c30276168c54883630af60bec18284d708ca119c23480d107da12fc1f985b3078a011454b82b9015608b4420883f0f4220f4153c2750a221162116c2910b6610e40c28315045a10b443b8871091e1614496422d8f5a1e74392846c822f00040df81370816239c53a85a31522135c16a81170f061de43c7878d0f16116c4f04117860e045c3e44137837e04dc1fc82d50f7a23f4479816d83521a0209bc1bf062a000409b88fd11e606a41a1816d0d3a15ec232840b097e0fcc1f682b5008a2a5a0b6c8f311fa033c58382bd0d0206cc0e681d5127e1a4434d8219003104de0df8315000204dc0c2843905aa102c4738a7502771f2c54887bd0f8e24f41a786bd0d7e22f4449896d0ce104de0df8001081629d415387c90ef2045e47387cb0a761efc3dc87290e56070c2d18a910f7a135c3e383b7013e0d3c24785110a0e143c3ca80ef0072034436385b3052227440cd87150e361b3414a861f0c9a12bc1e383710d4a008430640ef8b46091407780f9008a070c2e2816b00720d141c089a28073073c01c40ef8b7a0fc41f9859102da04ec177400190c2000440b40918936148c25b4001822e06fc03e822d0e9a108c26a879105f60c1403f80ed0f5e0fd42d98439030a0c543fe84650b861814048866b00010246302874b105e214431f8683066e09ac139826d0852286c37182b9033602ac44b4001887216cc18a81850ffa11a423382910e9620bc42881030cea22f417286570bd204a410382090416083c29b813703c20b1c077862f0c6618442ff82f100ce0d4c05d800104e60ed44d48090826f11943a5882f026e) (ReplayFast.packedGroup 6 0x754439893b03c207cc43c848f01de1c7438a871b0e321a3432488930d8a0cdc0a583d9044e09b41398065044a160c31086190bfd03be21c80ef066e1a1434588f911261b140a583df129e22fc1c98063040503be21c827301de1b2435f86491126052c1ef894f0726080c3fe40ef917e119403640cd8162024c16c88270fd20a5c2bb40bd87160e3c05e40bf877e1aa435386110c1e16bc2a140b1800e1f140498001016202ce02580750f9502c600387cc8127001c00087570ed61dcc04880ab009601a43b887530ec6061421c83f914c61afc44983df125a0d243b681d509e22a7425c88af09750246029876b009601a450187710ea61d8c182818508720fe4216875480f7149c27084ef097600d4071806d86c60dba034c3070086280a029c30f062a0c4c3ac80d1052e22ec16682fb06460ad405081a500661baa021c30711fa11f2018c0010ee5001e0008007002e203a011c2530985008624c8053163d005e3ae82a900ea2b6c00ac04b102d00362f4800d0bd5001e1548001002a03bc00382db0002012c3b84007800e03bc000802101a20c4c00b402181de001c010830f062a0b6c2a985fd00021dac3ba8759086e0a7c54e8a670eda0b343b781e115ad008600380ef0002005e16d82a90ed61dd42d484370c4a1c0c45e85e9130e14dc3b7810705ad001e1548001000e00565728768800f000400382db0ed5001e16d8006801f10d41d9847e801b11a41d1400781de00043b2875f0e3e001c187831506260c6418b875901a20a7c025833106660e9c16683250ee21d8c0f081f3076e1dbc29d84dd0aba25fc37286ef010a1b5c36280870986298c31484951325001e07782a90002001c16b804b0ee21d8c00a83090002012c3b88763076e0fe415482d70e3e1d7c3b2800d0eb60a3c011871d0e2a1c6c38b866911261934007876d069e137c5a483710a1e005c197850700420aac0dc89c5111d005e1a786cd07f20ab405f80b1095e0a4c1ea400f83a2003a00ac3f90ea62aac059818508721dbc53186bd0d7e22f4449894f130d0036154800105ae0a7c2de876307f2012c3b8800d019a01b43b6813d02120054282852502ea05345a4801705e61a1c3608717082e08e419b8a63086a024a011c5b30121003e29884f1096e2a0c24d845d089a005a003c0ef055200043aa80310ea6001c180875b0b660b5c02587710ec609d41db800f036606ec3b68a9d0baa02444cd87190ede192c26e8022801f09d414785b30e3e1d7c3b280910e3a1a34334867f066e0ab4171817b031202fc0588726800f0004077875500621d4c38f875f0eca0aa4003875b0b660a3c16b804b0ee21d8c1fc800f00f60ab40d981bb0eda13c454e804315061744034817b0312024438e87150cfe224c171820f04120cf415289928123261c2f4876f0a6e041a03dc2750b661984333888d0cea22f435a868705c60c7c2f5831d066e083c23981890679003e000875b01de00c43b183f905520b5c023804b0ee20a3c3a980ab055608643b684f1153a010c03d85870b161f5c2e88965163e1774007837680f709d42d9806902ea177c0ab815d0a0a049403082e5046a196433d404388ba11342e980170936010c03d406984ea16cc216833708561a0c2ef89bf0cea22f4297801705ca17ac1e789c28063061421c893f0ee21d8c1fc842c800f00043aa80ef05520b5c02587710ec609d41db8069006202cc003875280d30c943b187710eaa06cc0dd876d09e22a44144824903c21dbc26e82a280631d8c1db827504321db454882490ede137429d855d0dca1bc445e8669130e007e2be82ac800f012c3b885c500e21d8c14f875501560aac10c876d09e2001c54881d704921bac007c3630c25001e003845d089a024400b40078b7a177c4df852f002e04e4007824702b61bac0188069000e12e42c7801e812709c413c826b0e3e1d7c3b28a570ede13ac2d8815f0332024c102406d88ba14cc2ef40158b7a17140b585df0a66149400b813902b201b411d86f90dd500362de85c502d62764006845d089a005437541098b7a177c2998525002e04e4123815b00d608ec0cc816705d503be00082db0ee503362e2816b0b7a11742268015002e1bac292821712e903060678ad2803b059414340018002007404b886a814b163c15c401d814a030400e40a58002203c03e87e1062a042400e88e704ba21a453a88671076137408987c501de033405287f7060a21942d982a70f4d044e03e8001101e0b543f0410988160072052c4f103aa04242b280a50dea0a7406282b8819b23f406640ef89120bec066c1a911e61bd2052c4f107d5010e24d852312c900764358001800200740218039102d026e27284b88087000420280a7102e0076000801d0086026a024c1d506a9010e06b840507960f9c1f28043072a01240a984610842170c0778299053612fc1f7830d068603e40cb8363014a1324595404987960f9c15e88c311fa074c024834081370074000845f007322c401c88d4803b0004060801c80e7035c173811f079a030a00ec001003a026c06b83cb058a0f9c1f2844b008603342e180ef053612fc1f780490682044c0e9807303fa0d8c264820481df0b9c08f40cd82d211ba061c2b903aa179a021c0d702460474021805b05ce03dc2e6409b8f9a000404d80c18822029e12e83cb0d62)) (q (ReplayFast.packedGroup 6 0x21fc2fe859f153a299c42284d7083221d443d83b70f2614ec18189cd013d010e01380d10b6600ec00680010e3e1dd43af80910156010c02587530ec61dc40c2843907f210b449e87fd02121d5435e86c908ce03bc45e868d0eb217a419b855508d9009e006801b0366000414c80268077000400d800d0076015a049c881007a03b202bc31301da06cc440803d8532106a01dc31301a20a640d98027856a0bec17c87750f2610642cf8025809617f2006c3d3000e00343e683d3000e0444006c5c5001a17ec00d8025086e0fec13e82d90fd20a5c23488510e9620bc0c385a903660ae4055862512021c2434286350d7e1c5430b847f07be0eb41c68027007617a419b855704d6023c43e8119040613a4040403b861e0c4c18b82cd059e25fc0f780eb0596042c043836900750096018800d886e16a42e2801b03660004006818707f60b6413e8055074211a40988a1f01561894480894b0e121a1431a86bf0e2a0f2430b833708fe17a4127808f0aae00f409e83690215003621b85a9003606cc000871f0ebe1d9431287030e1a19d445e86c50ec60fe45b0827d044e119c04980d1062617a400680ab004a0ae4145865705ca09440cf858c801b10dc3128703117a16a418985e908ce0fe438686c516c21c2430b867512a20f7c2c1834b0cae0034101825109ee015a049c4370c4a1c3436282270e12185c38786490d1a1d9438f81b305c20a6415c82b501560bdc17c89510eaa1d4c1e481850dfe04cc0a5863d04560bc418b833680370f4c03680930002006c00381410221040617c8100829b0c0c15a82b7104e00cc0e486ec82930c0c15a82b7104e00cc0e4838282831dd459b82970096211443f85fd0b3e2a7420c88750f2608643d881cd1299024e1e9801b00da00042d484370126172c38686c50ec60fe402587710bfa24f41db8a9d066a1e643b640f185ee18b2049c4370b520f4c00d800700da044400082d9030e0fec02a827d052e0e8423481310b961c0c38787090e1a22f4346861b0c2e1b142f4833713ea190423f824f011e155c09e8369007a042c05582b9009607543a3809310e100f601e80f08263015414b83fb030e10dc2d4830f06620c4c2f282cf01da172c0758a450e1e1c24385870d0c36185c32586c508fe04c40a085530a26156c2fe8aa2828304f41b4810b015602d415b82f900961e3a09ec04b108104c63d08a6300961eb208cc5a90ada15bc29b850515da17a208bc2f9083a265c0d2847c82230004059c0b30ead006e036800700021f34088830f062a0c4c199877307f62144417874b11021fa407685a9086e233414b86250bca1c0c384870d12fe0b3435183250dae185c36282cb03c207cc212864108fe021c43c801b136e180c3478497098e130c1b3835e822317ec08b803107f6061c428882f0e9622042d484370ffa227c312846910fa1c0c387870d117a1a3436285e9066e11fc29b826b04da09cc1d68093022215b208bc03107f6061c428882f0e9622042d484370ffa119c23486250e061c3c38688bd0d1a1b142f48149066d04462778872817b0be415e40938c521aac21b85a9072211fc04988d3077e142c058c34f022e171a049c517017a258a036c093016201b408c8131027e05f409c8b4d052e24fc53e8aab10d21e9c4338275066e1a0c34288bd0caa266406882fb0b7a0a6425582b502220754051886505e61444103823082730c3c18a83130fc2049e06882970b7a0bec582812705d904c603680b10f120c1c589411980da21aa089c29711fa27ec15b406d8162024c00083fb030e01b4183830505f6046406885b30626016405a84390ffa11941d0846700aa00b4007804b15561d1c415884106c621dc1b78137143e038c0158131040208140f0826b02260cda098c4d709e204c4438413783a6071400c4131936624b2016c02d15561eb43d087ab127a236c4c3405985f6034418985b3060e061c4f08059127e2aac3c7878d04ea264208cc0b100da0bec18283070126061c1fd80010f2202d421c82d90fd221443ff80ed0f5e0a5c2d987fd08ca119c007887d01520acc03d8873023200ac071893b06de07cc1b141198e9a1d2c4178851019a07840f9887902260cdc1358205082a210c1b184d707da0f1435041138b661a0c34288bd034623e458b889700c6052a066cb5b050e07f2054c2970572074c0e28605084a03f41e8893b0152098c16e406d81260fec0588001019a015420e89970066044c09f80e3014222ec187857b08ca01b2007c5b307f6061c21c810904ea10b419b86830d0a1a1c34588bd11f2224c31b86c5063a052c1ef800f00ca018c19c800d007600f4085406d827e2aac036411385b2015420e89970066044c09880d102320c4c2d98055083a061c13a83370d0622f44e885e90a6e23f40838a24826310744cb8033023212ac14c82b5006616f402388fd03aa277c58480c704321e0a089c1131445049e20e80a3024d046647e893f02320062093c997008e00cc0d389de823f031c06c80188227044c47e899701de00cc3bb4119818e1e3a089c8fd057a0adc0e981cd053a1a42084c469044e1ff435f8893129d033605880cd061e0c5418987e901da2c1414b84ab014615da077c29714f90336049818707f602c40668851105e1d2c3c880b508720b643f4829714fa15dc15a87af0132) (q (ReplayFast.packedGroup 6 0x1e4418285b313320a443d7871d0e3209d4346867f0c96156c19b807b0cae0b94284851502f208241c4408d89ba16a440289870a261c5444e88a90f2203043d7406389ba018c440887309aa0c143d782750a22116417d8662807704cc018801b001a0b0c01d8111011a1f2409cc2d50fc904463e582d50fcd023600d8031026600ec0068413152217040308067149a0032033c6c30f9d00ee00682c3007602fc41f884100760034209811100c716a4033403b86c6003420981c3046e2a442d184d700c621ec040886f0b5214341a7803b0e061c2445e861711c617ac25984a908ca06cc2bf84bf057202ac06783dd088a1e32031c00d08262a4411b81c30586018c0c787e710fe21c42d4848f01161eb44ff8a45115203b43818291117a0dcc2f583c51301022e32285190e12238c28e4063801a104c2d184d7152208dc154853b00c616a42d98875011a034401681170a22099437340638a76003420985a309ae2a4411b82a9130e1c7438a87190e2e19fc366862b0c96018c033887510aa02343f5848f022e147456681e5005a141c28782c103c620043118657078e022a033c9870e2a227403088a9164a019a099c00d0ede1dcc203804b0ee208dc548877500c21db208bc27514c100c60188117001a04c40f9812b01f60ea2098c41314e904be43c84d709b61374439887d0bea149c097832b12ca0d641bd83c10acd04be2fa84ef0a4e0cac25a4117822e0d8c018800d025e1d3407d89350752243c1e8834503de0634561412f806204ae204800c822f00c4090800c807716a44548b250f1a1eac01d80c08227104c29e4111846e2112085c5f3124504262c384a1070a277a05fc413152102ce09788a881470d3c2868a330c8d02760ea803c80f7060403d40998a222702048c5f50b4e16cc07682fb130a176c224852c8113034c062834480f709cc19b406f860a154431382b680db075415c887d0c4e1274169406189b20182033c78b0f520734060406386760cfc26040618a1a2012018c0310ee50166293832b11c100c60068059006214043b740318ec6012c3b884dd100a14340184059949a1dd2027c0ab009d015e2fb881a8037003418a801b00ae1fac52687e880af006c18980ed061e06ac0068775149a1dca00dc01b06620c54006805705ae1fa416184130fce2a442d187e309d606543f2405780ae0c4c076830f0355015e1988313061e00343ad829f0ee6012c3b882cd03e61dbc54f80318eda009e2038a9080370c54187801b004e16643ac81dd0fd5009e00d8313061e003414b80270062015c08a80ed052e18ec44086270b7a069c1764057852e104c16681f90b4500c63ad877509560bec2de8b0500660bb405181a70dd5009e00d8313061e009c01840438a2201ba018c75b007a1dd200dc01b06620c5400685a9008600c42cc872d0fb61f5402b81b303aa197c3f18099018a191428c870f11ca196c030823100b21dec17c81910c9d01662d48319062e1114032806700c626dc3018493041a068446983c70de5015e18a83330fd2166414c82b90b520c542cc83290ef611142e5870f0c92003420987d50fb61cb418c83170156034c062814702961b7c032806700c6066c4db8603079204ac04e88d30de6124424a84fb08c500c601880438ee6015c0d985a906261d6c1e9801b00860be43a984450b961c24471804b03aa1dc43b188290ed9015e2d483130eb60f4c00d804305f21d4c22285cb0e1e192422283150eb21d9438f82a90666287c055814b00c626dc33982de80870c4c3ad83150eb20c3c47482991176107416680a10066045c071402d85f614d200dc3150626006c01680310b320bdc3cb4031861e009a016c75b05ee1d5200dc31506260c3c00d802d006216645228796806300c44cb403b839a07140e9869080631ebc0e48627083900b61878313062a1dcc00dc0d105320adc15a8033003623cc01386df03921e5a013c0fb1175006e01987590eaa22ec0e480a10dd5003600683d3000e1f14000801b0ed62d34435804b107621a40138275005a21b409c82fb060e03444d68aab0b662c2a016c8690b8a144c2fe842714ce2a7438488e30749009e1fe87a713fa0c1417b886d0bfa034454e8a11069e219200dc00d07a6001c3e28001003621b403681b30ed6265c5a6401b8036009c00683d3000e1f1400085a90ed62d34435804b022621a40be889e804f003443583d3000e00343e287a7039a00043b5899700a9006e1e98007001a1f1418987f705320c543f0830f132e22ec20e82cd006602840d286f4801b00041e98007001a003e05987cc801b003400d80010076009c01683fb030e06cc1e9888105b2024c417874b10a21fa42d9829701de0ae415a87af01560c1c3c8843902121ff42328467001e21f403d8873037a06dc01883370d061a1434588bd11f2224c362814b087a11fc0338089017d00c613682730c42225c2ff86430c2e1902016c031004f009c06885b30076003400d81b30002010c0c383fb00aa0a5c4cb8a1f0156015c30a830700b210e42bd83a108ce00b4007809100961d1a048c3fb07a601544cb80590af6119c06883a1143e02ac0c385b308720c1c14b8615005a003c232804b15562104415887706c60dbc071803502160244438410b953a13c42ea84ba81232ccc074871707720ebc10140578096) (ReplayFast.packedGroup 6 0x265a021c3fd069e137c55484a9015a02dc50240318eae04c43e4400d89b214ec28685a9084e2a6c0ca8a310e0609e4138839d0dae22f448385e9007e067418a800c80530ff403d80b2803b104c18a87d50626034418c85a905320ca408985a30ef61f8c26b87d911521434588865d01460d3c38483bb076206cc30b83a3009e0ae2006c1c103cd001603f8843003601fc16d87cd05b21fa400280ef0f5e171414b874d02060034021887d0bea024402c801d10e6045418382fb0f2203b40be8051057218140e9802903e60b345ad844f118e0cb2014c0b5069e0ff41e98879025e123c01480311275014608183d300a207cc02e4051816a0d3c1fe80ef0f5e040c1e98879025e123c014803100b900a603281bd00a200a44d84031869e0784046848f10a21d2c41780310d5a1adc35986d70c9222542f7851d095e150428d822f029605142198129111d00c61a781e1011a21443a5882f07be0f6c22184330b060f24018860d0db21a942a085ee811b123c0db81a306c9010e16d87cd05b21fa407787af0b8a0a5c13a8043056e0ae408a8307036607543c8887302fa1df4414404385b61f3416c87e902060f4c02e82db0f9a0b643f480ef0f5e09d42e281eb03e620b443c879102fa1334097809303660754021887280bb0a5c16682d116b602843028577007a0c1c19680e304b600ac0fe400580360b6403f87e905b61f3400688810b52001443e805d10860a5c0ea82b901560ad4277810307fa020c0f581f3105a0d8c3c8817d11521114586870f0e120f143248617028e0f7c0928349097612e451685290a3e161c12f830d085e0bd423582c880bb01fc00d800510fa0b643f482db0f9a0a5c3a6805d09d207cc5ad828703fe24ec302405d80ba01fc421408b8d46109202ec07f10f2220400d807f05b21fa416d87cd052e21cc1fe834f01161ebc0e682b5148a0c0c0768a110f21001603f884300360b6403f87e905b61f3414b810300ba21e40f982d1000a06d40ea80a10571001600d82d900fe1fa402e887905b61f3414b81f3059a0c3c1fe8553110216a4428874b105e21cc108807b09be023429f80050f2202bc15e830300c61ebc082889e815f137c05740b389be0ae4057c0ab00c5017600d807f110216a416c87e905b61f3414b84dd015e075415a88050a261ebc078830301da01743c840af80fe2204030887280ff006c006807f015e293456c40af801a140400d807f16460b6c081804b15b6003403080270f8d01fe0068a4d0036040c006804b0a0201fc41f8841108a0184013883c80ff0034013807e810729e4524407f801a006c02a810300961404041807f143e06cc0e680af10f621d43d884dd04ea010a057c5a9015e21bc57b87a909ba14ec4b58a34815f137c051408387fa21dc43f887101160d3c3d68a450a560344508878e80ff02ac00d83fd001a01542808297008e101c2d184d700fe21ec43a84190a761e4c080814d01a21ec42d98313027501fe2d4806310de201428987a9148a03440a48313133202cc3c540638a1a0d3c2e487090c2e238c554405d91520c4c27c405983aa016201dc2b9021a07f2018c34f091e19dc366808305c500764c28455089210bc2968a528037003400d80310076018c075806d0e9a00341e9801d03aa139424c870701a6016c24181f1031a1024091401d9086007444084d505f601fc182874d001a02bc43e84e90bea04ac06081c50c0a0acc02e81f10a960a0413485690a42088202ec18d0246047402e80f301090306274874d01820ae450d848d00b6062a060c4e909aa0c1417d80c50c4e0ac408481ed036207fc24f8256815f1fa400e888109aa0bec0768291060a1ebc211879110e61d2c417800d09be09d4288840901820cdc0ba80af0c0a0acc07b811c815f0d3c26a874d015e0ae4091810d80b6286a060c5b30fe21a0c3448675117a192c17285eb0abe04b40b083bb07620e8a057c0ab018a189c158810903da06c410386570cf219ec33a861711c6196434184a904660cdc2bf814307b9007642187e90e9a0034057887d09d200743c88191019e04ac08e854701ee07c405dc2810c0a07fa00ec4e90b521d34006840911521c0c45e89610bd2119429b85c30c0a0d1c31386e300b6007410240af8b52171443988510e9620bc154800d0aa614342fc808d0a7e01ec20480050f22064406780c1057a1ebc17c827501da1e6412083ad1485001626f850d069e22a422287090146185c47184a90afe124c1ee80bb015e00143018693113d01ee26f807a81d7003401d813100c50276384861711c627cc1ee408d8b521b442f4407b8366028a031c5010ee500ee018801b026600ec43c806300db22143f4406380c601ec43e84ef07a601b202cc5f500b101b60ea806d0b1e0a6c50d84b900b609644c1407b9086018c3a6800d07a60d8c03d88810fd221cc43e812f09aa02442fa82fb060a03b43d78291081202342f5846507e612fc2e180f9070a1b8c302828705720434087848b03fa0f0c0f48084811b0d3c247871d0e2a19fc36686570107147411484ae80f71d3400685a90fd221cc43e808b0f5e073414280c10f2222a4381866b117a17ac232840907e612fc2e180eb01f2291421482b901da1b8c0878083058d018e421853b09ba018c0ea808d110202743f4882f0e96214421184d501da)))) (q (q (ReplayFast.packedGroup 6 0x15400d4003801a006c00180490a020f2c20183630f9229042d188c90d620a5c46a887709ae03f423280c30902143406f8a6f084e1ae41a487030e121a8c45e88e3061e12a42b9896080070f2c20184bd0b2a01841b180290032000c020817d00a5006652087ca80070d8c35884650806232407e802907960a5c46a8041090204dc0618a6f042a00641ad86a303d60e5c18789610e3a1c54346889d066e191413587ad000600c402dc1af0145006606f80cb0031014e3e584530f1d012620180290bb20d8a023c403001100a620183cb06c1003600d82db0036040c02480290092006c00685950b2e011c033885d0fbe016c02940678b2e165400e806710f61fac43f805b89ce07cc083829700b5019e00e810300ce012c438406780aa00741fb85950aea040c14b8067086e13441a7813c80cf21a443384f303e6041c02dc14f1276152c55d400d8036040c025800c8093290402440578a321522024c00d0b2a101c023c5a314ea217400e8080801b001442d800510c6217c029800d10b900ee223839a806301bc1ad83970485006e018803b00da00c401d87cd0ee60394000801b081e254c07d836303e60ea200dc03b00621f34072801b10c100c6024840b1522016c01d8049008e00c407280010816015c11b806680b700ec02480470062016c02b85c080b700ec0248047006201e402d813900ae012202dc0e500020b0c006811100af0394090800080631f1c02d800100621f3c02d80570001016e2ca85970f9202343d94031858600c403087ca808f012402380e5000a000402d80bf10b5016e07280010262039400280010216218c42e82c300c2217a023c03b008e1f0a024c03b0eae039400287690092016c3ba8069846e024a02dc049012201242d18a7509e61dbc030877080931d5c072800508061da201dc2a9008e01f4034807310c21d343f480d70b2e0004207803b110211445a383e4807701a4154804700e6218403e87e90b2e0004207831501ae1d340248001081e035c3a68b4707ca10ac2d4887300b6048c2e58175031a121c24287030e1e22f434685e9066e14dc135803b10fa04642b584d709d20204282848f168900ee2d4800d113e21e43d781f1039a00ea039c06900fa025c0398099000201e41b640998822035c0858751168e2a440534073882217140398099000101ce20880d71522226c039859107ca016c2438122814f0f9402d8123090e248a02dc05b168502662ec836c812f0aa4023806900fa1f7c18a85970002104c08d82c3017e29d442f885b10ba1364030886305f60c1407687a515f60262048ca910ed901f6154804700d201f4430840501e901f603482a9008e024404b8863136a042c42e859500f90246154804700d2024404bc41101e902464da885d0b2a000416180bf10be018442d40698552011c3b4877300d21dd4044c057012501a620185a3152213cc3b6877100c229d43b74057881a08da020c5f712b500fe020803f0989011e00285950b2e011c3e680b30ee5011e00285970b2a007402b80470f96207c3e440478122011c044881f012d015e0028595003a015c3ab87cb00d21f2202bc0050b2e165400e8091008e022404b84e700ae168c1fb89b50aea15c43ba876b0ec610dc2a2894b0e1202ac30b8a1f0a0607543b640978876102c2d085f7099d022614b8771011221da048c1fb0fd20db43f3806988162a52014c00f0f8900760348029003a01d416d8ab1149a1f32034c06901221fa416c801c812300a400e80050aea165c1b684eb144616742d1817d0fb21f841fb809080d300a400e810307a601a4002859510f207cc02e84ab015101a614b8029003a154c002859500ca2934034813f060e107404b84eb03e629d44de8310812f23f45124069955601a2048c3b7133a10e44654069935a219c3c680ef07f610e43d5842d107d01961878313024d00a62a9800501ca165401487cd00a61f22021c50d07fa084c22080428053007401480050b2e00be02a87e88053154c00285950aea15cc2b8801d052e00a4440887903e624ec1668b5b0c0a00bc2df832d0dc6099c12d88b9165a21cc108884309ae05ca017c1f3005e0254272887310860ff410984450f2202bc05e40298aa6014c14b8553000a16542b8801d0ac220fc01483e110dd007600285970b2a039400e809100d2025c3e688790fd2153c053829708120194435884304ea02b204bc0b7012e042c07d840b06fe178c1b14069812200142cb80e50eb210ec3b9875700d22aaa056c439030a0cdc4688a62812300142cb8595015a024405bc0e50f9a26d43e44091812202ce43c87e901f629da048c091012f26d41b640918242025a044c0fb08162b1c2d1837501120242056c0050aa610ec3b980538a020fa200ec0050b2e0394187831301da007402981ab0159014e3b980530ead0076002831301da0cc4187859701ca02cc0d587eb06da1ecc3f4872d003a025a059c75916ce10ea056c6990f65029e3c881f70f9902960e380a4805f0a7c01740a5854208f2051c2a104c1027e59f80cc80431394010409b89ba027a049c403014d024620584d2805f2cfc017401180220df2046c40b07c501fe24c809a80070bdc001407b85360aea037c3990af101963d7806f0f99011602280ff010901662f98a9c80a313c40ea8a49010602940c9404f83aa) (ReplayFast.packedGroup 6 0x14a033c49900a501961a783f9086e084c17f83d680c3000c39a405d80061b6a02dc8b1048a1ac202cc4391221015e471804a80a7000c409404b8a1a137c25440498932247a016c0e5116e000200ac01511322052014c9ed08ba1dfa00cc0450efd0056577802d0eba01545778815005a1d7457884a7002a1dfc022880d0be200a200ac019133e005200ccaef005a1d7402a8aef102a17c400c802980ae012200cc01515de00b43ae80290f36129c578880d0032011401ec2f90efd0056577802d002a129a016c041005900a60258053102a2bc42538aef0051006657885a9094e2bbc4068019086e0fec02287b70efe265c20e8827036600cc403803d0db6072c40840298052203400c80450f6e1dfc4cb882701cd012e40a8aef00b6012a029c8150be20c2c020805280af205427688b08083015c406805900ba010440a405d80c20174408406180ae20342088a9080bb017440c8057101a104406b87350a1a233c26b80791026123c5a38b4480b3015c40680d700b1017602b880d01ae042c02c405b8496000202bc7f9100e015c02c805b149a206202dc811100e015c02c841312462bbc2868a150e12238c28e8a7510250166000824b08160a5c1ba4057818a034c36d829b00ae00042ca824b102607d448d4057819e1dfc0558811069e104c5268819088a16842d18aef09ae1894286809c808b02d41fd8445008a205c0bf86bf088a0fec23f8103100e0edc029c04b10290116449889d114900f628c80b080770a5c25640398be6006200ac0170f6d004e009881500621edc072801500020b0c40b401380621edc0d9801303a2205c40380ab0806204426f8a75102601a440c801f8a1a2cbc34a801e8027004c40b802789e222c2009c79b004e00c43db80330366077c00980e10156205c408851101ca01e4208881308ee1b5447186690e120ab42be85c9103208dc000402780621edc01980ab0366032436d81c71022009c3f6828f055a199444a84771026054440b402780722064288881700761a541568581004d00ee26b88b08073171403888168063032c073402f8dae22f456e8945130e272c0f0835d061e119427e402d800203943db402989e622c2008c1eb00210096001879a803b204440c879b0fda14644454009880622c454882450011006e0e68a1e801f1434515400d8d5e0f7a003c2d9005d00162188a008007006c003802d000e000c00d82d9001a1fa401c88608007006c003800305f6003c00282d90fd202a40528056801f001400182fb000e006c08182d90fd20a5c01d80a901be032c15986e3121e07ac2df80ff01060cb427a807700be027a002c00700060bec00d810310c200142ca859710f21fa40f9805d0151003616c8045052e1fa2003c0030112000c00380030036003c02c8a9d03aa17c401e80ed001a216442f801d10ba01fc4cd87130baa00d415e401d830e133402a80ef15f5003e0078003003600a449f8025006203b42d9800d10b61cf4410885910be061c1ff801d10ba01542758297020e0c442658b1e803b137c1db853b130e1c6c38c86c50c9629ec450821f0ab9003600e8005001a165414b8877020e25043988b288063291424484ab0062216c42c885f0f4a137c57d8511147d00c600e8005001a047c2ca8aab10ed00a65268002804b20e400e8840801f000c007801a800f00940728a4d000d00963e1801d127e1f2a007c10305b60154032800f149a1f12001c01b000600c4001801b005a000c01280530051015e06f80cb0dc500a6001802880a70a5c0ea82b9056a029414b874d007200ec43082e90b6d0096001801b0062000c012802980722184001801b02060b6c3e68297008a00ec05480df01960374371805306190096001802510d62204439884300ae0a7c00d83ff030e16a43a6874b105e0b6c01c803b064a1f344308327008a021417c82f7010e1e443d78a8d0d2e146444f8703087e21f445e83af005221e42ca820280af0a7c001830f0077006c16d803901161f3443081d301be0ae2012c0030036040c012803b10c20b643f482db0f9a0a5c02283cb080202a422980df01960c3404586e300a707ac5ad832d118e0042022c8c30aed00ee001801b0062000c01cc01d10fa006c16d80050f9a165414b8879165207cc274802901fa02ea012c00300360094018c2d90fd10096001801b10e60094016c2db0f99009e0dd8056804b0a7c00188810b52006c0818027004a218410e840108a6030c522879101be032c3d7817d0dc6181428c8645113e07ac27f80830e1221f401d84d709d202044718a6f091e2a2a012c325053e007443e8029004a21e2014cb2903e613a407e80450c0a0252013c29f00060c3c4a0887901160094430821d0802037c06140258b2a001200cc0e5000d000e00c80030036040c0128a9c8033009c001400d803a158c002400380360b6c00d800d00061f3c59b8403079621d414b80490b462354520845309ae21fc3c9817d018629d412280df019621ec35886ed0a76119424088fd038a1a8c0f58a6f061e01bc1ad85ed072e1c7438c868d0c960cdc08b826b0f6200b402d82428007003400d810300061f1c3a18403079600e445888d514ea010426b824510de21c446486b1008e03fc2408a6f003200a435181eb002229141968077120500a609a87a88033085457540038006)) (q (ReplayFast.packedGroup 6 0xf2c5a2400b800a028c00087b7000e206400a80ab001e06ec006800b01420212005c00100161b6a006c0050146004c0038819002a00ac54f80a904d62a9a005c00b121e1a8c0b780250022043c04f805f00ee00d4196801f01cd0006004800710320054000851300e203ac54888110b52109c01787028013001420180a2800f00140518027000a028c004808b0806001a004c00511aa028a003c0050146016c042817101260de42258098800b001c00287b7100e003440883d3002a005c01c806f0b4214ec0228091076e026c07485050012176c01485e0802f0ff405c88190b52018a006c00d09e226e42d1400d800a00643ae80750029001e00c875c800b02ec0068023000a005c00d8021000d005e00b800d000a008c05d802d103201bc0ea85d50091005e002800d007d0016006806f1022008c05d8001002a200c399803313c600f400d88190b5a0074384861711c6201c1fe834f009600142bf8016806720444038023017600541fe80370086015c40c4023801a008c075899711fa00cc36d80a100f100de00a834f127228440458818804702ec20e8006801b02ec00380bb100e0ff4000801504360104022881109e22a740ea803b009e02ac01b83b7152617544f184bb0872008c1a4800c806f000400a808b1032144c01b8426808b0054288851d11c61ba445089b88083005429d80010b422a4440885110a3a026c36583b7011620642d4802e807f01a404885a2806f02ec00080410e16192c38486170e0622f436b801510061ccc2d4853b0b2a261c4e5816309e20754403805107fa137404a81e10ab2130c047826f073e125c052400981c2002201ac06b001100c606d8008805b000c022402387f60162003c00700aa205a00fc0d10011006e17c80088033086c0668019003e000c081801b07a600e4492401f803e00640018037016a0394018802d0b52143405b87030e121c2c36b88bd11c6192c03e848f09b214ec23b803f1396261c026855b08d2008c1de80a68063000c40c801f142a1c242868087003e00644718003100e1474038402d8006206200fc40b01050066001880d0032000c208801f103209740188085005a016a018c08b1135007e0018103003702ec05a40198816000c05e880d000616a454888110a1a285438187090e161b5c45e88e30c96000c02087b701ca1ccc039853b091e13644e5898708ee008c0b180ae801f136400f400980061dfa000c00300da000440c80bb0012028c00d809d0031000600480310146000c03680150176003c0008811003602740294031801201b40188003006a01740518015052e20cc00782b50efe030c03080be80bb000c3e94037820600d2018c031006b000c05d40318006005401a805d0006006c01b803101b2014c03640619272201a00cc003003100d615f80370062017405f800301a601b401a800f056900d600d803501a6019c081858f0972166c3288064806f002401b80a280bb00240514037806e000c14e806d017e003c06182b4806f000c00d80c700da00dc5788053900e0edc074877e806f01b4001801500a6201a018c1030036002404e80e2801f031406780191031002600480c50182017406f80d305790026004807f0186000c0188403006d0026004829901ba0ad2004c00f0006010403082970011018603082b8801f000c036807b103200542a98a9301761dfc54e800f017d018606f80cb00c101fe06980d7010101b6036809680af111402b406d80da0324076406d8006006c05580bd0116206407787d310661dfc0368909088a1c2430b88e3012201fc041ca91017d01fe044880680db0a5c2d480bd014602c404680cb01be0f2c04180ad00fe01b2077c2bf01d5006e00d800301d7015405d40b1800620340468071011a169c2c48a9100ff02c405f402580fe0092008c01100490076111801c8037006c012407b80f60092073c23f004901ae035802481c30c2401240dd85ee009206bc1c90049034e0ec802481a30bf401240cf86060092066c0bd10f9032652280248003000401240c5860a0092061c1db004903062a88024817f000c40840bd80060052000c00111d9003e0078806817701043ae405d9186017205bc4370b8d015e1a785a90a1a084c2e3857f00ae1c2205ac0030f6d02963da80a4816714ec057402384aa008a057c55b015e1562058c6390a9a1c0a057c08f014d02b615083aa81532b3c50a4079852e01e2040c3cd010100f601e87ec80870bec3f6402d805a010a032c591053a0192051c0031019010e07c80928003028c021800303aa13c400087b68087000c40b4017802e010a053c01704f5029600b86208147000c2dd85b90b0e205c41884f11121027e09f80e0813b031c06c80250606000c41186da81330f2c51e409781221682031c4df00c5025626e88b4812711c423740878826021a048c407010d02362068086811717cc04340018b3e17cc000401780062022000c003010e0394000801680ff0a0c13f807e81130d3c1ee857f0095021e001880e80db01b41508592810b100c4588245119101860308382810701844ef408180c20d1203fc0610109019e0338069097101961c383f080a710dc26f834f0a1a173c03240498092014a03ec9b500a501e6594805280430084029407380f2014a038ca7500a501be533805280db1284029406989c6) (q (ReplayFast.packedGroup 2 0x440880091521000632884a5000a028c0008019008d00064038015000e2064286848f09b200043db80e500120014051873300161644579829f042a1fb421585ad11162d1459787030e1e1c2c055803101aa06ec36b86490c961d740bb8095049a02ca005c009000a028c00a80071032143424784d90016) (ReplayFast.packedGroup 0 0xc40b800900e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2080779 : (runProg 6 (evenMask 217) (s2080779,get4 s2080779 0) p2080779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h43 h58 h60 h63 h64 h84 h92 h96 h100 h107 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2080779 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4063,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R u84 Z1020 84) u92 92),(R u107 Z2250 107),Z3320⟩,⟨⟨(R u71 Z331 71),(R Z4165 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z1215 84),Z2464,Z3613⟩,⟨Z540,Z1536,(R u101 Z2742 101),Z3868⟩,⟨Z772,(R u101 Z1898 101),(R u57 Z2927 57),Z3967⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4085,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1074 u69 69),(R u101 Z2304 101),Z3384⟩,⟨(R u65 Z415 65),(R u121 Z1276 121),(R u121 Z2529 121),Z3665⟩,⟨(R Z597 u92 92),(R u63 Z1571 63),Z2781,Z3896⟩,⟨(R u1 Z828 1),(R u37 (R u7 Z1973 7) 37),(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z4005 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4110 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1124,Z2346,Z3452⟩,⟨Z461,(R u28 Z1343 28),Z2615,Z3760⟩,⟨Z653,(R u101 (R u65 Z1692 65) 101),(R u63 Z2817 63),Z3926⟩,⟨(R Z885 u20 20),Z2051,(R u121 Z3150 121),Z4024⟩⟩,⟨⟨⟨Z247,(R Z4137 u60 60),Z247,Z247⟩,(R u71 Z1169 71),Z2379,Z3563⟩,⟨Z487,Z1447,Z2674,Z3820⟩,⟨(R u7 Z720 7),(R Z1791 u43 43),Z2887,Z3947⟩,⟨Z917,Z2158,(R Z3210 u122 122),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4068 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1025,(R u107 Z2256 107),Z3324⟩,⟨(R u7 Z338 7),(R Z1232 u96 96),Z2483,Z3617⟩,⟨(R u28 Z563 28),Z1546,Z2757,Z3876⟩,⟨Z778,Z1905,(R u121 Z2940 121),Z3973⟩⟩,⟨⟨⟨Z61,Z4094,Z61,Z61⟩,Z1083,Z2325,Z3390⟩,⟨Z436,Z1288,(R Z2562 u58 58),Z3690⟩,⟨Z605,(R (R Z1601 u96 96) u127 127),Z2791,Z3903⟩,⟨(R u65 Z847 65),(R u101 (R u71 Z1999 71) 101),(R u63 (R u57 Z3106 57) 63),Z4011⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4119,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1129,Z2358,Z3458⟩,⟨Z473,Z1384,Z2630,Z3764⟩,⟨(R Z676 u30 30),Z1712,Z2833,Z3932⟩,⟨Z895,(R u57 Z2074 57),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4029⟩⟩,⟨⟨⟨Z284,Z4149,Z284,Z284⟩,Z1177,(R u63 Z2392 63),Z3570⟩,⟨Z492,Z1477,(R u84 Z2680 84),Z3828⟩,⟨(R u71 Z740 71),Z1831,Z2907,Z3951⟩,⟨(R u84 Z944 84),(R u107 Z2198 107),(R (R u63 Z3233 63) u64 64),(R Z4047 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4073 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1046 u5 5),Z2265,Z3331⟩,⟨Z360,(R u57 Z1248 57),(R u57 Z2493 57),Z3645⟩,⟨Z576,Z1554,Z2766,Z3880⟩,⟨Z797,(R u37 Z1909 37),(R u121 Z2944 121),(R Z3977 u60 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4098 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1098 u30 30),Z2335,Z3425⟩,⟨Z450,Z1320,(R Z2566 u58 58),Z3710⟩,⟨(R Z621 u5 5),(R u28 Z1611 28),Z2797,Z3908⟩,⟨Z859,Z2023,(R u63 (R u57 Z3117 57) 63),Z4015⟩⟩,⟨⟨⟨Z156,(R Z4126 u60 60),Z156,Z156⟩,(R u7 Z1145 7),Z2367,Z3501⟩,⟨Z479,(R (R Z1391 u92 92) u123 123),(R Z2644 u123 123),Z3780⟩,⟨Z687,Z1728,(R Z2858 u127 127),Z3936⟩,⟨(R u84 Z903 84),(R u121 (R u107 Z2106 107) 121),Z3186,Z4034⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4154,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1191,Z2435,Z3582⟩,⟨(R Z519 u43 43),Z1497,(R u84 Z2688 84),Z3832⟩,⟨(R u71 Z749 71),Z1844,(R u57 Z2919 57),Z3956⟩,⟨(R u84 Z950 84),(R (R u107 Z2220 107) u123 123),Z3301,(R Z4053 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4077 u96 96),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1060,(R u37 Z2281 37),Z3338⟩,⟨Z387,(R u121 Z1268 121),(R u121 Z2516 121),Z3654⟩,⟨Z587,(R u63 Z1563 63),Z2771,Z3884⟩,⟨(R Z809 u96 96),(R u101 Z1938 101),(R u57 Z3014 57),Z4001⟩⟩,⟨⟨⟨Z87,(R Z4105 u100 100),Z87,Z87⟩,Z1109,Z2342,Z3439⟩,⟨Z456,(R (R Z1338 u92 92) u122 122),(R Z2591 u122 122),Z3733⟩,⟨Z635,(R u37 (R u1 Z1666 1) 37),(R u63 Z2808 63),Z3918⟩,⟨Z873,Z2029,(R u121 Z3136 121),Z4020⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4133,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u71 Z1161 71),Z2372,Z3531⟩,⟨Z483,(R u28 Z1400 28),Z2648,Z3786⟩,⟨Z702,(R Z1760 u100 100),(R Z2880 u64 64),Z3943⟩,⟨Z907,(R Z2140 u58 58),(R Z3205 u122 122),(R Z4038 u100 100)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4159 u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1202,(R Z2456 u64 64),Z3593⟩,⟨(R u107 Z526 107),Z1532,Z2722,Z3840⟩,⟨Z761,(R u101 Z1891 101),(R u57 Z2923 57),Z3962⟩,⟨(R u84 Z1000 84),Z2234,(R (R Z3312 u96 96) u127 127),Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4065 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R u84 Z1021 84) u92 92),(R u107 Z2252 107),Z3321⟩,⟨(R u71 Z332 71),(R u84 Z1220 84),Z2471,Z3614⟩,⟨Z546,Z1543,Z2748,Z3873⟩,⟨Z773,(R u101 Z1899 101),(R u57 Z2928 57),(R Z3968 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4086,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1076,(R u101 Z2311 101),Z3385⟩,⟨(R u65 Z418 65),(R u121 Z1277 121),(R u121 Z2532 121),Z3666⟩,⟨(R Z598 u92 92),(R u63 Z1572 63),Z2784,Z3898⟩,⟨Z833,(R u37 (R u7 Z1974 7) 37),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4007⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4111 u60 60) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1125,Z2347,Z3454⟩,⟨Z467,(R u28 Z1346 28),Z2616,Z3761⟩,⟨Z667,(R u101 (R u65 Z1698 65) 101),(R u63 Z2821 63),Z3928⟩,⟨(R u84 Z891 84),Z2057,(R Z3155 u127 127),Z4025⟩⟩,⟨⟨⟨Z261,Z4138,Z261,Z261⟩,(R u71 Z1172 71),Z2380,Z3566⟩,⟨Z488,(R Z1469 u30 30),Z2675,Z3823⟩,⟨(R u7 Z725 7),(R Z1814 u100 100),Z2894,(R Z3948 u100 100)⟩,⟨Z932,(R Z2164 u122 122),(R u63 Z3225 63),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4069 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1028,(R u107 Z2259 107),Z3325⟩,⟨(R u7 Z339 7),Z1235,Z2486,Z3618⟩,⟨Z568,(R Z1548 u96 96),Z2758,Z3877⟩,⟨Z785,(R u37 Z1906 37),(R u121 Z2941 121),Z3974⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4095,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1088,Z2329,Z3393⟩,⟨Z440,(R u28 Z1302 28),(R Z2563 u58 58),Z3696⟩,⟨Z606,(R (R Z1602 u96 96) u127 127),Z2792,Z3904⟩,⟨(R u65 Z849 65),(R u101 (R u71 Z2000 71) 101),(R u57 Z3111 57),Z4012⟩⟩,⟨⟨⟨Z141,Z4121,Z141,Z141⟩,(R u7 Z1132 7),Z2361,Z3477⟩,⟨Z476,(R Z1388 u92 92),Z2632,Z3775⟩,⟨(R Z678 u30 30),Z1723,Z2839,(R Z3933 u60 60)⟩,⟨Z899,(R u121 (R u107 Z2093 107) 121),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4030⟩⟩,⟨⟨⟨Z287,(R Z4150 u60 60),Z287,Z287⟩,Z1182,(R u107 Z2409 107),Z3572⟩,⟨Z493,Z1494,(R u84 Z2682 84),Z3829⟩,⟨(R u71 Z745 71),Z1836,Z2909,Z3953⟩,⟨(R u84 Z945 84),(R u107 Z2205 107),(R (R u63 Z3234 63) u64 64),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4074 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1051,Z2268,Z3333⟩,⟨(R u71 Z365 71),(R u57 Z1253 57),(R u57 Z2497 57),Z3651⟩,⟨Z577,(R u63 Z1557 63),Z2768,Z3881⟩,⟨Z802,(R u37 Z1912 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3978⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4099,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1100 u30 30),Z2336,Z3427⟩,⟨Z452,Z1331,(R Z2567 u58 58),Z3712⟩,⟨(R Z625 u5 5),(R u28 Z1612 28),Z2799,(R Z3909 u96 96)⟩,⟨Z864,Z2025,(R u63 (R u57 Z3118 57) 63),Z4017⟩⟩,⟨⟨⟨Z159,(R Z4127 u60 60),Z159,Z159⟩,(R u7 Z1146 7),Z2368,Z3525⟩,⟨Z480,(R (R Z1392 u92 92) u123 123),(R Z2645 u123 123),Z3782⟩,⟨Z694,Z1730,Z2859,Z3939⟩,⟨(R u84 Z904 84),Z2117,Z3198,(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4155 u60 60),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1196,Z2439,Z3583⟩,⟨Z520,Z1498,(R u84 Z2691 84),Z3833⟩,⟨(R u71 Z751 71),(R u37 (R Z1888 u5 5) 37),(R u57 Z2920 57),(R Z3957 u60 60)⟩,⟨(R u84 Z952 84),(R (R u107 Z2221 107) u123 123),Z3302,Z4055⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4080 u100 100),Z35,Z35⟩,Z1067,(R u37 Z2285 37),Z3339⟩,⟨(R u1 Z392 1),(R u121 Z1270 121),(R u121 Z2519 121),Z3656⟩,⟨(R Z593 u92 92),(R u63 Z1566 63),Z2772,Z3885⟩,⟨Z811,(R u101 Z1939 101),Z3095,(R Z4002 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4107 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1112,Z2343,Z3443⟩,⟨Z458,(R Z1339 u122 122),(R Z2593 u122 122),Z3756⟩,⟨Z644,(R u37 (R u1 Z1672 1) 37),(R u63 Z2811 63),Z3920⟩,⟨Z882,Z2030,(R u121 Z3137 121),Z4021⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4134,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u71 Z1163 71),Z2374,Z3534⟩,⟨Z484,(R u28 Z1406 28),Z2650,Z3789⟩,⟨Z703,(R Z1761 u100 100),(R Z2881 u64 64),Z3944⟩,⟨Z908,(R Z2141 u58 58),(R Z3206 u122 122),Z4039⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4160,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1203 u20 20),(R Z2458 u64 64),Z3594⟩,⟨(R u107 Z529 107),Z1533,(R u101 Z2729 101),Z3854⟩,⟨Z768,(R u101 Z1892 101),(R u57 Z2924 57),Z3963⟩,⟨(R u84 Z1006 84),Z2236,(R (R Z3313 u96 96) u127 127),Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4066 u96 96),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R u84 Z1022 84) u92 92),(R u107 Z2253 107),Z3322⟩,⟨(R u71 (R Z333 u69 69) 71),(R u84 Z1221 84),Z2476,Z3615⟩,⟨(R u28 Z558 28),Z1544,Z2753,Z3874⟩,⟨Z774,(R u101 Z1901 101),(R (R u57 Z2929 57) u58 58),Z3970⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4090,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1079,(R u101 Z2313 101),Z3386⟩,⟨(R u65 Z422 65),(R u121 Z1279 121),Z2541,Z3670⟩,⟨Z599,Z1590,Z2788,Z3901⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z1988 71) 101),(R (R Z3104 u92 92) u122 122),Z4008⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4112 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1127,Z2348,Z3455⟩,⟨Z469,(R u28 Z1347 28),Z2618,Z3762⟩,⟨(R Z673 u30 30),(R u101 (R u65 Z1703 65) 101),(R u63 Z2824 63),Z3930⟩,⟨(R u84 Z892 84),Z2064,Z3158,Z4027⟩⟩,⟨⟨⟨Z264,Z4147,Z264,Z264⟩,(R u71 Z1174 71),Z2382,Z3568⟩,⟨Z489,(R Z1470 u30 30),(R u84 Z2677 84),Z3826⟩,⟨(R u71 Z736 71),Z1822,Z2900,Z3949⟩,⟨Z935,(R Z2166 u122 122),(R u63 Z3231 63),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4070 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1030,Z2261,Z3327⟩,⟨(R u7 Z340 7),(R u57 Z1239 57),Z2488,Z3619⟩,⟨Z573,(R Z1550 u96 96),Z2764,Z3878⟩,⟨Z791,(R u37 Z1907 37),(R u121 Z2942 121),Z3975⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4096,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1092,Z2330,Z3417⟩,⟨Z444,(R (R Z1313 u30 30) u58 58),Z2564,Z3707⟩,⟨Z609,(R (R Z1603 u96 96) u127 127),Z2793,Z3905⟩,⟨(R u65 Z853 65),Z2011,(R u57 Z3112 57),Z4013⟩⟩,⟨⟨⟨Z152,Z4123,Z152,Z152⟩,(R u7 Z1135 7),Z2365,Z3483⟩,⟨Z477,(R (R Z1389 u92 92) u123 123),(R Z2641 u123 123),Z3776⟩,⟨Z679,Z1724,(R Z2856 u127 127),(R Z3934 u60 60)⟩,⟨(R u84 Z901 84),(R u121 Z2100 121),(R (R Z3183 u30 30) u58 58),(R Z4031 u60 60)⟩⟩,⟨⟨⟨Z290,Z4151,Z290,Z290⟩,Z1184,(R u107 Z2415 107),Z3574⟩,⟨Z514,Z1495,Z2684,Z3830⟩,⟨(R u71 Z746 71),Z1839,Z2910,Z3954⟩,⟨(R u84 Z947 84),(R (R u107 Z2217 107) u123 123),(R (R u63 Z3235 63) u64 64),(R Z4050 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4075 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1054,(R Z2275 u100 100),Z3335⟩,⟨(R u71 Z366 71),(R u57 Z1254 57),(R u57 Z2499 57),Z3652⟩,⟨Z579,(R u63 Z1560 63),Z2769,Z3882⟩,⟨(R Z805 u96 96),(R u101 Z1936 101),(R u63 (R u57 Z3010 57) 63),Z3999⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4100,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1102 u30 30),Z2340,Z3433⟩,⟨Z453,(R (R Z1336 u92 92) u122 122),(R Z2588 u122 122),Z3713⟩,⟨Z628,(R u28 Z1623 28),Z2802,(R Z3910 u96 96)⟩,⟨Z869,Z2026,(R u57 Z3123 57),Z4018⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4128,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u7 Z1149 7),Z2369,Z3528⟩,⟨Z481,(R u28 Z1395 28),(R Z2646 u123 123),Z3783⟩,⟨Z699,Z1758,Z2866,Z3941⟩,⟨(R u84 Z905 84),Z2126,Z3199,Z4036⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4156,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1197,Z2442,Z3589⟩,⟨Z522,Z1499,(R Z2694 u100 100),Z3835⟩,⟨Z758,(R u101 Z1889 101),(R u57 Z2921 57),Z3958⟩,⟨Z958,(R (R u107 Z2222 107) u123 123),Z3304,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4082,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1072 u69 69),(R u37 Z2294 37),Z3351⟩,⟨(R u1 Z404 1),(R u121 Z1271 121),(R u121 Z2523 121),Z3658⟩,⟨(R Z595 u92 92),(R u63 Z1568 63),Z2773,Z3886⟩,⟨(R u1 Z814 1),(R u37 (R u7 Z1962 7) 37),(R (R Z3099 u122 122) u123 123),Z4003⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4108 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1121,Z2344,Z3446⟩,⟨Z459,(R (R Z1340 u92 92) u122 122),Z2594,Z3758⟩,⟨(R Z647 u69 69),(R u37 (R u1 Z1677 1) 37),Z2813,Z3921⟩,⟨Z883,Z2031,(R u121 Z3138 121),(R Z4022 u100 100)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4135,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u71 Z1165 71),Z2375,Z3545⟩,⟨Z485,(R (R u28 (R Z1416 u20 20) 28) u60 60),Z2653,Z3791⟩,⟨Z704,Z1765,(R Z2884 u64 64),(R Z3945 u96 96)⟩,⟨Z909,(R Z2142 u58 58),(R Z3207 u122 122),Z4040⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4162 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1205 u20 20),(R Z2460 u64 64),Z3595⟩,⟨(R u107 Z535 107),Z1534,(R u101 Z2738 101),Z3861⟩,⟨Z770,(R u101 Z1895 101),(R u57 Z2925 57),Z3964⟩,⟨(R (R u84 Z1017 84) u92 92),Z2238,(R (R Z3314 u96 96) u127 127),Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4067 u96 96) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1023,(R u107 Z2255 107),Z3323⟩,⟨Z334,(R u84 Z1227 84),Z2477,Z3616⟩,⟨(R u28 Z560 28),Z1545,Z2754,Z3875⟩,⟨Z777,(R u101 (R Z1904 u69 69) 101),(R u121 Z2939 121),Z3971⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4092,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1080,(R u101 Z2317 101),Z3388⟩,⟨(R u65 Z428 65),(R u121 Z1280 121),Z2560,Z3689⟩,⟨Z602,Z1591,Z2790,Z3902⟩,⟨(R u65 Z843 65),(R u101 (R u71 Z1997 71) 101),Z3105,Z4010⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4115,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1128,Z2356,Z3456⟩,⟨Z472,Z1367,Z2620,Z3763⟩,⟨(R Z675 u30 30),(R u101 (R u65 Z1704 65) 101),Z2829,Z3931⟩,⟨(R u84 Z894 84),(R u57 Z2070 57),(R (R Z3179 u58 58) u64 64),Z4028⟩⟩,⟨⟨⟨Z267,Z4148,Z267,Z267⟩,(R u71 Z1175 71),(R u63 Z2385 63),Z3569⟩,⟨Z491,Z1475,Z2678,Z3827⟩,⟨(R u71 Z739 71),Z1824,Z2906,Z3950⟩,⟨(R Z938 u20 20),(R Z2167 u122 122),(R (R u63 Z3232 63) u64 64),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4072 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1032,Z2262,Z3328⟩,⟨(R u7 Z344 7),(R u57 Z1242 57),(R u57 Z2490 57),Z3620⟩,⟨Z574,Z1553,Z2765,Z3879⟩,⟨Z795,(R u37 Z1908 37),(R u121 Z2943 121),Z3976⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4097 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1095,Z2332,Z3424⟩,⟨Z447,Z1319,(R Z2565 u58 58),Z3708⟩,⟨(R Z620 u5 5),(R (R Z1604 u96 96) u127 127),Z2796,Z3906⟩,⟨(R u65 Z856 65),Z2022,(R u63 (R u57 Z3116 57) 63),(R Z4014 u60 60)⟩⟩,⟨⟨⟨Z154,Z4125,Z154,Z154⟩,(R u7 Z1139 7),Z2366,Z3495⟩,⟨Z478,(R (R Z1390 u92 92) u123 123),(R Z2642 u123 123),Z3778⟩,⟨Z685,Z1726,(R Z2857 u127 127),Z3935⟩,⟨(R u84 Z902 84),(R u121 (R u107 Z2102 107) 121),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4032⟩⟩,⟨⟨⟨Z293,Z4153,Z293,Z293⟩,Z1186,(R Z2432 u127 127),Z3578⟩,⟨(R Z515 u43 43),Z1496,(R u84 Z2686 84),Z3831⟩,⟨(R u71 Z748 71),Z1840,Z2911,Z3955⟩,⟨(R u84 Z948 84),(R (R u107 Z2219 107) u123 123),(R (R u63 Z3236 63) u64 64),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4076 u60 60) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1058,Z2276,Z3337⟩,⟨(R u71 Z368 71),(R u121 Z1265 121),(R u57 Z2503 57),Z3653⟩,⟨Z585,(R u63 Z1562 63),Z2770,Z3883⟩,⟨(R Z808 u96 96),(R u101 Z1937 101),(R u63 (R u57 Z3012 57) 63),Z4000⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4104 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1104,Z2341,Z3434⟩,⟨Z455,(R (R Z1337 u92 92) u122 122),(R Z2589 u122 122),Z3715⟩,⟨Z631,(R (R Z1630 u30 30) u64 64),Z2806,(R Z3916 u100 100)⟩,⟨Z871,Z2028,(R u57 Z3124 57),(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4129,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u71 Z1158 71),Z2371,Z3530⟩,⟨Z482,(R u28 Z1397 28),Z2647,Z3784⟩,⟨Z701,(R Z1759 u100 100),Z2869,Z3942⟩,⟨(R u84 Z906 84),(R Z2138 u58 58),Z3200,Z4037⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4158,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1198,Z2444,Z3591⟩,⟨(R u107 Z523 107),Z1531,(R u37 Z2716 37),Z3837⟩,⟨Z759,(R u101 Z1890 101),(R u57 Z2922 57),Z3961⟩,⟨Z969,Z2223,Z3307,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4084,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1073 u69 69),Z2299,Z3382⟩,⟨(R u1 Z405 1),(R u121 Z1274 121),(R u121 Z2525 121),Z3663⟩,⟨(R Z596 u92 92),(R u63 Z1569 63),Z2780,Z3895⟩,⟨(R u1 Z817 1),(R u37 (R u7 Z1971 7) 37),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4004⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4109 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1123,Z2345,Z3451⟩,⟨Z460,Z1341,Z2600,Z3759⟩,⟨Z652,(R u37 (R u1 Z1678 1) 37),(R u63 Z2815 63),Z3922⟩,⟨Z884,Z2034,(R u121 Z3149 121),Z4023⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4136,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u71 Z1167 71),Z2376,Z3550⟩,⟨Z486,(R (R u28 (R Z1418 u20 20) 28) u60 60),Z2659,Z3806⟩,⟨Z705,(R Z1787 u43 43),(R Z2885 u64 64),Z3946⟩,⟨Z915,(R Z2143 u58 58),(R Z3209 u122 122),Z4041⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4163,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1209 84),(R Z2461 u64 64),Z3596⟩,⟨(R u107 Z538 107),Z1535,(R u101 Z2740 101),Z3866⟩,⟨Z771,(R u101 Z1896 101),(R u57 Z2926 57),(R Z3965 u96 96)⟩,⟨(R (R u84 Z1018 84) u92 92),Z2241,Z3319,(R Z4062 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2080779 ok2080779)
