import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2459269 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126456320278586) (lf 57349) (lf 57349)) (lf 7449600047) (lf 1794259) (lf 8523800679)) (node (node (lf 2214731785) (lf 139653412798566) (lf 2214731785) (lf 2214731785)) (lf 12953526441) (lf 139103322218709) (lf 3252619)) (node (lf 53328528744465) (lf 12953575601) (lf 486445941139210276) (lf 3162451)) (node (lf 56628003282983) (lf 876621) (lf 59930162339885) (lf 12483526714))) (node (node (node (lf 4630683653) (lf 647235) (lf 4630683653) (lf 4630683653)) (lf 26941055115281) (lf 990910679573217428) (lf 17114816731)) (node (lf 1812111379) (lf 12953542813) (lf 69825498701855) (lf 3293455)) (node (lf 2886000675) (lf 55530505183301) (lf 131407277777063) (lf 3244397)) (node (lf 57727649128485) (lf 1053962173398220994) (lf 130307497500845) (lf 105564391079976))) (node (node (node (lf 40134925950981) (lf 13893173320) (lf 40134925950981) (lf 40134925950981)) (lf 12953460905) (lf 8255152219) (lf 69827243663423)) (node (lf 117108525670533) (lf 16980025501) (lf 123710025212113) (lf 3211559)) (node (lf 55528894275619) (lf 117111747289221) (lf 7047028777) (lf 12885426183)) (node (lf 58827831877675) (lf 15906611405) (lf 16040960233) (lf 13087637548))) (node (node (node (lf 95118293049477) (lf 16913129596) (lf 95118293049477) (lf 95118293049477)) (lf 1482805) (lf 68725987057755) (lf 1148555359906676926)) (node (lf 14631010459) (lf 140200686117051) (lf 6913024035) (lf 3227973)) (node (lf 99517413531813) (lf 468414498119122952) (lf 7449960491) (lf 12482723864)) (node (lf 59926672416805) (lf 123709085556937) (lf 1007715) (lf 13893009460)))) (node (node (node (node (lf 548899) (lf 13087801408) (lf 548899) (lf 548899)) (lf 16040468655) (lf 51132995510293) (lf 8389615707)) (node (lf 5436088337) (lf 279255615845777434) (lf 139103322218653) (lf 3350935)) (node (lf 10625756967207516225552) (lf 17248559281) (lf 1062977070778040484) (lf 3342675)) (node (lf 11342766243) (lf 876611) (lf 16980484331) (lf 13423050824))) (node (node (node (lf 11074084997) (lf 14228676692) (lf 11074084997) (lf 11074084997)) (lf 11215908654132681342992) (lf 14967054535) (lf 2072701)) (node (lf 1220629) (lf 16980074677) (lf 140202833862875) (lf 3326229)) (node (lf 3615787041520735256611) (lf 55531042086981) (lf 1071984270166769830) (lf 3244399)) (node (lf 468396903785332744) (lf 7315529805) (lf 69826438324271) (lf 11274936360))) (node (node (node (lf 40134926082057) (lf 126457259802696) (lf 40134926082057) (lf 40134926082057)) (lf 1466419) (lf 6376087579) (lf 572024230804963390)) (node (lf 116558702747780) (lf 1135009372759752860) (lf 141302345441489) (lf 3162411)) (node (lf 29139809902597) (lf 1630279) (lf 15638257865) (lf 647175)) (node (lf 102815948431523) (lf 647239) (lf 16040927441) (lf 116559775957036))) (node (node (node (lf 647185) (lf 125358553464916) (lf 647185) (lf 647185)) (lf 29140413874196) (lf 68725987057741) (lf 17249067233)) (node (lf 14832378013) (lf 12819325103) (lf 15772475619) (lf 3342663)) (node (lf 125906229469349) (lf 119310502125765) (lf 15906726059) (lf 13422362648)) (node (lf 486415151055273996) (lf 14027432081) (lf 811059) (lf 126455917625396)))) (node (node (node (node (lf 1597603) (lf 116561118134336) (lf 1597603) (lf 1597603)) (lf 16040452263) (lf 50583239688212) (lf 8523833403)) (node (lf 14026940557) (lf 549471593488007194) (lf 139103053652125) (lf 3326217)) (node (lf 123708011454609) (lf 581699) (lf 1062977070777794724) (lf 3277149)) (node (lf 15503532199) (lf 1679555) (lf 16980484325) (lf 15033663584))) (node (node (node (lf 13221666949) (lf 15302418532) (lf 13221666949) (lf 13221666949)) (lf 11879702697) (lf 122060287918278) (lf 8389607516)) (node (lf 29138736029701) (lf 12953493677) (lf 1843297) (lf 3326235)) (node (lf 15235063971) (lf 97926681115943859833552900) (lf 57731273498697) (lf 3187075)) (node (lf 128105521160329) (lf 7315628109) (lf 16040943847) (lf 125355600674856))) (node (node (node (lf 92918464454789) (lf 14228774996) (lf 92918464454789) (lf 92918464454789)) (lf 3959840803) (lf 14967070931) (lf 141304358887615)) (node (lf 2147688456) (lf 35738356244511) (lf 9445746397716005126304) (lf 3244337)) (node (lf 55528357404677) (lf 1035941177416278210) (lf 15638241449) (lf 15301640199)) (node (lf 1053937981860438178) (lf 1695943) (lf 1071986469257216176) (lf 138550008840236))) (node (node (node (lf 647215) (lf 125359358771296) (lf 647215) (lf 647215)) (lf 12416622741) (lf 12839492372788973043788) (lf 17249050817)) (node (lf 6375612447) (lf 1144019871287689390) (lf 1876069) (lf 3260747)) (node (lf 125906229436549) (lf 128107668906181) (lf 16846250155) (lf 15033171992)) (node (lf 3288719403) (lf 15101206673) (lf 2056403) (lf 12482797626)))) (node (node (node (node (lf 1409359877) (lf 138551351017536) (lf 1409359877) (lf 1409359877)) (lf 26941189365801) (lf 121510599237829) (lf 16980599019)) (node (lf 11879587985) (lf 12550824107) (lf 9298167940976408625308) (lf 3162383)) (node (lf 2617548835) (lf 1630403) (lf 4353927054535982596134) (lf 3277151)) (node (lf 1384489) (lf 1925327) (lf 16980484269) (lf 17046929534))) (node (node (node (lf 319495) (lf 16913031292) (lf 319495) (lf 319495)) (lf 11879686313) (lf 123709622493385) (lf 17249050861)) (node (lf 10182981044251920580612) (lf 16980123821) (lf 53332622934096) (lf 3326241)) (node (lf 24741763391523) (lf 125908377215173) (lf 57731273269289) (lf 11274616839)) (node (lf 8560118005452542083208) (lf 15906513101) (lf 17114718383) (lf 98967589650476))) (node (node (node (lf 109960827576452) (lf 15302516836) (lf 109960827576452) (lf 109960827576452)) (lf 12148170915) (lf 16846119067) (lf 1153061709118554302)) (node (lf 1270064574955216914) (lf 69823216705583) (lf 6913040483) (lf 3277119)) (node (lf 99517145063587) (lf 57729259986953) (lf 1925227) (lf 1277976)) (node (lf 26941055131685) (lf 53331750395977) (lf 1007735) (lf 12080144436))) (node (node (node (lf 13825851536) (lf 126459138850916) (lf 13825851536) (lf 13825851536)) (lf 1564839) (lf 139103053766869) (lf 3162371)) (node (lf 35736342749209) (lf 4362584096) (lf 486445941139456068) (lf 3211601)) (node (lf 8412526040113556504708) (lf 8560262142083443753096) (lf 59930565189677) (lf 17046683672)) (node (lf 4228243499) (lf 6107586579) (lf 1728691) (lf 13893058618))))) (node (node (node (node (node (lf 155653) (lf 138550948364346) (lf 155653) (lf 155653)) (lf 11879702699) (lf 1744981) (lf 2056315)) (node (node (lf 3288473609) (lf 139654889193596) (lf 3288473609) (lf 3288473609)) (lf 106115288703145) (lf 123709890928797) (lf 3285391)) (node (lf 53330676293657) (lf 17248559295) (lf 128108474425541) (lf 3195219)) (node (lf 10846892702916925472774) (lf 745551) (lf 68726792233005) (lf 12886179904))) (node (node (node (lf 4630814725) (lf 1695811) (lf 4630814725) (lf 4630814725)) (lf 35737416605713) (lf 972894631594852500) (lf 17114816699)) (node (lf 3422724115) (lf 16980123835) (lf 12913153249393756454942) (lf 3326223)) (node (lf 3422871587) (lf 55531042054213) (lf 1071984270166999238) (lf 3309933)) (node (lf 57727649128457) (lf 1679437) (lf 9298226494919463764140) (lf 11274838056))) (node (node (node (lf 22541666230281) (lf 116561655005256) (lf 22541666230281) (lf 22541666230281)) (lf 11879653521) (lf 6241869851) (lf 69826438225983)) (node (lf 117110136348821) (lf 16979959965) (lf 141302345490653) (lf 3227943)) (node (lf 29140078370853) (lf 125908377182341) (lf 15638257893) (lf 548871)) (node (lf 10994736874783114616866) (lf 8707854109071898083468) (lf 17248936173) (lf 109962706092076))) (node (node (node (lf 112711552835717) (lf 17046683727) (lf 112711552835717) (lf 112711552835717)) (lf 29140480991253) (lf 68725718605909) (lf 17249067261)) (node (lf 14631256219) (lf 12953575599) (lf 15504023779) (lf 3342661)) (node (lf 95119098552453) (lf 468418346611163144) (lf 16040960235) (lf 12885426200)) (node (lf 216197523944275980) (lf 14027432137) (lf 1007699) (lf 116560312827956)))) (node (node (node (node (lf 9518817198302440767492) (lf 109964048269376) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11745452199) (lf 50583239802948) (lf 8389615675)) (node (lf 5436219409) (lf 549473243359494186) (lf 139103053717709) (lf 3178761)) (node (lf 106113677893777) (lf 9445602264933327044768) (lf 8707908163813707907236) (lf 3178845)) (node (lf 127004935774371) (lf 876635) (lf 15906726061) (lf 1278031))) (node (node (node (lf 13221568645) (lf 15033172035) (lf 13221568645) (lf 13221568645)) (lf 97318524526761) (lf 1827033) (lf 68727732019293)) (node (lf 29138736029715) (lf 12550774941) (lf 17114603743) (lf 3195163)) (node (lf 11208532131) (lf 55531042021381) (lf 1071983720075411622) (lf 3285391)) (node (lf 468400752277372936) (lf 6241755205) (lf 69826438291503) (lf 13892911144))) (node (node (node (lf 79790579942186610048679940) (lf 138551887888456) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3959857203) (lf 14967087323) (lf 572024230268092478)) (node (lf 18143619751945) (lf 1135012671294636188) (lf 9445746397716005191888) (lf 3195179)) (node (lf 55528894308389) (lf 12027628456416746422278) (lf 15638257833) (lf 1695751)) (node (lf 129204227498147) (lf 778319) (lf 17248919785) (lf 123156845821996))) (node (node (node (lf 253959) (lf 126458065109076) (lf 253959) (lf 253959)) (lf 29140413874196) (lf 68725718556749) (lf 17249067201)) (node (lf 8117288054694580748428) (lf 17114325179) (lf 15504007331) (lf 3162443)) (node (lf 125905424130181) (lf 114912455614601) (lf 16040943843) (lf 647192)) (node (lf 11879686309) (lf 15101206729) (lf 679987) (lf 138550545711156)))) (node (node (node (node (lf 13020446852) (lf 123158187999296) (lf 13020446852) (lf 13020446852)) (lf 16040583343) (lf 119311307530437) (lf 8255266875)) (node (lf 10805715081) (lf 4501284809600976371738) (lf 9298167940976811344076) (lf 3178765)) (node (lf 105563922071696) (lf 680003) (lf 1892455) (lf 3342685)) (node (lf 15503515811) (lf 1794253) (lf 15906676941) (lf 15302099044))) (node (node (node (lf 13221798021) (lf 15435874371) (lf 13221798021) (lf 13221798021)) (lf 12953460911) (lf 15101272277) (lf 68727664902236)) (node (lf 46730922074117) (lf 12953493661) (lf 53332690051153) (lf 3178785)) (node (lf 11476983971) (lf 117111747322053) (lf 57731273498665) (lf 3219847)) (node (lf 6789194545579406164104) (lf 7315496973) (lf 17114718443) (lf 126455112319016))) (node (node (node (lf 110512261111941) (lf 15033172047) (lf 110512261111941) (lf 110512261111941)) (lf 3959840787) (lf 16846151899) (lf 140204578824415)) (node (lf 17593863929864) (lf 69823350956091) (lf 9445746397715736690848) (lf 3309873)) (node (lf 55528894275589) (lf 1646665) (lf 128108474212521) (lf 15435874311)) (node (lf 1053944579064430763) (lf 1827023) (lf 1153052362329948336) (lf 139649520484396))) (node (node (node (lf 9961593105864873607174) (lf 126458870415456) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12148056213) (lf 123709890978005) (lf 141304224555201)) (node (lf 4228112411) (lf 1581121) (lf 59930162520101) (lf 3293515)) (node (lf 6641602578041397330052) (lf 8560262142083443769540) (lf 9224444023324234498218) (lf 15301640216)) (node (lf 3288719399) (lf 8265082710607389065360) (lf 2056371) (lf 13087752250)))) (node (node (node (node (lf 2483101701) (lf 139650862661696) (lf 2483101701) (lf 2483101701)) (lf 35737416622125) (lf 119311307415701) (lf 16980599003)) (node (lf 14027071633) (lf 9224227823600260169882) (lf 1826911) (lf 3211535)) (node (lf 2885984291) (lf 1728707) (lf 4353900032388126785574) (lf 3318163)) (node (lf 22542605918217) (lf 1794243) (lf 15906480301) (lf 94569274638376))) (node (node (node (lf 581639) (lf 17046683715) (lf 581639) (lf 581639)) (lf 12953460909) (lf 1794139) (lf 17249050845)) (node (lf 10182981059645083369476) (lf 16980123805) (lf 53332622934048) (lf 3178789)) (node (lf 29139809902627) (lf 117111478853765) (lf 7047258185) (lf 11543085063)) (node (lf 8560118009301034123400) (lf 14832738501) (lf 140203773485287) (lf 102266124582956))) (node (node (node (lf 1207006482650996740) (lf 15435874383) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1532083) (lf 9224371956933029675162) (lf 1153061709118423230)) (node (lf 1270064576834289691) (lf 69823216705567) (lf 7181475939) (lf 3309887)) (node (lf 125905424130211) (lf 44535120437257) (lf 7449976939) (lf 11274616856)) (node (lf 59926672416811) (lf 53331750363153) (lf 974947) (lf 13087703092))) (node (node (node (lf 1187857) (lf 138553766936676) (lf 1187857) (lf 1187857)) (lf 104465954128038) (lf 121510733455517) (lf 3187075)) (node (lf 53328528793625) (lf 35738289045536) (lf 486445941139456036) (lf 3244369)) (node (lf 8412526040113757855876) (lf 647245) (lf 68726792478765) (lf 11275567144)) (node (lf 7449468971) (lf 12470404363979179180050) (lf 137454121795762) (lf 116560715481146))))) (node (node (node (node (node (lf 286725) (lf 139650460008506) (lf 286725) (lf 286725)) (lf 11879702695) (lf 51132995624981) (lf 8523849851)) (node (lf 5435957257) (lf 105565532881064) (lf 139103322218701) (lf 3293443)) (node (lf 53330676293649) (lf 12953526433) (lf 130307497681093) (lf 3277139)) (node (lf 10847144907794660253702) (lf 876623) (lf 13429720636300764741676) (lf 1278019))) (node (node (node (lf 9463472261) (lf 1597519) (lf 9463472261) (lf 9463472261)) (lf 35737416572945) (lf 990909030104334484) (lf 16846250171)) (node (lf 5570207763) (lf 12550840493) (lf 12913288357382577569822) (lf 3178773)) (node (lf 3422904355) (lf 46734143692805) (lf 1071984270166999206) (lf 3342701)) (node (lf 216195324652584968) (lf 5436448837) (lf 1957999) (lf 13087604776))) (node (node (node (lf 40133852274697) (lf 123158724870216) (lf 40133852274697) (lf 40133852274697)) (lf 12953460881) (lf 6376087635) (lf 572024230805094494)) (node (lf 117110136283269) (lf 864793395117523100) (lf 123710025212065) (lf 3309863)) (node (lf 24741763391493) (lf 7822338331541218279556) (lf 128108608659657) (lf 1597447)) (node (lf 10994736881380318601250) (lf 1695823) (lf 16040960209) (lf 11543371820))) (node (node (node (lf 139271) (lf 17047347326) (lf 139271) (lf 139271)) (lf 3557179428) (lf 53332555767885) (lf 141304359002337)) (node (lf 10805813403) (lf 17114341567) (lf 15772459235) (lf 3211591)) (node (lf 125905692598437) (lf 468418346611146760) (lf 15906726115) (lf 548888)) (node (lf 486415151055323172) (lf 15101206733) (lf 1007667) (lf 123157382692916)))) (node (node (node (node (lf 1335429) (lf 12885549120) (lf 1335429) (lf 1335429)) (lf 12819226795) (lf 50583239802900) (lf 8523833451)) (node (lf 2951695242168969035784) (lf 549473243359494170) (lf 121510330736797) (lf 3211529)) (node (lf 123705863938193) (lf 1597507) (lf 1044961022799544484) (lf 3195229)) (node (lf 11745435815) (lf 12175328519692063703106) (lf 139104127639781) (lf 1695900))) (node (node (node (lf 13221601413) (lf 15033983072) (lf 13221601413) (lf 13221601413)) (lf 11879702701) (lf 1777863) (lf 68727664902236)) (node (lf 46730922074131) (lf 16980074669) (lf 17114587355) (lf 3244315)) (node (lf 11476967587) (lf 97926090784102505085681668) (lf 1908841) (lf 3309935)) (node (lf 468400752277356552) (lf 7315497029) (lf 13503516619794991923246) (lf 116559507521576))) (node (node (node (lf 79791760533807327459983364) (lf 139651399532616) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3557187619) (lf 14832853203) (lf 572022031244836926)) (node (lf 2147688468) (lf 1564735) (lf 8302034753247350751392) (lf 3309867)) (node (lf 29140078338053) (lf 12027736546106338197510) (lf 128108608430249) (lf 14227767303)) (node (lf 129205167038635) (lf 909391) (lf 1153052362330144976) (lf 125355869110316))) (node (node (node (lf 385055) (lf 138552693194836) (lf 385055) (lf 385055)) (lf 3557064724) (lf 12839366271999406669900) (lf 141304358772929)) (node (lf 2214846491) (lf 140200551866543) (lf 15772442787) (lf 3195211)) (node (lf 125906229502117) (lf 128106595147913) (lf 16846282987) (lf 1695768)) (node (lf 15906218149) (lf 123709085524113) (lf 549504032302579762) (lf 139650057355316)))) (node (node (node (node (lf 1089541) (lf 125357211287616) (lf 1089541) (lf 1089541)) (lf 8781505959783715651750) (lf 121510330785989) (lf 8255135803)) (node (lf 11879456905) (lf 12819325107) (lf 9298167940976811344028) (lf 3244301)) (node (lf 123158188531868) (lf 811075) (lf 61029808136231) (lf 3211615)) (node (lf 15503581351) (lf 1925325) (lf 15906676909) (lf 15436316774))) (node (node (node (lf 7231862348606289805445) (lf 15436636262) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 106114751766697) (lf 14564368585) (lf 8389492828)) (node (lf 46732801155093) (lf 16980123829) (lf 53332690051105) (lf 3211553)) (node (lf 8338730055520019054755) (lf 125907840344261) (lf 7047274569) (lf 196615)) (node (lf 8560118009301034123428) (lf 14027432133) (lf 17114718439) (lf 138549740404776))) (node (node (node (lf 110512261177481) (lf 15034081376) (lf 110512261177481) (lf 110512261177481)) (lf 1482931) (lf 14967070875) (lf 140203773386943)) (node (lf 1269787) (lf 69823350956079) (lf 9445746396616225063072) (lf 3326257)) (node (lf 88255274378863047984037892) (lf 44535120453701) (lf 15638012073) (lf 16912449543)) (node (lf 1053944579064422562) (lf 1958095) (lf 1153052362061512880) (lf 102266661453876))) (node (node (node (lf 1433745) (lf 138553498501216) (lf 1433745) (lf 1433745)) (lf 828761849185206420) (lf 139103322218715) (lf 17248821441)) (node (lf 6375858207) (lf 35738356162593) (lf 59930430971941) (lf 3342667)) (node (lf 8412526040113757855906) (lf 8560262138234951729288) (lf 1941613) (lf 15435874328)) (node (lf 4228259887) (lf 6107603027) (lf 1859795) (lf 109963645616186)))) (node (node (node (node (lf 4630585349) (lf 13422362691) (lf 4630585349) (lf 4630585349)) (lf 35737416622121) (lf 121510330671253) (lf 16980598971)) (node (lf 14027202705) (lf 12953542837) (lf 69825498701915) (lf 3244303)) (node (lf 3422855203) (lf 1859779) (lf 4353927054535982366758) (lf 3342687)) (node (lf 26940786663433) (lf 1925315) (lf 139104127590605) (lf 98967321215016))) (node (node (node (lf 1122313) (lf 17047249022) (lf 1122313) (lf 1122313)) (lf 11879686289) (lf 6376104027) (lf 1153060609606910172)) (node (lf 10182981059645284720644) (lf 12148121757) (lf 53332622835744) (lf 3227941)) (node (lf 29140078338083) (lf 125907571875973) (lf 7047258153) (lf 12080021511)) (node (lf 8560118009301034107016) (lf 15906480325) (lf 140203773452463) (lf 105564659515436))) (node (node (node (lf 112709673787525) (lf 15436734566) (lf 112709673787525) (lf 112709673787525)) (lf 1466531) (lf 1810525) (lf 9445881521099197104318)) (node (lf 120409073885339) (lf 11732696719070832476190) (lf 6778806307) (lf 3350935)) (node (lf 125905692565667) (lf 57729259970569) (lf 7315742819) (lf 11543085080)) (node (lf 24741897609229) (lf 12396576851988690042896) (lf 974931) (lf 109963242962996))) (node (node (node (lf 2214731789) (lf 139653278580836) (lf 2214731789) (lf 2214731789)) (lf 12953526453) (lf 139103053766813) (lf 3195139)) (node (lf 53330676293663) (lf 35738289045536) (lf 468429893160960036) (lf 3293521)) (node (lf 1368103) (lf 630851) (lf 68726792429645) (lf 11544002604)) (node (lf 4228243495) (lf 1745107) (lf 1040503) (lf 123157785346106))))) (node (node (node (node (node (lf 286739) (lf 12885450816) (lf 286739) (lf 286739)) (lf 12819243183) (lf 46734814781461) (lf 8389615723)) (node (lf 3288604689) (lf 1531963) (lf 123709890863261) (lf 3326211)) (node (lf 10625756950164884619280) (lf 12953460897) (lf 1062977070778040516) (lf 3293523)) (node (lf 10847144907794593103878) (lf 745539) (lf 15906726117) (lf 1597596))) (node (node (node (lf 10000343173) (lf 14227767363) (lf 10000343173) (lf 10000343173)) (lf 11215841098488869093392) (lf 990910679573102740) (lf 16846119099)) (node (lf 369322658980069395) (lf 12550840477) (lf 15101321435) (lf 3227925)) (node (lf 6644129827) (lf 55530236715013) (lf 1044962122311188646) (lf 3211631)) (node (lf 468400752277372964) (lf 6241787981) (lf 69826438324327) (lf 109962437656616))) (node (node (node (lf 40134926016521) (lf 125357748158536) (lf 40134926016521) (lf 40134926016521)) (lf 7084346957107568115856) (lf 8255168603) (lf 572024230805094462)) (node (lf 98966516703364) (lf 1135012671697289372) (lf 123710025113761) (lf 3326247)) (node (lf 55528357437477) (lf 8412634141899923931268) (lf 128108608659625) (lf 13422362631)) (node (lf 102816082665643) (lf 663631) (lf 16040960177) (lf 13892943916))) (node (node (node (lf 385041) (lf 123159530176596) (lf 385041) (lf 385041)) (lf 3557179412) (lf 68725987057749) (lf 141304359002305)) (node (lf 10805813397) (lf 140200686117039) (lf 15369789603) (lf 3227975)) (node (lf 99517145063557) (lf 114912455614661) (lf 16846266603) (lf 1597464)) (node (lf 486415151055323148) (lf 123709085556881) (lf 811091) (lf 125356405981236)))) (node (node (node (node (lf 1597573) (lf 13893107776) (lf 1597573) (lf 1597573)) (lf 16040452267) (lf 46734747664404) (lf 8523833435)) (node (lf 9731940489) (lf 549473243359428634) (lf 139103053717661) (lf 3227913)) (node (lf 123708011454621) (lf 565315) (lf 1062975421309026468) (lf 3244381)) (node (lf 127005338443943) (lf 1695949) (lf 130307900350637) (lf 14228357204))) (node (node (node (lf 11074183301) (lf 15301640259) (lf 11074183301) (lf 11074183301)) (lf 106114751783081) (lf 1827015) (lf 8389607532)) (node (lf 46732801122323) (lf 16980074653) (lf 1144037465621479630) (lf 3277083)) (node (lf 12013838499) (lf 97926681079912863791333380) (lf 7047274597) (lf 3252619)) (node (lf 128104447402121) (lf 5167947789) (lf 13503584176538449985582) (lf 123156577386536))) (node (node (node (lf 79791760605864921497911300) (lf 14227767375) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3557187603) (lf 16846135515) (lf 141304358985919)) (node (lf 1677885448) (lf 35738356244527) (lf 9445746397716005191840) (lf 3326251)) (node (lf 55528894341157) (lf 15503794375) (lf 15638241481) (lf 15033171975)) (node (lf 129205167022243) (lf 1712335) (lf 1153052362330144944) (lf 126455380754476))) (node (node (node (lf 647199) (lf 139652204838996) (lf 647199) (lf 647199)) (lf 12416622757) (lf 12839492374438441861196) (lf 17249050849)) (node (lf 4228128799) (lf 17114325167) (lf 8634112179769926238370) (lf 3244363)) (node (lf 125905692565637) (lf 119311039013061) (lf 16040943787) (lf 14227767320)) (node (lf 8707655931444491223180) (lf 14027399313) (lf 2056419) (lf 105565599039546)))) (node (node (node (node (lf 872488965) (lf 126456722931776) (lf 872488965) (lf 872488965)) (lf 1450033) (lf 117112149942421) (lf 17114833147)) (node (lf 14026940553) (lf 12819325099) (lf 9298167940976811278492) (lf 3326221)) (node (lf 1335331) (lf 1614019) (lf 4353927054535982596166) (lf 3244383)) (node (lf 1035923583082487970) (lf 1794255) (lf 16980484301) (lf 16912711804))) (node (node (node (lf 73735) (lf 16912449603) (lf 73735) (lf 73735)) (lf 97318390276241) (lf 15101272265) (lf 16980599021)) (node (lf 46732801122309) (lf 12953428125) (lf 53332555735073) (lf 3244321)) (node (lf 1351717) (lf 112713432342661) (lf 7047274537) (lf 1277959)) (node (lf 8560081976655523119240) (lf 14832771277) (lf 16040911023) (lf 139649252048936))) (node (node (node (lf 92368641532036) (lf 15301640271) (lf 92368641532036) (lf 92368641532036)) (lf 12550840499) (lf 14698569883) (lf 1153061709118554334)) (node (lf 50031738707987) (lf 69823350956063) (lf 1859683) (lf 3211583)) (node (lf 95119098552483) (lf 40136939708425) (lf 1049465172316979368) (lf 17046683655)) (node (lf 1417261) (lf 1712209) (lf 1153051262549885104) (lf 105565196386356))) (node (node (node (lf 1695919) (lf 139653010145376) (lf 1695919) (lf 1695919)) (lf 1466535) (lf 123709890977949) (lf 1157564759124213952)) (node (lf 1318945) (lf 4362584112) (lf 59930162274341) (lf 3178833)) (node (lf 8412490009117514285188) (lf 8560262142083443769480) (lf 68726792478821) (lf 16912449560)) (node (lf 7449485359) (lf 5704933395) (lf 1859763) (lf 12482895930)))) (node (node (node (node (lf 2483200005) (lf 13423370312) (lf 2483200005) (lf 2483200005)) (lf 35737416605737) (lf 990910679573217476) (lf 17114816747)) (node (lf 7674638256168252833928) (lf 12953542829) (lf 53332690034719) (lf 3260687)) (node (lf 6644080675) (lf 1613893) (lf 4353927053985891008550) (lf 3178861)) (node (lf 26940786647049) (lf 1925339) (lf 139104127590573) (lf 102265856147496))) (node (node (node (lf 22541666164741) (lf 13422420040) (lf 22541666164741) (lf 22541666164741)) (lf 106114751733905) (lf 6241869907) (lf 2089087)) (node (lf 99516339626117) (lf 16980025517) (lf 53332488618016) (lf 3309861)) (node (lf 55528357404707) (lf 125908377247941) (lf 57731139051561) (lf 12482723847)) (node (lf 32438613270563) (lf 13758931085) (lf 9372022478413690945710) (lf 11543273516))) (node (node (node (lf 112711552868493) (lf 16912449615) (lf 112711552868493) (lf 112711552868493)) (lf 12550824099) (lf 53332555817045) (lf 1153061708313116862)) (node (lf 12483526811) (lf 12953575611) (lf 7181492323) (lf 3178821)) (node (lf 125906229436579) (lf 468418346611163204) (lf 7315742763) (lf 12080021528)) (node (lf 59926403964965) (lf 12396644407632502292496) (lf 974899) (lf 12080242740))) (node (node (node (lf 5435957261) (lf 138553901154406) (lf 5435957261) (lf 5435957261)) (lf 12416622761) (lf 123709890928845) (lf 3227907)) (node (lf 35736342700049) (lf 4362469408) (lf 486444291670442020) (lf 3342673)) (node (lf 56627600613411) (lf 745549) (lf 68726792429613) (lf 12080873524)) (node (lf 7449468967) (lf 14698586323) (lf 974951) (lf 125356808634426))))))
set_option maxRecDepth 524288 in
private def p2459269 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28460a587cc9403166c2e949f593ea2802507c0b50eb128362a485b50ba9282e2628111115a24042dc865e940b00f41bb488d87d622324edc34f0861101e2f3840709f9142e0b284e30a15124e4ed84931409282622e89e0940f0f541e88528940b117431886050ef1280e0c6827a940317542eb83c10ac60e824ffc2cd0b4a191a4fec44d089610c24c0c5fd130127ee1dd83b706e523062d288c093f30b8c03c49c9829e050c3d8494b8cda150c27189c906320f444a383e5129527ce4f985410a6a1eca4fbc52d0cda1d6c3b685410a6e1da43ba83eb128d27d618b831906e527ce3d385371091223629685370b9a16d440b4493911a124c4ed87630eb619b417284ab0cb6188c4f6c9630ec1223624989db03ae18a413089ed0ece1d8c3b682e5050227cc32d8623111a121c16449f3898a0c2c470c23f11c127c6177807893db19b43b1465d829e1dca249c9db13e21d8c314840308ba27a4249865c93cf0f541e785d48cbb19ac3ad824105ca0a0418544938cd627b424a810b0eb61db4120807913ce0b9c2dc859309262234225865c93e311744ed8773029e27aa4f7c6310bc6102a4f6c3910736124a4f5c91d04c927a648e88b293cf01e42dc85cf0ba6153c1db83f28933153c283449589320e4c24a495580a625524f2c3b70bad278e2ef826693c3181431849df89c627224eec5d70b9a091411983d500f1276e22e80b51365276648e826693af138c27285be93ab15bc0e849d3839204d24e8c243139f01540dd49cd8c0a19224e5c7310cf2002a370c72f0dc11a3e397868e939316d429149c78126009c02c49b39366099a4e2c3fd08491bd637a838c93870ff44e0c435084126fe2418439084d26f61ed8362937702d406949b989be138444b49b78bc610324cac323132926d613489b38bd610324d8c14b10f926be0548968935b039c063469b8d3601ca4d4c0a90199240e30b8903132e1fb2481c617113621f430e89a91009226e30b88650c3220f44bc886f1136240c30e88050be217bc2ce833f084a143c0548273114e1fb24d5c4d90a2d26a6125899184ca053c4c849a78be213541da841e934b087c17f49a3886e13524d0c17d04f5080e10181d2933f09fc4cec19104f5266e10f81ac9333150c284497992f2185c4cb46ef8dde0e32444c83d1111265e1608798932b136427c499382fa069a4c8c7d305861e624c7c0b5131b040c066498b89fa179c2074989864610424c3c103130526160b285089307012406949818bfe22024bcc6170fda1874402824b12f2099a4bfc5470a1125f605a840e92f704dc44e4979816a1de24bbc8a7100925d62aa85d692e7062413d4971867e143a4b7c14503591bc63888683871a1a0c378496d841604cc0ea496b8cde21da4b4c049019d22662f784e5113218f24b3c33d0a19259631985e109f5258e12588b292c325340b581b90a1214341de802b0689257e271834f0a8a149a4aec5470369256e27d85e10c5d25662fd829b07fe03824a8c47912a105ee05a826c82eb05d4006817a92af01cc16e869f0e561b624aac16b03711a9600580b90cf21cc43524953867e107a4a8c3ff0849253e27183390a8a14324a6c16b068614324a5c5b5111a12ac32b4949894e132a4a3c5b50dd617524a2c5890b99250e25384010861250607b82f8927f04dc132493d87fe107a118c23100f124ee2c3893989ca141a49bc5b50322149249ac2e50a4617bc32c49338b6a2392498c61711e11bae122823300f119ee33d86eb071924be26c84fa925b1814317492b833604640c1492986c202141af4927816a1936133808f8bd6103a012c1b7004a023c02c464b8c9a176432549258c220a2a491c5df0bca1922490c66f10cd247e2dc82310ba924762f286309237117421249198672141a48bc4e70a112456376838c922705a413a49118c2e196a176c2ed00f1243e2c88814921b1994485c4ab0cb52426247890787fa10820e2c1e303d2157c0e249058bea1082481c6190c360e82480c2e700f123fe11c8165037923f6271850691f717fc1a787b291f3164428448f7877a0eec31e48f58b7201e2479c6170c7923c62da865891df188c14d48ed8c0a15fc31748eb8c1618c2474c3390a19239e26c852f09f923961728658840f081c03c48e3845e06340dd48e1845e01e246fc3ff084123762ca823b11b70fac33a85d691b30d3c29346ab8e661aaa46bc23904821ef2365c7330d9520a6414801291ab214403c48d387d613523f9c7f30025234612085d4919f10042fd48cd80e60e3434d88cb8e661bb2209c5f508261432464c4830841231e2408420918b18742fd48c389c6151c29248c18936191245fc3fd0bf522f61ff85fa91770ff421848b98aea18ba45bc073009e1a64398868a916b025c0db46a38dd21a2603986890d4522ce0a182649163053c13248af821601e2456c11100f122ae2ca816d0a1122a60a58264914f092c13348a582060be2450c1691141228e1f884d09143154412181bd012e175a44fc00b00e619f4399869a8d03002c33fc6810cfd22761258264913711e424583a0913311d424283a0912f002c1c6867f0e5e1bba44ac4810c79224e305862e91230fc412185d4911f05840b68556911b187c31083a09117043403c488982b2059c00948878a9606440dd439d873a004a442c339083d) (ReplayFast.packedGroup 6 0x11ba53ecaed14f92c463608186961f19c4586c2c10f052c2e57684a296130c4c187840e95cf2b9c58580b516112c2e4538b098cc61fb2583c0f905a20be2582c66f10a52c0e56186990dbe0cbc580c03f019d2bfe10e82cf05ed2bf6338866310352bee4b48ae295f31c542514af781b22a4257ac61115c20332573cae705a62a245278af38efe0b0c3dc4af1844a03fc17e4aef81f2033253ec69f14f92bb61fa843d08192bae0218ae982020342573ca4f0ce21f5a572c043019d2b8e34c869b0dbe19f41fb840d081e0eac1974ae181de03c43244adf942e042256ec3cd0796191256dc313062a17b224cc6110942126256cc96910152b563d58ad495af0b4c3244ad5801e004438d4ad387ba12f2568c2d305ed268e1f589a28dfb1bf43624acf87ea117c206449985b6192219ac33509312b36256865695970cd42a285069503003c54041c183d2079402d81c10cf61a4a564c0e301d52a564078a949507003c5414a1182862842563c3e50bad2b162c8863c958700dc0674ac185aa0b5c3424abf89b214cc27d4abd87ba19ec37b4abb82060bfa54bc7e1152d24be3be8795125e1e4a55cc14709f52ade05480ce956b0c8c1b24ab382061e42558c4af08612abe00680c8955b02a44c64aab863e13f2554c32309f92a9e26c851a954b04c42fd4aa385661e5a542c00f15090a4e039869f0d9a1abc0e180d905252a8624e84a111992a7e021810101a52a760df84e102512a6e3e38597151b003c5464a9987ee103254bc011001e1e1a54ac011001e1e92224c44901b12a4e05a826695231844323829303f61584039872d0b592a3e00586cd03852a36008870c95170d3c29185f508612a2610f82f6950f00443b34a8580221fca541c0110e652a06008882894ff135c2f64a7d8e32128a53dc49b0cb524be0a3892e94f30f24351834c94ef143428483bd068929d60a381ac94e716ec2914a7190e214f43d74a6f8f521e8c44f4a6d8be21082535c82b10a61d3c44f4a698c0a273417c82f70c6203c421e84a3010e299e344871c922b189c22d48ef89ca17ea41ec25b05d623ba0d8c24d049e1a020d7c1af036209ea41cc3c1077a109241ac5fd1302064c397483180a2027a416c5f1084520962fc8424903f1dec0a58792901317e412f87db862e10921d0c9cb0d021aec377857d02a90d461e88350869b0f241a6434b87920d2a1a6c31106990d2e188834a802300441d0400f801e0e82009c82d00251f0641c80128ecf1d9c00947a59012004a3c3c7db00251d1641a80128e671e1c00947319062004a397c83d00251c6e3d280128e1b1f040094709903e004a383c82500251b763a2801287370e6c00943198632004a186c30d00250c6e18d801287230e440094317862e004a18ec31d00251a1e36e86868dab1b7436a46cf8dba1b3a363c6dd0d8d1ae636e86b88d631b7435846a98dba1aa234bc6dd0d2d1a4636e869087f71c6c1fd438d8e360e32039c71b00e5002e38d800a8dfb1c6c37e46c38e5e1b0a35ec72f0d791a9e39786a68dcf1cbc373469d8e661a72382c733122919f6399867c8e071ccc38646f38e621bca34cc7310d311b2639886c887f71c1c1fd47018e120fea379c70107f51a8638283fa8d3b1c0c1fd438d8de60e32039c6a100e51a6634c80728d0b1a74039400b8d0a002a343c6870015296627185fa93eb279c4fa4961801e25824a3c66d128d282e33a8a0a8ddb0f3437649b9862a26e245bc037116d269e23f89a691330c7444c49d18aaa2742285c5470a1524ae01b892a94a714bc49748ff8aa223fa471c28111c523762a788dc830f00e40c341838072060a0c2c03903090fee18983fa8b5f0f342d743dd878e0f72197c30f065d16b61e685ac894b0f2c25244a38796128a198c30f06610cb6187832c809f00dc027404d806e0132025c03700950d3601d834c869700ec1a543df878e0f7a4ebc3d513ad29361758a52868b0c5c1a243f3879e0fca257c3d3095d0d1e18b834689df0c7427745bf87aa16fa1a8c31906a1275610789d49477293451d8a5894cb0fb403c4a6385ca19ac1854a6189b2146252fc9b70c6129763368a5b8956133a52cc781141f283c4534a3b853e28ea52bc34f0a45295633a87908d3f1a7c0394a538c461982528c24f049a05243404a4f816a229a526c2b71475232e251838d11961c5233ec67d0015292e2d285189493119c31649b588ce26d2103c099040d291e23389e0948b139c09a4a438bfa047c4f04a418bde149251fc5e909f528f625584d094771d8c05a878314730aac51ac8a70fdd19e600581550cf21cc435d411f88d6118c1258267016e02bc202860b049617b43178265023e157444b4a3188ce23aa50fc4ab07d610dc26546ad81b20a420e5c1cb026919fe06c800b0cfe1ab2376c38d0b5a1bb439987268927124c50f845d144a1d7250fca1f146a28c251bc45d0c6128d622e829f11d61e02519c669121528c650f8782945f11744754a2d8b661962515c6050c5928a647587ee944f1d6c0a58772943f0adc50f43b7876e0f042e94a25816a2762511c0b50199287e22e8a1f13b108de115823700f1288611e822d00f1287e05a8762943b16542884a1b880e102a50cc66b0b6a173a50bc0730d321cc43594a158b2a05942884a138b761962395c3d3079e134a34fc72b0d3d)) (q (ReplayFast.packedGroup 6 0xa4414580f301b12dde2bd8b6d857a1ef25b5c3f508152b3e5678a9f13121c1437c871507ba12fc25c80fb09492bd657286f50d722bd408480cc9197182c57f862f0c62119c1d8846316d62c1c5b68b7116e619a45ba85fd05a61924534874311952dd63ab883b11992dce3a7882b11992dc61128b6f81fe0bfa5b6c3cd10a62d9c334886296d7182c2bd855b16ce2c0c3348b298fa60af43cc4b038f220af43e54a7996522b0c2ef85dd0bfe0a2c20782d10d322c0c53c86f700920f7c1b14b6990e219a443e4b678bfa0b4c3234b6580920d82378c6f108d92d8e15982b10ef92d763c880bf00252d6e0658b5296b305c40b6815f0e192d5e1e383cb09712d46189830f08152d3e576832e9643138c2a28508962f2b0c58488cc95f71f1439d87bf119928f642b882f0ea22332001c003147a1e7a551c2e5121528f63d6875b0f6a293c3ce82c10ef5068e16982f88007068c436877710062d5c001852d0a7a150429b887b109621fc551881909c607a444185fd0c2221841a785230b4a191c1668a3c9547138c5ad87d111562d3a001c1a30eee21b4401800315462d3a4b7c03f12dd28f6375830b04fa2d3a001c1a30eee21b45ab880300062c1c3bb8797149e1fac57d888315e228f257dc7770f2e293c3f58afb0eee02cc056885f106e1d545a88875095613441f5884b009206b40d581190d022bfc17f8b0f81fe1a1257dc21f147b0af43e8400383461ddc57780028703139c18e4003834621b45ab87771006217c3aa8b170006184416986490c8e126c1c0821d03fe2c3c0d58875009213441f5884a8703184416986491652263453e4003834621b43bb880316ae263451e8aff00050a4e273850e800721b43bb8a4f0fd6217c41b875505262d640014293949e1fac5ac8b2910be1d5434c8693149e1fac41b8797057a2bea001c03f00060014594868916ba1a643858aed035a103c20881450bd60fd42378b2107020a4a57dc7d115f62d8609c81bf156b07940f183b300b528f64c68875110628f41eb83eb1096012455a4b1790c217742fe85ff162a220c43f85b5162e260c081887516bf12ac45189f10cbd2c5e44185b51652217c3aa884b0a920d3c29185ef0cae12ac43a8103159e2c5a5aec5e30c26185458a86f496b707a4578888296af068c3bb886d1006293c3f58b5715472a8c40c4b57949e1fac5ab8b59843e1f4415e879696af0bfc17b810305a621d4334888296ab1a045a9c1ad023206aa58cc3290646102458c4af58bfa2bd25a8cabb0eed2c3e0818b0e969f293c3f54b4d8bfe145a5a5c0ad019d2d260be825504fa0b9413d4b4790c2004400787c08347068c3fd8b410fc6258c5a2c7c916870b0c3c74b4185821e3a59fc14b11392a060b8815f105107064288a808347068c0e08761167e2d043af896315cd2d0615a82bf0ec62bc43ae4a878c3618643b6800f150d2cfe4bc8b3f158a1dca59fc4f1164a1d7c1258b3d944e0992592c2c10eb107060d181c1164a17bc31b8b2d0faa02d4133817b0bd604dc0a5897d0ffe0c7c2874b25958a1ffc59687d5029605ea0e0cb2503812cee30c861b152923c62c888f0967308840d64b338b2e2a52592cb25149e2ccc3bf4b3787ca1342598c969065d23c642c85970022003c39841c192f2070405a88f10a7a2cc459c863c966318f4160892e91e302cc05680b511e21cf43ec87df0efe0aec16187d70f722bfc544821f05a22cc20e0c1c10a7a2cdc4bc863d149e2ce62c887e683832cdc4bc81c10c7916a61f58a3c838316440e085a8875f0fac26841e98b6a295a0e0cb090aea293c59487df0fce16242cb8599152e1ee421d821f028e06b40f4898b007e0ebc0e04b3792f218f416088f10a7a24ba59ac5910f9924be2c8879291e325e431e8b0d0aea0b0415f89790f322c7c5448591059a23c44974b3385760b0c3eb8af10f712cc617f80ff01961a6c0d681390cf916a62d482bb149e1dfa2d4ca4f0fad068e0d185a90ce21fba597c1b10ddd16a63b087f70fe21cfc2d48b2d0faa02d4594866f0ffa040c0698983007e2cbc16a82d7158206c4134813b02962b8a597c0d3007e2ca417e821d033e09a40d88aef0d092cae126824f02922caa596c2c10f012cae3408ac09653010c07f80d28b53198c40241a3834616a43388762950f1db430c861b150d2c4e09b81a68b5316a45788ae78eba0b0c3ac496b962a2c4a2d4c6630ef1068e57385a9034625ac592cb1f161a2bc61698a8883472c940d18b0c952301240d441a38bfa184456e8499015a0b4c081864915e20bf424e821d164e1a6c35580d91522068c0684a918c222b7459386850dce01cc396869b0c8e02cc05680d1009206741a58a910cfa0c541c4851b0b592a463088add04a22a44270851a964f00dc0684b25964a2bf2586c2b516192c9608182ff043e2c7a58cc3dd097d16a657385a9163225ae331896a96470e9c1d2841096432b0c167869b0d56036414880cf007e19f408d8121034d2c7e15f82c10ef92c7601f80d2962f2c5c34c869f0dee1c641ee84a509792c6e18d831d0bf52c664c68afc962f0874587c2cf05f92bde1e383cb09792bb601f8023035916a62fe861115ba2b0c57a8b09161e0b4c324864715e22bb44c68a7d0b5616a425187150d561c1458a85eb07ee2bda58ac40d0756103a589c6830e22) (ReplayFast.packedGroup 6 0x2cc2446c54110162234409420589c616d429285cd0b9e0fc410282469663214c5b949a390ee268c4264b018aea2c842838af582e2057c18b4aed91962052567c4670c6129e633489a1908a21cc4b7c34f13bd1be6296884710f229c41f5840d8b6a173208fc4e3115500fe001803f0ff61d8408f8b310fa9079e0bd814314761eea08fc03f023e049e1598780823f00fc3b087fb0fee1fc439f80030fde047c2f186070c12049c31589ef081a0eb401080ad0dea1e0434382bd03cd049e5b887f70fe21cfc31a846b0f0219ec15e8693024d079e3dd821f16b60bfa093c7bb043e0bfc17b896f01f2016c46681f903cd047e01f87610ff61fbc5b887f70fe21cfc00186310c5e118c2358781057a1eec10f857b0afe0bfc17b896f0cf61bd407c86df119a07f40d581a70092032c09c8b4f0d0e0fdc20740ed96e22e32032c4db157100fe093800300ca00fc3b787650e6a1dac3b6875f11d6119c08f8771148617fc3bc8aed0ee900fe032800301da00fc3f189630f920adc3c7403f8006019407682f3149e1f643ef877f007e1ab615b87b8807f182c318846b08c6119c317857f0af61be405680b3007d03b6076874d104e213c5c387e281db182c52786310c5e1cf43ec87df0fae119c231846b16e22bfc583869b119a1aac2ae855f0aee1ab405680b301b229e433e40658006049c03280ed11eb0acc3ac40ed8ede1d8c305863108d6118c23387590c5e03b42bd82bd0eb903b657f876b0eca1bd436788f505a2086454482f904a2070c076828e91eb1dac3b2877115fe1cd4466807b044a0bdc16987790eda23d45af421985a2268417c406580ca2de410c46b5887a273210cc06500062044583874d109e2dc457f86990d26182c317863107621a6c4138af50af6087c46682ff087e110c4b78acf04a61ad414880cb04312b3e5b0867c8d6b094c053421983be06b20a2c0bf10510196001860b028a224c5678631016602b4179860b08ce118c2358b630af60194572803e80cb0acc3c2403f8dde00fc032804304422d5201fc7050d6a2c0401f8218959f182c567863096971b8c1974acf959e224c179860b08ce118c2358b630af61be4572c2b30f151be657286f8960301ac0848b26959f224c2bf8b628df32c2438280cd0df21ad420781090bd603bc4d0c0ed05191be65808b090cf62b3a35cc1f70dd90516001860b028a18c20c3c5b30c3e195a0a2c0030df215d4305846708c611ac5c7857f0af6061c40688070e821bd401f8219008608845a981ad028a2d2c343403f8dde00fc05680b30d0209440df829101e60a2a01fc6f5019a03bc07680cf051e0a3401f81bf04a61a1a10cc6f50d721a5c37786890212086406680ad01662d84340418796e22bfc583821f15e22a2451e82ff059a061c12a8b4d172a04dc13789a1034d2e561e483c717292d361e683c909ae138c5a6885a830f2c5c0658b53035600e403988cd0d8a1cb41888315030e16bc5a64b958a1e142418f854f06be20fa5c9c55b16cd2e461e68b6710c52e3e00186f9171e2db43c144dd8dde13743404b8f88d6118c233860b16e22bfc5838b91057a1e2c39b8785171e2e025c8c46b08c6119c30587c50e761efc57d8b8f8d0a1a7c2ae855f0aee1abc35680ad01661a0406c8a7897031cdc3c288cc95db16d45af4a7984a20a42356cac314f21a1434f86af0d5a103c2f6825104a61a0406c803f15da0a3c17a80d28d5b17ac1fb86ac8df3224c00141278006049c3fd86f90faa1d84598c0b50fe21cfc1368a9313b2052409d814b0bd6093c23589cb12fa2b3e36f8b308df3049c3fd80030df219d433587fd148e201237cc1270ec21fec3fb87f100061fbc5c086f917220ec43c08b8f057a2b3a5c8c9e10c6227bc40286070c120eb433487230ffa2c6610f8aba959f15ec3dd46f996e21fdc3f885770afa2e3c4f0863113de201430486690e0a1ff437c810316322b3a5c7cb710fee1fc439f846708c61ff43348805171b2e2c46680f905ae0be25c5c21d05aa0bda5c4c6ef0dce0d2a5c0c1270ff6000c4968635100a119c33487fc96f713ac0c98524824f000c093876f16f619d43358771148e1de25bdc7630ed61cd43b2860b15fe18bc31884670762118c3b886690ef217f41698b6705f20bdc2ad8ae1044a2332093c003024e2dec3a68827109e1f8c5c086cd8496182c4b188a704ca23ac31780ab016204ec1d8800b0d021b34377844305220a340fc81c2970f20445c2c24b15fe2c1c5b888a704ca1a6c05580b116f92e0612588270e9a182c1c58b81102219ac43785fd125a229c132855d015602c409d8b838bda1a1c3804b81909e209c3a6860b1702219c334886f16ce156c4964b818496040c13382ff015602c4112821d160e09945bfc69b16fb04ec33e4b7b8c16293c31786310e7a1f643ef84670762118c3f286750cd21f5c3f68aff160e2dc45b3855b11992dde34d80730cfa1b4c1148b52824f000c0938b7716f30acc3c74b77909e209c3a6860b10222bfc5838b710c5e18c434483b116ee1bd4230843d10ce19a443785fd05a627325bbc60b0c5e15ec57ac7c914ab0af43c741278c16049c318846705662952391c585071a1c8a093c60b1196203440387410c5e18c423383b108c61e0c4098669103617f45bb86f50d622bd405680b3080a1a1c12885ed024e))) (q (q (ReplayFast.packedGroup 6 0x17643174c4d818a1d9a621c94d0686310c272848d08f6003a625c42308420eec1a34c49831a0bbc13d4c47826e09d2622c1b5005206ea4b9c25d12e5310e4a680c1188317d42124c39849609aa615cc2b187109ae05a826a987f09ec0dd805513f116ae30082d50b56191a61ec05302d606f261dc15902ce1d9a47cc16911f130e613d825d0f8130de36a86f4986b0d3c1ba4c3385ca09ec185818d115d30c61738c2f8b721962616c4a10c9130ae0c487c098530f541e98656984f01540de4c25820a0bd4145811b03e2227a309c69f0d5e233406c86130519231e21988c6984712a4310865a9843097418c4095836a02540dc4a8389c605ac0ad83190a4d1e363c68a82983f19c44684bed8a9a2fb260ec61d0c4e2d1a60dc621119d306600780c691a710e44694c178296093c0558268982b181c2bb862e982715fc0a78bbe89bb103c2f384f889b7136c26e4c11829e15fc1328c0f8bca18ba5f4c5b311c924c649886eb17d130364e586df0659302e07a84bc9813020c4ab4c0797621082602c1f5097e12ec04580f50d09300e0fb81f30a313006331893097ff17a44544bfd84ca17a427e4bf982962fe25fdc1410d012fe60a7822697ef150c47e411f8a86047a5fac5b517c92fce2d884e914ad2fc6120828303692fbe2d884e90a492fb61a7852897d70fac2ea498589c616544c24be9941a0fbc4804be781ee03324efc54313bd2f265e4862e97cb12ac334865697c7021404084bc86ef1fe41bb4be18956197a5efc2390b9d2f7609e8bc097b704641324bd98c0e15ec3174bad88ba2eb25e3c267178e18c25ebc46709752f5606188c897a702b4059867c97a311843048630979f18c431783b1179b11843774bcb844a2e625e4c5e109f12f1e054845d08412f161368265178702c40d84bc18d361a1433e81b10156099a5dfca3f04c92ef65d084f8977704dc50e4bb9829614025dbc14b04d92ed609b826c976704dc5d8c0a904d92ebe16a82d711992eb618f842497570ce42884ba9804e00bc0dc4ba784ce29441364b9f973e1eea5d2c49b11752e8e5b88ac0974317843164b9f82ba05bc3f94b8f971e141a5cec6990d26016a5cdc32703612e6608282fe972f0ff420f4b9589d217ea5c9c47908412e4630786448413175c2e682090b7d2afe0a58abe971f00cc1a24b8d82060bf25c3c103170b01240684a438a7e0c8c5214b83829e09b2521c0b514852dfe1a1802f0a212dd621a888496e700c418e4b6789c6149a5b0c27f04e92d7e4818ac496b710d42114b558aa223e25a9c343062d2d3614d82a101c12cc607e82f895db082c5764b0182a609a2576c13303a108c6121823094f3095413d4a6582922dfa521c14b148617a41344a43829613f2351c5190a2e0604351834a9403107c21089f780620d1a4d0ca6509a920b641683bb14d901962bc806492df0f5c2e8494b839e04d24a3c25d062d237611e83e91401232e19c86f90a19223625588ba8df317d421146cd8afe2ae20b6c16d14391ab627c85e70815103627388aa875f0a2c146855f01b21ac437a420588c618c20f4c7cb03cf0adc3c841a18d5a1dfa01fc003007e14b429e85410a6e07a439f87f10fee1fec3b087ff0fea200410287d5016a25bc40281e716e209b41338149034206c456082f6840b138c3fa87f70fe21cfc45587bb040a119c231846b0f021ff41d78805081a0acc3f7440d8c0a18bc2bd80ec875f0fac3fc86690b6a0ebc2e684a906ef164c2c38a84840b25bc4f0880483d300fc29b85410a7a14b4001820506ee1dbc3f18869108621ac27181e910ce103446e85a992c61f22206c40d102107a6125884f104e1d3430581e910de17f44f0826708c21b3405580b104ca18bc09d855d1705103642788270e9a2e121bbc3770eca1cd43b5875f14621dc420689f70b5110362a087690a5a14dc3ba853d0ee6138c518877107d61dac39a87650c161be43ae8595081a16a65218778881b2cc420643778c1614dc2a0853d0a5a232c518888d06ee293c31787e10fba1fa43f2857507d619d42e684d1128e169424d86450fd90dde29685fd06ee14b44d085a9129627ca2d4c66b0b5123d62338a249197182c29b85410a7a14b4518888d149e18bc318873d0fb21f7c3ee87d70fca0ec42318b7115fe2c1c466855b16ce1fb453c85a886ef0ddc43b488d949e1f9a102c03f0a6e150429e852d040a21a4421886b09c622ac5bc87c909c62d4c4084205807e14dc2a0853d0a5a08143b987690eea138c455875d11ea1be65a68762840b000c305803f0a6e150429e852d1462081415987910f261e343c487950cea0fac1d789470c5e126c1bb87990aea19142d285cc840b000c01f852d0a8214dc518860b0df22234465862f0c620ec423182049197182c465880b102e18bc2718b0086ef17f44c0884d07d610dc4af834f03260ddc1b9802b062d223615e88ab09c61e5237cc53d0a8214dc518860b102a2bb431786310f2615d41d88463057a1be44464b5395e207a44374b4f86ce17325a6c1e915e21de2598c669159e1dc2102c5750c1615042968205111a202c40d881307d60ebc2fe88c10b9922363058b7115fe2c1c5c8888d15e215ec5ba488d95f62e4c3e942058aea14dc2a0853d0a5a1be44468b7115fe2c1c59882050f9e216c3a988330af62332598c7cb0af6) (ReplayFast.packedGroup 6 0x21942e5885108c61e3415e87c717b203b43b645cb994a18c422e8855072e0e641c78cbd043e172c3e34cc18ab6128c3224cbd879e0f4c17f80f70866133265ac077079e0f4c1ea86690ba6197c10b8cb499670c1c6598cbd0f5532fe081876c997b0e5c1cc838f0f1a0af43e38b190ed932ee08286889967154465988589973119c65bc32313dd32ce1cb8399071e3294651c62f0f1a15fc15e87c68b970af43c643078a5a01dc1e783d5101e0c1c3d585510a961554120885910ba21042e9866b0cea19c4432885510c2203c1cb8399071e172c65187e11826229c3e3829f0ff132c6411874b078a316c0d8826699470ac447687c68b971814407839707320e3c4f0878d0b9630a623084d90bfe208c3a583c5182631b462d8c150c5e06c413285ed028202941d04639816209b2183c52d101e1db418388550c7230a43f08851056a21846528ace985318e442880b514761f1c339c14304d918e6407807710461d2c1e883c5072e0e641e783d3071e0f5445d84351082012431c8861194a25a457580d101f61e3415987e1015602c433985d30cd621942fe899316ee323425a89e09327208c3a583c513d222cc5ec846108d22cba339c217047606b40a187c68c73012403b839707320f3c1c783d50ce2174c10b823b0f8e06b40a1878d0b970acc3f04307879e01dc1ea86750ba60e5c1cc83d3071e0c1c43086730f190c1e33a863910ca0f3c1e989e108ba0c1c26840778aea264c2e580770b2221846518c290c0618ba657c3d107a60f542fe85ff10ca217432f8c290bde09e42954ca98bfa32ea03bc859132614b403b8575072e0e646598a9b195621742a4814710820f441ea8ab909ae14ac0be8ca9035132ae0a38a52940f0c8c280463987a60f5431c499380ee15d41e88399071e0f5465788590a7a281c4c986710b4632ac42e8cb10a46135c27d4cab90b232ac658c14b05621f824c9c8590aea0f3c1ea85d5042e08ec3e38147132632ac42e499390b21f1c0a3853d132532ae5298858940f01dc6578575072e281c2cc8cab18f1281e40788590a7a15d43e38147043e294c42e89939326281a657c5750b2232ac4304ca980921db2652c39707320f4c1c783d50c16181465287f88c730b9432f407780ee0e5c2cc8cb118f101de3d58077196218e44304ca7844623324f3c575125901de3e3857507320f3c1c783d500ee203c1208ca70baa21642d1854b10ba0ad4657407780ee15d41cb8399196e21644788c7d0aa2279c10b8ca8996f1f1c2ba8399071e13c42d18cb719721f8265dcc1f10c932e60a78a530322217265bc39707320e3c160878c80ef1f1c03b8cb2996b0b3417b4cb390c232c62ba8cab872e0e641e9838f07aa24b431788650c1629343fc4bf18aa205a45f84ca987a60f5417b892d059a197c4324077995221741cb839911e232c403b4c1f8c2e198c6144077983e32a442e857500ee18e431b8cad0fc209fc12a8c2905e209ea60fcca910ba13642ba83cf07aa307c29682b519561f82658c575055232be3f08cad829e294a655c14f09f532a62a58a06994f154412089e6994b29344324ca3925a2192339c673021e122426842fd81ee0bf2650c87902961fa264fc493102132763d6853d10d1274e0c589d292e305742d089709937163c2d0801099330cec0608422992f141c64ac033062d324e02389bc953302b454c4b118cfa2c42648c34310490ee62ea83b90b9d077e125829104ca077c31744dd8a760c8c26e4c8f88ce1042646c64904021912645c0730e5928b630f8a2c9913161c2844c8782960e82642c827109e1d340a58bc3029617941324c838afa11a431a4c818c0a305449686310afa11844664bc384da09945e18c5a841b09ec09a820d05e131fe0a4813b0d0131f62c98587168d285e50b810693a7097c275815713a529d629f8a74905b20b460e4c7b8b72173a63cc59b0b162d1a63bc1cd0b1616c42b945698c4a15a414d491581ba245261ec5f50a0d30ce37c8506981b0a046194b8986222e22463c3fd118d252e276894a980b188c30f86210ff12b8e5848ae294fb0f2c53e49a195ee3012395c72b13412a861e58aa091b30a0446c4b8987962e225b9c5f516e52e061878c0c9263198c4984a6f8f162e024b0c73914dd25564aa89609507151c541422f850208ba54ec609040926561288a9c8a6314c44ca4c318aa630f25fbc66b1861266627189989297097c4a54acb89c62b2a19ac59306692a6e2cc8a9a97e715245f94b358b222fda0d0cb63034105160618144951b166459a4a7389d229ca542c7c715191fe63fc8a84983b189460e4c7585ee0bfc16781050d0931ae432800f18d504ce099819698e7059c13a4c71812e015a44fc0470082227a637c47308fe0042636c32702a613f2635c86500221cba634c0b50646103a633c2df16cf096c13d48d991c206442a68b6711b12e2624e8b8892ab154c4aa4c3f84ba1e1a5b3c5f70322153461f49398672154c49c48e38a8e2d9a117c8e3031a08bc63380290369319e03a805911c5319604a80590371318e12d818d05d209ea630c0c10f0d2dce20f8b73084108fe11f80510379317e275818b0a492a9e2988aa6955314c426c8aa898bb0f6c08284be98b730545e74c5987b60d9262bc8ed0eed3156302864498a7188c175865898a305640b387c0989f)) (q (ReplayFast.packedGroup 6 0x17ec33185430b2230042da8ac50a120a542e7848f03d60b12295c663158909de3b6826104ee1e843d785ff11f6040c3d983fd086a10c425688cf136214b45398ad50cc616d42cb83e30b9909de13083fd086a17fc13b881710e614ac6508841198f123c3ca452b820610d41fe83391352108a13bc76d086a0ff4130834f117612b44678cc704ee332c438814b1082123c3c842778c2e20540a5884109162a542dd84e90a5609dc2fd4ccb820626c2663c52d180216d413c852893630ff42ed80cd015224242118793103e2aaa467c34f086a0ff419c8b750a8a108c245848f14e629423b6c5fd0bbe1edc5cc85fd119e0ff4219876d1852220a3b6c5fd08660ff44c08481118e2e5c44f80a91206251c2fd876d09c626c25ccca9310dd233e2fe881b10ee040c6638b990bfa260421a886f016a23d444189791992233c43e4cc98bbe052c13448cf97e62cd42718335067a31ac4a388ce998f17f440d887702062e642fe881b10ee040c6638a2310dd331e2fe8981069e0ff445d8ab10896221443e814b108133164f886590b7201e2642c8f51909330e1a8843099831ed4521884a98d331a4426472b91161caa521c87b148621b265fc7ab102132d63d5886e98d31edc43e8a4310dd17762ee886718d221c2658c86709121e3a654c2cd0cb532163d68c8510d132963d587ac99470b3417c499b8286266a64dc5b50a4931de5a2886c98df187c5a34c4389162a5261ac10301a130a62ec85df178d28464e48a110f35307e1a1873298331c742524c0d8bde05942848575189d2e665c2884c970f120c46cc3fd16e901de03b88d896ef01dc64d4ad180ee31ba528c0771831288603b8c42941701dc60648af80ee22ba498c077126108c603b8230801f01dc007423780ee08da008c077002127e603b89f8840f01dc10349f180ee27c2176c07705d9240603b890093ef01dc505499380ee2882375c0770dd5226603b8898915b01dc456407980ee01e2445c07711152576271859512310cde02983371869238618f842682c72a0c4ae402b82c606dc0158027084d21762a3885c913f107c018842090cb01dc4704861883e108447b89f690bb138c541895518c906ee04b809d037521660d681a903e62bac06880fb16ed114e22985fa90ab0c7c4e248418bbe2104210485189d2189463b4841815209a2411c0ab0d0d203e0a587e18bbe09923e3c40112291eae05a89e28edb177c134474b8a920fac1b946f38bf6107c2108031128d172e54685950fa1128e19c8426874f12ec1d384bc87ab21b43cb848d08f62d1a1e9c48f08f2122c3c643d189d617d41a7843511762ac42258b72879f00340ea43c5815602c4343439986ae145a184cbff09f50c1e0af8171063503b607b800280ef1db41ea83cf00ee03b42e685d1060e21541cc8309101d0e6610b8aba860f1db4183886107aa0f3c03b80ed0b9a174410b88230e960f1433a8669101e21941cc87c713c20bfc07f80f905ee24b45ec82d50b062144466439980ee0f3c1ea80ed0ba208e43d5830710c2173433488650c0a19d440785cb09621db410b88230e960f144f082ff171624b45b883b115c21a2434d871d07a2118c6608704872f29440bd438f97a61a6a183c0ed00ee0f3c1ea85d10b9a19c433788551082203a076c30701da21841e983cf00ee0f5433785d3042e0e5c1cc838f183e219456887f9055e1e321e9c0ed060e0f4c4308ca910aa0e5c1cc838f183e219425187e10de60ab43fc4841842e32fc17f46f390461d2c1e2824b0932227445382d30c220a3400f82f705f2028461244a3857e21821e9c30701da218465487c707a61f8442a8cbf00ee0e5c1cc83cf071e0f5417f82f9042e174c331886505a60aa43fc43d390aa14b4411874b078a0e5c1cc83d3071e0f542518859029e0994136889d0bca17a451f87f909fa16042bc8a4d004221940d886ef093a192456082231731128e29688230e960f142a8854f0f5621040a188b3043e269417b81a7035a041407e81fd008206c434240ed860e03b43f084a30f8e1bcc42a852d182221642a8854f0f5621040a1821f132601040d646f38a5a208c3a583c5196a304443288590aa2153c3d588411716050c459821f049a093c17b81ad05ae227a251c30701da1f84411874b1946217425885cb196a219449683b10de621442518b87178a1db25c3c153029221642a887aa90a3118c1e8c3d110a11c5e05880d3003609b21e8c3d107a610cc45d46f3872e0e641c786f3114e1fe4155878c89471c5c3028823078a128a379c6f310a202d43b646f3996a219449684b1072e0e641c786f3087a1e344e682d305561fe2379c3b10c0a208c3a583c50de609940d8871709471bbc2ad86470c8a0b5c25146f38806098c3b683b110460f14055846d0de21c2c2ae86f30bd92176652852d01da1f8442a8ca3170e1eac2a8854b0aaa216442e884109b231b46148cb0970f0c1c07687e110aa208c3a583c5198621745c3854f10b2316c0a5826504da239c01081b0970f21544208b870ed9330e296885510461d2c1e285430a9221644208c5b02962ffc6368cbd83620992659c14b178532be2ec86309947329431840ed99660c1c652839707320e3c07687ab0aa2328c42c45cb8bfa32bc334886481db329442a88230e960f141cb8399071e18bc31883b1196a) (q (ReplayFast.packedGroup 6 0x19b4255865f10d607042de83e7115a13424d6c433199e2e5a41ac1eb052a20d440743e18862132c1f08350908311fc5cb480f852a17f44078cb50bfa1e6421985f1119202a44f1480f8bfa0f4414a85df173217f44c084e307fa10cc2fd825d0e5e0d0c538889e87a30a540f5880f108219b42ff83d110fe0b94255890b1846197c2f8861f0b7a2d1c45689a7135a33024d3c433134d23ee21b84d2908307ac14a880f0bfa2604441887d029614f4420874b90de31a405a898b069e10dc18f874a908312041fe84331081203e2ef880f152623ea1f3c3e700f125be24289da91f720d42f886170c3e18844368b47199e10cc23f841e906b19b4551480f8bfa260444184e3113632d4379c48107fa10cc37943d18cda185c5514377801e004400942958f5607ac1e888350c460a543c787fb12c60adc3e442958bfe177c4078795052a207c132429587a220d440786170f2e0a541bb480f8bfe23ec4b7880f10f125be47d83d1106a2adc4b74cd381ee2e1255bc1eb156e203c53586230bb21ffc4238cd512c619ac2da80490c5e0c7c3e6857506ca08ec64cc3d70ba529ae2a0853d108d25be47d83d1106a185c64c48fb87a220d4310861f0c46185c2ff8ccf11f621fc66a880091f70f4441a861f0c42188c30b85f10bde29ac47d83778c3e188466786230bde07ac1308cd319aa1fd43358377009225ba66ac5f1114e23ac054891a99a714b428685070b6a164c2ca8b7b1967003c0b94a6b999e200c5a383d5084a03043e0897112c61f4241ac3d10bfe07ac41a893310d520d62ff883514d61e5241accb3106a17fc0f58a6b10f214f46098ca494d729ac1e84cb387a207ac65985ff19a324cc3ca4cb387a217fc0f58a6b05ca19ac472865b0b6612b465980a9199e27142468ad8999f0d0c19f8cc980220c5a659c5df04d2050c652c2b70f9d301e1fe8b7495b300440078744956f0fb40f5483587a207ac41a85ff0f2a29ae49981ea93b7167447948598b76239241ac5ff057624cc43f43d18bfa177c43783d1120620d4454887c906b17f44418c0713010f462fe83fd10ee2604431883b0eae07ac17985db13b6220c3cc83d1109a15040248ab710fa052c6098c6d182e21621e8c5fd0f320ff44c083d1086a0d3c47d8549156221f4293847b199220d40548a6a956f138c2fd825b04ba201439788eb0686030422e89c493b717f415d8798926b139c2fd49338cd624ca2d0c33f0b4214423b6cab708450fb6335834f0b6a152449a41eb87da32940f5876d07da12ac2ff87b3086619a42da8be50cbe187c31089f115aa0fc4659499b8bf6306c30f801087db07ac3b6899b13b6204405a8ad913b620446678819092612ac2ff8817069e10dc21885f10cd2132c32d83ed13e1333e25585ff102e185c3328ccd8b6a195a4edc4ab0bfe205c21988bb06920d3c4ed880a996711fc26549db809215044b480a90f06120c4708360935b10dc4ed499b8f5607ac3b685df135a32cc4cd8caf199722a44344caf87fa10cc614499b895619a42ff8caf10d6210c2da854100922f9432f899b0c3e18844f887c911ba0702657c4ab0cd210cc45d8caf06a132ce2ec866907d612ac21b8a37099526b62ff81eb0eda09843348cb3135a21b443f887b07fa10cc2da814b17ca187c1ea8840935b17fc13089ac996719a425589ad10fe32be27185430b6a321632f82790a4926b625586170cae26b4627c5b510d526b625583fd08661204463889f135a133a2e5c5cb10d525be2da854313be17341a483d706c507ae2ef81eb12de2a4c433496f83d632fc0f58ca503d6313c4b78c8510f632bc436496f820617fc0f5876d0bbe2a4c43589df0b6a150c2e583491086150402489a505fe1f2410b859512de0d8a627c1eb189d32be05a8cc8989f18a408185df1526269463b45cb869e277a0f5c5d90bbe07ac2e587a90f461ce43da87af189e1ec4651c267016202ac650cbc317f6316a627c5ff0f66301e2ef8c4e8b97177c2e58c0711522052603c5cb03d6177c60388a910e1301e2ec8103180e32645c288470e8e207441f8cb29933177c454887a980f17642ff8c0704c221fc65087531066216c5e18878980f301c1fe84351851301e201887b02962fcc1fe843507aa301a535c33b084d172e2ff81eb0eda17642ef85cb102621cc27183fd16ea1ff413380b1015608645b88aff04ca04ec53545cb8bfe1db42ef85cb1032205c627c265189e04dc2ba899896eb188c5ba48fb87fa0ce42a28435069e0dd41b98c9918e1172e2ff810311f6172c5c288488b97040c47d840309c60ff4651845d195e172c2fd861f07a9328e1fe8103170a328c2fd8c1b0c3e278c054842506860cfc384c0110e11328e3c4825d0e120d0c06084248b9713c412e89a50f821f441a1816f0b96143a5bac25b0bf523ee2ff833911f621fc1fe843516672dd4538c4231363117405489d891f713c42a284e312320a5417f821f0b950a562ec854509c622e448c41eb8eda07ac3d087af020617fc14a87b2858b117413bc267015210920f5c2610bbe07ac13b85ff1942099213bc1eb0eda185c2ff8663198e2b120f5c2770eda07ac1628813108a29c402487910586266c3e542c58eda185c2fe82c515fa16d432b84ad119e23cc2478782919f162459942c582060a566518c0083d7138c30b826107fa) (ReplayFast.packedGroup 6 0x19122edc27502ce312a1f3c619172908662758a6c83ab030c4844179818a2c6a012c1790bfe1dd463480250de60862012c21903220f9c63481790bb2177c3bb85db0ee616d42a58bef17da14a45bd85250ed217bc29d8c13185227c43ae82eb05de090c132862f03aa04dc2ba802503dd176e3a28c68843308640bc875a885317dc0c886b911c50f9e634861702f20f9c499876287cf05e43b887350eca1dac63483e7059a0bac3b084290ede17642ef8267016e02bc17b82f912aa0992214c17918d20f9c1758761059a08643ad87710e6a1d943b586170bb617642ef83fd0852276c3b487730a76099c14682f705f2099463689a7814225521f3cc0118d10866642821918d22944336817905ca308c33683e705ca0bcc0cc8777144e12ac485865f0c4616f445689a70ede124c01f4b3d8fa20adc3cb4a51990a06640bc85df0eee294459e81790ee21764649817918d2188c3b086210c3e333c66a4a5194a231a2649cacf0edd3216634861714a324cc10c4a27801e00443b34981869a0d823f0c61f0c42004213cc0970ba108660bc82190332289c3f0421982f21d8c63484e3043212ac2da85430cd2321210cc4e302f21cd43b2876b18d21dc413c876f0b6a150c4ef8a5706921da42a08c93043229443b042198bb2177c10c8aff13021a6a13cc17909c631a41fe8b750ec216d42a189df16f61494217876704f219841a18c0119aa1dda634c5fd02f21de2627c3ef141907ae31081ea9427187c5094c29885e1982612c621095a1982610c34302de143a606c3d706c92f7e2a58bde959b1884566418f831e01e23e3c4ad0f8d2fae05086a497cb003c0088730973311ec6674b7d8bb22b3a599c61f199d2b466628ab78b9a027604e85ce94e318846674a6d8326149a52ec8ef199d26062ef826704ca007c0578b7c92ab03f461246b98a8e25522b8c55b0d7107ae256865a82f3177c2b885ff14ba15c40bc8981095607ac21988bb06a219a42aa83eb0462132c23989f494bb2a4c4354a418aaa2faa457c6170cca195a2eec5b50a9617723a5c4730e951eae2a585b50a5115c62b8817903d61bce2a581910b6a17765208be48ae315c42fe85df11062e6465781788ae305e42b886170cca12ac66645718bfa240c2fe81790bbe2e6437985f7090210cc1fe85fb04d313ac5b9417982f217fc3d585710bfe05e413481eb115e21cc0c8854b0b6a2fb4292884509c61772457c5ff02f222bc3d5c7ab10d522be0bc826903d617640c888af197e1eac436884f104e1d344c680b1015632843a28868915f177c54988af059a05e44528810915f300413441798bbe05e453685ff115e21e43ca82b714b922be53685ff03d605e41408269156e21fc3ca8a710482298c2a8822f115d2ade15d8794955717dc0c88527188a3082536c1790ae309a40f5819105ca0a0413d85f3126505e613481eb0332176c2ec85df0bfe05e42b8880d100e1d0440988170852202c53688150a76304c636826704ca18bc3188c150156050423083a094db06443a2c54709c6326a2b8c1790bfe09a40f585d914da1d4c439883310b61e541fe898d016202ac65088790aa228843a2818904ba139c0ad81350a1a17ec60d8571199d2a8e30f88ee94e30ff421a8339166529b613485b503d6152c0bc81910a520ff42168c28885306441fe8435069e15345f684310a4e29cc25686530bee13ac58d8337001d0da62108369084905e62ff826903d60984214881710320ff40c8861713b6152c2da8bef16f605e24edc54709c625344ed44298bfe09a42fe85df085221fc3318a6d16be23cc43c859914b929b62ff8cc694bb22c43e7442983d609a41fe854b0b6a09840c88b7b17de149429485ef09c605e443a8103019a02a44c882f908420b34214866082f3198c6628657048612b42ea85cf0772025c2cc800f02f206da528c42f1499278e245837693b717ec471c1911842238a4c8c40307a60f5242ccccf0a1920d64a3880f8bf60f86273831684d317f443b83e10bfa09a443e886310761d5c2ec85df19450f862fe88830bfa21dc134887d0bfa177c4c8429585861f4a134c5fd03d626040c884e304d221bc47a888315062d52134c5fd07fa260427181eb0322238c2a3894d184217ec44d88830a4a15b46068319150604d4286820f199e189c0e941eb8bfa09a43db81eb0bfe1ecc14a87ab0f5a19ac2da893307ce188c310879f15aa1bac66a83bd07a30ed42e9429584d217f43db81eb05ca17fc3d98c010f6909a60f5829507a209a41f082e505e6124c2ff866d184612ac485865f0c3e313c3a5c47f08662b44007831911750f860f5826905ca07ac14a82690bfe0f8440780b50e9621aa407c1eb052a09a42ff866d1216188c4ed874b852a07ac538826887c319b461182610956242c219865f0c3e2974536810f14a217c4255866d0866269c1f085bd11590f9e30f885884d30f9c14a85fd10fa1d2c13484830f311d2e2fe83e710fa14f40a589810e960a52134c4330a7a052c2ef82690bb602a4555842687cf07ac40782e5101e20d4310861f0be217fc1e8829503d60bcc13083e70926278c4358a718cda12ac2da865e93c711fc2418433199e26b6528842287cf07ac14a880f106a188430f86230bfe0f9c05a89ad13b7229c40049ad935a19b4255865f0b7a22b401f43e7935a))))) (q (q (q (ReplayFast.packedGroup 6 0x17f462b8d8709621cd43b5877314821d7c3ac82c30eba053c62582f904ca17945704d1795122b9a520c66f0bfa0aa415f87610eba184432382f715e2169410b875b1a2e1dd46c98a410ed136562aa85d49b2714c40f08aa89a2f09fc68b4d918bfa315c39a876b1a6a1dda62bcc571b1f0b4c6c6c7611b170abc3ac4d89864619326c3c5fd12c21dba62bcc570ee532be65782649b0b2b743828af90bbd360e0a58bff09f9315e62b82d31b031d843ae82ab0eb135fe2a789189afb12f41d383dc999311ac3914057913e107c014c3331991009e19c837506e6025c02b8029004e232a6bdc2ab0f7d35e61528d778efe0aac3dc42a5854e0a943be4cd999b20c622b8c92d13c20ec421e85709aeb14446b9c43b199d35c605489c497bb2f745e24d6f88c235a26b6c0b5124e0c945974d6b925a27845ec83b10de135a62c1857b0de923be31288ee9acf1a6437b83de9acb164c2834d63818a004a41acb97113e20d26b0cb97113e203a6afc6270bf535763138cce9ab7355c5874d598ab6137c28b46bb804a1aea6abcbc51aab31fc0558ba69aa7166c2eb4d5185561f3a6a7c0c50e65353620f889f062d2ee644f80c68a7f14fc190857d1771352e1ab80d0991313946444d498cde2b126a3c13d112d35162f886250c4e333c20f48e1815223826a1c0c10ecd211e29a852f108d350601d80390a3534fe1698b2c9a7b003c0088b1a8193100c0644d3b855e0ab43be40f185f20bdc04380f08c271ea4309420d82b60832503c53b140d077e30581de8c271e8c30945e38c0a178a106c25d041932d61e38cb489b70c5426d403f833200fa19bc54d066d26162a1898492bb150c4ae497189ce25c24f1c48113c525be332896e98f3166463c4c7d8b2231f265fc3bf197d34e60578d37849e099a69ac6050c8e258425882f703ee29a2115c22b00f125ae17f80ff175d178e306860f0bc625aa4aac03712a9343e07c8d0e9a6712240764d318b3a2a12384c00f0e1134be23a878c81e303c450b4b0f81f22c3a696c30f062a13e2695c04903550e5e1cb8a929a53008c0d84b2b96e22a4c595817a9a4f15541188c27031a06d2613c5550462309c03c4d25831206d25d4cba918c9348e0b48d189a43121431e4d198cde346268fc66f0aa2164444c85069a3b15d45294d1b86220c5428b4d178322345a68cc59111322d5268bc54b046230ec0da4d158f3e0a9c3bd4d0d8ef6059c3994ca39946200c15f87ba99470aa46514d0b82c205640b3870c92c3258417984030d761f9468688750ee20b046858d129a1b2584179877108061aec3f28d0b1a1a1f2c415874f10a61e4415387fd13c211ac23182f7160e329e10d8ca69a170b4c68587fc9a272acc17c4d1183ee01ca687c0ff0d35343615e8790922f057c48b4d0b854e1e42673c27f0f6900b6016834492c30bcc2018ce68c271ce44b082510c252c760598b1c99df16542eb4ce78d7633bc67b8ce705a6291c684c8031a0f0a9c3cb4d05809215040d64d038aee18b2680c79719fb200c15587d099cf22946734c6998d2174a67bca470fd533be6778cf7136f0b043c8496b92d626da677ccf719fa33ba67fc231036533f616082a90206068c3c04cfb8a9e174267cc21f14e933de67786bb0fca33d608182f905a61f54679c2af0efd083e10785be99e300c40644cef8d7628d6592875e8d771aec3b18813102228d447a8818946b1aec4088763016a28d435d8b23855e1e0a348c1fd0a31021620884bf01a60214591835b07ba013c34886fe994f2f646534ceb8296050c3914b2f97b227641338463165d0eee56283bb1669338e248847d144d2e8e27285088d77338c35d876f10ce1d34413884f10da040c17f878f134e1fec452892d19d6078415587c88d77338c677877110a620ac3a78875016a099c3028a250bd60934127846308d609b44be892d004613dc0d889cb0dde1aec5ec855b02aa2e8c3234cef931e339e523877699c7338c3b8885310561d3c43380b5149e1ff4133826d0bd625f401181b1055e2acc17c82ff01a6020c5604ce399c63394673884f134e33b63fd82af0f1d33ae0818bc5158233a604180d099cf263c3ac876b134e0abc3b04ce586260c3c413897d0ec9338e3a6898f0e6933062f886270c4a3302670c339129e0c1c2114b9387fe2e4a2edc27502d2176a47cc54b09c623e24d5c52f13551bb629d86f2894312843764cdf879a0f2c3254cdd836204f41324cdb906e181456d4cd989d6097c4624cd788f2333a666c33d0a21331e0b7815d062d01ce03986d3044d278e23c89e2997703f465d4cc1999e109265fc02d068d32d60448a169927021c6494caf84da31b4126824f0d490db61b6835094cb229c40282ab0ce61f4a14bcaff14c908360c4897309ce083414b8134988711e462149a7914e269c44e4ca3854a1f42366c4d90a661b32650c3390a9e0dca5c0c3ad1701324e04584bc990b0f4c3c74c6987ae12fa11bc7270b5d055e0ab82370365312e17c82f7010e086c50b4a6d8cfa1b040c14a5182b2059c3d24a1b82b2059c41449a7803e092c1698611051a068c4d382f68fb70c6c3ed49898c222b5a099c20b026525560408a169213088c17f48e38b22153c284474585ae2cc21ddc3bb0d711bce1918a1b13111bb607e84ba8d732cd42c88345006626622efcc8d0dda) (ReplayFast.packedGroup 6 0x92c23587fd0f2205ec3268023165e0aac3e54329825211bc3f28a31025211bc3f287df065111be237800b816a023c201826713b21794125824d049e11ac0bd84c915863394326862f004613dc33e800b13961b5c35f86df05ba0cbc03881fd03ea35b41ae8154899303bc066446f82520b3422a877f0c42187c36c8a9686b32a7444b41bf8a3e14641ac834a8253023c09481bf099211bc16782d10add11be26481290fee11ba264c4c9059a04a439682cf05a2184a484c6530e31184e334861f0c42180c255865f0b7201e403d83f11062184c33484ab0cbe16d42d2860307461b6439b878b0ef61e542ff85370c5e2a743188a6f08ba15742688cd30d4520c633484ab0cbe16e403c83f10c3e1884301827f12e608c441886138f1a28dc309483183320fc42f986d90722343402e8275106202a45f3472d980a1b643c047199326174a36cc66909561a7e1f284870c27197c26885b91115178e445848711451326094808f099206fe40282cf05a2023c402860b1076218c3ab8a9d0c6211ac0df8b2889930b3426482cf05a228cc2b7c60b153a18c4233846b10a620ac3a781bf1605132609487f708aa11be3fe832982062aec0fa832901ea2f5a194c467011e0b7419486d888ab0b3451941bf97b2329c5b788cc825304a416681bf10a611260818af6837f023c0df8862873311540704129811e184c094435d8a8234aa094c12902060b3404784c8830b11ac0c241db8ade2bb20c2c5830c6904a622482ff054a023c111821f050e2a745ec85e30c6218d42ec85e10b0615fc0f081db08de27bc035830f01a2033454c838d0dde006409486c50e5a1b8419781850b5e0d741cc45e38c260b342f146138c460a9c3cc45e388ce1326153879914661e42237c2dd12ae345c36b444983ea0bfa094ca9d123a04a444b4329953a18c431a89ef16a2181c1d68682840b0ca44f741bf8c4628ca076cce905fd02ce3cc879117ea1e52047c5fd01da0ab404782f705f2021c07c80b30c0a278449682050c8e118c235855b03ee2c5c05a873d0fb22332059c5fd011e0be407c82f7010e06fc07682ad12c212c43aa8803106e1844323864903ee27245878d0f015a02cc34086ab04a2112414642058bfa023c17c80f901ee0bdc04381bf01da0ab4201860513c224b44e6864708ba118c2358575093616940fb855b007e2c5c05680b3040a23b451e846f0c261e7a237c5fd12c2085c67d855102d2173c2e88509133213242fa8cc2840b01cc1138743186d023e0df85fd01da0ab416982d50e7e1fc440189e108c611ac23782050faa02d4549864d011e2424587446f85ae2f64653896a840b06fc1698781057a1eea0dfc5fd01da0ab44b084b1037e0bdc17c808701f2081423787550fd620dc34f80b5043a086c2f18aee88df08142fe81bf05f203e417b808701da0ab430289e1125a191c231846b03ee156c58b80b50e321cf43ec8ca6840b03b468385fd037e0be407c82f7010e18144f0892d0c8e118c23581f70ab608120dfc2d705aa11bc0df869f8bfa03b415687550fd620dc05a817b15261934126802312122f0458782ff010626ea0dfc46f05aa0b5c2fe80ed055a2784231846b037e2f6434f80ff162e02d439e87d9175d1a7e4f0846b08c617f449680ed055a0bfc59381e1194e05ec3ec41bf8bfa24b44f0846b08c6181423782d505ae03b4156896109621a7c07f8719037d2426694817a8e3302d46bb469f8bfa03b4156808f016a35e2237c0ed1a0e0a9416a82d713c22f64231846b08de03fc102446f97b20bfc1118204871f0a9c3be42ad95ba181442f4205854e29ba0dfcac3162e1a7c2ad8719161619120cec4db09f9023e4f0846b0bfa24b417f80d301062c2459382d505ae258425885e300e62b0458e8983033e06743708205162e30542ae855f15c60cbc047812881db17f44b084b101da24242378a7d05a618445278b0719be0bdc17c86470e7a1f64579808703ee0ab40df838e94fb1e043ea82c302f61eec09b814f1a321ffa237c46f05821cda237c5fd121234fc17b896105f2021c07c84b1163e086c66f86291a1e1c0c4e48a7d06fa0e1c2378b5094fb2f4c59681bf84a206fc49249c999be2c241564909855203b42fe89611a7633cc0bd8137029e34641578792872f2b045878908855b17f42f18a7d0c9103b62fe896108060ab407681d7057e2bcc52782c30f0103b631480ed0ef61e7c24482d31282000a076c62901da0b4c57882f91a661df2076c6290f021eec24480ed13490ab62fe89610c3a0aa4156877b0f3a312c244817b1a922722156c2ad05522dc45c58b2b19be0bdc17c821f01f21ee439d87bf072e1a12595c2a9055e1e2c3c2873716561dfa691c14302f52bbe2fe8aef0c8d00d602980349a2309fc6934aef95de344267dc3eb19f50efe07b8982805b0efc0164ac7958e2e3e5c785089a2f1d0c38246cf8d9e34d46918d170eb5361e30d84751a91348e3678a411b0e346409b8d230ebe1d64157889d0ec134d66c786cf8ed61cd42fe87771a6a1d643bb876b0eca1cd416982d705aa1d84155875d054e1b3c3af4d9799ba02dc6c8c14d04d91b3e4f0846308d6329c69c892d17b20bfc6b488cd0dde1b3c03e8cdd000a05340e24cdd99ba1a0262bc2a70eb12906520876e98971e6c161877a96d7118c5b54a419b22)) (q (ReplayFast.packedGroup 6 0x178c3fd889303c222722f1c6230cb6196425685b3198a07041f485930bad076e25581870f1e076c17785e311a9076e255818718461b640e040e1800621b43e4825504fe312403c80e10ff6182c317857511422232070c2550c460bac32d865904f612b40ed80e08bc704342f1896f114525f6022808c92f3108c5cc842092eb163c5d1496f88ee07024b5c43314b519962aa83eb0872120c33249278aaa059419c8a1c8457025411581b491f7333c6b247ab83221eaa47bc9a9084122be0ad81b4911b21b42bf8868907b123423d83769063198c479472d8dde18245e7472b83621caa37fc265178a179437784610c6103761ff80dd16ea1bfc41e452b8c2e14aa395c2670156337237fc4e713a91b5e22e88d88d7f10cc4464665923e1caa232c15317f50676232845f0812067224acb770a1d11564b4884a811f162454d400b8646249a001c08f001611543f680b500061252237c2af10091156005808f08aa000e005808f0f3211bc3f68a930006092c28fc7d305562012237c00b011e1e6415e87d30007023c005883b10c61d5c001851f01f211ba070c83d054e0382309c1f305ed0bb603c82ed185d16f61f789748a6301e44f885bd0cb102ce20080df08b501762cb8d208017002c33180b300ba2acc28f425188ba26ca02ec0b300ba002c1578a4f132e1ff2059c0b300ba02d400589b308ba05ec52788f30f0234ec0a7892e8167002c25588af09120944479405d8016198c059805d132e1f9228fc00305f10176059877f00161224479805d0b122a5c25488af04a316e42e2888b09a102ce00180b31a260b0400540b380160b04309808f058219942588979016612ac0c382510f2614c42ba851f0c79184e3c4866509561a7c0c3851f890a34ba128c96f1b0e1e32005c25100161e5c3f5851f131e21d228fc7eb152619a4125880305d61bfa005c2510016265c28f87e4801709440058613016a000c54982f70bca092c0bd864d0c5e04dc27b857503c226643c986ab8f9a0aac3ff46138efe000c17c80f70b6a19a42558bf5159a1afc30f8a968017184c005469f8cd2287a309c00305f203dc08e437186e2175a08ec66907d612ac47d400b823a002a129cd5110010476255866900060be451280f708ba228c4f88cc51526188c125872c8017000c3ef873d0fb21f743f485ff0a6a0be417b80f90016094c60184ab0239094e54e85e109b2137c3188cc90c5d047600182f901fe03e454e85350bfe1f6439e87df04a61a6c02486ab12d202b45e980d909c205fc28c81a90b4a046c08e8a4d05121f52192c2eb04f5094e00182f905ee03e407f800b00e5094612a82510f2e23dc128879704aa000c67387b5189201e44e4888b095619a445186bf0dae11dc637425184aa098400184030c261e1439b878b05f20bdc54e80f701f203fc0058d790efa1e04305863108ba00fc3bd807304fe05840f8827505160a3c05485eb04a60944207867f063e0c9419587890f2615540b646138d3e0af4153899704aa20c458187bb0cd212ac4b58aff160e184c32d483180062a2234fc99704aa25f434f87af04fe2c0c4cb860b0c5e15d42bf887102d2154413a891716b91a7e33489950cd2308c255890b0d3e187c4188ad492fb0a9c4cb87fd0cd212ac4be872d0cb51b5e36b8477114523de001840311ee2726452887491ef12ac33486ff05de0bac4f8888b007e178c23b88f7168d265e00188a4932b12ac4bec25512d70bbc4f8888b1146117423b86d712c3180c318490d946e00fa47bc61f0dad1bfe4858c230db231ba36bc6570b6634f435fc487166d11be17b800b830a2a7465340038006023c23787ed011e000c05a800b092b220c3cc82af12ed11be001808f001611564cb8882837f23dc2ce88fc8253165c3c64003811e04a44bc82cd121a0b34094808f08aa040c07f80f9000602d4012882b0e9e214c13385e90bd6092c126824f12fa255c0bd8023040207f434386e9019e06fc600887288ab288c0014129800602d40058455114e04a222ac00b10be1d5400180b5011e115443a810304ce0bfc12581f5099230244dd432994ce129202ec597092223ca001c05d0652000c166808f12f224343f281030e7a1f7c16882cf0cc63004662865b0cb21fa403d849b095a16cc3448a970dfe0e8c17f84bd09761dfc1ee845d05862d7c3dc8d930fcd000e166808f12f2243400182c11565000e166846f011e25e448682870016100c17982c1022a000c22e82bf0c76196c24d84bb0f5e26943e5446f84aa023c4bc827f12e62c6c0b389a904e904e609c817f13290176194800b0fd611bc00582870c42187c5a382d1059e0b34201805d092a03dc08180030adf1e5c2438874892b002c3da82cd08060bcc17f821f0fa21254310861f168e1b643cb405d84aa09fc4b98c490ade1f0403c80f70462017402883e9013d11be00587eb06520a1c16782d108de040c258800b059a100c179856f0f6a0bfc10f87d1092b0af408a8495000515be12a885f0eaa06644cf827f12e6312403c887f0f8208c4628807b00a2344417f81bd109601cc2a88d9310f511be00582cd146621d2194c00b0652200c59687d48653002c1948cf30fd50ca61548d068253185c31188028017023c094832900161fb211ec3e9047a354a194c46f0652147e47a874f1056214c05a826713b2) (ReplayFast.packedGroup 6 0x187c56c49bf82b63252202c8a7049618c41d8802506b210144df4b77902e000c3ba4b6d8b0e164c0074b5d96ee0a4a24ac5f5092a0c6a5adc6311ade18ba4aac2f7034e06b407781fd12a92aae2bf814712b5094e1298794935b11cc4d64253906615c4169880105aa12c44f0892d15560b4c16a885b10661d4c5e28ac1161e0bfc111825295570ec4278800310b61d4c555870f0e422c3c23682ff071607842c24aab90661d4c0c78d5094730abc43f49658c0a316c2328bc28c73034c04182fe844311945e240e9903203a4408846704421f5c318860b054e1fba074c2210fae03a45b643718a9216c42e7436f884210941b7837081d320640cc82210fae030c1fe863912ca205429e80e892cb08843eb80c30e030ce45ad463987fa08843eb876301862064405854100920a9c3f7860b0c6211742128501863e0d9425b80d081d3075c40a80e90afe25945d68500844318e411088130e0220441558aaa8e030aac40988190fde2c5c125860b11d6052409d862f08d2118420180250e8220344038763172a1a1c44b8701137f15742f64639844220643de881302861d04406880713d211a4230826504da2f64126824f112e02c43b142218ec6088405a88a70fde0aac69187bc84431d8c35a8221029218e235ac13b049a0992110c8110ec612c45ae8815103228e43de8143162e09b405486b51016150411046b5867226fa110c14304ca09240cc8261050a00943a0880d100e012468281a9044207cc0be8bc1064a177440d89e10d6a35aa51cc8c9015228e2464c3fd086623225cac0ab1a6d0d6669c835896bb052c29e8819162e256c2bf8afa966f092c5498b2f8c16092c01288eb182a18bc1d886f109e62c2e21f85ec95571fbc518881892ff138c4bf490f97b2061454e86ee9117243c40c8555102a222c19c8511026e05a449b87d7084a27ae22e89ea921f205419c8b0b121e24dc49c8c4313892a3e2a98ccc9293009412586110bd908fe0b5823e924b152c555899c8ac307ec00f8925051a191c2b0811b01422a3a014c33b0051225619c8bb50a1d01762408439120619bc44a805d0b122524008800f062e0c6c20f4949887219bc24083eb12912cb600f8bc09657092c59187ee963716d46294ae9808a2ba20dec137029e235c0de4b17913a1fba585c815121e2c262a78baa8a7314e46954afb85561ef257ac6bb10352bbe153878295db17ec571c6251ab92b263038d0287df0fbc2ea4aa585a615c630285fd139a191c2b882f69537118423486050e8a17f45ec8ca70bbe12d417f4a998a762efa53ecd45117d29c6367876e94cf03bc4aa4a5b8c5e18c41d88d590e4528ce6a184249453315c3b04a2597b218d423486ee9447092c4584a1b9882143a489c25504fe244a4e8c27b13a227c24eac4810fc1265e2f785f10c322cec621859d084a24dc287498b90de000c3bc42d9839e27520fdc2d9051607ec32349618a96326a49bc27317661f5a445c3390bea0ffc61e83350b0e2a52319c7ef0c1618ca3f0c433172d1bfe1c9839f0b451bce5ec8bce89df154467743a78a9624da1a3c0cd01a2006405d80a5014617b2194c103097603d457b8b2706510cce3e287bf0e76269c15787ba833b0c8c29d898b015e02dc0ce86f282ef15fc4ad40e9902a1ef40a387a081c7030c4b089c504aa038c061827515ea030c12a80e304ea03a464a833304aa038c061827507fa1f82074c0c304aa038c13a8033057a0b041538961056632fc1a38393159203a40bb86ff05de222c27740e38582258412a80c301c60e9c27383fd12df10945518a710bf50e9e071896101860ff45a9842481c70e9c13f89610566030c1fe8425084210d465f82a701c6003415e8347072613be511896f09de288c4b7821f05fe03dc56440e387fa0a9c4b080c3084a108421a8cbf04fe0acc12a82bd1446038c4b7c7d10f3625bc4e4899681c7038c277c7b10f3e287c3da40e39446286c166821f05fe03dc07580e3073e309460d85b509dd288e40c87bd0fde205450fc57f1125286e50d8a890eb622943d74a1b8eba22943e549c9982a2f643e649978eba1f2c3e887bb160e2dc4234846115fe2bea4b0c3fd12c125be4ca8875132e1f424b0c48d08f6117412a896f154634f44b089909367095413f8c7292df123c24180c304aa0acc22e82a7057a25bc4ca88750fa226cc13a8c51132f265c3da49b399ce265e58c8776932b18c430587bb0ffe263e2bf863492df28a440c47e18fc22a9246ac94f02be05c418c48a38c3e2e52074c0c304aa09fc13a80e902ce05643ed488d8c42116a3a5c1690e5715440de46ff825604bc13d46d984aa09f413d45e3829606b22eec0ef01a10e9e1fe843317a9090e1e68c8b0b5d063e395814d1789038621984ab0d7e061c3a5869f09960d441f8818f0bb9014631f8003109e1d3441387c910da0384334886703b601443f141db82060bfc111821b114a2f640ed868512ae1cac05888a683b7040c07a84c9074e12ec37f80b1015611846a340518206000c436825504fe01443fd860b0c5e1e3c2ba888d02d2154413a89170289014613f8255189201e412182eb133e25cc13d886b143620a40be85ff1a22014442181bd0a6a1544434888d01a21364553835709f10386001886d0f9203843f181db10ce040c17f8217114a304416688690aa2))) (q (q (ReplayFast.packedGroup 6 0x15ca0b1c19102c52dee2a58671048216242d885ce96ef13ac5eb4b6f8152254259ac87516de1f2c59a877096df0b0c3c84b358e9e20ac4298a8b0f220abc3fe4b2f8b6a2b32596c5b50a962b42590c2bb0f212c6e4578c3100252c060c9887913ff27fc13d49bd808a26f256cc4670c692a2e5458acb84462dba563c60b0c5e23ac0ef84431ad12a2e1258265027a099c5838b2d059e086c17b4a83886a10c23fcc7670fc31f8454187c08fc32b1c3c3800315161f8400188290fb628bc3fc4ac7958e1f8447587f8958f000c414845d0fc21f6c05488a70ff12ab660a8b9518222474318863504ca1e543048141190d2a0e1798a828fc30bcc54187e09517051439947e18f82000c414831713c211743f087db155a004a3fcc72f073a0e441cd87f906360c745ba4a838c521e940018829062e0e744c88a830fc2004a541c7a5000620a4314898d073a02a44c887da94e7152c0c885268a27181437943718b720b9c32f420f8a26083a129c37104a5296658d825292ff25fc1294925924a094a46ac8d504a50e9e1d3825292c3258412948a39146094a52bcc9b04a514c629882528f571eac12941bf837e094a51cccd904a509a6134825294332a2c1294a1398be094a4cfc99f04a526764ce8252941b338412943bb8776094a47cc8f904a50db6289836c8d731ae412943e787ce094a461c8c304a510a6214825293e7313c12949df97be094a4c2c98504a5276e509825293a7276c12943ed87da094a499c93304a5086610c8252866f0cdc12941338a2604ca0b1c16304a525764ae825290bb2174129407780ee094a428c85104a526664e9825292d72fb4129495f9506094a08fc11f04a508262898208929f295c12948fd91fa094a498cbf304a5242e5f7825291b7266412948d39802094a464cb3504a522b64988252911f277c12948879596094a440cb2104a521fe50c825290f32dec129487394e6094a435c51313e5216e52c82528a17142c1294849941a094a419c94f04a5205e4af8252832b0654129418b8316094a0c9c19304a50d3e1a782528b6f16dc12945218a42094a2ddc5bb04a516c62d8825289d713ac12941918322094a2a5c54b04a5151e2a382528a9b153412945578a26155a2a2c54504a515262a48252832f144c0cb45298a52094a292c52504a5149e29382528a47148c12945b58b6a094a274c4e904a5138e27182528b7f144c2df43518a260d42400c88704a5150e2a182528fd3144c44747cf848215442eb47b394a6008c27c479581622c023a9c66b0cb51b3e00186ce8ccb182c1258d890c5e02dc132814108090c1613380b7015e2fea116c22d18f5094e5bb8253060a0a143328bab10fd19963ca8b77060a205c12982850ea621ac3328c3710f1199633287cf0f660aac40047b396ee1fa43a98a3910b620cc3bac24b165e0992332cb770fd20c1412982850ea621ac51c887311da053c2bf888112b619a4332853b10910c163d98775060a094a3d9c8ad11021d4c4358a3910e6117424089e110fd1dd63ba8a3910e61d4c435867511a62124129843309aa0f5c14087b313e6012406788e106c922b61728a3910e619d446488db115a16e45f048c9947221cc33a875310d611fc46448db947221cc33a875312d621aa464cad912151d4e3ba8003102e2ddc3f480b5114e2eb43ca42538eea094c435800311b6205a129cb770fd2094c3d9877510b620cc3a988db102e355c5b888c910022bfc58386849193094c3d98b770fd228e44398795158e09b405488c8958f2ddc3f481431aa1236e3ca82530f662ddc3f482a11002258c652425396ee1fa446d8a3910e62eac43f8ac7102e1dd4611825310f1308e5d5887f11b628e44398c230c0a30ba611cc2310022eac43f8c410afe1f3c155879498832eac317887e986f2ddc3f48775147221cc129c253185d308e5638817175621fc46d8a3910e6308c617c8810cd20382611c83315492eae5d58801055e1e525d5cb770fd228e4439889d0f2a04dc1618d1917552b1e46d8a3910e62b1c05488c90f292b1e5bb87e904ce308c5bb87e90496200416f8ac7181309041854ac796ee1fa41258801147221cc63188ac91b7302443548998b22226446d8ac6981330243ba8003102e308e51c867510e530263ba8003102e09043ba8003102e28e44398b770fd2293c40082df18c622b418546678c2e0b94333865a8ac318442b0464d816e1934011826c97f733744874bf588ca1bba5f3c4e717af09742fd4bd38cce2392457c189115d28e651c88170f2a0aec43f8bd30ee92f56125829097a72ddc3f4885b10661d4c15082b710021f3c30586f3831e1bca5dac0b11b212eb61508800852f2f2c14b4a9b86860c7251ccb770fd2216c4198753175a269c400879514722eb45bb87e90ea620cc42d8795134e20044f08a9b1aa12eb65bb87e910b620cc3a988810eea000c081886b05f20bfc0fa8795176a2004583889d175a21fc0ed8bc999d22f0e0398d570d092ed63ba8b770fd2216c41987531aa2076c51c4bad96ee1fa430b8663091e0b0c5628bab8f9e053c43c49f78c121184316469f97b2361208ec11d13ee1a7a5bbcb7705661e525d1c57f179112561ff841709292dde40b883316ee2e8c43f8aa50f2a0a9c4004ba385821e525bbc88116ee21ac0718794973314f45554ad98c42) (ReplayFast.packedGroup 6 0x83c06e816d0fca22743fe82ab0f2105b60b681e8841f07a41f087af02961f940b6c9eb0845009e0f480dd0a9e0ce45dd816c80270f843d7802706ee004c0cd820f13e605b606e859503d2153c19c8c3302da02a413687e4841f07a41f087af086a27ca009c0dd00261f941588813057a1dc4044cab301a1004e1f087af06ee14dc013817f0112083c1bb83e10f5e14dc013817f011205f40f483fd01ba0d0c4a38771019e004c3c880a902ba139c0e58978841f07a41fe84230152033c3b8408981ba1e44044820f05561ff2107c1e901ba165444e88a7026e02a428789c509ca20f2044c1e9086a211418f83650832106c3b8820f01120342107c875172a0f5c0f48343128e0ff406e859510561d3c06780b113961bdc4c983df0bae0ea4281892d12de21da013c3e10f5e07a40138435108a1dc402483770a6e17fc43a81a9026e14e410b80dd0b2a10ac06780a9041e14642d285d307ae0d9418f850f138a17bc22e865718bd083e0f48027086a21141f087af0ee201241bb8537019e02a40d481370a72085c1fe80dd0b2a135c287831f068610641b2894707ae25bc2fd80130ba615b410785bf04222912013c3e10f5e0ddc29b8533069207a41fe80dd0b2a009c4228771009214e410b876d063e0d0c1b283d70bae140c06780a9128e10844fe85fb16662ac23b6c3fd0ed9009e2a780268a670ddc2ff80dd0b2a07a429988451afe135c28d453387c21ebc3b8804901ba0ddc2ca851d0a720d8c2d2821719310dde483884510e213641f087af0a6621d4429882b0e9e17fc2ab88670fca052c44e8abf18da1ff42ba857d0aee28340d681a9042e05fc2e785d70b4a1dc460b8897087618241bb88770c8a10f455643778c4616cc66283e906ed28361f087af120e27ce42280490ee1219e0f4890707c217fc4f988450f5e21c4299887501ba214c3a7877100920ac4409886716e221dc30285ab125a27842be845d138a29a418f82d71ace0d924f9c9f313d61f924f9c0a910e20f845db87ae920f0f843d78871120e02a44f58bb70fc927ae0f480c30f2125b600680c6920f21c43e5c1e9086a21d40f483e10f5e1f2c3f2886710ee21d40f489e108ba241a433c1e901c61e423e5c14b11ce0c7c4f584268eeb0d2429341e783ce03720f4c8670ee203740eb800303d2204a2dec5bd1a3a27ca048c091012e07bc4b681b687c31e4406e83e1056e204a1f0c3e10ee11996332877487c31e4406e87cb0fca0f84438887510a620ac15587fd13a32cdc44e47cb857a03721f0c7910006219c06e81650aa2165450e850914420f8206ec8750c5203743f2877118a2204c00188670f96274407182c693a31f2c3fe89d118a2204c43a882b154a21da4f1c4e31afd1f2e62888130ee21f2c6008a0d13c61eba506c0dd0fca095c5068c2f162621da617c9d10a96283406e87e50ee23144409800310ce31ec43884e302d22534625827f18c9300606e82a70fc927463b88c511026000c43380dd0fca1f2c4e887af13c6038c43b8af1054e1ff24e8ca0d01ba1f9443a87cb13a221c42bf88ed0c5e21dc30587fd04aa2c4e13f832493a303743f2877118a2204c001886710ea18a40b485511912274443b8677188215d4288820906720cfc1f980750b7e2ada4e8c55101ba1f940b48199141a30bc12a827f13a22ea2506c77118a2204c001886701ba1f9450687af180206246b14a0d90ea1f2c62888130ee22834623887711da21c4302817d0006219c10f853718de18bc19c854f0aea2c4c2884c0181ba1f94623887718022d8612a8b60988f283406e87e510ea1f2c6398c870f5e30bc438825504fe15fc6238a52990f314440980dd0fca1dc400188670f96038c4f14c2f81ba30bc3f24c7398a2204c06e87e50ee2000c43387cb1ac6030c4f181890f5d283643a87cb141a21c45cc8c7298f721d447687ca941b2834639c1910f5d28363b88c511026000c43380dd0fca1f2c10f8a0d10ee0bfc5dcc0e3156528362a1817d01ba1f943b88c511026000c43388750326358c6378a0d06722ee448d89e098df314440987cb043e1dc41ae884498bf278443b4c5181ba1f941598790989f095413e82749897153c4744c41925a21d24b0c4eb0316258261bc45d10a930be48987ae9847064c09a4c0190ea03743f287cb02d223b44384bfb8afe053c297895a97e7096c1924bef981e22ca58dc45d0c6903763e580dd0f5e1dc458d881312c61ff415087909637050c429882b0e9e087c17f8a89031e09b458780cb119707f40d240dd90ea1f2c06e8c1110e103763b888750f960094429882b0e9e063c06e88770c0a27844968bd90b061bbc21e84430f22273464681df0ffa0e5c150881281bb15443b887cb10ea18a4429882b0e9e2c6c409805115161ff43c88bef015226fc06e88ca937f15442c384e5191226fc28340dd85d603746124bef972a099c13685e5049a04dc0a6862f0d0e32242ba8d751ad12c6e2a88281048222bc58d822f00f208fc0094b1b850209042a88b1a97db08042d74bdf9836333a52bc54309c6295a465c377199e12344e244138672232c209842497af16d432c4bb9860e104a59ac4e3117d2c862c888da93c72acc4d249b78b6a195a4b5c19112d521d643a89e3136e1f924f1cb3510ea2c84409405793c6015a5d6cbb908412eae30c84e90b62)) (q (ReplayFast.packedGroup 6 0x17642780e1107e012c02e885709c61514299851e80bb01743d48b3f0fee0abc3c543098a7a052c18440278cc619bc01345338b1a2462184c63d0aea0c2228fc05d01c220fc025826109c611bc419833912320cdc4a8859f0c360ffc0178b7702e511be2ce888688331b3c42743378022003c383405d8096038441f807700ba11bc009405d8096038441f854d004a017456e86030c2206443fb825b069e10dc20c8943043213a438383371a7914762f886190c36015a20cc34f0a4d0176070883f00ba213c08e80e1107e012c03b43d982ca25fa070c41900260f643d4804b0a96147443185b50cd2224428f8901101a19a407082948a3f19a42da8be08a3b1064009802504c20ab4582851d101a2b7430887f70ed6000c42782af13aa231c01880c68a3b009402583d90f52106400982ad0a960f241e38b7b0a3a215c29d835f063e0c8c4ea884e8a3b090444c8d1f1b0e333a20cc0250962106431f80270a070ab456e861105461fda24cc4e3074d10661ec87a910c61e2c20c846f901a1126224876a8833012c2a5824105760a8443f885f0fee0f862ba8892866714ec19943d987920f1c3b583978a8201241b14377855a218a199c32306bd0476114880c80970f2c1e483c7066617a426c885706ee218c0258013023a20fc29a835f072e217c25c845d0a550e5e18f83cb078e12e422e8467109e0ff413b411d8096004c1e583c7023a213c1cb885f08ce12e21cbc33309b2215c2f484d7127e238a08ec33309b2215c2f084d71afe15d42c8862f10bd012e19984d910ae0984025854f072e0ddc431804b023a1daa0cdc76b101a000c427404b86660ddc43184e10bd220840348749079a0f241e3802506a220fc29a86bf109e099428e8267152634e41b1801f0cfa066c346804a86ef009419985e115b90cce012833310ae14bc107433386661ea42a88025041e14d441f83770c7e0ab4130876b071220341ec802686ef1544130886307c21dac1bb884f023b000c08e880c87c3004c3b58449101a218c335801316ae11745af878b10be0a8423387f7109e229c19c8d7087b3000c1cbc377109d0e2615d878a86ef0ddc19c843910810dde19c843912760ff446c8b8713590cce0128537041d0a56427822980061daa107c3c9079a145a0f4caf7134211a45e641e782062bdc59382ff114a079c31a8631097e268455686090752063c39141e782062c9c57b82ff114a07d423484610e5a0e340c786d303bb33a411341d988c211a40818af7164e2e542ac81dd0fe21eec39681d9178a1ffc09b855112e90776012860b049622744498adb00f507665ca822082030f6423484be80db186c30c8ccf132d009e012801300da1d8c40d8af5004e20644038741101a2e543c1848f03ce02a405881e904ca04dc10787ef093218440fd82c30f7a050c0a7813d0f4220545e08101045213945aa41018202201c3a0843b12a219fc19c8291101607640ee83db12f908a666789c4841f01b40138b23103107a6013806d165620620f3c02700da20643c1826704960abc3f740dd899230b2036c0dd0f3203743c2801300da009c08180dd0f2e068c3c08d3b0113040c17f88a503ea1d1457b8b2701110376009806d02062bdc593802701ba220c41b81e70e8a229417f81f5011302241cb41e7804e037403688830026040c0d18cfc81bb037414a806d01ba20ec009810315ee2c9c545846e81bb004c036810315ee2c9c0d180dd0e8a229417f81f5072e02240edc2af0fe1037616183330025022608182ff04462bdc593898d01622f72036c013004e1d943bb87350ed61de44d38d8c804f009c03680890ef203743ae876b0e6a1d9400989a702130aac3b040dd8ed61cd43b28013004a03744f082ff08c211a425a8105139a2f645d740dd8ed61cd43b280130123278423084690e8a329a044c06d0006022435d886e8113004c012806d02060bfc45281f5004e18a40448313062a0df41c383891076252466d89e105ae24b43f883fd049211746bd89a5044630440f087a3147a09b42a880a9138a2884660880e8113004c036810315ee2c9c17f88a503ea022416b851317910226009806d02062bdc59381db0112004c0368103164e2bdc17f88a503ea2f22044c01300da040c57b8b27114a009c16881db0a3d01b601386290cee206c57a880d0026201c3b186050e821bcc3de862901d21e845ca89e1125a11841d8857500da04dc57d88d700f6156460a88151116154427785a101220fca03dcbf50e4501b657d8b16804f18a433b87830f321aec3c280130eb227843c58abb0e6e1d1422e8217114a0b542898b9512ca26343be879301522f0c03d8bcb138a1dec19c833f07e613ba009c01310e20f843d780dd03ae1e4458182ab0fca2cfc3fe4013802603742ca854311b6331c47e401387c21ebc01388450ee2012406880130fca0f843d7806d03021dc4429882b0e9e079c6ad881280271dc400980dd01120ac40f488750c52204c5dc86768113009c42283e10f5e2e143b8406d804e21141f087af0ee2012406e806d0fca0ac415e8089102501b61f087af004e21143b880490a6e06a429c80dd03ae214c415874f12d202ac63f86b701a2021c0b6806d043a04220b6c0870da22c3c114402783d210d41fe83e10f5e009c438816d063e239c0a587e513d61f2a0b6c02710e2) (q (ReplayFast.packedGroup 6 0x230a036c06d0562062c1bdc2bb0efd0ac60c5861d0562092c15d87808563062c01782bb052b1e3c5498758831701b430e818b052a1e843eb87ef12c61ef41618782852b062c017806d1136187436785fd0fc61d3441387fb0f5a092c44e82d3114e258c2b0418b8bde2d52036c89b005e0b043c786cf161900be30d86190bde333c15882950c32186c667861d026e00bc0c5828300da1e7c44e879c8507057c1c8406d8c32186c66785f10316122c21280a9026e226c30e8273050601b413687d515e22bca141c6190c36333c2f8818b09161094139802f052a0aec15c82828317186430d8ccf005e00443fc87a503160ad454b402f8c3618642f8802f001e122c2124337952a0cce008800f0ff10a5630c861b199e17bc14a82b18c6e143a14ac16b02b605a430c83d30c32186c66785f1084a2ecc3c3418b8c32186c66785ef09e223c428385510576186430d8ccf080617c42f782610b22143c0c58425057200bc141c96d02e5083e0088cb283171864642412f895626da08ec45108a5038622b84590bf501c62a8840c80d31d7400187bc80bb09541418c490cd6090453182b114160ad414e807901261d2c3cb84671329012e034884f023a01740258ae50fbd0176038885700d2213c1e483c700ba0ccc41f407189c6017441f80e10fbe150c038883f01c21f7c034884f0a1a29dc0188c4f023901c60b886ba80df00c4489405d80ba140c3b58069109e000c1f6880c80d30e141c1837b00e201bc034812f004a17f43ef886301c629ba097c3c9078e04bc42b818b107e038429d87df0c960c7c1af418b8316083c31684350bea107c2fb85ef00960a54274834f0a920cdc4fd8d3c841f062c0978857041e0ab621a8269069e24c44fe802883170ab418f812f10ae062c3ef83cb0f520f3629e8d828797012c02e885f07960f3462a83a710c5062e156812f10ae062c35b852d0a7a14ec29787a9107e1afc5ab845d0f16030c4e046bf86760ffc18d80290b62284a35bc2ad063e04bc42b805d10be0f2c1e683c9078e083c62a835f10c612bc41f468d8a92253a156c2ad107e038431642ad855a012c316c64b0fbd0ab61568863095f15242da894e825f12bc3ef80e1107e1b5c25787df025e038441f83390096151427185070aea017442f862d0c0622fa097c0e1107e012c419812f0e0e038441f8339009620cc02e885f02d605bc01787a90f8a209422e89e8895f12bc325c18b07960f1c25c845d0f16030c4e244af87920f1c18f8339068620fc15688630c960d7c19c883f0a6a12ba325c2590e0d062e0c5864b0cd2218a257c3fd1146138c5ef41b98a9206e21bbc2310ba90dce02a807883730fac21c84a7069e24c401483728317062c0dc84ab055a218a19bc44b08a2107a156c05d055906e62fe84ab10c5062e1e483c7086610641bb868d107e03843ef86b70d7e0cdc1ff8473099e353420f8421063e271c1af80e10fbe057c29684af0a6a1ea40c581b88d7f01740c385038a06218a35dc15f0e0d1ade21984190c96218c35b8187066d1ade1ff847304e21082346c377086610641f583390a9e132c49d8473066d192e02e85038bfa0ab2257c5370a820dd441f437786ee17fc42b820f8a5e13641074377886610641bb83eb099611cc498833686ef10cc20c83770bfa218c0c385b5159a0cda1bbc43300ba10642248473066e061c1bb444987fa280220cc3e508fe132a1c4c3f112010dd62a2843911aa0ce4419837506e605a40b88c70852b0ff4070804b107e07561a78a828137133c04d84ca80bb0e244068449160a017424084af0832218c0cdc4ab030d01762248389101a066c2558863083211240cd84a7160a0a5402e83fd172e0c7c02b883f0a6a075202bc0570a3a162431e41d587920f1c1af419b88922c1414a838900ba012c3ef84cf0996026c0cd81d50225066e1c4819a852b0e24406844908660a52257c449090a1a32224c05d00961f7c22482b5101908a62e2865684330fac2eb405d8ed601743d4821910c6185c33185b5165a195c2cb8589095a0cda02ec05d107e0f241e383968433017441f80e10fbe0f2c1e682b5055220343fb82d30c9505e62fe864480bb140c40681790fbe08a402e41798a92140c40681790d6e213c21a863f069e0ff445d876b095e031410c87e0895f2e4c21084af09011ade281811c82f3140c406829510c610d430b834f07fa086412a88bb10e635340bc844b0052108a281c503056a1f7a346c475066d19de25586568a070094456850310c507ee30881fa833b03840ce467585e628ea338c03914d919be1c988fa80af10e402b451d887214721b8c66b06e119b62a88a1489a7120465840278ce2009a258c4b10ced125e258849687e712c41f9411589620452257c4b1095d004e2698012899b133400944d189a2004a267c4cf0025132e265801289ab135400941118222004a253c4a7002511de23b801288eb11d4009447388e6004a219c433002510de21b801287e30fc400944c7898e004a1f5c3eb0025131626280128983130400944a98952004a255c4ab0025130e261801287cb0f94009447f88fe004a243c4870025121624280128cd319a400944838906004a086c10d0025122624480128b4319d400944818902004a2cfc66f002514e63368012821f043c00944398872004a28fc5b11289) (ReplayFast.packedGroup 6 0x1814300892d17b215d42c185090b9e175c26b85a507d6145c5c4864490a71dbc421806f046621143d68537119a0ad4436863f0092279c42b484580de233415a886d0c7e05a42a88bf10482279c396c5090b9e08444eb406f902221143fd82d314aa1f24544881110a62334037854f122e09843d6872d10fd21164668853102229543e4806f0a9e245c42287ad02d221fe547882880df295403787ad10221f2457887fb108b21143c748578a22322418f8c0d041101be11988cd10a618fc0b485510a22322410483b500de0d12429c8cd0b22279c436423384661dba1aec4a9136d08ce466823302d225fc42f835d165e21ba1aec8cd046623e4436816913ce25fa119c8cd14aa1f243d6823310da164415a802f10220eec10f885710de2aec09542338f5a23342a1835d1022214c2da8acd10be08cc43f48578b6a223c2a18b4f11f9214e4378605119a138c2a1862f0aea14242e5c85711f90d7652a87c90e9a209c179835d10de214c095435d94aa1f2410f88cd14ae05f42e5835d1085172e2e588cc91e323b443448e389d216c40c88524830f12140c348cd90d229543e488cd0afe18bc30588d58ff60a9c3c748cd968221b2463c151064e13f2461c4ab0cbd22de2da822d156e01e2456c5b70b6a0bc20b0c16104fe06442a5822a877f0efc01f48a385a22cc244dc4ab0861222e2da89de909f17f44e64111822201e21d7c43b05e60ebc169888b0f1e21b423e8896875f10ec4378621052e12a41258827160e2e5463b860b0c62224c1d88ca9075d0a5e3e4824b0e9a209c13380ab160e227414b884e912f21b43c782c1112e1f8a44cc4a70995225e4488a410e9a209c15782c30ff61f2c3e44891805e2b12422c2f315121dbc42282a70fc5222e3028811125a18c41d886050bfa1d3441382f905ee021c3238ae10ab607dc34448878afe294a0c3c187038121de31182e110e121d62cd858b038121ce32f89f10cae061c46e8621038108662aa821890e312ac32d484f83ae1d3442787fb0ede040c45282ff059e0b44674807281e7007c09d87070abe2f5414580f3014219fa433c055036d218e4c982310f922a243d646518bae19442e8485f8b0e164c0e04859804a1194279824f0bda02941334335804a075c3a6882710be290442c833490bf27842788605004a075c42f878f0c920b4c15587fa90bf1814413843d0c5e1dc61d8855b0d090cd630282f705f2021c0fb8ae10ff904ae0958811033229c419a88690ee20b3416987fb10be1f244768147043e21b40d3817d16ce0aa4142485f8ee2204442cc2d30ff6213e155878e908b20443a6882710891dc64088827109e20445448b44872711d42428336866b150c19a877107d60e4c41385708ee3209c3b8884f8ae221b219ac5430e9a0b5416b8335108601243b8886d0c0a18c44968b71076215d43a78365063e23f23b8c02f0b3e0eea1c9c86d005e167c0df884e866b0fac1c984e3066a24c40e0439385ae0b542a1874d104e0e4c21d884f0ee221b2095c8110e9a209c0cc852d0a6e150464e884309c60cd409583eb109e21b442f81c1087629c42b882d505ae1dc65b8892d0d32140c6ab877110b1217e29b85411262210a427c02f0b3e2b1428f8475038104ae29b8199193a138c2a088430a5a213c436859111c623f419e812b0fc6215e48b8c9482572d0c27188e3033209840b9812b102d213e0cc8c9d0a6e20443a68827109e1f8c429885690b31f8c42bc11f0f91214e302857105aa0b5c5e585031019213e5388089114a040c17f8bcb05aa0b5c3fe484596e2355c34c462589c616c4644893b0b0e18942b9812d192921066448858907f0ffc2398884907b0ce446c893b08fe11cc63541b987fa0d3c0dc8a8284672adc119807890570b043f6482184aa17ea0eac3fd03a916a619683c78dc2114a1c8c5cb10dd0dee34084508103020434d406d8a0e0c7c208402f80da00bc44d861d06f60f1c1c8815f02b605742d487ef0f7a1f5c4b187a08b531b3c3f187fb0b521eb21e3c89b06f601b409b802f0c3a05c441086cf078e1f8a410c7ef113a1f5a1c8c6190c360dec1c88336902701d42df85d28e5b1cb436787e28e5b05a436787ac8097012c39640918096024203dc04b00f505b6025816c8ccb012c332480f80962742182c04b060920360258b5a8ffb012c5e147f780962552202c04b08091f960258ac68fbf012c4b245138096144a3e5c04b15150a5e025829686b3012c1ac47c5809628923d7c04b121d1ea60258a5a8f23012c533478b80962af23b8c04b1ad11db602588968ed7012c6b5474f8096359a3a5c04b175d1d260258d0e8e47012c58740f1809603c2039c04b00e51c1e0258cea89b7012c26d4705809632ea37ac04b134d1bce0258a168de3012c63a46ef8096320236bc04b18b51b4e0258bce8d77012c5e046b780962e721d7c04b075d1a8e02586a28d37012c56f469980962b02344c04b11991a1602587228d07012c378438d80960e3233dc04b0cf5192e02586828c6f012c382462d80961bd2281c04b0d111166025869a88af012c34c445380961bba228c04b0d090e8602583a0881b012c4dc43ed8096255a1e5c04b116d0f263ac80b50f1d0e0e07b80d086f70ad41bd82bb0c3a01b409b8382878f22743fd438587ca13521c1c2650563092c3c0418b8322)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bd630a80690dea255c3e8879b0aa21f244968575138217bc571850693af15441ff8c3d137e333a4e0c61504b601a43e486f512ae1f444f0845d138227561fe84331ac127063de838f0dea18543ae806912ae1f4449689e108ba1efc3be86050f9213c412d802508c226343b880a90c8a126c1fe891514ba10924abc2af0ef919c65ca8671049a2f6a37ac7d300d21f2430a879b0aa21bd4273815b16ea0ffc42046f5871e01a43e4879b0eba1bd43f087bc8deb1544278826102d628841a18511151a0b2a33fc26517fa2efc126824f00462e0230ac61500d21f2230ac75d12ae0e3c3dd87bd0f7e1cec37a89c1113a05040f882cd05a61f4c30b86630cee196c254808e83e32c1c1258267015602c4145861505f20bdc07f86bb0cfe07c24e0c9570dea12043dd838f0f7a1f344e087cd0f76092c01287bf0e76099c44e85610a561f4a4e0c02f059a0b4c3e986630cee196c25489c08deb255c1c787bb0f7a1efc39d81030dea0bfc3e98b0705f20b3416786170e7601cc0138a7b1925255e1c787bb04961e6c3df873b0fa2182c4ab87c313ae099409b82670c6202a422e841313aa1f324ebc7c30f76275c3e68a2f11b1275e3df880e93ab09940a082670c620f142348461139218b24abc7bb0c1618bc2ba889d0496099c3df873b0c62117405580b101521e6c4ea86650f9a19e44ab81170e19275601286310c5e15d409b879b0f7e1cec4b684610f9a19e44bf811909c21dc429a8518871f1ef43df87b900d2275c3e8875d13aa17f430289e1125a0ec41c787bb05a6273432388a5087a156c34149eb83ea012411285dd07d9275603487c90f7227543e949d7963e1ee24eac0e30ef9238e27388e293a319a443849cf8cd22f5a4e0c58d1a6126e623c861b07fe218249ec479127926b62408860932f14e44cb49a78b42265e088830a932b10cc26a49518616043c1644865850227e443289ce81c3038422d46ff92a21bfa147cb1f0f2d0a261f584cc83e307c414485e5051d262e3f186cf0fd907ee12582d30c2217f437a864903f603c24bec6cf108525e64ab87da92eb2dbc136496f850a2d9a4b6c6310a7611a4317857712022164369496586a2226e21983fd1135104e2a9841292af05ac1a18a1a92ab10cc213472f8e5e1eba4a2c46706091bc644e88a3027a1a0449886f0928727c432d49318446086c228490f88720fac26a490787ca1342093c3eb0b9903a60748782819f033c14e8aee819f049c3f7407f89c6142203ec07d00fe12f2040c0cd0102033a480c95b0aee09945fe8b9b009523ee0a7857f153123e6140819118cd0d161f28344905723e4013882a91f30aec40d88f9091e262a47cc2c10fda0b0c3e98b5f10fa053c157889d1009238e2a988e882c708c40b14889911222dc3bc800310de2d840618798916f206c450c2b30f31225e4fc8a0300f1223e0b48c8890e7120c3cc485f8b0215e442f48638a96238a42fc13f0ed908de31b82368047008c010826c8e5f34e46cb43059a722a7431889ef0c6a247430383ad04ca0c1403d46c9829e2ff233bc4810c790cd612e872e83871184344412b8ff6070c095428b84960a2c17b82f9113a229c5ca81f102361c8c00f8680825701bc3f1874d104e04ac47d806f0fc61d34413876f165e1f2c3e4833510ea222c3d643358b6a01bc3f1824b066a2b3443a433580de1f8c45b8543199504ae03787e30cee04ac43785b5066a258c3e4887309521b2442f861f07ca070242fc8750e311b262da8bd70a620b341f88a8910c61f2443a85d2866b1eb41d385ef0ede2cb4597887500a104ae33b886d0c1601bc3f182f3004a04ac16987ad0c8e169419a818b11e21f2233bc6290cee21bc26988968cef16d430b8676875f19641f889f0852f0fc403c41d98b661c620e1c06f0fc61fec125874d104e07641338aff113a22cc59f813b18ee182c4758893076203cc1c584430b0a2f5438f86c9038507663fd87ad052e0764421876f00de1f8c3d6829710d2288c3e4874d104e217c3328c1503cd0766434876f0aaa01bc3f187fb14461f2411c889d075e21d42eb821907ae0f8c08184bf03820764447429780de1f8c11888a10ede23e43e48595052e086247dc6f510dd23e603787e30e9a209c3e548a18462210c29a876f00de1f8c1258267108615443a688270f961f241d785950cda13bc2e7831f07ae0ed41b281c1019616cc0d1886e911f01bc3f1814f18ed217e5a1886c90a7043403c45c98956133a119cc9511f9061e167868880df01bc4378255119a061c1198aa310a612b442f81c10b9217bc32988578a0e0ed42e645c996f2204452a87c9119a01bc4378853095a217c2558cc510ae172243fcabb0edd214e5a0885290af09fc450485396f22044037886f14aa1f2443688530f5a01443b74853843e0bfc07b8a89059a196c30186231219211622e803e830f01bc43788450956061a422ca550f922de440888cd0aa217263d6830796321dba0c3c8cd0aa21eb4037886f16f2204452a87c9060e21b40c3852a860f087c17f80f715120b3432f865b0b92180c51b84d0846717d4200885f060e14220c3c4750956061a037c8cd00de0ad44368605108a1eb4119854f053a210c3b780490c6211741c1803e84672334540806f0dd623340378233108a1eb429b82b510da29543e4885306a6) (ReplayFast.packedGroup 6 0x11e1fc832706420c3c26c853b0bfe350403e814700ca087c0d38a750a2a05fc023835b03fe12f407e823704861adc3658af1038901f62ff853b07f20c84193832309b2350403e838b011a03f40828103046e090c35b86cb093a183c32482f505a6048409b814f0fa1048626c81c503c6049409085ed154e10fc1aa84b8811b0fe417c85ff0a760f6c1c584d91a82117c361808d0486190c32084bb097a10fc1aa85ed154e048c4e0408d8bfe14ec26c849f011a12ec25e8441087e0d542f68123154d117e39486990b5d0f6e62e83db05f710f425e408d81ea023425e423781fa041422c407d8bfe14ec1fc830f064208dc19184d91a820bec2bc85ff0a7613646a083f9061e0c8c190823705f6169c529813f00fa1c0c23884a101fa117c25d44a198ba35042d3850308a21c7436184a5097202361aa89c080fb17fc6a086c10e2a1284252845900fa088c08283db17c60232250c5ff01fa27041aa84bd08bf03d417c42fb8c6e192c17d87270e22088c2d7847109421a2211bc1d709e215fc47689f7139208da17dc6370c9618b439387110e0a16bc23882fb18ba1d2a1fcc4d90a7617fc6a084fd09f204dc0a3814f02a204fc0f085790b021f0c3e68103107e18dc33e83f90fa2117c20547d18fa21d6a41fc10501fa17fc6a084590fa7080417b47d18ede1d7c3ac80c316c11a46514875e8403080434847cd89b214ec27c84fd0f93078417f47c583fa060a3e1c53b09b20c3c27e814f0fb215fc41b82c10f0907fe26c8d41154e145c0ff8aa10b5e090c393849f0c6d1efe2da8ad08f771f143178cdd0bca0534132434587d60d1204ec09d07e51ee63ae87828efb056c471475d8eba1df23cdc9630ff51df615d88108ebb014c15d82c10fae0abc3f7848f14460b1440a473b87d61a1446c854f13e91c36302892d0aee15f413289e110b213cc58584528df30ff42198420833719a40cd4685887220fa00ec32d004200740694667840e004a2b0c00314811576305896c89af12d434485a718a90eb630588b909ad0ea6273825f0bf50dee27185430a190b160138890837b181c30484528353126c266405d84820172047c541152101a6017885a80a7023c3dc806900a6099c12586670f75014e02980b50eb9017612a805d1892269a029c0530f72023e03482b30ef9014e04780530fa601a416682df0f76092c01287bf0e7622742b088a6826306442a6886480a7014c3e8895700d1014e04787d300d21f24179860512f215d409888d700a61f0c03482810c5209844b981a90b42269c631895083531c3403487bf0e761df415080c10f7623ac4b6845d1091014e03482f311ae0a042aa877d054225cc3dd870d113a30c402981bd0f9905b62d08218826325e404787d30f9204c4508889d0efa1eec1508068826315d43cd862904c20b14506816d0a9e0ce46bf8511026205cc5bf84350df105b6278857513e6181401287bf0e761f0c1a883fd0eba01241bd83a90d0a161421d872103521eec0b688ef026e052463f8ccf03620fe453f850e87530eb41d4836486f70ff430280250aba156c28c86470c8a05fc0c080f5093610c4219896915d202c4055837a8353355444e416d8f7e1cec3ae80491a0a06a40bf818112d2034405880ab0d0205b2506c4e30a86236c2838137113a1eec57188be93e7150429e85370f86278c3e64979811e24b43e942c58fa209242fc825d04b61c343dd8343058a23aa4abc2bb0ef9239612d82e5169921264bc87cc8fbf15d426b438f8c2e21c2047c7c9071e023a3dec66b06e21bd608884d08ca719ac32983dd8dd6174a047c0690c2a2a1404787d107ba1f3466785930dea135c3dd46f580d2199e150877c89af227445388eb026e02a422e8a1a87bb0e8c04787d100d219ac26b893314b217bc3dd83a70f362ffc1ee46158cd6187c5f444d789b2023c3e883a30c2a188c26b461580d2023c172877d074619ac5eb84d90fa20a8426bc7bb07bb182c12580250f7e1cec133862f0aee17b4052889d11d610fc03d438f80d219ac17281ea811f01a433586170cce23942d984ad011e2a14245863c80d31d74034838f0f7a0f743dd87bf0e76185416882cf16e2355c22843dd87ba255c3e843dd850e1ef41c780030f9201a40cc8261050a00943df873b0c2a2dc46ab86fb0d321f4c26b866902062aec4d0821d13d61ff423483dd1815135e12d832502fa296462985370b4a146426b8c068c2b1efc39d82f905ee355c10e816c8c272dc435d40698c2a1ef41c7875d00d21bd43e686130f8621243e887df0fa6188c17587bf0e7600945ca82210e52305429d879b140227cc50587ab0b6a30a2505c4d90a32300c0fe82f6940705f45308190940307dc2d747df8f7e1cec0128b9504421c3c302892d13c21f7c2be846d087a32344e6872301da1a624fec3bd13f710cc5cb46138c261f44424c9570c29184e37a87cd00d21d7430a879b0f7a0e3c3df873b0aaa2e54110861313e6212417b8abb059a0b543e989cf8c46273a424c7bf042e07d4452857107d61f4c334884893e71b443ae87bd0e761c8c0ee82fe8c2700945ca82210e5230541a9852f09b219fc0a981410cfa1b0430985190b4a07dc39185af05fe24b43ef82170aea0fac2e841f7840207dc17b4613830607f430946e58cfa1b94360834b1383145c28d81ff0305)) (q (ReplayFast.packedGroup 6 0x315c6c08c130ebd024e2528777012621c4311876107c2024c438861f0c42289c1f28603094a1ddc318862f0afe014c484845d09a2197c2dc88530eb1024e25287770942070c29a835305d61d84305862f0aea04243af89f107e213c4318862f08ba15fc02989930e3219442d286550aae1fa450184d104fe024c67f4109894a1ddc0e187350eca2fec02987590cca0422252c4a5057e1d8c30b81c30b3216242cb8053144e12a423a86570b8a134407b807c8a2f100406f888c894b20c41d1c475090a066c51342bf85761d620e1c5b514b21d8415f8777094a17bc30f8621074e289c3ad84db0ee6070c2cd80530a822aaa0e1c75b0c3e188451381c30ec615041d18aab00a50e8e15b875883870e8c3ad860b0e6a1d9431785770afe014c57f86310e320f945e588a30385136e2a184bb8b26215a252ca590ec20afc3bb860b126614c445c876317ae0b3430585b50e6a1d9459687bf0eb6150c31782f90ee615f42bb857f00a61c6457f863107e208dc2308636857f29643b085b50c2e2f4c3b185b5159a0afc2c484ba857f234c1668617165a1efc3ad85430ee62a2459f8053057e1d7a250c4a1094a1dda25dc597144d12960128a34894317fc2fe87790b6a1764250876f094a1d8c1728acf09751296250876f0bfe17f43bc85b5094a0e9c3ad8b7d033619a425d8acd059a27c45138a8911ba014a25dc66911851296250876f0bfe17f43bc85ef16fa04be334812e894317f43bc80250ebe038c3ac449d82e215144b340f18eca1cd424e876103f61d7c078849f964a1dda24ec0f11b161dda106c5890b2e0cda078c605011a1cd43b28bd10c6224b43ac809100a603c4106849d05f108362fe82f5096a1922078c4690bfa0bdc17f8105096a1d2c2ad8c5481230bf43028091101a1c1417f408d811a1ddc10680530c0a1cd43b282fd0eb203c424ec2d3021103c62fe80f10c910bf630285ab05aa15c2106ca71041a1d6c1fe808d0eee2a245c589a5125a1cd43c882d7196a1d6410f8a7111da1dcc2ba86050c62117417e87690a820d943fb831f026e0a4c519420d811a1ddc49685830aea23b43b98bd90c0a18c422e8a7105e61cd43b289d70aa208343af8433083e10845e380a9049e09341368137029a32246b9876c85fb10e4442420d84fe18fc1068912811b29c4240808d150e27f4046861d0ec217f453882d30c06191c2d2864909362a1c240859f07ca174c268821705f902365388481011a11643b9445f89c6208222cc59f1589023653882f309e2167c33b85890b2e0cdc04684331371023653884810b3e19dc17985890b2e0cdc1ff808d08722ddc6a6408d8a5e1364538840305e6167c33b85750b12165c27c8337063e023449e4447828e239a106c20d1899111621e868288530ff44e943fb88ba18ec63443f98b2a014a0ffc1ff0fad0f6e2ff89aa8767167c33b4327891620c20f2c477078d078e464889119ae0c9a0e2c5a113b905760ae8052801f00440078318834b000c3b9405b9156014a01bc4eb0639005e10f82ff01fa2f2c17b8963028600240d2803907d900260a18017113a002200bc21f15762f2c17b81f90286078c0f28017076615ec02d86930d2e1d9433d86091019002601b821f05fe03f45e5814308a20f6c65e84590d9600241be86b703890f6e00c826c82cb059402943c7878e12142b743c7968e12243c643bb885226721d7c18b032210a44ff438f85a62784452836788ba1be20d4c0f703510b6621c82d886af1f9c29d87dc80af0fac44c805686ab12045cb84ab0cc622ec1b384ca866328740294327805e0eea190c19110b90bee056846b09b50b660ff87e2847708ec02941d98b660ebc0ec429f853e014a0ecc58b03b1090e630877e83ff000c3af417f847a014a09fc2b900a5049658682b90efe288c0294121861e0f1c19840cd8cee186430d833680fb01f46c982fe80fb011c26c85ff0a760d4c6a089a500fa0bfc17c822302420b34023835306a2075c06684ab02461eb40288669071d048e21988ba819b0b341118217008e0d4c0928123111221bc3f688fb14460332091c2cd09b201f402384f106a61a6447682d3019a209c46681230fc503360668803090226a437c40cd86a210cc09f83fd019a22ec26188f6827f26a441640cd87fa10cc0eb84f1135a096c45d84a7019a02a4210847f0982120c5a383990ad20a6c16c85d2824b13c43d687b708660ff447682d30f6a1e7c240859f0c3a2182090c351059a1d943ad876f011a0ff445d84ab02421de43af86990247053c65e412184fe09544b98c4d0bb50236219876e80fb14ec46340478bfe14ec023821b09b21f4a023c3f906420c8c18784d90a7617fc6a080470a2e14641aa835719f201f43608237097e05fc09084710e22192c2bc808d14a504862bf895b011b04fc0c1407d8bfe14ec1fc84d9008e145c1ab8cf906aa1464193832106460c3c6a0807d011a1b1436186c7024217b4091867d049e0494316817f01fa0414228417f85f612fa092c5790249048609083fb0c6e02942bc8b83024b294c09b8c350fa102362ff853b09b235041fc830f06460c84023851706aa01f41ab8cf90a3202342f681210d3a001c0c1407d8e0601f431b86070c1a11c425f84b901fa1c1460c4121888a10fc25c408d8246060a03ec447088212e2032c49d1721) (ReplayFast.packedGroup 6 0x1fb40a58bbf113a15fc34e46938f320cd43db86a100f7000c03d886f0de21e6219ac22710fa1a5c44188890fda1e6441d880f100a30441554227844e21bc3498799066a1bc43db42b982ba0ae2378c6f90152030c53287ec866b1e64113886f0d261544510833502b60c6c372c4331a990cd62a88799044e21bc51083350d26176437283810a191b9644487ed199e1be44ea80a90c4e25da35bc43313f6135418f8c0c844f000c40d85a10d26006c07b89a30f32000c40d83530d6e1fb405a88a7044e20143db82df0d951b5e25384d08d6f000c350c2b310351a4e03d881b0d2622843f6407b800601ea349c69711060bcc249807b90e621ba00dc01b00f62ca43f6407b80361fb444487b7134a22da01ec31f13f5006e01e86930f6e1a5c441801b0f3221bc5ca86a110361c5c5e8883b0eae19d414f8805112623ac44e846900f615dc43e857110761d5c4268101056e2f6466e804a8d4300f434b8883172a1a4c00d886f0f6e20ec3ab82f305fe229432e898d0962085c43e80b10aa207a42b8858b02ca13bc1fc833f0e5a22d41f941e997b233740f44693807a1a4c441869790561e62349c83b0eae2f44049881b05fe229410e82251aae19b419484510df611a407a89eb15a5024e5ca883b0eae089c0588093100a0a7c33ac7bb17b233741dd86d28127092c449860b11d6024c44e422784da229c0a1869c807b089c402803d10de000c34b881a844f00f4527886e807b1a8435b881b0d26089c43e8675109a19cc3db824100791b2e1208551050208bc4d3403d84da04dc4c180d30f6e00f4140872a8d8b02a437c46b78d2620ec3ab82ff0f96088c10d82f90d6e1d5c1f646b78d421322349c675109a1d5c349881b05fe0be434786a181521e6424186f88d3b0a7c402468f83ea260c06984c9008a01ca113c675109a14ec21982270d1d1a5e15087988d1f2ff4347826c844f10cc33a884d029e089c40d8693856e1e62113c83b0eae2e5423286d1029e052c29d82ff05f207d4113808b01060d94069868f863e1a3a33ac403004a20ec3ab83530cea21f40dc852f09b22e5433f814b0282054c372468f815221cc21346758a9e20f2336cbd10ccf092c305889d114e23ac04988928cbb2e5411081bd8dae320c0de46558006017a329c51b0bad19463bb800310d919063b480031085157e2af8bd4814b0294350460d804a14bc26c860c8c77052c0a0815309b214bc0128d41049e06c433e86d10e521b04051860d85ee0be4601808717f1028e5f687c50a31008e012852f182a13646a08a5311ce09b4132857d061e008c12680a303620d6433e87290d4a19fc5008a0b07b61d246a545db8c3e014a2ecc55119110ef60018758834b21a40d2881483b30ef41e0841e80a7076402941d783ae1bfa2e4c1d70f7117160eb875c8b7b1c6402945af90ea014a2d3cc2100a505860b080528b47222c029405183ae0142038c07100a5083e0eb820e87b30f64029450b8a16014a24ac49500a5166e4cc8052845b08b4029459990a2014a08fc11f00a516564ae80528b1f277c02941cb8396014a277c4ef00a508ae11580528b1719b40294571924e014a0abc15700a515be4c28052805700ac029456998f2014a2a2c97100a514c651d80528a37264c029420383ae080a27bc8ff00a507360e6805289db163c02944a583ae168a030c06100a507260e48052846b08d4029417383ae05ca123c1d7048d07460eb81d083a7075c0e941ef83de014a031c06300a505d60eb8174858f075c16342c983ae0b22250c58b00a50cae2cd80528597166402941ed83da014a0b7c16f00a508e611c8052856f0adc02942ab8556014a15ec2bd00a508160eb82ca809b119c5648205197218d44f78bcb153a012c3c584f7065618dc34784bf046e013410e81ac8087010c59c41ab8092023c0d581e10c5d0fee175899c8777160c66e81bc839713b40e5408584960eea00dc0b5136a119c4dd801b01090fa61da88fc8777099445387e5027a053441143a388661722192c67500a5071e0e3805281731aa405c42c386220c5428d42bf80de1f8a15ccb5d00a508f642588d910d9015e24083fd00ad070e0888bf706e2131c32940af81e21d8a02fc05f057e1d8a02fc0f10ef202bc3b082eb164a185c33186590b66017c3b9889119c61d6202fc0f10ef20bac32c85a514b2096c17984a100be14bc26c87690a3205f4192828504620bb42aa85bd026e219a057cb250ebe092c04687350eca070c3b782670eb202bc05b86f104530b0c02941c3964a1d7c3ac848f01e222743bc866305862d7c32e8052835f129c267413182620eea059c4a7016502362cf81af0ef202343b181c3056a1d7c15c805311221dcc1518a230ec1070e2448758835f0e8c0d785970b12289c25481c30b3e132c30b8ac50ee6017c21b87688387165c2c48a270952185c2cf8228835f167c4794115895621c421b866682130bfc10b83fa81e714bc023809f829e19fa049c46901e5017e02f87770126070c15f8763008e2b9a02fc0930e6a1d9402f82eb013d017e04981c30e6a1d94084857f00a6017c04fc7610eb228c43b780e30aba1d7a02fc0930942070c29a835309b213c4311825b18a6196c2d285b90b6614640be827b00f212b44c98a2707d208f402f8557050206bc04f82ab0229042629a88930ec2))) (q (q (ReplayFast.packedGroup 6 0x117421e89cd05a61e042198d4501c106ee018802f09a61162070c3fd0df22f9c08e40198f0600c43c787850e6e03840dd81d708ba09144c8820500321dea122c783002a17fc3c2873717b22f44318891d0c6a1784132858303c218dc17b82ff040208da102c55100621e3c1ca839f09ca176449d8497026e105444e82650f02092446241d781c21e0c3c282c50f2e2f640eb87588033087c00c41d79632079a0e1c03111b21e3a0ddc0e10f0600c43c780150f0a1cdc29685350f120ce449d8759172a040c17c82ff131a02c40f4879713220b12070c2610062038410241ad826e17620bac6f30223063c22840e189a60b1200cc6b50031018e3318676802b1e0c018878f01c21dfc0888063002a050c0a7877b0f26151c271894d0e6500563bf80310f1e1e1439b889d04ca09b43c082490bd2093412780a902ea1e5c30e81ad004e29643cc81bb0c7a19dc642808907ce1a9400a831a83771e4c018878f0aea165c2c484ff0f1a0c7c0eb41ad8efe22743c081750f2e1874132824900622cd43c7417584ca1794608862f0f2615d42718543192e236a065c31f12a9018e070877f019622743c0816302ea1e4c070877f019622743c0811100621e3c314826504da179448e80a90c5e11742cc857500c61084212831f17fa14f429d877b0f1208e41b4836f08721eac25840638bca18bc2ba891d08ba00c43c787850e6e0ffc18d878d002a0d0403181b1078606f41f2417581c21dfc065889d0f020444018878f09c634ec3cb826504da09242f2891d015218bc22e8cc10aea17ec2d3831a82c734ec3cb40cb81961dec09b878301c21dfc3c28737044e1e4c3ac81750f02058c3cc83a70bde09cc3cb865d101d05d63c287370eb22e54232872902a6050469d8797182a19740ba879905d6273a0bac0250c0a0bf449689e10b5a06ec1d040cb826e03843bf8199044e207a00cc1430ce622cc4d281ad0032093c06586a4822303843bf81c30ef609143c080310f1e1e1439b8111026e05d469d815d0f2e1e4c132826d0a7a19fc29f8bfd123a02a4480831f08ba25520bac111025a1e0c070877f03861dec122878104be13ac018878f02ea2a242a18625059a19bc107862712b104463c180e10efe070c3bd82450f02044454482cd032625ba088c0e10efe070c3bd82450f02097c2758110848b258c59f889d0f2604dc113c3f911b507ee0b181fa8387152c3c180e10efe21e42d284eb14e625843cc800d004a00c43c787850e6e0ff43ac81630f02166c51c879701221dac4f08605037710f432241638c220b4c14540e181c2070c58f40e181c206ec3cb81c302c61e0a0e1c0e104fe070c3bd41c982061d620e1c78315120b340e182a911a61e041698798838703843c18a890eb20b341378797058e2c644e78799125a23b42ba88db0f2506ee13f877a8223072461140e18f0604443bd80e1051e058e15287810f0a2a943cc88930aea2bfc08f85b50f2630540b182f7044a06ec1df866913e20fc42de41bb8c1618c444983b111462f4453741638f0a2a943cc860b0c62224c1d88aff0e6e0b3416883bf17a22f2c34440e182221dec3c18a89059a095413d82550f0604443bd80e1043e00c43c7817d0326047413a82c7026e069c29e85410f2624bc4f18788823b03143f08c4c81c3095c10f82a90f2e2a24166827b02fa064c070853d0a821e4c3c484e3093a1cca070c25700621e3c55581a70f2604dc27185430a1a210413a8ae3083a105c08e80e082230444154879704ae05841fd879902c623b43c9411180621e3c0b0854b058e18a412a899d0322218c45689910a4a14a4216826880bb2d8c3bf4031844e070c3cb81110ef60904018854b11f2064403b82810f021d646228789100206d402c81bb00ba16841f085d680bb04dc0e1879708ce30e4376805d0efd044619a877f0062089c349879309c6091408887990b6a19ac26d86968223091401882f303861e5c36c8195019e100c1438a3113c2044442242458062150c0e18797059a0b943cc86050bfa191c2d282df13f21e041228893146215d42d085ce8d2f2f5c4ed86210f191a4e11383350efe2d8c29e81c315561e5a30ac1470afe281a1dfc6690b6a2f5c4ed86210f1a0cac1f285bc809b14f4001804c866b0cd40a18759000602d43c188a7077b0a7c3c0433582f61d620e1c1c3077a0a8c3c14273804e0b2c59641c38f020cd41de82b50f0504c60988320806300c411340c98472086202ec1690f2500c601882f30d2e033c3bf403180621a4c449879680631a5c3bf86930f2e2d8c2bf87930062313c0af81c280631a5c3bf86930f2e2d8c2bf8793053a15d402e860504e60324054840300621d6428885510a9e18c43bd878908ba0efa0e1c1710e6501763cc805d0d261e5c34b877f053a28c43c040fb81f61a2202ec6970efe2d8c34b877f0d261e5c13e861505ca01743bd86cd0f261bac29c830b134e070c1b8859309521e3202ec2e504fa017234bc6930f2e1e1439b872f06491a4e1518781056a0cd6507877e844f0ef43c1409382de0574399407b8c62247431a86070e0e099200dc01b0d2e220c03d810310361e6411387b701260acc3f64227803601ec3cc810310361a5c441883b0eae22243f682b7010a0a84402409397a2024a03dc6971106089c43e83350f6e14f403d881b0d26) (ReplayFast.packedGroup 6 0x117403d877f0eb200f4212831f12261dec2a0804903560d941b084b3069a145462a403d815200f4273815f122e143c2968551063e1dec0248983096e0d9203dc7850e6e144c3ac4063808e2f44018878f00c618c422e807b0c46188430f81d70f02333c1d6877e80f700c43c783fd00f61dfc04f803d183e109204fc259126901ee01887850e6e01ec3c0889d03be229c042814d027a2faa03dc01517ee19ac018878f07fa0b841d48a2d0cb6074425688e480c7005433585830aea1e14301860b0c561e04170829d0cb61dfc24d807b09721dec1eb87ce808f2f4400a87850e6e224c3c08759053a1dfc5ca87ba803b00c43c7833917a21e1439b8759003a1dfc021cb95176a19d200ec0310f1e0054179801d007a313c06781710c160c6c48d8630807b00c46a7878e803b057c14983e1019d00662fe8015139a0ad43cb401580321e4c01e879900c623b43cb8015008e17fc00e8649124618443c082a911621dfa00ec03d0f32007402180f700321e4c03188ed0f2e167c01884d30f1e126c21984ce808f00743c180190f2600f43cc806311da1e5c00a80310f1e0b4c3c0861d008e1dfc65685750765011e3c180190f2600f43cc806311da1e5c16982a90f01010e018878300321e4c01e879900c623b43cb80150a5e1cdc17c82d30f0201f4154809f0efd00763c1803d0f32018c00c8793002a136429780310e6e011c3ac8103008600743d980c70436088c3a280cb87960342063c78315761d6200ec7830eb2040c03180190f26005402380310b02031c00e87c911cd031e00c879300c615e42c0873700621e0c00a803d0f321d6408180f309b217fc3c286df0dc619ec354860f068d010e081804709b214bc0a38ab9043e111c5c680430b0200743708698807b018c00c87930f0600c43c7803d018e263c3cb81290aea032c4c885b30eb2040c084412980621e3c3c180190f26018c0638015008e1e2426c852f09f20c7c21a80310f1e0ff40dd8422818f00f403180190f260054018878f131e04a201ec45d018e032c01e412981c21e5a01ec12908ba00643c9801509b214bc018878f007a13e2094c06300321e4c00a84d90a5e1e0c0188785008e13ec27c815107560cb42d486e10e1e2f6423840e1913610cc1aa8350818f110421d845d0196031c3178796818f198c06340cb80c600643c985750afe20c43cb40c791e61624094406380321e4c00a85ff0f0600c43c7878500c6031c0658797054a30543c088930c1615d42be863108ba1a0c21e843b15ae1e64334819701ee0be417f82cd042e28b43c683e50ba6169407041978cd200c41d1878e81c30f6c1a4889a81972c7c03140c780c60a3c3ac8785019600643c9878300c6031c31581bd0d4e00c4130801509b217fc0818346818f018c063862e8197018c31880c78c160a943c040638efe018c06387370f0a00643c9865d0eb1031e00c87930efe018c60a80e1002a136429780310f0a031c06584f90c6a058e1d5868281971dfc0708063018e00643c98783182a005426c852f0bfe00c43c2857d0d0618b431b89e100f61b1c36a8727004618340a080a2818f031c00c8793002a13642ff80310f1e1824318845d087e17b413180cb11cd018e3bf80310f1e1e5c3c187850e6e0b2c69d80270f0207ec3cc89031062018c4c88a2d059a072417c40e18152229c3c08163018f1d6400a80190f261e0c3c2826d04ce305431d8737049e1194368860d0d320bf4038c7230c71006600c83f901c202a400c878300621e3c00a85ff018e1e6410e85a7032e1dfc5ac811d04aa143c28484950eb20c7c19c841d083614b43c48aed0f020b4c03886110c92126c3bd8049130e260c1b280f707ae1332122c92d0c0a191c427843d0ee1065e10e879901c202a400c8783006213c400a85ff0f0a1cdc0fd87811a761e5c496860513c209b409b81970a1215443bd421d8f32038405480190f0600c43c784f1002a17fc3c2873709ca139c08e877f03f604cc3c08d3b0f2e24b430289e1032e1dec2c5841b16e5065e1d88ba70e1e1c842c2838b0ab611b43238bcb0d31031e07080a900321e0c018878f018e17d427284e7023a1dfc39987590266227c4c68432826711744ec8990818f00c43c785a7018e2d6408e8255092a15144cd40e180321e0c018878f09e200542ff873701c21dec29b81330efe2d64152878104aa1d641478b0716e22bfc449860b0a0615d431887250762065c287831f06721e2402483650b0a1d3c25985590ab619146678c1b0f31065e00c81330efe00c43c782a50f020a3c305863108ba17d42738a9b084904ce3c180e10ef61e1439b81330f021d6409dc89d029204ec57f8b070c2504ce3c180e10ef604cc5b887588267038410e82cd04b609843c1877b00621e3c00a87850e6e1d641428d570d321e643118bf302660a6c1fe8be70732065c2dc8a4c843b1cdc3c2878301c21dec00c82f905ee08741128759040b03e43fe40e180320594018878f07f215442c5850906860e0200cc78301c200640ddc0a9131a1d6200cc0190efe1e0c07089130ef62c643ac40e183761e5c00c877f002a038408ac0310f1e1e640eb8669113610cc1a883eb022a1cea0ebc0310f1e17bc30186210c3e18bc667878d0aea143c0b8828281c31e0c0dd879700321dfc018878f002a17fc3c289e10ed6)) (q (ReplayFast.packedGroup 6 0x167c448863d0aea0b2c066843701650336267809b022502ce00c843302aa02640a78a9912fa202a04cc98b0fad01be02b84750c360b0415480b280af03340988099040e0454106806f0902167c0928057032a08c40738284832b09ec0ca807881cf02641608112819b167c08a820d00de120433b85f1019a039c02b859f022a083403780cd07ca175c24085d30a4219dc30e8125115a09ec13886f88263167c08a820d00de120406683e5132901be037812985820052037c59f022a065c08a813101c200642b0859f00de0cdc1f2805702521e842a582310bad04a608a813101c200642b087d702aa052c0948265045234ec158406f8b3e1864037863c8263015c08a859f112216442718543090a12041c98131171d015e2cf8057112201be244801480af167c0d0806f0872015a037c1bb01c200642cf806f0ac22c320e1c15110bd06ee0dd85890b3e04540d08395019a167c0e480c91a76070a0e4c0e1003205542cf8129020e1f8c15783c9170506ee0d083eb01c204542cf83370b2e08242aa81bb02fe070a094c01902aa158409487d68387038400c81550b3e041c2b087ef0fae2cfc3d041bb8a3a19da0d0c1150b3e06ec19b83930b2e06840cb86770be2070c073c4330df20e140738bac8387045407081bb066e165c2cf81a1032e0f941048557058210cc0e441a18b3e0454070801903760cdc2cb83e50412155c201856102aa06843eb85970b3e0e4c16083e50392070c21584d08387167c07082c1038507261f2859701c20e4c2cf8385038708c440981128377038400c859f072a16240668155032e15840d081ad961a1f5a0d0c129033708a400a4197820e05fe15780148253053c0944155902a1584434413d828e2aa2098c59f07d6152428f412982f60232092c5f30c79045615d801481c312ac08a80e10b3e1ef41c48910822b066c23a8629078d043e3d080030f59038625586170b3e03841f8894281c3185c4e8859f033627c403a80e1021e134442982eb0b3e066c08788f30a2e233a070c0e100060232070c6170b3e26dc17580e1020d043e23a848515290426320880a820f04ac40840e38e6a1d94397877680cf041c03382dc81af1f5c64f8818818f03a43d040c381860052052c89b0031027e1fe870081270ce434282b880f7005415987a11a2a0b043da807b0f5a030c0498019071e1d6a049c07b0f5a038c00a407b80f61e84040c2b3002901ee001875a80c70d7400c40478542005201ec2b7002900c61408130803f120c00a401b821e005200cc01b0ef100560188781003e1e6400c8793002a0a8c14f88ed0f2d00c600c8793002a0bcc01881250f2d00c639b878500321e4c00f87990052005447681a0805317f4125870c803f0054172802900321e4c00f877b0a7a00543358bd70cb213642d280310bfe14645a4877e806300643c980150cd62f5c51681eb0f1a007c3bd80310f1e207c55f8575064e1e5c366889d077900a600a866b145a07ac3c6801f0ef600c43c783fd0bde00a42da868d0f121bac1db875912d202a4212883907a100a630b87970c461e0400a866b145a07ac3c6801f0ef600643c980310f1e1b3419580290aae05fc1168078805300a466a81a0803f005433580310f1e00f400f80630f1228b40f580470f1900f600a866b0b6a2b340c8803c803f005400f878105461e5c14f80190f2600545fd829d0efd007e00c8793002a007c511877f056a287c3cb406385ca0052023c555086a00a41f1891f06e60de200fc01f002a00643c987850e6e2d8c09f877f0aba1e5a01ec0150482152c1dc890b0f19007e255801f002a0b9400c83710ea6265c311828104fa1e043bf881f1139007e3758014803300c43c7801505e600643cb801f07a62c34162877e803f00643cb801f002a0ad4151877f0f02258c125877b035a099200fc0190f2e04fc00a401d913a23ac3f281df029a04f434180d70d0d006601e801f003a00c43c7801505e61e1439b804716c6033c5ec860b112618c42c1845d022a1a0c21e8019191a0b6c37c875901520202023c03d003e0074018878f008e1e64031833912c9018e3bf80310f1e0054031829f075a1e02031c01f003a005402387990a7218a443b82c8808f007c00e80310f1e278422e89fb13c211743bf801f003a00c43c78015008e0a7c3c086c5114d011e018878f125a15d44f08605003e0074314878505921dac571843b087a333c32284e50b4a15cc1fe82990bf500f600f801d00621e3c00a8785007a1e64496857500f61dfc023829f00c61daa03dc03d0f3224b42ba85430b96236a031c43b0a8623f43128cce80bb11fc4fd40478f02007c00e80310f1e229c47580a906cd00f6018878f007a011c30186230c42187c3178781199e1f7a023ccd1002900f600a877f03ae334200fc0310f1e00942fe85ff0efe1e6427183fd03ae208200ec01d002a0a7c3c0860b1172007400a801f008e017200fc03d0f12007427880150ef60f640d085350f02182c01887850e6e229c44e889311d6092c5e8801f0762018c20686790bda046428c80a50ab6192a031c01f1126182c00380a102aa157c35e86d2808f1e1439b80470cda1e02023c01d053e005201ec01d012600c43c78b090aea2c6c0e1401d803a2f445ec8785008e160c22986e70aea00c43c783fd0f12018c3cc860513c2) (q (ReplayFast.packedGroup 6 0x6c433e869512620bfc17b8105046e07e455a4051806a0144083412b806a014432a8650820f000c3bb40f38bfa2622028c03508ce000c4f7830f0e6a000c4a2875e806b01441348051006a1eb409588270e9a1fec079886d002a19b415e87e281e70bcc0838145017f198c00c4051806a1eb4183812a806b00d4414876f039a0664079811700a202fc48982bd155d02fe3fd80f309e2209c3a687e30496099c05880ab0cf22272028c76f039a1fec07988270e9a1f2c02887e312260b045574035839a03cc01a891300c302fc00a403581e605ac095876f02061fec0d388270e9a1f8c12587cb05fe099c054829500c2228c17c82cf03d6210c19e803483d7066429a8551066201cc18f808318b1073609581cd042e21fa0e6c1cd01e615440a2801903d61dbc122805104d109162c9866313ca14aa0e6c14500320bac31180f309ca161c2d98573145a0734331824483d7051400c81c103d6198c122826880a30514028801884e312b400c41eb828a006417581ea8257051400c812b0c460bac4e8412b828a0064179812a84df0a9c00a425f895e00620d3c0f3034e05141c841a781e6069c3d684e3028a0e9c00c41a7908603cc27181450032097c0d385430d722e3c43685750b0e224c31a81c10ff611743e3801484bf0514114c5b50031069e2a08229034e03cc0a2801902fa295a114c0f3042e087c1fc854307d217420d3c0f3034e04dc2c988da825719a408340f3845221a413787ad01e604ac5cc886c8257051400c866311a60bac09540f390d208a413787ad028e051400c874d04be03cc44382bf0cc621b2137c22910d2051400c874d0ede014402b8663057e04ac0798a5884bf08a443481450032015c334886d17f60afa122c145003201443b742298ede051400c822910da198c69d812a845b0bac00c422990d2008c3f18221857a00520a2c22d028a21a45208023044208b44788145848a209c11680f1028a18a431f82f3045212c40448015055604aa122c82705fa08b2114c22d048a097c11482698556005212fc74d104e03c40a2825f04c7063c34c425f8e9a209c078814502eb05d417c424581e203fc17c82d30ff600541558acb01e104ce302862f0c620ec412282d70d32115c0c7870b0e3e04cc23642458c0a17f431882f9048a05d607c817484b30bf45b88d570e461a6417c41458fc605143d6822115e22352110c22d044208a20a2c22d0fc618142a881690c5e15d448b8511122605146784257896a1112116c86d045a33b2119c401032908b6169822d114a03c2116c86d05e60a1c490810684531fec16986110c6211741148941007d08a607887fb05a6209c3a682f905fa03fc07c807305ed088615287e283ef19a400c41b78a6a0d92099c37f07161612088c1110ff901c6001882700e203940018827004620bc0388113103a00941be830f0622099c13685e5026e075c29a89291a360b0c1b0835f03ee24ac37e83de82271a1421c833907d6153c1fe8ca11276044c007412f804a182c1258ada80e3009408182ff042e0054011882f0006209c18a830f06260c4431482f307fa04bc40e8071003212c466d892d13c22524124857508ba1fc447781330a5a15441b080490f4504ce2eb83d7097a0d7c24d8535122a333c47e412f8672153c46c809f127602a40994071804a040c17f8217114a0b34011882f00e2150429a84990f4501c6187831106c20d7c02483d70f4615440388c250ba2161c2c9833280e3169468d85b480470094314800300e20c443a1830f062a0e1c4138023114a040c17f821703ea3044097881d0a761a3c4948bfd09f2098c66d8adb0c560ca2097c315061e009421a80d10a5e239c68d82c309f2360c09b85a502fa15d43d185550ba206dc1eb836b174a12f2068c4350a9207541a7849b097a03441eb8a0480e3008c0818b270cb9014e09780188047304401180710496014a038c023004a304456d860b00a7005415587f0804708a460a8c1100061794126824b123a18bc2ba857d00e21a0c21d843d0442006401186690b6a146c2e983e5180a014c1994221909e0b5c00a8c1104420aac39f422185fa09b40588b9504421aec39180ec80e31794317891d049a30546088b950296054c1318ac304420e8421d843d045a006417e884f00e21a62116c5e50c5e052c2ba8c15182218fc334863b0b6a168c2ed851b0ba60f9456a4229804a30546088b95000609943ca821d0c0617843028609003208a431a8683075613e4297812e845305040a5802509ea0e846a0812e843b3054318862f0afa13cc5858682841b02d42e28014813b02742e6420993f20c041f885d6840f0fe411388fd02ba32520fdc4e702be23a20f2c4ed0b4d07162db82970389075e45c88da83a30ce449d8833041e0ffc48c8575112606543ea41c98cce1fea03fc23300fd06ee23e801483430ffc30d8820832f079400a419584b6357a0aac47b002904c60c48ba8824b0a0444b411388fe254a073c26701cb02a4070c01f0df1037e3288818819b12ac00c40b387e2043426a405780de0a8c02b84750802186c253845b01be0aec03740998fba01f43f3406f811a015c23a806f01c2167c44880b3019a10cc04c40cd80ae11d4253861b0802116c2cf80e5099d026621b801902aa02640cb85610016202a059c05708ea129c30d806f01c2) (ReplayFast.packedGroup 6 0x205429e814b00de01c40bd808880e31d04201867e80df00cc40a814b0a7a1d8c403874104ca012435a85e9049e178c0478c6d03e62c42019c03301d201c4134806f0fdd03a62788763100e1d0404480b50d6a25a40744071806601c2074cb95016a05ec54981490bd61a1c2078b15169500ce01980e881f3052c132824b0fde09b4074820d1a7500ce0138033112220540a580f9061104b61148271044903e630e8b16806700cc044802700ae122c23c8c431676233c2d884e901f220540a58265049222fa07cc5431afe0272019c02704c20664150819d102a150c590802f119206fc019819b0376083c0b9812d01f106761508057004e06643a0853d029606744548bbf1016092c2ba85490fde06ec1318a9501f2166448585b104a6082c55b82468543009c448829510290a7e060831a85370334265429982ea13e200cc1b9045a006214ac19b051f05fc51187ee849b098c14740b784da099405b824d0ed90a4e0668224852301843d2428f83762a5204dc09b00f10a2e13a8a94850b043413984d0846308c46ca4283894216f2075c1e500f100560758014821b043400a4275890e0052139c4770029030606080148217042c00a4267891a0052131c4910029096631f84b0848b18fc17842378c7e16fa00cc6610031089632b8018842f196c00c42098cb20062103c65f0031081629c801883f316ec00c41f185ce00620f5c2ef003107a6170801883cf0b9400c41e58b7200620f0c5b300310776335801883b7193c00c41cf8c4200620e6c61f003106e63118018836f097458041b19a821a8a0d3c4d90f65067e1818208831f100c2e441838a8618920bac30f0b5105b627184da827f1814323413b8a9a1afa099c4e30939046e120816c82331544447411789ca14ca088c23909dd041627281e481ff03144d940f98b122eaa07ac255133d03b609f8b3c81cf158401a408b8d9e00d2044c035102101ce2e985cd0462155a038c0e50ce5013e42980148047000c01a801500e6120c4fd8003006a01c402780e7106e1d54011833f011230743e588028113000c01a802300e6005424183fd086620d2039c071002a013c07388370eaa000c01a80230206022417f87cb0032087c40187b5131a02a44df83d5138a1f1c667407181ce013c680807102060bfc011804f01ce0be40fa88370eaa000c01a889d114604ec09b87b500e6089c2b8858b0116020c425831f036d01c602780e7002a000c01a82ab00e1039e0118003006a0b1406cc48f002901c6401806f8496039a027c04f172a040c5938bd100e226340588675000600d401184f107f201bc29680d90a6e03b409b86790a22045c5a940ed80de036429b804f172a040c5938bd100e226340588675157622940fa8bc50da2077206cc06f0a5a008c0278b9502062c9c5e88071131a02c433a820680df008c0278b9502062c9c5e88071131a02c433a80a915762294001803500de2f144d0845d01b2089c0b7815d0fb503660128b95009e01c40818b27131a02c40378265049a19f436083c50dd2008c2788bd10cea229455d8bc51342179431787710bd222740fa87a90a32060c12c89eb069501be0278b9502062c9c5e88071131a02c433a8023026e089c03785e109c2137c34086d280df013c0128b9502062c9c5e88071131a02c433a8023026e089c55d84f100de08940458679097e046428c87710c5e181c0f3406f809e00945ca8103164e2f44038898d016219d40118137044e2aec45281f5022217740cf867103ce1464303855b0c5d013e0128071000600d401184f1009e03945618267114e09b42f285e9026e075c29a806f05fe0bdc07f80f9040204cc1f6406f809e009400180350046039413385e504da04dc0eb85350c5e17a4561807103c2300c03780ff040901be001803501ca099c2f2862f04da0784561804f0d1e0be2027c003006a039400180350866009413385e50c5e15d4027826d026e229c3fa85e9000600d400f80231a8a01bc48284270842237c284833f06861c24296831b039e252c2b9817d1496064a037c003006a007c011804f114e1fd46a282670bca18bc2ba826d026e09240378d60816712a400c406f8bea105c287404f800600d400f80230872221425185f5015222541338575181d008e06c80b3116217a45c180a905e6013c0378015000600d4241814f004610cc213831f09fa239c29d81b91095013e06c80b300460054511804f03b620da027c0d9016622c41268b830162040c5938b9505f20bfc10f8223029e04144e585dd01ea1a2c02784bd0a760d6c36440b381b200543a8882f01da1ffc059810305fe0be45ca898d016207a4157887a8167000c01a8433002a000c01a848301da1ffc059817501b2046c111882f0ea2098a0bac0d90236086c111882f0ea205d208dc2f701da1ffc417875101b200540c78003006a120c3a882ff01fe1a64059c01916d2188c05982ec81db20bc3a887cb01b30054001819b01da1d44417887b034e2e5415587ff0c16092c58388a7027622744758893016219e41d8811b0522110c23680d90d621c4a0d3c0ed002a1aac0768751105e040c17f88a503ea228c674811081db008c0cd801519fa092c0cd8023106e1d5413380b101562c1c44e81410cfa07c4167874901da1aea0a2c035000604ac0464107872a19ba082c265049a))))) (q (q (q (ReplayFast.packedGroup 6 0x1843fc428d851a0a9e11087d683d707ac1034293839a0784149428d802e052c44e828984d21fba13dc01f03ee243c1f58439021a132c03c80b303ca0a0c2de832b1529092654c880a834b07dc1f5801309aa02cc13a800f066607842de414984ca09b41e684091239035e0ee854902920ee4124408581ae132a00bc1a504f621ec00b87e7105e1d441448773010a0a32151c2050036079c1408c08851b011c3ff401d9126160c2bd801c834b005c3f381a5007a2052144c815002e06943f3427b802e1f9c08a8815034b008c3b941678aca158c4a740bb819a078a003c0b303c5001600280070175042e21980cd0832112200bc01701022052022c10b00f1005e110877302ce1ec400b80451349005e11081670f620bcc3b981a5002e2c6437c416785e6005c0b38b6083eb040c452889317a20bfc0fa82d10af6160c111868882cf059c0ac8730845707ac13d421f9a1609fc5b0811d031208aa00bc0c303490026544821f0012232c00b426b87fe2a5a124c22903e206fc1084217859a1ddc32880230fd609fc07f8c2a8133033410b401584aa0052022c2f300060224081801e802b00540cd802304b61f5400a82f3000602242f9805702060be416682d3017e097410487f90452030406c882519220cec04c4015804630fc12d80230fd6005439e87d905e6000c04487d5059e2c1c449860b0c6211741d8824917a2030464888250fce0c7c19d8c150fba0d5c344804518b109261798003011217e401187eb0faa182c318845d0866227a06ac2290411005601182f3000602242fc824905f2229406080f7003e324444f88250fce0b6418f8cbf06ae00545d18d7901aa1f54305828c842308a40ee82088363092c47c880281db21ec0688819008e200c51180ec81a303440d887eb00461dda0d8c0d10362015c0ddccf501e106c617981a3804602ba09dc1a30fa903d61cd833681a304a4108884b027603d43da887b01ce1ddc06880c303750346452810310961d5406884d915d60b5c16a85fd08ae06c437b86431af908463bb80f50f6a012461a80e101cd03d607a82f705a6342207ac211109621ec13582d301ea0bd403e8ca284d7039c3bb88a501c1091606186f884230844073421382b23492108c77704de200c16980f305f2229424d80f70872007c14441bb803e270a09dc87b01ce14bc29e853b0f6a212c06181bb0eee040c21c801f084204ec21341bb85f203d616680f4827b015c09e821110da0ff423f8473048a2d1c2b6856b042620843f5413d80ae06ec3da884b027a007c43642458b42003c1f583dc8427015c3bb87b509e2007c4368a4310960846201819707d6003c109811b0421084e02b80de8423100c10885a107b9084602b87b509e207840738819010208363f5820b92c6070e0238802837706ec2d881968377015c00f886d09e220dc3aa800f08ba06ec07388190b4201bc42582450a760c8c205841107ea0fdc0e18406837707dc14981cf039a0f1a007c057001e09cc06b8c7d0376206400f80e68377015c06b877701ae015c00f886d04e615a463e887b07822d1c2b181bb04c61ed40a3853d0aea28fc040826b0fd506ee02b845d0aea09cc06b8c7d003e0912019c0330f41035e007857508ba28aa01ac0030069003e02b800f08e6035c109865081af07dc0dd800f089611cc22780570422078c06b400f837608442e385630b82003c1f581f70782015c5a389f5152e10e40e08333092506ee0fb83c10526073c0e6820c801f07dc1e0800f0b0e06ec105820d819a081c0f38336841706ec225844f04a506ee007822906a2082c0dd85870782083405281c0841b07dc225844f08e6078c044420b84e631f20ddc2290422169400783f9037620743a382a8837717fc2c383f9078214d468d827316da004454b86dd0e5d003e1e0800f0376158c1398be483770f04007820b0419003e0fb83c1001e14b4423853b14d608a40df81bb0f4d003e0fb83c1001e0a8c153829285531cbc3ee42a7801e0f042b182730e110a8e0e781cd0e11003e02b845d0aea003c12281f70aea0a8c19182bf01120a9c27d814f0b5e112c22781e2854f15d422e8ba0854715d422e8bbc848b212c43d886d0a760c8c356400f88e60f0412284a1001e0292122c0570782091425242a186a20292123c1e9042d08b64b487b48423084413e822c8423015c151821101be084e22e85750c6908461238213042229e2123c2470ac6015c1e082a1094a0a9c226844f046e117a123c5c7048d0a9e04083368547158c02b83c10b8e15d422e8473168e0cdc515824685432d8c116c0570ac6170c1e0857508ba0cdc225844f08e60a8440c8a2b042e08b431942a18c6a19420f8c1f100f1098e2aa83eb0b4223420ddc54b044a13041bb406383ee06fc03181ba84a707dc11241b58a9606440da42478b42079c18589a7098a0794103424583ee159c2b18292841b07dc149420b839e07345f241f393f20b8c18083f1046e17520f1c1e7042d06fe2f781cf039a06ee00785228367079c104419d8eb627b43af417380ae00bc0f185910a8606fc2d8809c829315241f7412785020904492403787fe0652006c25d000600d41fe800d006e008c2cd88c511da1faa070c0c301c103a612e8189001a09fc15281b304f6016403a824480e3015c40c406f8a92049a019c7630066) (ReplayFast.packedGroup 6 0x34414a8818800b13a40fc85248007000c01e8005002e2e640264005809a002c00181150eee005c0a380050032212c0f386d902fa023a026c005010601ea002c04d002e001405b853d028e05dc3f540b7809a1e74041c00b0106000a051c1bf0365020e0f38126809b001400b800b0006020c29e8c13144601344014083800a005c0058003029e020c60987b503620992041c22903ba14b429d807d0bde06fc12f83b904821e9a03ec22903ba06ca00cc229003101360dc81e90421006637580d68017002c04080028017000c00b800500161fac50f80470fa9002e5fd8a230385001608a8003800a002c0d6800b000a000c147801680170014094800b002e0014001804d033204ac06c8903017e05fc31e85750b2e162419b80190ebe1f540818b0705fe0be410d8223059a035429781a700fa032a00cccad02590016001804d0016005c00280190eee040c10b82f8803315fc00c80a306a603e420180830a5e15fc443862f0c6a0544304860708d205d45d14083818608a404140a38146030c05b876901fe2d840ac87e0816f028c29d898f186e2e8a051c089016e1902041c3fd086a1a341568422803315fc028840300320d4c04184d90a5e221c317863502a2182430384690531020e114896b0033020c01181030fba01f400c40838ebe23ec3b44005809a000c0058017103230443eb8005018629445b04005903215fc07c4003833603ac0858023017203ac08580030016040c011804d0332005c110873d0fb2006426c852f0bfe09a43ea8abb05f230545e881bd160e300c35386c3190618dc34487270106028c00280d28033000c04480230a9608a443181910a4a284c29485f5013600643ee813d06d100661a480230fb21cf4081853b020226f400c87d505f230545e88b07030d00662178018827b099c0aa833282171ddc075804d0016005c085853b0ed214bc114896a8217042c09e814108060aa439a87650cfe06f442c860b1b01050620181410ebe1da42aa821e8283256c31a862f02a611a423085e10c0e0a6209ec2a90e6a1d942ae8d808217088402840f995b20222075c00b002e08843eb808d84d2023205dc26702aa0cda04bc531054d023640c88070e821fbc305808d1139013602687a10176025a026c04d0016005c04b80eb163203e40d640eb8336013204bc05f009b013404b80c98f4202ee011807b0f39025e04b804d1032002c08189a51032008c05cc2210fd5025e02680970016005c5cc822102062c9c5cc80230fb202e43ea8b7117a230546418b0703d502e60118d78813703043f04097818e002a026c04d0eb502360de8859112501363bb8017009a14f45558220809b0134201800b002e1d7c29e814b12b615dc2be88a904da2ff45e8824f00420c3c05c862c809b1d6c3b180890016005c06f846716a21cd4026400b811a240c00582050175023600582a30016081400b8097011a03340f381e3040e073c0e68b47027a07941f286f4812f002c1028017011a15fc04b81e700f61e740a780cd040e294c1144097802e02342bf800b040a079c0668207195608a2046c03d001501be0e681f90411015623f8384802706e4123400b80ae023400580130046015407087ea80ab023400f8245012e002c0098023002e023420180eb00aa14bc0378356812f002c0098023011a03ac11082ab0aea07dc06482a1053501be1f581f7045208c202ac57f0c5e18244c78bd91a5a058c5d1401381d601543bb800b002e02340098017143e1a4202ac01701d6002c04687770026304c5fd852d0a7608a40c8886303ee1da4292843900de17d40ec84a48027026c3af8d0b04fe09541fe821f16c2042c08e818912e60334052843300f2055c02a89c7012e0db400981db16ed026e39a87651b0219943b48439034a15541f5823903ee013c0f285d4811b002c0448003011a002c044800301d6005c04d80e3055e1d7c05b86411876344205bc53b06462e8a04dc00b0112000c0758017019a0abc0fb809b1a16095413f810b184e01e432083f1196e117402784d0810b0fac04282188137000c39a87650ebe0c14231846b1a72193460a80b702821db2005c1f70016007c06684330292026a005c05703ee20643b1800b01d6005c066818d101615541f58437043a132a0c6c0890e82063210ec27304ea003c54a81e10b990636191853b0afe2dac50384dd0d5a13e40a882fa82170634115400b8016007c13d81f70215009601288070fde092c305821d1139002e0fb800a853708a42c7400b81d6005c11088d701121f5c3b1800b101615541f580c90baa128419581e5152a02cc1428078851b043c3ad4249839e073419941eb95fe1a220a4c1e503d50436195833681d703ac3d0875b0046043c070879c81d7005c075810d17320abc01180030112007c02b82450fd50436038801701d607dc086801f02920fac21c829a8293043400f857f028e092412287d6821b15fc0448cab045218544058549086e033450c40eb851a066c11080eb0fd6008c15740eb83ee005c0a48089003e0ac43af873d04d22dc43ea889315fe2c1c2ba857d0e9e0acc3ee890f07d6043407542b38a7a01241b18349014903ae07585bc856314f40a5802317fe1d9439a8caf0cfd0abe04687768557224c13487d48293100c001808d01be0524154c2210ebd05260a5814880c3)) (q (ReplayFast.packedGroup 6 0x6dc12a8b6303aa0a743e0813d032621e409a808500c905060858141029d0a0e0db81fb02661f020b9c00d02e6023612a808c82e7005c006400382e6000a13ec381000509ee22f800283af075c0014107820e000a082c1050005044e089800283f707ec00142638bb2000a113c2270005097e2148002813f027c00140938126000a12bc6cb000505be0b7800282cb0594001424f8a16000a123c5a7000505b60b6800282bb0574001423d847a000a121c321000504ce0998002847f15bc0014231875e000a115c2c50005087e5f38002843b0ea4001421986f6000a10bc77d000501a603480028243278c001400b8016048210ac3ad000500be0178002841312ec001418b8316000a103c8410005046608c800283f3104c001406d80da000a0c1c1830005045e08b800283db24ec00141eb86ea000a0f4c9bf0005078e6bf800283b711bc00141d992fe000a0eac4e3000507464408002823f047c00141c79066000a0e1c817000506f64578002836f150c00141b58572000a0d9c8db000506c66608002835f244c00141ad95c6000a088c111000506a611f8002834f297400141a58b16000a0d1c571000506564778002831b245c0014187999e000a0bfc8d9000505de49c800282eb31f400141718a8a000a0b5cc3d000505a6474800282c7257c00141619862000a0afcb9f0005056e448800282b32534001415789ee000a0a9c587000505462c68002829f1434001414b82b6000a0a3c16b000505060b88002827b057c001413b8a9e000a097c00b065d04b62c98002824f1674001411d8a0a000a086c33f0005042e1a180028203141c00140ff8a12000a07cc50f000503ce288800281db139c00140e989ca000a02dc05b0005039e1fc800281ab154400140d38b22000a068c1690005028e19c800280ff154c00140658b6e074a00bc27d0bfa000c2a18605036e24b42ba807e801b1fac03287d70ebe0054006800309c6150c08380cb117d003600687d70ebe005439e8aa501221f545048016801b0344006406580ca1faa003c205039e001a032c0030062138c2a1810700ca08a40ee80a280cb000c2a184e3020e1d7c3ce86050bfa034406987dd009215040d5817d1216149c2928a970692169421d83ff032a0e5c1b086470faa0b6c1d280650d3d034e001854309c6041c0e840d18006150c3af84e30b2a0fe411387dd11fa04dc0248541063e023c1b0817d0ee900c601880028197073c0e68a9681931654001408d8006138c2a18229020e06fc45f40858006150c6444065800618bc5ec85750b06012c47e86e7063e2602012c0030b42150c1fc823b038a173a00bc00309c610cc53e400d80060fe41ec811f0f39002e27880038006034c0068807001603c401182210fb10036005819b01a60034001892d010900360698003004a068c01280d3001a002c0468016804b034c0428017004a14bc26c80c9000618142fe80f11a8216ac00b800d0006040c55d874519d21bba012c0c901a602140018025015e000c00b800d02062c9c5c58bcb0e8a1bba012c00b04420034064800301e2040c00b85fd164e034c042857d0aee15d412c800b0f3a163c01285a5027e0194574874a8193034c00582a6810b000c0688818804b000c2fe802501a60224005858f0b4a315424d8221010902e609787f0816f030c121408583aa1f72041c0c10ecd01ce1338155144d009620180b701720036012800d01a6022202aca09007d00960018055001a039c06987d7001614c2006c017001a035403984030562002c11087d904d2305401287d480e710cc0698017001a01543eb801f02960f34470826c80ab002c110402b935e1be2014c0c10f810036006875b01a60322012c003002e224c16980f313c215f412b82f8801b003403980d50016032c21c83eb000602bc00580250046282413487d501d606a40794025802e000c00588070e821f5c0148288801b01cc06a800b0472003402a8191001605842a58003015e08e420184330106008c012859b003e00ac3d2408388660644001800b0fae1f6455287d50b362824015878680ab000c2fe8351080610cc1fe88bb0936130c4e6808300aa002c13440558006009402a40838016000c68580e91a9901563ea82d30fad003603980d50106218c006843300aa0cdc23981ae801b035403980830322002c11c8403001a002c012804f0b6e0ba4076400d886603dc0418191001605842a58003015e08e430280170fae03ac042800d141200ac18c4083800618141a880f90006002c21983fd00aa10c424d84a702f20cdc2d282830982020a07cc00306a2002c11c8605010903b60e38214804b000c057801700460092075c13b0fad035e08e87a4810b002c001843307fa10c424d84c7094e05e42d285d305060432039c5a1001608e400180d50c0a17f4039843904c62304042407381aa000c00582390c0a0a0406b862f0aea0d4400185fd0b4210cc1fe8431093605e432485a5059a01cc263830a81af08e42a58127036a07b40cf40d58006034403880d3801600f2065cd0b1a2102e623389e1000502de005800301ce00f4005819b1031020e5cb83b50891002e05b800b0102000c068800b02522062005c0030106002c00180d10fd604543eb400b801602de001808391da005a026c17b055d002e001800b022a03b2005c003002e) (ReplayFast.packedGroup 6 0x2ac05883ba803306743f88024802f02dc04f4005842e0014005c029013d001600580a3000a085402387f10e7e010c3b04005842e02dc002826702aa2a5c0bb8575001b011c031400b8502085c03f823502ca058418e8168800b085c0518004800f05fc4d8809e800b07e421281470635000e0038129000a001c0a2800b0fae000c002800b000e05143eb803f0065002e08a80078016014c0038081000a037c04481d508ce0172005c007000a022c04080df015e1d04005800d010a005c08485410c0a17f40ea81b700b606ac0be85270a4a0d242d280f5027e0c7c0fe814f026e01f200bc0810266152400280df125a15d40c6808c801b06440e180d6801700140038081005e037a003c01700a6001400580170256001c063400b8016005c3bb87eb003201e43da800510da02d422a400b802e014c035800519ca00dc005800d11ea1cd2035c053000a1f8c0f38a310faa06e41084017800a022c00b808910321f5c0578055900e1d0405a872f114e0a2201fc1910385005e00b8005003601dc0238055007e21b4157884b016a01e4116403f807e01ac192403f8c0a17f400289e108ba00fc08387ac80ab011c00d85fd000a1fac302810700a901f62fe8d05170a021c570869a80ef005c00d8077008e01f40478005013a0324157409d8116124c01f875b012b293c3cf408f803601dc02380050fd6015602a879c80fb1524002808b0fc61fec3d6824b007e01f4132813702ce0742035c6050bfa001449689e1076215ec2318ce50e5e18dc2ef806b15f101e60c8854b045e0a0404a8078802f0274080809d0bfa001400b886d011e1814083c2810461040652380f98fd603c63bb80c9949e200a04ac1630129023e4368bd1011d02760238016811f209c3a6886d0fc607243d6406180c20a42046c00501161e92042c7a1021e03c203ec27304ea065c24981c080a706dc029406f84e609d454b40698b420fac11d80e70bad014e02981d5045207dc10481be80c7224c3ea405d95b227bc2ba831f036e040201cc6e1025d00de11481b703ba039c11d85ce8063119c5a8872e805f0014013ca470111005e002808900a2206440387410fae031c302872f149215d4127831f191e02d4057400d904e1d343f1800b8e5e010c3b74003804e000a002c00500be060c002805f03aa0454005812702a201a2005c00b000a04840e94005801600143b28837011a1f64011880700621e8c06481210aea2fbc0028765001602343ec8023100e00c43d180c9038e005c049816f06190016006800b000a1ddc01780370ec600e43ad81b700c600260a180088073002c003403783ce077411481b7042205b40df402f800a0034073815e800b00340058023000a00cc003c22903150016002800d04c2002c0f38031005e001c102806f030e01741078218805f00c4002800d0016009404e807d0241009602180390e72050c4f4808f08ba05fc3a34005801a008c0128033001607540c8854b04be059400281cf027900960068025002f002c0738121013a075412380f9002e17ec0e681cf0372061c0da8cd50fe5005e1ff831b02e2064c0ae81cb0021002e0058765002e00bc01b825f0f4602143ec811701910216042801681930c3c1888106802f002c3b280170046201c01887a3061e0c44064810781ea207200bc00b106e1d943ec811f002e24b42ba8121036605cc0a0401780161f6400b88368017002c02f81070307008c017825f022a00ca083c00b020e015a034c33707fe068403480150fad041e005805f006e00bc12f8115010a1e7458c87d6810b00bc1fe827a806f00dc01dc0d9045500de58f802f006e05c412e819302ba072c1358b76806f07541658247163e1e1a005c03700161ddc08380ae801700dc006803b010a008c40c80310f6a09840ea800a810b008c08380330322058c042410793ce18140ea81b7038a075c0808879192900ee0068023006e009411f8032806f003413081d500761ddc0578031035a067401b81b7020e060c51341ad83aa057c2ba832b0942224c51380370ec1057e0ea824701f2075412381b7044e040409b815d113a0c6c3b081ad0bf500ee0068023007620643a08043047e031a01dc00d0192098420181d50062057c00087b50017258c40181b7020e00dc0c1820f040d0006289892d0076000439c87470af6160c5e8800b01e9057e073815e8183042c06089c482bf07540db82270202057464a40f9928e096c07c897b02bd03260908575019224b43bb40c9819204842ba802303b2075449687b512c6200c01b817483b301dc4968818822f09840518549038e076c08b813712ea083a0e9c0bf000502760ee8229036e05b40df809d044a09c40ba407d8eee008c40c8175039e01f20a0c30f062207ac068881d0f4603d62a08b6480c70754083822903ee0a4c031404397a2010a042c9e703b10196313821c801b003403280f5011a20640ea81b7023e041c14180850282035c18d87b504f63074578880281eb03d404640d784fe090a062c0c501ad04f60c38337065603e207ac0f5010b047c0db825503aa04f40c98879026a021410385b7006e074a07ac11f01ea05cc0ea81b702820c6c4f0845d0dc905ce057817303322c64063417382e6090c03d417384fe01ea07ac1d5036e050408380a303f607b407a4065801a05cc0ea81b70282))) (q (q (ReplayFast.packedGroup 6 0x7b404d80bb0849007e00f82a0804b00040688255023206bc0148220803b001400e81f7019a05240278025005e0a5c268402f800209cc145402583c20734129401d800200bc044801d0ec6000401287a1018e04a469187d6804b000406a8025161a206451880ce804b00043eb8025003602d411580d308ba0934074806c805f000c0028011000200740028033103200bc063403395fa03640ad402f80021d8c00c802480570634079810b0736061a00ec001003a025c044402783ee039c09d83eb0ca500760018001000a066c00380c70023044c15040058002000c0028089004e022c00e8071051a18143a08807015e0044110826f019e1ebc486813901ee2c7434083f7015a103c4c1800c8053018413780ed0312084c1018134804f000400880d5000a022c00e8071125a15d40c68061035d00760008005003a037c0948010803b00040138005802200a402b801d005600bc002822115e23422017c02900222824122402b800200a4089801101a2035413f802e803b000405780290226015c40c880b003a1e844f0845d00550076000802900ae007440c402f835e04c40624029800200440578029005e00cc01b8129000202bc08189a50f6900de11080108067040c4d481ae805f000401480111032063c58f4029800202bc008802902062c9c00c822116321e8c0484029800218a400880c70033030c0d7401180020044044808b03fe02bc00c805500e1006605a8019003609441154019804a14c2008c001015e004400d80570032000405780230375006600080af0022006c01d87d68023000405780110226004c00c802900462824015879c8053000408980130f4203944b4401980220074504800301aa044c1a883fd024610cc44f84a70ff209f400c401d81aa278422e80030002044c1a883fd024610cc37c889f094e24dc13e8206800f035407381a5007e001a008c0010c5202bc12c8029003a00bc0118103002a03ac1fe8195007205c40328010805f000431480c68053009401187d90e7a0242012c001100e1d0402187d6803b000c06a80e7022206940b282390346043413185cf07e601d411b401b80021fac0118818802700043ee8023101500060408000800b015c3da4001800a0074000802f00ae0a8c3da400580520074000801300360014102803d12c622cc2f280248053000400e801b040a0334149802900de241a009c001003a00cc01b875b000608140028351014a03343d68013012900de00e8001054500ce000801d05461e72014c0cb040a033404c829303e22a5c1f88284803b0074014802f807a04541064029803a0004014803d12c61684302800500360096023863108ba06640ce87f500920092014c01d0c0a000400287dd0ebe01242d089e108ba011c1c18025800614dc35b890c803b00f40008057004a00a43da87390f461cbc00e80470f3d00a62d0800501aa095c00181f302a6067a012c0010f3a035402b87eb000a095c4968575033d00660a5820680171d8402188028003045400081e7007a00a400581dd008e006440189630f69002e00081e703ba011c00c80b9033a0094005874d008500a6001800103ce00f400287d90e7a1fac3ee875f0a6a077400c879d0092011c3ea80630c1615ec2c18bd10c6206ac22e8181005228c405487e30a022712014c983153e03ea00cc00505020354120830b045e011200bcbd10172010c33a87610142077a003c10b062d000608a8001000e00f400b804701e1001e67b8001822a001c017804d007a00bc1fe800108ba099c0aa8029168e1ed44b1880304b60652000c3fd005e001401b8033043e00043bb87b512c6200c4d781b0800300040a1896304da006405481b080031d6c3d180008067014c01981431761014e060871a809b000c00287d90e7a1fac3ee875f0f3a21ac302803d035606044f0845d009a0c7c6b8800308d211843028601153e260c06e84d6809b000c02480f506ca14542598178807300e41338155152e04141ce403f81da057407f4039816e00ce06087da805f001c002802f05020354120822f006606f40238039007e1cfa01cc03f0fe200e201fc24b04ca04dc131803f08ba23ac1ea403f87fa030418b82768073200c2898760806f212c3b4881d0e8e010a019c00302ca06940ab80e704c6042c02c823704f100be06a8281048206f43c381a902b217dc092400f814e1032002c115000900360c280390f5d00160408005001a1fac00787b5022600dc43681430099003e00d83eb0b42046c00786d702e90036002802f006e00cc0a1800d02f61d9439a872e801b044c023800c80670014017801b0226011c3ea80318c162432017c005006200f4019802f0e721e8c397402f803600ba019c03302261eb201bc13b00d100ce00d811302360fac2d08575001e054c09684d1038224b4059401f814610e400f8093084e0a7c20f4031800a006c3ce802f8546000c140807f02361684120815303e60c2a006c79b0fc500160408047000a03e4002803d001a005e47a873500610036002804714621f52005c467005100160408005000f21b43b787e30e9a209c021803c800b020400280070fd61ed410580a306a6002c0da81550479001e003800d002e00a422e817e801b03b4006857503c5005e05181b502aa05fa003c007002d00a64f489d90c6a18c43d187390eb6) (ReplayFast.packedGroup 4 0x18c422e8855001d005600185e10c1608041f6400f8006007407e87350eca001c1308469096e012c325868906ca1a9c3578aff0402010406d85e90bce02f400740138032001a008c0070186027a005c009000e030c00e81030252002c003801d134a06bc3da400b800e007400a81030012030c00288a517a2269417f821b04460ca422e89c500f60004002801d021a092400380d101aa04640158337023a22f2004c221000f000400e8007028a014401a82af011207fc07187350eca0014004830508d61934005875b0d6a0d64303862f080a3602005c1f701ce05940d2823901aa044401685cf068a07bc13481e103ca0f3a004c005004d001e0018007000a0042003c0070026001406c80bf02b5001e003801d000a006c3af800b00121d6a005c01b0eca001c39a875f0046007c314800b113a229c0a68016803f0ff400281b9043a020c00f402388ba01cc48e893f04c5007e1fe80050372087421280c110120e6c0d3401b800e00740028023020622943ec873d17a2269417f81f50f3a086c11187d503d20fb419484c908ba02a44e280c1030e09f41194007800600140cd8013000e007a009c01b0eed001e00987650e6a1d7c003875b17a209a43338760802700740118103000e1e740148b85002500a600080e7003a04ec051803f02d6)) (q (ReplayFast.packedGroup 2 0x1c06a827f0049000e0008003003a17fc00580350e6a1d940448007000a28c42338acf0ec227bc52f80a900420a94006853518ba06bc3ad89a5151203f400a400b80160384003400b800e002c24f800300161cd400480070186007420185ff000a00443b48bd10a6a2f64009875b134a2f2c54480fd002a) (q (ReplayFast.packedGroup 1 0xc02f80de80070004005801d006a001c3ad8009134a03dc0068a8901de02240c28765153a2f641c686db0cf61acc001800500cd00361438030800f) (ReplayFast.packedGroup 0 0x4005801d006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459269 : (runProg 6 (evenMask 217) (s2459269,get4 s2459269 0) p2459269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h14 h28 h30 h44 h56 h58 h60 h64 h75 h91 h94 h107 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u124 := (R u60 Z3052 60)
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
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2459269 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4060,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u7 Z1149 7),(R u121 (R u107 Z2102 107) 121),(R u57 Z3010 57)⟩,⟨⟨(R u7 Z339 7),Z4161,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u91 Z1425 91),Z2367,Z3322⟩,⟨Z776,(R u94 Z1634 94),(R (R Z2567 u58 58) u178 178),Z3697⟩,⟨Z924,(R u37 Z1876 37),Z2772,(R Z3964 u14 14)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4081,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1194,(R Z2166 u122 122),(R u121 Z3143 121)⟩,⟨(R u1 Z392 1),(R u94 Z1529 94),Z2392,Z3388⟩,⟨(R u1 Z823 1),Z1724,Z2627,Z3813⟩,⟨Z983,(R u101 (R Z1904 u69 69) 101),Z2798,Z3984⟩⟩,⟨⟨⟨Z157,Z4104,Z157,Z157⟩,(R u120 Z1226 120),(R u37 Z2284 37),Z3226⟩,⟨Z484,(R u94 Z1545 94),Z2463,Z3500⟩,⟨Z873,Z1756,(R u60 Z2667 60),Z3909⟩,⟨Z1032,(R u101 Z1939 101),(R u120 Z2886 120),Z4004⟩⟩,⟨⟨⟨Z290,Z4129,Z290,Z290⟩,Z1288,Z2332,(R Z3263 u123 123)⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z1583,(R u57 Z2503 57),Z3635⟩,⟨Z901,(R (R Z1842 u44 44) u164 164),(R u37 Z2716 37),(R Z3944 u76 76)⟩,⟨Z1089,Z2048,(R u57 Z2923 57),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4066,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1165 71),Z2135,(R u57 Z3111 57)⟩,⟨(R u7 Z343 7),(R (R Z1468 u30 30) u157 157),Z2371,Z3328⟩,⟨(R Z782 u14 14),(R u94 Z1647 94),(R Z2589 u122 122),Z3706⟩,⟨(R u91 Z945 91),(R u37 Z1883 37),(R u120 Z2781 120),(R Z3968 u14 14)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4086,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1206 u56 56),(R u107 Z2201 107),Z3158⟩,⟨Z440,(R u94 Z1533 94),Z2411,Z3420⟩,⟨(R Z833 u145 145),Z1729,(R Z2645 u123 123),Z3821⟩,⟨(R (R Z994 u28 28) u148 148),(R u37 Z1908 37),Z2821,Z3988⟩⟩,⟨⟨⟨Z161,Z4109,Z161,Z161⟩,Z1235,(R u37 Z2291 37),(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R Z488 u73 73) u76 76),(R u94 Z1551 94),Z2478,Z3517⟩,⟨Z878,Z1765,(R u120 Z2679 120),Z3917⟩,⟨Z1054,(R u37 (R u7 Z1971 7) 37),(R u120 Z2891 120),Z4008⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4134,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2343,(R u120 Z3298 120)⟩,⟨(R u94 Z694 94),(R u91 Z1590 91),(R u121 Z2525 121),Z3651⟩,⟨Z905,Z1846,(R u101 Z2736 101),(R Z3948 u76 76)⟩,⟨(R (R Z1102 u30 30) u150 150),(R u120 Z2053 120),(R u57 Z2927 57),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4070,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1174 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3118 57)⟩,⟨(R u71 Z364 71),(R (R Z1472 u30 30) u157 157),Z2375,Z3359⟩,⟨Z804,(R u37 (R u1 Z1672 1) 37),(R Z2593 u122 122),Z3746⟩,⟨(R u91 Z952 91),(R u101 Z1890 101),(R u120 Z2790 120),(R Z3973 u14 14)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4092,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u120 Z1215 120),(R (R u107 Z2217 107) u123 123),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z454,(R u94 Z1537 94),Z2435,Z3449⟩,⟨(R u65 Z847 65),Z1737,Z2650,Z3866⟩,⟨Z1016,(R u37 Z1913 37),(R u120 Z2833 120),Z3993⟩⟩,⟨⟨⟨Z179,Z4115,Z179,Z179⟩,(R u57 Z1253 57),(R u101 Z2313 101),Z3246⟩,⟨(R (R (R (R Z571 u11 11) u28 28) u44 44) u140 140),Z1556,Z2485,Z3547⟩,⟨Z883,(R Z1814 u67 67),(R u120 Z2686 120),Z3927⟩,⟨(R Z1072 u69 69),(R u101 (R u71 Z1997 71) 101),(R u120 Z2908 120),Z4015⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4147,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u94 Z1326 94),(R Z2354 u14 14),(R u120 Z3305 120)⟩,⟨(R u7 Z714 7),(R Z1603 u79 79),Z2541,Z3666⟩,⟨Z910,Z1858,(R u101 Z2746 101),(R Z3953 u76 76)⟩,⟨(R u7 Z1132 7),(R u120 Z2057 120),(R u121 Z2940 121),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4077,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1183,Z2154,(R u121 Z3136 121)⟩,⟨(R u71 Z368 71),(R u94 Z1478 94),Z2381,Z3382⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1698 65) 101),(R Z2616 u179 179),Z3754⟩,⟨Z970,(R u101 Z1896 101),(R u120 Z2794 120),(R Z3979 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4100,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u120 Z1221 120),Z2260,(R u94 Z3199 94)⟩,⟨(R Z462 u14 14),(R u94 Z1541 94),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3475⟩,⟨Z865,Z1752,Z2657,Z3899⟩,⟨Z1020,(R u101 Z1934 101),(R u120 Z2841 120),Z3999⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4121,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,(R u121 Z1270 121),(R u101 Z2322 101),(R Z3259 u123 123)⟩,⟨(R (R Z621 u5 5) u14 14),Z1568,(R u57 Z2490 57),Z3610⟩,⟨Z892,Z1828,Z2700,(R (R Z3939 u14 14) u76 76)⟩,⟨Z1077,Z2022,(R u57 Z2919 57),Z4020⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z4153,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,(R u91 (R u75 Z1384 75) 91),Z2361,Z3317⟩,⟨Z764,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2562 u58 58) u178 178),Z3690⟩,⟨Z915,Z1870,Z2760,(R Z3959 u76 76)⟩,⟨(R u7 Z1143 7),(R u57 Z2083 57),(R u121 Z2944 121),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4063,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1158 71),Z2117,Z3105⟩,⟨⟨(R u7 Z340 7),Z4167,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1431,Z2368,Z3324⟩,⟨Z777,(R u94 Z1636 94),Z2570,Z3699⟩,⟨(R Z938 u27 27),(R u37 Z1879 37),Z2773,(R Z3965 u14 14)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4082,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1196,(R Z2167 u122 122),(R u121 Z3144 121)⟩,⟨(R u1 Z395 1),(R u94 Z1530 94),(R Z2404 u43 43),Z3390⟩,⟨(R u1 Z825 1),Z1726,(R Z2641 u123 123),Z3816⟩,⟨Z989,Z1905,Z2804,Z3985⟩⟩,⟨⟨⟨Z158,Z4105,Z158,Z158⟩,(R u120 Z1227 120),(R u37 Z2285 37),Z3231⟩,⟨Z485,(R u94 Z1546 94),Z2464,Z3501⟩,⟨Z875,Z1758,(R u120 Z2674 120),Z3911⟩,⟨(R Z1046 u5 5),Z1957,(R u120 Z2887 120),Z4005⟩⟩,⟨⟨⟨Z292,Z4130,Z292,Z292⟩,Z1296,Z2335,(R u120 Z3292 120)⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R u91 Z1584 91),(R u121 Z2516 121),Z3641⟩,⟨Z902,(R (R Z1843 u44 44) u164 164),(R u101 Z2729 101),(R Z3945 u76 76)⟩,⟨(R (R Z1097 u30 30) u150 150),(R u120 Z2049 120),(R u57 Z2924 57),Z4025⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4067,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1167 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3112 57)⟩,⟨(R u7 Z344 7),(R (R Z1469 u30 30) u157 157),Z2372,Z3351⟩,⟨Z798,Z1657,Z2590,Z3742⟩,⟨Z947,(R u37 Z1885 37),(R u120 Z2783 120),(R Z3969 u14 14)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4089,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1209,(R u107 (R u75 Z2203 75) 107),Z3166⟩,⟨Z443,(R u94 Z1534 94),(R u107 Z2414 107),Z3443⟩,⟨(R u65 Z840 65),Z1732,(R Z2646 u123 123),Z3823⟩,⟨(R (R Z995 u28 28) u148 148),(R u37 Z1910 37),Z2824,Z3989⟩⟩,⟨⟨⟨Z162,Z4112,Z162,Z162⟩,(R u57 Z1242 57),(R u101 Z2304 101),(R (R Z3235 u64 64) u191 191)⟩,⟨Z557,(R u94 Z1552 94),Z2482,Z3519⟩,⟨Z879,(R Z1787 u43 43),(R u120 Z2680 120),Z3918⟩,⟨Z1056,(R u37 (R u7 Z1973 7) 37),(R u120 Z2896 120),Z4010⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4135,(R u7 Z311 7),(R u7 Z311 7)⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2346,(R u120 Z3299 120)⟩,⟨Z700,(R u91 Z1592 91),(R u121 Z2529 121),Z3661⟩,⟨Z906,Z1851,(R u101 Z2738 101),(R Z3949 u76 76)⟩,⟨(R u94 Z1113 94),(R u120 Z2054 120),(R u57 Z2928 57),Z4032⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4072,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,(R u71 Z1175 71),Z2145,(R u57 Z3123 57)⟩,⟨(R u71 Z365 71),(R Z1473 u157 157),Z2376,Z3372⟩,⟨(R (R Z805 u76 76) u79 79),(R u37 (R u1 Z1677 1) 37),Z2594,Z3749⟩,⟨(R u91 Z958 91),(R u101 Z1891 101),(R u120 Z2791 120),(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4093,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u120 Z1217 120),(R u107 Z2250 107),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z455,(R u94 Z1538 94),Z2437,Z3469⟩,⟨(R u65 Z849 65),Z1749,Z2651,Z3868⟩,⟨Z1017,(R u37 Z1915 37),(R u120 Z2834 120),Z3994⟩⟩,⟨⟨⟨Z183,Z4118,Z183,Z183⟩,(R u57 Z1254 57),(R u101 Z2316 101),Z3251⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1557,Z2486,Z3550⟩,⟨Z884,Z1818,Z2689,Z3929⟩,⟨(R Z1073 u69 69),(R u101 (R u71 Z1999 71) 101),(R u120 Z2909 120),Z4016⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4148,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u94 Z1331 94),Z2356,Z3306⟩,⟨(R u7 Z719 7),Z1606,Z2548,Z3668⟩,⟨Z911,Z1865,Z2748,(R Z3954 u76 76)⟩,⟨(R u7 Z1135 7),Z2059,(R u121 Z2941 121),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4078,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1184,Z2158,(R u121 Z3137 121)⟩,⟨(R u71 Z369 71),Z1499,Z2382,Z3384⟩,⟨(R u1 Z817 1),(R u101 (R u65 Z1703 65) 101),(R Z2618 u179 179),Z3756⟩,⟨Z973,(R u101 Z1898 101),(R u120 Z2795 120),Z3980⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4101,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u120 Z1223 120),Z2276,(R u94 Z3200 94)⟩,⟨(R Z465 u14 14),(R u94 Z1542 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3488⟩,⟨Z866,Z1753,(R u60 Z2661 60),Z3901⟩,⟨Z1021,(R u101 Z1936 101),Z2843,Z4001⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4122,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u121 (R u91 Z1274 91) 121),Z2325,(R Z3260 u123 123)⟩,⟨(R (R Z623 u5 5) u14 14),Z1569,(R u57 Z2493 57),Z3611⟩,⟨Z894,Z1831,(R u37 Z2703 37),(R Z3940 u76 76)⟩,⟨Z1080,Z2029,(R u57 Z2920 57),Z4021⟩⟩,⟨⟨⟨Z334,Z4156,Z334,Z334⟩,(R (R u91 Z1389 91) u123 123),Z2362,Z3318⟩,⟨Z765,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z2563 u58 58) u178 178),Z3691⟩,⟨Z916,(R u37 Z1873 37),Z2762,(R Z3960 u14 14)⟩,⟨(R u7 Z1145 7),(R Z2086 u43 43),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4064,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1161 71),Z2124,(R u57 Z3106 57)⟩,⟨(R u7 Z341 7),(R (R Z1446 u76 76) u124 124),Z2369,Z3325⟩,⟨Z778,(R u94 Z1644 94),Z2573,Z3703⟩,⟨(R Z942 u27 27),(R u37 Z1880 37),(R Z2776 u56 56),(R Z3966 u14 14)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4083,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1199,(R Z2168 u122 122),(R u121 Z3149 121)⟩,⟨(R u1 Z396 1),(R u94 Z1531 94),(R Z2408 u43 43),Z3412⟩,⟨(R u1 Z828 1),Z1727,(R Z2642 u123 123),Z3817⟩,⟨(R (R Z991 u28 28) u148 148),(R u37 Z1906 37),Z2806,Z3986⟩⟩,⟨⟨⟨Z159,Z4107,Z159,Z159⟩,(R u120 Z1228 120),(R u37 Z2287 37),(R (R Z3232 u64 64) u191 191)⟩,⟨Z486,(R u94 Z1547 94),Z2465,Z3505⟩,⟨Z876,Z1760,Z2676,Z3912⟩,⟨(R Z1049 u5 5),Z1958,(R u120 Z2888 120),Z4006⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4131,(R u7 Z303 7),(R u7 Z303 7)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2340,Z3293⟩,⟨(R u94 Z681 94),(R u91 Z1586 91),(R u121 Z2519 121),Z3644⟩,⟨Z903,(R (R Z1844 u44 44) u164 164),(R u101 Z2732 101),(R Z3946 u76 76)⟩,⟨(R (R Z1098 u30 30) u150 150),(R u120 Z2051 120),(R u57 Z2925 57),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4068,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1169 71),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3116 57)⟩,⟨(R Z360 u136 136),(R (R Z1470 u30 30) u157 157),Z2373,Z3352⟩,⟨Z799,Z1659,(R Z2591 u122 122),Z3743⟩,⟨(R u91 Z948 91),(R u37 (R Z1888 u5 5) 37),Z2784,(R Z3970 u14 14)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4090,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u120 Z1212 120),(R u107 (R u75 Z2205 75) 107),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z444,(R u94 Z1535 94),(R u107 Z2420 107),Z3445⟩,⟨(R u65 Z843 65),Z1734,Z2647,Z3824⟩,⟨(R (R Z996 u28 28) u148 148),(R u37 Z1911 37),(R Z2829 u56 56),Z3990⟩⟩,⟨⟨⟨Z163,Z4113,Z163,Z163⟩,(R u57 Z1244 57),(R u101 Z2307 101),(R (R Z3236 u64 64) u191 191)⟩,⟨(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),Z1553,Z2483,Z3524⟩,⟨Z881,(R Z1791 u43 43),Z2683,Z3921⟩,⟨Z1058,(R u37 (R u7 Z1974 7) 37),(R u120 Z2906 120),Z4011⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4138,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z2351 u14 14),Z3300⟩,⟨(R u7 Z707 7),Z1594,(R u121 Z2532 121),Z3663⟩,⟨Z908,Z1854,(R u101 Z2740 101),(R Z3950 u76 76)⟩,⟨(R u94 Z1120 94),Z2055,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4033⟩⟩⟩,⟨⟨⟨⟨Z35,Z4073,Z35,Z35⟩,Z1177,Z2148,(R u57 Z3124 57)⟩,⟨(R u71 Z366 71),(R u94 Z1474 94),Z2378,Z3375⟩,⟨(R (R Z807 u76 76) u79 79),(R u37 (R u1 Z1678 1) 37),Z2613,Z3752⟩,⟨(R u91 Z961 91),(R u101 Z1892 101),(R u120 Z2792 120),(R Z3975 u14 14)⟩⟩,⟨⟨⟨Z87,Z4094,Z87,Z87⟩,Z1219,(R u107 Z2251 107),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z456,(R u94 Z1539 94),Z2439,Z3470⟩,⟨Z859,Z1750,(R u60 Z2655 60),(R Z3895 u76 76)⟩,⟨Z1018,(R u101 Z1932 101),(R u120 Z2837 120),Z3997⟩⟩,⟨⟨⟨Z186,Z4119,Z186,Z186⟩,(R u121 (R u91 Z1265 91) 121),(R u101 Z2317 101),Z3257⟩,⟨Z599,Z1562,Z2487,Z3551⟩,⟨Z887,Z1819,(R u120 Z2692 120),Z3935⟩,⟨(R Z1075 u69 69),(R u101 (R u71 Z2000 71) 101),(R u120 Z2910 120),Z4018⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4151,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1338 u122 122),Z2358,(R u120 Z3310 120)⟩,⟨(R u7 Z725 7),Z1614,Z2554,Z3670⟩,⟨Z912,Z1868,Z2753,(R Z3955 u76 76)⟩,⟨(R u7 Z1137 7),(R u57 Z2070 57),(R u121 Z2942 121),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4079,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1187,Z2161,(R u121 Z3138 121)⟩,⟨(R u71 Z370 71),(R u94 Z1527 94),Z2385,Z3385⟩,⟨(R u1 Z819 1),(R u101 (R u65 Z1704 65) 101),(R Z2619 u179 179),Z3757⟩,⟨Z976,(R u101 Z1899 101),Z2796,Z3981⟩⟩,⟨⟨⟨Z141,Z4102,Z141,Z141⟩,(R u120 Z1224 120),(R u37 Z2278 37),(R Z3205 u122 122)⟩,⟨(R Z466 u14 14),(R u94 Z1543 94),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3491⟩,⟨Z869,Z1754,(R u60 Z2662 60),Z3903⟩,⟨Z1022,(R u101 Z1937 101),Z2850,Z4002⟩⟩,⟨⟨⟨Z286,Z4123,Z286,Z286⟩,(R u121 (R u91 Z1276 91) 121),Z2329,Z3261⟩,⟨Z635,(R Z1579 u27 27),(R u57 Z2497 57),Z3613⟩,⟨Z897,Z1834,(R u37 Z2706 37),(R Z3941 u76 76)⟩,⟨Z1082,(R Z2034 u56 56),(R u57 Z2921 57),Z4022⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4157,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u91 Z1421 91),Z2365,Z3319⟩,⟨Z768,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2565 u58 58) u178 178),Z3694⟩,⟨Z917,(R u37 Z1874 37),Z2770,(R Z3961 u14 14)⟩,⟨(R u7 Z1146 7),(R u121 (R u107 Z2093 107) 121),(R u60 (R u57 Z3000 57) 60),Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4065,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1163 71),Z2126,(R u57 Z3110 57)⟩,⟨(R u7 Z342 7),Z1447,Z2370,Z3327⟩,⟨(R Z780 u14 14),(R u94 Z1646 94),(R Z2588 u122 122),Z3704⟩,⟨(R Z943 u27 27),(R u37 Z1882 37),(R u120 Z2780 120),(R Z3967 u14 14)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4085,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1205 u56 56),(R Z2169 u122 122),(R u121 Z3150 121)⟩,⟨(R (R Z410 u11 11) u137 137),(R u94 Z1532 94),(R u107 Z2409 107),Z3415⟩,⟨(R u1 Z830 1),Z1728,(R Z2644 u123 123),Z3820⟩,⟨(R (R Z992 u28 28) u148 148),(R u37 Z1907 37),Z2817,Z3987⟩⟩,⟨⟨⟨Z160,Z4108,Z160,Z160⟩,Z1229,(R u37 Z2290 37),(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R Z487 u73 73) u76 76),(R u94 Z1550 94),Z2470,Z3506⟩,⟨Z877,Z1761,Z2677,Z3915⟩,⟨Z1051,(R u37 (R u7 Z1962 7) 37),(R u120 Z2889 120),Z4007⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4133,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2341,Z3294⟩,⟨(R u94 Z690 94),Z1588,(R u121 Z2523 121),Z3645⟩,⟨Z904,Z1845,(R u101 Z2734 101),(R Z3947 u76 76)⟩,⟨(R (R Z1100 u30 30) u150 150),Z2052,(R u57 Z2926 57),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4069,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1171 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨(R u71 Z361 71),(R (R Z1471 u30 30) u157 157),Z2374,Z3353⟩,⟨Z800,(R u37 (R u1 Z1666 1) 37),(R Z2592 u122 122),Z3745⟩,⟨Z950,(R u101 Z1889 101),Z2786,(R Z3971 u14 14)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4091,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1213,(R u107 (R u75 Z2214 75) 107),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z450,(R u94 Z1536 94),(R Z2432 u79 79),Z3446⟩,⟨(R u65 Z845 65),Z1735,(R u60 Z2649 60),Z3854⟩,⟨Z1006,(R u37 Z1912 37),(R Z2830 u56 56),Z3992⟩⟩,⟨⟨⟨Z164,Z4114,Z164,Z164⟩,(R u57 Z1245 57),(R u101 Z2310 101),Z3241⟩,⟨(R (R (R (R Z570 u11 11) u28 28) u44 44) u140 140),Z1555,Z2484,Z3525⟩,⟨Z882,(R u107 Z1799 107),(R u120 Z2685 120),Z3925⟩,⟨Z1067,(R u101 (R u71 Z1988 71) 101),(R u120 Z2907 120),Z4012⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4139,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u94 Z1325 94),(R Z2353 u14 14),(R u120 Z3304 120)⟩,⟨(R u7 Z713 7),(R u91 Z1597 91),Z2537,Z3665⟩,⟨Z909,Z1855,(R u101 Z2742 101),(R Z3951 u76 76)⟩,⟨Z1125,(R u120 Z2056 120),(R u121 Z2939 121),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4074,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1182,Z2152,(R u121 Z3132 121)⟩,⟨(R u71 Z367 71),(R u94 Z1475 94),Z2379,Z3380⟩,⟨Z811,(R u101 (R u65 Z1692 65) 101),(R Z2615 u179 179),Z3753⟩,⟨(R Z966 u67 67),(R u101 Z1895 101),(R u120 Z2793 120),(R Z3978 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4099,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1220,(R u107 Z2254 107),(R u94 Z3193 94)⟩,⟨Z460,(R u94 Z1540 94),Z2450,Z3471⟩,⟨Z864,Z1751,(R u60 Z2656 60),(R Z3897 u14 14)⟩,⟨Z1019,(R u101 Z1933 101),(R u120 Z2839 120),Z3998⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z4120,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,(R u121 Z1268 121),(R u101 Z2320 101),(R Z3258 u123 123)⟩,⟨Z618,Z1563,Z2488,Z3608⟩,⟨Z891,Z1822,(R Z2697 u124 124),Z3937⟩,⟨Z1076,Z2011,(R u120 Z2911 120),Z4019⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4152,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u91 (R u75 Z1381 75) 91),Z2359,(R Z3313 u124 124)⟩,⟨Z758,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2560,Z3689⟩,⟨Z913,Z1869,Z2758,(R Z3958 u76 76)⟩,⟨(R u7 Z1139 7),(R u57 Z2074 57),(R u121 Z2943 121),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4080,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1193,(R Z2164 u122 122),(R u121 Z3142 121)⟩,⟨Z386,(R u94 Z1528 94),Z2386,Z3386⟩,⟨(R u1 Z821 1),Z1712,(R Z2620 u179 179),Z3810⟩,⟨Z982,(R u101 Z1901 101),Z2797,Z3983⟩⟩,⟨⟨⟨Z155,Z4103,Z155,Z155⟩,Z1225,(R u37 Z2281 37),Z3211⟩,⟨Z483,(R u94 Z1544 94),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3495⟩,⟨Z871,Z1755,Z2663,Z3907⟩,⟨Z1028,(R u101 Z1938 101),Z2858,Z4003⟩⟩,⟨⟨⟨Z289,Z4128,Z289,Z289⟩,(R u121 Z1279 121),Z2330,(R Z3262 u123 123)⟩,⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R u91 Z1580 91),(R u57 Z2499 57),Z3632⟩,⟨Z899,(R (R Z1839 u44 44) u164 164),(R u37 Z2710 37),(R Z3942 u76 76)⟩,⟨Z1083,(R Z2035 u56 56),(R u57 Z2922 57),Z4023⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4160,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u91 Z1422 91),Z2366,Z3321⟩,⟨Z775,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2566 u58 58) u178 178),Z3696⟩,⟨Z921,(R u37 Z1875 37),Z2771,(R Z3962 u14 14)⟩,⟨(R u7 Z1148 7),(R u121 Z2096 121),(R u60 (R u57 Z3001 57) 60),Z4059⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459269 ok2459269)
