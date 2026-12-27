import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 138550545711156) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517145063557) (lf 62128917192781) (lf 17047683286)) (node (lf 5435957257) (lf 792728653582860428) (lf 68725987057749) (lf 3244315)) (node (lf 963857191810515078) (lf 11363464594523139899412) (lf 876643) (lf 3244383)) (node (lf 14966579355) (lf 106115624206496) (lf 68727060930637) (lf 1695879))) (node (node (node (lf 13221601413) (lf 14227767363) (lf 13221601413) (lf 13221601413)) (lf 96218610196643) (lf 51132995510293) (lf 14020088513050138345532)) (node (lf 1812127763) (lf 11745452199) (lf 123709890928845) (lf 3522861)) (node (lf 972865490711117960) (lf 3825639465) (lf 129757943210180) (lf 3359079)) (node (lf 106113677910169) (lf 55531042021381) (lf 132507057823949) (lf 94568200896536))) (node (node (node (lf 2751537157) (lf 15302516836) (lf 2751537157) (lf 2751537157)) (lf 32438747504683) (lf 6510288981) (lf 70927023841377)) (node (lf 46730922074117) (lf 11216124826914795126800) (lf 69825498701915) (lf 3359035)) (node (lf 15944730714125) (lf 33539064504349) (lf 7584161833) (lf 3359091)) (node (lf 2886000675) (lf 12175328519692063703106) (lf 1144046262788374734) (lf 13892812828))) (node (node (node (lf 95118293082253) (lf 16644833376) (lf 95118293082253) (lf 95118293082253)) (lf 24741897609229) (lf 1794139) (lf 3522821)) (node (lf 117108257235077) (lf 8855234388183685070992) (lf 123710025212113) (lf 3195211)) (node (lf 990879889489035404) (lf 69823216705567) (lf 7449960491) (lf 3383707)) (node (lf 29139809902597) (lf 14832738501) (lf 132506789224625) (lf 125355600674856)))) (node (node (node (node (lf 1204359) (lf 14362820666) (lf 1204359) (lf 1204359)) (lf 125906229502117) (lf 7583965201) (lf 8389615723)) (node (lf 9731940489) (lf 1062944631225090188) (lf 68725987057693) (lf 3522845)) (node (lf 84628054252200188107210772) (lf 12148048020) (lf 59930162520133) (lf 3408225)) (node (lf 8191210140627843104918) (lf 581699) (lf 68726792429613) (lf 1753223))) (node (node (node (lf 73735) (lf 15302418532) (lf 73735) (lf 73735)) (lf 89464347826474012186542088) (lf 12544200348022960848916) (lf 2072796)) (node (lf 10403111059) (lf 16040452263) (lf 123709890863261) (lf 3375413)) (node (lf 50031738724379) (lf 1531963) (lf 129757741613220) (lf 3359083)) (node (lf 106113677893785) (lf 954875284410613892) (lf 132507057627309) (lf 13087473688))) (node (node (node (lf 2751668233) (lf 14363033684) (lf 2751668233) (lf 2751668233)) (lf 102816082665643) (lf 123709622509781) (lf 3227907)) (node (lf 46732801187861) (lf 106114751783081) (lf 123710025162911) (lf 3195197)) (node (lf 85837127663781805736230924) (lf 68723570860061) (lf 7047258153) (lf 3252619)) (node (lf 11476983971) (lf 1794243) (lf 62129856946225) (lf 131951865233436))) (node (node (node (lf 918828891648401540) (lf 16644866148) (lf 918828891648401540) (lf 918828891648401540)) (lf 59927477723173) (lf 104576584825608357357961242) (lf 3244303)) (node (lf 117110136348821) (lf 3557187603) (lf 123709890961569) (lf 3342667)) (node (lf 4228112411) (lf 106115691405471) (lf 16040943787) (lf 3506559)) (node (lf 55528894341157) (lf 14832738445) (lf 1085498367650955440) (lf 12886310956)))) (node (node (node (node (lf 1597603) (lf 1695936) (lf 1597603) (lf 1597603)) (lf 8412526037914533249156) (lf 1080987069898670284) (lf 8523833435)) (node (lf 11879456905) (lf 7449485359) (lf 68725718491165) (lf 3359011)) (node (lf 88520954929301) (lf 4228325399) (lf 59930162274341) (lf 3514795)) (node (lf 18143888220177) (lf 1630403) (lf 110016824881924623630434348) (lf 2031623))) (node (node (node (lf 1122439) (lf 2031811) (lf 1122439) (lf 1122439)) (lf 128104447385737) (lf 119311307415701) (lf 69827243663455)) (node (lf 46730922074131) (lf 26941189365801) (lf 139103053717661) (lf 3506485)) (node (lf 102814874558611) (lf 105015911211163) (lf 1612345847780524070) (lf 3285391)) (node (lf 106113677861009) (lf 7047012421) (lf 139104127393965) (lf 16644243480))) (node (node (node (lf 756683911430455428) (lf 138552693194836) (lf 756683911430455428) (lf 756683911430455428)) (lf 102816082649251) (lf 123709622509721) (lf 3293443)) (node (lf 117108257235091) (lf 132503030833321) (lf 53332690051161) (lf 3350935)) (node (lf 86322065875085) (lf 68723570745373) (lf 136904835899561) (lf 3375485)) (node (lf 29139809902627) (lf 6241755205) (lf 111225898279995991730552880) (lf 94569274638376))) (node (node (node (lf 1433745) (lf 16913465468) (lf 1433745) (lf 1433745)) (lf 90673421238057828838834188) (lf 122060556427418) (lf 3227927)) (node (lf 1237015) (lf 3959840803) (lf 8302034753247350751392) (lf 3375445)) (node (lf 6375858207) (lf 140200551866543) (lf 68727060930667) (lf 10469212167)) (node (lf 99517145063587) (lf 909391) (lf 1007667) (lf 131952938975276)))) (node (node (node (node (lf 10000343173) (lf 16107700336) (lf 10000343173) (lf 10000343173)) (lf 3154452519) (lf 5704933395) (lf 68726792364093)) (node (lf 14027202705) (lf 7449600047) (lf 123709890977949) (lf 3457321)) (node (lf 7969714099905612644488) (lf 1396149973103820822) (lf 13134568224772871192612) (lf 3424613)) (node (lf 10625756950164884652048) (lf 6778691653) (lf 139104127639781) (lf 17046683655))) (node (node (node (lf 1122313) (lf 17047249022) (lf 1122313) (lf 1122313)) (lf 1044928033423917192) (lf 120960574849172) (lf 14093889002892771967038)) (node (lf 15944596496389) (lf 62125695672361) (lf 9298167940976811278492) (lf 3424567)) (node (lf 120409073868947) (lf 104466155389082) (lf 7584161893) (lf 3457393)) (node (lf 8264866511433774596240) (lf 12101532535098593296452) (lf 8523751535) (lf 98966515908636))) (node (node (node (lf 24740957888517) (lf 2031830) (lf 24740957888517) (lf 24740957888517)) (lf 1053937981860438178) (lf 136903762026649) (lf 3457285)) (node (lf 86321931657349) (lf 106114751733905) (lf 106390194929471084095537184) (lf 3424585)) (node (lf 720662262378037388) (lf 4228341807) (lf 136355080077480) (lf 3473789)) (node (lf 55528894275619) (lf 14027432133) (lf 132507192107185) (lf 13087604776))) (node (node (lf 927837191354318982) (lf 130303739125925) (lf 68725718605909) (lf 3424537)) (node (lf 118207768879251) (lf 93089501971846011145191444) (lf 1013430876934635680) (lf 3490133)) (node (lf 12819112095) (lf 106115624206496) (lf 68726792478765) (lf 11543830572)) (node (lf 125906229436579) (lf 1958095) (lf 1666398938913718322) (lf 14362771508))))) (node (node (node (node (node (lf 1204357) (lf 139650057355316) (lf 1204357) (lf 1204357)) (lf 125906229469349) (lf 53331750395921) (lf 16712016089)) (node (lf 3288604689) (lf 1062946280693907620) (lf 53332555767837) (lf 3326235)) (node (lf 1253401) (lf 11363464596172608667668) (lf 811043) (lf 3277151)) (node (lf 12819095703) (lf 12953452704) (lf 68727060930605) (lf 14227767303))) (node (node (node (lf 11074183301) (lf 14228676692) (lf 11074183301) (lf 11074183301)) (lf 95668720124038) (lf 12544200349672429731908) (lf 14020102025498287898684)) (node (lf 5570224147) (lf 12819226795) (lf 139103322218709) (lf 3178801)) (node (lf 1269787) (lf 3825639449) (lf 129757943210148) (lf 3408231)) (node (lf 123705863954585) (lf 125908377247941) (lf 132507057823917) (lf 102264782405656))) (node (node (node (lf 22541666230281) (lf 16107823216) (lf 22541666230281) (lf 22541666230281)) (lf 32438613270563) (lf 53332287332377) (lf 70927023743073)) (node (lf 46732801155093) (lf 97318524526761) (lf 69825498701855) (lf 3391803)) (node (lf 85835946946058649289785356) (lf 68723570860085) (lf 860201) (lf 3391859)) (node (lf 87650737709102135901454371) (lf 1679555) (lf 1144046262788145326) (lf 116558702215196))) (node (node (node (lf 95118293049477) (lf 138553498501216) (lf 95118293049477) (lf 95118293049477)) (lf 59926403964965) (lf 6376104027) (lf 3547567)) (node (lf 117110136316053) (lf 434227) (lf 123710025212065) (lf 3244363)) (node (lf 4228128799) (lf 8523341871) (lf 109412288176133265261609002) (lf 3408255)) (node (lf 55528894308389) (lf 15906480325) (lf 1085498367919587536) (lf 131952670539816)))) (node (node (node (node (lf 1335431) (lf 131953878499386) (lf 1335431) (lf 1335431)) (lf 125905692565637) (lf 62128917192721) (lf 8389615707)) (node (lf 10805715085) (lf 1062946280693858444) (lf 68725718556749) (lf 3522847)) (node (lf 84628054252196339615170568) (lf 12148048020) (lf 59930162520101) (lf 3440993)) (node (lf 1318945) (lf 680003) (lf 59930162339885) (lf 15301927012))) (node (node (node (lf 188423) (lf 16107044931) (lf 188423) (lf 188423)) (lf 89464347826477860678582280) (lf 12544200349672429617172) (lf 16980476124)) (node (lf 84672462880915) (lf 16040583343) (lf 139103322218653) (lf 3391797)) (node (lf 10404368998033204142098) (lf 94905178124558541550665770) (lf 1062977070777794724) (lf 3391851)) (node (lf 123705863938201) (lf 1026932878448541828) (lf 139104127590605) (lf 116558433779736))) (node (node (node (lf 92919001325701) (lf 125358553464916) (lf 92919001325701) (lf 92919001325701)) (lf 102815948431523) (lf 136903762043093) (lf 3252619)) (node (lf 46732801122309) (lf 132504104607919) (lf 122610245099679) (lf 3244349)) (node (lf 88521223397525) (lf 33538661785629) (lf 7584161833) (lf 3449251)) (node (lf 93469629776035) (lf 1925315) (lf 70926084202545) (lf 16644276252))) (node (node (node (lf 918828892453707908) (lf 138553766936676) (lf 918828892453707908) (lf 918828892453707908)) (lf 59926403915789) (lf 14967087323) (lf 3260687)) (node (lf 117110136283269) (lf 483379) (lf 123709890896033) (lf 3440973)) (node (lf 6375596059) (lf 140200686117051) (lf 130857723322538) (lf 3539327)) (node (lf 55528357404677) (lf 15906480269) (lf 1085497268139327664) (lf 13087637548)))) (node (node (node (node (lf 873787397950718084) (lf 1753280) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368103) (lf 1008921229322190992) (lf 8523833403)) (node (lf 14026940553) (lf 3154468903) (lf 105180088500219139439820828) (lf 3375401)) (node (lf 88520954912905) (lf 3422871575) (lf 13134568226422340206660) (lf 3539297)) (node (lf 53328528777241) (lf 1613893) (lf 132507057873125) (lf 2031751))) (node (node (node (lf 1237127) (lf 16912449603) (lf 1237127) (lf 1237127)) (lf 792726454291169416) (lf 120960776315076) (lf 14093889002893577404510)) (node (lf 29139004465171) (lf 62125695688749) (lf 139103053652125) (lf 3522869)) (node (lf 120409073885339) (lf 104466155389082) (lf 1612349146718060582) (lf 3375473)) (node (lf 123705863905425) (lf 4765294601) (lf 9298226494919463764140) (lf 138548666662936))) (node (node (node (lf 1155085) (lf 15034138720) (lf 1155085) (lf 1155085)) (lf 129204361715875) (lf 136903762043033) (lf 3326211)) (node (lf 99516339626131) (lf 106114751766673) (lf 53332690051153) (lf 3547567)) (node (lf 121506572230805) (lf 11658617006051033448476) (lf 136905372803241) (lf 3391869)) (node (lf 55528088969251) (lf 7315628109) (lf 111225898279994892218925104) (lf 98967321215016))) (node (node (node (lf 1302663) (lf 17047683198) (lf 1302663) (lf 1302663)) (lf 90673421238059478307602444) (lf 1810525) (lf 3277079)) (node (lf 1677910035) (lf 3959840787) (lf 1013431976714764448) (lf 3391829)) (node (lf 86441664369572614550798358) (lf 140200551866527) (lf 62129722712109) (lf 10470088732)) (node (lf 125905424130211) (lf 1712335) (lf 811091) (lf 16644407340)))) (node (node (node (node (lf 11074084997) (lf 2031808) (lf 11074084997) (lf 11074084997)) (lf 335911) (lf 12470404363979179180050) (lf 14020102025499227553884)) (node (lf 7674638256168252833928) (lf 11879702695) (lf 139103053766869) (lf 3522857)) (node (lf 972865490711134356) (lf 1396146674166186006) (lf 13134568226422339960868) (lf 3457381)) (node (lf 10625756950164884619280) (lf 5704818693) (lf 130307900350637) (lf 17046757502))) (node (node (node (lf 1140924421) (lf 14228774996) (lf 1140924421) (lf 1140924421)) (lf 1044931881915957384) (lf 990910679573102740) (lf 14093884496544365527102)) (node (lf 29139004497941) (lf 62125695672337) (lf 9298154428528259072156) (lf 3473719)) (node (lf 981871590655615122) (lf 12550750362) (lf 860261) (lf 3482023)) (node (lf 1335331) (lf 12101532535097922191368) (lf 7584210991) (lf 102265050841116))) (node (node (node (lf 42334217805837) (lf 16913186940) (lf 42334217805837) (lf 42334217805837)) (lf 1053944579064422562) (lf 136904298930329) (lf 3482023)) (node (lf 99516339658901) (lf 132504104607913) (lf 106390194929471083827036192) (lf 3457353)) (node (lf 8117288054694580748428) (lf 4228341791) (lf 136355549880488) (lf 3506557)) (node (lf 29140078370853) (lf 14832771277) (lf 132507057856721) (lf 13892911144))) (node (node (lf 1187857) (lf 130303739125901) (lf 51133398294557) (lf 3490073)) (node (lf 118208171548823) (lf 11363464596172608782372) (lf 827491) (lf 3539285)) (node (lf 14966595743) (lf 12953567408) (lf 68727060930661) (lf 1572999)) (node (lf 99517413531813) (lf 1712209) (lf 2089209) (lf 125356405981236))))) (node (node (node (node (node (lf 1335429) (lf 12482797626) (lf 1335429) (lf 1335429)) (lf 125905424130181) (lf 7584096337) (lf 16712007896)) (node (lf 5436088337) (lf 8707655931444491223180) (lf 68725987057741) (lf 3391773)) (node (lf 18143619768341) (lf 1482916) (lf 1876069) (lf 3318163)) (node (lf 14966579351) (lf 1597507) (lf 62129722466349) (lf 14228185172))) (node (node (node (lf 13221666949) (lf 1753155) (lf 13221666949) (lf 13221666949)) (lf 1384489) (lf 12544200349672429731860) (lf 16980476124)) (node (lf 10134659219) (lf 16040452267) (lf 123709890928797) (lf 3211569)) (node (lf 32437673631771) (lf 3825541145) (lf 1062977070777794724) (lf 3424615)) (node (lf 123708011454623) (lf 125907840311429) (lf 139104396091597) (lf 12886147096))) (node (node (node (lf 1677860873) (lf 2031695) (lf 1677860873) (lf 1677860873)) (lf 58827831877675) (lf 5973385241) (lf 70926889525345)) (node (lf 29139004465157) (lf 106114751783085) (lf 12913153249393756454942) (lf 3440955)) (node (lf 85837127663781805736280084) (lf 33539064438813) (lf 7584161893) (lf 3424627)) (node (lf 11208532131) (lf 1794253) (lf 1144045712696787118) (lf 14362574876))) (node (node (node (lf 112711552966797) (lf 139653010145376) (lf 112711552966797) (lf 112711552966797)) (lf 33538393350181) (lf 6376087635) (lf 3162383)) (node (lf 99516339626117) (lf 3959857203) (lf 123710025113761) (lf 3260747)) (node (lf 6375612447) (lf 8523341855) (lf 16040960235) (lf 3441023)) (node (lf 55528088969221) (lf 13758931085) (lf 1085498367919587504) (lf 16644374568)))) (node (node (node (node (lf 1335443) (lf 16644522042) (lf 1335443) (lf 1335443)) (lf 125906229436549) (lf 132506252353741) (lf 8389615675)) (node (lf 14026940557) (lf 3288719399) (lf 51132995575837) (lf 3178785)) (node (lf 84628054252200188107210760) (lf 12148048020) (lf 55531981545509) (lf 3473761)) (node (lf 18144022470681) (lf 811075) (lf 68726792233005) (lf 16107044871))) (node (node (node (lf 319495) (lf 16107724912) (lf 319495) (lf 319495)) (lf 89464347826477860678565896) (lf 121510599237829) (lf 16980476124)) (node (lf 1220629) (lf 8781505959783715651750) (lf 139103053717709) (lf 3424565)) (node (lf 10404369013426501148690) (lf 94905178124558541550665754) (lf 1612349146718289990) (lf 3195245)) (node (lf 106113677893777) (lf 113263053914246) (lf 139104127590573) (lf 14362542104))) (node (node (node (lf 92919001391241) (lf 131955623329876) (lf 92919001391241) (lf 92919001391241)) (lf 129204227498147) (lf 119311441764505) (lf 3260675)) (node (lf 86321931657363) (lf 106114751766697) (lf 9371950412022486253726) (lf 3277117)) (node (lf 88521223397517) (lf 68723570810925) (lf 136905372803301) (lf 3187075)) (node (lf 1351717) (lf 1925339) (lf 111225898279995991999184976) (lf 138548935098396))) (node (node (node (lf 9961593105864873607174) (lf 16644964464) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 90673421238059478307651620) (lf 14832853147) (lf 3293455)) (node (lf 6641530511650192507012) (lf 417827) (lf 123709622460577) (lf 3277139)) (node (lf 4228112407) (lf 140200686117039) (lf 1941613) (lf 10200743943)) (node (lf 55528894275589) (lf 8707854109071898083468) (lf 1007715) (lf 13892943916)))) (node (node (node (node (lf 2483200005) (lf 15033958496) (lf 2483200005) (lf 2483200005)) (lf 2751782947) (lf 1080978823360118928) (lf 8255266875)) (node (lf 11879587985) (lf 7449468971) (lf 123709890978005) (lf 3408169)) (node (lf 119307817394313) (lf 4228177943) (lf 13134568226422340206628) (lf 3375461)) (node (lf 53328528744465) (lf 5704884293) (lf 139104396091627) (lf 16912449543))) (node (node (node (lf 1368199) (lf 16913031292) (lf 1368199) (lf 1368199)) (lf 1044931881915957412) (lf 120960776315028) (lf 14093889002893577404478)) (node (lf 46731190509587) (lf 62125695688745) (lf 9298167940976811344076) (lf 3359031)) (node (lf 102815008776339) (lf 12752216234) (lf 1612349146315407398) (lf 3408241)) (node (lf 123708011454617) (lf 5973352519) (lf 1957999) (lf 139648178307096))) (node (node (node (lf 24740152582149) (lf 15302574180) (lf 24740152582149) (lf 24740152582149)) (lf 129205167055019) (lf 136904298930389) (lf 3350935)) (node (lf 117108525670547) (lf 132504104607917) (lf 53332690051105) (lf 3375433)) (node (lf 121506572230797) (lf 11658900734477227884572) (lf 136355549880548) (lf 3416479)) (node (lf 29140078338083) (lf 7315496973) (lf 132507192107241) (lf 12886278184))) (node (node (lf 1433759) (lf 97318390292645) (lf 53332555817045) (lf 3375385)) (node (lf 2080579607) (lf 1482805) (lf 1013431976714698912) (lf 3424597)) (node (lf 10805829787) (lf 1144019871287591070) (lf 68726792478821) (lf 11274616839)) (node (lf 99517413499043) (lf 1695943) (lf 811059) (lf 12886376500)))) (node (node (node (node (lf 13221568645) (lf 16913006716) (lf 13221568645) (lf 13221568645)) (lf 319523) (lf 1744981) (lf 14020102025499227553852)) (node (lf 1543675923) (lf 12819243183) (lf 121510733455517) (lf 3309867)) (node (lf 972861642219094152) (lf 1396149973103722518) (lf 128108474179749) (lf 3506533)) (node (lf 88521357631641) (lf 6778560517) (lf 139104127639725) (lf 85772107743256))) (node (node (node (lf 22541666164741) (lf 1753167) (lf 22541666164741) (lf 22541666164741)) (lf 1044931881915941000) (lf 999917878962077846) (lf 140203706269886)) (node (lf 46731190542357) (lf 62125695639569) (lf 9298167940976408625308) (lf 3506487)) (node (lf 981886983952621714) (lf 104466155389082) (lf 7047258153) (lf 3506545)) (node (lf 2617548835) (lf 12101532535098593296392) (lf 69826572574767) (lf 12886179868))) (node (node (node (lf 86321394720901) (lf 17047404670) (lf 86321394720901) (lf 86321394720901)) (lf 1417261) (lf 1008925627905638552) (lf 3490053)) (node (lf 117108525703317) (lf 132503030800529) (lf 106390194929469984315408416) (lf 3490121)) (node (lf 990879889489084564) (lf 8523341883) (lf 1925227) (lf 3539325)) (node (lf 24741763391493) (lf 15906513101) (lf 132507057856689) (lf 116559507521576))) (node (node (lf 2214731785) (lf 97318390243469) (lf 68725718605853) (lf 3522841)) (node (lf 711652314142883974) (lf 11363464596172608782356) (lf 7181475939) (lf 3359067)) (node (lf 10671579287) (lf 12953567392) (lf 62129722662989) (lf 1105987)) (node (lf 95119098552453) (lf 6510223437) (lf 2040023) (lf 131953475846196))))) (node (node (node (node (node (lf 1597573) (lf 116560715481146) (lf 1597573) (lf 1597573)) (lf 99517413499013) (lf 6510223377) (lf 8523849851)) (node (lf 5436219409) (lf 1062946280693907596) (lf 53332555702301) (lf 3490077)) (node (lf 13745439023113) (lf 1482900) (lf 57731139264581) (lf 3375457)) (node (lf 14966841503) (lf 565315) (lf 68726792429645) (lf 1753095))) (node (node (node (lf 13221798021) (lf 1753283) (lf 13221798021) (lf 13221798021)) (lf 89464347826477860678582308) (lf 12544182333624451366932) (lf 2072812)) (node (lf 10403094675) (lf 12819226791) (lf 139103322218701) (lf 3309873)) (node (lf 32437539397651) (lf 31339638497305) (lf 127558718357668) (lf 3457383)) (node (lf 88521223381137) (lf 125908377182341) (lf 139104396091565) (lf 10201096216))) (node (node (node (lf 2751602697) (lf 2031823) (lf 2751602697) (lf 2751602697)) (lf 10994736874783114616866) (lf 6510288921) (lf 3195139)) (node (lf 46731190509573) (lf 132503030849709) (lf 123710025195735) (lf 3522875)) (node (lf 85837127663780156267462668) (lf 68723570860077) (lf 62129454227497) (lf 3506547)) (node (lf 11476967587) (lf 1925325) (lf 1974385) (lf 125354795368476))) (node (node (node (lf 918820095555379332) (lf 131956697071716) (lf 918820095555379332) (lf 918820095555379332)) (lf 59926672416805) (lf 6376087579) (lf 3211535)) (node (lf 117108525670533) (lf 3557187619) (lf 123709890961617) (lf 3293515)) (node (lf 2080595991) (lf 106115691405487) (lf 15906726059) (lf 3473791)) (node (lf 29140078338053) (lf 15906611405) (lf 1085498367919390896) (lf 138549740404776)))) (node (node (node (node (lf 1597587) (lf 1597632) (lf 1597587) (lf 1597587)) (lf 8412490009117514285188) (lf 132506252353681) (lf 8523833451)) (node (lf 10805715081) (lf 4228259887) (lf 68725718556701) (lf 3277089)) (node (lf 84628054252200188107194376) (lf 4228325415) (lf 57731139018789) (lf 3490145)) (node (lf 53328528793625) (lf 1614019) (lf 110016382146554406048989228) (lf 16107233392))) (node (node (node (lf 581639) (lf 2031683) (lf 581639) (lf 581639)) (lf 128104447402121) (lf 121510599237781) (lf 2089087)) (node (lf 29138736029715) (lf 1450033) (lf 121510330736797) (lf 3473717)) (node (lf 102815008792731) (lf 94905178115550791936065562) (lf 1612349146718289958) (lf 3309933)) (node (lf 123708011454621) (lf 5436399685) (lf 130307497500845) (lf 131951596797976))) (node (node (node (lf 684626317392527492) (lf 16644735060) (lf 684626317392527492) (lf 684626317392527492)) (lf 129205167038635) (lf 136904298930391) (lf 3285391)) (node (lf 99516071190675) (lf 97318390276241) (lf 1843297) (lf 3326269)) (node (lf 121506840682651) (lf 68723570810909) (lf 132506789388457) (lf 3219847)) (node (lf 24741763391523) (lf 1053962173398220994) (lf 111225898279995991999184944) (lf 139648446742556))) (node (node (node (lf 1302673) (lf 138554572243056) (lf 1302673) (lf 1302673)) (lf 90673421238059478307651596) (lf 14967070875) (lf 3326223)) (node (lf 7822122132367603810436) (lf 417811) (lf 1013431976714764496) (lf 3342675)) (node (lf 6375596055) (lf 140200686117023) (lf 62129722712165) (lf 10201653272)) (node (lf 95119098552483) (lf 778319) (lf 1007699) (lf 14362705964)))) (node (node (node (node (lf 78582687194285503361908741) (lf 15302393956) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 2751782947) (lf 6107603027) (lf 2072701)) (node (lf 14027071633) (lf 4228243495) (lf 139103322218715) (lf 3424553)) (node (lf 720660063086346376) (lf 1396149973103820838) (lf 13134550210374361710628) (lf 3391845)) (node (lf 10625473221738958618640) (lf 6778626117) (lf 132507057873069) (lf 16912539772))) (node (node (node (lf 1630343) (lf 17046683715) (lf 1630343) (lf 1630343)) (lf 8560081976655523119240) (lf 118761551593620) (lf 14093889002893577273406)) (node (lf 46732801122323) (lf 26941055115281) (lf 9298167940976811344028) (lf 3408183)) (node (lf 120409073901723) (lf 12752216218) (lf 1908841) (lf 3441009)) (node (lf 123708011454609) (lf 7046995977) (lf 69826572574827) (lf 92369446043676))) (node (node (node (lf 24740957921293) (lf 16107880560) (lf 24740957921293) (lf 24740957921293)) (lf 129205167022243) (lf 123709622493337) (lf 3449251)) (node (lf 117110136283283) (lf 132503030833297) (lf 106390194929471084095537232) (lf 3408201)) (node (lf 121506840682645) (lf 1564735) (lf 131957033566376) (lf 3441021)) (node (lf 55528357404707) (lf 100344827939109294114897932) (lf 132507192107217) (lf 11274838056))) (node (node (lf 1695903) (lf 97318390292621) (lf 68725987057755) (lf 3408153)) (node (lf 10256524826167014998022) (lf 33538661720085) (lf 1013431976446263456) (lf 3473749)) (node (lf 10805829783) (lf 1144019321196232862) (lf 59930565189677) (lf 11275395112)) (node (lf 125905692565667) (lf 1827023) (lf 679987) (lf 12080144436)))) (node (node (node (node (lf 11074117765) (lf 17047224446) (lf 11074117765) (lf 11074117765)) (lf 385063) (lf 46734814781461) (lf 14020102025499227422780)) (node (lf 1812111379) (lf 16040468655) (lf 139103053766813) (lf 3457325)) (node (lf 972865490711134344) (lf 1396149972701069334) (lf 130307497435301) (lf 3539301)) (node (lf 106113677910173) (lf 55531042086981) (lf 139104396091621) (lf 92369177608216))) (node (node (node (lf 1677795333) (lf 1753295) (lf 1677795333) (lf 1677795333)) (lf 1400875) (lf 1777753) (lf 70927023841393)) (node (lf 29138736029701) (lf 11215841098488869093392) (lf 1826911) (lf 3522871)) (node (lf 1286173) (lf 33539064504365) (lf 925801) (lf 3539313)) (node (lf 2885984291) (lf 12101532535098593280008) (lf 8523735147) (lf 13087506460))) (node (node (node (lf 95117487743109) (lf 131956428636256) (lf 95117487743109) (lf 95117487743109)) (lf 26941055131685) (lf 1117012018962530456) (lf 3514795)) (node (lf 99516071190661) (lf 132504104607889) (lf 123710025212121) (lf 3539273)) (node (lf 990879889489084556) (lf 69823216705583) (lf 7315742763) (lf 3359103)) (node (lf 55528357437477) (lf 14027432077) (lf 132507057660081) (lf 14362673192))) (node (node (lf 3288473609) (lf 130303739076749) (lf 53332555767885) (lf 3162395)) (node (lf 963857191877664902) (lf 11363446580124630417428) (lf 6778806307) (lf 3277149)) (node (lf 12819095707) (lf 106115624206496) (lf 62129722662957) (lf 1597575)) (node (lf 125905692598437) (lf 7583965261) (lf 2089175) (lf 16644472884))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5ca036c66d00d91966334806c802f198400b46538cb2005a328c65d002d000632880008c9b193400045c58ca600022e1c02b12f917060378938898b0e344c241758882255a03bc07702e9106e29e8892882b0bac48844138716106a208c3ef098903de01580f687530e3c1d4405180620142027c031009d0fce1f9841485430fcc209410187e61042019c033020103f601980fc81ff00cc07f41c985420722111c03504450eae1c783aa87f30fe42e044cd87f2170a1fbc3f709990eb61fc85c487230e441d641138062044a497c153125d22e601988b8939f16e448e49a59302187a335c66b00d923a624789a48c8f191c000424d849a0a0a454c32d0d8f1b4c36346c18ec21b0204ac09511d10b5e3b088a8858f0b5c1638078939b092c19a49cb8196192609580010c921a02473c8e705f927261f383e9050d25d64ba861e938f093c19a49c587b60f9c2f349c38b4614aa3ddc34f06861eea4e0c9af08451996332806c832f01b40cb86658cca1d3434645258b4614924dfc07100de0dda4d2c34f019226924dec21b0b7214ca4ddc6070c3d19ae398866a93730b8c49e49b788da0cda4dac6070c6d26ce09f84ba93630bfc34cc699044d26be2f9841f0a2d14960ff85248d5b181c35649ad835206d425b49ab9312195c17d49a985c6228a472c2d911c9269e026809a897b10142e944b7897a0f1425b49a58d5a0bf248fc2db07011ab6356891f0c3d268e0f7824b05012686098815c933f03cc085499d8b4a18924cdc2cd06f5044e04780190226013a4ccc2fd132f22c421249958aa618124c9c4890c3d1ba637483c09323043c35582fc931f0b8c18d498d868623d24c5c70b09b926262f885f50c42261e38d8514930b1404281887e9307120421249818bde10924bfc2e3126125f607a80f3111525ee0f1889585c60bfa379c34311290eee37983bb0eaa1b5a49dc399127525e617f88e78bee109234cc8e70d3125de3108975922610924b9c61d12e323042e94333825e0cca4b7c5510a4d25b60d688ec8d470b4c1628078857f0afc351806c92d71c6c289496983261372479c61b0e3723cc38d46798cf21d2c3858955888e25524a2c4471289259e2bd861c8cfb1d2c33c46638cc619f2333c66700d90be617281e3064e0be44b2c6ab021d258e443830092c30d5c1c0495f81d20c1a0c0c1810279196e32d8698815703e405546978e961a5a4aec2030609256e104830a92b30f942944957817a25124aac40509b9254e239842a8dc71b8c1e049518e2e1a524a7c3990a8a146a4a6c0c91297120c4a349498a2e17cc213494788820e6421549458326012408749438186109a4a0c5b10c5924fe1d185288dff077411646e58dfe193e1e0864f0dc919ee388867a8caf1ab435786570cb61d5c38d86210bda145249ec21b062d24ee27d8512927301c41698377070124de28a85ed0c3924d629e821b044d24ce10d8543045124c61a682fa925f029c236813a925b1544102823892570e8c2194929840a0e9c293475f8ebe1d84354492781c210da492c2df059601e2491c4fb0a292486303861c923f1d2c3ab491d89f614ba48dc613065524662f88636922f221c17d48158ffe078c43441ab835206ac40a491585520a7c11d49138eae1bd63a586f492230d7418c490f81c60c2a486c5f10c3d1b862dc85cc8d0f1b841e0465f8cbe1a1a1b9c12f03110dc61b8837300f123f6125833a91db0d9c476417582ea0cdc19d817911f9242e1618078921306a408b490791761d42482c36d06de01e2481c23b038a08f2465c64509021372390c8cb0e412406458842691ff22c418048fd854601e247dc1f506091a163aa868491f30f8c1f0862491ef181c2c4861c91eb183430f48f38e761d62478c8870a2d23be140828307d6019a476c36900f123ae38d873b0ded23a614e817900f1239e32d86ae8d13198c344469f8e761a7a472c2c900f1238e39a87178eaa1c5a470c1f10609237e2d3862691bb0d3c24786209187137446186f291b7033c18348d9859a07ec11948d78b5a189a411c82300251c663a5871891ab080c18648d38aa21812468c63311761c1a467c88d0d252336071830691971d8439948c986ba18da35ac6b50ec219d2463c06d0782199c3a786e0918b12c4314470f8e221c3a461c7550e1123063a98734917f22ec39948bd81ae0c1a392c74b0e491afe33186be91771d843af48b982fa02a407e48b78eca1ae63a586b8916b086c29746b38cc61aca355c6ab0eaa19da459c56d0c391d062fc861f0e821d843a848b18df21ac2457c0d1086922b6247861e9157073411e48a98e8217e2453c0e9061519be29785f50635195603686550cdd229603080789147076c17d48a1869a227e0f482fa83930724111489d8a9a168c291489b83c60bea44cc2e50c420bf444bc87d0ead1be632f86f8912b0b9417e425b85160a1c0e3825a8ea71d543a9489389f6077c10d85150a5e224638a888f8ec21c82446c7610d69083e001800d041d222e000806d0c8e1d3c333464b80021926325864891131454443c6af110b1cec38d488385c60bf2440c7550de521fe00083c10c921d24371487d8cae1ab243dc60d0c390b7620782dd0bd121e63aa86aa8d4719943a686a290ef07ec182433186620a1a1e5c3cb002521d610f85bb0a5d121e200848709b9) (ReplayFast.packedGroup 6 0x86c2dc831b14c214ba536c59f0c4d29ae45b89d494d3128c3144a6783ee082c1e54a6581e212fc39d467386360c5c326816d0ce603da531c8b105f927be1cc8549128e23ac28d4901864e078c4f785f50be6240417f49ef83c627ba07ec17701f9298634886ba94bf10cc21a8a5d804a0eaa52dc5f10c69296617682ef0c8d292e1928a4a94af18cc52ac8bf0b99294e49088c10b9d19f633e870a94a316d429648a39146076c357865b1265293e16a837e949b22143ac861c948b187446085cc94171104240861f0eae1c6437a8751073215244a38a451476108c2c385750bee10644d786e9141607942e24a4b8092150c10d89330ec20c6c11581dd056e170a524c8971319291e16a838293bf16244ef4a4587321524521c5130be6108a520c32d01420cac196855f02561a0c3744a3b882e11e451d861e91a3234426b47f78886120451e861a877711141c4838b070e1fdc1dd89428d171a2c37b440b8886102c0ca88ca947f110c4c1435b85d60d7449e88b713b50d661ad83590cb128f63ab86f5085528ee3ab86f5084528e620c8426920b0df41c182d3120928de17984190cd122b63068349115920ee17580f5107528d637184ff0c9528063438a1f1402231a519c209060928c638b8881074207944a44a2f86861fd2397c35d0c691a9e35382c08b1f163c1e0872e945b105c21146e5831e03d408644938dca124a515c167065928a62c0861a943b0e2c1c38422942713fc50e46ff93d2284c46341cf808a043a01ec1cf0c9600f437f4a2782560cb20e7c1cf042a089a3bdc3170ef60c62512c03d03ca08b241dc35b06311cae41d872a9047210c4114a23856e08b2420c5a70b622102421c59f0b5621064218011000e003c009482390ce21042d28011000e208a510c2e50f35287e1b283630ccd28760e985149437034c072872694330bac5064a1788ea1362508ca11082128561ab89d494270e2c1c384269423105c231842482cb058c0b286368ccb19940cc4a0f87e20fbc3194a0d87160e3416b4a0b83a613fc4d782d69413184c1af8a018b7a18d23edc7db1401281e2fe87de940b081c1864a038afa1b8a500c0070022003c368473d8326120c202873c93ff073418249fd92c227524fdc4bf13f316e431949f78ade13f428a49f5882e11d421249f3824612fc23849f1917e173a395c0070e5527be28b871f0e3a1acc37c82ff0bee250a4f6c127065d27ae2cf862490231abc32d87ec8fb320443ec46ed800e1bb24f4c02b0052042a4f3c6910d5d278627d853d0a2905d605e848313c205d24f2c7170dad278e38f851693c319dc440894693bf077c28a49dd91c6173a39ec73d0ba1276e30989d493b302dc065887e93af11d423f86e88e7b1cf438784dc93ab16e431a49d3930a21c24e8c0491265271e2a483991291262e0568306930b17f442d497d889e216a49cc35d05d624e24abc5fd101124e6192893c922305fc0c384709127169c316477f800e1dfa41cc4c10986231a41ac043032a043a3f6c0490fd9070e1218503038520c601e8228905b17f442e48298bf61f3a413c2b700ae09ca3f6c54b04591e2e3f687f10b4a001c3c54823801e1baa407c5fd10251fae20c84248fb3004400780070e091efe10c85bd062e22dc31a47a981ca034c388479b81860bf23cbc0d3060d1e3e2b0800180021a74123478b801e00441fa47778326120c221877702e91e161ae82eb064a1e1420a46ed8022003c37647858ef60c5a395c0110e551dee10c877a8f031c0c208417d86b205f23bfc011001e1c423bec24111151dee10a85c2883715fc20d4779873610aa3bbc4050cfa262a3b9c2b90ba51dbe2e986978d2e1cda3b0c215039e08a23aac5270a461d3e1f183a885c301bc170474d83be08b20bec2eb04320c5a054c17d015200ca3a5c06105011d2616683788e8f271c007474585c61ce417e874390f21ada39dc391087902ae06880aa85cf0b9c174864a8e5b1cb419b4333858a0b4c476833300f11ce617183188e630b8c18b472d82720f22395c00f0df901de14382810b2e168c0088007042101ce039807680271e3c00947298f2e1ca2393c76f0e4d1c463c987108e0b1dec38246fd8f0a208a377c7890df91bb63b986ee8dd71e2c37646e78f361baa368c7770dcd0fd63bc86d0879f1e041e743858efa0e120e4c03503910e461fa8390879f1dfc1e7401180220f3a003c007079d003e00783ce802720b40094729906a004a393c7a900251c4641880128e0b203c00946fd904e004a377c7bf00251bb641480128dd720e400946e78fb2004a368c7eb00250f261e48012870b0e1400943c38786004a1c7c38f0025171636885c48d9f1b4436746838da21a0a1e0c705078101b6382806c80031c14000464d8e621932338c7490ce11a1e3a786868c8f1d3c32346d38e9e1cb2364c74f0d9119fe3a6867e82e71b4c0b940178da6005a34dc6d30d351a8636986a08cdb1d2c33646d98e961b62334c7550cd119863aa86608d871d5436146518e22194236ec7110db9194e39d86528db71cec39c46918e761c9a345c73b0db5158e3b0856288d31d8423441c38ec2070a2fcc7470bf119b63a285f88cd31d0c2fc45638e52158a330c72b0ac511a637e846888271bbc209465d8dda104a1ebc6eb07ad0f0637383c083871a440e141738d16)) (q (ReplayFast.packedGroup 6 0x15244334b5f8af6146a5aec62716b70f9c3144b5986ba0c5a5abc8790ea6243417e4b55818a0b9a5a9c13311f928c60608a3096a302c43f54b4f857a0ad41f74b4d86d60cd25a5c367067127762dc89dc87bb17a41ee85e49693095c19d4b47890210aa5a2c637053218ca5a1c195008604325a0c36704aa0cd259fc5890732290a59ec88112f12cee16d83829673164c2914b3784920a0259ac56706692c7e2ca86269623161c2428622961b07840e8864a8e9b15243a64a898642078c27d82e304360c6c35b86bb0e2e196c3488a890a2d279e29e89e6954b1afc38f49e789f6086c4bd89e70a612a0e22d899494a7013408b429f8b420a7a451c3211145283e2208a528e8b0c8c3a2403586422a0a004c009006928065078a009527190c549403d864a00f23bdc3250ef52a262a18aa491470b8c451473d888a1cf2529c545162116de29d8b0c87e30fc42db488b805a222a1c5c38b151120e631f8a5287df0fbc41c4b038c7e2c0a461c4451185248e2a08922952f001454b4abb8c7e2aea4bdc32112f528ee3058a3a83870bc40e1424d8b36093249dc53b12751e2e420878a80e701bc0394a1b963e1f92421c0db143521062ce88408eff16644214391908e1dfa01bc037072109360fb824c96670a8c155856a925b012c496829b847a0a6c1114a8d88b2000c2fe80e100962a3456bcad700652cc62fd882c965f093c19d4b2d8b3a189a1dcc4050a7e0ee2595c71b0c412ca60bf892e8e5b01bc0268033023d0fb61ce81ed0a2d09e62cd852284eb0f641f9425989f614ec28a41c780be000c013801b04ea09e419b809b07da053c09d413986ce0cec0e38258806b04e40068003079a1cb401a833a964f16b41454b2581ce1c42591c399084d2c861d38528963f0c9c3ff4b1d8b32189a392c7250eca276a58dc57f1632238c370468b8d16108a58cc1e90afe2bda58bc8d5162b0c8c3ff47d386460c943e947fb8fc20c843fd48d58bfa2bca3a7c55111a6080c46a8b150a4e148c218874e962b009429348c38326120c4618b13817a252a578c90713b5158e122856295c32b845534abd81d60c2200cc0190611175e20383be847708ec40742dd8732145a11dc5530bf60b6c302823b05ba17942f483dd054213b603885d685bb13b42f58abd00e20aa416e4abd875a0f1c15085d781262bd2276c5650bae0eb4578807105bb245455e8234812f17942f483dd012e0a8211dc2db09da08d411d801b009e01c416e840f075a15942f544ed85b62bc4276840f07020a9c1118005009e240a588c399080a1a2c4a349638afe07a44b18af6948718843ab86f50e32290a587c34d03d20c02586c48112761c6c3114b0b886e10d41f083aa961315ec5268afc960f08d400d823a83fb07f411e4901920225d2460c8c10c352c16102823c960715ec5294abb8af62aec57e49018bee240418042ad86f20ab45644b0186ba276a57fc4350866035c1c7403585460962018c031006a08ea57ec57b15ed2bee50f866715f3130c31b4af789f614e428a4af58476240c1114af386461fe2578c5eb0bd20aa42b283ac95db16e43a8888f15d92bbe175835d063d2bb627d85390a5d1e963fa83230f492bae05f803f021d2ba6028811e934b046c00c811e92031ac443e86f90eae2692432c4450a92240242fc86510c618fc42f4993869e20723e0c60713251bb63e086ec95cf211c2cc85ab0efd169642385a50b2a1dfa572c049088e043a4acc2a3054e072a1f5c3eb12b12b8e1a2832c95c318242ba861c95bf109c2f9851295bb101426b4a3589fa28d256dc5b90a5d2b664c388f6955311f45544ad7824205dc08e4ad585220a342974ad381660bf2568c1d90c952b3e0598646959b078c28d4ac9835a2b22565c2db04692b260cf80788ba705740ac83e900d1020603f80810ba52b1e0d48382901b255c4064ac5855e08ea561c44b08692b0630485790c392afe11a823b157b006c0274abb8e36248255cc35706f5222e10c821511152ade16a85a30a42148c2f5820b07b20ea2544c32515112ace10d8ab313a92ad62ba81d310fd2ace45b831c93e327c431a4ab1816203043234a5994b20c6a557c90713a9279628989e507712ab60d480dd02352aae23b8aa98c16187a553c61f0c3a0f4c23b86e2954b086c49983b30a612a8e30d88c10dc125c615c8970924715ec0f1892292e325c431149978186265c3ae87570d661bd447349978186243430f879b0bde265a480c39912012a8631f8920953f151c0f18226953b15c4304861c8b6f16f42db88c6847300740138238953715440ff82349533101429f86e08d171a2c1df49738af615144b949cf8a72273a54bc5270a4616ac1d44a95880a136a543ca870a412a4608f8121014a00ca307c60f15211b561dc852d111e1b52501c56f14052a4e2dc89d50c72183c41c4a918c22231a547c0db060d2a360708437003a0472545c6110c6522ae45585168bc717cc28c429f8a9a14841ec85eb0bc60a7c1d649e183c62782544c5f70ef5276623a847f13b12a1e01383a8950b10142a585d095070b8c44d4a81893618a2370c6430dc129fe0d682d907051ad618d86b5021529f62b6862694f70ae43f6474581861d1253cc51314ef23ac2114a758e3e1a6c3f64901818624020bdc17b07ed29ce0fc830494e311643024a6f8a82) (q (ReplayFast.packedGroup 6 0x67249bc93705d22b4a5abc48916ad2e4627d89df8a7a277a50bc4c1142d2e3e0f882010ddd18c62f686310a5d29de27d839914ee145a473c8791102239a4ecc85908b221220cec19d02b104f609e817f02b124de586893705f51bf606e86fc938f0e6438b888103c6145c5c689c709fa13fc4ec4b8d87321c5c44089c1128d2e2e0378179022e006c0284b89819e037c3884add8c862b7237ec0cd01b21bf2520c1f104021c42515ca2b14812e1e184820116152e0e470830717060c125c2c4ad16ef001c0088b76924f0e9c4934b8380461c425c0c34f0f95261e0258b0a8c3b261c30e420b874e082c2944b7f8362068403c45a98fe616a42cb839096fb16842c9839096f72da43e54b79840a07cc38845af8b5e166c1c84b77801e1c9a5bac11b024203ec02680788dd7001c00780110dd5250e3db89430fa12dce06c80cd0e21279620289e496df1204427844d16dd2dc6220884896df11cc244843501ba1f2a5b6c0cd0e092c9606a8b2493270bd44c94b6b90b60d0c404480790a20d0c4034b69893e12cc1c84b678b3214a25b2c8870a312d8e5a6852696b30d043e64b55800e003c00886ee96a70fec2f34b4d874e0e8c1e7800f00220e3a57bca5d0c512b2643582fa914f120432288a691d724ec47581ee9287127c2ce87da821b05b408641ef888a250a005c1ef001523960f788e480ef07bc03b4a2f83de2b22482c1ef1209001e0f78006801f07bc007474783de1d1a351c1ef0d450cce0f78332802307bc008409583de0252163c1ef058d24960f7892491db07bc476407983de01e2459c7571165222644482fa93272034517881c827b05640b0846d02791fa603282811392008c0b0452b903a0d343f443a58b5e082c1d2852a8f7b264c3de4acb86ae18e2552c01d0755009621980250869297624d84ad072123e6219843511f22972551c8850a2528fe44b879a914f229c51f46ad8d5a0bea458c8b105fd0fae01083eb075129ae2a3851492fb254428b486390e225f443149dd909e1f2c25888708ddb12c424d84ad0dd9250e1cc894291c724ec47185cc939b0d2c44149b983521d224d4c4050a7e12043038645154525e6240899692db1604248862292b3160c30e413982720cda49fc21b139d24de5aa8302922729ac1ba490b8b022d3a479cb0d0dc522fe1cc857b0846229e489861a90bf076c181484784360c7241fc1fb0619207e1758b5883df07bc42347fd83c60c8411443f991e624ea1bac32113710dc604e831a859f153c1018aca855b0c844d4427f85de03cc18d41ef8bfa20fa0e2c4050b99054e0b6810882a3277457b400b8ffa0f1c005824b04fe05441998b4d050e16a41fc890b049609fc00583330502071415641518ffa002c125827f02a2054c1b8809506ea07bc1678289025e229a1bac1510fa90dc64d187d482a70544125827f067204bc45f41518496002c0a8837102a60ce409782c710310dc60a887fd049609fc40f828682a705443fe824b04fe054c40f828882a70abc1ab815116a6092c13f8375039a07d40a9885f06e1229610d89b0903f16a440c415191f62d4c125827f06ea05444e68357126d1ff60a8800b16a6092c13f8375139a0cec1ab812f103e0a2414381cd03ea0abc19982c7127e054c452837190ce0dc43fe4935919e24d249fc24b00160cec097827f103e0a1c19988bf859e1f5240fc27f04960cec09782cf117e207c3ea48bf91f622fc5a989cd06ae0544125827f06ea207c49bc1531149242e47681ad070522fe5a980110b2e207c40c486b8d5e21f44428757126d207e40f800b04960ccc1c1481f80162b241b389cc8feb030c24084430c361d743ab86b30dea25e2355c6ab0211054e19087f482a305445a9824b04fe0dd440f815310a221ac45f89a305021f9c0fa880112162b1c43287b292172d4c40f8153103923f62a389dd13c122fe0058b530496207c0a983331039229e1f3815e903f002c125827f050e0ccc313881c8f4b030c3d84371926a233c4dc427f84fe2732167c00b13460b3c48541a7850e0a042b681cd0a2905464e688c5034e23f40bf800b02a20dc21f1c86910da15ec438437190361a8c1c141a780162d4c125827f06ea0544453809507c60a0403b81cd12da0d5c40f8371034e1f9440c87a51039207e1ab881d1032207c31f860713aa1d8c38b8afd102d1e963d288a58fea205c552892286eb07dc1ba828890bf092c19a833b02fe09fc0058b53058e0f8c03b474b83ee16bc49f43758b3622fa13fc24b00162d4c0328061002223b41b8833b02fe0dd44ac82ab04fe15aa1f1c24b001607bc3a5833b12b205fc03c41538b6216740084151914e092c0058b530bf6054c19a833b08aa1164301835702fe23144528b6307c62d9442f807702aa054421c4077850e16a403b485f8bfa217c3ef4b65800a240c4d18089009d229e0fa88a696c707dc1268523117f16bc008485f96c2217c42d88570af6215242fc5fb1662214c42d88570c0e217c20289d5117e1b82452c29d1149217e320885e954b0b8c552893c914b0ccc1ba41538496002c5a989cd02a607dc4ac8b63074600442cd833b051205fc4524b6383ee10cc29484af0b3600420a9c9cd0496001458583e30866054c19d43e38496002c00283ab07c60f841f28287012a0a74199815f02fe17ec1ba4b618a96) (ReplayFast.packedGroup 6 0x2bc5e3452b932614ac0058b6d001605840ae806302621c120c0c46f03012a0e172861305ad279e4f38b908efb0e0c1bd81b111d9046e309832d12360494093877c806300c408d884d109126964d28ae8909317f4424484d88b217f4302854d003a038c42649df93be279e2c48b2a9113246c406484d88b217f4302854d003a02b442a87f90fbe06fe19089e6803b2c2c21b8003003905b63a987c0823717f442b409781c6046a018c16d109a0b6c2a98a8300620dec1c18b7f0556025a0b6c4590bfa265442b40f786360c5c0b680f6837b0d7c00a891b065a18d42b081bf013e000204ec35f002a0d7420a881f123618d404e81bd0f1d044606b8b8681fb044405280fc900320043dd8b58900320041a487b8879f0f3c0088007001e0e3c219461d959222242fa861c808f011c15ec2bd045529961ae8a648e5f184c3974bf583b6089a5f9c697178925f627d83990a9225f449945c5869a17123bcc0c10ef12f162a18bc493cf25ec35788850cb615240f184fb13ce24cc1d9851697e3162449d48f191e20c0209ec17902791b26364835292d725ac30d401d803a0472498c6090aea186a3d0c00b0f411a660ed82e30642086c34c89308c6f0d84196816b0c6d2e1624d8b84854b16241524bef85ca07a419f82fa9767093c1998286969728bc1248b4a92f3110c4bc433584ae0cd21afc35f06560a5431a4ac18bea29aa474c88f127e2cc2337c88f111a16e42a0821b0cdd18e617188e88c1f18cc31c828f0c1d2a9e5608aa695af153c5d94239803a08e208ecad702392fb6101854f047905be0b7873897d7078c116410d82c604322d0c5a10bd52f4e24d87da96cf07fc5b346ab8d56220a57bcb2d15ed2d365a68bd295a3263444b86f2946b2c7c57b43b987120e1c1dc42e785ce0bf40578be084b316240f482589083097c19546e783da2b4223fc0e501a61b9a210c47f08ea108451a478b90821e2c2ca87f097d3186c2f68a6a87ab05241ea862090471ffc346c7e50d1a1f2a3bfc77f104616544334be7882e10925f2c9b716a9054e0b181528b5f16bc3f94a35946a145a178c2f10486246a55ac221039528b65168a350a2e2ad4289402187ca0082543ca870a452f8e0f3830297c3192c17381d5126128b623c8a2c86330c5c18c821f043a170a5efc5f50a312f7645e8bc1060929363e080bb14992f6e2b3833a92cb02ec4b2830297b303ac06b87108b1b16342bc86e897af11e420b8974970722f45c14ad983d22b625eac3090862149a5e9c5a10a412f465e88434877b039c0b04029805e00a41de4a65917622343098a6508291ca645e80eb0e512bfe0128afe97a310cc01280d5071d2b662c48ad895a703445694bcf8ed61afc3984bcd81c222bc38840e1874e038421d4bcb804e0e3a5d7c0350e860dd2393c0d501ce1c9a5d3c4af093a2e9252dc0eb01ae1c9a50cc02f005a14c248cc5870a252016402861314311a363cb8b828b7b2dcc3464219917622342de821914b5059e45d888d02d6059c48c8318838f1f943d88baf0ffd02e61e281c6802f02e400b41518572054253bc53b14ed228610288a0838f01bc0e349c78a92271a00bc39d002d054629e815091c714fc47147bf86c61efa5c5c35d174d28d61c68a349637060c5c54a398a722c6a174c2e91471247629e891c8f8319043e0494387ce250a544c5431511294e0d88a52973f0f945cf4bc98be610a25e3c2e905f91a360b080630e2119fe095867f0d191e6e171879a853f0f1c14f49c58f9a034c4e24bc5809208aa526c8970605278e3cb83f5060907ae2f485eb0b2a0eb200bc05903d600fc00b89e2853715145264239853608e25e1c04d02412f0610381f50e2129361cc857b149a2d7a5ccc5430fc914b61c4838d0a59029e053833c960716e429c8b02948316e441c415183be15fc0a847d194821f92368c20317310fd636881fb03e208041fa46d18fa2081c0fa86d0938b27143e6402180420ea23d4c7a90f952e763f98b9d0f952ece2d185ea973b002c3d449c581ca1ca2152c3991766186a12dc9c907d22714152825a9187101446147e38fc62e743db4bbf81a603940094b8d8a922e32479c443018627d45a888f2852f0a5c2974bbd8a8a144a5ddc1e303b6163a5dcc41905ad2ede2ce824f0505100623f840109b9239e4738708967b12cc24f8b7694c721e459e43d38c22130431b43d187a20f4c28d420d81be08341864a39816e298c51c4935926a24f2450c00511412b161098ac4925b033c18448a18aa224b22e2c8a1112e23da209c5c508252e1e1848203170d2ed60788aee97671d5c38c86f50bc6108a5d8c0ad06192ebe4708b8f97120c1a59bcb8f061928e605b8a3885870b0c59b4bad8af6151c30d871b15992eae44b8882972f2e5c1844a6594ca18da5d4c8330c0e283209dc33502760cea5c9c5b91725204e40985fd10351fae05b87ea827705fc09d4ba78c26207c45b8636938f11044e34ba582622cbc007491d843624725d1c21b103d0a46146829114b7296c18b4b9b83ca2e6a185c30b03f307e41068710974303244414b9f80420eaa5b6c0d916d92e763148b5d0c4e127c2ca87da95471bdc2f68aa297370e8428b4b99841a07e43684b979616009c21b4b9583d20c0a5c9c88f117614bc2f689f895a7038438848898be217b4444419d825e)))) (q (q (ReplayFast.packedGroup 6 0x5a22f3c849109d0b1e16385e6985306940db8078984f086c02489d1178a1d840ee82b1056e170a5f4c641184d2eee0d78b3a954f078c467c32717d20dd218bc21b05d60c944e888cf062d226616f837b00e623b22afc60d113105a61518078802b00540e88bbb0abe2a9c1958169013e1922613c34f09121ab2612cbd106f606dc42f4b9781c62e5a5b1cb3916c50cc605d833098470224119407d80fa1992610c32506b520f63218a848fdf17f43f7458f907a163a01ec83d007929a641e8a6885cf20f41734be3907a2f8a501c83d1405183e41e860e823720f408d4421907a1082516c83d1459163641e858c90ff20f443f4319907a0c62479c83d11e52eee41e8bba832f20f40cb42bf907a0afa570c83d15c1275e41e89d695f720f457d4a93907a2a4a445c83d11150e2e41e838a945720f45154a4b907a292a505c83d14150d6641e83588ccb20f4332477b907a1dea50fc83d143d231e41e88c6892720f424946ff907a1bfa1e0c83d0781193e41e864e8d0f20f434346e9907a1ba232ac83d0ca919ae41e866a8ccf20f4333406d907a01b2371c83d0dc5196641e86588f0b20f43c244c5907a13122e1c83d0b851e963d2884e9823103427c4be9919e2742473c44501920bd4321840509062c5c4738b5897b710fc27c4b4d903e2022170c07505c103b609f80ec86630c9c19845bb8b760acc2e84af9834a01e256cc641166129d620684a109dd138e24b84e314ea0fda534c345182125961938964938f15ec5f4435f8c260d7a31bc6130c6d1aae19186aa933320f44e34801869e26623f8c3c516991f261a68ad8808f152c023479b83621fc2292c3230f350ca61948800899f153c29241b9899e06e225cc4cf097112d626784b488bb133c22e42a1899e0a82080c4cf020112de26784b689ef13dc3e444f189e21f2227ac4f50f9113ce27987c889df13bc3e444f989f21f220d9c1b30f9106de0db87c88347068c3e441a5834a1f22263c4c70f91126624c87c8892f125c3e44495892a1f22274c4e90f9106d60da87c8889311243e4445188a21f22275c4eb0f91139e27387c8881f103c3e444e589ca1f22271c4e30f91138627087c8899313243e4440d881a1f22250c4a10f9112a625487c8894f129c3e444a5894a1f22255c4ab0f91137e26f87c888af115c3e444a389461f2222dc45b0f91113e22787c888ab11543e441af835e1f22430c2db0ef9211653487c8907b21142fe883c82a7054c57c458f97b6163a3e4c7c910c1307e2bd854703c6187260ec3330501195e4c4865698370e6421485f315d12e9e0988ba68b3715ec550409d85ca0d0c306898d15a21ab43a8888d0d8222ec04e4289849e166c144414380a6050a60cc75311020d442478aa2807b00f411580430cb12f0e0d88bc284ab095403c49998192123c4cc4c178d5e221412c487b868621ea32bc6570601305630385410b060ae42dc863f13e1304e165880c967f123c59f4a75830e0df24a7ca75129d3046178811a97eb0b941a082fa972b217c19b485386962e52408c2b917e9099613482650b9d202e1a083008f9317f4429433183b60ae440883308f830d3c3e046d386861f2440545918da6164255acbd10efa0684351425184a22ad23f8c2d9134d04ee114826504550036006824b001604ea3e4c34f069a1f2400587f097570d3c05d8bab0f81303e42b85fd10d9300643680310f5d2f5e42f807900e60de23c4c7891801052e3c4814a97a31e245eb42cb8f120b2a16fc78905bd2ece3c48bb296971e245a54a658f1229925e5c78917951df63c4877c96ff1e245e84aff8f122bfa5bac78916fd299e3c48b7491cb1e244724a2f8f1228ba492c78914cd24163c489048d471e24351438f8f120e3a1e4c78907910f2e3c483ca86671e2419943c38f120f0a39dc7890e7502563c48094858f1e2416348ed8f12249242fc78911d901e63c4807882370d1408d47e98642220a198c34b10bd02e63c483db07ce018c097814f0d461fa41458331049202e403c41658986059426c4c0d8176302e1a7888285cf181c1734c09891e03241a7896b06021ac443e86f90eae2a8e4c0862092d717c42fb89768f2712043228545073215ec3c985ef0be625aa499c5fd0ddd22fe4998a630d29227e2ab86048f270e642208645090222fc55184228f131e4c2fe8788910f227c4438b1897cf0b6c2a785ea88f311e45f34ba186822e821efc3df07e51b2e32586ca980f065426e46cb8d960d4a173c34d05cd30160c289a49807060c4d24c018efa0df416c88ec8a3b183428e4bff85560eb25fec34d0b062a825fdc613013906f617d861303792fa63ad871d17d12fe637c898097ef120447a4be38cb2231c37389f697b71b9c371414b82962d2a5ebc38306fa0b4c4764bc78c162f5a4b8c58312e12ef6172834305f50b2e16f81ad145e23b416542df86fa0e0c16f88ec949b0d3c5264ba7974e0572582c04b16092db62268434954f0b9419742e7954e0b9c05f8be292cb111c024896492b3182c23b861a84330d8c10c401b8036026a464c613119114761a38958831b03d40c68108804f0c2421b80270a3a2c2a497c307060a0da44978bdb02712af60c8814885970b2c1bd420184022af25acc48312d10ef603183bc965700e41df4ae98af62ef2116c19500861374043822c9593) (ReplayFast.packedGroup 6 0x1ea63d48306856b151c4128325043623a434982bd10620ad42e181d313a10ad64748693064a086c2a382b5153e089c4ff87f88f6b1a5c41e44ed8d6628820ffc1ff0a3911fe2f483dd08db13b41504373932a17f422e427d8bfa1eb20abc37300f104f609e827d135a055c25b846d0bfa06944ab86a306f60d5c18281cd03f60fd63d683170fbd055e47d81af0f2e055c1868207079109f64af813d04fa0dec1ab88bd119a23ec12e830701d6296c23f81b7184a05a44778957039a0c5c1fa427d917a23ec35181a5033e1ed209eca47120a0e0c5e8837d0b821a8c0c3817f027a09f445684a108aa0fcc27b48ad917a23ec3dac30708ff03ac21789da84fb03a413e43c987860f2425a413d827a179c47d8383059a0df4351817f06ae2f444ab8905148e09742fe87b5027e278c3cb8325115a09f423f8809138909f6186827d02b122b65df8a0500251ed642b89570f6a1edc3e687cf064a202631f835a8f6b216c3da863f10b91ed64ab88ad0ea222ec404413d86fa0e0c5e8813d096e1ed209ec6a311f61e5c421813d04fa0c323dac37d07061a8c1668bd1120a170414e88fb13861ed424c84a90f2e210c09e8b7700c60f2a3dacbd1120a0a742e08383059a270c3d98a470f5e1ed431f89570f3e1e741ad8383059a2f4448285c1053a04fc25b89c314120c943d94a0997a2241414e85c107060b341be89c306ae255c23983250c1a0d243da863f155e26ea4e1c45b13491ffe3b887fe92371214514466785d60d7448d4085968a021433342178a06085c56d48419386147209dc21b0a86012430982eb06ba2e8c18b86b70d760734361865b13862f1428e813b108122de309835d174622dc31d49678ada160c498c9310a3920b60c980bd16b219f408448298902186a401c365143e222c52c47718bfa1fe2345c0490a9211141cc868b077e1b5c44087171462246216ac2d50a391c2e024897c8b9b12b44ce45b5862a0af441885c289df181c3ab87370eca186c2e6863308e613ba13fc06f0342301201ec5b90a82086c2c182b9182a173c1b183650e661cfc446869b04fe00f225dc48111021c5c3a98b5112b212ea1b0c6410c0e110424081df05490ca632086070de21bd445d87570e1618d430d84dd0b6a15b45a9429d86fa0e0c4df8183053a01e202cc57b0c1a185c11284fb0a7201643b8832912ce1d443ac888f11761b6c59885b90c6a282450c8361010d1dc602c851d059a15ec09f8771188e21ec3ac86db153220b23b8c0590ee214741668c470af6200c4148733153120a640185b9117620a258cc737153120a6397880280b32cc41ae80588f7317f43e247718f7220a429c8770905318fc41447718af621ec3ab87190ee22c6428e4771905209742bd887b0eb21b6c3a888bb0d820d0c1728771044a18dc50485b9010d1bb63148b2d0dd9136e26d84dc9517130454544db88c6136a23ac4750845313621182998832105c43f429785320a5a625c3450c262b8c1788c2c88f7105c23d8422989323142f34a1b85ea286c3d84b8585ea1fb658a87b08edf1dbc3f64789970a1e225fdc18f06ca059a4f9c2eb06ba184c19689f3119125a6244896882e7112421a416781ea059c2618172895712ac314478b91721cea371c78b0c59182e5fd8bbc8c13182430586e2923317cc20c891914590dc617783708d970bb436540878b9e021c2e64bb985de2ee2623c1af070531161be837b034a23b2043c087057d285e4b6834f155224dc54e86e2937b112421946118982184450b8b45010a05940cb49238a8226f2448c21b124622444e74c4386ae2262620c21b131d2f6658986f7110a29f449d4961892e18a247cc5050aad1fce15789608fdf128c47c451d8fde1fca08dc59f0a9a0a7c54340598c7e147202bc05900ae0bac08d47d18fca22f447087d117b12bb6576859a95f330f457c8380984707fc6118b26987f14ec3e44c3d836e0e02578c4e907011476578851c987717a42f5856517fd2e0e5c1884e9873111459f4bd997b20c2256fc6b10d5e1be44428ade97f315cc46347c38b56166400746fd8dfa1f0a5e9c129024a231a0d9c04d0366047a0fec04b03f92406303890092c70b944b14b9b836a115c090480b85ca202a16ec4fb0a760b724edc3cb07920f0c25c83ce82370bc408d480990ae21744ed880892c70cfc4b14b0d887609d40498120834706cc0d180788f4722341ba47a1961a196226cc085032e1362393c7a30f3a1e843934b8585922dd2042c08509b11e062ca8bd289af189c31485951709042e1228241118d021604284d680fb042403e810a8c9f193c3c0461d8b12187225ec6450979254619281df172225444e849c783c202fc44a4931859a15440ff82830bdb072411a4135972a04d403c44bb9262284c30d85ed0a262e6c1cf887e88db12dc0d281b70d46217c03c824913920ce423684ba829f053c5a548b18c8a271a3fac061172917c6221848101861fd42f888b11301271e19384430902030c0f1857b138e2fe43fa483183ca20c230ec1e90c390af602182bc986f0d5c1ba4873966221ca277c4bf07f613ba61ac1a5099213da619c07b06311896253862494ab16e452a89da98630d5c615407386f60df403988e4985f23941c04c2d824e04a443f4c2b86f60df40d288e487d70fac294408b85160a0c045816982f2)) (q (ReplayFast.packedGroup 6 0x17ec538811b130a0a8415785fb00621534302845b053e04545388a870b2615b45118b310bfa046c42486410c0e120430d87510d8222ec3ef8b550a861a643b88a8f096e1f141a889f311310a86018854d0bf60a7c302845b054a0a84038806f03621a9c16f8376854b17ec018854d053e29c454385930bd22ffc1bd411585b611b41fa85e916ea045448a40318bf600c42a9880f132a0b6c152845b0d4e2dd416d8af507ea013415083c717fe0f72152c031132a116c16d8553054a0e0408a891508fd0a96018899508b60b6c2a982ab08fd00c62f0880f109a25f44068a1d130a17ec2e38aff142a1dc415282d5070606a44c580310f3220dc42187ce942b2bfc50a80ce95ff0d0c1a38a89819e1dc250ec5fd10a928562e38589166219042db803090870e642208842931719040188bf70eba1d5c35986f5006a25343db42a583d2171c3068b310c8200c42408441054925f63be880e90bb1624604484d909a17f442e8854925f18a4497862690bb203c42485fd0bc2262c3b887df03c60c8454481bf12fa03c4056885c931717f43ef8849019e077c16e871d0df218a4239898b128d1786407845b036a18142f083828007000c02880a4939301bc60145e1836a23b42f0827f09ed22664ab877d8efa226404a82de93872ebc42a494981762d5a484c54d0aa61f8242ec0c9007224243e24843819207623ecc0c9037d1e7606781df0e1519f642d860710b90fd661d83808653153c59c413d8c522d7458e84970fb102d620c80b50849037e50686f11439033e183813d019e168c06f8932827b272418385a30652210c09e85e7015a0fd43ce8305039a252c37b85c1910a0b72225c2af1176108650a837a865304f42f389c90a0a2cc41fa84430206203c18380ad0bfa0c1422e81fb113e237c16a89e3130a0dec0c5848106ae0ca44a3420793ee146c4a485170afa108427f8c4c83eb255433e8ae4827b04f455b85fd03ea126c2568b5483eb18a409ec305040e07d4409813d117a2bfc22586ee853b0a742e089c287eb204c596830503f607344e485fd0a0a2c9444f82d505c22ae41fa880c965b0c140fd81cd08aa179c22d85fd13921eb4593c7df0e170c9438544ef8af618fc3028537060a16e40e684ef0e322bf24e4c5fd13922152592c45b036a278c44f492d83ea2f2a28ec20f1259055e0ab851c8297052c28e47058e0a14721dec3bd0a391fd63fa851c827b04f428e41fd83fa147257bcc230a392b6e593851c8ddb1bb428e425b84b61472163c2c70a3925064a0851c85c3309428e420b84161472045c08b0a39097612e82e085130a2428e4ab5956a1472006c00d0a392b5e5d3851c925f09744974ab7965a147254fcbd10a3902e605c851c95372ecc28e420f84ba083a2e9c25d0ba526e64dc851c94b72b5c28e48df91be147252ccaf70a390b0e161851c949f2d9c28e427984f21472267c4cf0a3929265ee851c948f2cbc28e45bd8b7a147251ecbc10a3928ce5db851c913b227428e400b8016147241fc83f0a39256e4ad851c874b0e9428e407780ee1472126c24d0a39069e0d3851c8273097409c474b8e961472004c25d0011266e4cd851c94532a6c28e4a23956e1472492c9250a39285e527851c939328cc28e47478e8e14723a4c7490a391a8e351851c9127224c28e4333866614724e0c9c90a39268e4d1851c8b83170428e48d991b21472030c0610a39017e02f851c84f709ec28e427784ee1472162c2c50a3901ae12e806a849f093c28e459d8b3a14722d9c25d0b65018e031851c8497092c28e42cd859a1472034c25d00d10a16142851c850f0a1c28e406580ca14722d8c5b10a390a0e141851c85170a2c28e45978b2e14722d3c5a70a3916b62d6851c83eb07d428e4207840e1472168c2d10a3907ee0fd851c85a70b4c28e4175864a05d2423c48111021c5c4e08b468ec3010c511410d843601244e88c27178a1d840ee8847056e0ac4325810d0cb12826401831c933f02c44cf49cb86ae30cc42f495388a213ca46bca3d0c4121de4a9862883b31834247842b0df61bd4359875703b2202a05bc0b71395142e22d84f709e60f6c1f9429990ee14720f6c8d70a3907660ec850b11b9076637a87570de207640f6860d05ca237416b85750b0e0a62502c6fb0d661492392c0491145094e39289ce8443088412981ca8f1301d40d08a66871f11341c74249849214721c7c433115e00941c746d38f121df2000c1d903da00020b7c17102dd0a06140851c80271b4c009437185c60dc40e882fa814b047c052812093ff06d44f1ca470a390dc617182fb110607841b841578492055a200ca85008e2d3c0cb84008d4f2dd41c0406d80da1a9a339c753142d0dc61b886728ee715fc3b949db80e201d40dc48fb85d60b5a347c27d0f61005624280148413082428e45a391f614720cdc5a30a39053e335868f0335052e005814f145e2d2c0a582490262053460e8bcb087127162288b96932722b448247058356264c295800b093212a45d28704935b2cf43ce45498a9221a21dec00b164a0ef45d38710920b2ef404e8477106123be30385890c4123a624b84a7072122b61718be88feb06bc24c81330fea057a418c87d0eae1aa4360888d05c61904303835d0686263443d8415090a28aa0fbc1f70a390c2e53988db17120c2a3fcca491779) (q (ReplayFast.packedGroup 6 0x2dfc2a943718ea21d7444686b306e102060ca8081021d173627585e88b8b0d2c2e1cc490aa512962528552897b0ae42c184bc8b7b0d3c24780c90cad108e1a788790ce5079638b88810902211c21181e51231152e0d78552897b152c25e45a1901a078c5fa4595869223d22a9c7b90f951536351837e836f06dc62241158dce045228fc23f050504360248325133e04320a8c63f02a1135e2dc863f0c0e0c84171821b0cde31045378ab30d261ccc3a886b90a020d940238a8512361d945a7860e896f15c4485447f83a2170a22ec2cd05c1113e3908a9884731544469845512de1d5400282388013189c00487c2881b0b8c2e243f9888e19e408743f580622e0205cc34d068600c43d8880d0352002c1fa8b7307f21c440318159026602e4003859715350fe60988a4702b20184032885f136e0e421fac00b16e626842de43dd869a2ad43dd43af8d92287a1d5c03114690dce38b88811462267c51642df89f213d4263845e853f035c4ad401585ca21ec306898d002a2ef209dc40d0b41046e1ae8bae81bf19041a78978811f030c247834f140a10aa018c5fd00621eb4407811b166204ec27d80df0c820a7c3b88c3f05aa0dec1ab8aa70bfa1f7c407811b166204ec27d80df0c820a7c3b88c3f05aa0e0c01882df06f605e40dc808f00e2154c57a42df901e046c598813b09f6037c320829f0ee230fc16a85fd0a0a0b2c406838306f62bfc55c8a2f0556270c1b987de853f0a7c424895f0236037c16f84890f710dce2a9847e85bf046c09d80cf0b12203c14f884909f614ec59880df0c82181c30d87510eae1d6c44787190e1e2e4428982df0316064c1c182db12be1eda16fc80f0bfa04ec27d853b1662046c06f8641088e13743ef83af0aa60b6c528847e853f046c09d8b3101be1904303880f09020a7c3b880cf0b120fe214fc3990902190430380c303de251c3fb82d50dee15b444282dd039a08ee1c1808b06f504ee09d85fd0b9a04ec2fe89091662046c06f87710476215414f8bab0f890a7e30280df006211743ef880f0bf60a7c01882db125211fc23683f5145e06b40278914827717f4024811b01be203c01888550a9a181422e813b05be12243e282cb12be20343b88aff11450b7e09d80df0062203c2a6860508ba2cc408d82df0ee2257c3e2835117aa0c940e6837304362744349888d127a310c5a643738c8224343ae869b13a10b7e3208323069a076c0bdc2e30d5904ee598811b01be033c44e87710476073452683dd0f89037e06f88490bfa1154302854d10aa037c42485fb0bfa1154302854d02761294239899505be2cc408d817b019e1dc43ef87c5037f02ec0df417b8c0e279c3ef413b886600941d583c5081a29d40bd84f881bf046c5988607101e135c302844f01be04ec29d837312a212dc3ef41ef8b120e6406181e903d607bc2fb85f316ca2c3a0f5c1e90b121bec37b86b3110a2f7c587413b81be0e6440784d70c0a113c222811b019e0b540f5877105c2030c4068787104a07643e240df89ae107440780df1446135c302844f10a9037e26b8605089e215406f84d70c0a113c2a1813b0b2a1dc209dc0df0a86135c302844f027617843ef40df89ae181422782df01be04ec28f85e1901e0b6c17a823b09ae181422782df166200c42fd85250d5222343e282cb169a0dec10989bf157d147e39287de847700c411d87d28277135c302844f05be215408d848f01860bd4222841d1662181c2fd829f150e15b446e896b15e628fa06fc771027602f406f413b901e135c3b88605089e107459885fb0bc221543e28325053e2a1c165880d060a147c09d45e1901e17843e38bbb0fc117863a787b70f2e1b4418240df89ae181422782df01be173650e85958e9e1f7a06fc11b091e17ec222841d1662181c42a829f150e15b44b589771832037c20c86b70cee1a543c383250219135e2a68a1d0aa614dc22282df0236203c1cc84d710ca030c3eb87750b2a0b540f582e10f6e07644064595818613ec1cc81e90b1223c42fb88ea89af154c08d8771019e17f44a887de85bf046c4078aff188a255c0dbc85f036e0b7a1b9c351187107ae40782d5188d046e4c28373132a046c28281eb00621a3c2fe87ef11be212426b8b2686e7046c0f58031087e1154227884906e6216c34780bd0732237c26b82dd0e3a1be443b44d7839a07a4182877086e707ac22a884906e6046c018868f10ca1e743b84373901e07ac1b984d709561eda26bc1eb101e113c25bc2db188e1f121b9c7cd17761f9a08dc1eb0bf628742a685fd0c0a115408d885a854b0a9c1c041eb83d60a944c28a1d0bf6046a152c5fd10b617f40f582a50c0a153442a42a58c5207ac2e385fd093610b43bf82a48543076c15042a58c06148442a41eb854a0dcc4c2884903d612dc2568628896f18a43c0862683d7203c01885fb0aa60b6c46285cd08da0fd44ed81ea86e7261420e803106e6171c15284b717b21f8a25bc2a500621ecc3cf89950bfa12dc20e845c896f00c425b42a580620a9413e44b789ae1eaa152c2a5096e17f442d8595118a1f122cac771019e077c3858848896f17f442d8bd910922d7431386290b2a126c5aa42a58bfa0a9446f885a87bb203c165880d06ba233a152c5fd10ca078c4c28c490f8a0a860c9834b12c904565708b110c1100c640780310a9a) (ReplayFast.packedGroup 6 0x21cc40d8ab5101a076421f88590e7603c420a41af806217fc42c4059819216240f4805903d61abc21488850bc5047e01880530f6206bc4068813036a047c1658552823f00c41218871023e131c42c411f89ea13cc207843f10be047c50b41af8062206c1728031048621c41a180530f6206bc5f782fd05aa0324164cac70aa506be01880530f620bd428281af102a1f940f7c2db077106be2e086ae80a71b04446839908c200c412188710f2220bc0f780c3088a206c171808f0aa606bc3fa8a17093220341ab83430c1a1bcc41d832d0e620cac17486af024604ac0e0815f0d02192c02986e7007e194a09ecadf0d621abc37c8885027a1462131c0310ab217aa121c961059105de0188b1481ff090c122887e81fb05dc07e817301fd068e0d1845114cd00ee1cc861304c6162c6258241018e00ec32843b9836a0e0a199c6a90d82199a164cb1f00620e44253899c853b13f42bb851484830cac571824117a50a3e164837884ff1f9c3f087930fb909d631f825d833a1f92074c0e90aa505c650387e482af217c19c413d8be6141c213411f83d2217206ec399060223c435885f30df22c8a02cc0c910a5000e0188003181d009e1e0869c801712ac2a9400380b2000c2fe845b102618a427180268007000c439800b00b229f449d87191631029614785ce80b3016400189850f26002a04cc3ed10fd0166001803108b6181447c8059103a026403ac1b501a1016604c88730016000c03a863f014a2ad44068059156a06d414e40a590e6002c00180990c7e181c22d80750ee2029443980030b361d5c2bd800300161c6449d40a58f7a06ac382852b01b211cc090804b07322eb43ea4099800621cc4c2800b00ea1dc40f4834d0c0e18fc14d407580ea116c2fe84ef10b501d632180cf0afe101400ec5b911c5000e001845310aa000c00e88db08a629cc10686ee803b000c229803110ae01d43b8800308a6007442a845b10e6114c0f685b90572026441e873f0d660ab204cc1ed069618a45ae8b1d0aa6127c5aa401d80ea002c3b8800308a6204c22d88730cfa216c04c834d0039026624085b90c8610fc4dd87590eb620943c386db0e1e2a6441e84b715b9007622d845310b612042dc8643087e040c00e876b0ec61da43b3869b0ea61b7438786db07721e1c1a788290ae20c8410d891306c60d9420084d8803b190c21f89f913aa12fc42d88250f0e2dac1ab8405003a0d3c1bc855305a60ccc26b80f102ad01d63b8800308a6215422d88730062303c321800b1026114c20e85b90fbe154445082e30eaa07340ff86d3101a1cbc19f80750ed6048c3598301015a03242a981a914fe174a03ac2e30c86184c397835d067e22a43b54003800601d450e4093951e154a03ac80f0bfa00c40da88d3004e09fc1fb83c508d613e41f980990705009e0da85fd0062142c27b806f01262a42001c003101d00760c581a91196154c38487530f81000e005800310e6287446985fd003a00c442b401d883a2dc42408ad90c0e185c3ef89a90b7210142c185810ae223444128787019e2ad45a783e50ee22dac30f400390e6261400186050bfa067442a88d303da14dc32185b90fbe086c15c8a850e66223c45d8b930e5e18c440689d50c4e18a41ab85ab0b322f92001c985000604f440b4003930a17f400188d310a9000e0da86050062155c0f6801d004e00cc0528003001201c404889bf15f1009e03a818304ba2be200ec1b5134a047c04883828017212422c802702e2212422c801d0062040c00586050a6e09d419080dd038a07b2005c00b130909d617a822510ce1fec0e28ab70c522d7424d86ea838b086c2e288110d2a21e41564171803a21242828459044a0476018889e81bb00c408e401d803a2122068c2cd07050076407800b01a226140188c0f0bfa2d74314849b0fbe1b4c406801d156e2d5200ec4590bfa234c00e80ad12c62152068c459004d002e005845313b1002e005881280a305c4043400b90e6002c0ce863f0c0e00c40da8027038a17f40288a8d11a62c2c06880dd0e5a0f7428584bf13f21d8c3a9861f08e610cc13a84f8838b0714005802705ea21cc0ce863f0fba234c425805909f6203461f845c838b002c112884900a317f430281b50062155c49381c501a2014408f803300de09fc285405180a201bc04984f909ee12541fb41c5836a2e6c21a8051092a01bc04983f709ed009e30287710bce038c013419d8062303a005c0311092002c607411d98022062005c11d0c0a17f429b887315b216e4303880f104a1f7c3c38405001627e452b819d0b062a2208ecad910e60474302860f0aa2205a0cec3210ed61d8c35f84231882154c0788aac801715042dc8ad90c0e002c0ce84d10eb21b6c0e244d195b2186a0cec4890c12134c268855307261b8406e81a90e6e048436c8b2a80171e1c4128ad90c2e160c2c08571019e2d3c3b883e50f82154c06e8aad001626ec2398434801703745b5800b02962b5c01986ef00c606721f2c5410b721d6436d84050ba104760188ad910e6303c307811d07ca17f44b3885487cb2b64303861b0062303c0adc7590db62a6208ec47309121824457855301ba06a45568ac31786047401980a90096060c0ad89b907ca01a2307c4fb0af6181c54c87350e2e1d4c574861b0726182623984890876180e06e85528bc3))))) (q (q (q (ReplayFast.packedGroup 6 0xe4424a85e7093211ac12180970b6617642ea847301361ec42ab8221045d026e01881b7101a21642d2856d048600c443883510c1a02f431087570dea1d7434487510d821e44417835d09ea0bca04bc20d00620aac622881a800b026c2ea85d9012e090c1f385650226088411a82a900620e4424a8223000a08343aa85b2841b204c61489e28227025c018851c813700c404d87ed09be025a04dc24307ce025c04d82210226083440989ff0b66153c117c90f160a1d52106c24307ce025c04d822102260b442ee85b3041a149c48783a88443080c2d981fa8227026c04b83e70486204c16d8201185213ac2f4854f022616cc153899a84030b6c121838113c616cc2a78203059e061415380050445044601885a906da183c2d28c29081e117c27b409b812e0f9c1218031079a165c10086090fda204c16d81f100d626cc08884e909ce2bc4224842f0bd20c2411885ab0136183a0f8c54b0705044604b80310c12204c16d87ed0402159c2cb83e7094a044403583cb03e206140e582210bb608bc57c8c29013613dc0c380788c1f0dbc1b680788c13025c0f788128c0b21c443487ff11de0a9638d8258840300c440d82a50bba0f3404b83e7048600c41c1854b036a26cc10087ec854b001404b881305b617a458384eb054a088a28ec7ed09bf07bc40d41858bd208f4207804e806706d41f382430065025e018881b00621f94121860907ce06d419087ff00670f7c2ef855708d6137c26989b3012e14740c289c50065177e0da8c45070618144764557848600c4438877d101a18341ef826d036a1f942b684730c421d44446860f09ee177c2078381134a155c078807906da086c577460f8062182e22888588c1300c43d88031064a1f92089c2cf0b6620fc08988d88c0b036c58d830c8bff20bc3c888690fca1a2c256426d84da21c219fc80d067e1ffa107c8650959008e1828307041e008c07745a785b60b2209ec2e305b6090c018884f08820e642d38601027a0b243d2413d8b4e07a42b6813d05c62254180833f0bfd18060f480c912960d2c47f45ff8b8e20343be8177095917ee030815e8bc701840b045d782be09dc19c45d38c062db22e1c1e3122e2b322e0c21f0cc910d619984348877180c252843a80a316e43a88759111e22ec36d887513f201444ea433b84960034099833a8b6b12c43144553818622044798a62808f10142208481043626a42dc86070f7e16042b888d107de2d3c3da8046837304c4523413f827e06e225cc13f097103be09f80ee80d704fc0354067827e019a0acc1590aa5057e0af855282bb05742a944a98952154a24cc4990aa5067e0cf855280c301842a9406380c6154a02ec05d0aa5036606c855281cf039c2a940e581ca154a0d6c1ad0aa506a60d48552896312c42a940cd819a154a06ac0d50aa5034e069855281b7036c2a9406580ca154a257c4af0aa512ce2598552826704cc2a9415582aa154a097c12f0aa505360a68552826304c42a943778c5e0dda2d5c62f0c01133631784cc875b18bc1d645a98c7a21ca1b7c36f10e50db61b6887286d70dac43945a58bfe21ca086c4450219042e1a2810a84830d14120408582ca0212188c3110b690dc61908370807b0c9401e407d93d201f20e2c321117d063e19081c482cf063c0b34057868a015a1e3c543184d02de06480b6800307a4000429186c60a4212dc3c704b516461a88b3e8b170d3c4a44577888620b22b5c2cd15ed157e1a1855e8ac711045c64559864630320a4c48302910f9601883e487eb18541fa455782f227222a4c5470ee514ae322891a88eb105c23a4519864e271a28ac34d0c39142e19289d08a0f110c5ac4505819e2922045c095011513d6222877889df0b4452d44e3819e2e7226cc0310b5105de17a817689a700c45be44d1819e28f2200c0310b490f7e0678400811b02341ef40038bf6000a24fc5990ad512462a0884f0ffe032424f4295852a1e3a1eac49107a912de3c880310f1912b63d880310f5d12ae41780311055129e256894085830b042c886a4893f0b8c19081db057222920dec8bb0d820b941a181bd0de5052605e8193029112761e387f0893700ac016898e88b70724142445980fe175a21bc60d05ca2832214c0bb0186170a213c7ff162a220a179c2eb00ae2af453442458cb2231c325824505e627b2113c88b044d10062d18b8e82c305842a943f786421f921f2c4830902154c1f2887087eb15dc2b143e5963e2da431443dd903e1d0c5d040b9820602e41fa43bd92be154a1a3c321006a1d0c40f414b8aa619043c8882f0ffe20541908905068e052c4064347915a154c3208791105e24141de880c84db0d1c406410b84e609b402d810a878b2d8401885488783127c2a943b9925a10da199c49d0aa50ab61a682ac85970b8c1a1860b0de5091e263878b08e107ae250892a81d70924614837c81af035c07586ee83b302b405d84a502e5009e195832d048e04a401341af869e0d0c609855283570d0c1998bbc80b307a460b897e80a700c420e80530d52016405687a50192154c0d58499035e13d4207881b03b220340998b9483b32fbc4ff41af893211bc0ae411f898e254a02cc6a90062090c43886f3101a0b8c4418b0f07ea1fd440d405380620e6412188710f2220bc44680530f62047c239849908d6154c0648059035e) (ReplayFast.packedGroup 6 0x164274803b0c82181c1b6858900621f4442788290eae1c6401887d1109e2fc41b6403b806200ec25684e900b20db41ac824504b2016c29e80c680b70d64409825904ba0b6c1c1837b125e05e41bb8071027d00ee01d800310d900ee049803b06b200c44098059096e12ac02d8269119a213a134c35109d219041b684890c0e187c3ab87190b120f140ef851b053a26243ae86a1104e1d44360839f00321df4406405b80b200ec1ac809306a20db42c4803100b61f44427405b89d219042db836c8077024c0188103096e12ac274881300b20bd41b681c7048a077c3be84fb0a7a0f94406834505d60d7422082dd0ac61c5438e87230dae1b0445a805b0cce015c2df803a8127024c02c41838b7e198202cc19d04d21ffc02c818306d905262768a5e80b30db40a4826904ba21b430b881300b207bc3ff84e90c2e0d2c244860484d30674134824506b1046e274811b06d909a61ac819d06da21b412187ff04d205261b687ff03d212ac40982a50a2a16240a48031000612b4193827105c60ab435486af111a196c44281210ec22b34024839d0e9a1dec157843b86ae13d2138c00306da185c138414988d61ffc28a836d054a204c42781490a960f1421d84ad009208943ff8a1b069a16240f484ab05c60ab42e186a90d5e0e74446865b0ec21d343f9877a82930db41a684e90c8223dc0a4875c88d71ffc28a846b05490d861b0836c88d70d341b6858906420b8c2354245848a21b228ac51506b10a9640982a50a96303c59d825c854b1ffc28a8359069a13a41b68641054a23da28ac259181d134607484d088df0ccc237815c89a30c3445e84d08a270e640f24109821e042402280f30cd61972162c14d0671039e0738710826b0b4c35182c5025e04d42ab815888d31e4c2564459853205c2200c0030f660c9c1b683fd843613ec171854703c625ec4d886a90d5e223c442891d0b9229aa1ebc2cd05910eae1e0872a840308043d8435990e200c4437432f8f260db2118c19f046109c61e28270813f027c234432b8c2e2774314429785d60d6418c40e5860e034c07283ca84e300c43d7886f064e2b6428a426f95b221ea02cc7ff10e21fb402c426b8ffe1fb43d2889484b3189c31483c10801060e0c1825884d307a424186010bee1472122c3ab109d075e00187e483071c7c0a4c6b3055905060788564818f13ec58983990df61bdc344888505ba144c13582690291016e1cc848309f624ec53c87150e3e1c7438c85ef082e106436086a10df2252c063805b01fe0cbc19581830282049414b81d704de1164122405b80b60ff41eb418384e205041974117830605e408b456584260c7a103c0d9019a1c4206ec39908821bec38f847514061b9c06e80cb040d155e031871087cf16c41f345378c4e250c3144527819e296228ec44114ed13de05e848f088a0e6446b44f58a960dfa276c4a1182113a6598807289cf1d5c38c83990a35137e60784b583c6151c2bd85bc887712942a584570c0610ec27c8b9b07b22a9224bc86506d911ae1b683c50732170a1b7c54b06dd117e2bd8343183e21ec3ee84ed0eb9114e06783df0f6110be24b87da87cf16743ed43af86da0f141cc8bc90a2d04861b68545181d02a61a7848f088a265a048c061003605640488121022e114c054401b80c205840ac8133026212d44e0801b075d0f260d483790d4604bc19c824b04ee05640af80d9019a0f221d7c24b07910dbe1c1837d06de1a8a1d4c12f0bad025e25284570c06025a1c5c54b153d09ee09985fb02be217c13d8338870306b45ca411f892e06d408f436d943a21a2083c30906d6222c0838a0886d7222c179822a861320d44c18785075e0e2a179c29100d90b3e463887f01e62d0a154c4af00ca0582120cb95025e01e2118c1ad00f108be1bd837d058a30a2101c0a902b1080619284050edd008e0678845000630ac011401f850e0a0c00f806680bf21b42a288688037017c1f383db00360a2a0c2c00310e1044647087288137013442f409788762e7c0b0405382620572019c0050bc900661ae8240800b00c440d8019006200cc269886907ce0e4426c824310e211cc27d8053101a09b430689df0009014e1b58b34800b00143ff803100660f9c12187e505b607c43e889b2800b090c01888710066134c43484d9000a15b4239834d03d214ec4d54019848600c4438803309a61364239881b00321ffc1a686048067001401880971036014c00c886900661ffa04bc03100e7169442c40538062090c43880050ada11cc0cd84d308d6125424c884f00a61ffc04b8019022207bc2ab405386a20324441887d0eae188442c86070b4900ce018849500a6213a00cc01903de00ca00cc473048600c400c85e7092a12943e8803110e200c430384d310d2136427d835113bd006604b856d08e6090c01885c7044201cc0cd8201003221c4417879109a612b43f2849906a202f404d86b70cee1a54086401985b6153c1018bed00320612100c0730b2614dc2a1809707ce00c43f282db0b9a0802039c03100e614ec4344073844200142b68473048600c42e38871105e12b4434860709f624ec1cc8a790e2a1c7452185f7111a1be427a842b017a126426c895104da1f944e580728443171c22284ac841b00c42e385fe8227115c5cb409b91021d4c55140978062206c01883e70aca)) (q (ReplayFast.packedGroup 6 0xec2ac834f01761aa435886af111a1b0416b865f110a0fb4065880d1396247c075818b0672069c091814281970d7420a881f065a03cc10e8129082500ee224803a8103178c42f403b894a152c0a4401b82e200ec0ce8017019e006c00f87ff01021eac58b8783014b111c202836d0a8a0b8c2bd84e90c82181c00b84fb0b722a640288a57148a1ccc39f87350c362564261888f05ae198c38b84d510ea2bf417b810881030db42bd8017019e13a4320860704fa20a42218b1701861d443ae87570eb217c43fb88a71176198c38c86db0a1e0e1c1cf8417083227a40a9808107e22f8c05286348077007c1b6884f0f26005c1b684fb0076026614c87fe80770db4427839909d2007c240801b0f621e4441786410c0e005c17a87a505c6251c3fb86f10df615d42c38bb905ae1acc20b858f04d5007e00d84e9002e0db400f825d0fce1f743cf8643118614da00fc01f033a006c4c284e90c86204c00b80d1031600ec3d5862908e6255438686db14fa2a6202cc4b3075500ee27485b90c860db453e840511c5007e427801b0f62110c4388791105e13a400b836d003e303c32185390b720e6420288c311c61a342b787ff0fda030c171805913ae1b3c01d8355084e0ba435980dc807713a41ae803a80b30db427485b90c861014471856f0afa0e6429c84fb088610ac50786f10df6011444788bb17f621d454588c680af01e41248338803f005c46f401b803e185c00d827f04b9006e00f836d00ae06742bd84e91026005c16686410c0e185c1ef87ff09f614e4197878300a21f0455081a9100e1d2442f80610036268c37e4057803e213c00b83df0ffe0b8c2408791105e13a4320860710260db427d8057181e02e422083990b6e26ec3a08a3b0aea161c3ab84190e32163c16e405786da13ec27486410c0e005c2bd853900a220a200fc1710bce0db4274801f033a190c20285b911c615b4313898480770db427d83990a7613a42dc84050daa0e24017864311c615bc2be861304a61cbc10e876311021c5c51b84750131007e1b683990a7613ec4098017059a0f7c3ff8871003e303c2aa83d70192120c4a68a0f0dee00e444288aa803f005c40982cd07be1ffc1b6813d1126218412d83d7133603440d88169003d008e21983d914bd00765a48b290669005e02b801d0076005c15c836d03be08942bf8003023a1a3c22a8325129e179a00ec4e90076190c00b836d080a1524399888f127d005e2748813007605c400b86070c7e007402c88bb1862275200bc0cb02e2015c00e801708aa2e1c3f78110802f0db401d8057019613a4409801d0a7213ec001868f0bfa15fc2f383991276111438a871d10b61e1c41286c10df2002c23d8023017a005c4978b230856203420c848d01250076065805702e200742fe88e1117a035c59b401d8bce13a401d8643080a0db401d857f003a13a2065c4e906da00ec3ff81e90196181c31f834d1611032e3ff80ff0196261402b40cb86da00ec02b82e300160d2c443809f8646017e001868e80af13a401d836d00ae054406587d1013e015c3f2803b09d218fc1b680cb0b8e017c409857f0ffe03a40f4834d05c6115c4358b0f015a261c5cd409f80ae00ec06585c700be1e44417809f0fa21ffa04fc03b080a13a431f860706da15fc0f4834d0f920b8c490886b12e617cc27e84ff0ea21d5c58782b3057622ec38c8afb0a360e5c1ce83ef0d0e191c23b809e80af032c438884509d204343ff836d0076171c02f805703be15fc15c864301962334100410d86da00ec2bf8057057213a432188fc80af032c438841d0076171c02f8791105e13a41b6857f0fca1f443ff80ff03d2171417184a3021a015c3f682fb0d5e221428d8393137a216202bc4a310260b8c20e85c50b8e06d422b86d309f213cc40684bf00ae0c040568b0c80af0d7430986a90d5e1b0445d869f00ae232431d85cb04e5043620e832a81ff00ec20284e906da28e43ff40cb807613a41b680cb02a20db401d884f019613a4303863f01fe1ffc2bf810d06a2123c490829b0eae073437a87191762306a086c0cb06da00ec42784e90c0e18fc41180ff83d20d3414d40cb86da00ec27485b9083613a4409887106da00ec2bf884f12761c6439b8a990e2a223c4e7871d0df21b0427d85b90732171c02f8791105e1f9410e80cb05ea1a340e38017185602f42228357125e2c8c215880d0bee17bc246834507ea30b419640cb80760db4274884f0afe24ec38a888f139e08743f288130e3e1acc45d86c109f616e43c8882f0ffe07a4171826b0da6203419f861312c60d74541832d17720324065863b082e05ac32440e9807613a431f836d0ffe1fb4206405986da00ec29c84e90b7218fc2bf87150e661d4457e8265154100ee60780e901fe0db401d895102e100ee02c803117060db401d80e909d2181c07f88130206088425b84ab0b1214ec49d85910e2a1c7c089888d0cc61a6c086817082270b6c0f840ff8076204c01880590f62044c01d805901fe177c01880e902e20f141b681df0c2e1df413684e90b12123c27388ee8227044c42740ff807607ba07cc0f90e2103a601d80db86b2090c60740c78c2623ea049c34501fe199a02dc0db01d21eaa01dcc0f09d20db401d860701260d4424489e700b5024e018805901260ef4427409380b613a41b0803a80b7) (q (ReplayFast.packedGroup 6 0x1b944cf82f3144a0daa042c01709d2207c18384e31019019600d83250046110c274801706da1dac3b186630d7e220451883088087019400d832509d2008c22186410c0e0db400b80c10162021438387130e121c3c44688bb0cc61a6c5fd888103ca041c2848511083e010c5a185f9062608a2042c0b10182019400d832509d2008c22184810c82181c1b68017010a1dac3b187650d7e1a6c0f285090a22107c116866d0f0a1b2a042c0b1018213a4011844300361204320860706da059404284ff03a60bb404386690e2e26ba042c0b101820db42c385750046110c24084e90c82181c558887f09820212043c6950d6e0c942748023002e08b4179822680cb006c19284e90046110c24086410c0e0db400b84bb10521adc33b86950e121d8c3ab81650dea2d4403e80c100ca041c2018c0680fb008c27486410c0e20a43ab86f500360c94221801706da1fdc1d0830880cb006c1b6802309d2190430388290eae1c64509844309021bd45a884bb0ec61c240b287510d2a19dc35b8325002e030451681070c9a107c11686cd0a1a031c1a94035803600d440d401b883a006c0114035802e0f7c3ff8035069e0d0c0d48a9f101900d63c8882f004613a4320860714160db2011c0230bce005c01a8065019e01f446a868e80fb000c032c035002e01f40328b850075019603e808700ca021c03e80350d1a1fb2043c07d0f620c9401a407d806a204c00b81b507be1ffc06883f680db06d43f2874906760d9c42f8207034601841018a52806b00d40018017006a204c03681b5153d01b600b803507be203403687ff00fa21c41a1811a80fb002c00b803507be203403687ff06da1684354888d00da005c01a83df0ffe13a41ae837480db005c01a8813036a01f201ac813002e00d41c5801709d2008c40980350a96021c06880cf0ee200c4036836d101a0b8c57f80bd113621f43ab859b181d02f600b80cf0ee213a41b6819d0f3e09d422f409989d2181c1b6863f0af6186c3ae87570d661c6456082fe812f0ea43514087902600d42a58017153e021a045c16102ba018c0988133001a1c42043c80d0116005c04b84d9000a021c0368023102600d42a5822105be0fec04c4097810e0894036822101320fec04b40998f6201241b68399078a08943c8882f041a0efc24586df0dae198c1b940979026005c16a8262812b1864515408b981e13a4043880900d9021e40980350a96005c03ec0d10fc901b63478017102600ec01a854b06da034443285370fcd019600b87e501321ec41b680cb181e08841cc808e806b005c409803505c208bc04a8a9e806b0db4406803500ca01b43ff84b5041d01b64068065069213a4309836d002e114c27b8017019e13a440680650c2e00d41b6856d0aea161c1f1806d0d8a1ae45d1406d802e033c2298349105e13a4409806d0de2123c05e871505aa199c11f8283039a0eba036c2eb09d20d743098017111a1b040be881f042a009a032c80d006a1a3c00b849700771ffc0678871156e23a4314403586da00ec24780350ffe0324379855f0d5215d42c386c1086e01b201ac34909d2184c1b6801708a605c427b8813002e15b401a403b89d2184c00b868f00760d041728a210d521abc3608a0d110a274c1218c0f00ca0db42be856f00db0b941a084e90c26005c1ae83dd0cce0a4c071406592760db201dc4590ffd00d60fd82cd1336022c1c140239026008c0da809706da00ec00b80230006021c22b80650ffe06d403680350d52223403e886c81c70704013407d986e285a03ac85f142d01b6274801700ca1ffc1a78003102a2aec1b64035869e00d2032c0e311b60ee41864023802e008c28287fe804700ec03e84ad00920c9c25b80ff0a96005c252836d03c60f1427480750c0e0b8c011880d06862ef41ae81ab068e1aa43578293111a1b0432d883b065a2fac036812300f6020c0af815d00ca02b44f183f317b60be2011c07d01fe152c25280eb08aa008a03ec07500760f140748343101a03fc00b8109015a1c9c193807c8213152c252816102ba0184097885f0a9901f61b684e9007618fc30382e30f7e15ec25281e3078a185c20e897b0d521ac4357887d11762ea433d865b110a1d5c4fb8b5f1426186c1c983d10926118c4da8365062201f421f843281ff00ec1b683c500ea0d3c07481bf095903ae0db886c81d30db401d81e300ea13a42bd863f10d600d203ac017010e01d454440e78bfa0ad203ac017010e00c403a845501d2039a03ac07510dd03a634780bb00762114200887081bb0c6c18e82ef100501d62518a810dc500ee03a87d500ea075c01d40019016049c000403b80ea1e7c00b80dd0fce00ec3f280db08aa1dc406580e7894a152c011c02309f103762518a8107ce18b2065c36d09d20d3c2ac88970b35021e422887080eb021c001881b010e005c03a4087810e21144e940878076005c274836d0af618fc40982cd01b61ffc06587ed05c2255c1718aff10f614e42dc8aed16061d443ac802d051a1b0445d86db0c6e021a06dc0cf0fa1032e00b87ff01960d0c22e880c81af035407340cb802e00ec274863f06da166c3a8875d0d6611743ff888d093622ec36084e9002e203440282ca807709740ce881b181e07bc60780db033a1f4425b84ab0ffe0b8c3d88b1509d2005c168860706da107427d853b10b2) (ReplayFast.packedGroup 6 0x25840658626827304cc09c83048117022c04b82070496050c14141ed809a2f5a0f5cb5b0c49031e05280c68183010c060409785a6217c04b41e986ce0a3a0f2c499033d078e31380cb078218a20d6c34b11cd020604083e101fd068625e8583118106262718012826f02b400940fb9222068407d84cb026e06220cfc13304f6015e0d6819f10be015a060c0c100420a2a0efc4b10ba5075e258862c8047008c607408981120a0209ac1350505050635f814083a7076c53d41c7826611bc23841c1901a06fe03e8a9e800327ac00041bd893a00020d8c1eb000106ae24f8000834f2f9c00041a3847200020cdc3290001061614f800080130024000413b827600020beca4f000105ee0ff800082f3134c0004175945200020b5c925000105a62d6800082af0824000415583da00020a9c5af000105461858000829724c40004149841600020a1c1f7000104fe4698000827b15ac000413196f20002093cadb0001048658e8000823b29b4000411b87d6000208acb630001044e144800082232c14000410d89de0002084c2790001041e267800081ff2a1c00040eb979a0002070c0e1000103a60fc800081cf249c00040e3874a000206dc24d000103663a58000819b2c8400040cb95ce0002063ca97000103064208000817b257400040b18b320002052c1f300010266102800081230e8c0004085874e0002040c5210001017e291800080b314a4000404383360002011c54f0001007e2cf800080371544000401788e61654252401392b6000600b80130002208400d801f15022adc00880070101006e000882f00b212aa000c0130bce02143ff80170002000c00d805f008613a4190802306da078c45683590f6602ec1fe401b802e006c02fca81156e007c028c011000e003c499401f802e129a00dc36d033a14e427480230c8613ec021801700be006c00f86070f8215ec028405f833a010c0658984800302143ff801700022964438400185c60db427480430046005c3038641069e1f043a8875d111a1b0445d86b30ab2007c02f87b1012220341ae835f0cce1cbc464832d0ac2216425f81270002113439d80c501e20a540e0831e8123204c00b8ab4810b005c2824065918e0b3c10a82bc8087204c009801706da010c410882f09561bb4419857b06da000c3d3838d070e0e240118065088e2792040c00f0709016600b80cf0ee20b8c1b684e9071a0e1c4198ba90e2a2ba2021c05900850196018812080c70734030828a8087274c01184e90c820db400b804300ca018c06d87ff064602140ce8c0f096e0204043c33b01ae021c0cf81ad00fa01e442f84d9049204cc19c408785aa022c03f8597049e0a1c030815502ad02161b684fb064614e4042849b14c22862042c3230046004c0524081901a0d741a18993013a11dc41881bd15921d4408a407f81160aa4199839080c7010c00b84e906da018c4388359064a033c3b882e309f6039c537406380ca005c03f836d03c6010c19382f5004613a43208017112212dc4c9880d00c613a41b688910339018e1128017004613a40a5886d095e0ccc16a806280ff13443ff407d833e06b4351885f00f20924162828680ef067c351404380b2019402187b3004613a4320860706da1db427d801708a61ffc3d884ad112215ec29c80510c3609bc239872715861eb2021c0650006005c229801b003e010c01184e90c821ffc00b81a90c060aa4001836d044a0c844488815029621b44c9833305aa2034031c39109b2093c006828300ee018c10840658026179a02cc5b50026005c3148ab700b1010e1eb87e4806b02041bc401f8f22000c3b6401b830a1eca009c0350062303c20e80350036005c067877100860324011848306da004c00f81e314fa27ba021c023083a004c00f836d002e00d4067877110ca005c01a80cf0ee213a420e88130036010c01186430026007c190835a80872adc4068629156a26b200dc017006a033c3b88023083a004c00f87951066006a01ac023002613a400b8871006a190c0214035802621c400b80350087237c4364035806a008c02188c306d9010e00b80430ffe168c3d4404380461074009801f06da219401ac013002e114c3ff8023083a007c01a87d906d900d6011841d0026007c00b84530ffe0c843d8841d102606a400b84530ffe008c009801f102a21c41b682e3006a21b416a889316f613ec29e821b06fe15741ab893506ea1adc35d87170cb61a444f085170ffa2b541cf807f058100d6011841d0026007c4178791002e114c3ff801b804613a41b689990e4624fa009c01706da006c01a80cf0ee221941b6801b002e00d406787710062008c26f8469002e00d4067877100360c84274841d006a203c0d4836d0036005c067877103c600c401184810c82185c3fc880d0792217c04880ad01b2033404c801302f500d640980350f62008c021836d02ea006a021c023090213a430386410086187c3ae86b30ea2223400d80350f620c9429287ff04360212021c82f006a1ec400d807d035e1e442e383c500360c94274802308861204320801706da010c032851300921a2c20386b70cee1a54043407d803600d43d8832509d2008c2218791105e120432086070c2e0db443683e31162151c25d88290d6e19dc38487630ea21d5c03e81650816086438c80c101621964509864a810f)))) (q (q (ReplayFast.packedGroup 6 0xe542f988d10126192c43f84c30d0215cc0c1812d04c2051a00ec53f0c861b5c38487350ec60072023c2b90642086c2e88697102100a608184050a7e190c2dc8791005211cc02387690ece1c3c36d84dd15ba17442dd84c30576065a023c5c7005212cc0808b7b0fca06a442c8643160220340f484cd0356095c103824105b2269c02e80f914a500a63f281a910b2190c2dc862b0ada032c54c873311762c04406813301f611c447284bf15960de2010c41d0b8e00843148169005208942ad8080805318a40b487e5059a05ec093828307d2072409e82330096019a00ac01f00021ffc00c841d0f621e9458b8015035a078a00ac4050a7e190c2dc85c70f22107431484730042064c3bb85770a0e1cf41fc8707008a223445d80f500290086314816916f612cc07f855b059a05ec0be8021024d007e00c811d10d900762dc8a8b080a2a6401485d10b7616142b982bb1526231c1f781631529006600088710ffe181c32080190b7214fc20280d7003a1904417879105c6007c3f28321008d007e3208607059a0f5c55c8aaf0f8100764388001003226a42b685b90ffe181c320853f080a035c240841d0f621e9458b80df15a2070200cc00110e21ffc00c84810c820d344dd875d0d661104436801d0eae1bd43f5875b0e1e1d4445d888f0d82181c4178791055a1f9401182db003e03240748bc712ea2d1c0e681e703aa17cc1ca823510fe084c2df8535076214ba00fc2e302060594308801f101a0d74178832d016e19240f38300803f06a40f4837901362bd200ec7b102ee265a00cc00110e21ffc00c886d105e1e4420e800d01721f9200cc86d05aa010c000844110e2120432087ff083a1ec43d2817701be2b44406800d0f621f94024807d0ffe10743d28379038a018c42f401585220afa006cc0f05b601a2000c84f001a00543ff80010032171c29f86430fca0c841ad818f101a18a452e824f168213340d54019848a0032000c0010b72190c3c8882f109e14fc202805305c621640ef801d101a0d743098b0114aa1dac3b385850ae61b1c36d80190576174200ec01f15a618a400e8a5c803f11345b68789178629745a080788003303c011801f00020b6c2f583db08d9014e0b486ed094e0b340bd8127019a0a0c03381c90279005600680150ffe1ec43f2832b0542055200ac7ed001a00543ff8791105e1ec4427819302d6014c2e2806b8a7e101432185b905c6064c05d8447139a1aac4c886a90d621abc07a804511761c3c36d8a8b090e1b842dd8bf880a721643218629059a05ec2398a5d12aa28cc0be8707101a10b453240158fda00340b58643105e1ec43ff884f0a7e101437681d705c61714214856d01961b84399873f111a22ec3598b01060620340f38133026900360298015020600343c8882f10e21ffc3f2834f0f82086c1b8400d802a014c0d488710ffe213c3f28603064201ac03b886d10122164406844d00fe10d407381b9001a0f2a035c32105c619041a681db00d61ab203bc641105e1e44043880d013a01ae5b78858802b014c0358015109d01ae3f688710f622eac3ff4015802a190c3c8882f10e21ec43ff87e50c0e308401e8913101a2ae403b8a9e802b1fb443887b10ffe1f940248015069a228a00ac21b0c8221b44178791010e20341a1893906ba02745c581890d6e1af426a88310d861d4c33d801515c9014e029884e80d305ec60780230181014e3ff806900a616e432188710c0e1f04202853f0ea2035c45d82cd0841014e0298023181e0b6c08880690ffe00dc048834b10e2181c32087c105c61d4444686c111762164226806b101a0d7433388c915c608fc25f8123087a02ac07881310e2215940e5406b981e008c16d8091022202540de806b08da12e43cd885f136d025660782db00460e3c052890304a207b2034c05307ae06a430182c906fa239416c811702fe012c0ae8159095e01a2048c04302f617b414140538ffe1fb402980910c8616e43f688710c0e101429f809501af160c1a68a44812b0b8c29f84050c0e20bc3c886430b72035c4068343013a0d745808a45031212143b586bf0d8e025439c40d782f60b3402b833b06fe035c42f807f00c2044a02bc17b0462015c0a682c280a71fb43ff8053012321c45d587b080a7008c60787ed0ffe0b8c04288710c0e19041a680910272059c029880c82cf0d343d8882f0f220d740c4883102ce04ba0c4c64107a6241c5554167815e02fc1ae834d0c82181c41882e717c21d443ae86810d82059c513413988e612bc19986ad072207340cd4091815a035c09780a510fa22cc02f40538872024409c839103362d04098823100a504e60998381038d021616d8043020e05ec1458085050601840e4804f046d039608e886d0d1a308440681890272032c3158b7b168213340d5825701c905ae08e8c0e826b272c19b412f884e1ec2045c63f0c0e152c1908809122620341ab808b095212641c881530e8e0cd4127816b040e04d2045c08b033e054a01ec63f0079025e3ff87b106de086c1718541064e152c303863f122630841ab880d06f20abc3518097136204bc2548499039a0ce41c88277022507ce3af86f28173120410d81030c82181c05c83710c3d07c6192821b0ea21d7444686631686037209cc3cd027103a61a7890081a70c1418380d301d1066633f81988287) (ReplayFast.packedGroup 6 0x17f442b86430ee2003c20287ad088e2c5c00a815510b5003e00080310bfa215c321877105c61bb442d86070a7e1eb44128787088e2c5c0078b6b0022005c3ef89130f7e135c1b280f3003e001433a8693106a1e842854005843616e4171888f000a140445a401f8c0e14ac2c0815a800b190c5c98005169e07844d8401780360b340bd805702ea0de411e81c90112217a008c6ed00021dc442d800f16d61e1c29f86070c8616e405680bf015e0bdc00887df0a161a4c34a888f11761d4c45a8a8b0a561312008c01b059a05ec02b8063006a05d41bc810906660a9c0088222801f2c5c2238787104a14fc20280010ee2181c32185b905c629142b685710b02052c3ef80490436244c3df84d706ca00343f489910d5206541f78b92801b03cc32180bf020a001433a86930e0e136c03240058c8616e444788bb042e2a2c43f400180e6000400281b50ffe0034007853f002e007c4388023031e10742484023800200140da87ff001a003c00b801f10e207ac2e387e50da6182c01083f310b21b4c0f581b5023e0e4461a8c2f06ee0aac15181aa80430b6461e807100de0dda00fc7ff069614fc2dc81030f22181c31f8bfd0b06035c3a88757107210241ff888f11761bd415989d50c660d940a7866b0e06007c427863901922844187804a803f1e4431f860717fa1d4445d89d5143e0d942dc86330eba1a243ab834b05c620bc22b804708e6128424a83910aba280423284670cda051428180c5159d005e2dc800d020620bc3c8815510e2181c1a7863f002e0c8410d842312261d8c1b2863306e2014a00bc15510e218fc1a7860705c61f9400b884f091e26ec42c875108a222ec00f8b011019005e3f2817b059a0554438863f0c0e16e44178457003e20341ae872f0ed61d8c35f86c70ea6199c54e8aa1002e25b411f856d01c203ac14281bb01b2009c033821f176a06ca00fc17b059a06d43a4835710be275402681b30ed60504119400f80021ffc002800d05c606d4081882f0f2221b412188710c0e0d3c00781ef0fca2e64190821b0d320ab445182b705621aa4358887d00720104446865f0eae216406e837508a203c41b281190cb2053c32a80ad0ce20f5407b80a10146051416b847d0a021ba2007c00d10da090c438834f05c606d4417879100ba010c16a87e50642003c4068a1700ea0d5c1b38369081e0dd416386b7075a21e412782fb039a0a0a007c34f0c0e0b8c5d1835d0d6e21e43618c0b126e2fd4333832d018a02cc38081d1052a04940948411116d00360da800b10e2181c00685b90c7e14fc0078bfd069a160c3a8883911760abc4fe400f801621c4006863f0c0e06d404587e5059a05ec3a4806d06ae20344ea83430ed61d8c36387530cce0084550400d90da003400785a70fc9003e00588710a861a6415682af0d52223421d8374801b21b4005887105c606d402e804305aa01a43f281af06ae0c841ba86b710f21b0c17d81cd05160a0c030823f00ea2222002c001000a050c43840058fda1ec43ff882f0f22000400287e510b2003c0068019007a025a006c0010ffe1ec400287e510b2003c02482e30fda21b400681af034a228c17e86a30d522ae43d1400f8f6207643d2400d8f6200143f280490ffe21b40d788a313c500163ff82e30fda1ec44178001006e00340c5854b0ab202ec1a780190d521ac4607888d111e19ec42c8005001e007c4278221011e20040878aeb0d5600fc2f983b707660c6418a8530803f112407e843c801f131c2728179034d001600284eb034d00363f687b10ffe20bc000800d0c7e006400787a500f201f440681bf03ca054a00cc63f00ed003e29f8859094a18fc2248047059a00a2006c6070ffe0b8c3f687b1105e303c006855901761aa4358887d111a19ec37c875710b2003c4278221011e237423c818d007e0e4c1cd8395020e0c642bc83630dfd003e60782db0002008c09d87ed006e1124007880d082a247c078843d030e131c1bb817916660e42007c0010892003c42f840f034e001427c400f8002112416d813b006e003c00284950066069c1c884e10ad210f445c833c801f11240b984f909e60094076840f048e13240538255001d003660782db0c0e1ffc17187ed0f6220bc3c88001001a0d3400f884f0f4a088429286a90d621abc44686c10df21a7c23c807b101a0d7420a801910760cb417880f302560664324868300aa020c0f3858d04e501ee29286b10cf61aa444682e309ea0d5c42f89cb0e8a1cc403d8aeb01ea170200fcc0f0046007c42c407d8ffe2ff41a6875d0d66109a03cc1f3160101de3038559069e1aa443e888d11761d5c4fc816f00a501a616a84f480c7038c06c82a901aa0f0a02ec2d50086008c086800d02f607f409d840f046a019c22d405395522a744b6864e80970ed429940478b72181c2c1834d01ae2a841fd875109e222ec4fd403f8322073a014c449094a06c42f080db048e0f3a010c56d0a3d007e22484a509e6178426380a50229003601183d7001900663ff82e30fda1ec44178791025e1aac4c886a901e6011401f888d052e0c64325831503aa070a00ac58b0e1225a2000c00100e50036042800c8003000400c87ff003e005441784410042007444086c310f21a14202853f0c8616e43c882e3008e00a4064848306960c0405a842b084a26044fa81e703aa)) (q (ReplayFast.packedGroup 5 0x4600181510001003e00285430c82003c2448011080a004c1a88970802700440078489000a1904000845303260c9409b81f48023003c24480050c8200441a884ab096e12b410d8325088e004c2858bc5078e077413381f10c45004e0b686948023003c00286410002033c0ab886d00860b5442c82830516046c0008453064a055c067818502921c4402c8013049610c4056880d128a299433a400f800a150c11286410c0e000400785b90022160c25e89a90e66223c2968923005e068401e84730f621eb43d5805b158500462e38001019e055c2ad805f0ada26a426885e6801f00040ce80d2801b0c9410d880d04da24e41ae86b70d760c5c361865b0cce097c5e2400582e202f4000c001166200140018000800b1a3c0008771013e00440008771001a0014007801500160cc400b81eb0c5204842174017802216e400b8001000a003400780150bfa04fc21f877100160d2c21481a3039a0c0c35486b10cf600fc29f888f0a5a223424d86af0d3e07ac00d80ff016215b404c80c7031a1bbc5aa800908c2255c0108b4d0216013c562401780220034002800f108a00560008771002a0c9c0e981db0d2a21e4193885b112a030c0ec8850802b00043f38863027d003e00680110a7e00043b886070c7e0d342c18bfd1482112c3a8400d8d1e00040aa898500021dc419180110c7e00043b8800f001a0014054882100310036347800102aa261400a801100021dc400283231012003200ac0110c7e00043b880050a960344191800f0fba030c03c800c801f1a3c0008031000a1154007815500221dc44c283230bfa209400c400f8a96129427984f9011a05840af80d503020cec2f0400d8716255a002c00104fa0014008800f00021dc400681ad1091003600087710c86101429f800d130a0004314812116ba0f04028400d8b72181c06b4005800209f4008800f000205544c28b17088e00043b8853f080a190c2dc8607003e005400b801d0092003400283bb090226a44688571004600ac01682e30d69008e22385b9169e154c39a883c800b007c0068607088e14fc32188210f06135c17187bf01e6001433a86930d5220d4285851908fd003630384470a7e101432185b9018620843c184d705c61efc07a800d0a0215c422788b4803b181c22384050c8616e43ba87d70fba030c24089a911a215c426184c10d0e00741f78a01143e087c5e7401d832a01141fc40178296005c2b6895715fe2912008c19d0001003e0008771006217f442b800f00220d2c3d688250f0e2c5c0354011801e000401885fd10ae190c3b887ad104a1e1c2238b17003a21e43a982e70b6a216a007c0010062) (q (ReplayFast.packedGroup 3 0x86c007868f00760c9415c8bc50d26223449c880d13a6002c0f5884512c200241838121000e03ba007c541043616e40008643001e004c06782b90c4e2a142b687330e7e22344478b930d3614b429786310bea27c41b185fd14961eb2009c0010c86086c2dc87b101ca0c943bb884f0a4e0ae45f98a84801f150410d88710f66033c1928049057208ac34b8a84801b000c0b58358800700040018005001a150431f85b90002003c0e681570b060ae42e7873f0d36142c347400f860a0002006c001001a000e0018150801b00140078617095a004c0ce886d036e0032009c001019e21b4000804302ae0b5411d400f801e) (ReplayFast.packedGroup 0 0x4098001166201cc000c011001a000c00082f5000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h32 h36 h43 h51 h58 h60 h92 h94 h100 h122 h123 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4032,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z904,Z2025,(R u123 (R (R Z3050 u91 91) u115 115) 123)⟩,⟨(R u7 Z341 7),(R Z1123 u94 94),Z2341,Z3445⟩,⟨(R Z545 u91 91),(R Z1313 u58 58),(R u57 (R u51 Z2499 51) 57),Z3753⟩,⟨(R u71 Z746 71),(R (R Z1657 u92 92) u128 128),Z2767,Z3920⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4085,(R u65 Z68 65),(R u65 Z68 65)⟩,Z944,Z2135,(R Z3183 u58 58)⟩,⟨(R u1 Z398 1),(R u71 Z1167 71),Z2366,Z3534⟩,⟨(R Z598 u92 92),(R u27 Z1396 27),(R (R Z2588 u113 113) u122 122),Z3784⟩,⟨Z790,Z1732,Z2791,Z3941⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4121,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1025,(R u36 Z2234 36),Z3267⟩,⟨Z455,(R Z1206 u32 32),Z2385,Z3589⟩,⟨Z657,Z1506,(R u51 Z2654 51),Z3833⟩,⟨(R u1 Z823 1),(R u37 (R Z1888 u5 5) 37),(R Z2853 u115 115),Z3970⟩⟩,⟨⟨⟨Z287,(R Z4150 u60 60),Z287,Z287⟩,Z1082,Z2276,Z3338⟩,⟨Z481,Z1231,Z2463,Z3663⟩,⟨(R Z704 u94 94),Z1569,(R u37 Z2716 37),Z3881⟩,⟨Z878,(R u101 Z1936 101),Z2904,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4057 u43 43),(R u65 Z25 65),(R u65 Z25 65)⟩,Z908,(R u36 Z2030 36),(R u57 Z3110 57)⟩,⟨(R u71 Z361 71),(R Z1127 u94 94),Z2345,Z3458⟩,⟨Z569,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2547,Z3759⟩,⟨Z754,(R u37 (R u1 Z1672 1) 37),Z2771,(R Z3924 u43 43)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4092,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z994,(R Z2142 u58 58),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨(R u65 Z424 65),(R u71 Z1174 71),Z2370,Z3563⟩,⟨Z609,Z1447,(R (R Z2592 u113 113) u122 122),Z3801⟩,⟨Z796,(R Z1760 u100 100),Z2795,Z3947⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4132 u43 43),(R u36 Z161 36),(R u36 Z161 36)⟩,Z1051,Z2250,Z3321⟩,⟨Z459,Z1213,Z2415,Z3599⟩,⟨Z678,Z1510,(R u36 Z2663 36),Z3854⟩,⟨(R u65 Z849 65),(R u101 Z1898 101),Z2863,Z3976⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4155 u60 60),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1094,Z2299,Z3385⟩,⟨Z485,(R u57 Z1245 57),Z2474,Z3670⟩,⟨(R u7 Z719 7),Z1582,(R u101 Z2742 101),Z3885⟩,⟨Z882,(R u101 Z1940 101),(R Z2910 u128 128),(R Z4002 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4069 u32 32),(R u65 Z33 65),(R u65 Z33 65)⟩,Z914,(R Z2058 u100 100),(R u57 Z3117 57)⟩,⟨(R u71 Z366 71),(R u7 Z1139 7),Z2349,Z3477⟩,⟨Z573,(R u27 Z1347 27),Z2560,Z3763⟩,⟨Z769,(R u101 (R u65 Z1698 65) 101),Z2777,(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4098 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1012,Z2158,Z3225⟩,⟨Z444,Z1183,Z2374,Z3569⟩,⟨Z631,Z1487,(R (R u51 Z2618 51) u59 59),Z3823⟩,⟨Z801,(R u36 Z1821 36),Z2799,(R Z3957 u60 60)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4138,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1060,Z2256,Z3325⟩,⟨Z470,Z1221,Z2436,Z3613⟩,⟨Z683,Z1520,Z2688,Z3873⟩,⟨Z866,(R u37 Z1910 37),Z2884,Z3980⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4165 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1101,(R (R Z2325 u105 105) u125 125),Z3425⟩,⟨Z493,(R u57 Z1253 57),Z2483,Z3707⟩,⟨(R u7 Z725 7),Z1594,Z2755,Z3897⟩,⟨Z892,(R u37 (R u7 Z1974 7) 37),(R u57 Z2925 57),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z4075 u32 32),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u27 Z922 27),(R u57 Z2074 57),Z3178⟩,⟨(R u71 Z370 71),(R u7 Z1149 7),Z2359,Z3512⟩,⟨Z594,(R (R u27 Z1364 27) u59 59),(R Z2566 u58 58),Z3778⟩,⟨(R Z782 u32 32),(R u36 Z1726 36),Z2784,Z3937⟩⟩,⟨⟨⟨Z141,Z4102,Z141,Z141⟩,(R Z1020 u92 92),(R (R Z2168 u105 105) u122 122),(R Z3236 u59 59)⟩,⟨Z451,Z1195,Z2379,Z3575⟩,⟨Z644,(R (R Z1497 u94 94) u125 125),(R u51 Z2648 51),Z3829⟩,⟨Z806,(R u36 Z1839 36),(R u51 Z2811 51),Z3962⟩⟩,⟨⟨⟨Z264,(R (R Z4144 u43 43) u60 60),Z264,Z264⟩,(R Z1072 u69 69),Z2265,Z3334⟩,⟨Z477,Z1225,Z2458,Z3654⟩,⟨(R Z699 u94 94),(R u27 Z1564 27),(R (R Z2697 u100 100) u115 115),Z3877⟩,⟨Z873,(R u101 Z1932 101),Z2889,Z3986⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1109,Z2335,Z3434⟩,⟨Z523,Z1309,(R Z2487 u128 128),Z3713⟩,⟨(R u71 Z739 71),(R (R Z1653 u92 92) u94 94),Z2762,Z3902⟩,⟨Z899,(R u101 (R u71 Z2000 71) 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4026 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4033,(R u65 Z21 65),(R u65 Z21 65)⟩,Z905,Z2026,(R u123 Z3086 123)⟩,⟨(R u7 Z342 7),(R Z1124 u94 94),Z2342,Z3449⟩,⟨Z546,(R Z1314 u58 58),(R u57 (R u51 Z2503 51) 57),Z3754⟩,⟨(R u71 Z748 71),(R (R (R Z1658 u92 92) u94 94) u128 128),Z2768,Z3921⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4086,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z969 u91 91) u115 115),(R Z2138 u58 58),(R Z3184 u58 58)⟩,⟨(R u1 Z402 1),(R u71 Z1169 71),Z2367,Z3545⟩,⟨Z599,(R u27 Z1397 27),(R (R Z2589 u113 113) u122 122),Z3786⟩,⟨Z791,Z1755,Z2792,Z3944⟩⟩,⟨⟨⟨Z158,Z4125,Z158,Z158⟩,Z1028,Z2236,Z3272⟩,⟨Z456,Z1209,Z2392,Z3591⟩,⟨Z673,Z1507,(R u51 (R u36 Z2657 36) 51),Z3835⟩,⟨Z833,(R u101 Z1890 101),(R Z2857 u115 115),Z3971⟩⟩,⟨⟨⟨Z290,Z4151,Z290,Z290⟩,Z1083,(R u37 Z2278 37),Z3339⟩,⟨Z482,(R u57 (R u27 Z1239 27) 57),Z2465,Z3665⟩,⟨(R u7 Z713 7),(R u27 Z1571 27),Z2722,Z3882⟩,⟨Z879,(R u101 Z1937 101),(R Z2906 u128 128),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4061,(R u65 Z26 65),(R u65 Z26 65)⟩,Z909,Z2031,(R u57 Z3111 57)⟩,⟨(R u71 Z362 71),(R Z1128 u94 94),Z2346,Z3467⟩,⟨Z570,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2548,Z3760⟩,⟨Z758,(R u37 (R u1 Z1677 1) 37),Z2772,Z3928⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4095,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z995,(R Z2143 u58 58),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨(R (R Z436 u89 89) u105 105),(R u71 Z1175 71),Z2371,Z3564⟩,⟨(R Z621 u5 5),Z1469,(R Z2593 u122 122),Z3803⟩,⟨Z797,(R Z1761 u100 100),Z2796,Z3951⟩⟩,⟨⟨⟨Z181,Z4134,Z181,Z181⟩,Z1054,Z2252,Z3322⟩,⟨Z460,Z1217,Z2421,Z3601⟩,⟨Z679,Z1517,(R u36 Z2666 36),Z3861⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1899 101),Z2868,(R Z3977 u60 60)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4156,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1095,(R u101 Z2304 101),Z3386⟩,⟨Z486,(R u57 (R u27 Z1248 27) 57),Z2476,Z3674⟩,⟨(R u7 Z720 7),Z1583,(R (R Z2748 u113 113) u125 125),Z3886⟩,⟨Z883,(R u101 Z1941 101),(R Z2911 u128 128),Z4004⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4071 u32 32) u43 43),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z917,(R Z2059 u100 100),(R u57 Z3118 57)⟩,⟨(R u71 Z367 71),(R u7 Z1141 7),Z2351,Z3508⟩,⟨Z583,(R u27 Z1355 27),(R Z2562 u58 58),Z3764⟩,⟨Z771,Z1712,Z2780,(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4099,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1017 u92 92),(R (R Z2164 u105 105) u122 122),(R Z3232 u59 59)⟩,⟨Z446,Z1186,Z2375,Z3570⟩,⟨Z635,(R (R Z1494 u89 89) u94 94),(R (R u51 Z2619 51) u59 59),Z3826⟩,⟨Z802,(R u36 Z1822 36),Z2804,Z3958⟩⟩,⟨⟨⟨Z247,(R Z4140 u43 43),Z247,Z247⟩,Z1062,Z2259,Z3327⟩,⟨Z472,Z1222,Z2437,Z3620⟩,⟨Z685,(R Z1521 u32 32),Z2691,Z3874⟩,⟨Z868,(R u37 Z1913 37),Z2885,Z3981⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4166 u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1102,Z2329,Z3427⟩,⟨(R u27 Z496 27),(R u57 Z1254 57),(R Z2484 u128 128),Z3708⟩,⟨Z728,Z1595,Z2757,Z3898⟩,⟨Z894,(R u101 (R u71 Z1988 71) 101),(R u57 Z2926 57),(R Z4014 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z4076 u32 32) u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u51 (R u27 Z926 27) 51),(R Z2086 u43 43),(R Z3179 u58 58)⟩,⟨Z386,(R u71 Z1161 71),Z2361,Z3515⟩,⟨(R Z595 u92 92),(R (R u27 Z1365 27) u59 59),(R Z2567 u58 58),Z3780⟩,⟨(R Z783 u32 32),(R u36 Z1727 36),Z2786,Z3938⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4115,(R u36 Z154 36),(R u36 Z154 36)⟩,(R Z1021 u92 92),(R Z2169 u122 122),(R Z3237 u59 59)⟩,⟨Z452,Z1198,Z2380,Z3577⟩,⟨(R Z647 u69 69),(R (R (R Z1498 u89 89) u94 94) u125 125),(R u51 (R u36 Z2650 36) 51),Z3830⟩,⟨Z811,(R u36 Z1842 36),(R u51 Z2813 51),Z3964⟩⟩,⟨⟨⟨Z267,(R Z4145 u43 43),Z267,Z267⟩,(R Z1075 u69 69),Z2268,Z3335⟩,⟨Z478,Z1226,Z2460,Z3656⟩,⟨Z700,(R u27 Z1565 27),(R (R Z2698 u100 100) u115 115),Z3878⟩,⟨Z875,(R u101 Z1933 101),Z2897,Z3989⟩⟩,⟨⟨Z334,Z1112,Z2336,Z3437⟩,⟨Z526,(R Z1310 u58 58),(R u57 (R u51 Z2490 51) 57),Z3715⟩,⟨(R u71 Z740 71),(R (R (R Z1654 u92 92) u94 94) u128 128),Z2764,(R Z3910 u32 32)⟩,⟨Z901,Z2011,(R u123 (R u121 Z3026 121) 123),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4051,(R u65 Z22 65),(R u65 Z22 65)⟩,Z906,(R u36 Z2028 36),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨(R u7 Z343 7),Z1125,Z2343,Z3452⟩,⟨Z547,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z2541,Z3756⟩,⟨(R u71 Z749 71),Z1659,Z2769,Z3922⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4087 u43 43),(R u65 Z70 65),(R u65 Z70 65)⟩,Z970,(R Z2140 u58 58),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R u65 Z415 65),(R u71 Z1171 71),Z2368,Z3546⟩,⟨Z602,(R u27 Z1402 27),(R Z2590 u113 113),Z3787⟩,⟨Z794,Z1757,Z2793,(R Z3945 u32 32)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4126 u60 60),(R u36 Z159 36),(R u36 Z159 36)⟩,Z1032,(R u36 Z2238 36),Z3278⟩,⟨Z457,Z1210,(R Z2404 u43 43),Z3593⟩,⟨Z675,Z1508,(R u36 Z2659 36),Z3837⟩,⟨(R u65 Z840 65),(R u101 Z1891 101),(R Z2858 u115 115),(R Z3972 u43 43)⟩⟩,⟨⟨⟨Z293,Z4152,Z293,Z293⟩,Z1087,(R u37 Z2287 37),Z3382⟩,⟨Z483,(R u57 Z1242 57),Z2470,Z3666⟩,⟨(R u7 Z714 7),(R u27 Z1572 27),(R u101 Z2729 101),Z3883⟩,⟨Z880,(R u101 Z1938 101),(R Z2907 u128 128),(R Z3996 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4062 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,Z910,Z2051,(R u57 Z3112 57)⟩,⟨(R u71 Z364 71),(R u7 Z1135 7),Z2347,Z3469⟩,⟨Z571,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2551,Z3761⟩,⟨Z759,(R u37 (R u1 Z1678 1) 37),Z2773,Z3931⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4096,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z996,Z2154,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨Z440,Z1177,Z2372,Z3566⟩,⟨(R Z625 u5 5),Z1470,(R (R u51 Z2615 51) u59 59),Z3811⟩,⟨Z798,(R (R Z1814 u100 100) u115 115),Z2797,(R Z3952 u43 43)⟩⟩,⟨⟨⟨Z184,Z4136,Z184,Z184⟩,Z1056,Z2253,Z3323⟩,⟨Z467,Z1219,Z2434,Z3602⟩,⟨Z680,Z1518,Z2684,Z3866⟩,⟨Z864,(R u101 Z1901 101),Z2880,Z3978⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4162 u60 60),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1098,(R u101 Z2311 101),Z3388⟩,⟨Z487,(R u57 (R u27 Z1250 27) 57),Z2479,Z3703⟩,⟨(R u7 Z722 7),Z1588,Z2753,Z3895⟩,⟨Z884,Z1957,(R u57 Z2923 57),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4072 u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u27 Z919 27),(R Z2060 u100 100),(R u57 Z3123 57)⟩,⟨(R u71 Z368 71),(R u7 Z1145 7),Z2356,Z3509⟩,⟨Z590,(R u27 Z1358 27),(R Z2563 u58 58),Z3775⟩,⟨Z776,(R u36 Z1723 36),Z2781,Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4100,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1018 u92 92),(R (R Z2166 u105 105) u122 122),(R Z3233 u59 59)⟩,⟨Z447,Z1189,Z2376,Z3572⟩,⟨Z637,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R u51 Z2620 51) u59 59),Z3827⟩,⟨Z803,(R u36 Z1823 36),Z2806,Z3959⟩⟩,⟨⟨⟨Z259,(R Z4141 u43 43),Z259,Z259⟩,Z1064,Z2261,Z3328⟩,⟨Z473,Z1223,Z2439,Z3652⟩,⟨Z687,(R Z1524 u32 32),(R (R Z2694 u100 100) u115 115),Z3875⟩,⟨Z869,(R u37 Z1915 37),Z2886,(R Z3984 u32 32)⟩⟩,⟨⟨(R u71 Z330 71),Z1103,Z2330,Z3432⟩,⟨(R u27 Z499 27),Z1288,(R Z2485 u128 128),Z3710⟩,⟨(R u71 Z733 71),(R Z1604 u91 91),Z2758,Z3899⟩,⟨Z895,(R u101 (R u71 Z1997 71) 101),(R u57 Z2927 57),(R Z4019 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z4077 u32 32),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u51 (R u27 Z932 27) 51),Z2117,(R Z3180 u58 58)⟩,⟨(R u1 Z389 1),(R u71 Z1163 71),Z2362,Z3524⟩,⟨(R Z596 u92 92),(R (R u27 Z1366 27) u59 59),Z2583,Z3782⟩,⟨Z785,(R u36 Z1728 36),Z2788,Z3939⟩⟩,⟨⟨⟨Z155,(R Z4116 u43 43),Z155,Z155⟩,(R Z1022 u92 92),(R Z2218 u105 105),(R (R Z3261 u125 125) u128 128)⟩,⟨Z453,Z1201,Z2381,Z3578⟩,⟨(R Z651 u69 69),(R (R Z1499 u89 89) u125 125),(R u51 Z2651 51),Z3831⟩,⟨(R u1 Z814 1),(R u36 Z1843 36),Z2815,(R Z3965 u32 32)⟩⟩,⟨⟨⟨Z284,(R Z4146 u43 43),Z284,Z284⟩,Z1076,(R Z2271 u100 100),Z3336⟩,⟨Z479,Z1227,Z2461,Z3658⟩,⟨(R Z701 u94 94),(R u27 Z1566 27),Z2700,Z3879⟩,⟨Z876,(R u101 Z1934 101),Z2898,Z3990⟩⟩,⟨⟨(R u7 Z339 7),Z1114,Z2339,Z3439⟩,⟨(R Z540 u91 91),(R Z1311 u58 58),(R u57 Z2493 57),Z3733⟩,⟨(R u71 Z742 71),(R (R (R Z1655 u92 92) u94 94) u128 128),Z2765,Z3913⟩,⟨Z902,(R u36 Z2022 36),(R u123 (R u121 Z3028 121) 123),Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4056,(R u65 Z23 65),(R u65 Z23 65)⟩,Z907,(R u36 Z2029 36),(R u57 Z3106 57)⟩,⟨(R u7 Z344 7),(R Z1126 u94 94),Z2344,Z3456⟩,⟨Z548,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z2544,Z3758⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1666 1) 37),Z2770,(R Z3923 u43 43)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4088 u43 43),(R u65 Z71 65),(R u65 Z71 65)⟩,Z992,(R Z2141 u58 58),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨(R u65 Z418 65),(R u71 Z1172 71),Z2369,Z3550⟩,⟨Z605,Z1408,(R (R Z2591 u113 113) u122 122),Z3789⟩,⟨Z795,Z1758,Z2794,Z3946⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4127 u60 60),(R u36 Z160 36),(R u36 Z160 36)⟩,(R Z1046 u5 5),(R u36 Z2241 36),Z3319⟩,⟨Z458,Z1212,Z2409,Z3596⟩,⟨Z677,Z1509,Z2660,Z3840⟩,⟨(R u65 Z843 65),(R u101 Z1892 101),Z2859,Z3974⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4154,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1089,(R u37 Z2291 37),Z3384⟩,⟨Z484,(R u57 Z1244 57),Z2472,Z3668⟩,⟨(R u7 Z716 7),Z1581,(R u101 Z2736 101),Z3884⟩,⟨Z881,(R u101 Z1939 101),(R Z2909 u128 128),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4066 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,Z913,Z2057,(R u57 Z3116 57)⟩,⟨(R u71 Z365 71),(R u7 Z1137 7),Z2348,Z3472⟩,⟨Z572,(R u27 Z1346 27),Z2557,Z3762⟩,⟨Z765,(R u101 (R u65 Z1692 65) 101),Z2776,Z3932⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4097 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1006,Z2156,Z3211⟩,⟨Z443,Z1182,Z2373,Z3568⟩,⟨Z628,Z1472,(R (R u51 Z2616 51) u59 59),Z3816⟩,⟨Z800,(R u36 Z1819 36),Z2798,Z3956⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4137 u60 60),(R Z189 u100 100),(R Z189 u100 100)⟩,Z1058,Z2255,Z3324⟩,⟨Z469,Z1220,Z2435,Z3604⟩,⟨Z682,Z1519,Z2686,Z3868⟩,⟨Z865,(R u101 (R Z1904 u69 69) 101),Z2881,Z3979⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4163,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1100,(R u101 Z2317 101),Z3390⟩,⟨Z488,(R u57 (R u27 Z1251 27) 57),(R Z2482 u128 128),Z3706⟩,⟨(R u7 Z723 7),Z1589,Z2754,Z3896⟩,⟨Z891,(R u37 (R u7 Z1973 7) 37),(R u57 Z2924 57),(R Z4009 u43 43)⟩⟩⟩,⟨⟨⟨⟨Z61,(R Z4073 u32 32),Z61,Z61⟩,(R u51 Z921 51),(R u57 Z2070 57),Z3158⟩,⟨(R u71 Z369 71),(R u7 Z1146 7),Z2358,Z3510⟩,⟨(R Z593 u92 92),(R (R u27 Z1363 27) u59 59),(R Z2565 u58 58),Z3776⟩,⟨(R Z779 u32 32),(R u36 Z1724 36),Z2783,Z3936⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4101,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1019,(R (R Z2167 u105 105) u122 122),(R Z3234 u59 59)⟩,⟨Z450,Z1194,Z2378,Z3574⟩,⟨Z641,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2647,Z3828⟩,⟨Z804,(R u36 Z1834 36),Z2808,Z3960⟩⟩,⟨⟨⟨Z261,(R Z4143 u43 43),Z261,Z261⟩,Z1067,Z2262,Z3333⟩,⟨Z476,Z1224,Z2456,Z3653⟩,⟨Z691,Z1553,(R (R Z2696 u100 100) u115 115),Z3876⟩,⟨Z871,Z1931,Z2888,Z3985⟩⟩,⟨⟨(R u71 Z331 71),Z1105,Z2332,Z3433⟩,⟨(R Z515 u43 43),Z1305,(R Z2486 u128 128),Z3712⟩,⟨(R u71 Z736 71),(R Z1605 u91 91),Z2760,Z3900⟩,⟨Z897,(R u101 (R u71 Z1999 71) 101),(R u57 Z2928 57),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z4078 u32 32),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u51 (R u27 Z935 27) 51),Z2126,(R Z3181 u58 58)⟩,⟨(R u1 Z392 1),(R u71 Z1165 71),Z2365,Z3531⟩,⟨(R Z597 u92 92),(R (R u27 Z1367 27) u59 59),Z2586,Z3783⟩,⟨Z787,Z1729,Z2790,Z3940⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4117 u43 43),(R u36 Z156 36),(R u36 Z156 36)⟩,Z1023,Z2223,Z3266⟩,⟨Z454,(R Z1203 u32 32),Z2382,Z3579⟩,⟨Z652,Z1505,(R u51 (R u36 Z2653 36) 51),Z3832⟩,⟨(R u1 Z817 1),(R u36 Z1844 36),(R u51 Z2817 51),Z3967⟩⟩,⟨⟨⟨Z285,Z4149,Z285,Z285⟩,Z1077,(R Z2273 u100 100),Z3337⟩,⟨Z480,Z1228,Z2462,Z3660⟩,⟨(R Z702 u94 94),Z1568,(R u37 Z2710 37),Z3880⟩,⟨Z877,(R u101 Z1935 101),Z2901,(R Z3991 u43 43)⟩⟩,⟨⟨(R u7 Z340 7),Z1121,Z2340,Z3441⟩,⟨(R Z544 u91 91),(R Z1312 u58 58),(R u57 Z2497 57),Z3746⟩,⟨(R u71 Z745 71),(R (R Z1656 u94 94) u128 128),Z2766,Z3914⟩,⟨Z903,(R u36 Z2023 36),(R u123 (R u121 Z3037 121) 123),(R Z4031 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
