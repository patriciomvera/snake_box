import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2216566 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139650862661696) (lf 155653) (lf 155653)) (lf 11342766245) (lf 123159665344664) (lf 3178785)) (node (lf 5435957257) (lf 1080961229026295952) (lf 53332690051105) (lf 3539285)) (node (lf 32437539397651) (lf 140200686117047) (lf 139104396091627) (lf 3383707)) (node (lf 106113677910169) (lf 6241755205) (lf 208915598770268) (lf 123155772080156))) (node (node (node (lf 1105927) (lf 15436734566) (lf 1105927) (lf 1105927)) (lf 7315267621) (lf 51133398294557) (lf 3309867)) (node (lf 46730922074131) (lf 12148048020) (lf 7315431461) (lf 3342687)) (node (lf 86322065875085) (lf 175926223028256) (lf 140203907735783) (lf 12482723847)) (node (lf 10699336765825203077155) (lf 1695943) (lf 115457101795695841518534718) (lf 131952670539816))) (node (node (node (lf 2751602697) (lf 138552827412566) (lf 2751602697) (lf 2751602697)) (lf 11879702699) (lf 139103322218709) (lf 3326271)) (node (lf 117110136316053) (lf 104466222637226) (lf 1974503) (lf 3424615)) (node (lf 6375858207) (lf 696389) (lf 16175194349) (lf 16107044871)) (node (lf 335909) (lf 1008921229322190992) (lf 3482023) (lf 12483739706))) (node (node (lf 647199) (lf 3288670225) (lf 69825498701855) (lf 3539273)) (node (lf 18143619768341) (lf 1135011022429913244) (lf 7584194667) (lf 3539313)) (node (lf 53328528793625) (lf 630851) (lf 1684415537855905878) (lf 117657945423896)) (node (lf 100616656707747) (lf 120960574849172) (lf 3211543) (lf 116560715481146)))) (node (node (node (node (lf 9518817198302440767492) (lf 15033172035) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3959808043) (lf 8255168603) (lf 3211559)) (node (lf 82209907429036952849055752) (lf 3959840803) (lf 12986944728738600452128) (lf 3473751)) (node (lf 10404369013426501148690) (lf 105015911309471) (lf 1957999) (lf 3506559)) (node (lf 123705863938201) (lf 7315496973) (lf 16980345020) (lf 139648446742556))) (node (node (node (lf 581639) (lf 16913129596) (lf 581639) (lf 581639)) (lf 1351139265060618252) (lf 68725987057741) (lf 3457325)) (node (lf 29139004497941) (lf 12752183462) (lf 23891312676) (lf 3473761)) (node (lf 121508719730837) (lf 106115691421873) (lf 140203773452463) (lf 1105987)) (node (lf 11476983971) (lf 6510223437) (lf 140203706269886) (lf 102266661453876))) (node (node (node (lf 92368641532038) (lf 138553498501216) (lf 92368641532038) (lf 92368641532038)) (lf 11745452199) (lf 139103053717709) (lf 3440961)) (node (lf 116560313385109) (lf 106115557187765) (lf 1925227) (lf 3359083)) (node (lf 12819112095) (lf 6912925767) (lf 16175177905) (lf 17046683655)) (node (lf 3557072901) (lf 6107619411) (lf 3293449) (lf 1695926))) (node (node (lf 1302673) (lf 7583703057) (lf 105785658228184424664121374) (lf 3260747)) (node (lf 10330320810210796666888) (lf 69823350956091) (lf 893035) (lf 3277175)) (node (lf 53328528777241) (lf 1695949) (lf 8389615675) (lf 138548666662936)) (node (lf 8486285992611741450374) (lf 12618104422856248672326) (lf 3375385) (lf 131953878499386)))) (node (node (node (node (lf 1409359877) (lf 17046683715) (lf 1409359877) (lf 1409359877)) (lf 58827831861283) (lf 14832853147) (lf 3375401)) (node (lf 7674638256168252833928) (lf 169328347856932) (lf 1585320401323032608) (lf 3391835)) (node (lf 119859250970779) (lf 140200551833775) (lf 62129856897071) (lf 10469212167)) (node (lf 106113677861009) (lf 15906611405) (lf 69826975227967) (lf 105564391079976))) (node (node (node (lf 1630343) (lf 123159530176596) (lf 1630343) (lf 1630343)) (lf 3288719399) (lf 51132995575837) (lf 3424565)) (node (lf 46732801155093) (lf 104465886920854) (lf 61029808136231) (lf 3375461)) (node (lf 8117414157133615890572) (lf 106115624206496) (lf 62129856946225) (lf 14227767303)) (node (lf 2751766563) (lf 6510223377) (lf 3227907) (lf 13893009460))) (node (node (node (lf 1946263557) (lf 139653412798566) (lf 1946263557) (lf 1946263557)) (lf 16040583343) (lf 8265136760400524181660) (lf 3547567)) (node (lf 47830836371475) (lf 139100906021045) (lf 13355992209000642732074) (lf 3309935)) (node (lf 14966579355) (lf 4765294601) (lf 974899) (lf 98966247473176)) (node (lf 99517145063587) (lf 46734814781461) (lf 3162383) (lf 15436529766))) (node (node (lf 1433759) (lf 62126769446929) (lf 140202833862871) (lf 3178833)) (node (lf 1261025489527668744) (lf 69823216705567) (lf 925805) (lf 3375485)) (node (lf 35736342700049) (lf 1925327) (lf 8255266875) (lf 12215091228)) (node (lf 26940786663433) (lf 14967038103) (lf 3490073) (lf 12885549120)))) (node (node (node (node (lf 4630618117) (lf 14362992726) (lf 4630618117) (lf 4630618117)) (lf 129205167022243) (lf 53332555817045) (lf 3506473)) (node (lf 1812127763) (lf 169328347742228) (lf 1925351) (lf 3211615)) (node (lf 10478164982626875818004) (lf 1581121) (lf 110620845065368920025317422) (lf 12080021511)) (node (lf 1335331) (lf 647239) (lf 14093884496544902529086) (lf 116559507521576))) (node (node (node (lf 1677795333) (lf 139652204838996) (lf 1677795333) (lf 1677795333)) (lf 7449468971) (lf 123709890977949) (lf 3359035)) (node (lf 46732801122309) (lf 11585104751532957843482) (lf 1612353544697462822) (lf 3506533)) (node (lf 4228128799) (lf 680003) (lf 13577312605488510795824) (lf 15033171975)) (node (lf 303139) (lf 132506252353741) (lf 3326211) (lf 126455917625396))) (node (node (lf 253969) (lf 35737416622121) (lf 69825498701915) (lf 3408201)) (node (lf 118209782161559) (lf 139101174472861) (lf 1958123) (lf 3441009)) (node (lf 1318945) (lf 180324605132808) (lf 1666398940255895602) (lf 10201096216)) (node (lf 56628003282983) (lf 1531270608053633044) (lf 3293455) (lf 105565599039546))) (node (node (lf 1187857) (lf 132504104607913) (lf 140202699579551) (lf 3391829)) (node (lf 10805780629) (lf 106115691405471) (lf 8389501005) (lf 3473789)) (node (lf 87045020344130017658339344) (lf 5436448837) (lf 1711436586065690716) (lf 10469629980)) (node (lf 10920688686960707141640) (lf 1761433) (lf 3391773) (lf 123158187999296))))) (node (node (node (node (node (lf 286725) (lf 1695811) (lf 286725) (lf 286725)) (lf 11879653541) (lf 1794139) (lf 3277089)) (node (lf 3288604689) (lf 3959857203) (lf 53332689952801) (lf 3359063)) (node (lf 50031738724379) (lf 140200686117039) (lf 139104396091597) (lf 3408255)) (node (lf 123708011454623) (lf 7315497029) (lf 139104127525053) (lf 126454307012636))) (node (node (node (lf 73735) (lf 16107044943) (lf 73735) (lf 73735)) (lf 7315169293) (lf 53332555767885) (lf 3375405)) (node (lf 29139004465171) (lf 103366241058964) (lf 23891640388) (lf 3375457)) (node (lf 121506572230805) (lf 1441187619047604256) (lf 140203907735727) (lf 12483354682)) (node (lf 11208532131) (lf 1827023) (lf 17114710238) (lf 138549740404776))) (node (node (node (lf 2751668233) (lf 139652339056726) (lf 2751668233) (lf 2751668233)) (lf 11879702695) (lf 139103322218701) (lf 3350935)) (node (lf 117110136348821) (lf 104466222637210) (lf 1892521) (lf 3457383)) (node (lf 86441664369572614550798358) (lf 5704818693) (lf 132507192107217) (lf 16107233392)) (node (lf 29139809902597) (lf 5839167571) (lf 3514795) (lf 12886392896))) (node (node (lf 647215) (lf 7583703081) (lf 69825364451415) (lf 3162443)) (node (lf 13745439023113) (lf 1564735) (lf 68727060930667) (lf 3359091)) (node (lf 53330676293663) (lf 745551) (lf 8523849851) (lf 123155503644696)) (node (lf 100617059377319) (lf 1761367) (lf 3227927) (lf 117660227125306)))) (node (node (node (node (lf 1335431) (lf 15435874371) (lf 1335431) (lf 1335431)) (lf 3959775267) (lf 6107586587) (lf 3227943)) (node (lf 11879456909) (lf 3959840787) (lf 1585320401457348640) (lf 3490135)) (node (lf 102815008792731) (lf 140200551866551) (lf 62129856929895) (lf 3539327)) (node (lf 106113677893777) (lf 100344827939109294114897932) (lf 139104060407996) (lf 98967321215016))) (node (node (node (lf 1122439) (lf 17046683727) (lf 1122439) (lf 1122439)) (lf 1351139264657915916) (lf 53332555702301) (lf 3522861)) (node (lf 46731190542357) (lf 12752183446) (lf 195720318058532) (lf 3490145)) (node (lf 8117288054694580748428) (lf 869299194305052832) (lf 8855513644349823500462) (lf 1695751)) (node (lf 1368227) (lf 7583965261) (lf 140203706269886) (lf 105565196386356))) (node (node (node (lf 92369178402950) (lf 139653010145376) (lf 92369178402950) (lf 92369178402950)) (lf 16040452267) (lf 139103053717661) (lf 3473729)) (node (lf 1237015) (lf 106115557187741) (lf 7449976939) (lf 3391851)) (node (lf 14966595743) (lf 98531217821735768159698950) (lf 1085498367919390896) (lf 17046757502)) (node (lf 434213) (lf 5839151123) (lf 3178765) (lf 14228570196))) (node (node (lf 1433745) (lf 35737416572945) (lf 105785658228184424395685918) (lf 3293515)) (node (lf 1261025489527685140) (lf 69823350956079) (lf 8389501035) (lf 3449251)) (node (lf 35736342732817) (lf 1794253) (lf 8523833451) (lf 139648178307096)) (node (lf 1384489) (lf 12618104422856248672278) (lf 3408153) (lf 138550948364346)))) (node (node (node (node (lf 2483101701) (lf 14227767375) (lf 2483101701) (lf 2483101701)) (lf 10994736881380318601250) (lf 14967070875) (lf 3408169)) (node (lf 1543675923) (lf 169328347856916) (lf 15101321437) (lf 3490139)) (node (lf 1286173) (lf 140200551833759) (lf 69826572574767) (lf 10470088732)) (node (lf 123708011454609) (lf 8707854109071898083468) (lf 69826975096895) (lf 11274838056))) (node (node (node (lf 1122313) (lf 126458065109076) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 68725718556701) (lf 3473717)) (node (lf 29139004465157) (lf 1531963) (lf 65427854647335) (lf 3391845)) (node (lf 1302559) (lf 106115489988768) (lf 62129856716849) (lf 14228185172)) (node (lf 29139809902627) (lf 7583965201) (lf 3252619) (lf 116560312827956))) (node (node (node (lf 5167620109) (lf 138554572243056) (lf 5167620109) (lf 5167620109)) (lf 1450033) (lf 9298154428528259072156) (lf 3260743)) (node (lf 10256524826167014998022) (lf 139100906021021) (lf 16040960235) (lf 3342703)) (node (lf 12819095703) (lf 5436399625) (lf 1007699) (lf 12215058456)) (node (lf 11275640994) (lf 51132995510293) (lf 3211535) (lf 16107618416))) (node (node (lf 1695903) (lf 106114751783081) (lf 140202833862815) (lf 3227987)) (node (lf 10268893333) (lf 11732696719070832476190) (lf 68727060930637) (lf 3391869)) (node (lf 53328528744465) (lf 1925339) (lf 8255135803) (lf 102265050841116)) (node (lf 26940786647049) (lf 122060220711062) (lf 3522841) (lf 13893107776)))) (node (node (node (node (lf 2483200005) (lf 15033172047) (lf 2483200005) (lf 2483200005)) (lf 128654538793122) (lf 68725987057755) (lf 3522857)) (node (lf 5570256915) (lf 103366241058964) (lf 1892515) (lf 3244383)) (node (lf 10478164980977407000588) (lf 35738356162593) (lf 110621361578709332567638062) (lf 12080701492)) (node (lf 2617548835) (lf 778319) (lf 14093884496544902398014) (lf 117659019165736))) (node (node (node (lf 2751537157) (lf 123159664394326) (lf 2751537157) (lf 2751537157)) (lf 4228243495) (lf 139103053766869) (lf 3522875)) (node (lf 83417800140907063963435012) (lf 11585104749883086422042) (lf 13208400242012120989734) (lf 3539301)) (node (lf 2080595991) (lf 1613893) (lf 13577312605488510795824) (lf 15033491552)) (node (lf 3557072931) (lf 123709085556881) (lf 3350935) (lf 131953475846196))) (node (node (lf 385041) (lf 62125695688745) (lf 53332690034719) (lf 3424585)) (node (lf 118209782210711) (lf 139100905971869) (lf 16040943787) (lf 3457393)) (node (lf 35736342749213) (lf 180325276237832) (lf 8523800679) (lf 10201194520)) (node (lf 10846892702916925472774) (lf 12544200348022960848916) (lf 3326223) (lf 12482797626))) (node (node (lf 1140957193) (lf 132504104607889) (lf 8265145767599913156766) (lf 3424597)) (node (lf 720660063086346376) (lf 140200686117051) (lf 1024109) (lf 3506557)) (node (lf 87046200935750735069642768) (lf 6241787981) (lf 208915598884972) (lf 13892812828)) (node (lf 1333088032240467976) (lf 1843413) (lf 3490077) (lf 126456722931776))))) (node (node (node (node (node (lf 548869) (lf 14227767363) (lf 548869) (lf 548869)) (lf 792726454291169416) (lf 6376104027) (lf 3359011)) (node (lf 5436088337) (lf 3557187619) (lf 53332555735073) (lf 3408215)) (node (lf 50031738740763) (lf 140200686117023) (lf 131957302051020) (lf 3441023)) (node (lf 88521223381137) (lf 5167947789) (lf 16980476124) (lf 131951865233436))) (node (node (node (lf 188423) (lf 16107823216) (lf 188423) (lf 188423)) (lf 1351106279309082636) (lf 68725987057749) (lf 3391789)) (node (lf 46732801122323) (lf 105015642742935) (lf 23891640356) (lf 3408225)) (node (lf 121508719730843) (lf 1441187619047604256) (lf 140203773485287) (lf 12885426183)) (node (lf 11476967587) (lf 1958095) (lf 17114710206) (lf 139649252048936))) (node (node (node (lf 79790579942186610048679940) (lf 126458870415456) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12819243183) (lf 123709890863261) (lf 3375425)) (node (lf 98966516727957) (lf 103366643761306) (lf 1974441) (lf 3506535)) (node (lf 10805829787) (lf 565253) (lf 16175194321) (lf 16912449543)) (node (lf 3557105701) (lf 6107603027) (lf 3522821) (lf 1491011))) (node (node (lf 9961593105864873607174) (lf 4362477585) (lf 52232909938719) (lf 3195211)) (node (lf 18143619768329) (lf 35738356244527) (lf 7584194667) (lf 3506547)) (node (lf 18143888220177) (lf 876623) (lf 8389615723) (lf 126454038577176)) (node (lf 127005875314855) (lf 52232641372183) (lf 3277079) (lf 123157785346106)))) (node (node (node (node (lf 1327238) (lf 16107044931) (lf 1327238) (lf 1327238)) (lf 7181000739) (lf 104576584825608357357961242) (lf 3309863)) (node (lf 14026940553) (lf 1482805) (lf 12986944728738600452128) (lf 3539287)) (node (lf 120409073885339) (lf 140200551866543) (lf 69826572574827) (lf 10200743943)) (node (lf 123705863938193) (lf 14832771277) (lf 139104060407996) (lf 12215189544))) (node (node (node (lf 1237127) (lf 17047347326) (lf 1237127) (lf 1237127)) (lf 1351139265060569100) (lf 68725987057693) (lf 3375413)) (node (lf 29138736029701) (lf 12282282134) (lf 195720318058532) (lf 3514795)) (node (lf 8117414157133615939732) (lf 106115624304816) (lf 1974385) (lf 1105999)) (node (lf 1400995) (lf 62128917192781) (lf 3187075) (lf 12080144436))) (node (node (node (lf 1155085) (lf 131956831289446) (lf 1155085) (lf 1155085)) (lf 12819226791) (lf 139103053652125) (lf 3506497)) (node (lf 47830433718291) (lf 139101174472891) (lf 7315742763) (lf 3211631)) (node (lf 10671579287) (lf 126457663250566) (lf 1007735) (lf 85772107743256)) (node (lf 303109) (lf 102157552558725185994768402) (lf 3195149) (lf 14362787926))) (node (node (lf 1695889) (lf 62126769446953) (lf 105785658223678075989245982) (lf 3342667)) (node (lf 1261021641035644936) (lf 69823350956063) (lf 8389533805) (lf 3187075)) (node (lf 53328528777233) (lf 1925325) (lf 8523833435) (lf 92369446043676)) (node (lf 26940786663461) (lf 12618104419007622332438) (lf 3424537) (lf 139650460008506)))) (node (node (node (node (lf 4630585349) (lf 14228774996) (lf 4630585349) (lf 4630585349)) (lf 102816082649251) (lf 122060556427418) (lf 3424553)) (node (lf 1812111379) (lf 1387137825643986964) (lf 15101321377) (lf 3277149)) (node (lf 51129505521685) (lf 7084410014100092207262) (lf 69826438324327) (lf 11274616839)) (node (lf 8265006124671624773784) (lf 1695823) (lf 69826438225983) (lf 11274936360))) (node (node (node (lf 13745036271621) (lf 131955623329876) (lf 13745036271621) (lf 13745036271621)) (lf 7449485359) (lf 105181121531399715726917660) (lf 3506485)) (node (lf 46731190509573) (lf 11585104751532957909034) (lf 1612353545167495238) (lf 3424613)) (node (lf 2214846491) (lf 565315) (lf 1657386792662171728) (lf 14362001415)) (node (lf 2751766563) (lf 62128917192721) (lf 3260675) (lf 117659824472116))) (node (node (node (lf 9887797112474236461060) (lf 139654083887216) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 4362477615) (lf 1826911) (lf 3342663)) (node (lf 10256777031044682629126) (lf 106115557138589) (lf 1941739) (lf 3375473)) (node (lf 14966579351) (lf 5436383241) (lf 1007667) (lf 102264782405656)) (node (lf 1368103) (lf 1531274456545771588) (lf 3244303) (lf 16912924796))) (node (node (lf 1695919) (lf 132504104607919) (lf 140202699612375) (lf 3277139)) (node (lf 88520954929289) (lf 106115691405495) (lf 8389533805) (lf 3416479)) (node (lf 53330676293657) (lf 128657491869900) (lf 2072701) (lf 105563585773596)) (node (lf 10920688686960707141640) (lf 1761493) (lf 3195163) (lf 116561118134336)))) (node (node (node (node (lf 4630814725) (lf 15034081376) (lf 4630814725) (lf 4630814725)) (lf 7315267627) (lf 53332555816989) (lf 3195179)) (node (lf 1220629) (lf 12617949348) (lf 1925283) (lf 3277151)) (node (lf 10478164982626875768844) (lf 1441187619047604256) (lf 110621361574202983892762670) (lf 1490951)) (node (lf 2885984291) (lf 909391) (lf 14093884496544365527102) (lf 123156577386536))) (node (node (node (lf 22541666230281) (lf 126458199326806) (lf 22541666230281) (lf 22541666230281)) (lf 7449468967) (lf 121510733455517) (lf 3244351)) (node (lf 99516339658901) (lf 94905178124557991190806554) (lf 1892519) (lf 3359079)) (node (lf 4228112407) (lf 5704884293) (lf 1657386792661942320) (lf 15435874311)) (node (lf 3557105701) (lf 132505178579089) (lf 3416479) (lf 138550545711156))) (node (node (lf 647185) (lf 62126769446959) (lf 69825498701911) (lf 3457353)) (node (lf 963857191877664902) (lf 864795044787683484) (lf 1925291) (lf 3482023)) (node (lf 53328528793629) (lf 180325276221448) (lf 8523800663) (lf 13892780056)) (node (lf 10847144907794660253702) (lf 1531274456545656852) (lf 3490065) (lf 12482895930))) (node (node (lf 2214731785) (lf 864788446912512144) (lf 1843297) (lf 3473749)) (node (lf 1269787) (lf 106115691372719) (lf 893005) (lf 3539325)) (node (lf 106113677910173) (lf 7315529805) (lf 208915598884956) (lf 116558702215196)) (node (lf 1333091880732508168) (lf 1745049) (lf 3522845) (lf 131954281152576))))) (node (node (node (node (node (lf 548899) (lf 14362001475) (lf 548899) (lf 548899)) (lf 1400875) (lf 6241869851) (lf 3522851)) (node (lf 5436219409) (lf 3557187603) (lf 1585320401457348688) (lf 3424599)) (node (lf 10404368998033204142098) (lf 105015911309487) (lf 138554371817676) (lf 3473791)) (node (lf 106113677893785) (lf 7315628109) (lf 16980476092) (lf 138548935098396))) (node (node (node (lf 319495) (lf 16912449615) (lf 319495) (lf 319495)) (lf 1351139265060618276) (lf 53332555767837) (lf 3440941)) (node (lf 15944596496389) (lf 104465886920854) (lf 195720318058532) (lf 3440993)) (node (lf 103914654638229) (lf 175926222913568) (lf 140203773485231) (lf 12886007872)) (node (lf 1351843) (lf 1712209) (lf 17114579134) (lf 12215287860))) (node (node (node (lf 92919001391241) (lf 131956428636256) (lf 92919001391241) (lf 92919001391241)) (lf 16040468655) (lf 139103322218653) (lf 3408193)) (node (lf 116558702772373) (lf 104466155389082) (lf 16108011688) (lf 3539303)) (node (lf 10805829783) (lf 5704818693) (lf 16175194289) (lf 16912539772)) (node (lf 2751766533) (lf 5704933395) (lf 3547567) (lf 1491023))) (node (node (lf 1187975) (lf 7583834161) (lf 69825364418591) (lf 3244363)) (node (lf 10330320810210796666888) (lf 35738356244511) (lf 8389501035) (lf 3252619)) (node (lf 35736342732825) (lf 12175328519692063703106) (lf 8389615707) (lf 131951596797976)) (node (lf 127005875298467) (lf 65426780905495) (lf 3326231) (lf 126456320278586)))) (node (node (node (node (lf 872488965) (lf 16912449603) (lf 872488965) (lf 872488965)) (lf 7181131819) (lf 14967087323) (lf 3326247)) (node (lf 11879587985) (lf 29140480991253) (lf 1585320401457250336) (lf 3359067)) (node (lf 119857371906203) (lf 140200551866527) (lf 69826572574823) (lf 10201653272)) (node (lf 123708011454621) (lf 13758931085) (lf 2089087) (lf 102265856147496))) (node (node (node (lf 1368199) (lf 117661971955796) (lf 1368199) (lf 1368199)) (lf 3288719403) (lf 68725718556749) (lf 3391797)) (node (lf 46730922074117) (lf 104465886920854) (lf 1892455) (lf 3539297)) (node (lf 8117414157133615939724) (lf 106115624304800) (lf 62129856946257) (lf 1695879)) (node (lf 1351717) (lf 7584096337) (lf 3195139) (lf 12080242740))) (node (node (node (lf 1946296333) (lf 138553901154406) (lf 1946296333) (lf 1946296333)) (lf 16040452263) (lf 9298167940976811344076) (lf 3522881)) (node (lf 47830836387863) (lf 103916399665309) (lf 7449960491) (lf 3285391)) (node (lf 12819095707) (lf 5436399685) (lf 974931) (lf 92369177608216)) (node (lf 3557072901) (lf 1744981) (lf 3326221) (lf 15033876576))) (node (node (lf 1302663) (lf 62125695639569) (lf 140202833862875) (lf 3457357)) (node (lf 1261025489527685128) (lf 69823216705583) (lf 7584194637) (lf 3219847)) (node (lf 53330676293661) (lf 1794255) (lf 8523833403) (lf 98966515908636)) (node (lf 22542605918217) (lf 12618104422856248573974) (lf 3473689) (lf 12885450816)))) (node (node (node (node (lf 2483134469) (lf 14362001487) (lf 2483134469) (lf 2483134469)) (lf 129205167055019) (lf 1810525) (lf 3457321)) (node (lf 3422724115) (lf 1387137825643986964) (lf 1013431976714698912) (lf 3162463)) (node (lf 51129237020685) (lf 9371810785588751483038) (lf 69826438291503) (lf 11275395112)) (node (lf 8265006124671490523280) (lf 663631) (lf 14093884496544902529118) (lf 13892911144))) (node (node (node (lf 22541666164741) (lf 138552693194836) (lf 22541666164741) (lf 22541666164741)) (lf 4228243499) (lf 139103322218715) (lf 3522869)) (node (lf 46732801187861) (lf 11585104751532957909018) (lf 1612353545167495206) (lf 3457381)) (node (lf 2214846487) (lf 581699) (lf 1657386792662171696) (lf 14362402902)) (node (lf 3557072931) (lf 101553901350691461298487312) (lf 3285391) (lf 123157382692916))) (node (node (node (lf 112710479126669) (lf 139654889193596) (lf 112710479126669) (lf 112710479126669)) (lf 7583703087) (lf 53332690034775) (lf 3375433)) (node (lf 100615985504407) (lf 139101174472885) (lf 15906726059) (lf 3408241)) (node (lf 14966841503) (lf 180325276237892) (lf 679987) (lf 105563317338136)) (node (lf 56627600613411) (lf 1531274456545771540) (lf 3260687) (lf 17047142526))) (node (node (lf 927837191354318982) (lf 106114751733905) (lf 140202699612319) (lf 3375445)) (node (lf 10805780631) (lf 106115691405487) (lf 7584194637) (lf 3441021)) (node (lf 53330676293649) (lf 1679437) (lf 68727732019293) (lf 10469531676)) (node (lf 1333091880732508196) (lf 1843415) (lf 3277083) (lf 117660629778496)))) (node (node (node (node (lf 78582687194285503361908741) (lf 15435874383) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3288637453) (lf 68725718605909) (lf 3244331)) (node (lf 29138736029715) (lf 12617949332) (lf 15705358498) (lf 3318163)) (node (lf 88521223397525) (lf 175926223028272) (lf 140203907735787) (lf 1491079)) (node (lf 3422871587) (lf 1712335) (lf 14093884494345342271550) (lf 126455112319016))) (node (node (node (lf 1677860873) (lf 131955757547606) (lf 1677860873) (lf 1677860873)) (lf 7449600047) (lf 139103053766813) (lf 3277119)) (node (lf 117108525703317) (lf 105016045559963) (lf 16040911015) (lf 3408231)) (node (lf 6375596055) (lf 630853) (lf 1657386792527724592) (lf 15436144742)) (node (lf 2751766533) (lf 132506252353681) (lf 3449251) (lf 139650057355316))) (node (node (lf 253959) (lf 4362477609) (lf 53332690001951) (lf 3490121)) (node (lf 1253401) (lf 1135012671898730652) (lf 1941613) (lf 3506545)) (node (lf 35736342749209) (lf 647245) (lf 7986798679) (lf 116558433779736)) (node (lf 10847144907794593103878) (lf 14832803989) (lf 3277077) (lf 13893058618))) (node (node (lf 3288473609) (lf 1080969475564880040) (lf 53332690051153) (lf 3490133)) (node (lf 32437673631771) (lf 106115691372703) (lf 8389501005) (lf 3359103)) (node (lf 123705863954589) (lf 5436448781) (lf 1711436586065690716) (lf 117658213859356)) (node (lf 1333091880732491784) (lf 1843353) (lf 3440927) (lf 138551351017536))))))
set_option maxRecDepth 524288 in
private def p2216566 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd6a49cc2ad0556093449c4a4783c60aa2522ca39133615f2521c0a901e129062aa857f147f1adc2524a3d87860d041ec8a3b927e128a51cc42507ad28de2a983d68cf319e41ac86f50cb128d61a084a294670a54518c55707ad24c634186108c2f24c430b4a2f8afe28b64cd83d694571ad42514a29898a13b442a4a278af6289646d853e91e307844784a23869212e2510c57b143f1adc2514a1d82d212424a3c5790d6f251c35b45ed8bda1bac50dc6a713fd24f649e85f0943313b42bd45f38dd617b22e3c5c70be5285e32383208ba7174c0324a15917203c2509c34909692846060829e941f030c14f45bd89e216f432345c18b82185a506c1e505511ace27885bd8b7a1aca505c88b03fd18563758614941302ac4f04a07819625ba502c8e50921280e0ff83251117222c30a4a01875e05d41ae83251116196a4ffc3af092127f649f83d893f7105c1ee46678cce0d9a4fcc1670641245648a89e493ef09b402181ff01e227d630b86dd0bdd22de45b8678914724ac30946e38786157c1ec88a30cee1c0437149f3868212b24f8c17501d527be05b89ed884e27924f5c4f1094927a6136832693cf0d0448d49e586820f724f1c2e3055127860b489df808603c24eec0b107b103d607a820493b707841544669837e07fa2dbc3670b6e19a24ecc1d50971275e35685f093ab0ab415480cb05c603ac4e9c31d13a3222c2f649cf875e0d6a359c6b30949235e2aa855111ad27360ba88e70af5272e05882988d071c0434149c985ea0b0a4e3c411021d27160c882770661270e164829c9383019417985d70d9e18fa4dfc14b137b023c03b49bb82b20c824dcc49b001926de13d827500ed198e18185a4848f023c12380768b5b16b43318366936b143c22e859c93671bbc2d749b184e226be1da853e935b158c2bd41978dd61bda0cac19500d2065a4d5c3c307d526a61ac808106ad167e05882930aae0f622cec59f0a9a16724d3c56f056926962a885550b35268e2aa89a18952267e4408290933b225c191499b8dee19ee375867a933315542be410b82160c241614997878a107c1ed49958a1e14d24c9c4df0b192646063829e931f19941b3498d845a17ee26f85848b87170c2fd498b85b60a7a4c4c283052d0c3e186830f00ed261e23885a68b77179c1b385bb0cd9250610a82c085ef0bdc4a0498588ba166a4c1c0bd053d2606225897f85a616224bec1e3060e0a9a4bdc4fb0b0125e6112822d099a084a4bbc4470b1125d6223897385b616224b8c2e3064525be17182aa92db112c4b5c2d90b1125a646786f092cf0c0c182807691ef23dc35e496585ea0aaa4b1c2d30585258618582aa92bf22cc14b495d8d6e170431982988bf31bd42fc495b92160a624acc1ab0019255e26f84170b09255629085a491bb0a64317c8dd0c5d194e367865291bb16f446e49538ac613ec2bd4951912212e24a7c433129b15a42be494b8aa615f24a4c3010555251e36e86f8928b0c042d2494383c200324a0c2f900ed24fe35b86dd0cf924ce0f18932927b1ab437d493b848a24e60a48076926f003449ac1e1055924ce17e82a69263170431945fd8b8e17f2314c6dd0c5124be1398076925b1b5c495c6f50d6524a60e8829c924f12b4492c6b30b7a1b5c29f492385f60b0a490c2d70539247e2de86a50921247621389148b7f16fc353491b87860f6248cc5e10beb1bbc2fa46258dea189248bc9170c611d0e3a1800c922f1bac31349158922237e46f86789137226c35945b38b6612a2489c90f0529244638d800c8b6716cc359490f8c6624362e086b70951242e43386468c3b1bbc30e49098e66205403b49078e4e003235ac6eb0d692416391800c92070b5c2c449018b7e19ec1ee48ff8b7e1ad425548d791ae0c7a47ec8cf0d4505460a8810e91f7069c14e48f98346003247bc7010da923d628588f380ca0d9c2e986ef0cc923c615482ad02a60372477c64f064d23b6225858891d70b8c474c4550b4d239e44b832691cb1934355c6ad0d55238e24588e18de6237e37a86a491bb191c19348db912a1b5a46cc8cf0da9235e37f859891770c9437fc8bb0dfd1b0637586c091ab0304469c2d7053d2346213816f0915233e38086fe919b1b043758704919712f415448c98d7a12da463c10d0829231622e848a9187059c19348c187d61c1445fc6eb0d0d22f626f858691771c0432246378b8e18da45cc62f116f1bd42f548b58602169a459c67f0c6922c6219857c915f1b8c2ac48ad83aa12da32ac6550bb701942dd85da9157072c14848a9813a0a7a453c283114b071414848a387861562450c1750641227e43586f68cff170c33f489d85060a4a44dc6f50c8d22660ba83210afa225e32388958dea1bca449c3bf092d2246358888f8e021af2446c1a7093d222e37586489113047408c8051020203fc443c00900ca16bc37785d28b6716f4323831c8b6300242d985b0910b0a44441c4a5110318cc43fc6dd0d6d21f6141829090f71a0418e864f8b8e193a43cc43b08920dd243bc64710eb1bd433c4873813a0a8a438c00906ce16c4373866690df11042c2486d85ae161a435c5bf0c6121a62b4857a8b7300242dd85b890cf1bd4317417f831a05fc03b48658a461692431c7e110c30d041ea485f834a003242ec43f089a0dd242dc41d08ae122a42cc267063d) (ReplayFast.packedGroup 6 0x275258fc6830bd11ace0e086b2963b0aac156824d034607a2097c3af0a7a1b8436c86df0b8e04ba58dc92d0a6d2c664c984a4962f02ac21383d6962b0ebc1a0835d16271964588c92b09512c3e2b78984961b15bc57b4ad18c9a1aac324865b0be62b4205dc75501762aa443e8b0b8c6621fc2fd84a4924f098c27883af124d2c26319887f15e52c1e20c84230cd92c162b782e9063e1bfc57b4b03955221f205dc7550ea202ec3b083c312e21d8c581876709821d942af83490682070425486b10d721a0c32f83e9160a0d5a581c7610786098c5814b0588aa0e9c24b4b03868213c40e089f30d761ae4315867f07b22c061ea809d053e0b6c3a68117045925c623e840081771d441fb876316021d9c26087650682070425486b10d761ae4467864f0cbe19fc35580bb0eae0b5c2c58549066502ee3a8875b0e1a1d6405d876b0b12161416d85410e9a169412f816f12e102ee2b782e90ab6166c2cc85170a2a02ec2efc3b107522b9a05dc46106820d74020803b0bae2b9c2ef842313ca0f5424883c702de02ea580c3f70ec62bfe1d7826309e2070429f8afd925a27ca57dc5130b692816502832295f3143433749858aba261257bc55b0a1e166257ac1c515e70d042544af1813a02ac3c38aef85aa0a7a576c0ab0f0d2bae43388a695d317bc32e853e95cf116423088f295cb00f40b980f095c7010c0ff4ae184161742130c261009e08b256fc3c707ad2b764b5876e95b72b2c56cc64710ce229256bc0b105252b5627889f295a7213c24d86ac9403010c1368a00959b0eb4479412f8cb61aac5664111822204ba568c17515992b3e0d7829c959b010c1d789df06ba0f4c2484873835e21ca565c25f063d17b60b484270bda28224e7c043139d2b26055825f02ce2b1e1938ac58c9217cc4ef4ac385c6169a52fc1c10949263e131853e8e5f14fc30a86d88cab0e6432a834a8e5307044f5471384ce14fa387c56f0b351c064e880f08deb12441d787668ddf13c429f46ed80d20a02044c04f07620222375c1c103fd1ba6216816f02311b9e404881b0e72221a372c25d09c623ca36ec5db0d411b6e18582c68d9f0a1414385b08d9713b43d046c98b6213e433345bd838216f2361c73b00191ab63a3800c8d3f1c3c00646978e3e0032349c73300191a4639b800c8d1f1c4c006468b8e96003233ac717001919ce010800c87431ca4006434d87420d32321c72f00190d2e1cc83370695190632186408c1f190c30745e78c86179a2e7c6430b9d0d9e34f836680cb1a7c03245c98d3e1722004c6cf00110f3637383cc8c171b9c30545e38dce178a337c6ef131d16be37785ae8b9b1bbc2e645c58dda1712328c6ed0d2d068632881a0803f194400f461b8ca2186a315c6510c55196e375865a8bff1bd42ff45d98dea17622eec6ad0bb9022635680888cd71ab4345465f8d5a197a1c5c6dd0715197636e86da8c0f1b7436146058dba1972268c70109a11036380840c8ba31c042e845618dd215822acc6e50ab1134636484d08bff1b2c268440d8d1e10322eec69308191766348840c879b19cc1e645d58cea0f321c5c66f07150d9e33583668343181c0d045d18c0a06820a1c5ff028502262ee808880cb176403245c58ba201922dac5d500c9007e2e2801e801316d400449bf8abe297a28cc39d0a31077e01381de83b7009c0ed40d3804a034a0eec02703b90f3619c83cc8a370e7428d451d873a1472236c39b08d911a61cd8468808b008c022434b80520d2a1dbc397076d11ae1cd846a81ab009406a45ab861616aa123c3a5048d01261d189be805700ac02443c1873e0f0206ec02d01b907a601781e88a570e94295447b874611ea025c02b0095299e1258a668247048c4e349b386020cc22ebc5d700c9178600489b30bc129a62198a68958310942be4abf860216aa55ec287050a070c2d84abb816222722d7c5af00112ae61a083588c77194431d46398e0218e249dc08f12752ade23785a6956b041c15d4ab3913a22be31686658e0222ba28cc3670a32199437786cc81b7036c1554ab1881e169a518ca3105252abe516857c8e4f1c9c53e46bd8e021af425a4aad80ee2aae0168631805e0a9a0cbc1970c612aa60e2874e954f0e341c8854a954b134c2d24aa3835e1292550c2fb0581118e233846311e52a7e1a08a9d87a20f52300c60100c92a6e243834f07d12a6605889e48c031744376860094d302dc5344a978a1214f254ac50f096d2a4e2b1857c88a70da41b784528baf1b3c2eb4197832e2532548c41105852a3e3f287ed08ba1f8a464c70111912a36441829487a30f442544a8b87860f5a544c73f00192a1e06583ea950b032c1574a8385fe0bf403b4a819482221253fc277125d29f64a182a894f70c44189807694f3072c2524a778afa154c1ea4a7587860fb2227c373089d29ce1d7853e94e30aa40f1807714df035c1554a6d83ca0ab2535c5510a9e295a534c2930c62065c2be4a6789b6086a532c3c908ae0fa2531c5630b35298606583ec94bf0d2452ec35707d21a1e34186568b7f122c2df8686923f140c2c246f3923e1bca52dc88f0de12966447861094af0a4c52ac8b307ad19b6336836694a702c42f84a5183aa0ac2527c0ef13a20c9a526c8a30949292e0e281fe8be317c40784a43948602a42f8c5f10d5a18d41494a498762)) (q (ReplayFast.packedGroup 6 0xe043364bf583fe066c0fe4bf382ea0c9a542ca8503f92fc627784e1094219b42dc83c701420f625f7c2e917db09b418f4beb902a0dd25f4c1c513952d9e5b385030ff90ee61dc849697cf097c1934be581960aaa5f1c50917c325143d34bdf85c616925eec4550b452f6e367866697b306d42524bd7850a0a1c0e18bd494a30b8c5284bd58b6216ea5e9c03d02e203c25e8c113018d2be629f8af9076a174a5e7c1a305512f360b78320979710141eb8bbb87022eea5e4c2e915952f1e20c848a978b009401180ee97870b5c16d877497830e5c1ce853c977f275c3268320977b0e5c1cd848e87030f5c1c083d8977716dc34a843483bf18240ef4bb983460ab25dbc2e315ed2ed619c833507b12ece12c82e5063d2ec60af813f01d510161e2840507ad10361e2841908b210322f0c5e101a92ebe1ce839b0b2d2eb619c8664872715bc2308392975706d41e8866495f314fc29b83ad15f12ea62b782ef0a2616625cacb7b172a12a25cdc3c70cc902ee05d8b9b0f452e9e3cb8374974b1c1c30384b4973f02c45a84b9b8f321d3c3c78b9b0f162e7c1a0858905b61db45d18b998cfa21fc5cc4ba387b20f741e1879b07ee109c3ce4ba18d02193c1338322973f0274055829f05b61db25cec4ef0ccd2e6e3cc874f01622274319887f06822e662fd84a2972f174c1ec8b95867a19ba5c9c2e916192e260e784a897070d041ec4b7f850602c4242c1cb170509fe05881cb06822d7c14b41ed83960a5a05dc0bb0faa20dc3b487eb04fe214c5bf87bd090a1ffc02184c1109e0d045c4884907ee21042af834906b2195c3308659111e2bf449584b903da12a25c4c3410086209c40787451712027415081af09521aec5c8c25f15f92e260ba8341008603c42f585ef13ae21d449586050c9a0f64579835d064e0c841e381b5038e0ec412c82e7110d2bc659c86ff064112163a3882915e2130442781c10682010c25486bb0d72171c32f867f06ba0d641ee834910820fdc4248485084e03a43c380cb05aa0aac1998b1585fe26da13fc7d50fd61da441b8b89162a1ffc1368b9110ae010c57e86810d7609fc1a0884907ee21041e183d9013a0a840d78ad4972309b41748b3d967a0c7a58ac8370ed2098c58a885706020aa40ea8043038213c44f988a303f12c56578856f03822c5442483f71082010c1a083c30aba0f6433b86810cfa233c30d860510fe07e41ae89f303aa14bc15482e30b3109fe3ff826d02ea0c9c325865d0c9218542f986470c4a14b43a38829166e00cc5c8809d054206bc0fb81d509e20aa429f822d062229ec1d3804d04fe02425c8c26d02ea0c9c324861513aa07540e081f6971f0ebc48a4b1580862c525c6c1a30d592e263f5883717121ef25c5c1fd150a03b25c4cb7f0ed12e1e0ea82a8970b18cc2e081c515c52e0e58482949703182c0ef4b7f81620a0c14981bd16112df6287855b0b2d14ce24785330b392dee27084a496f30f1420c83d687270bc42cd433b86760e4a5bbc6ab0c3127f646c8536817702ec3f089fd0f662c2e14181bd16160a425bac90b05212dce17489f896e30b8c28485a495d72bac32349fd8ebe010c0e089fd12061fd24fec25f03fe1704325832702ce25cc3be438982ce27f205dc0bb07112dbe25486bb0d7218dc33f82950aae27725b6c1d516d7032c1564b63845a089c02a820f0b5a172a05dcb6301752da643f81bd13d52d9e3f9837496cb1fe41fb87f696c7071458589ca96c3272c45c89de96a322741748b5096bf18d433f89dc96bb161426f8b5896b7009401180ec96b307142524b578c2e07fa5aac9dd00320e1402a4b538c5e22725a8c90b06412d3e1718a8583aa2a125a6c1bd11b916ee17582ed0b690e2605d83890b761eec2c48b110f560b643b781c1098202ac3dc8043068212a435c865f0cfe0d641ee8349084e2d1e3da83f70f6d2c4612f81c100860d040ff8b110c2516ee05d85bb0b120b5c16d87fd0eea130405587fb03822d1c3fb834900862d2e1a08b1396260d625a4c92b0cb12d1e1fb87f9084e27945a2c341121b243433e45bb817616ec5a1c25f00860d040e08afd16831aec2544ac9941202ac21385eb158f21d44f249fd967a0c9a2ddc58905b62b243b8438981762b1c2dd87ab0f52098c2c482d90ede02ac1c489fd0f690e2605587af0f5a0f8c1fb83890f6d16ee56380bb0b120b5c16d877504c62d042dd87d896830b5c16d877501561fdc4fec3c309e207041a089fd13e52cfe2af86c709692bf630d85c7166d16ee05587f10fde0f8c1fb87f9071305a42138043075e124435786a90bfa171c32e8119023a03a429f853d013203fc081838901aa132c2dd4ac7817609b456387c10f522bf459ec649165717cc30a8043166d2bf6136858905b60c9c0b38772958f02ec5638b2b15f92cee02186ea95fb16f457e4b398ade0ba44c24afd84da0c7c17182e90f7e16942c2850909be070457e8536966b1ec41ba4b2b8b1209b429682db16562cd259bc1ff03fa06bc0ea82a1055a027406580ec966b0c7c19382e305d2059c15487890b0a169425f824f1667134c2954b3183aa2cbe15482ad165b054c06e4b2b8b0a137c594c6471256297a593c4af098d2c960ba81670f012b1e13687a70b120b6c3b8816701562b1a591c7c906e92b46136817515a20c92590c1f703aa) (ReplayFast.packedGroup 6 0x2dbc5a289bf196a100263fc9bf0eaa2d143f282d705b21ea43b980a918fe1fa4262878f039622e614c88b913c131fe4df875505b21dcc16b87a90152072c63f49bf937e1e3c64f87e709821fa4668867d10fe1ca2668c3fd0fc22dbc3f18b450fca32ec20b842719a1327e1fe87e1068226fc3c78b6f0fc60f0c2af8349193e33761f48cd78d0a1a2449586050c0e12a41ac81ef0971327e4df84af098e2dbc3f183490abe0ff43f083c3168a115454785a30a12150425a85850d7e105c43a8862937f2dbc3f183fd0fc20f0c5a287e5098a130c3f487e706820ebc2af834906ae26fc32b8455193e2a3a669c4b50d8a1b04335870507d230e62a98c5296df2dbc1fc875496df2dbc3c783f50fc230e43e049158156245261cc341168a1f946698cd70f5230e416c8773084e24360e5890d13c930e66698b450fca13143f483af0fbe1c8c4978773122b05a42138914925f336c61c8a8302fa24bc1964cdb8316336613b833299af0b5c654829c96df0fd43f08b6f19a702c466987a896df33643b982d906822dbc3d4829d19ae240a66ccb4515921f9266bc1af082e33562c384df18f9334e16b88a899a325ac3b94ccf838a12a2665c3c307ae0fa4660c8750d092d165a283f70fc60fec3f083ff0eaa0d046678ccb0fce130c3c781c1198212943d486b9120619fc20b8cba999f0fec3f0834107fe1d545a284df09e2161c3f482d7098a1ea4660878e999b0d046604b5f90ce2b5a5a2c7d907f61f845a28b5e997f332c3f34cb9927e0f525afc3ff0eaa32e42c44b4587ee1f8c1fd87e1078632fc3f384c30f1e0ffc1a0875516be1dcc0e08b44997f32fc1fd87e107ee1f8c26f8ccb8692157c1e18341147a128c35886b90d06197c1f6835901c60ffc3aa4cc98162072c14c4cc7816e0a62662c4d50a09330e35d861b15c532fe65f886f0fc132fe65f87d8998302c45b74c7f98fe0a6265fc3ff0eaa161465cc3f70fc6105c2238cbb0ee61a0405585c71972311c3f3878f0a5e13143f44cbd82ce0f5c45bc8b701d52d7e16d87a903962d7a5a2c3f70fc60f0c5a280ab07b132ee1e183cf10c532e6261878f07fe311c3aa4b5f96be272a65bc0cb01cd32d62c3850110f21622659c3eb163e03aa43cc7df10f132c633586c4995f11042c44cad808607fc4fa80ee995707fc30c861513ae1924077831d01960b8c15587c0995307444824ca78c0a1aa2652c26d15c5328e29f8ca1945a0c9a64fc88f18b331642d14c9d911e12e2505ca0b064d326e3f283f5151e122a64cc7c10ad21f5264bc163064132560ba8a5299270c8c648c53f145b1974325494f815610cc516894e991f225c2bd4c8d8642242c55d4c8b849a093c2d24c7d8682279449f84ac8e0302b446e832700261c0263dc2490352086a63ac0ab18ea31ec4298c7d0f463226261884f190614be1a0855f069228f448d86770cfa223c30284b50a5e0d5a2cfc86710ea167a643cc470be619244614c8582aa037263ecc7b10a631d40558827101e1d141a08b6f0f7a321430c86b918fa1a042e3804304c62cdc3ea4c7d868202ac1ee8af30842071c63e4bf197e2128a642c0ab0cfe246c641c3f7108132064e58c7f8c6621fc4f54c7d894606d45f84c7b98ea13143d18341015631ea5b7c1c516dd31ee1fb81c1108231e6254893f123531d6424842702d202ac63c8c750f4531e65648848971f109c0b480ab171d31de15082ab055a068c17e81e898eb13145c7885298e700dc05380f098e313a452f4c6f87920f2c43842bd84160af2232c3ed07de0f2c2d8866708ca16d2636c0cf019a221a635c8f30cce117c2d880d1135531a6473858098cf1a0431b8ad698cb0d042518b4906b9318e2cb88d90a69318643f86f90b01317e4d688db91b614da62ec57d13362a2a343c68706b5306e27681c5139618cc433886b0cba191c37b8c1a98b713b42c04c598a1212d262bcc4909f6315643f86f90af5314e2ae845d0b2d31462bd88db0a69313e27681c50af6227c1484c4d81de03c4065809d055a0a840ea81af03e92eae1ee8b79067a23ca1e8c4250afa1bdc35a867b0de20d044f28a35188a0f5427c84e70aae153c1e383d10cda2eac0e385b89897065c55d4c4989f6297a623c0ab02ce277a622c3c5083e30cc2be4c4389ea098c5134c4191b214f261fc845187b0fdc41e4901884a24042bc4679866e0ce419a87ad0cf2277261dc6050cf9230e13688c298732a0c1974c3789da28861a08a209133109444c4c3591ce15f2480c9010ded30ce37b867b07a9303e40d8c0e9863097c4e64c1f981a307a09bc137027e122a09ac2e7026a0c82399c733185f205458a87ca985b08f411a81f6826b04d415b4c2b846a1462614c51f0b45309e5c381f6984b06bc2544ab58aae0f1c55a4c23838a0a62610c25f17e5307e60e88f302be0bb41904c1d84b20bac18f4c1b84da14dc606857b0b020c9c18f85650ace10bc0af823f11e50d1e4958347038e12a260cc5691431305e31b88a6982b139c2bd4c13878a0f52608c741101a23ca607c739101223ca606c26b181705c41934c0980860d6a603c3970736121a602c339066a0f5215ec13d02760af2601c397073a14d2600cb5b176a23ca5ffc17116a52ff60dd8bf097f7142c25a4b1586662c541974bf982e216d2334c0370cd12fde2a985710ae6))) (q (q (ReplayFast.packedGroup 6 0x282a69dc5d30b6a16bc367809f052526fe2768b5891eb33d43ec85fb0fd624043f087210fb61f741fa83fd07f61f8c3aa87e502ea0ebc69d826d04e21e3c26187e709da157c1a488f5137d34ee0ba85fb0fd60c9c325865d09da14fa67accf512021f841fd87e507ea1f8c1fe87550bf61fac69d87ed06020cc41298d650fd20ebc27a853f144e1b5437086df0aaa15342a986830c6e1aac2d384551a3a0fac07082929acb151c4a24cf59a761fb41808cf49a7724043f083fb0fca0fd43f185fb0fd6158c69d87e9098a315c3c74d3b8bf61fac2b183af1a76310c3c74cf58e4631ac67a832d048e251267acc6b12021f8414685fb0fbe1c8c170818b00ee0fd41fe8c8b01ba0aba65fc0dd055531ae0a382aa944b28942c04a3b884a2952480c5fb0fd631ac3f484ed068228ec1fc83f70eaa1f9405888630aa6240251dcc6b0fd217ec3f584ed0fc60f0c43187e507fe1d54666878f098632fa431c34109da0f3c2128a3b10c531ae1e785fb0fd61c843ed87dd1aca1d541fc83ff0fc61f941e1842510c619dc33e8683111e181443f8cf50682157c1a48a35095229944d484b5097213e427381cf037608f46354d658bf61fac6b28a558162295437e86f70c6e19ec5184a55816226642be8ad70aa629526b2c0b10bf61fac39087db0fba107c21783411ac61a0433d86370dee0a6414981cf0aaa1b3c2bd84e70ccd358e2fd87eb12360f743f1842507ee1f926b0c6cf0cc9357e2d383f10555357644789d90559356e0e284ad134631526acc1c503ed34ee2fd87eb098634ea68cc61b04da010c57e8d189aaf027405880ab0f522bbc3b94d538cde354c32483211aab0bac17688f29aa7157445f86c107de033c25d85170ba535462fd84e70fd5307e2b186a30d5e1a94467864f112a307c6294d4f8692157c25c4d4d89c63532372c25d0dca23cc6a6c5650af5352e289850d11e52af614c8abd052529161e18425148935262b185e90bd617cc46788950c92165c60fc9ad0996307a471c8e30af9351e31b82909a8b0c844e880ee993717ec3f587ed0ac6326c470c8e10af923d622f84571a8e12442148d450a7e14d412e88f49a8b157c36a86e1111e193c25a8d450641351e2af86a30d5e1aa4447864f0cba12d419089b11a8b144469349bf875e34744df86a30d4e1a0c32d83ef01c60d6a6a1c3af132932a66548d41813a0a8269fc0f101de028406a4ca399461a9269ec6b7146934ee3f38d3989da348452dca5b135934de1a4835a9a6b1f8c1e187e5084a1fb454785630aba15f437886f70df61a0c33d8d338d562a6c1ea4d2f8bf613b43f54d1b8ab6346a690c55d0a1e284a4f4c17513d1343e1fe886289070ff4687448180860d242af85fb0fd6120c1ad86570cc2196434185c7112a0fb41f780ef0aa612042be448380860d242af8d2f01de120c1f7868512563482698c4cb0a3534be2fd87eb0bd634b64958c489a57010c1a4855f0e421f6c3ee817501de17a42f585ef0d06223c44a860514ca0fb41f7835b0aa6117c23f83a9076212d447985fb099615e43f54d2981961f040ea82ac9a4f117422f89c09a4b13b44d64d2381820a82690c5fb18921faa68fccb107dd2fc61e28bf09a3b0ebc2474ce999d2228268dc50f0969346652587a891830aa415682e3019623042ce4d178fca0ff41fa8755151e05d42474d158b8a172c02a4d1384e20c9a688c325145a14ea620c2eb0a260974620859c91bf237c1ea4cbb8ad632ea687c3410fc134361e183e89a170d5c25a8b9d911e195a270c4e1173923be47786ae9a1305dc1934d078a1e2bdc2ce856b15cd32ee2b688f2970f1c0c38487071256197c32e84a906ba14f40d7803304a608125a2c88f10f12b361da8acc90f32e1c25b45fb90f21f642fd87e919761d545a28cab8fca05d4262878f0086097c0e08caa9a0b105c4f24d03839627ca680c23713812d860e28b6099ff1af43584cfd8c9e097c18e4b6181622d8267dc0a913c12d7620b8b5c99ef22843228683119e0fac2a98984997717ec3f48cbb19eb13043f34cbb99760ff43f04cbb86822d142fd87e9098a0fe43c787e30abe0d241e18cd707d2115454785a30a12150425a8585111e105c33b8cba8bf721e43ec82670bf526fe24786a30d5e1a0c31b83e90aae0a4a2fdcb450fca0ebc4df878f0bf61d5467b8cf509be14fc36b83fd125633e651a87e099ef14f436a888f09861f9c1fc87e30abe284a67ac9bf0f1e130c3f38b450a12143c3f685a30b4a16140ab840f07f211ea2fdcb450fca0ebc43c87d902ea0c9c32686ab0922105c2fd8b450fca21e43ec83af02ea14fc43c8ca10fb133ce66f853c99e3168c2d2845505c6123c677c8e5064933b60e588dc99d70ebc29e4ce992160a4a673c4f10a6d33962828ce387221622670c6d719a324ac51a4ca390ea0f5a613c1bd184d26fe27889be993f02a414c4c7f82ea09b41d78ca2937f21e43ec826d168a26fc3f24b6f82ea0c924dfc3af0a7e1b8436b861b125607044f987e1194a0ff43aa4879937e1d5463f8c9f0fd2161c26f88790fce130c3c78263038229360218a4d03fd21e65b787e30abe31fc668858709be327c3f48b450fca0ebc1a48ce10fda162421d887909a6168c2d2830508f53386287899519bf23dc25a4cd196de2d144df8400996b105c2c44c9f98fe) (ReplayFast.packedGroup 6 0x37bc0064e2183a22a2270fc3b102ee124270ec3b1091d386e60a8b909c33276c34f4e17867e0d144384e15855a054c1544df7868237da709c30b0b49376e1678dda9c230d042198df68ab319ac2ac4e0f9252190a706c333065a0c0c6bb4e0b878610cc0558a2e9c13169c2d182510a560db41b984d30b0a161c16d84509c0f11442c241ed83da1eaa702c31301b9250e4a182ac9c070aac642cc850b4d38062788c929bff19ac35c4c9382ea0ebc6494dfd92521ab26fdc683111e12d41f7850917b92a3627881cb151937e6055852e9bdb0ebc6f64df7943e15fa6fac4390829337e66f85349be716942d1815708f51bce216816f0de529de43a889514ed37c60d78de49bb7376c2bd4def805a00bc1564ded82d210b43794deb9b4a1b6a6f4c1e306220aa247ac3410cf61ad447a89e49bcf157c2a984b9196332c41f64de589da31546d94de393b624424ecc88f13b137861548943805e250a6efc2ab1b4a27226dcc14701b9053617a82cb05560aa40f18db904ee01dc0a689c893fb156c28784ed13fa14dc1718b450da937762ad82eb0a2e1662651c16f084e328a4fec56313f9376e2b484809bb3074434f4dd792521b0a62fc4ed18bd375649684a49ba70a746e8c1d10d21373e167829e9b9b10cc5574dcb83a21a2a45dc2d109022ce417488ba9b930b441614dc78ee20b6c6e2c29d1b87074434b4dc1882e109c4b9877091ff23fc37b4dbf9b4a299c36d47478e8e23c43564dab9b560aa2460c2670fed1b061e1855f08ba1b0428781d5118136f613387f49b77099c3fd4d8f8cfe1bdc6c746b789da1adc6d94db9859635dc195488783ca2a22360c50f0aba12dc44386c101961c1415582e3136936de34189aa9b6b0bd4196486586062192543c455150d36ce27684a49b63099c3b34ca39946122a6d7c55b152936b621388fc9b5707843564c398ab630e26d4c89512a530e628788c90de1221e22e850f096e1b14360866b0e0a30e41f5422f86720cd41ed419d82ee0c6c15a819d045e221a6d3c17513bd36960a680dc9b4702b401c80f09b43079c1564d9f8d6a12926cec4331515366e666879c9b3302dc054875e9b2f10b44714d95907227bc3df4d938ef60dd2669c8df090d26f61a4855d08ba334a0a2c145137936461d283a30b45363e51b85788bab199c2ea856b0cc936361d78486855f035c1574d8b89e229e26c4ca3f12a533d60e584fb19ea0a426c3c4df10dd361620e8459090d360e28489448cc714a43314d81846612442458087028216d26bfc235046212da6bec0a3052535ee0e284ac9af31134281858c9ae314846b84d77831605f403b4d758a02161a6b9c301065e0cb463582469ae311c42d14d6f810201f424746f38de6160260ac565182935a634e846c9ac705641984d5784ee09cc4b3832f0092169a35bc6b71359252e44a8875084a252c51c4d538de226b237fca630dfe22826a8c1bb052135261a483ee9a6b106c214866e95d305cc1378ae901dd1c8639086889a6313b46344c3b9876191a697c4ed094534a60ba8d19884a122a47ec59b11fa122a68bc0ed1a1f028405785ae9a1313b451a4cf98c920c7a67ac5550af5120624087c093fb2bdc28784ed13f932ae44a86129693128c5a483568da7159c53286d30af932a62768c9b8682109450f858098b324fc51a4c3b912a349260fc41b0ace15f2279c4f30b012e462be857b070e106c3334b6b8d7e2a3e43a83d4934707141a089a307a129761358d0894b70d0452e47218c0e12e2369c8950d0917ee22f845711e5120e303867c89031c8426284c10f1e1f9c36987d909021d541fe83f907fe120c3f087e307860d242af8cd714ea0fa40658949151d120636987d90e4213043f384c50f1e010c24087e507ee0fec3f187e106920d046ab83591876358a240c6d30fb21c8426087e7098a1e3c2fd87eb09021f8c1fa87e11aae10944f2867d120b21fc62444818692157c24084b9120334b435f46d38e421b4c3f083fd07f632ac3aa448183aa2dac24046d38bf61fac39084c10fce13143c783410da61d541fc83ff0fc61f941e183490abe10946878cd71a6a19dc1f4888f0e47115462c46d38da61ea41a087230d021aec6b188f5895202743edc1af05411c8e36987a90e4213143c7804317211c863f487210bf61fac26387db0fb223d4390878f0bf61fac39187e5075e310a47ac5630fda218e1808945097e0aa2391c7db0fb234bc391875507ee0fec3f187e11aae28f23edcd2f0e461d54390878f18fe1f9468c83fb0d7633e2391c5fb0fd60ff41fc83ff0fc21f8c3f283c310c51c8636987a90bf61fac27687210fc228d435c867f068232a46b1472187fa0fd439188f112091b4e369878f098a1c82369c6d30e4323d43f446d3898224043f083fd0eaa010c2fd87eb19ea1f6436987ed0e421f6c3ee87e70ab634c43f2817507ea326c3f18a8f083610a41a48c1f1a92345c0778d290762354c6a88a5b097134c648083fb0fc11b4e48087e107fa1d5447a83fb0fd21f9426286d30f1d34ae0548167142b285414c46d392021f843f48cf50fb2163c0218d6904b209ac26087e7038a1b4c1fa87e28da705d439087dd1a560d242af80cf1382176c19086d30c8a191c447892b096a34c42524d6d85320a446b5c0ad0d9d35a667a87d902ea33d43ec8d67838a)) (q (ReplayFast.packedGroup 6 0x7ac1fd881501620f0c46587df145a295c02184170be2056405d4a2d86de0dc41cf83a306d2253c7608c4a91970dbc1b8836905ea2e1c414856314d2364c165818f065d12ce039828309021f2417a8cbe83bf3ad40ef84b303f209b4287882591ae2b6418f44b383be12bc3e481eb00ea0b8c1748481096620a476c8e470551141e27b8ec2896707e40ef84b18a1e09b462f427d945a14f20efc8210f92077c17188ca83bf07140fc826d10061cac18f86470c92219c30a82910532292c6ac8285050e235c00885af0a26077a0fcc1f9103a09f41ff875c84fb2094260882103f220741fb8819069213143cb81c100860fec5a5881483f320941d2839f0a0e09f43f984c50f2e152c0e084c11042094c6c8875d00863ba440c83f5102a0d0425486b10d761ae4467861b0cbe07e41ac81d5096612c43e48abf1c6220b415487df05c615bc2cc4ee9904a13143cb8eeb1dd220a2775ceeb0f913ba61f18d91104a141c13e87f3098a1e5c3ae87c900862e1c3ef858706de0dc41b482d705b21ec46c98283148705a45214d91904a13044108d91105a156c262879707fa3ba2775c34d18ad09f641284c504f93ba61fc8815103233761a083c308ba0d2466e4ee781960fba13ec39f0a0e0e94412854b00da01d418c827c9dcb155c1484ee3834a0a8a770c2d1053d3b760d78d229db70b342c34ed181862bba765cbe501d5264616b89909d8b02f45774abf87460e9455f45079da207ac76284df104a01d4039837106d2141c2a484c11b221f2476d8ecb1dba0b5c18b82a91dbf06ac0f44edd83d601d4039829d053e074c0d182a9055a0c5c07983330eba03740ac804307ea32dc40a8cd10bd53b2e16885891d960b1276dc7b116b21aec3278637114e120476c82e305ea2b2c3f94ed986de01cc16082c705a6043a4a8c34912a228d26fbc4251bed16ae1748320869b0dbc1b883a306d20e942b48563069a16ac4164ed790423b5624d86429da33b443cb4ed384ca23ca768c4c510493b3e1418ecd83962212765c123053d3b260e886429d8f16ac3e44ec580ea0dc40d6821a9d87097c0de82269d83105c6c9818f092d3afe0e28b591d7b220443e4ebb838a267e4cf8b589d73063c2238496918f10fc4634925875e249275bc50f1d6e2c6c3db4eb78a1e38e458dc26716353ad61d283a31d63168c416449d893a3ac2759cd8b0396267a24ec2d30a5a338c2c3849d0a093ac6758849b109e1ef475a82cb0ffe3acc0d582a90fa92c6e2788b1a9d6b3ac43de849b109e06b41608eb30ffe0bd43ea4eb389e2099c3ea830b10ae143c58d4eb1859e24a258dcb1b1b15336e1658cdb05ee38b24f9c9f30d6a1b641d785349d5f10946344ead863e3aae44b89529d5304f40754e799cf21292753c8350f761d9c51d88469d4b0a6405c86ce9d4707143dc4ea181ca07f274fc67f0c313a763278b6e93eb010c0fe89f501d93a6e2ae87b49d33301405285ae97032e042dd4e978a1e317a74ac7a1038a1eea749c7bb04da1e2a748c79d04da211a747c75115c61e2a746c85510a63a2e2b189849d131fe43fe88011c561fea256c4ed09593a1e054816711b9338e67185869d0b15342bd4e8380822922227c36d089d3a06433889513320a4a73fc0b30d9d22e605488b89cfb02c41eb4e7b81422b7a733ce67053939e62878b1a8097012c0484e7783921b3a032c0650da139d6199832f04f6259a739c78d199a1f2a738c4fb1bed39be37e8637115528ce43a8a329cdb06b434b4e6b84f21e32734c4fb16b1399e0d386969ccb069434b4e63821a0b0a730c4d70581397e21f85889cbb161c6bc843f1cb714045914e598bae179406a4d6b9ad607142aa829110d619246104e5789f210a42c04d6b838a201440987311ad6191c6104d6b90ce225414c82911ad6386a62ec43318b939566f789b89b9f02f46e74601838606cc2d8417b8c0205ea5dac50d1769394e45189f29ca331d43c348738d021aec1ec88730951393e21380b70786295a67bc43b0b092f2e02380fa95d300f45744bb5976a2f2a65ec0ab19792eae2ae8cf6956b0f1455a49278382249a54dc4250ac615f437886830786157422e86f70cf60f5437d86ab15351b9613886e4845f08bc5d54ae9876a2ba25e5c39b179507b65e181ec9b032ef46c04cf788ba33da55ac5531569385e19a8e168bbf0e6c2ef4d278736349a6a5c39d1a952b361cb8acc8bf70e6c2fd4c6d804a31b2231c39b08c52b9e1cd8ae68d7b157c35e4c6f867231ba608c823182139360f580ba811305b404449399bde24e2478c00b11e1392e1898c6a857b0a2415e4c458ace3112570c28915c110362b6840c8cab00a432a4e49817a1a7a1a6c7df06e900c6018834c9c8f06a40f44cbd886632f2722c41707a9185e30b82909c870f0c1a483410972120e24183d89c83186c0fb4a8f951e196271fc3af06ad38f6168858897130d145c44e3b905a0dd271cce2b0f6938de494868a9ab713b46ad4cb785ae0a7c156809d196d38d62ba80bb05ea0b34197492d89e2362c4968994970f0bd45c34e338e7e23c45444e3185ea0aa2717c1e3060e0aa26efc45d1a392e1e1668dde8b170b64226858a915b0b6449747078e0e2e1c30388ac9c5b0cb419782731aed38ae28789bc9c5302ac4f6496992d22c32713cda90e05389634183e89c47) (q (ReplayFast.packedGroup 6 0x3054479439f84ce072c1cf485d999a20e2036c06d10b9313e0368cda94ff01b453f4c4b80da3832613c06d1ce90516036814496eb01b471648ad80da22b20a6c06d029924be036892e969701b46ab4b4580da35da58ac06d16290dd60368374950701b4541493b80da24ea53dc06d14f50c3e036830e92cf01b44b34a7180da29c2556c06d155924e60368938936f01b44db42f780da0bda03bc06d00ed05fe036817e95b30e5442a4abf8b0e137c75d4a698a9e1534212899a916702c44f847f3916607e21b4c55b0fe6157441e83f51066153c2a88c6706d128b62768c508fe7130c3f949f787ea2cba3f9c7f30aba153c2a8879b07ea09fe13f87988c5f099c3178ad693771544058895f0a9e39f248ccc5903f124562a789058aa209fa477c49b0d2d228e48286329033206441e47f38fe615742ad881d105a1304437c3f5107d20b602181c504c6114a414c9d701d920862e081fa903b0fd441e47f38fe6207435d8728903b07142a88d468fe7156c3f984c10c2d2066260883e902b105c4b548038132041c48c80d48fe7333441947df89361d0a3e4c1c50086333441a826d08a51ec60e2804308a51e5e666882e8ef712a43aec8a319491cae24d86c2824f09b409347079906212230bcccd1069114e2a8861703fd0e9641e83f510650e8e3ea87cb08961dc21cfc55116ea0c9a1cac54d0aa2313a1bdc48b06f6123a1b4c83d07ea20cc0fcc34113b903a6262884c80db01b475a855b1dad01b61ca881d00da0fec40a406d80da130c4108369072a20741ff875d01d220a40fc8df90a5e1dec058844712e61ec21cac06d08a607e475a8e2b06d320641fc881907ea205475a806d06d2130c410839503f2143c26f83af06e3338429a436986d2206213ec27d06490da63ae806d07ee207422981f9075e0fd440a8eb50a1e0da43f980e9105201b41a089150e0e1dec5c987df05a6161a1b4ceb500da07e4261882106d20dc440c83f7103a0ebc1d2892d0f610dc603684c310423ad40fc839f07fe0dc21cfc0e9105201b426188211d6a07e41cf83a30eba38ac40e8eb90ef637e443788148e1f24ac6c543719c5620721b4c1f90a5a0dc41b485048c87182c2dd45ed925629e22f3c6cf1aa112ce0bb8d12874b01b4074882905ae383a1a6c4ed1a42224451a40e981d21ec41d183a51d6207e40e586b681d303a4764806c81d307e4276806d01d21fcc4e187df0ad2130c410834d105a143c69c8c5110320ebc1cac3f710390d3607487f3157e1f22074c0e90f9101b6036879681d307e41a684ed0af61bdc35a80e9072a128c2598341102912ce036879707ea03044788642872b07e41a684ed0af61bdc35a80e90fb61292094c34907d103a63d881f901d21f7c2b484ed0af61bf432784b307460e941ca881d0b5204a417189ba872b1ec40fc80e90fbe15a4276857b0de218e414186fd0c9e04d437c865d0c6e37940dd81cf10061cac1ca89b10bce1d745f9825d1a75179e0fc80e90fbe15a42768df7145912ce07487df105a0ba425940e981d2179c17187c9105a3b54410855b03f2143c27689ad168a1bc22f3c0e9096720b40fc84ed0ac607e40368797135a1bc44678af708a7130c4104129873e0e8c24b83ff07f6105c094875c87cb179c583432b830e0caa1c4ce7f05310dbe30086cf014a0a4a0c4c2db11d904a652a8814824f2fb41718c2681d30e8c1d28ec680e7069c0e9406d8f9201b43f9836906de0dc40748d9300e61ec40fc826d024e0e243ae412786d20dbc1b88d9303f20ffc1fe881d102a05bc21383af11de1242074c7c903f2049c40e80730f6203a405e829f05b60ebc414834d188503a6093881d00da1fcc3ae817500e61ec407481f904da100402180c308a503a60fc806d0fe609b403987b107460e941fa881507f21d740218ad102ea0b8c09785a9105a16543e480e91a39049e03687f300e61ec409481890eba07e4021815904da0f9409384538fb6282a1f2c29d053e06bc04e89f6825301cc3d883f7103201b43f9839f0746125c1fd83ff088e20543ae882903f2105c1f28129059e0a843ef84f5035e15a42bc8cab19490f9614e829f035e02746528e9f15150a062f5807590ea279a036c7c900da1d741ff84b3103901b603987b106de0dc41b4806d103a01d46c9816906d20dbc1b880730f6201d46c98abf105a07e4036881d008617b440a83f51032117468e826301d32bf4357407585aa0a740d3864280db2afc41680730f620fdc1fd8819008601b40ac80e880db07ac0fc852d00ea01b4140845281d30fec40a83410aba0dbc1b88369031e364c055891b0cee1a0433e88cf0b8e1814074835901960f94155896505c61c3c3ef4453873e0e8c24b833305ae0b5422944b3896628b61fe881493370d0427683d5133615e2259caff03f1077e16d898280e707e4039875d07fe20741fe8aff102901ce3e481df05c607e4039881907ea205405882ab0552032c0ea826313e901ce0ef82e301be0f8c0398cbe83bf077c1fa881507f233343ae41df9d6a077c3f981f906de0dc41b488190966207422e8a2d0eba0ff440a83c3075e0d046698417084e10946c9896b105128b63e48eb503f212cc40e804301be077c3f98a2d0e16186c1318a4a945b20647458b0f1052232e5c3848089671f240ef87f307fe12cc3ae88191d6a) (ReplayFast.packedGroup 6 0x1d3c493876684ff096c53583fd102a0ffc53484af103213042ae827e94d314b45344d8390aa157441f4a699c6a3a4413f855d14d220ba40ac25b14d60ff426184c107fe3a4440a855d1daa20fa40ac28d10721e941a081c509521ae433f8d951b0620543c44ed5905e2bfc3cd4ec990ae156c4274e919096157441d4e6f89da315271ac8570aba2102716c4750b45381e1fc87529bef0ff441a4d878a9a2b024d0c58519ee228a2a8c3af1691049e093855107f215441fa825b1bee1d7a2a8c25b098633ac1fe8df71d610e566f78a7b14e1049e09383f7024e096c1ca83ff19d50e5609383ff0aa213041ca455187fe096c554825b0aa20a44319887f15e612946c3875e824f049c703825b07f22aa44d0834107ea1d7a703c25b19d6364c1fe8e2d1d6133ae3b0855f0ec92dc61fc8756824f049c3c881c504b61d5c1fe8e070fe9049e260812719d60ff45b8879d106238b60e28e07868226825b8cb710f3237de1a081cb134315444d04b718aa20714148863310fe2dc4579883499d7096c2a8874f0ec61d9c554829116e309b41d78b70833b058c0ce4b6796ce1e8a477c26d19d50e5612d874f072a1da2093c12711dd360e2a7886091df23bc6b9c7d70ab61f426b1c7d70aba1f32093c1271aae0fe412d84c31485355e2618a5299b71fec24d8906824f049c12d83f707fe29ae3b5855d0ec126ee1fc8a52872b0e543b3412794d60fe452984c107fa154409387a5137620e2535c25b1486130412d876b0eae1d8c3a785510ece09b455482910c6621ac32e864914d530ce6198a9296cf154441b89bb838a0d044d041278aa21574417879b10761fdc39a8817100e20fc0e289bb052217044358649024d29ae675859117d9294e76b855b0aba20f2521c76b0ab61d924ddc5510c9618cc5f684b305260a442dd80a50c011cae3958844922b05044e04905887e1134591414d8276200a017c14d005e38c2451c44906e920b618582b08f931ca442a47b183320032292c525128919561d3835a8c63079c597462f8ffa14045b3436994f6169c2d284790697148c03b427f90ae20e442a8a691095096e1b4827f04b60d2c3d8862f07ee1fe432987ce8c5f096c1a587c9122a3ac2229cccd106d0d2e1b4825b09860d2c260827f0a9e114c6ab86350c6619fc43f81f90f321ca441a44539a720fec43187f88697212c1fd885c84b70d2c13f825b07ea18bc31886530faa114c3e546318ffe114c3fa462f86d2215c229883884b7096c1a5827f06d215341f38cdb1dae351c3178d93098a383c1d784ed1b063142317c25b0696336c2a8856191462292229c0b1084a29aa1a5c25b08fa153c229834b098a18bc31883f51aae18d433f856105b219540fc87ca8cab0c044a285a707e211d4499852b06da134c70345618a9e16242b084171cfa1f2a318c5511d66383a317c25b04fe153c1f383f5120a1fd21a5c62f08a6096c23e80df0c620d2c20082d90ca61f2c3b880b1084e29aa329c3011abd18c6317825b07ea364c021863112da39d2318c551148518be2ba825b04fe037c2a8879107ce0fd43fa80b114d6010c20b842714a616243ba815905a63932229c36904b609fc40088510abe1f5c42183f50c5e131422984f110a918be1b488390162037c2a887a5008629ac529841702b238d22b0c301128a169c6b983f10c61114e1b4854f123220e21a5c589082e161c2638e2d0a82072c4a289bb0f9509be2a0894484b711f406f825b08020f8c26184c1095e153c6ab86350cbe19fc13781f90f3109be1b48617139e0d2c329856084b709fc26184c104de12bc2a8862f04b61e8c3658e6f1d09096e2a881c5052218cc43f8c4900860714229825310a61ffc3ea83011ac6096a137c4af105a09bc3c888630f1909be2a881c5052218d431989d710fe129426f8585082e112c1378cfb0f0909be0e28551052218cc43f84a9067e0cd402184530b8207ec11880270c6a1aac32f83af04de273c5bd825b090e05842fd8654905b0da43d2882d10a9217642e87a49b2325146f78d7295b335cc4a2462f8982130c1b4885715b21e9213fc27f0a9e18bc3e48d570c6a19fc6c883f703f23ac26c8c1f910611f261fa83fb1b211ec6425885107ee3b22317c27f0a9e130c260862f07f6355c31a867f03f21f243cc462f8f3a3a443d8439f9062111c3be427f84fe13141cf862f0a9e355c31a8df70cfe07e441a439f8c5e09fc262839f07ea383c2a888ab1bef05d431a886b0d56192468e88eb064118be13f84c502ea0da406f855110aa1f5c76a862f107109fe76c854f0aa237dc13f4ed9873e0fd46fb8d929c5b0da43d288510abe210c1fa885c873f130c2608e2d02ea0e7a76bcec910a13b561fa88430abe21440f289f69d93157c4214ec789861f42760c43f06e93ae63ea896b0ee13ad61338bf29d6320cc74fc55f105d37de0e28df69cff098c3fe4d479a8e1f421f3c7f70abe1fea12dc0430aa2071414884530c6a09bc12d89d70cbe1aac07789cf1a3a0f9c09f86549ceb1dfc2af878296e318cc435865d0c9214f45b8831e9c5b0a343d08e951bed383e4268e0d8abe20fa6fbc04304be114a6c9c79f0abe1e6a6c8c8451aef157c41d4d578aa222aa6a8c25f0f39336e66d88409a8f157c3e64d3987f61f3a66dc55f109d123620b848c995721ac37b8a189907))))) (q (q (q (ReplayFast.packedGroup 6 0xfe41fe879b0f3211741e1834907d222fc3828b3909020fcc78240c1812a39541fc83fd1b5a379c060883308ba26f41a485150a2e22ec41b85631c46365c3be4e23900a1cc44098dcf1c4522ee0ef877d02de097c45d4dad9b5a391c22e8e911536213c3c385bf869205bc21385bf1df13a466e7848116722a6c384884f0cd60d2477c4e479b5a0fe44208735102e201c776402b85560ab4126802a9b5b077c1f984810ade0ba4723845d16721c243358ef91e1e05bc6d64e4787e61204174856f03be0fe439a8807107a1dfc0b7842711fa097c19186450c9a233c3558ddd0b32124428a85de9c4712041748b3904be1c2c38187090c9e225432f866b06463a0c532816311e610a454940c1853e0a7406080f317721a4a1f9c2d1053e0a7407981b3855a068c71140959caa02543d588010f221fe43fd83f907fa1fdc1f987f4812b395404a81b30f6d22be457887c836721141fc883b06920ff40d988309b6f140476041b383661e7204ace55012a1efc3dc878b1b2b0fe41fe87b50f6611741e1834907d224c63d980d38682335a04ace55012a034c42883f907fa210c41c83490f4a06ce12f81bd1b6e2b2c17182ab0552032c0ea893114e9034e0d980df07f20ff46f38799106620dc4098731100a0d244de851508ba158c12f81bd060e0bb46ca83e907de155c1e580d30522178c43586f7172136560de868d0d0a18dc30d8895114a07fc6ca8b90926324c40fb41b3879e0fe40d98f04969f2a6c42741b387f206cc1e78a9b1d3506ce39a8817100e210441e8563084a2a4c37886fd0dee1bec467864f0cf61aac6ee8efb1c3e2d9c2e985b50366070c3008e99078e28e204ace55012a1e9442883f907fa210c41c8e4709020d2412f88a7037a18b4319886b0d0617043248a7503ee2d3c5654e4790a20d247238789084e02dc04b86bf0d0a12e45b68a749c8f1e94428834905a60924171825f037a2b2c6dbc6450c921a0c30a8a7516da07da04ace55012a1e7c1fc83fd0f361e6422e83c306920fa4342892b14630d040e584a8812b395404a8a311b6e0fe41fe8de710261cc44028e909b6f0ff43be4a3187f228c41e7845d078606743c183491df23c1c3424a318efe109c05b80970c8e3c2a04bc86710ea28c204ace5507f2025c6f38db709022ce4385864f0c6e18ec1fe80949b6f379c22e82d31b6d379e1fe882e812f0fe472a80969b6f0c1c1718248860f097c76a4097812e2b64240409785a609241718097004a00a4013873d0e6a3bdc45f87051bce261204bcdef05a6042c124830700ee01e41718e471016207c41e845d1b6e3ae404b4e479bde0b4c0858249060e01dc03c82e304be0c7c41286450c8e145c4678867114a15544d2898508c23a92124c2c10552092472343f386923be413f8684806300c41f94f1380fa05ea788c44d1c753c3e1a487829e1b009401483ee9e171dfc784c16f17cd3c1e3b7827f0ef904b621f812c9b2f05bc6cb4f059dd21e8a015c0bd055600ac07d4e1d884e02dc545416d82da3872781c26b0b753c060ad816b0b690e2630083889dff09ac0208a4a9dfb122c1bd84190cdd3bee1768c969df311746864ea5900e205c2da81bd1d4a229277bc025005229d439a4ef583960e261c4829084b710ec12d4095812a1e62779c8cf1671025640988050e621f84141856f05d216ac43e889d056e0c7c0e18094953b0d044958875153a2792778c16309153bbe24083179c4e2ce2015cdcf00560c5a430c6f70cf6218271ac45d1c69237e22e83c315361e1c0b784270682237c2454eed8ac60f42015c0690055286e33d8a1a9dd713043fe4e3582de38d2748c45d1d212f5622e8bd49dd31e6c54d879897df2fbc76cc90b10f934ce1e187030e1221d43358d329daf1434583493981ee24e276ac31f0c8a3ae632388cf10ce26944524e9b88ba203c3a28827106e36dc32286470d06233c43389ab114a032c4b789a49b6f097c22e831f064e0b8c0bb82ab012e032c6db4e9182de097c0de832711ba1914323864d0166233c43386ab114a123c4d286cf076216ea71ac5631b2d2f561e1819c812f06f412f862d0c8a229414c831f012e0a1405c8bd49b2b00ec3674bc982de02dc5a6c25f16992b660de8ad896cf158c212857d0dfa18dc37888cf05220a6404b8285017216bc2d885d30b7611845314ad990fa242c5e44939830a24e2534c1750a9a109444c859311c504be0ba802d0f161eec7498ad10b2204ba493c8390aba20ba431c02d1d361efa40cc0d9126a2a221cac301138a0e5240ac50918a101161ac89a90089067605b8ca2812b02540ce42e180ae04c213fc92b15e9096e224849906e9049e0c8818100ed00b6093827f07fe049c016827f07f2096c0958d47060237bc15589450552169c06c80d7049e11ec03b8373032214ac6b2833084ff096c0168ceb0ea6194c095c9bb148500b640a83f904fe20541fe828d0a9e206426184c107fe218c01687d30f961e341a089bf0d7219fc1ea84250f9d00b61ff83010cc625142d384bf1c620a9c01680f301ee035c56c833100ee11ec045840f082604ac1704863902a130c40c83fd16cd206640a827f07fa153c2ba84c310c61e343e58341038a2bcc35c867f07b20f5405b84171d71205612d827f10c61d4a13fc25b04fe0fe41fa875f06820fdc3b184c30982) (ReplayFast.packedGroup 6 0xce619c8335100a27743ac4eed804a1cc4459870c8c7700ac31d87d69d23070445d415b82b63bd2385c5031dcd18ee7768e9082f715bc5c98b050e1609c412e864f0c6e18ec1908293026a05ea78cc267160905ee05b817a9ddb0ff47764f1794361dfa78ac7d10fa638ac3e64f0f83923c2e0db85ae9deb3bd42da4eed9dda00ac3e54f0787f21fda776ceed00561f5454d83f90f991c4e27883af0e253bc62308ef09d6f029475b4f0582ee0c9404384908d2724a43494f0384ce33be67789fe91cb23944684ef9873a0e6c2ce412d85a604b2776c93700561f0c3e58ef90f4e3bb46e38e3907f230ac22e87cc9df300ac77c87c29e03072c4924ef98f960fe43e681cb068224943e984c10fa20d242548dff1df124962788267124a2b52776c2d11b893b9e28083749b1b11746c6410f8582043c1624ed9834e19d2317c2d30b12161c21f862e9857109c0b788fd0aa630aa547c341151e0d5a76acd4b19761662760c59d0b3615b46a545338a660c9256fc0a515bd043e0a7810e9ccb0b8c71c82d10582399414e4eb98b12338c2c3843f0a022faa60ecd790b12161c21f850116690dbe2b184250afa1bf43278c1d0c6e16d41b78b668c3f187c33382130a0d397672e85889d6f0f1c52b48a38876228a49bc3fd126d33f61368cef1a3924de748802b0f8600ac49b878c985715bc6518481013a3b8249bc93700560fe461587710faa38d43e64c2b87f21dc46158e390f961f3422e83c311a2067435287a710ea0b4467e829e985705bc3e287cb0f9a109c22e83c3091623f435186af0d4a15ac2b68683119e193c43a8ef90b3a0c941ea834904da0cf4615493787fa00ac49b87ce9d4b097c756493780561e3401587c307f21f2c3e6893715361f5249bc7cb07f21f341e189371c720b4c74d89830f4d3a6e1a08e98926f077c49b87ca9d33161c2c484df082e32e46bd4e9180561f3a096c10d02593a362c48ce30b0e10fc2808ba6926f1e9c13f86471595020e04189369d1307042544e47899e2b9a71cc2e90f8134d669a85d2915f15a44574e219136362a6d4c3491afb034c53a4d1f88fe0d5a67ec09d13cd33766c588469637143c58d47098e121ee2457c283115d22162aa8884978f0aac15480cb03aa288a2d9c6831dce16ca511ca230692347a5cec3210c8a191c4678867134a0a4250dca1b0f0527f613689fc969f04f41f543898c9e18dc1c44ac1837a256c565438992860e241438d7c9287307478083211e060c9a42dc42d1d010dee1bd885b11e524e6168829c926f021c24748f582de2d32241c459178d0c2604b8646830b3b642d5402b9caa00ac0c2884b10a2120c421834907fa20e418480cb14ea1a2430284c510aa0d0471f48df973a0d62049c3cb01260fb2360cd8b10a9120e06c8309926a1a2a0c2c18500563954422830912850c5e1e1834109063482184c3f910760d241fe8831019629d43448607098a34844234185805639540c2893906121b0415083171c411b066f780f3126d0c5e1fe82a1062e074446f83f3098a120459c86c10e0a1e1421388f4862f077c6e78e9109020c5c41b493987f224e407989350d2124e61fc8938830b00ac72a818501e624d454485bf1c56276626287428b7f0fe4348418587f200ac72a81850fee0c262628e88830b0ff41fc802b1caa06144ec83fd07f216fc18484c514a211741e1819d143738ac3c2430987f21dfc0b784c5143506160c280cb07fa0fe40158e55061220cc41e83c3169e11741f58683117e1a8c3828b3909020b4c0748589082e3632184c18507fa00ac1848ac11c56317626288349583117406589ab0d12181c56082a903aa288a560c0cb08ba26ac45f870516721204342892b05c626d42628e8d0682128c16988bc86130fe42628308830b00ac49a8185120d16fe3da87b30ede11742df4a519c5620d250dc3f91bce1dfc41f8427143627ba384ce390f750616015893507fa0fe40c2870893b31ee4419883d17aa1e0a384c9110d221a4c5ea868e830b00ac49a8e55151200ac0c28481126a0ff41fc86910d262ce41a487090cd63be24bece2b0e850c2675b883e830b06144be82ab061237bc03b46098b5e18240ed45b3919e16ca4a1c9350d8507460e886929273374415045b38d06223c1f485530b36294425c4467836e07242d84185808e061407d44318b32377428a8ae6812b03644a1402b9caa0254015884b10a20fe41fe884310720f0c1a4843110ae10946d6809d01e628e415689d90ced10c61fe88391002077c3c4816f084e20041fe883907f2210c1e187a51b5a027407983d705561a041718cfc8057395401587910ff21fec1fc83fd0fee33743fa416b87860d2406983e88183158c560402b812a03041fc83fd107620c40b588490ac600ac150809d017a31743c0402b818205ac42480951caa21141fc883b06920ff4418843108661e0449c802b019629d46d48684886306bc210c3c3117505ae060879d012a097c1f9848103be1e0472a884507f220ec1fe88311d321084218816b1c8e0a820b5c845069206bc0b587090cd629d40658b1c82d70ba42b787391012206c6ee859b0b32119c28a88f302d60d042d94e99812a03041fc883b07fa20c41e18e55108a36b4723c09d01e60ab4711c1d51c8536b615081af11770d0465c84a88183025472a80c10f3e)) (q (ReplayFast.packedGroup 6 0x1fbc57280db0ade1f642f0c2d31631141e3ec8387893a241a170cb790e4a1fbc3f883d70aa6166c2cc84610a261434566849102e608ba096caf709861fea06dc59905c2166a004c63b001204b40e5875f106220dc1c387cb05d2120417582ed05c6204c40287310a0e1e6471782ab0196036c43586490dee2fcc54984290836175660a8ed281b71f2c171875f106205d440988050e6235b414885bb0aae01e455680db105e11741f5868d0d06171c3518d6f01dd141e6b58836870f158c40988050e62228437f86450c8e11644678867112a16644d68a9309960e1c3338d6d0cce06ec0e786c90d9e027c674412d801204b405885071036202439c88490baa0b8c17682eb0f9e187c15580cb036e072452a842f104a17ac07581710bc234ea412c895182a13da30fc7cf05c602c44e5863513ae17840b888dd00fe2f9407345e190d61bdc549841f135a0e1c17582ed182a303a2eac0b10baa2b5c14289cb0ac61ce4404881b173a072452a841f085e199c60a86f10dfa233c32785c714c61664190831f176208d40b88d3a8bab158c316886b119e192437b859906420c7c4d68a93046a05c40af83870996107c6074507801204b431d8a3b0bc20b8c3ea85071b561e8a283c0b102ea2d3201bc03701e104b631d87630ed2141c17182ed05d61d4c70c842515261bf4327870d0eb21d6c3a78a5d0259141e2128a930df61aac37b867b0dfa193c37888cf0ac61c343ac875b14c61664230831f15be3c1411a8b671e1e174a27bc8671d020a4c20f8bda886b2b9469d436f8c0e17ba096cb6703860dba004c63b025a1d7c4188175001220d421a84810b56191c43384dd839621f221ac831042e1df40548175169a0c1e2628798842f0b4c75c4009825a20c431d875f0012085c24088310ebe05d42d58645119e2e4c183421782ea0b4c10b877d05c63ad405487cb0c920a3e2f98eca801304b431d80090efa1d7c6de8bb4842f1df40548bcd0c8e219c14c81c50f321df45e6864710ce191446784c3051e0a4a004c12d106218ec3af81750aea36f475a864d0d56002417182e905da0bac3e5848102160b0c160810d042e1e6424e8e2f043639842c6841713fd085e10388311d6a191c312811302ea204c39881bd169a3b0c2838225015a137c68a858d00f21134484821717d500260968dbd0012120458283079066130c56c8798801304b43e582b30c7604b43af883102160c1c3cc8e2f121201e475a8645119e36f40ba87010012275467481e5051f155457b883280133ad432388670c8a233c0ba8813100a1cc404f8009051e26942308afa8013233c6de8813100a1cc414881b7098616c400488330a1e2bdc4da856d0baa13dc1d68d10860f20c475a864710ce18946de8813100a1cc40de88250a1a144c56d83071ada0a1422c861e825b18ec09684dd0ec62f5421a4d0784be06f44ad831c996b0f141e3810697ab099c42c848105a61e045dac1cb1d0d216655d82e910d6192442c44dd8c7604b426e8434973f16246718d7891af13143ce4435908e1d8c2628d9a880f0e04203843489bb04b446b82e909020b8c3e782c109ba31ec15444dd89ba0b025cecad71cee272a46bc63b025a1d8c46b8b250642191432388cf10ce2b5c4e5855515ee211426181c50f39235e08985750162099c42c86450c8e233c433887515ae155c4d28bb511ad04b631d812d016205d45cf8481173a0bb465a82d31a0e36c432385eb0d4a0c9c77689f101e22ef403f85bb0bc62f543c28b4d1b0313143b64d0785c6341c3238eb49a0f02c404b84270ee23ad432485f31a0d32d65ce82ed025a05d4058863b196a025c32385eb0d4a0c9c7768d809b63219c6644bd597aa109c78e4d7995221142683cbe513e12e76096863b0bc305d4058832119d2191432386490aaa155c1428287119e219c43a85f3130a166c4ee89cb06723bb44f88461003a1782560c423075a1242206cd4b1daa103476044e58a1e341c2ce840d84ba11fc68842e188c2352a096c63b025a0ba424082e105a61d346cc816f084e2d343a784c50ece0c264ff80970d490b86174848105c60b0c07e82e10e9a36640b7842702322d342fc874f0c8e0c9c2628db085c30b8c3a982e909020b042ba83790ece0b843a78e2f093a137410d42e18ea60b8c161810d0216044c07e82c1040e1c343ac875b051a0c2405c80c90d3e2d340058219042a0564036837505c201da184c1bd04ce0c2425986450c8e10343128867044e141c14884e517b50c260de826705d60bb42dd86cf114a18cc31482250a0e3452096c63b06121d3409682d3158104b631d812d15831d5456c874f158213143b34ac184ce2c142618764861336640b7842715821d3c2628f030ecd04b631d812d0e9a36642138309179904b61bc876710b2191c43382670e1a1d643ad812d012e0a4c14c8285050e235c0e485b91dad0de66bc81778b1236dc2c3412d839602e404e870d0eb21d6c1bc815902c605dc0968afb0ece161c6bc8ee695f7099c42c864710ce0a443678afb11ad0de6386875906422e74323864d08b2219c43a86ab0522155c36785890eb21d6c20b844d087e12441ea837506f2132433345ff997623cc6a585fe9467219c5194f1f8c8a233c4d245338bd217cc46786490d4e14ca6c0c9f10916360422e85e31e3b035478dc2871d6d) (ReplayFast.packedGroup 6 0x6cc171820d13a638643a9420d836610942b18175018212441068087045d0836694845d084a05d42488bbd05da0bac2b1857d0dfa1bdc2e3862b0cf62f146028e7b0b76174c2f180d513e203bc0558d0f0752177c4da84eb041a08aa060c6a5112a0302117c57d112e2fca0d9c4250ac6163c18c83cf0012013c3d8863b03661c344e9875b0afa1bc437e86f70df6233c327867b0d561664782831f1df608d426187650a2a37646a0822e806f02bc01b49d38012013c3d8863b0ed21d3c21289d305c60ba43a9848105522a4c37e864f13b23c243a649d9859e0a7c14e81a31c91274e027863b1d4a1da23d8c9d30f4e0b8c31d87511bc61ef4212856311c21e2c3de842515261bf437b85c70cf639ec3d8864f18191ec6694845d05d60bb43d787ad0e321c6c2dd85d30bc603544f887b11a1d274e31d87bd1153158c44c8750900736ac3ea45ff868223fc2bc41b38ac62262027c04f0bfe06cc40189d31152059c4eac4c3098a21144238267160a0c74240864705a224ac14e84f11545274e17182e90f9e221e24082d1110d22a63ce80ab02ce097c562831c910f2afc1604803836617fc3c082db053a069c36144e59bae1e721ebcbbb146d06ce2ff804f03660b4424082e185c20f5a1f2c0c705410b8621380ab05d20b821ebc2db02ea1dc4168848105d20c8432486150be60b6c1eb84c509861e1478c878287af0b6c3b6825f0743010c62642b98b8e3b2a0d9c04f0bfe06cc17182e909020a2e1608abf1cd906ce3938175036612042b783210c8a191c324864d0c72233c43a85f30d563be41c98b0f0906139414f829d013a03ac0658803055a0adc15c81a30aae0a2c10783a107ae0f9406a44e5959a05d4190864d0d56120c32485f30ade1914467859907263be4323887517522b044548aad13a6371c3c641b39dc2139456681b3125227620d9c09d02ea2b6c12f83250c9217cc07580cb03651396770809d02ea099c19286490be603ac06584e5140a0ed44e984170b1a137c688850f110e24a45448a6d0d2d221e0d9878c89cb05d404e86490be603ac065864d0d562b045e28645119e3be44ea84170b1a137c56f89290742371c272888705592b7e06581b315a21e320d9c1b30539275632686ab02ea275256dc7a11d1a1db2566c7d31cba1dc255fc29d1bde217a4e9c17515ca09ac4e94aad8a1a3002502c271076a2812519c875146d275624886470c9221d42f980f106aa0f724dac00f1a290b860ba82e1179923f619a84aa904b097c37546c98d921dbc393c427015605d419082e18c8e192432688750be61aac17046c98f160b4c24084c50f76099c582862f89861ee22ffc0090bfe1e2c3db84c5124a1eea2ffc04f00121edc2ff81750c5e1dbc62385f30c922f9a317c2d30902097c1748acb0c92185459d45ff809e00243db85ff0c3f2b243b745ff809e07ac00487b70f5e1eb438c8c1d1d261eec30f84170846106431782e305d20bb417587a70902163426f8e610582081c63d82b101962ba457c85ff0dad18be56887ba8c3f18ec00487b7009e05d40f58c1d0f763a4c7478b7713fd041e3b1837915fe1d9a027c63b00121d440838767009e141e262874e809f1d8c2f0874d084e05bc21a870d0eb2141c04e861f05a22b2c24084c118561914323856f0eca233c2fc85991bba047428a8053009e2b9a30fc42719a9178616d83788a0f10d43b1870d0eb20a7c16d82d115961d3424086450c9a05bc2b788cf0d5623f42488e1f075213042188764870f0b6c1c3829e886b0b8c174875309020aa4168829d03461a7a1c3c2db1252392214ac4f11cf1041e31d89250ec5002600487f5020e18ec3fc875714761ffa096c23b096d041e0968107001207143c887c305c61c9a096c009025a1ff44128009020e15d431d87f90fea1d5c05887250fe210d43ba83870fb20a0c17782f1052a18d44eb867f15ca16d42f18507082e1d5c726815913bd141e0588eb71516035402180ec886b02c42138a330bd627821c3c12d001218ba096c10705c6002409687910e4e1f0a096c63b00121d5c3fa87f9139618cc43f863513ae04b421387750832105c08380b10e4a1fbc3f88ae50bc21f6417782f1172a174a096c0090ff2041c31d87f50eae02c451986a50e06272c31686350c7219fc09687910c3e15d408985071cf60f741eb87250fde1fc45d482f1075e0d0c24881730ba608bc2fa85af04222ad2096c63b199a1d5a083c009020e04b43fe81c510490b861ee849106aa03c2096c63b00121fe408387570fea07143c8812d0fb22aec31688cf0d9104b63c8838701621c943f787f1012e17ac352870305c21a0431b8ad70aaa0a144d2859908c204b42898791038610d21c3c4270eea15d41c3461f8eea05a44ff4107801218ec3ab87f90fea272c31686350c72233c30f87fd020e20962628790820f275c05887250fde2b940838417084e108c3ba897f0fb215bc14189a70b36166411c8e46820f02c44eb8ae50cfe2de439287f107ae39ec2ab85530b36166423088250eea26d43ec82b7134e041c11c85f50ba526d61698abe904b275c4f0461f8c3e1e443fc863b0eae02c44e586350d5618b4467867f05c2109c3ba85750a0e1b262b7812c8c3f1fe431d87570162272c31a86ab0c5a233c33f82e1084e1dd4211841716f218cc43f89d70e4a))) (q (q (ReplayFast.packedGroup 6 0x8be01c87a303ce1ef411789fd0fa92816668864693fb214c4ecc26d16791f7e67c85f30c2a2cda117c7bd10a609b417182e909021f5415582a9019607541178aed13e9079e01c85190ed100e601c81e70fbd21e632788788ad71eec40688230e821e8474a89cb10d6192437b8c0d190512c61a0856a83cf079c2b1872683cf158c13684b103cd264e5f6864710ce2fa20f3c1e7132527567298ca483cf079c01c84af0f1f13b413685630af61bf43278c0d0dee1ad430d82eb17b2010c0fe80271701079e0f386738a321d3a0f3c1e713250ae661d831e83cf00e417182b90e3a0aa40f38672857309b44ea875305721e9c27681c51ab61e3c54042b98f8a0ba424082ed0ac6373c3b888b109da317c51384ad06821bdc1d983ab035e19ec6a582b90541275672a803893a7010c0fe403d82e2303401e86490be6185454280e6934f0c9c323870109ed265e00e86ce90f318dc6068ad717ae272a258cbaf11b22f0201cc0390faa00e43c680390fa612c43e8403980721e8c43c879e927b295421780b10b3e0d0c27b48ff927a03aa454c171007e293a43cc7a10a1e158c365857b0de2223c4678af705c621e201cc03911521cf440f880b109e21342b1880311fe306c3dc44f7912a353427b48ff8f0609b447f82cf09020ba44c9cc3b159523fe14e8a8903460aa41718eac915322a442988c98ac6315a454c26d0211200e46187b1912e22c20bdc28305d205ea321c64303b51e3e44183d3053100e602783ff0e9e1da43b389fd0ec9007e02881cd0072007c5a047278d96288237ac4430b091ba62768e108d93254c27d8d3c8bbf177c2788ce08bbf099c67345d58382089a2b5c95309f6070447f451987fe013a256c34109da31542564483878604a2218c1e507ee2cba206c41f0af90ed61fb83b50eca12f459743b5809e0fdc3b0874f095e0a5406582ab05c30ab412681d503d2390c0d18d40857302744cb429587ee36a43b0410983820a52060c78f059e1db2027c0c10212163c18c83cf00121edc17088490c761d8c16d8b25009e1e7415c89d4872709542ea42e19d56163c18c83cf001203043db81090c761d8c027879d05720c7c13384c5108d0ae617182e90fca1f3c16882cf10921e045928563086602ac2be82b90df907ce592832082130304027879d0b1e0c641e780091bae1eda027c0c10632163c31d8763079e00243db8109009e097c0f9884905b61e04592821f863a19242f98c4683e7042475241b382e2174a027c3190b1e03041e780090f6e2b3c2c78319079e0304084804f1d4a2122084c1c10b1e0c641e7800901821edc17487e50f9e0b8c31d8763009e21242b180db059e1e04592825f086630d206dc29d0552068c36140c18632163c31d83cf001204243a881750f5e1eb438c80c10f7a06cc10681f30f161b2426287bb11421914324864d119e17cc3558483158227fc20b899301b603c401f840d08c2347206dc3190b1e18ec1e7800902121d4405780a102ea06cc10681f30f1613143dd88a10c9a1aac4ff864b0cba099c3d787ad0e32036c1da853b0a1a087a06dc3190b1e18ec1e7800902121d4405780a102ea06cc10681f30f1613143dd88a10c8a193435589ff1582120c46787af0f5a1c6406d856b043f2c1c0dc85b8841b07043d382e31bc61e2a084c1b3035e0a740d981af01820424106848103e60c642c7863b043e0b843d187d50542027435688a1126a192406585f313e1087e3b4874f070e1d345e6816f084e193435584c50de9083608480c1036606bc18c858f0c7624e414e8769059e1c9c3c34109818206cc2c783190c7604220f9c1c10365042617482e3090206bc150829d013a0b4416787690faa2c943c382ab084e032c4f885eb0be617e4324811d043e0c9a060c1090632163c31d83cf0012030445441098b1e0c641e7800901821e9c17182a9036618ec3a881090f1607943dc81d502ea10942b18a9311c61bc42ca88c882130bb417587af02ea109454d8a930dfa1bdc32785c70cf630345f98e7b03e6009407740c18ac606cc0d78109113205d4212856305d60bb406082a1177a34a4248809d08ba252c55786470bd60f1c5f989f1010e0092084c425036606bc2c783190c761c343ac8a930de21bdc37d88cf0cf61aac70f82a1013a2de4084848105d2298c2128a930de2233c2b182e90b32116437d86ab1c3e1bdc33d863914720f742ab833d134e036c2188239099e1462084c42515261bec3558ef10dee19ec37e85fd0c9e1d6c38681af05660a8414e809d059e28e43a683c702de1ba4084811d0bee087c2eb82eb064506ce2c78319079e013c0d9820d0f4618ec3b481750bbe12042b782e911421914324864d119e17cc3558b390726120c3d884230b32166c0ba8827101e1d14261884f0a2a10c42db803f0bca34fa3d8c2e90ade228432288cf02ea1934355859b101e1d142488e1f075210c42f1c4c3109d177e2c78319079e013c0d9820d0f4618ec00487b10ed2178c3c385df0e4d178e1678dfc8bbf06cc2c78319079e013c10687a305c6200a106c58f063218ec1e7804f00121ec40d98769041a05d4565825f0c921f542f986150741083617182e90fd61f54154822f0f0e109c106422f859e2e3414e420d85c61f5415580cb02ea010c0778a9d0bd500960128e588367163c18c83cf0c76) (ReplayFast.packedGroup 6 0x34b4323412f89f2128a083c84101b21da2027c04f0276041c42c8480809f013c01c855b0f72130c0278039020e14b4106812f0f6d0836027878b05721464083413b809e00e4016855b0f72130c0838039005a013c15c84350ede0b4c4bb87b702ea04ec2968e930f1616f4192413b886a0ae40278039005a1dbc16989770f6e08344924099827602640124435886a013c317802d007118be01c855b0c5d10d6083804f007200b4643878a809f10d4027858f007227646b94435809e0ae4083858f0072153c2ad855d051610d43c782db053a06bc40184c3124a1e72401c79f12522a223c7cb250f1e130c3ce876d075e247458b478f964a21143c18593884e3c0a21ac3f71aae1e6a145c2e305d2221a027c435020e1e3c3e78ad1057210d43c7804f0f9e164c3b882db05c60a2c71c4593820e153c13680ab162e328c34085931d391e3e08381eb051a0ae428cc52d0a311dee0e089d48bbb0564726459181560d04623877b0bd606d40e3887512562fc41ec44358572041c2ee859112710ae601c802d0ab610d43dc82b909861e2a15cc435007200b43de82b90072041c01684350f5e1ef42ad878e886b00e42c784351ae6200c4ecc4c30f19200e01c84350faa1ba62a68c56886b14b401c854d086a1ba426187270f451ba601c854d0b1e30dc7644435886a177624082e913b2041a21ac107086a0b3c14e8591835e1dea21ac1070072153421a859105721e1a2c8c80318e910d6083826d05c60aac15480cb03aa10d4167829f013a27d221ac10700720b8c15580cb0552075421a859104da317c3c3443584da02ac4fa4107820e00e42c7843507f2358a256ce6f094510d608380390b1e1ba2083c0390b1e290c5318039005a1d442c78a6b095a0fdc3b18435020d12b6256876909020ba415c44ad807200b43a887690a9a12b42ee4a6389861d3a083c26d13761d3416d81069377109c0b78cee8dd339544dd45dd8dd21d32256c2cf053a06bc2564435886a1d42053c3c50bb9007e053801e8213098c08448af805a22ba530c4ed1b3d26d601189b492a3157c4a8437b977a0dea00fc345003d28e65de8efc8da7106c36949b580f626d2518c55f1a91288e2af8a22842f260410b4a2b8abe390a241c55f0905288616a8e6693fb06445e549ad85ae24a2052c0a5121f0a1c149467382ce02ac075459982e209c419242b984ce0ae21ebc55307ad073e0118f1282f7143c62f826d033500f63408637199100e601c84c5007a19cc0bd804f00723b1c1a0828d07fe10c41fb8765103e1cf4405884d107a02c42cf89e70c8e1a0431b8abb090221e40e7815b0f0505ee01e817b16361f4a0bdc03d0682013c339817b0b3e1afc05880df07ee21dc41f8b31152905ee0bd804e862f21e43bf417b88fa0ffc1fb87670e1a1d6c3b0817b062e120405b89fc807b19cc01c803d098a166245bc167015622dc4f34599809e00e42cc80df121e1ee421887a6921f0d0401c84c3109a1f442618319135a36ec278831f145619222ccc4c307fe1d9201ec673121e166402783f700790e2626a849e807b288401c803d07121f4c6e380ab062d288601e89f907130d241e183410f760e24690831701c632c24fcc3c3068221dc321809d0d62309415049ad85c60ba41548481040224e201ec03d107d243e0278039098a0ffc01e876690ef0f0c4f386430ced19ce2cc86728c870d243418a611ab916662628038839f0b8c17582ed055207940e741b382be06ca0e7c73d10161ee44e58ad7039e06ec3678d3b0b76344a0adc64f0c6e0c7c190827104ba056a0cdc50f09da158c4d686b71d2e3144378827104ba0e5c44788cf152a1664013819b0c851b2630581da8ce719cc36488528ce700e401e85e30ac630da01ec50f0bbd00e601e867300721e2c664863310fe28c2087c1cb04ce3a1a01cc03d009e00e408789750eda19cc1fb879b0682059c0558ba30d02171c07580cb0f1a13041568e230f3d043e0278039007a19cc087848105d20d0443b89750ed921de05589f910ee2e8a466caf7119a3482087c87905a2043a339c03d0ce5237e2788b291595043e2c4858719c610dc28284d7021d00f6588803c8fbf311c4e88b728a3314645a187df0fa510461718e391b920b042c4858719c6104426b8b228fbf321c4ba87708a331eec749804301be15d41e78c870ede111c4bf80bb02b2070450542818502311a1dac26d0fbd0e263dd87b51a420d2446f403d809e0ffc01e804f00720f3c5548341121e0a6443e8d9913fa120201ec519009e0e2401e875285c30b442c3858919c6140414ac43706e900f63a884c1007a1d941fb82950ec2032c1704389809e00e41da83ff0ece1c343ac875b15522fbc2408ad50d760e244fec8790e990ed61da804f07fe1d4a43cc44712fd0ed602783ff076a1d4201cc0390d9214643b487a3079e114a01cc04f00721b2428c87690f461ef43ea8341008611f4260884f0e0e0d241ac825f15fa1982117c61b04be19a432785c70c3630345fa85d318da345a0f3c167015623fc458403d87fe0aac3b280cb052900e601c87a310a6079c117803d132516ee0af8bf88adb2fb448589ca807b08bc0f380390f46214c3ea8827101e1d140e282ed05d60b8c058826d139621e401e862d0c661aec2dd85d30b822e54334856d078a35823bdc3410ef5)) (q (ReplayFast.packedGroup 6 0xfec3cc4217842e0d541da879b08231e740ba8af0876b06240218b2505d90d561fd821781be085c20042eb8c7600e441a42178b1e085c40180390f32010c4ba879909561df210bc63b00721e6441a8043076a1f2a0ddc0a9142905ee0bd82eb07f606ec1e78217164a2764192879b06f61db422e80a9179a3c7c674432580860bb619086490c2a20920ddc17b05d60fec4c081bb1d2a1eec33a87848377163c43182ed06aa1e543c9878b0f361e7422e8175075e14cc68e8c411b461a8c35786a50d06233c327892b130a167419285990aa614c425283eb037631b21aac58f10c609b402183550896163426f8411093a057c0b8817510761ce440481c5149618443098615119e24ac36c8d7b16f614dc19f851308c63b0224ec04304da071450144118f6a1edc22e817519f90d561368b25064a1934355869f0f6a377c3db42ed85a62c944ec869f03961e6c3b683550f390bae168817b195e037c095878d0f9e0ba602181750b8905ee2c782e910c605ea174c0df0b1e0ba46b180390f950ba6168812b853a37bc47c8b2e821f020c01582e909020bac095810f07ea0a2e2c78319051600b41fb8008851718bc3d9410f85c60bac145857501be043c08982d312c62b3424e8696821f0b8c175812b05160bb42c7886307f6043c262841086ab11740548a15053218d431986ab10fe123c1aa84a888231f4c41f86e9108d043e296810f08211ba62618721109910463bf87810986286a176c7a7098a283438483fb0f6d0a2e2c7812b10c600e406f83190f661f2c0048431098a20cc58d8834825715d4145812a85d70bac20883f505d91a7e1368043164a359a176c58f06320bb40168009007221e43cc877d008612ae0b385c486f70fec3ce42eb88220bac3c687a70396010c2e28d2b02ea1dc443c87ce85db25dc0ba89d885d7037c17184110b1e218c01c895b02f6258c17582ed13aa05d422e869f13b2072c37487930eda02a47438d2b0532099431a86330d5621fc247837b06aa13a425546e980861ba24ecc78b008617124eac0df05c610442c7886302f6258c4ea879d00862c942e2496388960b4c4b1858d058236947308c7b05612756208858f10c60fec0bd49778f161edc02185c510f2059c3b7417b8072163c18c87990f661cc44098805008605ec00488790ef9256e417879b0f6a070412f8e8713021dfa208c28b05a210424a9c4ff09d619b24a1c5c70c362e2a338c41f078a2aba2e2c1c10dd10ede2e28671076d1c861a4845d05c60aa415581d501961c841f745b39bde16ca3aec4cb09691bfe0b380a916a118066b68601013e2af20bdc167015234ac2f880f103861bfa041c02b02f61d7404187a30faa037c1fa8746926f032c0ea8a22924f07546d7408381061d74015817b00860fec4248175123b07143744859975a18b2410c64711411f6e4ed86c28ebb020c397c1cb110d1bfe2f986cf0c92250a34fcbc5163e3c3233ac1670152256c190408382f60fd404187d5010619d43d1802b01be1d1a33ac0830faa020c33a88490d3e2102374c25f14151a7e015817500861a7c1718bab01960704374469f805605d402182ab0552032c0e081d50e5e03ba33ac3fb02f5178e34181288b6723c400641f3891e329c1ad408382f60fd4041817b07f61e9c015875d03e6163c6b187cd0d3e1f3a0f9ce390ee2066e1678a0e810705ec1fa88c902f600ac2c78083033607cc2d985e30f6a218c3db878b08ba07944f186fe8bc7130c3ce879b0eda283c4a980c11de61bc22d9c7b9107a1e0c4228a0f059e3bba0f9c1f309861e7471a879a83e720f471a88448337037c0cd84310c6219d20cdc0df1c661e7a041c5630056156c1fd85e3033607cc38c87ad0f6a1edc1a4845d137a05d436988e30b661bfc28a84290c8a1a8c6aa808317e507ce2ad87db03e611745e382e30dfd07ce0f9877e8fb71e040f9c88701861f6a0cdc19b104207cc71a8595898a1e6a0f9c113005620ec1a4855b12a61bc437e888f0b66193c25a859503e520864238e35107d1e3e262878a8ebb1f3471a87ce8e5f20842f746e985560ab417181d50642222c0fd469f88ba1bfa2f1c39d102e26f440d44b183aa353a0bdc4b10d3e00ac0bd855b0bc6130c41945e38ab6178c2ad8a69098621120bdc4b1098a05ea258c69f00561ba43c7854d005612c441b87990e5e20c2258c55b0962130442744b18a9e12c43ce8341084a30ca397c4fb18611ba6397804f00721e8437488528e5f20dc3cc88350eba20c41d784ed04da1cbc652469f8d3e131442c488789f6362242cc69f02f60fdc31d417b807220dc41a84c302f620ca34fc02b0d3e163c3c7880389820fdc529478f807220dc01c88c90f311a7e34f875d009e07043d0475d83821e6234fc69f106a1e8425888528d3f013c41b879909da1d74252463b8b1e249c0278d828b7b140c72d451987f20ffc431863a886b1624224843b1aea0dd215cc4f10382191c324864b1256185432e84a703fe0d5429f412b9cca1f52015c2b907fa04ac01587ca85731d4c015c2b9086a04ac18c83fd0b1e1e6426183ff1066156c015419b8ab6066a21ac2b903d604ac2c7831907fe24dc1fe83f9124d0ae6095875f07ea2cbc0d5869e805300a401384b8825700e42ae804f0b1e0ae4260812a85731d9c1fc883e841b28d411084a88277) (q (ReplayFast.packedGroup 6 0x1cb41cd85b7013a217c15140e7801220ac1cd8399130e205c1e1805f0ef202ac2198dcd0a9a332a06dc2c300b3169c010c41302a10066403873511e5002e005831b02ea05c40af816705c6002406f802100320f8c02c82cf0f121dc4048c2ab055236942d28037058d016600c84fb05c6037c1f182c31b4a036c1598091138208dc11d83c301ce103460a8e850b0210bc33780590d32188c31384690d06185475083ea81cf1bf431585d4814f10bc1c283d480330b8c20882c1003a006405082a9006e1692048c7110e92017e167805b8b4a0b040d68a668043002c18d817502e2057c0b382b305c6002406f805f09ea016c1f180211382029c2068c15095602443bb87c501b60b3c0854091846e0242053c23f09ea236a010c0210e3a29f438a405b81be0b8c02f84f5056614c420884f313820b0c11b80fd00b6103460a84ab012316b42e580170c4a1b5c01940178452089c00b805480b708dc11f84f50de21bf437c86fb0c56197411482270a76005c1bf80550b96194423580a70b5a1594268403789b631ea019c23f0a6d002e00584330156177400582b3001208cc0f3813d0b89002e171800901be002c19386450c8e1a0c3128895081a3054073803309ea3abc742803707c6016416787890ee20aac06585a708aa26aa02cc2b305c60b0c1608da5040e036c11482270cda005c02c403780120c9c323862505c6104416082070452089c00b82b3003a00dc33680598b9e190402c8054806f0fdc403403381220f8c019800b01ce0c9c3238895182a103432486150be61894004805b059e00da073c42f09fe31a202dc3a10ee100de15982e301be0b0c1608da5040e036c33680370c82016602d805905e5036e15587c4806f00dc336409180160c9c3238895081a19343558009012200cc00583270c921854171800908220b0400e801901420a7c14e809d035e2c82050c9870f9900de2e7803700aa13ec114403381420f8c171800901be00ca050c00b064e191c44a840d0c9a1aac171800901be017c048c4251a32133c0a08d6880bf18fc1608019003a261c019400b85c6002406f826704be002c1f180338c7e0b0c1608da50032179c0d4882d12521e3200ccabf0fad002e12f823304ca099c12982b3001200640058033081a30546c38581072613fc110805f027a050469485b70d461abc35280a1015e223c2e3887514ee03bc60289530cde183c366851b06a212d410e81dd0b1900ce37e86fb0b8e1aac5e289151a31002e31f82b305c60f3c06f85310c76007416182c1138214cc099813d013a048c2f3800b042a08640638077021a048408f83750776024401980e70bd621d444a857d0b02154c26f833b07b5006631f823305660b8c212841f085e14c431d84f3138204f42998675013a0b0410380eb0bd6189443a84fb0031007606d87ce8033305404e857b0aa60f6434b8019003a08aa34bc66d0b9e0154567822a8ceb18ec299809d11fd14ce31f82c11dc618fc2f382c08727103429983928c7f0acc06082cf098a1e1231dc7a50c5f131442a45e794ce16921c9c25f04ca099c60a8c110bce0e4c26287148bcf13143c944f3901213cc408441185660b3c2088789130e1e022eec3270c8e21d444a8a371161079e0f385531979171621980ab05e618fc26785eb178a03c403f85d68b6f252c3528d18814f159c20f80a68b5719c45cb459997a62744606458d881a26642e888708a9f10bc299c4f90b0114c63a48739130e1cd2279c987100d133e44a840d10ea15f42c08a77180a15941c185b6895710bc279440d8ace1032250c9971395084e11682290362133c109449d99921ea2231c283156502e623080b903920a62230c5e70b61116620f8c1288231f8c167877e876b068c597437b93021202145c321063e057c0b88255072616d437e86371739085e76c829c830b069c544410b821603720bdcb2f00e2093465f415b84ce1e82087c90b17cd013e2b780ff08c2269415b402b87861fcc55d400980120fd40bd802b009e131426181850107037c2d9404f87f600260bd804f0516013c0bd810f01060c642c78863007200243d9802b105e056c3be8879090231742b780df119a20cc21887ca82b7317440288130e62037c0ad86c70f9634842188832809f05ec087802b042e131402742eb85b61a4a027c319009e20c441a8dbd1c01013e02780390ab6130c426421782f6043c041858f07ee130c5298039105e20cc10b84810ade233426282ea842f074449c417b842e05ec1bd83f50f310dee02780390f42156c260879e84fb20c466687b6842f05ec1fa837b042e043c01583b504fa00e21dac043076a20c213ec0430ab609f41dac17505d909f62608844842f00ac0bd810f01060dec2088481042e0fd413e88350fbe1e1416d83b48823104410bc3f504fa085a208c2d107ea0ed613e8847106a05d401c83410a9e0a7c439809d0b8e277a13ec043009e09b4398880510622dbc0ba83af1402192c5018cfd04fa0cfc250865d08c211644d88d4a86f70fdc0bd42178c2e1eea0c2cf150f9d05ee0878083005605ec240858f042e218c01c81850f361e64208847d06f5061610b8185076a05d456c87b6876b276457585aa8013163c00487b2873f07145ab88a6830b11f42c7821710c600e40bd83fb0aea037c3d986ff038a0e7c2ee818486ab) (ReplayFast.packedGroup 6 0xb8c4c387b70f76169c2d284750a3e2cd428184c50b0a1e2c226861e83e30b8c17282251abe261c3e781750b4e370422a81f109150b86671858709a62c8a112cd5f04490a3e0d881d715c108964c387d30e3e1f3c3e387c50e3a05d410a85a50b4e3704291851f08ea11e40218b2300ee338c03c82db0ee202ac504825f0bd617bc2fc85c117ea2222085c00b0faa21041718d5e806700cc08587b5044a1ea2138c475118d0896171800b0f7a261c3db85a708aa11d411282d30ede239475a422599c6161c5528b3482171204019800b05c6037c170810b108237246d282aa8217042c171827100160b8c4248175044a0b3c75a87870c9202ac14742258582089414e42e18f9a0a541718270852b002c3ea410b80160b8c4c3884105a2338c2c385890582135c14a403385c6002c019810b10a61eec41f87e904e30b4416085a70b4a338c23a84db06e9042e00582e31abe042a112c1a50d5900ce3e982e3001600cc08541e79472174a085c8410f6a1f8c168858919c6161c5488ee680670b8c00580330f82002c17183cf0faa1e9c16885a70b4a162467184750a3e24142284033930e21043da883f05c21f8a005c10b001200cc171800b0f7e02c43eb81e7079e21720f3c4c30552214409ec1d51455042e019800910860024019800b0f7e28ec02bc3f7109500ce02b83c3027a00b40588411021604f451d82e30066015c1f183c30fca1694138879d005a02c411787391012206c0048599138208cc11b8a550866107c0588599037a079c4a989cb0b9e18d4319867f0c522d54112427181be276c6df8960827b002c08587b7027a1eec212817504ce34c209ec0330016042c3db805705c6169c2d284550a4234a43dc86a30abe029e3418be51355015e085800b027a28ec40d88090e72015c17282e7157618cc435887f0dee029c51d83cf01be3a9c2628c490f39070e32381c3112a12ac27b4057821604f451d805700661ce4404881b05c61f6c60d879c83cf02c40048b4d03ce057c0b88d0083cf06f476189171395015e085813d14760b8c019883b0016037c1e78ea7098a1e7439d83690b4a147c2d3847506ea0ef403c8739103602c40048a5508661e0402b82710bd60e844e0823b0466079a138ca55082e02c44338875112a2b5c2aa85570af60f6426f833a827b002c06f810b079e1ed409e8ea70f6e10940ba87af0012104c0a08271064e191c44a84cf081a35a2209cd2903e31abc3278eb4827b002c08587b7084a05d438d803305c6169c1b48455027a15a4471413d80160b8c2d285210f7201e428485a708aa042c3db8d290d4a225435785c70c9e1a8c447817500161c643d7800917e6361c11989c1098a04f43c580ef03e212da208c56908c50dfe4c3837f107d04ce1cd813287d70f8c77b8b1f16b508be0a0822e87b724f43428482877713b448c8553186d029e20686490dee029a1d0c1391d510e4e4f38cc10905042e17180330b4e11cc4c3810b05550dfe262898706970f3c11442c38692157c49842718016099c3dd40a181962582019c00b05c600cc17282e70f4e2aec43586f7050602c4091871d0f8a1f1c4a6840d085e02846a686e517fe23ca050c0a10fa500ce005803302471e9c51d87ce8067048c13885670aa615342aa800b05c61e9c3e387c50e3a02c456b89870b4e18b431a863310d61f3422a868313ae19fc32e86f7151612ac117857705861b9401942c38a9a0b0c1cd898702650b0e06f83cf067202c42b3856501fa3002138c12300160b8c00487a70f8e1f1438e802d0162261c2d385a50f9a115428483c314aa19c421780fd045e270411b82710cce2864151c0b10dfa1bdc31b867b15ae128448d42719a9a138c26886f0845f04e409e8cb281fb295421780b102e209c44d340e78c921bdc07340a18b4a14842d384550f4e02843e88ad701fa18b200cc8170031048e00582e3024608ec3d387d3014202c42d2852114561f42091c00b05c61f4c4c385a70b4a11542908d47024604e409e87a7014202c41e18cb282471f4c17180090f8e1c7409142298f6a08863cb879a82471c7c4e080790245048640184c110a20fdc09042158fa60806262878c83cf31240e08e410d7507763d0879b0982364c4fc879e82a3169c23980dc82670e6468688168247169c2d284730695039e20680a79a9a12ac47986e51815002e00582e309020b9417380e7014d04864fc8842814f00243eb82a9090215a4053884b02ea10942be88e30dfa1bec32786ab0242210c522809d0542308410087a48243212c212882b0e920f8c70f85db0d4211b41a08c44814f00243eb82ab019612041fb884302421e9412f83c3129e0024408882b0e92010c4548a4f045e176c05386fd081a254a090cde10fad047e302835a8217037c06e40e78016120417382e505c6042c24080e71abe037c1e7840082170b8c17282e701ce15a43e78175084a23a447140e781be261c2d385a508aa11cc65f87cd0ad2042c3c683c3129e1c743e287c704be047c3e984f501cd047e38e87c50f8e14843e88043090608bc346410b898a130c3e987d114321bc407ec6830905039e2bd88e7014f15a42bd86f70cf61bf43158171036617340738229014e005a073c569041e082c68785aa80170b8c005839b01ce206c0ba80fd0ef202ac2db40fd81ce206c16782c102ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf8c4268e0f13f1077629684c503b90676000819d059e12042b4889903ce1e7426288470453099c27a831f112e376a0f3c3f70b2a30dc41f419d8002067414f83f7013a13944a58820836706cc16784810ad230dc10a41b39b8a1e320cecdd30f35053e37b86b51891029e18a817f029e029c6fa8b22821b24a43a140bb8b4e0c34187817f112610e405d410b86420c7c0af80988177168c28f8375014f11141dc409989561034372405785b638da005c4c50f490006004800100160f8c3a580df0fae00d64ac8b2e80670a0c52b400b800200240058857079e00cc3df80b100ae020442a803510ce025c55d8417084e1fb42c482d30f1100d60ba80090002204441587490c8e17ac5f9823300690206262885c80af00240008057108500de75f87ec80670b8c01b82a9097a06ac1c480010012002c42b83cf05c6020401987ed05ca212c0ba882b0b0e161416d84170f1202ac03f868113d901fe05585c700fe03c2040c00100120fdc421407f8156059c2e385fd0ce6046408e807b013100de00480010fad00ce6e482d109a2043467185871cc238ea000c2e301be00cc01680b10b4e115400083e3078600dc0ba8081012201fa040c00100660b8c2d38455005a02c401b8175078601fc000803305c6029c2d38455006e0f0c2d2810b09a6020405d410b8b4e11541e1858705a602ee0ce8770810324144bf403780020f0c1f182e3014e169401980b100160f3c06f808102b200dc04884810506295c20b85850176134c26284f2810300cc00082e30b4e11541e180b1005a32cc065803712c201fe2408abb050618b431a85f10d0619fc1f48351123500de01982e3014e16943e78ab708d6072c640402590fe362a000c2e3014e1694019800b079e037c170803709020b94173807f02b2059c0ba831b000220ec085877f088e161405d84d309e500060ba817102ce2aec31986290c6a19fc4eb862d0c7216942d3898708ea11e439c881b164a06cc2fa81cb0e76206c39c8283016200041ba84d305e6161407684171e36295c1ee8ab5002a082c373400186ee09c422680ed0b0a009426f80011a2a08b203fc033006e120455d86330c5218d4355867f13ae0a0c17382e505c6029c2d3845501620f3c06f822908fa32544598b5b0672020420b85890b0a079c20082e30b4a134c240845508ea01fc1ba41e781622d6c5de803481033c6c24483970102009203fc37705ce0b94146831905ba044c161844d104616144da84df039609c4115807f041e079a114c481157618cc43f828d045220ec6c5837e845316944c385a708ea136c39d881b08f2120455d86330c5218d44eb80b101d603c4114884705e60dd440d828d0632072c133827105b90bce26985270b0a01dc20b80791e360092138c11306ee11344da898c84531314021879c806f0b84053803305c60f3c06f82290802029c1718271006602c418b82e30066029c17082f3006e138c16980b10f0a109c04b85eb0143028445940378b4e11e423a84e305a61694058851f06ea140c2c28417012e17ac45980cb105a00dc4e386da85e70b8c05383cf006602c4170827104520bcc423831784ce33b2179c4c516c21e72114c5a509b216944c3810b051a13cc11442e180660b8c05882e109020b9455d87cd0f8e1f1438e8635130e275c3e7817505e600d43e942f393be0802170c033014e0b8c2d385a501621f344c384750f9e0b841698771084e025c32385eb1d6a1f4c4f0820084e3059c0ba8317164a20ec13882d305e50c5e4c3831685e7338c2c38aa506e908be28183748217147c19d4035816203c407583a1005a00d455d828316a618b431a807f0cfe176c0128bf7173500d600489c105e612cc01a863d0826191a053c00b006602c43ea810b077a0024171831b0b4a169c22a846310a614c43d1802d078608bc3a2882702e2029c4e0823b0a6618cc29dc5c11ab114ce005803301621f5408583bd05c60c6c2d285a708aa118c429853118461e8a298c4c30a5e213a053c2e30016169c22a810b0faa00cc0168abb014e18b2231c521109e13143d184830086250c34644138d9e2d7a1dec03305c6002c3ea80b102160f0c01683bc852b075c2e840338066037c1e783e3052a1002161c503089a161214ac033052a104c3d382e30b4e11541e182c30f7614c43b781670156118c3398cb30bd6157c49587b909861ca43c5446380660a5420982e30f4e169c22a82c30a621dbc05580cb0a661e2c3dd87ad0e321ebc2c842b188c60ac2299c4c30f7204f415345318f761694223858509be134c279877b0f1513ce2618de90a550b0e1e78955098a1ee43c582c30905138e2d285891562136e671858709a60dd2268c2d1173d11b626d824b0a5511ae3e9851f044a2c8a209c41301be0b8c1f18e0288270b8c2d2841308d617ac236446b90ea11ac3b880ab13cd11b6235877108da130c623878c88db1dc4055852f0fa111ae16d89730b0e134c482441387c60b8c06f8e030825118e6458ede88270f8c17182150fa625542d387d11a8e05ae22a816a88231d1c3d143bd8b4e11545f28cb2852b00cc1f183bd052905460a882aa877b002c17180df077a0f661e78970877b0aac0a8884880670b8c01987cd01be380a19dcab706ea089628186f483e315042c2403385c6042c01981f1044a169428485de844b) (ReplayFast.packedGroup 6 0x5c41418123056a0adc10485d70bee1a5465a840714ad03f600b887908fa039c04c80b1005a15d407e862d0c6a18cc33f887f09020a0c1fb811f101a208c0bf883e823f0fdc43c848105061a0c223858509be11f4058802d0aea047c0e583c311fa05ee099817a82ff0f0c0bdc665024715c42b983d6823f111c2c2850105861cdc1ba833b14f611bc0c6889281fb0a3455d849c81cf026400b8771023e105c07380b10002025c32380fc823f039c000897f01aa2b5c435864901fb22843e740e7888e21e42c280d509be2b5c319887f1a05039616985870a0201b206ac2830f8102860008c8d0901026604c80a10f6e0354000817503ba0c8206ac09901421edc0ba80010f761314192878a814f142467840a181321dbc00b80a10f76099c000831f088e161426f8a048143111c2c2871b0586140459a846f0b46148c2a1817f092d026604c80a100022c9405387850642192c32e87130f01029e26283250ed9028600b82db12e6161c671843f09aa0dd204cc017000225d404c878504ce05ea04cc9750e22000429684c50eda010c1fb84c10efe1e0c73a82ed04be035203ac0431049005e000801700ea1ef404c884902ea1f541908c8d0c9212042f980a081331ef404c8853016232243d18001132502661e784c508a61e8a03ac017079e037c0538075013228ec058880910361ce40728ea701fa28ec39c881b10120004190831f02be097407385bb10d619ec56b855709422772072c3cf013228ec262827d0f3902ee23b85a6813300043db817511320c842b4864d09021aac18588e91a5101d60538017023e026403a80bb1b62191a05dc11f01320004190815f063e130c058802d14aa107c21783f701ca0fac0918bed04ba1e543c980ba8247130c0914075802e029c08f809901be01d432388671576120418589870b4a1364279852b0562092c6f54075802e029c08f807482471e8412c856a80eb01d404c40e5907e2fb43cd407587ee0004190831f14aa107c217807502be202c40f873d109a20f412e80bb81761b9203aca55082e02c4016812300ea0d241e181590d0a196424183ed08aa039432a849682470eec41f40998f76026432380e19256342204cc7bb0f5a1c643d7800106420c7c0af80990dee1ad468440d582e2010c1a480d5072e1a1c09940d58692010c23e800902be067443a80e103b207f430886190d06197c06a40e18abe0d241e181230bb6195c350868309060fb423480e108090676309865903fa0764091411f89820fdc262819d005a06cc1e1811f0c8a191c3418867157612040e4c30b0b4e2a1c158411f805a08ac0e48397073204cc3ca86890086047a115c793008619e20e4c00114aa10bc20f802d01620fac14541b3898a0fdc1a5419d8f161ed43dc83c300861ebc23e8009033a0d242af86450c8e19243418875112a17cc32d848307da103406a8359019e277c23483d3099e1a720cec0430e321ebc296847d00020024190831f181a057c12c85db0d420fdc3da83490246195c32c8683112a120c206846882470d641ad833d076d03f63238867112a272c25581c909ed02ee15185ba814f005c0538123000213041fb87a70f8a1c743e387d30f9a24f407e864706420c7c0af825d01320a8c2da40a7814e048c000800908fa0fdc3d387c50e3a1f1c3e887d30f9a02c449e83db14aa191c2f58bb1083e10bc18f84690dca0a8c34d40a78246002423e83f71a8e029c0af87a70f8a1c743e387710fa21f3405883c3069202ec31686350d0619fc241891b0702101423483430d361a64367866f0aca199205dc0b10e3e2aec24080bb08aa343403a8684814f0fdc6a3847d000200243d387c50e3a1dc43e887cd0162029c18e86450c8e1924341886710ea167c2f9848315ae10142508bb10d3611a2053c0b10f8e1c7423e8009033a18b431a80a70d06275c5d88482833b1c7c55d8481098a02ec0d9878c814f02c431686350d06223c4eb867f090603c4202803f08d235fc36e4017814e2d0c00b87a3098a214c0ce884904273ad40eec64b0cba1c4a0cec017014e037c1fb841082f713c451a889b063d029e3ea8017833a029c00b41378616357a06ac1590786157c1a4848307da0d6c22a80e1074e2a2c20b8496814f010c12f8c4915fa1aea02fc17b03d10156185805e802f1dc406a819d002e04dc00087c50e3a1f1c3e78175084a2264190854d0aca159c32286470c9a223c43a8895129629dc3558e7b0b0202bc1c18d2910e211542d185090a421f440eb83490975005e06a819d0012000405387c50f8e1f4c1368bed0c8e19243258625112a185432e840d1a9a12ac1b385ad0da2172c02a84af03ba1c7c16784f500b614dc187851d00f208e400b4055895610343e387c51a9a16b42e583670c421f4402a81dd9932286202ac71f05660b3c27a866900b614dc187851100f2015410940a786321c7c0d980bb0e3e168c2d3851f0a46029a0d9c4c10fa20d241f18d4708aa034c68640d5833a06cc06a41378fa61f3c1368175084a34c206ac0010f8e1f3c0ba842500860c846a286470c9a21d426786ab1cf6179409b80d483670fdc3e6419d833a1db40d981dd09861e0c2af89f883cf0c2c15441dd898a1e14000877f07ee1e0459284251e0506ce3b8819d836606741f180df02560b3c24085690002077439384c30452)) (q (ReplayFast.packedGroup 6 0x48c4e687b30ad20154240412b906a04ac0e588851bc904ae1fb88350f6604ac11482e302a106560e584fb19ea35b437e864f0c560c9c18f8227046e16ea0c6c6670ace2e42090c175031a04845f9418d82ea00b41328255032a0634316886b0d06192437b83210af6349c4e08553169d06560ba802d0aaa155c2bd86f10dfa1a0c32783211a4e2d3c4e0418d805a0a4c14880ad036e31b469d845f031a06542bd418d8de21bf437d86830b8e1aac1f780ef06a6123a09ac2830ad215ec4e686f10dfa099412a86390c9e18dc09a889d10fa174c056809f1e15047e27a82671d6a273432385550ace219c44a8293015a047a02bc00100ae02442ba81130f960e8c3d389810b0a120426f8ece812325cc22582eb0f31015e0488057031a1e9a0cac567023f30542bd85810aaa10a408f418d8faa05fe27d81cb02a7129444186b50dee33d2091c4fb1d6a099c32389cd10ce155445541218c8e31a44e6870110ce10a420d85550aca047e3338293013e118202bc0010f1a1f5410a805709ea099c64c89cc821718cc07ec87f09f629e2078c1cb1bc9024669c808180021f2a03fc83507f6211a02bc2cf053a283c0e8402b88aa30a200bc1af1249000600b80090056212c03f805702ea0004190864712561f243d240578012005c015884b02ea01fc42a8001064219343558ac10c9217cc323889510ea219c322888f102220ac3a4808110ae02443c480570f7e00b40588ad71396029445980f116f2155c14280130fae032c4ee8871055a07540f288510a160d4425d409182ea00042c940818012005c425842514521602015c017001201fc1fb8843078600ac3df80b101221e940408857184618d4319867f10fe2d7473e40918012005c1fb884300561efc3eb80b100fe215406f84310a5e2142015c017001201fc42a802b0f4a09b40008bed0c922cac3eb402b802e00241fb884300fe2154015885712ea130c3c48df910a100ae00b800900fe2154408882b0e9200ac68440818162005c0048855102220ac3a4800117da070c2b6407f8012005c26287a50012005c03f884b02ea0004192407f802e002403f81210f7e0f3c040407f8012005c3eb404d89f6326a025c4ed147900ce5fa81fd03b231b2015c0010d761ad432786f70215005e01580df079e100400b802b006613042618123023d00ce00b804b0066013421380ab02ce000419086470c9a025c35589ff0f7500ce04880170156059c0898001079e037c026803301ce032c5df89f08067000400b8167015600ac02580330122044c1e78c751c1211d41f889350712127c2c2836d08a10136015804b002e059c00080fc809700ac00b80ab02ce0004262804b009a109c03f831d0c8e192404b85f3188e1e2a03fc42701562b1c2f586bf084e0f8c0558167188e1e543c5879f005a01fa026cd9b0f6d012e0158091098a0c6400b811301be0654055816700020f3c0738def01960fc433985eb0be617e4324831d04a63544213811d009a0da42d185450095048e213816700023c0c56487a0823f1e74643884681fb211c1338122812300ac00b87cf0156059c00089ed06821a0433e864f10fe083418e407f93da35fc03f8680806319fc714402b802e037c01880fd0056130c08f83e302a500ae0bf811f07c603f4018801701be024424080ab00561eec29787b882ff047c1f180fd0062005c06f84c502a7024424080ab050200ac3c5414d8156367208fc0fd002e059c00083f70f6a0d042cf8a1681fb005c08f84c309820fdc07e814d0156059c0008ba113cd053605582810f41047e0188017023e05340a980ab02ce000418c852f13ce36ec43d41538156213445b8b6d1455053608f83f7002e059c000883f06322304091c4f1140a0c7208fc03107ee005c08983cf01be13140738e051c05039e15582ad062207a40d183e4806300c400b80e709861f1438e87c70f1a16443e940fd8e6a205c403883f0b221e6a073c031002e059c00080e70f1a1f4c136821e81cf0fdc00b80ab03d61f343e8852f042900c60738017063200c429680ab0f9a0a0410a40e7802e02ac0b3800118ea00ce2198321006628cc32340a189a6141204cc07714f614a42d24031930e11c42d182511ae2026418a81530061026611284711852261c1ba8437082a0afc2c440338f620c8200bc0990002039c01980170f022c9407e878511420284326830b0d56169c22a8d1c81fb000405884c51a0e1db200bc03301ce026400b857502f603f42408001157621ac32488a10e72206c40486350cfe18b431c80b104ce048a07ec01701ce05ec0198099079e037c2408401157618d433f89d70c5a18e414180b10aea00041e780df07c603f45ad8339082e295c51b83c5056e053445980eb1036047a0bdc2d30616138a07ec97f09022aec31a867f13ae18b431c828307c602c4000817b01fa211a0bdcabb0c6a19fc4eb862d0c720a0c1f180b1000213146cd80fd91662de40a682b70aa607e2019c0e7013202c400b80df01fa05ec20b83f70efe02441e180330ee505ee146831901be16241fb82dd01230c2c04840fd88fa0264058802d002e15d41e780df10f203f42408abb050618b431a86830cfe0fdc0bf83c3067205ea0bfc099157621ac32486350cfe18b431c847d0162005c2ba800106321cd440b88071182048e18e811f82be) (ReplayFast.packedGroup 6 0xfd401a430d829e03e210fc42d0ad20ac20e4c7fb0012214440f880b0e7a00043b2830d109e109410f879f07f220f41a083d1078629dc2a685690d0a07243f3430f84da13b41d78a24843f1094262884d068213b410f8580861b1fec000876507f220f41e181df0f06109c0b7834107aa19f433d887f0d4e27fc0748e890f3d0bce004805510a107fe02a8764839f186c327831f03ee07fc09c823b039d0bb62338d6c85d712fc26342e182d206ea161c09f121d0a8e60a854f081a199a07cc42d18b501be199832d03220bda033c2a31bee0ff43cc80670f660b0c41c84c100de0ffc1fc8831105e0bac41b8e8b0e0624ac17087cb01f203dc63b42eb85ae0ccc07c829e80df1e6403387b3058620e403782d7119220da037c27b04ea24240c0806f185d0b8619982d7189220da033c06710720b0e3e5808d86022aac6b289b310ca049a033c7cb07f220bc3cc82c309820ffc419883106921174033808c81f7064419940678f32019c2c482cd16161f82046c02d03fa0a0426f856f1db61f82033c83108ba20cc1a4802d0f321cc440985090a2a0b84033819104f60ccc55382cd0b060b643f0854b0efa11440468403052a027405180fb0196003410a81991c2e335a14ac28306920714016829704fa18b4105829485c30b84175827505fa152c2c1832c85d7242406b82ff05550b861c683c085870fe44178837057e0ffc41842bf9c4e3a2a158cc4909f6251a151c3fd18b904be1e583c918de385c097428b9a9e22442524281974a168213ec1cb12260a5c19f83450c5a31bc71242718f1a1f54132c4ed038a054a12ec0d50521095627e822d070a129a128c00100aa20e41fa88428473097c118c043073d036606c8960844b0d2458941a78a42384a018c7fd098a089411c83f507ee1fe43fa834103f21d5c0d382a1053e06bc11884a90ffe1ae40188bc28473089477587fb0f22069c3fb83e706921f0c1508b1d019608e41fd8d7d0fe908e677582250ff61fdc3e181a705422c741f387f904722f3c5e382a903d2115422e824f0b52200211cc1f91659050e22f80ff07de22fc0a142259dd61fec3c887ab044a07143fb82390eae010c3e1824b966207ee6a78a5903f508e61a481c5005a0ff41ff87f50ff20f0c1a080d304fe22ec1f486591a3d08c63fa822b884a22ec2a98e70844b0fd43fa87910f5633345b841fd805a33fc5ac41a7845602740fe87f50682069c3fb89e70cfa21fc11287ab0462333c3c84231898a1ff2112c1f90801069e0fe87f5068208ac3fc809d0ffa0fe43ab8231098a1e4456481a7044a12a43ff86b9178619fc682858884630fe406441fd87ea0ff43ab87fd098a1e44021822b0ff202743f887ef0fee08e43d581c503fa0a640b986350c66275c2e0887f01da292c0fd8907046206645c48c6c84731fdc3e187fd098a1e441fe875704561fe404e80c309822cbc3ba87fb03aa27841b78d4e84570ffc1fd87f5013a1ff41fb87f70f861304597813d0ff508a61a48043038a00b450a82990c5a18d4319888f13ae197c2e084b501da0d641ad80cf067e021461683b683fb1ff42628791038a07f2112c425098a069c27d8c7c83f307e41fe87f483f307e41ff87f9044a1ffc7838425078636b2112c3f90fee0f0c3fc81df05421dd40d78427117507e604e80bd0eea0ffc3fc89ed084e19dc33e888f0c0a21fc1a087250fde0fe43fb83c303f21fec1f38a2b146a0d241c984e909fa12d44d4823d0bf5087e2768a1e843315942738578812305d4048421588ba0fba109c4fb0bfd08360b7832683fb010c50a405f80be2cba0fcc4c109861ff40d3834119722b520f2c21905810746004883900021daa0e1c36b06e614120dbc6b50e5106ce49f89e6835b165c2ce82331975069e0e08790833b37bc00680c3034e0a820adc25f02b506562b48c56826b0c2c17a885700121ffa032c39d00ca146a010c1ad00420b1a095c0a90ee1020e2b48cab113902064ff8e810d490156040805501061c5c06f8034814f06ac597408380aa020c040405587ea000402a80810f32130c0538eb1105e20cc3be816701be317413383491c060b8c18e86450d06223c6a784b503aa142415685a3019611541f740a780021e64000812b18b90206040878c81230ebc54b8cf0810308540488167026a020426183fb1a8e1f343e887cf04ce0d241d780a719e504d600083f50f9504ae00083f7042620c2090c4ed1bd9024602a877080af20c41fa883a80ab000402b805502f6024424081210f321e2c22581238506161426f8ecc824305ec24084c50002048422583fb0b0a137c09181351d6a3884095413580fe1eda091cecf0f75048662e87b300ff072c75e8d8a80ab163c00080550f321e8c3ca87930e2a13ec03f878b02461e7409083f50f35048e000835480ff13ec00087990186283c15081af147e376a02ac055098a13ec278885280ab0154262858f00fe06540ce812307ea04d20cec2130f75065602b8055098a01fc0ba8a0f1bc20b8c19086470c96225432e87131bb6214a03fc05700aa13141fd8001109201fc404881b0e72099c0ce87b70396220c0ca419d87f6139411482e31bc1054619b83351c7d04d64298741107e20344118121826a0482095c7bb02470ebc1338c911d6901560008837098a015c000831901be20d46de812b1062))) (q (q (ReplayFast.packedGroup 6 0xc6e2578d72861312bc52942f7895e290a179c525002509263318012846712bc70441e992aa004a0f2c4bf002506b624d8012832f130c0094173895e07a20b0c4af0a5504c6257888c824b12bc24f411f8932004a074c4c10025032617d85a4812f15042d1405985f60164491408189da14d2025cdef0e3d00f60e581b2804b0b34037832f04ee0bda009c013108a0ffc01240358152308a012c765006a1ee4012884f01021e0c0258833086600f404b408181021e7c3b282f30ff6004c422873f189e1f9c18d87650026211401a87b901622aec31a867f13ce30f204bc03515321ee2040c013108a0c6c3b28035199a1ee2025c01307f62112012c7650026211401287fb00020c6a012c013108a0c6c3e88013187e21141fb8765006a1ee40588b870fce279c1418c668027020441980350f72012c3b28013082e025c426831d07860d041ea80250cf90206025823280fb01f41ad404b806a1ee404087830152047c064883307ea20f4025884f01021e0c01a87b90152037c3e88b870fce0a0c19540c981021e0c0b480350f7202a40098417012e0c2442640818096213c0098417006a1ee422588330162072c14c86350cfe2792025c0350f72004c20b8097109a012c3c180a902d20202025c097109a00d43dc8a3b10660ebc1fa847d107a004c20b880b0e7a10f427a85810dfa058431b8851069637cc2aa88148027004c4278097109a012c3f384ed006a3b3c3dc404b824a1d9404b8013109e012c3fd82f303d6065a025c1250eca004c42780350f72012c3c1842d015205a4074404b866e0b2c0258a890192398c1c781e506e9012e02582cb0e7e04c40c58b4505ee250454440c9824a1d94009884f006a1ee451d80c882c3158c37888cf18a61bec355845d1b1a3474214841b02e605846a54197909a13b40d64013806a1ee40928765002620cc0cb82f30ff625b43c180a9058e1f9c14183390749065e0928765012e21340cb87fb0012092413688510c9619740484197802620cc0928765008600d43dc896d0f063a8c1704013806a1ee40928765016200043fd82c70fce2aec31a867f16f218cc43f865f012e21341d780350f72207c405873d068212a4251835d00262ff2092c197006a1ee4092884f06860c744b58783058e1f9c1418e4e824b0d44092879e86a31f441a1873f103220f454d885106022714538434b806a22ac3dc4343812e213401a87b90686213c2c284df075e36ec29f86d71256340a1a1c42507f220f41e18861084a025c62d884c867b10944a641ad806a1ee43cf8ea302a505b61d78d851b1a1174215848f02da05746a581ad0a790cee17382e51a6a2532064c83300960f82062c12701ee24ca05fc26d0419020e6a581ad0a6d012e041804b006a0322025c31d010620cc04e804b109e020c4198341013a2e644f3404b812e012c4264083903a03143f3809d012e213401a87b9017e020c42740bf806a1ee406287e70506027405f87830672047c119433984660cae04b884d006a1ee40b482930fa218d43558d1d08aa117445a8850817f00d43dc80c50fce0a0c04e80bf0eca0a4c4358649049225ac3fd4249812e21344f482f2823f025c42687fb05e6230c4e88da6818b1f4401a87b90656213c04b884d07fa1d9440f880b0e7a047c3fd824905960312124ca8905ea276c124432b87fa02743b280350f720b1c3fd8175169a0bca163c2cd0b1103ae17a82c081d300d43dc8e810bd61f4407582f517c9025e01a87b901d21e7c0e282c70fce0a0c04b8783052218d433f89d719f627bc3b2819787fa20ca04bc0970ff6065c427817785b20cac0bb4197867220cc01a87b9058e1f9c14180e90f3e0714212819705210ce604b87fb12da213c01a87b901d21e7c0e282c70fce0a0c148863310fe03a43cf80351cd21ee2163c0970ff61cfc13a82c6866f0bd43e8427585960c840c58b4505ee09d2190c32f06420cca195c5030b150c8613d82f6858f025c3fd8783058e0b3442784fb085a00d43dc80e90f3e0714520899e858f0b1c04b87fb0e7e26dc17c832f028e0aac3e842c7812e1fec6da87d081d314b4074420f841e089a0ffc2cb05ea0caa072c2d90b0d025e0048851012e20cc0ff879f01ca1e0c0b780350f7207140dd823387fa1d920ddc0430375025e0728783006a1ee440f880b0e7a109c05b89ef012e1a0432386a50c6e08345e688d11c3e08cc0a08ef481cb00d4163883301ca1f9c29687b901d21e7c0e28b0910f90b1e1fe800910a207fc3cf825f006a1ee407287e704621d92072c0e507fa002442880e503fe1e7c01a87b91302213c40f880b0e7a1d94610864710ce225445286010aaa386a0ffc1eb07fa07fa072c52d01ca03a43cf40e5906603944bf884f024b00d43dc881f10161cf44d140e5866e049423e800910a2039422783210012214416387d118f6079a19bc00910a21f4418584c504910c8618587d0806b00d43e8431d87f220f20d9c1b315a909d613a832c862f217c4e142ff86660cbc17f8a7e830b13ec2514035806a061414e4035806a211418b831b87f620ca18bc035108a0ffc3b2831700021e0c16a87fa862f00d442283ff0eca00043fd82c905ae1f9c42783158ad207262198e70806b00d441981c905920b5416b87e70f06213c2b48314809f0bc40274315884e39c201ac73f07fa) (ReplayFast.packedGroup 6 0x13143ca841d07fa1d6a1cdc39b07323432222c8170696157c149844488730e6c1cc8397087111c621b837487f710542c4427d87f609f2041cc03010511be2af864288db0fec4d1415d8abe21da0a1c15d02850bbe2af82ee814f0ff4053446b804e182221ec43d032d04a62af8128842b157410a446989e2340a0a4c14918d5114623e845088cf11f423d401d892e00720c9c1930039060e0c1801c886f10dc00e4463892a00721dfc3bf00391186239801c889f11bc00e444d88e20072221c4430039111e223801c8883124c00e4415888200721ffc3ff00390fde1fb801c831f063c00e43fb882a1e5408a81c5089a1d6c1cd8399005a03a44118ccd10260fec1fa801d102e273c32b86610d0618dc77283e8889b0e6c1cc8397005a0ff41fc844c83cb0794154444d9026205c21cc3c314b510560cb8115822a0e741cc8397005a10e420a84c50f2911162188812882b10540168413038a1afc1fe892b15e6204a20ac75b022a0e641cb802d088a10543ca4445805a10f61ce8399072e131421cc82309da337a08ac115102600b4218c39d07320e5c1a08d0a883b0e641cb841580860d6c20e8656822b0454149c3fb0039045608a86a3111e105208ac82707360e5c2438bbd082e0a4c08a8283090225fc163877902de1fc2149c02d083a18b208ac39b072e121c5de841708621de408a8292886325fc26e87dc883b223c2094415805a104e1cc839d096910463f588a70f4510360cb80e90f4a101e1328854880b0ea42148490880705fc42b43db84ca215a07ac12703c603d449943d397f612e425a8667047a1b2201cc93f1a5d007601c801d0f6d06461d1832d03220dba18ac865024d00e60bf8038835b23a4241409786821b8a00ec6c3003a06b202bcc611469007600e876307f220ec6bb83fd106227e43e7401d812e00e4464809700ae20c400087f90072212c14a801d05aa1e0421982b0803b015c41880010ff2212c1e9801c852b15a4240811785920a7417d8aa10b4a0694533409789ca015c41880010ff200e416482d509020c543c0405780ae1e741fa80df052a1b0a02bc3cf00ae1cac1fa80df0f9e00e427d81c116620a2a01cc3db0ff20024424884b007213143ce81c1022e1d8c1fc83fd01d220ec4188d7706920f0c45d80d31a1a105c22a80970b09045e1ed87f901be000441887cf07ea029c006403987b61fe4004884b109200e43db884704ce045c1fe876304661e740e08189164a1f3c200c325140e32b2119c1eb00a9045e42384f107b61fe4004884b109200e43db883100021d8c1fc883b0786045c3ce81971aee08cc51a84550bc61ac208bc3db0ff200043b180390f6e0d0442483f910760f0c423826709e207041f381b30d761ae4315867f07aa105c4b9822d022e1e021f5c3d50cfa21fc1f3c1c115a90f9616b829d03a626440d189f6845308a41f0c18106d90f6e42480390f6e1b0c1ebc2d711f50a5647887ce81770dbc05d807684830cdc49382a8828b0b3417a82c11392012c6da8241028908a61c2832d05fa049a08fc2cd00dd036e1c083308073036c418811f1092072c016803910960a5411487ce852b072c0008763005a18b4319887f0f9e0fe441d83c315aa211c32180e88453331c43e878102f6120208fc0db106221243fc811f1092036c418876301621fe41a08229082e2432114c341058e12040f4c2830396244a08fc3f91076047c16384810506162416c8781039602dc4af89e6823f105c1fc883b0786072c45d40db9092036c00487f903d21e7408f88a3058e120426e863310fe0f5a0f4c0090ff2047c45182c71616120208fc0090ff225b43c083cf07fa1d8c08f80a903960a64319887f1b16211c46b8739103608a402b40db909621241fe80db09021d8c0f487f9047201520f4c1e907a6169a0f4c4550ec625b43c080a907a60a0c1e78739103622ac31985c110fe015c1eb879d18e2010c14a8a4b03d2098c42343d7898a33721e9c3010f9d036e425898107a60bec16680da87a71fe442583fd0ec601544c087810152097c5c28c22877b0d242af8a751bfe28d2140c0cb07ea0ff41fd883f0ece211c06787d3032e38341de87850502252442a428192ca1fa41a482ff1aba0d24177856f02d2195c35183c107a614544b7828085df15bc177851705010f4e1e98489075230441e48a650206176434243d3883a10ac60843c1807e29221dec3f5107e0e7c76888530f7613ec0e5828b094a075435882a7119e0b8c1808e8b10a90bfe22e886e84870bd46da808f865e090c0a3808f00ed012e02582fe804b012c01240c58096031213ac04b04e90c860258320862f012c18b406f809601ba04cc04b01310d2e025834a824f012c09343bb8096313a1dcc04b14fd0e960258c4a8747012c6134145809605121d0c04b16e90e7e02588ac871f012c497438d80962d2a1c4c04b16890e160258b148703012c541437f809624ea1bbc04b14f50dbe0258966848f012c123436d809626da024c04b009101de0258076801b012c00643698a460c0c2d44367886602dc1aa82970c6a21ac6c743558aaa155c51741a7895e11b2009c1a70025017e257805e86a712bc59940e7895e039a04cc09900250d462578f1684b7096c009434b9372004a1a1cda100250ce63188012866f2834009432b895e33aa18ec4af1ce9)) (q (ReplayFast.packedGroup 6 0x1efc26f8501030a16241698ecf0fd906ae4b982db1aea061621f8f10829315d420140b98fae052405c876b000220e400683f511e1052640081851002052442b81ab0fae083e164831701d505260a4880083571fb43c4880101721dac2b481ab07ee083c01588431452382a0d5c1ab0c5d083e107885712060f7c6e5829a841f06143c484c510aa0a4c0d5c0b902421daa0c2c2d51c6d059e213858082cb0d040c2414985ae38da09fc13f047a0eda05cc0b910720d041fc84c5032e210c1ff8855069213c42a84057886613ec02b40b99b96348a052c0a50171050e20a858480e7222c4e9405b85920e146da814906d900ae3e5805b020a1fd4004883900e603a41fc882f098a1e640e0802b106e13ec62b828b0ad207540f387e08057016c08287f5001220e403980e907f23a7c41784c50f32097c39883f303be1f843be802b191606ac0b9402b81d20d241ff81c10a5a0ab415480cb01e60b8c1bb8143054201e4015868d0d1218ac3038d4f096a076403284e9041d00ae15680cb146200ac098411783ee042e52c8d4e80e7016c08287f5098a1e6412f81c10a5a1d7c0398043104a184c30c892b13ae312441b87cb0f321d7c00488390216059416d877d01ce059c0658cac821705d44ef8cad013a032c4c580e680e703a402dc117106e016c3fa82d7021601cc14e410b80b61fd408b810a82bf265446c8b0c822f20d427881171072158c0af87e118321bc437b888f0d6a23243cc81970a1e346c251834f18a1057e41a81171072016c3fa89c3035e1ada08bc05b0fea057c08b87e082bf016c3fa8295106a13c4398880502be0ebc60c8c51144e310c37886f7046a094c13487990d061ad40cb8db30a1607340dc84a3067e04bc41783f90ebe04843be817185aa0e92097c12f0bf604a20afc05b0fea0fdc1ff87cb12920c04642405b87121d7c004883904661e6441a81c100b61f8413384f10e62329430986251256089c1168255094e08241a28437064a05c40b3815f087110de004883907121d7c11982e30b4a1f2c59381e48573099c15c8bf28713016c3f08009107220d41ff8713075e1b8436b86df0c9e22543558c19106e0e242c4858719c6105c282848709a62f721c4c83904ce12441bfc16f064623ac68e405b906a13c402d82d1059e20dc3be837f0ebe0ffc1d786f286ff002441c82330f3204ec461405b801220e43498799106a237c171805a86430ee419841038702064c02541018202040c239430794c21bda173c90310da338c121c50506e6114210ec2e7192d06060c1819300ed059641a85870b12338c2808436821720dc16b8692820b03a43e581050a5a019c1718489020a14b403382e3066203dc1554105820a13143cc82e3028e042c3be82750fc20a0c75d84fb106e0b64196832f02fa0db2085c4c502ca1e62082c3070ebe051c08288390632042c3e582430fc215bc1418043114e3aec31686330c72170415a821d0dd5042e0a381650efa09d416c87e1106e042c45341658ebe010c0a38d9902ca20bc1fb81c505c105960218147100a0d240e28b13053207ec50a83450c6a07640eb8165082620a20a3c10510721ecc262879903021f842b7814705ae315c41b41478f6614b40a3832d06660b8c03387cb05fb0bf414f8389018d051e1b6873306fe051c15587ca83031ecc164827506420a7c24b836d0302031a24bc2c91b6a1f2a24ac637167d04162968865020a049c03382e3066235943e54105820a25c432987ca892735944d9410590ca04142d383010f950416230836d00ee064c4d987ca80f711342d34015838a221445382830c5a18cc31c85c10c5221fc5258227045a35ec12a8015041211c403d82e7072e041415b42438fea38c4121896489230b6c3be4437886e2faa244ca6f06d911f616a818f070911ee1318479875e2b8c30a86d90ddd11de62487a485370b5c14d418d8b62095a00cc01903190f4e00c83d282db00640b641cf8032073a19dc019067504be00c812e85470064151447580321382019c019006511ce00c8870876f00641db4471803226d2232c0191c35111600c8e16887b0064372443980323452218c01918dd107600c84648827006463643d180320f421cec01911e50e6600c8b94872f00645b14365803219b21b1c0190bb50d7e00c85d686b700642e943538032199a12bc0190b69044600c89c080d301a40c581108453068c0b9413380e21bb208ac22907090206000875280c711d43b040618a22095c29e404985ae21b4196832f04f209cc02483530b5101760c180768033018c00c8813022a209c1cc839700ba1e540308425180e1a8c35386830cb6104c099406380c601861fb8061102d018e2a68115104e0064409842511c2301a030c115104e00644098399072e10e41a0855f169203a4276882280bb00644098431032d00661fe875b00320454413839d07320e5c21e8795008610741ad80e90cb6208c36c808080330d941b1835f00c6018402e84450abe0fd400c4445888a03a441144458a9a0454413839d072e28b2221c44d18510e6e2218470822b0d2c08a87af07360e641cb83f907ea1d6c409834100022d243f884df10d9104e1fc8c090eb50e6e40b834b0abe1114209888f0daa0e6c41181150f5e38ac41587130fe21f1c16b8d9087370d2c40b855f08261b14335839b1026) (q (ReplayFast.packedGroup 6 0x37a445a89b31c9625140b08466833f024401987bb195207bc3de86b90cfe38a4131876f0f160b640cf403f812200cc3dd83af038e1e2c01f84f117c614e201fc19700661eec1d787ad0e321b5436b86d90d06223c495865b03de1ecc1fa87b51a6e0d242af8d4f007e38fc5fd84b5047a0cfc2fd839083df13c451a41c7838e010c01987bb01220ebc0f987bd09e207bc63287b283df0fd40f741f389da29ca0f7c4f10a721424139836b06e6141467b41c78dc2186c59d409180661eac00082330f66024414940cd82ea15a4471857d08aa1bf42d3864f05c62282039c25903b201cc5d9403380661eac06683b70ea22194137818109261e9a066c0330f5603a406687b3098a0fd43c587b50abe0d243d389450a12240425a40cd80661eac06687b50ca61e9a066c3cf038e033401987ab07c625c40f7878b04f2219402e41ef879e071c1f1897100661eac07483490abe0d0466b87a70906124c22a83690301071e07483fd07f20ffc3d987b5084a0d041e1855f069222ec1ea84c50cee19f43c5888f0c0a07bc25c40cd80661eac18087a6806703a43c783d30f6a0d241c6875100021ecc3d38293019a05d402183490f5a1c6401940cd808605d40f94033819a00cc0fd8b1303ae0764085c345082500ce02181b5038e104c01981d9021503362af80ef1bf617a2019c0cd0b6200ca0f9c07907620ddc47481f28067033c12b825900650f4e1fa83f90f6600043a843b78f1e0e361ff83fd07f21ecc3da80e901a70f0c1a083490abe034a137c7bd098a1e2c13787b300021eac0e082e995e61ae433f8e290ede0b6460e426f8f7a0ba43d5826f071a0e96224891e84df33dc13787a6871b2cd4145c3f502ad02463c581750f763a4c1458090863b0c743d583ff0ea20004194c2930f650c763de83ff07ee0a4c3a887b50f660f0c1a0831d082e111c1ea876f0cfa02ac278887f0a5e129c0cb81c10f150c7614987b307ee1ed41e183ff0ea21ef418e8b830a5e19f40cb887f07ce1e2a18ec0ab15b90bc623083b880730f0c1a0803907a90a9604d83cc849b1524037413b82763082109c42d02de31a20edc563084a070410940f18f4e0b5c46a829d0f96370c57f878c810f07ac276856901e2143c397824d110e3a5c1528c510e3208ec17881b9010e073620181da81e315a407887be833f0e341d2406183d61ddc19483b70f0e13b42b4806107ee065c3bf831d06920a4c3be8951068228d41e186b11692266c332888f0756107c0cf83d280c30ca41db87870ad213b43bb87110832286437886f70df21a0c447865b0d6a19741fe819707ea1d3418e8de50efe128c1d78349039a06e419f806117f60f04097441999521df2194c07f0edd0a6e1a4834106520a6a204c3f70efd0fbe34183c90cca102409440458c0a181c0224391869204a41f783c9019e0e72111c41907a9066e0cd8750825b08fc0964045872201142e4860c82af147c0ab8c2882370d041ee86810cfa17f443f8af3146a07340dc84fd0446040408d449184d226ba244c07f0901121621b84850f321fd4082883500561ecc0de84f11baa041441a84f10056098c3d98b690c66229c24082c714e6111a242c7f5073e1f2a21bc8ed05b20b6c16987d90f5601fc01842738b4616941828466804b09cc012440f885a2872201c60b04ad055e2d2815708cd0e562b2856706a5023e047832c872312d425c823d03b50e0e14e838505fa2f3a1a1c2d71c5219f443f8acf15e5057e45e815e84870b1c76d83910485034e069848308aa168c2848d0b096a11fc5b541ef83de2ae2194c95716910c261f18e2b06710abe6f58960854b30e4692416186e6058202ec2a500ba0cc2156c28309090a960c98330849b25a460c422989f6382a0ffce1d016e257a049cd4f0d8a19ac35f892b0d8e18dc1a481cb050629e45c4829709fa13a404983650b72082c0d0413d87fa20e41fc83ff108604f40d782290196249442a80e9061207fa114c1af05560ab4126822901d2249442a413d85421a2c04e80f3055a04f41a14195832a12020f1c3fd1071025604a81e2840713b42b484ac83c7131441f80470fee13c40f186b50db21c4c1ff41e3946a379a0f0c6c10f7d03161418a8c80970cfc27e8b48808f0fe402580d7018a13141a583b913660c241ff83fd0196011c0d781e103c607fe1a48a751bfe2bca0f0c04b01ae0ee41ff8047035e379c6e883410f6a12a435c86b50cfe1bdc4f7877f03fe0e7c240833d1081012e1ff84c5008e24cc09381e10095078e528883883c3080c4d9404b926a0d2c345897d0d21011e02381e10b7e012c1ff40f58692157c64e4067945620d2025c3830096011c0ea834b01ea0b8c1c089fd013a28ac03340f58556012e02381e30549011e07a804b008e0ee419482ae854b035c15289c500ed0e0e1ca834b07fa38ac41c83af19520a6c42b8427073e1e2207ac27301e90816207846681b702dc0d94047840a03d402380da86fb352441f42a387060df41ab40a5912a029415143f3888e16221dbc9ad0d1d066e3af875503361d32139c273024d0e264d6800c869f24a400641038096040c0c183b906590c5e3d38a210ee10be60eb8472858b1c4c27885ed0dad0a6e1e18349151d0a2e1368ca083570b0416282f9138d06160c281ab0b0a161c22582d9100214640e841858356) (ReplayFast.packedGroup 6 0x137c31985870b0a21fc25482dd08960d043af412983ce384c157824f035205ca08dc027164d044614e83b500bd012635986d6804f00f4262876702221dac0cb80490eae046c3a8838703ba009a08dc2c5007901260a2830100921d5403f8750822313143b3803d032e143c1d78e2b0ec20fd43af84f106e104261318ce681ff06bc55489210ea103be278898e812f0ebc1af8ae7073a180c68e8d8502f101e6084834a807b00f4149875e807b00f43a880790ece025c3ab826700121dac1a084f107ee1d841e1809b032e1d3c0e083e703661aec35c862b0cfe2c0201ec0970eae00243b580790ece00f43b0807b016a12041858752807b01e43b3803d0e9a111c4bf8755016b11a444084dc807b0f3c03c87671b3200f204bc09705260fdc3b080790ece1d7c48185890ea20b640e5874d1b3206ca04bc2930ebe0d041fb8761078601e43b3841707aa13c462c407980f21dac0048757016a03bc4818751059a1d54141856f05b21d3407483f705261d843af8d99012d03be2c480b58736140426484150ebe111c3a6841700f21dac00487570e1a1d642c38edb05ae1d543a88d990235026e51a80990d6101e603c85850a0614042a08375089e168a03cc41507361d7c2218761098a03a4614874f065605aa036c51f06ee01e4185875505c61c343ac84c50e9e026c2c281c1082e01b4451874d0ebe0d0457986b10d7222ec31c867f0aae154c1e382b5056e0f74104820b01fe02d40c6409b8e9e1424185875505c61da404d875101de1d7c62486b50dee0cf435883f701321d82077c3010eae0ddc03c8293033a03bc3a6409b8e9e15a43868759005a0a0c5548ebb114e22bc27c84e70c5a18cc31c888f10fe0adc25b8b890816026c17c40ef885a1d3c187876700121dac1fa876101d203bc08884f907521bca077c42d02de03ba088c42d02de0f8c2af8349022212e40ea8b2f0ea5044622a870d0eb21b1c35f864f112a08642fd825915860c8a077cd970916154c35186830251009e1338eb5041a1d32008c53f046a14d2007c1051069001e42a80090061001612f864f064e058c52e831f0c3618dc45381bd000a07d40138110800b29740de825f000e001443e8ad9113e003a003c02304be2fcc18f81bd047614ec37c8633182a308c1488011050e0a144cc841b08521094239880507fa1d62002c02304be0c9c0b18a5d063e08340de80ef06b6095c314861d000a001c367829110d61bdc004800e81df297412f832702c6008c0de831f0c6621f40048110801f0c7c1938163004630540078110800f0d6c30e800706c210e44bc400f805a21f42b4828310b20cea002c023000a000c008800f053218cc43586290dee25e460a833a81c31d84000882e819f1f5406f87a307ea0a4c4208043038202bc429824b01d102be0e0847a8123131442980470ed202443c38c75106e065c1498e2b10ae22d422a8301129224dc1544091871e00bc24082d5003a0a0c2628eb310a5021602a874e810707e43ab407d80861e32035c05d05e2169a01fc45f0272123a01cc08500f9007600e87bb01d200fc194801d0f7613143c581c1068200e43a8803f003a1eec262878b00862c4c1a48b46807f00fc3da83f50f6600e43a8801d0f7613143c580330f7e00243d581db03820ba43de403f80721d4400e87bb098a1e2c02180330f7e156c00487ab0f5a1c6422e83490f4e00fc0948a65042a155c1e580cb019e2db44b28d4f0f521b1c36282ef0cbe0f041ac836306b60d1419f83650b5e08440da81a0807f00743dd80330f7e00243d587a70d12181c6a781d5007e38541b6403f80661efc00487ab00721d4400e87bb098a1e2c3d386890c0e353c0ea8e310f5215bc5b68043117e1c1434685c701de056419882e3130900e600e87bb098a1e2c01987bf0ab636541ff401d80661efc00487ab007e01ac0cb878b0f5a1c641ff831d0ea2158c276804307ee0a4c3da88630f6600e4705834101c2105c217841f0ede1a1432c86d70e06063c1ae83a70766007422a89ab019e020a035c03f00661efc18e83f705261ed41a687b2807f01ac01f875107fa067a035c0330f7e00243d5803f0ea20ebc3de83f90f6a11741fe87b306820f0c0358cd2807f00cc3df83af00121eac048876f015e00fc3c581ad0f7a0b640cb83a105c6057a01fc03f15fe1eca057c03f0f66120405780330f7e00243d5809107761dba0d6c03f033f32a43d94091807e2e3c3d9403f8f4e00cc3df83f50f6a037c1848910806700fc3a880330f7602441fe83ff0f66065c057caff0f15024601987bb007e1d4404887ab07a60ff41ff87b5075e02bc14d87b2815f00fc3a880af07fa1eca057c0330f7632a43de40998abe0d24341888f0e46120a048c03f0ea20ff43d980330f760ffc1fc87b519520d041d783c30f7a0a6c0cb878b07d601ae20b842715b900fe04887a70602169c04887a701be00fc1fb87b500661eec14987b3063a038432c83010d0a067c3c5804315720d2419c82f306820d741d583b309da1eb4231846113660264129806b04360f9c0e081b3055e1aec35c80af01561ea4315867f08b20e5a0cfc1ad032d05860aa8948807f00fc01987bb02c2065c131878a82c300fc129819f0f660fd43da83490abe058436284b50a122f8404841618f6a0d2404880330f76197c4e7878b0f4e))))) (q (q (q (ReplayFast.packedGroup 6 0x168c0b8816704e60ffc1498441020a240c0ab4167807200cc0b28541128a0fd41fc83f7020a0c5c3a985bd02e631d20b2c039006621b402e89450b4a0c141b7836d0a960efc13983f502c9017601c803310da21942848547025e01741fa83f70ca6059608281730fa9017601c803302e221b40b2829300ba0414180815782ce39440ab877082cb00e401980e9098a058409585950f461db41a4829509f610b435e86f10afd04be01c803302e203a426283fd07fe0fe40c8810502e60594069884082571f543b88295011b10b4158403982f204bc0e280e900720ff408280ed011a1f32076caf30d72197c358868306820d241e1848307fe0d5c23f88ba807300e40bc81610ea500e60bc812f01d20c642c7852d01be3334007829302c200dc3e687d5007210dc0954039869207140218b13068a07ec0ec81d70f8a0a6450a863513ae197c0768039082505e61fa8105098a194c3c68ccd1c0d04be262878d02c21e346b2879b01d20ff4082819107fe04bc3d182d90132109c3b6417790fa12020b9c29502d7109473841678e9a009c0ab876882cb0b5c3d1876d02af0a540e4412f8a5a163c18c8036824f0dcc0ab4037806204bc26280370ca625140b08523024e124a0b0c9491b72124a01bc7a5038a00dc3b583fd07f204144218425084100de0e2804305c21e2413a84fb006d04be26287d70062058400783f5025e1f320b0c78d038a08aa097c78d038a1c743e2803107fa03a43a9807d069207ec58981d703b20cfc1a2812f0a12032406a8560825f0d2401684b503fa1afc36284e71256197c3358e83025d057e319887f0c6a19fc54f89e4827f019c3d0413d975a19dc602410d894a39e43588253119e2edc19640818f8602043e54103801204f43eb409987860d0404c40ff868231e207ec29307fe0742003c853000e215407e876700021ff416b8d910fa503f607e81df10a503f603387a107f220fc1e18785084e3a42003c8530e86163c1eb800681bb20d4429807101ba21542b1842501f9037641a885300e2109406e829501fb019c15887a081bb214c41a80670f421ff4000876701ba373c0ca40dd906a214c03887d30ffa214c06e87fd0f0a05bc000876710a6019c3d0874102b613ec0e082df02ce0acc06c86fd0df620fc327862b0d5623441918261044e08dc69340dd80021d9c033829d13061e143a184fb02de056c5e7816705c62672038c7d301fa20d403383ff0ece0fdc00087fd129201c406e40fd906a001c1fb883f07861f4c1ff8767041e120407e82d5129e1e1207ec3ff07ee0a7459781a30e8501ae124806a80cf019c3fe800704661d9c6fb80fd00ce1ff400382330ece065c1fc883f07fe0f0c1a0842501330f5404c867681fb019c3fe800704661d9c42983fd032e0fe441a883f0786026c1a084df0132161433b8e4480cf057c07e87bb02c204343c2819701560f3c3a080ff10a610cc08183f7107e38341e18a8b00ce0e4c1a483410cee19f451e8683111e181427c83ed096a26a409f8356820703fc42980fd0f76058408687851c5219f443f816481ff03f43dd8161021a1e141a180fd0f760b5c08140fd82e612040b0816b01620d0407f885308660f7407e867c81ff02c407f89fb058d040e08187d282e72dfc0b0416b82c202c43c283bb09020ab40b0c00f07ea1f4c02385b282bf1d9c02387d2821b0b54086411f8fa61ff402387a1038a0ffc05b83cf022627bc3408637131212041218853023713ec1b340ff80021ff4340863701521f4c07f8145113a120207fc28d1d2a0a62072c58f000e072c26f84fb10a63b6c24080e50f0a03fc31b8989016e02a400783fd0ecd03fe2c78007039600b407f87a10236003c1fe829311721d9a08dc6bb15e503fe35d868d032e2bcc007829307ea0bfc140837c804b009408f40958f8602543c84097804e1da2038c071060a04cc02e406385ae0c541d1404f80561eca013c753000700f4001806301d21d9c08d876b075e009c07f83190e9e1c343ac84f102be1d7c24283f50e9a1d845c38a6b08ba1d542b78c630a1a144c13180ef0daa1b8436b86df0c72233c315892b0d56013c1308255012d057e57f803c82370c040f2894480c7000c03180e90ecd018e3ab80270e9e00f4031875102361d340ce8aff0ebd046e00180270e9e09b4004876b007a2bfc3af825b0b0a137c539806d8dc21b7c32786ab06fd018e004876b004e1d3c01e8063075e09b40b780bf0c96193432e86ab11de29cc28484df0b46161422a848c80c709b4004876b0eb21d340bd875509e20052001c11b00c61d5c01380ff007a000c1fa875f15e61ae433f81770e9a0f944f787508007018c3ab811b007a009c03682f70ed61d3c38687590ec225c45c3834908ba25b43aa874d07ca15bc3a8828302aa0f2404981d70096000c274851503f9000e001843080970ea40254003800602cc13e41558ab20fa2073c3c90862075c049406d916a25143298161040a07c2031c11b004e00f4004876b00c61d442f081390622029c1fa80e707e2168c2a0806c814f25c40538173165d04e62d285a7055615041f88155040a1612031c0090ed6046c013874f155204e41858e130b4e142428f815f1146161426f850303fa0dd41a4806282bf00243b5817b0e9a1d7c5848cc68273009c554828d0e9e0c643aa8ebf114e) (ReplayFast.packedGroup 6 0x14b400580310036013400e805d00ca01bc16b807511da0f943b84075803625c2037c7871da225c2032c01d038214b400580310086006c1fa814715e60c5c35d85c700ca1e1c16a83830d590196296800b0062006c16b838502b20bf465b8063811e0aaa02ec52d001600c4026801d022601741fa81470686394202ec1130a5a002c018804d01d200740f5804500360174240806307ca203c420845d06920bbc02fc349008607ac02f8b2f033207546a78a230d8a197c1ac8e830215018e296800b0062013400e87d505ae0d0c21a810480bb07ac02d82c913861f5471e81d3034a06aa026c0450a5a002c018801b199a041407483f5199a071402181eb019e121445c87710e221ddc3bf845d0692012c589834511960d2401682830ade3aec0aa84e901cd0116296800b0062006c009876b10ae13140c287a50f12010c0e0804505c20072022c013030a006c019c3e50fad00862328e570729002e009800900160084009800900361dac610801301f90086009800900361dac3248615098a01d43d2401b87fe03a406f80130a5a00840198481009a01743eb831b0ade0ff41fc800f0f9a0d041e1845d069203b4241839302aa006c3448289008901760098047022a0ff41fc805d0f4a1e6c77487a301da0b5c0e5801c809b0084009852d009900ce01080130a5a00cc026c0310012002a019c021002600cc16482cd003a018c3eb872f0fa900ce08a8e6b00dd00862968033090200840048031009a3b6c166824c809b14b40108009006201740198481009a018e17a896501ae0db407b8330809b076c3ea4021809a008400e404d809a018c0324033804200740198065802614b402e80310012078a02ec3fd020900ce2968063006600e4026800900620fe43e68341022a07a416c80b70efd013600983f9108500ce141802d084a15a409e83f90e6a0f42010c3fd07f200ac29681eb0026040c018816510861f340ed811505ae00e2009c0650066008402e83f9024e03a4009807d03822bcc07686b90cfe01340ef877f13da027409882a0809b0134420407d804203a41fc84c5002601742ca80990136105c21284df0b0a1e8a032c013098a01f4074802100ca1e6c0e580ec80fb01f40748013004201740e2834101a62bcc35d8637114e0a4466384810aae3a6416983f90efd01f6009805d004201f401c8425068229dc35f84c5005a03a401483f90f36201c236407d898a03a4009805d02fe034c3d14073898a1e8a032c3f9004100e61fc88408027004c1fe802080271314027802d100a1cc4010852d007200c42c787990026120414181c5114e18b431a86330d06223c32f85c110fe3bfc1fc80e9105e3afc6a7834907de284c2548b890546132c0eb81d9088a1074068806480271f2c01083f900260c2c4b081e7105e169c06581d508aa288a010c52d007200c402e80730042013c26287990ebe05d4021891c804300e4296803100ba00840398125084a25ec01c852d006200840398125098a00040a7874e80e702241fa808109020174296803900621314074808504be1d4c3e287cd00fa05d461080730692293c5058649036206fc32d8e83082502260408021007213140748089033a0fd416f8110811313140748081090214b401c803100420f3c02e8033010a022438687590ed22c0c2b48283005a18b44358639111e192437b821d176629744a6886904ae0d8c214841b06ca132c2668a130cca0a9415d4089804200cc02e852d007200c42628085010203a41fa80890a12017429680390062020424084c5010a2f7c57588a0811300cc24083cf011205d40198283008603342f884290836027c0538807038a054c45784e7079a0d4a053c349182e2cfa044c84108220d2424a4081810213140098137025100662d8801881031d4c010805d0a5a00e40188233010a04ec3ea4021804e14b401c803101021204053808906e6031c168803300ba05d407481cb00aa045c18580210b4d045e0dd87708113020424080a70112045c11789a0822f020424080a701120a2c02e40c78102120405384350111029e1698378811300e429680310102120402e84c5011200cc0e58085014e1d7c3be81750375029e00080268113031c77040818a5a00e40188081098a000c00080890f32000411c804e81130204262805d01d20fd409c8311014d020602e808107ea049c04480331146048a044c08107ea01742968039006213140748189010a097c3b8816f0ea61f143e68043038220946568325022e186417281d713ae02246398412825702a442d41258ed2000441b40818072020205dcebf09010086010812480c70714076405d80ba0a4c019802d0a5a00e401883ff07ee03a40318233000201544178731100a0714021834901022c4c0fd8129067e0d140eb81d90902229c75f82310c5a09ac341888f08261d7420e406381d20a4c01c83ff00ba00cc1fb87610ebe141c1e181c515e6020423786b080bb14b401c803107fe0174074829307ee00ac27d800101361d8202ec06307fe14b401c803100ba1da2031c3ff0a5a00e4018803d00bb0004149802a807300e4019815710ca02ec13d805d0b4638b4227812b00c604ba02ec54100b904ae0b380390066055c43280bb04f605c40b08971025610ec4814167898a05843c64165838203b20abc039006605942a08549128a)) (q (ReplayFast.packedGroup 6 0x143c0e589f280cb002c06f80831b9e090a026c00901be019400e808305ae13c4026810c80cb13c46c586b50db2350a02fc6f70d6a362a01cc013002a0ffc654805f00710186287837080bf2a6c1f1802f15a50166141856f08ba072c0ff801b030e0b6472f8333065e04cc17182450b3601dc699808b082e01a201fc00b153620fa017ce2b10810056009800b07fa0fe41ff88351bce38ac1a54013802a004c41c806110ae01640058021995204fa009c06110ae0164017880100421efc00a87a5005a20443a4803f001604fc1fe819707ea1dac42181750586004c1a482ed0d7e1a943698bfb080a0d4a01fc05f00b2018442b802f100221ac37b8c1f0c9218d4355801510221d240058175027e22845f98405075e094401f843c805f016400a87d70f4a011c3b5800b027e0ebc030885700421efc032801b005e1fb4043806110ae008420687be80cb103c09586a480c300543d287d7004201843b580470a31018601087bf00ca006c05487d7002a00843d2800b027e01643df82c5018a0182032c7d7002a00843d2800b027e01643df839f058a200202cc02100b218cc43f800b03c1016602c80150f4a1f5c01087bf01fa1374030c801028a1fb202cc05910ad005601087bf00ca0184035876b0016215413680011072006c40883db09e2112c00a897f0fd901ae010806506321462032c061003601ac032885680d7002c42a880105b212142c48aff088d019601087bf0016101a030c0210f7e018441c80b7107200843df81c500ca33343b54065801621541fc81b310850186030863310fe00843df81c5001627ac42a406180421efc61180a900bf0ff43b54059804205243df4033831e006a010c0b900421dac02c810303f1008601080b90f4a002c42a826303820a4c41c8cc307cd008606f800b10aa02e43d280331002074402f801b0042062442b405f8066200405c87a50016215402ec26303ba0832019c0df01721e9402e811300be00cc42b405f80160c3442a405d80360b5447d868a80b30ffc02c8ec500350166089800b00b2215c16b8a1105cd0166005885501f21bdc35a80b908ed01160058b26803701143be801b0eda002c3c28263038213c457f83ff149a1d32022c01b0eda002c3c2829307fa02bc3a64043838a05d41368043141500862768c7e8037065c00d8775001200843c4823307fa1d32010c01b0eea0084004878904661d343be800b0f0a0ebc654878707f20a6c3bf402180361dd4004878904660ffc3a6401b832e006c010800b0f0a13c4149877d146a1ac44478d21081100860058785003601843b9878905f601ac03d82930efe1df4278809a8037002c3c280610ee6006c3c382cd032e13c401080590f1100860058785075e0d4428783f506e21df200dc00b0f0a01843b984ed19521df43b88047032e0bd400d8789048223dc6a1401b80160fd406481a7055d004e43382c310ce225417680208017006c0058013008a1314464874e8017004c022800b006f1cbc00e400b8a5a002c018805d020a3b44022803700ca10b4296800b0062017408283f501d2004c00d877f08ba26f428b8d810eee1dfc02f877080cb011427d852d001600c402e810507ea004c01b85630af21bdc37d86b50d563124032815902d201bc13c8ed10ed901be199833105aa0b8c15f877e80cb14b4005803100ba04141fa8013006e23142ca405d808a004c01b856302d500de296800b00620174022803700b702c41a081cb09f6244c2ab8918806f0d0407484c5008a004c2b1852d001600c400e83f709f628d435c865f039200dc3b6847d144100de0218359062e0d2423e877e802714b400580310036004c3b580370526003c1a084c501d21e9402183f7038208944214037808a14b40058031006e0fd400784250026006c3b584c50f4a333400e84fb038231f404e80ab15de1e2201bc0130a5a002c018804500ca041426287a50fae00dc00e8ed100b61e2410f848080cb006c1ec405d85260412022c05d008a0802026c1af0396248400e404580ba01141fb852d001600c4032805d009a14b40058031008a0a4c00783f7003600f407484c5015605743cd405d809a14b40058031008a0a4c007801b00de0174001876880bb07ac666805d003901be026852d001600c40228293001e0fdc00d87d5007a02ac0e080ff0f990136296800b00620114149800f009a01bc3ea852d001600c4022806f003600f4666831680df07ac00d806f007a333400e847d07c901be00d87690f0e333423e801c809b03a402283f70a5a002c0188201009a019642080910f450136100852d001600c40228293001e0fdc00d803d098a1e6c3b6847d003a02c40ae4045808a0134032806f00e614b40058031020a0fd4262879b08ba1c543c980e90ab6006c1a4878d170e1214240876d05de0e9403a843b07be2e9c46984c9003a02a40e5804b131218b431a86830cbe0f041c8407586921174177856f0e2a1e4c2ad8903003a02a40e582830096055400f898907960f2431686350c6e024c31c86830cbe2cfc23582150782145415e839c80e70134039406f809a01cc262852d001600c4026806500de007416b8adb00ba1e32037c0b10a5a002c01881cb098a0d0457981e90d72120433f82751c521db2032c04d0036141a026c01b009a025a02ec11300360f9463a404d83d6) (ReplayFast.packedGroup 6 0x29c2408057003600fc03dc0a7090201cc14987cb0ad208a405a8316807f03041dc808f00e60a4c01f882e80af030400d800100ae01a6231832080af000400d80c1014e12041dc83ff010a0a4c3af803f816a007402b809480370a4c00d803f00560ffc02b8c75022500fe00e803f0f460ffc2298112807f007400d806900f600fc3cc407b89f6002c01a863310fe26fc41a83f7086601ec41f40698036007427d81cb06ce038200dc2930002006c14680c900c60c5a019c0c50901006e00e8001003600cc007401b803a006c005800100b6214c019c0330911006e00e8001013e036c070801b00d103861ff875e81b70ffc089409f87fe021200dc26309f6072c6cf8627044e081c05a810509010006149800d00aa006c1ff800107ee03843a98001022602142768197068228d410186b1013e1202035c1cb01b5006e00d87910042007400c806880370a4c006801b00aa00041ff80850002044c219897b036e1bda00dc3ff003601aa086c01900421e2a00dc3ff001a006c086829302490436006810d05260152086c0010219044e01e87688037006c01e810f00320072087c0cf0b11043612f81c118921aec32781cf064d042e07a80af0772030404840f5814a291c0c0409f813e0aa40ea80f4806700cc05380d1065d041605380d10581040e05380c28203006c48140fb86da03ea07fc0df0665018e052806281fb064c66c40f784ee01da073c1c301cd020e16b83fb07fe020a079c441002503c604f82aa80a70ea402940ed87fa20da058c0a5018502be05283308157016414f4095806603241994077817202bc03b4091814a031a041cbd111a5014e27e842b00a60cfc1c54075839602dc4af89ec80770364199400d8076015400580750f860ff41fa8b270672003203ac03b00aa0ff41fa85b30f85010606b8588807702543c880830f5600c400587ef038a02ac3ab80b101da1ffc1a0827f075e19641ae803b00822bd435d86b90c5619fc4f7809107f21fdc1e18e9907aa034c21184f100ea0e5c3ec40ed812a1e4404187ab04ca00c2058c0ab07fe1d5a055c0ab09e200c2055c083012a1eac3c881c5094a020c04a87910f560714058895c812b07ac01887c301561d5c04a80ed0ffe0ffc0cb83af053503b665483fe8157020c3d58031016202ac3fb852f032d02ae04187ab016202ac0788196815703b41f882ab013e02ac3ec40ed81061eac01880c7013e03143ec40ab81061eac06280308107020c66d409d99c633142c34083810600c42788341146a038c35d86b90fee18dc33f809d07ee2e0c1ee89ed1952155c20b87ff03da162204ec0830156027401883f719521ffc5e1829e81c713c451a86b90cbe0d041a4852f01da038c1ac40f1806213c451a86b10d6a223c36c8d211a862d92076c4f1077903a625882a881cf044c228401b888e006a072c17d0035037e0c5801a81b3061c00d40d78896006a069c2d300350346165801a819f0b6c00d40cd85b2006a064c2d5003502f605e801a8027168c00940c78b4e004a061c5a500250306230801281730c1400940af8606004a056c3130025029e17d8012814b0c04009409f8616004a036c26700d9026627880e481230f14111407d8c2e04fa00ac0d90029003e007805480e7002c033405581221fd2021c1bd110600d200cc0190012004c02a80010122010c3198035114e0dec00d40438012004c02a804300320004048814309be21fc52f404382ea0024009801900aa2f9c3238867037a00040488043089625fc0bb40438012004c02a801b015223d200cc09902ea010c004801300aa097c6108b4d00e601f432380ad013e0a1427f84eb09ea225404b80190137002c3a040438012002c429801300aa010c04cc0010526024204bc00b1019014608c811d00a20402031c0630551024e167801a8123013c0058835058a002c41a8d8b0d76186c0e583ff001620d400480130ebe329402a408f889a004a045c0a90162121400d4089887e006a043c1250ffd021600587668103219c052407d80e60c9c2aa8c8e80f702c41e1835514ad01d612f8e7e80e7043c452406f801604fa02cc0c30035008610b80210f32002c09f80590f2200240ad806f0f460b6c00d82930e2601b6036801280df002c09f80210f3201bc03984810ad23b746f2407380421e6403783ff001604fc15980c11a4603e40d7830680df0164035c791001202140094059801604fc16b87a309ea0b5400d80210f32002c09f83fd052637b43a74021801604fc02c87a309ea0084035879105aa0b241fb801b09021e6c21985690afe1bdc33d814d00d101ae000806987fe1d3a010c00b00b200843d14059801604fc16b82db0f22002400d800102b6004c3a783ff02de109c1d789bb13fe0b8c35485a50cba2a5a026c4250b0100fe0e5811a80730024005803f0ff9005600980150072002400587fd009a007401fc11f0036016442983f9007e0ffa02cc00b027e0b641fc883f07863a6a026c00b007200541e780dd0aea001c1ff4039802600e402683ff0012037c02c801d032e020c07882d7053e24840798bb903a50166009801500720134034805915fe0ffa02cc3ff07f2065c016800b0f360ebc1a083c308ba334c20b82c700b21202034c28d0a3101961f9801a809b0ffc0098039002a0f3c004804d0ade1204032801d09e2))) (q (q (ReplayFast.packedGroup 6 0xc4001801b0106001c0808002800f0004005813f0026001c2b1808c800f003c0058001001200c40018067051a006c00382d7009e0fd402b811106721d0a009c0030016000400480310192004c2ba80ab01b9004e01880c9051a006c0038041009d003e001800b07fa03740078575000d0046196833301be0e02002c0cd00c9000e002801d0002000c005806f001e02641fe80430109001600e817f00020024018801b019a000c020800e80070f3c00e800b000601f40424003807200061a58001000a004c0018017001600440f58b26802304fc00c8021002204843ea80a51b55004627887590e1a1da407c842d0df21bec32e86ab075e32a402984910a6a0044243802b0a1617ec1fa876080330084064801904ee0ee403b80e5065d0066064832d0666037c03b4017804a001400183890041000e002801d0006006400b8d8b0d6a1b6403f84810206142408440178016005a00cc003003a004c00280010032007c6c586bb0c6e00d4013401f801600743b38097013600d40b480a90c5a18d431985c310fe31c452f84df09fa3b6c2c28481082e0a3c0284019800a000c00e80cd0016161c03484df0162040c06a8eba800700740e5800300de13c400c81530f45006600e800300de362c35d8637000a002c009874f0396006403480cd059a007a00cc01d0162040c12e4003803a072c00980050002000c00c806f1b161aec35a86370dee03e464f8768803300740378489014e034408180c7065e0cb40a5824680070074009800506320004011800b027e00640018145003f02a401940199b161ae432f8151005a1ac444780290d7618dc34181cb00321f2c1fa87530f9a022c00f8349052e2fec0258a65050a0a1c2394023800a03340058069018602e403b83b901fd004e01280130042000400280230016013409f4023800a004c146800105ae018c01d804500460c5a022c8d5000900ee024832d07c20cba009c013004b07ac02240198396109c03a85571175004e00e800100de362c35c86b50cfe1bdc00980f9003227bc076401980de14b45938005003a01bc0098047004a120406280b70075004e6c586b50dee13c429680050002004c00c804d808e1f541fe8ca90f95004e0028013164d012605c80fb00ed00ee1fe87ca80331e8c1fe804d0f31005e0bf8852802b0334197401381b2033419780f700750016006801300020014039806d0e25004e00a80050026033c1a74013801a005400e8019004e002c1fe800d000a07ac09f80010026007200ac00500e60034002800109e2099c00a801700aa016414f8093090201243b487d50e26324c36a83f505c6223c42080e9066d015602a8ca9010d005e00a800d000202f41fe8055002e0a82024c5691be20a8200ac00d00020b1400e40139e020152002c0050f220004010801d058a01ba002c005001a004c0e0825f000205d400584010fa5004e002800105720032002c015010a0ff400280150002004c2ba80550016001a00ac00d002a0174000402399c6161c0738588802b00140098001002a033c2ba810f0b0e022406b870b000e015200ac005002614b4067809c802700340098001003a2f2402a802307fa0212009c00d00020074024808507fa007400280130b0a162426f80d30175004e02a80050002003402480850382105c04480570026161c069848102be229a009c0010e16160c03480c300260fe400a40498382097c2788d9f0c921b643138acb064e03bc084822d02c60eb411f847114961c3c3094023838a05bc13680bf11ba282c32386490c96193405180b30046219c49586151b3e197435584a9114a2dec6ac84ef066a0a1436784731dfe23bc68e823d08b6095a00ac0ad040900160028015021a1e4200dc00b10a5005600a80050ffe000412f81c1001611e44294015800a003409d8000800b001401080050f4605fc3c54005800a0034000800b10a601243894005800a000400a801b051a0f3c04284fb18ae297c2b486b500b6066a00dc015001a006c002405b8dee03e200dc001032a097c27d82130126284200ac17f0039001602a800500021e8c212800b0042007403786cb00be1602002c0550002001400e800b00b5001600d800d00aa000401681c5000a021c3a2880f0016214c136801509021044316863310d61a0c2e0887f0c9207dc5f684b3176608740ea82e306b60a9c1cc80cb020e115c4d540158016214c4078745038a00b409a801501e20aa442080cb03aa356430886130d06219c495834713560a4425286cf08ae11d2002c1c5084a099404b809b04be13ec4bd80810dfa191c3158005063e08dc113401b8002006c02a800b0042016e57f80dc80af002c3e9401b803a002c13887d28003000400d800b00f6019c02d82d7059a015c240405b81fa01dc02d407b800201ec058808f0552002c175407b8526000400d807b05ae0ffc01e8e730039023e000801b00f60b5c00e8001014a006c14983ff1ce600f202dc05b018501ee00d800b0b1203cc034c58719c6028201fcce51db5006e000801b021600fc3ea405b865e0cb40c18246807f006c000803f0122031c05384810ad20fdc149806900b601ec0e4882e80b701a405c83b907ee0a4c04a807b003a016c417406987fe1d4a02bc07f003900fe00d800101820ee401f80f5015d00fe01f801b00020304034403f8002) (ReplayFast.packedGroup 3 0xfd41d7892d032e1e4c38a879b08ba367c44286a70db21c142cd8d1d02da0b8c0ac80148017000c00e800b002220dc3d18469032e1ac4447800e8023000c00283f707fe00f46cc8011032e1e6403582208023072c0008009001a000c278852d094a03143588481111e3b6c166803f1a42135c07587cc80170074005801d0002000c00883af125a065c3cc8469127e27ba008c00100120034001801d09e203341d7892d032e1e643c684690d6a1b6429f82530021003e00080031a421c1a002c00100120014006400b800600041d7892d15a5001e001800109e2354a001c00b0006003c003829300e1003e00380010012)) (q (ReplayFast.packedGroup 2 0x4004800d001e065c1ff811307ee00ac071884101060012007c00b0042065c0008009001a002c010800f00060fd4715802f135a1a42007c00b0056000c0058021075e065c00184f100c20002005c001006e002c149801d0002000c00787a3075e24b40cb400f800200240068003001600740e5802d09e2) (q (ReplayFast.packedGroup 1 0x1403c8002800b0004001800b004200142b181970ab6001c44788cf005236bc57b8b7d025a05046f28e97037209a40e64005801e0a4c001800b0042) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2216566 : (runProg 6 (evenMask 217) (s2216566,get4 s2216566 0) p2216566).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h27 h28 h30 h36 h44 h50 h52 h58 h60 h64 h66 h73 h92 h113 h124 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u100 := (R u36 Z1818 36)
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
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2216566 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4078,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u116 Z1000 116),(R u108 (R Z2271 u100 100) 108),Z3469⟩,⟨(R u7 Z341 7),(R Z1231 u86 86),Z2439,Z3715⟩,⟨Z605,Z1586,Z2781,Z3881⟩,⟨Z790,(R u37 Z1910 37),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3973⟩⟩,⟨⟨⟨Z88,Z4123,Z88,Z88⟩,(R u22 Z1089 22),Z2336,Z3524⟩,⟨Z444,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u50 Z2560 50),Z3757⟩,⟨Z683,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2837,Z3907⟩,⟨(R Z833 u49 49),(R u101 (R u71 Z1997 71) 101),Z3237,Z3995⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4145,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u71 Z1158 71),Z2367,Z3612⟩,⟨Z482,(R (R Z1495 u89 89) u125 125),(R u124 (R u116 Z2678 116) 124),Z3787⟩,⟨(R u7 Z725 7),(R u50 (R u36 Z1726 36) 50),(R u116 Z2886 116),Z3931⟩,⟨(R u50 (R u22 Z877 22) 50),(R Z2059 u100 100),Z3335,(R Z4034 u27 27)⟩⟩,⟨⟨(R u7 Z315 7),(R u22 Z1194 22),Z2392,Z3660⟩,⟨Z547,(R Z1551 u86 86),(R u50 Z2754 50),Z3832⟩,⟨Z765,(R u37 Z1874 37),(R (R Z3024 u27 27) u60 60),Z3952⟩,⟨Z945,(R (R Z2168 u105 105) u122 122),Z3424,Z4056⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4089,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u22 Z1025 22),(R u37 Z2290 37),Z3500⟩,⟨Z360,(R u57 Z1253 57),(R Z2457 u44 44),Z3721⟩,⟨(R Z625 u5 5),Z1591,Z2806,Z3885⟩,⟨Z797,(R u37 Z1915 37),(R (R (R Z3207 u122 122) u125 125) u128 128),Z3979⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4129,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R u22 Z1100 22) u30 30),Z2343,Z3531⟩,⟨Z452,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3761⟩,⟨Z697,Z1634,Z2850,Z3913⟩,⟨(R u65 Z849 65),(R u36 Z2022 36),(R (R Z3262 u123 123) u128 128),Z4018⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4151,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,(R u71 Z1167 71),Z2372,Z3616⟩,⟨(R (R Z490 u66 66) u73 73),Z1527,Z2700,Z3801⟩,⟨(R u71 Z739 71),(R u36 Z1773 36),(R u116 Z2898 116),Z3937⟩,⟨(R u22 Z881 22),(R u57 Z2076 57),Z3357,(R Z4040 u27 27)⟩⟩,⟨⟨(R u71 Z320 71),(R u22 Z1198 22),Z2406,Z3666⟩,⟨(R Z568 u44 44),Z1557,(R u50 (R u22 Z2760 22) 50),Z3855⟩,⟨Z771,(R u101 Z1889 101),(R u57 Z3112 57),Z3958⟩,⟨Z966,(R Z2191 u44 44),Z3432,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4101,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1041,(R u101 Z2311 101),Z3508⟩,⟨Z386,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2461 u44 44) u64 64),Z3735⟩,⟨(R (R Z651 u69 69) u73 73),Z1597,Z2813,Z3897⟩,⟨Z801,(R u101 Z1939 101),Z3229,Z3984⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4133,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1135 7),Z2347,Z3566⟩,⟨Z456,(R (R Z1393 u89 89) u123 123),Z2613,Z3775⟩,⟨Z704,(R (R Z1657 u92 92) u128 128),Z2863,Z3921⟩,⟨(R u22 Z865 22),(R u36 Z2029 36),Z3321,Z4024⟩⟩,⟨⟨⟨(R u22 Z264 22),Z4161,(R u22 Z264 22),(R u22 Z264 22)⟩,(R u71 Z1175 71),Z2377,Z3620⟩,⟨Z506,Z1533,(R Z2722 u49 49),Z3824⟩,⟨(R u71 Z746 71),(R u36 Z1822 36),(R u57 Z2922 57),Z3942⟩,⟨Z892,Z2126,Z3382,(R Z4045 u27 27)⟩⟩,⟨⟨(R u71 Z330 71),Z1202,Z2414,Z3689⟩,⟨(R (R Z572 u28 28) u44 44),Z1569,(R u50 (R u22 Z2766 22) 50),Z3873⟩,⟨Z775,(R u101 Z1896 101),(R u57 Z3123 57),(R Z3963 u27 27)⟩,⟨Z976,(R u108 Z2203 108),Z3437,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4117,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1067,Z2330,Z3514⟩,⟨(R u1 Z398 1),(R (R (R Z1314 u28 28) u30 30) u58 58),(R u121 (R u113 Z2525 113) 121),Z3752⟩,⟨(R Z675 u30 30),Z1606,Z2829,Z3903⟩,⟨Z811,(R u37 (R u7 Z1971 7) 37),(R Z3233 u64 64),Z3990⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4139,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u7 Z1145 7),Z2359,Z3589⟩,⟨Z460,(R Z1471 u30 30),(R (R Z2618 u49 49) u52 52),Z3782⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1677 1) 37),(R Z2882 u52 52),Z3925⟩,⟨(R u50 (R u22 Z871 22) 50),Z2051,Z3327,Z4029⟩⟩,⟨⟨(R u7 Z304 7),Z1187,Z2385,Z3653⟩,⟨Z529,Z1542,(R u113 (R u101 Z2738 101) 113),Z3828⟩,⟨Z758,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3946⟩,⟨Z924,(R (R Z2141 u44 44) u58 58),Z3388,Z4050⟩⟩,⟨⟨Z334,Z1226,Z2427,Z3708⟩,⟨(R u108 Z585 108),Z1582,(R u50 Z2770 50),Z3877⟩,⟨Z779,(R u37 Z1906 37),(R (R Z3179 u58 58) u64 64),Z3969⟩,⟨(R Z993 u52 52),(R u124 (R u108 Z2259 108) 124),Z3452,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4082,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u116 Z1009 116),Z2276,Z3472⟩,⟨(R u7 Z342 7),(R u57 Z1242 57),Z2444,Z3716⟩,⟨Z609,Z1588,Z2793,Z3882⟩,⟨Z794,(R u37 Z1911 37),Z3204,Z3975⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4124,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u22 Z1095 22),Z2340,Z3527⟩,⟨Z446,(R (R Z1339 u89 89) u122 122),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3758⟩,⟨Z685,(R (R Z1630 u30 30) u64 64),Z2841,Z3908⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z1999 71) 101),(R (R (R Z3258 u123 123) u125 125) u128 128),Z3997⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4146,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u71 Z1161 71),Z2369,Z3613⟩,⟨Z485,(R (R Z1496 u89 89) u125 125),(R u124 (R u116 Z2682 116) 124),Z3789⟩,⟨Z728,(R u36 Z1727 36),Z2888,Z3932⟩,⟨Z878,(R u57 Z2067 57),Z3337,(R Z4035 u27 27)⟩⟩,⟨⟨(R u7 Z316 7),(R u22 Z1195 22),Z2394,Z3661⟩,⟨Z548,Z1553,Z2755,Z3833⟩,⟨Z768,(R u37 Z1879 37),(R u57 Z3106 57),Z3953⟩,⟨Z948,Z2170,Z3425,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4093,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u22 Z1028 22),(R u37 Z2294 37),Z3501⟩,⟨(R u71 Z363 71),(R u57 Z1254 57),(R (R Z2458 u44 44) u64 64),Z3722⟩,⟨Z628,Z1592,Z2807,Z3886⟩,⟨Z798,Z1931,(R (R Z3208 u125 125) u128 128),Z3981⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4130,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R u22 Z1101 22) u30 30),Z2344,Z3534⟩,⟨Z453,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3762⟩,⟨Z700,(R Z1653 u92 92),Z2855,Z3918⟩,⟨(R u113 (R u65 Z853 65) 113),(R u36 Z2023 36),(R (R Z3263 u123 123) u125 125),Z4019⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z4152,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,(R u71 Z1171 71),Z2374,Z3617⟩,⟨Z493,Z1529,(R u37 Z2703 37),Z3803⟩,⟨(R u71 Z740 71),Z1791,(R Z2909 u128 128),Z3938⟩,⟨(R u50 (R u22 Z882 22) 50),(R u57 Z2080 57),Z3372,(R Z4041 u27 27)⟩⟩,⟨⟨(R u71 Z321 71),Z1199,Z2407,Z3668⟩,⟨(R (R Z569 u28 28) u44 44),Z1562,(R u22 Z2762 22),Z3861⟩,⟨Z772,(R u101 Z1891 101),(R u57 Z3116 57),Z3959⟩,⟨Z970,(R Z2193 u44 44),Z3433,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4114,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1049 u5 5),(R u101 Z2317 101),Z3509⟩,⟨(R u1 Z389 1),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u108 Z2462 108),Z3739⟩,⟨Z652,Z1598,Z2815,Z3898⟩,⟨Z804,Z1957,Z3230,Z3985⟩⟩,⟨⟨⟨Z141,Z4135,Z141,Z141⟩,(R u7 Z1137 7),Z2348,Z3568⟩,⟨Z457,Z1447,Z2614,Z3776⟩,⟨Z705,(R (R Z1658 u92 92) u128 128),Z2869,Z3922⟩,⟨Z866,(R u36 Z2030 36),Z3322,Z4025⟩⟩,⟨⟨⟨(R u22 Z267 22),Z4163,(R u22 Z267 22),(R u22 Z267 22)⟩,Z1182,Z2380,Z3647⟩,⟨(R Z514 u27 27),Z1536,(R u101 Z2729 101),Z3825⟩,⟨(R u71 Z748 71),(R u36 Z1825 36),(R u57 Z2924 57),(R Z3943 u27 27)⟩,⟨(R (R (R Z913 u66 66) u86 86) u114 114),Z2135,Z3384,(R Z4046 u27 27)⟩⟩,⟨⟨(R u71 Z331 71),Z1213,Z2418,Z3701⟩,⟨(R u108 Z576 108),(R Z1579 u27 27),Z2767,Z3874⟩,⟨Z776,(R u101 Z1901 101),(R u57 Z3124 57),Z3964⟩,⟨Z982,(R (R Z2222 u105 105) u123 123),Z3439,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4118,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1072 u69 69) u86 86),Z2332,Z3515⟩,⟨(R u1 Z405 1),(R (R Z1335 u89 89) u92 92),(R u121 (R u113 Z2529 113) 121),Z3753⟩,⟨(R Z677 u30 30),Z1614,Z2830,Z3904⟩,⟨(R u1 Z814 1),(R u37 (R u7 Z1973 7) 37),(R Z3234 u64 64),Z3991⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4140,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u7 Z1146 7),Z2361,Z3596⟩,⟨Z461,(R Z1472 u30 30),(R Z2620 u49 49),Z3783⟩,⟨(R u7 Z716 7),Z1712,(R Z2883 u64 64),Z3926⟩,⟨(R u50 Z873 50),Z2052,Z3328,Z4030⟩⟩,⟨⟨(R u7 Z305 7),Z1189,Z2386,Z3654⟩,⟨Z538,Z1545,(R u101 Z2742 101),Z3829⟩,⟨Z761,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u57 Z3010 57),Z3949⟩,⟨(R Z938 u27 27),(R Z2142 u58 58),Z3390,Z4051⟩⟩,⟨⟨(R u7 Z335 7),Z1228,Z2430,Z3710⟩,⟨(R Z593 u92 92),Z1583,(R u50 (R u22 Z2771 22) 50),Z3878⟩,⟨Z780,(R u37 Z1907 37),(R (R (R Z3180 u30 30) u58 58) u64 64),Z3970⟩,⟨(R (R Z994 u28 28) u52 52),(R u124 (R u108 Z2261 108) 124),Z3456,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4085,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1017 u92 92),(R u37 Z2278 37),Z3477⟩,⟨(R u7 Z343 7),(R u57 Z1244 57),Z2450,Z3718⟩,⟨Z615,Z1589,(R (R Z2802 u86 86) u114 114),Z3883⟩,⟨Z795,(R u37 Z1912 37),(R (R (R Z3205 u122 122) u125 125) u128 128),Z3976⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4125,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R u22 Z1097 22) u30 30),Z2341,Z3528⟩,⟨Z450,Z1384,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3759⟩,⟨Z688,(R (R Z1631 u28 28) u64 64),Z2843,Z3909⟩,⟨(R u65 Z843 65),(R u101 (R u71 Z2000 71) 101),(R (R (R Z3259 u123 123) u125 125) u128 128),Z3998⟩⟩,⟨⟨⟨Z162,Z4148,Z162,Z162⟩,(R u71 Z1163 71),Z2370,Z3614⟩,⟨(R (R Z487 u66 66) u73 73),(R (R Z1498 u89 89) u125 125),(R u124 (R u116 Z2691 116) 124),Z3791⟩,⟨(R u71 Z733 71),(R u50 (R u36 Z1728 36) 50),(R u116 Z2891 116),Z3935⟩,⟨(R u50 Z879 50),(R u57 Z2070 57),Z3338,(R Z4036 u27 27)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u22 Z1196 22),Z2395,Z3663⟩,⟨Z551,Z1555,(R u22 Z2757 22),Z3840⟩,⟨Z769,(R u37 Z1880 37),(R u57 Z3110 57),Z3955⟩,⟨Z952,Z2188,Z3427,Z4058⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4095,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R u22 Z1030 22),Z2299,Z3505⟩,⟨(R u71 Z367 71),Z1288,(R Z2459 u64 64),Z3724⟩,⟨Z635,Z1594,Z2808,Z3895⟩,⟨Z799,(R u101 Z1933 101),(R (R Z3209 u122 122) u125 125),(R Z3982 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4131,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R u22 Z1102 22) u30 30),Z2345,Z3563⟩,⟨Z454,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3763⟩,⟨Z701,(R (R Z1654 u92 92) u128 128),Z2859,Z3919⟩,⟨(R u113 (R u65 Z856 65) 113),Z2025,Z3318,Z4020⟩⟩,⟨⟨⟨Z247,Z4158,Z247,Z247⟩,(R u71 Z1172 71),Z2375,Z3618⟩,⟨Z497,Z1530,(R u37 Z2710 37),Z3820⟩,⟨(R u71 Z742 71),(R (R Z1814 u97 97) u100 100),(R u57 Z2919 57),Z3939⟩,⟨(R u50 (R u22 Z883 22) 50),Z2086,Z3373,(R Z4042 u27 27)⟩⟩,⟨⟨(R u71 Z322 71),Z1200,Z2408,Z3670⟩,⟨(R (R Z570 u28 28) u44 44),Z1563,(R u50 Z2764 50),Z3866⟩,⟨Z773,(R u101 Z1892 101),(R u57 Z3117 57),Z3960⟩,⟨Z971,(R Z2194 u44 44),Z3434,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4115,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1060,(R (R Z2325 u105 105) u125 125),Z3510⟩,⟨(R u1 Z392 1),(R (R Z1312 u28 28) u58 58),(R u108 Z2468 108),Z3746⟩,⟨Z665,Z1600,Z2817,Z3899⟩,⟨Z807,Z1958,Z3231,Z3988⟩⟩,⟨⟨⟨Z152,Z4136,Z152,Z152⟩,(R u7 Z1139 7),Z2353,Z3569⟩,⟨Z458,(R Z1469 u30 30),(R (R Z2615 u49 49) u52 52),Z3778⟩,⟨(R u7 Z707 7),(R u37 (R u1 Z1666 1) 37),(R (R Z2880 u52 52) u64 64),Z3923⟩,⟨(R u50 Z868 50),Z2031,Z3323,Z4026⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4164,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u22 Z1184 22),Z2382,Z3651⟩,⟨(R Z519 u27 27),Z1538,(R u113 (R u101 Z2732 101) 113),Z3826⟩,⟨(R u71 Z749 71),(R u36 Z1831 36),(R u57 Z2925 57),Z3944⟩,⟨Z917,(R (R Z2138 u44 44) u58 58),Z3385,(R Z4048 u27 27)⟩⟩,⟨⟨(R u71 Z332 71),Z1217,Z2420,Z3703⟩,⟨Z577,Z1580,(R u22 Z2768 22),Z3875⟩,⟨Z777,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3158,Z3965⟩,⟨(R Z991 u28 28),(R u124 (R u108 Z2252 108) 124),Z3443,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4119,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u22 Z1080 22),Z2333,Z3519⟩,⟨Z440,(R (R (R Z1336 u89 89) u92 92) u122 122),(R u121 (R u113 Z2532 113) 121),Z3754⟩,⟨(R Z678 u30 30),(R (R Z1627 u28 28) u30 30),Z2832,(R Z3905 u27 27)⟩,⟨(R u1 Z817 1),(R u37 (R u7 Z1974 7) 37),(R Z3235 u64 64),Z3992⟩⟩,⟨⟨⟨Z158,Z4142,Z158,Z158⟩,(R u7 Z1148 7),Z2362,Z3609⟩,⟨Z478,Z1473,(R u116 (R u113 Z2624 113) 116),Z3784⟩,⟨(R u7 Z722 7),(R u36 Z1723 36),(R (R Z2884 u52 52) u64 64),Z3929⟩,⟨(R u22 Z875 22),Z2053,Z3331,Z4032⟩⟩,⟨⟨(R u7 Z306 7),Z1191,Z2388,Z3656⟩,⟨(R Z541 u73 73),(R Z1547 u86 86),(R u113 (R u101 Z2745 101) 113),Z3830⟩,⟨Z762,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u57 Z3011 57),Z3950⟩,⟨(R Z942 u27 27),(R (R Z2143 u44 44) u58 58),Z3397,Z4054⟩⟩,⟨⟨(R u7 Z339 7),(R Z1229 u86 86),Z2435,Z3712⟩,⟨Z599,Z1584,(R u50 (R u22 Z2772 22) 50),Z3879⟩,⟨Z787,(R u37 Z1908 37),(R (R (R Z3181 u30 30) u58 58) u64 64),Z3971⟩,⟨(R (R Z995 u28 28) u52 52),(R u124 (R u108 Z2265 108) 124),Z3458,Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4087,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1023,(R u37 Z2285 37),Z3486⟩,⟨(R u7 Z344 7),(R u57 Z1245 57),(R (R Z2456 u44 44) u64 64),Z3719⟩,⟨(R Z621 u5 5),Z1590,(R (R Z2804 u86 86) u114 114),Z3884⟩,⟨Z796,(R u37 Z1913 37),(R (R (R Z3206 u122 122) u125 125) u128 128),Z3978⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4128,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R u22 Z1098 22) u30 30),Z2342,Z3530⟩,⟨Z451,(R (R Z1388 u89 89) u92 92),(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3760⟩,⟨Z690,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2847,Z3910⟩,⟨(R u113 (R u65 Z847 65) 113),Z2011,(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4017 u27 27)⟩⟩,⟨⟨⟨Z184,Z4149,Z184,Z184⟩,(R u71 Z1165 71),Z2371,Z3615⟩,⟨(R (R Z488 u66 66) u73 73),(R (R Z1499 u89 89) u125 125),(R u116 (R (R Z2696 u100 100) u114 114) 116),Z3792⟩,⟨(R u71 Z736 71),(R u50 Z1732 50),(R u116 Z2892 116),Z3936⟩,⟨(R u50 Z880 50),(R u57 Z2074 57),Z3339,(R Z4039 u27 27)⟩⟩,⟨⟨(R u71 Z319 71),(R u22 Z1197 22),Z2401,Z3665⟩,⟨(R Z567 u28 28),Z1556,(R u50 Z2758 50),Z3854⟩,⟨Z770,(R u37 (R Z1888 u5 5) 37),(R u57 Z3111 57),Z3956⟩,⟨Z958,Z2190,Z3430,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4099,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u22 Z1032 22),(R u101 Z2304 101),Z3506⟩,⟨(R u71 Z368 71),Z1296,(R (R Z2460 u44 44) u64 64),Z3733⟩,⟨(R (R Z647 u69 69) u73 73),Z1595,Z2811,Z3896⟩,⟨Z800,(R u101 Z1938 101),Z3211,Z3983⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4132,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1132 7),Z2346,Z3564⟩,⟨Z455,(R (R Z1392 u92 92) u123 123),Z2594,Z3764⟩,⟨Z702,(R (R Z1655 u92 92) u128 128),Z2862,Z3920⟩,⟨Z864,(R u36 Z2028 36),Z3319,Z4023⟩⟩,⟨⟨⟨(R u22 Z261 22),Z4160,(R u22 Z261 22),(R u22 Z261 22)⟩,(R u71 Z1174 71),Z2376,Z3619⟩,⟨Z500,Z1532,(R u37 Z2716 37),Z3823⟩,⟨(R u71 Z745 71),(R u36 Z1819 36),(R u57 Z2921 57),Z3940⟩,⟨(R u50 Z884 50),Z2117,Z3380,(R Z4043 u27 27)⟩⟩,⟨⟨(R u71 Z327 71),Z1201,Z2411,Z3675⟩,⟨(R (R Z571 u28 28) u44 44),Z1568,(R u50 Z2765 50),Z3868⟩,⟨Z774,(R u101 Z1895 101),(R u57 Z3118 57),Z3962⟩,⟨Z973,(R Z2195 u44 44),Z3436,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4116,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1064,Z2329,Z3512⟩,⟨(R u1 Z395 1),(R (R Z1313 u30 30) u58 58),(R Z2485 u128 128),Z3750⟩,⟨Z670,Z1603,Z2824,Z3900⟩,⟨Z810,(R u37 (R u7 Z1962 7) 37),(R Z3232 u64 64),Z3989⟩⟩,⟨⟨⟨Z155,Z4138,Z155,Z155⟩,(R u7 Z1143 7),Z2358,Z3570⟩,⟨Z459,(R Z1470 u30 30),(R (R Z2616 u49 49) u52 52),Z3780⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1672 1) 37),(R (R Z2881 u52 52) u64 64),Z3924⟩,⟨(R u22 Z869 22),Z2035,Z3324,Z4027⟩⟩,⟨⟨⟨Z288,Z4167,Z288,Z288⟩,(R u22 Z1186 22),Z2383,Z3652⟩,⟨Z525,Z1539,(R u101 Z2736 101),Z3827⟩,⟨(R u71 Z751 71),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u57 Z2928 57),Z3945⟩,⟨Z921,(R (R Z2140 u44 44) u58 58),Z3386,(R Z4049 u27 27)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1225,Z2424,Z3707⟩,⟨(R u108 Z579 108),Z1581,(R u22 Z2769 22),Z3876⟩,⟨Z778,Z1905,Z3166,Z3966⟩,⟨(R (R Z992 u28 28) u52 52),(R u124 (R u108 Z2255 108) 124),Z3446,Z4071⟩⟩⟩,⟨⟨⟨⟨Z61,Z4122,Z61,Z61⟩,(R u22 Z1088 22),Z2335,Z3521⟩,⟨Z443,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3756⟩,⟨Z679,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2834,(R Z3906 u27 27)⟩,⟨(R u1 Z825 1),(R u101 (R u71 Z1988 71) 101),(R Z3236 u64 64),Z3994⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4143,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u7 Z1149 7),Z2365,Z3610⟩,⟨Z479,Z1476,(R u116 Z2627 116),Z3786⟩,⟨(R u7 Z723 7),(R u50 (R u36 Z1724 36) 50),(R (R Z2885 u52 52) u64 64),Z3930⟩,⟨(R u22 Z876 22),Z2057,Z3333,Z4033⟩⟩,⟨⟨(R u7 Z311 7),(R u22 Z1193 22),Z2389,Z3658⟩,⟨Z546,(R Z1550 u86 86),Z2753,Z3831⟩,⟨Z764,(R u37 Z1873 37),(R u57 Z3013 57),Z3951⟩,⟨(R Z943 u27 27),(R u108 Z2156 108),Z3417,Z4055⟩⟩,⟨⟨(R u7 Z340 7),(R Z1230 u86 86),Z2437,Z3713⟩,⟨Z602,Z1585,(R u22 Z2773 22),Z3880⟩,⟨Z788,(R u37 Z1909 37),(R (R Z3183 u30 30) u58 58),Z3972⟩,⟨(R (R Z996 u28 28) u52 52),(R u124 (R u108 Z2268 108) 124),Z3463,Z4077⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2216566 ok2216566)
