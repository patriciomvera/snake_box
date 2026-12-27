import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2376014 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12214919222) (lf 286725) (lf 286725)) (lf 15235113123) (lf 9445602263833815416992) (lf 1728691)) (node (node (lf 42334217805837) (lf 102266124582956) (lf 42334217805837) (lf 42334217805837)) (lf 102815948431523) (lf 6107603027) (lf 141304358887647)) (node (node (lf 117108525670547) (lf 138552693194836) (lf 117108525670547) (lf 117108525670547)) (lf 3959873587) (lf 6241820701) (lf 3227943)) (node (lf 121506840682651) (lf 103916399599773) (lf 15638257833) (lf 3539285))) (node (node (node (lf 1089541) (lf 1884295) (lf 1089541) (lf 1089541)) (lf 11611185285) (lf 13758931077) (lf 8389615723)) (node (node (lf 1433745) (lf 13893025846) (lf 1433745) (lf 1433745)) (lf 103915728511147) (lf 1531274456545656852) (lf 3252619)) (node (lf 84023517438318590189256710) (lf 34638307581975) (lf 1135028616763637916) (lf 3457327)) (node (lf 12819112095) (lf 35738356211759) (lf 8389501035) (lf 3490145))) (node (node (node (lf 11074183301) (lf 10201251864) (lf 11074183301) (lf 11074183301)) (lf 6715398561535624495238) (lf 876611) (lf 16846250171)) (node (node (lf 1543675923) (lf 12885450816) (lf 1543675923) (lf 1543675923)) (lf 4228243499) (lf 52232641372183) (lf 3326221)) (node (lf 119307280507029) (lf 12953526455) (lf 23623073824) (lf 3244351)) (node (lf 2214830105) (lf 106115691405471) (lf 8523735147) (lf 3539313))) (node (node (node (lf 1677795333) (lf 138548935098396) (lf 1677795333) (lf 1677795333)) (lf 128104447402121) (lf 15906480325) (lf 139104127525053)) (node (node (lf 1220629) (lf 1884355) (lf 1220629) (lf 1220629)) (lf 8781505959783715651750) (lf 16846135515) (lf 3408153)) (node (lf 10404369013426501148690) (lf 94905178124557991190806554) (lf 129757943185604) (lf 3375433)) (node (lf 864779649745649816) (lf 9371806279240076607646) (lf 24696963176) (lf 3359103)))) (node (node (node (node (lf 548899) (lf 12886007872) (lf 548899) (lf 548899)) (lf 3020202019) (lf 680003) (lf 7986667575)) (node (node (lf 95117487743109) (lf 11543371820) (lf 95117487743109) (lf 95117487743109)) (lf 129205167055019) (lf 6107586579) (lf 1153061709118423230)) (node (node (lf 117108525670533) (lf 17046683734) (lf 117108525670533) (lf 117108525670533)) (lf 12282388627) (lf 68725718556749) (lf 3457321)) (node (lf 8117288054694580748428) (lf 139101174472877) (lf 7449960547) (lf 3490135))) (node (node (node (lf 4630585349) (lf 17046757502) (lf 4630585349) (lf 4630585349)) (lf 30239724216359) (lf 12027664488512300269574) (lf 8523833435)) (node (node (lf 927837191354318982) (lf 138550679928886) (lf 927837191354318982) (lf 927837191354318982)) (lf 95119232770189) (lf 121510330785989) (lf 3318163)) (node (lf 100615985488019) (lf 11437512780695877238806) (lf 8523604059) (lf 3473717)) (node (lf 14966579355) (lf 69823350956063) (lf 8389500973) (lf 3342691))) (node (node (node (lf 1105927) (lf 92369446043676) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 1925325) (lf 1711436586065690716)) (node (node (lf 1812127763) (lf 116561118134336) (lf 1812127763) (lf 1812127763)) (lf 7449600047) (lf 12618104419007622332438) (lf 3260687)) (node (lf 6789122479188201341064) (lf 106115288604825) (lf 1925347) (lf 3375425)) (node (lf 35736342700049) (lf 140200686117047) (lf 140203773485287) (lf 3252619))) (node (node (node (lf 2751602697) (lf 102265856147496) (lf 2751602697) (lf 2751602697)) (lf 8560118005452542083208) (lf 15906480269) (lf 1139548160517701820)) (node (node (lf 5704425491) (lf 17047249022) (lf 5704425491) (lf 5704425491)) (lf 106114751766697) (lf 14698569883) (lf 3522841)) (node (lf 120407060603027) (lf 105015911211163) (lf 129757942939812) (lf 3490121)) (node (lf 1335331) (lf 175926223028256) (lf 974931) (lf 3473791)))) (node (node (node (node (lf 1335429) (lf 647175) (lf 1335429) (lf 1335429)) (lf 3020201989) (lf 1728707) (lf 15638143161)) (node (node (lf 112710479093893) (lf 15436447788) (lf 112710479093893) (lf 112710479093893)) (lf 1053944579064422562) (lf 981901281160872082) (lf 141304359002305)) (node (lf 954848893111279748) (lf 3422855189) (lf 121510733455517) (lf 3244331)) (node (lf 8117414157133615890572) (lf 1135012671898730668) (lf 109412288176133265261609002) (lf 3211615))) (node (node (node (lf 2483200005) (lf 100065759117336) (lf 2483200005) (lf 2483200005)) (lf 96218610196643) (lf 7047012361) (lf 114248139091603012690067514)) (node (node (lf 1224996691971768328) (lf 13087752250) (lf 1224996691971768328) (lf 1224996691971768328)) (lf 130303739076749) (lf 121510599237781) (lf 3449251)) (node (lf 1253401) (lf 7010591510958326464662) (lf 105785658223678075989245982) (lf 3408183)) (node (lf 1318945) (lf 69823216705583) (lf 15906726061) (lf 3285391))) (node (node (node (lf 581639) (lf 105563585773596) (lf 581639) (lf 581639)) (lf 1333122667058085924) (lf 1053962173398220994) (lf 1711436586065690716)) (node (node (lf 12013707411) (lf 139650862661696) (lf 12013707411) (lf 12013707411)) (lf 12819243183) (lf 1794139) (lf 3358995)) (node (lf 7969822190145161576584) (lf 864792845495894168) (lf 15772442787) (lf 3506497)) (node (lf 88521357631641) (lf 105015911309471) (lf 1076488969238724782) (lf 3277179))) (node (node (node (lf 92919001325701) (lf 11274936360) (lf 92919001325701) (lf 92919001325701)) (lf 32438747504683) (lf 909391) (lf 69826975096895)) (node (node (lf 46730922074117) (lf 1884239) (lf 46730922074117) (lf 46730922074117)) (lf 797232803100295312) (lf 6241869909) (lf 3326235)) (node (lf 981886983952621714) (lf 9224227824150620029098) (lf 1071984270166999206) (lf 3244363)) (node (lf 2886000675) (lf 141300197744829) (lf 811059) (lf 10201653272)))) (node (node (node (node (lf 1335443) (lf 14228185172) (lf 1335443) (lf 1335443)) (lf 11611185315) (lf 5704818693) (lf 15571026104)) (node (node (lf 385055) (lf 105565330604086) (lf 385055) (lf 385055)) (lf 1351139264859291684) (lf 1531274456545771588) (lf 3162371)) (node (lf 47832447000599) (lf 169328146415636) (lf 139103053717661) (lf 3391789)) (node (lf 4228112407) (lf 35738356244535) (lf 16846282987) (lf 3375457))) (node (node (node (lf 13221568645) (lf 13087473688) (lf 13221568645) (lf 13221568645)) (lf 127005338443943) (lf 180326886834184) (lf 16980598971)) (node (node (lf 14026940553) (lf 12482953274) (lf 14026940553) (lf 14026940553)) (lf 8707709976289488486540) (lf 972894631594852500) (lf 3383707)) (node (lf 1261025489527685140) (lf 855785096552431766) (lf 23623090268) (lf 3522871)) (node (lf 2214846489) (lf 96114251527134608588390430) (lf 15906480301) (lf 3441009))) (node (node (node (lf 1630343) (lf 13892812828) (lf 1630343) (lf 1630343)) (lf 101716168335525) (lf 7315628109) (lf 139105067180221)) (node (node (lf 14161207443) (lf 14228676692) (lf 14161207443) (lf 14161207443)) (lf 16040452267) (lf 6107586587) (lf 3227927)) (node (lf 32437539397651) (lf 11585104751532957909034) (lf 15906660517) (lf 3227973)) (node (lf 106113677893785) (lf 140200551833775) (lf 202317522370664) (lf 3441021))) (node (node (node (lf 1155085) (lf 15436415016) (lf 1155085) (lf 1155085)) (lf 58827831861283) (lf 1958095) (lf 14093884496544902398014)) (node (node (lf 5704425477) (lf 17046683727) (lf 5704425477) (lf 5704425477)) (lf 450611) (lf 51133398294557) (lf 3178789)) (node (lf 10478164980977407000588) (lf 9224227823600260169882) (lf 1908841) (lf 3391829)) (node (lf 12013838499) (lf 9445602264933595545776) (lf 2056403) (lf 11275395112))))) (node (node (node (node (node (lf 548869) (lf 12482723847) (lf 548869) (lf 548869)) (lf 8338730055520019054755) (lf 1597507) (lf 137454121795762)) (node (node (lf 9887797112474236461060) (lf 105564659515436) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 129204227498147) (lf 5704933395) (lf 141304358887615)) (node (node (lf 86321931657349) (lf 139652204838996) (lf 86321931657349) (lf 86321931657349)) (lf 3691405331) (lf 8389369933) (lf 3309863)) (node (lf 121508719763613) (lf 139100906021037) (lf 1908905) (lf 3359063))) (node (node (node (lf 872488965) (lf 16912449543) (lf 872488965) (lf 872488965)) (lf 774711505958748292) (lf 14295801989) (lf 8389615707)) (node (node (lf 1302663) (lf 116560447045686) (lf 1302663) (lf 1302663)) (lf 97318390292621) (lf 121510599237843) (lf 3260675)) (node (lf 84023517546408279781031942) (lf 11437260579116744491030) (lf 1135028616360984732) (lf 3375413)) (node (lf 14966595743) (lf 35738356211743) (lf 7315742765) (lf 3514795))) (node (node (node (lf 13221666949) (lf 15436283928) (lf 13221666949) (lf 13221666949)) (lf 8486285992611741450374) (lf 12175328519692063703106) (lf 16846119099)) (node (node (lf 1812111379) (lf 13087801408) (lf 1812111379) (lf 1812111379)) (lf 7449468971) (lf 65427317907479) (lf 3162383)) (node (lf 119307817394327) (lf 101717107875993) (lf 1859683) (lf 3277119)) (node (lf 35736342732817) (lf 140200686117051) (lf 7449960495) (lf 3359091))) (node (node (node (lf 2751537157) (lf 139648446742556) (lf 2751537157) (lf 2751537157)) (lf 128104447385737) (lf 13758931085) (lf 1153060609606910172)) (node (node (lf 1677893651) (lf 16912449603) (lf 1677893651) (lf 1677893651)) (lf 97318524526761) (lf 14832853147) (lf 3424537)) (node (lf 87421711769747) (lf 105016045559987) (lf 129757943185572) (lf 3408201)) (node (lf 864779649745649808) (lf 1581121) (lf 24696946792) (lf 3383707)))) (node (node (node (node (lf 9518817198302440767492) (lf 1597447) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3020234789) (lf 811075) (lf 17248887001)) (node (node (lf 95118293082253) (lf 13892943916) (lf 95118293082253) (lf 95118293082253)) (lf 129205167022243) (lf 14698586323) (lf 1153061708313116862)) (node (node (lf 702645114753925252) (lf 16913318012) (lf 702645114753925252) (lf 702645114753925252)) (lf 12550824099) (lf 68725718556701) (lf 3506473)) (node (lf 8117414157133615939732) (lf 139101174472861) (lf 8255299691) (lf 3539287))) (node (node (node (lf 1409392645) (lf 85772107743256) (lf 1409392645) (lf 1409392645)) (lf 30239724199971) (lf 113263053914246) (lf 8523833403)) (node (node (lf 1187857) (lf 139650191573046) (lf 1187857) (lf 1187857)) (lf 130303739125925) (lf 121510330785941) (lf 3326211)) (node (lf 711652314142883974) (lf 11437512784544503480342) (lf 8523604055) (lf 3506485)) (node (lf 12819095703) (lf 34638576148527) (lf 7315497005) (lf 3391851))) (node (node (node (lf 73735) (lf 94568469331996) (lf 73735) (lf 73735)) (lf 22542605918217) (lf 1794243) (lf 208915598884972)) (node (node (lf 82814444134824463330082835) (lf 12885606464) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11142328850567594852390) (lf 12618104422856248573974) (lf 3293455)) (node (lf 7969714099905612644488) (lf 12953526441) (lf 1859747) (lf 3408193)) (node (lf 2214797329) (lf 140200686117039) (lf 140203773485231) (lf 3449251))) (node (node (node (lf 2751668233) (lf 105564391079976) (lf 2751668233) (lf 2751668233)) (lf 8560118009301034123400) (lf 8707854109071898083468) (lf 1153060608667254972)) (node (node (lf 1946361877) (lf 14227767375) (lf 1946361877) (lf 1946361877)) (lf 97318390276241) (lf 16846119067) (lf 3195163)) (node (lf 120409073885339) (lf 102816351084699) (lf 131407277777063) (lf 3539273)) (node (lf 2617548835) (lf 175926223028256) (lf 974899) (lf 3506559)))) (node (node (node (node (lf 1597573) (lf 1105999) (lf 1597573) (lf 1597573)) (lf 10773096719422698307588) (lf 1859779) (lf 17181769944)) (node (node (lf 112711552966797) (lf 138550008840236) (lf 112711552966797) (lf 112711552966797)) (lf 1417261) (lf 1744981) (lf 17249067201)) (node (lf 1237015) (lf 169328146415636) (lf 139103053766813) (lf 3260715)) (node (lf 1302559) (lf 1135011022429847708) (lf 16040960235) (lf 3244383))) (node (node (node (lf 4630814725) (lf 102264782405656) (lf 4630814725) (lf 4630814725)) (lf 100616656707747) (lf 180326886850628) (lf 17114833147)) (node (node (lf 9731940489) (lf 12482895930) (lf 9731940489) (lf 9731940489)) (lf 6936768500368374268044) (lf 119311307415701) (lf 3482023)) (node (lf 18143619768341) (lf 855785096552530086) (lf 122610177917086) (lf 3424567)) (node (lf 35736342749213) (lf 69823216705567) (lf 139104127639725) (lf 3309935))) (node (node (node (lf 1122439) (lf 10469531676) (lf 1122439) (lf 1122439)) (lf 10920940888539839889416) (lf 1679437) (lf 208915598770268)) (node (node (lf 14161191059) (lf 647235) (lf 14161191059) (lf 14161191059)) (lf 16040468655) (lf 6376104027) (lf 3178773)) (node (lf 7969822190145161560200) (lf 1531963) (lf 15906709731) (lf 3522881)) (node (lf 106113677910173) (lf 140200551866551) (lf 1144045712696787118) (lf 3375485))) (node (node (node (lf 92919001391241) (lf 13892911144) (lf 92919001391241) (lf 92919001391241)) (lf 32438613270563) (lf 1712335) (lf 69826438225983)) (node (node (lf 5704458261) (lf 1884367) (lf 5704458261) (lf 5704458261)) (lf 864788446912544912) (lf 8389369947) (lf 3391773)) (node (lf 1286173) (lf 9224227824150620029082) (lf 1044962122311188646) (lf 3260747)) (node (lf 6644129827) (lf 106115557171361) (lf 679987) (lf 10469212167)))) (node (node (node (node (lf 1597587) (lf 704519) (lf 1597587) (lf 1597587)) (lf 95119098552453) (lf 11953868503918561476612) (lf 140753059381432)) (node (node (lf 9961593105864873607174) (lf 12214362166) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1351139264859291660) (lf 1531274456545771540) (lf 3187075)) (node (lf 47832446984211) (lf 169328146415636) (lf 139103053652125) (lf 3440941)) (node (lf 6375596055) (lf 35738356244527) (lf 16040943787) (lf 3408225))) (node (node (node (lf 10000375941) (lf 10201194520) (lf 10000375941) (lf 10000375941)) (lf 127005875314855) (lf 647245) (lf 17114816747)) (node (node (lf 11879587985) (lf 15436562490) (lf 11879587985) (lf 11879587985)) (lf 8707709974640019669132) (lf 990909030104334484) (lf 3178765)) (node (lf 1261021641035644936) (lf 855784546461073558) (lf 193520355475488) (lf 3359035)) (node (lf 4362346527) (lf 96114251522628260181950494) (lf 139104127393965) (lf 3457393))) (node (node (node (lf 1122313) (lf 116558702215196) (lf 1122313) (lf 1122313)) (lf 92919941079177) (lf 14832771277) (lf 141304224653533)) (node (node (lf 12013756563) (lf 704579) (lf 12013756563) (lf 12013756563)) (lf 12819226791) (lf 104576584825608357357961242) (lf 3277079)) (node (lf 50031738724379) (lf 11585104751532957909018) (lf 15906709701) (lf 3342661)) (node (lf 106113677893777) (lf 140200551833759) (lf 202317522370664) (lf 3473789))) (node (node (node (lf 24740957921293) (lf 138549740404776) (lf 24740957921293) (lf 24740957921293)) (lf 10994736874783114616866) (lf 14027440332) (lf 14093884496544365527102)) (node (node (lf 83418980732527781374738436) (lf 17047347326) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 483379) (lf 68725718605853) (lf 3227941)) (node (lf 10478164982626875768844) (lf 106115557187757) (lf 860201) (lf 3424597)) (node (lf 11476983971) (lf 9445602264933595545760) (lf 2056371) (lf 11543085063))))) (node (node (node (node (node (lf 286727) (lf 12483354682) (lf 286727) (lf 286727)) (lf 1351717) (lf 565315) (lf 8523800663)) (node (node (lf 9887797121271134789636) (lf 11543273516) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 129205167038635) (lf 6107619411) (lf 1153061709118554334)) (node (node (lf 117108525703317) (lf 1884246) (lf 117108525703317) (lf 117108525703317)) (lf 12550856883) (lf 6241755165) (lf 3408169)) (node (lf 121506572181645) (lf 139100906021021) (lf 7449976939) (lf 3424599))) (node (node (node (lf 1409359877) (lf 16912539772) (lf 1409359877) (lf 1409359877)) (lf 1368103) (lf 954875284410613892) (lf 8389615675)) (node (node (lf 1433735) (lf 12214517814) (lf 1433735) (lf 1433735)) (lf 130304007577771) (lf 119311307530437) (lf 3285391)) (node (lf 100615582834835) (lf 11437512784544503578662) (lf 1826911) (lf 3391797)) (node (lf 10671579287) (lf 69823350956087) (lf 68726792478765) (lf 3539297))) (node (node (node (lf 13221798021) (lf 138548666662936) (lf 13221798021) (lf 13221798021)) (lf 8486322024707362447494) (lf 1679555) (lf 9372081034554964132026)) (node (node (lf 3422724115) (lf 12885549120) (lf 3422724115) (lf 3422724115)) (lf 4228243495) (lf 12618104422856248672326) (lf 3211535)) (node (lf 119307280507017) (lf 12416639145) (lf 1594332548849745954) (lf 3309887)) (node (lf 2214830097) (lf 106115691372719) (lf 8523735087) (lf 3391859))) (node (node (node (lf 22541666230281) (lf 94569274638376) (lf 22541666230281) (lf 22541666230281)) (lf 6789194545579406164104) (lf 15906611405) (lf 1153060609606910140)) (node (node (lf 46730922074131) (lf 16913031292) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783085) (lf 14967070931) (lf 3473689)) (node (lf 102815008792731) (lf 103916399648923) (lf 127558517031076) (lf 3424585)) (node (lf 864779649745617040) (lf 175926223028256) (lf 1007735) (lf 3408255)))) (node (node (node (node (lf 1106053) (lf 1105987) (lf 1106053) (lf 1106053)) (lf 24741763391493) (lf 1614019) (lf 17248886969)) (node (node (lf 112710479126669) (lf 116559775957036) (lf 112710479126669) (lf 112710479126669)) (lf 1053937981860438178) (lf 14295916691) (lf 1148555359906676926)) (node (node (lf 954848893111279762) (lf 17047535742) (lf 954848893111279762) (lf 954848893111279762)) (lf 12550824083) (lf 68725718491165) (lf 3522857)) (node (lf 8117414157133615939724) (lf 139100905906333) (lf 7449960491) (lf 3359067))) (node (node (node (lf 2483134469) (lf 92369177608216) (lf 2483134469) (lf 2483134469)) (lf 10846892702916925472774) (lf 7047012421) (lf 8255266875)) (node (node (lf 2214731789) (lf 105565599039546) (lf 2214731789) (lf 2214731789)) (lf 103915460059277) (lf 117112149942421) (lf 3350935)) (node (lf 819742003801809030) (lf 105015777091763) (lf 6376054815) (lf 3522869)) (node (lf 14966579351) (lf 34638576148511) (lf 68726792233005) (lf 3539307))) (node (node (node (lf 188423) (lf 100066027552796) (lf 188423) (lf 188423)) (lf 57727112241189) (lf 1925315) (lf 208915598884956)) (node (node (lf 10134659219) (lf 15436611648) (lf 10134659219) (lf 10134659219)) (lf 11879702699) (lf 14564368537) (lf 3326223)) (node (lf 7969822190145161576596) (lf 12953526425) (lf 15772475619) (lf 3440961)) (node (lf 4362346521) (lf 140200686117023) (lf 140203773452463) (lf 3187075))) (node (node (node (lf 84122371432581) (lf 11274838056) (lf 84122371432581) (lf 84122371432581)) (lf 8560118009301034107016) (lf 647239) (lf 2089087)) (node (node (lf 46731190542357) (lf 14228774996) (lf 46731190542357) (lf 46731190542357)) (lf 106114751766673) (lf 9224371956933029675162) (lf 3244315)) (node (lf 120409073868947) (lf 138001260044443) (lf 131407143526567) (lf 3162443)) (node (lf 2885984291) (lf 21475368992) (lf 1007699) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 1695879) (lf 1204359) (lf 1204359)) (lf 95119098552483) (lf 1613893) (lf 17181769912)) (node (node (lf 918828891648401540) (lf 139649520484396) (lf 918828891648401540) (lf 918828891648401540)) (lf 59926403915789) (lf 51132995624981) (lf 17249050817)) (node (lf 30238247673875) (lf 20669939748) (lf 139103053717709) (lf 3309867)) (node (lf 2214846491) (lf 1135012671898615964) (lf 16846266603) (lf 3318163))) (node (node (node (lf 10000343173) (lf 105563317338136) (lf 10000343173) (lf 10000343173)) (lf 127004935774371) (lf 180324605132808) (lf 16980599019)) (node (node (lf 10805715085) (lf 13893058618) (lf 10805715085) (lf 10805715085)) (lf 8707709976289488486564) (lf 990910679573217476) (lf 3514795)) (node (lf 13745439023113) (lf 855785096552530070) (lf 139652943691934) (lf 3473719)) (node (lf 2214846493) (lf 69823216672815) (lf 16980484301) (lf 3375473))) (node (node (node (lf 1237127) (lf 13087506460) (lf 1237127) (lf 1237127)) (lf 1333122667058085896) (lf 6241755205) (lf 141304224768237)) (node (node (lf 10403111059) (lf 1597519) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 8255168603) (lf 3227925)) (node (lf 1269787) (lf 34638576050203) (lf 15638225093) (lf 3547567)) (node (lf 106113677910169) (lf 140200551866543) (lf 1144045712428351662) (lf 3391869))) (node (node (node (lf 684626317392527492) (lf 116559507521576) (lf 684626317392527492) (lf 684626317392527492)) (lf 58826892337187) (lf 1695943) (lf 14093884496544902529118)) (node (node (lf 1946329093) (lf 16912449615) (lf 1946329093) (lf 1946329093)) (lf 864788446912512144) (lf 6241869853) (lf 3490077)) (node (lf 18143888236557) (lf 9224227824150619963546) (lf 1071984270166769830) (lf 3342667)) (node (lf 11208532131) (lf 141300197630113) (lf 13651140118577370775602) (lf 10470088732)))) (node (node (node (node (lf 1597603) (lf 1106006) (lf 1597603) (lf 1597603)) (lf 11611218085) (lf 14295867589) (lf 2056315)) (node (node (lf 1187975) (lf 13087719478) (lf 1187975) (lf 1187975)) (lf 1351139264859242508) (lf 1531270608053633044) (lf 3195139)) (node (lf 47832447049751) (lf 20669825044) (lf 1135028616763703500) (lf 3457325)) (node (lf 6375858207) (lf 35738356244511) (lf 9224444023324234498218) (lf 3440993))) (node (node (node (lf 11074117765) (lf 13892780056) (lf 11074117765) (lf 11074117765)) (lf 127005875298467) (lf 630851) (lf 17114816731)) (node (node (lf 7674638256168252833928) (lf 138550948364346) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488437388) (lf 990910679573102740) (lf 3195149)) (node (lf 1261025489527685128) (lf 106115288719529) (lf 193520355475488) (lf 3391803)) (node (lf 18143888220177) (lf 106115691405495) (lf 1135037413930401964) (lf 3482023))) (node (node (node (lf 13745036271621) (lf 10469687324) (lf 13745036271621) (lf 13745036271621)) (lf 101716705222823) (lf 15906513101) (lf 141304224653501)) (node (node (lf 14161240211) (lf 1597526) (lf 14161240211) (lf 14161240211)) (lf 16040452263) (lf 14967087323) (lf 3293463)) (node (lf 10404224882845128286226) (lf 11585104751532957843482) (lf 15906709669) (lf 3227975)) (node (lf 106113677861009) (lf 9371810785588751483038) (lf 202317522370664) (lf 3506557))) (node (node (node (lf 24740957888517) (lf 139649252048936) (lf 24740957888517) (lf 24740957888517)) (lf 10994736881380318601250) (lf 1728595) (lf 14093884494345342271550)) (node (node (lf 86321931657363) (lf 14227783764) (lf 86321931657363) (lf 86321931657363)) (lf 417827) (lf 6241820749) (lf 3309861)) (node (lf 88521223397525) (lf 106115557187741) (lf 1908967) (lf 3473749)) (node (lf 12013854883) (lf 9445602264933595480224) (lf 1859795) (lf 11543830572))))) (node (node (node (node (node (lf 286739) (lf 12885426183) (lf 286739) (lf 286739)) (lf 2751766563) (lf 581699) (lf 8523800631)) (node (node (lf 86321394720901) (lf 13087637548) (lf 86321394720901) (lf 86321394720901)) (lf 102816082649251) (lf 5839151123) (lf 1153061709118554302)) (node (node (lf 117108257235077) (lf 16912449622) (lf 117108257235077) (lf 117108257235077)) (lf 12282388643) (lf 8389369885) (lf 3424553)) (node (lf 6936696433977169445004) (lf 106115557073053) (lf 7315742763) (lf 3473751))) (node (node (node (lf 2483101701) (lf 17046683655) (lf 2483101701) (lf 2483101701)) (lf 30239321546787) (lf 1630279) (lf 8523833451)) (node (node (lf 1433759) (lf 15436529718) (lf 1433759) (lf 1433759)) (lf 103915460059301) (lf 119311307530389) (lf 3293443)) (node (lf 100615985504407) (lf 11437512784544503578646) (lf 6376087639) (lf 3424565)) (node (lf 12819095707) (lf 69823350956079) (lf 8389501005) (lf 3228003))) (node (node (node (lf 7231862348606289805445) (lf 139648178307096) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8486322024707295297670) (lf 1794253) (lf 2072701)) (node (node (lf 5570207763) (lf 13893107776) (lf 5570207763) (lf 5570207763)) (lf 7449468967) (lf 12618104422856248672278) (lf 3244303)) (node (lf 119309428007061) (lf 12416639129) (lf 1892579) (lf 3350935)) (node (lf 4362346525) (lf 106115691372703) (lf 13503584176538449985582) (lf 3539315))) (node (node (node (lf 1677860873) (lf 100066832859176) (lf 1677860873) (lf 1677860873)) (lf 8560118009301034123428) (lf 14832738445) (lf 1153060609606779068)) (node (node (lf 1946329107) (lf 17046683715) (lf 1946329107) (lf 1946329107)) (lf 106114751783081) (lf 14967070875) (lf 3490073)) (node (lf 102814874558611) (lf 105015911276699) (lf 129757540286628) (lf 3457353)) (node (lf 864779649611399312) (lf 21475369022) (lf 974947) (lf 3441023)))) (node (node (node (node (lf 1204357) (lf 1597575) (lf 1204357) (lf 1204357)) (lf 2751766533) (lf 1630403) (lf 17248755897)) (node (node (lf 95118293049477) (lf 11543429164) (lf 95118293049477) (lf 95118293049477)) (lf 1053944578930204834) (lf 14698569875) (lf 17249067261)) (node (node (lf 954846693886673028) (lf 139654889193596) (lf 954846693886673028) (lf 954846693886673028)) (lf 837769598262853778) (lf 139103053766869) (lf 3195179)) (node (lf 8117414155484147122316) (lf 864795044787617948) (lf 7181459499) (lf 3490139))) (node (node (node (lf 4630618117) (lf 94568200896536) (lf 4630618117) (lf 4630618117)) (lf 10846928735012479320070) (lf 4765294601) (lf 8255135803)) (node (node (lf 2214731785) (lf 12482797626) (lf 2214731785) (lf 2214731785)) (lf 130304812916909) (lf 121510599237829) (lf 3416479)) (node (lf 819742003734659206) (lf 101717107957927) (lf 8523603999) (lf 3359031)) (node (lf 14966841503) (lf 69823216705591) (lf 16980484331) (lf 3211631))) (node (node (node (lf 319495) (lf 102265050841116) (lf 319495) (lf 319495)) (lf 1333088032240467976) (lf 1925339) (lf 1711436586065690716)) (node (node (lf 10403094675) (lf 138551351017536) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 14564360344) (lf 3457297)) (node (lf 7969822186296669536392) (lf 12416524441) (lf 15504007331) (lf 3473729)) (node (lf 4362346513) (lf 105015911309487) (lf 1144045712696983758) (lf 3219847))) (node (node (node (lf 92918464454789) (lf 13087604776) (lf 92918464454789) (lf 92918464454789)) (lf 1400875) (lf 778319) (lf 69826975227967)) (node (node (lf 1677893637) (lf 704591) (lf 1677893637) (lf 1677893637)) (lf 106114751733905) (lf 1810525) (lf 3277083)) (node (lf 981871590655615122) (lf 7010609527555859234970) (lf 1071984270166999238) (lf 3195211)) (node (lf 6644080675) (lf 106115691421857) (lf 1007667) (lf 10200743943)))) (node (node (node (node (lf 1335431) (lf 14227767303) (lf 1335431) (lf 1335431)) (lf 11342749859) (lf 5704884293) (lf 17181638840)) (node (node (lf 253969) (lf 102266795671606) (lf 253969) (lf 253969)) (lf 1351104630041640972) (lf 51132995510293) (lf 141304291885248)) (node (lf 30238650343447) (lf 20669939732) (lf 121510330736797) (lf 3375405)) (node (lf 4228128799) (lf 1564735) (lf 15906726059) (lf 3342687))) (node (node (node (lf 11074084997) (lf 10201096216) (lf 11074084997) (lf 11074084997)) (lf 100617059377319) (lf 180326886850568) (lf 16980599003)) (node (node (lf 11879456905) (lf 116560715481146) (lf 11879456905) (lf 11879456905)) (lf 8707655931444491223180) (lf 990910679573217428) (lf 3547567)) (node (lf 18143619768329) (lf 828762948696850582) (lf 6376103969) (lf 3506487)) (node (lf 35736342749209) (lf 69823216672799) (lf 16980484269) (lf 3408241))) (node (node (node (lf 1368199) (lf 10469629980) (lf 1368199) (lf 1368199)) (lf 1333122667058069512) (lf 5167947789) (lf 141304224768189)) (node (node (lf 12013723795) (lf 14227767363) (lf 12013723795) (lf 12013723795)) (lf 12819226795) (lf 6376087579) (lf 3211543)) (node (lf 32437673631771) (lf 11584834533905444192282) (lf 15906660549) (lf 3178821)) (node (lf 88521223381137) (lf 140200551866527) (lf 7449976937) (lf 3416479))) (node (node (node (lf 756683911430455428) (lf 11274993704) (lf 756683911430455428) (lf 756683911430455428)) (lf 58827831877675) (lf 1827023) (lf 14093884496544902529086)) (node (node (lf 5704491029) (lf 16913129596) (lf 5704491029) (lf 5704491029)) (lf 1466419) (lf 68725718605909) (lf 3522845)) (node (lf 10478164982626875818004) (lf 9224218816401005428890) (lf 1071983720075411622) (lf 3375445)) (node (lf 11476967587) (lf 7121298999747529801888) (lf 2056419) (lf 11274616839)))) (node (node (node (node (lf 873787397950718084) (lf 1884167) (lf 873787397950718084) (lf 873787397950718084)) (lf 11342749829) (lf 117111747289221) (lf 8523849851)) (node (node (lf 1302673) (lf 12214460470) (lf 1302673) (lf 1302673)) (lf 97318390292645) (lf 12544200348022960848916) (lf 3227907)) (node (lf 84022336846697872777953286) (lf 1499191) (lf 1135028616763703452) (lf 3522861)) (node (lf 10805829783) (lf 69823350956091) (lf 1941613) (lf 3473761))) (node (node (node (lf 13221601413) (lf 116558433779736) (lf 13221601413) (lf 13221601413)) (lf 127005875364007) (lf 876621) (lf 17114816699)) (node (node (lf 1204243) (lf 139650460008506) (lf 1204243) (lf 1204243)) (lf 3154468903) (lf 65427317907527) (lf 3244301)) (node (lf 1261025489527668744) (lf 106115288719513) (lf 23623090208) (lf 3522875)) (node (lf 35736342732825) (lf 106115691405487) (lf 1957999) (lf 3506545))) (node (node (node (lf 22541666164741) (lf 15436316700) (lf 22541666164741) (lf 22541666164741)) (lf 101716168335497) (lf 14832738501) (lf 141304224522429)) (node (node (lf 7748434236364146507923) (lf 1884227) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040583343) (lf 14832853203) (lf 3375385)) (node (lf 10404368998033204142098) (lf 11585104749883086422042) (lf 15637979301) (lf 3342663)) (node (lf 725166411895472272) (lf 9371810785588483047582) (lf 24696963180) (lf 3539325))) (node (node (node (lf 42334217674757) (lf 100067101294636) (lf 42334217674757) (lf 42334217674757)) (lf 102816082665643) (lf 5839167571) (lf 141304358985967)) (node (node (lf 117108257235091) (lf 15436775508) (lf 117108257235091) (lf 117108257235091)) (lf 417811) (lf 8389369941) (lf 3211559)) (node (lf 88521223397517) (lf 139101174472891) (lf 15638257833) (lf 3490133)) (node (lf 15235080355) (lf 9445602264933327044768) (lf 1859763) (lf 12214255623))))))
set_option maxRecDepth 524288 in
private def p2376014 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12ec0e08863020206341a88171013e029c0d382f107f929d604982ba8d671acc3844a7384760cca498c93104ad1c1e3e5870694e303b45344a6f930a1502535c25707d624c6498870694bf073421c83eb14bb24c43b247718ee2110a52cc1cd00d6095c09f87090f7a1b9232bca5f0cad245629b81388e4b03cc35ac1cd02711abe48a838b0cd5195e52e86330c7222fc17d88e911f6279c31a83150e461c9435c86af0e761c143a58a6f10c6245435a80e101e6211c52c865711a1296634a8a528caf18cc47488fb13ce17dc52c887d0b06195a52cc6390c6622fc2fd8a590af20f9c12883970732089445583470665296631988e911f6279c2fb86578ac2118c32b81b107d9195e31988e90c6a23ec48a8639117e18740c881890cae055430a835b068e0e6445546b58c6618e445f82fb14ba0c54538872b0d6a1dfc52c8a6b093929c62be890c94df18cc31c88bf05f62974536c31501ee1cac35a877f0a02126c535c47f121129a60e08a6694c710542504a5d8c6618e445f82fb11d223ec4f3861d0bee08142b185670b06118c22f887d0416225453088d114c60c5c39187250d721abc39d874b14ba29944314a6780d604fa532c1c707d9298e07080f701e6218c423838d05760af40c882cd03ae0bd2530c3890d2a19aa52fc63311d223ec2da89e694bb0e3404982bb04de0d7c1f681550362063252dc343066929662fb84150ac1295e2bf856294ab03cc24e4a538716076433584690321294611983328ee710742b346a588861a943b94a4f81260af2148c2d503f60a42526c7a30dcd0f9619b833302260e5c09c83e5149724c43714a498b7e109c2bb4a4787060a1415d4a4585f6253a521ca23043e09a42b1856508c200e42124a418af610da51fc5a9128318941cc864b12820f9a51ec04d009e0ca24bbc5ef0bd625da51dc5bf10be28e62be8570926f0be449b4a37926a0f9a51ac37106de190c0d2816e946707344c3864a946303cc18e47838fc61e0a517c305077a0dca516c4650b2e11423a1c09b07761b243d887429457160c10f82689453068c05d80a88da7002c07d86990f9a1b4a513c2210432007a512c5f9096a18d431b841d08a1288e10f84230ac9288609380a8943f081418a4a1d874a0f9a50dc48b09691f863f087e30e45286649987d2942f16643014a158a921582509c10709711db605d82d301511a6e34d876d0885284617d8314941f1f3c34e4a0d8c3e192a505c2fb0636252432541e78f961f620f0c1e1013e079a33ec47f098d19ee33e85e50cf528263158358940f17ac2f78678940b1f643bdc7cb0ef5280e30383af064d28062f7864c93ff27ec05489fd82ca0f441b949fb84fe27ea3b7c76f088527ee1e783708deb1ad437a49f98d1e199a4fbc3d507ae02a24fac28106ed0f061df83c093e714ac33c49d586e60ddc0d089d493e30e1433349ef87a60cd24f6c237079e0cc22c3c297053a161c13e49eb8c66199a4f4c5fd096d279e31a863708a10f361e583cd0151279627f854093c71a5430a49e1877a0cd24efc23701512776347861293b7087413649d992b20c6a4ebc30d0616007a4eac2d70151274e2a3856093a316dc2b146f38fae1bca4e7c3ed139b269418e49cb8e4a1abc4be49c988c2117c33149c78c66198a4e2c63f06f1270e312864c93830a744d7864a937f08cc1838336937b1a5430b49bb87921a1a4dcc6b50e550f061e080a8936f08dc1e28338936b1e8c3ee49b385a2068405449b18d661ca237bc6b70ded26be3ed871d8f7a1c724d6c2e7015126ae1e183728dbb122c25b46a98d521b72358c6b10f3926a6332866b0c6a249a4bfc47f09391bae3e786ea8e331f5c38c477992fe1de24d3c5b70cc9269648c874a8e1f1f3c38748d991b2007a4d1c5fd0969268640c88ed0151267e24680de916322c4402801e8e271bbc3d8871292ef25dc1f3499d8afa184a4cdc9730f3126661d78678932f04e44cac72f0fc61b7a4c9c09b08861b143e7876e93230ccc19b81ab0255263e3a983ec931b17f425285649317146433349898afa18524c3c94107d924de1d2893707cd26163a887a18f461e824c1c4cd0c31260629d87d58faa25fe3eb879a92fb1d2c1f6497b927e1eda4bcc9730f6925de33b896192c21f8239cc6b70e7125d62c1856292e71f8c3f049718c72180a4b7c1bf07d925962fb86350c6e25924b6c5190cd125ae3f387338f961cca4b2c65512ca11424b4c7e712cf1f2c3c24965883a15824b1c48b0c0525863f187488e5b1adc396495f8276257639287d70dc1256e2cf864a8f8717d432687c30fc61f4a4acc9470e55255e07f848d096d25563e185f492a7022c15e46cd8ebe1ab604d86ad0d992546283853a929f082c18a494d83f6091a4a5c1cd07d1252648f87d8928f1ad43bf494585f60c5a4a1c3e912831d2c49fc7d70fa924f61a3893b899a185a49cc48f0c0524de19289358e9224ce3f1872e92631f2c3a6492f82f605dc03e892d82b2055c495c00b01361a743e786c48d43002c34fc6a10d3d24a617c83168ea71adc3a949278a1e1454228492587920f4c1c749238fae1de2490c00b08861a7c3e48770923f1ac4393491d8c4a192a48dc16b06ed24663eb8724922f0e041b482b8889b113400f49158a26146c2284913823a14b41d184c70be60c9a488c5050a81) (q (ReplayFast.packedGroup 6 0x7600e84508027004c228401b8036114200fc8e5003d1ec641c801e8f5b227400f47ab9186007a3d4c8dd003d1e9e470801e8f47215400f479591d2007a3c7c86f003d1e36443801e8edf235400f47479016007a225c44b003d103e207801e8807100c00f44118822007a222c445003d1036206801e8827104c00f46ab8e8e1aaa378c7470de11b063a386c081371e5404d400b8f2a002a351c7b10d4515163e485448e031f2438046fb8f921bea36cc7c90db11b563e486d48ebb1f243ae47558f9e1dba34ec7cf0d391af63e786bc8d871f34361470d8eaa1c3238fc7550e3d1d963e587648da31f5c36846cf8fae1b3a39ec7d70e791b1e3d186c68f131e8c3c447698f461da2165c7bd059502c63de80b08ecf1ef43dd47218f7a1d9a26dc7e309b5032e3f180ca8c631f4431845f58f8e17d2368c7c50be916463d685908d9f1eac2c845458f4e1512365c7a90a89136e3c684da8d8f1e3c26d42cb8e420b2a065c6d1019502c636780b081371b2c04d46c38d86026a353c6c70135002e353800a8d471a8c00546ab8d56002a4ebc44b13ad277e1a189de94b315ec52c4a87809a2a1a521c013148524de303893693ff0c144ff49138c12244a529c51b14a5291e1828334936b0ef44da4a298b66291a4fdc30513f527b618289ec94070c04501422f809e08ba08fc04d023d08b6027822c8a8b102c2a245c788e2171a298c46f0a61106e202841a885301442144123809a048a090c04d02411db61e98b0e88f711e43b6442588ee28a203bc40d0849014e029807680eb014c03a447388e611ea095c055025504be02a812e825b0154096494d85aa2532122c0570489090e02b82428ba311e42e8424180ae0902123c057048d124620884908b9f11e42e745d388f2174a2eac4790ba914ce23b85328a6b11dc29a442b881e10aa55ec2d915792c56545864c962711fc08c84c686eb0dd404d4a0f8016283c36b4b118b7e1a32587c63f0d192c3617f82fd041e1a82585c11911711a7634e800a961301bc1324b0781c2062a4d9c5250d191cfe3aa873e8e771f8c39d46f9817626ca34cc00b04261a643e686f892ab1f8c4aa4b0582be0d7a581c22506512c06074892a95ff0a041b84afd8c820dc257dc41509312be614182028d3f057c005869f0dd90da61b482b295ef17ec3444af589c2137434449b193620c5a579c46508ce0ae2393c94906390cc639380a9060a015402b83308e4f22d43934af1860a0e045764aef860a2bb6320828506e12bae32085930d0d2ba60fe860295cf05bc1b94ae58b7e15da571c21d0ad12b862e4868695bf16fc2f046c98c3e19321bac7b10d910dbe1ba85fb06dd2b76232851c93af138c56d8187011e275a56dc4e109c60dca56cc8bf0a5622e256bc08b030d2b5620a856895a711fc24d49df866a0ccc09389de83cf187c0f34ad183b2147a567c11306712b361e383c501512b2e02b80590ae92b2617c894e935b0bbc4d64ac78d161a2423c85fb0b320ccc11d85d087b70f641ed80a8958b01cc05e4ac388fe232a54fc7d9153d26d6182837d06e51dfe3bf89b50ca52b0632685ed0931132623f84c88a47151c2b7451f8a46111c28f4abf8bd617a45564727900a02a20f3c72703ce193255ec59b05192aee10f856295730bec18d4ab78c3e19e255ac08b03ae0642559c7cd0d32002a3acc7c90eb12ac611d85710d060cca3c2c54f0c050cb62fd832d0d0d1ac63588784945b17e420886670cca137c51649b7867a26da557c9090c1222aa556c3171557256424d4aa98ea60fa2553c625154b141c326477581d62a62221c77508852a8e0798a9895431a5c30b4a9f8b3e194a54ec13d1537292c1f64a99827e2a5e4ae8316952b0be41944a938a3212da548c33504be0cea502ca8d140a1932547c641145d2a3627f849a94ff016c53f4a8b8bda126a544c2f906292a1e08b811512552a1617c8318950701ac21c4a81863226c62f9849a8e1326c43844a7f844a095253ec64b14ef25ec2f14a25846626424f3c1190c120c9a4d4c5830ac9259617682e50151249e0e085408dc71b8c3e5879d0a811ba63e586e28dcf1abc31988fb0c6a23a432b8903124e25943058a248d6f1adc37446af8c661abc43e858314ed1b16362809a8d5f18cc32b890311d223ec4f3841d0c6623a447d8657120626a442386af0c6a249c31c88bf0bf212ec03586e694f724643b149b992ba04fa373c0e1027e1b9c17d89b9062d29de31989090c2a26a442386af0c7222fc1a2834b11562344397c3010732046430483270d731cbc35c874907d126a63198657120626a44688a27869a24ea4d4c3e30c6623ec31a88e90cae240c49389e7105218e42fc85f70b6a10744d484bb0ace041407f8a27071d1abe319865712061abc4238a7712751abe31986350c6e18e447488fb13ce195c481892714ee06c447d88e90382073443188d10d5e0e2c1fd8469031a069c0c880cf02e129de3198a7710fa0d3c1a58a7a94ef18cc53b88ab068218cc53b88ab068e29ee42381cd11a129de1248633063e29dc4238a7b10c6071c1a688d094f718cc47488fb0cae240c31a89270bf229e608284cd096d29de31988fb0c6a23a40988a770cb229e40e0886294f31abc1a84a77826206c431988fb0c6a23a432b8903124e279c31c86370bf226a423485bb08c2) (ReplayFast.packedGroup 6 0x216c10580eb00760c4c39887230e762c3c18080eb06261ca438e87230e760a7414c807b00fa09cc54387f50bca24b41ad47af8d5e198c333838b07120c045af872b149a1ebc5384abf80f60a723d7c59f06022d7c39587a1107a0c045af87290e3a082c14c82770e4624cc39d8b0f0ece1acc079885710a62c7c55f84f109fa1d543d785c70bbd2c7e4298857041623545958aa38af6095a538ca711095017e180805f0dea2234105803b0e6228ee4f388fc925f03ac534403b91da246439e8313007603ac42d46f591da0e2403ccb491665017e31583010dea2d7c391897312661cac3d0873b036a01e41c5862b0c0e19e4180835b09ae11bc5018117022a28f441e884b02be2cb4377805f06ea072c55140798c56181c1808b5f0e4625cc49987f1044a279c33b87290e3a1cac3d0873b0cd6199c2cf85f7111e082c1ad829d02aa01e40c68a3b107b070458f47e980262d1a37ac5b714c118b6078831f06a20a564c488cc81e31a54078820d052a232224bc48309350a56180862b036a03cc303806b164e045c08c82950fe2233411285b70afa151c2b18571040a16fc18c87e10ced0a5603588070e6a125c39081cb0d9a2902106c6950d1e23420e2c01d0036004c3d540f186021a5434788c9100e2304462888311a2181c31581b5041a125c4f38a03064a0454113806b0af6071407886b30ece02c412b82950bc503c63cf86e50fd21504533867709e213f407885c11241125e39a87370e42293424b420d860218ac0da8607118a230440381b903961ab431689e714062ca43668137041a15ec52082570e1a1daa316c8c511821cd439987670fce19e433b85290b82110c2d584698af6178a0e2c06b1406045c59486cd01e204fc5a88a40836b181c11485c5064a05d64b5867682af20d434a8b3f105e20fc180894f0e521d9c0ab8397075e211c32b86630d0e167c2df857b0bb5055e34a8b3f105e0c0441f894f0e461cec499883d10761fbc41b8b0f007620ac07b81750a021cac37a87230e7605dc0bd815702b601ec04086ad125e110c139862d06b105d634a8b3f105e082c180894f0e4624cc180873b0d2a2cfc4178b0f12e620ec3f78837038a06d41ba86ad0db611a432b86630b3e1ca438e87230e760a6414e827702ea02041ad862f088511a618086070c56280c33c835b0a560564090403b871619ac333861d0c6a18dc1ad81550316063401d84690036043a59fc83d07122cfa389c713120221145ae88bc8e271c4c45b883301e62d145b28881041607344e74b6585f22cf41c68b5f109e24645a7c1bf12f92cf645a8b3c8e270be41cc871316c62d3c5af894f11192d8e4178b6187ce2c1e3a58919129d1c4e17c8b070e262d3c5af885b01d60c5a5afc0f3062d2d3e1cc8b528e272c1c149839905f205cc1c68b4f0d1e2d74481894b0c0e18ac3a489330e7625cc50187f114120d6c33c8677022a045c11482270b1a135c0af871304f52d761cc8b5b85f22d660798b57862e2d5648c874b12952c1e1cc82f9107e2c1c41580f7062e2d4e48c874b07cd2c1e41e839905f20e3459f868f108e18ac50e87490e961cec48c835b062e05545834a5f80d615ec52f4b518e421b9259ecb4916792d1634788bf039a0e945a24b3f96922cfa5a7c5b70cd52d362c68b4b80161c5413d4b498cce19ac31a86370b76004a596c85316592d1e00d801d0edd2d0e3a68751039a2d0a5a2c3eb0e9a1d445a1c6e916831d9424bc7a100d615ec5338439092e1502594c3af0c0e0c045018b2906492cfe333866b0c6a18dc2dd801d00361ec259ec6670cd618d431b85bb1677007400d88b09673109c59a4b37803a006c3ca4b3580d62902599c6670cd618d431b85bb0f9f00743e74b2984522ca2598c397165f14943444b2d8602181c3158a0906b619e413984d70d3d2cae032805f060224cc39d8325161e2ca61138a86964f04ec4ca8a02964b01ac09d4b2381da14040e086e38dc629a2590c7070f711b3623686cd08512c7e2808540963b15f42a38b1b8aca158c58cc46100ed2c5e525813e87c30f8404f82f09627181c1924b0f860208a413883250bca0d62576c5c90add282e438886d125527fe0d280d5025d275e1c0808b056527162fc84b6936b0e044a949ab8d5a1e5a4a6c5c90a9a1672474c3bd06f60cfc1fb8965024e291a472c2e906920fda470c28115fa007246ec30d15da006a46cc30d15b6145c0b3801b0c820dca46ac2f90fea0c5c461c9190e61227632184ec910f1524301486f860a0f4c4e24855861a0c2c225483982d6190c4da481d85fa0bfc350481988ca118425d47d78c861f5c1b94815860a0f4c409c63f06e1203e31f89aa85cb0dec17282ed10152036186899e90170f04054816506dd1f8e27186430fc61ff618583768ff3180425d47f585f20c9a3f8c2f906491f8e321844b0fae0c341bb47d782da112a3e8c8ed05020a1400987cf80361ea23e6c60106161f2e20684ba8f930e044eb47c7870227fa3e2c62514151ef63048b12803f209400f47b18fe21ec23d6c8010f591eae40487aa8f53206446c47a7903a1ea23d1c8210f4d1e563fa87a28f1f20a43ca478d8ff21e3a3b7c7fd0f19114640a84508e8f204c3b7404980921d1a207c059081d100e40684028f77015c4a6442b88ea10aa214c46d080e10a2228c80f08a1))) (q (q (ReplayFast.packedGroup 6 0x16944404bc3874e0f9a5e0c6c5177f081c34e41c983920fb25dec1b9022e04f25ddc409080a12625cdcb7d1736264a5dcc067027d2ede2a58566976b095c0f58254974f2e9c2b848f7875a0c9a476c8f7003a004c00d801e8f9f23b43e74bb38c6a18dc0e24bb182260cd25d7c3b7076a1b125d6c81d0ee12eae3508b62975301940e4813e974f08941028250974b071c1f44ba3873e0f9a5d0c04d009604f25cfc7a10a7d2e7620884130c0513e6237853e89b713f429c449d8936115424e44d38902056c27c84d309b52e6e204840509392e661cd83e6972f22545c9c5b70cd12d560db819b0271134e24084d309352d0e24084f10a52136a507ca0f02452cc6238846f0ce9102e204840b12a921ce31583b10beb171433b403b807621a443d85f510ea2d0c416483d90e62cc22fac86910ea17d44338b55060220b44358b9301e6195c333838b062e212439587a110792e4e1d7860710ea20b407988d5023221da5aac82d0d2a1a3c435887d039a2d525c7c5bf0ae12b961128ae496ab03cc5bf45f590d221d42fa882c9663004c00e801b0f1917d607985f5166221aa5a1c0f316632d0c079894512321d2c39587a1039a2dfc1f4853f10fa195c5984b438d1e2d5443e45f586821a544c4887880f30e2c424403b807601e42fa4acf839a2d0c1f645f5915222f4422890101e62e3c5c9884501e60d045ca872b0e52293435985f5121e0f245c1857900d60954567813a8beb17d45cac2fb16bd2e3e422890101e622f45c7890f0d262e4e5ae88ce96a70e7c5a94b91872e0fda5c7c8bd05f6211448080f30bea0c5a5c2c7670bc117d617d80f311ea238c41187230e561ca43968973149a1da44a38767019617d4035857b14ce29045c2875f08512e363b384688beb2e24315847f0c0a2cac295849b0bea19d41d983b109fa16244c94b89890213c424d4b8583721ab42e285e0858f0b1c11749f380b604fa3dec6350b5e19a203cc9f3116e20fc17d87bd00f2232437a888d04162e1c18a4079916e01e441f4b69934a0c523e7c0130f9d2c8e1cb85bf0d0d01e603c888d04162c8c040427384e61d2a591c2730e0901e64768079071a216c52cc0eb037e2dca3dec695119207341f688ff0e962464508820504161ef444649f3807627ca1e3c34108020fec1e3896493e727cc52c8b6916462e142be8b89041622425c5cb8716bd2e165c2820b171328c45c3c7290d6602025c2c88310fe2e0e1a08614838b231c0e24b2396d216dc3358a6116452e06518895d14cd2dfe4a2839f16e12cde0098b3696fb0134025813a96f706fc5bcca9b14cd2dde52a802f08ae020a5bac20b01012dce4e5894496ab0e7c5aa894496e326941f44b698d2a2964456869516d22dbe2be88cc959f08945674b6d884e2dae2df856e96d303cc5b44b23871a2c8c4284b6985f61a5418b8729119a15ec2444a5981e62d7452c8a638afa22ea52cc0f3039a2da452c85b7071a273c1f6884f040a1d2c28085691246298a5b4c88116cf082c4e74b658a5e048a5b1c3a707521a9a52cc5b70cd217dc2b1820514b12d764a28b4992322d1e3a58b45839a0fb25a0c62b073e017a450c8a1003a004c00d87ac967f11fc35a84c716771e0c36f4b338bc21f043dc87bf0d6e2d02596c7a10f7d2cae315805e9653151c2be8562960315bc2b982dd0ba527ce41989f310612afe3b38b0093e727cc55f883506822c9e4c48842964b0b4c2e84b1f89e213f42214b0f8b3e2c0255fcabf10852c062df85da957f20ec3f788370afa15ec244874f0e520f9c1f68a11128a0e6c1ce8a71839e081c1078b0093e70bec34a868f106a211c1cf83e716c61d2c48c8a11125b210c48ac2050f7b151c2be89d08e2b1e842a047138b8a1a9a244c5470e421d9c2f185e10b3e16fc2b0856f082a109c219405f8c0a27ca01dc7130076240442288bd00be1222316c42b0ae5122648584cf13390c4e08c847f0e461cac3c18a4d128e0c4a1aac7650f71094e1128252864303cc18c872b0e5229343b486b3019601ac2bd8a6704a629040dc82290d990c4e3de8915093501f620a806b0af610e202fc8cf0d26243c47a88e3104601f4398805f04e72464522407d875e18ac3038301064a242c112806b0a8e15f42b885730b7e109c33b8a410eca1f9a02fc0f306020ebc31581b50c0e1cc439b89330e66246439e8923149a01f43f38319019619e433b8207041e14bc29485c100be09cc29b849680771c4c01d88ad116e20cc34a831311020be4079820b06321cac3948a4d0d660c841aa436180262cea190cb25064201ac12743558d2a0c4c440820b05f203cc18c87231266279c45c431387122cf2139c09b06ea1c54377827b02be0d820abc5290a5e264a065c065039604fa040c06b154501f63cc883c80bf04fc09c8065150d00ee180871302ae00ec1d7820d0d5e199c331859f00be205c46b88eb11921bd4446838b0416216c07583130e461ca438e8abf075a0eac35686a706020a7414c808100fa0d54139827708861a8454384890195017e1d7820d0d5e198c333839706022d7c39587290f421d9c02f838b0b3e0ebc1cb883d0c591ebe2418115019518b6431868701e316fc2ef405f8b3e0c7c1a888d10d0e18542df85790bb100ee18080f10c5a017c35786670cc60e241c5859f0f5e205c46b88eb111a) (ReplayFast.packedGroup 6 0x2bde57b833498a30c1c11e833a98430d045e483c90d26074c60fc96507f1265e2a585650ac616d403b415d932e1fd2088cc1f115a0444347815d0c1a2b646108897068e20cc626c1cd16d9308645f88b915b23084434857b0c0a20142158803115e22cc1d28bd10e6622ec3f882250aea308e2df89798cf625e46054c218c0a0d3c1a28833112e073408c83a50a7e1fd439c87a4926f089449b4bd18e9a1e743dc87e707d619ec02f81bb039e17142e086291326178c22c8538970b1cdc39987890fce31425b6cbf507d92aa659486c3989a158235dc6c30d76020a0aec1110d1e22fc60f88ad16da05745c283a90a5e06ec5fb44db95521e920aec1110d1e2b6462f8c1f115a057426d853f116e0734610415d82ba044462f860b183e22b434788bf100a1e644998973085615ec45d88690a8e318c2b94b6d8222317c3058c1f115a1a3c45f852917a21e645b688b897a314fc29c81cd09e2308a5b6c4850c0a14a4314878312e6131c02f8113072e0e9445d889716da17fc19a4b8582ba044462f860b183e22b434788bf0af622ec4348b850c4e17045e885df0f6a25cc5f088b898cf0fac630cbfd0bbd2f462cf85a3165208744404b85917622fc45788b30eaa2b642a38805100622cc5c286c5039e14fc3cc893312e6318c3164b85874e171462d867a82bb044462f860b183e22b434788bf100622bc4598c61170a06ec0e681c7039e20cc26688b9116e11fc20b87790d8a1bac633815d0ea91de61d385c517a219ea20bc4fd082e136c3bc849882bb181431484f10a721e643c18b430cfa03240ae4c678c4e17045e88be098bb189c62e4b858a7e1e643d2879f126625cc3868767170a16fc45d8c67044a318c4348c6d84a2178c635c20518d3167c5944c678a8e15c2632c47f0989318e112823b112e181c1d28a0706493186088868f15b1317e531861898bb18a44c94c5b8fda31663a983e698af15343014c558a1e12da629c9e70be6131a5c0c0f31701314626385ed00bd313e2b981f517ad31360228076989703ac54bca97027130fe17c80f306262d7a088c11110d230fc4198c49869e310a623c5810c2930fe45c811110d230fc44b8c45868a310e2c18614987f307c45681cd0c1204646208397074a22fc3578689186a14942df8c3e98830fac49a87f4987f0464304853f0f321e943cf87830d6e1d9c265813d0862178261ac6850d0e1494613c39717ed1d6e29286848cc31aac3ad4111983e22b461a88970222198445b82f9180a213c1c68881129e1ca448f87670e9a0f9c50e8397117e1b9c3438c1d8b7e302e2bd85e0980b071c07b83ed14f3269418b46618222307c4568c35112e19841c6884f05f2071c1f6874b12320c5460e88ba8cc3044460f86610a320e3a330c1110cc222d433185f70c6e18d41b0841d14c61582330cc1f115a167c3308c0b091629e41f68b8d0e9d29e60e681c7106629e44274111822222dc6028c0b0c6e143c33341118222167c60f88ad0af62cb4613884e967b2cf44404111983e22b461a88970cd6199408884ef0cae213c1d281c7187b29bc1f54c358af630d261dc923093530d661a883318730d1c6164c378a5614e261acc1f115a07341f6874f14c630ce24488ba98632d144194c2f863a25745344c1f94c6307a5c2c53f170a1e7a616c989117530661e585d0822322d433586650a26146c60c410d821a003c0884c2b83b60bbc2004c27984e199c33586371815309e45a85130a36302c1b086350cc9307e45c8695117618541a58869069a20cc3098b83112e22d440286090232309c45b842b00d630940708c1f01d6213c1c58c050cce17e431b863510320d82612c2f9184a30a61128c08984f0be40798313183a0c62612c329132a04ea611c8b7184313344194c1f899a146441980eb109d3076102820b165216dc4404c1b92322d7a46ac0f311a9306631a8360965b14040e38b2c980b19943358635180919ce0e6806b0af604fc37286e90ece1d343ce85e107d619cc29f4b3b898e2cec09c4c1784ce09a405b8074980b22d42878c04982b18cc3014c13838204e2608c5f70ac1303e3478686965b150459685e2981b1a3c30b4c0b916a16bc2da83609813151c2b9493192620fb2603c601096d301628a836098072b6429d464f8c9e25ee4bd85de98030e8c5ffc1bb07d125660798a8d12b20c5a5fec7670e9d2fee1f489a517292c5e16d82dd0d0d009e07789cf07da009c58b4bf385aa2fca57fc30b15fd2fe6186816706e52fde1f58bf5973e1d425f9c1fb05192fc65f1853e97df0d0430b432785f20e9419349e1860a27825e0c20f1781288619f8acd06660cd411f8a2097db0c1c184840c97d715945f4c5fd09712f9e4c3865297cb2b3c45b4be38dd21e725f0c6050a5619d25efc64b12f617625eec64b12920c525b6c6050f0625cc2628b6d0ce92f6e2508b89082e264a5ecc94913852f5e2b9856f05ba09025eac57d16312f4e2d48a7c9633151c2b9856f0b9a090400881f516522c642b24bd192f217825e7c1cb13c92f3627f847f0c0a14ac54684c7026614ea4b5c3af06022cac4b589e697971a4c30a4bc986820f2434983fa875b0eb41d586a6978f1f643bd8498975f04d4194495385da254a0cac39d07d206541ad48f78602045c47b4b058be6120c58245f58eaa2ebc2fa8992978b)) (q (ReplayFast.packedGroup 6 0x2014079842b00d6309223dc31708f61932638c2050ac9314e0d182f9112d30e608888bd0c3e19b40d18897049a04643048ad900be1fb43f587390f12314a4cdc679133614ea1aac5e306aa10e254fcb450499279662c87df0c9905d630385730ade08942df81750fe11b8e08284bc849b20cc1268869069e326408888bd1872312434988ad0346225c4028803115e22cc27f8583117210ac304847f1176151c2b98225153e105424c87770ef624cc3ec879d0fe2324c329853913ca0e842d381cf0dc52a7e2a38c710ac2247c54f4c39869e325c08888bd099a30e264ec5811175326e2c08618993322dc2668c978b06186264ac4ff0c9932462798c8d8c461932634c50317cb169c3294b198c9a192c22c84f30ee109364198be5069a22b458c860d0346225c08888bd100622bc459824d07ce0fb41d083a50746073c2bd8c7d01361ab42d385a10f66110c27986230c9a1f6c3b385c7181509360d1889705f2044445e874b0e9e246449f8767062a0c5c102820f040e093464685e50c9631a445d4c8d8e9224cc0d1889705f2200c4578329191a030434e424d840a089412688bb0a8e2c3e5948b0f0ae132363a687070e9224cc0d18897100622cc3f883a107461b140348c858af6095258cc83304922c6445d4c7d8bc629dc53e87c109e6140c310875318652c660d18111117a20144ce857d0856133458c8c3998fa22da5f2cbe5106530ce1f383ed18020e840e7899297cb22ec0d18249100a10ac2be8547179a15cc5eb84cd002207d458d4bcd8afa186257bc1cf07d926e6349893a8f7f06b409746b18d6214e2371c52d0a4e264a2aac9b9063911ee07084ef096d0fbe18e831501de20721e2c6c50d4e1a741c9c81d01c60c5a0d1c1a3115a0e4c1a28869068e20cc0e683ed0e9e298c6194393878a30b20d1cbe5116e0f1408888bd116a20141a08a271066068c1c98881078e0e1c427850701d607045e683c907fe0ba4371886887272f9445b83c51172289c4198b830af2044445e8393117e0f242d485e314fa1ed43e087bf0bde179430e85ed0f061cb43d086890a4a14fc2638133062d068e1f78881072622fc1e481a287270f145c18111117a187c2bc8bd283470f141a0880503460e4c1fc847b13761a2c31e853287270f141a081a307de2f9445b8111116a20141c981db030602a42aa85fb0c7a0ccc29982dd0d1515561a08a2717061a2458b85330aaa0ce21f7c1b117ca22dc1e28341144e2e0c08888bd15ee0fbc1c3884f0a0e2f340d181df014232144dd86890a66113c26e855518720ce22aac48b02560c2406689630aaa12ea642c5fb0c7618f419985330d1630e62b585d095ef06c41e28341022222f445a8805183e213c2838bcd07920fe44b281a3833e068c57b4c1f83b6074c5668c1e955713fc5554be597ca124c1e28c39099d29de53b865298f316a43294c77868a311a555c0f315561f7c3ec872d0ef626c2555c0f3140219345af85ed15552f9663b834710660d04456834510d2124c5f24c77878a185a639c20506390f1663c8c9518ee20cc64283c501e622da1e2c3c5115a1a4c45f8111117a187c1a08805192221a4215857b117631cc2cf857d0a8e2ca430c856f16021584022859918db12945f686029863105425d43c5878a30c43a6874f0e0e1d9c6468225117615ec6364c9598ee20cc08888bd0a06169c64b87dd0f4214e42a08ad9039a325264bc1110ca622f264ac693115931e608888bd09e622e4293862318f132161e28c85191b32344344c938b4218843254c91878a323611d88ba986331dc6184c8598ee20cc64288bf0d2622b45bcc1cd16f1321645c852b0c0a044445e861f18ee20cc40188af116632340e581b9190a28343e989730cea323e2e285c11325321608888bd0c3e200c45788b30b421dc44c985c50cea32143f64c8d822222f445c8803115e22cc6468a0d0b421dc4647872b1619323e45c852b173d32362958b9f0fb9320e23f88b189fe28121e2cc7710660f141a088ad039a18344588c8310d12a3623f80f3151926064c0864c878b298c402842b078a17fc2b988ba878b22c44348c77106601ac1998337072e044c64688ad0d260f1445d85730aea15342e94c8d839a300e1f48a4b02792f3608888bd117e187c60187d58faa1932458c3450b0622e463b8833022222f44028c8f115a1a4c45f8ad9191a1f943f589230f121e845e68951116e213c29f8539036213bc458899106660cdc08083f101aa062a647c3450b06044440283e30d2e10ac45d8c890ae61a0c2ff8332916317fc1848307148622c2646c605022222f430f8ab717c20e5c2df8333117617fc2c085709917160c10e826692a307044a84c898b0215d2643c68305be0f7261dcc3b0f3501d62c182e9043a09b44a98569007201d2642c72d161b0c5c586831c99070fb43a78c338af630ca640c7d50ca531fe1f1869698ef044445e8c77099a22dc27f88b9100a10ac3058c7f0fb21ee4329859f0b52220445d8547165215bc10e85bf181621a263fc47f09fe1dec24c841518fe22ea08fc0c1023d31fe2a385730ac208ec2cf88690ca615ec24487da98fb13fc45f8ad918f7187c63ccc750c9931de1a38c5e98eb1f5429c4c73822229f445e46b18d621312638c5470ae6159411d82051512225a637ca0d074a250a631c4ff0ca5) (ReplayFast.packedGroup 6 0xb3e0388a2b04da0b3c12346df8dbe04ba667c28506ed32f62d98664982704646094bbf862e0c5407a8bbe8d731ae43f84c5f9292194a155c09f00e604bc0a842a78b5232f2044c8fb003a006c3c740378112003c0228037054e0a7c1558373017a11ac0c0816e8faf05b41868019001e113c3eb8c5f06ed333611d8cc899970ef418283329613086c5844cc98afe3022663c635198b16bc3324cbf8e5a1e92636c3bd0c7232fa4c8c5730aea17fc45b8ca713212aa62a3856f160211242c98aa88857151c267842b0ade2c042cc85930ac2108c6364cc3860a08dc1e78332998314ac29f4cbf86fe0c1451780d506690fe61c5851b0cd50b9e1fc83fb05ce0932157c2af0b2616f2512c019144932f649f8652997710542b24cb9839e150265bc38102ce063a65ac52b00be17b42624cb38c3e19d2658c38d110532be24886028eb716fc3ad4cad80aa015c19c419389fe17640c987b69957021c0c34ca98d0e1a140d785329903141c0e38c809583248c49f8ac0990f288c2118c870a92145c2888012994f015402b8336994b07042838c819902150250bc267142e0bca651c23707b20cca650c267006e09aa64fc23b116715d42b985cd1165326610e8882944b0c1c5124a51860e2942643ca23021217f425d491b851a246a5b8c2090d41202e2d48a0c81ab03545b841ab847615c419983370356321a0d2c305077a0df419a8333046e08cc64c82e905de02a440581a5151e0a3261dc1c70a0230ea64ec8930d1e225264cc37d049a0fda646c8c90d2a240262fc2d70519314e3c1867c98831a3c30a4c3b987614ea61cc4ff093130b62048405093d2f160e68a6696e306940954b3781de018409f4b15992a21d2585c72b123e251c3ec8b1495b32dc418e4acb860e103a50bc267016e09a23e2c5a90f8918b611d8581142e0ccc19c85ff00aa18b254fc0f701d620fa50bc581142e08ec16f88b314c715cc50ec059085522ce623823b1165285e11d858119122b2c21549db838e14ac4a8c61f0a0e260245cc61f154922de184833305be1a0c19b80d91166285c2e948b38bfe153419986830ba5194648c893f062a17bc328485990b22cda16dc3050a8e15f42b98b010ade08f432085930b36180c594856106f20374022841084070b5c16d8202915f279c4214869803a21a2440c87f0416219a434c01b002611441878b9c909f2a2c324480389de150238ac34905de0b9c56680a9024e0ce2380c77109f713ec64646df82a6067c0a744258e021a9a1dbc0e7062d09360ed81d30151068e26e8af518321a120c9c93f124612642f68650826b17042ef4111916e21a412681a3112e064c1db860702220d2c45683a505f204d43fa8933084904d609a81370dbd044661681110c16317a088c19300b622dc4348111117a1c5440188ad0b52220417489da90070edc12681a3112e0e9421283b70346225c1d2819300b622dc4348933143a1d2c48c8803044a09a4402c2051511200e0d18897076e181c3f84715822222f41db861f0c961f4c08888bd076e187c336824d0346225c45c8ad902321c52212c74912950ede45f8425076e22b236fca7907d1121631085a50c95109612681cd153e1d2c48c87490f0624cc0c981a3112e200c45788b31172182408c891300ce018417c831518820ca41d081eb0789064e0c988ad049a068c44b81cd07da1d3437484248327064c45f83b7916e21a41a58a631795064e45b8869090a160c08888bd0c3e19b40c9824d0346225c40188af116622e456c811918720edc1da87150dbe1e643e9813d12a219340e5884f09e6140c1c38bc513251c5630389330f0625cc26384cb17c217cc21385bf065208942ba88ba890b044445e861f0c961f7c35b824d0346225c5de8111117a064c30f864b0fbe1cb43e989330346225c303824d100622bc45984850bea072c0e0884f070e220417c8317062a03bc09982090fea0ed41e245f58e2a1f72242c111117a187c32587db0ece1f7c35b824d0346225c40188af116613cc2818c9f084b2c2c09e4193916e21a412681a3112e044445e88b5100a200c45788b319320ba417382ef110202a42d48193084a22fc30f860711722b6408c8c530f6a1f043db878312e61adc49f84c717c204f432484850b82072c28185f498a7068c44b824d100a22dc43488b90232044445e8c99116a109445f861f05de0b9c054819305d222042d48803115e22cc64e87ed0fca24fc32484f30a06314c64fc1cb191e177a64ec805116e21a445c8111117a187c5f088bb0b7e32742158522884b0bbc173834b0d260f341fd84250d121a2c31d8c470ba1326645b88690696327c64c88be993f068c12688b710d20d2c45c8897023214ac61c839707ee06c45f8813c92bf046417c80f312be2d7a64cc5831795314e35b813c98632adc4b0c961129522de45d857d116d30a627985030ea930963b386e4916f068c44b824d1172046430488bb100a200c45788b3085601ac61280ef01c622dc296857b18521cd439b86b3149a04f40e58255125708a4113892a9853068c44b824d117204643048c5318520ca245bc24d0346225c45c8609023222ec4028c99116e10ac0358c2501c2314c61483290e6a1cdc39087890f42131c23e857b0a7210e42778c30985322ec402842b185132660d18897049a22e408c86091176)))) (q (q (ReplayFast.packedGroup 6 0x2882009c4750025006e23a801a91b311d446c48dd88ea23724b2c47512c90b9623a82e4803b11d400e48e988ea23a2566c47515991be623a86f887b711d41ed49f788ea27da1e6c4750799277e23a89de866311d41984a2d88ea28b24eac47513a91f1e23a87c6878311d41e040a988ea02a24adc7d912b5355633788d1172f0a4c33785eb039a22041f688630e960e345cb89190a322d7c481475f8ebe10a26a9c8990c12232a0b8c1870322138c0b84af381260acc579804103213546426860910b9353e4548609120d352e2dc8d4a9a9b042420f84bc9a970884210856895b711d456d801b002611445ce4d4988ea2bbc46e80131739351e28c8d31050a212a458c0f31161345e1c28d169a8b12d402184b68cdf31c4302866f1209350e11d8581132119be33783450b0204c411d89918c2a28744c8466f8cde181443b4d4193962d7a69fc043007e063a680c5e91a0134f61a28c9683cf079c18a4a7b8bd615842b18415040a10e453d83148cdf19bc69e8605119534f6302866d026231c41a089051a77151c2be8bcd143a10ac69cc0570ae531c6303860511492cce07985e90bd61dac3b1872d124631c23bac1bf0ee929e62be8aa8945717ac5158256910317ac0758a7912dd19c634b899c8cdf18142f28671040a19bc519859f16522412337c605120a19bc33886050c0e082c10282490cda15f42a38b290aca118448385b70b5e223444087e91602108c31b896300b22fb2337c0f30cde1d343748bc48cdf07341f5866f166529be53783ec96d322a44518519109919c633880808e1717ac5b483ec8ce3073438587070f421d341f586710a7d34de5c9888c9a6b18e43344d339202218428b851111d934c628c850f0a2a2162697c39f07d134b6182833698e3295418c841518e12e162958b849a571a541bf86648ebf1aac3af4d2983b22392693c68d072e0f9a692c6971889348e0f583289a43023c0c7450d8b4e143432944258b52192a19fc33f03b20fda07ac0f5063908be212822e9a3f339440e80e9062d279627f89e49a3b33943b84d1b840a24c2685c1fb0481342658c80e319c932be4bb8b609857082c68948f38b5611da23ac8f30afa11d2589c1c10ee92bfe09283369523082c18e4a6387322e92291c1cf0d590c061808d0888f3339458c447588ea11e429148c780b604f40898a908aa30be41d28b1288ef082c14c4267868a099a173c51b0a260072100ca6318562bfc10088c705bf0d2c34a8c428403005c173820108ee2342100c01705ce18e41c282df11f6080216fc66d070a18e4185855105160dc416f85af0b390b9e1a5869505cd2bfe6158a630bab17544bac54b12e917564798afe85bf0b7c2ea4aff87c62bfc2d7820095ff0e1431c88fb8a3616d4334420184060e1431c830b0022006400e816b0a260ddc68581fb050e080457f8963069e043a23bc63908ee0e1418580190d1e344468b86670a2600742a88cae88ef11e423b88fb0d1e1a12615ca6312152bfe10b8583142d0b9e1be8c2b07820b9a4bac21712e9298e2c0854f046a298a540c4ff17cd27d60cc8138865726944944323865617ac191464981e613fc32487df0fb21cb43bd8a8092bb257409c42038702005c00889f50502080c57f4d198682332a5ddc2d30ba523865dd80e90d39080e00b801113ea0e04049820311c111ae28b846a9a2f18e44c54aff84321ff415d47738702005c00889f51a2e238457f85f7043216e43b94d1785020e041018d1704320aea68bc017002227d43fe4d158c3e017a3fec5b11a290ac617c89e684070a0400b801113ea0e041858093011600741e089f70aa21ff432081a70f8e0f7c10182df0562167268ac5b90039344e07581bf139d344634786331a1f199423286669a1b01a421b4d0b8316063c05a80949a130ebc589407990f6140403c4d07923224fc50083169a0b143c28a88a081eb03d440e4d03871a16dc31b866893eb0e040b5864310aa27d2680c0f3093533fe072849699fb18e43de86690b6a2282409c3c3102533ee1df836e99f3108c3fc4cf78396019409e484f924624fc4274cf592462a023fec6410ff933ce28b8511114133c613f82b295fb190c0b583728b2f165c57e4cef810e0642676c5130ccd33ae1ba86db024533a6281865299cf13cc4c94645973a1134225864499cb083c10386a099c70cfc19a4ce1872e0e64344863f0221265609e89950655337e1c08372864f181c1934b8f844a2e3a66ec16b031d336e1a2887a99b3140407b847f155922760b5889c99af17f42b04cb58d5e143c3314075870e01d2582c4811609068e31e81a28607039418147d7802a1f5a616c4ff0c3e19342958c7497a314ac5e84bdb985a2f6a599c57b16650c8617c832080eb0d2c03a4b058bda2c1264dc6051969068e22781a2983f0e1c60f4c8f88e2323a495c04f1255134e31784d282af11bc0ab41a5867a06924cbc011132d30861c38c20944b092401d4a0b8fee282a470c30b11c11ebe00b8a2486070c0c3d747cd861a1f323ebc6430fad2c261758b0896870d1464d4aed868a18b24dcc6291685254e1c389528d9b0144366494d869a26e245ac63b1299222e2a68aec8fd3222c3f44361916a0d8266ac3810322062c04781670f1d334e1f383ed0736073c353408991f6004c0444cd183f6090a515c7090629) (q (ReplayFast.packedGroup 6 0x11ee03e807908f627ac34981311a8623324f5c9eb00fa11ec3ba8aab00f223fc2c0823b0a8e2ac4521830706121ea24f5c07d0b0617ac5a48315040a01e4098807d1a861ebc30c81cd0eea26344f580eb10be321c3d18b450bca1d2c3a8893f0f42192c326853f0b3e13bc29285630ad217dc2a4841d0e16006a4f5c5eb16920c5a23dc07d00f219bc098847a9103151c10e85648eeb19bc3ba8aaf0d1e353a3bac1310cde01e403e847b0d1e350c485447b9a86243203ec47b0d261dd403e88809323219c30488769103354c6358d5a88f701f43378aae80fb2204349877500f201f4305847b12b32f34466447b88f622c62be887888f715e4323847b17d501f644086930eea179403e886b143a01ac2bd88cd0a8e15bc53d85bf0b3e2f7a03ec77500fa04c403c861911021dd43238beb10f2264402b8a1d0bd6151c5a4856f062a19fc102898d0aca180c2118bec80fb07342f2807c910319bc03c81311a7624323bac7750d1e1a4c467887b039a313448384c380d6130c25f813d16a22cd23bac66f10fa243c106806b0af61b9c4408b97193910ae06a8372865b240c347890080f304c4458832d085601e2385c16909d910ae2678d6480f30cb4458842b026217a42f5870b06a21dd443a80f3155a13bc27f887b00f227aa3bac1310e160d441f18d6b0a8e1dd4308895916661c2c196842b16722f524acc70b065a355a385c341065a17ac385886b1a1221d2440c20b14551c2e4408341065a17a42f5870b165e25644644b2f868222043858647065a2faa385c8cd065a22c4215870b0bd63422440c32d0bd6220443a8b5f123e1d341a08b4510d522063ba88810a8e18442f485eb16be1cac4a38a55082a15941028b8691030cb41a088c91ade0cb4458842b0e170734440870b041635a23bac77502620d441f188b1133a35aa3bac3410eea21ac2f5832d068223245af872b128e293407988b1085604c45338d010362070427784ff144a2144467863f13e11dd6458832d08561dd443a85eb16be247c3a6872b0f42073455583e9072e2cba3bac32d0eea35be3238bea8eeb22c4309857900d628ac105806b065a22c42158775159e35a6480888d10b618cc6b3c38d134d1dd62f58774865b0cb46b383450696354a6b3c32d085635a46b3806b1ad6359c50e86110bca151c2b785bf1ade15ec5ef859f14f535be6b58611143a151c2b9888b1ace35bc6a78bd70c6607f40fa898d0c0535be1a0832f119e15ec3198a7b12c616d40e24d699ad20cb46b54d6d8a2a07126b5c8cd0682356a6b4c8b11339359e435887706821824433432d865a0d146b38d5a9acb160c309432d865a17946b286111ace21e40e6807d968a28cc385874d0b3e08143b2807d0ad1359e1968c6b8bca07345198c6b0e15359645886130af20cb44ce847b10f1358e59082549ac30a0c15b4b238e52247c3b3874d0bc22c8c1f3447b8bca17ac0e68a33168a1c2c2cf874b0e9a081448c893f0eca0c5c23d80e11ab212f4541c4151505357e0e68bf69ab7229c3048904865b0f8c458842b026217ac0e6832d063e18241a88d5b0c2228746a789050c66222c4e5831701d63544698898b0cc60e142cf8111186a0e646aec5bf18cd356e309858112093556319838d13153186292853e965f21ec3198475965e14fa196c1cd092622c421585eb16920c5c18a80e101de03ac071832d068a22a45b486330cc6167c61a83ed0b7e3182196c20507c622c4215813106a20cb430884750c66355428c8d310b5e35642a488870ace0c1c18484230f2935662fe84a90acd355625e855b0cc50cb61f1813106a20814458842b065a11d643d820708e90cb6309898d154a0cb42578d310b5e15a2196c6330cc612ec2d784230aae30541968bed014a1742552ca1d0a8e15942b984a5065e30524d1c6630a4a13bc29e48b1954a10ac34786931162268c1a28d551556355e451860911f935562f589011a1307346a04aa588561a4c55289a3068a354a64cc59f0b5232645944aa5954a10ac34789a3068a353a4d1c42b0d261a3c4d18beb116317a42f288cf116223225f5cbeb10f62aac43a4beb8bca17ac0e68beb155623ac40b88d714662d1438585a10e96246449f8d09062d2fae6a0890093471834307842b0d261a3c2f58d5510d6233c4d18317062a355c07082050fb21d94035857b087210545f549a388561a4c34788cf0bca1834307872b123e1da43ec864b0c9a167c277806b0af610e453d8415134535562158d550d1e21ec552c60d0c1e2d245524d578bd60c5410285e508f6192c2fe859f0ac53556215869302620d4418f842b0c1a183c34785eb16920c5c18a80ef01c6081c23a8aa58bd60c5410285e514662d142cf874b0ac624fc2fe847a88eb073441188e30d4601ac36d8a9d189a130c0cd8122885719bc23a866f0856225443e8aa5041623440e6870a885719bc2158475868a2aba215c66f08560d04455866f08e92a963378341155d11d63048908885704c41a8842b08ea19bc373869688eb04c41a88475085520a62f28aa4885719bc486866f105204c42be842b133911d66aa869685cf11d417349ad88ea26b23fec4750ff9080e23a82028ee711d43b9471588ea1c52434c47510d1069623a81a4990f11d46434c1f88ea307a610c4751841093623a824c878f11d41e34a2188ea) (ReplayFast.packedGroup 6 0x2aa60e38b6c954b11fc4344a3984161c8c3a4894f063a0f9c062c0c505fa03e45d54a1f8416277a509c38102212816210804693d7187c27f864d0fbe1cb43e98973062a0c7406282fd01f21a7435086c516c614bc55b49df96a628424e8c63518ad149e2a78526932316fc5ef48b38bfe08ec5218c6a90d303dc61d47d58712269a046c08d03211dd6009801d0fa91c5628d8012845f013c11746e388a235222f5c423142517a611d87148bcb18ec570426b84761c5413543078c7e2fe2178c42305a708842b3424183ba07540544079848217ac37188b30af20b4c48586e31a7601e44a688ff09fe356c2f485e5140a2f4c07b889110be07641c38bc885a721a437180791a76356c1a686330eea0c1c1e486330d121b341a68c4305a6050c4f5833885a70f245e483ff07120b4c2e882f1089e027c29948b39706356a434c86900f11dd61e48ce313760ccc344812705ba1dd203cc0790dc6210a434c34d0c2d1b8e03c857d13122e0c1a686e28bd709043498d3b0bd60902414c90f0c0a241a2f5c0790d2617ac2be8aa9155d17ae1a683411a8510ce10e89d0848310cc6ad8241086617ac63847d580361ec2327c3a107cd17ae2c080790dc60d3c4c18d57143a31046a7854716d617a42f285eb09fe1f643bd8499082a274c2cf864e8f93075c05442418866090463847c78ece302a3bec7c911391d662d988688eaf0e0c33245eb8bca3252120c2411ab628742b5c57d181109063ab82411ab628742668bd4848326446ad85e5143a15ec1208d4f14fa167c2a38b29040a17aa120c68f0c66277458b856b04821b3434281fd0f0a06bc27285328eaf01e4371c8310c122102367cc1d0ae11b363198c0e8b9b173451c46c78a321b8a2f5c5eb062a1ca4359876704a22b94605469b8c7e0e043e345e79622177a293c23d0ae510ce6388433188a149c03c8843119a0d142f485e50d1e242c69e84cd0c1623fc27f864d0fbe1f643ee87530e5a1dec3d084990a72105429285e68d17329c1ed89de8bcf17ac18a82050aca17dc2ff8549194617446934527847616041a28a1d116512fe50e8cc8886731c4293843283c702840f14437910e2c4a219c879119a179c485807910860d1c2f2869b0866182c26688ff09fe19343ef87db0fba1d4c3b387a107ce302c29c83970b7e1494345443380f2210c1a3869b0af217a42f2843311fe13fc502864d0faa03843ef87d90fb61f740d881bb039e1d4c3b287670f42054c1f38c0b0a72016c1648437097e1b32219c07910860d1c34d85790bd61b1c18b8315041e081c48280e10bca29f42d385a1103e237c47884328d8f01e442185e50e52247c3b3874d0fb2302c1f383ed105219342df83970362217c2778105096e27140a6848b0d1a049c299469b80f2210c2f485e50bd6260c47f84ff0c9a15ec53e87df0fb2167c396877b062a12641028ad48bcf01e442188790d1e24f447f86330d1e17ac602885f0bce253c6b388908bcf15ec59145278afa179a219c52708661dac3b187650ea624fc3dc86ce8a4f038424985e90bca105420d84bd0eae1d64277869b15662c6429380c30d8e1f72219c433087212fc02d815303622db2367cc0b07ce2bdc1f6864d0592065c67345e798e2179c4358079106a0d1c4c188c90bd217942a389890d1e2874467856f09fe15ec2df864d17be1f642cf877b15f6274a2f3cc71154a2874445866d0a8e15bc2df8a1f068e260c30a8547199608145948565163a118400984d10a8e08142b284151652167c2f485e50bd62c5418b85e710f621d432584ff178d179e2a382050aca1054594859f0bd2179c2f2857b181629f424483550f6e238c41188f5065a1d3c3be806901d20f9c1f6849919ca065c27e86a70ee20b043674ccb8bd60c5458ac91f0fb21ca43b385e518162c5443d4a1f943a151c2b785bf00f217942f5882d108a15ec5ef84890b3e1ca450f8b28954b01e43478615068e20b430986330bd6133c2bd8b23062a08145524c7199962abe6388aae9a87211c3038830948715fc5214d33838e2dfa3e3cab50f8d332e6658d3b0afa2aa66998aa89a7724343028904955328745544d33979a133469d4ccb80f20d1c423860510812286289851b1141069619e81a500ae332a565c5ff047615cc6508aca9a1318ec4434d0187a60c1419d4c6b84762b2c6644c1f892634c469947d58bca1f542a04beb8c7a2c4c2b2419f8316063c0cf80b503c92e5e1c2837296a31454287808895970c245654b398026006c00e87a6966710342b24b2f8026088a23ccc9308f12c4e211841d08a2006c00e840c9563006c00e8a7b80261e8a515c5150b6a271a2b4c41d0b7215a24f7c5171a99206618289ee898718fc182860288f7107425d407d8b3e08142b3407980f201f423d84c30cdf310c43c44c388f6356c337890d0986233403c807d0c2a15e4035881910be0f24515820b112232b461049eb962e090a40cc5eb16251dd62e8844f0a650f1e60f83c68e171abc4c546818cce16cc28987ce898701e403e8c4308f6073443c8c4d0986241223dc079131201f6337847b00fa2abc3498d5280fb1dd4555807d18d623fa03ec66f00f201f423d8aaf0bd6325c2c18b49143a0c5c18a80e101d608146ad8d51131a2ca42a3888b1992321c40c856f0aca015c11a840d00361a0433f84af0e15))) (q (q (ReplayFast.packedGroup 6 0x248c33e849b01d203e408f86d70d3a081c0624c23984622a427f8ab70fca24fc3644c2396a621fc1c685b716d6044431c8669114215241428bf5984616725b5c62b16d619e2195c32b07d1292629589330f0625cc3f88c09149219ea591c1031a4129261128a4889b713340a084db143a32b2552c45f00ed136e591814119a2136c1d288a3154a229226dc4db038e349c47e852b17ea2e92693cba50e962464677c0f71251136e0e388a3114a140429584db0a75334650e8a7f10bd148e0dd85229287250c3644323809a013c1914b23899a28745918a7910f132b653f88cc964705045918c65943a29e44664b23943a27946328bd1164630b44858a7f8afa29fa632c9e5143a3192653ca7911fd31961d28c65070a0e340888ca718b62d02653ca1f111d31961d28bd118ca187462d805e98e301345c28a3c98d711c44bc4c6594f230a61d282f916c214ac4488b9309de14e462c87a497a329e448240c58ea61cb41f68315063a073c06249e5943a29e445343df8c3e27920d0c1a107bd2f061108076977705ac6324b23874a2404549cc590fda345253fc54717ae15cc00881f5163927b62db875692b30e941cf8896886730a4362415184fe33420a0c151028210ca0a8c15112190f765cc8bc082a305040a88343192d02960828a9280ab015402b80a3014a32b469683dc879f004c03b415182a205041a3895882a3054449e869702a20f3c1a3857d13050f3e43c8141068e05445e683ce91630fa43a4874b12e624645038314879f0d1c4c18905079e2db408846f9820a1be21e7c8b10a56217c0e389ed079d22c631c83850a321b1c2ad86688da30e7c3688b2a82a305040a88347154105461a381410c3222c40a0815108670d1c5e643cf8f4a14fa0a8c3470c3215e440f88df11e223fc482843308fe14ac0888869060a18e442f8ca7070a27f46658397079e2f44054870712ce075c33e81131a5a29fc0a849fb8e5a1d4c4fd885c9623143c6b64a7189d21242405c8b90fbe0ede3a9872d076d01ee38889190e32082c5a9894f074e2d8c17e807b0b0d175610583ed039e1b1438785d50fbe202a2eac0010e5a1c7c2ea831c939b082c4e683e69473242c4f68a388aef0e5c2bb8a5b8b7e19ea51cc7df117127ee477881b11b60eda4f6c72d0ea6207c46f88f1076d26fe0b28c70876f26fc07ac0f505fe0eda4dfcbc318760fb24cdc5071a0d1f864a288ac8df314641c689c50cd11b463f08a108bab00ac2c341fb860a07ea219cb410fda1d4c3968d2f1786303c5388a1082832c440a0890c842b140443141e3842a099417182eb015105064fd83431622078c0a089bf119a133447f890508fe14ac434885f020603f43d143d1838e0bce28082618a8226c43cd41e3962223342668b110866078c0a18127024a015408984cd13f60d0c58888ff120a11fc591852b098e1e0c4b387990fce2d040888cc3070a02a429c85d509de33bc3d141e39622233426689fb06862c440f18309066a0e5c13088ff120a266c42f426186860c2419b8237002a003c2668ce71a4e02a40a4816304b6098406f85fd1635078e4fd8343137e13341e882f300e2078a219ca3911fd0bce3d387a9154a1e520f1c3d113f60d0c4df84cd02921b44088839f03c60ce419a82370bfe27b410f8c430b0609b405d869708660bca0f1c1a103c60f72368c9fb068605241e889bf099a0c146538335072e1be436889ed8f4e1ea43ca899b8a56266a368c21f0b0609b21e8c9fb068626fc2668b1107a20444315839f103e237c47888ff120a1e8c17d847f177614ac5a0802118d61fb43f284fd09e21cfc368835b06b2163c0f980c912410f461a18ce7060a27b452d83d1194e02a2693cce71a4d1b4e01886d29a7701c40818ce70292349e0e880a894b70c1452d47cb88221f2a673c07303ae05223e4c1d10f91266e28081c7133617b44344c6b91761e8c038862b073e05240d8899a93f72c444668b1113f631ac4864c9581ee33642f78c8298d732544828b23985a242a4fdcb11121a2c4443c8b1113f628e464a47578c721d5a58ac4cd10b528e651c852b08fe21a442f4a3990ba140407b89b10e9631aa4d8c919124626c24fdcb11192a2c444fd811116da24124fdc81f068e0c1465383850c7227f466583cf015202ac1cb88df11e224144fd852b162a2c8c51c4ccb860a0dc41998c9b85aa334264ac4cd11fd27ee24983050c7227f44488347040627ec653824301520cdc0928141173a2ad4289851b0922221c0094c7183a2061a38ac5130e29315e28d808883f707ec62b4c6b94ca217256bc01502ce2b5c05441fb867607ec1b84c658a26062a62bc33b06e20b541214ad38a0203dc569470b871a1c2a629c0c10da530ee0d981c30d4d03d667280f4983b0e0c5c94c0f87522ffa604c52b18c9101e4b98783080e326c46d4051809a0144264881a81eb03d418a4bd5920e2d0445e4ae5820a2b92538ca7112892f2628d809103212eee2958b2b12d219f22bac5730aea15345dd462d868618b2552c52b15492f1e4d28a109757170458f4b6d96822dae3f6875317452d4e1f3874916471d2c4b98919140e253a58ac52b07ce0fb41cb81cf066a28e40898c529623133450e8a7895cb03f408187a895c301141114ad584162f0c1f383ed0752073c353881d15670c5448f87d91015) (ReplayFast.packedGroup 6 0x47416741218b02153c09042cf943a29e4486406980d224aa008c0110b060d3c16745d58a9216bc55d44db89163152203c57f0ac9047608e807b076f1334193411d823a068650e8ca6823b31940d085d5074a136c1d281a7023a14ac4b482f911c225cc20383e7076e1d440e78b9e8bab28745e845518a9216bc2b1453583d608b2282c0e90a69136e3a483e6892f0e145dd4327869e325a0d0c14113c9048611a8572812b0b8c678407b89b60254338807b1199046e28388508193252449440c5861a180a04ac07b02820252052c7a1186d025650e8429119901ee0a0809510ce0e9403d887b014a125c42440a58282025443383a500f621ec0628493026205cc43b8d150fda1cb439c87f710da0be418a83270aa224a40f5811b0da5025603d8141012a04841d2814100f6025409082f9018a124c26d813107ce1d243a5893312320c8c1938551044e02940648671147104863ff889b113e22a4405884c812b01ec06284db028202541cb83a5073e0ea41d389591152187c0d0887f02421d2c49f84248343200408283810ee604d425b84b919e62364142840d06de00e44ff8181029504d63b983810c0217e4245848d08220dc44f782850025048644f889b0ffe21fc2ea8ad4812b03140b9807b09260504098809505f20f9c3a4874b1266246419183270aa2089c05280c985f20c54494820f18a50296471861f081502564548a93114901ee0a0807b018a136c43b852b10ce0e943fb886d10e2025442481c7174a1ae43a4874b0ea224cc4b989190f420c9c02f811b0c4e18a4544892903d600c435087710a0a14f204ac86705f20e9408286c70a320294088862b16821fb43a987390e7e34bc193835b0362044c0aa814b0316062401c80b3071a118c04a40a5814a122c2fc85190d8e0e1433484610f7a20f203dc0c509b6050403d8121022218ac1d280c8824304d417c83a502622d840d085d7038e2e9435c8c590e921d2c02787a5126624641938929062a030407082050cb612dc277853b0a5e14ac09088db177e1b5a32dc3830c721804245848d02de28b45c9865b1ab1175e1d2885d0a56217c35185d70d9e12dc6a280ff0f291b3e31c8d311a8e15342d98bf48d470e0c31c8601091612340b78d47050a19a42dd885882df0dc40b7837683430be41d28b611122287421441358c720be41d280a50d8e14641c2848b0cd211840d08b61026906863638639070a14643348461014a122c0d085b308a104d63de87e880f7031426d8141114a14ac35189590d9e21340e383ed0e961d3c3a887670f4224640e389590c720e7c44f889b0ffe03d403d887f0a7a0e0c27784f50a0a19a43b8859f02691b3e0528519070a122c67e46a3914a14ac400864709262d4c43f88a70d4621345b48105014a1be40d089c5091616ec3ac46a3914a14ac0e386a28343029437c87730342122c20885bb0b66004a2ebc54f0bad1a8e5a988b1122a21fa2ebc30b12e1125e0e385071285031606288cd028228a2214c57d0a8e313c1efcb010b5e2ca20d3cb850fe9031606281a70a5621da0d3c0c50282219c43a81a70376073c1ef44178cf619e43148c8e87bf0e943fb886d10e2316c1dbc67b0cf217142f6841718b9069e062814110ce0e945fb416188fe120c090415781d2125a062c0c502ae05841d28ba50e9e1d9c3a489330aa223fc112857d0a8e1b3a0b0c3a51a4d055e06281411146055c294852f02c105be0d3816e82c3140444d87ff038e03dc5bf8c05139e0fb417e82ff041e1d2c35186f30dde05840bb41578282140444f889b0ffe071c1db87a50a7903160ab80c50a562172062c157018a216c1d282f907be2dac5b088610222212c31c838310be217423f857d0a8e16dc5c98a490ac213bc3bb8afa845315f42a385b71726158c2b0845f1781055e06283a50db6277c480861f16962adc68a86771202187c47588d7102e0e9462c876b0fbe283436485850a0614dc58c86b90eba08a421481570bae34325a5c3a518b5277e36d80c507be136c34b89de87bf0e941ef49df933a242a49cc30d12711b6e36d8141145223fa36dc6db018a0e9461181110c56032662c87ed0cee18ac1d282f916c22e8c4ef81b50b821d24103820f12661cec205832314060d6c1ac80c91695308e1d282f916c214ac0a0888f040606843bc87a68db7031436d8111074a2daa36dc6db018928a650e8a7e834318e41c280fd061a059c5fc8377050a09fc0d081870316024c289801a92d311b423888ef181225a433d48e198e2206a36dc3850c7204c44708b9309de1b6a4c0c30d02ce333c00d46db943a29e4614881b074a31ac36d47798c720e145c985130a36023c1108a2900251b6e1d2857b17ee14e44bc81bb039e1de43cc879b0b820dd449989230db60c9c5ed80e9024123861d28b5311121fec442857b17ee25e444881bb039e17142e0857d0d5a122458f879f0a7103160a088a3109a03140a0852b1149227630f84ff0c9a1f7c3a98bc30e5a1a9c68f89ea8cfb1c443b8827d11e503160a08c23018a22a427f861f074e0ea444f889b0ffe19344c087d9039e1dec5b186c513d6081c1078ce5103a238429ac483155903164ac839702620e1431c88a5018a13bc67e8b930f7a05ac5cb836f0c020c2c44e828d014e14d2062c47f0752227c44d87ff0a721e643d2879b0f06)) (q (ReplayFast.packedGroup 6 0xa404688c8853b18e44f8408d811a21ac08e883501e628c439587a10e4625cc4a382670a02214427e84ef1712293414488ad070a34d414e8311113230fc46543118c8e08041c28345060a330c114429d823a20d40798a310e561e843918973128e099c2808851071a13bc31c8b92811b047441a80f314621cac3d0872312e6251c133850110a213f42778b890e521c74526880711822314065808d0bda18ac31388ad163e0e1469a86c10b3e2ddc2db829d11050a2640388c10c5619e404685371771099e40388c5093617b433c86770a5e17142e0854103962f6a114c6390f7a16d448d81c482ab017c465408d8cee023433c40ab8c3e07341f7831d0d7e2d8c07781c900ca1d2c3a7893f0d922c642818485010a02c2014c0ab0052047441f890102aa0e94451861f11d6235c40b86970452099c137c20f168a28cc3a585a1123224fc58c839319c908a630f88eb11ae205c1144267988a21d2114cb4514661d2c2d08919127e0fbc58c41558c3e23ac46b8817129630c43a4874b0a5225cc48c893f0cee2834364858508b21dc41f782050b3e2ca447f410f9a0e1b82055c02901560e941d483a7021e03cc34b8aab11c6208c47a88a902aa311443d4155839a2d144e780270e961d3410389190dd2032c1e2410f8d2e047441d88370fde211441884ff0d921f7c3a98c45105a2bdc4f5820f113902ae014811d04ce21146168840805300a408e883f0156043c088839f07ca20fa087c1cd07060e14087888d10b60e5c1d28b451a2603ac451874d04160c143748875068a0cd40898138815700a408e80ab10b60554368811082ab216c41f81cd0c72043c1cb83a511460c141b9815504520a4c075896f0e961bcc0bb84ef1a6d08a631c830506e605541b880eb039a22345a28b670e9621d4379834502ee330c52884ef0f7a0a32087c85b01d62e943a58919063a043c48a88fe821f216c5d2874b123203ac0e6888d16ce21d408789291145043e57688fe815700a4055810f072e0e941cf88a30d6a0442087c029023a20fc0e6810f02220c44697410f805202ac31c810e834f04640d3410f845223fa055c029023a20fc0e68647111a2d143a887a1021e0e5c1d2839f07520e9c4518111060a18e44fe837306e205ac055887504020d14661828d0b2e200c69a40ab84de2d143a5871902e60734475881704162d9c23b88f3052e03bc2cf86bb1a6a02ac28d89a105121f3a087c11d005220fc087811107cb2d14188c74912e62cac47e410f823a00a408788a3107e2d143a4893305f228ea087c63906a60474014883f060a27f42418875068a330c4d080ab068a0734013810f07ca08ec47f410f968a1d2c48c874912e623ac46b8817021e0c44503852f0db5043e18a8205021e23fa241c88d168a1d2c48c871911d6235c40b820b195e17042e28b6116a60fbc17e85290cf9115e1058ad8859f1204241815e810f1de42264029810e2d1c22b83a5010e0734079811d1232248c5af85d7168a1d243a687510f061ba43d082cf00511b5e2da87e88d6b18e43698203060a2bc45cb816b0dc5115e043811d04cf073407983e916ae1d243a5874d0bde17cc17c82fd05fe25cc48c89230dd2017c33c8a551462175c16786b50a5e00cc507417b8b0208ec133410f868a160411d8a1680531ad4014813e811b14bc6474087823a021c1cf8111011a0e144158a9f07a102361d28831073e04441828639072e0dcc0aa808d15de05ec08742e78f3615020bdc6390da605ac3ba408d873e044431c83a510620c141cb837302aa0234087c82b153e071c28081770de625f2046c82f072e0e94418839f02220c1431c89fd17f20234416834502560cd2046c639074a20c4182839706e605ac5fc89fd02e605541b8826f0fde20dc41d817b004203e408787b116ce005c145828703620b9c3ba808d015105ee105817b15ee1d243a589b90e32246414c88f3062a168c5d6417b84160e9c1d48b63103a253c394871d052e23cc35d4087810e04740bd838d070620ac368883282f7021c08e817b08ae20ca368ca9f1a65115e49684568d8f146c289877488af1b44420417b823a1fbc41b883b0d8e20ac54f81c70a022e943a4874b12e61bcc48c892302f60c7418b802d0bde17cc17e82ff140e19dc24f86ab0a52170422b84428d8f04743638087823a1b5c4158087070a1be2043c11d010e1be641983e70e9225cc5958840810f0474043882b0daf2a7c2808ba513621d2a043c82f07ce1d2c48c87ef106e20ec04389b1062e0c7417e82ff12ee08443558baa810f20bc32380e10dae0814105882d0b060804043851b0a2615443ba46ef8a92158a043c6390cd21ef42da877502d61f5c24b818f0f6200fc043800d0aca17fc4ea46d781f21fbc41b883b0dae06ec0e786db87ce1d2c48c8315103a1c4c4bb46d78c720d4c3f7883707d21d243a5875112e61c6448c87a1062a17bc17e881d0cee1c4440186690b3e17042e2827d05311b4e28d86cf8b7619a2363c63904062e4c3bc851b0a2626043d846a3923233d2282c2ff0a09196e40e8314805317cc17e82ff14aa00a434e86d7085e14fc6048b648baf102420288d714aa20da167c04d102e1c943f74141838e263a08ec11d0282175c167462987320f9a2ebc4cd0d2e267448641418282047416784cd064e2874214890c859f) (ReplayFast.packedGroup 6 0x2652055cc2705b501a602a870501560ea408883a7073e19b455781ab00d10ea61d3866d155e06ac1d48069839a19b4557861f0e22252c45288db10361d243a582f900d231bc1da8973127e2d5c01881eb0cee038c350858516310ea650e85830cda0e9445289db109a321c45385470c0d0e9e33683e31a4902ee0df80eb0eb20fa410287e48157015405d81310cda0f8c389866d07c619c405583a681771c1402a80bb02220e7c50e861f10b215f42a3856f0b7e01e41d44859873e0e9a05dca1d0176202c3ae8904901715f42a3856f189e2f5c2b18565131a0c2c2c986031003190c58940bb943a187c03c80bb074e15f42a3856f0b7e0ea64b08676874f1c4448240bb943a19b41cb82db015721e403c880103561d741d383a9063e187c46d881b017609bc055480182e6276c45c887713f61f7a303c12116021eb4320860685b7151c2be82da8feb15ec43c4607891a0312133c60704cd1fc62a3857d00d615ec0408255040a089458747e58e9a09b437489f287df0fbc67280e31619054606a8150834f01e40d34069874a01a44a547d78cda1a5c63b890a865706fc075832a8e331c6425b47798212064205dc1cd00d61cac48f8a4d0e9a2f1409e81c901c602ea3b9c40b0e4506ae30f8b310fd607340d5471180f21c423aec52b18991d660df80eb15b11cfe59a8a5d12951c6625a8d4502021032389c35115411c462958c308e0b19b41f1807900511be611289330aa11bce31c8c1c8dc7108c08384bc8db7011420644198bf219043218229962612d2034c9a51511018e031806880ab0f8c3368055023f01e408e405580aa20b408f8831143a210c49b8cc8823f287433683450f5e210c2c08c47047632242ba88b719421ec202ac3e30492015408f884504520d445e68842845301e4114883f0db6145428785190eea20ac2d781c707da1d343a787070ece302c2bd85bf0832210a36dc079045220fc4218bcd133a1bcc0e3882b0dc62e8c1f38833072e0c1431c86da8de726745e683ed0dc715ec3a787670e9a1c1c2a3857d181616fc20c85710caa16d42d7832f0dc51b6e1c287bd11f61b6a371c9630ee9047e02a88430c8e19b41f1867080ab092403c8229107e0f8c420805506a2183c308811f108a2db429588331a2e2aa4415411f863e01e4420852b107620dc3f7811f072e0e7c4198a1d0cda210c2a382db9a720b6a36dcafd0ee9167608081090f6101562ce88450492287402a88410a5628744bc8843090f16fc2a3857d0add015633683e3072e0e7c1d2883310620c1431c805506660cd406a837905b6326a08fcab70fda1fac3a9872d0f122bdc6078bc30d4e1b64586811f098e17cc2438ce5062916761f186470b391b4e21182228b3b19b434b8b26848b167416e8244833f067c368c5170a2204a235fc07904511ae60b387a281bb037453846b5802600745ce433d870a0e0c4254037888e00da008c21f002100de04f803684d70cf413543b580f21ae20dac3b503691a8e1c08ad68d17080c66a415d80f205720f1c3850d6900360068d3a802f005c0f1467d86861a2a33cc5471485189e03c88d481bf0c2406f45d5871a1b4a203c547080d171618289fc82530e0409445c18c722e5a2bfc57f110116ee03c87f48aa301e43f845378c7234aa16ac2d51a15099603982648a5f03a4294c2ff062d070e0e183ec89ef158c58d85b90b62004a278c34f1085123e24a892889070be45af4151860a0ccc665836f0c8205445f94459868e185a20cc57d0a8e2e9c59443b38c862fe217ac5a717cd058e13f82f482532604320801a81bf04a40b180de872713dc3264313889e190457342f3814e0a32166c4810f85099e499897306022e3c33b419f82ce067c65b80df012617e4247898084530f8c3368493005106ae3d084f881770134675408d8cce18e459e40878c8605ac42a8372805300a44648087023a20d455588ce810f099c046811d0052021c05d81ab10d502ee102820b110616dc59488cc810f20d446480f3010e21440e082f2810f18e41cb838517f2021c114886a810f202410580bb11060c441018086851316ec0e24279853a2142133c08d072e00a446482670a02214413c886b045206ae45683af11320d142c18c45119a151c45981aa84f3047401488351192099c280885109de02343238279144a06c45c04279870a1ef41cb811d106a03cc40386391a6a16d40e2816b06e60bdc182831911320c4c19042678052023408e88c9106a03cc351879b0fca28c4391872b0e76251c133886b07260e5c0b98279045222b213cccff0942126c40388c1118a21cc1d984190a82072c3628bdb0dd61a7413c8b0484530e141144267823a20d407986a30e0a0552114c5830c8e18e45fc82010f56175410f8311045105560408834811b0474014808d106a2324079815509de140427e84f110a202ec13388ad172a1c8c3958973149a0a22133c86b02aa140442884ef040a191c31c8385040208a611486688177082c65880ba82ab03cc4d8879b0fca099c3c0872d16be17bc0aa40bb840a191c124820b11062e4c2db87bd1a0618e40e28a2514ea293c16680bb05e908a631c85830b5e2e4c2da81c502d61f5c3d582290bfe34fc2b242298b5e16d40e2816b0c722e4c1bb822905ae2e5a1f2c5830aa10e4e49388508623146c28981c4811b))))) (q (q (q (ReplayFast.packedGroup 6 0x4645a287490e9624cc48c832912522a2407780e303d61a62096c24310f604b4100c1cd120e04640ff412d801624040988397073204442848583190e080400f848d02020c340b3899f03560de4179812c84870eec0e683e90e9224cc19182b111de236c12143bb877604643048399022218fc1cb8b450e921d2c3a785a90f0624fc3b3864b0bda131c29285e6877723bc46d881b04850a9e5a282a70e95090e0e68b450e96246449f8a8912521214104821101c61a843558b190c460da4490850317cd025e04b892883ff0fa449a85ba83931ff42b340b5831e02d40c5415d82320572072c42f099101be037821b008d002e0728033001607341f4874b039221f40798aab08ae090c4d8890f112a18e41c184ef1725072601980e5039a002c1f4874d0dd21d2c48c8b5f09061c9417b88ab02260d1419b823b1219039607281ff0d1e00cc0ff8657001607240e6894b04861d441e987a108e90cf61c283d3060a1aa20e4c1ff001607245ad884c83930cf427780f303910cf6005829d16b2098617c82fb112d090e0058bfb022108562ef85bf186907fe0058aab039a1c4c45483e917f61d3408886e90e4a044c40c8345159e21ea076c3d30665039628080ed037e098202ec2fb1559002e0198aab01ca002c48780f300ba197432b8397168e24644d88b9516be22fc17b8597042a2bf447d808880bb002c01980f31556243c32b805d0cd213bc0e4405d80662aac0e6800b121e03cc02e88630a0207264d88b4681cb002c0198aab121e195c0798b47123226c45ca84ef0a0222fc333838510c501761c28b73117d002e1cb8033092604c403c80f30016195c34786890a4a017423f81cd03fe03940e441ff80ba00cc1cb800b0cae1a3c344852500f203cc0e6847f0392017401983970016195c34786890a4a01e40798b3f023211fc366833d0b2607fc121433d8066195c344852500f203cc59f811908fe19941c2824390d221320ffc8a10539039634786890d9a0c1407286a901aa06b41c1886f0256006455e41c982222e5417d87230e562a643c18947098a10bc4bf40e58d1e1a24366830510323404354834503fe0e0c1218abd0ada072202ec1cd067a04445ca872b0f42251c526839b01ca0c7c24981310bae03cc5be84f900b90cf6019839701e6002c32b80e5039a1a3c18286a90d1214941dd833d0a0226c43cd853a8777002c1cb80330cae1a3c07283050d520e140e686890a4a03cc5b38d410be621a4622884881cb073445289cb09050176079813f03322dcc019874307762bdc02e87410eb21d2a032c53f00ce1ad2005c1cd00162aac38988a9060a1cfc45e400b839a03cc0328aab00f211fc072871311c623d4411873f0eba0b2416089cf004e0fb43a587531232248c2978b5f171212742f785f105fa248400585910dfa168c56782128ebb2aac47188f5104600cc3a183bb15ee1d043a580270eb3207460d406595560734389873f117a019455588e3104603cc04c802707da1d2c3a689190dd214bc5af813905fa283a39fc0f316e501960e6835315362aac454803311ea208c0798397033204e43a1811300ca336c19a47139692120a382c5e10a7e1b0e2df89b28d6b26ac298433b868a133c60642438d12090c19d46a98d0e199c57a8d0f0cca164c27245ad8b360b642e844e588a216b2121cb17048607fe00c81ff0c06139424845ad80361ad2284c6330c7e22f214dc57d1a9503960ce80e4839321bc06e84c28333065c4fa412387262482072c19703322cea04bc11912b9020e2848096805b0a6c14c802d0105025e2d6865280cb00cc04b81c900ca0eec0728123153907265d48a4b039119ce2848be48247048c35487448727188c1c946719662187c47a4607996e024c09445858d86158a2aac2030f450fae1cf83b581f2084418e439f8d422074104831483c7224410181290f4501a6444838110ad00ce01981e300aa2874034839f114a24140e683b5044a3322034ca1d199a0e7c482403383c601a402a83eb022200cc2aa405f895e2852019c62b174600cc3a4897300bd08a62fc86350c6e08a21f5c3eb0aab073443b852b143a21e429f857d0a8e15bc2aa879887d70fac382455592e6296a1f5c1cd006615ec035863914d6300c1f58205041604643a6874f0dd21c1c3b3813f0fe203ac4538305112216dc3798d59110e34c2019c57b00d6236c40d81cd0e7e297c3398a6b0066038c103875e8753082c2aa43a58b5e1f3a1cfc52b1abd0b6e075855483c701a402a8397073e0e9408882db07c601e41d481e3143a160c33688a70a8e288c30341e387c601e41d4863902620d1418281e314a2330c19a81cd0ce2170408980d5052603ac09c83790dc20a3448c8c7307c90ea6336802885b70154034839f02220e942c2839700f20ea409881e3143a0e5c33682db10f2217c07586728e2303ac5b346718c720d141828aed066a03541b983831121170642685a595da217a2c2c75d1149078e0f183050c7214641c285c10cd20dc406a859717e60cea1d4c66d07c600a21d3c4f306d316b42d28442835719044434151860a054419a40ab86d2061a034c05500d202ac48381ab11520e940d341ab87c61f5a055c06910f6015403480ab02222f541cf8960815719b441489070a56287403581cd121615f42a38573044a02ac45483a50232) (q (ReplayFast.packedGroup 6 0x1fb43b5867b082e16fc22a856f0af210e20cfc6050fda1e2c25a84bd0bfa11f42468109098e1eac0898119113208f42bb8c5082d319b408f883509de1e9449340178466005a0a7c0330d2a220a09fc6df029d04ae11c85cc81bf0f643e440a3833616ea042c3970bcd0056336800b002a0184319868f010a21d43858849037e028c1c1811101d60bec09f40a38d1e18cc68886650cce16cc287883c810b01843478c4500c20054042866d0d1e1c2c05181cd04c2044431980df025603ac09fc3170e56247c3d0874d12960e5c23a412b839a1cbc42640df914a037c42e40a38d1e18cc1c187571a22199c2d981cd0a1e3414698839116710216098833b001618cc34780850146044442d88a301bf0e6419540a3801618cc347808510b60e0c3ab8d110cce16cc3e78af5072e0f4c19588a2810b0e342ea86810cc9018605180610222021452c8848810b028c43d806102221fdc4368871002a0a4c0b981cd16e6021409f40bb894a335a030c0a300c221ec00a8131017610bc42440bb87a60c1431f820307021714578830715fa1e34095883d053607ea058c30504060e0457887190a2e2b6a030c0a300c200541f1813110ce073443b811902d2038407588490406067c3c6808f039a0884211804700b62a72051c061002a04c404e83450146044417d87af01be0734058886101d62a5c0898345104a08742c18569077623b40f08335072e0f6c17580ba83c317fc1848a23089502c641281310b0602c408081b681bf04445ae80df01d6169206fc01502220d1409887af01bd06b61a28581047629cc2ff857281bf0d1410e8583190e305c02b82a701630d1410e85830ad2321c64b81b70776305c4c6830901be006c0968291046e180c28880a909760bac0458557056d028e04e8345002a0f8c09883530c7e0c141e98cc3103229cc16580d503c207344378373050a0a8415685d10eda14940d683310a66111c23980bd17e2231a04ec0150526027408880a311361ffc44f88a9039a2d7409f80eb010b03bc1cd839d130e270c649850309e6110c4c986c107da02143a780670161028e1cc8201039a0e640ff804d0232236c09f409d813a18fc0308015143a10ac0f2884d01d6028a215c583043a0eec2bf85470ae62c4c4b18057084621520f2c22b01d6217a051c1cd04562134454850704290276030801507c604c4101842b033e0e04101821d0b0615a41dd81b7013a028c22881e50a2205ac0c5419f87020c340cf449d8a223372215c109039a038408087a7012e1eb21ddc5b10ddd0a9e312858301c204044a281b7123e256c4ba41b7843a321c2098b3280df141c2a0406180c2002c43a83450262133c64b4061854e0384005890110ea235c40b8015052604c445188fd1aae046454f80ef01c60be442d806f022218941cc82b10e621cdc48c873d0f122a241ac835b03da0eec0db80610d3d0eee1cc813e80df07341c082030c7e002c47e811903fe0e5c5fc87a90436023c04a806f134205940c782f389de29ba037c08f0436002c1c0890105d626d4037859f02d6063c2778be680df023c10d82eb136a01bc4eb84610fa10a9e005890110ea005409882a7068a07345b9811110320b2c089885b021f04e4283810e859718fc18283d310320e0421542a78016228c115cb49125105a64ae8928827f0bec31283e90e921d2c39d891906b20d6c4a28a1103da030c077869880c3136426b84c6802b00540b4868f00c22124432813f10f5018600a8169039a1a3c0308aed07760bcc449850701d608562a08d070f3505a60b48061002a08ac153887b0c660f8c10a8a2b0a1e20f42d78665124a0e3c36686890b3614cc0d4886e854f08ac4328015027e2122115cc4500c105a6005806110ea05a400a800b10b62234480813f8a0e0a9a08ac9c312922512030c01500c2219c42481bf072221da032cadf1869018624e8065022a0184689820507ca341410a4061837e01841c8888e80c319b403081bf0721018640d88ef11b6018208ac1bf0016228c1c888fc80c303ac0304065893a1a3c00a884d039a217408c8b4503fe1d4467087a118c101865a2874d0dd2304c3a887a10e9e06fc2a0891109ea14fc09f813916aa019403081150a620e843c987910d421d5411582750b860b2a24ec015077610bc4548b450e9a1ba40758c13120d115e23285bc885f141c0758d07168d0eee43088530fe6215c013884a872304641bcc2f9189504b62fb8bea802b002c096801502d221d428c821482d31a3c6224015825a002c1f1813106f221941a2888d0b06321c3d7876f091a0c246518d09091a040406f801501520a340b485170a221fa21bcc37910f61fdc4368871004d0de60968345143a0bcc2c08c9e864715e42f142f3839a2d143a687510dd21e845d084f911be009c4854169891a12ec589816910de0e4405a42438ee2188c58c412d801604b4323817304862da410ac6330d1e198c2cf8b45039a1d3c3b38214848704b434782430a32345c08881cd0d1e18cc33183990b3e357461a4243801604b43478243039a1a3c3198c3d186a13bc2df86630b3e319a121c633072e0e640888385053a343c332851315d61f3a096c12d115221fc44f87ff1136009e0e68b450b521d2c5f38a33004e246428184f30bde18843b8831701c60e7a096c12d05f201e444287fb111e) (ReplayFast.packedGroup 6 0x152c20c8602811b0a4c1a9838306020232255c47510be0a4c1a980e1020e210c255890b07060234256c695119a00cc347890c895707042838905090e129e68380970dc2229c09c83bd060a0d045d84487890e2332067c47510be038407f8843019e2334379890b0a0e121e6838b4e819f11d442f80cd019e0c34149835301c20dec407890d090e242c34a808c890f22e43ef872d1252229c1de8341148d11d608481010aa91156101838710421b4428b85110f462ac404781e48677080c0c5833b0d71105e08c841688a3289c421444786fa0ef419f442f8116023c04983c108571e8c18c8bf8857309340f0827f02fe0ae220bcbbd05f201e467b813b065203bc071892a87bf0bec1af43dd95ee0f72043c89107022084047808b0126078c4fb808687b3324c33983931865077e08c81cd00d62a72053c62b1331028605080a703bd0f1633585b507210ec61c883a7998a2ac2181c15906050e5624c854319750e4631b863515610dde312861f11760f0c48641c9891612b40e4433b811e1de219ac6930d110cc61c081e103190cae31e863b15610c66321864115610c0634a813702390b6e019801512190b1e3fe8bb6839317f424681c908210ab6101838107a60c14578830715fa29ea150c64d074e192a099c07905f224a415681331a4500ae46785a911a2187c32587df0e1a1cb410589c10526201c4608315063a2a2417e82ff00561a7437f857b17be0b1c15042d783820b6a125c0e30a51048e29781228333151c52b4083890a020c1c98770815f046407982f900f21ddc3c089330e5a1adc1588329063204ec09c8199058a02bc04d870304950b2e2838c78826f18cc4fc40c1826e00c41d78a030602282433b80c103d62d32161cc9309f614340e1899285130a2444142b788a20074009801b081a104425a42af89b61392125c24b0a690ab601883c4854f19b463288cb119a287441a88090c161a5c2a38b010b5e02ec4e989d1084612bc2598bed0f9a08dc456425396de2774153886b119a151c1298a1d040a0f7a153c8cd13ba2f3450e854719922c0412c83e484a7047c41a806b0af6234446685471196287401485730e1a094a150c8830537082c12842958d1e3192148c109084612f2147c697052904f64f6888280cf019c0e5813c851b05a443542898b660a2213cc547133a129430140d1862a0c7417d80eb01a209e44564147823a31040a389dc851707044a8426192c62c4a11bc96b113108a6320880084031084157826c83ff18fc1b885ad0d0d01960e6806483f7080c41741f98406024c045808f07821f2c3e68afd11b907de1e0859683cb0a1417282b883c30e04126827f19f506fe2c18ae2833f17dc2fc863517662c442da84bb00f6159a0b4cb75110505561458370823700cc481800b108d034607980eb11921464428407b81a221ac070820502aa01ec468819f0236010407f8105099a1eac309854b043207e42ae8169072901ee068886b01c208140aa866d01a201e403d419f81a2046c03c8041033e03fc08287ab04320e54347807b0419067e068886b01c208140aac835063a1cac3948a4d0d660554534885082d31b9c3478c150956198a069c4cd1819034610b80410f56040408d80d1043a0e52068c21d023601043d58101071e160c0b4863901c2081418e872d01fe20d406880d3033e198c10680291195067e2ac860282d312c432f8612826f0ec41ac82c30ced046e0708205026e233c18e87290d66046c435815502d221420aac205020a05520b4c0e1040a0c7448f87d90e562934020850714d2194c41a85a901fe067c441411b81c2081418e891f0fb2010410e821711061eac2d481010236194a09bc1bf008203841028137069e0d1410b883511321eac0808851063a1cac52681e0826f04dc0b486670cca343c28785af0389078660988ca837f06fc10e81bf0082078442882170f56034c06780ff01a220d462181f703f6160c64b84b303c907ee2fb8549051e0a3416b837283ef08140708041037e085c3d580d301fe20d42c18c4301a2033c44181e110a2325c25984b103ca17dc2ac83770cd222b43e288ce83cb180c2b0859f0caa329446741e1837e010408082170f5506fe0f081bf03ca05a6106820501c2010418e872d02d21ef45c98669044616d42ac81f912c607120b4c51902d221420f2c6670cca12c42ae861a83c306fc0208205119e07843d5854b043207dc0fc88830b52079407087270c95079607085ef0c3e189418d88d1115a1c8c40a860312c60dc44998899094e05bc1cb88cb179a041445741e190d6038410280ff020220d46178850837f04dc467861d01c2081439380410c9a192c28385a910a2220c080819f84321eaa09bc5f70c6a18dc58981c50a2a16d411485610c1619aa014c52b0c0a1e943c5876b0cda287461b853f09de23340e0885103ca131c08c8137037e22640f08b4310d615ec21c8029082a067a0f2c7ed0bda121c33a41bf8a561e9429f81c110a223340e581b9186e13bc50e86050ed6201c4608113023204dc44c81e5072e151c0df41e58cda06b4628886b0af600a421c84150976042408087aa83c3233429587a50a7e072c0dc8c3709de18143f6878b0cda201c46085fd0c0211f42fc84c70226046409b8899037e0e5c19a860f0c2215bc58085bf0b2632cc33188ce837f))) (q (q (ReplayFast.packedGroup 6 0x255c48288f1103e260c09f857900b610e43b0876b0ec61d9449987830ea624fc3dc891315ee193c649809b0f66171c2f0405380f2033c08e88cd011a23fc02e84cd096e122c25e8415138a255c49e834701fe260c4858579076e156c3718b130abe1e8c06f815300b6014c1aa80b3016e16a46b0889081bf20840d883ed14de1d3c3a885070ece1e8442f80df0e09033e04688ff00ba133425b847d0c0212f44828079069a289c4a6898301fe243448580cf02461f4c45c8a0d10be167c2d481d91122160c148855f02a6254c02941238a561e0c4b984c71a2a044c1cb8ce2819f01741a68079011a23fc26684b7144e03fc485894d121a187c4c1857908fa12f420a895711e2237c453813f05f2016c01c87a303d210e43b0876312aa24fc649854516310236067890b011a01e407f890500ba048c42f81d511760bec66c412394a60e2c1c88666819f048c06788a7011a13fc41087f502a2224419d88bb0c4a072407b885f066b308419a890c86770d3468c89e1077a0c14474837b193604940ec8a348247033c453808d120a30b448686931889033e17c84ff011a0174067885f02460cd6616890482470d34410890d0d26048c44885a90ca61f7c39682ab929e19ba091c1d9070e2ad4050c3cd07f5023603c88f111be207c466811d0142229c046890b09fe1414067885f05de03e4189891f15120aac3a5893f1582194c6498673082a167c2d481231122081c0df88788557017447888df103e2bdc600864f07ce0fb4353839903620e7c15588ba86271d343ec83d885df2c2c49440cf81ee2c2c677408d8142229c4668079023a04dc067808d071a22ec42f81458732349a067c07901fe028445382f9119a2244602885f053a22ec1cc8b61189221e2050c8cd00f2047447888df103e0d1c050890b01fe31044e385790b3e178c59687c110be0a7445d82e1019d02860a28879119a13fc050834700ba01e453781b1038e052442f8113120a11fc17787d30fb21e0c3bd84c9093210b420a8a770b3e16a40df889085df13fc03c811d00ba20841768653117616a41894145919a13fc03c811d00ba23c446f8821103e09243fa8151112229bc0e3885f0d3622ec17087df05d9028603c811d014221e41a3805d104215ec17788bb103224140a28c0d121613fc64a815110be0c4e34d889085df15ec4668079023a23c446f881f05c21f043ef85e30b3e0bb448580ff138d0bb627f89c285c30bec3a9872d07ce14bc18a839d07b9028603980a1061219f2155c891010e0e040c84233871a25b2037c1c700dd08c61ce839b0866270a0fbc381067505f64488389172504362fc847b072102861a1882100e201cc3d183db14a1017605088ff00ba210c086800b119a05f4087890a82fb028447f805d1556210a0a3c17d03c1042620083fb05da0f02083c341078d017605088ff01c2017448584ff03ed0176482823110f2042403c805d023a08cc083405d846221e405088ff08fe04240708079138e04dc2cf8233119a051c2bc82ab112202341c688bb10be140402e42ab8416273418e83970e522afc3664233814223fc07081d507160e2445d885f11220bec569820b13b108c66248109814223fc084807901fe242c27f80e103ef07242f785ed15590726641890482bb03f4081855482a316a453b4109814223fc42181018016233434a8aab121503fe34a868f02390286050890481a71a5422880cd83822a6404b831700d6229c3958879068229343d081390a7e044c292852b136e24341e48ac68143033445d80e101a6210c050885f021204043d180ff1216043c4668b7905b5043e1c58695020f0f1433340ff85f6189418b872b123e1da43ec864b084a167c4488975043221e43fa8a83176d028642181c101aa028448585070bea2a9a050c843038205cc03c869501fe14fc3cc87a512e61adc05080a714d2229c067cc4510f1028607f853f0f3e1d9c34a8843121a1b9c4e3859f0b5e028434380cf072e057445340a18b7e174459285d901420f2c3fa834b07fd03fe34a85250a56243437389c7066a1a142d78c1881ab23345bd82da81a7033445d80e1020a217c06988cd038e2dca069c94d121a14ac069890b0d2a289a069c50718ea2a9a067c90d0dce1a444dd40cd820e229c067889101fe242c069884301c223c446f881f004e23341a089e1022603341be885f0382043a066c34113c2033468c83bd060a05443d18109146a2fcc06a8a8e82a30d041de8a5102a1041e067889101fe242c2d480d31086038447888df103e24a401381c9123e233442f87d9021204041be8a0d0c961e8c486837706161a4c0ff40ff81a6210c067889101c2075446681cd16ce0b6a069c0cf1122038408280ff020e217c0fb88a70392242c069887904160c7448f874d0462075631c837f0d2a199a069c34f01a5072606482ca81a7229c17c87a300f22084069811d06fe07240ea41f7820e03fc3d1810510be03841198879068607da119c20b063a247c3a687d90596242c49e86950463299446641f7861601e411980ed1a3204720eac30b1122217c4108231135a0bbc0ea83fb0d2a242c16587df0e5a0c6c102854b0b0625d42b281f708c216f2118c30b07ee09040ea8231050e0c4c2e782e0839313341df83c104820aaa067c4750956033c08584cd0f460c2c41082190392) (ReplayFast.packedGroup 6 0x241402984ef129a243429580a7014a1faa042c07900ba210c07f82fb002221e402983e300660474357808d114e0e641f3874f0ece02ac42f8c0511fe143c0428c0a8157359c5b08890811b01e402e884301fe00cc35783e3023a0bec008887900a623c446f881f127a241447f82e119b21f0442f8c0b0a2602162df808c80230044485805d108601e407f8c488023021400888fe810b01741db88428023004445d805309de270c3ef872d142208143ec877b0c4a0bec03c8583120a11fc1ca87c28023004402984ef112216a432987dd0f421f6c3b387df0ea60174421834f0a7214942c189050a56243431f8bcb119a02141f340118c8e0174421805300f2004408e821d0156041c1db851e820f014c232829310420e040ae8087012a26fc3e480a905d611cc56240ab820e02ac02e84f0820f0174421805300e20edc55281be8157004410e807900ba210c08e864700a6160c0df8975076e09b4134845f0a3e0b8c15682468023191c02e884300220874174837b0692014c41082bd01560ad4233852104fe0c642718241145e23943dd826507810046174837b00ba210c1a4864700a620842328319043a02ac29084e3145e004464587bb0fc502ae174837b03b234a40ae810d01550406069890d00f203fc482852b00a613bc49d88ff0a721e6c4918ad30b5e217c2898ab081a7014c0d1808d0b262ac202ec10700ba014c27780d3021e242c34980df921a1b243ee87a100a613bc61b890481a7034c47f805d00a613bc34a86931216243468381150d921b8445d87df0e5a24a44538341077a278408981390382217c28b837d034a0c6466540d382020172066c5ff10aa010c169405d819a014c27780d31216017442f80eb0382037c683834b0dc2299c43c405d80a6034c4858aab11fe033428b812306961fd42778151112201744824123826223c446f881f119a009c01982db168a224448682490e960d4409182ad1175043e07580f3021d034e0698053026604fe42f85130a360e2c1d84133819a034c1a5887900a613bc0e0854117c624ba06ac3891979034e02988cd001623fc28c885f01d60352066c13310be03ac06a890501a6242c099885f038203ac0988097114e31b445d82fb019904ce069890b00a61464289851b11fe0e44558800b119a0e2c662410f91fe146442f40d381a6041e46681cd05e6014a06fc05309de03ac24340d380a613bc069885f01d6070410a40d3955623fc482805309de237c40f85170a22017444885a90ca61f7c09f872d121a2f2c19582ab0af232a42f7899080bb2aac47f805309de01e447888df1042207c1c38107114e0be408c805d0fa61f7c3ee89330e5a1adc3d082b106520c5403385410a720674162813280bb13bc4e186531176167c22a4053821e233402988790696037c6214053821e2334069890b00ba22ec31280531086241406f88f111be208440f82490fea01ac5e9889102461cc4370892f10be0e1c0838417114d048e3128919127e092c23c8a10821f034c485805d11761894029884311e2237c40f82db168a09bc5e3405d80a6210c06f805d119a00cc16d8b45121a09243a7863f0ece1fd4032405d80a6210c069890b120a017442f850701d60704253405d831e014c42180d312162aac47f805d06fa043c44885a9024605f40aa842308c610aa0c7c053108624141cb83bd0786229c0d3890c82ab0c2c0be8afd08c60c640aa8ab08247034c485805d00a6210c55588ff021e22442d4837d120a237c410881f031e06440b381db049a0f040be84230f9a1e8c1438813024505f6029884301a6242c55588ff00ba241406f88df103e1fe40ff8123921a04fc506410f86fa2084101810d03ee32dc0e9824d0f46259413f8221056504361018821085d037e069890b01be1a4c486861f00a6210c46f881f120a048c43c810f021a22ec03582fb022a251454c850309e61c8c0e581b912e6323c5f0412381a6242c029884301be1a4c48689050a560a2c42f861f11be207c091864b027f187c3e9897317c21f743d0852b186e14fc28184f3039606e464741238b3e16a403a8890821f014c42180e301de034c48580df0d262434482852b11e2237c40f8249021a1fd445d806b021e169c2d0812309e631ea091c771124233945da87091421043e30f8a7c821b034c48580531086037c349890d00ba2aac482852b0516217c1be824911fe187c41087f517a622440fb81f907ea0ae424e85b10b722ac206fc0d31216014c42188f111be207c466869705b6009c5a2890511221d2c48c893f07de324c58c85ef0c4a188c18b81df11761dc407588a708a60ab442f40d3895a014c42180df11fe043416d88cd021e217c07581d511760bec0698904821b014c421857b021a23340198b45121a1abc3a7876700c9043606f88ff00a6210c035805d021e217c16b820b021a05f206fc053108603cc00588cd03aa22ec5ca872b149a037c43c8a69021e217a06fc00b119a033e1a58c42811b1a3c654405380ba01e404688ff099a12f44e284b70c02122c067811d00a6242c07f89c90cc632a42c982ae80a7033c4668053114e023447f805d099a12dc2458601097a27144f4895711e2237c40f80df069e1b8c58987f50f4631f42cf85a911220864141824515f1037e06788cd00a6229c019808d11fe017426684bd082a)) (q (ReplayFast.packedGroup 6 0xdec0e9824d05ae33c2141c29f055d062e17582e3015102d605a828303150ec6092881887530c2457f43a7850a16c415d40ed860a03b21cac3b70723287411f4377855e0b5c1518165066108062c18071135228740cc820101810db63df8148819b041c4b180cc84c3029c07f80c1048a055406981a30cfe15940fe826086c3092400a41b3873a06cc1f4434983020dca19dc5af138d097e112825f17220c92140c127015105be053805901fe28741a3834f048a265c0d1413584162e1c54840b1826a02c2066c0190502080c0b740c981d6032445c405780ae03320a3c057028d0ae602b82b88663015c19841e580ae07920f0c05703c10cd602b87c88657015c36d41b780ae06da058c05701610c6602b8718826b015c09a423b80ae08ea189c0570ef907de02b81f6861f015c322424d80ae0932179c05717d9063e02b818e85cb015c5ce42db80ae215216bc05712c90b4e02b840c85a3015c22542cd80ae1042157c05705c90ab602b84448557015c474429180ae2b32145c05707b50a1e02b89f68507015c4ea418180ae0f02054c057015104c605380ff0ac900de02b838108b6119404781650302259457982bd122e09fc1b6836b006e02a2095c41f08d501360268a0e8217182c0e5409780ae124c2268795183e2b943e5406180ae002c3d48061003e1044209844b089a00cc3c78633002a1a3c04b87ad0986042c6988ca9125e16fc3e386e4812f018400587a902561e9c0e6809680c3015c323800b0f521044209844508961134019878f00c21e9c0e6806b050613bc3e580e1012e2a643d682fb02610a0e02b8413081a0a0c48c893f1402194c03ec07d06290a0e0e682e68263130c1b0410b80ae04c4323841108263054347830f05061eac00580150f5204ac3e5810b1aaa01ac0e683a90edd0a0e02b868f026e04c41c58bef02161f2c267412b80ae113407080eb183e1f2a008c12b002106660cc801084f309e400841ad835a0042137c80b0021099e133801084d718b40084269999a00420bdc17b00210996203801082430484008425588520042123c575002109166278010848328a4008423f94f2004211eca7f002108ee2f4801084733264008423595960042117c5e50021085625f801083ff15fc00841f98a4e00420fbc26b0021078e33c801083bf332400841db963a00420eacaed002105d60ba801083972c0400841c993a600420dfcc89002106e65e6801083472f5c008418f944200420becb290021057645a801082ab222c00841438912004209fc785002104e64ce8010826708fc008412384720042087c2350021043611e80108213172400841078a9e0042080c23b002103fe2be801081bf160400840d58ae20042069c573002103062b780108157153400840a78a8e004202cc9890021015e008805900ae15aa052c2f901ee2ab2050c18106dd02362bd8065010f2ff45a2405389f6324c286891900a50216312842480bb142c4d8405381ea1dc2008c05309de01e447888df1042207c02e8843002221e40428087114e0d1c046890b0fea0544448833b119a047431f83d314ee332c052838110bd023602e8843010e229c1a3808500f203fc30b808d119a27841de837f02860fea046c07900ba210c07f8085010e229c31c805309de0f8c537811d038e0cf442f4087810a0174421805300f20be404688cd023a18fc04388ff180a217c050890b01fe144c28d8385074d028604388ff002221e404688cd05f2014c277807911e2237c40f8313123e14bc18a8ce5040e083c35580a10b4e168422186cb0c460b32050c65317ce1f7c0e781bb0ea6193c3534087802221e404688cd00a613bc47888df103e0284485808710be071c0528be6810f023446680110142242c02e8843099a01e408e82f9010a21e402984ef1042145c28880870ca61f7c3968c59129e0e5c44881e3026a17aa043cab10b3e16a4448808703c60e041428221057502962d085a714ca1d2c48c893f01ea1c02050c05d1086021403c808d023a18fc0088879119a014c27780ff0a32217c53281c70e9e1d443b387a118161d6c29e408d85f2021402e884300a601e41a6808d0c7203fc29b84650201023602e8843069a021402984ef1042242c046891f0fb2194c36485a9121a22444a6869306f62b44084408d9216004443c805d1086014c277894f062a0c5c448820501c202344a680de811b02141bd805d1086014c410851f15a204340c389bf09c6259456e82bc810b004443c805d1086014c277807911be208440f88bb05f6021448589c30c4a04543e987df12661cec4b987530e5a253c18a8891040a0234060890d0c5223341a6894d0d26068c28f8ad115ba0e1c4a980a0811b004443c88bb05f60214485805309de270c3ef872d062a081c3ee87a10e1a1d4c08a80e100ba210c47888a7068e02344c184cd0af2241461b85410a7224340d8852d129a054c466805b15ee2e641178254811b021448588bb05f6004443c805309de270c3ef872d129e224447888df1042207c47f851f05c20cd4466408591760bec02e884300a601e407f8085119a241404688a7127a23fc66c813e811b0174421807901fe22ec04288cd069a241417d801100a60c7c04688ff19b2217c0ec838b0a26146c1fd840107222ac4168866501aa034c1f0408d80ba210c03c8085119a) (ReplayFast.packedGroup 6 0x17c1478139001e017c147866309de232408b886b0c22067c188885101ee04f439589471586126a09eca91027a1f820cfc4490a92161202fc00f04a6183c308805e822f003c2c18345069e226441a811704a6183c02fc66300be2c4208bc583001e232414780f30cc613bc241872b128e128420a81c8801f17dc30e86390c6a18dc373819f051a081414a80330222003c10e82df0b06097446488c11106158403482fb051e105422f8345069e19ac18a8899106a0e3c391872b075e189c07981730e76251c08b835906b629542508277059e1bc41e6400f833e003c43a80ff033e0a5432386e70066323446486350c6e1f3c1fc885b0bee15844f1845f069a1bd441f8a9f026a2232007c63902221b9c019828d040a18cc007886b05f6090a007c00f052a29840cf85f701fe158422f8584801f0a3400782950bee06f419580ff0ac106f60cf86e700660a3c31c811105f601e431a8637051a08ac2298295040a18740f483e910d621943fb886d07f2212407b831b0e461cac499873b149a251c02c834d068220b443383af11ee0c0c269835904e209dc1f083c1037a2cda1f4c28d0c6a18dc11583e9052a067c3738033051e18e42fb8647023603fc1a6856108be19ac1f9803a87d31b9c019863902220bec14682050c66090e5c5811f1069009e013824280a7009c02942af804e0aba150c02705410b8601382e08463009c11843dd804e0f72057c027015d020e013808286d3009c1b443e1804e2482031c02700c50f6e013852287b3009c61d43cf804e334a1e6c027163d0f2e0138c7c8793009c35d43c7804e30ca1d6c02707590f1601389928783009c5cd43bf804e1a921bac0270d590cde013837485d7009c362409b804e026a171c0270ee10b0e01386a6854f009c5434223804e1d0a007c00f0032088a14ac28d0c6e18d42da801b00260074373819f0f9e1afc3d585b70caa033c111428d8c6e18d414685b50036007400982d302610a360cf86e700660a3c14686370c6a17dc2b3866b08be0f3a147c69505290a3632c817c84b3116430b834d1131067e373803304b2067a12ec0330389096631a86371626097407f825884bb18d431b8b130bee03fc2b08655019d096631b86350bee15842b285b50b6e08ae00e8b2e844f022c0c0416f89d213ac301411d930a298a08dc69500b1042e349810a813b1a3c0b740698c8e046a014c21d0331009e014883b00d2009c1a088ef005220ec04e887100d6227c17c88d308762044237846d00f20464265878b0f0e1adc39c872102760ca421a80f301c603bc1138661083501a62378c4d1189009e07f8079005220ec02c802711ea0274438846f08e201a43b0876512e61e7465984f911f207345e588c480d311b459a402980d200a447a80ff023500a60348079005206e2034c09d10e211c41a3834d113e231417c803311f2047447a822b1252253c18a80e1111208140be859f1282177c08887c10f6e1d4c62c893f07da29941cb86530362215c03484ef04060c1c0c8808f0e8d08ae07f80a7006623e42388729123e1d9c3a685df07ce2994314859f0b520e5c42b81110ac60724444820307020c1c195411d869a231401988f90d1e04e434784cd02dd027606f809d11ea046c1a7811d1075046e62089e302350476124834b118a00cc00a88f8813b0924323811d069e0d2c1a2883b118a00cc04e88f8823b01e408e883b1886191c06f846f08da2874477822b0996044c08c889f02020cdc2ff80d284571e0c4b387990fce13e433881cd11f21a4c462411d81be01e430c802988de11b426688eb11de13fc23f86b0804f1a543478029006601e408e8847045603ac431811b01fe0a340558647039a239c41388f90d2e009c30a8a1d112a030406989090b7e166c2c9825910fa021c605425980660d1412c825d11560ad43978a12845700a403c811d0066211c147822b11550a3e014803300f2047442380ff051a287405581cd0182034c2df810110fa302c6128a66851b029c07f8a1d0395099e17b82fb0c06190c088425582d6337a08dc0290066243c03c811d0066211c0e686e7014e00cc484811b108e09541468061091a099c301428d81fe029c2118a1d051303040e585930391099e019830d0612044439788aa84ab03fc50e812103f2095211bc20b126100ae0e68a6e805301e408e883511a208dc34b802b10d6311444c82f9188a22644658a1d023200a40ef8739160500ae11b828f0d2e319403c811d049200ac1a8888301fe029c50e80c10396034c2cc85b1065e09e42b0423798ca08dc0cfc6370c6a2c4c0cf423791a201e408e8c6504ce04441448835119608dc12988cb106a0a9c014898b0e1a0e34622828c8513214441a88d1119603ac17d83170e561e840e08cc084cf01e408e8c6511a220d4133860106160c1444c828910a203ac46580290d6e304a144c5191a2e0a9c18c426784ce029c4b8426791a201e408e8c65106a11f424588cb05860a2413384a304a5099e133866285132144075852b00f2070459d811911320a24014872d03aa2a4443542c391a2319403c811d04ce345a159c0df0181099e153825283670ebc1334141899a0d1c0a9405380a61d2c5cc81b302821f7c1614053927e014a157c919127e14bc54483930ce6324c68e429f961a339407c865a849b0dec15782b283a7)))) (q (q (ReplayFast.packedGroup 6 0x79208bcc49022e01620f2c0a701fe03020f0c57b014e03fc06080d30b7e08946b18c0a81630f4c05841d386f600aa0e5c10d066507263ab802a837b0f541b841b593fe061a06fc0df039506ce1c4802a835306ec0e782ea8103003c04088fb0cca144c1d2413b82760e2c0d3c05f04a600dc02c414f899a094a09dc13b0a321a54040413b8a32020401b8252819718ac0d940c98a0e249a052c4e7035214ca046c49702060b6a040c00f0ccd019628684fb01ea324c171402b805621fc032808d11260294065869301022254064884a81970294046889300ca22143fd88830d2e073400a8b450e96246449f83ef1926009c28182f4810302041a580650c1a0194349802b143a02be05380c1039609142c9817c8103020443280af111a01943498895005621fc0528583190e287444781a712d6029c09080c103960e5c088876f0b320df45fc408180ca1a4c015887f05f2225404688930c3e06d4040888d049200ac43f80a5111e28744b581b904de0442040c02b10fe02940468893110a1fec07980810642081c107813b054e032c5f18bce827701ac2bd813b0dca051e07f81428057023444980a5110a1fec0a78883028e21945a2874b123224fc015850307de324c013402b829e220c01580a4829f02bc4468065068203fc05381b9143a042c13480c103f2164c0be86d3039102be046889315560292040c0af1519019603288830102033c4324087943a0912040c0a50af6021c2f1859f029e1dac3868081035f08140be414f8af602940358439082a036607f81c8810f02942bd806b0f821ee43868765010210e410284150261019605280330016051c44a888d10ca021c2bd806b039a178c032859f0bee18ec31e8b131a36159a046c0a5029e220c0a388650c8e036401986af011a22520a7c64701b2033c0d7864701b2053c425886501fe0294035892f0dca1c84053857b148210e42138415048a15920d7c64701b205fe1a08058829f003c1c586650cce144c2d786d6814b05fc0a780a511061a4c1c840a5905e0294432814f111a05fc06c81af10fe28742bd84ff14ee167c07f81f900822b840e441af82fe036432383e30d2e20bc0528865029e223427f88850ff60abc3a5879b0f6e18a41f38111072e063631f818598161b0c29c4181838e15020bfc0ff0c2a053c41780a5022d059e2878a1a829f20bc0a78159899a04e20a7c82f014a053c44a815913060d1c0b1ca1d04c10566417860d021d053e019888302930d34087c4cd03710366449814f1939035e1a681b8814b0d3c0ac839504d621fc05380df069e287406085bf076e2234447847f042a043c0918059112613fc33f80a501ae212c177815b0c060cd4070859f02fa161410f825b055a03640a440d7869e029c06f8a1d018216fc1db888d111e11fc135887f042a043c091889309fe029442582ef066a03840ad859f02fa161410f825b055a035c0a4415b89fe25ec329415981be31040ac814f1129056662180cf069e220c417814780660d8444a413d8c6a08bc0848685035e03f2095c101068619f414585ff06720044140412986ae17bc1ae40fd89ba14ca05ec23b02f608ec1a180bd00e6098c11a818e817b037c0fb40b9891a0b32041c93f02b2020a023c3810846023c023849d074e004c2dc812b14ea293c05c8162812718fc1c080fd17f20a1c1ea83d703ae1a8a02bc833105607ec2ce4041814e158a01bc60b0c1e01a201ac203006a112422781290f1e023c1bd85b103c900d61bd803706ee015c0a380350112190c0b583310116023c16d8348806b080c049818d02ce05943c7804115e600d415e827f08ba02f40544057806e080c34581e102fe059c0e982210f1d00de1bd803703c2015c232808909be137409e8313044e061a09ec05708ca022441c88ab0b3e00dc0f0822b1206056c48784ef04060dec0708185027a211c03c82f9109e06f43988205049a0a9413f85d3030221f41a58c8b0b06097c136418184920b5406a4057806e0784115890302b6243c101837b00ae254c0c081e906de0a8c0c3813d1556211a02bc03703c2080c1bd820500ae0e5c0c083bd011622ac0c380e100821e3c07e8847150a1c8c49982b11211015e01b837b06de0aa402b403782d600dc044405786f60a0c15c83f707fa061c121845f00ae022201bc20302ce00dc3c742438406061c020878f0c1a30445fc40578c86015c12a422b8a2e144404441e98406293c15e82b5011e0a143c783b3011106f627f80f30c9217bc4ec8a8a81ab03fc05380d4833f01e454a415b8a26315a0acc52f07d504f608180fd0f1d04d66008af70c9e0b0a072c36919d1036e0ac815b07c103461ce8bfe816b190c0b580b4817f03ac09a405f80be167c2da85af0b6e071407288c904a62c44266860f0c2220d450e813d10d60d1444c82531196133441a811905f2287409e886b001e199c24584d1110601e446088070242029c0ef80c11446258c11285bf0f56036c16d8329017e13b4088838f0e621cd439b852502e6246439e8767149a1e242658067098e17b4068821104121a841d6835b0d3e2ef421885dc827b15ec0b487070f72177405385bf01810396249813d1196017c2db8883033e01e4403813510d60d1444c8483015e257c08c872312fe1e0c072419f892603cc09ec835069e045e1a3824080bf) (q (ReplayFast.packedGroup 6 0x776032874b14c9066e0af819b02be243c4818c951211066e1248c7f11a20d040574065923201920afc079001e057c0cd820d038e0774180825f0e22211a0eeca650ea21e840e388028337003c3338cc716a1057e007890301ee057c3328d0f0cce08ec663820b0112137c0c988d10682278c2a9826714d9064e0e38b6682bf240c07b83d1051d03ee1ba8796800f084c00380fa825314bc1c9867319260a7c17140998e7624cc17d807907320c94116809902520afc0af862f06b1038e1e183fa809b01340718058809b013443086950d1e064a057c059037203fc50e819b015d064e431803310a1043627f818e809b038c07f81fb0326077441580e300b2043442880330016218c42d8a1d009a09820c9c1fb026210540be859f01c606e40868849162a28742bd81e50b7e064a0fdc0ff014e04344248205143a15ec0f280d30b7e08946058b2104a1066e11381fa81c7038c0cd860d068e0434053823d0b3e021c0be423d81c60d34428803310c6066c3478861021a21241a3884d10a61fcc2bd83ca8337038c1a688510066218c1a3823c81c709641a0804d9056214418f810d10922d143a687650e0e1ba40e688530af601ac6268bc514822a745da8b3701c6066c260804c84b30964152823d943a043411e812d81fe029c50e81a3048a05540698131025a07f413c42a584b20434349835084b3218c0198851068204340d5ca1d015d04360d5834b0b0604340eeca1d0397029c0dc8059021607dc0be41ab90a200cc431858306c220ac1a78c41143a21844c1885b021a07940be85bf0b3e056a0c7c5a90ca61f6c0a9c76701e303c40f2410d8b06081410e810d10a200cc431836110560d3c4c18c4110b6218427f85a90ca61f7c39681d515122132086c583069604340348860821b0d2c2c18bcb10c6170417c821d040a2aca05bc44f092206aa059c31f07c60964349834d0c8e247408883051a3227840c7810d024e04940ee8153054a01b405982cb0f2902ce0ec818f016e01b4059844702e20c3c1f881ca826f086409b431b8dd60baa0b6c229061a20340b68436804b0f6c0124313858211da168c2fb00f2189427f87c2856b05ac049827104060ad4168431184160c54394891f0d661d34001c00304ad0c0e27f82ed022a1f7c07487530e5a0f7450842ff81d6266a17ec845107e13fc23f877f0931007617d80790e7625542c783de8037007400d42f59132228c005883085e3211412e882a8403160c1008b1a85df109c3b08a408037006c009806085ab18f44b1406180c21ec20cec13101fe0b1c589812d12c502d605a82d4805706740154039807200aa058c0b1005500d601a802a8127024c01542e98d9e00aa16bc2f100550b56303802a808f011c01540cd819a00aa119c2330055062e0c5802a805300a401541ff83fe00aa149c29308ad05a61498168802f005c0154095812a00aa166c6d1005506de0db802a858f0eec01542bd93da00aa15dc4f700550ae62ea802a856b2c8c01542b19ace00aa101c20300550ab66a5802a85572c2401542a985262fca153c2d700550a96155802a85470a4c55e408b811600aa150c2930b790a562d9802a851b16c4015408f811e00aa145c38d00550a2615d802a850b16e40154283857a00aa140c5b7005509fe1c1802a8437086c0154221844200aa139c387005509c61c0802a84db24cc0cf42638c6e33b211dc23b0055067600787d4827b09fc01540a3833a028a09bc2c70055019649f8064807700ec1a0811a807720d413680330d5e211c131882d04e209dc416826d00661abc423882b067a20cc09e803b0b5e1b1a01dc647026e00ec1c681b1005609cc1f6413d8d5e211c331813d0d8d09c6138826d00661abc4238263105a09dc41585190676029c07f8a2b0eea28744b1832f01a509de2bd81c714ca1d3c3a887670f42302c2f185bf0b3e268c342427180b209b63478695108e00cc41a4263868a098c423868f1885098e01982df1069034606883ce84bf2e4c015406f838e01bc1f6425d8a0e20d412dc1c714dd01be3a887a100dd0956363829c829f053c1cc8a1d07ce1d2437c81de829f20d40a788c8849f160c43d4129875624cc39d8551057e04a2126cb4514ca20aa121c5a917b9086610c802a84630074009801b081d05062d48c5f151103965ec8a10804b121407240238ea60fb40dd8af707ce1c343968a450416000c564824f009e088a001caf70416009412180030e3a284450f89490045009602d804b07da06c45a283e70416193c16487c70fb61ca42428a91062a038401282ff05fa2804279850309fe0f8446b889b028220da001c04b07da06ec57b83e714ca082c12182eb05861c7438780030462207418a891f0fb200cc011424395ee0fb40dd804b04160f9c3948a89142200cc111402387ce0fb40dd804b05d61c3c00183db14ca1214011822304620396150862301ca0f1a118c2eb0e1e002421e83c90b0d008e03c8a110c4a0bec3b982308007012c0018001004a008c18e8729123e1c743ec8587090a08c211fca1d0cda124c11f423b801e269a10ec21d005508d600a882c845f14b40cb853e845718fc143868c80eb01d40154227894a182c0538423021603041798599110d07ee053828883ef164c06040af81fe02ba01cc58306960ba40ff821d04da00e40ed41e98b7e) (ReplayFast.packedGroup 6 0x1d2c3db83e707da065c01187df0e5a0ed4297839f15ee0b0c16485de804716a463140219232020a00fc20b0b5213fc32986510fbe1d2c38f802306260f9a009c30d0616004c30085ff00ce012401e87ab00421e3402d801f0d1e312202dc2d3081e13fc4d4818f043900f603381d906fa0d3434980e280431804185830d0026012418287ad0bf600f4010404985a61ea457284cd097100f6033804908060abc27f874b0f361edc1f3839703090086009830b061a019c0b98097013a007a009c09500fa040c186830500ce004c0488693014200f405180b50146008417b80890416253c39486b3011a016c551408d86da183c3df814a8113219c43d88750b5213fc54086530282073c0dd87df04121d4c396864f0a5e282a01ec01301420254033810300fa0234186830b060a17ec34685bf0546022405f803d10f621d42d4815a807b0bdc4a787290ece17842ef85790b3e057401e40b5919e226405a886a817f027c081834f025e339a052c09b119d0226044810300fa0284009809501fe00f601e84210542029201ec5ff0aca158401e829303220d940c440a58bfe15842108584811317ec081807d00ce02343468013014217fc224844f0b26022428e80a902ca062401e803f0acd028630080a48123040c03e8067011a004c04a86010bf617fc0508091014b13342f54091814a019c3438091007a00fc05f82a10acd02fe2c98566814b019c081818915ea1474232845f01b1028e038834f06d9028603385fb020601f404680a50d11023614383630141004e033807d020617ec1c2808d17921a3c009866515d60a1c050c36719550256110808f04e201f4081818706d60a240c884e308ca0a34009407d866a01f404a80a100fa01c40518103043e02f41508198817b024450240a181460e1438a80a080fb01f41c280a30bf623ec009851304c601e418040a180f20c0414e407d83b20c1405181d7066a040c03e8899119e21ac0338287016a04f405080bc816b082c0a084ef09fe33e4464407d80ce07440eb8335050e01f405082d901fa08aa03ec0a3066a06c408182f7017a0fb43a5891900fa108c05a894f0b5221ea03ec3ed0e96246417b85ff0ff201f405a40bd84e2023c09e8221056a0a241428012812b09c40478094816b0fb43a58919129e21ec54088748147075c05a802703a2113c05185330455025610d8094816b19b403340a3866a172c03340a183060282044c5cb045501d616680b480bb03dc491805d15a6241a033c06709260e42033c1a1099a019c06b80270066094c467406780ce13340d040678272191c06b869680cb164c031ca1d018100de05c8318806b082c2778519009a29940e381930e921d343a8893101ce24cc38387a1053614f405180628057184c2ad8166804f00ac4818065099a211c4848a1d004e243c01b80350232019c02681c106f1019e01a813b1a2e073439788be804f00d408c88e7104e019c494824b01de009a033c11905f21c8c395891f126629343d087d9033e279c0338c93192231a4162822f0789009e07f803505f2239c4138315040a01d40cf8731127e324c6348027073e339443e80a7058e037a03ac225014e034a032c035063e019412481aa80cb01d442380650056240c01a82f910fa02244878b450e962464494831501c2081426d826507ca2c4a044c87d00ca0f8c32386971ac90196468806510fa0d2c64b40658492019203ac32700cb00d418f81aa80a70a5400d402b8056211c01a839509260c7c120402b80162344015804d1556243c32b869507160192015c00b11a203cc01a805310fa00ac2858b0b090500ae4878695017e00aa029c00b11a20b7c555890e806b014c03a803510fa3494455407580a6243c01a887d115602f442380890e56247c3d087d900ea03240264089806a22ac43e80bd108e014c4878089009a069445f8a11040a00d4455887d020203fc0bd8a1d048d022606482ff0f3501d60448053121e00d4455887d017a069445f891d0b3e01d2044c053121e00d4455887d010a0b2c45f81a50099014e01a887d11560d142c18068806b014c01a8089108e036c423806b0af6073411b40db8016240c02688e7104e02bc48780b3968a1d2c48c893f07de324c6348026815f0a2c007851904bd02b649f8128811300d41f1811e806b2344029804d115602244878035108e22ac1a08249155602bc4814035809a23440568035072209cc0ec8341020a13340a68125024e0a9c0b8833f01160a42056c089121e16a446880ad0ca613fc4818105099a02ca056c7db0ece026e2d48468811323441c5820d0d5e01963328d0f04c616bc04440539156057c029890f00ca23441bf81b3068226f4088820b05f602fc42384cd14da240a032c25b121e13bc1f1800f00ca00dc08f8663108e30ac140406594ca1d34374892f02fe211a029c5070af6239c41380f50136014c032874b0f6e070c1f383ed032e088c16485e0813716842d385a91156057c473882711a2074c08882fb0c4a270c3e987df03361cec39686f71572083c10380db07be0d6c0bb81790582065c05683b901361d1207ac8ab02be239c41386530fbe1f6c3a9872d0ece066c07a88d1022a2a440e9811081eb0f9c1f680f50bb60b241ec419b915603dc0758903108e13340bfc3470371057e0af890f11ce209c0cd817f11a2))) (q (q (ReplayFast.packedGroup 6 0x260c006c34f043a07fc053801103b600fc0218201001900c61cc83e70e921d2c3a7893312321d9c2a882250af603542df85db0b3e20140be4023923224fc18a8653040a01c2004c2f900f2023450c82ec800b056408b4003802a002c42280050006044417d8625147e012441881d51059000e0018005002a002c4228055004e15e42c180230469000e00a8055004e001400588450012000c11a4023862217bc5e94009802a0154013800b0046005c1f182f1190e00242a5830b042e26a416a8b13143a0552004c01500aa009c31f8023002e018405c830d014e180a002c023002e0054005884507c60974178803106a609c41018057000a01840048583036d00c600a800b108a20dc3f7811105f6189401880330fa61f7c39d87530e5a00760ca8af701a22e6418b831505d63394103870f0186031c1af801d04f500ce00a803100162114088891d0b3e06bc2bd82fb062a051c3944031802a002c422811100460f8c12e87ef105a001c3ef891d0b3e00a2003c2fb002a1d4c39680d1062e0c5436a86fb0062001a011c015001621141f1825d106e1fbc01184ff006600d408882ed05f6189407281150fa61f7c07c80e90e761d4c34c819515ee07b40f7835906be0b441cd831b059d00d600a83e30016008c019882d043a211427f849300aa009c17888370fde01e41388035072e0f4c1eb828705ea062c04582f90506167c32987d30fbe24cc39683250a5e24a454481eb01f21a6201ac01507c60154013800b05e2008c1018271006620b410e8583058e124c18387b1055a1dd457e85ff0ac626a42cf841505fa2102019c0150016211427f8055004e20dc3f7802d0e961e6c3db83e707da0e5c0cb8303031a20ca016c9190159009626786128017005402a80270c661a3c0058017004a1fbc41b803b10620be401680010e6224cc48c8749005f027c09a402d857a0ac40888145009900ae2808cef197e0602012c01500aa009c005809c803700044618ac88017005402a80270d1e18cc00d80af0502002c15e804d0cc604442778083038e312449e8867023a150200dc01500aa009c249868f07c6006c012844f196a00ac2cf84cd105a00ec4188a1d029e20cc12a824d02a61d3a012c01500aa009c012868f14560cec3ba84cd056d0096277851904b6013200dc01500aa009c00d84cd0d1e04e200dc025002a0154013868f145620dc01d857b003620c401a833a804b092400a8055004e1a3c65a802b099a00ec09640158066009c00a8a1d00d60782005c00b0066009c140868f1969002e012800b02220134019802714b200ec418868f09260f8c0a782771059009613f802500360a540e480330d1e009a012c51505d1002e11982b900a500261108046800b0c3403a4001802e002417c80010e921d2c48c8cef076a2b242978315013e0824376869d0dfe026400080170e9624641da8ac905f20024677804d062a081401080050aa2089401980270222002c0198027013a0854044400b80160092002c033004e005c005839707320444002802580461a3c1c28cc704a900160198027002602541278a1d008204c40aa84610541000600b800905f20f9c1cc83a10746000448c809f15ee0b0a000c01700120fb41d082f907462bdc161809f123e1f6401287290e3a1c8c3db8c0506ea0bac35e809b0066000400282110a0a1a82002c2f907420e8c57b82c3013e1ca438e872b128e30141ba82eb0d7a026c3878587000a03e403f802f093e12041e385a3005a16342ef400585d61c3c2c380a1079210fc13e400187420e8c16186d905f230143cd80790016000410480a103e209d40f9819f02c22554002853881430a6414b85ab0791027e1da852f16e20c5204dc2f900f213f41e685a30bbe16342c58589005a1c5c38d8955123e123a004c033004e025c3a583e7073200240884097801620dc20284091232248c564886d0b060d3c6208c3911c5002617c8c05009a002c41b8013088210f400483e70c9e2bdc1f6839703521af4387827d012a238c27f85a90ca626bc01640958c7e1a3c1c286a88123120423f84950a6232e407d40058012001426a8631066e0efc27e8cb8811b0e64192408184e20132038c59f0081005e019802711ae205c038801710ea020441f80ff014e027448081dd009a15ec04681110c4a29f42cf8041040a050c3948a10811b18fc049820304e2004c3d48ae500e608840478335057605bc0c34081802e21d446b88170166005c43a80710066009c480832d0102020e31982768103009c1968d68802f01c4019802706c220fc624832d01020134624868f069e087410a80a7002e076c09182010206023c006c00d066a06d2040c21d1902167c0cc40718066009c038832d010221d41b08c49107d02060198071065a009c480863304ee00cc038832d12020134040838502220bec583803300e2009c4808b45013a20fa038c07110ea000e04d87c10ea61c342bd820b000501c62d48a1d00e21edc0784071943a24640388269114501c601980270c8e0d8441f85a91902013450e8583151224a410280e103b605540be8071017a0a82039c13d0379005e1a1810102560ea404f80730556005c3d4407d80f2189417d840a80d303b4154886e80bf017c03440678c3e012202dc28d05ad01261058242807b14440264023908a16a441b87ef0042) (ReplayFast.packedGroup 6 0x18ac0008021000603fc0538011115221ec1d780188023044400080210b3e247401187db171a219a004c027004203fc05381d30022068c20780090461009e21182210261008e07f80a7123a032c3e94021843a0d2c50e800a800703fc053817d0052021a000c0010005007e05380d3018204cc2cc802a803305d4065806b05dd00561a6834b1059003606085930215001e0838ae88007007c0018015006a00540d388cf001a007c00184bd097213bc2458a1d000e02e4090886b0af6054409b4007800e007c0018015001a12e424584bd034e00cc23280d8802f03fc0fb80d8800f001c00f8003002a003425c848b097a00c40e281a7119e287446584ef17d216a432987db0fba1d9c3d080a5186e21ac01382b2800f005400f8003001a12f425c848b0062001c0e24015802a069c467800d003e000c05384231626122c13380190dba005c070859f062e247c3ec8a0d123a006c45682db12c5006600a801f00062c4c053848b04ce108c07f81a7119e13bc270803d12c60b6c01188ad0f6e039408a820501d605f441a859f076e11a44354015803e000c055801508460064254860305ee13bc0d388cf0042009c2c981af03cd008607f80ab00c5006607f80ab00ca005e07f800d003e000c0be807b096e02e450e897503f2091200ac6410b2a005c45682fb034e233c006801f000605f4102807b03ce13bc4e240138c4a2f7a006c01f0006069c50e84cd106a232c00a811911320084435857b119e004c31280ff014e00b400680c10f5616fc00c8bdf0966167c06c4013834e007c0018a1d099a20d4465801502322264010886b022622b4017859f005a003406c87ab0966004a017c01f0006133441a81a7143a232c00a811911320084435806b0af600dc1aa87c1082a00ba00ac01f00060054435802d001a1eac00c84b3006b01ec098402d803e000c50e80ff014e034c06084cd106a232c0fc81fd03ea226413781310ac62634456841d0b26180c4b5801b0389003600f8003099a20d40d38423026208840528b210019006607f801f0006287405380c101a60b740d38019091a068c18486030b3200ac00d8b13038a036401a8284802b287407f80a701a6089406085bf002a069c01680210bb2226413687b4802b28740d3857b10d600840ef8899044a0054399819e802b007c0018a1d0af621ac09080a70af2288c3d580b9005a069c46787d9123a22b45068015018900d601a80d8806f03fc50e80a715be0302017c70d005d00d625d8593052500be00f8003099a20d4035857b04ae08140984021988a04040d6802f004206fa016c1a70472233a00fc01f040a04c420a80ff0082167c02f88cf09fe318c3ec877b1586126200fc01f123e1f64395894701fe017c46784ff18c619342cf85ed15f6036200fc01f14620c5441a82f9068e226200fc0ff00be233c053803510d6124c460880700b200bc18e8315142200b407b82f705f222b43db8899003e00540528603010203741b940358b06017c4678239014e287406085bf02b6233a019c1730a4100c628b804c805f19b434b402b8cda174a013c109004d00863418026803f0f4c013401d8d26009a00dc63d004d005e31d8026802b18fc0134013891a05b2008c30b0199003600a8168801703fc0e540098c8624e2003c54900b5000e00b88c88003002c0018001009a071c0048583069e260c0034009800201340378a1d0012000402680030016005402a8027115200ac00b826100090026001834700160004087804d038e001e00b850100ba0b9a000c01500aa009c0058003000e000400483470762004c00684cd014e02dc26180dd00d10036001817f0001002631f8009099a02c2000c01500aa009c0018001099a0c9c0b180048003001c0058003002a0154013801700020024006886d10f600743fb80210e61003600b801500aa007c411801b11510026009863f04e2024c101807305ca0cd4110808f020626fc0c38191015205ac03680bd0a390006001801500aa009c005800d002a015450e80170016009c03c800905f2000439887371266246404b87890e920144017400185f201e451e8000801304344544007800e0024008801709fe28740c7401d8fee000443340118022001c08882fb001202143ef872d129e000c2668327147e219a008c0070222002404287db0ece16a4001834700220c8c4c14011943a001c004810d002d002600381110016000c004887b049e0d3c4c1826b104622a41cc8a3700010026005800702220bec00488a907322d82004c00b11c6208c0018347143a0042003c1110006002c00380091046238c4548347143a09ac43d801180060044087801680230b843e081e918150026088801500aa01e4004801705da1f4c3c1805109fe0bb43ee87a10a8206ec3ec877b02ae14e43ef87530fa601f408a80e5060603e434c83e703de0e6c04882d0801304440038003002a015401384cd064e00443e987df0ea61cb438680090096013c64287f6801301f439d862505f600740044011899a041408889c309de1b8c603803713d208640ce400980061334193817f10cd001e0b98003006200443128009002e133419387f7000e1f7c32589c30b3e13bc3718037043205f2004c4ff00120bb408a80e5009e07ac3e980f901d201f434c4011863e002c001801500aa009c43d824f069e)) (q (ReplayFast.packedGroup 4 0x1612002c001000e03fc00180a7000a0d3430c8241143a042c0058449002e087c03b4007800203fc0018007003a0092003c007047e000c03c800101fe029c4518901107e0be42d480671566283443a82050fa61f7c3ec834b0262002c58d89330e5a1d9420a842703c624a421a8225175d001e001800100720902001c00302920002001c0010006003c07f80a705be004434a8613143a09140d180d3131a001a001c0ff014e00040088003108a002400e86130c2a287406780150af60914060826f0ac616fc419859f002500260008011000620c417c88450c3e00642cf800d105a01240118285051a04443ba86430011006600080110006211441882f902fa0814559817d01fe000400880a70042021a008c0ff014e0d045c18a1d0c32007400580c10216007c2278593002e02ec02282f3086d000e00080ff014e000c00e8613143a033c12280c10346034c2b18565131a164c0fe8b13003604fa001c0ff014e000c008806501fe000400680a7054210740438130801b03fc05380cf0696287400686188023000c07f80a702fa021c0be80d9008a081407f8001014e033c1a58975143a186405c832b0182042c2278599086e0bdc1868ab3022222a44b58906800703fc00080a700060a141468021002200241148643026208c412240118222) (ReplayFast.packedGroup 1 0x2000c00282df02360d041204005800a03fc00180a700020d045c18619143a030408584490b26))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2376014 : (runProg 6 (evenMask 217) (s2376014,get4 s2376014 0) p2376014).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h24 h26 h28 h30 h36 h44 h48 h50 h51 h56 h58 h64 h90 h100 h107 h114 h122 h123 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2376014 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3906,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z856 65),Z1658,(R u121 Z2944 121)⟩,⟨⟨Z267,Z4001,Z267,Z267⟩,Z1054,(R u57 Z2070 57),Z3245⟩,⟨⟨Z473,Z4138,Z473,Z473⟩,(R u57 Z1248 57),(R u48 Z2342 48),Z3501⟩,⟨Z682,Z1534,(R u124 Z2682 124),Z3715⟩⟩,⟨⟨⟨Z35,(R Z3930 u51 51),Z35,Z35⟩,(R u114 Z909 114),(R u114 Z1757 114),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z321 71),Z4040,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1104,(R (R Z2143 u44 44) u58 58),Z3322⟩,⟨Z515,Z1358,(R Z2379 u112 112),Z3540⟩,⟨(R u71 Z739 71),Z1558,(R u56 Z2755 56),Z3762⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3952 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,Z964,(R u37 Z1883 37),(R u121 Z3149 121)⟩,⟨⟨(R u1 Z389 1),Z4065,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1143 7),Z2188,Z3380⟩,⟨Z576,(R u124 Z1427 124),(R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64),Z3609⟩,⟨(R u48 Z771 48),Z1582,(R u56 Z2808 56),Z3832⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3978,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1006,(R u101 Z1937 101),Z3204⟩,⟨⟨Z440,(R Z4094 u51 51),Z440,Z440⟩,Z1177,(R u101 Z2310 101),Z3433⟩,⟨(R Z625 u5 5),Z1473,(R (R u114 Z2588 114) u122 122),Z3652⟩,⟨(R Z807 u112 112),Z1605,(R (R u56 (R (R Z2884 u24 24) u40 40) 56) u64 64),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3910,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u26 Z869 26),(R u37 (R u1 Z1677 1) 37),(R u57 Z3015 57)⟩,⟨⟨Z285,Z4006,Z285,Z285⟩,Z1064,(R u57 Z2083 57),(R Z3260 u123 123)⟩,⟨⟨Z484,(R Z4146 u107 107),Z484,Z484⟩,(R u121 Z1277 121),Z2346,Z3512⟩,⟨Z700,Z1541,(R u37 Z2712 37),Z3722⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3938,(R u1 Z39 1),(R u1 Z39 1)⟩,Z922,(R Z1791 u51 51),(R u57 Z3117 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4048,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1108,Z2148,Z3326⟩,⟨Z531,(R Z1365 u28 28),(R u48 Z2385 48),Z3568⟩,⟨(R u71 Z746 71),Z1563,(R u56 Z2768 56),Z3774⟩⟩,⟨⟨⟨Z88,Z3960,Z88,Z88⟩,Z970,(R u101 Z1892 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u1 Z398 1),Z4070,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1149 7),(R Z2194 u44 44),Z3386⟩,⟨Z593,Z1437,(R u121 (R u114 Z2519 114) 121),Z3614⟩,⟨Z775,Z1586,Z2843,Z3854⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3983,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1020,(R u101 Z1941 101),(R Z3209 u122 122)⟩,⟨⟨(R u26 Z450 26),Z4102,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1219,(R u101 Z2320 101),Z3439⟩,⟨Z632,Z1487,(R (R u114 Z2593 114) u122 122),Z3658⟩,⟨Z811,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z2921 57),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3917,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u26 Z881 26),(R u101 (R u65 Z1703 65) 101),(R u124 Z3098 124)⟩,⟨⟨Z291,(R Z4012 u51 51),Z291,Z291⟩,(R Z1075 u69 69),(R Z2112 u107 107),Z3294⟩,⟨(R Z492 u90 90),(R u26 Z1296 26),Z2362,Z3521⟩,⟨Z704,(R Z1548 u90 90),Z2722,Z3752⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3943,(R u1 Z43 1),(R u1 Z43 1)⟩,Z944,(R u36 Z1828 36),Z3129⟩,⟨⟨(R (R Z360 u24 24) u40 40),Z4052,(R (R Z360 u24 24) u40 40),(R (R Z360 u24 24) u40 40)⟩,Z1121,Z2156,Z3333⟩,⟨Z546,Z1388,Z2408,Z3574⟩,⟨Z758,Z1568,(R u114 Z2786 114),Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3965,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z992 u24 24) u28 28),(R u101 (R Z1904 u69 69) 101),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u65 Z421 65),Z4078,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1163 71),Z2276,Z3401⟩,⟨Z597,(R Z1441 u90 90),(R u121 Z2532 121),Z3618⟩,⟨Z785,Z1591,(R Z2855 u120 120),Z3870⟩⟩,⟨⟨⟨Z181,Z3988,Z181,Z181⟩,Z1025,(R u37 (R u7 Z1974 7) 37),Z3230⟩,⟨⟨Z455,(R Z4122 u51 51),Z455,Z455⟩,(R Z1231 u120 120),(R u48 Z2330 48),Z3449⟩,⟨(R Z651 u69 69),Z1495,(R Z2642 u123 123),Z3665⟩,⟨(R u1 Z823 1),Z1636,(R u57 Z2927 57),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3922,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u114 Z897 114),(R u36 Z1727 36),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨(R u7 Z314 7),Z4035,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z1098 u24 24) u30 30),(R (R Z2138 u44 44) u58 58),Z3317⟩,⟨Z503,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2374,Z3528⟩,⟨(R u7 Z722 7),Z1554,(R u101 Z2740 101),Z3758⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3947,(R u65 Z65 65),(R u65 Z65 65)⟩,Z950,(R (R (R u36 Z1844 36) u40 40) u44 44),(R u121 Z3138 121)⟩,⟨⟨(R u71 Z367 71),(R Z4057 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1126,(R Z2167 u122 122),Z3341⟩,⟨(R (R Z569 u28 28) u44 44),(R Z1392 u123 123),(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64),Z3579⟩,⟨(R u48 Z765 48),Z1578,(R u114 Z2798 114),Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3970,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z998,(R u37 Z1913 37),Z3193⟩,⟨⟨(R u65 Z428 65),Z4086,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1171 71),(R u37 Z2294 37),Z3425⟩,⟨Z605,(R Z1469 u30 30),(R u114 Z2574 114),Z3635⟩,⟨Z796,Z1597,(R (R u56 (R Z2880 u40 40) 56) u64 64),Z3876⟩⟩,⟨⟨⟨Z247,(R Z3994 u51 51),Z247,Z247⟩,Z1041,(R u101 (R u71 Z2000 71) 101),(R Z3234 u64 64)⟩,⟨⟨(R u26 Z460 26),Z4130,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u57 (R u26 Z1239 26) 57),Z2336,Z3488⟩,⟨(R Z677 u30 30),Z1499,Z2647,Z3708⟩,⟨(R u65 Z845 65),Z1654,(R u121 Z2940 121),Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3907,(R u1 Z7 1),(R u1 Z7 1)⟩,Z859,Z1659,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z269 u5 5),Z4002,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1056,(R u57 Z2074 57),Z3246⟩,⟨⟨Z477,Z4139,Z477,Z477⟩,(R u57 Z1251 57),(R u48 Z2343 48),Z3505⟩,⟨Z694,Z1535,(R u124 (R u114 Z2688 114) 124),Z3716⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3935,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z911 u90 90),(R u114 Z1758 114),(R u57 Z3111 57)⟩,⟨⟨(R u71 Z327 71),Z4041,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1105,Z2144,Z3323⟩,⟨Z519,(R Z1362 u28 28),(R Z2381 u112 112),Z3563⟩,⟨(R u71 Z740 71),Z1559,(R u56 Z2757 56),Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3955 u51 51),(R u65 Z70 65),(R u65 Z70 65)⟩,Z966,(R u37 (R Z1888 u5 5) 37),(R u121 Z3150 121)⟩,⟨⟨(R u1 Z392 1),Z4066,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1145 7),Z2189,Z3382⟩,⟨Z579,Z1428,Z2488,Z3610⟩,⟨Z772,Z1583,(R u56 Z2810 56),Z3833⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3979,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1012,(R u101 Z1938 101),(R Z3205 u122 122)⟩,⟨⟨(R u26 Z443 26),Z4099,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1209,(R u101 Z2311 101),Z3434⟩,⟨Z626,Z1474,(R (R u114 Z2589 114) u122 122),Z3653⟩,⟨(R Z808 u112 112),Z1606,(R (R u56 (R (R Z2885 u24 24) u40 40) 56) u64 64),Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3912,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u26 Z875 26),(R u37 (R u1 Z1678 1) 37),(R u124 Z3095 124)⟩,⟨⟨Z287,Z4007,Z287,Z287⟩,Z1067,(R u121 Z2096 121),(R Z3262 u123 123)⟩,⟨⟨(R Z487 u90 90),(R Z4160 u51 51),(R Z487 u90 90),(R Z487 u90 90)⟩,(R u121 Z1279 121),Z2348,Z3514⟩,⟨Z701,Z1542,(R u37 Z2714 37),Z3724⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3939,(R u1 Z40 1),(R u1 Z40 1)⟩,Z928,(R (R Z1813 u100 100) u107 107),(R u57 Z3118 57)⟩,⟨⟨Z334,Z4049,Z334,Z334⟩,Z1109,Z2150,Z3327⟩,⟨(R Z541 u107 107),(R Z1366 u28 28),(R u48 Z2388 48),Z3569⟩,⟨(R u71 Z748 71),Z1564,(R u56 Z2769 56),Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3961,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z973,(R u101 Z1898 101),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z410,(R Z4071 u107 107),Z410,Z410⟩,(R Z1151 u24 24),(R Z2195 u44 44),Z3388⟩,⟨Z594,(R u124 Z1438 124),(R u121 (R u114 Z2523 114) 121),Z3615⟩,⟨(R u48 Z776 48),Z1588,Z2847,Z3861⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3984,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1021,Z1957,(R Z3210 u122 122)⟩,⟨⟨(R u26 Z452 26),Z4114,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1220,(R u101 Z2322 101),Z3443⟩,⟨Z635,Z1490,Z2627,Z3660⟩,⟨(R u1 Z814 1),(R (R (R Z1631 u24 24) u28 28) u64 64),(R u57 Z2922 57),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3919,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z887 u50 50),(R u101 (R u65 Z1704 65) 101),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨Z293,Z4015,Z293,Z293⟩,Z1076,Z2117,(R u124 Z3297 124)⟩,⟨Z493,(R (R (R u26 Z1309 26) u28 28) u30 30),Z2365,Z3522⟩,⟨Z705,(R Z1551 u90 90),(R u101 Z2729 101),Z3753⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3944,(R u1 Z45 1),(R u1 Z45 1)⟩,Z945,(R (R (R u36 Z1839 36) u40 40) u44 44),(R u121 Z3132 121)⟩,⟨⟨(R u71 Z361 71),Z4054,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1123,Z2158,Z3335⟩,⟨Z547,(R Z1389 u123 123),(R (R Z2430 u107 107) u112 112),Z3575⟩,⟨Z761,Z1569,Z2788,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3966,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z994 u28 28),Z1905,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u65 Z422 65),Z4081,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1165 71),(R u37 Z2278 37),Z3412⟩,⟨Z598,Z1447,(R u114 Z2568 114),Z3619⟩,⟨Z787,Z1592,(R Z2856 u120 120),Z3873⟩⟩,⟨⟨⟨Z184,Z3989,Z184,Z184⟩,Z1028,(R u101 (R u71 Z1988 71) 101),Z3231⟩,⟨⟨(R u26 Z456 26),(R Z4123 u51 51),(R u26 Z456 26),(R u26 Z456 26)⟩,(R Z1232 u120 120),(R u48 Z2332 48),Z3452⟩,⟨Z652,Z1496,(R Z2644 u123 123),Z3666⟩,⟨(R u1 Z830 1),Z1644,(R u57 Z2928 57),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3923 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,Z902,(R Z1737 u50 50),(R u124 (R Z3103 u123 123) 124)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4036,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1100 u24 24) u30 30),(R (R Z2140 u44 44) u58 58),Z3318⟩,⟨Z509,(R (R (R u26 Z1313 26) u30 30) u58 58),Z2375,Z3530⟩,⟨(R u7 Z723 7),Z1555,(R u101 Z2742 101),Z3759⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3949,(R u65 Z66 65),(R u65 Z66 65)⟩,Z952,(R u37 Z1873 37),(R u121 Z3142 121)⟩,⟨⟨(R u71 Z368 71),(R Z4060 u51 51),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1127,(R Z2168 u122 122),Z3372⟩,⟨(R (R Z570 u28 28) u44 44),(R Z1393 u123 123),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3589⟩,⟨(R u48 Z768 48),Z1579,Z2799,Z3829⟩⟩,⟨⟨⟨Z141,Z3971,Z141,Z141⟩,Z999,(R u101 Z1933 101),Z3198⟩,⟨⟨(R u65 Z430 65),(R Z4087 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1172 71),Z2299,Z3427⟩,⟨Z609,(R Z1470 u30 30),(R u114 Z2579 114),Z3641⟩,⟨Z798,Z1598,(R (R u56 (R Z2881 u24 24) 56) u64 64),Z3877⟩⟩,⟨⟨⟨Z261,Z3997,Z261,Z261⟩,(R Z1046 u5 5),(R (R (R Z2058 u100 100) u112 112) u120 120),(R Z3235 u64 64)⟩,⟨⟨Z462,Z4131,Z462,Z462⟩,(R u57 (R u26 Z1242 26) 57),Z2339,Z3491⟩,⟨(R Z678 u30 30),Z1528,(R u56 (R u36 Z2666 36) 56),Z3710⟩,⟨(R u65 Z849 65),Z1655,(R u121 Z2941 121),Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3908,(R u1 Z10 1),(R u1 Z10 1)⟩,Z864,(R u37 (R u1 Z1666 1) 37),(R u57 Z3011 57)⟩,⟨⟨(R Z272 u5 5),Z4003,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1058,(R u57 Z2076 57),(R Z3258 u123 123)⟩,⟨⟨Z479,(R (R Z4142 u51 51) u107 107),Z479,Z479⟩,(R u121 Z1274 121),(R u48 Z2344 48),Z3509⟩,⟨Z696,Z1536,(R u37 Z2703 37),Z3719⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3936,(R u1 Z37 1),(R u1 Z37 1)⟩,Z917,(R Z1760 u100 100),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z328 71),(R Z4042 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1106,Z2145,Z3324⟩,⟨Z522,(R Z1363 u28 28),Z2382,Z3564⟩,⟨(R u71 Z742 71),Z1560,Z2762,Z3764⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3958,(R u65 Z71 65),(R u65 Z71 65)⟩,Z968,(R u101 Z1890 101),Z3155⟩,⟨⟨(R u1 Z395 1),Z4068,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u7 Z1146 7),(R Z2191 u44 44),Z3384⟩,⟨Z581,(R u124 Z1429 124),(R (R Z2511 u50 50) u51 51),Z3611⟩,⟨(R u48 Z773 48),Z1584,(R u56 Z2815 56),Z3835⟩⟩,⟨⟨⟨Z158,Z3980,Z158,Z158⟩,Z1017,(R u101 Z1939 101),(R Z3206 u122 122)⟩,⟨⟨Z444,Z4100,Z444,Z444⟩,Z1210,(R u101 Z2313 101),Z3436⟩,⟨Z628,Z1479,(R (R u114 Z2591 114) u122 122),Z3654⟩,⟨(R Z809 u112 112),(R (R (R Z1627 u24 24) u28 28) u30 30),(R u57 Z2919 57),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3913,(R u65 Z19 65),(R u65 Z19 65)⟩,Z876,(R u101 (R u65 Z1692 65) 101),(R u124 Z3096 124)⟩,⟨⟨Z288,Z4008,Z288,Z288⟩,(R Z1072 u69 69),(R u121 Z2100 121),(R Z3263 u123 123)⟩,⟨⟨(R Z489 u90 90),(R Z4161 u51 51),(R Z489 u90 90),(R Z489 u90 90)⟩,(R u121 Z1280 121),Z2349,Z3515⟩,⟨Z702,Z1546,(R u37 Z2716 37),Z3733⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3940,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z940 u51 51),(R u36 Z1821 36),(R u57 Z3123 57)⟩,⟨⟨(R u7 Z336 7),Z4050,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1110,Z2152,Z3328⟩,⟨(R Z544 u107 107),Z1368,(R u48 Z2389 48),Z3570⟩,⟨(R u71 Z749 71),Z1565,Z2773,Z3809⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3963,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z974,(R u101 Z1899 101),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u65 Z415 65),(R Z4074 u51 51),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1158 71),(R u124 Z2265 124),Z3390⟩,⟨Z595,(R u124 Z1439 124),(R u121 Z2525 121),Z3616⟩,⟨(R u48 Z777 48),Z1589,Z2850,Z3866⟩⟩,⟨⟨⟨Z178,Z3985,Z178,Z178⟩,Z1022,(R u37 (R u7 Z1971 7) 37),Z3211⟩,⟨⟨Z453,Z4115,Z453,Z453⟩,Z1222,Z2325,Z3445⟩,⟨Z644,Z1493,Z2633,Z3661⟩,⟨(R u1 Z817 1),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R u57 Z2924 57),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3920,(R u65 Z25 65),(R u65 Z25 65)⟩,Z891,Z1712,(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨(R Z296 u69 69),Z4016,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1095,Z2124,(R u124 Z3303 124)⟩,⟨Z496,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2372,Z3524⟩,⟨(R u7 Z707 7),(R Z1552 u90 90),(R u101 Z2734 101),Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3945,(R u65 Z63 65),(R u65 Z63 65)⟩,Z947,(R (R (R u36 Z1840 36) u40 40) u44 44),(R u121 Z3136 121)⟩,⟨⟨(R u71 Z362 71),Z4055,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1124,(R Z2164 u122 122),Z3337⟩,⟨Z548,(R Z1390 u123 123),(R (R Z2433 u107 107) u112 112),Z3577⟩,⟨(R u48 Z762 48),Z1571,(R u114 Z2796 114),Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3967,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z995 u24 24) u28 28),(R u37 Z1910 37),Z3186⟩,⟨⟨(R u65 Z424 65),Z4083,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1167 71),(R u37 Z2290 37),Z3415⟩,⟨Z599,Z1461,(R u114 Z2570 114),Z3620⟩,⟨Z790,Z1594,(R Z2857 u120 120),Z3874⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3990,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1030,(R u101 (R u71 Z1997 71) 101),(R Z3232 u64 64)⟩,⟨⟨(R u26 Z457 26),Z4128,(R u26 Z457 26),(R u26 Z457 26)⟩,(R Z1233 u120 120),(R u48 Z2333 48),Z3456⟩,⟨Z654,Z1497,(R Z2645 u123 123),Z3670⟩,⟨(R u65 Z840 65),Z1652,(R (R u57 Z2929 57) u58 58),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3924 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u114 Z903 114),(R u114 Z1755 114),Z3105⟩,⟨⟨(R u71 Z319 71),Z4037,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1102 u24 24) u30 30),(R (R Z2141 u44 44) u58 58),Z3319⟩,⟨Z512,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z2376 u112 112),Z3531⟩,⟨(R u7 Z725 7),Z1556,Z2748,Z3760⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3950,(R u65 Z67 65),(R u65 Z67 65)⟩,Z958,(R u37 Z1874 37),(R u121 Z3143 121)⟩,⟨⟨Z386,Z4063,Z386,Z386⟩,Z1128,(R Z2169 u122 122),Z3373⟩,⟨(R (R Z571 u28 28) u44 44),Z1425,(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3591⟩,⟨Z769,Z1580,(R Z2803 u120 120),Z3830⟩⟩,⟨⟨⟨Z152,(R Z3972 u107 107),Z152,Z152⟩,Z1001,(R u101 Z1934 101),Z3199⟩,⟨⟨(R u65 Z431 65),(R Z4088 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1174 71),(R u101 Z2304 101),Z3428⟩,⟨(R Z620 u5 5),(R Z1471 u30 30),(R u114 Z2580 114),Z3645⟩,⟨Z801,Z1603,(R u56 (R (R Z2882 u24 24) u40 40) 56),Z3878⟩⟩,⟨⟨⟨Z264,Z3998,Z264,Z264⟩,(R Z1049 u5 5),Z2064,(R Z3236 u64 64)⟩,⟨⟨Z467,(R Z4132 u107 107),Z467,Z467⟩,(R u57 (R u26 Z1244 26) 57),(R u48 Z2340 48),Z3495⟩,⟨Z679,Z1529,(R u124 (R u114 Z2675 114) 124),Z3712⟩,⟨(R u65 Z851 65),Z1656,(R u121 Z2942 121),Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3909,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u26 Z866 26),(R u37 (R u1 Z1672 1) 37),(R u57 Z3012 57)⟩,⟨⟨Z284,Z4004,Z284,Z284⟩,Z1060,(R u57 Z2080 57),(R Z3259 u123 123)⟩,⟨⟨Z481,(R Z4145 u107 107),Z481,Z481⟩,(R u121 Z1276 121),(R u48 Z2345 48),Z3510⟩,⟨Z699,Z1540,(R u37 Z2710 37),Z3721⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3937,(R u1 Z38 1),(R u1 Z38 1)⟩,Z919,Z1765,(R u57 Z3116 57)⟩,⟨⟨(R u71 Z330 71),(R Z4045 u51 51),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1107,Z2147,Z3325⟩,⟨Z525,(R Z1364 u28 28),(R u48 Z2383 48),Z3566⟩,⟨(R u71 Z745 71),Z1562,(R u56 Z2767 56),Z3769⟩⟩,⟨⟨⟨Z87,Z3959,Z87,Z87⟩,Z969,(R u101 Z1891 101),Z3158⟩,⟨⟨(R u1 Z396 1),Z4069,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1148 7),(R Z2193 u44 44),Z3385⟩,⟨Z588,(R u124 Z1430 124),(R u121 (R u114 Z2516 114) 121),Z3613⟩,⟨(R u48 Z774 48),Z1585,(R Z2832 u51 51),Z3841⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3982,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1018,(R u101 Z1940 101),(R Z3207 u122 122)⟩,⟨⟨(R u26 Z446 26),Z4101,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1213,(R u101 Z2317 101),Z3437⟩,⟨Z631,Z1485,(R (R u114 Z2592 114) u122 122),Z3656⟩,⟨(R Z810 u112 112),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R u57 Z2920 57),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3914,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u26 Z878 26),(R u101 (R u65 Z1698 65) 101),(R u124 Z3097 124)⟩,⟨⟨Z290,(R Z4009 u107 107),Z290,Z290⟩,(R Z1074 u69 69),(R u121 Z2109 121),(R u124 Z3291 124)⟩,⟨⟨(R Z490 u90 90),Z4167,(R Z490 u90 90),(R Z490 u90 90)⟩,(R Z1282 u90 90),Z2361,Z3519⟩,⟨Z703,(R Z1547 u90 90),(R u37 Z2719 37),Z3739⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3941,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z943 u51 51),(R u36 Z1822 36),(R u57 Z3124 57)⟩,⟨⟨(R u7 Z339 7),Z4051,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1117,Z2154,Z3331⟩,⟨(R Z545 u107 107),Z1369,(R u48 Z2392 48),Z3572⟩,⟨(R u71 Z751 71),Z1566,(R u114 Z2784 114),Z3820⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3964,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z991 u24 24) u28 28),(R u101 Z1901 101),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u65 Z418 65),Z4077,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1161 71),(R (R (R Z2271 u100 100) u107 107) u112 112),Z3395⟩,⟨Z596,(R u124 Z1440 124),(R u121 Z2529 121),Z3617⟩,⟨(R u48 Z778 48),Z1590,(R Z2853 u120 120),Z3868⟩⟩,⟨⟨⟨Z179,Z3986,Z179,Z179⟩,Z1023,(R u37 (R u7 Z1973 7) 37),Z3229⟩,⟨⟨(R u26 Z454 26),(R Z4116 u107 107),(R u26 Z454 26),(R u26 Z454 26)⟩,Z1225,Z2329,Z3446⟩,⟨(R Z647 u69 69),Z1494,(R Z2641 u123 123),Z3663⟩,⟨(R u1 Z821 1),Z1635,(R u57 Z2925 57),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3921,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u114 Z894 114),(R u36 Z1723 36),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨⟨(R u7 Z304 7),Z4034,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1097 u24 24) u30 30),Z2135,(R (R Z3314 u112 112) u120 120)⟩,⟨Z499,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2373,Z3527⟩,⟨(R u7 Z713 7),Z1553,(R u101 Z2736 101),Z3757⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3946,(R u65 Z64 65),(R u65 Z64 65)⟩,Z948,(R (R (R u36 Z1843 36) u40 40) u44 44),(R u121 Z3137 121)⟩,⟨⟨(R u71 Z366 71),Z4056,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1125,(R Z2166 u122 122),Z3339⟩,⟨Z551,(R Z1391 u123 123),(R u48 Z2439 48),Z3578⟩,⟨Z764,Z1572,(R u114 Z2797 114),Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3969,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z996 u24 24) u28 28),(R u37 Z1912 37),Z3188⟩,⟨⟨(R u65 Z427 65),Z4085,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1169 71),(R u37 Z2291 37),Z3424⟩,⟨Z602,(R Z1468 u30 30),(R u114 Z2573 114),Z3632⟩,⟨Z795,Z1595,(R u56 Z2860 56),Z3875⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z3991 u107 107),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1032,(R u101 (R u71 Z1999 71) 101),(R Z3233 u64 64)⟩,⟨⟨(R u26 Z459 26),Z4129,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1235,Z2335,Z3458⟩,⟨(R Z675 u30 30),Z1498,(R Z2646 u123 123),Z3707⟩,⟨(R u65 Z843 65),Z1653,(R u121 Z2939 121),Z3899⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3929 u51 51),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u114 Z906 114),Z1756,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z320 71),Z4039,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1103,(R Z2142 u58 58),Z3321⟩,⟨Z514,Z1341,(R Z2378 u112 112),Z3534⟩,⟨(R u71 Z736 71),Z1557,Z2753,Z3761⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3951,(R u65 Z68 65),(R u65 Z68 65)⟩,Z961,(R u37 Z1876 37),(R u121 Z3144 121)⟩,⟨⟨Z387,Z4064,Z387,Z387⟩,(R u7 Z1141 7),Z2187,Z3375⟩,⟨(R (R Z572 u28 28) u44 44),Z1426,(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3596⟩,⟨Z770,Z1581,Z2806,Z3831⟩⟩,⟨⟨⟨Z155,(R Z3975 u51 51),Z155,Z155⟩,Z1004,(R u101 Z1936 101),Z3200⟩,⟨⟨Z436,(R Z4093 u51 51),Z436,Z436⟩,(R u71 Z1175 71),(R u101 Z2307 101),Z3432⟩,⟨(R Z621 u5 5),(R Z1472 u30 30),(R u114 Z2583 114),Z3651⟩,⟨(R Z806 u112 112),Z1604,(R (R u56 (R (R Z2883 u24 24) u40 40) 56) u64 64),Z3879⟩⟩,⟨⟨⟨Z266,Z4000,Z266,Z266⟩,Z1051,(R u57 Z2067 57),Z3239⟩,⟨⟨Z470,(R Z4135 u51 51),Z470,Z470⟩,(R u57 (R u26 Z1245 26) 57),(R u48 Z2341 48),Z3500⟩,⟨Z680,Z1530,(R u114 Z2677 114),Z3713⟩,⟨(R u65 Z853 65),Z1657,(R u121 Z2943 121),Z3905⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2376014 ok2376014)
