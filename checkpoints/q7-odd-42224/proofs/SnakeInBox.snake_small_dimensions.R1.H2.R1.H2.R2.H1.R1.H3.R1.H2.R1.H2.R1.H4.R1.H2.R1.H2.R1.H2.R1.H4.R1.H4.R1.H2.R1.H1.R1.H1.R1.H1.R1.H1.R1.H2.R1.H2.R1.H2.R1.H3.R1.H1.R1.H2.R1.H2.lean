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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3424627) (lf 286725) (lf 286725)) (lf 106113677910173) (lf 105015911309471) (lf 3014766)) (node (node (lf 24740957888517) (lf 92369446043676) (lf 24740957888517) (lf 24740957888517)) (lf 92919941079177) (lf 6241755205) (lf 139105067180221)) (node (node (lf 1946329093) (lf 14227767363) (lf 1946329093) (lf 1946329093)) (lf 12819226791) (lf 1794139) (lf 3227927)) (node (lf 102814874558611) (lf 1531963) (lf 15906660549) (lf 3473729))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (lf 6644129827) (lf 141300197744817) (lf 1859795)) (node (node (lf 1187975) (lf 105564391079976) (lf 1187975) (lf 1187975)) (lf 58827831877675) (lf 778319) (lf 14093884494345342271550)) (node (node (lf 47830433718291) (lf 14227783764) (lf 47830433718291) (lf 47830433718291)) (lf 417827) (lf 6241869909) (lf 3440927)) (node (lf 121508719763613) (lf 9224227824150619963546) (lf 1612353545167454246) (lf 3293515))) (node (node (node (lf 11074117765) (lf 12482723847) (lf 11074117765) (lf 11074117765)) (lf 10773096719422698307588) (lf 1859779) (lf 17181638840)) (node (node (lf 11879456905) (lf 116559775957036) (lf 11879456905) (lf 11879456905)) (lf 1351139264859291684) (lf 14698569875) (lf 3195139)) (node (lf 1253401) (lf 169328146415636) (lf 121510733455517) (lf 3260715)) (node (lf 6375596059) (lf 1135011022429847708) (lf 9224444023324234498218) (lf 3539287))) (node (node (node (lf 22541666164741) (lf 17046683655) (lf 22541666164741) (lf 22541666164741)) (lf 3691307043) (lf 630851) (lf 16980599003)) (node (node (lf 14161191059) (lf 13087752250) (lf 14161191059) (lf 14161191059)) (lf 8707709976289488486540) (lf 119311307415701) (lf 3178765)) (node (lf 119309428072601) (lf 855785096552530086) (lf 122610177917086) (lf 3408183)) (node (lf 35736342749213) (lf 69823216705567) (lf 1135037413930401964) (lf 3424615)))) (node (node (node (node (lf 548899) (lf 3449251) (lf 548899) (lf 548899)) (lf 106113677893777) (lf 140200551833775) (lf 974931)) (node (node (lf 9887797121271134789636) (lf 105563585773596) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 101716168335497) (lf 12249124504285601103884) (lf 139104127525053)) (node (node (lf 86321931657363) (lf 16912449603) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783085) (lf 6376087579) (lf 3408153)) (node (lf 981871590655615122) (lf 11585104751532957909018) (lf 15637979301) (lf 3178821))) (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (lf 12013838499) (lf 9445602264933595545776) (lf 1040503)) (node (node (lf 1433735) (lf 13892911144) (lf 1433735) (lf 1433735)) (lf 102816082665643) (lf 1958095) (lf 140204578693311)) (node (node (lf 47832446984211) (lf 17046683734) (lf 47832446984211) (lf 47832446984211)) (lf 3959840803) (lf 68725718605853) (lf 3195173)) (node (lf 6936696433977169445004) (lf 106115557187741) (lf 1908905) (lf 3277139))) (node (node (node (lf 13221798021) (lf 1597447) (lf 13221798021) (lf 13221798021)) (lf 95119098552453) (lf 11953868503918561476612) (lf 8523849851)) (node (node (lf 7674638256168252833928) (lf 102266795671606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103915728511147) (lf 51132995510293) (lf 3285391)) (node (lf 18143619751945) (lf 34638307581975) (lf 139103053717661) (lf 3391789)) (node (lf 86441664369572614550798358) (lf 35738356244527) (lf 68726792478765) (lf 3244383))) (node (node (node (lf 1677860873) (lf 94568200896536) (lf 1677860873) (lf 1677860873)) (lf 100617059377319) (lf 12175328519692063703106) (lf 17114816699)) (node (node (lf 7748434236364146507923) (lf 12482953274) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449468971) (lf 972894631594852500) (lf 3162383)) (node (lf 7969822186296669536392) (lf 855784546461073558) (lf 193520355475488) (lf 3522871)) (node (lf 4362346527) (lf 96114251527134608588390430) (lf 7449960495) (lf 3441003)))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 1335429) (lf 1335429)) (lf 864779649745649808) (lf 9371810785588483047582) (lf 1007667)) (node (node (lf 112710479126669) (lf 13892812828) (lf 112710479126669) (lf 112710479126669)) (lf 8560118009301034123428) (lf 15906480325) (lf 1139548160517701820)) (node (node (lf 117108525703317) (lf 14227767375) (lf 117108525703317) (lf 117108525703317)) (lf 106114751766673) (lf 14832853203) (lf 3522841)) (node (lf 18143888236557) (lf 103916399648923) (lf 129757540286628) (lf 3408201))) (node (node (node (lf 2483200005) (lf 10469212167) (lf 2483200005) (lf 2483200005)) (lf 8338730055520019054755) (lf 9445602263833815416992) (lf 974903)) (node (node (lf 927837191354318982) (lf 139649252048936) (lf 927837191354318982) (lf 927837191354318982)) (lf 102816082649251) (lf 6107603027) (lf 1153061708313116862)) (node (lf 84023517546408279781031942) (lf 12282388627) (lf 8389369933) (lf 3375401)) (node (lf 8117414155484147122316) (lf 139100906021021) (lf 7449960547) (lf 3473749))) (node (node (node (lf 188423) (lf 1105999) (lf 188423) (lf 188423)) (lf 774711505958748292) (lf 14295801989) (lf 8523833451)) (node (node (lf 3422724115) (lf 12214460470) (lf 3422724115) (lf 3422724115)) (lf 95119232770189) (lf 12544200348022960848916) (lf 3350935)) (node (lf 1261025489527668744) (lf 11437512780695877238806) (lf 1135028616763637916) (lf 3457327)) (node (lf 14966595743) (lf 35738356211743) (lf 68726792233005) (lf 3408225))) (node (node (node (lf 84122371432581) (lf 10201096216) (lf 84122371432581) (lf 84122371432581)) (lf 819750800901554310) (lf 1925325) (lf 68727732019293)) (node (node (lf 46730922074131) (lf 13087801408) (lf 46730922074131) (lf 46730922074131)) (lf 11142328850567594852390) (lf 52232641372183) (lf 3293455)) (node (lf 32437673631771) (lf 101717107875993) (lf 1859683) (lf 3244351)) (node (lf 2214830097) (lf 106115691405471) (lf 8523735147) (lf 3408241)))) (node (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (lf 2617548835) (lf 175926223028256) (lf 13651140118577370775602)) (node (node (lf 918828891648401540) (lf 139648446742556) (lf 918828891648401540) (lf 918828891648401540)) (lf 1400875) (lf 15906480269) (lf 14093884496544902529118)) (node (node (lf 954846693886673028) (lf 16912449615) (lf 954846693886673028) (lf 954846693886673028)) (lf 864788446912512144) (lf 14967070875) (lf 3326235)) (node (lf 10478164982626875768844) (lf 138001260044443) (lf 7986864167) (lf 3539273))) (node (node (node (lf 10000343173) (lf 11543085063) (lf 10000343173) (lf 10000343173)) (lf 3020202019) (lf 680003) (lf 17248755897)) (node (node (lf 1224996691971768328) (lf 11543273516) (lf 1224996691971768328) (lf 1224996691971768328)) (lf 1053944578930204834) (lf 6107586579) (lf 17249067201)) (node (lf 100615985488019) (lf 3422855189) (lf 68725718556701) (lf 3506473)) (node (lf 2214846487) (lf 139100905906333) (lf 109412288176133265261609002) (lf 3408215))) (node (node (node (lf 1237127) (lf 704519) (lf 1237127) (lf 1237127)) (lf 30239724216359) (lf 22012280900) (lf 8255135803)) (node (node (lf 82814444134824463330082835) (lf 138550679928886) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 130303739076749) (lf 121510330785941) (lf 3514795)) (node (lf 119307280507017) (lf 105015642841255) (lf 8523604055) (lf 3473717)) (node (lf 12819095703) (lf 34638576148527) (lf 16980484301) (lf 3514795))) (node (node (node (lf 684626317392527492) (lf 116558433779736) (lf 684626317392527492) (lf 684626317392527492)) (lf 162730472685604) (lf 1925315) (lf 1711436586065690716)) (node (node (lf 46731190542357) (lf 12885606464) (lf 46731190542357) (lf 46731190542357)) (lf 16040468655) (lf 12618104419007622332438) (lf 3522835)) (node (lf 10404368998033204142098) (lf 12953526441) (lf 1859747) (lf 3350935)) (node (lf 4362346521) (lf 140200686117047) (lf 139654017433774) (lf 3506545))))) (node (node (node (node (node (lf 548869) (lf 3506547) (lf 548869) (lf 548869)) (lf 106113677910169) (lf 140200551866551) (lf 3014764)) (node (node (lf 42334217674757) (lf 94568469331996) (lf 42334217674757) (lf 42334217674757)) (lf 128104447402149) (lf 7315497029) (lf 141304224653533)) (node (node (lf 5704491029) (lf 14228676692) (lf 5704491029) (lf 5704491029)) (lf 16040452263) (lf 6376104027) (lf 3277079)) (node (lf 120407060603027) (lf 34638576050203) (lf 15906660517) (lf 3506497))) (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (lf 87650737709102135901454371) (lf 141300197728441) (lf 1859763)) (node (node (lf 1302673) (lf 11274838056) (lf 1302673) (lf 1302673)) (lf 58827831861283) (lf 909391) (lf 141304358985919)) (node (node (lf 30238650343447) (lf 138552693194836) (lf 30238650343447) (lf 30238650343447)) (lf 417811) (lf 8389369947) (lf 3178785)) (node (lf 121506572181645) (lf 9224218816401005428890) (lf 1612353544361918502) (lf 3342667))) (node (node (node (lf 13221601413) (lf 12483354682) (lf 13221601413) (lf 13221601413)) (lf 95119098552483) (lf 1613893) (lf 15571026104)) (node (node (lf 14026940553) (lf 11543429164) (lf 14026940553) (lf 14026940553)) (lf 1351139264859291660) (lf 981901281160872082) (lf 3227907)) (node (lf 18143619768341) (lf 169328146415636) (lf 139103053766813) (lf 3309867)) (node (lf 4228112407) (lf 1135012671898615964) (lf 1941613) (lf 3359067))) (node (node (node (lf 1677795333) (lf 17046757502) (lf 1677795333) (lf 1677795333)) (lf 3691372583) (lf 876621) (lf 16980598971)) (node (node (lf 10403111059) (lf 12482895930) (lf 10403111059) (lf 10403111059)) (lf 8707709974640019669132) (lf 121510330671253) (lf 3195149)) (node (lf 6789122479188201341064) (lf 855785096552530070) (lf 139652943691934) (lf 3424567)) (node (lf 2214846493) (lf 69823216672815) (lf 1957999) (lf 3457383)))) (node (node (node (node (lf 9518817198302440767492) (lf 3187075) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677861009) (lf 140200551833759) (lf 974899)) (node (node (lf 86321394720901) (lf 10469531676) (lf 86321394720901) (lf 86321394720901)) (lf 128104447402121) (lf 14832771277) (lf 1153060609606910172)) (node (node (lf 117108257235091) (lf 16913031292) (lf 117108257235091) (lf 117108257235091)) (lf 106114751783081) (lf 6107586587) (lf 3424537)) (node (lf 981886983952621714) (lf 11585104751532957843482) (lf 129757943185604) (lf 3227973))) (node (node (node (lf 1409392645) (lf 3539327) (lf 1409392645) (lf 1409392645)) (lf 11476983971) (lf 9445602264933595545760) (lf 8523800663)) (node (node (lf 1433759) (lf 116559507521576) (lf 1433759) (lf 1433759)) (lf 102815948431523) (lf 14027440332) (lf 1153061709118554334)) (node (node (lf 47832447049751) (lf 139654889193596) (lf 47832447049751) (lf 47832447049751)) (lf 3959840787) (lf 6241820749) (lf 3227941)) (node (lf 8117288054694580748428) (lf 139101174472891) (lf 1925227) (lf 3375445))) (node (node (node (lf 7231862348606289805445) (lf 1105987) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11611218085) (lf 14295867589) (lf 8389615723)) (node (node (lf 1204243) (lf 105565330604086) (lf 1204243) (lf 1204243)) (lf 97318390292621) (lf 1531274456545771588) (lf 3293443)) (node (lf 1261025489527685140) (lf 11437260579116744491030) (lf 139103053652125) (lf 3440941)) (node (lf 10805829787) (lf 35738356244511) (lf 8389501005) (lf 3318163))) (node (node (node (lf 2751602697) (lf 100065759117336) (lf 2751602697) (lf 2751602697)) (lf 100617059360931) (lf 1695949) (lf 16846250171)) (node (node (lf 1220629) (lf 138550948364346) (lf 1220629) (lf 1220629)) (lf 4228243495) (lf 990909030104334484) (lf 3211535)) (node (lf 7969822190145161576584) (lf 106115288719529) (lf 193520355475488) (lf 3359035)) (node (lf 35736342732825) (lf 96114251522628260181950494) (lf 1040495) (lf 3539307)))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 1597573) (lf 1597573)) (lf 864779649745617040) (lf 1581121) (lf 811091)) (node (node (lf 95118293049477) (lf 116558702215196) (lf 95118293049477) (lf 95118293049477)) (lf 8560118005452542083208) (lf 13758931085) (lf 1153060608667254972)) (node (node (lf 117108257235077) (lf 14228774996) (lf 117108257235077) (lf 117108257235077)) (lf 106114751733905) (lf 16846135515) (lf 3195163)) (node (lf 51129505521685) (lf 105015911276699) (lf 129757942939812) (lf 3424585))) (node (node (node (lf 4630683653) (lf 10470088732) (lf 4630683653) (lf 4630683653)) (lf 1351717) (lf 1597507) (lf 7986667575)) (node (node (lf 1187857) (lf 100067101294636) (lf 1187857) (lf 1187857)) (lf 129205167055019) (lf 5704933395) (lf 1148555359906676926)) (node (lf 87421443301523) (lf 12550824099) (lf 6241755165) (lf 3408169)) (node (lf 8117414157133615890572) (lf 106115557073053) (lf 8255299691) (lf 3490133))) (node (node (node (lf 319495) (lf 1695879) (lf 319495) (lf 319495)) (lf 1368103) (lf 954875284410613892) (lf 8523833435)) (node (node (lf 5570207763) (lf 13893025846) (lf 5570207763) (lf 5570207763)) (lf 130303739125925) (lf 1531274456545656852) (lf 3416479)) (node (lf 119307280507029) (lf 11437512784544503480342) (lf 1826911) (lf 3375413)) (node (lf 10671579287) (lf 69823350956087) (lf 16980484331) (lf 3440993))) (node (node (node (lf 92918464454789) (lf 13087473688) (lf 92918464454789) (lf 92918464454789)) (lf 1384489) (lf 1794255) (lf 1711436586065690716)) (node (node (lf 1946329107) (lf 12885549120) (lf 1946329107) (lf 1946329107)) (lf 11879702699) (lf 65427317907479) (lf 3326223)) (node (lf 32437539397651) (lf 12416639145) (lf 876643) (lf 3277119)) (node (lf 4362346525) (lf 140200686117051) (lf 8523735087) (lf 3441009)))) (node (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (lf 2885984291) (lf 175926223028256) (lf 2056419)) (node (node (lf 253969) (lf 94569274638376) (lf 253969) (lf 253969)) (lf 32438747504683) (lf 8707854109071898083468) (lf 14093884496544902529086)) (node (node (lf 954848892909928580) (lf 16913129596) (lf 954848892909928580) (lf 954848892909928580)) (lf 1466419) (lf 14698569883) (lf 3391773)) (node (lf 88521223397525) (lf 7010609527555859234970) (lf 7449665575) (lf 3195211))) (node (node (node (lf 11074084997) (lf 11543830572) (lf 11074084997) (lf 11074084997)) (lf 3020234789) (lf 811075) (lf 15638143161)) (node (node (lf 9731940489) (lf 13087637548) (lf 9731940489) (lf 9731940489)) (lf 1053944579064422562) (lf 102157552558725185994768402) (lf 17249050817)) (node (lf 711652314142883974) (lf 169328146415636) (lf 68725718491165) (lf 3522857)) (node (lf 4228128799) (lf 864795044787617948) (lf 16040960235) (lf 3424599))) (node (node (node (lf 1368199) (lf 1106006) (lf 1368199) (lf 1368199)) (lf 3154452519) (lf 180324605132808) (lf 114248139091603012690067514)) (node (node (lf 10134659219) (lf 139650191573046) (lf 10134659219) (lf 10134659219)) (lf 6936768500368374268044) (lf 117112149942421) (lf 3547567)) (node (lf 119307817394325) (lf 100617327796375) (lf 6376054815) (lf 3506485)) (node (lf 14966579351) (lf 34638576148511) (lf 16980484269) (lf 3539297))) (node (node (node (lf 756683911430455428) (lf 10201251864) (lf 756683911430455428) (lf 756683911430455428)) (lf 1333088032240467976) (lf 1925339) (lf 208915598770268)) (node (node (lf 1677893637) (lf 138551351017536) (lf 1677893637) (lf 1677893637)) (lf 11745452199) (lf 12618104422856248573974) (lf 3178773)) (node (lf 10404369013426501148690) (lf 12953526425) (lf 15772442787) (lf 3375425)) (node (lf 4362346513) (lf 140200686117039) (lf 24696963180) (lf 3539313))))) (node (node (node (node (node (lf 286727) (lf 3539315) (lf 286727) (lf 286727)) (lf 88521223381137) (lf 140200551866543) (lf 1007735)) (node (node (lf 42334217805837) (lf 100066027552796) (lf 42334217805837) (lf 42334217805837)) (lf 97318121824393) (lf 5167947789) (lf 141304224653501)) (node (node (lf 5704425477) (lf 704579) (lf 5704425477) (lf 5704425477)) (lf 16040583343) (lf 6241869851) (lf 3293463)) (node (lf 120409073885339) (lf 11584834533905444192282) (lf 15906709701) (lf 3522881))) (node (node (node (lf 1409359877) (lf 3441023) (lf 1409359877) (lf 1409359877)) (lf 11208532131) (lf 141300197728417) (lf 1728691)) (node (node (lf 1433745) (lf 13087604776) (lf 1433745) (lf 1433745)) (lf 10994736874783114616866) (lf 1712335) (lf 141304358887615)) (node (node (lf 47830836387863) (lf 139652204838996) (lf 47830836387863) (lf 47830836387863)) (lf 3959873587) (lf 6241869853) (lf 3359011)) (node (lf 121508719730837) (lf 9224227823600260169882) (lf 1612353545167224870) (lf 3490125))) (node (node (node (lf 11074183301) (lf 12885426183) (lf 11074183301) (lf 11074183301)) (lf 11342749859) (lf 5704884293) (lf 140753059381432)) (node (node (lf 11879587985) (lf 138550008840236) (lf 11879587985) (lf 11879587985)) (lf 1351139264859242508) (lf 1744981) (lf 3252619)) (node (lf 13745439023113) (lf 20669825044) (lf 139103053717709) (lf 3326251)) (node (lf 6375596055) (lf 1564735) (lf 8389501035) (lf 3277149))) (node (node (node (lf 2751537157) (lf 85772107743256) (lf 2751537157) (lf 2751537157)) (lf 96218610196643) (lf 876611) (lf 17114816747)) (node (node (lf 12013723795) (lf 13893058618) (lf 12013723795) (lf 12013723795)) (lf 8707709976289488437388) (lf 990910679573217476) (lf 3244301)) (node (lf 7969714099905612644488) (lf 828762948696850582) (lf 6376103969) (lf 3473719)) (node (lf 35736342749209) (lf 69823216672799) (lf 909419) (lf 3506535)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (lf 725166411895472272) (lf 7084410014100092207262) (lf 1007715)) (node (node (lf 95117487743109) (lf 13087506460) (lf 95117487743109) (lf 95117487743109)) (lf 128104984289445) (lf 15906513101) (lf 1153060609606910140)) (node (node (lf 117108525670547) (lf 17046683715) (lf 117108525670547) (lf 117108525670547)) (lf 106114751766697) (lf 104576584825608357357961242) (lf 3473689)) (node (lf 1286173) (lf 11585104749883086422042) (lf 129757943185572) (lf 3342661))) (node (node (node (lf 2483134469) (lf 10200743943) (lf 2483134469) (lf 2483134469)) (lf 15235080355) (lf 9445602264933595480224) (lf 8523800631)) (node (node (lf 1695903) (lf 11274993704) (lf 1695903) (lf 1695903)) (lf 129204227498147) (lf 1728595) (lf 1153061709118554302)) (node (lf 84022336846697872777953286) (lf 12550856883) (lf 8389369941) (lf 3309861)) (node (lf 8117414157133615939732) (lf 103916399599773) (lf 7449976939) (lf 3391829))) (node (node (node (lf 1105927) (lf 1597575) (lf 1105927) (lf 1105927)) (lf 11342749829) (lf 117111747289221) (lf 8389615707)) (node (node (lf 1543675923) (lf 12214362166) (lf 1543675923) (lf 1543675923)) (lf 130304007577771) (lf 1531274456545771540) (lf 3318163)) (node (lf 1261021641035644936) (lf 11437512784544503578662) (lf 1135028616763703500) (lf 3457325)) (node (lf 10805829783) (lf 69823350956091) (lf 8389500973) (lf 3342687))) (node (node (node (lf 2751668233) (lf 102264782405656) (lf 2751668233) (lf 2751668233)) (lf 783718705347707014) (lf 1679555) (lf 16846119099)) (node (node (lf 15944596496403) (lf 139650460008506) (lf 15944596496403) (lf 15944596496403)) (lf 7449468967) (lf 990910679573102740) (lf 3244303)) (node (lf 7969822190145161560200) (lf 106115288719513) (lf 23623090208) (lf 3391803)) (node (lf 2214830105) (lf 106115691405495) (lf 909359) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (lf 864779649611399312) (lf 21475369022) (lf 811059)) (node (node (lf 112710479093893) (lf 10469687324) (lf 112710479093893) (lf 112710479093893)) (lf 8560118009301034123400) (lf 15906611405) (lf 2089087)) (node (node (lf 117108525670533) (lf 704591) (lf 117108525670533) (lf 117108525670533)) (lf 797232803100295312) (lf 14832853147) (lf 3244315)) (node (lf 10478164982626875818004) (lf 105015911211163) (lf 7449894951) (lf 3457353))) (node (node (node (lf 4630814725) (lf 11274616839) (lf 4630814725) (lf 4630814725)) (lf 24741763391523) (lf 565315) (lf 17248887001)) (node (node (lf 2214731789) (lf 102266124582956) (lf 2214731789) (lf 2214731789)) (lf 129205167022243) (lf 6107619411) (lf 17249067261)) (node (lf 100615582834835) (lf 12550824083) (lf 8389369885) (lf 3424553)) (node (lf 1302559) (lf 139101174472877) (lf 7449960491) (lf 3539285))) (node (node (node (lf 581639) (lf 14227767303) (lf 581639) (lf 581639)) (lf 30239321546787) (lf 712775) (lf 8523833403)) (node (node (lf 1812127763) (lf 116560447045686) (lf 1812127763) (lf 1812127763)) (lf 103915460059277) (lf 119311307530437) (lf 3449251)) (node (lf 88520954929289) (lf 105015777091763) (lf 6376087639) (lf 3391797)) (node (lf 12819095707) (lf 69823350956079) (lf 15906726061) (lf 3473761))) (node (node (node (lf 92919001325701) (lf 10201194520) (lf 92919001325701) (lf 92919001325701)) (lf 22542605918217) (lf 1925327) (lf 208915598884972)) (node (node (lf 5704425491) (lf 13893107776) (lf 5704425491) (lf 5704425491)) (lf 11879702695) (lf 12618104422856248672326) (lf 3457297)) (node (lf 50031738724379) (lf 12416639129) (lf 811043) (lf 3309887)) (node (lf 35736342700049) (lf 106115691372719) (lf 140203773485231) (lf 3457393)))) (node (node (node (node (lf 1597603) (lf 3539325) (lf 1597603) (lf 1597603)) (lf 6644080675) (lf 21475368992) (lf 2056403)) (node (node (lf 385055) (lf 100066832859176) (lf 385055) (lf 385055)) (lf 32438613270563) (lf 1695823) (lf 14093884496544902398014)) (node (node (lf 1237015) (lf 17046683727) (lf 1237015) (lf 1237015)) (lf 450611) (lf 9224371956933029675162) (lf 3490077)) (node (lf 88521223397517) (lf 9224227824150620029098) (lf 7986536487) (lf 3244363))) (node (node (node (lf 13221568645) (lf 12214255623) (lf 13221568645) (lf 13221568645)) (lf 2751766533) (lf 1614019) (lf 17181769944)) (node (node (lf 10805715085) (lf 11543371820) (lf 10805715085) (lf 10805715085)) (lf 1417261) (lf 14698586323) (lf 141304291885248)) (node (lf 819742003801809030) (lf 20669939748) (lf 105181121517887267174711324) (lf 3195179)) (node (lf 2080595991) (lf 1135012671898730668) (lf 15906726059) (lf 3473751))) (node (node (node (lf 1122313) (lf 16912449543) (lf 1122313) (lf 1122313)) (lf 3691323431) (lf 22012280840) (lf 17114833147)) (node (node (lf 10403094675) (lf 105565599039546) (lf 10403094675) (lf 10403094675)) (lf 8707709976289488486564) (lf 121510599237829) (lf 3383707)) (node (lf 119307280490633) (lf 105015642742935) (lf 8523603999) (lf 3522869)) (node (lf 14966841503) (lf 69823216705591) (lf 15906480301) (lf 3359079))) (node (node (node (lf 24740957921293) (lf 138548666662936) (lf 24740957921293) (lf 24740957921293)) (lf 162730472685576) (lf 1053962173398220994) (lf 141304224768237)) (node (node (lf 46730922074117) (lf 139650862661696) (lf 46730922074117) (lf 46730922074117)) (lf 12819226795) (lf 14564368537) (lf 3227925)) (node (lf 87421711769747) (lf 12416524441) (lf 15906709731) (lf 3408193)) (node (lf 87045020344130017658339344) (lf 140200686117023) (lf 24696963180) (lf 3359091))))) (node (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (lf 106113677893785) (lf 140200551866527) (lf 974947)) (node (node (lf 9887797112474236461060) (lf 102265050841116) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 128104984289447) (lf 7315628109) (lf 141304224522429)) (node (node (lf 83418980732527781374738436) (lf 1597526) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 97318524526761) (lf 8255168603) (lf 3375385)) (node (lf 120409073868947) (lf 11585104751532957909034) (lf 15906709669) (lf 3547567))) (node (node (node (lf 2483101701) (lf 3473791) (lf 2483101701) (lf 2483101701)) (lf 11476967587) (lf 7121298999747529801888) (lf 137454121795762)) (node (node (lf 1302663) (lf 11274936360) (lf 1302663) (lf 1302663)) (lf 10994736881380318601250) (lf 1827023) (lf 140204578824415)) (node (node (lf 47832447000599) (lf 16912449622) (lf 47832447000599) (lf 47832447000599)) (lf 3691405331) (lf 68725718605909) (lf 3178789)) (node (lf 121508719730829) (lf 106115557187757) (lf 13208400242011785445414) (lf 3227987))) (node (node (node (lf 13221666949) (lf 12886007872) (lf 13221666949) (lf 13221666949)) (lf 11611185315) (lf 5704818693) (lf 2056315)) (node (node (lf 14027071633) (lf 139649520484396) (lf 14027071633) (lf 14027071633)) (lf 97318390292645) (lf 51132995624981) (lf 3260675)) (node (lf 18143619768329) (lf 1499191) (lf 121510330736797) (lf 3375405)) (node (lf 6375858207) (lf 35738356244535) (lf 7315742765) (lf 3211615))) (node (node (node (lf 22541666230281) (lf 92369177608216) (lf 22541666230281) (lf 22541666230281)) (lf 100616656707747) (lf 876635) (lf 17114816731)) (node (node (lf 14161240211) (lf 116560715481146) (lf 14161240211) (lf 14161240211)) (lf 4228243499) (lf 990910679573217428) (lf 3326221)) (node (lf 7969822190145161576596) (lf 855785096552431766) (lf 23623090268) (lf 3506487)) (node (lf 2214846489) (lf 96114251527134608856825886) (lf 8523735147) (lf 3539303)))) (node (node (node (node (lf 1204357) (lf 3277179) (lf 1204357) (lf 1204357)) (lf 864779649745649816) (lf 9371810785588751483038) (lf 1007699)) (node (node (lf 95118293082253) (lf 10469629980) (lf 95118293082253) (lf 95118293082253)) (lf 6789194545579406164104) (lf 14832738501) (lf 1153060609606779068)) (node (node (lf 86321931657349) (lf 17047249022) (lf 86321931657349) (lf 86321931657349)) (lf 97318390276241) (lf 14967087323) (lf 3490073)) (node (lf 18143888236565) (lf 105016045559987) (lf 127558517031076) (lf 3375433))) (node (node (node (lf 4630618117) (lf 10201653272) (lf 4630618117) (lf 4630618117)) (lf 15235113123) (lf 9445602264933327044768) (lf 974935)) (node (node (lf 1695919) (lf 138549740404776) (lf 1695919) (lf 1695919)) (lf 129205167038635) (lf 5839167571) (lf 1153061709118423230)) (node (lf 84023517438318590189256710) (lf 12282388643) (lf 6241820701) (lf 3326245)) (node (lf 8117414157133615939724) (lf 139100906021037) (lf 7315742763) (lf 3424597))) (node (node (node (lf 73735) (lf 1695751) (lf 73735) (lf 73735)) (lf 11611185285) (lf 13758931077) (lf 8389615675)) (node (node (lf 1812111379) (lf 13087719478) (lf 1812111379) (lf 1812111379)) (lf 103915460059301) (lf 1531270608053633044) (lf 3326211)) (node (lf 1261025489527685128) (lf 11437512784544503578646) (lf 995415378645057692) (lf 3522861)) (node (lf 12819112095) (lf 35738356211759) (lf 7315497005) (lf 3375457))) (node (node (node (lf 79790579942186610048679940) (lf 105563317338136) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 819750800968704134) (lf 1794253) (lf 2072701)) (node (node (lf 1677893651) (lf 12885450816) (lf 1677893651) (lf 1677893651)) (lf 7449600047) (lf 65427317907527) (lf 3260687)) (node (lf 1269787) (lf 12953526455) (lf 23623073824) (lf 3522875)) (node (lf 35736342732817) (lf 106115691405487) (lf 8523735087) (lf 3375473)))) (node (node (node (node (lf 1335431) (lf 3441021) (lf 1335431) (lf 1335431)) (lf 1335331) (lf 175926223028256) (lf 679987)) (node (node (lf 112711552966797) (lf 138548935098396) (lf 112711552966797) (lf 112711552966797)) (lf 8560118009301034107016) (lf 14832738445) (lf 69826438225983)) (node (node (lf 702645114753925252) (lf 1695830) (lf 702645114753925252) (lf 702645114753925252)) (lf 864788446912544912) (lf 14967070931) (lf 3277083)) (node (lf 10478164980977407000588) (lf 102816351084699) (lf 7986864199) (lf 3490121))) (node (node (node (lf 9463472261) (lf 11275395112) (lf 9463472261) (lf 9463472261)) (lf 2751766563) (lf 581699) (lf 17248886969)) (node (node (lf 2214731785) (lf 105564659515436) (lf 2214731785) (lf 2214731785)) (lf 1053937981860438178) (lf 5839151123) (lf 141304359002305)) (node (lf 100615985504407) (lf 837769598262853778) (lf 68725718556749) (lf 3457321)) (node (lf 2214846491) (lf 139101174472861) (lf 7181459499) (lf 3359063))) (node (node (node (lf 1122439) (lf 14228185172) (lf 1122439) (lf 1122439)) (lf 2751782947) (lf 4765294601) (lf 8255266875)) (node (node (lf 5570256915) (lf 12214517814) (lf 5570256915) (lf 5570256915)) (lf 130303739125901) (lf 121510330785989) (lf 3482023)) (node (lf 119307817394327) (lf 101717107859607) (lf 8523604059) (lf 3424565)) (node (lf 14966579355) (lf 69823350956063) (lf 139104127639725) (lf 3490145))) (node (node (node (lf 92919001391241) (lf 13892780056) (lf 92919001391241) (lf 92919001391241)) (lf 1333088032240467976) (lf 1794243) (lf 208915598884956)) (node (node (lf 1946361877) (lf 116561118134336) (lf 1946361877) (lf 1946361877)) (lf 12819243183) (lf 12618104422856248672278) (lf 3358995)) (node (lf 10404224882845128286226) (lf 106115288604825) (lf 1925347) (lf 3326271)) (node (lf 2214797329) (lf 106115691372703) (lf 131407344681134) (lf 3482023)))) (node (node (node (node (lf 873787397950718084) (lf 3359103) (lf 873787397950718084) (lf 873787397950718084)) (lf 2886000675) (lf 106115691421857) (lf 2056371)) (node (node (lf 9961593105864873607174) (lf 102265856147496) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 58826892337187) (lf 647239) (lf 14093884496544365527102)) (node (node (lf 30238247673875) (lf 17047347326) (lf 30238247673875) (lf 30238247673875)) (lf 483379) (lf 1810525) (lf 3522845)) (node (lf 121506840682651) (lf 9224227824150620029082) (lf 1612353545167454278) (lf 3260747))) (node (node (node (lf 10000375941) (lf 12214919222) (lf 10000375941) (lf 10000375941)) (lf 3020201989) (lf 1728707) (lf 17181769912)) (node (node (lf 10805715081) (lf 13892943916) (lf 10805715081) (lf 10805715081)) (lf 1351104630041640972) (lf 14295916691) (lf 3162371)) (node (lf 819742003734659206) (lf 20669939732) (lf 139103053766869) (lf 3244331)) (node (lf 4228112411) (lf 1135012671898730652) (lf 16040943787) (lf 3490135))) (node (node (node (lf 13745036271621) (lf 16912539772) (lf 13745036271621) (lf 13745036271621)) (lf 30239724199971) (lf 22012264456) (lf 16980599019)) (node (node (lf 12013707411) (lf 12482797626) (lf 12013707411) (lf 12013707411)) (lf 8707655931444491223180) (lf 121510599237781) (lf 3227913)) (node (lf 119307817394313) (lf 7010591510958326464662) (lf 105785658223678075989245982) (lf 3359031)) (node (lf 1318945) (lf 69823216705583) (lf 139104127393965) (lf 3408231))) (node (node (node (lf 42334217707533) (lf 139648178307096) (lf 42334217707533) (lf 42334217707533)) (lf 162730472669192) (lf 1679437) (lf 141304224768189)) (node (node (lf 5704458261) (lf 1695811) (lf 5704458261) (lf 5704458261)) (lf 16040452267) (lf 14564360344) (lf 3211543)) (node (lf 102815008792731) (lf 864792845495894168) (lf 15638225093) (lf 3440961)) (node (lf 88521357631641) (lf 105015911309487) (lf 24696963180) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdd41e388da8db3197433188ed063e2acc19e87550da61df43998ac90d7623f436c8ac711611b6632e866311da0c7c559833d0eb61b643d9861b0b52162c2218abe95931974487865f123e2b0c44c89350cc623b418f8ab3067a1d54369877d0d260edc47e8ac9116216a431f837306fa236c43f83c712d92b263aa86d30efa1ccc5634abf957e133a563c61f140209e40fc825304ba21fc46d841506ea2b161e283609587197433188ed063e2acc560c33d02061d6c36c87b30a5e133455fc4af12512ae60f68abc9567197433188ed063e243c48f8a1d0c8e186c119858d0b2216a4249848f116208ec4638ab711fa2ae419f87530eaa1b74369876b0efa2acc55d8898957b01b40a84abb83e6107255cc0eb020603fc44c887f07720b8c17281b305e6081418c4ab7876a1aec3494ab58cba243c48f85d914392ace1dc809705c60a641c6841d02de077c0d74ab186e20d8a557c0ff099d2ab61db82070d2612640d9415582aa0a3a555c5d90b192aa613383608f3f112c2c846c988d21b243cf4aa784a6168a552c09705c92a8e17d822b05752a860e9818a953f1f643874a9d92a61c2a54dc3af055e0b8a54cc31f12e12a5e318825d06992a56028805306a12a4e308860b1335256618e89589523255c20a4a8d8c4e0e9425e8a8c951f0e741cd866d151b074c0c44a8b84ba09ea544c1f9135a19d2537c53f14dd2a1e07f8344950b18bc2f585590c0213d4541c7ef0f6f20843db4a81865a0fb41cf4a7f892a16f423e4a7d8a2a062253dc09f07d61dce37787ed0ee529e62d48a77849a0a4a53ac1d114e7031405846fb8016041c35f880b0df529c61278247003d29b630e8a6c94df12f42754a6d89ca197c330844b08f929ae12684510b1d29a60ef841694cf0f4c20a497d92fa1daa532c4bd09c9207e40f88210ea5298e4aa881094c315dc2c54a5f822613a252ec0c505f202c252dc5eb0ab21a7a52cc31f0679295e13182611299295640686c094a70e7c28c86b294a3192433a4a4f863e0d0c4b58674926f202440b42158c5a0f4c2f58936841f083c0518214949b12bc27b46a181fe0cfc30b84ce8d3f1a84302869e949719541c34a498c16184434e4a47902e1ebe40487ae948b18b41ee834e9487184433b4a41947202c451fc17f08020e7a51cc2a9147128f61bd89ee947717ac2fd49af8d6e26ba3cdc79b08d128e61ff839c8e3b1b6438e4a378d6a1a3a51ac7b30db21d6c1a24a33880a101c0584a3185560e8a517c6630cd224aa1f8c3ef07e128b62ac869c9457072c503c39f0746073c5034a2987621a3a513c40306c5289613483ff06bd288e088816494430afc16285af054d287e31084e6943b197c330847c943715241db868e94330fec1fe80b0942f14b42b749bd8d7618fa3eec9bd0fb928561f68362942709a40584a0f89fa283a508c6b50c79283e0888168941b092c14b4a0b92f60d0a504c3350666007a503c2fd0161281612282929407176c2c6471b902a1c6a500c41d13ff273c1a249fd8eaa1b4c4d049fb8cba1a2a4fcc669074927de327867693eb143c34549f384ce0cbc1b249f18eba0d024f7c6bb0c8127b61fc86ac93d71b643ad43f187e202c24f4c26913cf0fd41b349e58fb2206a4f1c2f713c3073c05849df861609a414a49dd8dae1d6238fc6db0e3d276e40c874d8fee1d324ecc30b01611c1625e84e68d9b1b3438246d58daa1f4a4ebc68d0d26197c4a449c98c4215e44e484e893ab12bc2674713901a1c4a3a4c8150e91274e2b789a393461eb24e8c5db0d19273e49d877c8e7b203439e49039206007a4e6c62109c9272e42b891301612726085801e938f12fc07449c591c2210c00f47418e2e1fb43a0499b933610524e1c6991383265c3e749bf83ae06224dec8210fdd26ee3af88210e0d26e604f84690dd620343cd49b786c20d940ec813a936b1e1420e49b38c4213542c749b18a921a3a4d7c65d0d1926b64b1841c92b30f4c4ac841493571e0c3ebc7d90fad26a631a85898b1213a24d3c4fd0c8526962b488139026268e40a87d093431df420e499f92c21fc24cec9970fdd266e34d8985930a207a3f0c8090fc11da636d8768933316a42c649979042207a4cac1eb0839262e30d865f0cc2262a4c9c5490d212646412876390121d8a4c5c67d131611f24c7c825131b20243dd498b8896162a4c4c4bd0c4d261e12e85a0930b20843bd475d8db61d724c1c14d13031d5440a870892ff170c33a47fd8c3219dc3fe897d904220424bdc9690eb525e608584bf09cd25de3fe861892eb18c42d0861506a11bce04782e48da3027c36886f292e714d42b4497184760cf24b7c22b04e125b60fc841692d7250440b49698db21eca4b3c31f067d259620b89638efa258640a881292bf0dd44aec4fd0c81256e41087dc92b30d344abc77b12ab20843af495390121dfa4a8c199032a02044a7c17302e22536005809f0d82203437546c580161b0e36286c292970c7419f47858db61e124a4c53f0a8a11f24a3c3f908060eea4a2c8150f59250e00584690d86201c3ce49418daa1d5a49fc64f0ce924f60c283a2927720543aa4395875a0e5417049398cca199c23e447988f2007a49bc25d0b4218541a649358a86152c23e493384c617b42d049318256156c1e884f70c2e0d3a497c5330add24b629285550ad1) (ReplayFast.packedGroup 6 0x1e8423442f18ea20bc2111c7250445072639081c881b31be406c46ed8dee036205cc6f50171027e378809e8dd31ba404f46cb8dda027a005c6cb00151b1e363800a8d9f1b3c0054ae5888a2b92504c4771411284e1b88a12961318bc5844ad980a22b624acc62d12b129061968a40926318cc4984ae188762b82529c66d14a528ae0568a2a939311044e44b61865a0d8a499c631126527961f689e49537175c54d4a39865a28e2512c32d144929161928a4493bf0dac4ef412d80a204b225dc4390975157e250855e889310d4224406f809e01ba098c051026104be028812e94eb100c5b04a5d89522972255c4a714e9114e21e845280f7015c03d407980ae01e2252c4a5095504ee02c813a827f016409f413d80b204f24b7c2fb12dd09be02d826e84db016c13645f7895217da138c05b04e1130e21f84c28bf312a42fc4561894e15822b1c4a70ac52c5e17f8b1696cf2b7433b4b65895e049c27b43a18742027a52ac00b14aa1bfa3abc5390ead2d8e2f186b296c319a43594b5f86460c8411e86c496bb049c47446c18d82002a5adc0eb03592d662a986b293c70e243b7c7870edd1dae410876a8e4f03144f146bf8016090435f880b0e4d25de410897696af05e41c64b5585560e725a9c66b07392d4615682308d8705e400586c30e292d3e30f86ae8a27144c28786ae959f2b3c19f4497892a125c1704b4d92d60d125a5c61f06c12d2600a8059001a015c08d816286bf24dc058832d00b2016c1af493791ca24da5a3c6210c3a17025a2c32d16870eb459f4b41865a2cfe33582af07392cf633585bb0d592cee1f986b08e47154c2b341fd813e07f4374880b0e452ce612585928eaf040c3ab4b378bc618023b9c6490ced1ca640687288ddf01740b243e787ce1dcc04f43a18fda1bba1cdc3a10c3e0e6a59ac31d152d282628a8b330352024c5044b338a2614541cf4b3191da15644744b2f811e06a2596c3410e6e09e2595c4430b252ca62e18592964f12bc2664a1386c60d8409b8a12964b04741b343f587ee0fd40584b238952129c46988a90d622c861e28a96963f0c744b849d98626276258ec409081602c258dc4af11f1279619683a9073d1ece3d989e50cf52c6633b860f099524e625784f88eaf1d5c19f4937908602c2470c66911c224e23abc757126e19da58bc5bf056d2c56126858c96270c7c1a14b11896a155427a4b0f8c921a72586c08f040a06ca585c80b0d7e002a3c5c8070f151b7e40386de86ab187c1aa86ac9613115422c84f50f771edc3c746d58daa1eea53fc61d087e1a3c346851114fd2c1e0d681a90a22125c2a649e986d627a2582c9290c66236a581c33f160325ec2664aff8f0a105a57ec64f15f714d433b4af981ee2bba3d1c7a308d12bde07f8aee95eb1af43204af3829e2bc654e841c95df0544576c981067d2bae18e835095d315242734ae786c60a241b449e186ca0d8c18089e0948f2b7c5238676950319ac5404ae5888e2b842d1859f04c22b8e2f2894295c315cc2ba894295bf14b42664add8c1e133256dc31d06792b66091811f12992b5e18e83408f5b1eb422d88150f212b56129836495a701b422f4ad186822b3e30b84cc93bb1edc398473793ba1cda564c67514db267c30149b784ce26da50ec1270c660d3a4ebc5a90b1d262e1888309016125260f6856e8e171c2c40487d30add1c46404870a8e1f1b4c32e891f0cbe243c33f89251292262c31a8a6c8db71b6c38846d38cba1b4c45885a915911bae375809e8da7197433f8925121e247c50e844b0cba243c48f867f124a275c43f86d30cbe252433188ed0c3a13ac036870e959b24ec3c849eb93020542387c0eb02a21c3c18f89eb067d2b2632e89290c7e275c43f86d30cc623b41b9837911b623f43afc325078e049c319834f0dbb1d7c36e877b082d275e32e867f124a275c47e8a7186f625724ebc4130cba247c32f890f0cfe24944a48a1d10c6198c30e861b0bb2112c4eb84eb0b2204440858a7107751b4e32e867f124a1b4c43f8ac912b91b4e32e865f0cc2198c487891f143a19fc49289491592077c48f890f03da07e444c88fd0da60edc2158499035e07540d980dd03152b2632e8ac911620df41bc8acc9593197456488db06de197456488db06ea2b3643f81f911f92b26139865d068e2b2443f8acd113207cc1bd88fc959b1974487891f0cfe249432f89490c3a2b2e08884fd09cd2b2632e891f0cbe243c0a08ac90d022b2c0f6889895971b4c1bf4ac98282077c32e891f0cbe243c33f89251292287433186610c3a275c24c85df092213ac0f68899021a06bc1bf818b014602ac0ea831508592b1e3bf8763152d2b0e04b82e28daf1b5c39b495392a609fa39ac8090e692ad62498590935726ac2b7495392a61cd2559c9530f251e763ce8468955b01b413f81510e6e1fdc386467f956a19fa550c565029524d607f875583f2052a36cc0e315411b4e49a83b70d2519fe559865d0cc623b418f890f123e287432f833d0ea61d5436e86d30ed61ccc3be8ac3113224d436c80eb01fe21fc556867f11f92ab635d8aac8cff1974487891f143a186c56388b10b5219fa563c6630cba23b430f841504f20f141e3825311b62afe1ba83608cff162c249867f03be107233fc65d121e197c48f89350cc623b432381b3035619fc0b7863f0712)) (q (ReplayFast.packedGroup 6 0x2e94369868f0d16170c03e88551202244447b8b9111820edc11d889301ee0cec3a987590e9a2f041ed83d90da21b2c19282c5058202140408383053a0a843d186c515b212e4376407d87ba2e94369868b0d1e0f141928b970eb61d643eb879505360edc03e4223853a15d4111407d8b860f741e28b6b00fa226214dc5c311fa01f60c886ac807f0c945d98bb917761b4c347868b076a0edc2e18bb710aa240448888c1112608ec07b803f06761d843a9876b05360c9407b833b0eb21d343a9876b058a0b0403e8081053a2b644078605129e0e225e0c07d05892ede1928bb697770c945dd8b91118208ec01f8761177f28744904bbd81ee2ae201fc91312761db419d803f01ee224a5c8c913076a2dfe5c88b7e977719543168325172e1d4c4cb8bac96d707b45b54b8f80262e3a5dcc32511ee2ede5cb875312aa2a5a5d9cbb317492ed625984cc97670c945d7c6550c5a2ebc54b4bb1959a117a5d7c763104a2eb62f5869a974b1aec35a88fc971b007400d80130f852e2639d879892a314ac2b7471d8c5a09642f7834d13221a6a0b8c86f0d762e1c4348879064a25c43ac879502e20f141ee887f0cfe1a2c35685c30323178c2fe41718d762e1c434832510f225c43a9876b12aa21dc43a882d10e20a6c01f886502060644297875b0e3a1d4c3b58195033205c40ba807d010a1b444a887a3053a195c1c341918d762e1c434823b064a06444b8465980d625320c8c75312aa0c943b586bb170e21a414d899710ea20b443881f103c60e843688703171219fc34585c30eb21d343a9876b05820b141508191010a0e2432c87a297130c943168655148a1a741c4855902e604ba01fc3b70d261a3c323865f0cc20e240b781ad035e00fc24c801b02312e1e43b83b517111d063a0892310fa2e9447547418e82239c43680ff171a2e1c45a823b03f228025c3c31d14960ee45cb8887127607ac4d04a4b91ca2e1a3a0c31d078e1d045d58a4b172e25c44604bab90d22ea620a8ba78efa2d6e49d89708e830c745ad874114962e5c44980f7067d2e5e07f833e94970f1c5ce474196b60af41e3831d031a0ee45cb86b5174a24944b6862d0caa1dec4aa876b132e29144068a4b07121a7434d811f0246096412a85b50a1205e43a082a4974b0f1c5d1c31d174303fc5cfc33f12761df44b64b5b878e0c7443c8b5b10ca040c19f8b9d92761df420a4b5b90ee0f1c18e83b917121ad443f865514ce1dec3be876b12760e2419f816f16b52e6e559845e97331c943864b8797222e1a5c6c6b511da07e41e98b8c97132e445c44b978bb61a4a5cac7950c052e4e005874305492e4634786930cbe19842ef8012971f006c00e879a97171dfc3c181f917152e3620d877f0f062e2e38884c98f261f5c0368abd08be13242b74b898d1e1a4c32f86610bbe007400d87d8970f1a3c349865f0cc2177c5c2c01d003627125c1c01d00361ea25c0c06d08b92dfe34786930cbe19842ef8807803a201a5bdc25916f52df62a986ae96f7095456c4b79888e134a5bbc06d02992dd607c852f16e707b45b8c70b15712dbe39a87f296db09741a84b6b8a5e15ba5b4c58f0b1a12442294b65953a05425b0c0a306292cfe316834c85370c9412c829b069a18141c34ae5914e228c4a64a4f83a6038c09f4a41875a023c16d4a2b8c3a139a504c3ad0de527e636887cc93cb0fb41d3836d084e262c09b8b6092df0c341bb8426921f0aac5a9801c92170cd459f801a920f0cd459985470302006c335839e92070c74407833f11e324ec3b048cf8cda147245dc5770c4d2296196840313f1223619a833308ed0b5e16b82d3009521ce0c2866d13c9215e19083230d89202e336880b073d213619684030cd20e72424c3a706120c44419483b866a271a419c3f1016205fc1cd482f86660e8a410c61d09d1205631284ea901f0c741a7480d863a0d32405c18708ed202648982ab055e004c403c01b0fd120163128333100710f427548018c622b923ffc3ad14111fde1d68a408feb193c52747ed814e28aa3f5c63316c9007e42f801e8fb320bc3ec47cb907e1f2a3e1c8470f851fa642b89028f7f216c3df47a990661ea23d3c8630f4d1e9641b87a48f3720ec3cd447d90a611f23bcc04d0ef110ce42584328fc7016c4b7447d909a11f200ec01d08f9004e009847c8037006c23e401f9216007a3ecc873003d1f2e467801e8f8723c400f47bf920e007a3d4c88d003d1e9e487801e8f4b229400f479b9176007a3bcc849003d11de23b801e886710cc00f443f887e007a236c46d003d10f621e801e8883110400f46cf8ef21b3a3bbc7790eed1d163bc87448e5f1de439747198ef21c62373c7790dcd11a63e58468813f1f2c04f400b8f96002a363c7ed0d8d12ee40384ba8e57201c3954701900e1c0237ec8070df91e1e406879a8d83203436046e3901a1b8a374c80b0dd103663c380d88e771e1c39d474f8f0e1d3a37cc8090df11e4e40487928def205437b476d902a1db2244c7d909111e863ec87be8f2f1f643cb42f18fee0bc205cc7f701711e563fb87f48ea31fdc3f147258fee1e52286c8210a19088e41082228ddb2084376465b901e196a30cc8030c311c8640286188df3200430c46f78ffe18622dcc7e90b711bd63f585b88a1b1f0c28644bb8f4e12ea378c7a9097512263d2848888d3) (ReplayFast.packedGroup 6 0x25ec19f4ccb83be05b2664c603198f1e543c04cc58b9a330e20c8cc192c619d265fc417139e303a65ec30106061ab25b2c0fb140210740138b64996f0bec65b4b5586662d5265dc33503020e7a65cc41b185730ac3c14cb784560ada648cc910ad932d61b7864099670c741e9834e8d4324ec4a286a0942b0cb450a4c5d847a317264ac6db19292b8e5708ae299630c745964ae38b46167c12b8ae2995f097454b85a5195b1d443b24cab81ca04fa654c821091e28aa653c6110d35329625a84b71285328e15a823099430cbc198843c993f18c464f86150c262a5c63c84f4993f18c412e85a30fce1f943b487a1152e185c27a4c9d8b1e326e31084e8993326b433d45fb8d3226742fd4c97990e294264ac45500da1e6422e4c939716239a648c7110fa5323e2f1859e991b25c411d87590dae2a2a645c62b0ab21a62644c675190f267c2fd4c8589a6301422289b89907303c640c96b13ed31fe1c480d518fb0e1c1c485af02f21c643d14c7b8b9a2b2263cc7a10ecd31de4ce86009387270c2b347ad886e10e421a87ad155d31d639287b098e707dc50b4c7187ba0c945e38991143931be35c863e98db0dbc1fc86b908552ebe19283dd175d0f6e1ed83d90d951bce18886f298c331546304c6b837207142b441b7879606dc20b42ed85da09e20dbc1b7071131a630985a298cf094c1b04b578c2e12cc5ab4c658f0e30f460889b898c7172445a4c6198be26e40f283d7082d317e1ea841498bb1bac62dc2370d8131661ee869a98af1c4c0bc4c5583ea1072629caa508a531460f38123029d313e1fc8362837b06f41c44c4d8b9619ca625c439086a132a624c06902a1311e3db84f8988b15e42c84c4384fe086413e4c4192360074009801b003d201e4898806987f197c3308b7495ab047456a41c9987a2b64375855d03ce072261ec3e507c61baa61dc8570f3930e63628bde986f019c0fa815083e307c42b74c3583e6105a619c6c10d8a1bac2f4879c98630f3420a4c2f80a2013c0a74c2d89461802615c7d70ad930a621f84410c4d309e250856c899f14ac2b34481899a12042674c2587921052611c8c71843176c3484c1f83ca07140a54c1d896214842ab850c983712bc2598c1994aa04c260bc4a309421a6221dc439087625da5c8c6550aba2e4260ac6030b8e173c3c34c138caa0f7c608c5ef0d353036221804a97cf22a4009801d00361e920c8c3cd178900fe01f819117cd2e2e0fc8b8b08392ece0f6852f17652f9e46c88eb10fa248c07f8c0d10fa03fc1b78c0f0eb61d6454f86d717ce24ac1fc806d04fa2c940a64be797ce303e18f8b96981b2f7447d4b9d879a2e72605c3c5084d30263ca8600980f17ac3148698980b12c429084cc97230f8434e4a4b80ba0542376c65f0ba61a420c8c19111ce21e418f8a4b0dda23dc5c888c104762ff419e46ed91ce1bb443c4c03939e0cf2403c013100d2dfe1e285e30d591bb65bf88c1047601f4376873296ff244c5bf83b911262ffe07b81eb17d9292e35d86b511ee2ee44924191807e0642264c36f086210ac1fb898a8323064452584c901fe2ffc11d88b7116a22cc18f836f00da2e5c3a9875b0eb2265c54f86d7029a09f408e825306ce0f141fc8bc5118d30065fe8b9697ff2a1c5fec7590dae01f25c6c36f0c7d2dd647a8b8c899313242ed8693156e2dd25fdca8713022af25fbc967079a2fa25c1c0131705292e2648a4a97e70144027814c949703fc5fb806d17e6292c44381eb17f32bc455e4bf781fe259c3ac893b0f2a1df420a83cd0cfe1a2c5fac5c30c052fce45a823b150e1cdc13f4a4b8772292a5f8caaf005e12140434bef847601f25f6c9fd12cd2fa64e7841689931aec2648be911b90cee19d869897d70f14592c25316492fa607f8be896eb0ee45ba888897d30c7c5d2833f17cf1d643ca8be58bd61802264c6b501fe2f7447681f90bd613225f1c23b14012f862ae813097bf0f541eb86ca97bb259c5edc93b17b31df45ebc1f908392f5632a83cd14592f4e2dd85f697a3234c00e801300361f2a5e7c4af0eaa13dc5e6c7b70e0d132630087fb0fe61fe436d84c897672ecc3004bcb8fae1fe25e4c30104d92f1e32a8a2c978b19545504bc18a5e134a0c8c86d032221aa5ddc4ff0c812e1e34c898f09e906465dd819110de0dbc5c3886904762f0443f867f07f21a2c356842f0ba62f0e17c85f697830c7c32a85eb0c021fbc3fd89970eba2a841a183c5020610ac1db88649757148429587a283232eec18f8bb910fe19fc34585c30bb621a45d58a99078a1d7435687fb03212eee35d86b510de21fc5dcc655079a10543bd8bb7932e2a825d9c7f9175b1f5c2b74b858bde1b2a516c62b14592a863148bac807f00fc475887d064a2a844938633024e2db23f5c127095e1d4c3ad87b7153e25a43f54b778f261fca5b5c0ff06821d6436b8ad380da2a2a550c7650dae2b4a3f5c7eb15421332569c06d129f097413e474188862b4a376c93b15310d261ee8325152d0cee22e829b8f26209201fc741007e2374473886d0d760a6c45a831d01fe08ec1a0875b0eb22a7c36b834906750e0e0098b8486932ddc1a4806d04ed0cee35d829b116a08ec18e80ff06821d4c4aa8a1d11d10a6e1da8a4a82e3155c2ae89b88103019c0fb815080fb01b413f403f864a1d040b8803f07ba))) (q (q (ReplayFast.packedGroup 6 0x168c6a0c60d0ced0a6e47484550c5e0dbc0d288eb053613f431a88e70a5a2b8c22e805d02c603ac67f855316620fe45a7cb4f06c52b8e0d288eb11ce14b425784550c5e210446f88e30f1e1e443db895b128a24e45888adf099616a4066844500662b8c44f429b88aa0dbc0d288eb196a05ac35c805d11da17ac324845d0536322a69fc247049e271269ecceb09f534ee1b78c6d07f21ae41008d39931610a269bc4530bb2123c348861b0b1934d62bc858f0b1a17642294d3383f234ca4d1c5e31345344e3b387630f4220946894d3398561072685c4550b491ba6685858a8dc31ba437080869a632bfc3ed4d2f883634b666385fe98ef348c34f49a398ee1a7a267c52b088a133c4d184ca9a4b19446924d2b895e13d2694c4590b3e349e4ad878e834b069435a88ed166218a42f58c770d321834592845511d1349632989b89a4720ac690c7850829347e27a8d1d8c26167a68dc53f09cd346632986989a2f287430b84f697f703fc5fd4d1389ee183c5164d0b8092114a682c0f70fd72bb40a543fb863a03fc3f58b96834b069444f83fb10da33e61be8bba99ef11542cf43fb91d2069444f83fb1192338e1b98bbb8b5218fa592cbbb0c010fee1fd88dd03f218cc0938ce1078a0f4c47686d30d5e2f2c2a985e31649338620d8957101d2f2e35586ad0aa60f1465c42158aa61aaa0d2c3fb11ba06944648bcb042a239c18e8c67110e0ee445a89710eb225043ca877f082a299c1e288ed0e1e2cdc3564c6783e6040c20e8acb939e0cfa10acbcb07f623740d288c915960ee42ed8887063a07cc20e877b0efa1dfc4aa895b12761cd419f80eb01ee21b4318825d042a2a5c27e827d06a223b438783c500ba047434581650d5e14fc0e8856095972f2c1fd8acb0a920eea565c1a511922f2c56583fb11ba1a2c30e86d318ce299c4368cdd8efe1e0439a87930f2a3252565c3fb11ba170c3448cdd097a2b2c6714c6789fa139c08883ba959707e40f9886d1596221a5e5cbcb11ce33e466e86610a7e1a3a5e5cc670b860fec46e8bcb1a16221a633c3fb11ba069446486930d1a33dc28f867f110e0f4c0f98c159356106a176c94509990696670886d06ea257447388e9034a170c1a38c670c020bb434685eb0cfd0bb61fd88dd0c0223a442088e305da1f3c3ed87b70f0a1d7420e841503d207cc0fd82ef14f6221c365862b0ab20ee43808a4d116a04b4191897085db18044748c1505da15bc2b6851f13f62cc2176c77f0e6a1df449d83fb11ba210446f88e303d207cc0fd8887077222d411d8971068a0bb41918321020a253260ac3fb11ba180442088df11c6107420a81e903e607ec177888714f61bac1dc8559116a159c2908c1498cf0fec46e87fb0ff21e143ae873b0fae341420e841503e60f1444383b9116a08ec4b882790636319a682c6930d1a147c33f8cfb8ab2159a670c3fb11ba07e467083fb11ba07e420e877f0e6a1e4c64ac06d0c0209f42cd845c834b0fec46e81a5116a3254436837512ba239c5e588870772342a64ac3fb11ba28d60fc8ce2834b0fec46e8a350c061fec3c281a5150b2f5c43641a587f6237430187f30f261fbc3db837512ba239c47484af179618bc22a8a85110e24e422e870f1a16047402e868b034a06840b14a358c061fbc3fd87b70e7633742e98661146a2fbc4364a3586ea257447388e9095e18bc22a8a8509ea23b42a986ab0d5e10242fb43fb8d76341451a8c9507f5335e3018cfb0ff5325667c857d19ad2eee3ee859e87f70fec35d8c95113e0de45dd4c9591ce28d41fd886d11d21aec685888701f207b464a8abc9a130d144c08ab8946b0fec43683b7110e07b451a88ed166217ac592c56d18121f5251acd051a1e0fec43683b7110e07b407b83b5116a08ec684834511921d6c3ac836f07f22a7c36b814b164a09e21fdc8e9147a13f447384af1a26227c1fd83b7076a221c45a823b020614bc51a84cc87f728f447486bb08aa13f447384af1a2e33742e986610d1e2a1428788ed0d561abc1fd85f69a2f28f427e88e70d76342c443852f11d218bc34689af0c8e19fc5988d158bd6270a689c5a91a0934462cf87e50fc21e8441284f50c1e322a687c5a9113d33de47286930d1a150c2a58cf69a1b082418984309a17342c34786930cc23372685c8e50a86152c66e83830cbe1a32684c31d067e0974683c06d0eb21b5c13e4d058d762e34464831d137a0dec1bc886d113e09740368d0511d126ee1a889bb029934163188455024e0d443b28d038e4a1172680c52f19ff12bc26684f5128a1ee267ec93b172d240e07f890299f71cec03e4ac787a62b1c5334cf78cbe0e0a5e5c52f03e62f2a66bccf90b0e174c67b8cd70d1d33e634686930cbe335a34bc1f900da054438687110f2a1dfc3e9860108361a5c2b64bcd89ee2f340a54cf791ca198432f8cdd0f3e0e0a67ac2910526030403c4cd791ca14fc66b4cf38cba189a678c1ed0295327e22a8c9e99df186c2c54ced8dba2a5a675c7a10fc933a635a86ac932326445504bcb8ade2f2c3014ce78d6a1902672c7250fa9338e3018ce1998e1072647cc8f0d55337e123824f08f1337647285d30bb20e0a66dc95b0b45254e4a9841c99b318942734cd78a8a0e0a66acb310ad1334e1e88cd183d2105a667c351069a1b1c0e18703025d333607f8adf12f7) (ReplayFast.packedGroup 6 0x361622a80db11920974319884111be238c39287510b4616942b98d6a9b0725843dc4d6b88aa11742f6806b1a722ace55985669a73156c2aa89b899bb12bc22a80db119218cc42088df11c632563d587b10f6e256c39284f9162204a4647c80108b12dc62a98c8e93d727ac1a244c981d6147c273433b868a0cf407d885685371bac36586c1041b215c077833e81b7036c46e820d06e6227c1ba886d03f23372106c0db11ba0a6c473833b0c7e257464a40db8536239c19d81a511d62394421836f14e221b406d820d116a13241d988870a6a03dc0f68d6b07f210bc1868b71113d083614d88e7067623a4538886d034a23ac69c88ed07f217343018ac90fde1fec3fc86110c0a191c30787b70eba1f5c35785530ada13dc0a1833e81b7083445a8d3911da0fe406d4d39834a23ac580c64918f5036e19d836f10862d3c06d842914ba107e4f686b10cce158206dc33b06de2d3c106829b11ce06944728843078208240d080b101b6187c33383610ac20c0c35840db86de29c45c686af197a158406d8366841b077c14d88e706760dbc53881a511d62c0420f83b3110e14d46b58b4f041a029469c89ed0d5e35fe2b08d4b88f617da06dc4bd02760cc406d89890afe13aa69cc6650cce15842fb86b09603077c19d836f034a23ac47288431602221c29a8d6b07f210a44c58b4f839a07445a74b01841208041fa8d38950b14b4580429b91d22a14262833b068e0694475884111be238c27f852d06ea18fc57185a90c5e11546a9889f08b201ac2228d4d0d2a0a6c46e8d7d0b8a352c33b86470c1a19346ae8b251372178c0f48bca9a97207440c87850f2a36046a54d7d94da19ea14dc62f06ea0cec0d288eb11ca210c14d83f9023a04dc0ab8939085e1ee44c58961116a35ee2e6867a9927115422c4b0181fe2c0440e88170eba1ebc5674b0181fe290c33b8b970c1e2c02542ca8506ea21b41b788dd06e6227c2628c92950b0cec320498f8602073c207482784660d1219dc8e9150a23744c7886d104e0cec44f4a85834a23ac6be8d7b0a46263c43688e91082237c4718a850efa1dfc3c089610f261e546bb8d7f0ab636044dc80691aa536062f686009aff2a143c187d7131e21b40fc856c9afb263c43681f91afa26d43ed4d7d931e21b40fc856e9af7263c43681a511d614c42e58d7d10361f5c2b3856f166207e46bd4d7d834a19ec4754d7b8d7223726bcc029089135de2e2864b0ce9209e474862f06e6263c43681a511d61ae44768b310c9217ac34c8829104e1f5c3ca8a3b12e6170c2e68887116a0ecc6b24d758d7223b459886490bd61a62542c98f15092fe60fc8bf89ae717bc2f389b89ae312bc6b7c52d148d26964d28676867701b435c88ed0c5611540d288eb0d7223b459886490bd60cea6b6c417153a053a6b5c1a511d623b43248cd599aa204e40986769ad316a4125829092e707b44b94d678d4a0c142074c7598ea117a176c2ed0fa135962d4830d04960a5c3798593007a01e25afc33f16be0d1266eccdd0839358e409867a9ac31df4308893b0679325643681f9192a10726afc4130d79356e0358d531aaf2ddc300498f834a23ac4c784fd11d2239c2968d5711ba1ae44768b310c9218ac68a4d57834a23ac4c784fd11ce14b447483750282210446f88e31aae1814306864b0c9a356c40b87d30cf6159c2b785cb0ab607ec3d186d11abb11542f68b249ab712bc296834711be238c3d7898d15be132c222879d0e02115427a84f90ab63566066812c9aaf12bc29686771022205c40d87b70f261ebc3eb8adf099615bc07581df1aa6017422b8163023a18bc49c4d5388aa11726a6c52d11da2cc43248d49935219da69fc6731353204c2b3498f91d20694475898f0c8e183430786490c96193447686b911ba18bc1ba8643034a23ac42088df11c611544d488e715c614b422c845d088a16a444f806b164a17b44dc81e90ab615ac559c6d509e926a622a88ed0c5e0dd40d288eb11ca210c42088df11c626a4559851f0a6214d43d18887022213b42218b091a52154c2ad85e30bda1acc36880b316392ace6a6867a9353115447686b911ba18bc1ba8643068e0694475884111c6170c2e585cd116a26a46a48b250b2217b42218d4b156611624c7c62f06ea190c0d288eb131e115446e8d531aae239c6a88677102e206c3c987d708b215bc22181f31a7e13a26abc52d095e35526a9c4550c5e0dd40d288eb095a35542968d5311cd355633b8d4d9022205c40d87b70f261f5c27c845d0ade047402e8d4c9aa7147c0d288eb0a6a221c08884ed088612b4312862f06ea2394421898f08aa116435e878f0f6e13e408e8a0f06c6059c05f8b1c9aa3147c29a84e71a7f044444349a99a7e12fc08589a89a07053c681870c9a930d1c2b8884111be238c22a862f164a17b46a5877b0efe1edc3c98b1108ba11643d1879d0052215c6a44d4f89f615b408e8d4d83be05aa6a5c41d082a07ec0dd8a7a931f1ae414d88ed0c5217ac08e88e916621154645898f09f535262bf85a9113e1df449d833d1082237c11b823d067e1b3c07580f51936239a64ac7810f2a1dfc3c987350b52325444f4d4794a20f4c4b24d458a5a19ea6a1c6b90c810a6e474862f06de069447588e51086115414d81df0406082c10380b1110e279c29a82530ade1f3c3e8895b12c2)) (q (ReplayFast.packedGroup 6 0x36c4648c51034a23ac0da86490cea20743ae881112aa036c464862d0cb2210446f88e3108628640fb81ed110e0ecc45a831d067e0cf407d81430472203c1f1829a94332eb440d4843834a23ac324867510321e5440e86db0cb2036c464884111be238c291853119aa12ae5ae814e836b353444f865901b623240d288eb11ca210c42088df11c636ac186830b062622d405885cd036a12ac47686490c5a23a4598812714321fbc3fd87f10f6e265c36d896109ee322c0a78673096a179c0fb853118c9286606d88c90cb2210c6a6889f143223a409381a511d636ac47284ab11da1924189830b016206d418688b50b9a210446f88e31aea20ac41189610ce6148c2988da519ab07dc6b985fe943328646a6889f1b56210c47284ab11da0de421583c5192a23a250cc1a511d6353444f8dab1086239425588ed0c920c4c18580b103be0804443853519a912ae189830b06f21ae450c842b09561abc35886650bed36ae6a6889f06f236ac6d388ec9b57036c32c8d4d113e0de447488c9024e156464a83c5084e077c648814e9307049c18e80ff13062e5a687cd4d1a1d36a65cc8d529b4f16a46374da58db6053a6d1c3d3130b2c3c4c2896c9b4335346cb889e9b3f148c2988786929b096412a894c9b3b1edc27d4d9b84ea0532264c33f099219da6bac0db119218c40d28d7511d5353606d88c90cb209744748cad8c62049c22a8d1709f2185c3098351195a168a68bc6310f821ef43b4875106a218542d14c95834a23ac324869501b6232432c81270c662cc4516882b10521da43d08d1693831a744e0856896ef2ddc22f480197ae1962397cd21103a19da37bc11109d919664368659113e0df43978d9b1a9a33e435c88dd11d212bc06d88c90c660694475852d063a210446f88e308aa325456f84cb006603d42228d8310022b843ef86f70c96336a6c1c64d1622360c33b4c9588aa12bc3198c949a9b0df46cb81a511d613f46a64d918af209c2397c72f01b6232431988e88e5f036c464831d0f061f5c3be89610ef6255432c889f10da0694475884111be238c397880d06a2070c08e8cf91b2223741e78d771b3a14b450b86770cf607ec32685cb13713676436837d1b37239c27e8d978b52190a6c8c7830fae1df44b0837d034a23ac35c88ed0c9236446cb88e71b322bec4434d99840e04440b34d978efa258429686769b23069447584fd1662239c29685668e5f036c464831d0efa258449d81a511d6237c471833d067e00c43978d558a462b1e32686768e5f1df44b08d7704321e043ca86030b9a172c120872f0f45253e29887d58b9619ea377c6770cea121c291879c8cb321b43ea837b11ba196431c80db11920694475884111be238c4a78415083a0f3c1e881fb1b2a1b442e585c50f46148c3268677158e18c4377494f81b6232418e877d12760cf419f823d046e2b1c318877b12aa036c464831d1082237c1a8894f019a1b02563c0db04ba23224a7c77f0e6a1dec4aa80db11922104471880d079e0f4437588e180d609f232cc0db119221b43ea831d06f6237442088df11c618c412e8d91047a08dc470877b0efa1dfc4aa893b0e6a2a5c1a8833f04fa0f3c1e880cd0cb1238606d88c90faa21b41bd88dd063a355456388ed0c76364411b823d04ba18c4472884111be238c20a83c5079e0f444a783510ec21d9449d86d70f2a0cfc13e80eb00d61b2c36280f511ce18042f186ad195223824a7c0db119221b43ea837b11ba10541e883cf063a364411b823d04ba210446f88e3129e0cfc3ac86d704fa01ac36586c5025223a24a7c11d10da1f541bd88dd1aaa10740ef80db119210541e8863b1b2208dc11e884111be03ac06681650d8e0174381894f025e1ce639c84550f2e1172377c31d102220744aa87850eba1cec1a8841d067e09f408e81df01d61bba6cac6031afa2b243fd85230a62192c3c28cda9aab364411980db1192097431e80db119218c40d288eb1082238c27e88e911ce115429684af1aaa19ec33b85c30c1a164c2d184430fbe364e4a284ca9a9b35344734d9181b623246c7c31d067a1d6436b8d8d84ba09e23eac86d0faa23a26c5c6490ce635464cf8a3a99b7105420e8cd3079e07ec4dc47d581b6232431981a511d6210446f88e304ba11543ea88dd1aa2336c27e88e7095e355433b8a430c1a192c32685a30fce1f7c3c28769128a334c54b84cb079e11144dc8d6b83f610726aac4af08aa18cc40888170f6e256c3d784f91622168c2658129088e11145704cdb834a23ac06d88c904ba11546a886331082237c4718d7d0b9617146b586771aaa20443098cda9ad71154306860f0b462c943f287971ad535460d288eb1aa214b44734d518a3e1f5446e8455034a23ac27e8d510a6a12b4443811109da110c58484590aca26d43cc4d1587a62b1c571c5eb15251f5622a80db119218cc0d288eb0faa2b8c4738d8911da2cc43248d151aa212b42f58b869a2b2b8c4738d151b131ae44ae4d1581b6232431981a511d623b459886491a2936163dd84fa95c71f545714d4383b604fa66ec05d02d92b8e257845501b6232431981a511d614b466e84cb088a36143de84f51a862cc23eac4fd11ce12bc0d288eb01b6232431984550a5a337456f80eb099611146c287bd0faa13d427c8b31023a31bc571845d142e01746c3c1df02c5) (ReplayFast.packedGroup 6 0x375c4584e23835a06c405e80989c4324ec4b08a43067d387e29f854517a1387608088569c370ee42ed86610d2128c61d681850cda22345184e1981e22ed270bc6630dda1a442ec8bd087df0fbc1cd4c838a5a320a70ac4511029384e0fb8067029d28664a28961143138464a28ad0905f19ac4174e0f8a8e15045e84e0d85520b6a705c66d030a0e7a5a9c5bd16a538262a1868e9c0f0e8438181309c0b14c433d4e03847a08dc3624e0186da0d8a6ffcb31124d37f61e283c70d5e19a406d4a9794922a5a6fdc3ad073d32ce3168cb29bf306140d84df786e622ba6fac52f020612bc5814df38cd616f41d248cf830a233a6f8c6d30a7e1a2a632c62d18c935961d98d6496af12c45ab4d0380d2340a60dc4391835061e00a8186994715ec6514def8cd2199433383829bdb14b4688c6490cee26a62ac89a898cb305c6324c859a223212619c4a318652dae18e8b6a98d318cc6344d6586f23592646c31d19192d5e3078b569ae7128c6b94d39894234e24a6c053129935763178d5c995f18c46574171894205c268ec62f1a39074e1b581d29a6b004469a4d3b876634ea652c4391949306e0288c1a95cb20d4572490f8666243a4f0cdc113c126de00b89b680f30dac03c42238652088a402c3351009061e336818699470ccc6514c1d8ca63072379c3b30de51fb605187ec9b130dec6c44b8f917e2e3a1c1c8e507052d3e3358b4e9bd70eb40d981ad012606043d34de9882a10741e481fb0d95023648f80130119379e115826c8e6f1cdc19e4a8b95162e2422e4c8f8ea61d6c4ad8797191d332e02e8cca9bcb01d453c829705ea09c26c9cd930f21340e0fb8d029bc7210c09f4dd5817e01ea6d0c2af0745345e0938cf098d30d4468b876509f21d446344c5b867e0cf40808c5a8dbb1b74406480b92d619ea169c5cd1ba90b3e1298cf4811b247c00e801b0f4d0126046800f009200ec16782c705a60e7c064849b033e06220c3c187066a0064007847b101636841d14de188aa34763db895b1a3a13e24efc3ed065a0d82185c65f0ba61a3203cc9df04d20c2c03c803b0521377e3ae87da80f3029403c89de9bbb0cb413483ff06c131d663a84ca9bb70edc2a586929bb310a4215830b0955375e2f5862a936f00644db4dd592c219ea6e9c1fb0add37461d6818103611b5636a84fa9b9f0d940ec83608c3313e43d086188b73179415085b89b9b0ee445b4dcb8986189a10ac5e3042934f63188455024e34f42cf4dc980b2016c1b34dc7912a0ecc4614dc5811606a26e1c6ad0d5607742b04d638a6a07cc6b14b19928a258458c4db594d611446da85770a8e15040094dc180b2016c1b24dbf83da14d46b1cd630add2eb61488bad062d1026134840906c136f622a87df0fca25843cb86751aee1bbc6a984590b961e2c6bc4ceb8c5e183430785a319d613e26ddc7931b7301746a949b7865e26da6dbc30f00e6092414b4aa9865e2aa26daca6b022a18842754dad88aa18bc221845108b232843c7836106c61edc4ad8253023a338663484f8927b0adc49e4a8184721b12419c5cd14a10c4e0718ce083a70cb41f683a906c60d8413482671b5a0c3418980b11066074c54082b6982318a41ea8c109b67093414b42ed83e614bc1764db18a5a15643e985669b5f231435a88c69b5b0ea425584269b570cbc19887c29b4b23dc35d89229b430bf415b4d9b8d6a18fa176c2ed0ad135d625484a70d55353629684ca9a2310e421a84d09a1f07e455e4ce183a604ea66ac0fb00c6054264ac07b02d5318e0b3803902d531463ad894112d2205c5b34be997d20d125d6c29101820a4a3fac5cd0fe92e1e08180f710f12d760f9855916b92e0e0f98b5d8c9214d44d24a738c922bea33cc93b12c20cf43088678912322445c1462b88aa18ac2ac8d110c1a184c5c341cb839629ca5a7c6630cda310255ac2fd060208c224cc49915692b1e00e8ac6966309746564ac78036004c23e83371851299e6cd835094332b7433946f18f3a1bc43288976941b147c2b749318bd61682474c37706260c2c1fa80b111c704dc1b345298a522b1a44fc3f9169627b2421c16d039a05a2420c3cf0d951966079833e8957082410080b0836b0fe42158429169e29720d2cc6909e9036e6a6889f0cb2036c46481b5095618b40d2837911ba0f4c18e8841101e25544214841828a051c42041a591c6069431a8da0834b06d402e8d4d113e069447588e9126223742e688b5061a2832498c4ab0cb2036c46483d3108612ac06d88c907a606d402e8d4d113e2554533877d127624c4129829304662b6a498c0db119212ac316880c91d3069447584ab0c9219d440881a511d612ac32486950cb2036c46488e91662049c50c48438ef625b2255c8ed0956210c46e48e39a1e18fa420cacb082d200632585c90ce912ae32c81f910021df449d877b0f6e25540da80db1192210446f88e311d218cc093893100d2018c18e833d19c20d441e78219053506d60da88dd0cb2036c46481f9083a1dfc38884aa836b06d447688439a9a227c1bc8d0f18dd06d642181a511d6192434a81b50cb2036c464884111be238c4748b31024e32541f283e314321c1c3e78811029e25cc33b81f7110e148c29883b318c626e250cc62d12aa1edc4cb84f709f6322c30b859b06a1210e0d288eb0c9219d440e86db0cb2)))) (q (q (q (ReplayFast.packedGroup 6 0x1cbe70e834488e7380c42b80f5067d0186030847311a61cbc48d86bb0d6a23d468a891e90a7264459a472f90a61fbc39788f500c21ae459d485380c21cbc47a86b91aea247a397c66f08e6234c03084130d7a34d4568447380c223fc427849d094e12a448b847310ee1cbc724891f0d6a1ae453a891b11ea239472385230a6207e45448bd717da17143be80ef0f3a24ec701833a8e5f11cc43b872f1bae247a397c061094e12a435a86b914ea246c47a88e517ae258c4fb447380c209cc1ba847309fa244c6eb891f0d6a1cbc48d83c50a5a35f42e188528e5f018435a86b9123623d4723852d0e5d11ce1ba806104e6129c2548dd7123e1ad435c8a75123623d44728e4708aa2b242e18853078a10542398dbb0efd214e42980af094e11ac25486b30c36187c1b0826d002208942c88dad08a511ce2e5831f0c5e11cc0c688ff093a10543bd877d0f061dac3db893b0fae0e2458889671a9e07040678c7c88e72d3c48d8061133623d435c891f08d611cc23a88910a6a1dcc4088d75932e19242f58c8b122d266e235847308ea22445a7891b11fe213c24e899b0a6a07cc20e8c990efa17142e589611c4214a40798c979c061e724cdc46b08e611d4448899b0efe2aea4cdc46b08e611d44488b4f123638b443b84a709521cd44a0827914b22b6c19e825301b6234c18d860b14ea0dd448f83610bd60f144cd4b4f88d611cc23a889100c21aec47a81f3083a1e043ca86b516772f9448f4b238466254a030c9171bae018234cc6ef01de380a030c06111ea247c59d88e51aea197448d8def11a60c7432384a709521ac41e2827311fe213c24e8b230ec224ec3b6896112960cf41c486750cee35dc01880cf046e1a62030c8ff109e127425384a91ca6234c030891f0d6229d46ba83c511ca191c32e831f123610543bd877d0ed624ec4b08389070e296419f86750cee35dc10d823d019e1a662e585051285018603085eb016e22fc314899b123611ac5dc80db169e1a6205bca93175101862f58e5311a609cc23980af08ea11ac1e283cd01b60cb405b891b169e392c6f3836106ea21dc03085fd0b861a341d783b1117e224455fc23b1c59018672988d3078a0f3406d832d015e09cc05b891b1c96379c1b0837510ee0a642358b4f07ae0f54427849d0ff61d3c39d8abf00d6018434c88bf04760afc6308e2d0dc131862e78d0c957f09fc11d88bf0d330ebc4e840b79ca6234c1e680db065a0f1431485eb11fe213c24e8c970b96171405b86010ff61a643c2873b18c209f443b8253157d02de2f58c970b8a172c1eb83d50c5223fc427849d016e26e430086998c921fbc3f8899712c21a642818676816f02dc625841c9ca7104c1a38d151ca6247a57cc1ed15f1394e05780ad094e12a43588d750cd2103269ac4a708d612a469a4e5184760d12727c1fb0da1393670186ee9bdf129c2548dee9c970cb43318473015e02b41ce83a507620624071801904da0da2723c47308ea129c23584a90c9e19241c18a75123d37be1fc86b09b9703341a84ae780ba053c08e8ae6967f0c741e98b3e9a6b0f141e38def0d65343611d82c09677129c2548b3a92b3152c2a1801c845f256469a822f11ea17e61bc86bb177508be00b8d0d045e372c47e422f802e343433183b10bf2388c11745f98d2a0ec433183330af60ad41ce85f90ba61702718ce3111f134361bc86bb1a1934d64ac8d351c8e26662bc89989c8f391c724cdd7122d17e618285f89c8f104c72385d3045d391e1d886631c47152c2ec86909be7375c461422f85b20ec433183330022006400e81850a860e8c711822b056208bc5d6898906fa046269ac9590cc60ccc6ec8579048a16a42c685d90ba600744c48d349b97198c6ec83b10666006435a8e2b1c6a1a3c2a1801d0af6372a6ecc4a9094e247c35a86aa92b3246c16c8dd9075223ec4ac8a2f125615e412285a90b1a163c24885e11946099c46c8631075223ec1228ca304ce23641298df3078a391a6f9c2450af216a42c685bb08f60ccc6f986b302fe15824acc579048a16a42c6858f09221784651825304ce256446c4dd98af2246c16c8333048a16a42c6858f092217845a98ca3078a094c13388d90c62376447d8e4795222032722c6bd17752eb612285a91759376648d82d9002e0ea41bc8d0d0d7239144954d0d875234341f88dd89c8b391c19982450b52163c2c684910bc22d4c1e28e449c8f170c4ccc245133139162f585fd0fde265c52d89269c8714b464c4e418386052a71fc345020a215a71ec9cf12952b4620a835392ae2cd21a5c3530c160d2a4cdc649133528c607f852d0ce6207440b875d0f5e2b424c0c98102950b661d68017002228c415582d91c6538ee1b789de8c0f1854303834c9c7300646e54c4b98121e0252acc4b01ea1b02487c10501ea29546ac42d9802e004451883ad012e0b644874e378a8e126a71ac663136138ce1238ab505c52d561d68017002228c4719890f16aa186c3cfc2470bba1e7a719c2ab075a0b64719824705c538ce00b801114622ad2717c64914592ad62ea8e2e905f0c7450e42d98556005c0088a31075a0ccc04b808f003a0fc4519857b105e19ac0ea87f708222ad418282d90b8138c66eb88fc9c5f177400e4e259c4a22b2716c0f703d62802715c6b50cba38a634684950d1d389e035845c9c4b) (ReplayFast.packedGroup 6 0x13cc72981f90c0a1d02279cccd0d6a1ae447d88af03f234cc49384ef80da13cc277814f17322e02666c629116224ac5d2806d0e1e33346ec8dae93570c4c1cf459d924a1ad44914355828226ac1aa8e5d0b3914760c1851c9cbb13fc72b459d8282167472e837e993b170c4fd459d86de0d54305859d114232744554ccd84761cda2cec36f06aa1824305859d1cce333447b4e6786de167433783550d31247e31789208b3b0d54305891f11ee2e5c3ad87590f2e1b5c5c0806d0b3a09f248fc3551356387448f860b1939247e0fc891f122608ec7314e6580da09f2731c9231182224c32e8e5f877227421aac3551cbd39862a28b749cbf396c72ec36f1c8d396e31788f89cb318bc44a435586aa0dcc7234e578b5218f21aac3550c0a395c31d8e5303f21d065eb8a8912261dfc2e182330f261d042c94e5786aa13247294e558eb225043ca877f0c022dfc20a44c98c0a182c0fc8a8917ae244c2e1877d0efe08cc49d89610f260cfc26480eb1c661d042764e538c5e22b2723c6311c8d392e31789269c9318bc4614e478c5e235a1aac63106a935be2f18d2e9a5b19741dc89b09807154c2b64b7d96fa15b21aac1f9098a26ac70e860b17b60cfc19e80eb01f603dc077835506e6236448b865d0d16170c5e5841d0bc634b21aac233082626ac70e814106fe0d5431d8c030cba35bc2a488910ba638cc2bb88bb0b220cbc19884510f5138ce31084d70b2135be27685850d150d56209814106fe08cc4d58e1d06aa300e45782371c650d5631e89b306aa137444885d30b250d5632e868b09d6174c228858119e60d5465080a90bed273634585530a3e15aa4d5cc031c3a1ad435c89cd13560dcc6b78a851c6b235431989209adf182c4918c9d83f22bfa601ce1d0d72300c4d583731b75300e71a8e1d0d6a26ac1b98d6e9357387435c86b513561a644e6c6090c0a23ec60188f68d331a644578a8511551a66302860b03f22734542891110aa24045448bd7122617143be893b12c21a6419f49cd95fe248a4d5c6370c72387435c86b50c16391c45088fb13560cfc19e8e4901d608cc40b879300da117c2218c9c9357387435c86b511f6181431b86390eb625043cb88170cea19dc2e1851f00da117c4d584431399391e70e8e470d6a22bc71ac6370c722f6c71a4e498c160cf41198605099219d431085c30b19391e70e86b902820dfc1a38e1d0c6e18e435a860b17b60cfc19e80fb01de08dc7198e358c160cf4119860515122f5c2e1877d0b1a258431084c89c6707e442e89090d8e01b43818af31a6613cc0e2813095f7181457d4e1d8c522566317892880c301844ac49d980c2276255ac061156937be0308e3285b3018416c4b5580c22d520e5c061039523a603088e8958f018456341d380c2074a6dac0611b6934ee0308d3a89570184255401380c2004a00dc0610035241e030890692170184485498b80c2262a424c06110910076030801c93cb01844f243f580c20fd2393c0610e4d2c760308b1c946701845194a1380c2284a1afc06106bd278603089e094ff018453f4a0780c2281a3fbc0610fed0fc603083f081630184058497f902e25fa6ecc2bd0c52182c0fc891f083a22643be83b9184624ec2a48b97124936ee465863311f136b62eb808c9aeb06a40d985150315125e04b82db092e01140d94d6f91b218cc4934d138bba344a6a7c1151a6b11342764d13849e113c2c94b3380c22ccc00d801308fa30a263bc0611682242c0098c28980703fc6b74b4f876238d259dc4e5008e139a57fc9fd172d2b36023804303612b2e1d788d2954f0dcc6cb4a6983ce15b24d5c60b0b161634221823308be2b3419e47378c161cdc13f491f8c1603dc5658994923726ac20e491791b223542a488849227182c47acc030839239661088c091a7198c34848bf9246225c2a38541188122462a4853f0a8a2242454c3cd082d213e196836489531564689406180c2245a253c3730c85106e625841a80c3375c030449d888a132a030c0611236247c32e8dd888eb110c649446b840e25ba0c8c0ef01f61b3a056c52d1b15018603080ad11ea0de42d48c6f1675018603088a8815b19bc23a846b00c222a42d488d311ca0c7c05689f7103a1d7419e8233032216342f082bd12ce00c4408876b0c9e1e140db88bf109e127420a841d17ae37a41e481f303f61bf439586eb04821c4c003821d0436041c5ab87fc8323234c47280ad13ee20743c28191094e12a430d88ff8d6610361e28414815b064445f88d3082602b420648bf8c5e245a206c8d311ca02be3278ac8815b018445485a911ca193c47f849d015e02b425384a90b86173445f824b0b2616342b8861b0d6610341b98d970a5a244c27e8451122e33d422a8dbd154d294622a84f493370f14534419191a6239448f83cd0322294457f48d39336247c5a783d311a6104c337806111522ede35e8ce2969f266c48f8649169e2a8457fcaff10552d3e4cd8a51923e19245288b4f176e1dca528c64914a22ede5db8810969f247c47f884f0b9607a40fd85650a4635cc63b4b3b9c92247a4cdc4a9094e29d4469899b11a61dec3be89551276258456d894b0c6234d40188d7711fe213c24e880f101a033410c86c50dde19344a7879c933734d420a4991812606c229dc5cb0a7619ea4b1c5cd0ce921de1b68207084d)) (q (ReplayFast.packedGroup 6 0x22542978103159e1df475b4ec3875e3afa567c93b128a2b3a760cdd7112917ce2f98ebc9c7f13f449045f38be61fde5dc80da8be70dd433183b11d7e0f142f9805100aa014c42c8e87131a20946758a2c8be70dd41968dc10762198c51f8ebf07fe02c405983c50fee0af420a80b70ef61df42f98997127625c43088a49145a157471f4ebf865a0e741b082fb85f6379a3fbc3b10fed3af627e8ebb9bae24823fbcdd7065a0dd46e084c50cc6230c16c8a390fee09b41b2813502a62c342a1854b098622ec6ec4b07875a2c1a75cc1ff03513ad62a5808c9d633ad47584eb795762252597c01503022cbc0584eb586d208ac1ce4eb38a8606b2758c369073a0bec1364eaf9d2a22ba756c52f02062c9a755c3b912253aa606686fa9d4f0334701416182ae0582752c1e103de1b2a397ce030e5d3a8e1eb8cd09d4315646954e3f920a245446186cb047638fc4b84e8780a2015449c88588e5f1cbc19e4b0785b23a1c58381b301261fa2473cc3111cd3a7e0888e869d3b29543754e9b8a9602540d94c398802198c0588071017630e46144e998cc61a3274bc8ad11562204740c5591d013a564568ded11553a4e2f38baa9d2320ac3c28c3098ff055c63f4e8f8f9e159a746c109021e007a745c4150ef61df44cb893b149225c2744c109021e1efa743c109021e1fa2583c32d026a06040748161160d3a1611d8c5f082a10741eb81fb0d96215c19e8941102e20ca740c4af05d930e60c081a881a303441908105187139f603288569c9708ec5ce4e47889e012a6bfc6490a5a19dc40e875d1022265c19e834501a20c8408286c10d8a1bac5ef855d161d2e765ce8a5882c3058463fc20513c131ee52c80da837b06f463f42ed82060bb263bc54515f131b61da89d0836b0fe41b68dc90369024604881b295f3004c00e8e7c94bf1994333801c948f11f463b491f88a2297a042c5cf010a0b12304c669197518162288599849e16421aac05d01d6058a18ac20b040602c217cc5991d020be47258e1d06aa362448f852d1c8e18243028a4718f6040c7248e59040e0ecc63642f99d0a0d5470e8e4706f619746bf832f07f219743578afb06f62eec17c815715f20d9a17cc3f918da10bc1da82f90bee0c5423d80a30ac13a1674183549aff0fe470089ed06c21abc09b83031afd0d561aa8e7a9d070dec3204e818b321ae470e4e7f8f221162501c24b140516662cc8e469cfb006c3ec4e55879e1052729c205016133a62e98b8e99971ffc4674b638a823272595c3af0d192106701884095f7197467446f78a921bda553c6671939182e5b185fe8b3338742cc8ce306aa39ec72d83730c12181435a8e4b154e13f431a891f0a5a19dc40e881710361e143ae87af0fae132c2b384430aa6182a502cdc1163a284a47fc2671409204e126808b0095182e305833d0466163c30d86230aee10242fb88fe8b33166470e4211814a08422ccce531cb6395472583551cf60dd43028b2b0b3218d427e891f0a5a19dc40e881910361e143ca87d7082a18042b383c50bc6154c358459986aa39ec1ba86090c0a2bec48f852d148e19dc40980eb103a20640ef873b0f2a05b4300805d0b3209f257dc3551cf60dd43058afb067e03ac3178ccb0cca199c64e88209997181463d8e491592172c2e285c31cfa19dc40e88190f0a1cec3ca86010b321074665827c9cfb241448a88590c0a182c28f85230a6a139c2768a1f0f0e396425e84bf08a232743df82ad16aa170406d85e30c021fbc3fd876b0f0a06dc6b58c250dd52bee1aa8e7b0c0a1d644a087950efe205c3008415083a2bec33b85e3078a077c72c851f0222139c5158167097a1acc09b856096570d5473d86090c0a182c4d3891f0a5a19dc564881d102e170c3ae87af067a132c1198b2a9cab0d5473d8e530d6a257c48f865d0d6a182c6338e591caa25c472f8e489cf718bc43d4e799a421fea73bc1f317ed06d635b865d036939d62a1854b17a1074e1b581d300b6277a739c5d30b2139c633288ba9cdf100c1968368917f131444888be9cdb17646ec4e6b84d202c2409c605102615ba734c667193a163a733c1ad0362073405e82129cbb0ec41cf4e4d8a8a14fc0464dd98026006c00e87be9a9f10f42c74d3b80260942666cd771c993276228844b08fa006c00e843c960b15142ec89fa944f15e431349b1889617742c949598a8e353a39bc32d144d13be334832d0c4d13262e182330b2106d60da89ec86ab0d5426484ef1776394a277ce470c5225642778e5b06aa01b44d88e5907f21cdc11d8e491b9234ea57cccbd04d926c63058af892271b4c4d846998d1e175c2cbc543100d13be1aa84c9177613ba28ec51f193913be0fc860b1ca601b469984ef10b22414318873716ca2bbc579823701de071460c44c99c8e387426486b91cb5132628e84c90d322a142d489130b861734460824b0b26110c5eb877f0f021e4c3ca84590b2e1802489c6051511147626485a903f2147411989128a3b18bc0a08355099226dc32181f90d3226cc58280f71cb236d43df8bd70c0a1df43c189610fae19d433b856d0b86147c2a9858d0b26186c2bb844b0a3a006a582c60b17b60cfa3a0c66f0d791a6631489590d6a392a279c6291609132670e86b909e61d0431a8e5b1ca619bc26486988e83387435c87411cb52e662e18c888e83) (ReplayFast.packedGroup 6 0x5044ff892917921866296892b1162115430c88ed11ce2dda5e4c929095e2f24075810f099a1e9c3da875d12ce23b416c8e51118d2f26494816902da04740ef8bc88b37166c3004bc988aa24e43db87cf0add2eb66128c5c96ef231c28f852d125619fc1dc8c2285172b84096828b0b452bd64ad89970b42183460343ff801e0ffc574c3711b2d29de08987c2944b015c0b44a1382222ba24ffc135021205a2200c01308a50ffe71883ff12be1af46eb8400903f044440f47f78cc60ec42a486f70b0a1a42200c375177217ac06d86010cc61fec3c28415083a0f140f98ebf076222521ffc00f07fe0dd457a43ff9c4a003c1ba87f707fe375c1968dc10cc62254490891510b224140f981030a5e2f8c2008ec311850ffe331837507623afc1e283ff01d6043c08489ff14ee37ca1ffc375065a370433183b1147e3afc1ff80b1040a28940b68a131be601743bf823b0e6a09fa4f0c75d0f0a278444a4a77865a198c16c8dc1185128961dc832d0cc60b6451f8a391b823afc0588205187205b2509cc3101b6198c1d8840d1d7d280e29f8e608a37146c261483394e62074397c7850eba1cba015c23b083a07ec375873d00562074419402b80021d743a7802b068927fe11d89ff0829278648a8859120a1cba4e9c17f1d711cbe4e986598e5e0c8c32c49d398be3a9420e49c18a6a3882427c96711b9207e2a483b914561a42015c02b144112761968eb0880307cc1e2840107fe105c058877b0efa02cc4cb871b1276066419f8345005a1844524885718221574365428b8dfe095c360400f893a003c1458928881f14bc44c428b86e223f427e8925081e22641458153021e04244f987a68517115427e8925051604740ac89390f7a1c942d4813510c60dc447f87a714f20d741ad8a131026110c22c440f895e07cc081852f13a61332145c37113e613f44318b0d109e01d43d3833106ca09a4140828b016205f420746df896e033427c45f38432168a007c49d06e2003c0a989f30be618ae6eb88f88be7375c0758e3f1d12225417bc1f3052b14bc037c56f159e1f42007ce311d6e003c24e8dd702b204dc09a805906e216a414a8aa90f7e01bc1ad8a7680df008442c891506e209cc0a083611426094c059808b049a012c17b844317be17ac36f860100de2dda17bc5eb0c021fbc4ad89970b421834550429580b20d7414a82f701620c3c5d68a790f7d003e0078e308423040c680400f893a08446eb89c106e20cc41b183c5002a22540f9800f02c6278439380b30be5003e1b8833106c60d941348015001e13f403b8281051602c40ea840e8be70dc451282331bae38fc42c8905112a17cc081852f13a6134c26684450c2e183c1a1881f0c5527061b8833106ca09a400a800f09fa2c345e480b102c605f4140828b081f03a43108b68842312741b889f309fa270420780750421103e3df87e91d021ea2108c9c1093a0dc44f984fd02c630cc06d83cd04220d9c1b182690c4631fc1268bbb0b520a5c06286bd14060c5a108c1cf0422103a619c49d06e2058c4e089f309fa0cb46e08363078a1c9c6198c7f8f7e1fa43d485590be530ce1268a258b520a5a4e0c49d144a036c1b889f309fa270403a87bf0fd22f5422a88290f423a824e0c49d109f0dc4586816318fe07fc4e085a9109d2e0e134828e944b0dc4586832d144a2e0c2008dc101612f265868bc8981b00c437d4beb80ea043c5868163179307fc0584b83865a2ac2401c43f10052c3603b820502c52c1e0ff8e5295bf03ac6c349c19b9239ac1b3484f865a0d6420782f7052918ae34d8c110be205c22f9c52f03e6270430782ec893b38c42f9862b10c22474495837509fa24a449284af08aa14b46c189dd1132213c06d864f063e27dc6b887fd102e041407a87af093a2b82427c8b111ce213c46349dd820637d43088d70909f0b64427811d026a054c0ac89390f4e1ee4049824f181a2c62427c32d109e2f241b148e7865a08ec7638415078a0d8c1b0811d04a6277449c462b95be0d1c0a0837509fa38fc455892312222154480855908aa2e0c31588930be22c344608d110a3e2c1c06d8bd510561e144734b07865a31fc5834b0d8ab2192411d8e8b07ae2c3427a84fb0c2e12dc096833d0e02250440b86ee961b08ec3e087b90eba1cec4b0897104fe39f437749dd93ba09e256fc4c51d5e375c42c8915120a249c324852d0ee6204440e88171036265c3c287af0fae30447518dd31afe1bac3658237047a380c52a84b315bd17ce0a085f311620dd427e8929124a2c3406d861988aa0d1c30c8a9904761d4c3ac89410f6e1b5c3bf893904f22fac20a4619863e37d444c8455095e24744868861118e0ee46198c25082a10746b583cb0dd60e843818ec90aca2c0c08280f51ab21b042ba825719d61862764c67f08aa12bc559851f184530ce18f8455095e1dec3be877f0f021edc49d87930f2a13d4588833d12ce389c22c86010ab608dc11e80f5088a30ca586c455065a2c3444c852f020637d456786150fbe1ee42d18ad512712c3633f88b108aa0ec475f83c5161a231c11d84151d8f1dec3bf87b70e6a24e413c811d04a6213a586c8630cfe0ec475f83ff065a28fc05882d9011e09b41b2813502a62c342a1854b011a337c54d45f39c4a17cc75bceb71d792cae3318b2a9d8b13f44494eb79bae))) (q (q (ReplayFast.packedGroup 6 0x226433f8b3f078a0f1c47683b119762e4c46382d9104a1e9a5c9c8b111b60c744b8823b0eb21b5c4588d8d11b52cfe4588ad111b52536035894c962b0044587c5a906fa379257ac5771ce529fe2bb85d3162929de25e8d1a94ab13f43b14a1392822b6a40fce311426207a522c5a90bb6092c4128d370b25284e1e9895992b210524c7c5770ba616322b1c0f50ac525963bd841492b317ac6254833876230e23b1c37d1b2d133e1838e0c851714d444441a592d6252a06ac10b14ed034622a81a4805738c4007802b113a0f4c06a88af01a2133c44040d1801e00ac44e83d301aa22bc06884c5028206344568e2f10561d743b4883511460c7419e8cb3167e252c10c8129181904be408867680570354007802b025e0f4c00780d500562b44097c83d119a234446c8833110900ae06a80d11822003c09783c507a60f341eb83d5051623643248763116600ac3be896112c51d8e41f8111075a2d5434184e709d2383c48382af087a0e6c01e8a4f033e0592341cb55075a189430e84bd097e10fc1ce8959055e004a015c8d1119a20f4459802b1d0904be068818d01aa13140078141025e0c7420a877b0efa255449d834b19662cfc12a8683063a0cf44a5823d1d511a0e4848649087504be46c8c0711ad035600780d501a230444568559113a0f4c41a88a3114e04bc44081f3186a1b743bd877d0f0625544cb893b0fae32cc51681290ca2194c56d894b043200c4362879d082314cc2b5412f913a0c741e981110dee152409780db0caa2f5441587850ed21dbc4548cb30712077c08e816f02ca06b40d5803d01760ee42498098825f284c25e861d0a921bdc1d8869109221bb45f340d581a23044007881f025e036c32a83d301a904be3b1831d07a605044b2841103e630d436e8d210ef61df402987db12aa24ec659894b067a033407582330d06139c28f85690aba1564097890518b61bfa341c3af0cc6189425e84bf031229fc61086831c6506261ce81890745259618e83d317521054461877b0ab2263a3b1c663063a0f4c50986f70a920ec425e869109221d8c5d489648ec71bdc33183b10a921a442488a13097a1d8c2eb847c92cb1bb45c7481f801e2f223b1ca13103e2d5452a84bd087e177c2eb8012899f07cc29a896481a3034426788fb11ee37b447c44cf81a223dc47c84cf001e232c1ee88dd11421564331825d0e5e1eac3f78e8f1d5a147c44483b117ea1a42397c5eb15e9133e068800f099e22843b188ca899f156447c44a98952203a068c0d1099e1564456469f9b261162267c0d1001e2274455872f03d207ec1e988351146229c691869f0d3a17bc30784cf1a491cbe068800f113a0f4c65c41d5895e12cc097417b81ea2ed2068c0d102f60f4c1a98c3482f7034400788d50e5e155c2ae817a831307540c4417b8a5e233441e81f302062fdc6338a01083a0c84191823d0efa1b1c38d871702f60652397c00f0a5e2344466883d03e61cbc3ed856a81ab3484415869b0caa0f4c18e8ba918622e7438e85e70ef608dc11e89550ed610ec1a58a4507120e1c06a8b9281a334540684a558cc60ec40848335030232ec1d182af0552073c0d481ad012e150c00d49a5866a06046d0801a8ec71d8c59a48258cc60ec461085430a96024c1278a9b00251d8e2f58763104a1a7a068c00f11aa2214068800f0ab2235a239c6490a5a19dc40e878518be1d7436584731afd268e39f879d054e3182068c00f1346034446c852d0c920f541eb88d1119a20f433b89a5102e07ec3d78bdf0dd635fc11b823d1c06215c52a856389662c0a068c28b078a05041d8866311ae034428f8e1718421bb40c28e5d0736189419988cf056e02ac2b140d1895e0f5c46888cd107a159c3e787db0fa21edc4a28a4d099a03d40828d590dfe1b0411b80d09347268c46c852d161e208c4b0877293473a2c45983b90bb6317406d86630d2239d42bb82af1346170262ec6551d221a72623cca7069930ae71e84169323043c4c84c1189fa3044615888911f2156447b8455042130ae6088e971822003c6238c2b07a6235474088d6985731740f98c79124215646158c3498f330d43be893b18eb040c4a54c5d83e6235446b852f0ab234c42b44c47910a10462088894986707a4727496592ca1dca1a5c05100a60d2a608c4fd1c4a003c62388cb028223e447b884511e606346198c10988f34545e4441187a6156464f40d18f0a1d7420e833d068a07ec06841cf839e104261cc1851d6530ce1f183e50ab2115475087bd0f6e1c943e78e2703fa15b2608c455166a31e47504c079a4220ac7174bc99bae235a54bc5db1655263e4aa8997152d0a2e1e983cd1191003e0078ae90515239e08e8c4687ff367c375428b87fe22c414583ff11fa1fde44c890d10c224a422a81f3083a1dfc3c087830f261e543eb8e270c02180c6c0856d125e16b469c428b87fe003c145892912be1af40888375134e284c4738625023a0d8c1b287f7131e059a5bbce271a71239e22a8a130dee12b422187bb89f21eec22c46198552379a145c00f15d2239c1ff88fd124a24a45bb83ff11fa01742578375116224744868861068e050422a861908ba31d4559878f0f221114223855b0aaa1edc4ad894509f2133407a828a91cf0ffc49288fd001e239c5bbc89913ff14bc08181f3159e2682473c3751162) (ReplayFast.packedGroup 6 0xdcc6ee82b716a6283446942b385322f5c3be8749031a07e4488885504762f8c6868c61057e03ec2e186e111a602cc2a589cb0566201a05bc00f00c221e405b80db0de32f5c329c77b132e2f1c49040b7801e018405b88d510f22f5c3bd8955063a2efa05bc6630702003c0308879065a28fc05b88ab06e637744e580b317ae1dec4cb81f916ca194c5cf86111541194e5eb877d12761dec4cb81f91222240442a80ef0ca60ce4524855d1081194e4cb88c11222240442a833d04721b1436385eb1542296c30686530de2173c69740b791822f5c3be893b0e9224444808855047602dc2f385ef17523a2c19d83210aae268a259c23b17d1073e25884b302f10466412847880c301845ec86ff07a601840fc80ff001e24ec4a28b970b362f5c3bd877f0f061edc38887d7039e04624cdc5d9171d1d5633185df05b20cb45a28e5d030a291a37fc061001e06660fc80ff082e2e7c3bd877d0efe184430b831d06420c8c4cb893b128a1c44516869d155e2a1c2cd81cf0eaa157401a8c1882331d5437f8150812315746b94061801e06641e680db00c20ec44328b8705ed01861e9886b079a036c1968663078a0e7c0b7806116820464048473f8fa215ba08cc6630bbe061457c4061879a036c33183d310d60cb41e2839f02de0184048c865170e07cc29781950e362682030c869078a0f4c43583cd01b60cb43318a3f19760184433837302760d8a030c66307a621ac19683c5073e061465d8a3f031a05bc1ce8299105a21c443a873f0042041408c87d917c6005c15a82b103be018457c809101611cfe11d873f1ad61dec3be8c1d0e9224ec1608c61067a171c61d473f84760f541eb8bdf10ae25c43ac874d057e318437041998e7e003c0cc83b9075e219440f886c8333003c0cc8bb910d9207e5c38e76890b152c2a18af88333003c416887110ea207c4328b8703e614bc61a877b0efa265c38d893b128a06641a2833f005a184430b83210646292434d84d10d9e155c2f384850f45207e007881f0e7f003c4cd88650e7e0ec4549473f801e1cfc549c86d082a1dec4cb8bc710f51cfe007873f10ca266e5c3852f186a2b3c3be473f90d210543be893b105a21c443a873f159e0cfc1a2832106462a4c11f86cf1d251cfe434866f01d61cfc119823b10ce16a4117899b0a96150c4c78af8936b15dc2c6499b8cc61a4437685d915f206140c3883303621f64021808b001a163c3118a068e7f0414416887110ea1cfc0f481fb108310543be893b067a215c5c28a928e7f198c1c0882d10e2105c3bd877d0f06265c3a4893b0fae0cf4308832110ae1a6c39f8a0d0d22170c2f385ef054e0b022efc54b0bbe1a4240fc66305b23084412854b0a8626943ec47ff927638422b1c3230ac51fde42b833c8dff185c1908323155e00a436086ff08ae15b47508be08b3710e421a8901155e21c20e7c05110aa24d4416400f801e207c46d88fd0fee13f418e81cf103a1d74690894b10820f141e380eb118e23b42cd88990e4f07cc4da459b89fa218c3418b55075a13a4273890708a21e9a0e7c59b103e1fdc495800f11b623f439387ff0a6a073c44c47ff91fa236c33b867b0c96193452a88b10b96247448688610f3a266c3bd877d12aa24ec71087ff15b5266e48e890d10c2336a393c31d09fa2474486886110021c9c298852319b61df449d884192e21d8c458472790020c7448e890d10c219dc33d864d0ba22954458897112821dfc66d41cf903e231c2cd892b001e236c47e831d0fee13f448e890d031a0444420851f0a62148c4bc84e713361dec3be89550ed624ec56d8233039e23b41e3864f101e06f433a41cf90c62d541d686831bd61e9c0e78727012638324cdc11109fa139c4cd88ed161f0f1c20a499b90c62d54341899b1bd5210649586770cf61834325864d11b623f4495891d121a21842e58cdb0f461dec3c1895b0fae24cc619856e8fff0c7470180cd16d91fde007881f11b6166c49589250a5a1ffc3be87f68fff0c742b1891d121a218449d896116322b6c33b867b0886120c119864b0c9a170c3ce85931c0616a445847f7903e23f400788db0b3624ac49287f7063a14b42b1891d121a21843ff881d0eba2b6c42088b106fa3912420ccd31ad621023ffc92b118e0c74492852d10c62474486886113ee19dc33d88ed0c1e192c3268b0301d6040c44c82d919b611fc2418b190fa215bc0ef8deb082a15341e287fe9083210469047f7863a14b448e890d10c22c3c45885a9125212bc58187f70efa24ec4b08b1915b619ec221823316511fde2968b3f0cee19343fb4b3f99a6041440e881710361d743d787d715b6374c20a8239079e3a723fbc52d0cf620043fb4b0f863a14b44b889410efe205c33b867b100219343fbc5d119b5166e007881f161e13f43b1859a8def334c095855b1b3a1dea2cdc8b109fa23f42cd87f7118e04442a483b91456308a2cdc8b111b608ec2cd889903e610743bf87351b19166e27e81110dee29dc221854911b6327437683b111da0f1c2cd4b0f903e003c587459b882a1dec3bf878112aa1e4c3ca880d0b361162587c8fd167e0df446d831d124a24a46fa88990cfe19bc5c983c5078e23b41d8822f19761e9c1268b0e9727259420a89550efa1dfc406893b0f26094c56d82330b5236e41494b3f91b60c7449289291bea)) (q (ReplayFast.packedGroup 6 0x7ac07b8c2a95c72b8c2734b3f822a06ca08cc1f900da1d6c4a08a9f0efe343c0a78c5501de046259dc43b0ea50a8e3248c17105207e4151405580aa013c22e498585f22612597c5591a652ca60f580f717d12c562b68ce508b92b8e2728b3b021a10f2566c69509e622b444e85591b4526162ac8984896b140c25a84f48ed320ac3b4880c9537114408984ec9527247c2728ca109ca15fc3134a7f993a13924e7c9cf15b52536032894c94b7104c34a851b14930be40074a47821a04543ec44c1898229162a3854103e9146e6eb887a85e70be417940e781ce146a2f7c013003a30a212cc99712aa17bc12c8c46947f0ec41d78882809311bc0244a39849a2c52108c2f9042116e62e385b88093028c02446f78c661bda514c5231b05034631780d08dbb0be436e471d87c61c72397c6290e5d28161d68b2e934b18bc6f049a385b237aa2dcc6570b711d561d88754934300345f5499586e22812409c0731025240e17c890282730cc409c45df8772177a329c62f0ca5263e1968a3e83eb0eb40fa493d8cc639723cfc5790f3d203e17c880e901b0be440648e580ee0a3a469c0f511530c8c19f41ef83de1072420c4c71295209618e8b96903f0ee434947b59a2a235a30cc32d06c23afc1cd866b0c3232da38dc3750c811bc63368cba86330aa418c41f5934a19ac00d417d83ea01a45794139827205f407446e580ee05b2329c4af14a1149e29386768bcf02ac15b44c18302399c6e880e9012e187426089a485e7104c34a84c5007d0a8e3eb8c268233014470340618b52176c59c403f80c223dc01f8118852b03fc6028e19192d0466007886f01232a1447d403f807e02440078061023221bc47b88dd181e1d4c4cb85e6823321bc47b80ff023222240f68294830f14bc0f680ff00dd046633183c5076232ec08c818711410466423823b05e622dc32882d9023100fe04883c5001e018447b886f054614bc4448a870ea6265c01f88a1030e179e46e86550bd6322c47c403f801e018443788f7054614bc444851f012219bc2f3803f03be2fea2f3c3b10dda0f14007886f0cc6234c2ec8b75030a0e7c1968b6b11950a8e0308091001e23dc43780ff0ffe1f444118a870ea61d6c3b589690bce228437883c5031a0a8c0c388dc8547386426984cd108a23bc4798c1307c2111c2b781f70dd6321438986c105462d5a0c3c3b1030d179e007886f01fe1ffc3998596830f16a43378663197608bc3e18a7f049a19440c3459780fa21ba048c00f00c2024443788f701fe165c28f852f0a56148444482f30bce237460787530eb6265c54f86e48bcf22842cb852f1112147c119866f0cc60ec41178187830e1a42179c23b1b9a0bca2cbc0ff159e1f4441185e70f6a1d745cb86110b2d0bce119866f04e608ec45b8c210bb61bb470d866316ea00fc5618aa505e6031418c41878cc616a42e98c210bb22dd40c281870f86194c3118acd0b1d194e2e985d916ea06143318c210746194c17e8e5c8dff16a44c746f192922222328c54b0a862dd2048c061012223da1fdc6631451024604888a1001e21bc07f8a870eb61f5c3a9899712d2179c29788890a56147c6028a9f0dca23741d888d30ca21bc446583fb11f11bc6337822f07620dcc1968ddd0ca51946007886f01fe2a1c3ad87d70ea6265c4b485e70a5e22241dc851f0cc63082048c00f10de03fc543875b0fae1d4c4cb89690bce14bc444852b0a3e30143ac874d153e211447788f30102024430786550ca223745d583b111a61b9c2e18bf10bb60b1445b46e5908a23bc32a869d0122159462445e7908a23cc266860f0d3a1a6c2ae85ef0bce15bc0fb8c848ca7198c37685d9127a2dd22cbca2d11f1024634d80910d3911ce399807c833319240fc833b068a1b945ef80fb18aa019c3be878112c21dcc37785311002022405c4061833201840078879124611cc1e988d50c92244448088550d7a165c329820d847a2f5c544877d0b8a24ec4b086ef041a380a2cbc6491222240442a85968ca7338c455459797ae2a243be85c51276258419d86ee88e725b43bd89970c922a82159ce210e110666030819907a60f5c1ea82b301fe1af4542890910ba246446c847319c622ba239c1f917ae28045b2877d0efe08dc49d871101020a6a159c6bd001e21d4438882d10fa21ac2968773103a1e1467188671ad635fc11e847283330184007819910fa02de6f6887a80c301840078879016e0acc06d83cd0de221e2159c1f9075e0ec415988c111260f141e98bd71c5a03dc46a877f04760cb438888ab06e60d8c08e814a816f018400780b71126165c40f80da8b2f224c43c81f90cc60acc1e283d311aa0cb41cf816f0b2e0af407b89950efa1c6c0ca851f11c9165e331832d073e05bc1ce80f703f223045eb8be30efa22ac38d8373032a3774554851f0dda0ada159c89301ee224c61a877d12762b8c19f40b780c202dc15983c507a60f3446a875501b50ace030800f10f207e415980db0ca622a2159c2b3148a02da159c00f00c221e44b6877f0e6a02dc33185df1156165c1968a39147e272c04782b300f912a609384a88b2f235418e887903f233b445542b38cc60af41198a9b0b2e239205bc061001e21e40fc866f11822f5c3c187d7016e0f141e983cd07ae0f5446a80db065a198c51f839f073a061415988ab045e) (ReplayFast.packedGroup 6 0x3ec07782190d7d04f61a588af027a08be0fc8927024e02f209ec00b124605041e283c701b626fc2d48db5045e007c25f810d066a06044e384f3074a179c09e434b8ad207e420b877b12aa0d2c4178915120a14da2b4c569024e18cc1e380db0cd20f145eb877b0efa1e042e687b712c21e5433a860f09ee154c3054569922a241442c853685a72f5c169877c8a6f07e45eb877d1276258456d894b100208e411f80ef0d8a1b3c377864d0b92250c2988c988967154c2f18d3c87d714dc4a540bd882e255c407409d956a1642039c1b1017a06b202fc4571271009e03982490095002e02f803f001607e420b877d004e22c407f8a8509660fac567892b118e198c1d7851f1841009e01f805f03f2002c20b87830fae25443bf87110efa251449d877b12b6243448e886105f203fc5cb8a8711a6209449a8151180a0c6c30a86170642009c46d811d155e250c1b9836504a6179422b85a680bf017c04e42ed8c9e331204ec09d0d6a00fc04e867f00160bb40fc896d07d61e0c20187d716f9130e1d88403065a292a176c09d00160bb45d1888485db130c28f80ff05d9130e00583fb1742103e18e831f11910fae0058cbf01b503e62ff85e3179502760058a8503f22b3446c8417197e1dfc06d8711126a047439b8373171622ba037c40306c1017e29780f903d601ba005c03f150a0274005892b01fe017c342867f078a2f6449d8acf181e2e5c476831b16a6103c7058e230119017e005803f01fe2a14495867f00be1a4428f82ec80bf00fc54281f9001624ac07f805f113214bc176cacf17b10276005803f150a24ac33f80ff17b224ec5678c0f0a3e14bc476868f0762226202fc3b117da23b2005c3c5007e13140a082f901fe002c33f86b50d5e154c02f84af03f20bb404e83ea85db017c01f83c5001619fc35a86af0aa60be407f81f9095e0fac02f803f078a002c33f86b50d5e154c17c80ff179e049c2578afb0ad216ec26182ec8ad300fc33f86af0aa60be407f8bcf024e12bc34683b105db0bb444244c39cea0fea04ec6b50d5e2bec196809d14960c4c0ed83af114a04ec00c8b1687d7036c607831f0ea61d6c57787b712d213d422b89d4813b1ad4196873706e6130a02fc1f907d6036c607875b0fae25a454f83c9013a0d1c26281410b3603fc5f98c2700bd0fae01f83c501fe002c33f809d03f21ad41968a4b0d5e154c1f58a3f0a5e2b3c3e8856887d7002c1e2803f0cfe1ad404e832d14960ec40fc86af0aa603fc5f18aff0c2e0bb46718880813b07e446b89fd1049017e07f81510faa2fb401f8a7b07d635ac02f8771013a1df204dc56d00d227e2005c1f900162a1456688d9065a2bc4475400b83f203fc04d8a8505f212bc2e88acd1212246442e8af116520bbc1738a0116ca10743be8785127625144698b97180a120430886150642250c00586f50e5a171c5c5824096532a14484891910ba00fc53d83eb1ad61dc43be8b65013b215c67e409b950a07e45668af111d6026c542890910ba03fc04e8b65083a1df43bf893b0e22234c5cb814b06423062578c0ff17d9026e0fc838115e22a1446c803f1232217407f83c50faa052c53d811d013637dc1b14acd97b6209254ec6010ada29fe2f18b5893f327e42af4a6186e613fc67344c38d5e130c1b44a4b8d5a1a3c2898e290d1a16ec11a45178b7e0bfc2fb423588fa08d2261ccbd04da08b600c822d0c4e145c26149eb845a38e22f7c4b1099908d600d85ee844708d412b8222937f197433488ea8ba3071c2e847d5837639022e8c1bb03862f32078c91501e114de09389808587127c6958914826314644df40f1920a21644dc40878a6e03c2016c2c3058200b404340f18ba219ea04dc03f01361f5403383eb01e204c457947d5986e2a7462a46cd8a6e1f52098c1310d9a1dd2293c64d0a4d0996132823093c3374404b81f48dd31ba42c649cf92b22616082823f06892566362885704720cf249ec015001a1f62413c34d069e098c1308ad88eab0c84360403f807e256236ec4dd14c11a5e30e865f0cc229fa335c6951c49186611d89ea87a7174c40343cd912a2cc4442411981ee27aa01fc11914b60f141e683d301b618645e4841305f200fc331814106e60cb43358aa91bba0d8c0fc87551d82047418982bd01ee052c1d28709056e24ec41386fe807f1a5401f461994b604641e680db07a61b741e282f90c32050433586951c4a3b0407b86968f6b03dc5f147558cc60dcc196836306260e7c1d78df28dbb2cbc46b466b8eaa0cb43318549076224f4348839d06262d4c65b83688c331a54209803e8be3148c2e4c5d10b921e8a279c66b11750f5e05d81aa87ab0cb430c836282330464151cdd7124d046652d811907aa1a5427982a307ae07e434a84f30c9226144b688d7120a21643bd877d063a273c6a386dd132e25845cf803104321a6c07786c50b5a1bba1ebc3d317910f5634a8413176d06660f580f71652105c1198a4a8233296c08c8acd165e1ed208cc11903322614456419985f20a8c324898512da241442c877b0efa265c49d89610d362d5c2f886ee82331a5471282f913c20a8c59783d507ae0d1c324890510b20464106819896bb15cc2cf49e1831a2d7453988ad13c22072525c77f052e1c445254b5786762d5670180ef16bd18661898618939f0f4c4e7896c9683))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c04d80270cba1ad404488ab1d5622040f58139075e036c07b831f033104e635a865d1c561a3434785d70a7e2f9a044c0270d6a338c04440b984961bfa044c0270136022434a86b51d5602e40fc840f01b6197409c813d01ee066619f875b12821f5c3bf896d078a2df209ec1f90ebe221209cc8d70272225205cc6b50cba0ebc5958e2b0d1e175c0fc853f1c3e22442b48dd881130504530800b0cba1ad404480b901b6224c46a8139878e2d0205cc00b0cba1ad40448893075e2cac715868f0bae201c28983c508062d0446a40898772177c34c868c804f02e401380db01122ffc4404089817222bc01380db106a228c453809b057a06340fc8bed011204f2013c0b9004e22bc04d81410272169c440417d8f821f9c68f4139880619a41d6898f0c1204ec24e40bd865a0b641d68b4515c6151c59940278172009c04d8413028222740fc88ad024e142407580f711020b6426087a5012607e412784510096017457940b9804e026c0a080b906e602f406d831f136e05f40fc8139112e03dc3f5811d06e6217c12585a9136216fc620820f06c60f1458e830f0331083e311833114d611da09cc85f028216a409c810d03c905f61b9814101b60be404d800b0c9e07e45ee80eb01f603bc0be80f7111620c4447889508aa28a44d6824b0b52365c4fb8dbd1366147c29884eb15c2114416785a282fb026c06d8373028226dc1b9824b0b5236d467a805b049204e61b9824b0b5226c46da8d9703ca16fc67a89b3066204e400d83bd154609a43138541016213ac187808f0b020b7a05ec0b906e6026c2098141070219a419684031bba1cdc3428313041e07e4452839f055e0b2416a85f714ea154c0ed835f0ac211bc25280c919222b9a05cc09b057a05f406d80bd119a20f446888d903f22f7409e80f7011303ec1e483cb135a27dc6bb85310a461e8c4dc86e7083a02243c08069017102f61e3822f03f20f1c05e8051024e241409e417d8dea05f444280f7081105f62cd80f701f603bc4458831111e225422a81270dee32b40be8a56881307e42cd888511b214d420446f5804e026c209814105b21bd426083ad05b2092c2d489b10b7e079405080a708fa084c2a08185035913061d6833509811dc62a08df88deb045437a476d89d22d8c27346f583f203ac08687bf07d61f2a2dfc5d51369092632785a901d604344b381e5128225fc4cc41e5849636d42208d4e8297187c35940f98a6a15ba013c027001622ac1b9814109fe365a013c14b01d6002c49188ab1202215404d82bd028223544908e35024e2e1c07d80ef063a224c01380db0c9e0f1c41787610ece24ec3b687a115b60e1c1c4821b0492079407c86c284930f1c09e402783f20eb416c86690016248409380bd078a32ec3f482490126133c01389cb02fe06c4159c51f1235009e049824900160eb4491830f1412009c2e181850362147c64c4027812609241878a09004e290424888088297002c49188ab013605042df837303f22fb406d87370d0a0474449814b0a6a0aca342c669065a100c39b83ad135516fe00588d50b372f6c4a5450b85b2061441d84768a1326044a5413d863e193c20b877b0efa1dac49d83870712259c52c821b019e03ec35f40f98a16142427b409b827a026c0fc86b50b3603e4462853501ee10262b782d39c421f4207cc00b083a1dfc3c187110f261f5c1698a35086e309c49789270b8e24b422a8cd50f3a11643c584488137102404d813d0d0a1bd4457865d082603e4582853f17ce174c346894707762bec35785bf0ac2075c45246f58d0a226c09e82d311011a16671809a8813002c04d88ab081204f400588931182248c169c53505a517a64fb896b12cd026e09e809b113a22040f585691159179e59b8bca8137179c2f48685013638b411986ff1c3e03e204dc1eb013615a4461409b8d2a026c0f585688137216448a890501351a160f5800b11aa15a4490409b81ee026a2f4c5e70d6a04f444281f9112a049c5eb80bd0f060bc66fe87d71805097e07b831d15da345a04dcbd70efe1c4468b87830fae1e040f5856f125e14942b681510296307c04d8063023e157c1e787c90f8e1b143c3825f053e17a4178460b848a0a422f3c13d0b36169c46c8bd70efe1c4407b8d17124d174624a85e08b4f14d407b8e2117b1166e44b888b1062223c1a888828ad3049c18e8d0489671ab425986ae877b186c734413d801604f41de84091156152407c44098d6a338a1dec13d0016104c0a0856911360dcc46085a91b6a26dc3cd84bf0662102473884bf021a04e400a80b1056e0ef42a38541171d15a651a818d0b9a2f5c2e385cf123224243c187d70ad110de21b843508b10ef625f84eb193a060c45283bd00e515a60fc800b0ada15bc28186c90f8a14f229bc79d0c9a1bba1a5c857069504f6005813d0cde063429b891701f3197435a868b0b862f5c0fc87810f2a03e229bc13d0d6a14dc2a48b4f01b607e435a865d0d160f1c2e18d6f179514de005813d0d6a14dc0fc86b50cba30545e5851f0bc61a2c2e18d2e8a6f19741e283c701b60ec41fd8e290d1a150c59e8806827b04f446c88b311a220f4466835183f22f5c2e6877d19322a245b2893b0a62148c308864b0f3a0d2e19f80ef12b104f609e831d05f222e441c88c3024e2f5c3bd877d12aa24ec1a8894b15b6) (ReplayFast.packedGroup 6 0xfb401f87c2926b14a46bb853b127624d24bac1131a69255e327896292a314e456749358cb21e72496c65d07f21adc35745998c46223402385989217193c49d89610d0e333452c48eb86f22eea472c6b51b85234618f8df491930dec71d8a1507da0cb44f283a705f604d41038a8e87c71dfc40b83e2915331444a542d385a603e2426c52d13ed20ee18f87850eba1054469833d07961c8a410c3b91325207e2248033006a0d0a07cc1f301f10ffe1e583c907fe27da404c31502ae27a20cdc19b06750c46218842b06220fc2402c5cd1af91fd635d86b5001d1fae35b89ec8fab198c1d586bb0d1d1f261d483ed10ed1f1e03a8db28c17099c30542e189560cec154819d05c1092618f838c8137026c12447239ad62eb21f1cd770d9a149c66d425987c6096204ec4bd09b60272286c1750a191bfe1b8832f04ce23944ca46f586e204d41988b0d13291bb61c4897d0ce91b9e0498b3e8d3b1ae4357469b875a0cec0d746998d76160c007469780ba117a285c541030a0eb4733850a8d232ad4622409d8c4212fc04e843e8be319dc2f886748d1308cc02e8292823307b408c468781de22a2043c801010e149c3ce4685824e0be43d587b708aa24e2322c5351af5179e71386eb0d82019422e45a7886210a410583f08b372cd453189f68b2f318c64a45899c5e208c4b08a728b07197451b45819aee14a429d81ef137115fe23e801d0026006c21e843f09c9135e0448928856f17b412d85a48333097417c8455025604a42d28e030fce1b2c39d88e081c315fc2d488a11c621a5426b86b5160a0adc0cc88cb1b7609742c080e11be22dd457a844311f211546e185e30b4a349c22c45818ba616143448a6516e915fe5088e308ad3195462c44e18bba17545ba44df916e137611d827889b3115463444d78c3a186c3328667193a2dd441084e5005612542c844d584ba16943f3873b04f1130628f87230d550ba654b88b6859303dc68b41998d6a257c437865d108e338c45082e9059211446508199142215fc2c2862709ae27ea0ccc6b509c2137426a81990b0227ea07ec0fd16f1129658c8e7e88df25144b08b66881307e42f343ef85b221a21f0c23b1b1d0f7e16c8097011e024c1f88803100a382c48541c187c20e240e0869c877b0eac74c43af8a7e31da1afc5e516b90d2e157884905c10cee1d684ab05520fba189c5a916710b2615b82c90d1608a4501854915ea22241dd8233049607b455688a08593174c2ec85db16ea0eec537802b021a04543e185790b1e16a447c88a100da0b243cc8d5285fb186c30e865f187e280c2ec84eb00561642174cb4f152e222445b80f704760d143ac86d705710b2639d86db0eba0ae42ed82c911ee0ba45de888885d3152440f42c9981e237215ccbef116d0ad601f8925001621fa114c0ff01ee23dc2a4888881c323f432e82330d1a37c44fd85490a8a22245ba80e1116e08a413c873312760d1407b886f12be2c7c46542298aee1974129825d119608a431284bf0776251c16486ad056a2c5a114c4ef077503866f888fd13f615145ba884719be12fc6f888fd13f615145ba8577005633cc19888cb01ba162431e40dd89fa21bc59888f88057038445080eb04660ae401588fd05fa0374022810b022213f43e1863d0af2091c114858705d20f0a015c0e1114203ac11982b90d2a038417c802a85fb038406e82f9008a0bf408581110f86091c1e186b500562e9217ec0e1114203ac11982b990de0d143ad8759153e1b5c15c8ab911110ba638786b519e6136434542d589fa339a164ce6f08062a32070c245008a1f0c08680dd01c2092c1e140e18496037402287c3021a0eec2d482c90cc6037c07082d50d160b7e3158ba485ab160c31342c989be1a1c31e428b87be0e1c174869a844f17742ea801a81bb03ac11980dd11f60d143ac86d7044e228415c828b11110ae611981110b2d0a2e0758233068a250440b875b153e011429a8ab90cf621bc2e6810b05be22da113c0eb04660d144a08817008a092c12288b70f861734086828b0cf5037606e804501d608cc15c837d06e6091443788cb0f86043444483450eb62a7c11342b985aa0b2415bc68f0d1a38a429f85d316e9089e68b88f881bb089c1258227008a0c4c44482450f86038406e810b01be21bc5dd834b056e16a46cb84e106750ade30d857705720adc17e839e869708cc0758045044e09143e180e1021621bc2d48bbb01be037445b83131112365c27084df0676186c2c183a30d2223743fa88fa8677189c2c585c30cfa36fc47d4313844e011408682450f85089e113831306760b265d2823301d601141a2875d05921bb4610869104a217642c1822913122dd2164c5490592222219dc68f0d1a137c2c38644844f0c4c022823311f60cec3e18247044e08a445b85cd069603ac5a686748697228407586110c92193c1a188fd11ba1d4c426839d12aa2c84465433b914203ac119810b021a21bc684888886270b5447d864701d608cc5a680450cee19d429a85cd111222dc08682df848e1f0a16ac61b0cbe198464e8b750a8a176434b858b0c6a1a4a167c95b12aa17ac12e897485931a54524886f0a3e1f6c4a4424990021bba117c03f0d7622da107cde302d107ae02c8a24833313ac7388aa70c4d04f60e2880e82731584359409b869608fc19d40898d2a)) (q (ReplayFast.packedGroup 6 0x16f613980888137044c04d441781d629ba0f0c3cb03c2105a2d3c0a1073d16662e989fa8513094c1448c0b0699142e4d0813700b1141611d8bfd1ca113be5ad8732817b113405e447980d21172188c7b712b63382062c42b05ea0734062805885630c4423c82030731099619982b104c9062600c82ab05b2062226ac49512e9003600685988993003446444ab801a20220cdc00d03350c46006831085c30034170409d801a0272254c00d0d35122e006850a869700341a5433b801a0cea1efc00d07bd11f60068b0688f300342d341e5801a079205ec00d017911de0068ae288db0034549444d801a1a0a220c00d19950c560068314887f00344ec41cb801a072a21ec00d11d1106e00684aa87eb003465043f1801a337a1f1c00d18510ef6006888c873300344c54383801a10f219bc00d08810bc600684768527003423c41bd801a10fa0cfc00d1091056e006846c829f00341fa4117801a2c72058c00d146502a60068a5c814f003450340a1801a0fc204dc00d1391016600680b0809300341d6848b092a024c0bf819f1316125c172839505520e641cb80490161015e2268e36809b014460c402781ee33c200bc00d00161fa4013801f087e110423b8479007e1e9c32e80890d6a005c3e584ef009a22446e18bbd0bc630243864017804e002c3f480170f7e07e41f54027801a19bc00587e9087e1104236847708f200fc3d380270f7e07e403680590a3e200c07583eb15de1f2c18f805680b30034220843d00b224ec4b08a430cf6016e264833c80b307e439f405789de0e0a026c00d028219bc21f844119e61ad419b804d0f86002c04487e9002e200c08b8d2d00da07e430c879a809b003435a858302820edc65a8117100613fa00bc00d08f203ac07b88bf10050056324809a801b01342d48017002a003402b804d10b607aa02bc04d04e6005c00680150f86016c43187d8809b02840068017002a1efc02b801f009a1f0c28280a880af01640de8017002a003405087bf0c66029c02b87c3029e29c43ec84a918e20f1406d83bd07561f545a7847d14fa16f41cd414f802e005400680570f8602843df80a98f4e362441b87d880af005c006801500b202840de803f00ae1e9c3698bcb0bc6180420d82f10ff101660de8017002a00343df863300b2007c35d87f5029e1f6202cc00d002e00543df804d0f861ae46eb87a6809b005c00680150f4a02840de8057083a1dfc3c087350f2a180430185ad04ba36044708057083a1e0c3eb8017001a0054425804d123614c42b68d390f7d015e00b800d002a015c02c81df03e607e43d487d909fa288a050c00d002e005405480a70142015c02c89cb02b60a4c3e1803f00161e9c3ec86b5003e14b43df84af07c6179c31c84d502c50f8e00b8015001a007c29687c3037a212c428804d01d613343d783e28bcf005c00a800d0f86015c02c816509ab077c48d4293802e003400a86b903d71e9c0cccdd70f7d056e00a800d002e0a4c3ec815b06f606620adc017002a00340ad81998f7e005c00a800d0f86005c00680150f4a06f418e825d033213620adc017001a005405080a9014e272c14987d90f4a06f402b805909aa1efc18e81eb02b6058c1038df50f51056e0de831d04ba1364094812b08aa212c428804d01d6056c21583c5165a203465782370eca17b439285e689ab20fc00b8015001a0a4c26a87d8907f0c740de44d5814202a405389cb002e003400a84d5040e1ea46fa87be89ab028405480a71396005c00a800d00ae01643df84af02c603ac5818b490a5a0edc00f4293802a003400b87bf002e005400682930f490666568883f037a1154319803f002e003400a87a71096214402683c5079e1ab42f1819909a9053e00b800d002a1f0c431806d029d20de0de8017001a00545988dd7106e216c3d34293966206f202dc37d002e005400687c3007e1e9c0de805b00ae212c428804d134e0a4c6cd87e90466217c50983e290c7005c0068015007e02243d3485b86f2369a0a7c1bd024e00fc00b800d002a1e9c05480a7014207e40a78d6d0e1a1c441e283c70f2a1f4c49b8669153920fe00b800d002a00fc3d381bd0cd227141a9c3c706a62c3a0f5c057001a016400a816b03d6081c08d4545863a040c581447d8a7e11f21b4c19f073506f641f8017001a00540de83690a0b375c42d41bd802e003400a87c3007e06f400b800d002a1e9c3e1883f0a0a0dd4431447d8a8a11f2431c017127a1ad432e8847881216266638bd68a0b003400b80150f8620fc02c805b06ce0f140de865d0d6a10543c087950c02180c2f185c30d5627d447243698f4e0fe41b78dc8837b217c485884710b620fc02d8017001a016400a897f06ce0fe443181bd1bda1fa20dec847107e016402d836707f2218c1e28369063e0be432780571096214400b800d002a162451685590f5220ac4118829141e1dbc4b087a10fae24f41c486750cee141424381bd09ee12dc5348c7c92ff0dbc41f490b802e003400a803f0f4e25fc49e885f1216009a4c0c3c50711242e1b48bd910962144026890a92ff217c1b4883f00b601641ba8367078a26044bf881c930302a405380a100ae005c0068059002a2bf442687a9141e272a4bfc05700b21e143ae841715be259a1b4c83f0152029c050805b002e003402c8015126e0cb4737886306d2) (ReplayFast.packedGroup 6 0x1a2c28f88250eb625a426985630bde110c2c585930aee08cc401865108ae046444440fd8c36191c331865f0cc21c3c17e84010466094401f80db01fa092c2fc85a90ad223dc47788b70b16003c18f82df0886123c1b9837d0d260cf4465886f07761d4c3ad83dd120603fc0c6876b12d2048c1c38389155e134c15081cf0e321fda0dcc4550c3e256c4d28ad50b4903f6387803f05fa18b433180db0e1e00fc20082330cba03f4450831f0a6d03f6387866b0cc6036c29e8251156e1004119870f0cc2197c323861f01fa147c0a68ec10a9611ca0a6c31f05f2040c1a187530eb6256c4cb89691d5a133443d861306f617ac2d082751542094c5628bc881fb198c06d831f0a3e03fc1a087530eb61d644aa8a9f12d21b5c1a4806d157a053413d84cd01fa06e412b8c1a8a7b197c33084010a7a1c3c01f884b10922282425c70f007e0b7c33180db04a210041198ddb063e17ac30087fb0eba0d0c0818ec090931c3c01f866301b60c7c20082330cba14de6008a4910dd064e0c9853683c3064c0f0479b83261e6a2f8c1930be120ee0c9883a802b064c00a43ff83260ffa391c1930e45021e0c980868b93064c2e4483f8326250a24fc193093d20de0c9894c852b064c14a4827832630ca0fec19303f920260c98ea4900f064c6f448038326323a3fbc19317551fd60c98d948ddf064c377429b83260a6a370c1930dc11f560c98cda8f47064c652479d832631f21f3c19307cd0f6e0c983da8393064c0e44787832630f23afc193137111a60c984688d93064c364474183261e1a376c1930f451b460c986d08743064c1d046eb83261baa04fc193013d1b2e0c98b7a8d43064c3ce468183261b2a33ec19315c1190e0c98ad885e7064c53d42518802198432f85d90036004c00e870f05fa201c17987c30bb619f4475825088031c3c330865f08021764239cdd71bb1100617e870f007e0b7c23986610cbe186c2c88693091e100216fc6bb05bd11ce321870f007e0bf4239862d8c5a23da239c6430e1e19ac30d86810b22110c33180db0e1e00fc37684730d420edc76046a18cba2922239c47310de222435083b90e660ae2239c3b7076a219444186a1047611ca376c443063e040c4bd81031781190e2fc870f007e198432f861b16ea16a4555451b81562d8217ec70f007e146c17e4569807e2dd228dc65f0cc23274321851b0ad1190e32f8661193a186c28d858b0cfa23aa28dc70f0b52146c33586bb0cbe198464e870f0c36190c4488ec1076e375c73686928c8701b45de81190e1a08cc3ca85910b8628ea316c62d0282198432f861b100e22ac2ec86bb1bb6224c0368b870a0a230455b848f0b2208cc08c462d8a363aec387451b8e1e1aec538851a8ad3198432f861b0b16163c2ec85db0a7b007469d44a3811e0282250c42b08620fdc1cc449f8c62209a1bbc64f0dd90a2e32a828a838319540e042598c5a09620bec62f02f9029e1bb80a6858718bc528426986de09a2105c377041509d63168568801f366c4de800e83270be40c982c304ea229c1be85a90942190a13ac2f90946127c6168b250fde1fec3f9861512b61d743c985a5067a09d422e44a18942127c27e8911122a14b42578ab2858721d416188f317ae331c61642c390ea127c17c82c3114e01b422e878f0f6e256c29e86130ebd0b0e2d4837918de24546eb891c8327064c16189108bf716a46cd87f711d6003a161c4a109460be41618c090f79064e0c987cf0f6e256c250849f05f214f43098740832724643fb84a10ace309c28f85fb03260c7c06d83fb0faa223c0f988f28bf71284251849f05f21d740be8914832712842b38c270fee147c25084a305f2064c44787f5076e286c48986930c8e170c2fd419383260cfa3fac7f711e6003c0fc8d2d10ea33e43fa88bc8fef1aec35a800e8feb25c445347c592960cf401882408ebf128424f874189ea245229ec49f0946167a26bc31b063e189c33680da890f06146fd444d9042177c6d6420d85b2113423b400f841a38c417c800f007e21fc0fc82b5098a243448e84d7090e2f5c48d8b650efe1e043c187930f2a1f5c301856d0b9e171c281879d0f1624a42248c92890f00fc495887f056a07e4262890d123a36bc48d841d0a3e1e043c187950fae180c300856d0b86121c2f2850315961b2406d87c517da03dc29e44d78e820832245c5310add0d4611d8952841b38c401f82f9001e0ad443f82b3125607e44868861123a0d4446382c90a6a2264245806d12a62f5c10687810ce22e52245ce31007e0be400782b510fe07e445884d719c616a41258db511b616fc4d883eb0ebe0234075848b01b50b260fc891a856700fc0fc86d30fea226416488c70bb60acc34542c981ee07e401f8bd717c61dfc45884d70e22338c16488da8feb1b4c2a4868b0b8628d217ec6610cbe327417e47a99ca22282158c3a70561160627e837502d907863d4877d184a0784393881d0b011ea64b089348f3724ec4b088d315b6149c3668d77192d106e5af8e03020a1fda0cfc3a7033e0b6a187c3a70402106c1cc8e0c858f0b1c0cf42698d720fe42174155861e0c1c02c40a7862a09a40aa89e880e701cc05381ac8dcb04d439b469b855e1754171420b84161b92341c32d00dd18660cf8399059605fc2544597826e165a2f3cd4302c505a60b38dd502d1))) (q (q (ReplayFast.packedGroup 6 0xb4c33b851f1536139c27688c302d212b42218455023a1eea169cac90b8a172c17c881d102e20643c2875d0e761e5420a8abb1ad610743008d8103be06ec0b6875f0d0201745af827d04fe310c01886fb0672165425c86f8859b0b1c4638d89116e0a1c1178637051a22e441c860d0c9a192c1668d7d0b961bb446182d19aba209c48d42cd8c1e0be427e851f0ce22a6c30188c302d21fbc22a88e6858f00fc149c289116d08be462822f1b5d0a36088888301d60a3445b86b9118e19245398811132e231c2f58c8b11850a3629a82d2850f16a41be828d1b360a1a147c5c31af90a364628e4911860df445c8839134e2eec460852d095e11541448a4914522acc2a984a50886111c2228d7d0b8617142c586a10ae2186c42b8d5d164a1ff469c85e30c9e02cc35980b101b50a2635c82879be6231a142c52d190e19ea141c03f0b7a231a0eec6ab03ba0662140c3f9083d09a67568103141507d62e3875e8297045c0a5899483d70e14308838a82d70dc428540df860e2e0a023c3f711c501160228ae9095604dc21f8135008e09a4126824503d501de14982f102b615442bf404586e227a418a807702d601dc27e804480ef011c1b8828100ee053c1b3404593d20c541b88163008e27a418a80df008a06f64908dd71249037e35c8269051a2e32022c047008a0dc450a80db13e6037c20b83650506003c269892a81bf06f40a6852f1c3a03ac32a80df08aa156467f41bd88e6375c744414d9d82226206fc52f008e011411981410f7e24a406f814c808f338c5748371008e053c21080770379011e1b88047026e056421f81bd8c6a0a5a023c047156106662878560814f189c35984bd0ac1011e1b88199008e0a3c14b80a706b60d64217863502d5011e21f820303320dc409b8163087a0a1c31181bd008e163a0dec43d050e188c1fa858e83330664142843c8333029c198832f00ea066413487a683330cc419780750331068e2418458818712fc0de408792c212cc0434057875a1144049804b0ee21a6c00985dd00ae2b0c55280c30631067e33483ad021232ec0588405080e0814502419b9c061a02064c86d10ca0fbc52340978c6a18e40074049847a03ec56b4039861a16a41bc824b05ba1f8c148400d85b20034238847b03ea1e9c04983a70baa0d2a006c3a7001a1864024819b0072023433681850952023c04983bd0b4d00e616c8097035e06040bf87a7008a125c01c82e50552123406480588093003416c89a3067606740c0830f049e1e9a006c3a700920cec0068495011a1444287819f0882128c0d4419f801a1254046887311b6170c024833b0a96249426f892b0a3e0b641d380eb034611cc43f82f9063a286429b87610e121ccc3e8823318e6067c16682c711620de46b485a905120a5a163c53711b60c7417c890d047a299c3658e64801b012419d854b124a137c49582d9074e003437980a10a7a0e6c16581a908e62a1443f400d80920cec16c83a7046600341e280a107da023c46d81a901d601143d3810910fe2b5c3a98955105e24a2006c049074e0e6c168800c80930614024808c801b0e9c16382e1084e10b40d48487091e0034046404985b2060402487a6890f0b640d480450f4e18dc6778cba801b19b400684868a97151c2a0808c8a7b0b6455282e505ba024c15787a70de2023229bc52d01fe28c43088a0b15b9141617c8aea80cf019c13e44df8a863ad2269c52d06fa24a42d482f908aa00d444c8ead02061eac3d88c511ae2256c39286110c1a168c6a9834304a61a2201ac37d14920be449484c5040e00d433d835588aa204440b87b70f261ebc49c8d53164e04741aa403586fa16a42e185cd118e092c1d9830d06261f1c6294033806a00cc1a244b391a6273a239c10f02121e9a22bccd31ad639543404417865e0cc43d344018b9238121e5ca3b133a2f120bac17302ea20fa1bfc47b0a9d0d261e58cd085fb0d9c197826c80e719b40c2807285d3028c2cb407d847601f2162c0f70a0901f603e8b8917010a763c586a08233017c08c85c3028203f414e86b50b7a27ec346837f0a3e15244a381f917ae1abc3c185530fae15aa14ec03f10c2243446385cf0b8e07e45eb877f0f021e0c3c987950fae36042b689291aa601a469c422984b634e208cca3500bf03f442288ef05f204642ec85d30bb62dd402f88f701c213f431c886f11f208a4450837311960c740938cad1bae1154130826311fa340c12887670eb628741e286af0966154c3098b091296110c20b425188aa1e5c3d08d5309f213ec03184b70ab61b143404229857201b439c405f8232176c45b822900be21bc1be83751142232c12e823b1961017e47c81190bb622dc11482f90a0a22841b988cb104a1a144c181270ea627543db805e84530b7c08c85d90ba62dd428085db116e170c477884501ea040c08280ff111221bc32883fb06fa0dd406d88a111962a6411d87530eb225543a682c1058a0a7415086c5107e01fc1ed8b34823303f408c88a104a223dc16f868b0d1a0ba4114810310de22241ba83b9119622dc58f825d0eb21b5c26f42e984a20b7c07e868b0a3e23dc08c88a105d21d6c4b48b1b09990ba672882e9109d094607e80e10c7218ec128411981fa16a41b9837d119621bc08c80e10c72094634586dd140504662d488ef108a03f447b82df01fe) (ReplayFast.packedGroup 6 0xfc2fc886e89670d2440344ab829e10a2254cc210335121601f887e84531694114859e86b307cc1ac841c877714d443783af83e6246a1acc7830fae03e205cc48507f501862d4838106b200fc1e3800f06fa21e443f86b5075e176c03080b91be232721d7c03f10fe1ad41fb8549075e0eec185435990de0d6447b44a38b5222ba24bcbd715762192247c45d1af21162123c247033510062e6880b15b509de6408a58804b200420040238f0a10740f48d6b082a1cec3ae8a990476000c58f827700a60bca001cd6b0476009424b80030e9a2964725896b0045009602e804f083a077c5eb8415047639541778c0910321d644008e51067a03ac01283230642290c29185310a5a20fc48088cd0b0221c2001c04f083a07a46b58415157608ec24b86eb0d021d3439e8003091e215c19e8941102e00fc01144979ad610740f4804f047610543ac8adb14b200fc1794023882a10740f4804f0dd61cf400188271576200401182f3091e10062f8864d08021f52247c6eb0e7a002423086e11441008e17c8a590c9e0c7c59d83fe8007013c0018001004a008c1a2875912821d3440b8a2110020ffa246c6b91bae24aa243c0fd13a1092e125819a88e702244334467897a1384719444b82b60bc42a644498ae616e2223c55b037615b2220c531189910fe33480b10d6510f62ba8257126110b62e185cd084335940cd441f8b86173401cc0390335085632e87ef042a147430142158f9e1fbc2b382150c01105e12e812e85fb18bc22a87b712b62dc4329413b8d720dbc1fc830f0d4e076c2b0847b0bee32f44f3836101ca04ea0edc3f90156076c17e8c4e88131b542b6440588aa1e5c23c862f195a049c130826304a10a4e6a982930f3102f620180bc845315cc11443a7874e066a06bc0d709750fde4fd85c31cf2180a1f7c7d703be285a193ce55064e1dea08bc11706c10f4e202839c876b0ed40cd429d886a0a7422443bd8d8a04ac3404385870a15ba1c5c5571a310e16281856c86b707a40fd86ea869f0d3c47b83b70cde3694146c0fd051a388c346854307a50d3e0cd835b069d06fe18f84670542195c1248387037e1b0a1adc3b706b221bc02f80e1012e23e422a807d177622821acc4fd01c10d3e1a785490d760a321a7c549051a025c070434b8a6a252219dc4bf027d0ce628c81d783ae1582198c0b303f602c454e432792b625544998263079e181a18cc3d1069d0c56419810f07790c1e2bc83330c4d09ee012803104f50b261938dca851b03f434740c5818a10a2144cb5514b10a1e1978a26850714ec29486591aee1a82132c76b049108be00c8579048a099c65182651cde04ec0ed85f714e9066e11788c5033622e441c8287116e0a0c44d8bd70efa24ec4b082890a622d5c6bb819285130a1c45b82c903350a1e1448287116e0a34475889a85a70974282428d833601b414388b705a618042f1828d0f321cec13e825304ba17ac45988c706de227a146c19b00da0a32169c19b00da1fcc3c9828c850f066c01f800b0506231c460889b0b1201b40fc86030812170c30d86650cce32745918590845f066c14388b70cde08bc01f86d3108e231a149c78517ad0a1e337822f11d6226c337822f050e220c0cd806d177a1c34392828d9aa6230a143c0fd076e1a3434785430ba6266a0cdc19b0526066c117866f0826230c17c830683bb19a40dac60114fe159a0cdc1b510d20a1c44d82d3116e37cc463819b051a230428f83150b0506d64618869036a22cc143889b05a622dc0cd828d118237cc33f88c7095e151444181dd147e0d4c45a41dd8b0638ac3468543171e16ec0ee8afa862b22e441c851f0a5e27ec51f85c3116a180c41d87fa85a70a34434819b1be6231c0da88b3050e226c46182d3076e160c71589af0a8633a2169c8c1110614bc22a825d10720b4c223844505c21eac75641b5851a23044348287113606d40cd41fd83e615ba0dac8c31c9237cc463867f036a194c2a9892d0d561abc45b85e3078a39e430041b588aa22e441c87bd0f6e1c943a887cf08b2389c15b835f088a34e40da88b70ace15b441387f6836b06d41db82111105066e14688c1118a21a4143889b117220e429681fd06f60dd445b88b30ac62b4448d8d8f079e0f440fd819a83fb0a3446088c50a5a21a4143889b1072230c6f98e49095e11544638ab30aa6156c1838413061e22cc12e82d3088e1114170878f0f561f3c3f78e271d5a15bc6c081fc825f115429684a5088e1114170812e861f0fe434e86b10c3e19942fb830306c10c1e14688c1118a14b42578455156615542ad88b910720c1c45b42d18a5a12bc22a8ab30aaa12946be891b088a17140ef86ed06aa3504168430788aa14b42528d7d0ac6246c22384450b8a07ec33e8d5d0ebd0b8631987b712b60c4458885a3025219f2169c455095e1a7a166c53f14c90a36434828d059a29c445b42cd90d20a344af88b3050e226c45c8839007e231c12e835315a2363c06d83c50cd21ab42f182c78c021fbc3fd89550f0a1d7428284571d4e2d7a146c869045e0a3416388c7059a362445b866f050e226c4d38375116613f445c883906a62b446c780db078a08cc33487f50b8616342c986210c4615e42bb8a1f08961db41e18b32859b21a411782c7118e362445b828711360a3427e84c5117220e431b82f9059a)) (q (ReplayFast.packedGroup 6 0xbdc16f408584760212168c5e112510b1e2e68dbe81c70cb41f689df142a0bec1cd80e3151d056e2748c9b097a12fc2a8840b09be17240ad428f8b860b72120c6d10f9908a610c883e820f35ac3af40078482001c08342158b92030a0a6c8d30a4e1b346bb841b0d4104ee1f9842a809b05341688897058e339c1478881042a3b1409d804d0971085626282d1112e19741478881061e222c41882150f6e256c44a8e5908aa194c16185530d56178c1828d5b04522f4c2fb847f06fe1a2a187c2d1112e1aec35a8899007e2222167c5eb059e1fbc30042d1829a0f340a0828f11020be4163888b10621a5418786b911120b4444a84551452105c442825b064604b42d788870d061cdc129811d04f20c44398432385f20c8c25b84f90dbe047419f873701ae036a12dc2f90f821ee43de87b70f0a25843a887cf082a35ac6bb82b707fe111c179412d847a08dc37d8b0b0d8e1b043c48703025a18cc129825b0d060d6c30c463385f20c44675878f102218b6220848e825b0474096873703d218665f680da882f0c7412e8d8f09b21fd411b823d025217142e5883e85a30c3c35c8889058e0f3417c888b10620b4444a430f858e0f34147888105f220c432088951d8a115429684af100a2acc2a9861905620c3c06d88850c9e105a30cc3cd058e1904762889505f2222c41882d111110f361e68889051e2204432888b106201345eb88850efa1dfc12e8ad11b1e0c9c49d873507a208dc11e806705350f360a6813b8d722194163828f110204ec1e644f18c022dbc13c42c7851e2204278837b06ea222444282c706a6036a163c6190c6e13c41bd8889007e226435a8897051e22041ba88851b1e08cc11e823715a20f1412e8669111620c431682c70b8617142e585e30b261acc2218553112a1e8c584462d89e20dec444803f1132186435a889706ea221444588310fe91866278837b111200fc44c8375110a0a3c440888b10620d4c30c8669110d186612e8d8f15a22dfc16344f18c320dbc026c86511120d1c147888117ae1dfc3c987350e2207e4445806d1a66343c22e8af31886335407781c509e2013230cc28f09722202309c2370c85181e3ee8a3a851f0a3c1bc85a918de0532147c5a9111200fc44c85bd10ca0df44d388951b36224c44b852d100a11542528443051e0c4a302c52d100917c638581508817091c20545ef8e261baa2f0c8db166222c218cc5bf115d04ae0958318804b209c01245df85ce34322c0c31f05f2193c29687fc85e306140cf83ad05b2160417844cb88aa12bc18f82f90cfa15d4222852b0d8a2acc26587150aa6156c3d581790d5e1dac4c0425784c2095c44e45dd9c06115a2d7c0d714b10dde3278cc306ee315c1ad40d78c9e0c7c17c875312821dac4ad877f102e0d246128d6b13ee24fc34086d10a62148c37685ad0ae616bc67b897701ae0e322edc23b067a1d644a086d70efe000e001827e8bb314b442685e9103a03d43c2875d0e4629622e0c0f7138116de43e88790a5a12bc3d984ca8503234406d41db8db62ef209dc30f0276076c140457b863e0be43b589770b6e092200dc01d00350ab62bd82ad0b8109d6645827511ad175e46588d5001621aa237c52d08de35c43e881fd1129175643e83bb10c9006e00d80130921174633389888b7f23646ff887c89730f344324491802e1f62039c0730b7d066e248849509c905ce0b9819a85530aa40cd44678972066a1a7c467033502f605e819a857b0af41a740df81be066a006c00d0335046615e8118833f067c0cd45c98c0a066a2dfc9e103350836106819a80af015c0cd451b857a146a158c2b1033506260c4819a889b11340cd45b99042066a0aac15503351286250819a8b4f2d0c0cd409d813a066a264c4c903351696373819a8b3f0af42e843138626066a270c4e103350ae615e82b887bf0f7c0cd4227844e066a195c32b0335133e267819a8b2f29140cd41e583ca066a2cac5bf0335162654b819a8b07177c0cd45819322066a2b6c9b1033515a672f819a85b30b640cd454f9a26066a2a5c79f033515166f7819a8a7f36dc0cd453d9ad2066a29dc2bd196d0fc61f8819a8a531bcc0cd42d785ae066a28ec96f03350e661cc819a8a330af458b408f811e066a165c2cb03350c26184819a855f0abc0cd42ad855a066a287c2bd0bc1142e2eb819a8a0717540cd40938126066a155c2ab03350ee61dc819a861b0c340cd4099857a026218bc2bd062d0b8e171819a89bf17740cd42dd85ba066a172c2e503350e561ca819a87830af41e044d38bb6066a121c2430335093e127819a87670ecc0cd43ad875a066a1e1c2bd078511ae1f68ebe865715ec5a84173876611aa076c6611c110366195817301da12dc06c87c109f1121e243819a855303f463641c78552066a09ec1c702790b6e16d819a85930c74164823706790b2618e833d129608f416444b980f600f464d860488171a440cd428392c20a0a164c2c9199d075e1cf839d0a2e294c0eb86b287ef102c1fb448583e62aec3c087830f2a1f5c30086030bc6170c4e686aa88171ad435d887f007e21ba1fbc4b901fa134c4378485042a1edc07e887b1cf60b0c1e2840b082a0fdc0cc87810d561e5459b42c388aa2bec35785e30aa62c9430982c289a721ec6eb887f02761faa25cc373097221fc35a8bba8973) (ReplayFast.packedGroup 6 0x4441038d9902da139c382803d00f6028c06080bb067606ac3e486d8835b003432481ad0ce506261bd800d0c9217340c48677035b26a400641898a3e14d40268111040e36641d985a519b21c1451581ad0232062436c420b86f617ac324820b041e321c339420f8a6a083402684431476044410387f302da1e4c34b420b86f617341058a73009a04446cc8dc7040e1dcc28f81ad03661c141ef86d8841717ac0b9cc09103102660068649008a17ac04c8d8b0b9a1dcc408899704ea036c1d3841e813301141bd851f0a6a08344bc804d0222081c6cc820b041e04fc527807503b206ac0b984930131083628f853509da070e088804c8233030c23b40358476147c2a4804d157607cc17b877b0efe1e0c4a980f312aa1cd43eb84dd0ad604f441b40338c7a1614166400d806600d4492800d09fa21fc494812705f224344308455080a32b468187670fca206c3ad826104c60d7c08c892b1452252c34380fb0d8a0a6c41f86ef027a14c43078ab2823313f443f892900660d1c2f0809711d60acc47e400d80660d1c006887f023209cc1684119841a24ac45881c30826003443f8035124a365c08c82b5001a21fc0e1803303f20fac49442b58e1e03ac07b8a77089a0132106c8b10386104c33786bd1cad070e47e81c311620de46cb41c3801a09cc43f8033068e0b42006c763116200d449280330386013400683e103dd003601a89250ec622c40e1804d022200cc18e892b001a23f42ed835315a2363c47683c504660b641d6820d120e015c3d3400d82221d8c4588033063a0dec1038d9902da047402e82d3191a1d84006893b12c223b419e893f0466170c2948466838700cc4868861059224ac141877d0ec21ccc3f88abb04ba2cd41698d8111c2070c1f38681056a2bf2164c035124a00cc18e890d10c20b2455d877b0efa1dfc4aa893b0e6a252c19e810101e608dc360825d166a0c9c47083d10dd50b2647e8ba514e10ad640e875d0cb104be285801a811b0ecc0264035811a14b415a887f0066243443088a90ac6040c0268035116204bc47e879b0efa17746c7412f811a14b415a887f006622a4081804d006a22c440282f9121a218400688ed04ba193c426812f057b204440e89550eba0b2201ac52d0069023615a887f12562924019831d125202346fa804c856b002c47e82b5009a2a14495808d8cfe1aec1db808c856b002c47e80ff00660ad445882bd0a72314441242bd92561aec16282a8856b002c47e85f9150a24aa144c0fd0951074e049804a82eb0af4026403382ea074c01988b1176e236a0e9c03311b622c4022887f02ea24ac13c804d03a620643ca842d0c0509e61a585c10fa1074e13c8175125600cc46d88b1008a074c476893f0b86108213cc175125600cc46d88b112ae191447681d3009905d601988b111b602d61b985fa806700cc05a817510fe09e443f806d03f20d4213cc00b124a0134486886103de24ac124cbd70efa24ec4b08b571aee253c0c941ef877203f42a484a8832f25840a64175816a104c52440ef84761e143ae873b082a10744b888d3130a09e4175875506b502d647e8033009a236c05a892b02ea21fc46d836f0066013413980ef01b60ea40cac3ed07a903be019804d015e243443085cd0b96171400680db01de148c350806d05121d6c3cb8d53125103be18f8a85121a21844fb85e9103a205c07d80ef0eba1e4c52c82370d9e1e34036881f08bd05d602680b5125623f41b782f9040e05d400680db032a2494296884d06aa24a20cac3b3040e0dbc08884fd02ce04d409b83991aea21dc047814e82eb02d449585cd11fa0dbc139815b127e19d406d8647075211aa0adc8190f2a038e2e68602816b23f41db8ba50da602363468e2901da174c046403391b6038c05a892b006623f41d583b506de27bc06d823b063e0b1443f84fd15822492019c3af1256147c20980fd0066025c524868b10fe2afc269403380660b7438d82b48067131455d85330a4a1df43bf878112761e4c3ca89290c02115430184590b5a00cc14e40b58a6a24344308305016a0784141877d0fe207bc20a841d03760bcc1778600816b17142e585cd11b6038c486886111fa0e9c06d831f0c9e27dc408881d02b61dac3ae871f162608f411b817504920e240ca819705ce06ec05a83e9013e1dd2182c8db01c62434430867b103a20643c2875d0f2a056c18288fd0bd239441d380da860b105420e86590bfa0bbc404415b902e1e4c40e87851022256c46d80e305f2243443080eb020603dc492887f12be13f41ba892908aa0adc0ad81ef082a10740f081bb05e5056e47e842519ba1172071c30512562434430815b01c623f4141877d1575038e0c68273121a21841b780e301b60c7c32782830eae1c24492895f177a21fa0adc305031a09cc188830f1abe23f41b780e301b6147c49589f7102e1e4c40e875d031a17a454c80eb01ee21fc27e815b08ea24a2188c305125624944ee8928861f24ac0c682731abe23f41b780e301b614d44fb88170f2617a407580f710fe24a427e847509d90a0e49d8282860b0be407e8305061e2e940f983110d3212a43da887e86232aec3c187d703e62832187c0fd0d1e0c2c726430581fa249408182dd0d1a38a43478487061608ec046851105ee23f41b789bd0afa135c56042f783e62f8a16ec9250206)))) (q (q (q (ReplayFast.packedGroup 6 0x172c0f083530b5e035c4b3823d046e1bec49087a3019a115412d84f8825b06f40da804d0282037c455803f001a240442a88d506ea24840b584550026096c06d8323025a16ba0dec1b5009a069c06f88ab007e00341a98ad101b60f141d6801303ad05ae01f81a7036a03e4026814101be22ac006890110aa05ac46a41b581be22ac01f800d1202215455d877d0506248c2ce848482d7248422a825b064604b42d780db075a100c0eb40f9801a167473140df834e0be401f800d120221542de824b0b5221e467c859d124203e40268455145201d45b485710c4215e46ae805b1d3e032c0cf86f501b6103c46a864f078e1bdc4b2876b06ee172c3ce407586fa16a41258a3900ea14fc06f816a81f3358c07c85c30fa60c4c3c98474834f00fc00681a70b3a06d445585bd19f221e20dac03f034e167400689230cba121401f81a70b3a248c026828d0762036c18f8ba7007e069c2ce82f9001a248c32e8415078a2bec2f1860112422a0c16141a7834e22ac001c0e30ff61e1439d823b000506b620e81e91ad630941ad875f0dc60a8401641a78b9a069c3f88602834f00fc00685bd10f21734490837d12c224fc33a80db034e2354341873708aa094c08e8cea834f173448088550fe906860e383d283130dc4121832f04ce1bfc6e7815482eb0be4327831f0875059607b80ff02e9058e23d854c82bb1a0c29d88a4801f017c007413f8a06172209dc543009902ae2a0804c81470c34213409592c235dc34386771c4219ec521860d0c9a03ec2e5833d0452168a043c5750be501ee43e85cd10e220b4021877d0fe2105420e81bb00f620743ae898511a625646b5868105de17fa03dc5cd1a89010e49d80868047066420e86111981008611d85cd0a5a19ec33c881d0efa1d3c01185df0829004e19a833300261894311803d00b6010c3e180210f4a01ec00f86b519f101ee1c1852d13ae20141254043807a081c1d4837b0d7204ea010c62506660cd4009805b065a1f2c30f80430041016e1c187e91d3e13f42744043807a1de4219879b0a5a1df43e887f1082a01061e281b48043004c1998335065a1f2c00f83e1007a1ad42c440138312016c0878335065a00f40de81d90d7207fc009820500860814010831b008208ec4b887590dae01ec02e827e80f7179c31c8d4302c9010644e88af115617342968e430cf610040fd81e9103a08e43c2875d1caa234c5724013837a07fc0c4803d021e016c0d08335065a187c35985e30026010403d88af11561734142407b863625c46048758808723ec46581ad11410106051810f06fa04fc586403781c623ea009c0130086187c087805b007a068435981ff03b206f40c48335065a00dc31b8c630bee02ac09f40378082113c28780368083188c2c7858b008201ea009c0430666062430f810f00b600f40d086b30a3207fc0ec81bd0c6a18e4009803700f7167c0d98391035500de311858b089e1ba2009c05b021e0cb4312861f012a00dc0098163119e069c03d40438c3e043c02d803d03421acc0de81ff0c4611c423d85bb02ba153402c817f03560104021859083ff189410541d9821e016c01e81a1037a0624312861f0c4607640ff820b89fa247a0ffc03d0d5e1ab40ff803d0d5a025402080430416143c2c8420b8b7616420ffc03d021e06ac289854d08e207fa102c07506fa179a0ffc5f7015615820ecc03d0c3e043c02d81a106721aba0d0c0b1071e06820dec03d00b6043c30f83b1062a3a6c35a80130d1a2cf405881a1872637120c4c24f01260eb402d810f03520e5c17181b30a2a1254281801280b70cb451c805a81db0254723405b80b60ec40d0861f1c46004c2a180ed05f21a6202dc207065a0684102847d021e016c46588fb114200f405881ad038e06240de41ad8476100428f852d1c2a23da0ccc9fd12e1016e01e81ff040a11f4058805b03120bfc0cc843e80b7068423e81df021e0c6c0de841d0efa24ec02d8451035a25c42e688ae80b710743be893b0636188c40a805b035906f61d68093038e093c17882e309be004a0d6c41d0efa24ec4b888af1c8622aa0d0c205035a00340ff847b0342158421f41ad8d2a00f20d0c47d0bea00f20c4c1a106d105762fa843e80e7165c0394135826a05a2060c62f06a9026602c826b022d025e354822c80ff0dec158403d812e0be404c8a490d760034139803d06f603f415485eb0476375c48288590c021fbc3fd87f90ed6256c4cb875d087a0e2c58f8bc900fe036c1d5846a80ff0c7c0e08c130686041408180f50d9e1b140df87f70dda1a0422285cf00fe122204cc03d001a030415140978132003401e8a4906f619ac2d4863f008a2f2418e84c5012e05740c48ded0919062649385cd0159057e081894512a23ab4493415d808a2f2451c85a90bd60dec186824b0a7a2da414b861b0c42188c2bc815f02ba05641f1827101d20c040b78427074e036c32a827507ba278c415414d8ea620440a64099807a026400680c18a5a17ac0b987728133030451e80c1001a00fc02f82df0c8100f60de84fd007a02641bd89ef007a0306151800c8133003401f80e111f501ee52783a307360764655403d801a3af401e807b001a25741bd803f0c5501ee01e800d007e3a0c47b403d837a19bc35e800d0416026401e8189035900f628f820d007a14d4026403d86f6) (ReplayFast.packedGroup 6 0xfe005801b000a21f4438882d0b5d00d6005800510fa036c327831f0036037c20983bb0baa21c441682f910ce16a412585950ada2be428080350a62001c3cc881d127e35dc2e1819313320c4c2c681e5088615c40658c9309761c82003c31f00161e143ae84b3067e0cf437e872b0062001a01ac24b0b5216542b68af90a8212f406d85e913ee03ac40b84eb0f26110c649887a8037002c002887d08260eec438882d00f614b400d803501b6213418f864f04ee17a4408881d020a03d43b587850d7e06dc6b5821b043a0e1c1c68581079217bc0e740358016104c002807b0036219c125887d0a5a131452d800d0baa21c441682f9075a00d41e28403080e02c42eb8155011e0c7417285c30cf6204440e89550eba0d34469894b15b6086408286be806b002c2098a5b001a00142ea807b05b20eb400d8867049616a42ca84c50c121f642a78af91c16188c2c689d70b86110c2db887a8037002c002887d0a5a296c0068871105a005c3be87d10fe2105420e83c5037617640ee886c802f24ec0cb40058016296c006865d0d6a005c06f801b105a21c41fb800510d500ce0ec84568037005c06f89ff0036002c52d800d0d6a33e400b8033115a037c41a88a30cba0be402684c30ad2036c01a875312821edc3bf840d058500d618f84550016296c00682f911a607644c284b30ef61edc17e8b110c1a132a019c01b0016296c00680170d6a33e441a88a301be197444e8005863a0c9c016804d0ad200043b08955152224ec3bd83d1000900b62978c751bbe07f200dc01701be006c4ff804c8037002c52d800d0d6a005c00d80df0cba0be4261856901b60c7c54c87530eb61d644a087b70f2e1f5c3a687950efe3a1c21b8ba901f2010200dc00b14b6003435a801701be197400d802d0ad100be00088f1163d00b60058a5b001a1ad432e83e1119a20f407787db0ff6180c30085c30bc61304345401b8016296c00686b50035005e0058a5b001a1ad400b81ef003705ac02640178016296c00684c50d6a104c00b801b08f637c401985c309fa219c1fb886b00c221b405c8cc9092d006e0058a5b001a006c35a8b050b322be427e857e8037147c2a483af0099005e0058a5b001a006c35a895f002e2c14262865d0cde0f845e88485122e166200dc0170016296c00686b5160a21c41fb801b10d600d42cc40178016296c00686b51be200cc27e83f707c221aa005c1f9007e003400b802d011210743be893b0476002c06f802f0a921ad41fd8c7a805f00fc0068089002e00b455f804c802f00bc00b8443007e003403980888047030c3134017802e2f5c0fc803f001a02243bd877f02ea1c446178248802f00fc006808901b6020c07b804d03f2008c28f801717ae015c0cc40178016037c2a081410a8e006c28f81f9075a0b642cb82af002e024c02582e304662f5c47a80578efa2584521404b8b863262011c0570016037c27580830016037c02b8023007e003406d88150cd203dc02683ad03420b640fc8141082612f406180930b4a06c40e587ed042602fc063804b046604ac2e182d7073a0f144b68d61198504ae1ca849b0b4e006a011c1f9007e003404485cd0045020e06d81f9007e00340448be300ae002c06f8bd714021df43bf82330b821c4402683ad05b200240a8801700ba074a02bc03f001a015c044407380da2e6c5eb402f807e0034017808880af03ac5fc402f924e01b4149402d8016037c0a0865d005a00fc00684d30d6a37c2016c02d009a00fc00686b5090900b62dc8583025d0096127805680130cd4039400181be002418e80010ef61df43c087830ed624ec3ca87d718ea2614469833d03b208e436086cf008600b44068025037e1fdc131835b0add009600087810f2a1e0c3eb80df0efa24ec4c2831d0012076463a804d067a010c016880d11a608e4360803f001a0be406d802504c61a041ad812b124e1ad450683fa804b00fc00689bf004a036a016c03f001a0f1c1e783d101b626fc3408025807e0cc4006400181be002418e8415078e0f3c1e88001127600160ec8d6b0d01000606f8009083a0f3c18e83d11ad61a040ec8941102e00943ac874d0ea61fc463386d10dd61b8c0de803f0002001411f85630d89001618e83cf07a235ac34081d90eb21d343ad896918ce1b4437586e3037a1cf45108005020a020c01784d109621f542e3802d0b6a17fa002c6eb0e7a28840f086e108c60a9a000c3cf07a21a04380831d18ce1f4417c800b000208e40f0821f053e088428281d512ee00142b341e185820afc2e786e083b326144698a81067906f618e82f90a561fdc2e385ff0b6a16cc2d8802d0e8e1d2c4bb89411081002601f800d036a1df420a83c70012036a0dac00b10e210d421c893b128a2c7c45185a906fa366c6a6890880130c74633804d001621c4009846508c2002420a8e551ad610741e2835b0dc61cf415381b5121214b42e6867b13b600b20dac6690d6a0ec452541ad80a2014c282883c834f12c425784c70abe374c120400580120014283865b07421b242958dd2825b0f1c1a640f9869235ac20a83c90da22aec290852b0fee171c0d640df81be04b443c40df81be22ac4808855049203e2096c12d01f3069c01f800d1246167407c816b8cba1212096c14101be22ac17c803f001a240442a812d0c8e19a456480db0b8a)) (q (ReplayFast.packedGroup 6 0x47414384ad003a0a64012831f0c9e2bf44be8386804b0be442e892708aa013c27c401d800a00040058a5b00060dd40068413000e006c27e8a55004201dc4af832f00220d843518287095a045c0598365023a373c6b383c50af217444d3804d03e60be411882470b0e004c5a384190bda179400e877b0efa11fc3db89610c8a217448489271a7213da008c0050002000c1ba801b09fa2954010807705f60042010c10b0269006e02681f30033037c297815f0e7d004600284130002002c52d800d0006001c1df857904ce0894008861d0c8e19943338a5f0932151400c84fd193a066c2c84019809a07cc06f810308de2f8c4574011844a099c209800b14b6003400280030002001c06d8375009a07cc1438011078a0d7400c84fd02d203ac04e8be305da22ba00cc375065e09ac00d835d044a099c2bc8019012e046c5b486ab0c6a05a200dc6a50bee257423d89ea8023002c52d800306ea09ac1978579000200340268363026e004405385e30027180439387fa802308b44f58d4b0d65001e1ba8669065a100c34187370dca001c1f18579060e08ac54680e70749001e1ba800700221cdc09b86e50d06100c196866900b20bec18183a5026229d2008c01106ea1a0c052826c800f0dd43728403065a19a42d489951552075c1f183c30a7d000600180050016296c00680070cd2004c000837508061cdc372801b00421d8c52a8995155205840a9815907c60934076808b004a05740b181aa804b19a40c280e71ce208d2010c00b14b600340028003000e000400d83750e6e04dc009806f04a6100c33482f905f60e940c281390bc618043f787fb0fe2256c3ae89610b421854306897112c622ba00dc669006613f405e4001800e000c0058a5b001a104c00084c509fa04443b1801b033e0b6401280c300b5006e001800109fa1d8c00280210e661fc400d40218006000427e8763004206b449d8961005e173433a861112e2228c3fa889c805f000c00084fd0ec6001446c8b1f115d0086001800109fa1d8c00287650dae1e5400dc0e311b222bc11d8d8c8003001c00280030016296c00680df000200cc01088a3115e006c41a80430ec1008606f800b14b6008442e802f11b100ce0098669075a067c16c81a107c611f41278093021e274c0d481b300b2061403880ed0a99000600180070026002c52d800d0cd200040cf82d900ea0f8a000c00b14b6037c002800d05f200d418e80010ec21d9c4aa893b036a1e843bd8e870065000618e82f9152a000201ac60511b1006e41a80011139001e00380db0036007e0ad89568037001c06d80050006002c52d800d05f2104c42e8909003622bc251837d134e249c06f803508aa007c3c787930f6e1fcc22486531622360430086030aa6156c2f185cf029602cc3af401f924e0df46a98c9300ba110c47f8e8d0dea007c3e3881314f20bd418b403590ba23641e38a910001006e002800701b60c7c00d88d9078e2ea200dc005121221740018375006a249a003c0db000600140058a5b001a006c003885d121223641ba8927007e00d4457403f831201d474686f5003d00d600182f9007e037c27e811108aa013c588804b006a0102027c7c10f7a1e1439287950966354c64986030f16120c6bc404b88aa0be458880410f0a1cec20e81df02ce05b408e805d09f209fc25b8722808311543cc87e70ff6354c649835f0c060194241829c807f20ec3cc87c10ff6180430185ad0ca6354c2f684550ab6155403581a30ebd001e06d800b14b60be400380df109a20443db8e870a5a213440d87d70ade07a440b87af02f6159c40e8785102205d42f482770bb2041435f8415043a0f240d38580800f036c0c680030016296c00684fd0ec600fc408881d0f0a1d7439d8007009e014c13e8834800f05d43b5864f063e0104003403f89fa1d8c08880db0c9e19d44fb85c30a3e08344bc87051536336408c8a2b193a091c19582ad0bea09bc23e837505d205b40c583d70131001e00184fd0ec61314003401b831a000c1a9803f0036037c27e8763106a001e0038799103a27dc1068443192622b200dc52d003621342f4827700a60864408810501ea05d435f403f868e0014001885d121222bc251837d0ec6092c4d3892701be12bc51c8455064e2da437b85710c42188c2bc83371d1a00fc2c98227030603a4099815902aa0a5a01fc45505f2110c2298c93161234a423f87990aaa17943c28106806b1e141a4401b863a0be40968a631099002617c82bc8007002c002887d0012173400180af01b5000e00d80090016001443e8a5b001a16a4001401b8016296c0068009000a21f400d8003800611ca00dc00b14b60034002887d0012173400d80df08261754438882d1b6a00d411787f510d500d60058a5b001a001443e80090b9a006c06f84130baa21c4416849101860cd40c084f30fea21ac1b9815c8013006c06f800b000a21f420983bb0baa00d41c083ad05b203240048491004a16a40f240358016001443e8871105a036c18f864f006a00fc408881d0ed61e143ae8041836e35ac2598c25067e0cf43758e03046e1cf406780d3071a15ec152403f801600d4002887d01b6193c18f801b10e220b44a78d771aaa064c3a084690e8600fc701823701ae0cfc06680cf008221ec1e485ed08aa34744b2404186b60a9420e82650ef5) (ReplayFast.packedGroup 6 0x47425684f88013228446583e11142232c12e81410b5611ec015800711f60be4006800f000623bc42284e10026008c3128cd90a3e01042ca805d0f860ab404e85e30cee2044004895b1a1501760078003001a00ac66c851f119622840a080c1000e23ec47788450196039419a816911ba23e431b864f175e166c13b85e913ee0f1411e82371022016c41f87a30df6154c2864041801e000c006802b19b2147c00388fb04660fc413b833511b9008e00985770082091c01140418026010406188ba80830cac156830304dd00ae075800d11de211401585a90ec6129c43788cb129623e4202875a805703ac00780030056035405f807301261f0a015c8a1000e23ec0078003008212f401580c105f2003447788450af2027402e84430b2213942e1851f11f219d44b080b11a7d0176020800f000612f42bc84d701d601740e180b3018d0176450886f00da2ec419f4041801e000c01580eb0182001c47d88ef108a01c42d5857700ba070c039809310de1f0c020844309b6027404d80871141026e00388fb001a16a44cc84a70b86232c0d28674810f01b422f87990f221d744b08b5f03250106437800713ae102c02088a080bb01c42bb800f000600ac075800d000e026c22884db09c6021c2ca80b902161f0c02e88cb1296250440b80c7800e23ec29a809d0ced01764af846d00ba00ea05cc00f000600ac04385950b5203ac05f409b800e23ec2c885c309c2180c4cf864480e3003c001802b01d600345ba8c9d00e202e427085910626026c05fc00711f614d44508b7310dd02e60388087800e02fc47d4071801e000c01581c300e6024c038886f0f8615e42a589d7114202e404340ab81561c12060c00711f6253c40c8795000e23ec2e58602817f14d440240b98eb21b5c00540b3902e1e4c64988f880c712fc031409d800e23ec323864f060e2372043c00d001e000c27684e501d600ac049862113ae1ea404e406387e20d3a02fc2531959010601b8b6f001500a609280b8801b003c00188f908aa396c00388fb09fa21bc4778845016604940908029001a11e46a986d10d02018c0a381450f1a1b14247848b0f9e1f6c4ad875d0642021c1a0400d8f261fcc59b800f000613f4437800711f61e4c3e9834b1cb623e422a878f12b60d7c3db8b110f2225843b580290242049402f83471bae23bc42280410ebe1bb403481f70e321d143bb8b1502f20fa42a9800d11ba193c0f583890652255c15240418f2225844a7400d806a01040064029805202f62f68d568053003c00188f908aa396c00388fb09fa21bc6498d530052051c6c087ef0ff21edc4ad87d716220d7c245829c8167003c00188f908aa396c27e886f017202cc2f68d1d0fde360205cc1e70ab61022059c00f000613f443788f908aa340c72d800711f623bc42286d10f1a02cc3cb87a10fae09446a984f909f6185c30780b90fbe258431640b9801e000c47c84551cb6001c47d84fd10de23bc422835f010e34e42458441029227c440e40b3908a1b443c6800f11f2115472d800711f623bc3f2881b06be253c2478d391b09017e007800311f2375c22a8e5b000e23ec27e886f11de21144658b31024e32b42028d0304c2098c3b3881b0eb6203c02f83e70dd6255c394802e80bf203c09e86d5088d001e315805f1142003c00180b31196001c437806d174a23e422a8d5300fa1e6424381db014902ce02f88a1001e000c06e80e080bf2e942d4805f0c7d0246041868e800f0dd4003407b81fe251414a87fe801f02f446580b300be03f400788a105f223bc42280b911f2375c03d87b90f22194c6498445016101ee450893b128a2a6475688dd00f6024205ec00f1142097418e80b909de137205cc0b305be162424388dd014a234447c40b391f6003c45088ef108a005c47c40b188aa1f7c058401788aa14b4252844505f212bc559814d002e256c058c79106be0adc5bb409180823afa007c00f012221ba007c5a9001e23e425780b10b5223ec29684550166170c2c984430d3d02ce05988fa8163092c11985a9001e23ec2e680b3016221ba059c37d0a5a351447c881b07de0302058c5a9001e14dc47d40918b52003c04840af831a0f02026c1a90099029e0d7804c814b0ee4026409984020132047c08f0099025e087804c81270454026408b84120132044c2070099020e2a4804c80f70ec402640798752013203bc3b7009901d6084804c80e7043402640718a8e0132037c17f009901860ce804c80bb1a5435e400d8d66003202dc6af0019015e356800c809f1ac4006404b87fa0032023c3f30019010e1fc800c8083100c006403f8d6e003201ec6b9001900ee332800c806b19a400640338c5e06e2017c31d0f8900b6028890e804b0114264402182420362005c00b05710076314843c803718c44c34019808a01e2009c577027d00461b68046800f0b5401e40059b1200f2001c0df11ed00060028003000201340f980070b520df44d38018800f00040268359000e000402681f3000a0be446c8927115e00b455d891b0f0a14940204007800201340f980050006002c52d800d06ea006c27e80071536044c48f851f0a22154465484d5002638cc2f1803b108604e41e28c14800f000c0058a5b06ea0014000800d0826001c06d801b09fa257c52a84c5009a008403b8011065e0d841b283c50d46))) (q (q (ReplayFast.packedGroup 6 0xdbc6eb8279011a00644908c83032a036a00cc08d06de16a4011830d049600643058595010e0aec03c805d05b5006e04185eb0036248c5d980ff0106236418e890910ba0be400e88af00da2ebc12e8b6b137608f411b8123023e1b04363871702ee252c57b8753128207dc12c81c8803b023401c80590b86026c06d401b8bd60be4324808f04f20074030806d003600dc3d6852d015a1714031805100a620f418e89ba80c717ac03d87f10c0100de047801b0c92240442a88d5059e0c7438e811f00c61c1c398875301022b4c0248612803719242f580ff1202215446a82cf063a1c7409180370ae61714303801a80c319242f582f9113a20d445188ab01fe14b405689c30b8a15742ab874100c205c4632878704c61da2030c1f700d217c200ec08d173200e200ac41300c200746eb887b120a216404b893b12c200541518165016a0d1411d866a803b01841b780830bd60a8c3248dd7011e21ec482885904f2023404e866b00da065406d8c890b8a00743a9881114b208dc035401d863e216448285eb05f2256c4cb801d0716304c5c880f10dda07dc0c88aee813b02341b785a900460c3412589b70032165415d828f191101ae4b38d551aee06443764061979201ac04e8dd710f6241442c8060813b01ac6eb887b120a216404b893b12c20054151809181fa01dc35d809080d701ac6eb887b04f20a8c041c6bb055101ae04680830546375c035887a80c709742f5831d12b6018c2b9801a811f192422085cb1aa1018e17c8063047a2cb202cc08d0b520de4186824b00b214f421382970fc60274050406b9bae216448286490bd62f2418e8c890b8617142e580390cd601b412e88530e3a0b3c1f2803712962bbc3a981f702e21cba01bc11f05f203ec0a180630e0e1cc43e78385006d018e2f5895b132e00741c5883e809f115417c87b7044624e403186528077013c01d800c80cb115411d831f04ba2a2c05484dd09b2019403587310446023a039c10100e5004e22a825d063a0be426c8a290252004c3c787990f22256c3ae873b12c2168c4a5827b129e19f2009c25d063a136422a80a91aa6324c71380650886004c04740a987b217b46574013842e08dc0548012814b253c6bb8687067a380c0c9407186da02240384035808600d2008c08906da02340084073847e2c4a01ac03500e5028e2a98040812f1fc45f240618bd60c740f680f70c52252c2848aef0ea61d6c3ac812300d2265c3eb8795071624bc51d8d8103e90166125808700b20184267409584060252013c04301ee14d42e085e90e121f4406d802712e600d408e8553142a1274211800c805b17ac32482f9119a025c46b852d1b6215642578c8b0f5e26343f08829099a293400e87d718d600b2026c649175e214c06d83c5009902660028e9480f30de40514011884e0c24008839880b301e402c401389d62054310861d097a030c2e4801309be08d2045c3390a2e0e6a037c923058e21e201fc0fd007e01dc185806e80b3022c04c80a100b1020e04180a5051102a628f82768063193c18f853515fa0a0c13b85e910221f44018823701e61dac0f8856f0d8a063c0f1838d07120b9c34040a782ea237a001c03f055100060008002813b02ec16d40378ebe00dc12a806681370f741e5402386d602341f68022812f2354002886a80df1a3c09d806e811f04a41de405d811e053a011cddd142a01740e6802280b301640e3839a812b146c217409381d6259c06440878132008a02bc03500ad01c6021807080eb0c941ed849e80e701e475f405b806a011c03c805700b610ac21481d1015101c601f8077085501be7148ac6807700ec5e14011826e0044136832f1c01010601a80408067154c006804f0bc600ca031c1c50059017e0938405195a11543f2881b04c628a4014835f1a06253c3af402b811a0dbc015404d81120234213839900de0e6c15582cb009a029c04b80750895012e01e808d01120dec218842b00960e6202ec30d06d6109a02bc04700ad0106023805a806f1d7c41f811f1c2500ae250809901160e64255402381160162007c04300ad0036021805a80170d741ab80c480130cb41d5839e800f023c0534003800e23ec006800f000600ac0058009145600ec28f877310361f5c67d88f8801700ac006800711f6003c001800b09da13a464d851f097a2dd424a88050a960852005c02b01820be4006800f000623bc4228443193a1c14055851f11f21154649878f0f2602f44ad87d306be07c469c85668013030400388fb001e000c4778845001221bc01188a10016010447c8b31006e232a020c02b001a001c47d800f000613b4274851f1af6018a01bc45500da16ac17c844308a20fd401b88bb0f1e1e643c884ad01861edc4ad875d0db613d410b80950d0e159425a8cd5107d002e020881d0e761d74004802310de2284007800304660cf418d88bb097e002c1f84041902e1e4c40e873b0012008c43788a10aee11ec036800b09c2164422188f9006f115422d4023801221bc2bb800711f616a40118a6d001e000c00388fb0aee16a4011800d094e232c535802b0cf624fc28f88dd09ce23e4061824500be328a011c5c30b9a092c2c64009801a1d8c2d5802b0182001c47d82f9001a003c00188ef00120dd447c845514521a843c5848f0f1e1e4c3db87f3006e004c6d581691176) (ReplayFast.packedGroup 5 0x20b443d886b00ca036c1d58014802f0044003803d11d622b444e831d04be219c0028df51155004e0088007007a14d4009836f0086005c402807f01b62bf440d87d70ade159c0ef8553007610ba00bc007007a004c021836f002214d400b887b100a006406d8afd0c9e20440198d48802f001c01e8013002223ac0134013802214d4003803d11d60be40098005002e201403f80db081e2bf43278811102e10ec3c980550061005e45689dd1155004e0088007007a23ac17c8013002e006406d840f15fa193c408881d08761b6c5de882d006100661d3801480230044003803d0032006c00e8141000a0dec02d80db003e0d1c038885d1212248c4938a99095e0be43a9875b12761edc02789690ca61204058401f800e00f400e837b00b6036c00c801b002200fc42e890911b20194493401d8032006c0088007007a007465a84ff012221f4493845500f9007600c801b000e16fc03b8015007d006e003803d11d622bc07e80770d1e0c2c714813b17cd00660088007003600f4475836f006a006200dc011000e00f4475801706f6016c00cc01f01b5005e2e682f9002608ec1f08cd710d5004e4338835113a228c02f88ac8023001c01e802b0096000c4758319000e00f4046802b0096006400a80db081e0044438882d10d621ec009801710f1004e12e882d10e20be400980eb012617a43a9893b0a621edc4ad80b101a100460368011107a233446b8d530f321e443ae896101490046598890510b2004200ac007007a0052008c25d1a0e097418e8049067a1a1c0088e03102220744aa873b00ce01d200cc007007a00ac02588eb05f2219c41a889d114622b422a8127195a10140148d0304c6095c3ad809f0e5a00ba00ac04700ae022c0204011867a1a1c6aa894f1aee08dc41f4007802a00140038dd71242040c2978acf012d001e00382a301fa1aec03b8dd70d1e0c2c714813b1bb1001e580801505f2020c00c802501b60c7c32a82a3000e29cc29a88111032206c2f5876b132e029c3ca87d703820e2c645828b03e22164368808f147617143764007803200540228011029e0f140468089004a036c32a831f154220ac411876f12c20e244fb816f0a3e001a00cc083054600642f5817314e5006604182a300320054002808306f60504026802c8033005404c808d01120dec00285a9061a092c28e8a3905222da41808d90802b17ac00c8b01002a21f42fc83f710ce21ac11d825d09e1005600c80150036061c162806f0bf222aa00dcb011bae249c07e86bb00ee1a34347830b1c52170c09d8a3b0ff61cec2fc8bef17cd006600a8083003221f405b88788033020c15180150036)) (q (ReplayFast.packedGroup 3 0x440018005000e00f400980188007002400380150026004400b8003058a0fda00bc87d124e01b46d48bbc8013001c01e80150086004c00888eb05f222bc41a88a3115a03f40018455001a003c2a983390bc60844004817d1156036c3ae800510ce07b407b802100e62c4c11c86cf0f1a005c3c787cf0822123a00bc7b712b6347a00ac011000e00f400b8015000a0dec320801b0476007446b88d508aa09a410880a3081d007612e84dd0e621ccc4aa8749127606b40428c751ca238fc080845505c1006e00a800500260044003803d0033000c03f89230502249a00ac01700260044003803d11d60c6400182c510e2) (q (ReplayFast.packedGroup 1 0xc00280090c3e03f45178b4b1c0202bc0054009800e0054021836f007a23ac0018005012a32d4006800f0ac211ec2fb8bc3060610bc0ab8366800b) (ReplayFast.packedGroup 0 0x40088007007a004c00a836f0086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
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
  have u115 := (R u51 Z2594 51)
  have u52 := (R u56 (R u51 (R u36 Z2653 36) 51) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3837,(R u1 Z6 1),(R u1 Z6 1)⟩,Z787,Z1591,(R (R u56 (R (R (R Z2884 u24 24) u40 40) u52 52) 56) u64 64)⟩,⟨⟨Z264,Z3960,Z264,Z264⟩,Z999,(R u37 Z1910 37),Z3193⟩,⟨⟨(R u26 Z457 26),Z4085,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u71 Z1172 71),Z2276,Z3425⟩,⟨Z631,Z1447,(R u114 Z2573 114),Z3617⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,(R u1 Z830 1),Z1641,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z319 71),Z3984,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1032,(R u37 (R u7 Z1973 7) 37),(R Z3236 u64 64)⟩,⟨⟨Z497,(R Z4132 u107 107),Z497,Z497⟩,(R u57 (R u26 Z1244 26) 57),(R u48 Z2330 48),Z3463⟩,⟨Z694,Z1497,(R (R u51 Z2616 51) u52 52),Z3668⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3907,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z887 u50 50),(R u101 (R u65 Z1704 65) 101),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨⟨(R u71 Z366 71),Z4008,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1098 u24 24) u30 30),(R u121 Z2109 121),Z3319⟩,⟨Z546,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2362,Z3522⟩,⟨(R u7 Z720 7),(R Z1551 u90 90),Z2748,Z3724⟩⟩,⟨⟨⟨Z155,Z3937,Z155,Z155⟩,(R u51 Z932 51),(R u37 Z1874 37),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z422 65),Z4052,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1126,Z2158,Z3372⟩,⟨Z591,(R Z1389 u123 123),(R (R Z2430 u107 107) u112 112),Z3574⟩,⟨Z761,Z1569,(R Z2803 u120 120),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R u1 Z17 1),(R u1 Z17 1)⟩,Z798,Z1597,(R u57 Z2921 57)⟩,⟨⟨(R Z272 u5 5),Z3965,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1004,(R Z1931 u40 40),Z3204⟩,⟨⟨Z467,Z4099,Z467,Z467⟩,Z1210,(R u37 Z2291 37),Z3433⟩,⟨(R Z647 u69 69),(R Z1470 u30 30),(R u114 Z2583 114),Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z845 65),Z1654,(R u57 (R u51 Z3010 51) 57)⟩,⟨⟨(R u71 Z328 71),Z3989,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1051,(R u101 (R u71 Z2000 71) 101),Z3253⟩,⟨⟨Z509,(R Z4146 u107 107),Z509,Z509⟩,(R u57 Z1253 57),Z2339,Z3489⟩,⟨Z699,Z1529,(R u124 (R u114 Z2688 114) 124),Z3703⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3912,(R u65 Z71 65),(R u65 Z71 65)⟩,Z902,(R Z1737 u50 50),(R u57 Z3106 57)⟩,⟨⟨Z386,Z4034,Z386,Z386⟩,Z1104,Z2135,Z3324⟩,⟨Z557,Z1358,Z2374,Z3528⟩,⟨Z728,Z1555,Z2762,Z3753⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3941,(R u36 Z159 36),(R u36 Z159 36)⟩,Z948,(R u37 (R Z1888 u5 5) 37),(R u121 Z3144 121)⟩,⟨⟨Z436,(R Z4057 u107 107),Z436,Z436⟩,(R u7 Z1145 7),(R Z2167 u122 122),Z3382⟩,⟨Z596,(R Z1393 u123 123),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3579⟩,⟨(R u48 Z768 48),Z1578,(R u56 Z2810 56),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z808 u112 112),Z1604,(R u57 Z2925 57)⟩,⟨⟨Z288,Z3970,Z288,Z288⟩,Z1018,(R u101 Z1937 101),(R Z3209 u122 122)⟩,⟨⟨Z479,Z4114,Z479,Z479⟩,Z1222,(R u101 Z2307 101),Z3439⟩,⟨Z654,Z1479,(R (R u114 Z2592 114) u122 122),Z3653⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3897,(R u1 Z43 1),(R u1 Z43 1)⟩,Z859,Z1658,(R u57 (R u51 Z3014 51) 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3998,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1060,(R u57 Z2070 57),(R Z3262 u123 123)⟩,⟨Z519,(R u121 Z1277 121),(R u48 Z2343 48),Z3508⟩,⟨Z703,Z1536,(R u37 Z2712 37),Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3919,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z911 u90 90),(R u114 Z1758 114),(R u57 Z3116 57)⟩,⟨⟨(R u1 Z395 1),Z4039,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1108,(R Z2142 u58 58),Z3328⟩,⟨(R (R Z572 u28 28) u44 44),(R Z1365 u28 28),(R Z2379 u112 112),Z3540⟩,⟨(R u71 Z740 71),Z1559,Z2773,Z3759⟩⟩,⟨⟨⟨Z178,Z3946,Z178,Z178⟩,(R Z969 u115 115),(R u101 Z1892 101),Z3166⟩,⟨⟨Z444,Z4066,Z444,Z444⟩,(R Z1151 u24 24),Z2188,Z3388⟩,⟨Z602,Z1428,Z2488,Z3609⟩,⟨(R u48 Z773 48),Z1582,(R u51 Z2817 51),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z814 1),(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z296 u69 69),Z3979,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1023,(R u101 Z1941 101),(R Z3232 u64 64)⟩,⟨⟨(R Z490 u90 90),Z4128,(R Z490 u90 90),(R Z490 u90 90)⟩,(R Z1233 u120 120),(R u101 Z2317 101),Z3449⟩,⟨(R Z678 u30 30),Z1493,(R u51 Z2612 51),Z3660⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3901,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u26 Z869 26),(R u37 (R u1 Z1677 1) 37),(R u124 Z3097 124)⟩,⟨⟨(R (R Z360 u24 24) u40 40),Z4003,(R (R Z360 u24 24) u40 40),(R (R Z360 u24 24) u40 40)⟩,(R Z1074 u69 69),(R u57 Z2083 57),(R u124 Z3297 124)⟩,⟨Z531,(R u26 Z1296 26),Z2348,Z3514⟩,⟨(R u7 Z710 7),Z1546,Z2722,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3923 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z922,(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52),(R u57 Z3124 57)⟩,⟨⟨Z410,Z4048,Z410,Z410⟩,Z1121,Z2150,Z3337⟩,⟨Z581,Z1378,(R u48 Z2388 48),Z3568⟩,⟨(R u71 Z748 71),Z1564,(R u114 Z2796 114),Z3763⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3951,(R Z189 u100 100),(R Z189 u100 100)⟩,(R (R (R Z992 u24 24) u28 28) u52 52),(R u101 Z1899 101),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z453,(R Z4071 u107 107),Z453,Z453⟩,(R u71 Z1165 71),(R Z2194 u44 44),Z3410⟩,⟨(R Z621 u5 5),(R u124 Z1438 124),(R u121 (R u114 Z2523 114) 121),Z3613⟩,⟨(R u48 Z777 48),Z1586,(R (R Z2857 u115 115) u120 120),Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3840,(R u1 Z7 1),(R u1 Z7 1)⟩,Z790,Z1592,(R (R u56 (R (R (R Z2885 u24 24) u40 40) u52 52) 56) u64 64)⟩,⟨⟨Z266,Z3961,Z266,Z266⟩,Z1000,(R u37 Z1911 37),Z3198⟩,⟨⟨(R u26 Z459 26),Z4086,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u71 Z1174 71),(R u37 Z2278 37),Z3427⟩,⟨Z632,Z1461,(R u114 Z2574 114),Z3618⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,Z833,Z1645,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z320 71),Z3985,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1041,(R u37 (R u7 Z1974 7) 37),Z3241⟩,⟨⟨Z499,Z4138,Z499,Z499⟩,(R u57 (R u26 Z1245 26) 57),(R u48 Z2332 48),Z3469⟩,⟨Z696,Z1498,(R (R u51 Z2618 51) u52 52),Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3908,(R u65 Z68 65),(R u65 Z68 65)⟩,Z891,Z1712,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨(R u71 Z367 71),(R Z4009 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1100 u24 24) u30 30),(R Z2112 u107 107),Z3321⟩,⟨Z547,(R (R (R u26 Z1313 26) u30 30) u58 58),Z2365,Z3524⟩,⟨(R u7 Z722 7),(R Z1552 u90 90),Z2753,Z3733⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3938,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u51 Z935 51),(R u37 Z1876 37),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z424 65),Z4054,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1127,Z2161,Z3373⟩,⟨Z593,(R Z1390 u123 123),(R (R Z2433 u107 107) u112 112),Z3575⟩,⟨(R u48 Z762 48),Z1571,Z2806,Z3789⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3866,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z801,Z1598,(R u57 Z2922 57)⟩,⟨⟨Z284,Z3966,Z284,Z284⟩,Z1006,(R u101 Z1933 101),(R Z3205 u122 122)⟩,⟨⟨Z470,Z4100,Z470,Z470⟩,Z1213,(R u37 Z2294 37),Z3434⟩,⟨(R Z651 u69 69),(R Z1471 u30 30),(R (R u114 Z2588 114) u122 122),Z3635⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u65 Z849 65),Z1655,(R u57 Z3011 57)⟩,⟨⟨(R u71 Z330 71),Z3990,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1054,(R (R (R Z2058 u100 100) u112 112) u120 120),(R Z3258 u123 123)⟩,⟨⟨Z512,Z4167,Z512,Z512⟩,(R u57 Z1254 57),(R u48 Z2340 48),Z3491⟩,⟨Z700,Z1530,Z2700,Z3707⟩⟩,⟨⟨⟨Z87,Z3913,Z87,Z87⟩,(R u114 Z903 114),(R u114 Z1755 114),(R u57 Z3110 57)⟩,⟨⟨Z387,Z4035,Z387,Z387⟩,Z1105,(R (R Z2138 u44 44) u58 58),Z3325⟩,⟨(R (R Z569 u28 28) u44 44),(R Z1362 u28 28),Z2375,Z3530⟩,⟨(R u71 Z733 71),Z1556,(R u56 Z2767 56),Z3756⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3943,(R u36 Z160 36),(R u36 Z160 36)⟩,Z954,(R u101 Z1889 101),(R u121 Z3149 121)⟩,⟨⟨Z440,Z4063,Z440,Z440⟩,(R u7 Z1146 7),(R Z2168 u122 122),Z3384⟩,⟨Z597,Z1425,(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3589⟩,⟨Z770,Z1579,(R u56 (R u51 Z2811 51) 56),Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z809 u112 112),Z1606,(R u57 Z2926 57)⟩,⟨⟨Z290,Z3971,Z290,Z290⟩,Z1020,(R u101 Z1938 101),(R Z3210 u122 122)⟩,⟨⟨Z481,Z4115,Z481,Z481⟩,Z1225,(R u101 Z2310 101),Z3443⟩,⟨Z665,Z1485,(R (R u114 Z2593 114) u122 122),Z3654⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3898,(R u1 Z44 1),(R u1 Z44 1)⟩,Z864,Z1659,(R u57 Z3015 57)⟩,⟨⟨Z334,Z4000,Z334,Z334⟩,Z1064,(R u57 Z2074 57),(R Z3263 u123 123)⟩,⟨Z520,(R u121 Z1279 121),(R u48 Z2344 48),Z3509⟩,⟨Z704,Z1540,(R u37 Z2714 37),Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3920,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z917,(R Z1760 u100 100),(R u57 Z3117 57)⟩,⟨⟨(R u1 Z396 1),Z4040,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1109,(R (R Z2143 u44 44) u58 58),Z3331⟩,⟨Z576,(R Z1366 u28 28),Z2382,Z3563⟩,⟨(R u71 Z742 71),Z1560,(R u114 Z2784 114),Z3760⟩⟩,⟨⟨⟨Z179,Z3947,Z179,Z179⟩,Z970,(R u101 Z1895 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u26 Z446 26),Z4068,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u71 Z1158 71),Z2189,Z3390⟩,⟨Z605,(R u124 Z1429 124),(R u57 (R u51 Z2499 51) 57),Z3610⟩,⟨(R u48 Z774 48),Z1583,(R u51 Z2824 51),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u1 Z817 1),(R (R (R Z1631 u24 24) u28 28) u64 64),(R u121 Z2939 121)⟩,⟨⟨(R u7 Z304 7),Z3980,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1025,Z1957,(R Z3233 u64 64)⟩,⟨⟨(R Z491 u90 90),Z4129,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1235,(R u101 Z2320 101),Z3452⟩,⟨Z679,Z1494,(R u51 Z2613 51),Z3663⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3902,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u26 Z875 26),(R u37 (R u1 Z1678 1) 37),(R u124 Z3098 124)⟩,⟨⟨(R u71 Z361 71),Z4004,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1075 u69 69),Z2086,(R u124 Z3303 124)⟩,⟨(R Z541 u107 107),(R (R (R u26 Z1309 26) u28 28) u30 30),Z2349,Z3515⟩,⟨(R u7 Z713 7),(R Z1547 u90 90),(R u101 Z2729 101),Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3924 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u51 Z924 51),(R (R (R u36 Z1842 36) u44 44) u52 52),Z3129⟩,⟨⟨(R u65 Z415 65),Z4049,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1123,Z2152,Z3339⟩,⟨Z585,Z1381,(R u48 Z2389 48),Z3569⟩,⟨(R u71 Z749 71),Z1565,(R u114 Z2797 114),Z3764⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z3952 u107 107),(R Z190 u100 100),(R Z190 u100 100)⟩,(R (R Z994 u28 28) u52 52),(R u101 Z1901 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u26 Z454 26),Z4077,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u71 Z1167 71),(R Z2195 u44 44),Z3412⟩,⟨(R Z625 u5 5),(R u124 Z1439 124),(R u121 Z2532 121),Z3614⟩,⟨(R u48 Z778 48),Z1588,(R (R u56 (R (R Z2880 u40 40) u52 52) 56) u64 64),Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3841,(R u1 Z10 1),(R u1 Z10 1)⟩,Z795,Z1594,(R u57 Z2919 57)⟩,⟨⟨Z267,Z3963,Z267,Z267⟩,Z1002,(R u37 Z1912 37),Z3199⟩,⟨⟨(R u26 Z460 26),(R Z4087 u107 107),(R u26 Z460 26),(R u26 Z460 26)⟩,(R u71 Z1175 71),(R u37 Z2285 37),Z3428⟩,⟨Z635,(R Z1468 u30 30),(R u114 Z2579 114),Z3619⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z840 65),Z1648,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z321 71),Z3986,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1046 u5 5),(R u101 (R u71 Z1988 71) 101),Z3246⟩,⟨⟨Z500,Z4139,Z500,Z500⟩,(R u57 Z1248 57),(R u48 Z2333 48),Z3477⟩,⟨Z697,Z1499,(R (R u51 Z2619 51) u52 52),Z3677⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3909,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u114 Z894 114),(R u36 Z1723 36),(R u124 (R Z3103 u123 123) 124)⟩,⟨⟨(R u71 Z368 71),Z4015,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1102 u24 24) u30 30),Z2117,Z3322⟩,⟨Z548,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2372,Z3525⟩,⟨(R u7 Z723 7),Z1553,(R u56 Z2755 56),Z3746⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3939,(R u36 Z157 36),(R u36 Z157 36)⟩,Z944,(R u37 Z1883 37),(R u121 Z3142 121)⟩,⟨⟨(R u65 Z427 65),Z4055,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1128,(R Z2164 u122 122),Z3375⟩,⟨Z594,(R Z1391 u123 123),(R u48 Z2439 48),Z3577⟩,⟨Z764,Z1572,(R u56 (R u51 Z2807 51) 56),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z806 u112 112),Z1600,(R u57 Z2923 57)⟩,⟨⟨Z285,Z3967,Z285,Z285⟩,Z1009,(R u101 Z1934 101),(R Z3206 u122 122)⟩,⟨⟨Z473,Z4101,Z473,Z473⟩,Z1219,Z2299,Z3436⟩,⟨Z652,(R Z1472 u30 30),(R (R u114 Z2589 114) u122 122),Z3641⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3895,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u65 Z853 65),Z1656,(R u57 Z3012 57)⟩,⟨⟨(R u71 Z331 71),(R Z3991 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1056,Z2064,(R Z3259 u123 123)⟩,⟨Z514,(R u121 Z1274 121),(R u48 Z2341 48),Z3495⟩,⟨Z701,Z1534,(R u37 Z2703 37),Z3708⟩⟩,⟨⟨⟨Z88,Z3914,Z88,Z88⟩,(R u114 Z906 114),Z1756,(R u57 Z3111 57)⟩,⟨⟨(R u1 Z389 1),Z4036,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1106,(R (R Z2140 u44 44) u58 58),Z3326⟩,⟨(R (R Z570 u28 28) u44 44),(R Z1363 u28 28),(R Z2376 u112 112),Z3531⟩,⟨(R u71 Z736 71),Z1557,(R u56 Z2768 56),Z3757⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3944,(R u36 Z161 36),(R u36 Z161 36)⟩,(R Z966 u115 115),(R u101 Z1890 101),(R u121 Z3150 121)⟩,⟨⟨Z441,Z4064,Z441,Z441⟩,(R u7 Z1148 7),(R Z2169 u122 122),Z3385⟩,⟨Z598,Z1426,(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3591⟩,⟨(R u48 Z771 48),Z1580,(R u56 (R u51 Z2813 51) 56),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z810 u112 112),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R u57 Z2927 57)⟩,⟨⟨Z291,(R Z3972 u107 107),Z291,Z291⟩,Z1021,(R u101 Z1939 101),Z3211⟩,⟨⟨Z484,(R Z4116 u107 107),Z484,Z484⟩,(R Z1231 u120 120),(R u101 Z2311 101),Z3445⟩,⟨(R Z675 u30 30),Z1487,(R u51 Z2607 51),Z3656⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3899,(R u1 Z45 1),(R u1 Z45 1)⟩,Z865,(R u37 (R u1 Z1666 1) 37),(R u124 Z3095 124)⟩,⟨⟨(R u7 Z336 7),Z4001,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1067,(R u57 Z2076 57),(R u124 Z3291 124)⟩,⟨Z522,(R u121 Z1280 121),(R u48 Z2345 48),Z3510⟩,⟨Z705,Z1541,(R u37 Z2716 37),Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3921,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z919,(R u51 (R u36 Z1773 36) 51),(R u57 Z3118 57)⟩,⟨⟨(R u1 Z398 1),Z4041,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1110,Z2145,Z3333⟩,⟨Z577,Z1368,(R u48 Z2383 48),Z3564⟩,⟨(R u71 Z745 71),Z1562,(R u114 Z2786 114),Z3761⟩⟩,⟨⟨⟨Z181,Z3949,Z181,Z181⟩,Z973,(R u101 Z1896 101),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u26 Z450 26),Z4069,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u71 Z1161 71),(R Z2191 u44 44),Z3395⟩,⟨Z609,(R u124 Z1430 124),(R u57 (R u51 Z2503 51) 57),Z3611⟩,⟨Z775,Z1584,Z2847,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3879,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u1 Z821 1),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R u121 Z2940 121)⟩,⟨⟨(R u7 Z314 7),Z3982,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1028,Z1958,(R Z3234 u64 64)⟩,⟨⟨Z493,Z4130,Z493,Z493⟩,(R u57 (R u26 Z1239 26) 57),Z2325,Z3456⟩,⟨Z680,Z1495,(R u51 Z2614 51),Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3905,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u26 Z878 26),(R u101 (R u65 Z1692 65) 101),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨(R u71 Z362 71),Z4006,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1076,(R u121 Z2096 121),(R (R Z3314 u112 112) u120 120)⟩,⟨(R Z544 u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2354,Z3519⟩,⟨(R u7 Z716 7),(R Z1548 u90 90),(R u101 Z2736 101),Z3721⟩⟩,⟨⟨⟨Z141,Z3935,Z141,Z141⟩,(R u51 Z926 51),(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z418 65),Z4050,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1124,Z2154,Z3341⟩,⟨Z587,Z1384,(R u48 Z2392 48),Z3570⟩,⟨(R u71 Z751 71),Z1566,(R u114 Z2798 114),Z3784⟩⟩,⟨⟨⟨Z261,Z3958,Z261,Z261⟩,(R (R (R Z995 u24 24) u28 28) u52 52),(R u101 (R Z1904 u69 69) 101),Z3186⟩,⟨⟨Z455,Z4078,Z455,Z455⟩,(R u71 Z1169 71),(R u124 Z2265 124),Z3415⟩,⟨Z626,(R u124 Z1440 124),(R u114 Z2568 114),Z3615⟩,⟨Z779,Z1589,(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,Z796,Z1595,(R u57 Z2920 57)⟩,⟨⟨(R Z269 u5 5),Z3964,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1003,(R u37 Z1913 37),Z3200⟩,⟨⟨Z462,(R Z4088 u107 107),Z462,Z462⟩,Z1209,(R u37 Z2290 37),Z3432⟩,⟨Z644,(R Z1469 u30 30),(R u114 Z2580 114),Z3620⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z843 65),Z1653,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u71 Z327 71),Z3988,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1049 u5 5),(R u101 (R u71 Z1999 71) 101),Z3251⟩,⟨⟨Z503,(R Z4145 u107 107),Z503,Z503⟩,(R u57 Z1251 57),Z2335,Z3488⟩,⟨Z698,Z1528,(R u51 Z2620 51),Z3701⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3910,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u114 Z897 114),(R u36 Z1727 36),Z3105⟩,⟨⟨(R u71 Z369 71),Z4016,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1103,Z2124,Z3323⟩,⟨Z551,Z1341,Z2373,Z3527⟩,⟨(R u7 Z725 7),Z1554,(R u56 Z2757 56),Z3752⟩⟩,⟨⟨⟨Z158,Z3940,Z158,Z158⟩,Z945,(R u37 Z1885 37),(R u121 Z3143 121)⟩,⟨⟨(R u65 Z431 65),Z4056,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u7 Z1143 7),(R Z2166 u122 122),Z3380⟩,⟨Z595,(R Z1392 u123 123),(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64),Z3578⟩,⟨(R u48 Z765 48),Z1577,(R u56 Z2808 56),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3870,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z807 u112 112),Z1603,(R u57 Z2924 57)⟩,⟨⟨Z287,Z3969,Z287,Z287⟩,Z1017,(R u101 Z1936 101),(R Z3207 u122 122)⟩,⟨⟨Z477,Z4102,Z477,Z477⟩,Z1220,(R u101 Z2304 101),Z3437⟩,⟨Z653,Z1474,(R (R u114 Z2591 114) u122 122),Z3652⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3896,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u65 Z856 65),Z1657,(R u57 (R u51 Z3013 51) 57)⟩,⟨⟨(R u71 Z332 71),Z3997,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1058,(R u57 Z2067 57),(R Z3260 u123 123)⟩,⟨Z515,(R u121 Z1276 121),(R u48 Z2342 48),Z3496⟩,⟨Z702,Z1535,(R u37 Z2710 37),Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3918,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u114 Z909 114),(R u114 Z1757 114),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z392 1),Z4037,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1107,(R (R Z2141 u44 44) u58 58),Z3327⟩,⟨(R (R Z571 u28 28) u44 44),(R Z1364 u28 28),(R Z2377 u112 112),Z3534⟩,⟨(R u71 Z739 71),Z1558,(R u56 Z2769 56),Z3758⟩⟩,⟨⟨⟨Z162,Z3945,Z162,Z162⟩,(R Z968 u115 115),(R u101 Z1891 101),Z3158⟩,⟨⟨(R u26 Z443 26),Z4065,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u7 Z1149 7),Z2187,Z3386⟩,⟨Z599,(R u124 Z1427 124),(R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64),Z3596⟩,⟨Z772,Z1581,(R u56 Z2815 56),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3876,(R u65 Z26 65),(R u65 Z26 65)⟩,Z811,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z2928 57)⟩,⟨⟨Z293,Z3978,Z293,Z293⟩,Z1022,(R u101 Z1940 101),Z3231⟩,⟨⟨(R Z487 u90 90),(R Z4117 u107 107),(R Z487 u90 90),(R Z487 u90 90)⟩,(R Z1232 u120 120),(R u101 Z2313 101),Z3446⟩,⟨(R Z677 u30 30),Z1490,(R u51 Z2611 51),Z3658⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3900,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u26 Z866 26),(R u37 (R u1 Z1672 1) 37),(R u124 Z3096 124)⟩,⟨⟨(R u7 Z339 7),Z4002,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1072 u69 69),(R u57 Z2080 57),Z3294⟩,⟨Z525,(R Z1282 u90 90),Z2346,Z3512⟩,⟨(R u7 Z707 7),Z1542,(R u37 Z2719 37),Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3922,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u51 Z921 51),(R u36 Z1822 36),(R u57 Z3123 57)⟩,⟨⟨(R u1 Z405 1),(R Z4042 u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,Z1112,Z2148,Z3335⟩,⟨Z579,Z1375,(R u48 Z2385 48),Z3566⟩,⟨(R u71 Z746 71),Z1563,Z2788,Z3762⟩⟩,⟨⟨⟨Z184,Z3950,Z184,Z184⟩,(R (R Z991 u24 24) u28 28),(R u101 Z1898 101),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u26 Z452 26),Z4070,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u71 Z1163 71),(R Z2193 u44 44),Z3401⟩,⟨(R Z620 u5 5),Z1437,(R u121 (R u114 Z2519 114) 121),Z3612⟩,⟨(R u48 Z776 48),Z1585,(R (R Z2855 u115 115) u120 120),Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3880,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u1 Z823 1),Z1635,(R u121 Z2941 121)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3983,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1030,(R u37 (R u7 Z1971 7) 37),(R Z3235 u64 64)⟩,⟨⟨Z496,Z4131,Z496,Z496⟩,(R u57 (R u26 Z1242 26) 57),Z2329,Z3458⟩,⟨Z682,Z1496,(R (R u51 Z2615 51) u52 52),Z3666⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3906,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u26 Z881 26),(R u101 (R u65 Z1703 65) 101),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨(R u71 Z365 71),Z4007,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1097 u24 24) u30 30),(R u121 Z2100 121),Z3317⟩,⟨(R Z545 u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2361,Z3521⟩,⟨(R u7 Z719 7),(R Z1549 u90 90),(R u101 Z2742 101),Z3722⟩⟩,⟨⟨⟨Z152,Z3936,Z152,Z152⟩,Z928,(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),(R u121 Z3136 121)⟩,⟨⟨(R u65 Z421 65),Z4051,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1125,Z2156,Z3353⟩,⟨Z590,Z1388,Z2408,Z3572⟩,⟨Z758,Z1568,Z2799,Z3786⟩⟩,⟨⟨⟨Z263,Z3959,Z263,Z263⟩,(R (R (R Z996 u24 24) u28 28) u52 52),Z1905,Z3188⟩,⟨⟨(R u26 Z456 26),Z4082,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u71 Z1171 71),(R (R (R Z2271 u100 100) u107 107) u112 112),Z3424⟩,⟨Z628,(R Z1441 u90 90),(R u114 Z2570 114),Z3616⟩,⟨Z785,Z1590,(R (R u56 (R (R Z2883 u24 24) u40 40) 56) u64 64),Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
