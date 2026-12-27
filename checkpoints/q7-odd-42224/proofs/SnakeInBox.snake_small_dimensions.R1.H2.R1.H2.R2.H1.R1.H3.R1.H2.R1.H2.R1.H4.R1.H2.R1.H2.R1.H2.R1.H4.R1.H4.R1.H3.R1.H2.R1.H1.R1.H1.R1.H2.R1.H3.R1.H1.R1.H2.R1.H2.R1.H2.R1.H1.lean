import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2467192 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 139650191573046) (lf 286739) (lf 286739)) (lf 1044936279962468488) (lf 14765670596) (lf 2056403)) (node (lf 5435957257) (lf 132503030800529) (lf 16980353181) (lf 572022031244836926)) (node (lf 119309428007049) (lf 106115691372703) (lf 9076870068535266164902) (lf 3309867)) (node (lf 2214797329) (lf 1486246157188972620) (lf 132507057823917) (lf 85772107743256))) (node (node (node (lf 1122439) (lf 15436636262) (lf 1122439) (lf 1122439)) (lf 1062952877763674252) (lf 9076798002144061571222) (lf 7986667575)) (node (lf 1204243) (lf 105015642742935) (lf 1144036915261587614) (lf 141304291885248)) (node (lf 119857371906203) (lf 106115691421873) (lf 7584161865) (lf 3260747)) (node (lf 352291) (lf 7315497029) (lf 69826572574767) (lf 11544002588))) (node (node (node (lf 684626317392527492) (lf 15435874383) (lf 684626317392527492) (lf 684626317392527492)) (lf 11745452199) (lf 14564376728) (lf 1007707)) (node (lf 30238247673875) (lf 8254906395) (lf 13060772241828668530722) (lf 3326217)) (node (lf 2214846487) (lf 9445602263833815416992) (lf 7315742763) (lf 3342687)) (node (lf 30239724216359) (lf 1712335) (lf 1974385) (lf 13087604776))) (node (node (node (lf 385041) (lf 139653278580836) (lf 385041) (lf 385041)) (lf 11216124835161333678120) (lf 16846119067) (lf 139105067180253)) (node (lf 6715326495144419672198) (lf 4362592303) (lf 1062977070778040516) (lf 3195163)) (node (lf 12819095703) (lf 1468220762757857351) (lf 68726792478821) (lf 10201653272)) (node (lf 6715398561535624495238) (lf 1728595) (lf 9445818464107210014896) (lf 14362706006)))) (node (node (node (node (lf 1335429) (lf 13893107776) (lf 1335429) (lf 1335429)) (lf 1342130966160039970) (lf 47834326425623) (lf 1728691)) (node (lf 2951695242168969035784) (lf 8855301943827497287824) (lf 6376087639) (lf 140204578693311)) (node (lf 972878684850667656) (lf 140200551833775) (lf 7047274597) (lf 3326257)) (node (lf 88521357631641) (lf 1925325) (lf 139104127590605) (lf 105563317338136))) (node (node (node (lf 1122313) (lf 647240) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 1777753) (lf 16577781975)) (node (lf 1812127763) (lf 9076653869361651925158) (lf 6241787937) (lf 3187075)) (node (lf 51129505521691) (lf 141300197744817) (lf 132506789404901) (lf 3195219)) (node (lf 11476983971) (lf 15906513101) (lf 110621361578709332567638062) (lf 10469572636))) (node (node (node (lf 147339658625037) (lf 16912449615) (lf 147339658625037) (lf 147339658625037)) (lf 16040452263) (lf 6241869851) (lf 17114816747)) (node (lf 47832447049751) (lf 67074370387994) (lf 15772475619) (lf 3244303)) (node (lf 4228112411) (lf 1859779) (lf 7181459499) (lf 3178861)) (node (lf 56628540203047) (lf 1712209) (lf 62129722499121) (lf 117659019165736))) (node (node (node (lf 1433745) (lf 138554572243056) (lf 1433745) (lf 1433745)) (lf 106114751783085) (lf 6241869853) (lf 1153060609606910172)) (node (lf 1253401) (lf 35738356211743) (lf 129757943210180) (lf 3178785)) (node (lf 1318945) (lf 1035941177349128326) (lf 68726792429645) (lf 12214919222)) (node (lf 3288670247) (lf 1522266157846519826) (lf 9445818463007429755056) (lf 16912842876)))) (node (node (node (node (lf 1335443) (lf 131954281152576) (lf 1335443) (lf 1335443)) (lf 95669055742114) (lf 4353827965996922093590) (lf 974951)) (node (lf 14026940557) (lf 1499191) (lf 8523603999) (lf 9445881521099197104318)) (node (lf 6107144219) (lf 1144019320927797406) (lf 62129454243913) (lf 3227973)) (node (lf 106113677893785) (lf 1925315) (lf 8855504637150434525356) (lf 13892780056))) (node (node (node (lf 40134926082057) (lf 15435874376) (lf 40134926082057) (lf 40134926082057)) (lf 4228243499) (lf 5973401673) (lf 8523849851)) (node (lf 12013756563) (lf 9076653868811560468630) (lf 51682952740896) (lf 3260675)) (node (lf 88521223397517) (lf 141300197695665) (lf 131957033582820) (lf 3178845)) (node (lf 1017911383730471075) (lf 15906611405) (lf 140203907735783) (lf 125354795368476))) (node (node (node (lf 112711552868493) (lf 125358687682646) (lf 112711552868493) (lf 112711552868493)) (lf 35737416622121) (lf 14967087323) (lf 68727732019293)) (node (lf 100615582834835) (lf 139101174472877) (lf 1876069) (lf 3178773)) (node (lf 3468267126628559306774) (lf 1459221259950293061) (lf 16040943843) (lf 3211631)) (node (lf 100616656707747) (lf 7583965257) (lf 508966138500743216) (lf 138549740404776))) (node (node (lf 1433759) (lf 106114751766697) (lf 8389369885) (lf 1153060608667254972)) (node (lf 18143619768329) (lf 4228309039) (lf 4353927054535982596134) (lf 3309861)) (node (lf 2214846489) (lf 44535120437257) (lf 132507057873125) (lf 1105999)) (node (lf 97318121824393) (lf 14698602707) (lf 1007699) (lf 12214403126)))) (node (node (node (node (lf 9463472261) (lf 1597519) (lf 9463472261) (lf 9463472261)) (lf 130304007577741) (lf 122609976631495) (lf 8523800663)) (node (lf 11879587985) (lf 64874877337622) (lf 140202699612319) (lf 141304359002305)) (node (lf 120407194837147) (lf 4362584096) (lf 57731273269289) (lf 3342663)) (node (lf 864779649745649808) (lf 5436448837) (lf 69826572574827) (lf 131951596797976))) (node (node (node (lf 84122371432581) (lf 14362001487) (lf 84122371432581) (lf 84122371432581)) (lf 7449600047) (lf 5973286937) (lf 8523833451)) (node (lf 237587) (lf 106115288604825) (lf 7181475939) (lf 3350935)) (node (lf 8117414157133615939724) (lf 9445602264933595545776) (lf 1925227) (lf 3211615)) (node (lf 160535408869410) (lf 663631) (lf 140203773452463) (lf 139648446742556))) (node (node (node (lf 918820095555379332) (lf 139652339056726) (lf 918820095555379332) (lf 918820095555379332)) (lf 62126769446953) (lf 14967070931) (lf 8389492828)) (node (lf 118209782161559) (lf 138551351550124) (lf 486445941139456068) (lf 3211543)) (node (lf 14966595743) (lf 15369543813) (lf 9224444023324234498218) (lf 3342703)) (node (lf 127005875314855) (lf 101553901283135817486237712) (lf 141303419314385) (lf 1597612))) (node (node (lf 1187857) (lf 132504104607917) (lf 14832853149) (lf 572024230805094494)) (node (lf 119307817394327) (lf 8523341855) (lf 9076870068535266394310) (lf 3309863)) (node (lf 35736342732817) (lf 3837319128084159971336) (lf 130307900350637) (lf 15436144742)) (node (lf 128104984289417) (lf 14832836805) (lf 2023651) (lf 125356540198966))))) (node (node (node (node (node (lf 17314365458) (lf 13087801408) (lf 17314365458) (lf 17314365458)) (lf 8560118009301034123400) (lf 14765719748) (lf 2056371)) (node (lf 3288604689) (lf 132504104607889) (lf 139103053652125) (lf 141304358985951)) (node (lf 828750302635278472) (lf 140200686117047) (lf 9076870067985174806694) (lf 3178801)) (node (lf 4362346521) (lf 1695949) (lf 139104396091597) (lf 92369177608216))) (node (node (node (lf 1237127) (lf 16107724912) (lf 1237127) (lf 1237127)) (lf 1062952877965025420) (lf 9076770979996205891734) (lf 17114783975)) (node (lf 188435) (lf 135802505322663) (lf 6376104017) (lf 141304291786944)) (node (lf 119857371898002) (lf 141300197744829) (lf 7584161833) (lf 3293515)) (node (lf 811043) (lf 7315628109) (lf 69826438324327) (lf 100066027552796))) (node (node (node (lf 756683911430455428) (lf 15436734566) (lf 756683911430455428) (lf 756683911430455428)) (lf 12819226795) (lf 1794139) (lf 17114833147)) (node (lf 30238650343447) (lf 4161093658) (lf 15504023779) (lf 3244301)) (node (lf 4228128799) (lf 1614019) (lf 7449960547) (lf 3228003)) (node (lf 56628003282983) (lf 1695943) (lf 62129856946257) (lf 11274879016))) (node (node (node (lf 1216014783430770704) (lf 131956831289446) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 11216124826914795094032) (lf 9224371956933029675162) (lf 141304224653501)) (node (lf 7895918115861830975622) (lf 4362592287) (lf 129757943210210) (lf 3244315)) (node (lf 14966579351) (lf 1468229558850879559) (lf 68727060930661) (lf 10470088732)) (node (lf 8486285992611741450374) (lf 6107619411) (lf 8892402629997261095088) (lf 15302230116)))) (node (node (node (node (lf 1597573) (lf 117660629778496) (lf 1597573) (lf 1597573)) (lf 96218878664867) (lf 52232641372183) (lf 1126035161941164210)) (node (lf 9731940489) (lf 12282388643) (lf 8523604059) (lf 9445881521099734106334)) (node (lf 972878685320454280) (lf 140200551833759) (lf 57731273498697) (lf 3350935)) (node (lf 106113677910173) (lf 1794255) (lf 139104127590573) (lf 13087473688))) (node (node (node (lf 22541666230281) (lf 1695816) (lf 22541666230281) (lf 22541666230281)) (lf 4228259887) (lf 5973401673) (lf 16577781943)) (node (lf 5570224147) (lf 9076653869361651925142) (lf 51683221241936) (lf 3195139)) (node (lf 6241361947) (lf 141300197744801) (lf 128108608659625) (lf 3227987)) (node (lf 12013854883) (lf 14832738501) (lf 110621361574202983892762670) (lf 10469629980))) (node (node (node (lf 86321394720901) (lf 16913129596) (lf 86321394720901) (lf 86321394720901)) (lf 16040583343) (lf 8255168603) (lf 17114816731)) (node (lf 10256632915856673923090) (lf 8187625498) (lf 15504007331) (lf 3260687)) (node (lf 4228112407) (lf 1613893) (lf 4501501009324950700074) (lf 3195245)) (node (lf 10846928735012546469922) (lf 5436448841) (lf 508967238281003088) (lf 125355600674856))) (node (node (node (lf 1695889) (lf 139654083887216) (lf 1695889) (lf 1695889)) (lf 106114751783081) (lf 68725718605853) (lf 1153060609606910140)) (node (lf 2214797335) (lf 69823350956087) (lf 1892455) (lf 3244321)) (node (lf 35736342749213) (lf 8486466157489704943750) (lf 13429734148749317144652) (lf 12886007872)) (node (lf 2751782921) (lf 1761491) (lf 1007735) (lf 17047060606)))) (node (node (node (node (lf 1597587) (lf 138551351017536) (lf 1597587) (lf 1597587)) (lf 128654538801323) (lf 4353854988144777674774) (lf 974935)) (node (lf 10805715081) (lf 34638307581975) (lf 69825364451415) (lf 9445881518900173848766)) (node (lf 6107127827) (lf 1581121) (lf 62129454243881) (lf 3342661)) (node (lf 106113677893777) (lf 1925339) (lf 9298240007368015970476) (lf 117657945423896))) (node (node (node (lf 1188972293469110281) (lf 16107044936) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 7449468971) (lf 48934106505241) (lf 8389615723)) (node (lf 14161240211) (lf 106115288719529) (lf 50583441113120) (lf 3285391)) (node (lf 121506840682637) (lf 141300197695649) (lf 128108541542568) (lf 3195229)) (node (lf 335907) (lf 14832738445) (lf 132507192058031) (lf 126454307012636))) (node (node (node (lf 95118293049477) (lf 126458199326806) (lf 95118293049477) (lf 95118293049477)) (lf 62125695688745) (lf 14832853203) (lf 68727664902236)) (node (lf 118207768879251) (lf 139101174472861) (lf 7315693667) (lf 3227925)) (node (lf 10805829787) (lf 178127595208773) (lf 16040943787) (lf 3244399)) (node (lf 127004935774371) (lf 5436416017) (lf 141303419363565) (lf 139649252048936))) (node (node (lf 1695903) (lf 97318390276241) (lf 68725718491165) (lf 2089087)) (node (lf 2214797321) (lf 4228309023) (lf 4353900032388126785574) (lf 3326245)) (node (lf 4362346527) (lf 3837319128084159971396) (lf 139104396091627) (lf 1695879)) (node (lf 101716168335497) (lf 14430134419) (lf 811091) (lf 12214460470)))) (node (node (node (node (lf 13221568645) (lf 1695939) (lf 13221568645) (lf 13221568645)) (lf 846773498580123788) (lf 122609976533143) (lf 8523800631)) (node (lf 14027071633) (lf 105015777091763) (lf 140202699579551) (lf 141304358904001)) (node (lf 120407060603027) (lf 35738289045536) (lf 7584161893) (lf 3162443)) (node (lf 864779649745617040) (lf 6241787981) (lf 62129856929839) (lf 138548666662936))) (node (node (node (lf 92918464454789) (lf 14362992726) (lf 92918464454789) (lf 92918464454789)) (lf 11879702699) (lf 729113) (lf 8523833435)) (node (lf 237593) (lf 105565532897432) (lf 6778806307) (lf 3178761)) (node (lf 990895282651873420) (lf 9445602264933595545760) (lf 7449976939) (lf 3244383)) (node (lf 1368103) (lf 647239) (lf 8855513644349823500462) (lf 11544100904))) (node (node (node (lf 918828891648401540) (lf 126459138850916) (lf 918828891648401540) (lf 918828891648401540)) (lf 62125695639569) (lf 16846151899) (lf 141304224768237)) (node (lf 100615985488019) (lf 138551150084252) (lf 130307766132963) (lf 3227927)) (node (lf 10671579287) (lf 1026932878448541828) (lf 1941613) (lf 3252619)) (node (lf 100617059360931) (lf 132505178579089) (lf 141303419314353) (lf 1409096))) (node (node (lf 3288473613) (lf 132503030833297) (lf 139103053766813) (lf 572024230805094462)) (node (lf 119307280507017) (lf 69823216672815) (lf 9076870068535266394278) (lf 3326247)) (node (lf 2214830097) (lf 3837319128084159954952) (lf 139104127639725) (lf 16107233392)) (node (lf 828759099802173576) (lf 120960776290500) (lf 2023635) (lf 126456051843126))))) (node (node (node (node (node (lf 1106053) (lf 12885491776) (lf 1106053) (lf 1106053)) (lf 1044936280432255112) (lf 1761367) (lf 1859795)) (node (lf 5436088337) (lf 8855234388183685070992) (lf 1135028616763637916) (lf 141304358887615)) (node (lf 972865490711134344) (lf 140200686117039) (lf 1908841) (lf 3244337)) (node (lf 4362346513) (lf 1679555) (lf 139104396091565) (lf 11543969816))) (node (node (node (lf 1368199) (lf 16913031292) (lf 1368199) (lf 1368199)) (lf 1433647) (lf 9076798002144061472918) (lf 17114783959)) (node (lf 221203) (lf 135801968320663) (lf 6376103969) (lf 141304157569216)) (node (lf 1286173) (lf 106115691389089) (lf 62129453998121) (lf 3342667)) (node (lf 2886000675) (lf 14027432133) (lf 69826438291503) (lf 105563585773596))) (node (node (node (lf 1155085) (lf 16107044943) (lf 1155085) (lf 1155085)) (lf 16040452267) (lf 6376104027) (lf 16980599019)) (node (lf 47832447000599) (lf 8187789354) (lf 15772459235) (lf 3162383)) (node (lf 6375612447) (lf 1630403) (lf 8255299691) (lf 3309923)) (node (lf 56628540153895) (lf 1827023) (lf 62129856946225) (lf 11274936360))) (node (node (node (lf 1187975) (lf 138553901154406) (lf 1187975) (lf 1187975)) (lf 11216124835161333678096) (lf 1810525) (lf 141304224522429)) (node (lf 7896026205551489900678) (lf 8523358271) (lf 127558718603460) (lf 3277083)) (node (lf 14966841503) (lf 1468229559387799623) (lf 62129722662989) (lf 11275395112)) (node (lf 8486322024707295297670) (lf 5839151123) (lf 9445818464107209818288) (lf 15436447846)))) (node (node (node (node (lf 1204359) (lf 125357211287616) (lf 1204359) (lf 1204359)) (lf 129204361732267) (lf 4353854988144777773126) (lf 2023543)) (node (lf 10805715085) (lf 12282388627) (lf 8523604055) (lf 9445881521099734106302)) (node (lf 1269787) (lf 864796144030826654) (lf 57731273498665) (lf 3178821)) (node (lf 106113677910169) (lf 1925327) (lf 130307497500845) (lf 10201137176))) (node (node (node (lf 40133852274697) (lf 14362001480) (lf 40133852274697) (lf 40133852274697)) (lf 7449485359) (lf 729175) (lf 16577650871)) (node (lf 10403111059) (lf 9076626847213796245654) (lf 51683221241888) (lf 3227907)) (node (lf 6241394717) (lf 141300197728433) (lf 132506789404841) (lf 3277139)) (node (lf 12013887651) (lf 15906480325) (lf 132507192090855) (lf 13892812828))) (node (node (node (lf 95117487743109) (lf 17046683727) (lf 95117487743109) (lf 95117487743109)) (lf 8781505959783715651750) (lf 6376087579) (lf 1144052860663447770)) (node (lf 10256777031044749778962) (lf 67074370387994) (lf 15772442787) (lf 3293455)) (node (lf 6375596055) (lf 55530505183301) (lf 16040960235) (lf 3244397)) (node (lf 10847144907794660253730) (lf 7583965261) (lf 508967238281003056) (lf 126455112319016))) (node (node (node (lf 1302663) (lf 139654889193596) (lf 1302663) (lf 1302663)) (lf 132503030849705) (lf 8389369933) (lf 1153060609606779068)) (node (lf 1677910025) (lf 69823350956079) (lf 61029808136231) (lf 3178789)) (node (lf 2214846493) (lf 44535120453701) (lf 13429788193594314408012) (lf 1597575)) (node (lf 3288670217) (lf 1794259) (lf 974947) (lf 105565330604086)))) (node (node (node (node (lf 1597603) (lf 139650862661696) (lf 1597603) (lf 1597603)) (lf 128654538793122) (lf 122610110881991) (lf 974903)) (node (lf 11879456905) (lf 64875347238950) (lf 105785658223678075989245982) (lf 9408965512754617893054)) (node (lf 10404368998033204142098) (lf 35738356162593) (lf 7047274569) (lf 3211591)) (node (lf 106113677861009) (lf 1053962173398220994) (lf 1957999) (lf 125354526933016))) (node (node (node (lf 1188989885655154697) (lf 16912449608) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 4228243495) (lf 5973401625) (lf 8389615707)) (node (lf 945853788618670227) (lf 106115288719513) (lf 1859683) (lf 3293443)) (node (lf 846764701413228684) (lf 141300197630113) (lf 131957033582760) (lf 3244381)) (node (lf 827427) (lf 15906480269) (lf 140203907735727) (lf 131951865233436))) (node (node (node (lf 112710479093893) (lf 131955757547606) (lf 112710479093893) (lf 112710479093893)) (lf 62126769446959) (lf 16846135515) (lf 8389607532)) (node (lf 100615985504407) (lf 139100905906333) (lf 7315726437) (lf 3326229)) (node (lf 10805829783) (lf 15369609413) (lf 15772442795) (lf 3285391)) (node (lf 100617059377319) (lf 62127843385361) (lf 141303419363505) (lf 12215222326))) (node (node (lf 1695919) (lf 132503030833321) (lf 12839492372788972978204) (lf 69827243663423)) (node (lf 396334361072549896) (lf 8523341879) (lf 4353927054535982366758) (lf 3211559)) (node (lf 35736342732825) (lf 3837283095438648967176) (lf 132507057873069) (lf 14362402902)) (node (lf 128105521160359) (lf 14564352197) (lf 67078128943186) (lf 13893025846)))) (node (node (node (node (lf 13221601413) (lf 14362894422) (lf 13221601413) (lf 13221601413)) (lf 1062952877965025450) (lf 9076798002144061571270) (lf 7986798679)) (node (lf 14027202705) (lf 101717107957911) (lf 1004422578034032798) (lf 141304224686273)) (node (lf 120407194820755) (lf 4362469408) (lf 7047258185) (lf 3195211)) (node (lf 1335331) (lf 7315529805) (lf 69826572574823) (lf 139648178307096))) (node (node (node (lf 92919001325701) (lf 15301640271) (lf 92919001325701) (lf 92919001325701)) (lf 12819243183) (lf 5973286937) (lf 1040507)) (node (lf 151734483877906) (lf 101717040758936) (lf 7181492323) (lf 3211529)) (node (lf 990895282853224588) (lf 9445602264933595480224) (lf 7315742819) (lf 3277151)) (node (lf 30239321546787) (lf 778319) (lf 9372026984762365821102) (lf 100066832859176))) (node (node (node (lf 918828892453732493) (lf 131956697071716) (lf 918828892453732493) (lf 918828892453732493)) (lf 62126769446929) (lf 14967070875) (lf 141304224768221)) (node (lf 118209782145171) (lf 1564735) (lf 130307497681093) (lf 3277079)) (node (lf 12819095707) (lf 1630279) (lf 62129722712165) (lf 3187075)) (node (lf 127005875298467) (lf 131955422773452) (lf 132506789224625) (lf 1409103))) (node (node (lf 2214731785) (lf 106114751733905) (lf 16980353229) (lf 572024230804963390)) (node (lf 119307817394313) (lf 69823216672799) (lf 8781695141208057757862) (lf 3195179)) (node (lf 4362346525) (lf 876621) (lf 139104396091621) (lf 16912539772)) (node (lf 1044936280432255142) (lf 14765719762) (lf 2023603) (lf 131953610063926))))) (node (node (node (node (node (lf 1204357) (lf 12885549120) (lf 1204357) (lf 1204357)) (lf 1400875) (lf 52232641470487) (lf 1859763)) (node (lf 5436219409) (lf 8855301943827497320592) (lf 1826911) (lf 140204578824383)) (node (lf 972878685320454294) (lf 140200686117023) (lf 62129454243941) (lf 3309873)) (node (lf 87045020344130017658339344) (lf 1794253) (lf 132507057627309) (lf 100065759117336))) (node (node (node (lf 1630343) (lf 17047249022) (lf 1630343) (lf 1630343)) (lf 3288719403) (lf 9076798001593970114710) (lf 17114783927)) (node (lf 679955) (lf 7010591510958326464662) (lf 6376005665) (lf 3162371)) (node (lf 2214830107) (lf 106115691323553) (lf 7047028777) (lf 3178833)) (node (lf 6644097059) (lf 14832771277) (lf 110620845065368920025317422) (lf 13087506460))) (node (node (node (lf 147339658526733) (lf 16107823216) (lf 147339658526733) (lf 147339658526733)) (lf 12819226791) (lf 6241869907) (lf 16980599003)) (node (lf 47832446984211) (lf 8187789338) (lf 15369789603) (lf 3211535)) (node (lf 2080595991) (lf 1728707) (lf 7449960491) (lf 3342691)) (node (lf 56628540137507) (lf 1958095) (lf 62129856716849) (lf 13892911144))) (node (node (node (lf 1302673) (lf 139653412798566) (lf 1302673) (lf 1302673)) (lf 97318524526761) (lf 8389369947) (lf 139104127525053)) (node (lf 7896026205551422750854) (lf 35738356211759) (lf 129757741859012) (lf 3326235)) (node (lf 8191210140627843104918) (lf 963883583311200390) (lf 68727060930637) (lf 1409159)) (node (lf 1384489) (lf 6107586579) (lf 9445818464106941382832) (lf 16107536496)))) (node (node (node (node (lf 1335431) (lf 126456722931776) (lf 1335431) (lf 1335431)) (lf 129204227498147) (lf 4353854988144777773078) (lf 1040503)) (node (lf 11879456909) (lf 100067571941522) (lf 6376054815) (lf 9445881521099733975230)) (node (lf 1946378259) (lf 1144019871287591070) (lf 7584161895) (lf 3195205)) (node (lf 88521223381137) (lf 1794243) (lf 139104127393965) (lf 10201194520))) (node (node (node (lf 40134926016521) (lf 15301640264) (lf 40134926016521) (lf 40134926016521)) (lf 3154468903) (lf 5973401625) (lf 2056315)) (node (lf 12013723795) (lf 9076653869361651826838) (lf 51683221176352) (lf 3252619)) (node (lf 414348759850500108) (lf 141300197728417) (lf 132506789388457) (lf 3342675)) (node (lf 15235113123) (lf 13758931085) (lf 140203907735787) (lf 117658213859356))) (node (node (node (lf 95118293082253) (lf 17047347326) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 4501428942933745877018) (lf 2072701)) (node (lf 10256777044239291965458) (lf 106115557073053) (lf 8634112179769926238370) (lf 3326223)) (node (lf 6375858207) (lf 178125984563269) (lf 15906726059) (lf 3309933)) (node (lf 10847144912193109418018) (lf 5436448785) (lf 508967238012370992) (lf 131952670539816))) (node (node (lf 1433735) (lf 132504104607919) (lf 6241755165) (lf 1139548160517701820)) (node (lf 5972893719) (lf 69823350956063) (lf 4353927054535982596166) (lf 3227941)) (node (lf 35736342749209) (lf 40136939708425) (lf 13429788191944845590604) (lf 1105992)) (node (lf 468400752277372936) (lf 1728659) (lf 1007715) (lf 13087719478)))) (node (node (node (node (lf 873787397950718084) (lf 1597512) (lf 873787397950718084) (lf 873787397950718084)) (lf 130304812884139) (lf 119311441649815) (lf 8523800679)) (node (lf 14026940553) (lf 64875347238934) (lf 140202699612375) (lf 141304359002353)) (node (lf 87421711769747) (lf 4362584112) (lf 7047274537) (lf 3227975)) (node (lf 725166411895472272) (lf 1679437) (lf 62129856929895) (lf 126454038577176))) (node (node (node (lf 1188989886728896521) (lf 17046683720) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 7449468967) (lf 729161) (lf 1024123)) (node (lf 204819) (lf 101717107875993) (lf 6913040483) (lf 3326211)) (node (lf 990895282853224602) (lf 7121298999747529801888) (lf 131957033566376) (lf 3342685)) (node (lf 827433) (lf 1695823) (lf 140203773485287) (lf 138548935098396))) (node (node (node (lf 112711552966797) (lf 138552827412566) (lf 112711552966797) (lf 112711552966797)) (lf 35737416572945) (lf 14832853147) (lf 8389607516)) (node (lf 118208171548823) (lf 105565801250972) (lf 7315693637) (lf 3162391)) (node (lf 12819112095) (lf 13758931077) (lf 16846250155) (lf 3309935)) (node (lf 127005338443943) (lf 7583965201) (lf 141303419347177) (lf 12886310976))) (node (node (lf 927837191354318982) (lf 106114751766673) (lf 16980353243) (lf 69826438225983)) (node (lf 88520954929289) (lf 8523341871) (lf 4353927053985891008550) (lf 3227943)) (node (lf 2214830105) (lf 3837319124235667931144) (lf 139104127639781) (lf 15301927012)) (node (lf 128104447402121) (lf 14832787653) (lf 2056439) (lf 117659958689846)))) (node (node (node (node (lf 107761535877253) (lf 15302418532) (lf 107761535877253) (lf 107761535877253)) (lf 1062946280693907596) (lf 8191327264458147414166) (lf 7986798647)) (node (lf 7674638256168252833928) (lf 100617327796375) (lf 1144036915530023070) (lf 141304291885296)) (node (lf 86871888846994) (lf 106115691421881) (lf 7047258153) (lf 3244363)) (node (lf 319523) (lf 6241755205) (lf 62129856897071) (lf 92369446043676))) (node (node (node (lf 92919001391241) (lf 15302516836) (lf 92919001391241) (lf 92919001391241)) (lf 16040468655) (lf 14564384921) (lf 1007723)) (node (lf 1237015) (lf 105565532782744) (lf 6913024035) (lf 3227913)) (node (lf 2214846491) (lf 9445602264933327044768) (lf 8255283307) (lf 3318163)) (node (lf 56627600613411) (lf 909391) (lf 9372022478413690945710) (lf 105564391079976))) (node (node (node (lf 253969) (lf 138553766936676) (lf 253969) (lf 253969)) (lf 11215908654132681310224) (lf 14698569883) (lf 141304224768189)) (node (lf 118209782210711) (lf 4362592311) (lf 130307766132933) (lf 3326231)) (node (lf 14966579355) (lf 56630687899719) (lf 68727060930667) (lf 3219847)) (node (lf 127005875364007) (lf 114912791199888) (lf 9445818464107210014928) (lf 1695916))) (node (node (lf 3288473609) (lf 132504104607913) (lf 14832738461) (lf 572024230268092478)) (node (lf 119309428072601) (lf 106115691372719) (lf 9076843046387410583718) (lf 3244331)) (node (lf 35736342700049) (lf 876635) (lf 132507057823949) (lf 17046757502)) (node (lf 1044931881915957384) (lf 14497235140) (lf 2056419) (lf 138550679928886))))))
set_option maxRecDepth 524288 in
private def p2467192 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27dc14b49ff890e12aa4fec69b0b6217824fdc4c30c52140a374c063030e1b143ae86e893f3160427444258b6e1a3220fc41f0bf610924fbc0bf020d27d6354870c8d971d5436549f387ae096c2e749f1857a0cda4b7c60f12dd27be0db87e293db184c30a87f693d7161c2f249e982d20cf24f3c2b90681223616e888c93cb1194479490385560aa406a890293c7143c290883088a7114c228841c92d3183c4b449e185ba02fc15749df86020bfc03b49dd878e0f143fa87c710861a4416e887c93b7180434548a99152149c28a87cc915322a43e149d98eca149c3b748dd84fa23724ebc309061601da349c03f013d1a4634985f70d2127561e885d093a7075c2dc84fa93a318c432b49cf898627024e6c4c3098a16fa4e5c3e3091210324e4c6310cf9271e027818f027927163ae86a700051c463ad8710938708a42e646bf8eb61afa4e0c6230b6213e24dfc6230996182a4dec5830cd123a615988e89377108c21283f1093d26e61388338936f0ecc02c49b5890226ce200840307d611024d8c637135f11c432b47258e4a0e024d6c55b0cdd26ae24083fc83e70aac0f982b0935311dc23149a787a60de2470c2ad0556091c47049a58c0a140a4d1c60907fd268600d8040933f17dc154499d897a12fc4444995805226524cdc0c30182224a4ccc3d106f5265e2438426932b06ec0f74993818a262e310829692af0d7c279490b84ee09a403b48ff88160de2440c25f1102018a46bc43912e51b1e3638062911f190c46b879d109e1914413888f121618bc4c583ad12ad235e3218827109e242c46b881511fe1faa4c6c4b709dd23fe2c788fe91af190c4bf88d710c125fe321884f0c8a209c447890b0c0225861aa840091af190c46b81b70fa5235e3218645104e213c48588d7111e1dfc41386030c0217dc200835706320b7416f8801056e0aa4155897f12c1235e3218645104e213c485888f131a1ee40be88150c0210041d688d705a21faa4c6c643104e213c4858645111e180420083ad131a235a4c8c0bb0f71255e05d8956931f1ee44c6c2d50fd5262e321884f0c8a209c44789849313209c427890b0c8a223c4c28355130f06dc43049858c0210024c1c15f024526062c7895c92ff06ec0e981d110ce200430f82df052925f611d821292f70764154497982fa0c724bbc3af09cd25d629484e292e70f44259497181ba0ab24b7c6151001259e38f838082eb05d418c49578fd6259c3dc40ad815a255a4b6c2d30ce125ae06c82aa92d31844433496785aa015c09d8221021a081c165496582d20c724b1c0f703f52586068801692bf0744154472186aa139a359c3810d661c824aec0570445256e0e082f10529256612081a90429255e0ad812292ab173c1b9859506ba140a4a9c4c30a56138a4a8c52507a20de24a7c0d90559253629581fc9213242433583ab1215250e23b89429297065413e82b9067d25262b18654928f026403b4945800602f4353875d0da1250e1f6840092831ea429087b4927f0d64272493d898615dc271493b81aa01da49cc169063124de232865684db09b403b49358b62076427d48f58c8623d2499c28304de01da38dc099047e01da354c6a90e360e02498c297052a031c0e481c7112524be3af86aa925b09741eb85d0925718c432a49098ce219b42b98583121124a629d854309b1249e0af845d093d24961bb808106e51a060fe81ff056e006404580408cff1a042f5867e924718f416249218c360bd414b491f88ca100248ec59d0b95246e2ff866e917b1a6445e49198e3a0e0248bc62705552456406857d1021244e17a8814922312041f583fc921f123433e490d8c0a0ff2485c6451213191c1ca490789020b4c3364905860a0c1c03b490383aa01da480c275040923fe16888d691fb162c27148fb8afa138a47cc3ad075619a247bc6430cd123d62d8868c91e718dc32b48f183a20a2c15648ef83a207ea476c3030c4e1a32475c615052923a60ea88df91be0bfc473c5fd055d23960e8828b054d238e11e88e182ae01da46fc2ff054d2376135807691b7161433548d987da0ff246bc66b0ce2191444748d58c0a0ffa469c6d90dc31d7c37048d191a209c413a881091a31f5c13f87e6919f082437e86f4919b162c33546fd8ebe1bf2465c3ef016923263e1882f0a5e20ca36bc75d0dad231e17a867c918b167c2cb88c380c60e04363875f0e3923061a583fe917f120433648bd8c8619aa45dc3eb084522e608682c6916f0fbc30548b5898614ac27d40e182b602b407048b3891a12b2458c4810cdd22be0e284f0915b0fac20e48ab87de0ff2454c5171061229e01480f4914b018c01b86c50eba1aea451c61f0531228604b81fe913f013c11146cf8e321ae603186b90d9d227623884ac83cb06a40f2489b807e081243ec61f10f922662c084e2912f060c18c489582fa0c62449c00300c61aac3af86c68d5f000c356c6af0d5922461f88426911f11dc23e8394911b02fc14b488b80ce01a4186488980060e04356875b0e3d221e2ad86548d6f000c35c86b6910b18dc32a488380c6098c440c6c50eba1c0a43fc52d03b2080a1c8c391002d21f60e2829490f707242cf84f090f30324174829690ef0f3423784b290eb11a424484ac90e710b421d879290e310b421b882c90df21bc42d850f10b921be28d850910c5) (ReplayFast.packedGroup 6 0x2bd60bf86b495e7131c2734af180a6007a577c19f03dd2bb60e781ee95d70e842e84ae985e60a5a573c7510b552b9642580150016004c3d34ae389a22812570c57d0cd12b7e322864714c12b76322864714d72b5c5354adb94c2160c4084ad98b0a163c56a4ad78afa162456ac847002a002c009801694d7217441f8583002a002c5354abb8b0a2aea569c7e70afa1f8a568c24f06791fbe3f787d6959f060c18e4acd84b21f5a565c2fd05f61b1a564c183158f096418e4ac582f612ca53cc5d114f20f5c3634ac385ca2b0612c8316957f12fc2794abd87720efc2e74abb8b16217255cc3470692182a55bc3b9077a12c255ac84d0d32201a559c6ab0de92ac60b78aaf85c60c62556c25105c20c5a555caa9102a1a5c4084aa98d321a744354aa78b1619ba54fc181153d113e245844e954b24bc0674aa38286051433e4aa1877e0ef433c4a9f8056096c1eb8088953b18f4547c491151d29e62e885cd079a29e254dc63d05ee168433d491b9236139a54ac7c715292a662b28966952f0b9433e4a9580160054009874695270b9453f4a8985a22a22548c59d0c2e19e2547c2f90cf92a3632285770cdd2a2e16e85950d192a261a0833b0602242a530c80914c129660058a588e4f0bb417786b487b30f643548726950f18f4172890e950b15342dd4a838fea005400580130ee52a0631e890e94ff18f450f4a7d85ca0c5a53dc3d3079629ba53cc5990e5d29de1ae8372921f18644874a1f8c2e287a53ac6b50e2e0d8a539c2d114e316143384a6f8916124446149a5934a109a536c7df0fce160c52fc00b14bd29ae009875494c30054009800b0ec51fbe33686470ce2163c2bd880914c200543f74a698a8e018c3ab85a694cf0f344614a658a8e298e00187010411298633686710c8a191c2c7800a94bf004c00a874494bb02a408a88d30199296e018895094b30054009875a94af00c421c895094a707045294a55890e1a3a529c1bd133529461dd86cf06c9293e30d8294949b188c2db84f894971f144494a498c020ff2523c2550abe230a522c5b709921562385c70b1125290e13882b9066d290621d8790947f10dc4154a3d88761e7251dc43b0f1528e62168858946f10b441d4a358fe210f43c34a33887628c621b878c9353107c210862906d124f6262860a92330ec41d68400904f12e42fa48258916123439286b30d9a1adc25d85f49047196432a846b08e618cc4b348218c020ffa40fc10b020610fc073481d8c12100240dc79f0a0306dc3d844fd89fa17e428048198686100240bc01d00b1200e4e286af0dda259c2b481b88fdf004c3b147d98a5624f23e0c43712e5005e3bd80168f4f1df43ec478b8ec21e2a3b9c7690f811d8e3b587a68ebf1dd43af475d8ef21d723adc7630eb51d563bb87548e971dfc3a547478eca1d1a3a2c7670e891cfe3b7873e8edb191c4d443958ee60e52385c7710e150d1601383448ba7092c2e941e5804a07921b5c3c306d50d9e1e1836686d30f0c1b447338ee61cca1b2c3bb06c90d8e1dd836286c30eec1b043958eda0e5200ac0150729002e00583948027004c1ca40179046005a3ecc825002d1e2e3c580168f831fbc00b47a79006005a3afc81d002d1d7641080168eb71e9c00b4755903e005a3a5c827002d1d1e3e080168e8b1f6400b473f902e005a399c81b002d1c2e40c8016871f0e3c00b4345868a005a1a3c347002d0e161c2801686870d0c00b43498692005a384c70b0e111bee38586fa8de71c2c37946e78e161b9a36fc70b0dbd1b5638586d48d831c2c36043818e7e0e02031c73f00c5000e39f80028d631d5435843e98eb60fa237bc75b0ded1bbe3ad86ee8db71d6c36d46d38eb61b4a38bc75b0e2d1b263af86c88e5f1d7c48c46ab8ebe1aaa396c75f0e951cae3af87328e1f1d7c38746c58eba1b12260c74509811ca63a384c087d31cac1f447238e5e0fa2366c72d07d11b2639483e887031c8c1c040638d9a018a362c6c500c51ad6364806280071ad400146b18d62000a2e9c6850a9a174c2de49318c3a24c2481c2b7120521e631088788e3b0efc38e49098686242243dc61f10f5274e31189d293530fb44d449018a5e24022d4c3bf0b510f661dc83d88b4f0efc2d345ab877e16aa24ac3bd092927361e389cc934300844d0471b878e1c6a021c02100850106010804087bf0f041ef43dd87820f72071c02301c5039e01180e681cb008c07241e5848207920f1c02503c516ee1e385ba83c300940f0449f878a127a1adc34306b516f61e385bc899f0d24267449d878a1272250c3c509410dae1a2836a86cf0d141b345bf878e16fa1b4c34506d1249e1e2892681c3008c0704a2f86061a6c19f4a2d8b3a28ae25b84f0945317ac32b46cb8d96018a513c0cd125f000c49786d8944b031414c46ab8d56000a511c03b03f528862ad821c943f167433d4a1d8a3e148c42e47438b9617442cc825b11851c7e1c084c10e3e1d6c3a14a1b841e087250cc8b9026d238e04c88e2942f131c0d84a1581ba0aaa353c00303721a9c3ae86ec942704541654a11841e06c2356c11500061ab4371471d8702169c38e875f0ea1283e31680df05552836301868e88ab1154228868e9417008c012877f0c4e0ac2504c0d9083d281e2d7868c940b1e0c501c1b70f290e9e1d383b10bc928060db885c93ef)) (q (ReplayFast.packedGroup 6 0x19042fa40e797de039a633c093008531962bd866a98c70f44288837298c302e40d982571125317e0e28a2498bb213c00a80130e95152e2e4854a98b714441af8b6895ef0b3c57b4b6996d2104262cc5f909c5315e0ec862b16ad31562c5822284fb09f45114b45891a122c5a24b5998922d644ef491b86b2139c48d84c508ee11f40054b578a562d5a629c5770cd53146304829f084d313e0ea826b03f90d9e0138366941f277c5078076989b3024020820098970b4c241867093730b444dc4c4986720cec1358bcc988f14442ce8c06988b132c0e984fa98870d6c2004c4187e603742134c3f87a60614259495787a612c2285c50b096e255a61ecc03175930ee1e9837a98730d344444c37891a243c2f8840c82c30ab40b082a8924f249c2134c358c6219e2619c34106720c145e64c31803607ea617c28d01c530b63d182cf0fa930ae3d782cf0fc1308e49f83591846131423f847900150eae1ff83fd07560d6a614c023004a0ab2143c1fd18120a1a613c1d506120aa2612c273007608124afc28b12bd308e49f8c218c0a1002592cb250821307e2ce8b3a983b185c17685a50cf5306e3188a1e98330a2c1468762982f0bd453f4c15804200941014c13860a16d43464a2d8c2e28b2608c3c7078a1a2a283c4b70a0e13c22a5ca670b8e152a607c185062a0b140d08227112524262be89090cd617fc2734c0d851607741564c0b85160d12604c1fd012a080252cc631135d25c6146897091cf1eb452c42a791ce0a9a603c35f0c32123427785ef0cf1251e0a9894695f3162c45e49db8c96189457c497787860f141e3862513b6109a1dac3b512ed301600a801300160e541478ab8980718cc2b08654980311a424584ac97ff11942594bfd87a212aa25dc4b909752fee2ce84f0855f0ae413e826b13be01dc06a82ae97e30364316843f11752ebe3118bf088d711ac5d74bf988d2122c255493b8c5624ea5fbc5af11d92fd64e2870d069d2fce2b1892a97e316e4182868c97df042c0aa810897db0adc0ec8203021604240aa826c97d708ac25984ad010e053c35a4be98dee1ad25f3c0b90d5d2f9603f837a97c7189420e4be1845a08a4278437586f60dd4218836491eb1a5c31188f497b706d45ed4bdf836e098a5eec1b50d5d2f6e05c86aa97b314a45ebc4c309c12f56111821b0aea08525e6c19317992f4e2d684c909f52f4613a895c979f17c42074bcd831601da02dc137026a0ecc02d4bcb80fe02042e849e78322279a38dc3030c4e0cec19c8a0d0e35273e29489ce97432e8432a4bc98b62188c34581650d192f1e040807d09612f16592840c978704642314a4784ea1782381c2e705d21b143818a4708ce11b45cc8262948f1b1438186570cb218d45238262978301a40204bbf84ba291e2b38a46977b0d7c2094bbb88ce11b43974bb9830203d20dec1c1037a224a5dbcb9f0cad2ed614c84f3017e0d742114a258c3e2892590cb2101e92ece1758a4e9763119c5d7c6350cad2eb632b86550746119c4b34bab894a27225d4c2dd02d20cda5d3c317063a2d44173818511852e9612b818506392e8e247848911852e862f784d8973f11941fe4b9d8d8e02dc3554a0d82aa05645064b798326062c4ef8b7897370bb417788c2970b144c5c24b978abe2e5a5ccc255148e230c5cbc6330ca92e562d085991185278618c89e101e92e4e1e88b8097230f44288891c971f014c111821b171b153c10a4b8b82ee22725c4c3cb11852e1e2888b858b3e173a5c1c0a301952e06288835f06f12dfe1f286db01952df628386170b3a2632516c5071459283650682aa96f70a2c31581dd05612de6485833896ef0f442584b75943e17bc2774b73863619fc4878173030a16842cc863b118629e453383a309552dc624384b09377107c21189bb0c1205945074b6f8c722dba54cc55d15312dbe31d88c296db0d341b94b6b80520de25b4c5f309dd2d9e264860a96cb0ffc00d810896c711dc1fe4b618c7619e2533c3d714cd2d7e1af84ee96bb0f4429285ce96b7191c23b866c96b3064c13e834096af130c27f4b55817e121c4d4444d8c120ff2023c44d008e04ba5a9c6370ffd2d461748b4f82e60c625a6c299052a1ac40a586dd01992d2e3558b498e2a0d825a3c61b168d09b6140826c968f0bac14b4b4586c21c5c4b346cf89e213bc0e186cf06c12d0e0cf84f0835706ac0f0493b856a277c15482ab03be24ea5a0c3e307ca22224f5c28b051a0d0a13dc27b07b627aa59fc48d09552cf613c82cf06792cee30c848d0cf12ce616282c70a8204543738724966f150c2fa48c58ba217341eb83cd11892cd617a887c96670bcc17886b4913f09dc44f4b3186ca0de2597c141029a12b209fc2e3063204fc1634b2d8b56173a595c22d0e392ca625c84d8964f030c5744b258be613ca591c5af0c921a2a25dc96709761aba590c29303dd2c7e12882ed062d1bf637e86c6963b18ac26581dd09f52c6e11c88c295ef2bdc19b4b198a7624aa58bc6c7162b06cc3554b138d8e018c355870704ca2bba588c2f50cf52c3e2b5874f87021d3a586c2cb058a052408a4b0b84ae2c260bf831c960f05c406180f4960b068c2fa49178606245a581c03106f12c062b3865295ff0ee41de84aa95fb0ee41df85ca95f71f744614af987e2182a57bc89f13bd294e14a8a53052d) (ReplayFast.packedGroup 6 0x2fc4634865710761b6c64184a51706029c2074cf181a20ab2673cce719e1332e1e183c5078e18343088613108620ec27c80d9199533c63e3884b0c6e093c1db838b00e60e341c1865708ca11c447387df04f2202418e816902e604dc63481230142320a673c2750fbd334e3088cd516e6210a53ec9e119ba211c1e083c70bc6177c34e8697109e20241278a7c962717bc278496b8c5a25aa4f0cb1313c2212c3ef8cd30fea339c1c5838d07060b544738cef85be2252673cb1313c2212c4238ce719a61fd46748cdd07160e341c1866b0cde1a5c240884f11ce0bac44a4ce98c8633a2669c8471096339c6698ce999d2213a676c087118533a61db8a9d05ca18f41638317063202946074cd38c4e334a66fca09148133660da888893c318dc4f04a3f85ba225a4f0c84711e627843e3852f0a5a20fc66f884293c32c4c42388f30caa11b42338ced1086079c4238cd9062614141e183b7105628fc29984d1161e14f429d8ce909e220ec0dd81c50fea2fc43168791057e060c01889e099db14a46714cd98c223364421883f0a5a06dc3e349dd999a2772674c5050a7a14ec2b0883f0a5220ac5af884299c3061435c4b1399ba211c1e083c710122c4c3e3852f0a5a09fc41f88430bca1a6c34e884f19c2212a672c0d9084d338631889d119bf119c25b8611076e300c32a85f5036a029c4014c1187860f1c2ff85f70a052c4e58988091822211a668c3c3078a0f1c43e8295052e210c0dd80bf134930463fa861503ce0f0c1e283c719a2213c34d869113ba188c60882dd19c933461e183c5078e0bd45278921150221f40dd80bf107626944214b139012211c1db8cd10f222c4c41d861319be213c2468cef0d3a212c31b8c35016e24ac29d8c831759337e1e283c70d363382589c505101233443c8862d19be202466e884707860edc1e083c5078e0fac21380bf105600c4676884b0c6e31b407a8171016e33a42f2869b109e183c5898c9f094a2742676ccdd108e0f041e3869d19d9337e1e183c5085210d466f4cd199ba211c1e083c719a233b2677c847078233741e38ced8bca33a613c87de99a3282415a838b071a0e0c2ed869b0d3a213c4258cd1107633a44e8847111ce33ae16787de99d318c448782dd1752332419b4cd187862fc25d4c48d121e2ea42564a0987860f142148a0892ef0f0c1e283c70c1a183c30886150c26213c42187f510761a4466889770bfe0a842814ce78c1a183c669884e99cb0a542ff81bb0a05338e0db883e9413282451b4be797ce259a670c3030d21337e41d862d11593356308861519a9337642387df07162b5c619857499b7028c14c4cd98786183c308884f139e210a66bc2eb0529335642181d90fe9334e3218697182133463138c10999f030414c4ccd8c4630424d2c6291349332e302842699930e2c1c68383032211c44734cc78d321a42662c699182132f61278cbc998706dc42d4cc181e207ba65fc5ed052924be4978b82997b0b7418b4a0194021f3a65dcac110291c862c68720997318c44874cb78b1e15ec00a4cb58cd60ec43364cb38bd619524d3c02f134d293e17a8a4e996311dc23e8a82995f0fbc6488400995b0b542c586470cdd329e12d825314dd32562e185a1096612ac0c08a6e97a318ec24586790b8612aa510c7f51442064c3b48bd1120a20041928191031624cc5e68c95024a25bc65387ff14e61f525e8cbd10fa930ce2ad888497a32884619833303221fd43b4818b1266064c5e68c9514e61ffc5a982bd17a2221c10e8245192d32ae1ac881c986728840c887f50ed2062c4998bcd024a30cc19c88010d3a1ffc4b78ca78c7a1e1c4e880b708ce2a74495855b194e08743ea4ca98d5e2eb2653c20704820b2c08a86e319061abc3de81b503fa14bc3fc4ca58bce0ea42f04a21992a04dc08687d514e61ffc5a98279059619541038a209947156c4954c998a5e07fa059c12301661002619c69b186632640c589329943014c1114c9f8cfa08e433c4c9d80c61d5a64dc0310fe132661a0833b05062412503c649140d32564f28c94992f0f7c2f24c9589021ffa649c57109c5324623f84791505323e2b98a82991b06dc4014c8b8ad232262368658990f119c4614c8582c20aa40d88243061d320e0d986ae990315fc2b88ae498ff1b0438c4c7d856a0aaa63dc6490d1931e630f81c5053115d62c3857515c931de28d85ce98eb223c639c4770cd131c62c287ea98df0ae401f810298db00ac5dc4c6b805a31aa506c62714192e66012802709f92dce1e183c709f920961de882495fb12345b94abd84ba2e623a1cafd0e85152e1dc854a918b2af44624beb956e2faa5f6c52d17d931ae21c89a694f70ef453d4c378c3230da5bcc2cf16f12e561df8b9494cf0ee45334ba3877a2e8a537c3bd14dd2da630e8b68968b0ef45a24b5985662d625c7c009171d31463d588c291c330a44704c4f8566313a5c2c253170928361858a0c97a3161c5e84a1b8af2286a511c273144531062fe8c5098271a6c6094c278c4e309a4bac4c312e9227e167889e94db2b5c53649718c5a25c25ecc62d18812b662be8bd895af15ec56c4ad38aee2b5a55dcabb15a529163248a4494e71a745394a4d8992293252fc7df14bd205e1d7881686d7009c1b54369804e0da2634c317063a0b840c286b498bb213c0058c5c97df))) (q (q (ReplayFast.packedGroup 6 0x29fc5ec8843024607644d28c1101b21e4447f80bb0f5a120445f832b026d08860fc82dd150107e60fc85fb078e213c2838a410442141c3c881f905b20f1c42786291086143c164884b11fe17dc4ee866f0ab624741e8882a93bb141c3c882c910960b6423284810f5a05dc3e0882a91ff0b2442582d319cd141e1e3884f03f2010c15c85070c5a18ac41d884305b216742878cdf091a2cec2f785f109e2103c0dd883f817e0a9a1e3c2c910960f141e38cc68a0f1fd4164884b05b2277441f863d124229fc0dd867d017e210c4d28be8844320ac41d82d908820f442468b9f095507e65b985070fea0b2442582d907860f141e389dd03f21e444c98297107602fc21389a50c02210c34a8a7f109d07e6164884b0a0e1fd44ee8b73052e088405f804305720b2442589dd05b20f0c1e38c4111fe0cec19b869903f2213c27e8a7f108523fe16c882b0a4200a405f83c3078a05a407e8a09083e0f445bb88ff107533960c88a429883010c15c82c9109627741e283c7020604240fd843f066a20ec3488a81109d2dce28387f5037620fe164884b13ba0a52283c2c91096010c16c83c3078a33ec159884f12be2dcc421850f0b3a3104301862f05522a440dd850709ea20fc672879117d22f6405d87330f5a332e1ac89b498830b64164884b19f6213c02182b316e6210c2ce850f07860f1466581bb09e212d42f78a9117d231041f5860a99cf02ec3d64ce580860acc5b9884319ca20ec1af882a99cb0f0c1e280d9188231f2665c2d90592212c67d884f00860acc5b988430b3a143c4af82a7055202fc304828d0e6620ac66582d30f5a02ec3c88ce5107610c462d4ccb90560b64665824f19af0f442e74ccb80860acc15380bf03f60cdc014803d02d21e4451980f496e7010c1e183c703b20aa430385028593332c5b98809008618dc66b87910cae19540c884650ab61f7c13882cf1486087409b82dd040e04341644cd785b22dcc4048043076e01d41c68637172e195c32a846d08ce156c39287df04e20b3c10e8215033a335605b86b699a718dc4a44ccb93621eb2654c04319aa18443098615108620ec3fa80d913491f1e3188bb68087010c3e34c89858e0c5c09f865708922af25b9c2d90c6e2dcc4a4883e96e7322442180430f8e0f0c1e3852b09862dcc66984f90376076431187f519ae213a644cc890c6e0b64189864f0b820f141e386550cae32a416e86a50d2133261af840c995318dc16c813f076e0b1c18b8449177d322616c8a93109d2f9e1db8319052e0a5405181410513067c449406b8ace3222021c2d900861fd4654880905be2b02021c38307160e34021806b101226c4473863719d62f9a035ccc900860e3403581e705b2170403a8313051217fc31b8ccb0caa156c2b1883f0fbe138c2738535182207743998215003a087a664cca910120b641e283c715822b0c16e8cf9109d32a6021863719ce2f9e68382d900860edc1c5838d070619542b3855f11e606cc2328be711ce04dc6648791016e32a25f3c043076e11ac5f34ce78fbe0b6402183b707160e341c182cf11ce34242b3855f19cd342632a80429a0b159c239865899970b640218b9701420edc31b8d0511e6195422485671995341e086838b00e6048c0508d05808618dc16c82cb058e2e5c0d0823114c533461658231058d26961e183c5078e26924eec3c5078e0b7417a8cc7109d010e02187f50c2a277442782f50c7a334433e8be9891a20ea4eec04317d2202442581e70d322772021cbe91012212c021822185a21f7a021cbe91012212c16c838b071a0e0c02186030c0217dc3178643109e183c68382b519ca20ec66f848d15020b7417b82f905560aa405f80d1081e341459d83e3108616643ef81dd14ce088425884ab025a239a672c3c3078a3392683c84b0086190c427860f05b20e2c039838d07061e4454d80bb11ce2a7468381231a12067416c83b7016e1abc24086b50276011454f4d098fbe0e0c1c5838d017608844734d078c020f0c1e28bd90902338e22083fc84430e3403a82150e66014c110858b19c5010e0218627109e18ac421862d1076341616c8d038b3a33fe31e8b3a80872fa4404884b03ce0e2c1c68383198a213c67f8791056a340c47381910fbe010c41d8a8105ba0cdc240866f043204f2021c3c3071601cc03583c517b203640918103003304d400c80429a0733fc3c8884b17d22024662884f19be183c16c83c3076e02e40d98bf10d5620ec54d8a9d0d8e1234680c3d702f612c267fc84b07160e341c180bb11ce1f7c2408aa719c533f615a8191066d33de0bb84ac97d3212c67b8cfd0fea0b7467d82e5109d073e5f481ce99fb2b0416c4cfb878a0f1c3218cf98c4e1a524eec64313b933de16c85230c2a09641db8cf7109e0bac668883b146e2bf267bc1b7107e0b7c30a83c3078e21f414a88430376130c311850299eb17c45484cf385aa19ba673c46b19bb02e4665cc8312cd29f61f7834683c306a40f049e1972e2eb4423c0b719050f0605f841285b30b641e383c119ba211c4f085e30fbe1e441278279159e202216cc2d90fbd28261e183c514110b6642389e119ba0f041e385e30bbe29f416c87f5049e09e42528808941310a44568a36894b0b7c18b42d981d2212c12783c3076e0a4431b8a091996339c196880905b209d418e87c702e6) (ReplayFast.packedGroup 6 0x6ae68889890c2a184c308874701d2183452581ab0ff6214c43183030d3623b434785af092e342c4d9847f1a29343600980150eb9342e1ac8355072a004c00a83428357185430986110e8e03a42f5860d098623ec1f581ab0c161ff4146828b002e0d6468586569497344421d84d10c261844525885307d6343c4184a4b9a22130c387c43b0a46134430a86130c22183438783eb1a1e182c4f28a4a8e1f03a42f5882d088200c41e88a5b06f60d941a5871508061c3c6864d119312344468e8a289a3f1a6c2d888ec9a3b1d1c68485018176140268ac013002a002c3ae4d1193121d1c6888d151a3702ec3db4d159a2a1d1a68cc47d0b1223da68ac6990c2a184468a847d08ee2b1405d88e70f46345e2db88ec9a2b23dc2c58d1381761e82688c6150c26184430681251a121ffc43288570606130c1f5860b106a06ac146828b10d21e9c1e883590802119416485b70d2a10ec4ff4d098d32241a4c4c60f01d228f46848989130e183c436861310b20fac4b485eb09a220dc687886b0caa156c4ba4d0f8062149c30986110bd60f4452d837b06ca0d2c38a870f080234361a984650742194a684c60f0c2621641f580e912d225bc3a3860d1a1221b44c384c30c160a34145874b11e60d64685c4651365342630789870c1e02ec3f587b905a212045534cf9898e182a0d5cc130d36130c2d885290c1613ec47681aa99bf0d542c684e899670fac57b48fb86ce214c4e788548e8f17ac3a388fb0f8a1f4465987cb198b02dc65bcbdd187932ce30887cd0f7e060c3e285eb063a04fc32b8cb308da119c2ad8abd12ea1f3a47dc8fb19f623ec21d8183199600c418e825704a20c6407a8ab7196d28a60db885e91f71d1c3088cc511f6201c409880f11e632cc2368467016e320c2ad896712ea2e5c40848fb8876184c308818311f62194418885314520fac2328cf891f7060c30a86130c1a130c66f83eb1a12119451488fb0c1602ec32482c89a130fac0c1843b0c2a183467c8a4b0c16276c324840106b20d5400980150e7d33e630986110a4e00c418e825704a2100418c80f50696052c528837694971fc4145828d0e7e0d6420048fb89a21ffc145828d063a1e9c12c8359076e139a3a3ccc501d2190c47d87bf0f86060c3088a330f9a1d1c3e58a4b19f21f3a525c18316ee060c18e831905b2095405b814f036a292a3a3c6130f920fac30a87bd0c221f3430684c30c160a2c146874706b22b643e7891f0f8123ee47d8d090c22330a684c8fb198a190c308880f1592218c34b8ae11a0f12045624ceb85aa2a9a47dccc511f633ac67dc1b710192b6e408857315b526b616a89ac99d7060c6758cf997d223d2675c183158e2802665c1b7105d23ee26180e90c2a184c321860d11f6202c3f683eb0c160a2c146876306b202ec4da87a491f7130c30986430c1a337c1f5860b199614a447d4ccb81d2185456487fd05160a3405d801719961ed2674c66f154e156c4ea87da99cf149c291883299bf060c1b389cf158e2152666c69715c1331e0db8850998b183c3e9860f102a21340748a3d030620dc01880f5063a2c2c18c8251196f06cc0a58b9c9953212c347868d093616d403b471b8e3623b2624c023004a0a9a620c88f117d308e23d857b152930460a580f4980b2e745f6c14f16ed2fa616e831897cf130c2724bcd817e06ec16e82a69123125c4484b798236118a5b9c5b109f52d6616a88cc961311f45304af78bd62eda562c0bb0f652a264f787ba948318141fb84e6946f12cc2228494941f156c2714a098bfe277e271855b196527765f583189133130c44c48dd8cba2922021c04311b9275e0218cb69377010c57b49478086251a48dc04312350abe02182ae934b010c6244909808624224bbc043180924ee0218a0e9267010c611493180862d62485c04316f1241602189ba9207010c5f648ff80862f32471c043127509b6021826c91c3010c544400b8086002a009c0430025234e021890a802b010c00a48b78086277a427c04311c5212e02189d69087010c482483b8086240a415c04311c12026021893280ef010c03b47f593d622da3efc57b18b9115e09a813d08ae048a3d6cc03036a200a3c8c52b098624fc6264733812e02741014507935a136222dc45b0c150f1e199832b05550f16054811511a6033a1e1c39308ee0b221dbcabb0fd21604434439b8bd625221c5c8510b161f821c1c4ad073612c2164c7b708fe11e457241f9890211dc23e88e680eb0b9418c40738a5a1a8a021c0430592212c4bb860f0c2a32a442787f50f221a6467d8a3f1011010e03982dd00862024164884b00ea0b940fc87f481670d7c63140738086202418c81690592212c44a87ad09021f7c16a838b00e60e0c09e813700a633a4553835b01650e3612e8b08864f14842e842d9830a088612e831c83f333ec42740758086202416c82df062e097412a8be680870b2442581f905ba08844278643060633143fa862510760a5c14a80bf019206ec18187f505ba0b244258643198a189441d89930f221a646668843146e17ec2fe85f9071601d4039838d00860c9c16882d3042604840d880b50e650c9e16c82c910960edc33688bf08ca1eb4498831187ae2b12021c043057200f4081832703f508860fc82dd0592212c02182d907860e2c03a8073078a19cc110883b0622)) (q (ReplayFast.packedGroup 6 0x65c04981fa8d0f07640fe411f87d614ac261893f0d0e1ffc34c86431a121f6468c860b1506125c08f876c8d0f076418182b31a460aa208fc68f02ba047a283c41700e606ac07485eb0c1a184c4f681d906060acc15482a70c0618241468a3f1496038c42881630d1e1a644a48856882f01cc0d581e70bd6183430886130c2a141c20b8807101e202c3f683eb0d0e203432a8657180602dc0da846710051a1e6168a3e882f141c30a86130c2201cc0d585eb0c1a105c3fd8841158a214c21d818307d61a1c4318369016e32dc42d852f126620843ae81d10516131c0d884e50c16276c2ab8d0a90430fac2f5860d051a2f6424b865708ca100468587ad8c9224f2343c61110821eb441844178a0e185403981ab0bd618346028687082e1fcc05d87a3016e32dc3fc85b10a5a0fac26189cf113224cc4e984fb03a61dcc4108c91195e0ff468584150c962de2410c5710422291220bc0730d0e16c40d5852d180a141c30681d909f613f430383eb0c1a060c57b841714111a1e283861501d21a1c51a87f30ffa060c3f887ad8f820c742368467157a2fb418c468781d201cc6028a330a0e06ac1f581e70c1e17ac0c186871a4a0c7405b83190caa195c55b846508ce10041a588a50f5a2172343c1ab03b20fac306852b09862d5c51f84fb0c06192432586871a160ac420b8820980b141c3098073035617ac4f681d9135b3014428894910aa14b42d889ac980b18341b38b568a0f1854309861100e606ac3068507101e202c3f6881303b2190c60288110a5a16c45cc8ca8980b141c30681ab0c22203c30a87ed0c26202c1f580731026190c51f880d0876146c05d80b70f4a120420081b50696201435b83d10e32347251fc52b098624fc691860a8a0f18440398507147e219434b8c0511ee16143f24c058c22341a51fc0730c2a30143ff8a3f11e930160d58073180a0fac29685b10c1a07645e984fb09fa17fc0c180bb147a0c641fe82dd082a1a52654c69719520a0445085e6980b14b42d889ed03b226b61b384fc8bdb1a5c33645078c2201cc0d581e70c1e03a428385ed10ca218c32181831062278c3e0831d017602dc23287e50f6626b44d945ed8c2a01cc0d581e70c1e03a40c185ed0ffe1ff432187f10a421f0418e8465017602dc3ea89b30f4626b616a8aa70696229418c45ed830610ec694831d017602dc18c85ed0456060c55b886910be20d412e81b5180917b621d81830bda119424084b30f6a0f443d445ed80e6190c69281ab03ce183c07485ed13660d2c452885d0f6a13644d687e6914b08ac0c1843b156e1854309825d1a56053c365873d0dba1254067844501ea25cc4524d2b8bda2ddc258882f0b921362692cd2510ba14744194d298356076403980e90c1a14ac261893f09f6348c2db89db0176342c51e89b29a4f11943e04d258a42146c4174d2383b21d1c5ab4a3d83f20b22283c6130c2201cc0d580e90bda18344f6885310ae21540ec81830c860d9c4168b570a421f04428846501761f844d987af05aa0d2c28349b58696250a4c7c541059525fe0ea807692d3192c32fcd0b09c9197624b8bd880e7183c4b78073035625a40ec82b3062603a42f5865d10da1e44430894910d6234429681fc8cbb06ac307896f00e60acc309885912d20764306865d0bfe180c447864505520ab446e869d05fe105c2de85028cbb183c4b4896f035601cc41b80e903b20acc3c888610a3a17b44c780bb0f721204337855b09b20d2c4da45d588f619b2039c0730c1e25fc430884d0bd63312039c60f01d206ac4b4896f03b218344368a3d0bfe223c32286470cb6197432f86a300e631744d984fb075e175411187ea947b183c0748a3d102a060c0d58837131e348c336866b08ca31c44b9886a9a47183c306896912de0764351807318e22f4c3378d1b88fa302e23b8c5c931f183c05d898e94132fa4158497f8c1e184c42c83eb0c1a25a4261896f035607645ab852b127e1d1c305897f141221b23a3c28d181506ae30781ab0fa61d1c30a87bd0606184c3e486110f9a346c69187cb07361f3c34d85b11a3e345c34886030c96126c5058a95101228041d683a50bc9348e0d587470c1e1f4c30887cd0c261f2430a87bd1a4a348c3e74d2586061a6c2d889cf0a52347c68b8691004e192c24d8a9510123292691cd1b03561f0c21d86130c221f1407483d10a4223cc5cb846508da119c4b38d2193661c5c1a58d1d86ca0dca68dc1ab0c1e1f4c3a387d10c86342405d879e9a2f192468b4d0f8c02262668584008e1f0d641ff451f8c1e261a08fc0b1023d14060058013002a1d7a0d5c501035602ec40d41ab931206ac2808643185a346a280c6110a02330c28089890356343c3008747087606dc387851f0bd621744178a010d3616c4018865506961f8c2ad837b04f20f242f2451f8a4e147c417470f836e1c3a688c613198d343e28089890356190c5144501931206ac324864b1a16190c3008a010a0130b6324864b1a16280630089e1923e23ca387c43b0bd6343c41489e08a03342c09282c9080106ae0d585010356184466181250356262430a87470e1e280452dc7fd185a2882500c7471a3e2802525c61313da347c42a470f887606ac3098611036e20bc52d8365016e2c5438a41ab9a2226243a381ab0c2a184405d87b30f46130c68f870f0f69) (ReplayFast.packedGroup 6 0x331c674851f0c86027434c86150faa332e16888cc998f147c04e86990c862ebc306830301b20ad46248d451aa2040a47dc09d00e623ec60ac2d10f092a0e18182b518920f1247dc38b0a3e027434c86430c2a01cc30687870606345c5418cb50e37002c00a8d3e8717147c04e86990c86184c03989ed0f260c0c15a8c490e360b443f0409d8716027403988fb087e1e2247dc38b013a30541c5809d087e23ea4efcac715820b646028b9702e62c6a47dc8fb00e61e6c039878f098617ac4ef8529027e2ab432a86570f32157c2b3846705b2230a47dc8fb0716027460ac43f03ce01cc50248fb8716027421f88fa97db29441b948fb8986147c321809d00e61e142c584e712ea0fe43cc8aa704b20b544bc87808717184c663861310160e2c42b88390a3e18442f5882d11f62b1c32a8173030a157c2b38ac10cae3054602438b8c26331c28f86131016190c30884d111f609644bc87e107161ebc545c48119e528a6324864b00291fd668585010b1a139a15fc4c3082e15e401281dd09ce0d643fa875e813b027415f8cfa87370fac1ff42bf97da027415f8615199633a40f385eb0736206c4d78a288737049406c839b00e617ac51486550cae06dc0d9846708da20f44a28b0f014a263a1cdc6130c222a2c1cd4ccb97da027415f8615199633a60db87f8999703640f3860d1222206c0be8ccb086e0fac210848707fa11942564bed813a344257bc0970bc525be0b487c0813b0afc28f86150c26183404e880b0d061fb204ec09d12dd2a2e21b8259063a05a40b9818515822d740828239005229444a8409d857e1854306851f0d060fac04e8af70ffd027630a860d0a3e1a0c32189110f461d1c3fe85b10d2e15f404e474784b225e2341c3eb0e1e130c06c8bf108421d1c30586490d061a246a9496f8a3e184c30888fb0c1a184c28f85c104b225bc42b86a5105a2bdc560860115162d724b7c52304b2184c28f864312f21ebc24087e105aa33a215fc1e700e62814039878903ce0afc03984c30c2a1e1c30987930a3e18344b780dd17da1e642d88529139e2c7427d841b0f160a8434a835911ea28043cd4bed80e6184c3c983eb04b225e43c08af712221e6a4b7c0730c261e4c1f584c30c2a1e1c28f860d1a6622ec6ae860a8a3f184c30780730c1a25bc3ce877f10b203645f6851f0fa60adc0ec8d5f12e20ab4427828b19771d2c01e81fa8a3f183c4b780730f3a1dfc309885901b22fb446f843f0a3d237e15a8d4503be237a28fc60f102a2fb40b48cbb0a3e2b1c4354cbb8c1e2fb40b48d6510d6183c563881497db183c039879d0c26216421f896f0c1e01cc3ce861310b22fb406c82b5020d2fb6307861310b201cc3ce896f0c1a32ec4358bed1ac21f4a5f6c0d90efe0adc0ec852d17da356a6b0c60f1ace261a28fc60f00e61e74309885912de03643bf860d0a3e1f4c15b81d90a5a2fb46b04d678c1e32ec4358d658a52130c6b2860f13be21b26b2c57d12e932ee307861310b201cc3ce843f1975356e4b882ad05161d2a65dcd5b05ba183c039879d0c2621644b780d919761f4c6b1c2b7020d32ee3078cba9ac324143a382ac9ab7183c039879d0c2621644b780d91abe1f4c21f8d5a9abf0adc0ec82a69abb1c3c3a34d5b8a46183c40a825900e61e74309885912de03643088837086e0f445638173030a04145608b5d005208e46acca5106f1355e0ec82ae9aab013c22b4a838c962a0a6a9c3ff07fa115468544258c9210926a8c33f0d1e02546a7c49b00ed353632584970d29352e0ca818d01f201dc0ef82a69a930d642734d47884e191c24f4d45832a063403b4a478a5a291a6a1c64b092e1a2a04ec52915b2177c2f088f9013a0f7a6a0c43f122134fe009878a81af041c08580d7007e01da69ec2e71a77095418b4d39831e01da69bc0a5128934d60058013002a1d52611c79f18461eea699c6030c020aac34484209a6309b443f4d2f83b20adc65480770c0e34b62dc8a5a9a57177c694c09d0bc134861b389ce9a3b162c2734d078c96342a657c1dd09fd32a6614884b1075324649e8d0a990f0b742ca84870d21305611c8c86807300e40854c0f82e6303a1cdc82f073620d2602c25916b92fb601e82b703b20a9c343884f02052de6295893e966300f40844b2b8a762caa541c4970d1d296e1b3850293b714841b949d38a5a16c427e44178b6e132428143c58d32190c38d41ab85a624c208fc147078901ce03981ab0bd6105c08f86110c2a1fec18182b313b6216c4e98865158a2524431869b04fe0ce4504c2cf0fc9274e30889d293b7047c30881ab082e18543fd82b300e62b144ed886304fe28bc2978c15189e23fa4edc11f0c2201cc20b843b13a6219428388311082101407485eb13c60f4432b8b9708ca34845d649d38c86342456248a58aee139a283c6110c26214a08fc6150a0e105c03981ab0bd6047c05d88a50f46274c3fc894914b5274e29584c313bd22960d585eb0c1a076418182b3054e0aa401180df0086195c23281fb103a006c4f5411f8c2a105c039811f0ffe190c68480bb0f45047e30681ab00e6105c2838615023e10ec20284eb01d2076418182b3054e0aa401180df0c06010c68f8d25104220d442f886907a202dc0da81fb0d6e00a438c8b3090430acc0ec8303054e008c06f80430552180c34c8d09067e)))) (q (q (q (ReplayFast.packedGroup 6 0x19fc31c863b0776061c18d817d0f662f4e1af87a8979f20e43d78afd82fa02e44bc831919062f4a283c957175d0f664f6805589020b5457e850700aa277a18dc3bb06360e0c1ec825106be1c7257ec5f713bd252e4a5866c87b30c6c1c184b104ae0f620c3c2590a462bf200cc187102a006415b843f150f202c31e8bce904320141b3851d16ae20320c3c019030e0adc0ec88210f7205f418e8319049e0b746af80fb03f5208658e8820830f049400c81d90c5610a40748821109a1dfc0c3836710b22d5c34088610d4621ac16c81b5128a1fac1f280a3014a103c37e848f10da18dc25c46fd85aa310225cc5f5058e0b2c25c82e10dfa08220c3c0d9030e357c0b98be89043076431580e9169e061c1b38b57150e20825e7c48d03b218ac487867905ba1654154860714b52086428863d05ca0b1c0da8d36830f10a415b81d909d6101406c89711abe23ec16e83170632093c0b481850d0e040c2968029007a005c410873e803310a414880e90032201c40a87bf030e1e9421f880b100a12344ab8a9d175f02e46418baf193e1ad24abc17b12ad2ebe05c85f1162a103c36c8b82830f006440a87bf0852201c315829101d2049421f8367101620142468187095a0e0c25883d30dd6103c54e8b830db21b7439586cb193e18c431d84748dd70f940d98944830f149c24688070dd6061c0a08bcf1545061e0c386e88dd7020c01783d3181e0dec2ca81b7069630d45ae880d076e2eba0c3c061193e061c2f886eb081e028c6414c0f810600bc0f781b7037620342618502981b2a6c4ba881097a7095c3934baf8986139a5a7c2ef169d29d61dd8a7496f31f4452c879e803300645bc87d3163a1e7a5bccb79109a1ee444a8aad175725e41718c6096f310fc5b2cb1d150e1eba58ec2e51129277e4d6866c8033006458e884d0fa620dc436863711e619540db846708da156c43089df12ea21aa58ec43f1497292c541c9d105ca2eac03a4a4b950e215a2f5c63113a224ac2468b3b08ce11b429d89df0bd5006600c82d513db1fac21f8985950e1f8200cc98500321f4a4c2c019087e106e54387c8803312044c289ed0c56180c323841b003202b409b498581fe27b402ac481027a19143238055130a342c1d7835a93db120445f866f0d4616142be89ee935b19bc4a5c5850d4523ee3158c0c80ab191c322800b0906015409e40198c56106c15682ab0206077c187806702ba0062410c52107a209546ac4681856e0764315852d09fe181c156816101f634c22f5cc9f0e3a19e220dc0f90835147e31e82e5058d141e07f841b831e20aa1c5c64516cd02562658cae80e7184430a80950ff601cc3cb8507057f0da45f842858d7e00ca04ec0970409025630a809d012a27b40398787057e1ffa04ec09d03b20a14306838b01b20adc525438b813a076414280950a3e01cc2f5860d0f360e2c3ca89490f3216c42968bd309fa2e6458e84fb0bfe181c20d884b0f0a0c241408655042a156c340821e88371a5420d82b087170254039879b185a23ea04ec285012a02743e8809d0f8a01cc3c185eb0f8610dc1c587cb0a3a2fc41ae8655187a135c35f868386ee2494019438b813a147c03986830f050a16309809d0f92076404a88570a3e17ac4d640958c2a0254306851f13da01cc3c3809d0f7a1da432182850fda1a645d782b91a8a0e2c183804306820b443ea438b92960a6e6a7868e850b025430a860d0a3e27b404e87bd05361ff414287f085371da432185b10a5a1a5c5e4826d194a350c64785e0850b01cc30a878713da10fc1f58911181e1e8a04ac51f0c860274309860d07160a6c34c83031a3e0ad45418baf18920b446a2833f1aae0a1404a87c901b2040a14dc38b0c1a208406c829b056e0764525c971055a1824145850181b210fc5f88b6506890e6e3038b791a450a6e28f850110420e2c04e860d0f7e292c61587cf0b621a5c6a180d90c8610fc1f5839b11f20d6c54a8b6509920a6c3054c2b813a10fc1f589110f3e1f0c607c17d1a4e0ff2280c38b1042036404e851f0c2618440398d5f11ea1efc3e78a4b0f96146c3e1843707a20b64280834b087e0e6a525c51f0d07183434148218716184c2f5880b1072208416e8a4a9043184c04e87c903b20adc28f860d1abe31244af80d101aa1d7c6978a230fc10e2e28f809d0c2601cc30687930f060e2c4108788871701cc1c582dd0f1e17ac525c2c7062e0c64460c0a5181d0e2e039851f013a1e0c47a879903b2184c3c986430c2218341f58a3f14661e3469283d105b20e2c280834b0802250c3fac47d0e3514061b9837b06ca31fc019438b87d616dc20b869506ba10544608372813b0e2c30a8cc7013a1ffc4f682bf887e32ca04eccc7013a147c18182b518920afc06c88df19d10d5e3f482cf0f6d0afe28f809d0606331c15a8c490716184c3068857057e180c324864b18fa0aa428080d103ba0e141ab8a00857f184c1c588570bd6027428f8a4b129221442618303198e0ad4624860d06ce1f8432b846508e20afc3d78c2b0fea064467e81370232234a674c0d9087e041a341c43f0d05331e1c581e700e61e6c6638a05185b30b428f4cc780e6147c04e86150f0e0e2c3cd85eb1a3e1e644a4879511f7130c03986150f0e184c3c985eb0c1a0fac305828d05161e2c1ac893708010e2e30a838b11f6) (ReplayFast.packedGroup 6 0x2e224a5c19f12891bae5dd86c6812b21c43e9881500321bac53e87b9129600a404a8bf1122220dc1ae886d086e149c1bb834b13ca100a53ec17d109a25e45d2825106323004615494b80322e0c04ac01910e20d9c4c3877f0fd6252c04a886d11e6119420183fd06b229f25c1c62b01b20fac08284210312127c22883fc8dd721c43e9801910ce261451c8859170600a441b8871102a145c426835f134e0de41e586eb0f7205f418e8319180209445f586b50946303a375c8711396213428b80e9024a1bac20880a3179d30ae17186b4970721c440a88670a2e213441b8369086e2fc442c835f134e2e0c3dc817d063a0c6460082510d6a123c607c14b08252e0e4388291109a1dfc00c80e9024a1bac2068411091e02fc5c181050dba06240c786cb044a01da606c4ed0b9d2e7e0ea826703f52c5e5568b16812b130c315828b03ba02540d885030a52082c10785bc955f05cc5574b3189e217bc5484a8783a2131c642490599ea103a438c871056e0064065890490570adc084810712fe00f4415860913d60ffa482c90516622a1a482c871056e203c482880b091a10b41e08804920b0adc00c862d06d22412598c1d90c560adc06c890512e223c4598834493bb008408443c18a2a0d7c1e089dc96131b4c05e490581b2241245fc477161121c645f876b10e2203c3df801901d22bfc31e8b9f102629644798465036606dc4868403128a20341ac80a1014a27ac3b182cb03ba081c0d84b9f8fae2a74403894b0f4a30040db880d0986162c27384e3100a25d41a58505102230341e886b5005e0dea4a5c2d509022d94524894a95ff10dc4024a4b8296103a45fcb1d181e2bfc5258019117d2bfe00c8aff086e20a44604aff87d62e7c57f88c0981f1eac4604c018172320a5d7c38310ea230a54bca590f5d21c654b87bf09d600640748baf102626c40d989450146029c4c28871101612342074baf8fae2a7431e880709d6006414880e9130a202c246842d16762a442d188110b0a2d943d280b9175e06cc0bd86b71802303a5b2c48105aa2924337498581b2261254bca970032292c06c84eb13092a5e00c8a9701b222fc5b24a9789d6006445f8b65130b18b41b488ba917f24442408985149222fa4fac087096127b61e484b2918b0d2c63140558ea216a200cc9ed102a006402a843f10b2219c2148837073210a4433883706be272c28a82b7017e035407d841308222da424785f309e606ec433883706be14543bf884d03f60804127826d10d614c44628c630b2e13441d089f506a50e661af89cb0a2a0adc14880e907321ee40be80b906320b7415381bb09e617cc25f840d0822123c497439986be21340748125152e00a41bb837907322f3c603c3e5014610425e7c99d171325145bcc19f09e52c6e0fd826704e601da54bc2b712fe040c0b4818917d2141a541c6ab0dea072a172c63d05ca0b1c16281a11a6d27b606589ed091a10fc40549ed81960064407842913da02fc06c880b177a20124f6c0cb0032203c02a82b7085210fc40588050a2a0d7c4eeca8105ba0a9c0dd8bc4935b00f44bf8103031201da065c0cb077a2306172863d058e01d4460831690330d1c40c497f807e063c0814939831234e2283cc4912fe0a9a18dc9390205032e31e8a9680ab006421480e900aa0c6c40a87bf101e204c52c843f1016032c402431b80aa0064148831b0852141c3e9886d0f7217ae0be847112f202e464189dc8a0f141c5bc45db94b21f42283c429115210fc0748bcf0a0e0efc2f588408a0f12345a7850714b22744495846d08ce176c3d94507891a1edc28388348637015400c8429052203a418d87d30f9a1f143e88b4f0c6210fc3e487c3091a2cec1af85a308262eb436d8b82863710a40928019052203a421f831b109a219c42c85170dd620dc1af840d0822269c2478b830dba1b2c12881c3062e08e427a431b8032015421f88a906360efc42088390bd7301c414431b8852006418d883110a617ac432431b824a03a4541831a8bb718c461a8a910b460f660db8b0e8637215c41a80cb891a0c6a02ac01908520a440748055100e20543df880f0a2e0f643d2843f10161234402835f180e255c209840d0b4a17c41f2890f02961b2c36e80ca87b3015440a87bf085200644078517100e10fc405848d090220141af8c070826272c20689a70b4616941f085f10802243c1a5814b17120dca0c3c66f0cda15f4351405580aa036405f801908520f640c3884d0fa6219c42c87b9017225e412b8251106e320c1af86b50837123c209418780aa036405f80190852061c3e687c9091a2ef43e141878522006402a80d9030e0f664f682d500aa03e424089ad026e191c0564055803210a41ec884d0fa6219c02a87b902fa02e4641831d0632095c128843f0d6a216441b848f02962ef202ac3d90fa61fac16a80550c0e180c146828b0e96014c0db88610b16106c466405580aa1faa20dc22309c6176c35143d980320a4421f83d90c06106c0c389ad890227b445fc2d5135a22fa1ecc43f003210a41ec8c2b0f9a1f143cf87c902fa123445487c312ae301c5a7831910ea0e0c2d18b1a98570f6421f80190522061e0c38bce981f0e0c3924187885212340c382ef01d2303c0be8979156e095c5d74c0f8852123407487b30f520c6e1af86eb0819061e246890f186e)) (q (ReplayFast.packedGroup 6 0x372e2c6857914c137262438bbc977300b45dc4c8f8af6323a697c41506cd146628c8d2e990f03144c98b69190e104a6e3c2dd11d537164688ca0965718c430789c90cf60c5c49585c51655370e24684129b831fd43364d798caa195c1d18d79161d1fd623b87f492131a744844d778b2e35da610cc2109cd36fe0398637136219540da89451b7b134c6d04af589022bd2108c243042136ee17b82c5046619ea620caab188136e62968b738c462dca6dbc40f081a032453a4db58cf219fc1158b6e9b67074458d4cc78a5e331a49ac6270a5a24d2676c183087612b40a78ab70966196432b839d0c66230a5c5c183087611c4567822b08d6196432b8b8b09662adc1ce8633029e33b24e0c52d1381039e073810893bb008c4ee4d2d83ae34b26d8c2df10f9341e20087ad1a0e182a6d7c15501c536b603680db06852d9e3248b66991318dc6444dab8c6e0b1409f8317044e220a6d4c14d1ac1369e6a280189b4b184c1af851509e530460a18c109b470e7c26c4c9d877e32742d44da1814e17d26cfc2df132536760ec897b0c0e13fa69dc2e11a75366e5bb883498c715e46314a15851a28526ccc06904e62e3a6a7c08701de033c1cc84b30db6111439d8494981330246a781fc9b2f02fc24384129af7342c6bd49d383b2274a4cbc99716ed365605f8d6092d317fc4b44d9392ce18d45d64ccd8c8633326c8c63508da22225e1c19f0d4d2b4e24c8bc294db2b5c53685730fcd00ee01d801e94d72b4c535857310b9363e35a884711052f5e47c858917ad363628784f09b171a5c51c4d8985be1ffa6c3cc611571154e2a982450b752ae61ca8013157136160c18ab69b0700040e64d81801a00143c54d7f93a2217a459c295052e07240e3899a885f10bc4594b2b925627441d18445165535f649384009af715fc2704d798a7635de25e84ee9aeb144428987c29ae706ec5164d718732220a5aac63d16aa24826b7c5fb07f935b61f1840c992713146494d6b924e0d6c1d6821e9ad30d642014d6788060fb468549d793ae19ba6aec4730cad0eae01e83aa9a6f0e8c59c46fb8a2a14244174555949e248c33d82370a8e34dc2d386fb0eb1133e42b80d90f3506be2aa81af099d2ae600580151571355e0a082969a6f18f469b8a4e9a97070414a4147828e0a5a684c52b1ab921c61de88708a1b187c2864ca98c4e32a25e7c6431a112ebe55b8bae94e32f3c5384c958b323252688c6131a210f3e1df83ce950f0a2c5434bc58c3a2f123a7c3b90e9d29f630b8a7c930b185c4c24a3f8c5628fa280c3eb0a01316e15a8d4a93eb187462d49ad800a26b2286c50d13e92c6e0078b1a99530adc6544c238c56355a1d8c3b118453596039829881b70a3406d4c6185aa3182285c61d0a1517b632185ec873717f41cd48998a5222625f3c52b17cd32b623d8cac98df06546374721898e1c8257cc2d115f1358603982969a9b18946a64d438c4a350a46ec8dd111d10963118424882f188c20b43b789a20eda2bac5850ae932062be8c80924f0ebc49341e1848207826aec4c311f9356e01f81fa9ab3148c0f74d538046037c03b4d5184ba05e60bc831c9a9f099c03b494f8c5a253a5a3c3170632097412a8b469a7f162452f4d398c8a191c4734af585aa19c20b7c16f15e92bb65778aec9a6f0b14699c1a5039934be01881ee9a47179c2f485730b7d036e06d81170169345e01f810a9a23140c1ae841099eb021c03f837892f718ac4bd4cf3964e2ce2670c19f149d331e2c085e893db27b42f243b38766088a65dc2450b7d32ce2c18670995f08d42784c8f8b1e2982642c5950bc531fe1f485f498c713142714c61890630de2c7866e985b1e3c460482b8c76122c33e40199056205400c8801109a2ece5a882df05112bc601e835915e10a2614b80a305112dd601781bc85130c5c18c8295010608a41444b6398c20c725a3c16b17b526162ce8b749223074c0ff48a5898a2292415c01910561fb44888813130a2d1c409880b07d627941fe4b47902610fc4c2880a944f0fb45b149119056244440249298a3a24a2488c82b00321fb4488880b085a201c07482f5091a0a5414b867f033e031c0648237128a1aac4ab86c692230064415843f12220fac1fe84650fda1e9420280e9100a10dc05c82f5052a0a5c0cf8b2f144d20ae41580e905d62ecc5a388950146252a5edcbdb0d8d30ae25a85f4931b14244c64c0f833e07325e7c3bf077a19fa5e2c42b0a320d7c5e24bbb891a10ac5fe4b5596aa19f25c4c3ed0a72342a1e7ca670b4e1c743ac83cf0d712e0e21684ac966311dc685474f873a1d3a53ec59d166129c65ca8b6f0cf528e616a8a7093eb0714515474f8e9e15b2415c019105526260b98ce0930b0bd465c4187830e2a3430086471311249e00e835a90e30e8c22284ba90571fcc4604399810627d204ac3f3124e02d200cc871012a0adc40a882b0f7205f400c862b03b20c74127831905ba357c4af80d11975006643888150032025441587b910ce20dc1b48bf110b205f428a843706320d7c05c8979073202fc20883e10be60ff42798465033e1abc5f5482b90e2205400c8095056e1dfc4c2862b03b220ac06880d50fd628e401e874b0516132c6424a39856e1dfc085818f173e01da4c2c12510ce261442c8a39106e03a428a835f073202fc20885f307ca) (ReplayFast.packedGroup 6 0x5f44bc82d916ee09542478bda96330124431856312e711c432c4285850a21944b989b10f652b9e03988f30c6e11b42338b970bea0e040d184c092e725cc189828510ca1344024886310821de441889e307a210dc3f282cf11e618dc2368467172e2eb4392872f0e221c5c384835306f60dcc1b28ae7044a23fc09b810d19a12b9e3a88b9715ce173c2d58cb905f219dc5e386c695cf01fc0f6825e9413352c5cb892b0cb211b43978ae692e70a14432804910c6210440782d9172e25cc375c2e305c21bac47949738092218c407828510ca2104643496184aa0c544b98b7708ce053c4614285850a10043028d1d0fc90a1658c880f14122584024886310820d2c41889e307a210dc1bd87e519d61ecc44a80bb05c60b8416c82850d692c664b08b18967b351407c88e894132584024886314121ecc3a3880f16331f94546c2d1154d258630089611bd5282650482d30fca29a65468cad1a1e2a9a504c7e505aa2a9c321818690e30734475475d84a62d722aac69911d901262aa87cd036e012238ec47714d90a6e31288430535155650488650e3a1fec3ae8871101e09fc2e08a690f2e155458bc2d10fc9155615c81e700e61de419c8341032a210c433863d0aa929a6438880f01761ecc2408a730fc92826024884114121e5c0da80b70d5e30f46018d9111e528264d887b30eba21c4407827f1412279a3aec71d0ff6079c438880f0b8201cc34e869b10ca219c318855585ea155238ec871101e0124420871d0f2e1d7434e869b10ca219c3188cc48ebb21c440782b304fe1d741a08a6914121eca3aec871101e1d743d98a698e3a35c23aec2b30ef2242c3f2471d90e2203c38e830310ce18f43bc88b700f20b742e0807310820b146dd8a8f14d219ea38ec71d0f6621c440782b310e2203c4d888650d3a26e43f2471d90e2203c159827f032228bc433863d06d21c74159807305ba0bfc487867d10a6121c31680d917b223c43ae471d941233f2130c03d040902260e881fc80932c5c3d9885b10e2203c2e0896d10ca01240c888f308ca0984433808910a61b8e1f5843f07f909863bc869b0c6e19543f2855b113e210c59e40898c62243c59d89d1047211b42338b190e39012642d80490b021f92024c871101e2c5c3d9885b12da21943cb8a0911e6119c23680b70b8201cc42080490d36219c318892b161e14ec29e8541186a2cec2488c7f0dc6284a024c871101e216c58b87b312da21943cb843b11e6119c23680b70b8201cc420877919e6219c318892b1bde0b743f28b0f04f22cf429d853d067205a447f8c351676089424384910946214c1f58369106231fc36187050d6a01240168bb9011202fc130842703ce18b415e4c7f80e631fa6f7c63108ce11b403988410cf614ec5874cf3816e1ecc438880f00e621046f782dd060618dc3fd8cf30ca937be438880f0ef21f942eec69b04f20b3c2ee496d890215f434e896c962f2c5c42d4d7181761e5a58bc871101e1f9448489b110c92426168890894732e9458b4871908223046f785c100e621044338df11ae21e5c0c180b706320c7405d822b0f662ac451c88650c6e23cc32a846d08ce363c1cc807f01ea353c20385f50a7a21c45874d719be605cc6b84df386320b8c6b8cd71024a03a42e08073108228e443286370cae19546df846d08ce2c3c29e85410bea0b2c0538115017a1b4c3714a398d2e120451c87e49ae337c46f787fb0c4e170442087b312f205f444a82dd045626c4171886516c6190c34b868f090e35c26f8c437106137be42082be9bdb1a5c47b4d4b8c6a119c32949e985f6352a463c63d118d177619e88ff0b6a17842f28691090e0f242ee89e9096137ae32386451a2937a61e984b29bcf18943464de586820cec180804297172e2c44a4dcb8c861f34431825912f21ecc3e68cc30fca34de2408cea8ebb26b43ae4bb3856e0a2c0e88d5b1951112615b80d1051a25fc65442bf80e62eca094c80f057e33bc3fd40a98c6e0b7c30a8297058e04fc18c86550cae02a422481291a6d343617a82c6996f014c09e432790c619bc41887e50af6163c65b8d0d10b6170400589430c8e249c00d866f0b2214c41e88327049e086c0db87cd03fe081415b81e49a1b2a341ac8943001532de65b8a8d1a1a191c55387e4996f1de41ad8943080218041f7834713ae1f92193c6470cde156c1934c878c6e19542b38c88978b18c465b4b898b020b6a5b3c6110a2a0d7c64348938a4e184c0e2835f178a369427a848f097e32fc14c8239018e224a391c62316cd1c7e57f87d7036e049440680731026201c31b88f303661954232846d08ce372c402872310162e244a280a7180e17d41af853d0e3d2e2607480b7088222245c48bb68e4701cc403840507d60ff421f8789016e1adc44487231bc714f42fa4dcb880218141f68dcb09cd37862698ddf888e17d21f8c07307e2107424b8018930711744c14ddd80e618f42fa46878a5a1a1a069c3f301a6108a449c9a71125376e0ca8340819b0a6414a814b0199248e6dd8923058e19ec2a381a1014a298a532cdbb05ea248452789230cf6028c0cf8a649bb3344c3c24c8f991e1f5a1fdc395002a002c0098343068e0fea6ebc5fb1571303e0f58c0e920b18644824dd58df207326e9c59f038613d26e8c02f1b9f096c0f74dcd85ea2d52588c63d1621))) (q (q (ReplayFast.packedGroup 6 0x1dd40628465052201943b8819b032e048c49082990e961a3c34c832f0efa04ec23684670c6e100c1fe83af07c225dc2fa8539034e02dc44442ad804e008c20f848700de22ec31282ac83331d843ba81990efe123418a806e872b11dc193839483330084011810513ba003c002800d00da0194407875b03320ae43b281b70eee1d1457c89b10ef9203e0378021004604140078005001a1dc40c882bf857e1d8a3b0c06d004e008c3b0476980da009c0078005004600342148a3b085a1dd43b0c8bb083e189424f84510dc518363ba88bb083e189424382ad918e1dfa037c76900de189c3bf800f001a001415688530ec50ab63b4806f0c4e1dfc31e862d0eea009401182ad054e0b7448742ad8ec21da403786270efe0ab43be863d0c5a1dd431580490c1a17ec0078005001a0acc15a87651b02145c5478dbb13a202dc0d9846508021c2c1a5876f06be2492156c2ad0ed201bc313877f0c7a18b43ba860d05a6216c34e877b091a203a42dc76900de189c3bf863d0c5a1dd430685f70cd619b465a847b072a12342b9880f0ef50ab6002800d001e0ab43ad47618ed201bc316842d0ee90c7e2fb869d11b50ab63b48023004a0ab415382dd00de189c3bf863d0c5a216a156c769001e0ad405d8d8080df1da40078005001a0c7c156874b0606312415a8d8100de174e05d875a80df0ab418f800f000a00343a58bcf00dd0ab631e831f00de1da40078005001a0ab415982b50eca360405d875b05a612040078005001a06dc3a28a690eed0ab60138025001e0014011800d055a0a9c303860305ba1d8434e832306561dec4328d810176287c3ad87791162174c28148658042008c08147618046009415382dd055a180c013800f000a0034483875b01761d845f8885b921e1dd218fc00f000a00343b1831f10a7183c065431f801e003400287630ed20094011831f054e0b7442d83190306360218fc06f001e0014006874b0c861d8c3b48771063e1a5c3bd88530eca0adc6c0838d03061d1405d80b7063a1d6c12a8481156233ac35a886397ba1dda429c00f001a00143b1806f0e960c7c34b877b0c8606dc12c877712f21d6c69b8744863f003c006800500de1da418f8765056e360405d875b0dfa1d9a18fc06f001e0014006874b0c861d8c0db877700de1dc40078005001a2ab43a28b590eb62eac44a406f8efa214c3b5806f0ed20094011831f10c60a9c16e83030efe32e43ba48638c1218dc3b482b510c50c7e3be88530ed618dc3b48025001e0014011800d056230a416e8325063e0c0c15a877f1b02274405d846514321d6a429c06f0efa214c31b800f1b021da43b888c1112e0b74505860910c711045db485b8042008c18d48538efa00943b480230c6e008432a86570746119c4298765056e07ec65e82a690a704fc0398771174a28e455688c3014e378a037c77d0c6e1da403780270ee2003c0028023001a22ec5f883eb08523604213876f090e260c05d875b0caa195c66287450ab60e8c232846710a61dac167813702d22ddc3bd8b0f04f214e410a821c90a718dc32b84670caa1dc409f8897159e2efc17083991b1d203e013802500462a4433e86790ef20b742ca862b0a06181c15847fb80e620c23f2c0d5020d1f360f882a6825311ac5cb81288f6714bc64947978c7a01cc491431580e6231a094cd0519b90256313864306061a64347404982520c543cb809508ca012403987b3101e00644798dcb10c91ece04a84650f6623cc43247b38f66216c03987cd0ff61f9457c8867106318f453247cd8f66216c024886302521f3429183150f2e02543f282b500e61de457c82d110ce18f449182dd1082063441888d30671210615a8337049e234c06a8103132a0a9a418c2d10b160cd40c881950446246c4db47b3825206dc3e642858c7a248a094c83110b60a14432809509021ecc45e880f02fa012443183150f2e02542328841168e0b644bc822b02522f6c429848f170522f61428865012a11dc23e8d15062a1e5c039877905721f9416882710af622f4433863d1246087416e820d1a8a0cda418c04910c60a14432809508ee11f468a883107a212043d983150f2e11944f187c1086e05a40be880f05722c5c014837b0696229258bc47708fa34544528ac587f2042a193c2d118c90c56562828510ca120404a428593ca02566f8828516ca219458b87b30ab602543f2864315150a165b2886500e60124431828510de2c5c3d9885b1082330c3f287cd05aa0c9c1898bcf04e2219c4c08deb116215ec68a844312860d2c18a8a9b153a0f344188a7917ca2202193cb6510ca2c5c3d9828510b61f9416a81b519860124431886f1082203c49683270f2e060c44b8acf016e08ac3558b9d0d7a30440a78b77006d0c9e5b28865009201cc00c8643064d2d960248863050a334c42d4af585aa361c2bd88b0812b2c5c3d980490ab61f9416a8af516ca22c435186030bee37ac3238057027a04ec1b481910316048c056809508810c56024886300e621040db8b2909b217bc41883d106f617442e5807f045a29bc5bb867d15460c544404b1997ba1ad258bcd710dc6214c58b883092af0f445fc8bbb091a11bc258895702da2e546da85ce962f21040248863050a216c2168c87101e0f4458c8865162e219c5dd848d025a12c258bc6430d322c5c3364c87885a) (ReplayFast.packedGroup 6 0x5ac5ed82e117c20c5a0b5c2e302d60c6250cc9b509b10c36144842f047b1a3434585e11a56059411e884b0619282e4f5833905fe25d24fec8b7067d27ee15a8a2e93d70ad419d8341050622da4f1c46514e50ca615c83290086277606a82a693b301cc58849d3856e216a4e7c9ad1383035403b4449856e11246138ca91272019c6aa49bf87d6130c30549bb88fa11dc56a4005800a37920d5c0050355210600288409353001459e429b800a0a6a2eec0050bb926960028da69273001449c4995800a37324c1c005181125ee0028b548d0300143404819800a20621e2c00507891dfe002877e92eb00146a240d7800a035a3bbc0050eed1dc600287708ecf00143b34043800a010a4aac0051375251e0028946855f00141574953800a269249dc005127524c60028930921700144854623800a188a47fc00511fd253600289ea8b6f00142db426d800a09b2470c00511c1234e00288d2868700141a14349800a0d221c7c005071d0e460028390868f00141a34385800a0e1249ac005135122de00288b6909f0014427484b800a212a421c005108520ee002883a901300144044077800a01da492c55b12e5248e05d879892230d8455f490783a60da2481c2d30902241c56e867091f71fb43d18a210ff9238e2488aa30959237e46f88f3000a238a47acc03016e195c32c8635036a3232471c4651031237e0028391017628f440c48db885e0e540ec82be89d713ac65d41af89d606ba2a9c4eb0aa501264e08048918f34b402447238e460122343c6870091230649a8048917b36e402448b596e60122454c4eb150922666ce804890ff274c024486f97ae0122433c4eb1a452196622804890c73444024485b92f60122410cc570091207e6848048901f244402446818d0201223ecc82100911e4647d804887170e2c024477f984601223bec8b500910e6e1cd80488ef7291c0244779913201223bbcd3100911dd66af80488ee3237c0244425884a012220bc41700911dbe51f80488ed7348402447699a3e01223b3cc5b00911d965f380488ec3296c024470b8f220122315cb57009118a65bd80488c47240c024460d92ea01222e9c8f5009116fe56c80488b772f2402445b9939e01222dbc8e3009116ce4fe80488b63291402445ad949a012229ac4eb115114ce4fd80488a6326fc024452d92a60122295c94d009114a64aa80488a071f6402441df83be01220ebc1d70091074e0e9804883bb077402444ff8b66012227ec5b9009113ee2db804889f316b402444cb899601220ecc1d9009113263118048898718a4024442f8a5a012220fc52b00910ebe2758532872b18ac02441e589d607920f1c4eb03c50db627585ba86d7140c024436989fa0122197c4fb00910afe27f8048855b13e4024429789d621ba144c5b10091069e26480488283130c024406f89d60daa036c4eb0b7d01962758530804f13ac1b4402590fe0122011c529009100862758534801f0cf419d8271057900361448d6102820c62002c06f0c2a00843be829700ca008c21f87750ece01bc0078005001a0b440d3874b0c861a643368cb50729008614b806f0c2a1da40328023087e1dd43b780e9001e0014006829100da009c01280210ee20ab43ad8191103e0ae43b289d9112606dc0d987790eee251426180a701460a6420781e9091a1d2c31189cf1a221dec2ca8cd6855b0a5c0328023087e1dd43b7800f000a003401284710cae17bc3a282ad0366067c0da87651b4a1ddc15c8271129a1de2156c06f0ed211ac05c84710cb2195c319800f000a003452c874b004e1dc44018889112606dc68287790eee273c3bd429780de003c002800d0ee20afa0d3c48d118d008e037800f1b0200140068771004602ec3ad8745059e0afa011c1a70eea1dbc1f582970ed20cbc011855b055a1dec2c287668047069c3ba876f07d61da40078d81000a00341b6877b004612042e9402380da009c0118ded0cde17dc6a3436d804e008c46b8b7708ca121c33785f7084d0cbe14b800f1b02069c3ba876f0ed20fac3b8877d016e0cbc1b6841f08da119c32883af172e259c44481a318fd107e3b48027001e0014011800d095a2744243874b0c4a109a1d7c77b00de185405b877108da119c3288cc50eee2c3c4ba853d0a7601242fa85150d9a13c40e386b086db02dc01280210ee2003c002800d1a96195432c82ad0c6611b43bd874512ce320c5ee87650eee09d464c432f816e1dc40078005001a156c6a586550cb20ab4319846d0ef61d144b3858110c50ab6013802316ee121c21386290c4a01245c8877e852f003c6c080eb001e00140068d8100de185414b8299046a05c40c080b7033e1c2a0d3c06503331014220406580de185401380230c1a003c0cc8d8100ca367c0374065801e06646c08065000a00343b581a70e9602ec3ad8bcf11e61df20d3c06f0c2a1da44c980c5053208d42468dc305fa10bc255840f030217c41f18b3b0b2a13b43bc83cf14ea2e642cc836d12521dec294877680cb01bc30a800f0332360423282ad034e0cbc6b78064865f1dd44c9806e834f1194524406588ca236400781991b0201bc30a82ad0eea0314232806d093a019416e806f00da003c002800d02460b7c490876b0e961a3c34c877d13621d6c09b82cf0e8901960378615001e06646c082ad00da127416e8005001a)) (q (ReplayFast.packedGroup 6 0x2e0e1d1853b12f5197e649865e96f721b45bac86b16e70064067c0bb019e1ee2542c4c91509022e04581fa96df11b41a7c34f16cf1c444b340e78dc622ac073441386be104420983e5091e1abc35a4b658b2a0ab2096c12d1b252d8e0968b6496af04b45ab4129825a04a2006c12d001928860968a20969f04b46c74957825a255a504c12d14112b9e0968ae6815304b40544b19825a2c625a0c12d190d1bae09686ea947304b451c4893825a224a0e7c12d039d2a660968a98967304b46bc4b33825a36aa588c12d191122260968888909304b44244b0f825a2e6a581c12d16e905be096816e95fb04b45ed4883825a220a1ecc12d07b12b7e0968b62959704b45b74abd825a2bf225dc12d097526260968988897304b425c46e9825a1ba2440c12d11012ade0968c68956b04b461e4aa1825a30e253cc12d157929a60968bac837b04b40de4a53825a2e72505c12d174d1c0e096870293d704b45a049e9825a2ce2367c12d0d9d276e0968a78934b04b4599499d825a294a393c12d0e4d266e0968aca92f704b458748c3825a230a1c0c12d07011aa609686a88d6704b4359472f825a1cba392c12d0e491ae609686b88d9704b436546c7825a1b1a031c12d00c51b1609686c492cf04b44b346b5825a1ad2401c12d1005208e0968822923f04b44ce4483825a266a1e3c4831896015c1e348f5904207644b883668efb07643be48b38a421f0a426ca9b153a0f441b9837b005e29421e3c13b027a02b41e346618c8a191c68586010bfe100433084e68f1f1e3c4f548299216116e19d83410602234a22cc45908b5117e22f84610c1504b609688289093187c45948458c3625ea1e0c617078120f63108db6907310cc5b348078c7a36ea3f9c1431aad1f7630e88f48f8b186c4f447ab870e35ea0a3c61b028d0a6e15c829a8f1f0ad450546198c3a33222d9c48114d115c62898dd28a4b14946e844f78c32370a1dfc43917710ef615c8b10800b0acc00243bb80d226921dcc52f13f1006634e8697003104b60398aa1086e0eec1dc812d06960ef44ed8844877b13dc1df851d107a0ef430643bf825a0d2c21b83bb07720dca1dec84d09ee0a24096891f0f8a05042dc88b50ae223041b381bb0fe6342c6e38d4c825b247c3e284f7025a1d9441e412d909a10dc1de83bf07721474096884516ee12ac2e584650ab6158c42487dd0c8623dc5458ab502fa1eaa096c437156e0ef41dc84ab123e1f1442683bb00e604b43d585b3100e2c0c41c878e8b6713dc217827f179e16cc6198848923f0eec1dc852715be1e3c21b891f06e52a8631e8aa0923f0d2c1dd83bd00e620e65a78839081a0f841dc891f09552d3e1de83b9087e12ac232840295bf149c56f44f7877a0eec1dc807309ee17cc414851511ea10dc41c8373069610dc1de83b9095611941f5840089ef01cc27b851510512c0e21d8d8495bf10f458148f58862332227bc3bb077e13ba131c43b03062adc18e82630cb2195c25988f50c6a0e742e48b0e84c7060c21d8073156e02dc18e8897045611b423389610d660e04444899d0e7a1c1c3ab819f04c616a402f807f073213dc07a840b0929258621d82d908ce11b40c18ab7063a225c6c98961157a1afc01b8c1093bf06dc3e847df896612b40438ba28d932a2c63087de830f0f2c23684b2819f1bf43f54075996a19b42bd8c0a803301cc00c80750f12033c40980bb0f4a061c16a87d6830f01cc00c80750f12033c40980bb0f4a12040c3880d036e1f5c3df89df15be015c5a7813d0276099c4a340758d9201d45b9899080eb033c5bd86c9030601d44364b7b8d92060c5b984810fd60b544ef86450c8e317418e824f169d2dce3648b59830601d25a7c2d513011b2603980190d91033e0398019169e033c364cc2d0f39033e21d8b4f030601cc55b80b7063a225c1158b5916e618c44e882eb05de24ac5e2846708da363c587839900fe14f424680f5019e1b6436485f496e72dcc5ac8b4f030601cc21d8ab7016e0c7444b822b1b1e0e6403f808701ea12cc233846d0c6e0b7c4428b651a9e14f420385f496e72ac45a74b59969e060c21d8ab7112e2e5c16c86ea969f01cc00c8b4f0c9e1a8440a88070f121f5c327871f0f7e02dc4e8892b08ce0e8c2ad8b59102223445b28539180620342978cc719be02441ef4b6599b22c3a5acc92b0ab627441d184670c62193c38f87bf100e25245cb880d12ce14b42ce8b3b133a31fa5a7c64f0d4201cc00c8b590f4a1ee4495878113a2119c3d58acf169e2efc3da8465049e225c17680b7178a1e843d88d8f00f22e944d9879f06aa0f7c6634b59817629643ce4b5781061c140b7826492c709cc1338076853725d40ea896311d1025e609829a8123024404b821f12b207fa120c21d048201040fd4b5593ca04f2006c07300192d1e4ac821e967b0a346784b178996074c45e4b11832a345a024c4d9096a12dc0244add847216a256cc4c7069122d6011814111692afe26482890d192ace0a0860a9417282c551c18d10112a3e2be860c950b0a243454a65885e0da252dc94d0c1529360ec852a8f9b03543e6810294930cdc332833e938722dc41d49bd8d3a26f22d0c2fb0b42270c4754a4589962912523ca4f124207340608ab2948b0e54145860a947f009c5f84a3b8cd6120416b4a2f8b5e08f2510c4b700e6) (ReplayFast.packedGroup 6 0x40c6378029007a0e141528a490d3a100414b834b05b620cc4178a2d106d0b6e1bd837707a230f2152c2b701b60b6c152840106b635ac1c48214854b0adc06d8077054a26dc1c48b46855f0c8c00b82b7055617ec48b88e511d207dc4b5832d0582198c15785d7040a00f401f807712320d6c20082a5070b1d7c39f8bab0e950a9615b80db016a047424241f786460cb400b82b703ee07f4044820504c2075401f80fb00ee20ec2fc85fb18b213943318dad17120aba0fbc2b7064626a415282a703ee040a152c3850a5e005c15b832312d60cb44d482c101a2035407d81fb11de07541528449158a139c2288a490bfe131434f836d0d291146228849c889330e440c4391817e1844267883506be36942f98410870b14bc00b82b7064625ac19682c10ab6198c26d82af01aa03ec0fd81d5054a22a434f83850c0218bc324864b1232195457243858c161a541f6849c855f245c34f4017856e005c15781fb05360a7c08142af802e0adc021818d01aa040a00bc5fd002e07c41574017851a0a2c01e803f0e7e0b042fe82b70536005c4fd89c3175628fc3af4017856e00fc45b829b066e0cfc146828b007a0e141c78391129a181c00b84490e961a643d38637129226bc69a875b09ce0b3c2c94449851a0a2c01e873f0582144401f88b7004e18242fe82b708921d7c06c82a7084e06ec2438a7c88931444039835f08622612160c2b703b21dfc0fd852b007e16dc45b86090eea03ec1d5412f856e07ec14d803f13f901ee5a1886900e601ec330812f0a7e1e6416087e717920edc3fe8a8b0f6a05f44bc8895045611240f3841f106628fc21b88550ada0d7c67a88828adb2d440b987fd063228fc0a5814f177a215229fcb4310d201ec33080bb0a7d0b065a1886900f61984160853f8f6a120467587e6858305f44bc889504560b04224c7cf155e2b7a160c89505ba25e4127807b168621a43f38bc9076e23f43fe8c590c0e0adc44d883a825f20cc097840500f6149c28a83670f9e2084581412f968621a403d866110aa0fac4198ce70a2a1f3c3b78b0280f7217403d812f112a25e4115824f17921ff405d885302d606dc3cc886b11061f3c15b8d25176601e40438ca9051a005c280803d10aa20cc0fd8b6b03b104be5e487fd0fce2d0c43483130f6a0b542408853036e21ac3e781b50c8622c45368a2707da250c5698963025e25345c78d99003632dc0ea819b01fe07ea097cb4310d22f243fe87b50fce0b5432188b114da289c21483ed0886189c03984490c161e6425a8183016e17d45df831d0d621b3403f8399080e03d203dc62f10ba2d0c43487e7188a156c29f8a8b0f6a05f44bc8895017208ac5ee87050e9a2f7c2b6807b08de0b040974c4590ba06d45a1886918921ed405c8c450d6e11a4237863f0e4931263f385ef0c5e217416a88b114da250c1a58d2509b1311642e817d12f2225405c8bdd17d610dc4194b438c6e2d0c42e8c3f8caa15845ce8a68968718dc41984d1187e1f3c03984370cae119423686550ab614b428a8b430f321b8c42a8c0b06be29a438886bf06a61a0a5a1c0730caa195c2368467187e02dc5c186a7123e2d0a61fc6370caa195c4d783a308ce052261ec35f10a930e61ac8c20985b0e841ce8372868f0fbc1a34b0397921ff2175c2eb1655262e64186b48dd3021437484ac907b0ae441e49158a76195238fc71f0f49243e38b8966907b09fc19b463b84d625d22d3c2f5018d0f3e408880d122a1832042c08509590d8e0a084e2818f264c246842d0c2a262c487867f0192031c2f8863b0c72165414a840d037608dc1ae84ed06d20f3c28284ab06c61b1441e8acb0d760e7c1bd8b0300650d8e2468615085a243c31d867f0c72262c0648295046e17c420684ed079e12ac25881bb0b2a0d741b4850519720d8c5e3817b06f60e7c3984085810a12aa1b1c05f091a10b4487867f185217c431d8639081a0f3c1b184ab0e2a1c5c3978753074617442d34c29891a0e625b6c2eb00191dde2328c3e8127165403c82b30d3a001404d80930bca1ddc2ad84b70b4a168c3d484d9069a29ba538c63d0c1e30a4487867d091619ec54e8a1f153616645388a51079e2db43d44c29886e1ea2488c0c501861ad42418717122101d644780750cd5308e0158dce949b0064638888f090219a23bec0190d450a1e68d8a8c847f0e540ec877d083e29341cd8161047e09b44b18286981718cc32a8c098a7a14ec5af4be7980e25124bfc23719390156397805481b703444bf80db00ed270e5ed89c297cb2d445d286b504a20b9c18b4bdb85160a343a54bd788ce230a5e6c491091629bc2b289da930b16745b48985179a13d2110cbdd02de088435a42c5858a0c5c18c80b7044e0684357816e96bf14545af4bc985be00325e2c50914412efe039813f0bea029c35686ab05960b1c11886c6939b13841d285de8493138c2f0824913992ee644d8076975b01e44244bab886212341e04ba7911e1a32087c10f02222222121c36705590236111821d011a055e0ab82429393183c4e44ae18cc22b82398c4750d521cc2599c06d00d20f7a252c4a50632020c5994243848601da5b5c43106be142c1ecc1bb16d607ea08fc407023d05260d983d90a820b2c1628149014a1ab25cec0731b7a2f725cdc07317311df61ca877c97330e0444484c11b41))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d043f341bd816e06f20d4c5771a7d05e66bb88c282bb199c32284c9084a13ec2d8868b02ca08440d685310352105c20c8450815702ac06283e882a71a7443341218c1217ec1f783eb1b5e0aaa045c08b01f70b4462a40db953a1ad2023c469008e12b2047c03f007a0adc654884b0c12253415380fb07fd01760ec8395004a101415b8ca91096181c15388c7138101462f782c68077089c1614025804a10fc02e805102d20b7418c803a80bb009406c8d6280a3009406c8a3f0ee900ee01282b70c5a0364478801700a21d8c1468971142a07540ec80270075014606c82b7007a10fc084403b856e03641f980db016a2f640ae845d0241009601281d10516084c3f040258076023c1408627056e1f84012828d167a32a41398051000e0d6a028c389075a01445a340258fc200ec14082b700ba0d0c01281fb1446258c42589dc804b1f84140805d004a0adc5cf808f03b2054c3d7829b00ca30920a9c7e105020174012885503b2023c4288017101602665e2825d02f22f12012c03b003a0d2c04788510502005c40582b704ea00940fd811d096e18440dd84f109b216542ad829704ea087c15b81fb040a2e7c3138939053626b404f82a112b2176463d403b8132080c42a842f0fc20a040a982810ce6005c40582b7011209b402e875f0f5e2e7c029803b0535080e3f082810c4e0adc10181d9167a084c303828b118e1d7c511884b00ee03543ba421385020adc3138b3d00ba32a40b08a231b661d7a101c5c10132023c0324099850219cc00b880b056e084c6548067007e02643f08db3184a0a9204cc281195200fc15b81d90132080a109c2b7051a0a2c3af8213184a1f82109c28d05161d7c1b382810c4e005c40582b7109622643f0826104ce0a6c14b409984e61f82047c2810c4e0adc14f801105160744263805d1952309c0b08a17163607ec10980990a9e1eb404784e6853f0d9c41082810ce6005c405829f054b02243af429f86ce20841408017101609b43d78af10fc10a6e15b89ce852f09b43d742818502005c405885901d20b92140c01710162c7442c426d947e19cc044805d0c4e013408e8611056e25e421b817d112a0a0412782dd0c5e17bc0fd81bb09e2165434a868d090e2ddc44e826c850319cc044804d050232a4145875f0c06181c425805d0c4e0adc4bc89af049e215c3f081fb040a2e7c14f8077020605645068695003222a46a480648503017415b81e700f2019c0b58bc512f205f444a89af0fc2214411588571b66162c441875f1a4e30e2136c857003201ea02ec03d007e01743af41f38c220d7c218841107ca18445928b69046e06be0cf8a82811301341468089195206ba0f8c94b019506be068828d0142005c15b829103ce28fc4658859019606ec0cf82a715060574112830e8197369428584bf0d4d0226308803f01a20adc04483bb0205022601f80d1051a0adc31380cb055501360268017100a034414682b7011220dc3138ca9055600fc065c2dd0635022614680d11196043400b851f100901360658837009a00f401f873f00bb0a2c654404d819620dc00b8805011220cc15b805d03aa074439f804d195201dc303829f135a040c3d48a0d05b22f14352882f0fb6162c6a4404d835e0d6400f804d0fb506be0328c250fb5017606588370c4e022415b81fb0402019402e873f0516257c50b8ca9109e09cc4be854f0f5a2bcc047c3f50215017604482b7040201940fd80cb106e0d6400f808f1952181c40e84e7076a119410c88f300ba120441a40cb802e20140448a931065022600b88050c22022439f80cb02a70a2c5d982811951022600b88050b82079c04488c90a5e18440a980cb819620da0a9c017100a0adc01e87db04ea07ec0ea8611023a28fc0dd84b709e21654313867301d2054c08181691b7e0c6441a82dd00322e9a0a9c5950fb6189c25b80d5053e0a8403b804d003e0d2c26c855b043e06bc0a984590939054e31386950c922562044c2b702a60984044873e82a709d43ed411d802e0adc282850f0a2a14244198805105e08ec08e81530e7e0984127826d01aa259408141538a2a142441780d1051a14142878833023a0adc465810302a609b4102411d807a08ec39f80d1051a00fc15b88cb03e207cc28385f9023a197a0f8c03f056e07c40ae81fd03aa01da0f8c0d1051a0adc13681f102c205742fd80b484770adc14581d1142e022411d82751926084a025c611009506c618089dc825f2c944bf8b688097143c2ce8b13143d005e0258017056e06c4097833f116e0a8463741b1802e012c00282b700860c843e6404b8c760a6a00bc04b002e07544ba82b7077a270408340178582005c15b894f065207ec01e803f195222dc41d85f9054e034414d80d500ee03a40258029052e06c42fd87c683631d2c0d8820b0fd50a5e189829710b220dc436843117262aaa14bc0bf0bf60a5c2678a4907f90a5e5d588350d3a20cc21681f7891a2412025c9a9056e012c021832901aa07c4081404b809626a415b8337116e00fc0fd82a10205012e00b82b7064625ac19682c1135210a407481f7052e034406a80fb03f608140dd81d503a2019403b89fb0d3a17643498385009601341c882a50fb6142c5d58860854b2a5c42c429783ee0abc19182b7054e06ec00b82ab0bf6245c47288e912d60cb416089a90852) (ReplayFast.packedGroup 6 0xb5e1df8a52855710c41af8c09185a25ec2498d6c854b149c3ed40e382fe24ac3f5401d82fe1fac00e87e901c62fcc3f142438a6e090a071c17f0fd600743f4863103ee038c1ca862d0b3a2cec3f04281810e22020fbc7e90c120a34145874506b22782071c1f700e61fac15285c101c6167414081bb09ea13c425a860b07d60aaa140c59d00fa0a9415482b1056a22142ad828107d60374160874505430d6415042818f0a02fc3f0843513ea1f6a071c4d10fd601f40a0860b137e0f841f787e105ae0ad43c2843505020ac405f80e310c601c42de85391bba068c66a872885030fbc0a0828085af050430583ef05520a060ee874506b2328c27341f780fa148c28787bb072a0764159839b055100760bf87eb054a01f4039801d03ee18141f683eb03521f842718a41085a141433787db05a6255c3d041f78fd60a941408073058207dc3a2835905ae181c273894303510b5e039807d0c162acc25a850f0b3a13c40dd819f05520ac415982b5017e1eec3c281eb038610ec07a8c6d02e2294a0fbc07d051a182c55984b50a1e167427881bb05520ac415a80bf01ba1f8443981f685830a2c67c4281872a18b42ce8cff0fc100760bf87eb15121f8c039801d072a18b42ce84b70501007603e80170f0a0acc3f182a50b82257c1578609051a1d1405d87a105a61204458881d123200742c8813d02760e4c0c58122854b01f430185f7054a19843f18a8905660abe42d8d7305510a9631785ff0b821fa415287bb19a623cc4428b970fc606cc2ad856709c600842338b9a854b17dc30182ae82ff05fc152807d002e1e143f3862706060b043f48bcf1a250b0603e82b312be193c31b82af051a1d144a486570fc6119465542af8fd218dc03e82b312be005c3c281e700e6216c154850f0caa06ec2ad8563016e1f8c47986a708ca068c22484f3142a0aae3ed835f0fc10a96152817f0fce1eec31382ab0726192415787e90c6e334c32a87e30ab6131414d8359129a138c648802107c22b9a157c64900fa0c0c34c88ed084a15442a68a890042138a155c7e70c4e19cc03e8a5f07da192c155869908ee31d42c8840109ba0d6452d42ab87da110c31380730fd218dc0db86550fc6159c2af829b12ce2edc1ac8c8307f225340538c2b1a0d0a961c4838700fa0a943dd82ab0fd21a6468c89ee85572a24685829a854b05fc1cb87e70c4e01f418181e7002e0acc3c2895f01761e845e7847f0fd218dc32b8885016e2e5c4a484670ab6200c4b387e30892067c0d18c7f0fb6369447a429b8c6e19542ad82a0852f11ac6008b9712cd05fe14b807d053e297c0bf87e905361f8c685857f054323cc2328c20853701f414d87690bfe23040db87ba853f1a6c3248bf6853712dc0bf87e90b820e5c31b80730caa15842fa80a711e6111c5b142978c4e01f4181869b0c961a3c24b817f0fd212644048c1307da26c431b87a1176e23fc4fd844082ff01f434d85c1060619cc0398643012a174c47685950b5e080c3f184b702fe125c140c7e116be1f6a0bfca6d14be11f4334407d852e01f4140817f0fc60a6c14f88f30c6e19543c284650dc61f843f3855b07461f6c0d981490c1a25141f384450fb90a7e31b88f3110a11ac239897b0a8204ac165429b85361f9a14bc07d02fe0a5c3eb429b8fd20edc330801914762b8214bc29705c60b8458588470d690a5e18c8317108e09445ab41cf9616294a03ec07d0fb503ce0c286c680fb1f5c0bf8ac1159a148c03e81ef046a2bbc5638143052206140e7843712a213b4602407d8fae01cc0bf8ac1158e050c5668523050201f414b8abd163e1c9c03186bf0da603cc05e80350002029c60289d50a76167433a84c10be90a5e3eb817f05022b3414b8ac700fa2b040a18523155a1ad435c80f30d7e1d643c28035180a27541e884370a760dcc2d5835d06be2fc43f04297958e01f456081430a460a5c35a87110d7e03cc01a843706de27546168352852f08e42e685cf03660e841b883510e1a1c4c4e286c1016e00d2140c1b702fd09b60dd8a2b03b1099e2d48239045a0c5a109c4ef09e608dc0e541af816e06ba101c7eb003215f468c8c7514bd05fe3dd807304261e14012840502fe1fa411387e30fb60d9c21882031041089e31b8c3e82ff1eec1098785004a10b4113817f0a3a1f6a113c7bb004a0adc03987e3047e1f6c101c35f180e2f0c065417f8fb61f5c3c28025036a01cc55788530fd610b420282b706ce05fc1018125128a029c05280a3180e103c1af84890d02076402e87e7011e01e41e881fb0972093c31f85d1062e15941708afa84071f5c3d082d7168208420bfc6430fae05fc30489ab04060ff43d08777144105fe15b87d71952309c03c803f021605a449c83190f4205d61708afc80772ac405b8175058a190418c831702fe294c356803a8427084c32787d70876060c429831d0fd602ec313864315620c6416e82e1044e0974363872b0fb6148446b83d116ee121c222869508ea16541d185ca844f190c3f38883003229541cc42138fae1fa43ed8637058a0b8c05b80730cae19541d1855b0f7630fc56784670fc61a9c53c852d033e12fc5c1851509e1084632187e70d2e17b438e866a840729141ca89ab07fa1e8423e847714be0e2c146874507fe0d6400d87db0fc602ec0db87850f76005c31180250fae)) (q (ReplayFast.packedGroup 6 0x1efa194c4370651122621e8805086a1984334801d05aa1e9400c88110a4210041a580bb07fa1e2421486e310160f441b9837b06be14b43df8c0103d600bc224c9a511d510f640284350cc21344302860907de0fb421e8669003a0b546a487a50ec6006405c819d0e42204453086af142206ec47586a70a4a269221eca41086b162c00e44259a520f7a084c10718ce042220dc17b0d690ca61e88328875b132c0ee83950ec10e4631e8d0c870f1e742d3879286d31914629432d872e2982108c1d703f5080e31682c082bb0f542e8414598d62202016c02d1101039e0b882fd075901260bb87c0803b0cb43f583690fae1f6c21b80e70fd2057407387e913ca1f6c07387e900921e1405b863701ce1fa45cb801d0caa2524534855b0fc6320c29687ba803b039c3f487db086e00743ea8203028a01243c2821106430d2c4d941458fb6080c1e880e70fd200743ea84370a2a2e5c23283210cae19643e084ab072217bc31a8567028a1e8443d872f02f61b1a190c20301ce1fa400e87d50fb610dc23286590ac6159c5cb86570c6a259c38883530f0a084630a8515016e0fcc4cc80ed00622f0c14c42038fb610dc07387e9065a1fac1b487d702bb1f9c34d815d00920c846ec415d88ca0e1c073c7db086e0cb43f5801d0faa0da43eb8615179e1a6432187a1040602ec05c878501ce119423b847d14be14e40ae802704221f9c2d7841b0fc2189421f88bb111a379a20dc3690fae00743ea86151126032c1af87bb033e272c46882b90d4e22241e58b6a842300743ea80b906d20f443e084ab02f605b424382110c4a1f8444980cb033e072457e86a684231a3c34582dd0b2a23ac43e85cf039222020aec47708fa297c232864306d21f5c34c84370992057427d82110d160f444ff42038a3a149c29085150fc61eec3f38503040510660bd816d110105fe355817e882f18c449585610ad227445ce84d31bbe259a1f9c5630a362e821f0c545166d0eee43d81c905ce32fa1dac0351ab10eb60618147092205421cdc34b10390e4e27d869487231f6c024846509020e1e47987e8870b3654081437187d610fc49a436f8b9608b44404351846e14744948a7b06f60dcc01684ed14a10cb600e87fb0fa90ca61a5837306be105c2d684c903e2107c0f085b083530f442e5822d06f22f2c0f680330d761b14064841a809301243f380e70fd206a466987e28353039c3f480490fce10dc2908b970dc61f8407484d103520d2c1e8837306be18dc4d88a690da62b9c1f280bc8353039c3f480490fce10dc2908b970dc61f84200860507c20f44273855b0cb227542e5846d045a282430c8b8117962e8a073c0e70fc60ca44a184010352181427343298dc61f8400e87d50652039c3f1834b00921f9c29086e306ce1f8421b801d0faa0f441b9835f099207c447b869917921f5a0f8c55b09be13745b285ca81cf01243f385210dc60d9c00e84d103e21fac321832d06d21f5c34c88f70ab60d441a588f909b20d6c2c884b7000e0024073828f07ea1c8a1a8c521128610042fd83d106a10da600e8bc90fa90d46321855b0cc6172c2ca868b02cb1a340b2849c865b07c43f5864300921f9c29086e30fc203a421b801d0faa1854336866f0d32156c1e887d710f224b44ea85cb159a095435a80630d7e1d5c0fa834b080200cc1f08b810b56151441341f589b22ca425b85aa83e31b8c19687e081cf0ff42fd8605144e007447c8a5f06b6153400d836b055a039c0fa8536809307c437183670fc200743ea832300321f8c28e81b70f760124194c5a70fd501262e088f70ab629b44a1834b009107c63f481f1044e1f8a0f8c7e9003a1f5437183670fc203a421b861506520cb43f581f10b710cb600e85a70fa90ca637183670b820ca42dc8a590fd50ca600e87d509a21b8c3f084370c2a14541af897308d6302c616897a864700645704321803a1f5419084c9064606ec47582dd157e17fc30186010c5e341c61f87e286470a2445a87e3151230fc21788bd0c5e0da44868d2f15090c863ed801d0faa049428a83210fc218941918329038a0cb43718784865b02dc11386a68653145430a8cdb1aca251435780eb030e0b6c0968655097a14ec2784323803a1f5430a81b5033e068c0d987e311d613c43dd852f05ba165464989690d190c8600e87d50c2a20e40f8c35f1126301c0f8431b846a073216dc6330c6a259a140c5cd0502172a155c0c51ac90a9636c825b03d21b1c06680c9053107de30a8517115d05fe4cd899c81c71984336407d8cc22aca00ec17f003a0b743cb87ea803b05fc3f5801d01c61fa43f3807d03ee0a9415a8785151225b468942a58fb607dc3dd87e7003201f4152880905561e140db89031a250aae3ed807d031a1f9421f87e115122eac54742a58f76006403e8073067e0ce40b482d30f4202ec3c28975086e089405c8a8919062a7457086b508ca37a20fbc7e7003201f400b81ab1bb1038e00e87e702fe1fac03e83130c62038c2ad81f711a20acc34387db054a2eac3f042a580fa0acc3168a1512be23cc61f846508921f8a0fbc0e302fe1fac00e8a890fce156c3dd864f03ee183426882a500e61f6c01382ab0fc22fc43c2843d00620b6c187856b108e1d32187c3a1073a0dea16dc62d0c6201cc29e853b09e219ec33c81bb037e070c0a782b1017e) (ReplayFast.packedGroup 6 0x169c30d82790c7a0bd400e80e307d61a743cc851b0f1a0f4421b8a1f062a2a6c33d882b090e16641578d6111d602fc213835d06e60d3439788250dea360a157ca9d15360f44426834d14de1d0c17e89a684f3190c04a87870ff61e720aac58f05a209e41d98a7281c70b441938dc0812b1e3404a81551409025604a878902aa30543c180730cc20abc07186990f3a2a7454d801d0b162a3454584650f021f041e2cc0108350abe3cc869d182a038a0aac0950f1207e404a878902aa1e54157801d0cc2162c1388a8d123608743fa820f0f150abe04a878902aa1e54330828d07de24f43fa8197951a00720aac0950f120acc1e2879d00e605543cc827f00320ce416e828482ab02543c482b3078a1e7431e81e700e6146c54e8a9b003a0554240819705ba22dc33e867b00f216644408bcc832f09c4159895f055e0cdc146881d11fe1e2c00d8b9e82ab01cc00e827115362a7415981e705221e0457e8285036a01e405c82dd15060cdc516819703b20554153446985b22abc11ecab704aa1ad204ac073047a025422ac78109020b943ce8643155e11543cc82d9003a318454582d50b66156c2bd87950e3606d44a189450696029c05284d90bde12e222ac79d1b16007211ec2e50f3a190c039817d0b0e025418e831905ba08ac17180b9003a08f43cc86970b0a1a3463a85b10b5e1c6a11ec01d03ce05f4172879d0c86097457e86b90f2a1a9c40f84bf033e13c42ca85c70b2e1a5424384af08d211bc3924095812a11543cc40958a0a0b943ce8697047a1e5404a878c847b0b943ce86970c860c4c2be823d15c1161e0be8783063a0c6412882e315bd155645b8338894b0b943c444558a421e320bac16b02e90a7e18e824f0b7d09ee16f84a4829311b40a4423d945e1fd204ac095044e1e6c11e801d0b0a190c313868f0d1a16542d785b906be1e4c24b85b10e350256113879b047a02543c4801d0b0a190c425807915162f143c040958c8608f43138303012a0a7c2aa859504f61c6c24b84550f2633341af85b90f2909ee2c185b0847b0a242f6879b047a17fc324864b11821c6c2bf879504f617742c3801c8bbb1a24324864b0e3618643c4801d086e26c42ee87808c330e5c3c186370caa15845568657174a2abc5eb427b8d22212c13d801c8aff008c2bf89cc847b17b43cd86370ed2221c3c48abf05ba18dc186823d0f06008c32a83190f2a15a42b08aad0cae03cc233872e8bdb17b43b583670f2a21fc57145ed8512350c30c85730bd91866321830d047a1e0c0118a028bdb160c38d42ed8c6230741768b2a8bb32a9c00e45d7972e230a2e9c3eb06cd0da6495831d0ace157c0c28173163e2f5c4e840e381c60da43fa42e5963a0b922dfc4650cca27b22c0c35f134d0bc62c0801c845f0bc4475822f058516ee2dd85d08a8b158c28d83d10a8a16ee11685ca8b7318444c645b188fa37b2289c52f18b113be289859d07a20f5c1e684930ae229f433f8679038617bc2f88639159613bc397853f169115c6289859d07a20f5c1e6848d09221b3c25e8a6f168a15c22d6c35306e50bf61b28a510e2a00bc187872e82a3124417e8b2f028e1fcc0a845a98b4e2aa22c9c5bf16622b822c8c0150016004c1a245778c3e2ed22b6c661119902762f38ca5013a0f7a2a8c35f1015153e64d87bc8a9b184458945458a42275229fc48f149514f62338bd11a9514ae2368b00810b327c04286c6837f12fc0df8bfa8a4b27e400e451f91c20072288c1d90e15104e1af8c6b0c3a289406281c70392104a279c3db0bd10d4613c801c859b11f44de427d8e2e1ad2123c24b048e0cba0d2c2b9034a25d4182826b067100163d8800519a61eda002c00503f30b4400e4005800a1ec20d2c33b06820c1c0214005800a1ee434c864302a70074336832703f1001600287a305ea169c31e861503ce054c60b892111d60c5454e8a9b13b2122c2cc8a5d059a06944678d3282a7169c17a863d0c2a10ec0738921052a0c544ec80c10b321ea41a8834d1049001600b87810566007413882d1078a1ee4279833704fa00140a9427d8566005c0ec839510b60a9c4af828d02aa1d6c13e819689e7146c16e88b700f229c20a9ca2d012706ec0fe4005800a024c0a985030f69054e049866109da0acc53f82dd003a09c454684f3066e11944b787a881270194002c4ed0c2e0acc1e2869d04fe0014498833905ba0bfc18088b70136054c282852f01761ec431e867d012619ea276c2b3078a005c3ce8b7305660f1400b879d13220acc1e2886b0a1e140c43087eb096e13b4281c01d09e7198415982710b162a3407d813312a913b615983c510c209c44c081ab09da156c32d84d9136a1b22276c4810cde32843008c4288972d9c1a943e387c617d4225861889bb1f245f8878289b700945f887c889830f843974489891212ca249c48b16c1122622284b081e705cc079443d8fa21f243c18d410f3d0f3e11c8cae839708d40e541658b5e0594591423d8b76132414485e1101208f2186c5bb09920a24217830d00861782194c435087a122445f84c509021e94402843708ca185427384e306960fe428280bb01720ca420283cf07a21fec1b984ab102a0d742438be2879f134440883cf0a5e1efc0e28b150db20332194c505100a10dc14884d110160d9c2d38815065220441e7852f1126))) (q (q (ReplayFast.packedGroup 6 0xb3c19b8843009e2d52120c29910d201ec40888ff03260074167805b00f62044135821b003a22142ad8dc504810a6603d86730436204455588ff05a60c144a9421b820e01cc15987fd06260d84169801d188209c431e82f5043616a419988550cfa0a6445886450c8e260456a4299890e0fac240864f076e2b5c3b68119023635f422b421b85a60a64536821a86c321a400e8107059e09c431b82b30ffa01cc02d8799024a195c5d880b708ca11b459387fb110a21ac2ad89e916c608744ae82dd0a72300c56a885d07da14b41fe85531a9a110202dc05b0572041e03d881080b701ec40880170ffa016c083886905a607dc43585a7087e2152083c07b1022005c3fe81910c9e007446882cf19ca279c16e8385007e210c34f405b80f620440c883bd020e042c03d8811007a016c0adc2cf0039016e03d8811002e1ff405f81911ac20b74179833700b6056c02142f3859e339214cc6470ba909962b6801c846f1984665421b85a6312c33586450c8e2b5206bc2b900e2063406b41f78d3206920f7c06503f9072611b823911d505660a78da880ab10dc28484b71806015432c84d91a962dba02ac073086e10ec60181b5085a158c2b48945082e04b466d8717173a07241b0863500aa16e2055c4370fe1025e10d801c80df1fb401287be80c71aa43a4856e805700ac03180e903dd018e30a89b100c600ac07481c510fa0bcc4ad8db1036606dc00e827d19b61014216889300de20d440286150a2e071414c80bf10fa0b74040859515f21a640fc8097073a1a4424381f680c700ac0748615038a293c13e842d112620da015c6150a2e071443e82f30532293c4ad808102b2018c3ce8ccf08760e0c436863701d6099405584a306fe194c29d8c9d0056021c59040ab818a0ebc25984890e761ce423680ab09810e0e0e28a4f00c61e7430a8ccf0a2e21f427a8b7486ff071461183d11221018e0ac806303df18540e2846a80c7056430a8517038a21f417982dd0532293c4ad8db101021654667843b03de1a44243826500c600743218de70dfa106a132c2f304ca0ecc3638c9d0dc20dfc31f8547142507be30a81c50532031405f887d05e60b74527895b1b6202042ca81ef090e0e0c31286950c02009c21343838876145c405869b0d32215442b8597184618dc36386cb0a561cbc39e8d4b0b86171466083ae83df18540e28ccf02b2145c43e82f305ba0a64527895b1b62143438f869b00c6145c43e843b04ca0e0c2568615038a0a640628ccf12b602041d9886908ce07ba132c02b07322c820f7c2f3134a230c1f483e080c71c7c21d8081038a145c1488169030203c403181ef0e0e099412781e70b2e171c2e2801d0956146416789f08a331edc6a5846d18a114360e28aab09eb308c64189a4876707146118b771221056643e82f305ba18540e28299149e256c6d880810b2a145c4d881590f120ecc40980c50876190c4058de709ea2aaa0acc9b102b213ce05d879a82b313cc43e82dd0102165432186991bce1a4405d81e70522305433682bd08a2056419d44f3838a293c27944f582ee07142cb8c2310ee244446183d1091113ce05d879c88d706cc2c3441b8f0203143d743b385be244a13ec1b3076503b62bc858d15a902060e2851711460204216861501da03a421b84f506c21c6436f827c87a7214442f8d410f6107de0f786af178e1ad2040c08103ee12fc0e2861517ca336c35743af946e12c213ec0a30199020613e81f7097a12fc2f781c50a2e21f4286861501da03a466d8c830d561b64066889314d2185466d86d9019a169c00e8081054a0ebc4348af910210ebe41a890910090a964368815121221aa040c615010208ac152427d83ee17bc28680ed01d209f442f89af0b1509f643e850d04fa0b7c406427d84fa1434327851710fa0b7430a81c509ea0d740fb84bd1146052c05f80ed01d21a640fc809701020e7616e824f0456096c19e86b5032230043d8408196ba07bc2e685cf01020e741da856f0e5a1af204bc85d0d32190c0f3882f075e224c42886251bce224404b85af14d60a0c2798d3484fb143459a886081df10fc3128027117503b620d8c5f08760f4c0e285170c2a333c45181f709ea21f425a84bf0b620d8401880ef04fa0edc0768c3b0696139a13ec51708360714611861504fa333c45185190186094c4c5427d8a2e07146118615199e07dc27a88a3097e11ac1b080c304a609f21e9c41b01de10ec2a681c50a2e185466788a303ee13d406284bf08d616c41e983608b631aac38a43d38a1a217c42e801d0b62095c0c083d3101a278c25945b1838a228c076887c8a9b07dc0e285170c2a13d425f81c50c2a333c14c80c508d618540e28299097e094c12d848288d714645a540ed81da03ac590822b090503be20d81c50a2e06dc43e8c790186030407680eb01de2c840fb854d0cae08ac64184bd0caa0e8c35a874d184615aa20dc41b0a1a1e5220dc41b0f36162c094858b083613443cd81f7180211ac2f784bd104635744bd458b98f2028c0fb84bf1289161e66d8944883714343ca887d05ea36c400e879d15f21e221d9ccdb169909e62fb8278870f189c04a4315872a025217ec4b70b3a186c5be887b09260d8438c87170e122a642e585cd07ae097a168c5cb0b9e2a6438b86bf06ca0de403f8032855f19cc04a8787070e) (ReplayFast.packedGroup 6 0xd2c2f880a3080610fc17341658f4a05943da85e30f4603bc3d8803b096e142430881b708d21e7c0da86f70d5e084c05b878117a600920b2c5e30f461edc3d2803b04e6006442987b918ea223c6f68627147a281c0b282dd147e19d418c40f3925618c433d89c9088a2e0a077c7a501e61e7c01d82c10f46214c0d987b9039e1e044a280ef0146029c173c7af0c221ea45e9843108210b4635a86bf014e028c28b8611158e09642168c07081e0d7c2538c0d0769073e0d98aad1562073a077c0d901dd0b0630881c5001a31e417381b30b0e2c2c241426b838a161a11ac3d1086e0dea0e8c2d9118503ce2f187a300761e9442987b901e6074430284c508020a6c51e41d18b0a18ac27340f383ce0d541ac894d01e60fb41a388e703a2051a079c359129a009c3d4862709a21eb4685864b0582182c3ad84b501421a9c0cf8da50cba1eba047c1b900bb000405e403b807601743d885031281017604787b900760174268851b10361ed4298864304d5023e42987a480bb14142ad84d506c61ec201dc2350f3e1e94039808f0c0e00ec3db82d10cfa1e8c3d881b5082e03cc3dc88c10f6900ee0478603046a1e7c01d87a50ad21ec42f187a303b20a343ad88530f7209ac3da846917ba02dc3c082b709460172047c08f0bc61e8a168c7a5046a1e7c039867d001a1ec417381b505a2194a047c2350f3e1e940ec808f0f6a10bc120850303fa1ec415b878116b21ee446085ff04d6198c3db408f846a1e7c3d2867d0f6206d43cf807301e61edc42987b9011e115405b8ab11a760882168c6f717ba073466d40f380e6158c4a48c0307e619642f88635073e2224397834f016e151416c80f3086e28241e8853f05a119f629685690c57156c298c8850f6d08d63d281e71036140c3da82590f5214c40188d59016e2b045638c83046a05ba298c7a503ce206c3d481410076079c40d81b3128a02843ad8d490ab60bc43da825913a900ee3d2803b0f3e06dc3d885310a061ed2298c1b70f6211ac5618bc90f721e8c51481dd051614c40a383ed11cd00ee3d2867d0f6a214c3dc86810992074c0ce83670c562f243d887a30516023c3c080b7156200ec17082208d0306742028bc90f4600943c08ab1071a00ec1708a528cfb132c3d2867d0f46236c340840506cd1a063d2867d0f462c5c3dc802516b21e0233ecb1716da1ee233ac1830f010c363078a9a84d70064139830c811f076415b8ca9011e09ac0fd46678c7e209a2f1cbc90f4914fe18e8319045614fc36345438c22320c04081c510fa1d4c13e8add0a86369228fc2b503f2147c4ba82ff04d20ce2275cc23090512ee0d184bb0d4d09262e08b7310da092433387d2849313ac430824902ee1ee40c183b3102913ae5b9866310d9092633a87d316e621b405d87b9016e092440a8bb10b822214479846d16c6158443083b38a5e09fc1dc815b05e2140c1aa87b3076608741ef84eb0bc509265b9886d0cea1f4c189831d0cc61a8412788610a5e0ee42bc82f106aa092445083de8ceb17045bd8667976202ec0a446659762052631b88f302922212331c0b717ba194e55a8c8b05b50246120850d05e215e404883de8c77083403b454980e617d42a482ca8c73029c366462380b61f3a30fc8150f3a005c3e9408380e6142425b831706322f840418bde8c332b740e584f08bbb00542ee44cd899a083c2ac45f7965e2ba22f6c2d5117d087e02c821e8bbb004c00588df0f150bce3228326803b0bcc00e4237846e0072076c0ed00390a96152801c82ab055400e40e381c60072045c08b003917565cf801c81f703ec00e45c7986e0072143c287003901d603a801c811b023400e45c58d9200722e1ca8b003916fe4b1801c8123024400e445b88b600722d9c82900390f1e1e3801c864f0c9c00e45b18b6600722d4caf500390c7e18f801c8b1f1dec00e400f801e00722c6c8410039162e4c0801c8b0b347400e457b93ae00720a3c147003915e6663801c8aeb260c00e456d98c600721dcc3b9003915a640f801c8a9b318400e45198dfa0072286ccdf0039140e3bc801c89eb15d400e44c194360072251ca23003911ae390801c883726e400e43e995f200721decbd500390ece44f801c873b290c00e438391a600721bfca7300390db64e3801c86c3240400e404f809e0072106c20d0039082e105801c8433086400e426984d20072107c20f0039085e10b801c85ab15ec00e42cf8af20072029c05300390a6616a801c84e309c400e421f843e007202bc057003909de2c6801c84eb163c00e421d843a0072111c223003909ce2c2801c84d709cc00e424184ea0072063c2770039016e02d87b5020e031c12087fc818f016c3da80bb00b61ed40c6879900e609ac43582f5018e21541f5843f132909ae083879903f207da0c6c9b110d1040e15c81fb008606340814241802e248a10dc24b06d9051e2668a1080b7041c02d8799048221ac307812504361ff417a882b028d086e02d8799048221ac14c88690a06217400e860f153a086c05b8807050a2f7424082dd0d6a09ac090807911fe10044d08b9e8533016c3cc824110d6086c09282991762274423281470ffa0074485826a828f02dc17a8391028e338435642998482193c34f426b8626007446882cf066e04f402788b68483041c5e788690626090410d801d11a2)) (q (ReplayFast.packedGroup 6 0x743ce80bb000a06dc0448860813319842ec4089820a04bc43640838ea61ad42d589f2803b00743e98987106e02244368661003a1f4c0418815032e11940828005007601cc600809910d61f040b6817b12b61ad204cc03b0b822f241524089906e00743e9803b036e21840d980e900e60224435850304d602e42a14089803a1f4c293803b036606dc074807302522e5c2c381e903d62ec44ea82350ace112a041cbc9007501d601f8384803b00ec00e8861010621b41488105000a01d4677881480eb15a421a81050cc20ae413881f9032e088c10e891b03ca022c4db401d810621b401d801d102a1df428c8cef0009007601d808310da07e403a8aa90a3606d400e80050d3a09c441b843707a202e45ee86ab0dea022416e839d02d21f04244887702562a644b385cb0c7e151c1654089836a146c15c84d103ce358447580bf0376040c0f78029039a08d426b82c0803b03a4092801d128a0b740518d608107089c32781e710c2020c31180890d421ecc297850304820bc4286857916661782044c8610076020c0f386230a5e0a4415c827f04c208140fe803f0a060ecc178850d03ca087a041cbb103ce03a45cb88f308e211b435486d1010602f201dc09910da033c40a803b0fa620040d5879d004a10b441b8089000a26bc0be8979112a11c4319818704561f7a044c09910da033c40a880100761f4c0d5879d004a10141b38837085a07cc4308821011208ec31180b306960a6a11dc03b0fa62004297823b12661d2a0f9c099044e21b20d5c0cf102a0264436803b0492060c44b8623071a0c745d8822b19da2e5c4b040cf813200ec40087d3002e1e74124869f017600140ad8930813300ec3e988010132076406783130566005c30f827103f202ec00281ab03e611041f589710542180c32286470cb631741ca83c68543200401d87d303b21714522874b1862250a0f9c8dd13560fb42e240cf813200ec40a81f3019e188a0f9c03b0fa620041248a4d0f3a001415b8979049e1a1a067c0cf10c220dc40a877d00761f4c4008519000a02ec5a082a08133033c430803b056220543be809903e6188a150c0250f39026628c8099000907ce430888f106e10dc5268273000a19a43bb8bc4819f198415082b1102a07cc33082a100761f4c400877d019e1e7415b8089150e1d2c1ac88a51286346c62e85890cd107ce41b8661054200ec3e988010bf217ec316843710b20d7c15888150efa033c3ce808903e6001452684810c46231420041f380761f4c400879d056e14540f98895017e0b74472874b086a3522158c03b0fa6200418984ed0c3e0b4c0a142a180761f4c400823f9042174c3b74165856e005c11f41438176001201dc1650076073c3ce4105853216c201dc165007620040db8861000a0b9c12c8313063a05a4150886d02860412150c2990efa09920a1c8850ab60a82082cbdb01d206cc082874b01422512082c2e704b22b0416e832701d2076c03b80d50c52050c42c862d056206ec6ac8029087e04120a1c259063a2e945568ac102860b4451c41db83b6082c50b4327800a01e4033818f009e0c9c22b8299158221b45cb86ea864f09640508aad063a2b0464181430d690b9e002886b149a19944364165900200ec002881502ca21b440a82d30b62261a143c19106da22dc2c64165800a193c097879d056a2ec40a485c10d3e056c2d9412f849221ac088cb970c6e211c53440558696011e21580b28077261c40089b110da00ec4358c010646119402382490f3a01cc68d8539106e10dc05c81b3151e009c5f8885906be272c4d38967079612ac247892f025d011e2938836807720044c380550076148c600816512ce26c4436866109a21d342b7819708ca011c21b8836808f1b0c188804702da1ad412985cd0222190411982ca82cb26c443686610a721d1c1438814807706dc430803b00ab1d1c40a403b936221b429184350cc207e42378c01079a0a1c2628d4917b600ec127825304b6130435a834702da24f4257862d091e216201dc435098a35245ed83cd0cc217442e783a10b2a13341a3893d072a18b442c842d016620da002c0550f6200140db879e800b05943da8055000a00ea160c1c90b9a08a411588ea8427168444085d082cb00ec0b287b703f200ec3db869d042619ac33685731479084e01d87b70d3a191469c8a3d196505960b287b900aa1ec40f8c60f082d059602a87b1044e00ec3db8165147a0dfa0b2c64300761a6c19340ef869629dc0f8405580aa1edc330803b032e28f411b869d0f6a03bc3cf852307d21ee43078465114a15b41a587a9004210dc5dd884c81df01543db86610076065c51e84c507d21ee430782370d3a1ed40fc84350626079c13885850a5a088c2ce850f0f52205c54e8a9b07a201e444085ce80ab01cc31b888700aa1ea4268879f0a5a145431b888511e62ec41d18083123e1a9c2fa819f019613c431c853b0d65020e4428637000202940dc898f0dde29a202ac7a909a218dc4428bb103660524295855f07a20e044448b990e0202945c28209059500ee07787b1007612dc28486110f4a059460186531762322c37b87250e5e1c243a8821313a219642b181b7036a020c1e786191312282c02a84b3010e1c0a109c0ef0f62198c3c0865308ca084c3288b9c842703bc3d8803b096e142426c865517ba) (ReplayFast.packedGroup 6 0x202a277c2290b9d13b62cb85ca89af15ec1a3404988ca012424044238fde17b433541638846058c24f44858aea16fc0eb8bb88437125c10d848283532e744b341358c4206a2092c125090901660928058800b04d400241398272001209dc13b000904de09b800485330a640024189831200120c5c18b0009013e0278004826704cc002405380a600120c9c1930009063e0c7800483230644002448189020012169c2d30009015e02b800488ff11fc00241198232001208bc117000904c609880048237046c00244d58ce61a8a264c6730d3d129e33986a0894319cc326449f8ce6127a24dc673094101b6339806c893319cc2de401d8d2a007224bc68b0039120e347801c88f71a3400e44798d220072234c4fb0039117e24c801c860f0c1c00e4305860a0072184c30900390c2e185801c88af125c00e443189360072215c4fd00390c0e181801c882f16d400e44078b5e0072144c28900390fd6342801c87c71a6c00e43c18d2e00721ccc69900390e5e264801c8727192c00e438d8c9200721c3c62500390e06313801c86db190c00e408591c602120a8c61b02a10d5e30b84ee869f185c2b8434588620f0218fcaaf156d0bb6146834e85cb183c33c42df8c3a0f8a068c00701a10b1631f854885630594288408b84e2022a13ec6131811099e30e8b5e846b148411a4263828215fa0dfc617037d054e0fc815284af10b4614411d823a14d2046c84f011908861208578839f13141b641b189a20d120d1c1f9063d0666178851281db0bc407641978cc2065a0c1c2b50361050e0fc8356823f10ac32c40f380e609f2047c09108d21b4c377808e812310ec0c1831d023e0244079807b02860c641158aaf039e1f4444185030772021c03f88350696105a0a1c0f300f6047c19181058902050a079c43b112e0b74567825503060e342e08091023e0c4c05d80050332041435280f3106a14841e88b770912121c0a786910d8e165439585cb074611d2079c7c11069024644b8bb1159e08ac048838d172e2b244b08cec812302dc05d80050c9e047c26880e9062601ec17880f30a0a068c28b86a709d2324c271819d06b2342c2ff8605068614d423c88d9023602442208463092e1a820d1c11f0a0601ea079c07b016e047c28180f30bde12fc25e86af14d103ce039843b016e060c5d8811f00f6140c567889709a203cc12b808707321a9c259819f09e22e0c33b86550c66098a079c0730876047c03d8503159e225c11584d1169e03cc1748c1103da06bc13184f10c6624520b7c60507ea139a08fc073033205bc110885f087602dc0c1831d112e08ac5d880bb000a18dc55781cf05be0b143538b4f0342068c03f8399059617d408f80f4844306640b780bb000a099c1f684790c962b4c21d866303060c7418c822b05ba02dc55782df036a08843ff8a5300f6189c03c839900ee121c2da869484cf10ec039816f0cc6060c18e831904560b7405b867301d22abc16f81b504422f743ff8a530e6a1cec3a98beb0c4e021c03f8399075e122407a84870816101c23a8667072e099c2ee85b90c920e4a0cccb59003905be0748643011103ce0b782ed01e60bbc441408985ca10ec17282b1030602241c3827300f60c6418e825508ae2b1c1c68673088602ec5138ab107021ae431f874114ce06641d7445783060e1c139807b016e0c7412a8ab104410e1e2e1814285cb0b941c3801c811302240028457163a007222bc089000a02ec1c3c38717921e1a22ac47d0b8d02262e1854d01110e261c487aa888b12fc6c641d180d62e5c5d88b5103a110ae2ad836284c30904217826081e718c430780f30cad05be1768b0b108e05bc3938318884b25ec2b586350e9a195c35784471609105e28a837a858b0b14092863707030e0405b86a687030b84171800103420b2c08a86e5071a1b2a162c637058906960fb81a4850f119437141f7802e1fec3fc41a583ce03a400e81f7034a217c34d885d050e04945d88b9700d60e0435486f10da2023a143c1f710be26c4002415b802e1f2c47989b108ca00140ad828687e701042ea43e98c06267a09ec795105e349442e81f901760014240813d0c1217ec30083ed0b5104f615984010696249c11a813d0052175447f43c7812e2e3411143b3884a177a1d0c13d00090e1623b832286db0b3c6a4434f81ba0fac22f80b483c307842ac434594d63204434432790ae169c3ff42f588f6001215fcbb1170624aa0efc631167500e623c800480370e5400b801b12ea06540ef85b70c0e18241b582bf0e1e13fc29b401b856a00e408585b70036268a173c2f510890b4625f8b788563214c00e42a590ca241c26183668543054404082a10cee21f2150c6e9193e16942f783cf0cfd09262df809682131c7c3df40d181a2042211dc3810e01087e03981590fe62dda0f9c54114c506ae3e18c470f9104be41a8c4710ad040e13881f90681033e01e834481670d1c1fe408985aa177201dc15b0009007600e879d049221ac01d8521106d00ee04487d3003a1e7401d824910d602dc059886d17622e5c31b8885129229a4295855b1006218425d852d017b067c5128c7e816700743ce80bb000a02dc04487d300760924435807305321464082877d10c20c4c1388bdd0b161d4c59380b3116217142ad894305820d2c0fa8280816719143238c5c8113)))) (q (q (q (ReplayFast.packedGroup 6 0x91410585311a6a0fdc23c875508f6115c2fe80e511950486022885f0c6e203401d81210f2a195c23280b7026e043444282c7059608c409cc1a103e50486022885f0c6e203401d8073034a1f2c090833d06760d4415a885d0ff21954015855f0ace2ec40d98b988243011442f880d0c6e24dc09040a9808a02a2095c27105660cda090c2dd008a217c31b803b060a22e409c4045808a20340488795024205f40df801910ba1d1c3e58bc90ff2009421680b9063a097412a8aaf10ea21dc35384bb1186068431f82cb0a9604ac25941bf808a203442981bf10ba2aec2a4836d0cd211f469a8407024205f45e487f907020f920dfc121008a20340be885306da02443ca87470f962f243fc8381004a10b405c831d04ba095444a8aaf10ea21dc35382dd0976230c0d084830c7e152c5b84121808a2034429836d0532120425f866f0032156c55d824904b2023a022c04501760bcc1cc8795024207dc3e5413d87d610fc173412185e6011434e885d0732193c0398a1d153a0c3460082850e9a1ad41eb817b04b6173c2e8853b0cee15bc23784ae808b0f4c0748045027a1f2a022c48105e60f4c074854d0ff21a7442e804506660cac090840106960e6c417404587a602dc179869d143a12041cc885d061a01cc54e854d0ff20b4c2a283a1026e01140298a9f0d6a1abc0ce81bf068e1d541ca828d02360e2c69a413d8a9a1fe4179869d02790f4e2a687f905a60bcc34e83990c9e1e5400b81910f9628741e98a8105ba16322a6c2f30ff60e62124c85d105e34944ea42158012085412440f981f21dc2179c2f303f20b5413a8b5b1a690bce17985491a6a11f40fc86708a93191c63945479012376a2a2c47f00ae0e82285c83f01e9116e22d818b03260e0c2aa44ed832601da267c309055112fe335866d196a0b5417a8d34882310b459f43f786060fa61c0847a87cb2fa423d43cf87ee0d644a68c90878b0e5c144830507b60f12174c6130c2a00943ff4293852602443cd42938a12184425b83cf086e214c3e882dd01d212fc285835f037616e42ca83e90ffe0ba414981c708220f945ee89450d6a33d44bc43e987020adc1f482a71b2e007225fc7d1004a3622054c85f01521fe2247c09110150e6e018823483c30e5c234838d03c20daa161ca3d0741049e18180e9056a05e40ca80c7066e049c01d428385060f8c19f4179858622dc0bc839a858703a4161812710d10f1614483e308f50e6e0c880170fa20ad40a1845b07c621a42a1858c82f30b0c434817905860e6c45b82b501aa0e0c264833e873716dc145828d0f4e22dc3b8876701b20d9c00d42c3802e1f440db850310bd05e63b881788473014c1d0417980e60ad407485c109922a740bc814308b505e62a18835086e01cc1e88127045e1f445c283c50962122443b848706e20d7c4d381788467300435a41278f3620d41e88543073605b40bd817d1026005c3e88c010d6a094c2e782390466049c161439b8f3620d41e884370962121c1b8848f106a1f04232843710ee0f4424484b10a8612fc3e88c01158e11344b384ed0d6a01e401785b707360dea1b8c79b10ae133c1b844ed8b361d7225fc0b902ca005c012885f1026123c16c897904aa2c62117c83507a210dc11785451026024416c817d12f222543cd84b104aa053c2a4422f8ffe20d40f380bb017201cc276816d02f6049c1178afd0d6a1a9c36d84bf038e1532276c3d1086e150c039848910ee151c0da8bdd11122a642764547886e0f442448877123e1e6c2a386a70e1a071c36b854d9b4a03322a4cafd0d721c4c2a3c3d1086e150c3e0887708ca16b4371835f10ad151600b84f28a87148441a42fb8122204a16bc83505ae0bec202885f0a861e6c05b81b50d6e1c641b28c6b00e6201c54e8a5285f70b5c2a1879b00e6217c0f388531026215c17d87ff01760764159827102860a1416e885b054e0cdc1468dae85f702dc4c980c5036a0bec6b280031ba9150e03988531026005c2a142d780e60b5c2a1c8310ffd0b5e039885f03ce214c4098291002e1e6c05b8543100e2a740da8aa505ad150e25b850b04ce16940d74541963a0a6203ec07d0f7d002e0058591002a004c1a4836a8103020454a453f8fa202043ff4537849601b4102803f060b0c1c18280768a630e4c1c68d3487b70e5c2ff8393071a1644156415582aa0e5c34e836d051211ec183830310120c1403b83db03f22d6c335857312ed0f6e2c183db0bc9148e004828e82ab01cc34e864f06fe07e41798155147a11dc05d871b0f1e20c465844f98cc2164c2be802310de13e41d9451986ca1a0a289c2b903220d02288c2b304fe1a1a27fc28914c904e60278138841f249c09d416f809e0e8203ec07d0f1202ec27f871e80fb01f4408820f00fa05bc40989250e3d083e0db860d101905be408801902de2b8467d416f9022006423e8477117e2b6c27c8cfb00460eca03ec52300e611341078429087e202c40284ff12ae0e5c0db880d086a0504273816f1a920fe403e809918320ca43f644ff890206dc40682990131083e22684ff0902083a27fcc01089a083c2328805086e1f04188816d024e1ad41298b5d047208cc161420f9156083a226c81302521c7a107c3fd089a06dc40680991ace35a419487630fda07741078a1688670d7c219837689fb00e446c44fb808e) (ReplayFast.packedGroup 6 0x156c22a804512ee0fb44a1834b09b20a14107835b0236148a003c00d021a001c555803d0f1202ec1b68299084500f602d827315560db40f3803d0fda01bc1c08405058d00f6555805b04e623441b682910a9219a423e88bf080e17941ef8067111611ec23c83870939001e00380bb008a00f425b800d0a360db414c84810cde156c50c8c8e807b001c05d8007007a03a4006836d053212043378c8f07da338a01ec007008a146c006810d01760fac1cb80e906da193c0f38299090219bc2ad8c8f05aa115c3b6811b0232201401e87ed148a1d8c02982c3042a01a40cd403d87a203a4148861501c2109c1ae8b270ba216ec0a24007801a04340228789000e00f405180cf100a1fb415b8045096e10b42e083d11b4a2e0403281bb00520802067c4b7085a079c0d0851b10f602e40da8bdd0e0a033c26c80ff17ea0f3423785d10622097a07fc4b705be099c2cb8aa0814710143c481e70342146c1b6839700061fb415b81d9167a20141e880a30ec2165423485cf0b9622fc127855b0cd20fd44e98c19019330c440e40a383b20e5c30384cb069206bc0b084a300ed000e216851b017206d45ee80030ea61be406782c1014607346b2829501922694140817b03ea21dc5fa40cf8aba15942698a9913d62fba051c3d1058217442e581cd026a16ac6b2840907c100f63c48007021a00340f380450a36202c037838707d610fc01e84b710f615dc0e380b90dc60ffc5ee88bf06961bfc29c84d90412159454c810f014500f63c4880b087e0fac0f38805086e02e40da86b7138a0ffc38c86bb06961462003c10d001a011428d836d0532120422a866f0ab6323c16a83ed1286289c1a584d9124e0d6c1078285000e002401e80ff02320a3c2ea821481471904165400d82ea02440ba810d03ce0114080879b0146016c00687ff004a033c41a84b70526099c18c8317045a06140b98882819f009420282b707020a241d681d904c22cf43d3400d80b633bc12081e7019e00341498834819f1e6c174842f036a033a051c79b0b821a945e487ff004a10b4051883506be0cca051c025085a0b6415b838105d2076455781b5047a029c05280a30972103c3178487092e120c125830b0b7e07ca199c07305b2301c11e4309804a02aa067c945072e0a2443280a119b606ec27f80cf03fd0a9e0a78882847b2abc5ee823c82eb05d4022422786de17420bac2271025007e0298c31003d043609887bf012204c43df82a706da0434311827307821524334830908fa05f454a840717920c643de82dd07d1043609887bf054e0db4086817d008a04fe18c831d04ba05d2086c0450a361efc327843d05321204309866f0ab6056c16c8943036a0d2c10784d9021a17bc2f9813f0971056e13a815a865711543358b5b02b50c2614c866b076219b217ac66b16b62b6a179c38101290b9e14c866b0cda0bd453642c78cd222fc203847b092e0c2c22842bf81760422153c1310fa20406113804481ff03fc08083a107f2007a142c4b5096e0e5c305427d889a1efa0f1c2a9185e0a9a0c1c87b1185035606a818303c60a2c63e425587260e345724249856a116a122cbc90fed08c62ca801c831f0d9c026818e83ef0a2421785e683e7356c03b41af870206ba0dfc0bb0f1106be0ea84ce834b01cc4c982ab018a0b740dd84791b9229920d0c6130c2a01ba0c7c1d909fd0626144858e82b70b5454a413986ce0782098c1b7008903de0be847100e610dc3e080b90cae12cc31983cb084a1962054cca507890116022885f136202a2072c16d092901d616e8075060902a607280910f2a011442f8073015203dc5b687f90242214431683eb087e03642108487125630d44e88bb11705048631881df057e195a07bc04510be18c4048879516da1fe407b87cb004a077c2ce85990cae2ec4595846d05b22c3a07bc04510be09641b440a98242039404887950272063c0c48077026202a4184804510be19943e5850701ee175209cc0e501221e5409080a90272039409880a910ba0484022885f0c6e199432b8bb10f9611b41208687110a20bc13e897a82630394022813110bd04e66748850826318dc32b8bb1011e11b409f82d9155a175a090c0e501221e54022885f024202a415b86650f950486022885f0c6e0394048879502420adc3e582591582195418e855f030a1baa090c0a901cb011442f80e50c62203403981210262064419983350326062c3ca8077044a13242e08657176211b441880b7029222143fc87cb035e12ec5c186870df613c2098c04510be2034072813108ce119409084c90b8200ec1d08137009e04341c887f9116e04ac0a487ca826301146bf412181ca203401d804510be01cc09081910f2a27445d880b7106211b43fc845b05661f2c0d98149172e2222090c04510be0394318880d007601cc090879513a2119405b8807125604dc086813905950486072880d007601cc090878f10621fe2072c80d01ca0f8c42e804510be04c40c887950c6e14ac5d880b7172e222439281a10dce2c32098c80d01ca0f8c42e803b008a217c31b81210f2a02dc32b8bb108ca11b409b810d172e0b2c0d088888243011442f863710ba06943e58a1d02b619543fc85670abe00ac5d881b31735039640681210326062c03b8383060a0644022885f007622142ad8223043a04c402b8053041a)) (q (ReplayFast.packedGroup 6 0x120401d855b0aca15743378c950c5e04fc172402d8006183c022800508760004064851b062603c4014830d153a0a042ce859900ca1fc41e88b7709121744246802c80cb01140da80030c1e10ec28d80e70582019414080b707ae1aac25886f50cee21c2016c02d026903c600084810006183c02280c90c9e00ec2ad83a30aba19bc398862f1bc10326311848106fd021619b818b03c5000602281b70006001408080f10876183c01d80450fa209c4159863d00022ea442b862d028a040c04285390b460b2433d826d05ba25c4154895f01921e9a042c045000a03c408087d1020612dc001803b0566116c26481450876000430780fd0b82021409584d9069a20d2095c271000a10ec01d855b0e9e12cc0b4812b0197032c11141458a3a20d2042c03b01e2000c3078005087604043e8800101fa011431e872f010a04fe05b88248003011408080f100061f4431e860f0522040c25b85091bba111c09f84750e621cd42d186f709e219ec59d81cb000231fa09fc3a31b45048e0278222821b11b423380030c6201142b081a88207000c01d82b308b6144426440fd8006122c41584ad05ba05a409540f1808a06dc022810100061f44078850905ad03c600281010ffe000c4ec8a4f0392067c52340ad83160e0a002c003015a040c002813f002302540d1862d01e21e62002c0fd020600ec001810b03220ad42648351066e0bfc45b8301009e0e840028039024600441e34103815a000c081810d0f0e12041bf8c170f31043609f81038006011408181f10f35040e05680030c2e00ec0c881310206169c08087d110ae0ae41ce843f05ba27da081c03b0626043400140ad82060e54056813f012902b608180fd0076000c0858191056a13241a8833705fe22dc02783a1000a00e405687910779040e0018045020604fc3c385a70f26130c157413f890200ec0c883a10472249c4a184010c02135a09ac3d1086e01141bc823506ca0d34487410381fa000c098803b0626040c086c8fb01fe1ef2081c0030b4e040421e88570572010e1f5804281ff035c2e084c881fb04043cd40f588fe00e438d40f19a061e4a075c23b0411038612d815c8197013c45b40c390a61efa060c92b000502a63fd800280eb114c0b1841c80cf0d4415c81f904e6019a038c805002e1fc2033c69d0836040c0ca81570439019636386b50d561bdc0e68cce80a702ec25240378c1e06cc0bf402982e206042548226803f00ec1f1835101c1001e01e805300e20fdc08684788007040402281b7003e02ec00381450fa2007c022807306261e6c00b87ff036a00a41f188691a4a00dc41a83d101721aac36c86f500ca000c0664065839a07242774037828a21a4117801e805306d43e8879b002e1ffc15c827100e60c4c01488350a3a10dc05c86ab0e2a1b6401b886900060f44066836507b100de15c8289085e32942428067078900a63e8879b036a005c3ff8073045e20d431180b90d561b6401481bb01960332014c2b900ca09c40fd803f060a0cfc4ba80fd082e093410b85e507be0e941d38402803f01140db814500ea1e6c21d800700761f4413880370ffe0e0418182b312be04ac0b4818b032601dc28381af03aa02fc14680f50f4e00a400f4037808a051403a879b087602a400383e31a4a21a401b883507a202dc0da86ab0dea03046b2831b1ac1030606181b5018a03045ee86ab0e761c541d7836501e20de201bc145008a01d43cd843b0152001c1f18d2510d212dc43d8037036a02dc09a8bdd077e03fc529815916ed017e05f80eb132d00de25b843b10f606d405b8bdd0d561af409a80ff02c203d402f803681ff060407f4135818603ac0b040a9800e05143e8827100ea1e6c21d803b008a03841598135015221a409f81690316064c1928077085611e42438d9a827f1e6c3ff803b001e0b741828d61009e20d41e8843b01d62ffc1d040a98fa209c401d81f7031210bc1d484f501520f7c1e1816e826b09c401d80e105661ffc3cd8073096e142409f800f02d2062c0c98077044a2c9c09a886902c310ec0da80b719aa1abc529873707ae12242598a991b4611d209ac03b04e21e6c07082b30ffe04fc0078193031601dc21d841708f220d401381a510ae115c09a4153872e069c234832e80eb01140a2800713be064401d801705720e7403a87fe828b001c1cc836d02a6051405d80e2828b001c1cc81f906da01140a281b70655051615c83990206106c0ca8304827f0b745d68304826b00ec27a8223043a013c02b830515ca003c106818b00ed042e01d824881af00ec1388512808710fc1d580d70216010c1088974821f062c27640a985120f8c0c58193101202a2086c603072625ac24e40ff934a2122070c3390682064c18240cf81761e32032c06506722a8c19d40a384de0cfa032c3070a8e0c12029c417007b0ad4181838112ea0a0c06a8076801b1fc40c784050049001e08681e7001a0db4003803d00b609cc1e0805302fa19a42328319063a33bc0b5822b1106021c259842d06120222029c05b07820db4173403d800e011401e817d027d00f6003800d021a011428d803d06da022201ec04505320db4327848108aa1b8c337855b05aa014c1a584d9096a12dc1cb803d056e07643b0820f06b6249c21582c3128e30c2029c943103a375c200403d85320db4240866f05aa) (ReplayFast.packedGroup 6 0x1fec00484c90ffa02ac52c80730a7a18c406b87bd025714ac5cb81b30391038667382490c45017e095818902d500de495855b03450026022813b0ffe1e6c43480090176017a004c83510d2150c3cd814100121f4411f855b01c202dc01b423f906a1e6c073c0d906960e6a02fc79b087620d43ff823f0fa21f142d380e714ae215c1ae8a5107d6130c02f8c6c847f05040d48145047a1e9a004c009035209c40c4823e8277011431881410486091c09d824b0a0a221c0ce80d9069609343fd87870fe228d42a78797061a0be41bd83d514a509363fd87fc849718c444381b88493339c459424793a211cc4918297043302ec3c1413b808a090c15e813b0a0a08641a580fd0686028412386310a561fec5cb812d19061ef2123c6230ffa20cc3cc8031006e10e461d42198282062e61980d8827700ec0a08189037204ac0b580fd068600e408d8137027613f40c581930432110426480770986091c19c42439946069a11fc1a9054a203c5e08498847b06940d4818902d609c40a08145007600e408d81370316064c020807703ae07fa11dc16b0bba040c06c4001879e000211cca0f000108de27c800081ef2b640004003800603da090c0030241073e0e78000845b0e140004203840600020d8c1b10001089e6558000811f000c047416582ca000208fc11f000103be077800084431ecc0004217847e000210ac5250001076e0ed8000842710d400042118ad20002107c2650001083611b80008413000c2d6419983320002100cd49000107de131800083eb143400040ed81da0002031c00300c5065e0cb80008133026400041f386460002045c08b000103ee07d800083e3000c22541ef865200020f1c29b000107563308000839b197c00041cb80061a9a0e4c003173507060018b9883730d8c00041b7800606e20daca8f000106be29980008353107c0004141828200020d3c52d0001008e0118000834b1d9400041a38c1a00020cfc0031671066e1108000832b3244000418f95e600020c4c56d000105fe1dc800082f7324c0004175914a00020b7c70f000105ae685800082c70edc0004161898200020afc46b0001057648d800082b72b840004157927a00020a2c93f000104fe1b08000826b000c4644131859e0002095c4e50001044e26f8000821b000c1a9410384ee0002080c355000103f61ac800081e3138400040e389c6000206cc4e70001034627480008197131c00040c9898a0002063c2f10001030629780008153057c24f4071828e12641b5406780020acc1584065871a004a022c5030001010e1b28a510e2e060439d83ae802307041298d58801700040a0802307120e5c14483e307b60ab424b836708ae197a001c4d10003002c0018b1d0001002e0058003008a0044148804300ca06dc3df806f056e2eac03840658086002c00882910006183c0228001072a06dc3df806f0c7a0764202842d091a20141b387d905ca165453289571021010e008800b0006011400b8043147e019428f81b700321f2431e8c1f0c45019602280170006000452c89de8087002c0088017052203a4001860f008a00040db81010fa205540168d250c461f24216848d15020bdc17c89571a02000c2468a750d6a13dc5bf840c805b005c15a843f01b203443c885008023004405487ec802301140db800b0006011400880a90f7a09c415c80670c4600b451681bb03dd00b6001860f0156019c69282b900021fc44ab80430fed004600180010bb6000c00080450022147452c82d6802300040018a591069002e00080030016014c0328003005a004418a408594b213ca005c0010006014c0168a31008a06dc0018045005a019413c80e300321e6469287870b4e07e4000800b096e167417e887b07a22e4463b855b0832349c337400b80060114016806504f2038c00c87991a4a1e1c2d381f900021e341e8821f17f2002c2ad855d153219bc09a86bf08ca0c44019400b87a2000c2d385cb0016084a032c003000200b452c879a805b02ec000400b8b32032a000c0010006002c14c848110a61fbc00c84d4801700b400080c1001500b6000800b000604344e8400b800600164298812800304c4001860f008a0014000848106fe34943278313019218f41868a9d001616742dc8a9109260a042b2855d168a29bc398818111ad002e001860f000a0004240837f1a4a2a74064830d0c7a00b40748313001610145408b3b05ba16540638065010a056c22189db04ae2202042c395007609c415981d9010901960168395000212041bf803b00c9031e00080030c7a12041bf800b1676165454082dd080a00b41ca803b0ab6019633785ff0c060194121400b8006183c000848106fe349454e80c9061a0c4c063855b0016056c14084430b32276c3e1888101972f2c09a400b8002031c16a82750ab600b41ca80030c1e001421d848106fe349454e80c9061a0c4c15981d90196000c14088810b2a276c221800a819701e40c08bcb116e142a063c001090200b401d866f0c06031c13880cb00c9031e000803b090219bc32386450c0619c40168a950f92015c11180c704d20cc449d40658566216a016c045036e000c3078045000a0004064851b062600b4032863d061a2a74140859d036a291c07881810d8e220435589db02260f9c22740f191ae1fc2032c0030c1e0114002843b0002))) (q (q (ReplayFast.packedGroup 6 0x1a7413982cd01e21524016404585820a0201ecc170ffd00d60028303056a005c01e83e3014500be19b826901aa0e0a016c5f90035008e00283571239006e2ff860701922ae2009c4010bf6100440e86050c020fb41a38201039e040c55c40118f862ff4311400b810a00ea004cbc90fe100160028009001603d410881b5002a0044074810701c235440be8747112a1f0c17082e3086e0f4435a88770e221c5c35f810d00660dd2005c005042600241ca81d5028202340cb4009800a002400580490422005408380130e8e01f200ac48105320262009c7bd17921efa005c009000a06d426a820f0a82047a004c005028201ec0398213018a055410880e1001203641a5800b061a20c403387f1015600bc61d400b90621ff2004c8310f79001600980090022002c002807d008a0a44074810700be1f442a18259063a0614556831f13121afc37b8c830eb22bb405280a7006a0b142d58c048017004c00280110016049c011400b80260014181800b00120044016808306ce01ac054801b0c6e2edc304801481530c0c005800901c2004407c80a9015e26bc05c8c8305b502be01d858c8107188c31b89af032200ec070858c80c3040c0988ae48027017c002804510d2150c3ff8bc91026004c41a83d1086e1f440398397002203a40a081b3010606440a1858700c215140f58ae506f204c41ae81e0810701cc21b81b312b6300405c8b150d6e1bd438980af046a04341be839f0bee020a057c07312b600bc607844880c30fb400880e90282161c01c81bb03d210041a5852880bf001402f8045020e018413e82d9172e01ac3758b1080c305040d482391109017e02f8073176206cc0308b9700d618dc0e040619362052202fc013001603843e1862307a200440748bb1172e01ac39781f10d7a1d4411a803300c201fc5964013872e00440a082b903520514138805f040a07f41f68393007e075c0e9860b060a01dc4ba838f016202bc22f816680130594008400580260014009801100120114083816504fa24ac2b3855f05b22ec45878b2a80270024008801700261f440bc80790c1e0114434830d00ce132408540679802036a009c009002201142648a5902150046008801300ce0bcc04880ef01eb075410b807c81df004c03d806780ce1e6c0778c330f06004c00883950282080401b8045002a1e643058129071a0e4c07a816b0801019e048806700fa03be0098011028207640d4821702a6039e1c9823a80cf004403380130152039c2ad810302622214011883515ca02ec1cd83c30641039e0a08201072a00dc00a860b071a0e4c0b580d881530e540a087d11866080401b80150c160e341c9816b140100561f6834702be07740a38014802700440548012818b075424082d30cdd02a60ea814104260e5405481f3032e135433440a984260754046c47700020362009c0111466004c3cd84a500ce1e0c3188073008a1e6429e812a802728cc00883950122004c40280bb02121c7c022808d0c45004e008806700261f4441a80bb015204c40b182c906420e6a054c8350022019c3e88141008a039c4344043851a0fac02180dd17b202a405a40139866004a038c0fd1365004e00881410402004c2208367034601c41f787c680e3050401b8395028203641a181db03ba01c2009c01114660114009404385da0e3a009c141040200dc4df80bb0c620e5406c834b0202004c1a1819d03b607740a380150932110c0d7835d008614ac5cb81c8808720cc08c86228027036408083eb0076037417680b50026045c2ab8383043900de4a680d8802300dc008804303aa01ec0448788811b0f4429080ee80930f0411b4043808a010c048807b0fda2014024811a80f70e64106404380f6041c555820c802302343cd80371466004441a4023872e050443483e30512008c0fb83db0766125c15681b108ae0d9a008c09110261ffc1cb800b10d2150c1e880ef0fa2295c0188b070022010c06282ab077e06f201bc105006d047e0f787ec820b050410980d90696038c28281b5042228cc08287870f7a1fc41cd87fc820b0754108834b0112169c08d8465090204140a887830f1a1e641e887c506222fb208dc21303aa19bc0cb81ee8233149c0188376811b193c04640c18182016a046c009011a1fc40558787072e050402287fd0a420f4407787bd07360d2c0c540ef834e03bc0d2408d811a0aec0048045020e046c3c4827d0176046208dcd3d03a104660a081a9028a313402f81d302270d1c1c9803909fa0e3c220811b08ae118a046c009008a04ec04680bb08e204a408f81a90f050236022813b17622e5c03586a90dda050409e808d09fa017c4f2814108060ff40b5811307d604e2046c03b028211040dc8119011a11941fc86590ab60362046c3eb072e050420080fd02d6044c1c6846903c2055c266841510320074058808d026d04661f5803b02820e4c01c8457137e10042318227022602c408c8343070606b410e41b9986606e209ec14103ce06a40a2823d034a06dc0ce83428277248c33286228013002409d87ff16da204a09dc0090c6200dc09d87ed0cae2ec4595846508da0bbc37187f70242077c16c8b94827700dc0048a590b4e050409d805f03520bac084413b80721b8c5b6880a806f002425280911026090c03e4009801200dc06bc7ff0b4e04f442b4037806e) (ReplayFast.packedGroup 6 0x1421b861107a2143c117847100d62e5c5d889af062212cc2f7816d11862f845c3402b906a26c400f401d800e002c519801d007e00143c3802b0f0500fe002850f003a00c401f87ff0a7e1f442cf81c518f206cc275403f807e1ef4021c39b0696078a01fc02d004500c63f8802d0f85007600e80050a1e08bc23880cf017601ac4d78b9717620c443e087870bde05b40c1401d806200743cd8c33007609c410e8207006b1e6c31b8b9714d20b2c0528b08803b00141e8803b04e2079c28785c10626007418280790326013c111855b020617442dd802907ba220404f8171029a229a00ec00507a200ec138850f0b8200d43ff841310ae0e1c00e855b00c2172c1c984570461007600283870446087402780570aa600fc12a801c807f115c218863b15c900d600281e7006a2d4c01ec52b172e2ec405b8a6903e212ec0238c7e806b079c0114029800a0f442878b77005212aa018c1e7106a1e343f88023800a18dc442806b172e2ec405b8a69100612ec05e401f800a09c415c819100760e74182803f009e07ec0f28096800f001c005807a800f002c00f8023006206340028303056a005c1f1800680630c0c0c88035000a188c0c8811d015d008e01180050c4600ac3fe4023800a002c00f803101d2008c29a89b1106a1ffc3e88437038a21f460080f30b022692011c3e30572030413f8023013a105c4ba4031800a0c4c01d88fb006200ac3114031807606441f180c706a20cf40918304804700141f182b9018209fc19f809d080e14da00fc031000a002c0118a33003e079c01e8869004230cc1c0805f01a203f4080894d06860d1c0898065032900f601d83030079007e01d83030c460f8c0638351003e0cf41598193021e1f440f184170202325a01ec3e3018e0d4419e8169021e105c2f2847907922dc2011c023006302ec4d8879a8047002c189803b11f6008c311802d80560012011c01f00fa0af2007c005045208ac025400b8016003c0118005004e2fc400b8617005a06ac10980c5032e1194018843707a20c445c2806680630014681882c805b00140138bf1056a00c45d5802d10a900c6419802d8d3a147a011c0050016003c5198023005a084c0628031188e065c23287c102ee0254316879280631e343e1807308ca065a016c015011a248a011c0050566008c0168bab1722156c06280490c5a02ec04a402d8f1a02ec00a40238566075402d80c10d3a09cc1bf827f045a0b3401685e900020f7c04d873305462922005c00f00ee00f403a800f000a185c2ce84931aea28cc2e08021001620d43cd812f0fa2008c01880bb0ab60c3c02f804300c614e4164400b800a185c2ce863103be30d4295800b035620b45ae8ca70abe2e42005c0050c2e167461a84870b8213245198a5900b2306c16e86310a56002c01383eb0c5a109c05f829d01be0e0c19e8169021e08940ed807f0f821194021407f800a185c2ce8c350922124c6ba878d0f86008c636855f118501d6007807500ef001415a802717e201dc52c88351756215a03bc005004e2fc415a80e90322042c01d84c906a20cdc45b8301009e126c1d0846513a220d45d5837080eb001401e800f00ee21a401087990c4614d451980bb010201d4220808b00fd01d6002802707d618b4021847f007201d4076801b07f203c2040cca300bd01fe03880b280ef0214002800f007a14d4519807f00ee0204232808b11e61e6a045c00508ca185c4e8883510ae0b24018835f0866104429c89cb079607c2040c44100160d4403880b302be058427e83fa80ef001400580c7004e0fac3168077008611fc01c807500360fe406c40778c5a0fac063835101960a2c03b407f8fa21e0c03f89e500e2010c1a38ce280ff067405b81ca80ef080c0b081db04461284087804f08c2116445b80771aa6059a02fc0cb01c5010e002862d07d6009c03889b3103204044a6804301ba2f6400d845d016900f601e800f002e0acc2e084c900fe0166005845a807b003c00b82b300b6030413f8c4f000a05fc09f80c7044203f4020806d15ed003e002800f007a016404085c10042017a040c00f007a0164002820d032e1a744dd80210311016615c800503aa084c00a81f908aa09c407d815d043a01640f2808a807b00140078081007a0234010892300bf00142ce81970312017a046c69d04190206007803d010202ec3c34081800a305c02d80c1045a00b4110816a807b0054007c03d001e020400280e914b21ffc3e885a7010707140794081801e00f400286170a6a03a41898081106a1ffc19387d1086e020a040c0050a6a064431880810b82167460d8a9109920b7404685cf00762b42046c00507a20d3c3e14083850e0a82007c03d010a020400285c10992167415e853f183600ec16e800f015a0ce2040c03b06261fec47d403d807a020452c80d6810300f407f803d0076016c13f80c103220ae418988fb107a0b7404988ea807b020401e807f800a2964117403d800a1704264803d000a09c401d86170b3a124c2878a3303ce0c4c3188c1b186a14ac16e8491001e043c11282810ab6157c10e822314ce29bc10581330b9e004c03f834b187620c43f84081810a016c03ec0c1000a09fc01d80c702fe088c07e821d009e079402081fe80e700140bb8cf7069e12ca02fc00508fa11dc0408cb0809302ec3c9402d83aa)) (q (ReplayFast.packedGroup 6 0x24308800d102607cc00e8465090222fc29c8805086e009c5f8880b18020d7c4e58967079610440004009800a003c005802b0012009c3e18437002200140be850f0c220c7412e8319045621dc00d87bd09ba2ddc1af8d7717450026001800b001e00ac00c801f085a10dc0128008803f001c002817d063a097418c822b042607542e08877003600bc1e887c116ee1224232814f118619a435c84bd0b2e13543a08267075d006e0088005017205f42878611063a097418c822b16a2072c36581c705a21b742228d65019a165c2058bae80330014005802b001a08bc3e8400f801600140038027001a204c0ea802907a210dc28785c10c2200640f7811b0846119445f84d5095605d4243834b07f2003c27d4019800600140038029001a204c037835f008e272c6bb834b03e2250c0ba832c8017001c083802b001a058c00f817d003607cc00c822d08ca11f4107800b09660a7c1e4819b0186101c54a401b800a000c0038107004e00340b187d1106a03040cc817f086e038c080801b0062215c21f83f0803f001c00687bf1026006400f8020805700d4047802a806b001c0018107001a002c00a88350fa203040bd8a3d00621b8c42b402b800e003400a8812801b0034327802b006600140088ac702e60b645d8806b172e096409688c30d7e167c0e18c05076900ce003844c80570014006850f005610dc01487c3005e0eec0e8402b801a00ac047847102fa25cc4bc85c9096500be0018005009a1fc2015c0070c9e1efc014803f00222e5c0358bb10e4a1b54379805d036d0036015800d005b000c0028011086e10b4013882d17e2020c055402b801a00ac2f586648057001c00285170c9e1c7c402847114b226bc600865917620b6c39d83cb185a061c255835f01c900360068623086e00a43e180050006001c21b842d0852193c0608025004e20b405583eb0dc62db41ff8387005604041f881248053001c402400b8852188c063800b000a000c3118027018e10a42168437026a20b43e1821500be06640698342802f001c57f400d80520034238817d112a0c74259808704560a9c44e400d8052005c00880050c4600b4308802f001a14541af8c0705a22512018c00506be145406380c1048205fc1a580e306e612d41e48c8504cd003600186230f8609ec006402f8006001401384db048900b60028003004e031c1c383eb087e05bc06984fd07fe0d0c0b58407071a1332014c003000e1efc0d08028805700140018027070e0fac21f816f01a613f407b81cc8053001c00288050a2a26c40018007000a03040c481f514c2110c40280390dc618dc2a8819e802f001c32784a7002e00140018623003e009c5b6812109b61ef200bc007000a000c3df880513a21194371880b0b4e12343f682b7068900460748002801f0e1c456400b81fa235410040038016000c00881d50111000e005800f1716000c3c6400f802a003c008c0170f35003e005800f00220b645cb80290f061bac56040298016079c047400f800e041c008800f0cca1e0a011c26b00090046048800b800e1e2405d800700160054084400b800a001c008880507a2005440985c10d4a079c3c4843b0a1e18440058023070200b4015848716ee12ac01481710302119c236855f0e4a230c05b86e70b3e04542e7822b00a22f82016c381071a04c40028007039e032401b80d902ae0d2c1f584fa80570014005821b0bfe039a011c00703ce1e2400880230fd90006003881103aa2aac13982f502b6152408f88bf070200040ba4021800e031c0ea801d02b615241c088bf0002032406c4011800e06fc00380150212001c408800f818e002c060817f0312017c07e811302d5002e0038053000e0054252800b000e0244084400b800e129401081070122001c0028015002e16740ef848f07d618c428782e50922121c0f3800b0fda18b40138011084e0f4405f85cf077e003c440400b800a18c421d852b0c2e167428782e5092214f4022855f0e4a1bcc0054021800e1294010801703e6014c2404021800e193c25284a7003e0244003864f057d007e00285c10182031c0cd817f0482040411085e107be01a4036401d800e07542e0811f00320bd200bc00705f5004600380911009002e0028611036e071c2224007801601ec0028011000e002c0138017003a007c01080050a1e10dc1e889b10fa202e40d989c517e21c3442b835f008e2e0410481ed15d5008641a81290f85007e1c08303000a064415a803b005d007600b8007003a086405d81290f3500760028007002e17040108005003a0f4400f879b006a1e0c0358b97176206cc5c280ea803f001400f839b14ae0d2c1af804310ae0fac20081890591007e00287d10c6e00f200ec8350f1a04443e14017800a001c00b89b1045d005e0038011002e28cc005801d07a20acc00b830304e200ec19b81690326043c25985d508ca01c4020401d8022005c159800b060620d4138803b11e60cdc2328193021e01c41f94011801601ec00280070b82002c00e801f004200c421b802d0056001428785c108e204a40358b97176226bc00883110f7a17bc0ac8182805b1ffc01687d0805703a4015802d110a06cc0f1855b128a03f402f80a10ee500ae002843701d21ef431b821f00d62e5c5d88a6903e21cbc35f8235008e1ce40198495178d007e015801f007f) (q (ReplayFast.packedGroup 2 0x14000810700121844005817d063a0c64128802d001a07cc23284ad029e2b7a006c003000a05f4013800d106a2b7c5a8814f02961ffc5f88bbd10ad002e00280030022009c0048611001a005441a81b300461ffc5f8800b10ad003e0c7801280170014008835f0c2210dc0d98be68003000c0038005020e) (ReplayFast.packedGroup 1 0x5800100121d1c00280070016000400480330426005c40283d1170a000c23287c1062205b411940038006001c00286e3001e01544054001800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2467192 : (runProg 6 (evenMask 217) (s2467192,get4 s2467192 0) p2467192).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h22 h26 h28 h29 h30 h33 h48 h58 h60 h64 h90 h93 h100 h106 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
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
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u18 := (R (R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u10 := (R (R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u74 := (R u10 Z440 10)
  have u82 := (R u18 Z864 18)
  have good : Claims4 f s2467192 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4049,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1020 u82 82),(R (R u106 (R Z2168 u74 74) 106) u122 122),(R u121 Z2940 121)⟩,⟨(R u7 Z341 7),Z1227,(R u106 Z2374 106),(R (R Z3236 u64 64) u191 191)⟩,⟨Z592,Z1585,Z2645,Z3524⟩,⟨(R u48 Z776 48),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2792,Z3939⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4094,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1127 u82 82),Z2219,(R u57 Z3015 57)⟩,⟨Z387,Z1384,(R Z2433 u112 112),(R (R Z3313 u112 112) u124 124)⟩,⟨(R (R Z649 u69 69) u93 93),Z1634,(R u60 Z2664 60),Z3666⟩,⟨(R u18 (R u1 Z817 1) 18),(R u37 Z1911 37),Z2815,(R Z3961 u22 22)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4122,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u71 Z1167 71),(R (R (R Z2274 u100 100) u112 112) u124 124),(R u57 (R u29 Z3124 29) 57)⟩,⟨Z496,(R u29 Z1463 29),(R Z2511 u33 33),Z3359⟩,⟨(R u7 Z710 7),Z1658,(R u37 Z2710 37),Z3757⟩,⟨Z922,(R u101 (R u71 Z1988 71) 101),Z2859,Z3986⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4157,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1204 u22 22),(R u101 Z2322 101),Z3192⟩,⟨Z540,(R u29 Z1555 29),(R Z2588 u122 122),Z3443⟩,⟨(R u71 Z748 71),(R (R Z1787 u3 3) u33 33),Z2758,Z3896⟩,⟨Z964,Z2064,Z2907,(R Z4009 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4069,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1046 u5 5) u22 22),Z2185,(R u121 Z2944 121)⟩,⟨(R Z360 u136 136),Z1233,(R u48 Z2383 48),Z3253⟩,⟨(R Z596 u74 74),Z1597,(R u60 Z2649 60),Z3551⟩,⟨Z785,(R u101 Z1892 101),Z2796,Z3945⟩⟩,⟨⟨⟨Z141,(R Z4103 u100 100),Z141,Z141⟩,(R u7 Z1135 7),Z2223,(R u121 Z3039 121)⟩,⟨(R u1 Z398 1),Z1389,(R u48 Z2450 48),Z3318⟩,⟨Z656,Z1641,Z2674,Z3699⟩,⟨(R u65 Z849 65),(R u101 Z1934 101),Z2830,(R Z3968 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u22 22),Z4128,(R (R (R Z272 u2 2) u5 5) u22 22),(R (R (R Z272 u2 2) u5 5) u22 22)⟩,(R u71 Z1174 71),(R u37 Z2285 37),(R u121 Z3142 121)⟩,⟨Z512,(R (R (R u29 Z1471 29) u30 30) u157 157),(R u121 Z2525 121),Z3385⟩,⟨(R u7 Z719 7),(R u101 (R u65 Z1704 65) 101),(R u37 Z2719 37),Z3810⟩,⟨Z935,Z2011,Z2875,Z3991⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4163,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1210,(R u48 Z2333 48),(R Z3205 u122 122)⟩,⟨Z546,Z1559,(R (R Z2593 u82 82) u122 122),Z3469⟩,⟨Z758,(R Z1814 u100 100),Z2770,Z3906⟩,⟨(R u18 Z971 18),(R (R Z2086 u33 33) u42 42),Z2911,(R Z4015 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4075,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1070 u69 69) u93 93),(R Z2194 u171 171),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u71 Z364 71),Z1341,(R u48 Z2392 48),Z3261⟩,⟨(R u29 Z609 29),(R Z1605 u93 93),Z2653,Z3635⟩,⟨Z796,(R u101 Z1899 101),Z2802,Z3950⟩⟩,⟨⟨⟨Z161,(R Z4109 u100 100),Z161,Z161⟩,(R u7 Z1143 7),(R u60 Z2231 60),(R u57 Z3106 57)⟩,⟨(R u65 Z430 65),Z1393,(R (R (R u48 Z2460 48) u64 64) u176 176),Z3323⟩,⟨Z680,Z1650,(R (R Z2694 u100 100) u124 124),Z3742⟩,⟨(R Z859 u82 82),(R u101 Z1939 101),Z2837,Z3974⟩⟩,⟨⟨⟨Z289,Z4141,Z289,Z289⟩,Z1187,(R u101 Z2304 101),Z3166⟩,⟨Z522,Z1541,Z2541,Z3412⟩,⟨(R Z728 u143 143),(R (R Z1735 u2 2) u33 33),(R u101 Z2738 101),Z3820⟩,⟨Z945,(R u48 Z2028 48),(R (R Z2885 u64 64) u184 184),Z3997⟩⟩,⟨⟨(R u71 Z330 71),Z1219,(R u48 Z2345 48),(R Z3210 u122 122)⟩,⟨Z551,(R u29 Z1564 29),(R Z2616 u179 179),Z3495⟩,⟨(R u48 Z765 48),Z1831,Z2780,Z3919⟩,⟨Z1002,(R u121 Z2102 121),(R u57 Z2924 57),(R Z4038 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4083,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1118,Z2207,(R u57 Z3011 57)⟩,⟨(R u71 Z368 71),(R (R (R Z1365 u25 25) u28 28) u155 155),Z2424,Z3294⟩,⟨Z629,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2657,Z3651⟩,⟨(R Z808 u112 112),(R u37 Z1906 37),Z2808,Z3956⟩⟩,⟨⟨⟨Z178,Z4116,Z178,Z178⟩,(R u7 Z1149 7),(R u48 Z2241 48),(R u57 Z3116 57)⟩,⟨(R u26 (R u10 Z446 10) 26),Z1437,(R u57 Z2493 57),Z3328⟩,⟨Z702,Z1654,Z2700,Z3752⟩,⟨(R (R u18 (R Z887 u2 2) 18) u22 22),(R u37 (R u7 Z1962 7) 37),Z2850,Z3979⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4146,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1200,(R u101 Z2313 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z529,(R (R Z1548 u90 90) u93 93),(R (R Z2562 u58 58) u178 178),Z3424⟩,⟨(R u71 Z740 71),(R u106 Z1758 106),Z2748,Z3825⟩,⟨Z952,Z2034,Z2902,(R Z4004 u22 22)⟩⟩,⟨⟨Z334,Z1223,(R u106 Z2362 106),(R (R Z3232 u64 64) u191 191)⟩,⟨Z579,(R u29 Z1569 29),Z2641,Z3505⟩,⟨Z772,(R Z1843 u164 164),Z2786,Z3930⟩,⟨Z1015,(R u106 Z2154 106),(R u121 Z2936 121),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),Z4066,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33)⟩,Z1021,(R (R u106 (R Z2169 u74 74) 106) u122 122),(R u121 Z2941 121)⟩,⟨(R u7 Z342 7),Z1228,Z2375,Z3240⟩,⟨(R Z593 u74 74),Z1586,Z2646,Z3545⟩,⟨(R u48 Z777 48),(R u101 Z1889 101),Z2793,Z3940⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4096,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1128 u82 82),Z2220,(R u121 Z3036 121)⟩,⟨(R u10 (R u1 Z389 1) 10),Z1385,(R u48 Z2437 48),(R (R Z3315 u112 112) u124 124)⟩,⟨(R (R Z651 u69 69) u93 93),Z1636,(R u60 Z2665 60),Z3668⟩,⟨(R u18 (R u1 Z821 1) 18),(R u37 Z1913 37),Z2817,Z3963⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4123,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u71 Z1169 71),Z2276,(R u121 Z3132 121)⟩,⟨Z499,(R (R (R u29 (R Z1468 u25 25) 29) u30 30) u157 157),(R u121 Z2516 121),Z3375⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1692 65) 101),(R u37 Z2712 37),Z3769⟩,⟨Z924,(R u101 (R u71 Z1997 71) 101),Z2862,(R Z3987 u100 100)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4158,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R Z1205 u22 22),Z2325,Z3199⟩,⟨Z541,(R u29 Z1556 29),(R (R Z2589 u82 82) u122 122),Z3445⟩,⟨(R u71 Z749 71),(R (R Z1788 u3 3) u33 33),Z2764,Z3898⟩,⟨Z966,(R u57 Z2076 57),Z2908,(R Z4011 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4071,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1050,Z2188,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u71 Z361 71),(R u121 Z1276 121),(R u48 Z2385 48),Z3258⟩,⟨(R Z598 u74 74),Z1598,Z2650,Z3613⟩,⟨Z787,(R u101 Z1895 101),Z2797,Z3947⟩⟩,⟨⟨⟨Z158,(R Z4104 u100 100),Z158,Z158⟩,(R u7 Z1137 7),(R u48 Z2228 48),(R u121 Z3040 121)⟩,⟨(R u1 Z402 1),Z1390,(R (R (R u48 Z2456 48) u64 64) u176 176),Z3319⟩,⟨(R u10 Z659 10),Z1642,Z2677,Z3701⟩,⟨(R u65 Z851 65),(R u101 Z1936 101),Z2832,Z3969⟩⟩,⟨⟨⟨Z284,Z4129,Z284,Z284⟩,(R u71 Z1175 71),(R u37 Z2290 37),(R u121 Z3143 121)⟩,⟨(R Z514 u3 3),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u157 157),(R u121 Z2529 121),Z3386⟩,⟨(R u7 Z722 7),Z1712,(R Z2722 u181 181),Z3811⟩,⟨(R Z938 u3 3),(R u48 Z2022 48),(R (R Z2880 u64 64) u184 184),Z3993⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4164,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1213,Z2339,(R Z3206 u122 122)⟩,⟨(R u10 Z547 10),Z1560,Z2594,Z3471⟩,⟨Z761,Z1817,(R Z2776 u22 22),Z3910⟩,⟨(R u18 Z973 18),(R u121 (R u106 Z2093 106) 121),(R u57 Z2919 57),(R Z4016 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4077,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1073 u69 69) u93 93),(R Z2195 u171 171),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u71 Z365 71),Z1358,Z2394,Z3262⟩,⟨(R u29 Z618 29),Z1606,Z2654,Z3641⟩,⟨Z798,(R u101 Z1901 101),Z2803,Z3952⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),(R Z4110 u100 100),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,(R u7 Z1145 7),Z2232,(R u57 Z3110 57)⟩,⟨(R u65 Z431 65),Z1425,(R (R (R u48 Z2461 48) u64 64) u176 176),Z3324⟩,⟨Z693,Z1651,(R (R Z2697 u100 100) u124 124),Z3743⟩,⟨(R u26 (R u18 Z866 18) 26),(R u101 Z1940 101),Z2839,Z3975⟩⟩,⟨⟨⟨Z290,Z4142,Z290,Z290⟩,Z1189,(R u101 Z2307 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z523,Z1542,(R u18 Z2548 18),Z3415⟩,⟨(R u71 Z733 71),(R (R (R Z1737 u2 2) u33 33) u42 42),(R u101 Z2742 101),Z3821⟩,⟨Z947,(R u48 Z2029 48),Z2887,Z3998⟩⟩,⟨⟨(R u71 Z331 71),Z1220,Z2349,Z3211⟩,⟨(R u10 Z557 10),(R u29 Z1565 29),(R Z2618 u179 179),Z3496⟩,⟨(R u48 Z768 48),(R Z1839 u164 164),Z2781,Z3920⟩,⟨Z1004,(R u121 Z2106 121),(R u57 Z2926 57),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4084,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1123 u82 82),Z2214,(R u57 Z3012 57)⟩,⟨(R u71 Z369 71),Z1368,Z2427,Z3299⟩,⟨Z632,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u60 Z2658 60),Z3661⟩,⟨(R Z809 u112 112),(R u37 Z1907 37),Z2810,Z3958⟩⟩,⟨⟨⟨Z179,Z4117,Z179,Z179⟩,(R u71 Z1158 71),(R u60 (R u48 Z2242 48) 60),(R u57 Z3117 57)⟩,⟨(R u26 (R u10 Z452 10) 26),(R (R Z1443 u90 90) u124 124),(R u57 Z2497 57),Z3351⟩,⟨(R Z703 u74 74),Z1655,(R u37 Z2703 37),Z3753⟩,⟨Z917,(R u37 (R u7 Z1971 7) 37),Z2855,(R Z3980 u22 22)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4153,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1201,(R u101 Z2316 101),Z3186⟩,⟨Z531,(R (R Z1551 u90 90) u93 93),Z2568,Z3425⟩,⟨(R u71 Z742 71),(R Z1761 u100 100),Z2753,Z3854⟩,⟨Z954,Z2053,Z2903,(R (R Z4005 u22 22) u100 100)⟩⟩,⟨⟨(R u7 Z337 7),Z1224,Z2365,(R (R Z3233 u64 64) u191 191)⟩,⟨Z581,Z1571,Z2642,Z3506⟩,⟨(R u48 Z773 48),(R Z1844 u164 164),Z2788,Z3932⟩,⟨(R Z1017 u82 82),(R (R u106 Z2164 106) u122 122),(R u121 Z2937 121),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4067 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1022 u82 82),Z2170,(R u121 Z2942 121)⟩,⟨(R u7 Z343 7),Z1231,(R Z2379 u112 112),Z3246⟩,⟨(R Z594 u74 74),Z1588,Z2647,Z3547⟩,⟨(R u48 Z778 48),(R u101 Z1890 101),Z2794,(R Z3941 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4100,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1129,Z2221,(R u121 Z3037 121)⟩,⟨(R u10 (R u1 Z392 1) 10),Z1387,(R u48 Z2439 48),(R (R Z3316 u112 112) u124 124)⟩,⟨Z652,Z1638,Z2666,Z3670⟩,⟨(R u1 Z823 1),(R u101 Z1932 101),Z2824,Z3965⟩⟩,⟨⟨⟨Z247,Z4124,Z247,Z247⟩,(R u71 Z1171 71),(R u37 Z2278 37),(R u121 Z3136 121)⟩,⟨Z503,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u157 157),(R u121 Z2519 121),Z3382⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1698 65) 101),(R u37 Z2714 37),Z3773⟩,⟨Z926,(R u101 (R u71 Z1999 71) 101),Z2863,Z3988⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4160,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1206 u22 22),Z2329,Z3200⟩,⟨Z544,(R u29 Z1557 29),(R (R Z2591 u82 82) u122 122),Z3446⟩,⟨(R u71 Z751 71),(R (R Z1791 u3 3) u33 33),Z2765,Z3900⟩,⟨Z969,(R u57 Z2080 57),Z2909,(R Z4012 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4073,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1053,(R Z2191 u171 171),Z2999⟩,⟨(R u71 Z362 71),(R u121 Z1277 121),(R u48 Z2388 48),Z3259⟩,⟨Z599,(R Z1600 u93 93),Z2651,Z3632⟩,⟨Z790,(R u101 Z1896 101),Z2798,(R Z3948 u100 100)⟩⟩,⟨⟨⟨Z159,(R Z4106 u100 100),Z159,Z159⟩,(R u7 Z1139 7),(R u60 (R u48 Z2229 48) 60),(R u121 Z3041 121)⟩,⟨(R u65 Z424 65),Z1391,(R (R (R u48 Z2458 48) u64 64) u176 176),Z3321⟩,⟨(R u10 Z665 10),Z1647,Z2680,Z3703⟩,⟨(R u65 Z854 65),(R u101 Z1937 101),Z2833,Z3970⟩⟩,⟨⟨⟨Z285,Z4130,Z285,Z285⟩,Z1177,(R u37 Z2291 37),(R Z3155 u93 93)⟩,⟨(R Z515 u3 3),(R (R u29 (R Z1473 u25 25) 29) u157 157),(R u121 Z2532 121),Z3388⟩,⟨(R u7 Z723 7),Z1724,(R u101 Z2729 101),Z3813⟩,⟨(R Z940 u3 3),(R u48 Z2025 48),(R (R Z2881 u64 64) u184 184),Z3994⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4167,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1215,(R u48 Z2343 48),(R Z3207 u122 122)⟩,⟨(R u10 Z548 10),Z1562,Z2613,Z3488⟩,⟨(R u48 Z762 48),Z1819,(R Z2777 u22 22),Z3914⟩,⟨(R u18 Z982 18),(R u121 (R u106 Z2096 106) 121),(R u57 Z2920 57),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4078,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1075 u69 69) u93 93),Z2201,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u71 Z366 71),(R (R (R Z1363 u25 25) u28 28) u155 155),Z2408,Z3263⟩,⟨(R Z621 u5 5),Z1614,(R u60 Z2655 60),Z3644⟩,⟨Z801,(R u101 (R Z1904 u69 69) 101),Z2806,Z3954⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),(R Z4112 u100 100),(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,(R u7 Z1146 7),(R u60 Z2233 60),(R u57 Z3111 57)⟩,⟨(R Z436 u74 74),Z1426,Z2488,Z3325⟩,⟨(R Z699 u74 74),Z1652,(R (R Z2698 u100 100) u124 124),Z3745⟩,⟨(R u26 (R u18 Z873 18) 26),(R u101 Z1941 101),Z2841,Z3976⟩⟩,⟨⟨⟨Z291,Z4143,Z291,Z291⟩,Z1191,(R u101 Z2310 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z525,Z1546,(R u18 Z2554 18),Z3420⟩,⟨(R u71 Z736 71),(R u106 Z1755 106),(R u101 Z2745 101),Z3823⟩,⟨Z948,Z2030,Z2894,(R Z4000 u22 22)⟩⟩,⟨⟨(R u71 Z332 71),Z1221,(R Z2354 u42 42),Z3226⟩,⟨(R (R Z571 u28 28) u140 140),(R u29 Z1566 29),(R Z2619 u179 179),Z3500⟩,⟨Z770,(R Z1841 u164 164),Z2783,Z3924⟩,⟨Z1005,(R u106 Z2145 106),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u185 185),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4088,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1124 u82 82),Z2217,(R u57 Z3013 57)⟩,⟨(R u71 Z370 71),Z1370,(R Z2430 u112 112),Z3305⟩,⟨Z638,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u60 Z2661 60),Z3663⟩,⟨Z811,(R u37 Z1908 37),Z2811,Z3959⟩⟩,⟨⟨⟨Z181,Z4120,Z181,Z181⟩,(R u71 Z1163 71),(R u60 Z2243 60),(R u57 (R u29 Z3118 29) 57)⟩,⟨(R (R u10 (R Z462 u2 2) 10) u42 42),(R (R Z1444 u90 90) u124 124),(R u57 Z2499 57),Z3352⟩,⟨(R Z704 u74 74),Z1656,(R u37 Z2706 37),Z3754⟩,⟨Z919,(R u37 (R u7 Z1973 7) 37),Z2856,Z3982⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4154,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1202,(R u101 Z2317 101),Z3187⟩,⟨Z535,Z1553,Z2573,Z3427⟩,⟨(R u71 Z745 71),Z1765,Z2754,Z3866⟩,⟨Z958,(R (R Z2058 u100 100) u112 112),Z2904,(R Z4006 u22 22)⟩⟩,⟨⟨(R u7 Z339 7),Z1225,(R u106 Z2372 106),(R (R Z3234 u64 64) u191 191)⟩,⟨Z590,Z1572,Z2643,Z3519⟩,⟨(R u48 Z774 48),(R u37 Z1876 37),Z2790,Z3936⟩,⟨(R Z1018 u82 82),(R (R u106 (R Z2166 u74 74) 106) u122 122),(R u121 Z2938 121),Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4068,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1023,Z2183,(R u121 Z2943 121)⟩,⟨(R u7 Z344 7),Z1232,Z2382,Z3252⟩,⟨(R Z595 u74 74),Z1589,Z2648,Z3550⟩,⟨Z779,(R u101 Z1891 101),Z2795,Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4102,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1132 7),Z2222,(R u121 Z3038 121)⟩,⟨(R u10 (R u1 Z396 1) 10),Z1388,(R u48 Z2444 48),Z3317⟩,⟨(R u10 Z653 10),Z1640,(R u60 Z2667 60),Z3689⟩,⟨(R u1 Z827 1),(R u101 Z1933 101),Z2829,Z3967⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u22 22),Z4125,(R (R (R Z270 u2 2) u5 5) u22 22),(R (R (R Z270 u2 2) u5 5) u22 22)⟩,(R u71 Z1172 71),(R u37 Z2281 37),(R u121 Z3137 121)⟩,⟨Z509,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u157 157),(R u121 Z2523 121),Z3384⟩,⟨(R u7 Z716 7),(R u101 (R u65 Z1703 65) 101),(R u37 Z2716 37),Z3774⟩,⟨Z932,(R u101 (R u71 Z2000 71) 101),Z2869,Z3989⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4161,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1209,(R u48 Z2332 48),Z3204⟩,⟨Z545,Z1558,(R (R Z2592 u82 82) u122 122),Z3449⟩,⟨Z754,(R Z1813 u100 100),Z2767,(R Z3902 u22 22)⟩,⟨Z970,(R u57 Z2083 57),Z2910,(R Z4013 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4074,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1056,(R Z2193 u171 171),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u71 Z363 71),(R (R Z1282 u90 90) u93 93),(R u48 Z2389 48),Z3260⟩,⟨(R u29 Z605 29),(R Z1603 u93 93),(R u60 Z2652 60),Z3633⟩,⟨Z795,(R u101 Z1898 101),Z2799,Z3949⟩⟩,⟨⟨⟨Z160,(R Z4108 u100 100),Z160,Z160⟩,(R u7 Z1141 7),(R u48 Z2230 48),Z3105⟩,⟨(R u65 Z427 65),Z1392,(R (R (R u48 Z2459 48) u64 64) u176 176),Z3322⟩,⟨(R (R Z676 u30 30) u142 142),Z1648,Z2686,Z3706⟩,⟨(R u65 Z856 65),(R u101 Z1938 101),Z2834,Z3972⟩⟩,⟨⟨⟨Z287,Z4131,Z287,Z287⟩,Z1182,(R Z2299 u173 173),Z3158⟩,⟨(R Z519 u3 3),Z1540,Z2537,Z3390⟩,⟨(R u7 Z725 7),(R (R (R Z1734 u2 2) u33 33) u42 42),(R u101 Z2736 101),Z3816⟩,⟨(R Z943 u3 3),(R u48 Z2026 48),(R (R Z2884 u64 64) u184 184),Z3995⟩⟩,⟨⟨(R u71 Z328 71),Z1217,(R u48 Z2344 48),(R Z3209 u122 122)⟩,⟨(R u10 Z550 10),Z1563,(R Z2615 u179 179),Z3491⟩,⟨Z764,Z1822,(R Z2778 u22 22),(R Z3916 u100 100)⟩,⟨(R (R Z995 u28 28) u148 148),(R u121 (R u106 Z2100 106) 121),(R u57 Z2923 57),Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4080 u100 100),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1111,Z2205,(R u57 Z3010 57)⟩,⟨(R u71 Z367 71),(R (R (R Z1364 u25 25) u28 28) u155 155),Z2420,Z3292⟩,⟨Z626,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u60 Z2656 60),Z3645⟩,⟨(R Z806 u112 112),Z1905,Z2807,Z3955⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z4113 u100 100),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R u7 Z1148 7),(R u60 (R u48 Z2240 48) 60),(R u57 (R u29 Z3112 29) 57)⟩,⟨(R u26 (R u10 Z443 10) 26),Z1428,(R u57 Z2490 57),Z3327⟩,⟨(R Z701 u74 74),Z1653,(R (R Z2699 u100 100) u124 124),Z3749⟩,⟨(R u26 (R u18 Z879 18) 26),Z1958,Z2843,Z3978⟩⟩,⟨⟨⟨Z293,Z4145,Z293,Z293⟩,Z1199,(R u101 Z2311 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z526,(R (R Z1547 u90 90) u93 93),(R u18 Z2560 18),Z3422⟩,⟨(R u71 Z739 71),(R u106 Z1756 106),(R u101 Z2746 101),Z3824⟩,⟨Z950,(R u48 Z2031 48),Z2896,(R Z4002 u22 22)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1222,(R u106 Z2361 106),Z3231⟩,⟨Z577,(R u29 Z1568 29),(R Z2620 u179 179),Z3501⟩,⟨(R u48 Z771 48),(R Z1842 u164 164),Z2784,Z3928⟩,⟨Z1006,(R u106 Z2148 106),(R u121 Z2935 121),Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4092,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,(R Z1125 u82 82),Z2218,(R u57 Z3014 57)⟩,⟨Z386,Z1381,(R Z2432 u112 112),(R (R Z3311 u112 112) u124 124)⟩,⟨(R (R Z646 u69 69) u93 93),Z1633,(R u60 Z2662 60),Z3665⟩,⟨(R u18 (R u1 Z814 1) 18),(R u37 Z1910 37),Z2813,Z3960⟩⟩,⟨⟨⟨Z184,Z4121,Z184,Z184⟩,(R u71 Z1165 71),(R u106 Z2253 106),(R u57 (R u29 Z3123 29) 57)⟩,⟨Z493,(R (R Z1446 u90 90) u124 124),(R u57 Z2503 57),Z3353⟩,⟨(R u7 Z707 7),Z1657,(R u37 Z2708 37),Z3756⟩,⟨Z921,(R u37 (R u7 Z1974 7) 37),Z2858,Z3984⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4156,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1203 u22 22),(R u101 Z2320 101),Z3188⟩,⟨Z538,(R u29 Z1554 29),Z2579,Z3430⟩,⟨(R u71 Z746 71),Z1773,Z2755,Z3868⟩,⟨Z961,(R (R Z2059 u100 100) u112 112),Z2906,(R Z4007 u22 22)⟩⟩,⟨⟨(R u7 Z340 7),Z1226,(R u106 Z2373 106),(R (R Z3235 u64 64) u191 191)⟩,⟨Z591,Z1584,Z2644,Z3521⟩,⟨Z775,(R u37 Z1885 37),Z2791,Z3938⟩,⟨(R Z1019 u82 82),(R (R u106 (R Z2167 u74 74) 106) u122 122),(R u121 Z2939 121),Z4048⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2467192 ok2467192)
