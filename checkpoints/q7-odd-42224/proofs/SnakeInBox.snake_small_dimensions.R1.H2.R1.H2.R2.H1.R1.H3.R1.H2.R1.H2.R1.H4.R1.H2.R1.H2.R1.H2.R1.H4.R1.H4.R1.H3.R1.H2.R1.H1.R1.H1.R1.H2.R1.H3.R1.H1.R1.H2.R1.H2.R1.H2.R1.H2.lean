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
private def s2466656 : Store4 := (node (node (node (node (node (lf 2113554) (lf 9076626847213796245654) (lf 1925227) (lf 105565330604086)) (node (lf 221203) (lf 9445602263833815416992) (lf 67078128943186) (lf 221203)) (node (lf 990895282853224588) (lf 131955422773452) (lf 572024230268092478) (lf 990895282853224588)) (node (lf 1044936280432255142) (lf 8389369885) (lf 3318163) (lf 1044936280432255142))) (node (node (lf 1237127) (lf 16912982172) (lf 7584194637) (lf 15302393920)) (node (lf 47832447049751) (lf 1035941177349128326) (lf 974903) (lf 47832447049751)) (node (lf 12819095703) (lf 14765670596) (lf 141304291885296) (lf 12819095703)) (node (lf 3288719399) (lf 140202699612375) (lf 1105992) (lf 3288719399))) (node (node (lf 112160656195725) (lf 69823216672815) (lf 69826572574767) (lf 14362001480)) (node (lf 1677910025) (lf 1053962173398220994) (lf 8389615707) (lf 1677910025)) (node (lf 4362346513) (lf 1777753) (lf 3260687) (lf 4362346513)) (node (lf 1450033) (lf 15772475619) (lf 13892780056) (lf 1450033))) (node (node (lf 3288604689) (lf 4362469408) (lf 508967238281003088) (lf 17047347326)) (node (lf 1946378259) (lf 663631) (lf 8389607516) (lf 1946378259)) (node (lf 56628540203047) (lf 8255168603) (lf 3350935) (lf 56628540203047)) (node (lf 1080969475564880016) (lf 9076870068535266394310) (lf 126454307012636) (lf 1080969475564880016)))) (node (node (node (lf 1597573) (lf 106115288719513) (lf 7181459499) (lf 13893025846)) (node (lf 12013723795) (lf 1859779) (lf 2023603) (lf 12013723795)) (node (lf 6375612447) (lf 5839151123) (lf 141304358887615) (lf 6375612447)) (node (lf 1044936280432255112) (lf 139103053766813) (lf 3285391) (lf 1044936280432255112))) (node (node (lf 40133852274697) (lf 4362592287) (lf 139104127639781) (lf 139650862661696)) (node (lf 100615582834835) (lf 3837319128084159954952) (lf 7986798679) (lf 100615582834835)) (node (lf 35736342749213) (lf 4353854988144777773126) (lf 3195139) (lf 35736342749213)) (node (lf 7449468971) (lf 1144036915530023070) (lf 1867911) (lf 7449468971))) (node (node (lf 1187975) (lf 140200686117047) (lf 132507192090855) (lf 16912449608)) (node (lf 119307817394327) (lf 6241755205) (lf 1040507) (lf 119307817394327)) (node (lf 106113677910169) (lf 48934106505241) (lf 3195157) (lf 106113677910169)) (node (lf 4362477585) (lf 130307766132933) (lf 131951596797976) (lf 4362477585))) (node (node (lf 9731940489) (lf 141300197744829) (lf 141303419363565) (lf 138552827412566)) (node (lf 120407194837147) (lf 1712335) (lf 141304224653501) (lf 120407194837147)) (node (lf 127004935774371) (lf 16846135515) (lf 3342661) (lf 127004935774371)) (node (lf 1499191) (lf 9076870068535266164902) (lf 12215189558) (lf 1499191)))) (node (node (node (lf 1597587) (lf 101717040758936) (lf 16040943787) (lf 131953610063926)) (node (lf 237587) (lf 13758931077) (lf 1859795) (lf 237587)) (node (lf 6375596055) (lf 14698602707) (lf 9445881521099733975230) (lf 6375596055)) (node (lf 15704899755) (lf 139103053652125) (lf 3187075) (lf 15704899755))) (node (node (lf 92918464454789) (lf 69823350956087) (lf 139104127590605) (lf 14362894422)) (node (lf 118209782161559) (lf 1679555) (lf 17114783959) (lf 118209782161559)) (node (lf 4362346527) (lf 122610110881991) (lf 3350935) (lf 4362346527)) (node (lf 11879702699) (lf 51682952740896) (lf 17046757502) (lf 11879702699))) (node (node (lf 1433759) (lf 140200551833759) (lf 140203773485287) (lf 1867855)) (node (lf 828750302635278472) (lf 15906513101) (lf 16980599019) (lf 828750302635278472)) (node (lf 106113677861009) (lf 14564384921) (lf 3277079) (lf 106113677861009)) (node (lf 106114751783081) (lf 129757741859012) (lf 100066027552796) (lf 106114751783081))) (node (node (lf 11879456905) (lf 141300197744801) (lf 8892402629997261095088) (lf 16913301628)) (node (lf 119857371898002) (lf 1712209) (lf 1153060609606910140) (lf 119857371898002)) (node (lf 127005875298467) (lf 16846119067) (lf 3162443) (lf 127005875298467)) (node (lf 105015777091763) (lf 62129454243913) (lf 1376335) (lf 105015777091763)))) (node (node (node (lf 13221568645) (lf 8187625498) (lf 7584194667) (lf 12885491776)) (node (lf 30238247673875) (lf 56630687899719) (lf 2023543) (lf 30238247673875)) (node (lf 14966595743) (lf 14832836805) (lf 141304359002353) (lf 14966595743)) (node (lf 892971) (lf 8523604055) (lf 1376391) (lf 892971))) (node (node (lf 756683911430455428) (lf 4228309023) (lf 62129856929895) (lf 16913031292)) (node (lf 6715326495144419672198) (lf 1925327) (lf 16577650871) (lf 6715326495144419672198)) (node (lf 4362346525) (lf 9076798002144061571222) (lf 3326217) (lf 4362346525)) (node (lf 12819226795) (lf 194620672491619) (lf 105563317338136) (lf 12819226795))) (node (node (lf 1187857) (lf 1581121) (lf 9372022478413690945710) (lf 16107044943)) (node (lf 7969822190145161576584) (lf 15906611405) (lf 2072701) (lf 7969822190145161576584)) (node (lf 12013854883) (lf 6241869907) (lf 3178785) (lf 12013854883)) (node (lf 132504104607913) (lf 4353927054535982596166) (lf 10469629980) (lf 132504104607913))) (node (node (lf 14027202705) (lf 7121298999747529801888) (lf 1007735) (lf 139653412798566)) (node (lf 846764701413228684) (lf 7583965257) (lf 2089087) (lf 846764701413228684)) (node (lf 97318121824393) (lf 6241869853) (lf 3178845) (lf 97318121824393)) (node (lf 135801968320663) (lf 128108608659625) (lf 15436415078) (lf 135801968320663))))) (node (node (node (node (lf 1106053) (lf 9076653869361651826838) (lf 7449976939) (lf 13087719478)) (node (lf 679955) (lf 1614019) (lf 2056439) (lf 679955)) (node (lf 2214846491) (lf 114912791199888) (lf 572022031244836926) (lf 2214846491)) (node (lf 1044931881915957384) (lf 12839492372788972978204) (lf 3309923) (lf 1044931881915957384))) (node (node (lf 1368199) (lf 1564735) (lf 8389501005) (lf 126456722931776)) (node (lf 10256632915856673923090) (lf 3837319128084159971396) (lf 8523800679) (lf 10256632915856673923090)) (node (lf 14966579351) (lf 14765719748) (lf 141304291786944) (lf 14966579351)) (node (lf 4228259887) (lf 140202699612319) (lf 1105999) (lf 4228259887))) (node (node (lf 112160656171140) (lf 69823216672799) (lf 69826438291503) (lf 1867848)) (node (lf 2214797321) (lf 1679437) (lf 1024123) (lf 2214797321)) (node (lf 87045020344130017658339344) (lf 5973401673) (lf 3293455) (lf 87045020344130017658339344)) (node (lf 4362477615) (lf 15504007331) (lf 117657945423896) (lf 4362477615))) (node (node (lf 5436088337) (lf 106115691421881) (lf 508967238281003056) (lf 15302574166)) (node (lf 6107144219) (lf 647239) (lf 8389492828) (lf 6107144219)) (node (lf 161631833538599) (lf 6376087579) (lf 3178821) (lf 161631833538599)) (node (lf 12282388643) (lf 9076870068535266394278) (lf 131951865233436) (lf 12282388643)))) (node (node (node (lf 1204359) (lf 101717107875993) (lf 4501501009324950700074) (lf 117659958689846)) (node (lf 12013756563) (lf 1613893) (lf 2056419) (lf 12013756563)) (node (lf 2080595991) (lf 1761491) (lf 140204578693311) (lf 2080595991)) (node (lf 1400875) (lf 16980353229) (lf 3309935) (lf 1400875))) (node (node (lf 145137145610249) (lf 8523358271) (lf 139104396091621) (lf 1597512)) (node (lf 118207768879251) (lf 745549) (lf 7986798647) (lf 118207768879251)) (node (lf 2214846493) (lf 4353854988144777773078) (lf 3227907) (lf 2214846493)) (node (lf 4228243495) (lf 6376005665) (lf 15436144742) (lf 4228243495))) (node (node (lf 1302673) (lf 140200686117039) (lf 140203907735787) (lf 17046683720)) (node (lf 119307280507017) (lf 7315497029) (lf 1007723) (lf 119307280507017)) (node (lf 88521223381137) (lf 729161) (lf 3227925) (lf 88521223381137)) (node (lf 7583834161) (lf 1062977070778040516) (lf 138548666662936) (lf 7583834161))) (node (node (lf 10805715085) (lf 106115691389089) (lf 141303419314385) (lf 139652339056726)) (node (lf 120407060603027) (lf 1695943) (lf 141304224522429) (lf 120407060603027)) (node (lf 100617059377319) (lf 14967070931) (lf 3211591) (lf 100617059377319)) (node (lf 64875347238950) (lf 9076870067985174806694) (lf 12886278208) (lf 64875347238950)))) (node (node (node (lf 1597603) (lf 4161093658) (lf 9224444023324234498218) (lf 138550679928886)) (node (lf 237593) (lf 15369543813) (lf 1859763) (lf 237593)) (node (lf 6375858207) (lf 14430134419) (lf 9445881521099197104318) (lf 6375858207)) (node (lf 401451) (lf 1826911) (lf 3219847) (lf 401451))) (node (node (lf 92919001325701) (lf 69823350956079) (lf 1080994218402152652) (lf 1867971)) (node (lf 100615985488019) (lf 1794253) (lf 17114783927) (lf 100615985488019)) (node (lf 2214830105) (lf 122609976533143) (lf 3178761) (lf 2214830105)) (node (lf 12819243183) (lf 50583441113120) (lf 85772107743256) (lf 12819243183))) (node (node (lf 1695903) (lf 864796144030826654) (lf 140203773452463) (lf 1867983)) (node (lf 972865490711134344) (lf 14832738501) (lf 16980599003) (lf 972865490711134344)) (node (lf 725166411895472272) (lf 14564376728) (lf 3195163) (lf 725166411895472272)) (node (lf 132503030849705) (lf 1892455) (lf 105563585773596) (lf 132503030849705))) (node (node (lf 14026940553) (lf 141300197728433) (lf 9445818464107209818288) (lf 17047519358)) (node (lf 1286173) (lf 5436448841) (lf 1153060609606779068) (lf 1286173)) (node (lf 127005875364007) (lf 9224371956933029675162) (lf 3195211) (lf 127005875364007)) (node (lf 100617327796375) (lf 7047274569) (lf 1695912) (lf 100617327796375)))) (node (node (node (lf 13221601413) (lf 139101174472861) (lf 8389501035) (lf 12885549120)) (node (lf 30238650343447) (lf 1468229558850879559) (lf 1040503) (lf 30238650343447)) (node (lf 10671579287) (lf 120960776290500) (lf 141304359002305) (lf 10671579287)) (node (lf 892977) (lf 6376054815) (lf 12214919222) (lf 892977))) (node (node (lf 1946296333) (lf 8523341879) (lf 69826572574827) (lf 17047249022)) (node (lf 7896026205551422750854) (lf 1794243) (lf 2056315) (lf 7896026205551422750854)) (node (lf 35736342700049) (lf 9076770979996205891734) (lf 3162383) (lf 35736342700049)) (node (lf 12819226791) (lf 15504023779) (lf 13087473688) (lf 12819226791))) (node (node (lf 2214731785) (lf 35738356162593) (lf 1974385) (lf 16107823216)) (node (lf 972878685320454280) (lf 14832738445) (lf 68727732019293) (lf 972878685320454280)) (node (lf 12013887651) (lf 8255152219) (lf 3211559) (lf 12013887651)) (node (lf 132503030800529) (lf 4353927054535982596134) (lf 13892812828) (lf 132503030800529))) (node (node (lf 7674638256168252833928) (lf 9445602264933595545776) (lf 1007715) (lf 138554572243056)) (node (lf 990879889489084556) (lf 5436416017) (lf 572024230805094494) (lf 990879889489084556)) (node (lf 128104447402121) (lf 68725718605853) (lf 3244381) (lf 128104447402121)) (node (lf 7010591510958326464662) (lf 132506789404841) (lf 16107503728) (lf 7010591510958326464662))))) (node (node (node (node (lf 1204357) (lf 9076653868811560468630) (lf 7315742819) (lf 12214403126)) (node (lf 1812127763) (lf 1630403) (lf 2023651) (lf 1812127763)) (node (lf 2214846487) (lf 1728595) (lf 141304358985951) (lf 2214846487)) (node (lf 1044936279962468488) (lf 16980353243) (lf 3211631) (lf 1044936279962468488))) (node (node (lf 1630343) (lf 4362592311) (lf 132507057873125) (lf 131954281152576)) (node (lf 10256777031044749778962) (lf 3837319124235667931144) (lf 8523800663) (lf 10256777031044749778962)) (node (lf 14966841503) (lf 1761367) (lf 3162371) (lf 14966841503)) (node (lf 7449485359) (lf 140202699579551) (lf 1695879) (lf 7449485359))) (node (node (lf 253969) (lf 106115691372719) (lf 110620845065368920025317422) (lf 15435874376)) (node (lf 396334361072549896) (lf 6241787981) (lf 8523833451) (lf 396334361072549896)) (node (lf 88521357631641) (lf 729175) (lf 3326223) (lf 88521357631641)) (node (lf 7583703087) (lf 130307766132963) (lf 15302066200) (lf 7583703087))) (node (node (lf 5436219409) (lf 106115691421873) (lf 508967238012370992) (lf 126458199326806)) (node (lf 10404368998033204142098) (lf 778319) (lf 141304224768237) (lf 10404368998033204142098)) (node (lf 161635054764071) (lf 14967087323) (lf 3195205) (lf 161635054764071)) (node (lf 12282388627) (lf 8781695141208057757862) (lf 138548935098396) (lf 12282388627)))) (node (node (node (lf 1335431) (lf 106115288604825) (lf 16040960235) (lf 15302311990)) (node (lf 945853788618670227) (lf 21743894597) (lf 2056403) (lf 945853788618670227)) (node (lf 6375596059) (lf 1794259) (lf 9445881521099734106334) (lf 6375596059)) (node (lf 876587) (lf 14832738461) (lf 3342703) (lf 876587))) (node (node (lf 145140366835721) (lf 35738356211759) (lf 132507057823949) (lf 1597519)) (node (lf 100615985504407) (lf 1486246157188972620) (lf 7986667575) (lf 100615985504407)) (node (lf 35736342749209) (lf 4353827965996922093590) (lf 3252619) (lf 35736342749209)) (node (lf 7449468967) (lf 51683221241936) (lf 16107233392) (lf 7449468967))) (node (node (lf 1433745) (lf 140200686117023) (lf 140203907735783) (lf 14362001487)) (node (lf 119309428007063) (lf 7315628109) (lf 1007707) (lf 119309428007063)) (node (lf 106113677893785) (lf 5973286937) (lf 3211543) (lf 106113677893785)) (node (lf 7583703057) (lf 129757943210210) (lf 139648178307096) (lf 7583703057))) (node (node (lf 11879456909) (lf 106115691323553) (lf 9445818464107210014928) (lf 15436906598)) (node (lf 86871888846994) (lf 1827023) (lf 139104127525053) (lf 86871888846994)) (node (lf 127005338443943) (lf 16846151899) (lf 3227975) (lf 127005338443943)) (node (lf 64875347238934) (lf 1908841) (lf 1597608) (lf 64875347238934)))) (node (node (node (lf 873787397950718084) (lf 8187789354) (lf 1941613) (lf 139650191573046)) (node (lf 151734483877906) (lf 1026932878448541828) (lf 1728691) (lf 151734483877906)) (node (lf 10805829783) (lf 14564352197) (lf 9445881518900173848766) (lf 10805829783)) (node (lf 7315267627) (lf 6376087639) (lf 10201653272) (lf 7315267627))) (node (node (lf 92919001391241) (lf 69823350956063) (lf 1135039063399416012) (lf 15436636262)) (node (lf 118209782145171) (lf 1925325) (lf 16577781975) (lf 118209782145171)) (node (lf 35736342732817) (lf 9076798002144061571270) (lf 3211529) (lf 35736342732817)) (node (lf 16040468655) (lf 1859683) (lf 11275534360) (lf 16040468655))) (node (node (lf 1695919) (lf 1144019871287591070) (lf 8855513644349823500462) (lf 15435874383)) (node (lf 972878685320454294) (lf 15906480325) (lf 17114816747) (lf 972878685320454294)) (node (lf 864779649745649808) (lf 1794139) (lf 3244315) (lf 864779649745649808)) (node (lf 132504104607919) (lf 61029808365639) (lf 13087506460) (lf 132504104607919))) (node (node (lf 11879587985) (lf 141300197695649) (lf 9445818464106941382832) (lf 131956831289446)) (node (lf 2214830107) (lf 7583965261) (lf 1139548160517701820) (lf 2214830107)) (node (lf 6715398561535624495238) (lf 1810525) (lf 3244363) (lf 6715398561535624495238)) (node (lf 105015642742935) (lf 7584161865) (lf 14362673238) (lf 105015642742935)))) (node (node (node (lf 107761535877253) (lf 12886450332) (lf 68727060930637) (lf 13893107776)) (node (lf 47832447000599) (lf 1468229559387799623) (lf 974951) (lf 47832447000599)) (node (lf 12819095707) (lf 14765719762) (lf 141304358904001) (lf 12819095707)) (node (lf 1433647) (lf 8523603999) (lf 12886007872) (lf 1433647))) (node (node (lf 86321394720901) (lf 8523341871) (lf 69826572574823) (lf 647240)) (node (lf 1253401) (lf 1925315) (lf 8523849851) (lf 1253401)) (node (lf 2214797329) (lf 9076798002144061472918) (lf 3211535) (lf 2214797329)) (node (lf 16040452263) (lf 15772459235) (lf 10201137176) (lf 16040452263))) (node (node (lf 3288473609) (lf 4362584112) (lf 62129856946257) (lf 16913129596)) (node (lf 1269787) (lf 15906480269) (lf 68727664902236) (lf 1269787)) (node (lf 1017911383730471075) (lf 6241869851) (lf 3227943) (lf 1017911383730471075)) (node (lf 132504104607889) (lf 4353900032388126785574) (lf 117658213859356) (lf 132504104607889))) (node (node (lf 1204243) (lf 9445602264933595545760) (lf 1007699) (lf 139654083887216)) (node (lf 990895282853224602) (lf 7583965201) (lf 572024230805094462) (lf 990895282853224602)) (node (lf 128104984289417) (lf 8389369933) (lf 3211615) (lf 128104984289417)) (node (lf 9076653869361651925158) (lf 132506789388457) (lf 16912810108) (lf 9076653869361651925158))))) (node (node (node (node (lf 1335429) (lf 106115288719529) (lf 7449960491) (lf 12214460470)) (node (lf 10403111059) (lf 1728707) (lf 2023635) (lf 10403111059)) (node (lf 4228128799) (lf 6107619411) (lf 141304358887647) (lf 4228128799)) (node (lf 8560118009301034123400) (lf 14832853149) (lf 3244399) (lf 8560118009301034123400))) (node (node (lf 1122313) (lf 4362592303) (lf 139104396091627) (lf 138551351017536)) (node (lf 10256777044239291965458) (lf 3837319128084159971336) (lf 8523800631) (lf 10256777044239291965458)) (node (lf 1318945) (lf 52232641372183) (lf 3187075) (lf 1318945)) (node (lf 3154468903) (lf 1004422578034032798) (lf 14362402902) (lf 3154468903))) (node (node (lf 1216014783430770704) (lf 106115691372703) (lf 110621361574202983892762670) (lf 16107044936)) (node (lf 88520954929289) (lf 7315529805) (lf 8523833435) (lf 88520954929289)) (node (lf 106113677910173) (lf 5973401673) (lf 3178773) (lf 106113677910173)) (node (lf 62126769446959) (lf 130307497681093) (lf 126454038577176) (lf 62126769446959))) (node (node (lf 2951695242168969035784) (lf 106115691421857) (lf 508966138500743216) (lf 131955757547606)) (node (lf 87421711769747) (lf 909391) (lf 139105067180253) (lf 87421711769747)) (node (lf 100616656707747) (lf 14832853203) (lf 3227973) (lf 100616656707747)) (node (lf 100067571941522) (lf 9076843046387410583718) (lf 139648446742556) (lf 100067571941522)))) (node (node (node (lf 1335443) (lf 105565532897448) (lf 15906726059) (lf 126456051843126)) (node (lf 204819) (lf 15369609413) (lf 2056371) (lf 204819)) (node (lf 4228112407) (lf 1728659) (lf 9445881521099734106302) (lf 4228112407)) (node (lf 11678343330) (lf 16980353181) (lf 3252619) (lf 11678343330))) (node (node (lf 145140366901257) (lf 35738356211743) (lf 139104396091597) (lf 1695939)) (node (lf 118208171548823) (lf 1695949) (lf 17114783975) (lf 118208171548823)) (node (lf 2214846489) (lf 4353854988144777674774) (lf 3326211) (lf 2214846489)) (node (lf 7449600047) (lf 51683221241888) (lf 16912539772) (lf 7449600047))) (node (node (lf 1302663) (lf 140200551833775) (lf 140203907735727) (lf 14362992726)) (node (lf 119307817394313) (lf 14832771277) (lf 17114833147) (lf 119307817394313)) (node (lf 106113677893777) (lf 729113) (lf 3227927) (lf 106113677893777)) (node (lf 62126769446929) (lf 127558718603460) (lf 11275567132) (lf 62126769446929))) (node (node (lf 10805715081) (lf 141300197744817) (lf 9445818464107210014896) (lf 16107995248)) (node (lf 119857371906203) (lf 1958095) (lf 1153060609606910172) (lf 119857371906203)) (node (lf 127005875314855) (lf 14967070875) (lf 3342663) (lf 127005875314855)) (node (lf 64874877337622) (lf 7584161895) (lf 1376328) (lf 64874877337622)))) (node (node (node (lf 9463472261) (lf 8187789338) (lf 68727060930667) (lf 13087801408)) (node (lf 1237015) (lf 1630279) (lf 1126035161941164210) (lf 1237015)) (node (lf 12819112095) (lf 14832787653) (lf 9408965512754617893054) (lf 12819112095)) (node (lf 352269) (lf 8523604059) (lf 10470088732) (lf 352269))) (node (node (lf 684626317392527492) (lf 4228309039) (lf 1957999) (lf 16107724912)) (node (lf 118209782210711) (lf 1794255) (lf 16577781943) (lf 118209782210711)) (node (lf 2214830097) (lf 8191327264458147414166) (lf 3227913) (lf 2214830097)) (node (lf 11745452199) (lf 7181492323) (lf 100065759117336) (lf 11745452199))) (node (node (lf 927837191354318982) (lf 1144019320927797406) (lf 9372026984762365821102) (lf 15436734566)) (node (lf 972878684850667656) (lf 13758931085) (lf 17114816731) (lf 972878684850667656)) (node (lf 11476983971) (lf 6376104027) (lf 3326235) (lf 11476983971)) (node (lf 106114751733905) (lf 61029808136231) (lf 10469572636) (lf 106114751733905))) (node (node (lf 14027071633) (lf 141300197630113) (lf 9445818463007429755056) (lf 138553901154406)) (node (lf 6241361947) (lf 5436448785) (lf 1153060608667254972) (lf 6241361947)) (node (lf 8486285992611741450374) (lf 8389369947) (lf 3342667) (lf 8486285992611741450374)) (node (lf 135802505322663) (lf 132506789404901) (lf 1867944) (lf 135802505322663)))) (node (node (node (lf 1122439) (lf 16913006781) (lf 8389533805) (lf 117660629778496)) (node (lf 47832446984211) (lf 963883583311200390) (lf 974935) (lf 47832446984211)) (node (lf 14966579355) (lf 14497235140) (lf 141304224686273) (lf 14966579355)) (node (lf 3288719403) (lf 105785658223678075989245982) (lf 1597575) (lf 3288719403))) (node (node (lf 112159850864772) (lf 8523341855) (lf 62129856897071) (lf 1695816)) (node (lf 2214797335) (lf 1925339) (lf 8389615723) (lf 2214797335)) (node (lf 4362346521) (lf 9076798001593970114710) (lf 3244303) (lf 4362346521)) (node (lf 16040583343) (lf 15369789603) (lf 10201194520) (lf 16040583343))) (node (node (lf 5435957257) (lf 4362584096) (lf 62129856946225) (lf 17046683727)) (node (lf 2080612379) (lf 1695823) (lf 8389607532) (lf 2080612379)) (node (lf 1368103) (lf 6376087635) (lf 3326247) (lf 1368103)) (node (lf 1080961229026295952) (lf 4353927054535982366758) (lf 15302098972) (lf 1080961229026295952))) (node (node (lf 188435) (lf 9445602264933327044768) (lf 811091) (lf 139654889193596)) (node (lf 990895282651873420) (lf 132505178579089) (lf 572024230804963390) (lf 990895282651873420)) (node (lf 828759099802173576) (lf 6241755165) (lf 3277151) (lf 828759099802173576)) (node (lf 9076653869361651925142) (lf 131957033582820) (lf 17047027838) (lf 9076653869361651925142))))))
set_option maxRecDepth 524288 in
private def p2466656 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e3e25381ea810f046c04380ba8f1b123418e4755838e105c35a45618ac21a5a387c34f0b811bb61a785ba8d3b0d14335463b868a193a31cc34f069616f231bc337067212d41504635877a125a319c2d7064118c616c82d5064118be06d80d106a202ea1f4c49506410f961f2848507d118b614183208c57092c34e461787f21c3a301c34b0e6500562d680148bdb16bc30b45bb8b2a16ea2eac59b0c0516962ce85ec8b2f169c2ea45938b56164a2c8c5970b21163e2d4858e8b0716c42c145818b3216022b6c5a10ad9167e26987548583169416045618b461582142c0250509115e0df8456853f0bac14f42a185d60a822b2c5a50ac90a76171829c85370b8c14d42c18b3e0b02009c0130581002600482c08023004416040158c6e005230bc639002916ee2dd80148c07180c00a45ed8c2e00522eac6310029164e31a80148b23175400a458f8c6600522c1c63b002916062f680148adb18ac00a45658c5e00522b0c62d00290aee15d8014850b0a1400a4287850e0052158c2b100290a0e141801485130a2400a455f8ac2157a2abc5610aad14e62b08538808f1604023455d8b1e15722a7c58f0a9d152e2c7854a8a93163c2b645438b261bb2294c5930a5114fe2c985648a77164c2a445098b2214221dcc5830771011e2a180468a1314ec02344698a7e011a22bc509081a11a422b46ff89521bfa36ec20b0db90ab617382ac8dc70a0c371468d89561a32350c20d0d411d561868754888b0b9c222444785ce111a1cfc2e5073d15c617785708073007c01c4037803e00da181c2e906050c0617483008177008405d4177804605da22ac2ef08a905d6011817487530bb41d4429585060a5222bc2ef08ad0e9e17683a6853f0a1414f445985de1162150c2850541047e176811e8173008405c478b8492147413f45418a82011a37ec0a50003000437e854c8f1302740f745298a5200023c3c43d09f91aae35580fc822f01d408b4573877e05722aac0b503fd14ae07280010a561552156c2ad088a15cc2c985848f0b12e405b81fe8f07123c288436986d20d9428847818042008c2d884b3040915660588336867b056424b4143808e050c29d85910ab10cde19b84870679162629385628a8316242a0472f89361cba3bfc49f0942182a3bec0ab06711dee1ba86d08dbb07fc0fe80ad0db91de61f783f50c891dde111843709f90d9e1b3836506691c9e24d8726848b091c12280568eeb123428646c18bde0fcc2fc451583ae1b02128c24f04a2015a03dc03500f5144e28a84830a251dce20f866e8ee30be4233476f897a13823b3c3bb0ecd1db604b839306711dae183839506511da625e84fe8a4b164429280008acf163c2b345378b1e14da3b3c4af089a0f823b2c42f09dd1b0e10386c28ec70cec19e831107511d861c7875f86420c8c3aec30b06a51d6e2618759870213822bbc57705591d5e20a84f48eab0e141b9475385f60a9a3a8c49107d51d3e1db86928e9b026c04c86968e970e4c19f4749813a1d1e25681ec864f0c9c1534745869a1cca3a1c1cb04c114f629e80468e83072c39c46e5899e19cc34ac4cf0cc2134431d86950dca123439fc28f06411cf604985e68e7706c40c847398272098239bc2d707a11cd61fb83cc8e670be41d94731816a0802397c4a10c2915d62ba82ac8e5b02c419d4721810e1c82395c21b09ed1ca605881fe8e4f127433c4725818e05fa391c16703f91c8608d80f08e3f0eec1fc83cc8e3b02c4100471b883e1a4238cc3f903011b8e37184f105a61b92389c3850e251c5e0a881d7041a09fa38ac001012a14942c885468e270c34190471185260f3a387c3bb0e1b10a41e6470b815a015a384c12704bd1c1e1ba84e08e0b074c02b4703889a05bc1f146d3899e1b4a0eac1dd03aa015a2b8c075036a015a293c5270ae20ab2380c43d0732140237fc1ed03d6027c0b086968dfb164c29446fb85fa119a37cc4bd09bd1b8e27b84f3084e10bc371411f823e0dbc1d44503854a017c15145018a0611e428046f78992085237ac44f03a611d2379c4a7047607b2378c37506411bbe21e84608ddb15cc15646eb896607fa374c38f06160c72373c39909fd1b9626886e389a60b02370c38f043613ca36fc24b049a015a36ec16b00ad1b6e21583cc8db30b5416984ee8daf05bc0c246d5899e13ba369c44d0a1d1b4626184e08d9f059c0f182008d9b059c0bf46cb849212cc28746c9894207aa361c16b0d860914363c48904051b160b381e303f5045e0d9811700ad1b0e12281fa8d83074402b46bf861a0c722a9c54d0b26154a35ec30f01191aee2f7864307fa191a35cc23b09fd1ade21f84390d6b011c156853d0b2615ca359c28b063d1ac62488315079d1abe1c784f28d5b0c2c19d46ab81ba085a354c3bb07f20f8a05cc11b010e02e2353c38f09e91a9618583348d470c3c18e46a183b2052413f469f808e00b429d85910a6515162b78531808e14c42a2469d841a09340ec8057006a062234dc13f04bd1a6609c825e8d2f000402385290b2614f2296c0010a5714b42954695870a0e2c160469380020ab4295858f0ae914be00085310a5d1a4626184de8d1f0fec0b78186857b0af400a468d82c210fc1ed468b85ea0dfc1d9468986f20e541d74687868a0d3c2e14685868a0d2c320468387de19ba340c1cb04b9) (ReplayFast.packedGroup 6 0x126424d849d0942127c33086570c12193c289885f0eea122c0fa83ea8ab3156431d48bb893a128445d48c180fe07ba45fc1c90d6922ee32b816f0c1122b645d88ac917b150c0e181c90a7922ee15b82b90f35217e259885e917312bc42f4751896a1d42456c8ad0cb922de28d8512916b146c42f48b3838222ca3b6c76d09fd000600088169167088c12e48b1897a1b9a16cc4f105b213ca457c47909bd01ae07e80ff00d600fa3c7c23b0f1d22b620a869091570a4c1f448a9811e20ec296882885a311d4168846e914f08640cc84de914b023c1be88a386ee1a4a450c4250799227e21385d48efb0c4c3be489d86fa138a12ac40b03fa05740dc82548adf10b421287e08a7314e42b7489b841207fa3dfc15f0f7d22663728897870a13ba44ac20d006a03423a9c0290ea51f3e011802507c91d560e787548d6f1f3c35b485d90be2172423c7cb108d1d4e1a68752903f0b9c40f479785c21e5a411c2e510451e76172879c901712a440545d98bb21ad2440c2071101220e244888290c31474430424f8966093a396c4b90e591cd61dd87348e6312e4398487d897221f2421c42b10851f5e21487d685430094150489384ba0984113814108d122363308009111922460378038911f0be41f882a2911b198400980110b05222e1f882991017202c1964889890a0f32443c16f096e1ffe1fc87fe910b10a42784883892a07cc19f488182d607440c0429f804a0a7a42ac855006e0612429c3f1087a214a43fc3c302d20f8a43ec313016a0cfa43dc2fb076121e617d82a88817080409081fc831b10e40c6840a90ef00640bf48738e220a4c43983bd071a0e1c00442d3863e0c74169829490eb0084011820083c3060442a81e0849f05ac12781fc8e47078c39148738e2221c624883208fd71fac196486f883e1be2436c4a30466110c27e486b8396188a434c1cb0c41219e11d87a690cb007c011818690c70bc41d648618496113c287485f85de0bb4286485d80ae1b7c13f81190a21067e0a0825b042a067c34b485b878211241f5485983c605c4100485783c60a1242ac18100e206123c9c4bd0eb11cc60f287308d8f176c3c941fb8d8e07ea429c299094a0e641ec847b09f51f9e26b84b10fcd1dd617582ed05de12c43ba833e8e6f0b7439b48518026004400482c103ce1f32427c15f02fd213617c83ac840708340eb81d1048a015c0568202909302c425c83510d5920ae257884886f70dec415484b86f20e5c1d6470b896e1c2a424c4530496143a36bc20b0dad211e0d183b3075e01940898468908b06940d083da8da7146425786d290870fdc2b8c3bb079503e60a780f885b711241e083e281f3051c02b405f81fa03e416d803e80bb017402f8466822b0924259827d04f604542b8476787ee1d9a420c44d095e1434092850e907f017c02d83b0907b1fac194483b897e106c26f4839824e09fa41bc299065d20d61bb837d0a8520ce09e80c490632084270478989561e22417c487063d20b61bb882b89821382414c4e109be0b341bb8574904f0974130822f045a050435a482582820982411c39b072a1ad2410c37506391e0e29e808f0a51045608a81190f05105e20b88208eab071c3aa86b5104312fc26f481f888210ec35a481d85f2205240dc2f907e21bba40cc3f1087e119240bc07f014520561f88299054d1e0e3c181fe9027078c25b81710409204617c83b08f0b1e1c23d83d88ec70cdc19d8763092a04943c2480d898a203218dc30b0635203e21e87870a0213143ce480d898e1ad2405c47f07b1202618f801901ad201e1c2831c900b131c27d479785fa1e5a401c29907b12006269838509e51b8e21584f10dc6122c1e547ff87760f9a31bc097072618da3fec49506391fee37287de8db70ff436d422f845e1fe6098825e837706ec0de850e8e0b129c3fc41db83b61c123fcc23103d91c2e104824503fa07fc0b9870a8fef078c0f282828feb12941cc84fa8fe706f40ba46b788ce118c17e82f50d6d1fc611c823708d11fbe0828111075d040e114825f0206085a3f6c1a50559026e04d87e28fd711fc1ee47e988061be209dc13b04c11bae12486ea8fcf0c4424b47e5877e0f423f1c23903d916162c284468fc319740098009002217b23efc42b09dd1f7626884d30f311f6e26884d30f371f5c3cd47d98f3210bc31247d7885610c43eac65b0026002400880148f3719bc329842f002600243cd47d38bc610ac2ef42418486090429e47d1826e0eca3e7c2e105ce11922c5c58b088d1f361438289092d1f2e17082e507611f26294855a825b04b43e3c22904bd1f163e186290a3218923e1c51b0a3e19f23dac2e705ca13ea1cec4c9073a1ed23e0c4c9047a110427e47bb8be61eea3dfc43707c51ef611584fe8f77002400980110b011ee611587a68f6f10f425184fa8f6b08fc27f47b381ba0e4c1b947b189a210a427a47998c3a1e623c9c0090f251ebe119823508d11eb6264822b0dcd1eae20684548bab18240098009002217523d4c4c90dcd1e9e26487868f4b086c08047a3845609723d0c29705451b9e25286e68f0f128c3c3479f88d2152414d479d872e0e7435a47518ea20cfa3cdc0110b1d1e660098011001216923cbc2f50d691e561c98297066d154e04280e50aa602923c9c013002216422a2c2e30a8a0a723c8c1cb08cd)) (q (ReplayFast.packedGroup 6 0x190a3ecc16f0dba1ffa3d3c2af05711c9e24f849d0a2612643bf866502de0a7c3ff86628e1f1d841e7460989361824339469587160e1444646098936127c335830b09321c9c1dd872f0a2605bc3ff83f90e221b7424b86950c1219fa36ec1e510ad144e2fb86dd093617fc24e85f9093e17d425085e90a261e9c2fd451384921474226876707ee1b2c3878513004a135c1d287bb03aa0b423d3c7a70bde0d3c24f849d0be202f417c83f50da2105c1ba837d06ee15d43e8c75f0a920a2c14e82a28f4f126c2ff86dd0bfa133c38580930b9d1c3e26a870e8eeb1d84190476385260c7a076c08b01d91bc626a84d70ec2123437886d08ec30a4c14782c10022004c14146cb8a3a113436545938022004c00485928ea30e2c21886d48e1f1144365470b8a361b8237fc3bf092d18ee185863a8dbb1b742fe85f7093a17e42f5813f0be211e4130810309c222bc1be8377082a1d5439a85fa8dbb1b7426785eb0bde04fc2fb849f0bea0c2c25085e9093a17e424c83bb092e078c0f285810526210c2fd86f10c051b8e1c7862a8dbf189421387d88dbb126c2ff4115822a1b2a352c021004607ea330c6e50d5d197608780c48c9f193c33c465b8446097a32bc3bb079d194e04b815f044607ea327c4a90cd518fe22683e28c7711e4418462b8126178230ec491062e0f42304c48b0a2b0f3420a88ae80a7014c28a420380a6080a2f9c05310a1176e02988728b83014c3b140f980a603e22b2c0530dc51566029870a83b7014c0ed400980a60022008c0530021004e0298012848b014c122411780a6045a128c05304a10ed602986de871b014c36e41d580a607521b6c0530c55015e0298056864f0a2c19142ef80320a52175c3f907761c4442a418780e601e40c342df86da125a162c3af058a0ec215cc5e5071a0e1c3f042af871e0e141c586c6843f08ac12f405380a6235432e87750936128445d86610c12170428d865b11961872099c1cb055d015609f874280a7087c11180530c3a235432e8055045604cc30442b78532223a10fc21f00a61a0430e413b839e04ea136c141039e0982099c65b0cc10156029861d043e089412e81cf038e2272029c8d50cba04cc11182eb0cc2133c12488b50c1212c432781ed03d6025c050815f0492182411188d50cba133c45a84b10c9e1d242e0851b1172195c31d84870912121415b805500a60ae413682df04360644077815d011a159216fc21f11aa197416f84f30d5e0dd42ed86ff05db0bf43e8426d8be6083401980d104da05fa175c1330446235432e85f3043e0bac15b805500a60bb427c82ef0c9e095c3d3887d0cae03c40b78751118602c42e086530126176c1c786af04e203f2177c13304461ea2099c327090e0bbc33085590e1e0ed42ac85c1064e087c1778661096a195c1f788d50cba194c241813309ea105437782f90c7d04ce2ac85c111aa197410f8375071e176c09986030c7d194e46a865d043623622acc2ef0cc20c9c2f9820d0ca612e425b864f0cae087c21e83ef0ab20e643fa847b08fa0f6c195815f012e07ea177c8d50cba0bb417788b68ca7182446a865d043e231c3b084c90de61e9c0af84ff012e195c3a888c4876b18fc327821f06a60be41cc882107590c9e44183b50c12235432e821f05d60bb417788c7064e17043a481ed0c9e025c19f8751091a195c28b87a70cc10c9e46a865d076a182446388830be6087c10681ed012e222c3298027064e234431f80d50cae0d041a8881d0c9d0c9e10f863f07ea009c04b82eb05da049c06786a5066e0be440883270c9d222e2f9820d11aa197446382ed05de034406b817f06a209dc32785130f521982441c3b50c12057c3b0c8d50cba231c0f543b591aa19742f9821f05d60bb432d82070cc21c8c46b865707de10f41da848f097607f43db815f07be194c45685c1118a21f404985650bb60a4c3b043b5843e235432e865b0cc217cc10388d70cae10f41f782eb05da222c0af83db076a11ec3db88c511060c2c24b48d98126176a456c5f3040e235c32b88ad0c9e0a6431f48ad85d60bb405888831135222e10f88d50cba196c33085f3040e235c32b843d07de1c8c0fd81fd012e12540f285650c7e236410d85db01261704456864f068e222a46cc63f043e23640e082f908c923662f9820703f6025c0bf8279004e00cc09385c10c72031246bc5f305d60bbc0b781fd09260faa46ac71b043d234e047852e91a317cc17582ef11a122ee2f988bb093a127c25086570c9e1824058875091a30eec1fc83e0919f12f441848cd85320ca244ec2df04be07b403f81050d2d107620e889c8ea30bac17682ef0ea1231e17682ef044608ec45b8660918b0e6432748ad85d60bb446247a38412053413c465b85da0bbc26784b30a2d11c623e87b682af055c0ba42e9812e0cba10fc7a305de0ba4456865b118e11b410f84708d4b0bac17683410d4a18ea157c22504b9087e1578273043d0abe2f9865d0986070415b82b9055e076430e8261114e049c09c80dd0d8e13841ba80fc8f47231c456865b05d20bbc238846d0a3e1464330861d03821e8a394c4b90e511ebe3d78825839220922acc5590e1d232e111869a9193050429848c78cb617cc1fe8652918b02c419f48c385d60bbc245848307d5217e1a886a48ab30bac17683410ab11dd617582ed05de) (ReplayFast.packedGroup 6 0x2c430f88370c311a3e2a883690c46110c105834106a2187c30c83f30532196e3d4822303f6057c41e41458066052c068814500ad15462a882e5033f08ac2648217043e067c12e462d850e18b20a5c035029603422eac70901a1154626487bc8887110c2f5454187360cba221c4430bfd126614c85d688870d441b4834103d202f42fc85f10bde17d414c8399065e08d440b85510a9e1ebc11a850104be110c0a0854086d30da4314849904160d442bfc61f099215fa1b4c49902de12dc2ea83690c770a7c3ff867286d302c41b488c70262196a2eac16f096e08d41b4829f0ffe1eb4331457f873205bc25b86e709f6088c21b81fd092618221b4c341041605bc1e9832501621cc446384790446097412f81c1024e05042ea80d107f6009c019801506d215b224cc4990bd504d609b887a825304a409a8468846b08d43fc454585c61e7a29cc22b0d3112662ff83510f5a17d223cc4b710b10da61fa82f9038e151205bc20b02de12dc1fd83e70926080420580cb0d1d01be264822b042d006624e84a100de183c00c85c7016e03b6150884880e301cc0c4406f894201c4037877f003216dc31d861280e303b40b7807109320da4058820b0a710da600c85c500de00642e586f10e0d03b603880ed0bed07c61528503005503b6397801906d216d2038c49f0afe17d2037c4a100de136403886010c1a12842f484990e5e03b43bf407180de128424c872f0efe17a40f8861100e218120f8c59b099e11341fd85191082076c16888b5113e11ba038c019094216dc3bf835106161ba436985d080df1cbc267849f093201bc0f8851b04921b2c104882b0d4a22dc13f88c503be01c42fa80b101a107c6037849908f202c40f8820b02de14e63988201092a078c289c0b106a2212440482848a17124c3ca87d883e31cbc29c847900de12642f5851310a217ec2268519116a02c426783510616142c36c82950f7620241e081f1092d21461a8830b0dd2173c2f786d38272214418e453980de11e405888c70bee144e397836989320da223cc06f093e11e430f864d0a26088c29c4513893e17d40b7820b0932231c0fe87230152124c2cb87950cc501be397849f003212642e185b50a2601bc2dc45138032144c11185bf08f214e610b825d04be067e040819e8a27006439785b50da617240b7849f0b86133c24e849906160b6c31c85bd10420be413685130a720a2c19087130d670e2c456453985460aa414e85390055144e18584510a26145c14b83310d660a8a31dc3510c752346058835101a90da61a883688de31bc439747078776006425085b7093e170c23c84990616125c0f281e30b760a4c3838320915b002400988ac8a170c2c18f450586ea0eba1b4c30b0ec60eec058884906721b7424b84d50a0a142c1b4472f893e126c00c84990e5e17342d8866b016223442ff820b02de231c3988201022e078c46ac583006605fa468c49b093e19ac00c85cd06a2126c00c85cd093e19ac39780b10bfe232e10580d4918f082c0b781fa8a8b151415348c582de080a1b4c31f063a0da43b048c389ae0e8428b48bb85260f4245cc33f09a60ea245bc1510292015a45ac4d707421432457c3510dd122b600885ba913b035406d80af006a015a445c22d038e0972441c0810e2921ce00480110026163a432c3870ec11a3e0ed868e90af11b403cc07908dd215643a825107191fb601e801c8fa318d43b0419f8262067a3cac3f90e211c9e01980d68d3f100c3f6464f8c9e128c25286648c130a7c1f5451587ea0a8a289c45107820faa08ac51b099e0452053c0970f29006600c849d0cda006424e8513014e128430782070c1218ac28a867503b21e2c1fe8865110203e228ac019093a1824053834f0a2a19dc05b86450caa0c9405e84790ef20be4270841706ea1f444144515899e1c2c315415388520f4205bc49d093e199200cc4a10d3e029c304851302a6006430683f90776145200cc51308f212640b78249040e07ec0fe8021016e014c270837502fe0fa400c87f682a71284053860902a6184c267870b012617420a9c4990a261824053869f094203b405e867100df081c0b7824903f6008405b805303fa123c28d870b04fe054c037817e8bab05bc0c040ed86160fe41dd87110e4e184c28d84cf0e16185c3a884970baa0e84076859e8e4f05bc12482070fb207f2076c511023a03b2053c6090a26126424e849f0942029c39386230c3e180418586210de20b6a3f3c4d50c691c9e0538479027e0984371c19b09bd1a7e24f85130efe15fe0b7866309320a7c3ff40a7814e1264289849d0c461284300849f0c3e0c2c3048627099e188416dc3f907761c443ec8496814f1274304849b014e0b6c33b85190afe1fec336457f893a1b8a16dc60909420b6c30988cb0da50b6e28986090afe0c2c1fd844d093205bc16d83e307ca122c09f80930f4e097c18e82230662145a2bfc3fb089a1dfc0b7829f07c9073e28c84f2814f127439380a70cea04fc4358260814f128409f80a70e861842053c13f0fce098404780a704bd031617c85d6814f126c33781a3027e0d3c3e584a1093e073c42a81130a8215fc2a8839f014e0d5c06287330d3d215640886429043208433747e78a2605bc30480bd09320fe41dd871107c61f6422887e701261d843d3875e90a30dd4301482187ea))) (q (q (ReplayFast.packedGroup 6 0x183a167c3b90bf20ff41a5854b0cee10ac0e7862303b211bc23b86790ff6112c16788990b25152e0e786230b561e4c1c080930cf2171c106868e8773073c311851f0a3a19dc3c98678839f19540cf86550cf2073c2e380930bc21b541628676839f073c07980bd00321954371826104ba04c40a082271126011c2a580950daa020c33b84c309be120420283b88dc7073c36a867709861b8a36ac4cf0a320e3c3ef866c839f1bd436a860f096609642f081390d32088c3ad8677099e08740e746f58696191236ac6550e191ae628c86d489bb13041bb84dc8d43132435c468f83b20db428e86a10e2e09fc02b81270d1e1bd246fc4d309a2164a46ec4b10a1d236e140827d048e014a386c0190e19236611d821691af1ec41498713001120de270883709bd2356111871c91930c4c055833a918b054414040a583de07ac08780a491871bf418e88bf890e0b02252c48d09a61344190863100120a52238c4a508e120ce11d86368ed300a4419469f84461b2222fc4bd09361da427e825d0df2117c34f48bd87320cba3bfc1eb042a057c3bf487183361192359c3850d6520d641d84e306fa15d221cc439106908f643883d0837306e40c741a9847a08540d484fc8cc31f1433048b587f618fe257863e88670acc15f84328a8b0cac19480a10a89229e27d850103462032381c4b307f61c0a451c13f069e0ebc08987cb0766138c27082c7097e1ad232dc0210cb5228602780b30505065626184df042a065412e411182221c7244fc8b70001225624f829907e60f7232ec1070cb9223e112874890f708b40e1825c858b0d3c09f82610392070c34d883b0f0604fc08982c5075e023c45148658052019a18fc31f10ca0c722aac1e50aa910b63b0842c8e971d2c4084859812e1c723e6c575098220a23cdc83b09c60df42ba8373811e14b2188c31107420dca36cc7d70f36109c33745058db210c42b841cf8a32073c282851085830b0400887cc90ab108c27148538016000c2dd474d83d607b40b0874c90a3072c2fd450587261412420c52b0a5a0dfc2ba483d8a5e106a1b9c33f01720dca34fc6f90ede0b341ab869e906f0ddc20dc423083615da216c42d079520d61db83d890570fc42f747ad894e1eb231bc4c90c6e1bca413c487063920961de88a090130a4c19147ed80660b4a37bc3f30c85101e3c786f709fa06b420387ed088a157c2c648078cd202c42e547cd8012004c3e647f9820a07b23f6c1650f1d1e160e187848fb3130c453418d883206323e3c4b30f8d1c2e267870a8e4f006439342f785ce0bda12ac1e304a9170625185c08dd3128c37442db896e0b6a289c30b0a250636265818c828b000c0a247c7841621523dfc4b7118900c601887ec8f7b00640f740b383ca02ca0e7c4cf039d142e244850a8caf0fe432b47b782a2225238ec01903d915be25888c285af12c445a41b7885615ba00dc2d70035055e0db815681cf12e438e40b38166039c04647af806a036a3d6c78f0f7e13f23cac3910f290f6e0d583da8f2b10c427a4785907622fa2dfc5bf033d1dee263839709fd15fe11788bd104d00062bf86290002185432f870d845e08940304697845e20ec45f882680c307b403f825d04be07ac03081a10d2d1ba621e878482a70ef40a9469d877a1c322bfc0010afe180437486270d3a1e54313861f06161dec18e47958c4e0d4434e861e8dfb0c3440346e98afe18642bf80010c021ba430f83450c3602f411d839903d607b4280809f014206b438a8529026a14f2374c0010afe0d44374830b063a0dd430085d3064a02f430c834b012208ec0f687ef0df91c16308860b10a618122bfc57f017a08c4382869900fe1c52072c08101c91dd629488250a791db61cc834310991c9e3b681ec8c6f18dc27f42f78f2e1114156858d05ee14c2383c3850ec1170621e85c08aff00042bf46f18262232234ec23b116118ee24684d30ee9006e00d82948aff181c0cf436980c21bc2000c57f0f2a082c314863b0bce04e400084b702de09840e0825f0446231c39180a911a900062bf862906d21e5431d85e70cf2192c15088490cd604e41a5825f0532024439c8001012e0cb4182831d06ea14b4423463b8afe18a41b487950d3a12dc0b787270c751a7607986790e0e19ac34e864b017a0a640008097065a0c2438a479f906a14f23cac57f0bfd1cbe09887c68b830f6c23d87b684ab059c1df825488e311c4195457f8e5e082c1b485510b821c9c2bf45c18e5e082c31185c10c3e0e641a282e90c311706105836909720a842e0472782de12dc10580b10b821cc436787270509196e00f80d685d30fcc14c82e90cb5170605885c08e5f1cbc2f5477f83160572397c5f1033d1cb63c985dc8e130e641954707816212e415086ac8de301941d8468f85e20eca2c4c4950dba1cb2221c28b111d0da6347862906d2110c1a8866b0cf20d043258001068219e432582990ed60fcc1058097015a032c197832d10160e6c23f83dd02be19e4325829907e616c432f817f0382076c33e86b7111e10e416585890519000614c83f3041607a405e86f10bce04e4048825f044607ec0af83dd08fe0ca4196839b00011bc614c80bd01e61b4e38a86cb861201fc196455b8a52156c0b1422b899208ac44182168d1f1544347839906a2187a347c55106d2188c1a0868f012e) (ReplayFast.packedGroup 6 0x5ce0b980ec82db05b4076416982d203b20b8c17101d90eee22980ec86f711440764337889203b2188c3c301d905be0b780ec860f12bc07642a1896a03b2138c3fb01d9090e1fc80ec840b12dc076417787a605da100c3d308a907be1f580ec833f0f94076415587c603b2082c3e701d9034e1f080ec80c31134076404f878203b2024c3bb01d900961e9845880470f4c1ff402187a60a8200fc3f701d900360ec83fd08ed002e030871d020a097a001c02500920034001800b033e12841a885a702aa013c2d7801f01a6164200fc19f04e212840aa8049004a0d442d385a10046007c2d18021012216642d4852f041a03440bf8185024e07641f683f90d1216b4076868b053210e42bb40d3833e1c2c06985b0809f05540cf8025001a000c00581e9009e007c0f78591029a161431741ef87020dec04884e30b4620f20aac19f001a000c00585a30a95034e1cc86a0804b055406985a7001a214c001800b0b460c2c01280930b2208040cf85a3001a000c005821b0a95009606985a70b420c2c0aa8271040a009420a81ef0b5a10ac2d4402581a6169c2d0830b04e2003442980030016090c2d68025071e115a012c04f004a008435c84f5090622e2121c02500421d144088375072613d4241833e840b0554006885301a6169c18585a3040316bc100820509b622a2102c271004a0034001802100160ebc3b783930b0612c419f42018b4613743cd41ef804a00844088393067e12d425880ed103616c20d5c4b1062105560068853017e0034001800b10a6067c25081ed03de06ac097813d011e1582069c049064a0d4a024c19f094200940108205001a012442980d3111e067a069c00d0092214c0698003001616740aa85830126164438586d10b5d05560cf84a104e21d2404e81ef03560e6445e8243075a0cac23e83070fea10dc1eb85ab05ee1f3c21d85ad07ee16a2069c19f09420034024885306ea034c1008337104e055219bc5a70e92067a100c3750f1905561ba86bf001a0124429819f0942034c2d3809d009e0e9c111819f001a000c00582250de616742c181550a2216b428d871b0b5d055628e851081a7009401083370726067c35684b10401012600f802101a6196c02780490aa205542c2c20d0b3115460cf801f0042034c00680030016168c0a6854b8e1a1692138c04f004a0034001802100160d0437683450b4e1ab419b84b107520d940e742058b4e1ab419b84b10726080635085b0833f166c0cf84b30b6200340058003040209ac2d242018b36067c25985b1099212e42d38023004208040fd82230dcd0806138859a833f166c006800300160814100858304921a941048853033e115e0498590833f0804102800d0006002c2c1870b033d08062648205033e166c1008271840e1662100c025004600340018021001608040fd8493091e088c2a5851f04d209c42d6855110a6024c3c385910b561a9c22b83ea8aa3007c01080d08a97008401181fb044608042478025001a000c00586e10b22024c2ca88490dce169a135c49b0aa10816006800b000616942cd8023004208140fd82230b1a097c09f8852840b003400580030b4a166c2d185990416214c096c13f04c204b412f822703921e0a0cfc5af033e16742a5859b00460084102826b03f6088c12485b11162169a135c4950986166c1048592840b16bc0cf859d0986166c011800d00060084005820510ea088c1358263049208242d888530ede024c1ba86ab0b21067e2a585af0b0a130c00688530b36168c0cf869b04461e0424a859386a620c22c6c01f004217522c2c0230b36008400f8599041605fc45981fa8a9716bc261859b004a168c00688491152214a223c17903f50dfe1fe8824825302442968128864f0c9c154436d80321a82076c0ed0bf10c7e1a2870881db19b4076867506da19dc18f83850716164c32282f9071e17841bf85c706ea1de4301834b024e04e4311820d088e009c154828b02a5111e1c2838b0b26054c203c31901b5016e02d82a686ff18ac1b68677071e0c7a09ac2f910961db41cc837f076204d4095881f114e119218fc66d063e19dc1b6c0ed0cea1954322877905f2107c2338461038a137420b86f909c60df42a18584845308a4113879f0da1096e0e3825b0e6620441bb81130d690c7e18f80ed0cea006431187790c8a0be432a886b0d0201543c8874308ca06bc2e384190de200042c684f9088d0c7e18f80ed0cea0db42f0870b043619e43ab879511ae01ac06e86450ef2132417c82190773064c23340c9916e0324361436d863e03b433a865501260244297852d0a4a19143bc85690a660be41a5836d08ce07140e68469005604ac154868b05190db607686750caa105420c842109de15d428d884b0cf10c7e246873f11bd0b3e0198188855b059c0c040ed859e1784336854b01da17e20e7c30b06a20c72076c1cf0c460ee433b845b07fa03b428e8679055a19941858351104a0c7a156c4bd0dce1fd43b781af06fa0ddc3f482ac81db116c0e78623041a07640a680190b5609fc111836d098619e445884070cca03b4307454b839e188c16785e10cda0ee433b85c70caa130c45444fd897a22a21dcc38f0856147c39542cf8cda19141dc85f907fa073c31181d9054200641a5854b0cee10ac2378437059e132404985c709fa1fd411d86651092)) (q (ReplayFast.packedGroup 6 0xca611d804485ef01241e642cd8486007c2fd429b8a3e15920f5c51f0cbd01163a48399068a12843a386e70a02028423e84c7098a10dc0f5832902be06b414b83d7033e0bdc1f683ad008a14241f385f10a660b2401582a8808b0e6425083450dce131c28084c50e8e02840f581ad08fa0ca41eb82f7075a0ec40af8437052e067c1f688b1008a20fc09b82a9059215e2022c04507320d14373850106d211f426384c506520bdc14d83ad0ad615242a18587059a119c222436987320da2118c2310015102e029827a880b000420286e5071e13ba202c42b0ce507860008522836b08140b78459048618ac22b840b036a076c0f04403897e137c20284030cc904a6255812900020ff43ef88250d2904a633e81cb04c2049c12e812d044e1734468864b003219ac14f8347096a04a40a5c2990da502ce054814b0166015a30bc61703c607942c143df887a202c374865307bd19961f9880285d3089400540e3868e0e6417440e181c2038c31d465f89561f7a2bcc3830a4e15e222cc20508b11976412870e8cb712c43f3463380d618cc07f465989561ec43ca8010864f02f41fa82f910220d4c06183268cab159c2a2439b85320cb41978309073614b42344651886e034a076c0ed0f9908d60768234801703b4005464f81da20da09ac0ed026904a607681288ac303b42b044fd81da13f2114c0ed0451193607688348c7b03b4420441b81da106a31dc0ed0d2510b6076842c8c3703b43ba457f81da15fa303c0ed0d2d17c6076880c8b7f03b4378414381da050a2d7c0ed112516a6076880e8b4703b4414457781da1e0a2bac0ed0fe1090607682408adf03b435a452781da149a2a1c0ed0a85156607685768a6303b4298453d81da14f2023c0ed008d142607685088a8b03b42ba446981da11a228ac0ed0e9d141612184da88b305bc22c421587ea17ba0c5c1bd08e50576379823b0f1e025c10b821502be03740c5815d011a0ac2273c7990022004c0048558895713442698761091a122c19084e707a10b7e1b582de86e30dc407844a7887e071423240ed81da18f2216c4ab0e99109625385a285d3128c17443e7895a15120d4c4c903510f6608387f8875f0acc2164373841a1952173c14d0f490b961a6876885c70834327415182a216ba001c20700050b8602685a88003147c28c800081db0064173834b05c60b841b9828b01da145432c40ed85ca19441fc865f05ca01841b985f100920f9c282842501da0a7c0af86070ec21a7c2b743738be20b94228865085cf13243da42e585ca0b8c170801905ce11fc31e83f306e60d2c32682a305160d2c17282e1075a0dd4185832086ef14d401542e780320b9c1f9863c86e70d1c46642e785c60b9c1ec425b869e04fc130869b04b60dcc423425b827e0d3c3e588a4805b0d3c136837706fa04fc3e582610d361f3412d87550a6e00b432e42fb8cb222a2162c3b3075e0194411419785e60df41d9413d871e1fec02a867c8003006400085bf0b7218a416286270c36023c04985d3071e0e7426481a90bd618843c1863b027a196c1de84290db6148c277413d827a0d5429582190c32064c0cb82fb10c9196e3b0875e8c77134431d45bf8b7e04b61a7813f0f9604b210fc13f043d16fe00c80010b7d0b1600c80010cb60b142dfc5bf0b9908d63b7837706fa08d43c242c5869e196c09f87cb0589196e00c80010c52186c27e85b88caf08ec3bf44db8476136a1a4c349102919562ce816b0e4a1b0a005c0190015142e18881690a15193e0a887ae85130efc1444505803e012428246458092125a31fc14903a918de21583f88c5b165424b404f89a2013c19b84128c5705bc1e1462384e2147c0ec8427066e11ba223c0ad088e0342275c27909d609fa30bc2450719183e28f876484a70c4412940998f1e1bcc0b280990f91094e10281e3092d094601088488367112c287850d08de215c09281b304a2094a304c24504fd17e6104878a84df083413780530bc302b40fd45c7815a015a2d8c77703f916be0eb807a8b5b0c2c15084968b570e2c1c287d48007000c46d40c9800603222d4c003113d169e00188328b47000c31b40b7800602da2d0c0030c5904560018114895f000c257459d800622da2cdc0031139014e00180528407000c10145998006217207cc00301f1165600187f687cb000c1f241db8006076a141c00305050a2600182888577000c15d42bd80060af2143c003050d0ac600182b0848b000c12241178006045a128c00304a10ed600183b4871b000c1c641d58006075202bc00300ad164e04985c88b1b05a40cf458584360e3c37087db09ed15c6337828b051a1c4c0a982c30fa9158626188368aa3000c15e85508ab315642dd825909f2126c00045598ab21b4400183750c59156600182bd012615463d3862c8a9709c4102816f020903b638180ec8a1722d407645058c7e03b21e9c3d30f55137628280ec89b71eb407644b790fe03b225ac88701d902de05b80ec88f311e407644af8f7e03b222cc6a901d9115e28580ec88ab0f4c3274453918e03b216dc2db01d9114632b80ec889b182407642eb85d603b2224c7ff01d910ee42d80ec87ff15c407643fb902603b21fcc73501d90fde42180ec87d71b5c07643e78ece03b21f2c55901d90f8e1e986c087c31c7c07643c38e3203b21e0c61701d9) (ReplayFast.packedGroup 6 0xb54000862503c20be41fa82a30552119c2308297004e070421b85eb10d21ec43b088d707920f1c319818302f603ac14c85a50c3e059c1a881aa83e71f7426782d503c213da0edc38f091a0c340ed41ed871e1c4c190848d03b718843ca87b10f31074e26484da814f0fbc21e84a10dd207b40538500838708ec26482170f660db20d8c28b0ebd0696150872681432164068405d85f211840d282a700ba00ac2998509014215020c2c41507920f1c328846082f70c1c0694125899e10542748461086e14342878125074d05e6000865e82d712fc260854482c712ac279414589561912094c1e30dfd047619088d7078e18b208bc38f04360b9c3d1806d11ae00fa032c43d07de13d420a86ef08c61a141cc87010fea019417a81a308e2043c2f840ef828e03c2059c4c309be105436883750479027e0a0853c80eb023c2ad4041895a1fac3b583dd013e1452011c43108520042007c00f06a201d402081270446097c0114075801e02c44654041801e02c412884528063049c4084023801e082c25c80b10d9e005401885a503ca1cc42aa816b02de008401140318162082c019835101ad008e10580b1062602cc046887d023a0dbc077400f8cc6045c259820b0062003c0f18167077e008c3e3824f0ae605fc0c88075081e1f9c02083d080630a7c25a811709f2005430f803100de165a018c641022e005430f80310f8e124c149871107a20fb41fe841502ca0be43c84031802a187c1498031088a177208bc117002a187c33580bd0455045e00a861f0a7219aa011c033006a008c2cb40e7893a0a641a3832d061212743f5880b035a156a037c1e500de1f1c03e820b0ce614bc2b081290cfd01be24e80350152082c03782e101a101be01a80a903ca082c25980e703fd007600e80150c3202a40f2820b00de192c25987c703fe00d4073c2230ba901be0f280a90d7a037400a806f0c3100760a2864b003a00cc01a856d0047078c3e3401d828a192c00a861901ce191c105801d02ce15b401187c703e6034409387428047191c321829300621d042eb401d828a192c25980e7041605fc0c28023003a15b40f187230ae6045c39d840f0fce1f94020c31501b50076073820b030a008c0bf81450c960a4c00e806d0f8e124c1f4873706ea1b44020838f0c91051600a861901ce1ee432340e788b61aec32180150c32082c03d856d059e07040ed81d30e7202b40a285d680f7082c0f181670ae60ab40d88825032100f612385e0802b00f400a820b00f6070c13f824503ea1eda03dc015007a000c105805304ca111a01ec36906e5005601e801502d601ea064c34705320fcc24e87ea80f7167410582e30b8e035200ac1e905f6005410580e704de06041f6817f006a1f1c122838d03f6025c1b980ad00ae02f401e802700f6032424388ce8193067422a866b0c960a641a384c30fd6138419781630d220d5c2af841a80f7096403d866b0c9619fc1a3881d0f8901ee04b848700f6201c275831c80f7038c324851f0c8e0d141cc8470807b0324105803d00a609bc056817901a100f601e80c9041609e4122803502fe07d4068403d802a082c134872904e60bec0648341017a05ec10080a9015a032c0bf818902be05ac0b3802300ae17e428f846b00f607e401e82b10406190c071867284071cb4335420182f609a4105801503fe121c37586c50d861ca413982fb01920d040688027006607e410084eb0a3e0c84341828b0c860aa415282f9098d080610580b3044107e62cb856d01c6160a0bdc26904e60054105817b03020ab40c482cf02d600d402b838d090a121c44483cf09d22284110417b841609a406481f903f605ec06841f984060ff400a820b04d21ca413980c905f602a405680cb02fe1b340b581f9057a101c1e882cb09d6122c1de85210402145a165c365074d0af616585a08563025c24e88070c920a6444a847f0659080e1fe8015041609a4394827305f6105427483c5040602b4065817f02d607e41e985210562123425d84d509ae18c426f87e08563125c28b830d074d080e3758520802b082c00a820302fe0dcc0f980d0840700541058053029202b40684015891200540bc8202802b07940f18033006a15b417d848904160dcc00a85f90c2e038c1288596802b082c01a824506e609fc0f281e300660ac415d82bd0b2a124c00a83df0b06146c439843507a10f7e0f281e3006615b417d83f1006a091401084950912082c1ef8597016207ec19f815f072617021efc3f100320a641a383de85f7082c0b784af02fe0f0c01a83e5048a125422980cb0fd9070e105817f06e600d43044165825a172420182fb0cf619bc05e84450bc622bc333829f0c8e0d142fd854903861cbc0e4855d0a6e159c296857103e201fc14c84b502ca1ef4308454988060bec33d88af0cce0d1432380bd04c204c40a085af0a6e159c00c852d0ae200ac18482a900fe0eac1954445812211f2201c64708060c9433783f3053e17ec25a844488070bec33d866f0956199c185864707e617ec16d844485f719bc26186470bf600641a584e106ea0df426f841507c20fcc17d85c9039e199c20182990b46159c29b828d03e1131e14c866685970a4c11e42c785960b1c15144c5861e0a1a23ec72f0a5a07242d7444585d218420e4c1c9038611a21f3c309013e0caa1b4c1d10b39)))) (q (q (q (ReplayFast.packedGroup 6 0x5940bf815903cd008e003809701b608340b28611092a124c02f85e3018e00cc06582d3063a1d6c33d86fd0fae0f340be88d509d5001e06d820d02ca184424a848900be178c011800702b21d6c33d80d7006a0354028835106760b4c01083c280a3199c194819d00a219f206ac0db02ca1844011815900be178c06b80350eb619ec106848f0912124c02981d102fa052406a8351053e199c0828329033a19f41da850f0cde0f4c1e640d7841a05fc029814901a1008e0b281e701b61edc24a848900be178c002875b0cf6035c0118667039e0d4419d85ab05a600841e0402380be178c0b286110eb619ec06d820d091e12241928329033a19f41da851100a2008c3374051891e12241da8511092a166413f8051019e0b2c18e40238926014c0be83a300460f3206bc05f0bc60594308875b0cf6036c106848f0912034406b859d06a207443338329033a19f40dd817e840700542c9416581b600542e4805f0126178a02fc0db04b2019433d805f02371724072c8d30ac1017e02f820d01b70594312401b8476006a02fc1650c4a005430884a100be0d0405e80f306a2191c14f86670cde0ca438a867d11821b2c0af8299060e112202fc1650c4a053417180d501b605943128033012e017c10d867b02ca189400a861101e61c7411c882d0ac21f642ab80e480bf059431280150c22025c0a6871d044609e402f811b00a5080610680510292166a0fdc51b021906b60d681af0d910446089811083e70d2c30241ed8c02003c2f541b3899e146c46e870b0bb906a604985ca8333066421080e1043105b63318671115e177a0b3c8c10e2904a6259804c822b1e5c438817a809b16d42e2804d0b72045410d85b3040e0064255816703ca0c3c24b86350d6605e42e48129064217341e3851b09dd059e0b385c900020ff432f869d0d65059e02685b9022a086c2d98207003204a42e6851b04921d4439185bb02da0a4c38988ac822b01342dc8207003204542e685c503e6147c2e480650b6604a6264839d0352059c21e83ef02de024406e863b084205ea026c5c5003211142d9838f036607b40fd85c904da013438a807f01061cbc2e684cf02520c2c0e585c30d0e16d413085af065a0cac29b8297075616f40158815096901362d9838f03da07ec2e481cb08fa171403e82bd009a16f20fdc5cd0a321fec2e241b3836607ec2e441b387da17140f685cd0a32133c12c842b0366197a0ffc1ed0b7107ee1fa85bc836706cc35941f983f212f411a864f0b7e09820fcc4bd10da08cc22f41f586160a7a0f9c163006e1aca0f6c5390455069e11b86c9034e084a0edc307099e19120d5c28d0545067619487c283230fdc383865e8027004c00480110509063623a82d100e301c41814183883e118a0bdc79708c105be1db818c82db0a4c0a9416788b208140b784570b61016e031805a82c320b4092c87b0c0e047e1be8854823b05bc175409d85321d4c2548789013a05841cd41178716183a086c20d021a167412581d104f5043613e8281049a014a080c4050e7903fe00a85cd0e7a096403240fd8c4219bc33885df0a3e161207cc655051903c600788490be903be1af8359075903a61b0835b075903761cb8804813f04c404f40c38bfa17d42da88af0b9d02e60d783da813314b4326407980f20c0a043c0d51122035a035c21d00cb005c032821b0c3101961c780170c321c2c32581670c86147c25587b10c8e1e5407888d70ec201ac18680dd01d61684042860504a604a425c80650c81021626488d880db073437d404d882a1dc201bc4d11109006e26480190de6085c27f839d010a0d8c29540178036005a013c2c30f31006e10d838f01e6136400d85b9069a17ac31081790c4a0be41fa808f0a5214b42b5857b004e0c94185832105160a8c154829d0052030c2538603076215dc1ab83830226043421083b90425009e1fa82f90b720d3430f8353064e1bf418e83230732121c1458629024a0a8c14c83e080370e3c07980bd115e187c14f8621068617ac00c81790c4a0be41fa871500fe020c365831f053218a418383e1030a114200bc0270e160e3c0b380170d4e123424184ab09a61e34190801b020203fc173814701f2053c13a8277023e1c841a98371067e001401080370bee05b40bf401782ce1c2c1c784e501de005c3d888d700d603c43b0830d01d6168403688af05ce00fc02681910132021c3db85e90bea0ca42ff4099822e078c09481f70ae501b61c7816701de005c46b806b0f6203c43b080eb0b421bf4074830d078e0f24272851f06a60264080803f00b201340368069017212e409440b9882a0064385825704f208440c1815902d202e433086110992195a05cc3f105f2006440d84a70b9a185404d857681330e3c3d8816701de03c43b086fd06a6235c18683c90e16047c272851f01f2053c13a8277033a00dc0c480fd023a02e401085b50bd202642ff40fd89720a840bd85fa8173047405c833e81e30e3c46b87b10e260c8432c8013050d03be1c782d505ba18c419182e70eb9005e0b3851f08660e3c077832106460c2c187835305ce053407e8017007e012c0784017829a03f421980170e42034410685f682f717a443385fe81df0e3c00d8295020203fc00280ee82cf0e3c0b184f7094a1b82013c38f03da0a2c0ed831d068207cc35386af082a) (ReplayFast.packedGroup 6 0xb20f0c24d0059076e125802c83a30e8401641c9874a00b20e0c3bb005906ee124802c8373113c01641b7889600b2030c061005906d6283802c8367147401641ad8a3200b20d2c51b0059068e183802c8343135c016419d89aa00b20ccc4b10059065e259802c832b10640cc419386ba18f20c2c72f0b5d060e24d84fa80df0014037405f8996017a08ec11f023903161fa80c48303127c18f417d895a0f9a01ec209007905ee25c8554825300b409482e90b6d058e048863a82c30ad41d7410b8216154a0abc7730d2104361ba81ce819f02f401681fb021a19c428e866f019e03cc4168417083a149c2a3809501021f62067c1fb0ce21d6c031403982ae00e401a85f6807300e40ec80ce82af00cc2fb40cf8072033c00a860d0652198c1a8830b05a5033e01686e5076a045c13f82950b3a033c4178860827f031417c80a1051a04f62108466802f024c00b806282771b64278407980f211b2092c38502f1043e0ab841281571b640db867a810f02ac04341098cd20ca430940ff8712018a073c38700c5037e11d842481af1b8408440d5896e1634150829e809f109c0278157087502ce0e088388153123c27740a388ca060c17c864880ff0584338406f8152021a032c3290be9015600c811107b22042016c02d0b9a035401685cd0126018c06b867d00aa0192016c5ff00de19fc339802d00a205e41bf8694805b01bc33f802d00fe09640328063012214b4294864b05f20fd40508467084210642a284cd033102860e281cd032615d429e80df0425026601a80a080ff00b4099862880f701fc38e406f805a20b403781250c5101be339802d0e36006402883fd105a08340ec818102be2304011402d814619fc04c86290bfe185401685cd001e0d14325806f00c61d6409c87390d320e0425f819703460b12037c0a30cfe026431486150bfe00b42e6800f064a0a7c32583450ce612d4037807b00a20adc14580b280f717fc30a83fd00f6176c2c1402d813218a4051867f01ae04fc34d80510276098441681a31146105c0164099814619fc30a85ff002a173406b8051105a023c20f8098814719cc07f8629014612ac0b185ff0c2a078409e85cd041601bc12a85830526054c3898695111a10c427740a38c9612ac0b18615090e12e41a5866b053203fc31481e1027a028c0318405071e0144221832081470fcc04880e70e721a6408780a30a9e072209ec13d021103fe2ff80ff0c2905ae10d810882c717fc30a8121896a07d416d411f841600540da41098126018a083c109028503be1a182b680c7018c2ef40b9835a118c0d081a30d91018e03180ef0bca12ac05c82af02f2178c2eb8121023e13bc083851b087a179a08fc11f01de179405c82af0bae05e42f182f9069604841fa8415086213a440d84610d8e179c21b871305ae0a2c15b85dc824303bc2f280b9055e05e42f185cf0bae0fd409083e108a21d8437e834105f2056614587a10309047e07785e501720abc255806302c613d428d841508621f4c2f386c709360e743e08355023e0fbc21e816f02f5047e2e780b901de179425582af09ea10c4363830d00c6058c28d85e7023e0b6c2e840b98bae03bc2f284290172178c08380630696056420885cf02a60f84145843d056e179c2ee81b30616196c0b2c15b0371056607785e5095610a41de8413086e175c08380b90bc5041e1fa82f910e21182077c7d901ca220a031c0630bbd031617c834b0551018e06285e3020e03bc1ba80630f4e02e61bf85ce80c7174c031849d107620b427084e308f6108c0cd854304ba098405c809e81df056414585d300c603142f181790bca20ec2eb834b04b616cc08385cf01de0d442ee84990a0608a40ca4159818a178c0bc80b30bc9041e03183f30bad03be1fe88090d4616441df86bf0cb903162e981cb00c60fbc06284650ba609b40ac841908421a040e58261020e018c1f7843f08ba027c2ec853f093a175c1a581ab01d303a407783d50901056603185d303960fbc3b885d680c7174c0ac85cf0bbe0f841218049082a1c442eb859100fa14b40b281cb0d020fd4130846708c6041c03181af08d105960ac85df0092173c12187110b2201f429783e10fa615842f24121840a04820acc5cf0ba605642f1826b0bce05941838169053e11242ef4165864a0ba42e8800f00aa16ca0acc3110ba605642e8854b02ca0c9414f41658ba605642e8850b0bce003c10f85b282b3142c11885e6824304842e8414989361f02090c3070542179c19485dc808f011c2c5411f8652177415084c90b9e177c024850482030ff414d40d782020356072867e8047026441d852d0046168a065c00f0c15031e08f857e80bf006424084090431014600385fa808b1fbc3f14023884614b40b5400780be178c06d800704061842003c05f0bc6024c02f85e300a2008c2e48019000e19f411d80450cce0c2c1a885a6800f1724003805f0bc60244337852f0a5215a429a86470ae20d2c1f981f10532199c18581cf0cb616aa011c05f0bc6164c02f85e30eb619ec011867d099208ec0228667015f0c2c1a881a48047001c06d84cf0a3619bc0ed82cd0782137422886b1062e230a003c05f0bc6164c00380db02ca1844247848900be178c0118053015e048c0908667065219f428887c300a31d6c33d40238046001c04480db041a)) (q (ReplayFast.packedGroup 6 0xa0e4c4dd0005071e2248002803f007c00141c188a2000a0dfc3f90005054e0a98002834f1d8c001419d8c3a000a0c9c7610005062e444800283131ec400141858e22000a0bfc429000505de1e7800282db0f24001415f8862000a0aec28f0005055e1498002829f0f2c0014147879a000a09fc3bd000504ee1fe8002826710ac001411d8006081c08e408786a2021a016c0030092007c0b081a300c206cc00980d3005a0a7c0e8865c80df00541048351016201bc23c851282471e4c0d4411186a2190207dc36701f60cd2085c09303fd040e2a1824081af044440840bf812e02fc3a540a9834a1b9404c4073836602a40f080af04ce0994317807308e5031e0a381c081731b940d2821b013102de2ba842c815b024c2de40a9815209ec31f827c80671b940d28033034102a60f081c7015d00ce0dc82090376065c2ce81890066015a04cc21f09e5014e0cc86e5034a075c02980af013102960a6820d034a086c13e81bf042102660e4820a81071c4c1f488bf064101fe05c83d9028501ee27888010dbd017e0cb804c80831244185844c807b1a342b74033815a00f40bb81e3113500660d1819d03f6080a007c1a3015e04fa001c0030ce21d6c02f80030ce2003c2fb80330c42005400c4033801e000c0fc8670803313f42e2400f80be000c33885f7001e005403d400f8bee017c00186710032188409685c5001e0d1441d80410066190c14c86d10986040c3ec86cb0325017e306801b000619c402f807b81ca1712020c0410cdd017e306805f0c421834001807e80bf0534020866f036617dc10681d904fe088c04c80ae8083000c338845b02ad000e03d80010cde0104001862100f6000433781cb025a171426c801902da0d143a1814102621a040998185044e153c29688170102020c195805f01521084411407b8006188413586e5014a035c079807b0c1a029433780030c421364135812d0b8a00640b6821f064a0d1406380e70bee11f4321829f0d960a6405b407b8006188413586e5014a035c079807a81af200409d407b80061884112812d00f61c52052c0030c4209ac372845b0396010410f84ef082a02a2020c0030e82188201cc02b0189000e00c8003034a00e404985c50082183419486630bee083405240cf861601161a880de8073096401c860d008201142e24041802a17da01cc259008a000c0d28329003208ec37980850ef6042a001c5f70072000c04985c5002a183419481230cc5000e2fb821b008218341038003029e051c122840a8083006c01cc0390b8a1b9406b40398bee00e420a8015041a1834067821b09da057422d800503b210bc36c830d0c861bf437b834b06a20c84331828b052a0a6443b82a302be0bcc020415d802a183433780910a5214b405080a98cde190c4108770808b005c32140398bee02a426884f1043600e404985c4807302a426884ef06ea13c410d8401056a0054106860d008a19bc00281d90dee05743318351040200e4171817f00ae0c0c0c5415d817a0ad41a28329036e11cc17886430606024414c80590a520ddc1534045802a183400c81230cc60d14048804505da14a4296853d0aea069c07080f50d15048e00a860d041a02f400c8325014b0d4418580910a521fb4100854d00a6213c05240a983aa21cc1c584ef0dca12ec246848b0152048c04985c5064217dc148801502ba18320eac4d3112d071e0ea88c48383053c02b41bf83ae02ba063c6e50cde1b640d684ee8067068c03085f704e212dc41d812d0b8a20b4011807d0b1e00cc1f580c70c1906860dd81970405067e18b82930b2a1f420c8c53d084210642a140e18c7603842668216821f068c0fd819d021e07ba0c4c1dd036609fa09fc13f040609fc0e081de827f01840d982028227192417c834b027e05d4313812d04da04e439c86990b960ec40e38113032104fe309864901b2024c2e580910a5e149429685290ad214cc0c4813f026e00aa0c8c5310ad2062617c834b01b2180c34583750356073c14c866882eb00540d440d987ea192205dc12d0c4d00d604881630a5a0de41768468804b06fc0128189006a02be0f081db00ad013e0cb81bb0415004e0d1848b0342067400980d2800b02bc0d1851f0dca018410181e1037607540ed80570176001440084f1084e17ca002c51f015e01840d186e5040607840ea81db00ae06ec016821b04c6099c0ba8271000a0e9c05d87bb084e013c2398331066601cc06c818f812616d205dc42f05fe11ca002c0af0346147c37280610406099c13181e100f200b40dd82b306ca0dac0e880bb000a0a5438940bb856602ec18e83530e260bbc0684175815e068c28f86e500c2080c13181e103aa076c02b81bb005a11bc1688475084e01cc2f9836b03a20a7c0cf8173031205d20b9c311067903f60b9818e815f147c03c84d908b6096407e80af0bed01e625581910856007c26e833700f102be28f86230322024c2e280150c1a1324194823b015e198a108c20d029a0a02091c21b043213da073c0e70d7d03ee19d812304210176256805c81e703cc10e404381e6010a031c0fb00c5051e0a38062829f053c031414d829a018a10fc38f00c5086e10d806284330e4403140eb81d6018a109c4f90a45084627c83a8804b13e4012402d8a1a00b2105c5110059080e287802c83f70dec01641f58746) (ReplayFast.packedGroup 6 0x16d2004c48b092604fc16040058026085c002801f0032047c1028049007e003c14f838b0082078c0f28581001205fc0fd841301fa07ba020c01300320814021401f809a01244248351061616b40d386dc801f001401f801f001e047c00984d901522144130813904ba088c02081e303ca08842a84041840a0064024814500ae010410c84c480830814026817107f601040fe81fb019a064c191400f8026006408f8217009a082403781a5009e0e9c08c804b001d00fe002811f0026085c00c8205007e000c1c5804703c607942c081530011011e00280130032081401f8043828a015c0ce403f800a00fc24a81e303ca08841418320807f004c00282050032085c01f8043028a018c02b84ef04d2011a02bc21702ad011e182804d053e081444d8097030203c2021c21700ae13bc0df8212807f013402483510ffa16b200cc205042e0c341c28253028a079411082ba800b021c00c81a30026085c14f8099007e00141c585f3009205fc08740058032004c03c8099000a068c01f8043092a018c0358851042a036c136826104ba04c403482f90ee2119420c81af008d01a6174860480c7085c27a818902be0b02021c03f0032004c04c8087053e068c10b8043064201240c9816d021d00fe00c801301320014043829f0346085c1868385008600fc07984f502da1c4a01fc013042e00640d18087053e02641868043070a0afc159803f02da020a021c049008500fe0268013070a00640d1830d028a088403c8099042a001406d80870566083c14f8217009213d4035885104c2049c01f82bb02e607bc21b846505f217ba01fc08b0112018c0688069007d026600c8013010e0a7c0d182170092077406981fb0132064c0ed815f0be5026600c81a3002601240ee8185010e0a7c0e38169098a05140698005042e013405e8385057601f4045859f036a13cc0798714810f01340098065009200640d180d906a20c2c0d382170b5a00140798099071617cc0bf81fb0826075c087815b041e021c1424099863606240c94065843e073a02bc15f02fe139a00cc019005a004c002821703ba077c10981c900ae0264135806a80af036c03284e700ae00da032c80100af1d0403540198162004c0268005042e07740ef821303920364273817f006e13bc079821e800b004c03281a301be00140d2821700920a7c00c815f02fe17cc1868385064205b4021c10502e6048200cc1a30026085c02484ef11320064087838b0581001600981a50346001410b804d009207740c280a5053e0724082804301a60c040de815103f602bc02b85f303ea082a06fc01300ca06940d18217009a01242d6801902be05fc2f980d9870a073a00cc1a30026085c02484ef11320e2c2f981fb00320594209406580ca00b403280b1809a0d4418580df0bd1019624d8013000a096402680bd000e075c20a815f02fe0194042860b03e618141cc84c905f20fd40c187a9088208fc1d8806d026a050a042c3290c82006c04280f501ee180a032c04d042e0d4415086fd0be500b603285e880270474009801f023e00b406d80618e3617f200fc1a30092018400f80d3053e01341a880b08027047401680130c260ba4313401380261c6c06d4013834601340248061003e0584069815500260a7c1a8830b0b5a05cc0f3877d03a207e2016c11d02ee00b40d185fd0cf60364324834b05f2089a0bbc11d0451048602481050fe6034a08ec1d3023a047c2fe81e1042102c600f8049040a0134058830b0672069c2c482df03f1047e08f804c823b01340e98015033e17f2054c217024217aa026c0a9009a04740d6805e82af057c0bf82c0823b04742da804d02ae02a208ec04d015204b408e85eb02af05dc100411d8152047407285fc809b02a40ab8205009a06b610b81210381056610b821f043613d20abc0a902ae07fc08e85b482af04b40ab80e50c4d055e054811d09fa17f206ac1570ebd02a60ac80d50c7202a42da81a300f216f42e482f907ea089a054c12d0126005c30c816b015101e60d6807881ab03542e581590c7219240968627034600b433d80d905f2089c2fe415982b216d40ac81d3038304b400b85ee82b3077431c81d30092077c0e08147000e070c2db85bd06520fd417c81590b85070e0e981c103ba01240a3817f032604b40e180170c09070e1c2830d042e070a0acc2a102b1035626c80d4827704ec0034229805a1c6c028422783ae05640e040d583a60124072882d0b6a008c0ee818500fa16ec06a817780c205da108c86f01b5074e0e98211019f184c19480cf0cd105de0ee804903ae05dc206815d086908460f0821110de184210ac21500a108460f081d3065212f437c84e1083e0dd40e7866683c31be420a81be83a7067c30981d30cf6172c1a7864901b2012419482f90cd20a842fe81dd03ae05640bb41d3833e184c00f8049065219a415081d2833f1be420a841f04220782001c19f000501e603c8002844b0a2400141eb83d6000a0b0c161000504960928002815702ac00142219156000a08fc11f00050036006800282b30564001421d86fe000a090c121000504060808002843322ec001417982f2000a0a2c145000500de01b8002842f12ac0014211859a000a100c459000507e632e800283c30bdc00141df8c6e000a0eec24300050126024800283b70ffc00141d787c2))) (q (q (ReplayFast.packedGroup 6 0x1417c8046802b001c002801d0c09004e00186188023159c29b828d001a07c2007c005000e00840cc830b06a2069c46480e7044a07e2006c0bd000d002600281cb07de08bc13681910d6d001e011800d0012001c0968128801b00342e54009800616e400180e5001a005c30c40078006001c0ff812d000617aa003c003001e001c0ff812d10de003400b8008801f000c0ff800f001a05e4085821e801f000c07281fe8003000c10b845b00d6000403d400d800602ea004c003025a1862001c005001a000c1f7800f0376065c0088217034a082c0d08393086e004c104800906960be440880b308c9004e00780030022004c05c4011801a0184006800f002a000c0cb81bb040e1c8c008800505f20fbc31c84a703d21c6c2e5808f00ea14b400f80190cd1007e00283490182032200cc0050b960084185817b017e17b417280d508d20dd409787448023003c00a8018801f0034001800f0022009401b85ef0bd2001417c834b012214b4294801e8023000c007800d004a00141f780a500520be4253834b041a024429685290a4a158c016816f0022088c05780e100b21a2c00dc12b08d1004600282f9069606941f780110036182a016c005014a0d2c17c801f80aa05bc050801e80370a6400d81aa805300141f78605012205bc2968529014200a42338421032a13340b140298a5a0bd417e857501c1007e00283ef094e007a012c003001e003431c80b9009200141f780ad05f2129c048852d0a5201540b780a1003f04f401a401b800a0be41a583ef058e1a2c05984668023069410b819900a6082c13f83930061003e0068003001e00442f785fd000a0d2c05e85e90986015420e8417105a168c07c85430a6e0314077857d00560e7c41f40118022006c00880bd003e184c002834b017a127402a80250726052c00280210cd2066442f4025800a0be41f784a70696127412c88110286073402d80a307ae059a00fc00507de107c20e8417105a01b42a180ed0a6a159c1468038803700141a5849d05f20fbc0898381083a105c416875905da0ecc23d812b0ade211440c40118e361922007c00d000618e400785ef002216d2007c00507de127412c800f00320be425380110b9616dc20f841d082e20b4036807f01ae15ba008c00507de00840728613013a19a40cc800501ca0fbc24e809d0cd20be4253809b0aee0c2c05f82e4801f00141f78113070202b4049841d0eb2105c41682ed0c0616dc23d812b00790036002800d0006003c008801500660142008c051001a003c0088003034a00fc00281a50266085c27881eb07c602f401085ef0696226408b87bb012206dc0a9852905160c6429a81f1053217d40cc88c90406098c03940138126017a007c00d042e000c0d28051026613c4007816b0b69003e10b81a5026613c40f5813b03b211bc0db816b0d6500360288003001a004c007875b0bf9003e0d9820d02760764007818d03721672009c051029a003c01185fc801f00140d9820d0276076413f818d036e0092006c0030c72004c0078051001a05d40c7400d83660e043ac84e30976063c20a804f001a0e4c431400f8006004c0dd800f0cf606cc00d85fc801f046c00181bb0366003c00dc2070276076413f8881018d004e009875b0351004e02880190046184c2fe80050b9618e41f9808f0a5a087405b82b9005206c443c4011841a012a001c013000600140108209005a002600a85ee8007004400980030012006c0c781588037001420a881b0bdd00260c780408007007c1038217000e04ec28f813303d607640928117001211dc001830300ee061c0fb84ea80230044009801b0bde00140108209005b038c078401b8036004600880050026005431c84a3087a0fbc06e80430032028c40d81c5039a107c21084190f3a15e442640118026005409180050026005410380070276076400c80e3055a004433480e50b85004610e801106ea1b4415c401186160354190815d0b2a0a0c05a801101d6023200cc64901ca16f2009c013003200bc01685e9000a20ac02685ee805b004c00c802f00a204cc0f585e9005a0674022402f800a0834251804b087a0fbc031802f0c0a07cc17c80dd00ad00be00283ef017a0ca4048804d0222190429480a70a6a090401782fd039a00ec09b806680c70014106804b08b6019404287048097085c003813b0a3e04cc0254057903611942538421083207343ce856f02562042026c005094610f406e82f91036119425384210832073408185a88097076408b80710019006600c818f0026007c020c21f03d6014200cc01300320104024c0930b6d01060028867000e04ec0928009043a064a00cc0130436007c00c40138082004c2fe876f021a00b2020c0130037003c2fe40138036004c3c980ce80270104002886f0025010600d80050042008c0204047853206aa020c13b02120c2c1a881cf01ce03ec055818a804720b43ec80810045006e020801a808700143c98112808300141f7843d10de028c324819b1035006e091813b0082039400d86128083172c37c876f082a1c541ba814700fa03541124037834a085c10d80a509e600dc16c80ff0f7500fe10b821b09e613c407f86d8803f0014251843d01ba0fbc1ce814902de045200cc101000d002610b851f0266045c0a781d50011004e433861280131214004400f81ca) (ReplayFast.packedGroup 3 0xa642538421002211a2004c00d039609840a08131111616fc04f85090ad214ec299809500560024155828d018a19041a2839502f9003e00280170016072c1f7849d00460984324813102820d2c17c877108ca129c21084190b7e11a400880e90ab1002e00180db0032000c00380050046036c00e834b002e008424e85fd0276002c30980f105321b2c23e400b800a008c1a5849d0462002c117800f045a19a430d82990d9500763248019843e05e200bc00700060014006849d0046004c31383f30696019410f861f02f20a6431282f90ed610e407784a7002e1084164806d0766041c1d640178006004c30f85270ac6)) (q (ReplayFast.packedGroup 2 0x174233400b800e001400180130046189c0f6829901de1dac21c828b01f21c4c0a9802680030024222800301b6008c00086268013001c01180170016003c0328009001a00140e583ef093a004406185ef068a0a6407787710ed610e421080f88023001c00283ef039609840a08131002a032c1a582f90ee2) (q (ReplayFast.packedGroup 1 0xd2c005800500060d2c011862701220fbc17c84a700d614b400383750c060bb400d4007800e000c002800d0046189c10b82f9039e13d430f84150532) (ReplayFast.packedGroup 0 0x1200043a080010012001424e801307de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466656 : (runProg 6 (evenMask 217) (s2466656,get4 s2466656 0) p2466656).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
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
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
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
  have u86 := (R u22 Z1076 22)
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
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u18 := (R (R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u10 := (R (R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u74 := (R u10 Z440 10)
  have u82 := (R u18 Z864 18)
  have u17 := (R u26 (R u22 (R u18 Z869 18) 22) 26)
  have u20 := (R u26 (R u22 (R u18 Z875 18) 22) 26)
  have u50 := (R u26 (R u22 (R u18 Z882 18) 22) 26)
  have good : Claims4 f s2466656 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17) u33 33),Z1391,Z2700,Z4035⟩,⟨(R u10 (R u1 Z392 1) 10),Z1658,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u185 185),(R u10 (R u1 Z392 1) 10)⟩,⟨(R Z704 u74 74),(R (R Z2058 u100 100) u112 112),(R (R Z3235 u64 64) u191 191),(R Z704 u74 74)⟩,⟨(R Z1018 u82 82),(R u48 Z2345 48),Z3756,(R Z1018 u82 82)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z1551 u86 86) u90 90) u93 93),(R u22 Z2769 22),(R Z4073 u50 50)⟩,⟨Z512,(R Z1814 u100 100),(R u60 (R u57 Z3003 57) 60),Z512⟩,⟨(R u71 Z748 71),(R (R u106 (R Z2168 u74 74) 106) u122 122),(R (R Z3311 u112 112) u124 124),(R u71 Z748 71)⟩,⟨(R u7 Z1135 7),Z2420,(R Z3916 u100 100),(R u7 Z1135 7)⟩⟩,⟨⟨(R (R Z297 u69 69) u86 86),Z1571,Z2815,(R Z4106 u100 100)⟩,⟨(R u10 Z548 10),(R u101 (R Z1904 u69 69) 101),(R u57 Z3111 57),(R u10 Z548 10)⟩,⟨(R u48 Z778 48),Z2223,Z3386,(R u48 Z778 48)⟩,⟨Z1182,(R u121 Z2525 121),Z3950,Z1182⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2880 u64 64) u184 184),Z4131⟩,⟨(R u29 Z605 29),(R u37 (R u7 Z1962 7) 37),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u29 Z605 29)⟩,⟨Z935,(R u37 Z2290 37),Z3613,Z935⟩,⟨(R Z1232 u86 86),Z2641,Z3975,(R Z1232 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1426,(R u37 Z2719 37),Z4040⟩,⟨(R u65 Z427 65),(R u101 (R u65 Z1704 65) 101),(R u121 Z2938 121),(R u65 Z427 65)⟩,⟨(R u7 Z714 7),(R u57 Z2080 57),Z3246,(R u7 Z714 7)⟩,⟨(R Z1022 u82 82),Z2365,Z3823,(R Z1022 u82 82)⟩⟩,⟨⟨Z159,(R u29 Z1556 29),Z2784,Z4078⟩,⟨Z522,(R Z1844 u164 164),(R u57 Z3013 57),Z522⟩,⟨Z761,(R Z2191 u171 171),Z3319,Z761⟩,⟨(R u7 Z1145 7),(R Z2432 u112 112),(R Z3928 u50 50),(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 Z319 71),Z1586,Z2833,(R Z4112 u100 100)⟩,⟨Z579,(R u37 Z1910 37),(R u57 (R u29 Z3118 29) 57),Z579⟩,⟨Z790,Z2232,Z3413,Z790⟩,⟨(R u22 Z1196 22),Z2579,Z3956,(R u22 Z1196 22)⟩⟩,⟨⟨(R u71 Z361 71),Z1636,Z2887,Z4145⟩,⟨Z629,(R u101 (R u71 Z1988 71) 101),Z3199,Z629⟩,⟨Z947,(R u101 Z2310 101),Z3641,Z947⟩,⟨Z1341,Z2645,(R Z3982 u20 20),Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1444 u90 90) u124 124),(R u101 Z2742 101),Z4046⟩,⟨(R u26 (R u10 Z446 10) 26),(R u106 Z1756 106),(R u121 Z2942 121),(R u26 (R u10 Z446 10) 26)⟩,⟨(R u7 Z723 7),(R u121 Z2102 121),Z3260,(R u7 Z723 7)⟩,⟨(R (R (R Z1073 u69 69) u86 86) u93 93),Z2375,Z3866,(R (R (R Z1073 u69 69) u86 86) u93 93)⟩⟩,⟨⟨Z179,Z1560,Z2796,Z4088⟩,⟨Z529,(R u101 Z1890 101),(R u121 Z3037 121),Z529⟩,⟨(R u48 Z768 48),Z2201,Z3328,(R u48 Z768 48)⟩,⟨(R u71 Z1158 71),(R (R (R u48 Z2460 48) u64 64) u176 176),Z3938,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z330 71),Z1598,Z2843,(R Z4120 u50 50)⟩,⟨(R Z593 u74 74),(R u101 Z1934 101),(R u121 Z3136 121),(R Z593 u74 74)⟩,⟨Z801,(R u106 Z2253 106),Z3427,Z801⟩,⟨Z1213,(R (R Z2592 u82 82) u122 122),Z3963,Z1213⟩⟩,⟨⟨(R u71 Z366 71),Z1642,Z2908,(R Z4156 u50 50)⟩,⟨(R (R Z651 u69 69) u93 93),Z2011,(R Z3206 u122 122),(R (R Z651 u69 69) u93 93)⟩,⟨Z958,(R u101 Z2322 101),Z3661,Z958⟩,⟨Z1368,Z2653,(R Z3988 u20 20),Z1368⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u157 157),(R u22 Z2757 22),(R Z4067 u100 100)⟩,⟨Z496,Z1773,Z2999,Z496⟩,⟨(R u71 Z740 71),(R u106 Z2154 106),Z3292,(R u71 Z740 71)⟩,⟨(R u22 (R u18 Z1083 18) 22),(R u48 Z2388 48),(R Z3900 u20 20),(R u22 (R u18 Z1083 18) 22)⟩⟩,⟨⟨(R Z190 u100 100),(R u29 Z1565 29),Z2807,Z4100⟩,⟨Z540,(R u101 Z1896 101),(R u121 Z3041 121),Z540⟩,⟨(R u48 Z774 48),Z2219,Z3359,(R u48 Z774 48)⟩,⟨(R u71 Z1169 71),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3945,(R u71 Z1169 71)⟩⟩,⟨⟨Z334,Z1606,Z2858,Z4124⟩,⟨Z597,(R u101 Z1939 101),Z3158,Z597⟩,⟨(R u65 Z851 65),(R u37 Z2281 37),Z3469,(R u65 Z851 65)⟩,⟨Z1226,(R Z2615 u179 179),Z3969,Z1226⟩⟩,⟨⟨(R u71 Z370 71),Z1653,(R u57 Z2919 57),Z4161⟩,⟨(R Z699 u74 74),(R u48 Z2028 48),Z3211,(R Z699 u74 74)⟩,⟨Z1002,(R u48 Z2333 48),Z3742,Z1002⟩,⟨Z1387,Z2677,(R Z3994 u20 20),Z1387⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1392,(R u37 Z2703 37),Z4037⟩,⟨(R u10 (R u1 Z396 1) 10),(R u101 (R u65 Z1692 65) 101),(R u121 Z2935 121),(R u10 (R u1 Z396 1) 10)⟩,⟨(R u7 Z707 7),(R (R Z2059 u100 100) u112 112),(R (R Z3236 u64 64) u191 191),(R u7 Z707 7)⟩,⟨(R Z1019 u82 82),(R Z2354 u42 42),Z3773,(R Z1019 u82 82)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1553,(R u22 Z2773 22),Z4074⟩,⟨(R Z514 u3 3),(R Z1839 u164 164),(R u57 Z3010 57),(R Z514 u3 3)⟩,⟨(R u71 Z749 71),(R (R u106 (R Z2169 u74 74) 106) u122 122),(R (R Z3315 u112 112) u124 124),(R u71 Z749 71)⟩,⟨(R u7 Z1137 7),Z2424,Z3919,(R u7 Z1137 7)⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z1572,Z2824,(R (R Z4108 u50 50) u100 100)⟩,⟨(R u10 Z557 10),Z1905,(R u57 (R u29 Z3112 29) 57),(R u10 Z557 10)⟩,⟨Z779,(R u48 Z2228 48),Z3388,Z779⟩,⟨(R u22 Z1184 22),(R u121 Z2529 121),Z3952,(R u22 Z1184 22)⟩⟩,⟨⟨(R u7 Z343 7),Z1633,(R (R Z2881 u64 64) u184 184),(R Z4141 u50 50)⟩,⟨(R u29 Z609 29),(R u37 (R u7 Z1971 7) 37),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u29 Z609 29)⟩,⟨(R (R (R Z938 u3 3) u17 17) u20 20),(R u37 Z2291 37),Z3632,(R (R (R Z938 u3 3) u17 17) u20 20)⟩,⟨(R u121 Z1276 121),Z2642,Z3976,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1428,(R Z2722 u181 181),Z4042⟩,⟨(R u65 Z430 65),Z1712,(R u121 Z2939 121),(R u65 Z430 65)⟩,⟨(R u7 Z716 7),(R u121 (R u106 Z2093 106) 121),Z3253,(R u7 Z716 7)⟩,⟨Z1023,(R u106 Z2372 106),Z3824,Z1023⟩⟩,⟨⟨(R (R (R Z162 u2 2) u3 3) u20 20),(R u29 Z1557 29),Z2790,(R Z4080 u100 100)⟩,⟨Z523,(R u37 Z1875 37),(R u57 Z3014 57),Z523⟩,⟨(R u48 Z762 48),(R Z2193 u171 171),Z3321,(R u48 Z762 48)⟩,⟨(R u7 Z1146 7),(R u48 Z2444 48),Z3930,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z320 71),Z1588,Z2834,(R Z4113 u100 100)⟩,⟨Z581,(R u37 Z1911 37),(R u57 (R u29 Z3123 29) 57),Z581⟩,⟨Z795,(R u60 (R u48 Z2240 48) 60),Z3415,Z795⟩,⟨(R u22 Z1197 22),(R Z2588 u122 122),Z3958,(R u22 Z1197 22)⟩⟩,⟨⟨(R u71 Z362 71),Z1638,Z2902,Z4146⟩,⟨Z632,(R u101 (R u71 Z1997 71) 101),Z3200,Z632⟩,⟨Z948,(R u101 Z2313 101),Z3644,Z948⟩,⟨(R (R (R Z1363 u25 25) u28 28) u155 155),Z2646,(R Z3984 u20 20),(R (R (R Z1363 u25 25) u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R u29 (R Z1468 u25 25) 29) u30 30) u157 157),Z2748,Z4048⟩,⟨(R u26 (R u10 Z452 10) 26),(R u106 Z1758 106),(R u121 Z2943 121),(R u26 (R u10 Z452 10) 26)⟩,⟨(R u7 Z725 7),(R u121 Z2106 121),Z3261,(R u7 Z725 7)⟩,⟨(R u22 (R u18 Z1077 18) 22),Z2382,Z3868,(R u22 (R u18 Z1077 18) 22)⟩⟩,⟨⟨Z181,Z1562,(R Z2802 u86 86),(R Z4092 u50 50)⟩,⟨Z531,(R u101 Z1891 101),(R u121 Z3038 121),Z531⟩,⟨(R u48 Z771 48),Z2214,Z3351,(R u48 Z771 48)⟩,⟨(R u71 Z1163 71),(R (R (R u48 Z2461 48) u64 64) u176 176),Z3939,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z331 71),(R Z1600 u93 93),Z2850,(R Z4121 u50 50)⟩,⟨(R Z594 u74 74),(R u101 Z1936 101),(R u121 Z3137 121),(R Z594 u74 74)⟩,⟨(R Z806 u112 112),(R (R (R Z2274 u100 100) u112 112) u124 124),Z3443,(R Z806 u112 112)⟩,⟨Z1215,Z2594,Z3965,Z1215⟩⟩,⟨⟨(R u71 Z367 71),Z1647,Z2909,(R Z4157 u50 50)⟩,⟨Z652,(R u48 Z2022 48),(R Z3207 u122 122),Z652⟩,⟨Z961,Z2325,Z3663,Z961⟩,⟨Z1381,(R u60 Z2655 60),(R Z3989 u20 20),Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1542,(R u22 Z2762 22),Z4068⟩,⟨Z499,(R (R Z1788 u3 3) u33 33),(R u60 (R u57 Z3000 57) 60),Z499⟩,⟨(R u71 Z742 71),(R (R u106 Z2164 106) u122 122),Z3294,(R u71 Z742 71)⟩,⟨(R u22 (R u18 Z1089 18) 22),(R u48 Z2389 48),Z3906,(R u22 (R u18 Z1089 18) 22)⟩⟩,⟨⟨(R u22 Z261 22),(R u29 Z1566 29),Z2808,Z4102⟩,⟨Z545,(R u101 Z1898 101),Z3105,Z545⟩,⟨Z775,Z2220,Z3382,Z775⟩,⟨(R u71 Z1172 71),(R u121 Z2516 121),Z3947,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z339 7),Z1614,Z2859,Z4125⟩,⟨(R Z598 u74 74),(R u101 Z1940 101),Z3166,(R Z598 u74 74)⟩,⟨(R u65 Z854 65),(R u37 Z2284 37),Z3500,(R u65 Z854 65)⟩,⟨Z1227,(R Z2616 u179 179),Z3970,Z1227⟩⟩,⟨⟨Z386,Z1654,(R u57 Z2923 57),Z4163⟩,⟨(R Z700 u74 74),(R u48 Z2029 48),(R (R Z3232 u64 64) u191 191),(R Z700 u74 74)⟩,⟨Z1006,Z2339,Z3745,Z1006⟩,⟨Z1388,Z2680,(R Z3995 u20 20),Z1388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1393,(R u37 Z2706 37),(R Z4038 u100 100)⟩,⟨(R u1 Z398 1),(R u101 (R u65 Z1698 65) 101),(R u121 Z2936 121),(R u1 Z398 1)⟩,⟨(R u7 Z710 7),Z2064,Z3240,(R u7 Z710 7)⟩,⟨(R Z1020 u82 82),(R u106 Z2361 106),Z3820,(R Z1020 u82 82)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u29 Z1554 29),Z2780,Z4075⟩,⟨(R Z515 u3 3),(R Z1842 u164 164),(R u57 Z3011 57),(R Z515 u3 3)⟩,⟨(R u71 Z751 71),Z2170,Z3317,(R u71 Z751 71)⟩,⟨(R u7 Z1139 7),Z2427,Z3920,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z304 7),Z1584,Z2829,(R Z4109 u100 100)⟩,⟨(R (R Z571 u28 28) u140 140),(R u37 Z1907 37),(R u57 Z3116 57),(R (R Z571 u28 28) u140 140)⟩,⟨Z785,(R u60 (R u48 Z2229 48) 60),Z3390,Z785⟩,⟨(R u22 Z1186 22),Z2568,(R Z3954 u50 50),(R u22 Z1186 22)⟩⟩,⟨⟨(R u7 Z344 7),Z1634,(R (R Z2884 u64 64) u184 184),Z4142⟩,⟨(R Z621 u5 5),(R u37 (R u7 Z1973 7) 37),Z3186,(R Z621 u5 5)⟩,⟨(R (R (R Z940 u3 3) u17 17) u20 20),(R u101 Z2304 101),Z3633,(R (R (R Z940 u3 3) u17 17) u20 20)⟩,⟨(R u121 Z1277 121),Z2643,Z3978,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1437,(R u101 Z2729 101),(R Z4044 u50 50)⟩,⟨(R Z436 u74 74),(R (R (R (R Z1737 u2 2) u33 33) u42 42) u50 50),(R u121 Z2940 121),(R Z436 u74 74)⟩,⟨(R u7 Z720 7),(R u121 (R u106 Z2096 106) 121),Z3258,(R u7 Z720 7)⟩,⟨(R u29 (R u22 Z1032 22) 29),(R u106 Z2373 106),Z3825,(R u29 (R u22 Z1032 22) 29)⟩⟩,⟨⟨(R (R (R Z164 u2 2) u3 3) u20 20),Z1558,Z2791,Z4083⟩,⟨Z525,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u57 Z3015 57),Z525⟩,⟨Z764,(R Z2194 u171 171),Z3322,Z764⟩,⟨(R u7 Z1148 7),(R (R (R u48 Z2456 48) u64 64) u176 176),Z3932,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z321 71),Z1589,Z2837,Z4116⟩,⟨Z582,(R u37 Z1913 37),(R u57 (R u29 Z3124 29) 57),Z582⟩,⟨Z796,(R u48 Z2241 48),Z3424,Z796⟩,⟨(R u22 Z1198 22),(R (R Z2589 u82 82) u122 122),Z3959,(R u22 Z1198 22)⟩⟩,⟨⟨(R u71 Z363 71),Z1640,Z2906,(R Z4153 u50 50)⟩,⟨(R (R Z646 u69 69) u93 93),(R u101 (R u71 Z1999 71) 101),Z3204,(R (R Z646 u69 69) u93 93)⟩,⟨Z950,(R u101 Z2316 101),Z3645,Z950⟩,⟨(R (R (R Z1364 u25 25) u28 28) u155 155),Z2647,(R Z3986 u20 20),(R (R (R Z1364 u25 25) u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u157 157),Z2753,Z4049⟩,⟨(R (R u10 (R Z462 u2 2) 10) u42 42),(R Z1761 u100 100),(R u121 Z2944 121),(R (R u10 (R Z462 u2 2) 10) u42 42)⟩,⟨(R u71 Z736 71),(R u106 Z2145 106),Z3262,(R u71 Z736 71)⟩,⟨(R u22 Z1080 22),(R u48 Z2383 48),Z3896,(R u22 Z1080 22)⟩⟩,⟨⟨Z184,Z1563,(R Z2803 u86 86),Z4094⟩,⟨Z535,(R u101 Z1892 101),(R u121 Z3039 121),Z535⟩,⟨Z772,Z2217,Z3352,Z772⟩,⟨(R u71 Z1165 71),Z2488,(R Z3940 u20 20),(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z332 71),(R Z1603 u93 93),Z2855,Z4122⟩,⟨(R Z595 u74 74),(R u101 Z1937 101),(R u121 Z3142 121),(R Z595 u74 74)⟩,⟨(R Z808 u112 112),Z2276,Z3445,(R Z808 u112 112)⟩,⟨Z1217,Z2606,Z3967,Z1217⟩⟩,⟨⟨(R u71 Z368 71),Z1651,Z2910,Z4158⟩,⟨(R u10 Z653 10),(R u48 Z2025 48),(R Z3209 u122 122),(R u10 Z653 10)⟩,⟨Z964,Z2329,Z3665,Z964⟩,⟨Z1384,(R u60 Z2664 60),(R Z3991 u20 20),Z1384⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R (R (R Z1547 u86 86) u90 90) u93 93),Z2767,Z4069⟩,⟨Z503,(R (R Z1791 u3 3) u33 33),(R u60 (R u57 Z3001 57) 60),Z503⟩,⟨(R u71 Z745 71),(R (R u106 (R Z2166 u74 74) 106) u122 122),Z3299,(R u71 Z745 71)⟩,⟨Z1129,(R u48 Z2392 48),Z3910,Z1129⟩⟩,⟨⟨Z284,(R u29 Z1568 29),Z2811,(R Z4103 u100 100)⟩,⟨Z546,(R u101 Z1899 101),(R u57 Z3106 57),Z546⟩,⟨(R u48 Z776 48),Z2221,Z3384,(R u48 Z776 48)⟩,⟨(R u71 Z1174 71),(R u121 Z2519 121),(R Z3948 u100 100),(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2862,Z4129⟩,⟨Z599,(R u101 Z1941 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z599⟩,⟨(R Z859 u82 82),(R u37 Z2285 37),Z3501,(R Z859 u82 82)⟩,⟨Z1228,(R Z2618 u179 179),Z3972,Z1228⟩⟩,⟨⟨Z387,Z1655,(R u57 Z2924 57),Z4164⟩,⟨(R Z701 u74 74),(R u48 Z2031 48),(R (R Z3233 u64 64) u191 191),(R Z701 u74 74)⟩,⟨Z1015,(R u48 Z2343 48),Z3752,Z1015⟩,⟨Z1389,Z2686,(R Z3997 u20 20),Z1389⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1425,(R u37 Z2716 37),Z4039⟩,⟨(R u65 Z424 65),(R u101 (R u65 Z1703 65) 101),(R u121 Z2937 121),(R u65 Z424 65)⟩,⟨(R u7 Z713 7),(R u57 Z2076 57),Z3245,(R u7 Z713 7)⟩,⟨Z1021,(R u106 Z2362 106),Z3821,Z1021⟩⟩,⟨⟨Z141,(R u29 Z1555 29),Z2781,Z4077⟩,⟨(R Z519 u3 3),(R Z1843 u164 164),(R u57 Z3012 57),(R Z519 u3 3)⟩,⟨Z758,Z2188,Z3318,Z758⟩,⟨(R u7 Z1141 7),(R Z2430 u112 112),Z3924,(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1585,Z2832,(R Z4110 u100 100)⟩,⟨Z577,(R u37 Z1908 37),(R u57 Z3117 57),Z577⟩,⟨Z787,(R u60 Z2231 60),Z3412,Z787⟩,⟨Z1191,Z2573,Z3955,Z1191⟩⟩,⟨⟨(R Z360 u136 136),Z1635,(R (R Z2885 u64 64) u184 184),Z4143⟩,⟨Z626,(R u37 (R u7 Z1974 7) 37),Z3192,Z626⟩,⟨Z945,(R u101 Z2307 101),Z3635,Z945⟩,⟨(R (R Z1282 u90 90) u93 93),Z2644,Z3979,(R (R Z1282 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1442 u90 90) u124 124),(R u101 Z2736 101),Z4045⟩,⟨(R u26 (R u10 Z443 10) 26),(R u106 Z1755 106),(R u121 Z2941 121),(R u26 (R u10 Z443 10) 26)⟩,⟨(R u7 Z722 7),(R u121 (R u106 Z2100 106) 121),Z3259,(R u7 Z722 7)⟩,⟨(R (R (R Z1070 u69 69) u86 86) u93 93),(R u106 Z2374 106),Z3854,(R (R (R Z1070 u69 69) u86 86) u93 93)⟩⟩,⟨⟨(R (R (R Z165 u2 2) u3 3) u20 20),Z1559,Z2793,Z4084⟩,⟨Z526,(R u101 Z1889 101),(R u121 Z3036 121),Z526⟩,⟨(R u48 Z765 48),(R Z2195 u171 171),Z3327,(R u48 Z765 48)⟩,⟨(R u7 Z1149 7),(R (R (R u48 Z2458 48) u64 64) u176 176),Z3936,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z327 71),Z1597,Z2841,Z4117⟩,⟨Z590,(R u101 Z1933 101),(R u121 Z3132 121),Z590⟩,⟨Z798,(R u60 (R u48 Z2242 48) 60),Z3425,Z798⟩,⟨Z1202,(R (R Z2591 u82 82) u122 122),(R Z3960 u20 20),Z1202⟩⟩,⟨⟨(R u71 Z365 71),Z1641,Z2907,(R Z4154 u50 50)⟩,⟨(R (R Z649 u69 69) u93 93),(R u101 (R u71 Z2000 71) 101),(R Z3205 u122 122),(R (R Z649 u69 69) u93 93)⟩,⟨Z952,(R u101 Z2317 101),Z3651,Z952⟩,⟨(R (R (R Z1365 u25 25) u28 28) u155 155),(R u60 Z2652 60),(R (R Z3987 u20 20) u100 100),(R (R (R Z1365 u25 25) u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u157 157),Z2755,Z4066⟩,⟨Z493,Z1765,(R (R u121 Z2945 121) u122 122),Z493⟩,⟨(R u71 Z739 71),(R u106 Z2148 106),Z3263,(R u71 Z739 71)⟩,⟨(R u22 (R u18 Z1082 18) 22),(R u48 Z2385 48),Z3898,(R u22 (R u18 Z1082 18) 22)⟩⟩,⟨⟨(R Z189 u100 100),(R u29 Z1564 29),Z2806,Z4096⟩,⟨Z538,(R u101 Z1895 101),(R u121 Z3040 121),Z538⟩,⟨(R u48 Z773 48),Z2218,Z3353,(R u48 Z773 48)⟩,⟨(R u71 Z1167 71),(R u57 Z2499 57),Z3943,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1605 u93 93),Z2856,Z4123⟩,⟨(R Z596 u74 74),(R u101 Z1938 101),(R u121 Z3143 121),(R Z596 u74 74)⟩,⟨(R u65 Z849 65),(R u37 Z2278 37),Z3449,(R u65 Z849 65)⟩,⟨Z1225,Z2613,(R Z3968 u100 100),Z1225⟩⟩,⟨⟨(R u71 Z369 71),Z1652,Z2911,Z4160⟩,⟨(R u10 Z659 10),(R u48 Z2026 48),(R Z3210 u122 122),(R u10 Z659 10)⟩,⟨Z966,(R u48 Z2332 48),Z3670,Z966⟩,⟨Z1385,Z2674,(R (R Z3993 u20 20) u50 50),Z1385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z1548 u86 86) u90 90) u93 93),(R u22 Z2768 22),Z4071⟩,⟨Z509,(R Z1813 u100 100),(R u60 (R u57 Z3002 57) 60),Z509⟩,⟨(R u71 Z746 71),(R (R u106 (R Z2167 u74 74) 106) u122 122),Z3305,(R u71 Z746 71)⟩,⟨(R u7 Z1132 7),Z2408,Z3914,(R u7 Z1132 7)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R u29 Z1569 29),Z2813,(R Z4104 u100 100)⟩,⟨(R u10 Z547 10),(R u101 Z1901 101),(R u57 Z3110 57),(R u10 Z547 10)⟩,⟨(R u48 Z777 48),Z2222,Z3385,(R u48 Z777 48)⟩,⟨(R u71 Z1175 71),(R u121 Z2523 121),Z3949,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2863,Z4130⟩,⟨(R u29 Z602 29),Z1958,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u29 Z602 29)⟩,⟨Z917,(R u37 Z2287 37),Z3506,Z917⟩,⟨(R Z1231 u86 86),(R Z2619 u179 179),(R Z3974 u50 50),(R Z1231 u86 86)⟩⟩,⟨⟨(R u10 (R u1 Z389 1) 10),Z1657,(R u57 Z2926 57),Z4167⟩,⟨(R Z703 u74 74),Z2053,(R (R Z3234 u64 64) u191 191),(R Z703 u74 74)⟩,⟨(R Z1017 u82 82),(R u48 Z2344 48),Z3754,(R Z1017 u82 82)⟩,⟨Z1390,(R (R Z2694 u100 100) u124 124),(R Z3998 u20 20),Z1390⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466656 ok2466656)
