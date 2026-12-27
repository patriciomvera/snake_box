import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2469651 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125354526933016) (lf 155653) (lf 155653)) (lf 55528088969251) (lf 3837319124235667931144) (lf 16980484325)) (node (node (lf 112711552835717) (lf 13423370312) (lf 112711552835717) (lf 112711552835717)) (lf 8560118009301034123400) (lf 14027432081) (lf 2023543)) (node (lf 10256632915856673923090) (lf 417811) (lf 53332690034719) (lf 17249067233)) (node (lf 6375612447) (lf 12953575599) (lf 1062975421309026468) (lf 3162443))) (node (node (node (lf 2483101701) (lf 138548935098396) (lf 2483101701) (lf 2483101701)) (lf 1026913085091496068) (lf 876623) (lf 17114718443)) (node (node (lf 1433735) (lf 139651399532616) (lf 1433735) (lf 1433735)) (lf 130303739125901) (lf 14497235140) (lf 8523849851)) (node (lf 144128933447761928) (lf 34638307581975) (lf 1843297) (lf 3326211)) (node (lf 53328528793629) (lf 1581121) (lf 9076870068535266394310) (lf 3277149))) (node (node (node (lf 22541666164741) (lf 12886310976) (lf 22541666164741) (lf 22541666164741)) (lf 127004935774371) (lf 5436448781) (lf 17248919785)) (node (node (lf 10805715081) (lf 16912449622) (lf 10805715081) (lf 10805715081)) (lf 12819243183) (lf 48934106505241) (lf 68727664902236)) (node (lf 972878684850667656) (lf 9076653869361651826838) (lf 1013431976446263456) (lf 3211543)) (node (lf 87046201075363972919820304) (lf 9445602264933327044768) (lf 15638257893) (lf 3309935))) (node (node (node (lf 92919001391241) (lf 12214517814) (lf 92919001391241) (lf 92919001391241)) (lf 468396903785332744) (lf 909391) (lf 1007667)) (node (lf 945853788618670227) (lf 106114751783081) (lf 14967070875) (lf 572024230268092478)) (node (lf 1286173) (lf 137451705614490) (lf 15772442787) (lf 3178801)) (node (lf 123708011454609) (lf 15369609413) (lf 16040960235) (lf 15033491552)))) (node (node (node (node (lf 1106053) (lf 92369446043676) (lf 1106053) (lf 1106053)) (lf 55528088969221) (lf 128107668906183) (lf 16980484269)) (node (node (lf 253969) (lf 15033983072) (lf 253969) (lf 253969)) (lf 11745468587) (lf 15101206673) (lf 974903)) (node (lf 100615582834835) (lf 12282388643) (lf 69825364451415) (lf 17249050817)) (node (lf 6375858207) (lf 106115691372703) (lf 57731273252903) (lf 3293515))) (node (node (node (lf 4630814725) (lf 105564391079976) (lf 4630814725) (lf 4630814725)) (lf 30239321546787) (lf 1679555) (lf 17114718383)) (node (node (lf 927837191354318982) (lf 15034081376) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707655931444491223180) (lf 52232641470487) (lf 8523833435)) (node (lf 396334361072533512) (lf 531454995955236886) (lf 53332689952801) (lf 3227913)) (node (lf 18143888220177) (lf 35738289045536) (lf 9076870068535266164902) (lf 3277151))) (node (node (node (lf 40133852274697) (lf 1695916) (lf 40133852274697) (lf 40133852274697)) (lf 100617059360931) (lf 7315496973) (lf 15638077617)) (node (node (lf 14027071633) (lf 138553498501216) (lf 14027071633) (lf 14027071633)) (lf 12819226791) (lf 6510288921) (lf 140754468946156)) (node (lf 1270064574955216914) (lf 101717107875993) (lf 1153045214162190496) (lf 3195163)) (node (lf 106113677910169) (lf 1728707) (lf 15638257833) (lf 3219847))) (node (node (node (lf 6198790635083801870468) (lf 138550679928886) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128104447402149) (lf 1958095) (lf 549504032302579762)) (node (lf 1946361877) (lf 97318390276241) (lf 68725987057755) (lf 140204578824415)) (node (lf 414348759850500108) (lf 1564735) (lf 59930430971941) (lf 3211583)) (node (lf 1335331) (lf 1630279) (lf 15772442795) (lf 17046757502)))) (node (node (node (node (lf 1204359) (lf 13087506460) (lf 1204359) (lf 1204359)) (lf 125905424130211) (lf 7969930299079227113608) (lf 139104127393965)) (node (node (lf 647199) (lf 17047249022) (lf 647199) (lf 647199)) (lf 15772000427) (lf 5839151123) (lf 7986798679)) (node (lf 819742003734659206) (lf 3422855189) (lf 105785658223678075989245982) (lf 3162371)) (node (lf 14966595743) (lf 12819292335) (lf 61029808136231) (lf 3244369))) (node (node (node (lf 13221601413) (lf 13892911144) (lf 13221601413) (lf 13221601413)) (lf 56628540153895) (lf 1925327) (lf 16040960233)) (node (node (lf 3288473609) (lf 15436734566) (lf 3288473609) (lf 3288473609)) (lf 1433647) (lf 4353854988144777773078) (lf 2072827)) (node (lf 101715094462601) (lf 135802102669463) (lf 436899747296051232) (lf 3244303)) (node (lf 53328528777233) (lf 141300197744801) (lf 57731273498697) (lf 3195245))) (node (node (node (lf 9740205143287027277828) (lf 15436447846) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 8486285992611741450374) (lf 15906480325) (lf 1153052362329948336)) (node (node (lf 1543675923) (lf 139653278580836) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 14564270233) (lf 17181941996)) (node (lf 10537361555) (lf 101717040758936) (lf 6778806307) (lf 3244321)) (node (lf 106113677893785) (lf 55530236715013) (lf 128108474212521) (lf 1409159))) (node (node (node (lf 1155085) (lf 12885549120) (lf 1155085) (lf 1155085)) (lf 97318121808009) (lf 53331750363153) (lf 2023603)) (node (lf 1237015) (lf 11879686289) (lf 53332555702301) (lf 9445881521099734106302)) (node (lf 87971467575436) (lf 69823350956079) (lf 468429893160960036) (lf 3350935)) (node (lf 11208532131) (lf 1468229559387799623) (lf 68726792429645) (lf 100065759117336)))) (node (node (node (node (lf 1597603) (lf 10469687324) (lf 1597603) (lf 1597603)) (lf 125905424130181) (lf 8560262142083443753096) (lf 69826438291503)) (node (node (lf 1302673) (lf 123158724870216) (lf 1302673) (lf 1302673)) (lf 1053937981860438178) (lf 14698569875) (lf 17114783927)) (node (lf 18143619768329) (lf 294932) (lf 140202699612319) (lf 3252619)) (node (lf 12819095703) (lf 17114325151) (lf 4353927054535982366758) (lf 3277139))) (node (node (node (lf 1237127) (lf 126455112319016) (lf 1237127) (lf 1237127)) (lf 10847144907794660253730) (lf 1679437) (lf 16040927441)) (node (node (lf 5436219409) (lf 17047347326) (lf 5436219409) (lf 5436219409)) (lf 4228243495) (lf 53332287348809) (lf 2056427)) (node (lf 119309428007049) (lf 7010591510958326464662) (lf 123710025113761) (lf 3178773)) (node (lf 53330676293657) (lf 869299194036617376) (lf 57731273269289) (lf 3162479))) (node (node (node (lf 110510650499205) (lf 13087719478) (lf 110510650499205) (lf 110510650499205)) (lf 22542605918217) (lf 1695823) (lf 974947)) (node (lf 3025491222364862709779) (lf 1369129474381430800) (lf 6376104027) (lf 69826438225983)) (node (lf 120407194820755) (lf 12013887643) (lf 15772459235) (lf 3227943)) (node (lf 123708011454621) (lf 125907840344261) (lf 7449976939) (lf 13422878792))) (node (node (node (lf 95118293082253) (lf 125357211287616) (lf 95118293082253) (lf 95118293082253)) (lf 6789194545579406164104) (lf 14027432137) (lf 1859795)) (node (lf 47830836387863) (lf 12953460881) (lf 12839492372788972978204) (lf 9408965512754617893054)) (node (lf 10738704524) (lf 11732417495893667069982) (lf 130307497435301) (lf 3211591)) (node (lf 15235113123) (lf 44535120453701) (lf 15906726061) (lf 10201194520))))) (node (node (node (node (node (lf 286725) (lf 126454038577176) (lf 286725) (lf 286725)) (lf 6778298403) (lf 3837319128084159971336) (lf 15906676941)) (node (node (lf 112711552966797) (lf 1597519) (lf 112711552966797) (lf 112711552966797)) (lf 8560118009301034107016) (lf 15101206729) (lf 1040503)) (node (lf 10256777031044749778962) (lf 3691405347) (lf 69825498701911) (lf 17249067201)) (node (lf 4228112411) (lf 12953575583) (lf 1062977070777794724) (lf 3195211))) (node (node (node (lf 4630585349) (lf 139648446742556) (lf 4630585349) (lf 4630585349)) (lf 1026915284114751620) (lf 876635) (lf 16040943791)) (node (node (lf 1433759) (lf 704591) (lf 1433759) (lf 1433759)) (lf 130303739076749) (lf 1720516) (lf 8389615723)) (node (lf 396334361072549908) (lf 279253416822489110) (lf 53332690051153) (lf 3350935)) (node (lf 35736342749209) (lf 35738356162593) (lf 9076870068535266394278) (lf 3342685))) (node (node (node (lf 40133852209157) (lf 1597612) (lf 40133852209157) (lf 40133852209157)) (lf 100617059377319) (lf 6241755205) (lf 15906709713)) (node (node (lf 11879456905) (lf 17046683734) (lf 11879456905) (lf 11879456905)) (lf 11745452199) (lf 5973401625) (lf 8389607532)) (node (lf 7969822190145161576584) (lf 9076653868811560468630) (lf 1153045214564909216) (lf 3227927)) (node (lf 88521357631641) (lf 1153027619828400288) (lf 128108608659657) (lf 3342703))) (node (node (node (lf 110511187435657) (lf 123157516910646) (lf 110511187435657) (lf 110511187435657)) (lf 468400752277372936) (lf 1712335) (lf 811091)) (node (lf 1677893651) (lf 11879702697) (lf 14698569883) (lf 572022031244836926)) (node (lf 51129505521685) (lf 137451705548954) (lf 8634112179769926238370) (lf 3244337)) (node (lf 8264866511433774596240) (lf 13758931077) (lf 16846266603) (lf 15301927012)))) (node (node (node (node (lf 1204357) (lf 11544002588) (lf 1204357) (lf 1204357)) (lf 6778298373) (lf 119311039013061) (lf 15906480301)) (node (node (lf 385041) (lf 15302418532) (lf 385041) (lf 385041)) (lf 129204361732267) (lf 8265082710607389065360) (lf 8523800679)) (node (lf 100615985504407) (lf 12282388627) (lf 69825364418591) (lf 141304224555201)) (node (lf 10805829787) (lf 140200686117047) (lf 61029808365639) (lf 3342667))) (node (node (node (lf 11074084997) (lf 13087604776) (lf 11074084997) (lf 11074084997)) (lf 56627600613411) (lf 1794253) (lf 140203773485287)) (node (node (lf 1187857) (lf 15301640271) (lf 1187857) (lf 1187857)) (lf 1062946280693907596) (lf 47834326425623) (lf 17114833147)) (node (lf 88520954929289) (lf 531458844581478422) (lf 436900847076180048) (lf 3178765)) (node (lf 35736342732825) (lf 4362469408) (lf 9076870067985174806694) (lf 3318163))) (node (node (node (lf 40134926016521) (lf 1409110) (lf 40134926016521) (lf 40134926016521)) (lf 127005875298467) (lf 14027432133) (lf 1153052362330144976)) (node (node (lf 14027202705) (lf 139653010145376) (lf 14027202705) (lf 14027202705)) (lf 16040452263) (lf 5973286937) (lf 140754468946156)) (node (lf 87421711769747) (lf 106115288604825) (lf 1859683) (lf 3244315)) (node (lf 123705863954585) (lf 1859779) (lf 128108608430249) (lf 10201653272))) (node (node (node (lf 7379382255801213173892) (lf 139650191573046) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 97318121824393) (lf 1712209) (lf 2056439)) (node (lf 1677893637) (lf 11879686313) (lf 53332555816989) (lf 140204310388959)) (node (lf 414348759850450956) (lf 35738356211759) (lf 59930162274341) (lf 3244351)) (node (lf 2617548835) (lf 56630687899719) (lf 9224444023324234498218) (lf 85772107743256)))) (node (node (node (node (lf 1335431) (lf 109961632350236) (lf 1335431) (lf 1335431)) (lf 125905692565667) (lf 8560226109437932765320) (lf 9298226494919463764140)) (node (node (lf 647215) (lf 13422420040) (lf 647215) (lf 647215)) (lf 11745452195) (lf 1522266157846519826) (lf 7986798647)) (node (lf 1253401) (lf 409636) (lf 140202833862875) (lf 3187075)) (node (lf 10671579287) (lf 12819292319) (lf 4353927054535982596166) (lf 3342673))) (node (node (node (lf 13221798021) (lf 11274993704) (lf 13221798021) (lf 13221798021)) (lf 56628540137507) (lf 1794243) (lf 17248936173)) (node (node (lf 5435957257) (lf 16912449615) (lf 5435957257) (lf 5435957257)) (lf 3288719399) (lf 4353827965996922093590) (lf 17114816747)) (node (lf 119307280507017) (lf 100617327796375) (lf 123710025179345) (lf 3260687)) (node (lf 53330676293661) (lf 106115288670369) (lf 57731273498665) (lf 3244397))) (node (node (node (lf 9740205152083120300036) (lf 16912842876) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 8486322024707295297670) (lf 13758931085) (lf 1153052362061512880)) (node (node (lf 3422724115) (lf 138553901154406) (lf 3422724115) (lf 3422724115)) (lf 35737416622121) (lf 123709622395033) (lf 2089087)) (node (lf 120407060603027) (lf 105565532782744) (lf 7181492323) (lf 3178789)) (node (lf 123705863938201) (lf 1459208065542299652) (lf 15638012073) (lf 12214919222))) (node (node (node (lf 1207006482650996740) (lf 13893107776) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 128104984289445) (lf 12396576851988690042896) (lf 2056419)) (node (lf 30238247673875) (lf 106114751733905) (lf 68725987057693) (lf 9445881521099733975230)) (node (lf 10738704538) (lf 69823350956063) (lf 486445941139210276) (lf 3178821)) (node (lf 11476967587) (lf 927851487757353094) (lf 1639370194860933196) (lf 105563317338136)))) (node (node (node (node (lf 873787397950718084) (lf 123155772080156) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905692565637) (lf 647245) (lf 13503516619794991923246)) (node (node (lf 1433745) (lf 125357748158536) (lf 1433745) (lf 1433745)) (lf 97318390292645) (lf 14564352197) (lf 16577781943)) (node (lf 48930482233367) (lf 1499191) (lf 1008928926708908190) (lf 3260675)) (node (lf 14966841503) (lf 140200551833775) (lf 4353927053985891008550) (lf 3178845))) (node (node (node (lf 1368199) (lf 138549740404776) (lf 1368199) (lf 1368199)) (lf 10847144912193109418018) (lf 5436448837) (lf 16040927409)) (node (node (lf 9731940489) (lf 15033172054) (lf 9731940489) (lf 9731940489)) (lf 7449468967) (lf 6510288983) (lf 2056411)) (node (lf 828750302635278472) (lf 9076653869361651925158) (lf 123709622460577) (lf 3195157)) (node (lf 53330676293649) (lf 1153027620231119024) (lf 7047258185) (lf 3211631))) (node (node (node (lf 92919001325701) (lf 109963377180726) (lf 92919001325701) (lf 92919001325701)) (lf 26940786663433) (lf 663631) (lf 974899)) (node (lf 10403111059) (lf 97318524526761) (lf 6241869907) (lf 572024230805094494)) (node (lf 14698143899) (lf 16845725851) (lf 15369789603) (lf 3309863)) (node (lf 106113677861009) (lf 15369576645) (lf 7315742819) (lf 1105999))) (node (node (node (lf 112711552868493) (lf 126456722931776) (lf 112711552868493) (lf 112711552868493)) (lf 8560118009301034123428) (lf 114912724066449) (lf 1859763)) (node (lf 47832447000599) (lf 1466419) (lf 1826911) (lf 17249067261)) (node (lf 1302559) (lf 11732696719620923834398) (lf 1062977070778040516) (lf 3227975)) (node (lf 8338730055520019054755) (lf 40136939708425) (lf 139104127639781) (lf 13892780056))))) (node (node (node (node (node (lf 286739) (lf 138548666662936) (lf 286739) (lf 286739)) (lf 2751766533) (lf 3837319128084159954952) (lf 15906676909)) (node (node (lf 918820095555379332) (lf 1695939) (lf 918820095555379332) (lf 918820095555379332)) (lf 163834346455083) (lf 123709085524113) (lf 974951)) (node (lf 10256777044239291965458) (lf 3691405331) (lf 53332690001951) (lf 141304358772929)) (node (lf 4228112407) (lf 17114341567) (lf 1892455) (lf 3244363))) (node (node (node (lf 2483200005) (lf 11544100904) (lf 2483200005) (lf 2483200005)) (lf 1026915284316102788) (lf 1486246157188972620) (lf 17114718439)) (node (node (lf 1695903) (lf 1695830) (lf 1695903) (lf 1695903)) (lf 792728653582860428) (lf 1769668) (lf 8389615707)) (node (lf 396330512580509704) (lf 531458844581576742) (lf 53332690051105) (lf 3178761)) (node (lf 53328528793625) (lf 4362584112) (lf 8781695141208057757862) (lf 3211615))) (node (node (node (lf 40134925950981) (lf 13423181896) (lf 40134925950981) (lf 40134925950981)) (lf 127005338443943) (lf 7315497029) (lf 17248919729)) (node (node (lf 14026940553) (lf 125359358771296) (lf 14026940553) (lf 14026940553)) (lf 12819226795) (lf 6510288969) (lf 8389607516)) (node (lf 972878685320454280) (lf 106115288719529) (lf 1153045214564843680) (lf 3277079)) (node (lf 106113677910173) (lf 1614019) (lf 128108608659625) (lf 3252619))) (node (node (node (lf 110512261177481) (lf 125356540198966) (lf 110512261177481) (lf 110512261177481)) (lf 468400752277356552) (lf 1695943) (lf 811059)) (node (lf 1946329107) (lf 12953460911) (lf 16846119067) (lf 141304358985967)) (node (lf 144131132739452940) (lf 137450900242586) (lf 1876069) (lf 3309873)) (node (lf 8265006124671624773776) (lf 15369543813) (lf 15906726059) (lf 15436144742)))) (node (node (node (node (lf 1335429) (lf 100066027552796) (lf 1335429) (lf 1335429)) (lf 10773348921001831055364) (lf 128107668906181) (lf 139104127590573)) (node (node (lf 647185) (lf 15436636262) (lf 647185) (lf 647185)) (lf 11611234467) (lf 1728595) (lf 8523800663)) (node (lf 100615985488019) (lf 1466531) (lf 105784551419033653416149022) (lf 17248821441)) (node (lf 10805829783) (lf 140200686117039) (lf 61029808365607) (lf 3178833))) (node (node (node (lf 13221568645) (lf 109962437656616) (lf 13221568645) (lf 13221568645)) (lf 30239724216359) (lf 1925325) (lf 140203773452463)) (node (node (lf 3288473613) (lf 15302516836) (lf 3288473613) (lf 3288473613)) (lf 1062944631225090188) (lf 52232641372183) (lf 16980599019)) (node (lf 101715631349911) (lf 105015777091735) (lf 436900847076180000) (lf 3162383)) (node (lf 53328528777241) (lf 106115691389105) (lf 1908841) (lf 3342687))) (node (node (node (lf 40134926082057) (lf 15033794656) (lf 40134926082057) (lf 40134926082057)) (lf 127005875364007) (lf 15906513101) (lf 1153052362330144944)) (node (node (lf 7674638256168252833928) (lf 126459138850916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040583343) (lf 15101272265) (lf 17181942010)) (node (lf 10671595675) (lf 105565532897448) (lf 6913040483) (lf 3277083)) (node (lf 123708011454623) (lf 1613893) (lf 15638241481) (lf 10470088732))) (node (node (node (lf 7379454313395251101828) (lf 13087801408) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 101716168335497) (lf 53331750395977) (lf 2023651)) (node (lf 1946329093) (lf 106114751766673) (lf 68725718605853) (lf 140204310388927)) (node (lf 88521223397517) (lf 35738356211743) (lf 486445941139456068) (lf 3277119)) (node (lf 6644080675) (lf 1468220762757857351) (lf 1941613) (lf 92369177608216)))) (node (node (node (node (lf 1335443) (lf 10469629980) (lf 1335443) (lf 1335443)) (lf 95119098552453) (lf 8560262138234951729288) (lf 1957999)) (node (node (lf 1216014783430770704) (lf 13893173320) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 15772016811) (lf 1794259) (lf 7986667575)) (node (lf 18143619768341) (lf 409620) (lf 123710025195679) (lf 3195139)) (node (lf 12819095707) (lf 17114325175) (lf 4353927054535982596134) (lf 3195219))) (node (node (node (lf 882795696314450053) (lf 123156577386536) (lf 882795696314450053) (lf 882795696314450053)) (lf 56628540203047) (lf 1925339) (lf 16040960209)) (node (node (lf 3288604689) (lf 16913129596) (lf 3288604689) (lf 3288604689)) (lf 4228259887) (lf 4353854988144777674774) (lf 17114816731)) (node (lf 119309428007063) (lf 105015642742935) (lf 141302345490649) (lf 3293455)) (node (lf 35736342700049) (lf 141300197695649) (lf 7047274569) (lf 3309933))) (node (node (node (lf 84122371432581) (lf 17047060606) (lf 84122371432581) (lf 84122371432581)) (lf 1384489) (lf 15906480269) (lf 1153051262549885104)) (node (node (lf 5570207763) (lf 139653412798566) (lf 5570207763) (lf 5570207763)) (lf 35737416572945) (lf 123159866572952) (lf 69827243663455)) (node (lf 14698127515) (lf 12819194011) (lf 6913024035) (lf 3195173)) (node (lf 106113677893777) (lf 1459221259950268420) (lf 1049465172316979368) (lf 12886007872))) (node (node (node (lf 86321394720901) (lf 12885606464) (lf 86321394720901) (lf 86321394720901)) (lf 101716168319113) (lf 12396644407632502292496) (lf 2056403)) (node (lf 47830433718291) (lf 12953460905) (lf 68725718491165) (lf 9445881521099197104318)) (node (lf 87971467575436) (lf 69823216672815) (lf 125909316706469) (lf 3227973)) (node (lf 15235063971) (lf 1035941177349128326) (lf 15906726117) (lf 13087473688)))) (node (node (node (node (lf 1089541) (lf 125354795368476) (lf 1089541) (lf 1089541)) (lf 774711505958748292) (lf 745549) (lf 13503584176538449985582)) (node (node (lf 1695889) (lf 126457259802696) (lf 1695889) (lf 1695889)) (lf 130304007577771) (lf 14497235140) (lf 139654554501302)) (node (lf 18143619751945) (lf 34638307680295) (lf 1144037465621381278) (lf 3285391)) (node (lf 1318945) (lf 140200551833759) (lf 135805726957799) (lf 3195229))) (node (node (node (lf 1630343) (lf 139649252048936) (lf 1630343) (lf 1630343)) (lf 96218610196643) (lf 6241787981) (lf 17248936145)) (node (node (lf 10805715085) (lf 15301640278) (lf 10805715085) (lf 10805715085)) (lf 7449600047) (lf 53332287348761) (lf 2072701)) (node (lf 972865490711134344) (lf 9076653869361651925142) (lf 141302345441441) (lf 3227925)) (node (lf 87045020344130017658339344) (lf 1153027620231119008) (lf 7047258153) (lf 3244399))) (node (node (node (lf 110511187370117) (lf 12214460470) (lf 110511187370117) (lf 110511187370117)) (lf 26940786647049) (lf 647239) (lf 1007715)) (node (lf 12013723795) (lf 106114751783085) (lf 14967070931) (lf 572024230805094462)) (node (lf 14698111123) (lf 104465551409306) (lf 15772475619) (lf 3326247)) (node (lf 123705863905425) (lf 13490495621) (lf 7449960547) (lf 1695879))) (node (node (node (lf 95118293049477) (lf 138551351017536) (lf 95118293049477) (lf 95118293049477)) (lf 8560081976655523119240) (lf 15101206733) (lf 1728691)) (node (lf 47832446984211) (lf 450611) (lf 53332690034775) (lf 141304359002337)) (node (lf 2214846487) (lf 11732696719070564040734) (lf 1062977070778040484) (lf 3260743)) (node (lf 1351717) (lf 3837319128084159971396) (lf 130307900350637) (lf 10201251864))))) (node (node (node (node (node (lf 141839281831940) (lf 139648178307096) (lf 141839281831940) (lf 141839281831940)) (lf 6778331173) (lf 119310502125765) (lf 16980484301)) (node (node (lf 918828891648401540) (lf 1597526) (lf 918828891648401540) (lf 918828891648401540)) (lf 96218878664867) (lf 14027399313) (lf 974935)) (node (lf 87421443301523) (lf 1499315) (lf 69825498701855) (lf 17249050849)) (node (lf 6375596055) (lf 106115691372719) (lf 61029942616135) (lf 3260747))) (node (node (node (lf 4630683653) (lf 100066832859176) (lf 4630683653) (lf 4630683653)) (lf 1368103) (lf 1695949) (lf 16040911023)) (node (node (lf 1695919) (lf 15033172047) (lf 1695919) (lf 1695919)) (lf 1062946280693907620) (lf 52232641470535) (lf 8523833451)) (node (lf 396334361072549896) (lf 531458844581576726) (lf 53332690018337) (lf 3211529)) (node (lf 53330676293663) (lf 4362584096) (lf 9076843046387410583718) (lf 3244383))) (node (node (node (lf 22541666230281) (lf 1409103) (lf 22541666230281) (lf 22541666230281)) (lf 127005875314855) (lf 7315628109) (lf 17248886961)) (node (node (lf 11879587985) (lf 126458870415456) (lf 11879587985) (lf 11879587985)) (lf 16040452267) (lf 53332287234073) (lf 8389492828)) (node (lf 1270064574955225115) (lf 106115288719513) (lf 9445746397715736690848) (lf 3326231)) (node (lf 123705863954589) (lf 1630403) (lf 15638257865) (lf 3187075))) (node (node (node (lf 110512261243017) (lf 126456051843126) (lf 110512261243017) (lf 110512261243017)) (lf 92919941079177) (lf 1827023) (lf 679987)) (node (lf 15944596496389) (lf 106114751766697) (lf 1126021967331868826) (lf 141304358756543)) (node (lf 414348759850500116) (lf 1126004372394033306) (lf 59930162520101) (lf 3326257)) (node (lf 8265006124671624741008) (lf 8412634141899923931268) (lf 16040943787) (lf 16912539772)))) (node (node (node (node (lf 1597573) (lf 105563585773596) (lf 1597573) (lf 1597573)) (lf 95119098552483) (lf 8560262142083443769540) (lf 130307497500845)) (node (node (lf 385055) (lf 16913031292) (lf 385055) (lf 385055)) (lf 129204227498147) (lf 6107619411) (lf 8523800631)) (node (lf 711652314142883974) (lf 1466515) (lf 105785658228184424664121374) (lf 1157564759124213952)) (node (lf 12819112095) (lf 140200686117023) (lf 56631493189671) (lf 3211601))) (node (node (node (lf 11074117765) (lf 11274936360) (lf 11074117765) (lf 11074117765)) (lf 56628003282983) (lf 1794255) (lf 9372022478413690945710)) (node (node (lf 2214731785) (lf 15435874383) (lf 2214731785) (lf 2214731785)) (lf 1062946280693858444) (lf 4353854988144777773126) (lf 16980599003)) (node (lf 119307817394327) (lf 135802505339063) (lf 436900846807679008) (lf 3211535)) (node (lf 35736342732817) (lf 141300197744817) (lf 7047274597) (lf 3178861))) (node (node (node (lf 9740061028098951421956) (lf 15302230116) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 6715398561535624495238) (lf 14027432077) (lf 1071986469257216176)) (node (node (lf 1204243) (lf 138553766936676) (lf 1204243) (lf 1204243)) (lf 8781505959783715651750) (lf 15101272217) (lf 16980590828)) (node (lf 120407194837147) (lf 105565532897432) (lf 7181475939) (lf 3178785)) (node (lf 88521223381137) (lf 55530505183301) (lf 15638241449) (lf 11275395112))) (node (node (node (lf 7379454317793297612932) (lf 109964048269376) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 128105521160359) (lf 53331750395921) (lf 2023635)) (node (lf 10182728842672787832836) (lf 12953460909) (lf 68725987057741) (lf 9445881521099734106334)) (node (lf 87971467575436) (lf 69823350956087) (lf 486445941139456036) (lf 3326271)) (node (lf 3615787041520735256611) (lf 1468229558850879559) (lf 68726792478821) (lf 11543969816)))) (node (node (node (node (lf 1597587) (lf 13892812828) (lf 1597587) (lf 1597587)) (lf 125905692598437) (lf 8560262142083443769480) (lf 69826438324327)) (node (node (lf 1187975) (lf 13422477384) (lf 1187975) (lf 1187975)) (lf 15771984035) (lf 1728659) (lf 17114783975)) (node (lf 13745439023113) (lf 3355738132) (lf 140202833862815) (lf 3227907)) (node (lf 14966579355) (lf 17114325167) (lf 4353900032388126785574) (lf 3227987))) (node (node (node (lf 1122439) (lf 125355600674856) (lf 1122439) (lf 1122439)) (lf 10846928735012546469922) (lf 1053962173398220994) (lf 17248936169)) (node (node (lf 5436088337) (lf 17046683727) (lf 5436088337) (lf 5436088337)) (lf 7449485359) (lf 1777753) (lf 2089211)) (node (lf 119309428072601) (lf 135802505322647) (lf 123710025179297) (lf 3326223)) (node (lf 53328528744465) (lf 141300197630113) (lf 7047274537) (lf 3342701))) (node (node (node (lf 92918464454789) (lf 105565330604086) (lf 92918464454789) (lf 92918464454789)) (lf 26940786663461) (lf 1062963875027648652) (lf 1007735)) (node (node (lf 3422740499) (lf 139654889193596) (lf 3422740499) (lf 3422740499)) (lf 1369121227842846736) (lf 1794139) (lf 69827243663423)) (node (lf 10671579283) (lf 16845889691) (lf 15504023779) (lf 3211559)) (node (lf 123705863938193) (lf 13758963909) (lf 1925227) (lf 1597575))) (node (node (node (lf 95117487743109) (lf 123158187999296) (lf 95117487743109) (lf 95117487743109)) (lf 128105521160357) (lf 123709085556937) (lf 2056371)) (node (lf 30238650343447) (lf 11879653521) (lf 12839366271999406604316) (lf 9445881518900173848766)) (node (lf 10537353356) (lf 69823216672799) (lf 128108474179749) (lf 3342661)) (node (lf 11476983971) (lf 1646665) (lf 16980484331) (lf 109961363914776)))) (node (node (node (node (lf 1409359877) (lf 126454307012636) (lf 1409359877) (lf 1409359877)) (lf 1026915284316102818) (lf 745551) (lf 16040943847)) (node (node (lf 1302663) (lf 138551887888456) (lf 1302663) (lf 1302663)) (lf 130303739125925) (lf 1769682) (lf 2056315)) (node (lf 48930482233365) (lf 34638307680279) (lf 1144036915530023070) (lf 3293443)) (node (lf 35736342749213) (lf 9371810785588483047582) (lf 131407277777063) (lf 3244381))) (node (node (node (lf 1122313) (lf 12215222326) (lf 1122313) (lf 1122313)) (lf 100616656707747) (lf 7315529805) (lf 16040730801)) (node (node (lf 14026940557) (lf 15435874390) (lf 14026940557) (lf 14026940557)) (lf 11879702695) (lf 5973401673) (lf 68727732019293)) (node (lf 972878685320454294) (lf 9076626847213796245654) (lf 1153045214564909264) (lf 3326229)) (node (lf 87046200935750735069642768) (lf 1153027620231053472) (lf 7047028777) (lf 3285391))) (node (node (node (lf 110512261111941) (lf 13893025846) (lf 110512261111941) (lf 110512261111941)) (lf 468400752277372964) (lf 778319) (lf 1007699)) (node (lf 14161240211) (lf 11879702701) (lf 16846151899) (lf 572024230804963390)) (node (lf 981871590655615122) (lf 137451705614506) (lf 15504007331) (lf 3195179)) (node (lf 123708011454617) (lf 125907571875973) (lf 8255299691) (lf 1106006))) (node (node (node (lf 112710479093893) (lf 139650862661696) (lf 112710479093893) (lf 112710479093893)) (lf 8560118005452542083208) (lf 123709085556881) (lf 1126035161941164210)) (node (lf 47832447049751) (lf 417827) (lf 69825498701915) (lf 141304359002305)) (node (lf 4228128799) (lf 12953575607) (lf 1044961022799544484) (lf 3342663)) (node (lf 2751766563) (lf 3246987285079943315464) (lf 139104127639725) (lf 123155503644696))))))
set_option maxRecDepth 524288 in
private def p2469651 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x165a560c35107712afe2f682ae93df18944f78a7686c70a241aec3630cee0d7255ec2ef03aa247a55dc207109d2ae60fe82ae956f0bf448a4ab58d0e1a24430491f890e247a559c2fd06492ac603c816e955f182c3284aad86d20efa555c385077d2aa62e386250ca52a9e0ce83be954b0bf44884aa38aae15f2550c36906bd26a619e833b021626a251dc68314752a7e07884b086830da40788340953b0e241c380a8925724ac2df85b5107124ae495882c92df0bcc4b746f787360e7405446f58dee19ac37a4a9b860e0d8254cc2450c5a168a54bc9d706252a562e6857a95271a843624a918aae29da547c605055d2a362ab85590c5d179e2f382989517083c14682a495130a340fd4a8782a205ca542c9d706292a0e24784fd095d2a0635086de94ff01e40e7817894fb1f1c38880068eeb1f143ba4a7b833a14c253cc06705011ca63e2872894ef1a5c31285a092eb0d144ba4a7585ce0eea539c4d5094929c627986c48f171e2c2124a6f81d20c52536c5e10ca529ae14c836694d30bf41944a678cde1272532c33d04da0d0a531c4cd09492986238840292ef0cfc19e82c912ed297e335833a94bb154c2aa88fc94b703dc079871894b3081c47f4a5781f61a541934a5587d6165a529c2ed05ba02a2528c6150ca128fe2638a3e8e5f1cbc04a4a4f8a9a164a526c0e9062d292e33a84a2949311cc04a878d0f8e1cb2523c247067529160d983aa948717042be47858f0a1092520c1ab074d28fe0d68a3d809a04a251dc68511a928e60fe8316946f04ac13c4a358ba61952519c23f067528c61f085808f0f1e8438ec4250e3a1e1a517c2270b2d28b604182ae945708c42cb4a29809a132c0924a278cba15ba496c1cb125924563498914944b171413d4a238d1a1a844de4a218ade287e32e86c2943b16cc118825e94370d0c50cc35f06ba1aec50bc19302bd285611885b904c10896183837f06c1087e10f800d0449284e0ed82f306960f02508c09506fa283e39987bf0ed9283606380a88e73001c07787110f8e1ce2505c3e10939282624a84a2940f155c1ed85c30afd281610c83e50afd280e1c286f09403187c2ae85a093ff042c05449fd8e1a077c2a449fb833a0e9a4fcc36f074927de17180a893eb17d42ac857a93e701741ee841493e3189412385a293df19cc37849978d56265a4f6c3d7093927ae17c82e5015127a624380a88f0312242a347138e261e0421249e78a9a15ba4f2c7c90e29278e1fa85cb07e5278635086c293671b4436685f70c0e26ca4efc5d90bba15b2371c40101660ff2370c6e30cae1b824eec65b0cc21b7a4edc62905c6194a4ecc6170db5275e33086c493ab272405489d3829a0e4c1b049c9851227224e8c3db0af5273e37f8940939b05444ab49cb8f0610924e4c39106bd23d61cb88f4938f0a341b249c583a604f24e1c155086d270635886b711ad26fe183814d0726263a4bfc38112fd26f628186de9377062c4d2c36106ca063c4d249b9872a0cf24dbc24307220ce24dac679093d26ce35784369363120c269854893231bf44c849af871a0e3c05449ad850207c414149ab86fe0cf24d4c2430151269e17582170505269616280a89347084413f49a18aae15ea4cfc60d0af92676300857c933702c41d54999848e09fa4cbc6250de11df63df877c932b1adc1b34993892e0c3c07049918d561b324c7c33d131b19ac1b0498b87b615fa4c4c20f05b608f413e498787161a6437849858a9a16bc2b8498380360f141e3841493030a941538455010925fe1c180a892eb090c4ba838712fb19c41a0497b847e0c2419c4979858225de0c780a892eb0e1c19c497385c2090c140497188c6119420b496f85c202a24b6c283050207c4111496b892a127a4b4c1df0279259e0a487410e931f243a4496585d60bd44204963842e174413e475f8f921d7a4b0c51509cd257e241841692bb15ec4adc67909392566241854892af125c07049558dfa21da4a9c87903be23124a8c82d0b9e226a4a7c4d10281253617a86529297065c0af4949812a109439787c90f05251e19d833f0332043a4a2c3cd0941250e33c849b0afd250635586ca80e301c4157493f8d6219fa49ec5030a5924ee0d583aa9273065427349378462165249ac60505e20abc05f86549267130c44b49318bda1b0a497c497093d24b60ee80a8925716dc44e48fb871623ea494c2f503920f02493c09500a61cb43e38724924b1a4c2ca86650651248e062827c8e6f1dfc391c0950e461cda490c4f30a59247e03c80cc923b07dc129491b85de0efa48cc2eb1089245e0e681e1015124561188324922707f418948fb86960e3c17a80a900c223ea475c69311d524461038312921f06e41d3490d89121512485c079055d24260d983a6920f126433f49058b9e0bdc14180c50ca91c6600380950e2a1f243974717800e1c6438b490385fa0c52480c0f1064d23fe17e831691fb001c21287170f8a1e1247dc281050607c412948f989120bdc32948f786960f0a47ac399015123ce04a82d70e5a1f1c3b048f186aa0aaa477c1d7038e02a2476c5c9048e0a02475c2310b2a199419248e98d2a03ec25e84b291cf03fc282836d11cb12c4333832691c713ac27e852c91bf237c470c4bb098a225a46fc8bb097e226246ec4bb09921ff246dc3db0939236643084bb10c5) (ReplayFast.packedGroup 6 0x11cc389878c970b06e40d5881a9707217c00c800f002e20aa5c0c47108da2de24dec68d13792dfe38f877b07dd2df634982310b662dee2a6859696f313fc283894896ef011c0db812896eb01041304b739092181c5b6c00f16d92dbe00c8017001e2042443c6cd0d5e1b4430885ff10e62dbc00c888696e302543e0861a96df1b3436886ad0d5e18440074b6d802e00643d84b6b8032005c3fa4b698032005c3e34b65845a2d925b3c0fb10e92d961148a5a8e6f117439b83f096c723142de883496c3064c06d811096bf01e41524b5d8cea127a5adc8a70e312d6624487010ca909b6113832901e204f4136813e96af1dc438c4b558a921b9c2a04b53860e0a34107823f03f619b419f833b02160e44054806105d209e25a8c109020e04ec4db806101510b761bf8347169e0ee416e8a5302162d325a7c2e706960ee25a6c30706720cf4335869b06be0a341284b4b851a2bec00c4b4985de1c341df4b47861e2bb400b4b45915213243fd4b39967222a25a1c895098a22a25a0c7f509861f3259fc8dd1176130c3ff4b3d8d76139a59dc8cb0976230a586c4b7161a2ce625d88a4966f201c26588a0966b0d541d782aa92672cd449987f6966b12fc26587fc96672cc43ff84cb11312cc626484c50fed2cbe2ac867e932b0c1c1ca8994965b0c3c18684329657055435d822496530bfc1808716964f2c9c155845309452c9e22884a2964b1aec47d836096470c1c1ca86b706bd2c8602b80cc92c3125435d815b12c12c6616e82ed16312636338898c8e6b13fc281878b0e3a1cd439085510cd1041e1878497020e055c0704b1992fe02a40a6835c95bf1b1c36184ed09ea1a8c3c249e3861a0d924e5c111027526ee33e84a2923b2024103881c8b530bf419345a58b4a19b42d448fb82ba10ca448c67d061a223e1e284a28f3b0a24146879d0151223601880848ea729f438b87530f0a17c4106488b85560a942fc86050032003c110488990e60a440078873051a0a44443c017102122161c688fa91071c0c56f4859813e26ea00dc7e10035210e3f388588feb1f2c3fa482b8fa6210a408c7d510551f363ef88108f931f943e447c78f9a1f1a3e2c7e30f891efe3f487be8f731f3c3dc47b18fa21ec23d5c7d90f5522063578b2090db11944f144378fba10da3b8c7db0ee10f1e01e83c68faf00ec48e43f588ca0fd21f9c46507e51e763ee879c87e311741f843ef88ba0fba1f6c45d07d910de3eb84368033006421b400f801e10da00bc017086d006e444801a90b3223c00d47f58fea006a421c859003520ae436801a9023221c00d47c9911a006a3e3c81100351f16445801a8f7f224400d47b99056006a3d8c84300351eae440801a8f3b221400d47719106006a219c43300350f1e1e3801a87930f2400d44298852006a1e2c3c500350f2e1e5801a8e431dc4390476f8ee21dba3b3c7710ecd1d763b8875c8e8f1dc43a3473f8ee21cfa212c7ab084902563d58094800f1eac003471b8f7e1c6a249c7c509251d663e287588e871f143a1473d8f8a1cf23bdc7c50ef51cc63e487308f331f244e547158f921c523cbc7c90f611e563e4879c8e771f2439d472d8f8e1cb23c4c7c70f71124e3cb84928e6b1e6424947318f2a124a212c7890849025639a80948e5b1cb404a471f8e620252003c71f000d1c6e38d80068e431c840034adf96322b7a4d4c3491351286e1838a1a93ab0c1c4ea48e78d2a239a56ac2ef15a91e0e230878293670f144d949bb814a26ea4c7c307131d24a61a5892896330bbc58c4a998d2e2a62590c49509cd27ce26889f293cf16bc4f349e3878e278a4e4c307139126de18389b6934f173c4d34973868a25ca30ec4610c3911ce22d84728c37118430d451188be1442286c45f0a19143e22f850e88eb116c23a4a8d88d22a3258bc395162d01b601b806c80d300dc034406b806e01aa245c4630915043e01c810e822300e4088491d85862472128c03b04a1093e01d824e84a700ec12943e7878a0f9a2b1c3cb0ac5147e233851e8a37119c28d451d88ce14721fac3c707e90fce1e383f28c5f11a4317406f806e01ba2f3c2c70bcd2c3623384631619270e3ee87d706fe2bbc4e14b1f87161c0c1e04b1d8a9a165258dc6570d891cce399809493cb001c4f2874096331c0c5554b178d322c5635b86f896270c0417f82050e2d283e5078378962303ec19447158e2a001a587c05704f12c362a088a8961708c41304b098c2a16524bcc0c712f104b619d812d06852c1e2ad81fa960b19942b74711800e083438887c70ea52c0e2b78665062d2c0628b85450c7e1bd257fc2f105be02a257ec28d06bd2bee35c835e923f018c48f4af9851e07ea3c1c4250c361e0c3e487ba95ef00e401d87e90d320d0a57ac01d0e2d2bce0548af1860e00e401d833895df0c1c576c6b905220d7a575c6210de12ba635086c095cf1fb4103880095cb19cc2c04ae38c0a160a570c2f90912194256fcad515552b76338835e95b70e1437a4ad986a20f0a56bc50b0a12252256ac6b7070a0b9438189eb029a0d741b08671061a179c3784a8f951e2312569c7030c4a19323a7c74f01292b4604a81bd0e9f1cb43e3874e959f181410b8582959b18ac37847558f921d52565c7130ee52b262e1857a958f0dec507ca0f01291cce3df8732958b0c842594ac3895a)) (q (ReplayFast.packedGroup 6 0x64e06d81929a6f1a2c1b886190db934d602f8d3384320a0a698c78d08e534be3b3878a9a5b0b1414c4d2b806e00ec1404d2986fe0eea693c38d0c521bc2692c4fb153d348e3478baf0e5e348628386de9a3b0c2c54e8d1d0151347e23484670ddd3476086833c9a37019c1414ae580ca0a0a4d9c60113662b943654d198372131a0c9c193021d10262d184090b55345e26884a4808703ac02181289a2b0c24125833e9a270c241e34d11801600541104d0f84f6030c13f4b698d4229c24bec557043208441e385a6902f205c5b4433992fa0ce2686c3eb0d1a140c2c9865d0db528360c58a0c898f013426381289a171ac435d8bbe85930b1416481fa939f18344e74959899a2562684c2070602038c18b4d078d4617bc36144eb89d613fc2964d0583120de24a7c109129d340e5428203041603943a94d0189e633fe0748a8499eb1a5c67a4c9189da324263ac31906260394076866105fe275c38b86c309da13d463a49ff8d3627fa67ec621130d33ee53e877307a533e62798a9699ef33842b74cf58c5a0e34378499986922662679c5d319e3089c13e4cef831214ba676c3490216050a675c34911d933a60a2818d0281339e15a85310a5a02e40c4871e99cb2ca466f4ce3856e0acc2ca49978df61a5c4cb4ce18cca244266bc20304162ca466b4cdf81ca0c5266ec31319b719942b84cd984061c5a66bc31501ca1c5266ac6ab0df61b32669c20705ad334630386ce999307546644ccf8c3e15742d14ccd85d628b2665c65f096133260e280a8998f155c30282170af927a65548cc113d133160e888f69987152c2c04a918b822a42660c6250d2e1bbc0cd86f0997f02cc057852e997b2fdc2574cbb85fa29ba65cc3eb095d32de17e8312996b0bac3264cb383d60c4a658c36b06da23ca657c78503d61c5a656c0eb01c61c52655c2fd14ad32a61018312994f06940934ca587d612d2651c1b7024d328611682290e31327634980fb09820fac64e4c9f86061cba64ec3291937199c2594bf397e6049a64cc36f0d1e2aca645c2fd19160e9264bc5d911f932562ab855b04a5324e2748c918d4a1b12647c6c50d86111c646c4e90f09322e1928257062532261b4819d0771321e1d283ab186e0dac0dd8948990b0b540dd83aa9907141427e8948990319742b64c7f81d20c6263ec319062631ee0758b2898f31cbc38f87151652038c18a4b05960a0c4a63bcc5f0ad931d62f7878498e703242084bb78c2a2eda638c2070ae531be0fe831898db0f6c2524c6b86e20dcc4a44c69879a128a589c31916260c521a0c3a70682049a633c1ad12413196113859898c711b44a44c6181a2040262fc65d0d813176013873898b7140c2828a1098b30f342b64c5786121a6c125834298ab0fac2cc4c518d4e3142629c3d1165131463548948989f198c2c94c4d8aba19fa625c6a90db531261ee84a0988f03ec25e8a570cce12c251fc0e9147d2e261038b88988b0fac2c94c438d5e1b32620c5030a5528ae1f58a2a987f180436589b30ce615ea61ec5570b4d30ee33e849e98731ac45dd499d8b9e267261bc36d186b069c1d34c3386520c9438d81850e8a040a618c19d028930be38a877907d930b623c8456984b0b0c6124c2b84160c5a614cc2710862bf61868afc984f0c3c0a8836098471a3c6114c2583ee0a624fbc2f713ed308e17e836f064d26ae18389aa98430fb43bd878481bb037408840e78082039c0944c1f8cc21b724ffc347153a0cec19e824d13fd3076247849111f9306e14b81fa98330c2418583c486070c0c1828714945716e45158665122928ae3498a2a955f0bc42408aae982f0f6c4ad857e982b1ae438083950d322baa609c23104c530463508c0f86de1a3c36f4c0d8d1a140c36d4c0b85de0f0a604c2cb049d301e2ee8668980b0da437a4c0385da242a600c07902f12ffe0be81870a592ff61b4891a97f70adc3c14bf98c2e164a5fbc6630b2d2fd631086b30ddd2fce190826297e30b4c1b883a497df01f40bc4bed8b8e1a6c2af824b0b452fae15e894897d317644f04be783fe1c525f2c105024d1ed62f984250f692f8e05a812897c30b540da83aa97bf231438088d097bb069407b812697b707b433447878f0e13da5ecc04d08052f5e22d845f0a552f5608b8260840315441004bd3908e25225e8c6b10d992f3e3b082d896030efc58089ea96cb0c945b28326979b06d438f4bcb8ab616025e4c041041209925e3c07d00692f160d183a6978706b40914bc18106115a5dfc8b50032003c00b884296d71abc35687fb001e2daa5dec3cd0b012eee30086c89773181c5b74b738c122dca5d9c60917652ede1138594976b120c2a24bb38c02213a443c88710812ec60dc83aa975f0ddc1ba872e9607081c5814201840215ba5d6c1a5175706140914b6b8ff61ab43578b6a9753097c0108262974f013413045018a0214b25d2c6ff0e16232a4aac95510fd2e8e37d870711952e860dc8b9c973f0f241e5867e973b116c22f852e97371c2437d887e973318343674b978f4a14325cac9e502092e4e0bf81810dbd07063a781c09723118422f86da971f20c40078019002e1ee254ac4730a5d0f661ec8a9495930f6456445fb8d5a17ec3674acb95960f4a5c6c22701e20d0a5b7c87316dd2da60078b6897170dc41b9871e971315342d9856e970f) (ReplayFast.packedGroup 6 0x11a438088a90d861b1c68386610d4a13bc18983150f16080c1058b170e42217c6f3c0d106513096458824710bd2c561b48a2294430da458a4139885e10c45b98138853b17246c74139909230946f3829d0c0a22b42a688b5053e16142f684590b5e28842b686c70d86341c10584430d4a1e143ba8b8907a620c422c846708d228842b689e10d86341c10183cd117219843528b17062a355c3eb80e304f609f425281390ff5379e45a8605115a30942f686411bee217c6fd88731bce1a4c2d6854d08b2119c23482550ba622542b683cf0d86278468386610d4a22e43c586f50ece0da419283a7074a0acc05a82d69bf717b43208df515b7119c2348ada9bf30c1407983289bef119c2348b171beb278445c4de7971220c2612c8b1184a22b445a8de71be311a42338b17117237be2f689e0984b10c430285c1184a363a6f3c85f116a22c42f68431084e1594309829f053a0a846f888310b9211a423186531bce22e43508d8f044e10bc21884270d8237cc1b788730e1a22a4279881702f206741da8deb05061fec5a2803f1bdd37ce3448ab29bcf363c113868908ce11a435b86970df20da46f386c29be310c421385650c260a3445888b50bda029c12a824f1b1e190468fc9e111721adc34b8d1e9bdf049c6f6c0fb114937ae2178431084e077c0e888a909e6205a506cd531aca02a2096ca0d057e04b26f4caff0c160aaa6f3c66106490cae10388cc86470cac32d83229bc70b441d240c3818601a232cc6650cb20c925a5ca7d0e4927964f28c60951307540bc49c78d12322a151c013001a271c04182a3169509061208a8894630da41d249e3851a278c1ae814d15fa004c00689c714622d2a5afc2ab054a17b40fe856e946319d457f8b2693c70a8c0bc8013001a271c14682a312f22d7c445439f8426183c51842c98bfa378a151c28d002600344e3830d010601e400c897f11ea15844f186b9032a27541cf82c9059a0a8c2f54b5f851a004c00689c7061a083c5458b5f010600642b089e3059206540544de58c2217fc00c488b8556182c4454de38c1e0062530c04b14c137862dc823107d61a5425f89150b2e166433186d9095d32b66518125195a1cba6efc17302ee02f40434ddd87560e9c18c831305aa2e2c6edc0ed1651271e0aa86bb165a271a6ecc0b10251375e38a87570475370e1c0835c91e31f4c42f88f103aa25fc6e14dd58cee349a6e9c3e51375370e478885f0fa607144f58cc91b8620fa6e8c03113751136329844d0c99373e2518a730b9a36726e1c28906ba05540b68dcf055523c641f88f10fa605e4041807d02e622446e148f1907e0bbc3e9885f12fe01e40ba88f102aa373e30585f91705370e0aa8b830d72370a6e6c07d055d372e36f82bd0db5372602381269b8f02543e04dc587020a541af4aeb8d662baa6e1cc2706be0a5c41549e38d72278a6e0c5f50af936fe14482a49b7b1aec6ddc15506c12bee2f28afa9b73075403a81789b6f081c3a94db58e661d140824db38cc20c4a6d8c5f11b5f13bc3634dad8d42341c4f086c50be213a44a44c7b86320c4c63d8d5a8e9f08140ff8716837f1d3c0df4dab81f60fc26d4c9dd12292a26186855f041e2a226d3c2fd0d2608c41944da58c1617e45df4da382aa05da6d0c2910bf2187c2f54d9f82aa2cf26cec6790af5366e4e88d9987b613444ad4d978d621b226cac60910a9364e1a580610275328e0238ca296a300445a84b5380262d4a592c0111649306e2b08c1a9b2300ec01e85a49b1f119423485a48e6b117c39a4ce7973a339a580c70d16012e0622f8b809aab1a346aa4c5b88be316a641c45f1905239634a88e4988f1a546234ad788be2b5a5d6c4c917592d461a48b5096f3117c5bc4c4f8d22313a610c45f184134760088d1c9b1b17046634d8b916e25225a9c34916a52d2e1868b4a92ef35344bb497d8b8a25f2666c60b199927be34b89ee91230c3c4484b258d762c92587c2e9161d34e62e88d389a6b174469a4d278e06349a6a4c6991a91290e2ab8a4298370c3460d4ac98aae2b221ecc60307b1216604c8858974b133c6ba4955974a25525b6c84916d9342e35c8d0a911b114c446486d807a21b21fac03d07e936260bc817300fa05443df4d779172003c6bb4d8783ee094264fc0470082327a6c2c6690b2a177c30e4d8399d204426c0c0c100d935fe14883649afb11ac2984d7b81f612f45e14449889205a25f3c315062603b45f34c9d846232726bcc3d1041615c26bbc8b90032005c3df4d758cde127a6b9c02501dd34b603b8033053e115a592c15d061e00540058435164a34b41b24c4f989e12ca6b8c66d0af935be123869b18790bce1798ae49adb0dfc6b5c30706752c3e10a8b0e9843140c27f8c20987b171461e4d69879a0ff24a3cd4d128d0fce01e83f29acf343c035827e9acb0c1c121839106752dee2af82410b4516c62d88b7a9ac70f9c2514d6188e206ec2984d5f88e214ba6aec15102ed29562d8854d14a9356e6838c8e9ab311c42024d57879e0f4447e4d558a0626f432f84ae9aa70cfc0cc833a9aa31a8436d4d4f8d6e0e543784d4187ca35026a6c03900760cfa6a5c19313293526121839b0675351e13d802b0501351617480571a8708541414a33861228ca6a0ca051a7f19e42514d3d892e128a69dcbf7096534e602f83df0825))) (q (q (ReplayFast.packedGroup 6 0xbac09c84b7099622544b8840f005a01a209cc0a708c611a4003864f05d620c409c88b50c961c0445c86a10e1a21cc6f8850d0ff60b4422c846715260eac5f889e117c2111c0d58b930e461e8c3e1852109ee133421184db09b2229444a86db095e0fac30d450d88d2118c05380070c96193c286870d099e21cc168846788c6119c1d5819d0a8114364248007014e118c234864f0c9604e4286885f05a20bbc17588730e1e20c41d28729154a32dc45681fd1ae11ca6233846914411b2e084833e8a1b119c2348b17184a1c3a218c65d0b29109e35586fb0d95001e0038426885f02e44a44427916a04e605380a58d621b3a028c0510e521c7a003c8490272116458d878f0a4237c468f88b913c2111c00380a5084e0c640768cad0f0d109e1058205115a173c41840a58d4237c422c842f0862118c23384270846136c64884d9102e2a046e586db06e622940528541161a133c26684af0ff622541f580430c3606d46e340a5833a074c3fd8deb01d604a40108318800f347c45c89e1088e1a844fc85210b5a029418a83190cca0bfc1808b29000e1ecc3de875b0a1a108c26c85f31b961b6c103861b106208dc2e9859715b62252286c7a70d4211642864647965232a438b40a59a3e22e44f084470d4227e432385210b5a029c3ee842f014a027421884271162108c26d8c9109b2205c5408dcb0db61dcc0fe8311054e0abc334807d03da159c3ce85f3019e1c843db47739a3e22e422c83130cca0bfc1808b2914fa001c39c87b30f7a2e2c3b9875b0be6186c5f08571046e0f4c2cb8adb87d62292458c4470d421164458831316521e9c286c7850bb2348c36e86db06e61432458c44708b2229469187870f6a039410188fc8f1f04e458d80a70fba116421780a5013a10c421388a909d213bc27988170f1e198434f86a31bee0c4c18a878510be07f4012873d190e0b4415382af00fa1e740678c2701de0da4487478f827216b44548b1b168a20c42e785c90ba622b445888950a9a35e43c78ada968b04e44548b1b0d8613bc2748459168a22c46c285cd115a356c1038313063226140138b289b0b09546f884590baa15943da8cad9a4622925a2c5ad115211642e085c7115a22546ad820719c235e459483129673081c63d4b1b963616b46c288a908ce11a454286c70d8a2a4c4eb869f0cbe1a943518df711720c4c42f8c37168a0da41b586f90d2e22c44528b39195a0c8411884b310620fac2e98894968b009422c8ab30b522d140f580d10ea5361668f8a93117127e622c8d1f11721a841b789f90dbe1b744f08a93074e176415b844709b22e4c05a89489a4716b42ed85d90bde22b42e685c1112a3114458464788c6119c1688647075606742a24d1f814e118c23384690e02194437a8a3185a228c2656c4590d8a275c32e865f0652165c6c284ad0f8614b4644c1bb0e452d1661b846508b20e9c1d2891503760b4c4588949152217c44564aa184620c8a09cc5ad014e118c2348873027220c42e785c90ba60bd445688b1112a1944381870d0e1222e445488b50d4215345508d7915b52d0e10a8dcc95b711646ad8b2906292a863508a930f1f13a42a6868508b235e46ad8d070d862ca41898669040603543a9413990e6029c23184690272347c454413990e6029c23184690f1e04e445a478f8a421e3c42f868910e616b456d88b90d422a845a187fb168a37b422c83290646328c1ba83771a46327c1818261004a04925a1c78f10be22944398adb11721a842d68689137a0dd417e8329168622c46f088950b9a22b42a68669175b12ac2cb4b43822616b434485c10b8e22b444a86a108b20bf452c829d040e31d4194804500960344691873b01dd2a86439878f10be14842d68adb11721a843448459045208c445885c10b8e22b444a8b4314b2081c63a8aa1114a26f428183210962198c2488d790e712a8652c822d046208a422c804d1a1203ac5ee8721194232b43bf8dab14c11e3e439831b19121fec6f58d8f115222943438df51172140c5508709116a37dc5118d511b962eb407185030b5a1e3c0448047036e0de4297876b01721d3c132478f8a0611646ff81a501f214b4297812709d213bc026889508e6171c3c788b10c2e1e626ffc459141d2eb622c8b77175a283a6fac46708d21c0c6fa4dfd8e121b4209cc709027137ae26188a49b1f118c05384691a3d3226053846308d2322468fc70d02713226053846308d204e459c88a9068e191c3818709117222d445286a1137a0da46448deb0771322628189bd191214b2550c0a708c611a409ccc250ca1029e5508849027222b405386410bda10bc3048da51a3e363a6f8c6871149363e5c488b0984b0bbc42440a782722a8445682550bda1194053846708d2309445c8b89116229dc6c7855f162e093a612c42f109218246f78da495431814424429d840e098209cc849085e18246d28139184a20c46f8885f0c0a22b414e88b10b5e1a142a685ed08b2279c361869f0d4a1a8c2b686c708861e1401483cd0406240c38b80d10b5226ec5504adb8e062b6a6fdc48d094537de23384690d422c5c45c4c25909210bc3048da5106217b46fd8df7184937d61c586f4984b11a4612822708ce217c55983690dea37d26fdc8311bf630963428689184937ee11388490c0a22b421786091b4a17b46fa845908ce) (ReplayFast.packedGroup 6 0x118c1894633826e1a6c3588d950d620fcc36686cf0bda190431986090c0216842a58bb316a620dc41685bb0add2ece4058847036637740fe820716a62ecc5214e419ce2278209bce411cea21544e689e30f7e01f453f8d8902ee04dc7324e758d36161473a8b15939a0c1c4f18a7f162a25c433a86b90d76128c1e283e3001d2c5601c800900761f9c3e68b15068539d6429884b1ce71a8454989e10a063034738c4e909de39be2ec8e669cdb05e435686af1cda292c6fa845307cd33de36785ed0c1218045d98dff157633da440c6b10a3a1b3c2fb8607171e05544404e418d620c1c34d8e711c8239ba738c6b1026e39be0b986cf02aa2dce2fb8b729a2b1a6c68a4e6d8d5e1ab40078e6b80fe05e2734cd5302663932733cdcb0f061b6a732c14d0d360c1c6a6897101520d5c126833a9c8304bc7204e63892a367a4e6c3070212273272ac1791c9704dc720c1cf12ed38863568c4c9bd3157c7204d85805600cc2094b0f802a37a2061ce2101862ad22e1c4010dc6013a061cd85072a030c34385c30ff9196e404865b1049170e34385c31066091c1a48d850d0239845788a330212042c3e68e4b161e212a57bc00f0032395232dc30715ee38a22e1c5c30d0e22f4103865b0625344e23583fc8b87170c6c24c3d842a21524bcc349048e25e461e8d13067d39861a482470671397e2438aa8959b1acc5664e5d8d6e309a72dc3e50436160272cc1db039202a272bc063028932d62e48cb4933f085c4cf4e55802e1fd2729ccd90e3d39460e780a89c9f003c00b80190f8939364fb88ec9c97091c1a48e3f015219ec316886c923f073c48f4e498c96391e065864c9c8b1ad46fa4e438d6e38a2720c24b0b4d38fe6a686f71351268e11f89a280eb086403a80349c7b2cbc6fa4e3b86d238e630a8e3789f61bd202ac055028938d60318e309c67018c0544e31839e05124bcc05b0692091c19c833f1c3e25e409d4e2f80b60502716c2d10c9d2fee2ec8bfa9c5329fc4b84cc780ae00d2061ce2101862ad2436c5ab10da168a061cd850186091c6638e2907e638ae2e486250b4938a631285cb0d0236442d186730e02120c66088f913b602a2713c62b0aba16aa712c91304f1388e30882989c431a1434388be9c3f19ec12385a71a8e344a70ec6151a9d331e3438685198e22fa70dc6b3165d386601f8400998f331c0618681156a091c2e486250b4a168c1f98e178cf2385624f84070945250646986fb128218244284e13848e17142ab8c3d1a82344c33f4e1182aa3802707c44307f938361ca8307068536ae6d583609c17090c0544e099bea15fa703c17302ee063405e81e69b57064c1a14cc78d06232c7038683198e234445b86570cb636aa703c68311ae1ac43418d959b2a1b3a663c6831476030c2e28cc710a9381635d8df49a270c2c6894e03801e005c00c87cc9c03005c0078019003537fe2df85bd113537de239852a9beb0f941f084371be3005c00c83c49bdb246c4284deb802e00646c7c00f0f912ce61f0860f0b05281e1ee83c48187030c6c749b9860e26e2061cb391b0a044c06186870d0a196c5038dea81871a1c380865b018637ae48888bc940f0fcc54888be818713341ed84830b9a106420783f5140e2aa401580c29bd3092c4a34b399672363a6d5c31501d6038c63d8cd91ab5363e34388329673363c6d5865b167224444624de581e2049a59cc6870cae37944518b391179379634388c09b1f363c6c24ddb8d6e36826c7c6870d0a22fc2e1c5c31b1d373600c87aa8b871a1c34288bf0aca170c2ab89d110be195c2e18557126227426d5ccd51b092ee62fb8bb89b430c1c33f4d8f87e62a426c2c6830d0e230a691c629015117862f084369a3f17fc42a4d1d842e2142664c185024d32b615a8c789953089c1b48338849f07c41274c3f8c4a168a612c8190d22207a5ccc495171d2d4e55d882496a30f943e34b47861e006a5a2c53109b21442506cce7074d001e0038a0c825b001c0964b1b800e37a24b7c00712dd2c660038de48593001c164488b800e222a4f1c00713c50a8e00382a29367001c4d94b0d800e34724f4c00713d12c060038cc895ff001c61f49ff800e27fa4fbc00713ed2bce0038b00801f001c0074017800e005a56dc007168d2b560038b5094a7001c5294a9d800e2d4a53ec00716310066003801885bb001c16e4a21800e2a724bcc00712f11bde00386f691eb001c47a49af800e26ba4fcc00715a9220e00388829353001c4d449eb800e2bca4eac00715fd25de0038976934b001c4f5492d800e24b248bc007122d25fe00389a492e3001c4ea48ef800e25fa442c007110902a600380a89173001c47748b58aae18144e848b187c61292456c3cd094900b610a827d005a1292454c0c501960a02452c4df0cfd22562ae86b91b4121ce2e38483081d217e5d9860510a52126296843d0a5d20c630486ce8ff70c1c19f407180e205a23eec77b07d91ede38586cc8f1f038c07587208ee701ac13c4729815e101238cc1eb0e3115460f583288a1b01f40bb446983fa0f342b944678d622e62232c1930671118e6ed831888b31bf436641ef892e0f2209cc55103dd029e0fb824e813b03c425a40078a1a11a423180a7000e193c04e884911521fec16882ef176221ca04ec8490a1a1fec053846308d2001c3278465013a)) (q (ReplayFast.packedGroup 6 0x1a9c35484610c323a9409d819d075214bc42480b91a5d3a961a489b7006e016c03080a9072625ec3d58ea50f993a9e5f58d2b86923a5c6954ea587d6355274cc3eb0801223e1e4888e9a5726dc35886cd137e1b3c05486450c8234aa74bc061039e04ea728c1c31ca13a366b280a89d032a744254e0b95e2382c19c4d2f9a5e0b5a36ac65d0daa165272ac60513aa0aba6c3c30706be0cec631c2c31b0d2fae0458beb18c621fc43b887d16d221f4350887b10e212dc18d811310ea140c5118c0d1b96365430b84ef09d21e643b484d106f23a5c4374d959b9614b42958b93016e2b42631cbeb0116318c46588c7114e20d446486a11a6e3a0425b8835118e1f840898161109a0c1c4f188bb0ea2134444c89cd14fe0fac00d8971096601f433580f11ca934361d283a705aa06fa631cbeb01160c6c63184b71a1a20f446b8823141b06cc2798a4519be39dc5064d0d9b2a12dc268892b022639f474684611a1a22ba746c50317e230d47468b691526278427784e91d42207a746c50310423a6444f4c6397d6022c25b831b0226318c41e8839105e20ec61a86a109a220cc4168503181a0fac30b84b51ce7323c3a180d698c712dc0b0808b0636044c63188b711aa230c2db875109a222841f584af0966298428280d70e8a1ccc169822f074a0af42cc4c6381162fac268892b18c6118445788a31a1b34344494c63822612dc045816109a23a3463188bf1ce6234a631c1610226318c4f08a9317e230d427784e91d42140c4e689e30f9a2c5453f80091d4719ac4b84ea19aa2185c3da8949040e0b5465f826498c72304631889e9d1b2144425884518c7140c7504beb97d621dc43f8829096e022c43d85b710e221d428184d110de0fac68684b5150612bc53086170c32123432f84a3137a0f340c28c6307f905be0e1816e9c9718043674beb97d600e472588cb114e20d4746884d1c531ac47144e4b97d603c404584b71c963a8c45b883d11aa230c4118cdf148a0b5416984d1114239dc1f5871f0a0a12d2751cbeb01e2022c25b8ea3107220cc28184d1194a20b2751c31b01163a8c725cbeb025e392c736c8551b13278c6c44e4b97d6042c44083071cd92fae5f588cb114e20d47258e8d903639fe66f8e7717e239fa725c3071c9621325f5c08b096e2fac45b883d11aa3a3441181b319be39dc1d583a705aa0b4c268871f118622842828e97830a3292746cbeb060e392c42a41f783ee3a325f5c307011612dc74b8ea5107220bc40488330366140c268892b105a2a3c6868c35074e238c424861717d53a9674b808b06363a8e2688e7d096e140c74f837302263a8c0d98a45173a0b545f34ea3896e140c089881f10263a861f58751095d3a7e28189bd1aaa1b8435386a91d2606cc74ec81f1d370fac4094e7d914620640d98cdf148a0e9c73b8e7c9d332a3c5f34e979c962094736c4b71d21392e2688e951c9639b44184e918d622734367860919a217dc748836906c205545b64e919096140c4de8d550dc21a9c3548e93033a05cc748815500313a4e22e83a910923a4c16983eb0f053a460b981551d213a5633588309d270ea4424852f05aa2e1a719c0371c652ac60088151156202a2748c7b11cd62db2747c6010b9a15f20fbc34303ee0d7a746c34306be0b0c1284e8b859a21b2744c3a70366202a743c503118139e643a850319ef091c34d8cf69cd306cc6b5c3a706d235aa67bc1370cbe2a7c3fd4ccb81a21ce209bc503048e1a6c4de86db06d2185419d867b10d9022e0458349048e1a6c18387fb1a9a39a2045c69b096e0c6c089813710e221fc41488770116203c5b48cdf10fa39dc268887510de140c2df8a8f17ce068427588490a5e1e1418386b10d4e30344de8185096212d424683f90cfe277c2ab887897cf337c73b81bd1b961c7a547c1b11abd06f666f86610cbe0c545f384b10e823182045c13710ee21fc41484b710e21a6c18d811302c213441f9887510de140c045852d109214bc238875109621e540c281bd13791e5606b87410e8a1e543998dcb0d421aa427c47518cce124418a8313040a07fc39c41bd90fe1a7c3508cf710f9022e2df850310e206f4045817d19962e4a045c08b15a106f605a804b08e22a3c13284050c2a07f410383cd1aa221e442f8e788117022c6e581bd0cc2197c3a88315062612c4068874e9d0b1ac4741c83110811e8e3d187c309f2108c30d4a8f816a012c1328263040e089c43c85570b55051e35881730d9e05545dc40d9828e036209bc4b7026e232c453883509a22fc45478e819036337c73b8e7f9cf60eac1d38e7d85aa2e2a73dc19f035e1c7a73bc74f08c5337e1808cde951f232c41a88a70226273473b83ab074e0b4416a884d1716278c00d801d00fa2ca418981fd040e2a3a73bc16111962fc444c85bf114e39dc46486a113c22e4c2f681bf05aa012c05b8265080a07f410383cd118a39e62ab85809cef1ac467b4e75919239c64268e658d6220c209bc4d1026d30d61b98c3481af318408080d706292dfe22e8b7e976725c4008863380121f3209bc31b026e18cc25b8bb3116e20f4450882311ae06cc49084f3148a0e9c0c48d6105a628425d9cbb31b2b20ec5b48808976716145f88bb316d206cc4598ddd03fa081c467885f14852ece41086a11526278440c8c0d09d213bc2ec878288c7) (q (ReplayFast.packedGroup 6 0x1db643e8b6910fa1a84438831b022621d428184bb144630346e58d950c2e13bc27487130e3a1e343b6837901122e4c0c2852f096a0fac2394bb380c6022c43a850309762ecc0788eb4837b12ec281865f0d4e1aa40de84b10f0a13c45ff4bb380c620a42c288750976140c4208acb137a0da45d94acb90e2198432f86a70d5212bc1f5886f1bba21e41038b89130a0c5c0138445159537763068d9b8b9a366a5ccc44519f527665ae88308bef022c24f43318366140c25d83ab186a0e9c297884911c62762031c063105e022c098883b10660cb6350850309762a4c27784e91a6e354461a8617129206ec1d582a3817214ba098c6b1094a1b3c24f85f708a22e62031c08b0226018c0788109021604c419683310546377467288190a0612ec3a884b09bbb00e418386b11d6e12ec46f884b1032228c57e89c9036637745cf80a903fa01dc75cc3dd00693ade0788e7d0a063ad62588e9f891a127a151ce9f054612ec750cb1510950a8e58a82a29d3f0c1c04586b106c20d7c0aa8c3d0976237c25283d70d9e179470140638b6e018c74f8bf1186a339440a88210d421b0c549844709d2206428184bb1d4133960d983a707560b545b488b31bba2e2c1028ce51ced3abe54083a70366208274fc06301160c6c0898be71d3e12ec46f8819114606cc6ee81fd040e22f42e68c169d3f1ac44e48585011639f47448bb39d2a2eca744c5030b0a0da41c98e9f137a35543708e330d4e1aa4749819d02792f9e425880b1d12211c28184bb03660dcc5f382d50755018e03189e50976237c42589cd13c61f341ee8d1693cb022c1518d7516290a8e61a8bf10b6e214c423884b0d422a4c3618503088e13a47504063811630f425d89e511be2734252813d07ba0f5c0bc80630f9a0a8c0434c3d860e3a425f5c2d50e3d2ece35881f7860e07da293c6df0a4e0e9a4f2c1cf10961ac44f18bb28c0f342c4bf41338f761872045c60710fe232c0458beb1186235425b84d11142267425b88d509a222841f585b50fd20d240788109021604cc25986630b2e089c4f28c3d1d5d27963f489f704f126761f585b506920c6c089899d104606cc66f83a706d20ce411385970cca198c2aa8315095e12cc076850513c926763f4899c9d67124406884b29d6307ac2cb4eaf8f7e2154756c20f04f20b6c17480a89d571efc54e88549d53042c033834913ee0a0414183350666361424389a89d4f08545e34ea3848609e2303c60710ee022c4638beb06923a8c078810b0266134445d84b70fc222642da83eb0966199c3318597044e27dc7124ea3918e134445d84b7114e0d2412a831b113216d41f589bf1036337c4b685090a1635cc63283a7074a06740d7813b007e100c200843b005229742cb8ce316b707ac5ad4c6586d21b6463283389c830e4c4bd4d7399be0c6418980ed0cc2199417f8d370b2e32a638a8757046d26fe3f0899c8c0f181c4df850310e926fe303808b10f612dc4df80f110ea1344652886e937f181c045887b17d60d2425b887509a221bc2da83eb12db12bc32f86630dbe32a42cb491f80ce1f541a486e11502185443e89b70ba62e044df89f70152247c4b684870c02193a5c0c05b1d2e04ec0e180a8933b0d2474b89b7133a0e4c054460797d6095404584b70226181c2688b8101e200e41838d2f0a06230445f86a115262da4292881907560e9c69b83691ae602ac4d48ea3109535ce283845f11e534be72981611a5e234c6afc6a1152639046a84d2f9a5e12c425a86670cbe124422e83eb0db6227c30b8c8f06260c5439e8d729a5f228c46088970d422a4c6a88d37186a13bc2748617129206ec6af4b818c0e2fac04584b713d6140c5c088c1152614941d38369133927ae12a89eb1ca634bc4698b69103d34be1a489b70636044c7528c3501ae1d0c1a48d2f06d225ec578888f00b604ec0ce8b9d0a5e0eac05c8b8a93d70d2474b89b7133a0da41c980a915021f9a4cec3491d2e26fc705460797d60d24045899d01e20424085812f0266134412a84b70d62181c729845f0a0622fc44b88190b6a06cc66f8a4505a20e9c1b486d915ea2e2c05589eb1392212a57ac46303fa09e4113823f0b2a1f342aa8af49ca7394c457889d103e06cc1d58c35074e2a3c1b888f29ca7191425884b50cbe123c22e8e9d0dbe1b6c69b81b306e6185c1d5852f109210ba322c897103206cc5478c35074e0dc427546078d621b3472586cf02e6182430385f70c8a19040aa800f12d92676268899c93b30dc405c8c5113b225224cecbeb011626747538b818a0613fc22f8349096e22fc44b88190b6a06cc66f83a706d20dc436c8339044e16543328553062a2e04076853109e229724cecbeb0692022c25b8e53115e22741838d2b103e06cc54783ab186a0e9c5c5836906e2118c19e809503fa19b43b2899d19a62332729cbeb1d4e12dc1a489b71ca63a9618d81130022033c56a8107033a02a45ce80ab0a5e21241d3837306e213ac3918b8b0f261d0c2398101194913ae4248b9d1032314439184eb0db6185c3c54e538d620c1c1a481131a5e0da41b9837112f62bc419e866f111e007402d813b033a2e74297884909460f341f280331ca63a9442c81e49d4b095405580c70e5a0a0c392878d0b5a013c74c84729ca7225c40c88bd08e2337c72989849a5f0d2412a86df0dc2) (ReplayFast.packedGroup 6 0x35c01f83df11420174278806311aa2154045811302c21f743f483db03790f7e2db83eb08020f3404584a481af018c43f88cb116e035c1fb83df09e3208c0d983ab074e2b2c64282d319ce1e4438f84f10a0a2a521efc0d700c6235442a808b022605841ef87dd91a2081c4c2875186260c6417f830118b90f7e3f483db07be06f625084970379035e031887f119623542db88b71142131446183eb14c2035c41181b307560e9c56582d30e3e14140c284b481af018c18d88cb116e1fa4045811302c21d4425784b30a0a03c406b813d0e8a070c0e78733056202a2275c69b0b8237a21efc3df067f086c5e341bd93c60f2209bc23f1d59018e031808b026e06f419f82470d3621dc1a48c311ad50cfe123869b0fc20d2402d8061067e0424085801b015233dc519433f8d36345419f830b003506f609b8063011606f43f0834907ea281c46f41bd90ee1f84031834904aa022c0de881b09d61f74084810b07ea274a275c8c7114e226427588ba837b231c3f08349137e22ec1fa84a50212042c1e681bd13a622620dec5b507d638640de44eb99be0c6c2da83eb028e35cc28481bd007e1004201843b005229742c985970c2e32ba0dec14707d616d40de80f1189e1b6461883a6837b31944fd8142826f018c1a481bd026e34ac43e84eb16d2203a275c87b0faa018c1a4808b07ea21d428184bb123e051c084810b13a621ba09bc1bd00c60d2404584eb0d3625b457a869b069225dc078810b026e237c71a8e8c826f04dc123869b11822a4c6b58525136a354430a886c89d706f4031808b19ca13ac25d89e489d7095408989e50a0613ac03389eb01e234ba275c9e50a063abc1b883730692095427580f10216394c25a83f708ba05140ce81e50a5e21240558a4899cb022c6ba80630692022c4b68977021633940308e8c99cb25dc0858349028a073c74649778692050409f8e9700b625dc33e8c19094106f60318349037a3394695c875097639e2672c063011621ec1fa88750692140c25d814710de1f54503c7dd0212042c4e9491f8692140c25d814710de019c0a181cf0386382c1b4891e837b281c67281bc826f140c258865f026d2666123869b0b8a25f44cc4ce580c62bd657a8ce499ef157c7454af589762bd2672c2470d360d24734881895eb140c031834919ed281e0458063037a0d2434d896d048e1a6c1a4849f136a19f44368d5306760b3405480611c61274e03385d313ee27cc57a47dd80ce13aa322c0670bef0f6c2e8841489d70d240a041bd837a19bc2fb4331806e05020dec08b00c60d240de83310c8a25b41fa8067069213ac45f881f0a0612ec0d98307074e14bc1b4846b14660cf42088109140d13ae1fb83490a9a16bc27584bb114620640d983a7060e0da419d89a9044e02ac2cb87dd171513ae2d7854d00ce0d242758503060e35944e98ea50216174c4fb8ea915eb26b44c144eb8692206461a81b3148a0e9c671830706d20cec4d482270156165436c84ea93a7050c19e819d06d20e9a322c0630662019c1a4896d011638d46748e8c8663018c1a4896d0c8a022c74f808b13b2018c46f884b0a0612c40788d2a837b018c1a4896d011606f44e983f515ea2334455881d066222f257ac067069217444d18417082a0f7c4c18c190212050c064897693a7018c1a4896d0c8b19141a48255060e140c46f8e5301e20cf41b48d5512123a72322c349112e22fc451881911be16d452281b319be0b441d38645060e0da436c89a9067a02ac030810915ea2e2a0dec063069225b404581bd060e359435889d31c6a02a24b6c03900761fea1abc109028106f60318349162a22f4466889b0a0612ec0a3c5b507d602744b6412d891a12ba031c06310ee051c4648835114e39fc40d812d1099051e0318877106a229c73f881b19ca2132031c35700c620a40a3880f037a357e5b4887c837b21c418d811310ea140c25d8b1510f2081c56581bd06252c563588e4a837b06f43b5866713ba372c1bc8641830a12c20a3c87b0d36022c0a38b151081051e183869b0faa1ac425281470d9e274c366849f039e1144054849516de09343208cce86af0d5c03188330a0639cc6af883a9ce70d5c0458130987b05844f2435786ae06cc61e84bb173a39fa61ec8a31cfd0d5e18d811306ae140c25d8c3d102a377471488209bbb39944054c3d86ae018c61e8113063639cc6ee869b1629377618d8113186a12ec2818853108e1a844f08ddd1aa139ce25d8503115e234c714c6a113c2354461a8ddd8ea2176473984b0987b12ec61e43579032018c0458357117e1a6c7504bff99c215c20b7c14d02dd0d5e3588bff0b7a392c45e406380c621dc41a88a71cfe206c426812d19ca2322096c3070fc227842f68a7f12e219ac35c86bb1c02020c0bb817906b60d5c09682aa99cb1f847144acb99be39da3b6c84911c62522293c2070f69018e293876d0a4e20a403188750976140c2c286b110822b2c36f83691d2a361a5d9c3db0b9a103a293c0631766149c419883b105e0cb24f2c8c116d22062293c5271cfa339441088150659149e04589e50976237c4608e350d42149c1b4884b15e22d744b84bb3811604c404585b7176612ec5ffc6b1094a392c36783cd117a2f9e2f68c709767018c183808b1d2239f4358831b02262f9c4e48eb71d122d32031c0631766))))) (q (q (q (ReplayFast.packedGroup 6 0x1d3606787be8e330bf418a8c37196e1b143638d0708c61a942f887188e571ca441e82fd119622dc59d83150e9a13cc4118c37196e118c1b488550e561e5633a86bb0d7227023a6c8b7150a30dc65b86c50d3e1a9442a846306d20dac39588230366337c03983aa8e57278c61387bf067f016c1f2833e88c700942d480d108c51ca63958729154a2342395c8cb022613a427784f305fa0c546428c8b186e32dc1b581ff040a362c39c86a301aa19a42ed86c28e53232c17e88b7150a32146458c37196e0dac36381fd03fe081438f85ed0e2e034419482311486235238cc799190e0dac1d18a490e5d16360258ca088c70e941d38ab3016a0acc38c444187562b2c5f5435781ae04c6732885481af035c43b805d0262218a0b4c6a106de05a42d484a9150105a617e836f0cd232642c686dc826f07f465b413185fa0dbc45d85a9193203f407f8315074a0e9c65b8025056602d45ad40d780ba035c42b8131026e21f435087d510e2044c1ab88750a0612ec5b4880f144636541b484ef09d22d74252816907ba21044f18c27078905a643e84bb14460ddc1b486a10a06372c6068b69101e21bc1f9816910f62104120844086af21f435087d510e2044c25b84d116d221d443783f3101e140c6ca8a231aa2372c27784e906d20ddc0b4884113c60d5c251844190f6185443883cd088221e42dd832d08de2524394852e88830f942e28557102216843358c2686af125c24d83c900b63a9a196c5bb13bd05a62da83eb096a12bc1908bf6826f3a1406bc13700ba05a408980d682d3217443488610d422a4c281832d09de13a46068e6f13c104de09b8169097626fa06bc36f05fa0c5464c8c23121232dc06880d682d326fc281836f193228ac3ca88e71aaa1b840dd859106ad059e397871f19ae118a039c53101721ccc396874d0e5605240b3816901da11040394a4f8b5e293a524c0b90a6128ae230845f0dc1289e10b8d7093f70b6c6df4131826221dc41a805d13f6218a25cc4b90b720fac65e422d861e2042098c131045a203c6af81311d0908b602e81311052215c1168a270e1e21d42528a4907b62b0a513c49f0cea12545dc86ce93b3278c33e8675092a125c1e4835f11620a4400749d38d6219f424a849712da0a443678611102d25b61af89d306c92366497882a8f2b12ec281836f181e198432f86a70d520c9447384af0dc214bc15d859108df186c3c187c308de1c8a09bc05d12d904c6116805d0262289c4fd811310ba21a424f886111b232145b4848d0a061e52098c22d026208b45158b15094a27641e6884f10962d4c2de8503026d28ae02e89d9107d274e0ca815e920f0c3c48348c9861e05446bf8016910308c458e47dd85660adc60f8324845b017425b8881045a218c41a8877103622ec1b787dd15ea274c2848e7111921a844f086dd15260e942238bfa93a7218c1b787dd11ca277437080ff064a0d5e15d8356845b220411689d3101d281e1188a5493a72da41d4ce8510f908b62688881096e017411689d3105e209c419882d0a060dbc0d98c0f0cc20c9447383a9151e21241598c5093a7017444084d1045a12dc51589d3140e30f2515c1b310c2140c490896d10d108b625b880d10122064409836f0a0628ac1164af585aa06bc1d449eb834e3222440c05d1102218c41a89fb10ed2206268805d1102215c414887513d61c3c524c86f10fa140c6a882fd1bc221ec4208a7f14922b0e5528878949318542ab86050b82192c2bd844b091527ae742888180ba22044f58a27904e20cc41d8503182127ae0b089ea845b239c4de8d5513ba1b8435386a9045a0c924f5c9fb13d5281e25b836f0a06303c32f86a70d521f7464c88e7095e1b84116c22d06ae06ec74949fb86de322a4f5c4b70226217443088690a0638a23caca9309de12c461a87949103274c44081c313cb05340b949d380ba13444b689bf162a140c4e9869f181d274e41886cf16a6213c2f68c0f1bfe289a4e0cdf5094526fe732884a933b25dc50484a3002e006421b800f079125de01883e692db1ac4418883e923f111c2b9486d82aa05ca3f0c5a70b4207c460447dd846216dc6d48aa10cb22b0a151c0b5054513c630a82270b490d5e60786e10d4e11845b841378ae21974607408b8cd21b5c2ca406382a2309c33a80e080bb018c02e834910fe232c1ab88230366022c34d824707560b441d383691cc228cc19d81090f7e0bec02d8e248117018c43f808b00ba0d5c46584f107ea019c1a487e902820514674810903ca032420883dd10aa04dc3df44f191aa228446184c507d626740788e9f09650d5e031887f011601743f483570d3625dc084810b10aa13c402d82410f7d13c61a487e91c990d5e0b088cb06921fa446a88c3167613c445080671c6a0d5c0a28ce90152067412183ab05a209e442a820f042a1efa278c1130b6a0fac4ce80f10966199c3318491062a0c4c2cb80d7804a07ac39c405d80c620f443f805d09e2035c41144f1919606cc59d83ab10aa0e9c5658ce709e6235c30489c10d9d035e031808b01ae0fdc63688d109d716f41efc20719c20c4c18c85710ade0bfc18080271731035e045806302c2044c45083f30b7e035c468820703df338418983191af206f617f83010e71035e3f484eb094a127c1f281ee80bb018c43f88cb107a22dc46a8b3b1186) (ReplayFast.packedGroup 6 0x27c2607c1b9099214b40c48b9d0a621b1c362843f0d462522217c1b9099213cc5d882b519221b1c3628c670a622e7421f86a3031210ba54dc1610372132435e8683108e1ac43678b7309ae12540aa8d9f09f614b442484f90f421c743538c0f0dbe20fc1b48a9a9dcf095455a4e458b9229da6c1cd8302810cc601c83309c37128c70d8e450cfd3b963e485af0f893b8e2648802989b06340874beb813e2fac1e245638d66313226fc51b09be10d42b14ee183ba396402e4edf8d0e0fac2da85969dbb081c132417f82fe332276dc4430ad9371e2308dc70c392f161b68bc482370e9c08d85a886cf035433441f9802a07e44a583669db33afc4bf4ab5956a211c41f884b05fa03ec261831501d632ac1948cb706d60db40f58c79036a049c1d583a7016232c273bc65f0d4a143c25849958d321adc73b8994982b180c32a42999372064c60a829913293b5e1238a470cf6169a74ece9d10313b5610a807d13f600241f18057137605e442c80a89da7085403e8b43199a368c2fc800e89330c3c24c4ed189f60a8a75cc21500fa3ae2767c67d092a357a75cc05f1d713b362e9821707b62b8a765c2170c0a173c4d389050b060f940354ec981e213ec25a4e319bea38c2715c2471c553a7674e84b49d8f084413d4ec58cde128a761c7850d4a323a66cc20b19b13b060fe88309d7f05dc05e817293ef27dc17580110012004c3d84c5f98be15ba75ecd2d1061015e02b821500693aee26e851e9d6f0acc1d24a35890e28d2691c6990dee348a757c90310c5326e34a8c9a9d5b103432a4ea98fca25c44284ea78e3e38944794ea58d6e1bbc379862911ea22e44864ea1872a0cea746c361029a0d7c14480a91b7a25dc4ea84811d193a561a9833c8ac7158c33f4d5f886e005c6af4e6f9cde04a2749c19709c2146a748c6250df13a36696890a9d1706243204bab82fe2eaa744cdbd001d39f645189489a471c0437986f10a2e348a4a5c4e1129539e60098293015118ce31988b89cef179c37842858be21b1a09cc285027137666ec83aa9ce7341c4274b9197221a844594e718e0e2f4211ec23d03f535fe35c8d7e9cdf02c44794e6980fa0ab2303c17702e6020c03c86069cc3278c41f4e538ad22782725c01100121fd25cbcb910f322e5c7334bff840e2ffa49ec325064e08d41198a5a897b12f449e4c478a06311a71fc85113c623243e44d31909234c4297406987b6105420780c500d200ac60b468f87ae11e43474bfb93c22a4c22384d917f538d622387869c6712242a04b2f8d722cba23ac72d0f1a11d2718c6030af538a635d867e9c4f17642a98592993703ec64d4e2598fa1d3c0718b129c3f088401984a29937326c52b4e19891e12c2709c4d91c1b123c2574bc188fa1a3e3058bc089e303ec34784f1064537062ac8dc09c0f0b0c1f38451055137de1f284a4835f0b540d74de98aae1704521857b195e378601983c49bb719d46e6c6b90d7637d424e458d808a16326d4c6670625336e18983cd19b5369624f8d95894a12546fa4d93860e2bbc6de8af696332c643674d8b89ea1b126b9c5b50b5e226a6b5c5f10ad9307e34d8247068517a62f481f90ac51a3e3478c1f14ad357e0078019173d35367198410933f17144cf41bf874e0e9405a81be994f12f465349798d3625e2003c307000d220634988809a5f1a646974b0f8d362c3a5ebc70915fd01ce15a80728f272f5c3c9476d973a1db2237c46108dd12e634884b8994f03e465341698d1a05a25c0c69b1c2525e62e28978800f35340034b3b80122cea36ac0091701195e32b86d4910316cc4404a078d2a281a6aac0131d59018e18780629a5f0d2471f4b0f86122c3a695c6711c3d01d602b80749a1b030c5344beb86162faa624c4d1189129563488a5499ef1a646ed48b58b8222d2672c1db1b250e7e2ad839e95c31c3457045a9818616a266bc6991c1926e634c89b8959b1a5c5664cbd8d2e389a657c69b1bd1217e2b2885e92ef18246d242c388a625da053c2c3014d32663308314933f155c4cf4c8b80c209e2644c301062906be0d783aa97ef308c1d3890317ee32da551c5c5154531964fd88b897e32fc436f4b8d971a049a5b5c1a316d5317600b800f1b9930c630886d09823357404188c8837f06040df4bcd83462f32604c04d04c5232646486b9002d2fde0be846297e32fc41d381811a192b962e989f715ca090c13d4beb821a052c0704ae58ba627dc57280a8978f01840a24bb98d421b725bcc5ed13cd2dc6058840292bf174c4af4a478d36291a5b5c1b50e5d12660a88e071aba03840418675093223225adc5dd0f052cee10d8e5495eb181432a4ac3809a16fc1324ab38bde1b021f8c3ff080a16d41f84a8f858e18ba524cb6b0c221fba515c6bb02aa2cb41b047938e462de43c98df693830ae42ca49bf8c2a193a48fccbf024d124e59484930cd120c64b882f112151cae113803f04f91c9e38a872700a51ca6058802118f11c6635888310fdd0d5e35484ff0dbd035e221891e80bb035c43f805d10d60d5c46b88cb0e521cac468871909e613bc2748b3b104620f417e88b702260c5461b8cb71a0e07f4105820308c6215464387990e720dac1688cb10eae1e9406780d501a20a8c19489e30a22089c11c87bf0966016c1f5827d0ba6228238cc72b11a2232c45b8b3b0e31)) (q (ReplayFast.packedGroup 6 0xd240558099117e26e45198c5b01e2248425888d3091a1bec5dd84df0de5244e18a82ff063206e40918129074e0eac0c280b1004232b2039c073018622bc77b407391aa335461b8913103e291448488af11a6207c0d980731c7f12ec45f407389e6337c648807292270bf4489880317620c4c16881fd10a228ac6d18f2692270bf44288a2b12263ca2515c8510fca01f403c80831c7e23d45154f298fca368c0b789d51e4f0abc30585f91bd53c961138b0693a317344e84f238d4a13a43604aa7944622fa324c3bf160218a432686510dea13ec2358649154e14ba6e4c503117d30c661888509afb120c2668bb2921b24344774929969221420d4c1a91b91221617a88850e0624a450983c1015206746be89da986330c436686af0d5a37aa78fc6a11e3d3c861c189a49e3f0e1446a4f1d85ca0eea78cc2ef10a13b8e1e183bd071225ba703c3bb077a0b9448b4c8b9cca2142217c42f12112ae61a48309047e322c6974a4b93c628ee5f78a870f911b9651d88c700ba3b8a225c6b111a619d452584a3085a10ac68e88cd1e1620e43f283cd08a2112c6f883e3113a16ec4288cdd05d607f432a864f1c0e1b945474a4b9a3a233478588390d3e16b436185ed10a20bac52583cd08a62ae466e4d1d9e1620e434f86731c0a1b0c2f68d1d0b013c3635d86b91bd53c2e3ca8ed89dd31ecc2f94ed9919a16f433a8c6998d22ffa756c3db1a2d39be2fa8603001d363e1648bca9803278c1ca830715de39746de8d8e865723342de88af065632dc433885118ea2ffc40f83cd1802128c33a8ea88aa3030c17e89031e1a04542a84729835603a4520831507560dcc1b882ff06321ca40944e1d915e387440f80e9035629041b983711cd20eac73f8e6e9c3b38745fd4e69898622fa70ec36f10ce148454989e11c3a38ee1b78867115e31f45c580ab0f2a3aa270ec4470bda05842b281fd1c3a1e7c3d98e1f89ee108e21185f29c3b1f94712883910a2173c5678e0510611e8e1b8837305e2030c4578be70f46231c73888d30d4227845498d070be21e1c26c86db0c361ef46d6ccd918f91e8e45787a3117d31ee3508d5b19b231ea5f3c0e9035637640b347a38186140c61a81b9121e0eac42484bd06e20a8c7748dad0e46059c3d148b98d0a16d41f58e3a911306dc023853101720992205c49f0946102c75647378e6e08c46da46598b7e1a1c11883eb09723b7c54185990a0a19942aa85530cb20ca415e80fd1e31158e34b85628403210445c820111112d9e1878b66911321e406189e31112086c408830f02a2125c24c89cd01c2017442b80f11cba2f061b485a89113278c3ea8f1d0f2a22241f2889110222d9e0a88ed8917322e44204a6387b6298a45cc20110f218143ea8f1d18021e540e388b913aa0a24155807d02da22444bf4889894619e424a8f0b0b010bc60718c8884771a6470e420190fa21045f387f31e3a21044f187d50402224440881511aba35fc75f897f01061aec5b74201833a16f4103884104aa01f40bb818b047615bc2b9865d079a1b0425284b7040108ee0aa807d0faa17b44ea888b055e0a2444480a9090234b2100c2070b7a210403e817702aa007468480d705e208044f385730e2a33ec3ab804d1586098409382b316ce08ea178c2070b7a210443886bf06262ffc5528b29079a215c6ad82f1178221da5f3c0c30b7a21044f187d51e3a074c728805d072e0a2435b8e5d06ba0d7c40881550cfa278c2b282551376387c1e683e317ce39a278ec9e302f205cc03e8151102130060eb8c009e37136c3344e6993c623244448e691021340e36386c50d4632446814d2b8b9234ac5234f1994c22524397846d0e2a01142014f1787860eec0ed88ee9e2b19a46bc8d6b8922123c60e8d571ad53c4e0aa81770c0e01f4596410386520c940c281029be30f741eb8df09a3f252c1ae44598d62116468f4f0f844e37ca68fc6b10d9e133424f867d094a1ac41eb8d1f1e1d3c4621b8019001e005c1e283c909393c3e4b5849f0cde357a786c02518f13c2e30785fd16dd3c263128d4e86b7020c0bb835b029a2c6a783c4fb19493c160748d7a9e0707f44b282829e032e642b84c098b723022769c84112ca3b4a77fc2311542220419482bd193d38ee07d8c9b189e38ec25a4ed393c61264769881085e31f545b788890d7217e415582f112e1381635c8e049dfb095c1944ab38d462aca77dc4870ca52fee350868315021b745fd83a49d77120c38389590a7e064475d4bf786de1a0c3fc8bf69df3140c25a47198e32201277bc36f17ed1196232898c9d431a647504e278d861b142238e270f693bd64f1808300f201f4477888f11223bce6de8ada93671c244d94ef18d8e13bc3c24ed591de2bea6e1c29114fa0aaa6d7cb010512370a573cd3f0b010d9e0c58178855b1ffc1d087f90fde0ab433089d71ab613cc59487eb003a278c24c87f4855b1fbc68385650ff20c4c18a81fd040e082c573820306ce1a7c35286a1100e0ab447e87531b5d0ab63fc80cf01ca1fac4f187f51daa01f46d1800f05222c8c15682a50fe217b41688daf190d0d9e6ad86c30e2e159c1b34c3f8d2e30fa777c49511b53bb630785fd002d36ce6d986c29dd712c425780ff16fd3ba636d86e1056a31426aac23f1aa92bd62e78af49b3f1a643788677013a0d0a4f8c6990b92) (ReplayFast.packedGroup 6 0x231c2678df7125e1f2214cc19b0056231c3f28f0d05320d8c3c084cf10062354373836f10ce0c1c4e48aef06c224b46f5815b1c6602a2401c02b0e02231a3c0c3690056231c38086e799160eb446943638532322c469836306d21b9c1d64363853200ac4638535103e137424f4299833600ac46384cf05321e04401888506c5200e0cd802b118e133c401888583ba15223c0c2990056231c64588d30fca12243c083638056231c3f2881f12c213841b180a8903f37ac56d82911a3d0a66786819b0056231c26782990a86066c01588c7099e1f94496828918760d7a14cc02b118e066c26782991007322c46987e50f030da447a83ad97f6235214cc1dd0f01066e0cd8c8b11a5066e4578803033621ec1d6881f0532233445f80e90186130c49d831514820ad43338e8b17cd0a6640183ad103e03a40cd887b05320d3c1a98c9912610eb6428802b118e0a640cd834f06a60bac5258c3103ae182c7868ea8833700ac463819b03b2207c1d6886705fa29bc40143ad8056231c0cd82990fca245c1a288391e162724428438185ea0efa0cdc19b005624a4463419b8056231c38689590fca243445f838105320eb41b48803145600ac463870d0fca066c28f843514c602a42448ae10ca632ac4338345110a1752531c2cd0c5d28ae1c2802b118e200c3f28a2b033a07840ec881f01d222fc261812301f61adc6918866945700ac46387e515e50a6614c88390056231c6458b5917d221ec4698c01103e200c70e88d50e02030c3f28a2b196e0c4c433866714c61a644dc88bf126634947524a2b8fca07f44288a2b1caa0d9e1b381769803200c07481ab06320eac12e8e6902512fa601588c710061f943868be9103e03a4481886706fe381a5f4c02b118e1c3442882ef18012d6601588c70532322c469832b10710a6601588c71916234c5f4887b04aa200c5ac88cd1c3a235438083f51afa3b2c55a8307072a1a646a48a3305312d6664588d30056231c40187e516b2198435088d5062a03a440f8313145621440fe8c6514952d6664588d3100622bc5ac85ed10a20bac618881f18b303a42f785f105e20c5418c82ff041623f42768a8498631f944f18a4b16861f246ae8b6701063c325accc8b0d86234a498c8030056231c3f28d1d0b9e387446a8d2305ee24c45ac4be997d200ac46387e510a20b9c1e183bb03c223ba600c1d907852fa6015870d118d2eee35882dd1392396257fc0af08052af61a98351154f0dfc183835e949b08544fd4a3b98b228224fcce59025e25d23d1c4d10c89137e033834b050501ce66c8784805722bc3f2807310f6137c3d18839040e27e438488d318ea214440f82ef13c600ac2f68601147500ae039887b13f2137c3d18839040e00ac44e85bd01861c24469870311aa1a84638856f1e460f3c2a78dc91ccd00ae26f87a31072081c039887b13f21c2446988af18ea207c42887e5005617e43058deb02aa36bc0b9402b89be1e8c41c807310f627e410388af0e12234c63a881f10a2278c17785651db21f94300802b1d5223bc1dc8a4d06a100ae601822100562af2526c07310f627e438488d30f4620e426f88510fca081c4578c75103e13442b28ed90e06235445f8a2306d22bf461389d918921f224fcc07310f629346f6807310f61f944fc8a4d110623541b48bd1154e234a526c7e500e621ec4fc8aff03a207545264aff94f6075458088ef1e3929ee1de8f21078529364fc87a306a21e8c41c84df0aca3b6475449f993f201cc78c887a93f3207c26f87a31072081c039887b0fca27e46948f1710ce200c17e8a4c93f329ec3d1883909be01cc43d8d0110060d1c55288668f4701cc3d189f9103d1e8e3f2807310f60bd43d18a1315fe200a4fcc9f910a12bfe6808a7b9862234a509c34b1e2d1e8e03988510f46207c4fcc87b05ea1f9452586011b5e182c2fc81551bd525061a282f50e062c7c34c8a131cb23754697478380b634ca324c23f1d8d18065808daf051205b415544df89be207c466807310f61804469864903a2250446a8783117d25063f288828f071a844de8c0d15260af427784e917d21e0a324c8cd0c92221630288508c9301cc43d88cd09be207c30088d31006132432484e909de22bc44288d50d4227843da85d9181a22fa249c0c30925221640f807310f60e14039887b0fca2214428464980e621ec3f28a930d8a1b1c46a8f1f0bda1c0c4fc8648910b1c0c17786488c0318046fe44df919a137c44e85cd0f4622144018d0115fe234a442c4df1d5a2272372c4d1182d137e3d186e51072173c26284df00e621ec3f28b6909e6340446a8803069622123d1c07310f61c2438188d316d22352372c07310f622bc2628acb0dca0c4c0fe885105de26cc4698b6909e629c43638c9111aa1a8c3c28aab087e29ea372c66114e2137e61c88d280e70e8429080c309be1b4c02e86e51006243c3d188cd00e62c54469407389be14841d086d30dca030c02e8803121e1e8c46688af0e52207c03988670fca278468e85ed1c763b0442844df80e622bc46a8e3f09be200c48980e9103e235443383a10a421adc3f288511d5228ac24c8c0113c6026458d860b09023af43e444df80e6219c26f87e51c86214226fc81f148a242415a81b31c7e01cc26f88391596339c279894089bf1adc433830706d21a6429080c31a5e))) (q (q (ReplayFast.packedGroup 6 0x1c9a22ac1b7123d10364f380290ad9102603887e5075b18946c8840d09450cb61fb829901f6140c6238ef909620dd41bb86670cbe0ca460685910c2a1f945bf8d911946172c3e740d9853203ec01d86730cd61a7c35b87e9181a140c77c861509621024333802b0b220ca2043c1b9158d01c63ef80870532104400980711c960024008801b01f603640dc84bd024e14b429884fd01660a64009800900221efc655836b181e33543f340d9802601c4725829901f6021c34484110012004400d82fd19560ca415c832d075a00ac1198f0501b2124422a8189034a14b222ac7db158e0dec0db876b0246049c00f871681b30a6407d82fd065208c43e7823319560ae401e803711d212c41f5850509fa1f6406c85f70fc60fe60758c2a875b004c0048011003601c47258087065a1efc3128697007a00ec4da85aa865b0a643448411195603ec17e83290572140c77c8377097a14ac25881b70cbe123c60686150b221f942378b7f1b220fe419685c10fc507961f5802a810f004c0388e4b16ba07946ba808683cb1f7c04bccab0531021e4b580130012004400d80711c9610443ef81e5012e11dc1d6847f02f21b3c22a84370bfe021a23fc0130012004407487c6875b004c004801100360a640388e4b0d1210443ef80fb013e146c23b83690fce13cc1d687c7102212941b787bf0df218840bc8453086d11de14c8689002601c47258411013e1f7c07d809703ce027c28d83690fbe004c0048011075a006a1dac70917a10eb600980090022127c24684b10a061efc198c7030de5079614c868901f6048c2928eb480e3004c004801100360a643448037007201c43f4805d03ca1f1c0e8813c83cb00dc01c8b690fce0cc409e83b517a1052605285ff075901c601b8039027a0674198829908220bf43ef80130012004400d809f012e1f6c18981fd08ee1f1c0f28cdf11c60d2c1d987cf154a2b2c3f187b10e96273c3f3892109e62b7c28281490bda01c223bc29905fa0c4c0fe8037007204f40ce833108ee004c0048011063600ec0e88811069a0eac1d382d106d209f424f86b70cde1bcc31b86f888ef027c4b5851a88b30344258441180260024008847f0026002400884111681112e0af84e3093d104620887e7096e0a6401e80370fb6004c00480390022112c12a813d03a61f7c3e384bf06c61f6432287e28897112c14c84b706360d34198444b896e00dc01c8968882310443ec84bf0fbd104634084b708221f8c22c844b0b7a1f3a208c4b7007a00dc1ed88db0822125423b85fb086d116634084b708b21f9405285ed0d1e0f341eb856d0a96127c01e803b0cde12542f085aa8d1f00f44394459896e1164369854d014a17b42b683cd1d761272340c0130012004423fc01b09761f7a225c03d006e257a1d6c611086d0cbe24a843685331f4c14c832f08961f9a197c0390076335c3f4801300220024183834306fe204434183690ff61f6c350832f022601741a485210f9e39fc5f8432f807200ec66b87e900260044004830706860dfc40887df06d21a043e38bfb007200ec66b87e9060e0d0c1b486a10d061b7430b86df0a1226f43ed8161152638d44f042998fa600e401d8cd70fd2004c00480110d361f7c14c836906fe0cbc408844b0fce0eb4511801a875b1f9c01580130012004423f87c7075a1a060098a411c9511fe0b085210d421f7c34087db15261b7c36e89e10a12185c71a43ad899e0cc214cc7d30fbe1a6c01586810cd619bc01c803b19ae1fa4009800900222bc414c83ad08fe0d143e7868f0f8e03a437387b70fcd1b9e2db87db15262c4c18a8c9109ea199424f8785099a185c62287d88d1f027c14c87d308fe00e401d8cd71656147c0ec869b00562bc41a287cf0b6e1f7c1d684c30d1e1f643868bb48d1f07641f5804d080611ac386854488ff1f7c1d68af10d3600ac340866b007200ec66b87e9060e004c00880091022130c08987db06a611fc39487c688ff130c290803d006e058423f87e713c22a4c223868f0fb213344af468f8fb616d41f58e130f0e154c5fc447f8142004c367835f1b7a2bec7118436875b2e943e542998fa62bc434080390076335c14c87cb068e017214cc66f093e044c3e987df00260024008801b007200ec66b87e90d3600ac34084d507ee0a641d6844b9cca1f421d6c0130022002440881b90a0612ec3ed87e71aa212f429788490c2e13a45c382a317610a663e987df007200ec66b87e90a0612ec33580130012004414c87e718ce1f1c11287b10d1e270a14cc66b03371c2436640d9807200ec009800900221efc66b87d306f61dac3b487170e92038c07980d88057030c2258839033600ac463829910f6077c38689b112560eb42a184fb113a27f424484a5079a2ffc4668df7093e01b445f848d027a12fc54f444b833600ac463829910f6077c38683ad13fa12243f2834b05ea23bc1e043ad833600ac26788c68533214414c802b118e066c0e98a4a86c7341c6488903196e03b40728d03040613d447e429985322142195c6b70de21bcc19585e706be0d74187894a86570054186894b06c10a6664588d3033600ac46387e505320cac1b484cf075a23d40ee847f16a90cae64588d3033600ac46387e5099e112c57e836311621f24083830f06be0d8414480db065624b4054813d00c220e21b1c19b0056) (ReplayFast.packedGroup 6 0x23d244ec009135d220e0048882912b00244d4488f80122752442c009134921ee004897e90e700244b84867801223ba054c0090151214627986c690730f8c22b481f9cc22032401c8570ff723c440647e98a0e2e4c29647e781d22f0a3f2cd0705e2275c36286c706260fe435282031b6d1f8e004888e81b310dc1f3824701b11f8671b8d9e8fbf18a41c686f48b0b161454745e98b0a17a2015cf0900551f6e722802a8fb32a8c01545638ac600aa3ebcd2b00551f564f8802a8fa730fc01547d19dae00aa3e7ce2b00551f2e2c28e9c8f9333ac01547b7940200aa278c4f100551e9660f802a8f0337a4015476996f600aa3a5ca4700551d266b7802a8e4f267c01546e78b0a361a34ec999005507de2c281f68d371f8401546979a2a00aa347ce2100551a06587802a8c8b397c015463d996a00aa319ce4d005518be2c28c248c5b2b34015462b970200aa313ccaf005518964bc802a8c3f161463145ff916a00aa2fdc89500550906120802a8bef25f401545e199ea00aa2eacd8d0055172e4f4802a8b9327bc01545c7934200aa2e2cc5700551706667802a8b57290c01545a7932e00aa2d2ccc10055168e548802a8b4327fc015459f959200aa2cecad30055163e5f6802a8b131614495455f953200aa2aecaa90055155e53b802a849b09340154245848a00aa125c24b00551546313802a89fb167c01544a78c5a00aa23fc62b005511de30f802a88cf157c0154247848e00aa225c697005510de2e4802a8823171401544098b9600aa1fac5850ba90f9e34d802a875b171c015432f8b0a1f5a128c58504a1094e2c28252865b16ac01542998b4a00aa0f2c5a3005503662d3802a81431684015409f8c4a00aa04bc59d005501c62ae802a80a7155c015403d8b0a0fd201dc5850c5d00e6476802a806f170401540138b0a1a72008c369077500260048039012e004c00882990d120794029800905fa0c4c0fe83a10636028401d8037033a074c1d58e4b069e0b44319827901f63bf43e7403983ca0a6434487db00723bdc3f440398fbe00f401d8cbd00561b4c00481e505321a2420882fd00a6148400989910fce0c541898039004a123406c8e4b195603ec1788bc5065212cc11985910b121c5403887a51ced00e600481e505320bf402987db00260c4c01c80d91c9632ac5e281b506d6154201cc29905fa0c4c0fe800903ca0e8402983ab05a20a6418d803b006e004c06c849f1c960d3c26682790fb232743e7400983ca0a6434482fd00a600dc3ed8013001200e400887c7062a3bdc07487bf0f96133c09e819d074e0da404f86b718760d8218ec3bf077a0b9c1a841e58fa20a64009805305fa0c5400480110faa07943e380d91c961f7c655836903b22d2206cc4cf01b1079601b803901d21f2c2678968829305f41d340d9806e00e44e2409f813e00442254071924a0c742c7866880a703643f3807100a613443e88009029210ac504846707cd036606c82990d12104417e807100a61f7c26887d90226004c004801100360c6c04f803d006e1f6c18a8313004a07943e381d113960d2c3e78659154a07fc3f287e30e72035406884b10a062a443df41e585320bf418981fd01b201c402987df09a21f6400980090022006c01d84f30d8a19743d881e503fe07ac10187cf1dbe1f8c1a582e7144a1f920f2c29908220bf41898315004a324466f84f30d8e1b143518013001200445b487bf007a1f6c3a98659154a07943f240d980a60a64344805d00260044004841100e21f7c26887d900361f6c06c87cf0cb21f9414c803d154a079654887e281b3004c00480110036104414c868900e2014c3ef881111ce0bf426887d902261f6c12a83150626118c0fe802506d603641d58a4503761cbc38f873b0eb203bc00280d11d660ca41f5823881b3095414c803b006e1f6c1688cb104fa11c405885ad080617240f2409782f205cc0aa843701061f42029c0530fbd021e0268b0a80a7004c004801105321a24208801b1c9601c426a832d01f6014c25880d9024e06dc282829901f61a2404b832f010e0ca2197c2fd0531036600982991c9632ac00980090022006c14c86890822392c07d807109aa014c25884fb01b20cb43df8369065e1f9434b8e90865f004c004801100360a6434484111c9603ec03884d500a612c428284fb11d2036419687bf0fb60eb419787e31dfe11fc53487cf0a9a0da41fb82990fb60ae418e89270cd206dc05985310ba610241e6856d0bda1afc21387e6881300f401b84131d8a1bcc31e86f8865f004c72582990d12104407d807109aa0024008801b065a014c47483ad096213ec06c803d006e0f6c20482310f9e17442098dcf094617d423c832e88130f6c1b48013001200443df8299124a185476286f8875b0a64344858914d1014e14c86890822004c004801100360cb43df83f701f61234333849114ae0ca42048505094e014c0db8123024e007c0598531075a00ac11984771dca12f61ed84a288ef198c24687db189e128c1e683db0fc6277c2b6844718390eb61d6807080a70ae414c84110fb61cb439280870246049c00f8ca100a5021e3ed82b9010d102614c86890822199c52b80fb06520ae4248848d00260024008801b065a1efc1fb8409046208cc22a847716ae11fc075812488ff0a6400f802111fd11de5d5817f003e)) (q (ReplayFast.packedGroup 6 0x156c0fe821b0036366413282ef0caa121c23c886713863802132c7ff109a126418c80e9103508ee4c78899118a15340e488350b661a141fa8207171217b411d826505a2193430a859307d622ea11dc1c9106a23144c78899040e16cc2a68571142a218c342804d07f61ffc2c9823b070d285650a83fb16f9263e462898f149a1ffc534884d05de072441a837f077e2a8c40d8a79840e31fa534c7ff07ee39d44538a7914d2206a53cc1c9106a16cc73a87ff14f200741038d0917120c4c5ff85f105fe33ea526c1c9106a134451bc207115a26121c3c84d00ba0bbc1a38386946b081c63a498f918a218c4c78113039220d41fb88a7040e16cc4c288ff004e01424c7c8c510c61ffc0e4883504621a142d988bb167e03ec5508329124a0da43338615096213ec36c86f5119524c642689310f2a05e4547821b0c0124061d5819d17dd23365f78a8e917f22fc1524601838a23a44668dbe8537213414d807d0c0205e214dc29b117d191642682af145a01f44c8864491eb213447a805d03a20b7247ac8f51099191642689e300fa01e400d88671de5076e05f81da889f23c41218a3712e90d8e51a8b790c89076e227848a83930d8c43b884d149a24040e4837f060e0d140ed898103c602a444a866b139126060c6818b131d076e1b18877109a0d14173837f0776293440d81db017a1ffc07489810e06232a4c0ce75109a0d8c43b82e713c217b463782ae8393218c480836310ee21341738aa912de072447881db07620a241ae884d05120d8c43b82fd149a0b9c18981fd13f62604446800b02be138c2514aa990c62934554881a9203293440d836310ee21341738901169e0ee43ff834501d23aba480ca4d10360d8c43b836906fe219c431890110c62aa665d87fe92030bf4061836310ee24046724a4d86c621dc554884d13c623a449d815102da293400d4aa9909a278c543ca8717de006a551c84d0c0224ec30585f91c212a7e10b86050b9e0a9c163864c951f21344f1899100360544544cebf10f605ca537c90b115e39721b1ca89109a0d8c302821701860e8453787ff00ba0bac54785d515320cbc1534a99869229ea547c84d06c6085c2e78ae30c0a0bac547828d07ca006a547c2a710992a264268363042e173c57183cd01860e8453787ff00ba0bac4fc827d007e019c321c8990b6a22ec46f8e9886c729bc3ff88c515120d24431813714de1ffc4628a890692218c453836306d2052617e80c3196e0c540a4832686c729bc3ff88c515120d244318e7501860e8402e884d05d609544538a8f06c6206c4f18e5d0036016c03e8b4304fa05bc4fd8643015224ac5904a8f94de1ffc4628a890692218c12a8227151d2a4665b8203004a0d8c39c4a8f85fa39d406188a7196e0c54012820306520d8c6654a8981860e8453787ff00ba21341758a8914ee22645478863060e0e54750874b044e295445d4a8f81862a241d08a6f0ffe017473a8255109a229c17e83631036278c54780f10b520ca41b482271cba09e402d801a951f21344f18e97115e397400d86d500fa27ea544c0c3074229bc3ff805d109a07f41078215003629ec53eccb710c529ee08489b894ef174c68d46cb86161b2a537c3a1109a044c5378a77042a29e253bc3a1022629bc42682eb199a29dc53cc84d13c6126400d4a77909a01f45a182a50bca368c700457f9a7e15fa537ce75170a206c07488a714d22314537811304aa21341d583a7056a061447980b11d9a2ccc0944a6f82262cfc0914a6981d20c543308c590d85298e02989d094a717344c54a4b8b9a250a523c1db178d290e0ed889c94570afc12745a183b61682512c3071d41288617d82271d4128762e785f50ab22cbc6e0857b092e08444944a13857a1872500c03d0f4527fe2ad83ca93fb0d2c53c49f9806e014c3e9494387b6305c4a184a293e3112c04f86f093df206c4338079151127a6085813e93b30e1c0e4888493ab027c37749cf886e0a624e5c46707ce0c2433f49c58d32353a4d7c44b135d270e4c888d506c126c659287e2935f027c21b86f11c9222ba4d4c86706c10e1e4d083bb070e23c24a0c38b128126961a38b1e93430d1c4cfc3bd07860be445a499981e216a21d7c34b075e23b44cbc10b067126461868b4693070f9c6b6491f86d23c3a3a5c3490e95118e36a829d821602a20a4c14908c5014611882fd01860ca455b8185143a0a7415a80b100a10a4e605891f0392233211ec30d052608f24b6c015051a278c4b6497f87ce0d0a4acc9bb1b722562004c0091dc525f60048bba92f300244fc4971801229ea4b7c0091425250600489408c030024300496980123b821adc00906b525860048dc292bf00245b3495980123b524a5c0091e2524ee0048dae9263002477a492d801237c2495c0091ca124a60048de0923f002478b491780123a32303c0090c0d1e060048780921b00245724831801220c247dc00913b123d60048e4291e3002472c4633801218ca312c0090c4923be0048b1a91db00244b745cb8012172a474c0091601239e0048c188b4300242d048e380122e7a46ac00911f5234e0048b2c919b0024529479d80121e72448c00911210f1600483c4879700241e54433801210ca463c00913050f2600483c8917f002453e4429801210a216ec00905b922d60048a208def002437b48af8012) (q (ReplayFast.packedGroup 6 0xc521c3c3870a961534455839d108e18144e8439d870e198c22f80c311260d04451420d92060c4c012820c870f030c1c388ab0b5e0b621c3c387105e173c230845d01860b642cd85b5044e224c23c86d317222f5c1ce805c88f30e7400d84790ff2132424c8871116e1fe400d845f08b614bc0ce81ad1106205224cc4c9174111e623c847b85d6211a23cc06712c6211a23ac2f513f90e7601e8d7c870f030c2db82d886cf132c5ec4341897e32e216cc45d08c2164a156cb9d19ce13bc646429b899206e45ce829b0d8e1b1429887e50d4a10fc3da429b837213240618b9d122603ac17883ab121e0ad427784e91d861c7421288fd14ba31f43d487650f8207ac16b861d011202c4151859b024e12b428842218a6214b405c8c8283df341c77841e791f6127a0e4c46d09de14c209ac2eb199a2d0c2fc8d7680bb017409a887d1d06017409a86b110f9031e17884c901861f9c07481ad062a04a418c89030cc20bfc01080c7172a140c4de8cbf1b96283a063cbab1a41017600d81c9037213245ce805d018e208c0748912818f006c0e484c9026a06e45ce805d018e1ca46ee40c78e52208202ec1350442030c02e88530932278c3f1807d1b4607bc007829100fa2fbc0bb814d03ce031c2fc82aa83df095c03e83e317de26ec539885903ce11ec0f742578cea342c1f184a2844304c4732801b1536072609a80c300ba1c6209ac0c300ba04d40e48221100e1fbc06182ad17ee20043f889e113c612642f687e30f2a240410d887305a2242a110c01b099207240dc80c3173a0bc41d5890f056a244c07582210d422a4c1b7837313c231ec27484ef1d4e1ed415180b10bb6140c0938b95020a0bfc3a087310cd10886110801b039206e4061805d09922e741d5890f056a04d442a8ea70156095a132c4a90cd1095e4f184991b121f8c0f3807d06cd088600d84c9039206e4061805d121e0da409a8c37031221ac297830710aa278c24c8aef08d636f43f18d7700fa07be30588388393030c02e81c9026901ce03987b483931af41008ed3105104d635e870f0186017400d8135101e208c4f0801b0fd620545d88c350bda0b44487837105e231ec405881d1d4e02ac6428dcf10120f6c1f0848b15e904d66808b69100d006e73a81c9026a07bc426801b0d7a1c3c17788c5106a229c51a881b13c62a8c54341ef839204d45b188c5106a39d445382211132095c0898207146a07ba12bc01b0e06088444c81c9026a2d8c46288350ffe0d4c0268207154a0c4c1308a2110c5006e00d822187ee072441a8135118a081c5b18e751b6617c466e83130632009c17f830119f5006e0e4813516c6231400d8835114e2264110887704ae1ffc599804d06a6081c65b8e251dba098443182d3044e0f9c11d834084af088409a88c50036072441a80c3040e017465b844b0056218a110c22104ae0a4c4264257826a23140e48835068e2a9443142218442206c09a88c5039220d453c87fe844321340b08221123627bc4264221909a0bbc5514135826a213400d86050b56086c4c84135909a006c30280370b8e3814426801b0c0a16ac10980370b8e24a424b81fd00a619fc1f38a7c803722ec0e488350b6e1a14453822110ee04d400d881b159639ec169822f04be0e940fe8207057a23142cc859507d6152c52988988037006c73a86bd04421c3c35b8135033a23344264221909a072441a8221040e231430281fd1cea006c38188cb0d420bbc1d085b70d0a229c322881b15962b7c549876b0f66111c2f985d90bb6165436d86dd045e08c46824221909a0bbc73a81c9106a229c12b88c518ea2e2440d85ed13c6191414d822084af2134498881b06260c6417e80e90f2a218c3ff89c911e20b7209ac8bb003639d40e488350d0a213435e88a710ee1c3c1d583a705aa0b4c13287ff05b204d40fe8257040e23143028d9b1132190c76f83cd198504d636988bb039220d42db8685114e09841898cb7044e284417d866710c6335c7508185031204d42588a37094a237c1ed88c485b316dc342825d04b60c4c18c86610cca0bfc18089d7003e1b0c2ca873909ea13b464b426585a60b542618ea701f205fc0c484b104ba36a211dc0b50ec62f3416c408f824e2e54047808902fe0e9c16c41db942a261200dc8bb04761594426869104ca22641f5838703b607f410d821300360e7476f866506250e760e488350b6e39d445382270462218c08488f519ae206c46586a11922389a0edc23b039220d42db826511320fac46f847903b60f341fe86e308e9076e0e4883508f208c44318227070e1a4411d85b704ca22641f588df109a18145718581073a152c2c986150ca2076c1574475839220d41188863045e089c1c3823b0d2216dc132889907d6237c42686051cea229c23584750c2a192c1ce865088eb1a441f58593189e198c65c818708ea1c8c20e843f087a1eb4574850e873b2134177888f0c7601741ce87e088f30e1c348823b039220d42db826511320fac46f884d0c0a3b7c2cc854b0cc618542c08cb9079a13ec1fe846b0ca20bbc447805d07321bd21c3c23b039220d42db826511320fac46f884d0c0a229c3ff84d5009a100c200843b079a0e1c0fe895b0b010e1e235804d07d616dc561826105a20acc05c865108ea185407c8c4e84cb213430285cd07b6274457189f50ce6) (ReplayFast.packedGroup 6 0x249e032827c9227302c1dd81e110cd24060618cd90ace0c0433480d5062923ee22388fa91fb1aec0aa8a8891f717642b842b1856202a247cc05308ee37044fa85f50d7217ac2fd826d11eb07cc494481b8e1a07840e6881a91e73704704477d8efa1ea217cc1e105f20efa46fc44b13a91dd627783d387a61dd422e41ef8e020b4444783a50a2e30120e0c92f1b0502be05781c0811b02340f748cd811a3b0a063c08d018d01ce04680729197023451a423b811a08ea0a4c08d029123160468a9080a3023402848bb811a316245cc08d1d4d1ca60468728916f023463d48b3811a244a32cc08d0cb122ae0468d6a914b023478a48a3811a389a44cc08d170d224e04688fc8d2702343494883811a31aa2c6c08d0b1921c60468b6a90c702345e641bf811a06fa0b3c08d02cd217604688f28a4f02342934847811a36d2220c08d088120d60468c50905f023473f4815811a27aa3fcc08d141d1f960468ad08f6b023473d4799811a327a3c5c08d1ab51e1e0468d568f0b023463a4771811a323a3a9c08d19411cce0468c788e5f0234643472d811a32c2391c08d18391c7e0468ac6838302340e0471d811a2d92389c08d1715190e0468bae8b6702344a44571811a1ed22abc08d0f0d1096046842489cb023438944e3811a1c7226ec08d0f311266046878a88f702343914479811a1cca230c08d0e5d0256046809488bf0234396445d811a1e1222dc08d0e3d10860468752883f023456f441b811a296a1ecc08d14210e1e046892685b311f42a4426d8016005410e419b802e006400787e2813b1f944d0409389ba2292048c4e309ca19fa046c421083e106c0498091011a218c16c845d08b60f64455809d112613142dd8d690b65027624c83dd05b2228c25d826d0cf6066c459845f08ba0e1c23380710ee224b423087f91a0220540a9809d12ad1186268892e84db108404680930122106c20f82d908f211ec1e683d9115609b441784078b7a2ffa136c3870ae2224c1d682d9033622cc22f84611aa22e7445b819d0aae1f4c3ea8643080e089c42e8329114603ec13687f889530f743378497092a0f2449684770ed1126624c8d170ff1126646288b705b21264438819b1166117c2648c670e6220521ecc3d908f716cc16c8421083e106c0498091011a11e625d8e7c87b30b6422e845b079a0f6c44984c5118a22dc1fe83db112616d4171c3f30b450b6616c88830e0222da16cc3d911560b642d685bd0b7616bc417889309060b8c23b847b0ca50b8e24184cd08f220d432989f705c61454254892d083120d624184cd0aa212a420c896b125912a6266847900ca02a40c8854885b322e41ec88ab0336117c22e88a305b212dc26784cd07e61fe444984a9117620bc25a8b9101f622dc3e7885c85b3228c45c82d91132224a322c1df027d0b6623c88b907b222ac24188c5116e145c16c855d111e211a16cc54d05b10f6623c8835099a0f6c2e689f5119619144ad83d89197137424e48c583362e4245dc45d08b60d9a45cc421083e106c0498091011a218e3438e7c88f322e44498863114e220c45b896b0c8a2fd423c844a9173218c241853e914f11f429f4899897e117c22e845b114d218e0cd845f08ba116c25b84cf099a228c3fc889307e61a1c43188ab0b7612a425a8b91080603ec45b804d10ba1f3c41744a98b7612a2431c8630d0e066c2d18898914f12bc1fe848d128922665c888b69107066c459845f08c21a8442648778e162f42431c5b509531a4422f845d09512166241865488f3228c2da84bf0d22117c23c87d8909b1a0c36d48358ae2224a40dc0a9110a154432946938d2624f20a3c68b028d1ffe34a8eea8f97130445c473788ba1cda317c62f0f9516e63488340810f16e4043442b885638c2227c34b089d1f961a389d88fbf133424f47d98d2232e2346c68d1df11eb61ca899488eb174c23a418f831e26023b2c34b148d00261a280088e1f1c0c3ef4709813625a22a3c5cf159d0176384805c8a43148438741e38a42078a26ac52109a9122e290848a8a37148428d451d8a42147200dc547003515062a0801a8a8b151400d45438a86006a29fc53f003515262a4801a83bb077400d41e183c2006a0e3c1c70035072e0e5801a839b073400d41df83be006a29bc537003514f629e801a89a7134c00d45338a66006a29dc53b00351226244801a8a7314e400d4485890a006a241c4830035145e28b801a8a2b145400d45138a26006a23ec47d00351c06380801a83a7074c00d41d783ae006a29ac53500351c36386801a899f133c00d47078e0e006a37ec6fd00351c16382801a83b3076400d470b8e16006a266c4cd00351cc644181d90e0623a43ef86b71a4e19c40ea8e9313511c6600d84cd0dc72d74366419b8336030c37186cd00bb1bec383805c8337030c0cd86e388be118434f86ab0db622da322c019002e003c3b8463b85ea25ba2d2c2170fb115c631d801b0ae220bc1fb8387086e191445b809f0e0223e41f98557053219cc12285a50151191631d801b018639c45c8463b8ae220bc1c3863b0b7622ac2ea88468c7718ec1e684c508ba116c1fe464388be11740618667095e228a31dc4c50c7515c622e845b0b7e15c41fe83cd0c77030c2d9c45f08ba228c6fd84ae8ae312fc45143678b7e0d9a254c4af08f3198c16c439d82c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e8e3d187e29093113c1dc47e58d8a16ec27786c30bde258448087708f4708641f28ae68f1b111421f83fc8daf07740e5c1cb0151189603387a3007a18922c5c7850416080c2c543c9892e0f22346c1dd0151121624280a88c032b2c0a4836b06da1ed422045918d8e107c2798717099e07a424f892f1bee0f222c5ca5d14e5161e35b8c27115e0e5c1cc81cf1561147e24f84a5092e0f741e44459856621721f7c2271a190e0e05a885c86ef1334096c4830a9102be0ec80af13ca2212057c70d03b20e0c1df886709121514436851e808f035409687eb01f6130c61185a91a1a203c1b4837706ea089c05780e301d6011c40483ef024e00fc38682f507020be41dd81cd0152202c144835d059e188c22c863104ee0a9a22cc28904fa262410a87c711aa037c593881687031c341c040478fd616a41b48d0d063609543a98351008e049c0ce870d07791156361844507a90fbe06a812d0fd603ec2d48c2306d2203c18d819d10161c3418e4329899a129218fc70717a10b96267892e825b0354096880905ca2a2440742e583be202c5a783691192219a096c12d154a207215fc36f17f504b640580d5099e2d746fb892f12d622444b687e281ab1a2425d850305fa018c089812d1aa22da4027836f06ee0dd415f84ef09d20352122c49101fa12c206ac313062a278401285d909321cfc07780d508b104b609688e5009e0dbc43e806305fa1a2425d8503033a23c4297846b062607f417282450652162c41d834b14ee227c1f58edf06421a32122c2e503fa1544122883b040e233c42f89dc848b0b941a58437048a09ea096c8e5009e0dbc43e806305fa0da4096831303fa022c41d8207119e217c2d5412d91ca013c1b7887d025a018a15fc8350fca14b2096c369065220ec045c34b1535018e22a8b690d12140c6a8806307ee135436b40638976115418f86890a06354435082fd0fee018c2c5878d0cd2200424684bc80c71a2425d8503063e1fdc027831b08aa35445b4808b06de1fcc3f580ab025a0da42c380f100c60eb415f412d87d204b470a42bf8c2a0a641f7852f033a05cc0a680a9057e091456043ef88d61fbc4f187f51b0a2fbc03e860081170dd41bb836f0a06022c3f28a8310920fba2c3c31f0d1212ec28184551aa2185468684b5044e0fa42c882990b0e0eb43fb45878d1212ec2818586863f1a2425d850308aa354402780fb063e161e25883f71521115634484bb11ca013c281880501f612c4246865f181a0c7c1fb84d5093d0806100880e863f140c07d8455096a022e281831f06ea0ddc5bf858b0b0e164404546d78d1212ec281804f063e1b5c1ba89bd09d213bc24f848d0b722d6c3344a9b85ea0ee2548c4d51d3d277601b864e937b013c1ba837706de140c25d868915d214b441a852b0bb21f9423680fb1c3216ca170c2e111e11e3634484bb0a06013c18f858b0b5e022c190859109690fbe281845f08f616cc3c6877f0c2e11cc1f7852f0d1a03ec3f24329809e140c25d868906512396027836f076a3a1241aca9b0a591ffe029857c8e4b176430d458d88be2f3a194c2310b6e162c045831f8cce0c7c258408b81160ca22c5c5030cc6162c257408b975a022a2c5c65d0b163032237c6b100ba1b320d8c06709a20512027cc470a0612ec34488e5137a1b844ee80ff01fa197c35486a70c2a0c94257822705760fa42c8829908de16b429581b108be02543ff88350e4a1d6c22184050b1a013c00182388363140c34484bb137a1aa437086a711ca03fc4ee83250576197c257859108de14ac29782270c2a0fa414c85ad14462a4465f81b1080a110c2724a9b816e14aa548c503097626f4370865f0d4e12bc1f7877b0f7a186a547c70d03be0f02544c36f02912a1e267849e94fb0b5460949a1868a0bd44d0870d0775268638689a0815f048c057812492c336cc2f7831319ba314c4664959868a091c4c1493b90aa22fc41148e9840a03ac47f48c98b5203c467248bf93c623a4216843511921efc148807d117e2584494895891d3362449d818b11d205b40aa828911de35da104c20916e929e624181d309a61522462c6bd118929ce36186610cba1a8c35283150ada1b1c07284430f0e33ea462c8d7118a29a63c28a5d8be217bc6488cdf00e5231646b8db30406297446288a094bb16ec36186610cba1a8c35283150ada03943c348c5840e20f446b8855118a201c07483151d9a198446888bb0d85231642a82eb0ba6044c03388c510d60d2414189a703fa1e1446848c590aa095448180e51d9a23144684a5b8ba2262a319c0610c65293635186c3148f176c2ec89ee946b1b143518220944318544f74a1587d63acc39c4a118986230a20cc5d309061062507c437048e17024fec2bb1b8d04ce26e8132805300a401383188f3330dc642845b0d3b0b4c1b583a486470c8c194836d0f31189631281090d3927be2da8c4493d7075c05448df90ce0d7a44ec57d0c9a0b2c54646138a26237a1c1c1c507060efa2cec59d013e113432986130912227431649d98ba6276a4eac3690d2702ac34949c3897e140c0a349a1916a07840044995813e18f24c8c2310b6e03ec492498f8d062a024c0c88f0ca125be0e681e1015125a61b7811a89cb13e4272879a92c7120c20b49498076251604d848a927b07641df48598ba62162498c6b710e5) (ReplayFast.packedGroup 6 0xa45cc427f84fe10540fe8cda8c67019c1a4894f007a08fc3d885d313e509e60618825006216ec1a48307063609e433282ff060235e419a83e7048e001c6a98632866b295419a89ee84f3030c4128031097e0c6c18a8313004a07f410182790a9a29541f589ef1d660cd213cc82506920c1c42083e7048e1d2c003836900c2378c13c4631856a013416a817f07b117a633a86ad0d5e24b42514535872a07da231c619045e0dc469b86570dc1113e261884a875f156c52d433789d2212c47d8c0c86671c044f84251868e00244788251134a231c442432d893e2d74252849711ea0d7a184c4b30cbe228a172c4cf0c890b6e0e984cf0a8509ae6a589b883971c140e542238e1a072e4b783c0832b11946b6418d868a0ce41e08c4d03c206340058015044609e4486806a828701c42f540358ba600d202ac4d107ba31cc02a412f85d629da065c3f30659030626782e512521292049c5f10b6501d61e68d1280731d7424c403580ce134c4b140319d0203041a48a7b006a24a41e2884b0182024c01a8031079a01d445e834905d600e453b812b0a9a2afc2b6403581821a641a480cb086e174c425812f006a09a410a86cb0f9900d6060812f0182002443a834904e200d404987cd1032099c03e8057039504be1078194819703041a480cb1a5e0264030812f109635546a282710f9904be0608d2f00c20d240a140cb86920c2c18487cd025e0c2c18487cd04d60fcc0608699001221d41a486f70fa2212c0ac82db0396032a135c0c1066609ac697433380ce0d241998143848e050c140433380ce00f4268841485d300f4123426b8cfa0c2c1848c490f99072e1a4846282870ba442540cb806a206203ac0c10d32002443a8349060e0e5454c8d2f0e9628cc01e87cd00ea206401a8d35019634e203ac0c115321a641a4839514661f341838d2f07ca01d2097cd451095030606081cb1032050c4e6812f1096278c5f787cc8397230c06084cf16d211bc46040c18012030443a4143869226dc0a184cf028204fc03081ca8287002443a826b02862062135c349136e273474b86d5015239043e64143869224241b4897b02862b5409d805b0fc5050e1a489b911861a0c384818f1c1503061a4814302122b540a080c104d5050e06183490286042c74087cd00b605140ce8709075602a416882431aca09e44948a6682870d2419b897b06d20e9c0ce814300c20cca19bce2f0f9900d6138812b0a6a09c40498699006a04ac3428349062607f419b8a45098a06cc484844f05a20da434f865d04f2089c2ca86150df21bc427d8921075d0cde0498349099e33a419b444f84e20c4c0fe80930d320d244dc83950d6e042c19b8a4514e20b444608283089e1bc431884268a6b024c342834905f619843328d2f1d42089c2ca86b7072a1a641a486150df2271422781dd0a6a0512227ca71075f017446043378126133c19b409380b6018404987cc866f0d240a281dd0152099c4254335857632a2199c9b705c30e4c054427186920424138826a84e73b7c52a85550e2109ae18589b704d602a407083930cde0cf2138c68500c204241a48a990e1204ea01ac685006a0d241388a7b114109c6185810912ae0d243698ad50e1209ae0ab89b70151099e16d8ea281270c246974035806a024c3d5419586122ae417b8d2e81272a74422403584ce09540ca89510b9e04ac01a88a1108a0bac049889f13c2162c2f68b431025024e7328844806b0d2402d884505d609e41218685025609ac113854d0b2a09544dc88970c2a211434c801d0a9a03c40858333015201dc01a83cd07c633742b689df040617b415485e9162e13ec25884910126123c210800f0a36227c35987010d9109ae02d8349112e12dc25d8ce90d1a0512133c961066a1eaa0cac349123221140ac87ab047e083c13d415980b6350a095c3490b5a16d42d7889b0256269c422412b8256085c422412b80b604ac3d58109061601841a48957032a2994705866d02b223ca0cac0610692099c0ca827b048602a2133c10906160d244fb826b1aa6065433780e082570d2411f864913ee042c1c983388013002413982710692099c09583ae84e709cc4a0800912b20d2419b844f042a0b84078810b11da0a04113884b109221124a0c009069207c44d688ed118f0e244cb444f85ea0cdc1a48281044e113c4ac87cd0f56212407882e0866f256401e844f12e623c41a484d113e633b446388ed135909ce2e9844f12ea09cc19b89410f7d0cde004820f12822152139c975089e0cdc00482730f9a083c4254273937a133c0ef800904e60d24547870d13cb22d44eec4890a9126f64ac89798692270a4bac337069225d40048941042a25e442a49899a7627f4627497992b2002410a83491386212a4bac1df099e0512227c10905c10cde00482730692113c33782e1093e0cdc4bc83b8889f002413483490d96113c3d58961841e2112227c009066b085442242e1869225d4478813a84cf00241a4826700c222d419c4009866a0024170844e909312fc1f585b50d0a34ea1d7c06110910cd64b083af048623c41a48335028601841358849916a0ee219ac3af048623c41a4810b066a23b41dc43af86920ebc13c8061116a21224b0c9790692258447683af021609ac09d496192f20d241dc88b500c209e419a813a91931f343d589c30f7d)) (q (ReplayFast.packedGroup 6 0x11cc422459d899a16c46368b5288e700942ce81eb03da11ca2d8c701005607d453c88411dce1fba2cec02b107e1a2442587cb14291646015883f099e212c3e587ee8abb1c04225855d06d227c433986770cea2d7470d8b530fb613341f9455d8e0200940fe802b107e1af46f985a9044e07ac06889f90e722d4c0898ee712ca10dc13d859d069d11ce76f884a85b70584015883f0d12044c16d873909f6091442544278aa20b3a182c6a30d4a117200fc01f004a098213fc3051bcd09b60fe80a2843b1a242db893684331e5c230418d8c861c72051c5bf174d023e38683bd07760734442402b80560dfc047402b8aba00ac42a808f01860e8410c80a3001225941a287d7043a21142da884b07d6109c4e185b10aca1c34113818c843b023c1d08965068a1f5c00487ef0bda030c2e98251043a212a128c70d10b1087626185ed0d42303428186150bb21864327846b0a5614bc22384e9036e2e4c5e940a3843217b40158855104a0944051884f16a6232c40584150d421f94047870d127a02741688ac30fdd07d638681d906ed028e2f68825060e09fc23985cd07b627444fa8d9d0b0619b433981f504da087462480a303ed11ce2b285ed04a2030c422842710951116222843f0809109e25f83eb148e1e342b885091c1909fe53185ab04da0fcc3c042518b7e16f42db884514c6213a10cc02b13c22152085c6c30cc20c5407680e901ca16443f7402b821600aa0fcc7030dd2145c44286508057023c1958b6d0056213c35b8699011e0e2c38186f309f627c430181f913a233dc422848d0b72212a0fcc08f0e62202c1838703130e185434c8d27071627c43798cd510a6030c2a581f90432094468087ee8057023c381869904fe00aa195c7030d6633f213fc6b7011e030c2a68cd510a61c0c34c838b1a4e261c30a87311016086468087ef1196002441242198e0627c44b78377109627bc422410b8d32023c1c587030d6a1bcc27084950d320e2c38186f3060e1cc467b81f90f59023e085884f0656042c427827f0fde023c2048844811f0864085884f011e16fc36289d70d8e1a8c35283130bda15c40fe85ab109612fc1f5878c843309fc3f7810b109e102410c8844881317341ed84d111b627d44ad849508562db210cc08f108210240b084f3105e215434c839504311026061808f07ee042c13f884f0fde202c4e6884b07e612fc20486c313c2198442a83150626168c10281ff1429102625f80c30216213c2f684470f02291c1f58e130ae109fe085884f04fe0cae58a885284ff2104047825502260d4c18d827f17c238943c8871310aa0cac38084c903722ec467382d30c6222e4277847319dd0cae1838ea10d320954015826b8c3e09aa13fc3a7074a3894169823a821f2f84399410b8216023c42085bd040e2ffc5828313063200a42f682ff06021ce4465882f10a6109c42a410b811e21042de820717fe2f8420a83130052132c0268ac305fe2ca4169823b0e6633241d3408f8636210408587ef021e213c13f832b108a11bc429808f10aa1a6406182f11b5a1ef468385bb104a179c2fb84090c560fcc3e7462b8a9a165467182b9074917de1138b1d048d179e19b861c811f030c1788dad0f7a1e7c3b18d070b76162c35089e1152622dc2f884f709b2136c36d8dcb1502186c43187130a9a1f641d58043016219a417f808e86570cac2aec46f10a50cae087884f02161fbc41288410636174c1788dad06560f9c12384090aba0e945d8836906e221542bac6b70665157616882b5121e2fec2418855089f1c042ae44098ec609fc08587ef060e210443183ab074e0b5c1b480b11bca0d0a195c0c305e236b43de8d0707ee16bc2a684150416080c38a87570656165430a833710c618741d589e1116e0b442f684830c9d0cde15e82b707490cae11b82b91d6d0bde2a685af0996130c06189850416080c17887150ef21d5c170c3ed047b164c11e859684ff042c22787ee847b0aec11b410f847a2c5442988250b9e0c1c4f085ed04fe043c3398e050af509fe2e7866f092a367450e8df4821f0c1c085823d0fde2c544298a93021e212c4f084470bda20942e78565018618ac13f866d1ae227440fe884518fa291c774427f8aca127c26684a3108a38f452384d70ae1043e11e8b1510a6278454986a10aca0cda051c10f0326028c535427985e232a417f8cb2847b215441285cf047a156c1088cf7092a23ca11ec855104a08f43f1849719ee09e42ba8d3c84f3209442a8699072a08f43f186b7060e09e43808d4f0bce0d7a13cc8250216125c2e7849f1286135211ec5cf1a810866380832a82170c1c412834904f2213c085823f043208f442a8a7b1a5e1ec417b8782847b09e44278825047a1894422423d843220940858243047e089c13c884f04fe00c41a489c30dae3b7c2a58ad5140a1ec210cc82504f2173c427410b904a09e442785cf04f2213c4128349043219b4502840905c2042c08480a90f62084411e42e1936e0b8419c4409904a0d2413c884f043219b450283071d42030c030870913462b543d8421986921b2c00380611a1e268c10c87b084ff0d241f38411048e1b2c00385f71a1d09e64128349060e210413c884500ce09fc12384090e9628c4140427f904a09e44228067069216bc01e84d10c66174c13f44158626337458282ff0602) (ReplayFast.packedGroup 6 0x21120e0c43516e5004e015883f05fa018c42086890382213c4f089030bda0c4c0fe80250f2a2b9c1f083e507b622444228013011a1fbc07480e31016377c6e2814d02a202a43d880ab03d21c440c6c71503190706015883f033f0bf434480938d4227842f785f106262a4c48085671e361172031c02b107e018c544885480c7024c0f980930b4e2114031884b09861fbc3808a78812700ac41f821f10a60a6473981c1055a024c27784e90e5d024e015883f043e07041d5819d01260dbc42a86b70532213c1d08701033e0ddc2d785b0855b00ac41f821f10a607041d582991ce6024c1b7885506d6018c42786c50d8e1a942f884dd0e5e21c438087ef14f2170a0e0c21f10a600ac41f809306de215420482d5104a3b9c3f783a305a21a2414c8e73109e023442285d30646134403382ad120632dc66c81c119e209fa204c02b107e0a64049836b06da213c552885c812700ac0a4883e80c7212c015883f012619d435c86b710aa035403187df10890c8e241870113b61b5c1bb419f805620fc1b4836f06662152049c80b06462114015883f0532213c10f8853012613cc0cf836906de215438089f10b5e162a0cfc02b107e087c42984f30906133434483a7033a0ddc2a0870109f62a0442a409390960c8c422821f10a600ac41f8299109e10242b183a5074e02d40cf8093056637ca049c09310b9158e015883f0532213c10f885306d20dbc1b6836b10aa024c380882513e23b9c01e80350fdd10260d984bb10a224241d585f106d628d2191c21f10a60a6442785bb0b150a66204829909460f94448802b107e1fbc42580fb06462114009856515120bc465b89031a1a215401281eb0ac63274388429988120c8c422802b107e169c3f7848d15120a6225ec4cd18d90c8e1ed8323065110262e18323099e31b2191c1f3043e214c0158323108a004c04685d70fde06e40e488cd1c4a2ad2191c02b107e212c1ed8689097a173420489f50fde2db477381b901f6180c2cf88251542049c118836b064512f621a84bd0026211225ec495097919162668eee8bbf177c603455d86da0c9a09cc2fd1a1a37cc0c2846108b61d7c38a8cd9027109de1d18148843f00ac41f8bd10e0e1bec2ae885483e712ec425401b8906006a049c1af0d8e341c6488092838307043f7892f03e5070624f8c6d043e213c25283cd005607f403381c104ee261425441f39096129449481f316ba30ec015883f06be0da465545c3811a211209dc999027514060d285008b232acc36085f10931018e031808d0fde004c42785bb0b22170c42546438cd2136c36245c390a617c42f7802b107e0bf434483f90b760bc418986470406159c18288a48b23214c42787ef0b221b0c363844319011646429802b107e39cc36186c719761a942ab4063811a2f44425806319aa2152031c02b107e018c3834013815e004c04687ef0946169c2468299805620fc42580fb10aa1a2468684b3044e0fac4fc40af811a1fbc14c880b0b2200ac41f884b01f61b4c61180af10811646015883f0abb03544254299811a1fbc074802b120620fa009c02b107e02343f783f707ca37d414c88550aba19c43358013006e212c1f984f100c60da41b788410e1a2c941b0835f05f21ec40ad8e78802700ac009455d87ca12544698e050cfe156c4d8447391a619fa16dc0fb19490a661f2802b107e02343f7896b05b6212c14c844b193a20942c887051dce210214cc6b5092a144c27388d50ab60a6216dc08d07ee135214cc8911c35042e267896a811b212c015883f011a335442a88e5099e1c1c371408d9096044c015883f0d12214c085884f05fa2a944818313004a080c16d8855011a089c23987e51a0e1a942ae880b0e72034414c455d804a2144072842088e700ac41f86891096214c085884f05fa169c2dd831305b621541018903004a2a9441283f707e6044c26789b5094a0f34380859d0fb6202c1f580e51696170a16dc2030b761a844f08d070ace2292085c853005620fc1fb83f31096044c2d386890216202c16d88550b460fac65b890308e63acc01286590ab90b6e015883f05fa035418a8a89099e21046fb892f06261c343d8802503d20b6a085c3f707e6042c01b85a310aa2da4267849f094a25ac33783e10f6e2db2085c02b107e159442585a70d1216d41f5810b19222934319c78d0ae116c6015883f05fa214c420858b062a2a24405859d10a9169e25f884a853315945a983f70b4e027c14c45a78406081c061884b07d612fc25984910c650236015883f1be60da42d3808d10a5169e32185a6811b15945a9820b0406081c015883f05fa16ec32284c5011a0c543f285b10d461a945398cdf08411916015883f07ee37cc1b485c90c87295442545c98e0210dc1f985c8811b0fdc015883f05fa1a2418a802504fe0b8c4278abb1ce6080c3f28cd90d4a10840464633805620fc17e8315004a058431987388b3b2114015883f05fa0c4c239859d0896190c1138df306d227c433986770cea1a7c70d87e5109d190e04f89f916a60a6621b83f305311676422802b107e0bf4189847302c216744254633904a00ac7738731108116c62da82fd0d120c4c012827f1a1a1ce438b811503920c1446686c30aa617642ca459d804a00ac41f86890f960fac32c8eb30abb1ce40f5827288e70584380855d0b3a))) (q (q (ReplayFast.packedGroup 6 0xabc00945f98bf2004a107c20f0025086e10d801285d70bac00942ed85da004a37bc1df05bb0b7400946d186d21a4c43345998ac22be2218c227115101e603c8012859f0e141dd42bb859e0a261448012854b0aec15e8df282671314152820b0b5e153468381330d8e15b479187748267030c26284c9054a341c105820305fa12ec2f887390126233413f877b120208d41f686a502661c62152c5af082909de39f80ee803f08c400f8a58843b0a940094215842a004a0f3c857006220a20b4c1e70025058e48d801281fb1fac07d881881670bf4556891480d30bf405981ff0625014644780128097014401e804b00d2044c1188689043a1554059c2fd0626240c102870a8097004c07e806900961a242db823118aa02cc43781df02d22ff455b40b38b6e08c4059836d0862058a0b4c70d0e0221bc0b488a081fb012c034823109a6120c5d98d0d156e0874440818506d219740b188790e1a03f20b1c2fd00d2044c18a836b0d8a1e5c0b1844081fb012c034887912a6246a028c03d009601a411885b70d1201444608c55113e134c24188811766233a028c04b063d007e103801f00a103de6c78012809708c42db8925009612ec10e86650d1201a408984c50b320fb43bf8747020603442a58881117a225c47f81fd14a502ce2db88ea809708c42db8689124a08742cc88eb030a155407b836b0096196407e84ad01660b541d1845f1a6102ce5d482630e2e32fc22d404b8b6e23ac07b821d0aaa199411889250d121664034811306d60dbc0c282310b6e1a24059804b08f21d1408180d1120502ce344827717521e6418a827f0e2d012e53e80b300961b443be83ec8da32d14297458d81aa230207bc0f7043a154c2aa865d0cca152c11885b70d1201a40898903062609fc00f874f0e2a1d0408186590ee20c4c0fe885f0b1a274444f458d93663a3c43740f7843a19744408069022603dc4678a710f2d03de66a888111a2239445e40698da2264403484c90f6208c42db86891bf2249410e859911d603dc2a585550f5a0ad43e583ed009a021c0fe86f710be163437ecbbd1ab1163615a80f70dfa34642c646f7846216dc49286d10d12264403484c90b3237e410e855511d619743d885650e4101a636886f70f62159411885b704aa1a246fc8925043a1664475865d0aaa0fa439084b700d224ca390c5b704621eb415a80f70e420fb43bc877f0e2a11ec020801f17c51c8615a80f7046216dc22a86fd0b1a0e8c51e4455809a02d405c8a3d080a007c390877708a91bde3d886f711811f2e3bc877f0e2a11ec00f8b768f631b4411885b71102249407d88bc8f5b30245d48c2e8dfb045c08a801f17e60ad420d46d18dfa1e5c3688565100a08745658c910cba154c20f8d8b0ae11e5e17e82310b6e369c18a80d1043a007c2aa87388e63007c13f873880d31734034470b84fe30ca37ec88110011b46440873085230a44009435b86b61fca1b1c5d306c607f449346cd916a0eea29dc6cd0dfa1c2c403853b0fe51b363688a490d991e4e24183ad1035056e35b836102b623540548077167509be1f5871883970fac1c583f70aca1534510844d0fc20fd413782430395182e30580128eb72abc009435b80260d6c732880486b71a8429d8a7119261b144f087eb0bda004c3ad875f074e0da41b787f113c60c1c6de8d931822020c214835b02f220e406488728ebf1a0c1d185250dbd1d6e2778683074a0eac0dd8525110617646a8453b863e201400986a113c217b41b8875b0fd61d7c1b4836f0fe2364c18389e311fa304404187f502f222c429d88388ebf1a0c0df86de86e31a8469b837117f51d6e18f88050d421a0c36284ed13c220bc3f68a6913c2111c2f68013100215c43fe8ecd0b4a29343fb46118c22004a398cb1510011c9e39380128e3b24d400940df81be128a302c60500251c663428a4e8c13182400947099302004a383c5cf144d1ba640e801310f21ba40ec89e317de30443e246f78e0e30e22ffc5ff00251ba60ec886c8dc71c3440d86550a8a145444242138426004a370c019001e005c1e346d58792127a10bc21700250316329844d091622a404d80c50d9326b412946af87d621d2356c24d01511a361a5868c88631a14218468d83be1c141e046418a0a190205bc0b715fd198e1f584bf0d12197432f8ac51dbd195e24187010a7d192633185b88c8f2bb4009437989321dbc1bc460d95de004a2e1cdcb106a11822d8c0b5024d169e35b8a0285df0bbc009459d911e222a2c9c39706bd163e41a8dcb0f25158e5d587f885cf0d2c00982e714ea290c1e1451b85ce004a26fc049080602dc0934485806220ca204c4ff18950d060d381bb08c1061e34283eb0b260aec11e8ca90eb6124404a84b3030e0d021d7c2bd13810c8e15c8236855b1a644304299838e27aa10fc60d002507ce723848a828304fc6c081408197119c12583e70b1e032a0cbc211075d044624b8110811b13840cb851a80c725bc2a185490a2e1212015c9650ba61932009c02b107e0bf418981fd011a292c015883f05fa0c4c0fe8315011a004c42a806310822d4c4b285d309be1fbc0748731101502360098855005620fc17e8063108221142d3821f10a61c0c04687ef062a03a42ce880a815f13542524013815e004c429802b107e018c420884b01aa1c2c38c40af815e) (ReplayFast.packedGroup 6 0x178c41e85cf1a820d3c65b890303fa04541f78d668bc721fc65b88e903fe1a7439943df997624ea0fac1f50262235c680882307be170645f887e8b0b173c17a8547042e18142ea83e112361f84153848b0b0a193a1efc1f50262235c1ef883d07420eac364852105a223442e7888b0a8e085c458860507c22274491848a87bf07d450883df095311bc46b43df99260f7c43f83ab121e0b4c16a8e25181e116c3c8879909de06243188a9487bf340449d42e988fa30520fac2e911a207d44508a110c0a0f7c43f83ab05a20e9c02480e91046211473687950532257c14487e300fa0aaa1efc2e911a20f76302870d05de22fc41180e912060c6443581fd06fe058c4b7832985120a9a174c56505d221fc38682ef127603a437642e983ea0ba44508a1107560e9c1b4804901d2208c4dd8e6d0c8e36f40e3829903360a24041884a80930ad451e81291756012442e42e9914216ec2b283cd058633740fe8207107a0ba4074831508de199446b88bb0ad90ba641188451aba368c09a83c484bf240c4d0886a83eb167c46881f507ee16b42e983df107907d612f859f11a2133424182e901d22d7461d882303ea21fc2f383a685d32844481886b063204a40fe8207007e20f4175841705d209f212fc25f1186167c46884cd09062844061803d0b5e153420b840f007e0f3449689850bae081c101820b05e204a4093883d0f1e1c5c38a85f905d603ec3e187630eae0944069828b10fd097e2cf88d1099a120c19483dd125a097c4358aa5107a12a424f425f88ee01c41f388e70196283c2e083c9107a089c33f85bd040e097c2f18e2c8b3f133424185cd07b62ecc32289f51aee00f4301859e8ddb2344481831910d6081c489834510791b2617886c88dd718346de819a8d9336b431a466390ce07844b846358f1636c4182417182a605c2315ca8d0c9d179e1b48dba8b173814187899302ba38f22aec60512b903fe07f855c8b0f077c4f4888513ca2a3a286c03110c110ce0aa8587108a1434219451995d61bc4379819b0c52146405444af860e0d840c9853487f71b2414043838b5e15342b686c70d86110c182428b818616bc2a6828a855b081c101820b0a9a16bc061830116521c543b187bd0eae034c145c3a5074e338c05a8cd281a7284c19185948053030c2d78d070a9a32dc4c28319062600a417f80d31652162c38a87bd0e7210542f384cb13de18ac38c859510e20fec13c83a7024e05fc5f0873680a31c040618d070dda014465b89e7130a0c6418982ad0be200a417f80d3095e33ea028c5af0a9a1594380828b0ce219ac34c8d070dda19bc3b0805105d60e0c01e83a103fa080c3ce86eb08fa18d437a85130cc518d62d785650a9a1c041458d070dda0e0c338866b0d3219bc3b0805105d6080c1d0803d03fa1e7437586350b161dd43c446638032005c701800f1706198c3d546eb8e021bac37a86510a26182c0cd46eb8d321c0468385af0dd618a42c58789053215123cec0c3090600d42e9834f0ca62edc13d44af8a9a16bc25f83eb13de22ac71c84ae8f13204c40c880d0cc715342d780c305fa198c452477586c21eb4477886d06be05343ce4051904e162c65b880903fa36ec1b08b8f029a182c02887748ec316bc6344383818616bc68386ed007a1a6433586710aca1534380828b074a0e9c67183830ec2271c5c4820717fe17b43c283cd101a36ec5c1847d0106115a376c03d0d321c042a685af01860da437683a5074e07bc67183830ec22e242f68651091222ba3b0c149104d0e0e05a869901861b4c12a82d710ba1d840d1817d0f1216a430e87f1055a27bc01a885a8517030c35986210bf207bc328864d090612241fa82550ac219b42f5828b015205ec28b86f506d20e941d38ce30705158631081ef0bf2194424486b3115e1bc2147c561051e17aa48dc5cf1b810b1604282a885830b14160821c91fb23f448a415b859215f2009c15b00251c1e38380128b3b1674009415982b2004a133c267002504be0978012917f22fc00945878b0e004a489c9130025246672d8012922f3ae400949159822004a0f7c1ef002524364ca8012921724c400942938526004a09ac13500250cfe19f801291eb25b400948ef94de004a476ca9f002516962d280128483090400948eb92fa004a2fdc5fb002518f631e8012863b0c7400948e597de004a466c94b0025231e7768012916f2c6400945998b32004a458caf5002522a648b801280af015c009488f93f6004a2a3c5470025222e76680128c0f181c00948739afe004a436cb43002520c6418801290ab274c00948539676004a286c50d0025213e59c80128bab1754009484b91de004a422c9e3002500b60168012908325dc00942c98592004a41fc88b002520e65af8012904b2bf4009481b9a5a004a1cfc39f0025202e66680128fdf30a400947e19806004a3efcadb00251f6e5a680128f3b1e7400947d1953a004a3e5cb3500251ec659380128f5b242c00947979516004a3beca7f00251dd651680128e7f27240094721934e004a385c873002501de03b801285170a2c00942a18542004a143c28700250b7e16f8012851f0a3c00945fd8bfa004a14fc29f002501f603e8012851b0a3400942a98552004a155c2ab0025020e041801281030204009407b80f6004a307c60f00250a9e1538012855f)) (q (ReplayFast.packedGroup 6 0x158c078817d108e335c511882281a70f6c25180b78cf2125424b80f70f8e246430785fd102d007605b881d003a15342d78685101e11cc0808d07047a18d46498db10eb2126426e87670f76057454989d70626081c101828b075e034c40a872f026614c405c872c82bb02dc40e8db1192618d400e85af02ba1afc3f2826b920210520aec0b7103a341c080801d0a9a16bc2b7840d0ada1b0c66c83d30cbe03441fb815d103108f605b881d08e6341c00e854d0b5e08f4135856d0d8e110c2ab426b88e608f405b881d101e341c00e854d0b5e1a142f685f10aae126426e8a93064e1d743b387bb104600a4404828b0e02080c069852706361e2211ec101016e207400e854d0b5e1a1435286c509b2136c3348311082a16e440c4101901e02dc40e801d0a9a16bc3428903062a0c64683880d0cc2199c17f8301123a081c1058cd90e2a0ab43b187710e821d5c145823d06e60fa413587eb020200c401a815c84d7007405b881d101e240c18c83151a0e1984156830119b21d8c145871306e21b0c2b5820705ee06fe4318dd88303278435086dd131e136447d415d8d0a204c74d84bf096502de407801d02ba20242db860503020b545f083ab0fd6366c40988191d3612fc05b41818c0a0574404840b0302203c00e83ef101a16dc342826b1b3606fc40982bd0572315440c426b901e202400e87eb06a63894389882304d628920dfc6050aca1a146cd881310323a6c25f81bf07b21a845498e13114506fe4098819097e06240c2862e8303203c00e815d10120fbc2db8685074e0e9416982d50c0a06fc20887eb1b36204c40c8e9b097e2934233817d030218ba233c45b13121d0c6308b128823068c45c41bf874a0e9c3508a93131e2e4c3af88b9037d004e18386b70d321cfc41283610a6a004c06d8a1687df16dc3428903196e08c40a48da706d607fc102873117c2106a184c90304621cc20aec15d101a085c00e888b0c0a173c48d85470e0e15f46fa83e50cf2156c1e584d7102616d42b2868508de162c41080f1021220644998e9b0611001600280ee82bb203c544814910460da435b882502ba183c2fe8817092a128c1f283ee82bb1adc41282170f46055e187835f06c20a240ae815701521f7c4fb807b055d102e58a882083f7384c2ab843d1c1d00762398467103a10440fd86bd062632dc330880d0d8617ec2f6801d093e128c1e68cdd0b7a16ec404881305d6385420584cd0f9e148200ec6610d8617b424a83c9102e00741f180811652115c31a847c88cf10442f181fb00a62c54410831305f6198436187950bda19fc48c83c8882307f4208869d103910462d288230822119c2d6880f0aca081c2dd891d10260bac2d088210d86198434f83150c5a20342af89b5099a134436487ea8abf030c2af87d30b96089c380827f19b218d22d0c6ab0b411696208846713c211ce237882088cf16b40fe85ed0ad21ffc40e441188ce20240fe80c308e619ec17d846f10421694208880d103a024c3ea882288e71a3c40684671012178c2d288210e4e11cc40e45a5901e240c233880903fa030c15f84110292208c40e836906d6080c2f385a50c691a3e23381fd101e1a7440e862d9012091c0fe843705d609ec1a487eb05e233643de820b040611bc4108d070d9218b441183950ae918b606186a106e22784549861b0c5a10822f1c3e70bc516963ac8cd9047209fa239c82110aa1ac4347893f0a96029466885ed1476205a208c1fb00a610442d287271b82281442785ed1042205c1e489e10d86208c34f844b08e5119e0fe82550dd907ee1208809061a07a400a81fb03fa07c4109881d062632dc18c85bd082a3384180880d1af20f9c39c811306a6251a0fdc241061a119c14681fb0496203465b86ed923a1a7630285aa8c5b136436d46278d6e177204ac6a10d060dc454983731106025426c87c10c361b6a2f1c5e3101918261c286b70e0a25bc3798aab0a2e22122f3c701013e27c431686f50d6a205c28b860b08fa1c222f1c44b0bbb011c41145a180ba18244d7452785d62162229c1ff05fe0c4a034c6850e9e012c1188ab70f7a01a450985dd1dbd10261b4837f156e20321abc1ff083504e606184c90fd2114c1ab84ff08120af42e18835012a1c543fc87c1027208cc30d445388ba2ca406184c90fd2137439a85c287df23544698360808f011c40c43df88a6037a1eec2dd060e16821c0c35709fe372c3fc43278d8a275c36386a30a4e0c4a167c19d02c5097e17781190e060c6c12a811306a20b3a0fac9450c9d046608c81f5037221fc0d6893a823307d408c88d104be20f4193887f040e0c64074893a864f0674193425f83ea067412f887f064f06ac736882284bf07d40ce8381134221ac17e80c303ea0da4193811504bd046608c83dd10fd08461bf816282330f7c43581130b3e2cdc45081f5033a06ac4118119107a013410884a30cf2125424b80f70f7e39bc48c40f7842603da108c59f114216fc1e6840107d20f942cf88a111860fac01b805307ce028431387b70aa21efc1e48beb1bea02a403c8170823307d41ef886b0b3e04c446b85cf1a820fbc10883c90232128a1f7c3df10d6173c0fa859f0262235c2bf8119879a044c59b80c3034606d445088c307e61d242da83eb149a100408c898887bf044c2cf81f506360f7c43f81b50346) (q (ReplayFast.packedGroup 6 0x21e0ff822911fe2f546864069819220f40438aa511a201a475688a080d3032441e8087154a234417e831303fe07f408980c30b7e1a741848cdf00d1032604382fd062607f407980c911a2133c48d8da4819304c446b80f3019104d6165827c826303cc08ccba317a10446030813a81e712a407988c50016170407988c50016044c08888a1122e021c462800b05fa32dc18a820b04061ce4422874c8223021c462800b0fca32dc0a4869f108a07f41b48c270f7e01f46d1813481e71af404382fd11a20c4c0fe85cf0dca03cc290891b0b9e17541758605109e22c44a4864c81e7234404382fd062607f42e786e506360d2c17a8783050609ec03085d50b0a1814427832f0589021e09888d7022204fc43f8087107a21ac08c8807006212ec0a288a101e6002c53881b3148a242427986a303920ad411040f3822221ac043883d0232201c0a283f301e623443a4827107e61d241a4833f0fa22322079c119100e044409888d710d6051445087e50d3e03ca0a2c087107a21ac08c8807069204c446b80670c4a253c46888c50016245c755413f810e21ac41e8009011d04b61b487d68223044404740c9918a0324005411190d6021c41e8349099e04046ba8d6482031b5c0a2813f00c20a7207ec0e90015021e043808e81b709241438b06810f21ac04380da81e71df438540db8226036c46880df840e16f43a88cdc81b7002c42289cd0f7e01f40b78852810f21ac2548119100e036c43f8347010e13cc38684cf0b0d021e06d887f0232201c362869f010e0b7206dcc91118a234406180db05a629141d283ab057a037c54b86c503fa197434e85b7075d037e56584f5073a117433285d701bd036e0d78acb083e324446288d10f6a116c1d3818301b60c9c22e84f311f6175c2ed80df860e046440380c3099e167c6fb8ddb125e22843df8d950b7e0a344e582131e4a165206dc4f5089103260e98e6c80db01b404c8110817b13343c9812c816f0764005408f8232201a043c73f11e102062d7809e80c716b42d78489013e194a023c3e313750076386801b92de058a005c01d05de006c4118473001620240238063101a26844ac83450012183454d8195031e090c0f1803b017a03246f782af04d2193a031c01b0bb9011e00d8823003a0dfc023400b8036208c0238255003a0bbc005881d040e02044c283cd010e3b14031408786fe0ee4043866b154e1cfc30f88f10329021e183837f1ada26ac30f835d01b62862040c00b103a081c00e837f0b7a0bbc2f1806313060ee4113824d11e209843f5804d0829018e12a80630102128c005881d040e16f466d4081803a0dfc30682ef0cea125424b8825102e1f1c3058081055d018e00e834706fe1834183800b1a22018c3e38929005e0cb42518675092a2af440b829f185a115c26a847c80c70a340f88a1a8037002c40e8063013e16bc30a88190d0e15342ca8227003a0e1435b801b101a1a646b68347068a12ba00dc00b103a018c04f85af0c2a2064343854d0b2a089c38c8e9b0c52006c25d801d0e061b4c1d082fd110208d4119880905ea11d43f580fd14ae0fe41b180a902f61c7c1bd81b70ed6048c071871680c7006c00e87030d6e0e142d386f50ce202341b0401b803a0e1400e808f10120bd4043880d0d121a343f5801b09f6206407e84c3096a018c74d85c880c71c0c266848313b2018a00dc01d0e06002c40e870f0dea25bc30a809f0e32206474d84cd0035023e00e82ef04aa021c00e8703070a023c1df81df06a1021e00e832b016e144c40b847d0d32021c693860b03f1021e05b88190d0e00741958513102e021c1c58703001620744b782d906ee12dc40981cb0bcd02de34c801d07161adc198408785de0072005c40b003a030c005870d05de181405b821711da021a05bc0b70186002c00e80d310121c34204816303be25bc0e6835105121cfc1ae86bb1c0a037c0af40d38e1a02fe331808e816f1e5405f867d092a125c05b88f516a102fe05f882300a6178c33f8307008f011c40640bf8bc6030c005801d0e0a1adc2f086088017181400e800b1012146c08082a70512021e28d82af0a8e173c446871d0afa02fc381862a8017181408080d3102600740058015010e20341a382dd052623c41db8328810f044c26282fd010e1f1c1e480cf061e32dc0be820503fe19641188c32810f131448c80530cb2206200acbcb051a0c3470288df05da0a9a005c10101a6204c3f5800b002a203404380e301e628a200ac7eb009a16fc0ae822704c60b44153828d002a1f1a0aec307002a1f1c1468b06802b24641f28d3e80171fac00e810101a6204c0058015019e021c406837f02b9021e02685bf098a159400e83a111d22f74043874f03fe1dac11e82631be6343415a837b08361a8422a423d84621d4c02986fc810f021c2d54101803a085c10d821310121f1c1e4830f02020dfc204817d101904060fe82170426086c3e3801d020232dc4068347021226ac3ed866b0e7d05f62f180530c4e19fa080c0d3102607f410b88090426086c3e3801d019e16fc26285650fd62b0c051804d05a20404075815d101a0d441148bdd07721e3c3a9819d0eee35640e483d482bb0c3c1e4860d02ba036c26a8dcd06c105761e4899311aa37d426a84a08203028c1138ac30566131400e83a111fe28a42638b77101a) (ReplayFast.packedGroup 6 0x82c5ca4051835603a452082b5063204a45d5820700a102b61d5806903560e9c1b9811b056a217405680b101d20bc4090816b02ca04142768966823b046c1b8811d06e62172031c64500c604ea0f7c1d3098612dc0f7813b098622f401488c083df074c25b81ef03fe00a442041ff896e074c0f78063098622f20f7c5130cad07b6466800a837f21140de884304ae0d641aa8142831721140de884300fa05dc472818b1b4602a4144816f0b3906f618788fc828722a43238e88808f011c034836f138d011e0de844b196e081c0ff820502920da41b6836b0d6e17ec64287990e662b2c3a788010016033c023884511c636f40a1800f125639aa0dec31b04aa00dc029818113f2027c01b86050bfe07d434e418381da03944494181885a10aa03dc07b08ae11a41574099813227dc03b8215055d05c619282b30681056635b806882870a242c94131863206f4189411f85d610dc0ac41178d421b0c3628447023a0dcc22f88b90f361ebc1d58117035613da08ec6a10d060604362411b86e22f8471288630e260e9a08ac6b103821b3a087c291028503f621d843f0ae503d6380806881e715c42f986a50f661b1438b84db17b50206074800b01c603ac0618113097a24cc1f980f5033a06d40d1811d022a03f408781fd0622046c38b80f303d207ac0f683e51a1a1f8c0988081023e1a94321411f8e2e07a41f283c903d634340f6800b00e6175c3518df50d8a124c0b884f7109201e43d0885b08f22fac15840819c4a1814074800b088e10fc36280810d3e047a098c113097a24cc712860501d2002c36186c70d3e1a943518557087a020408fc83110b5046e0d180c3022624cc01487a710c60dc408d86c30d8e197c35283050a1e110c21e84b1112e16d4202411b8f661e9c3cf81170a1e046c18284f70d89046e22386c50cbe12c444b85b50889045e20e8422821f00a41898c7d0cc2275c3cf87b30d86111c70f40fd8d3a168c0fe806918fa1c4c5fd40f5822612f449980e900160eac1d382b506d203d409380b111720dcc019806881eb0e9c08983a1097a24cc1d582b505a203a400580f1030a045c45c80ab17c202e430280f3079a0f9403580f501fa173c10b872104fa15f41a78243047e19e45f580a881fb20cc41683eb07fd03d61b483a10baa04c44138307030503ce30284a30cf2125c42289190fc5020630280e301d61dec63e871703fa07ac2d5827307e20f3457340638bea180c0cd402981861b2401484cb03a6020403185ef0be20bc46d68319062610544eb87bd060a117408f85af01ea13641d586db05a203cc03440818d92020401484c30d861a7c350806906660da41ca811b10c103d619b861a81031b0c330831501c636b41c14063840e00a42618833018615a417885670bde17c42f6802903a6120c101820b040e130c17585d30a4e193c380861500d21a841b889690dba2a4c36d8373195213642ca8b9680a302c442e402980520c5402880fc8053341c330866505fe0bf44eb86c30bda17c4031831901d2155c26b84d9010201a40148701013e07bc328847d0bf6066a040c0c3063203ac3618371131e1b6c1b9810f01860dc418c80eb05e236b439987bd10c61c941d585af0162105409380f51729018e33086c313ae0bfc68382f1040e082c1888dad0842135c26c806300d20dc44c781bf0e25018e33086c3040e17b417e8d070da61c04156844b013e24342b081ef0ca211f45c740518186341c178816106260fe411a865d0d421a94034823d0d8e155c221856d0b7616bc04081ef0e0203cc03180511216216a11ec203040e108211acd070d8a1b0c2f885671e36155a019c84500661adc72e87e311ca0a6429e853705122b74379405185fa2a9418a80e3178a0c4c0fe823501f6045441983ab074e36b415a836908b61adc055880b06661c040288518846b16a41b582fd0626080c5e2831501c603ac6d6873310c6266c093404f8012219411e834b0742013c0058b6912a608d4172416985ea1c340b4404f847a0744004886506960bd454d8cc506d21c3402788bc847b01a438182e6846b03c45e0808a846319dc52f42298e1a0be2009c395002507ce0f9864a844736f4005417982f2002a0b9c1730015061e01e8412817b1c3405e410d8bfa2462070c70d0b8e0f943ff80530aa211dc4b78df5092a1b8c244863f015214542a184cf07e6061c1f388e70f02043404880e0830f1a6c1a8866b030e088a0faca2b03ea093a053c0a70bd5088664988fb13c1020e041800a83f312541838e2883e31a8460641d9863e227a0aac1550015074e089893283970a244b7831c83331554758413b91b604ec33c849712321f320c3c515127103d61f58a550b760cd40c380f509bd060e1f387a51d2905f616c8549090631720b4c1df11ed04de4338162808f0c3c18680470fc501fe33d81370b01011e03e8179125605f402384331256070c0b4800f00fe0a242ce404782d2074c0e1851d1cc6011c007417d80fa05ba0bdc201105105be10a888e82d324ac14a86770cf605a42fc85ea82d3188c495415d8a0620ca0a2c86706b904fe1f58d3a82770f6c32280f682630da41b7857500d103ce241844e81bb184c03440c983a6002a047cb6106ca0d740cc80dc80b7016c1e34033908a05a424f83c900fa2394252829900660b02034c069011d))))) (q (q (q (ReplayFast.packedGroup 6 0x43e3f984c310e9029605285ed021e0ae443c410f814a043c10f8200821f029406f87f31a02087c43e40a581be1fcc087887914c621bc51f80a4821f081c18c80e9014b029410040df9d0a21f40f980df040209340ad809f057a0b0401b805314c60fcc05040df9d0a21f408982c5021e037c43c42c5919621e4087c053006e09540c0810b021e2dba0f9ce8510fa0af416288cb10f207cc02984cf12321a74109892f102107ce0298037030207cc5b4809e85af133c252837705ab0b0c0bc42c59d0a0802160c8cb10f10af62f682b90c0a21e215cc5bd040e2c120f9c03713a207ca158c18b0c190ab614784fd0b310a7e03c8178853b0fac26084008537062c11f429987a615b214bc28d010205541b24295829a0d72145c8b707910a1e0a8881084f30a34408427382a221ca138c15502e509be0c586e684d31d6c05442638bf21c22130c1a3047d093e26685330ca2093c32a425b8c2a09bc04f42578c162dba128c48306ee174c29f8191015a27dc536892c849f0fd404f41e38c2a045c43a417583ae21ea0b0c16103c502160b0808482bf05840af400b82ea002a0bbc1770015071e0e3800a83af075c00541c38386002a0e2c1c5001501e603c800a80fb01f400541d583aa002a0e7c1cf001507460e8800a829f053c005414d829a002a0a5c14b001505b60b6800a82a7054c005415182a2002a126c6d30a4100ee369803a80d31be403442498dde01a2122c6f300d108fe3788068847b1bd403442378a2e01a211ac70500d1083623f8068840b0e5c03441ff873201a20f7c38f00d106fe1c68068837b0e6c03441b9894e01a20dac38500d106ae1c58068834718a403441958c4201a204fc09f00d1062e1ca806882ff1c0c034416b8df601a20b2c6ff00d1056e2258068828f1ad403441438d6601a209fc69900d104ee3f485c281271a0c049412b85fa0832093c4bf028d04861ba87dc818f004c063411d8d2204fa08dc687148d045e34889ee821f00dc47c40ff8d2a03fa00ac213002904061a4810080b3084c0ad405580b20152086c37f032904162658a3c81d71aec48340db8d72043a044c21301b5020618688f480ff04ac2c4407785ea0942031c6950489015e17588b080a301dc02b40498ab20432019c6050e0d00a63378533093d008614c800a8027004c0b0846f009200a442f8021037204ec1d383690d6e04843f783e500fe050a010c04908de004c02881d70315004e024846f006600a42b2800b01d206ac394806905e232ec4598319062a04a443484bd00420bfc171801304aa1c42028c84511ca06f43f140498092243c1b48d01001600a430280510b5a018c0fe85831b8215f46fa86730cf636ea031c05100c616dc024803305e206e464988b301d62ec448782b50052159463e8cb706261d8c3b58ce70cc20bfc16b86c30e2a022405888fb0e820df409381f10209018e01480490226018a028c0290092044c02880638bfe1a7410d821309aa1b52028c0c300660bc402481b9116603ac028831305fe1c543ab878f0efe00a42b28c93121e2ec463e8ce70cc21b0c47d86650ed632dc15a88a30b2a08dc08d863104b60df465383ec80a3012401982f1116603ac01481fd0d3a014432e85550aa61c5c3b840518092030c01982f10372324c45980eb005207f434e8bb1121e159402882d501720a8c388853103d6165447d86d90d861a8c14d40518092030c01988b301d600a40fe869d1762243c15a8565117204741b6817f04ba09e414d85950d4617643614049818600a42b2805101020c5418c89030cca07f434e85b500920eac1d281b503460ebc08b83d880930144061802901020c5418c81fd0d3a16d43328ce3009206d42084049806600a4040805100920e9a028c029010200a40618033063207f418a86610d8617b40b2816b00a2225c481885b0cce0bec3ca84a300c60f94336855b1c7a0f1446a89931a4a2cf20b5c679093616020b2c0c3062a198436185ed00a2240c42d831903fa19940148ddb136a129424f896b0afa0f841f28c5d0b5a0f2414b8c1b0bd6089c584824a815b144c03440638aca15f467b806902362542028c4bd005100ce01484b70992130c03181d28053014400580ad0052059442281bd00661f120b2c0ad00521b4c028800b0372132448783ab06d20b444228e5d02ca1f140b581fd042a32dc189883710ca0bec318890b16461bac44d8487103505ae03e821d055e17943058e4e82cb1ad44228e5d1b76368c6e887c4805302b4028800b0052059446681b907560e9c1b482d108de00a400586b702421fbc65b807d03fa21041574165805202b42378051001621144668915108600ce4728299072e00ca056c051001602b4014813b08de21140de884300fa239412b82990e7e05bc4348aa5107504ee03481b9074e0da41b7846f0243002c4348845060e181c0de884304ae06fc1af40ad80d2014400580ad03720eac168846f108a233c08d89e1037a20dc2f6886d0f8902b60348051001611bc467811b106e21140de87c500fa23940b7829880a3014409080690e5225a4261846f119e06ac056412180a206ac074846f119e34040f783ab14820ad418c812900922eac12e802101620e1a028c1ab0756014426184c9035603a418f81ef00d220bc4b48315074e0bfc18082b506e6217405883190242) (ReplayFast.packedGroup 6 0x253c269820f04ce0402107c20f042a1f1203fc14502fa01fc14ac879049308d41a282218a36244a03fc17d028a004c4008031113612fc1a4824900fe04720a2c865028a21e40be851b120621e411a817d016a03a4400834b12a6133c1e08765037d05165ef80131002133c0be81450a4e019c1288418828b05f412a8159016a030c44d81450442056c45e8d7307d632dc4818cdf004a06643884221848a08fc27d8615013e22f4324811682fb20dc14a8221035608d409f82ef05be200416783f7099a120c1608297015a068c0ca896f02f90b3e05a80e911360b3c08242df868e2a3a14bc23505de19442fc860b070e14fa110c865016a32ec40084cf052a0e844a98220852b20dc43c8295052e0a8e5ef80131002092401e848309a604fc0ac818b053609140d18195046e02b44968d4c852f017446780b5113637fc565841f1922092445e84bf02360fac319424980ba233c04f8248852b21e441b80b50c02219208ec13f060e062c151833b01e2089c08e4221846a15242a182d916ba122401480ad1c9e06fc19f411186d204440df40b5852e017446780b5117a070e35081f104421b1205ac0b50026200414a81cf038602a410282df071d0a560ac82a106e905161b48148816b0a5443c80b507620edc0ea81c501520a241ae815502a205b41cb883e816b21e41bd827105de393c35c82910bf2020415580b500f2051214ac879052a07540e280a9110a219c144835d02aa05440b6859d072f05bc3cb87c4852b21e41c58879077e0dd4442828d05290e560ea81c5072702a41c7c159104a0a240d8835d061e05b44dd89290439013e027880083df0ef40f78884852f0a5c374438d8a360d141dc438b853e219a14bc013100203242678c3b16ba0a5c1bac17302f205441ba42d5899e0b521c2c3bf046e221202ec05d07090e1e0568e4e861b01e40ea817885430c3414b400b82aa03ac005886705420d721c2cd97038218446218e4e870706d4122416582ca2f42025c6150096027a0a6c14d02e50236046823c86f7020c0bc437580fa1f1219ec68916210c0e4cf81c503aa221436642ed83aa02a2160cbdf048a229c16042a3827e062c19e41bd837a0cea119c15903fe0dd20d8c159040a06c2095c20d01b502d60aa81511c9e1f14148807d055502c61c98391008f0a7c0544005986e00141d283a7016a09a2002ca89008e056441b801310020da400280ab03760eac05c80b1054604ac17680690c2a068c054810704660dd441283370f8908ce4818cb7004a004c06184f301ca1b1429887110cba131425d82330b360c0c1f64375829a0d82176c66f117a12ec251849f079a13446b98d5911350a8e04f815b00d204ae27d82a3097622f2023c903196e1e643a780d11b4e011a002cc3706d611843aa873b120632dc01280130e5a04ac522800484d3271c6f98459074909261248865057e056c07a81590bf608fc06e81ff040a09a2124c013100209245fd84cf06d20c1c3a58837105e03245ae817302f21cfc0a68079015109260ac80f507ce17ec12480dd05da08dc134c2691c9d00be15582a7005e02121b9c50b0a122b5c23d85f11db61642181c7790efe0c0c3a3810286e31fa42c743658976310219cc1ab027e08fa198c15b013e06fc050833086431a1c344803110d108c61188013100908c62d786850a9a0ebc2628565000e20ec1b48113118229541f582270e321854118886906da0c8411984b3092232dc6bc890319b21ce422d8a4508e22dc2118c13f069208c419c8ec900d10d8e26283ab054621721accca306ab03ec4604341813e092219fc195047d0cde03e821505d608741ac8176866b027c11f416b82d62f42199c01310e90cc604f817f047d0cae03e817883630a241af412782a20d82090c24308ca359202ac07900fa219c4128843061e05444d4400788de233c009880502422a244348331107600c41a480070656153401e8055024e1b6408b40558692227c20a84d100ce07f44a782670fa2210c67480550151001e009880502422a24434833110760d240188683074e0e940ce80b5000e153467183330362227a199c1270a162172198c013040e33844178061826235e420a400787ce0e941688349048e001c03087c8865b19946bc4121802620142de85af10760484195c36906de21a4183874a824316f441d85af002620142dd889f1182019c34183a7074a0b4405a87c910d20bf407f812085ab0b54252432792d622da090c12110b90c46266867513da342a17cc58d10d10bde0a8817285e3029441442ed827e06f411f429b827e0a6a173c15b047d0b960da83be85c720ec0258868859b0b3401d83fb00c206fe0f781bf01510b162e984830e1a253215ec0f505790b060a381431c9d0af609f8248857304fc0d582448143056c339814702861b84050421f87760efc478835083e70eb477d41dd868a0bd43eb4175863e21f2092c18b03fe081405481dd0fe6075c65d8856821f027c4e740eb80f2002a06fc87d12aa221a052c0a510f216f41038415014a21e410385bd01be1fcc189804d154a114c33283011dba028c6bc82b31bad029615e80a504aa037c1a987f3021e298c437804d00a6246407580e90f2a224414b881102a205d40b940eb80a6049418c8903062a03c40fe885705f61a5c2c083e710220f2470280eb1c79)) (q (ReplayFast.packedGroup 6 0x1740ac81130186132442b834f05fa0fe40ff8205042a2044187815103ae27541b04205855e0a9c03c807d065e1dca0ffc15902b610dc04f864f08d614ac27d806906d207fc1028325086202a2124c87d03061fcc11ec047066e22420e7c15b0669057e0c581ce81bf05ac0af404781be011a0e6c0131051057e0e6815f0443004c43e420f809a2e3405141cd82be004c0af801b037334040bd415f82be006c0dc883b000a1fb40c181cd02b2062c32d41cf82aa0d820e6c827069a073441685bb0fca13140a481bd0d4a1a8c35f836b06da17c46b085b2839b017426881cd0cfa0c3c62487b8839b037c72b81d6837b052436386c306d60db427784e90cba1a8c2b685b3079a02ac4dd81d68373057c0dc801b000a030c10385bd19c210542628d79122204c433381b3148a242416984410c8223020dcc01b000a009e2de82071b6617bc2f8891106323374649830113ae009c24c84f304ed057e0bd887d0203060c00240df839e075a014c1b905cd006e00d80290492037c00d8029046a08840af834b02b208d40e5831d06be073433881bd0201057e11a81478a3608ca080c23502b2072c1af835d061e057a00dc101005208d400d814702b20ae20a3c029046a040400d813f028e03cc4b74147846a06ac1c2401b805208d406f8147047a068c00d4147846a08dc0568885077e25bc29c814703461c24131860b1705051e11a8237110a32ec1194101820200a411a820f0fe206ac12781cd12de068c19c823d0cea051c0a185370a72127457b84510e11093e01482350356058a119c0b7077d083e014812d836a077c11a84cf077e221411b8542824b056c0a1820d047d0406014823505261fb40ef84cf0202150c014823505b202b45c78143032a093a080c1df046a27740df40df836a00a205ac159070502361778ad880c70d1c18140298232037c0098005011a201401487f1030602d2014c08d100a00140c1802901ea018c266852704a21292031c08d01be001407a87f7024a12dc3fe8cb71206052412d820304160da439c823d09f6018a046c029041e02344348349099e040461d812c811b00140c1808c841f133c0148005046603d4107889f1182096c07a815904ae08140ff80a90912098212bc0f5049f35d411f4233800a099c0464125894a30ec161812503ad083e17584d30906095c42c41d78466075a096c13f0259049e113827e81bf049c06f41bd815a0912093c0050306049a096c2430379049e0028029011a1fcc07a820f10de074c43a83f304b6049c05a8856824f030c17e8a57067a03ec1b48227047a3c1c4e740b582b21cfc183812c80a30a8410a8891024e2042027c1590542317c63b86c1156607f4101820b079a0f3c3528893019e204403e89bb00a2223c0274029849e02d4002802903070a143c2820304163244683889303063222133c903050a32dc0728cd91922341c22e424f849e099c00280291196004c0e34267800a099c18f829310d2230414a80f5063e068c12d86d706ee227a14ac0f500fd0a4e5528004850b13d414242678052232c00242618e12095e42080ad0a7d093e0028029040e0bc41278c7f0fe5093e2678a36805300a4414808d00261fb2014c02900c200120ebc1b1015101862de82070026338403041c78a762012096c233015201e4092c1d702f100a604687f3000a081c107886f025a17b456182d10052071c0eb8125072500a60ac80f50052093c199854508d60d9c1f5815b068100a607a85490a86122411b802901e602a2107c0f506ee120c26681c703ae14fc05480ad0346098c12b8708825b03d43f989e702b6027c0ac823f00fe0da442b8cab066502d608c883a811b032407a82d680ff056414d405d82b20a82027c2330151011e11981b1008d0016002805d119e02d4046807f1a02013a002c08d04aa017446780b500fe13cc0618879002606cc4008005006212ec36285310756242432f80b9056a190442e400590f201fc02e88cf000a2192079c159040a0982076c1b309e6030c2628cdf0d8a2a1429886610d4603b4236831301e61b1a046c05d119e02d403f8b69025a0174467807f016a3404400808d10ca06861a3817f052502360d0812d106e05fc03f804b05de07cc55b8369011a05644c6823e83e705fc1d681f3089a0cc20d0c12d00ba233c05a883702fe01fc279889b098a324c3628a8508a60bbc3518183036a0efc0ce81c882fb0684288412d80ba233c05a807f106e21e409683f7117a05160d984f310a212ec6428c930d8a14c4351843f113104b602e88cf00fe02d40d984f3113613145388c9308a62a1429886a308da060a03fc14500fe2684096814500fe083c43c407f825a017446780b500fe20dc0be8801099a120c133870d0d42030c29f84fb13c233fc27688fb0db5099e03f80b5105e21e2096c145016a226c133812d10f2002440080e903a6337c18a82ff06320dfc12a8711071a0674021412d84ce226c0a2807f00ba233c05a80c3002620040188349152613d427689e105d623ec2b88bb9023604b2133c0b500fe20dc4178879028a05f4400870d06fe0b3a0bec0b500fe20dc41788790dee051603f8865028a0e8402e88cf0d4202d406186c31976200438689531526324447d816306d22ee20a2ca8910f101fe0be8145052a01fc1518144841f004c400834900ce) (q (ReplayFast.packedGroup 6 0x45c07d80bc81b3006c04580110d06036418d801b06b6074c34186a1000a15342d78333002621bc0c181171af20fac30c861703f62ba42f880df0a120dcc22e84df1652099206fc3eb0d062a043ec84b5091e03e41bc40d987ce091c1f980d9139e19cc33d861517720da46d540cb800a060c0108551018f0e4415d40bd896a1b6464d408b80221c34002818300ef051c05b838a80230c7c00d800702ea20ec0b4831f0e1a0bbc40289a110d20bf400880771182295c19e8369044e00740e5842680ef001418f880510d2006c341889f03a60bf42a688c101f60fac08b8a570db212d2008c31f134221a438682ef0036120c02784cd0ba601dc162860b0bf202f42a4803b03c20b2c16388c1007a00b40088417010a09d410e40878036067c002407f81520a241ae404f8e1a02dc1bb4031818e0d6a014c12100f5007e34182fd010e23a40c6401b805200c400f8d01003500c6014804f006101c60b6835c809f05fc02781c503aa02a40d1807f05de044c0384029803e00c400d80050052022c1038cf900d305fc1778068811700a4002801f04aa00c404583510306030e18380ca811700a4002801f1196022a025c1b502b209540bf82ef0096087c11f86710361027610385bd01c900a600f8101005102660d1864c805300c404c817f00510266018808b0fda146c1a28071836a05fc038408b8062017e0e8804f82fe0bbc1724029805201a428d87ec805301a40e881ee803f00c400d800501be00a402785bd040e007c26481ad01d2034200fc17f100a007c04e8868803f007c0ac81b5039d007e00f8a071181007e2de801e809f037c01480310036013c0da817f01d220ec28d83bb068a21a46bd88c0809f037c40280df006205fc31d883a8053001406f80310036013c402805f040e342455280e707f202640bf8869035604fc26481250186028c56182d105660efc04581c503aa083c05486770051030e061889e813320145528869099205fc04c40e785f6032e18681d6813320141038985079a06ac09f84eb15860b441df819d1376083a02fc05f02fe00c2045c19d036e06941bd817902e611845df807d02a61c540f4884280bf00c406f883b009e0014045815b1076146c02f408b8a3601a41a2886905fa20141fc80cb00e30e5418e404f806205fc027406382b601c410681e4809f001406f8031011620ec031809903a20dec09283bf177e013c442406380c621a410385bd022603960ed801e81170744004834b011604444344011802232aa06fc165006103466848b03062e039c51f866505fe3c02065c3690d2606fa061c09f05de07ca04cc1b5006101ee0e282ec80d30eec1e181d5037d017e0bf8159036a03cc1df824503220bb202dc0130fe100c60b5803080a30c3c139404f829e05ca018c04f0026013c06f825500360014028880500b621a41a4803100be16bc034889f082a07f409740698a9a08c408b83a7074a0adc0dd81a710b9017e1a4813f013e032c123811f0d96210a02dc2eb00b6017c2d7854d100a0c8412a82fd196e240c0a481fd0416080c072836b04621c5c38d889f0f7a1d1403385d304fa089c68681030b2e165425585df0c39017e04f815b03660bf446084bb075603fc484836906d605640b38ed100d1016e17588050642095402d8cb7120605240fe820b040608c439c889f04fe019c679405b85fa20141908437062a32dc0fe820b0406016c39c4051809e037c00d800500a216ec02f87f70b5e027c0ad85ad00f61fc4123810f1c2e079203dc2eb06360d3c31a80c3120632dc0fe8cd9024e09ea02fc23d09e621444eb85690625016e0ad809f0ed2033c13f8227021e016c13e405180be060c06880510d7e09ac31a405181a217b417589d7062607f4028807b055e0c3c04c405181a217c42f782550186275c189820304162a14649863509ba1ce40a4872f0eb209fc1b5872d00a208e405c81330a6103466d986c70d86082c27784e90cba1a8c14c405f84aa017c26284f30366291448489211ac20ad4032c18910b9017e02f818b00c9026603c81d680cb13146b085f10bde17b454286c513ae19741898d7903fa019431a82eb0e7a03bc067807b80ba0abc03c807d03ae0c1c4154065992630dc134836b0b65017e02f885100ba3c8c6d982031a0e36c450f81bd03fa082c449856d0fe2033c1e683070fea075c03e8cc680bf21443638d0701861b0c33083150cbe36cc10584ef1e46131412a845d09321cf43b7805f01de034428684b10a4a14141d583a7056a0df202fc6891e4610943e084e30f5211743ac873d09ba36cc481820305fa1cbc61b8a1f041603bc0a4805104fe0ad450983630472045c2884051874605c2027c0df003600144b28249022621f4680804f0b5a16ec437805f02b2019442b834f05060a0448f8050809f34040898965009e21bc2e9805f00ca215c1a782fd1e060c4a032c15905620c1c0af81d716de24b403c860b1859017e02e806500be08b40eb404f9a020564027818b01320ac4183815f03ae2dbc305848100f50266089804f03160d3c04c418b8d7e1f9204cc1130992030c42b83f71a02056458281fd0132081430585f9033612540aa84e709f60b6c43a4099886e0bf413d8227067a21d2027c3f71a0201740ac804f0bda07fc0c582b1060e057c1b081d716de054404c842883ff) (ReplayFast.packedGroup 6 0x400d801f0d7a001c742401f807a00040018005003e16bc014c029003500ae00285f10bde17b400d8683002221bc01586150e3230846a8401f8022000400f8003000a009c000801f0026080200fc01f007b000401cc09d0005007e00080030036007c014c07b1525007e00285ed0ad2007c65b8826803f000c00d8011049a18f430a81f1196e2182001c01b000e21f2000c3b50022001401485bd00aa000c00f84c90036081c00088890d060c6c1d0803d00721aa42808380807b00142de8011003603f41b288c08073001401485bd00aa000c1038001008200f42a7856f0bda00e2020c0050cc2244201ec4dd0022132400d86831d0e04ea000c003003e00a402a831b007a001400d8011040e16f406b8d09099213e4272879f0a9e1a9c3a1856f0bb2213460685070a4a0004249403d8006135c4208039807201c40bc402980aa000c00f8113005220ea001c01b0d42015400884c90d06001400f831b0742000c2de82071a1200f43608ab30fd2222404585f1070216cc5e482b3041100f600285bd040e01ec5824001800201045f2400380361a8402a801109921a0c00f831b074200f405187e9010e000c27f88350701000e002801b0022015434185af0d420e8405186c10be217b455982ef0992164422e84dd0eba1dec09d85030006022c59480cf01c60c5c0fe80a4810f021c02a40038a9a000c6bc82e08147001400d85af0d421b0c03dc01109de13a400d86a1000a17bc0c5826b08b900f600d801100aa1a842648683000a007c1d0803d0d822acc2f685f105de021c03d85bb0146022c06780e3014a0c0451c40a5855e0a9c03e828d0f71028e19683f880f7004400d807b06e1021e0898028807b006c00f803d13c2020e00884ef09d2006c3508683000a17bc733807b8022057400d403d868a0c0c0ee88b507620a7a014c34506fe00a41c6401f80aa004400d80050992021c434803d0b7a34241ac801e807b0014043883b010615342d7851b000a00e441c828900f600f2041c087107600e401e8177038a07540a880830151021e1d08087100502764f0801a8117001400d80110d422ba455985f10271020e120816f0fc501c60e281d5110a219c054828900e20aaa02ac055018e018402ac0550d7a02940518055810600142a680550b5e02743f6851b0192022c0e281d50152219c144835d02da20e2064c51b086a17e435c829101020a9c155821500f21fd418788de80ab020c00d80110ff60354460801b0d4200140e8837b0d16153417e8669091a0cac6b181d109a2015204ec0830742001404e88028107020c1ee80c786fe183404581c503aa2214054873f051219d435d87b115ed02963588cd10d9e07040f68af6814707440bc832b01460b0c50484a30cea0a2a051c4d10bd20c9c28f408b86f6028c0b940838106022c3fe40a382aa2bda045c08303a20dec0b981550bf6380a041c011003603543f881d102e60cac0a8808a80c3074416e4039810600e2027c6150e1100460088005009e0324030404f809e004400280a3099e12941e68207130a0292051c04f0192006c00880050b7a0d6c1038d0901b212dc266887510de013456180a3100603ec2d8801e81470014008804f040e006c063825506b60364266886f0146089c56182d110ea342406980c906a61a04065803481b3001400888ad080d034e02680050b7a006c2a6811714aa0a7430b822b07a21e1c1e787230a1216e2064c101018f013c00d800702e9013e386804f03be133c05ec16313ba219a058cb5d0e7d020635c8080812725fc0a586ac809f0014008804f119602c41778092809f013c058837f003a0c4439f40b180220954039c35101a5013e0e380050022081c02781d915860b4403980e9012702dc0bc8079116a1c341194073800a081c18b80050b7a081c3328ac3014604146bc82b3165208ea027c1c700e602dc027803c8117207c4154073802200140748a5910ee21a202acb5d05420152033c14d110901560bc84a502e601f40a883c4809f04540bc837b133900f60bc837b0073342c02a403582f205cc03e8286805b05e40b9807d02a21f8a008c039000a00b42d785fb006a1334008803d094a0324138892c807b001401e801a805b013c0168035007213341fb8011003600140c189e101262a2420a84a5019217bc2f88301104e01cc1eb80b109ae18345c7404f805a20a401c80110202013a01cc011007200d601687ed039a00b4177870d006a0d4448940358e1a0bbc008800503060dfc119402d803600141758683005a133c04585d300ce00d420c83e9079a0f5c05e85fb12d61b8205ec54d0b5e26140fe8a2f04f9022e0168011007300140c180c905a900b6008801b011600b401c801306b500e60438856805b006c045835b0026004404580bd0636174c266848305d621d401c8247060e090408080c7005a0da4408815116ba0d8201ece530f0900e600d86830d4200142a685af007a103c1e689850ada17b42f785f10c9e18545dc85950db607ac28480390645031e00d86830d422ee436f861509f615040108243018d02f604580d901be006c1ad80050a9a004c05e40df886e0fcc00d835b069e0ccc06f805b06de13c206fc01b06b6090421b82eb10ae0bf465d833d044e273c6a382810fc615440358151004203aa05ec1d30d0621bc43a885707d6)))) (q (q (ReplayFast.packedGroup 6 0x10401cc00705ea002c02a80e1024e0abc04582a700f20cbc035827c801711bc005403792de0ecc194400b800a007c005401b823e038a005c00b0072201446088dd035a03a400d80370fce04a4078803f06fe00f4003813f02b207da01ec007007a140c297846b013a061a00dc00b1e0a006c4344039801600f42798a9703fa02740554037800e21a4264883b05c6369c15288ff11d22ddc1ab402b910a02640544029827e0c1c15881591abd002e01e8029023e03dc00580e2805300f4013c4a30cde128c4dd86790cea12541e481250092182c6af401b868a044401c851b024e031c13d80c905e60f2c121866d161900664b880670772219c03c87cb01d5005e386808c80231c3405e400b82aa002c0ea81c510ce01fa007c0d9093e360c0368140800f11bc003801102b6014c18381f902b219fc00c8049024a182c00740078022005c00384cf12d6006c30585f91e21006e0298007099e25ac092812b01a201f407b81fd079232dc0a38b82802f004400d80fb004d0046008802b000f00dc00380170c1617e40038159006e0f9c767803707ce014c6d0401780a604941f38307002e006624a83c90196092c08f85990031001e23781510052001c1ad402982a200dc1f38053010e00a430585f903f22efa014c01310fa256441d83e700a6043c44f802901d228a4078830703f20dfc306834301a2089c136807c810f004c0a88037010e006c17840879bde0f9c0298125060e00a4074831903fa01f404a80ef03f20dfc00a87df11c5020604580ae806f11bc01b406397362f4201bc10d0102004402980370296027c07a806301420372040c011021a057c01a8063012202ba031c12f023e049c0ad80530d360f1c073808701a2050c10680a700c500d626a896a802f056433f40118022005c4348a8910f9005e00b8011006a023c2678081023e04bc46c408180a6059c0458080811f023c0608def0201023e21b82bf05e102062678053150e042c33e86750792035c0818121055900d601a814d10c100d600880d5151221d200bc01106b6005c1ad801310ae32ec00980f910ea0a84655803506d20084144835f01fa224200bc01310fa340400d817a802305740b588690b1a077c2678011023e04bc42183c9020e051c250810b16ba221400b80930fbe0a44433808f055602ec09e40118b1a014c0858011177e03440a7401180a6040c2fc804900fa020442185f9061e0042060c11f018105b60e88270800f006c003416b82ba00dc0298055021a006c0928087023e001c1e28b6903a20bda0b4ccbb104d059e6f7807c82c30cac3f1415f823e04bc1e4803d0945057600d800702a300dc0298055010e03ec26a896b0bf603420a7c60b00f9000664a800081db27fc0004003800603b20a6c0030385052e0c08000828f282c00040498092000200ac015000104ee48d800082731574000413385d20002044c089000104be10d8000824f085c000403380660002092c9190001048e427800082430b24000405980b2000208fc213000104460cb8000821f298c000410d8d3a0002084c00311f5040e479800082031ffc00040ff9402000207ecdd30001014e029800081f717fc0004037806e000207bc0f7000103e63ca800081df381400040e7918e0002072c0031145015e02b800081c72f2c00040e18a8e000206fc88b0001036e6e0800081b337dc00040d79b2a0002069c853000103466fa8000819f217c00040cb873e0002064c98b0001031e69a80008163000c2b840ab8afe0002052c7210001028e0018950813b17340004097800617ca04ac3e10001024e2bc8000812315dc000408b87ca0002043c57b0001020e2be800080fb1604000407b8ab6000202ac605000101062e78000807b0f6c00040398ba20002018c905000100ae00083e700a600dc0c085ff0c0a15ec1f989190f02239c3db810912ae024400b4029816e05cc0bc819300fa01e445a85c50fc60c2c04940278002056c02980370c0a027c34e818103ea079200fcead0001006e2ea8000802300040298919002a036c70283c9012e19fa003c001097a1c3401b860505de03843264005897a0002001c5650003000c008801b00022da40034003800a11bc00d800100222da40014005804e007c01488eb068e004400d8001000a270c5b4889f09a20b7405888f0800b0004002848511962302014c01f07ba009e01383a902020002013c3b50002004400d802716d221a2013c01b0022035461e8000803f0004008801b003e00c423780110002001401384c903062012013c011003600140008b69100a06b40748027107616f410380d0804f000400d801116d20dfc40280050d061f9c0d6834512b20e3408688c10b5e063c0b085f70a0603e405586170c321db200fc46f0022006c000801f16d2201200fc01100023404434800101d200440d684c9024634041aa400188de000401c80010006007c00d80050056004c1ad80290b5e00142b483e7000a004400980270be217bc00d8bfb06d202541898a9301560bec44a80828057001400f85ed0002000c01e85af0a9a00440bd82eb040217c42f7801b0d42093418d802b00f635e4020835b12f2079a020c0010bda004400d80050272033c18080e3062e07f415782a700fa09e201ec001002205ec00d824d0c7a185400080110006006c0f88874803f) (ReplayFast.packedGroup 6 0x1a142db801707d62984541814d000e0fac2db868501ca002432f85050b71005e003800b0006003400f80130d0a16dc2298025003a005c4304025800e1a146498c850b6e1a8423189e1152630d42238e7d151204242eb88610dba03e4150830706d2009c11180d08043000c00f801308a62834003800b000616dc342801d10b6225c0a68017860e011a009c001000e16dc35e820110de13cc5b48a7115961b1c64983050f4e11b43c681c90a560fac0be400d801a0046001801f11c10036008800d09e606cc48483ab0a6202e415a806512410036008800d0016001c3428013002e16d41f58a8301ca198418a8313004a3acc0cc87388033001c1f585b500aa010417580e1024e0f3404183fd0a9611ac4df8116802f000c02a801f014620b409380830cf6011a009c00300aa121441988610082038409381490086022c04183690f9a19cc0ab40118002003441480030002001c07f886f0b6a0104093812301b62dbc26b801109e629c436386a301621abc3c64011847a000a006c0010d7a0934006800300222a240a68485104d003600080111051002e08980028013001c1f585b50d0a039432e86a3022e3b7c1178dc680070024001800d0232002a006c0070026005c00186850012001407a89330fee16d43fe83eb004232443f680e515960c143c6841e8007000c237800a8007005c006842f00061fdc06f87ed028a1ff200bc009003201740168017004d0086070807500ad002e0058804803300040038685001a002400980190fda0d4c2db8453003a016c003813f02b209ba00ec309000d004e009800c8033010409380e101be036c01a80d0802f022c0108891036100560ca814305790036000800d0fe6005400281d310de21d400380010fe620a464e88570b6e00241a9811c802b00040068009002a018c43e4015800200543f9400d8002001c17581270082003402a87f30012037c041886f0a96018c43e8d0101ea078c326400d800211bc0bd80550012010409380e101be036c041808b01a219cc33c80ed006a054c05684e6801300041ad800d00020d6c00b8019002600040038005001216d4414804d06660a741e680550037006c013401980020d6c00b8001000e010400280090b6a0154070812705d60f34041854b06660a743958ede802f000435e835b049a0044009801580021af40dc4011800e010402a805701c2049c17580df012a04ec326848b013600ea006c46f0017000411040098002004c43740018002002409680010012002c09f81ab046a0032005c0010012002c12a8351046a02fa005c001001208d400581ab027e0036079801c80170004004800b0fda05a401c400b80aa08d402080570066049c24481bf005608dc122867301050026000800900160034177870d10ee077c00886f710d100460598006801b002c00089e10bda077c00382ef0e1a1a140b1813706d212245288bb88017002400680010016076412a870d05de004405b8233002e0e2445a848900f20334069806e8023071c386825501d204140ce8211002d0036003800b001a24cc00485b70d421a1400889e10d8a324422380b101ca042408d85db17721b6c3fb83af1596142c25681a908b50046003800904aa1a84342800100221c3417780190465004605b8016801b002c49980110012000400a800c803301543868369071222d436e8489009d005617780550e1a0c1c1bf891302c600740448233045200dc0ce82890e7e07f4097802f05560d74335820f07be1fd2008c00904aa0004039400d8016225a004c0010012077c26780108013001c000800b001224cc00a8029001a20b454989e1023613b427a80b0801b0bbc02a80010e1a002c02080e100ae049c3268489000e022c09d806b026a00ea004c00700021c3402a82ef001a077c4198041024e00241a5864d00320f02006c00b1266001c00a80010016225c00688328053001c18f800b113e20ec006c5b5000e0bbc02a870d0082038402b81270c9a04cc1e6846b0912101401f80a504fa0d1419782cb04a60aa40068084802b0bbc000870d016e0054119837f002d006609d82cc802b1c3403b4001800200540b24001802a00040d080150002017c0bf801900aa0bbc0148869009620ea014c01509e6275c18981fd036a0ca410f4019800e05fc005834b00820bd400c80c5034623c200cc00702fe002c1a5804105ea0f040628195059900060058019002a000409f803d02fe00c40248a3f100a13cc3628acb0d3e0c1411280b508721384014403d913e34043fb403180aa002c1a28041024e015c01881230915006600a80c30003002c00a8019007a05fc1778001009228fc02587f0809320ec68087ec80030154020812700ae048c32680830916068c0008922807b005401cc069007a0d4200cc00b113e1fdc42d8d0104be20b40518038802b11bc00c8015000e002c1a3806116d2227c4e188c0802b002c26a80550102005436a404380f6047c041401988de00645b482f88033006402181d10742200c0b68055000e0dec00a8049156e0da43ef816080932e3c02480510f710066021801900162da444f8805147e20ea00cc35100aa01c400c4043808601041a582f5000e015409382a7065e09ea021c041007a001c0058b3116d201540708127113e21a4402808301160bf40d6867301da010c3688156807b)) (q (ReplayFast.packedGroup 3 0x4e4093813b01a100260018007002200343428009003e033c00581b307560e9c16988e108de001c0d98009113e11040c48185194a2302005c007001a16dc004846f113e1314460801300160f3400d400b800e002c1f583fd080214a402284b904b204c2009c00700160fac34285b7098a114c00e8c8507560e9c169801308da005c62d852c802f2a0c29184f9096a1e840c284788027002c1fe8403004609740984011800200241d4400d8006007c004801108de227c41d8019118100260088003000e1a1400685b7003e004c0108009036629c41d381af10a224840e4865d0d460ebc0c48219012d0026003800d0042) (q (ReplayFast.packedGroup 2 0x2408584cf000e00342524007800e0024002800b107616244168011104e004c41940118002002400280108017000c004810b0082002a009c003000e0fac004810b0d0a133c252849f01a212342dc84fb002a1a8428480e480230c6c007c34d000600242678a87092e003a006c11501a1002e0018009099e) (ReplayFast.packedGroup 1 0xc0048005000e095408584cf125e03645ae84a5187626d43f180d10002000c2fc8009099e022402c828f0dae18dc31c85488003000400740078006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469651 : (runProg 6 (evenMask 217) (s2469651,get4 s2469651 0) p2469651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h3 h22 h26 h28 h30 h33 h58 h60 h64 h74 h93 h94 h106 h107 h110 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2469651 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3954,(R u1 Z5 1),(R u1 Z5 1)⟩,Z868,(R Z1842 u164 164),(R u120 Z2790 120)⟩,⟨⟨Z292,Z4080,Z292,Z292⟩,Z1021,(R u120 Z2053 120),Z2999⟩,⟨(R Z514 u3 3),(R u57 (R u26 Z1245 26) 57),Z2386,(R u120 Z3298 120)⟩,⟨(R u7 Z714 7),(R u93 Z1581 93),(R Z2592 u122 122),Z3661⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3978,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z914 u90 90),(R u37 Z1880 37),(R u120 Z2834 120)⟩,⟨⟨(R u71 Z328 71),Z4113,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1112,(R (R u106 (R Z2167 u74 74) 106) u122 122),(R u57 Z3106 57)⟩,⟨(R (R Z567 u28 28) u140 140),Z1358,Z2435,Z3327⟩,⟨Z762,Z1606,Z2641,Z3746⟩⟩,⟨⟨⟨Z155,(R Z4002 u22 22),Z155,Z155⟩,Z947,(R u37 Z1909 37),(R u120 Z2896 120)⟩,⟨⟨(R u71 Z365 71),(R Z4145 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1163 71),Z2232,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z596 u74 74),Z1392,(R Z2483 u110 110),Z3424⟩,⟨Z782,Z1657,(R u120 Z2674 120),Z3824⟩⟩,⟨⟨⟨Z184,(R Z4042 u107 107),Z184,Z184⟩,(R (R Z994 u28 28) u148 148),(R u37 (R u7 Z1974 7) 37),(R u57 Z2925 57)⟩,⟨(R Z436 u74 74),Z1213,(R u101 Z2317 101),(R (R Z3235 u64 64) u191 191)⟩,⟨Z652,(R (R u93 Z1496 93) u94 94),(R u121 Z2532 121),Z3545⟩,⟨Z804,(R u106 Z1755 106),(R u101 Z2729 101),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3960,(R u65 Z19 65),(R u65 Z19 65)⟩,Z880,Z1852,(R u120 Z2794 120)⟩,⟨⟨(R u7 Z304 7),Z4090,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u93 Z1051 93),(R u120 Z2057 120),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z522,(R u121 Z1276 121),Z2394,(R u120 Z3305 120)⟩,⟨(R u7 Z725 7),Z1585,Z2604,Z3668⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3984,(R u1 Z45 1),(R u1 Z45 1)⟩,Z919,(R u101 Z1890 101),(R u120 Z2841 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4119,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1125,Z2183,(R u57 Z3117 57)⟩,⟨(R (R Z572 u28 28) u140 140),(R (R Z1365 u28 28) u155 155),Z2444,Z3353⟩,⟨Z769,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2645,Z3754⟩⟩,⟨⟨⟨Z159,(R Z4007 u22 22),Z159,Z159⟩,Z954,(R u37 Z1915 37),(R u120 Z2904 120)⟩,⟨⟨(R u71 Z369 71),Z4151,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1172 71),(R u60 Z2242 60),(R (R Z3205 u110 110) u122 122)⟩,⟨(R (R Z625 u5 5) u29 29),Z1428,(R Z2487 u110 110),Z3443⟩,⟨Z790,(R u101 (R u65 Z1703 65) 101),(R u120 Z2680 120),Z3868⟩⟩,⟨⟨⟨Z188,Z4048,Z188,Z188⟩,Z1000,(R u101 (R u71 Z2000 71) 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u26 Z452 26),Z1220,Z2332,Z3251⟩,⟨(R (R Z676 u30 30) u142 142),Z1553,Z2554,Z3608⟩,⟨Z811,Z1765,(R u101 Z2745 101),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3967,(R u65 Z25 65),(R u65 Z25 65)⟩,Z894,Z1866,Z2799⟩,⟨⟨(R u7 Z315 7),Z4102,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u93 Z1058 93),(R u57 Z2080 57),(R u57 Z3013 57)⟩,⟨(R Z545 u107 107),(R u26 Z1296 26),Z2408,Z3317⟩,⟨(R u71 Z740 71),(R u93 Z1590 93),Z2613,Z3691⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3989,(R u65 Z68 65),(R u65 Z68 65)⟩,Z926,(R u101 Z1896 101),(R u120 Z2886 120)⟩,⟨⟨(R u7 Z340 7),Z4123,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1129,(R Z2193 u171 171),(R u121 (R u93 Z3138 93) 121)⟩,⟨Z580,Z1377,(R (R Z2461 u64 64) u176 176),Z3385⟩,⟨Z773,Z1642,Z2650,Z3811⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z4012 u22 22),(R Z163 u3 3),(R Z163 u3 3)⟩,Z966,(R u101 Z1937 101),(R u120 Z2909 120)⟩,⟨⟨(R u1 Z389 1),Z4157,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1182,(R u106 Z2264 106),(R (R (R Z3210 u94 94) u110 110) u122 122)⟩,⟨(R u93 Z631 93),(R (R Z1444 u90 90) u124 124),(R u57 Z2497 57),Z3471⟩,⟨Z796,Z1728,Z2689,(R Z3902 u22 22)⟩⟩,⟨⟨⟨Z247,Z4068,Z247,Z247⟩,Z1008,Z2029,(R u121 Z2938 121)⟩,⟨Z493,(R u120 Z1224 120),Z2344,Z3259⟩,⟨(R (R Z700 u74 74) u110 110),Z1562,(R (R Z2565 u58 58) u178 178),Z3613⟩,⟨(R u65 Z840 65),(R (R Z1791 u3 3) u33 33),Z2770,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3972 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,Z906,Z1870,Z2824⟩,⟨⟨(R u71 Z320 71),Z4107,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1072 u69 69),(R u121 Z2109 121),(R u121 Z3038 121)⟩,⟨Z551,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2424,Z3322⟩,⟨(R u71 Z748 71),(R u93 Z1595 93),(R Z2619 u179 179),Z3703⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3994,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z940 u3 3),Z1905,(R u120 Z2891 120)⟩,⟨⟨(R u7 Z344 7),Z4131,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1146 7),Z2228,(R u121 (R u93 Z3149 93) 121)⟩,⟨Z592,Z1388,Z2470,Z3412⟩,⟨Z777,(R Z1653 u94 94),Z2657,Z3818⟩⟩,⟨⟨⟨Z180,Z4037,Z180,Z180⟩,Z973,Z1958,(R u57 Z2920 57)⟩,⟨(R Z410 u137 137),(R (R Z1206 u22 22) u56 56),(R u37 Z2278 37),Z3231⟩,⟨Z638,(R u93 Z1490 93),(R u121 Z2519 121),Z3501⟩,⟨Z800,Z1750,(R u37 Z2703 37),Z3916⟩⟩,⟨⟨⟨Z287,Z4073,Z287,Z287⟩,Z1017,(R u120 Z2049 120),(R u121 Z2942 121)⟩,⟨Z500,(R u120 Z1228 120),(R Z2354 u42 42),Z3263⟩,⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R Z1574 u29 29),Z2586,Z3644⟩,⟨(R u65 Z856 65),Z1819,(R u120 Z2783 120),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3955,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u26 Z873 26),(R Z1843 u164 164),(R u120 Z2791 120)⟩,⟨⟨Z293,Z4083,Z293,Z293⟩,Z1022,(R u120 Z2054 120),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R Z515 u3 3),(R u57 Z1250 57),Z2388,(R u120 Z3299 120)⟩,⟨(R u7 Z719 7),(R u93 Z1582 93),(R Z2593 u122 122),Z3663⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3979,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z915 u90 90),(R u37 Z1885 37),(R u120 Z2836 120)⟩,⟨⟨(R u71 Z330 71),(R Z4116 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1121,(R (R (R u106 (R Z2168 u74 74) 106) u110 110) u122 122),(R u57 Z3110 57)⟩,⟨(R (R Z569 u28 28) u140 140),(R (R Z1362 u28 28) u155 155),Z2437,Z3328⟩,⟨Z764,Z1614,Z2642,Z3749⟩⟩,⟨⟨⟨Z156,(R Z4004 u22 22),Z156,Z156⟩,Z948,(R u37 Z1910 37),(R u120 Z2897 120)⟩,⟨⟨(R u71 Z366 71),(R Z4146 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1167 71),(R u60 Z2233 60),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z597,Z1393,(R Z2484 u110 110),Z3425⟩,⟨Z785,(R Z1658 u94 94),Z2676,Z3825⟩⟩,⟨⟨⟨Z185,Z4043,Z185,Z185⟩,(R (R Z995 u28 28) u148 148),(R u101 (R u71 Z1988 71) 101),(R u57 Z2926 57)⟩,⟨(R u26 Z443 26),(R u120 Z1215 120),(R u101 Z2320 101),(R (R Z3236 u64 64) u191 191)⟩,⟨Z665,(R (R u93 Z1497 93) u94 94),Z2537,Z3547⟩,⟨Z806,(R u106 Z1756 106),(R u101 Z2734 101),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3961 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u26 Z884 26),Z1855,(R u120 Z2795 120)⟩,⟨⟨(R u7 Z305 7),Z4092,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1053,Z2059,(R u57 Z3010 57)⟩,⟨Z525,(R u121 Z1277 121),Z2401,Z3306⟩,⟨(R u71 Z733 71),Z1586,Z2606,Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3986,(R u65 Z64 65),(R u65 Z64 65)⟩,Z921,(R u101 Z1891 101),Z2843⟩,⟨⟨Z334,Z4120,Z334,Z334⟩,(R Z1126 u94 94),Z2185,(R u121 Z3132 121)⟩,⟨Z577,(R (R Z1366 u28 28) u155 155),(R (R Z2456 u64 64) u176 176),Z3372⟩,⟨Z770,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2646,Z3756⟩⟩,⟨⟨⟨Z160,(R (R Z4009 u22 22) u107 107),Z160,Z160⟩,Z958,(R u101 Z1932 101),(R u120 Z2906 120)⟩,⟨⟨(R u71 Z370 71),Z4152,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1174 71),(R u60 Z2243 60),(R (R Z3206 u94 94) u122 122)⟩,⟨Z626,Z1437,Z2488,Z3445⟩,⟨Z791,(R u101 (R u65 Z1704 65) 101),Z2683,Z3896⟩⟩,⟨⟨⟨Z189,Z4049,Z189,Z189⟩,Z1002,Z2011,(R u121 Z2935 121)⟩,⟨(R u26 Z454 26),(R u120 Z1221 120),Z2333,Z3254⟩,⟨(R (R Z678 u30 30) u142 142),Z1558,Z2560,Z3609⟩,⟨(R u1 Z814 1),Z1773,Z2748,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3968,(R u65 Z26 65),(R u65 Z26 65)⟩,Z897,Z1867,Z2804⟩,⟨⟨(R u7 Z316 7),Z4103,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u93 Z1060 93),(R (R Z2086 u33 33) u42 42),(R u57 Z3014 57)⟩,⟨Z546,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2411,Z3318⟩,⟨(R u71 Z742 71),(R u93 Z1591 93),(R Z2615 u179 179),Z3696⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3991 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,Z932,(R u101 Z1898 101),(R u120 Z2887 120)⟩,⟨⟨(R u7 Z341 7),Z4128,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1135 7),(R Z2194 u171 171),(R u121 Z3142 121)⟩,⟨Z581,Z1381,Z2466,Z3386⟩,⟨Z774,Z1649,Z2651,Z3813⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z4015 u22 22),(R Z164 u3 3),(R Z164 u3 3)⟩,Z969,(R u101 Z1938 101),(R u120 Z2910 120)⟩,⟨⟨(R u1 Z395 1),Z4160,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1187,Z2267,Z3211⟩,⟨Z632,(R (R Z1446 u90 90) u124 124),(R u57 Z2499 57),Z3488⟩,⟨Z797,(R (R Z1734 u33 33) u42 42),(R u120 Z2692 120),Z3906⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4069,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z1009,(R Z2034 u56 56),(R u121 Z2939 121)⟩,⟨Z496,Z1225,Z2345,Z3260⟩,⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z1563,(R (R Z2567 u58 58) u178 178),Z3632⟩,⟨(R u65 Z843 65),(R Z1813 u107 107),(R (R Z2776 u22 22) u56 56),Z3945⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3973,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z909,(R u37 Z1873 37),(R Z2829 u56 56)⟩,⟨⟨(R u71 Z321 71),Z4108,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1103,(R u106 Z2145 106),(R u121 Z3040 121)⟩,⟨Z553,Z1341,(R Z2430 u107 107),Z3323⟩,⟨(R u71 Z751 71),Z1597,(R Z2620 u179 179),Z3742⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3997,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z943 u3 3),(R u37 Z1906 37),(R u120 Z2892 120)⟩,⟨⟨(R u71 Z361 71),(R Z4140 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1148 7),(R u60 Z2229 60),(R u121 (R u93 Z3150 93) 121)⟩,⟨(R Z593 u74 74),Z1389,Z2479,Z3413⟩,⟨Z778,(R Z1654 u94 94),(R u60 Z2661 60),Z3820⟩⟩,⟨⟨⟨Z181,Z4038,Z181,Z181⟩,Z976,(R u37 (R u7 Z1962 7) 37),(R u57 Z2922 57)⟩,⟨(R u65 Z424 65),Z1209,(R u37 Z2281 37),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u93 Z641 93),(R u93 Z1493 93),(R u121 Z2523 121),Z3505⟩,⟨Z801,(R u106 Z1752 106),(R u37 Z2706 37),Z3919⟩⟩,⟨⟨⟨Z289,Z4074,Z289,Z289⟩,Z1018,Z2050,(R u121 Z2943 121)⟩,⟨Z503,Z1235,Z2382,(R u120 Z3292 120)⟩,⟨Z705,(R Z1577 u29 29),(R Z2588 u122 122),Z3645⟩,⟨Z859,Z1822,Z2784,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3958,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u26 Z878 26),(R Z1844 u164 164),(R u120 Z2792 120)⟩,⟨⟨(R Z295 u69 69),Z4084,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),Z2055,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R Z519 u3 3),(R u57 Z1251 57),Z2389,Z3300⟩,⟨(R u7 Z722 7),(R u93 Z1583 93),Z2594,Z3665⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3980 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z916 u90 90),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u120 Z2837 120)⟩,⟨⟨(R u71 Z331 71),(R Z4117 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1123 u94 94),(R (R (R u106 (R Z2169 u74 74) 106) u110 110) u122 122),(R u57 Z3111 57)⟩,⟨(R (R Z570 u28 28) u140 140),(R (R Z1363 u28 28) u155 155),Z2439,Z3351⟩,⟨Z765,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2643,Z3752⟩⟩,⟨⟨⟨Z157,(R Z4005 u22 22),Z157,Z157⟩,Z950,(R u37 Z1911 37),(R u120 Z2900 120)⟩,⟨⟨(R u71 Z367 71),Z4147,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1169 71),(R u60 Z2240 60),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z598 u74 74),Z1425,(R Z2485 u110 110),Z3427⟩,⟨Z787,(R u101 (R u65 Z1692 65) 101),Z2677,Z3854⟩⟩,⟨⟨⟨Z186,Z4044,Z186,Z186⟩,(R (R Z996 u28 28) u148 148),(R u101 (R u71 Z1997 71) 101),(R u57 Z2927 57)⟩,⟨(R u26 Z446 26),(R u120 Z1217 120),(R u101 Z2322 101),Z3239⟩,⟨(R (R Z673 u30 30) u142 142),(R (R u93 Z1498 93) u94 94),Z2541,Z3550⟩,⟨Z808,(R u106 Z1758 106),(R u101 Z2736 101),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3963,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z887 u22 22),Z1858,Z2797⟩,⟨⟨(R u7 Z306 7),Z4094,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u93 Z1054 93),Z2064,(R u57 Z3011 57)⟩,⟨Z531,(R u121 (R u93 Z1279 93) 121),Z2404,(R u120 Z3310 120)⟩,⟨(R u71 Z736 71),Z1588,Z2607,Z3689⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3987,(R u65 Z65 65),(R u65 Z65 65)⟩,Z922,(R u101 Z1892 101),Z2850⟩,⟨⟨(R u7 Z337 7),Z4121,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1127 u94 94),Z2188,(R u121 Z3136 121)⟩,⟨Z578,Z1373,(R (R Z2458 u64 64) u176 176),Z3382⟩,⟨Z771,Z1637,Z2647,Z3757⟩⟩,⟨⟨⟨Z161,(R Z4010 u22 22),Z161,Z161⟩,Z961,(R u101 Z1934 101),(R u120 Z2907 120)⟩,⟨⟨Z386,Z4153,Z386,Z386⟩,(R u71 Z1175 71),(R u106 Z2260 106),(R (R (R Z3207 u94 94) u110 110) u122 122)⟩,⟨(R u93 Z628 93),(R (R Z1442 u90 90) u124 124),(R u57 Z2490 57),Z3446⟩,⟨Z794,Z1712,(R u120 Z2685 120),Z3898⟩⟩,⟨⟨⟨Z190,Z4066,Z190,Z190⟩,Z1004,Z2022,(R u121 Z2936 121)⟩,⟨(R u26 Z457 26),Z1222,Z2339,Z3255⟩,⟨Z680,Z1559,(R (R Z2562 u58 58) u178 178),Z3610⟩,⟨(R u1 Z821 1),(R (R Z1787 u3 3) u33 33),Z2753,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3969,(R u65 Z31 65),(R u65 Z31 65)⟩,Z902,Z1868,Z2806⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4104,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u93 Z1064 93),(R u121 (R u106 Z2096 106) 121),(R u57 Z3015 57)⟩,⟨Z547,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2412,Z3319⟩,⟨(R u71 Z745 71),(R u93 Z1592 93),(R Z2616 u179 179),Z3699⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3992,(R Z87 u74 74),(R Z87 u74 74)⟩,Z935,(R u101 Z1901 101),(R u120 Z2888 120)⟩,⟨⟨(R u7 Z342 7),Z4129,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1137 7),(R Z2195 u171 171),(R u121 Z3143 121)⟩,⟨Z582,Z1384,Z2467,Z3388⟩,⟨Z775,Z1651,(R u60 Z2655 60),Z3816⟩⟩,⟨⟨⟨Z178,(R Z4016 u22 22),Z178,Z178⟩,Z970,(R u101 Z1941 101),(R u120 Z2911 120)⟩,⟨⟨(R u1 Z396 1),Z4161,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1199,(R (R Z2274 u107 107) u124 124),Z3225⟩,⟨(R u93 Z635 93),(R u93 Z1487 93),(R u57 Z2503 57),Z3489⟩,⟨Z798,(R (R Z1737 u33 33) u42 42),(R Z2697 u124 124),Z3910⟩⟩,⟨⟨⟨Z284,(R Z4071 u107 107),Z284,Z284⟩,Z1010,(R Z2035 u56 56),(R u121 Z2940 121)⟩,⟨Z497,(R u120 Z1226 120),Z2349,Z3261⟩,⟨(R (R Z702 u94 94) u110 110),Z1571,Z2577,Z3635⟩,⟨(R u65 Z847 65),(R Z1817 u107 107),(R u120 Z2780 120),Z3947⟩⟩⟩,⟨⟨⟨⟨Z35,Z3974,Z35,Z35⟩,(R Z911 u90 90),(R u37 Z1875 37),(R Z2830 u56 56)⟩,⟨⟨(R u71 Z322 71),Z4109,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1106,(R (R (R u106 Z2164 106) u110 110) u122 122),(R (R Z3050 u107 107) u124 124)⟩,⟨Z557,Z1352,(R Z2433 u107 107),Z3324⟩,⟨Z758,Z1598,Z2625,Z3743⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3998,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z944,(R u37 Z1907 37),(R u120 Z2893 120)⟩,⟨⟨(R u71 Z362 71),(R Z4141 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1149 7),Z2230,Z3158⟩,⟨(R Z594 u74 74),Z1390,Z2480,Z3415⟩,⟨Z779,(R Z1655 u94 94),(R u60 Z2662 60),Z3821⟩⟩,⟨⟨⟨Z182,Z4039,Z182,Z182⟩,Z982,(R u37 (R u7 Z1971 7) 37),(R u57 Z2923 57)⟩,⟨(R u65 Z427 65),Z1210,(R u101 Z2313 101),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u93 Z644 93),(R (R u93 Z1494 93) u94 94),(R u121 Z2525 121),Z3506⟩,⟨Z802,(R u106 Z1753 106),(R u37 Z2712 37),Z3920⟩⟩,⟨⟨⟨Z290,Z4077,Z290,Z290⟩,Z1019,(R u120 Z2051 120),(R u121 Z2944 121)⟩,⟨Z509,(R u57 (R u26 Z1239 26) 57),Z2383,Z3293⟩,⟨(R u7 Z710 7),(R Z1579 u29 29),(R Z2589 u122 122),Z3647⟩,⟨Z864,(R Z1839 u164 164),Z2786,(R Z3952 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3959,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u26 Z879 26),Z1846,(R u120 Z2793 120)⟩,⟨⟨(R Z296 u69 69),(R Z4088 u107 107),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1050,(R u120 Z2056 120),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z520,(R u121 (R u93 Z1274 93) 121),Z2392,(R u120 Z3304 120)⟩,⟨(R u7 Z723 7),Z1584,Z2600,Z3666⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3982,(R u1 Z44 1),(R u1 Z44 1)⟩,Z917,(R u101 Z1889 101),(R u120 Z2839 120)⟩,⟨⟨(R u71 Z332 71),Z4118,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1124 u94 94),Z2181,(R u57 Z3116 57)⟩,⟨(R (R Z571 u28 28) u140 140),(R (R Z1364 u28 28) u155 155),Z2442,Z3352⟩,⟨Z768,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2644,Z3753⟩⟩,⟨⟨⟨Z158,(R Z4006 u22 22),Z158,Z158⟩,Z952,(R u37 Z1913 37),(R u120 Z2903 120)⟩,⟨⟨(R u71 Z368 71),Z4148,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1171 71),Z2241,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R Z623 u5 5) u29 29),Z1426,Z2486,Z3430⟩,⟨Z788,(R u101 (R u65 Z1698 65) 101),(R u120 Z2679 120),Z3866⟩⟩,⟨⟨⟨Z187,Z4045,Z187,Z187⟩,Z999,(R u101 (R u71 Z1999 71) 101),(R u57 Z2928 57)⟩,⟨Z451,Z1219,(R Z2325 u110 110),Z3247⟩,⟨(R (R Z675 u30 30) u142 142),(R u93 Z1499 93),Z2548,Z3551⟩,⟨Z809,Z1761,(R u101 Z2742 101),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3965,(R u65 Z23 65),(R u65 Z23 65)⟩,Z891,Z1865,Z2798⟩,⟨⟨(R u7 Z314 7),Z4100,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1056,(R u57 Z2076 57),(R u57 Z3012 57)⟩,⟨(R Z541 u107 107),(R u121 (R u93 Z1280 93) 121),Z2406,(R Z3313 u124 124)⟩,⟨(R u71 Z739 71),Z1589,Z2610,Z3690⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3988,(R u65 Z67 65),(R u65 Z67 65)⟩,Z924,(R u101 Z1895 101),Z2858⟩,⟨⟨(R u7 Z339 7),Z4122,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1128 u94 94),(R Z2191 u171 171),(R u121 Z3137 121)⟩,⟨Z579,Z1374,(R (R Z2460 u64 64) u176 176),Z3384⟩,⟨Z772,Z1641,(R u60 Z2649 60),Z3810⟩⟩,⟨⟨⟨(R Z162 u3 3),(R Z4011 u22 22),(R Z162 u3 3),(R Z162 u3 3)⟩,Z964,(R u101 Z1935 101),(R u120 Z2908 120)⟩,⟨⟨Z387,Z4156,Z387,Z387⟩,Z1177,(R u106 Z2262 106),(R (R (R Z3209 u94 94) u110 110) u122 122)⟩,⟨Z629,(R (R Z1443 u90 90) u124 124),(R u57 Z2493 57),Z3469⟩,⟨Z795,Z1724,(R u120 Z2686 120),Z3900⟩⟩,⟨⟨⟨Z191,Z4067,Z191,Z191⟩,Z1005,Z2026,(R u121 Z2937 121)⟩,⟨(R Z462 u42 42),(R u120 Z1223 120),Z2343,Z3258⟩,⟨(R (R Z699 u74 74) u94 94),Z1560,(R (R Z2563 u58 58) u178 178),Z3612⟩,⟨(R Z833 u145 145),(R (R Z1788 u3 3) u33 33),Z2758,(R Z3941 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3970,(R u65 Z32 65),(R u65 Z32 65)⟩,Z903,Z1869,Z2817⟩,⟨⟨(R u71 Z319 71),(R Z4106 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u93 Z1067 93),(R u121 (R u106 Z2100 106) 121),(R u121 Z3036 121)⟩,⟨Z548,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2418,Z3321⟩,⟨(R u71 Z746 71),(R u93 Z1594 93),(R Z2618 u179 179),Z3701⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3993,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z938 u3 3),(R u101 (R Z1904 u69 69) 101),(R u120 Z2890 120)⟩,⟨⟨(R u7 Z343 7),Z4130,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1139 7),Z2223,(R u121 (R u93 Z3144 93) 121)⟩,⟨Z591,Z1386,Z2468,Z3390⟩,⟨Z776,Z1652,(R u60 Z2656 60),Z3817⟩⟩,⟨⟨⟨Z179,Z4035,Z179,Z179⟩,Z971,(R Z1957 u110 110),(R u57 Z2919 57)⟩,⟨⟨(R u1 Z401 1),Z4167,(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R Z1205 u22 22) u56 56),Z2276,Z3226⟩,⟨(R u93 Z637 93),(R u93 Z1489 93),(R u121 Z2516 121),Z3500⟩,⟨Z799,(R u106 Z1749 106),Z2700,Z3914⟩⟩,⟨⟨⟨Z285,Z4072,Z285,Z285⟩,Z1011,Z2048,(R u121 Z2941 121)⟩,⟨Z499,(R u120 Z1227 120),(R Z2351 u42 42),Z3262⟩,⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z1572,Z2583,Z3641⟩,⟨(R u65 Z849 65),Z1818,(R u120 Z2781 120),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3975,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z912 u90 90),(R u37 Z1879 37),(R u120 Z2833 120)⟩,⟨⟨(R u71 Z327 71),Z4112,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1109,(R (R (R u106 (R Z2166 u74 74) 106) u110 110) u122 122),Z3105⟩,⟨Z559,Z1353,(R Z2434 u107 107),Z3325⟩,⟨Z761,Z1604,Z2627,Z3745⟩⟩,⟨⟨⟨Z141,(R Z4000 u22 22),Z141,Z141⟩,Z945,(R u37 Z1908 37),(R u120 Z2895 120)⟩,⟨⟨(R u71 Z364 71),(R Z4142 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1161 71),(R u60 Z2231 60),Z3166⟩,⟨(R Z595 u74 74),Z1391,(R Z2482 u110 110),Z3420⟩,⟨Z780,(R Z1656 u94 94),(R u60 Z2667 60),Z3823⟩⟩,⟨⟨⟨Z183,Z4040,Z183,Z183⟩,(R (R Z992 u28 28) u148 148),(R u37 (R u7 Z1973 7) 37),(R u57 Z2924 57)⟩,⟨(R u65 Z431 65),(R u120 Z1212 120),(R u101 Z2316 101),(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z647 u69 69),(R (R u93 Z1495 93) u94 94),(R u121 Z2529 121),Z3519⟩,⟨Z803,Z1754,(R u37 Z2714 37),(R Z3924 u107 107)⟩⟩,⟨⟨⟨Z291,Z4078,Z291,Z291⟩,Z1020,Z2052,(R (R u121 Z2945 121) u122 122)⟩,⟨Z512,(R u57 (R u26 Z1244 26) 57),Z2385,Z3294⟩,⟨(R u7 Z713 7),(R u93 Z1580 93),(R Z2591 u122 122),Z3651⟩,⟨(R u26 Z866 26),(R Z1840 u164 164),Z2788,Z3953⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469651 ok2469651)
