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
private def s2469651 : Store4 := (node (node (node (node (node (lf 1335429) (lf 6510288969) (lf 1335429) (lf 1335429)) (node (lf 10805829787) (lf 15906676941) (lf 10805829787) (lf 10805829787)) (node (lf 129754184581260) (lf 141304358772929) (lf 129754184581260) (lf 129754184581260)) (lf 12953575583)) (node (node (lf 13758603405) (lf 140202833862815) (lf 13758603405) (lf 13758603405)) (node (lf 88521223381137) (lf 1153052362330144944) (lf 88521223381137) (lf 88521223381137)) (node (lf 106114751783081) (lf 3178833) (lf 106114751783081) (lf 106114751783081)) (lf 4362469408)) (node (node (lf 1946361877) (lf 59930430971941) (lf 1946361877) (lf 1946361877)) (node (lf 11342749829) (lf 1728691) (lf 11342749829) (lf 11342749829)) (node (lf 1466531) (lf 105564391079976) (lf 1466531) (lf 1466531)) (lf 8560262142083443753096)) (node (node (lf 972878685320454280) (lf 7047274597) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 22542605918217) (lf 8389492828) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115288604825) (lf 1884262) (lf 106115288604825) (lf 106115288604825)) (lf 1008921229187940496))) (node (node (node (lf 1122313) (lf 15101272265) (lf 1122313) (lf 1122313)) (node (lf 12819095707) (lf 15906676941) (lf 12819095707) (lf 12819095707)) (node (lf 7449468967) (lf 1157564759124213952) (lf 7449468967) (lf 7449468967)) (lf 140200686117047)) (node (node (lf 11678236816) (lf 123710025113761) (lf 11678236816) (lf 11678236816)) (node (lf 123708011454621) (lf 1153051262549885104) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953460881) (lf 3309935) (lf 12953460881) (lf 12953460881)) (lf 1153027620231053472)) (node (node (lf 100615582834835) (lf 1062977070778040516) (lf 100615582834835) (lf 100615582834835)) (node (lf 56628003282983) (lf 16577781943) (lf 56628003282983) (lf 56628003282983)) (node (lf 409620) (lf 105565330604086) (lf 409620) (lf 409620)) (lf 15705260236)) (node (node (lf 120407060603027) (lf 7047258153) (lf 120407060603027) (lf 120407060603027)) (node (lf 8560118009301034107016) (lf 2089087) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12013887643) (lf 138551887888456) (lf 12013887643) (lf 12013887643)) (lf 14497235140))) (node (node (node (lf 92919001325701) (lf 14698569883) (lf 92919001325701) (lf 92919001325701)) (node (lf 53330676293661) (lf 16040943847) (lf 53330676293661) (lf 53330676293661)) (node (lf 11745452199) (lf 3244303) (lf 11745452199) (lf 11745452199)) (lf 12819292319)) (node (node (lf 5436219409) (lf 1153045214162190496) (lf 5436219409) (lf 5436219409)) (node (lf 123708011454609) (lf 2023651) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953460905) (lf 92369177608216) (lf 12953460905) (lf 12953460905)) (lf 15369576645)) (node (node (lf 1253401) (lf 1062977070777794724) (lf 1253401) (lf 1253401)) (node (lf 100617059360931) (lf 2072827) (lf 100617059360931) (lf 100617059360931)) (node (lf 34088551858198) (lf 1572928) (lf 34088551858198) (lf 34088551858198)) (lf 1062963875027648652)) (node (node (lf 10738704538) (lf 15638241481) (lf 10738704538) (lf 10738704538)) (node (lf 15771984035) (lf 9445881521099733975230) (lf 15771984035) (lf 15771984035)) (lf 137451705548954) (lf 770136))) (node (node (node (lf 900812294115631236) (lf 1826911) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 123705863954589) (lf 140203773485287) (lf 123705863954589) (lf 123705863954589)) (node (lf 16040583343) (lf 3326247) (lf 16040583343) (lf 16040583343)) (lf 9371810785588483047582)) (node (node (lf 11879587985) (lf 15772475619) (lf 11879587985) (lf 11879587985)) (node (lf 8338730055520019054755) (lf 2056403) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 450611) (lf 109961363914776) (lf 450611) (lf 450611)) (lf 57180510879817)) (node (node (lf 396330512580509704) (lf 6980165670) (lf 396330512580509704) (lf 396330512580509704)) (node (lf 1035923583082487970) (lf 2072701) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 9076653868811560468630) (lf 139650862661696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14027432137)) (node (node (lf 4228128799) (lf 1941613) (lf 4228128799) (lf 4228128799)) (node (lf 15906152589) (lf 17249067261) (lf 15906152589) (lf 15906152589)) (lf 35738356211743) (lf 6510288921)))) (node (node (node (node (lf 1335443) (lf 53332287234073) (lf 1335443) (lf 1335443)) (node (lf 10805829783) (lf 1941733) (lf 10805829783) (lf 10805829783)) (node (lf 3288719399) (lf 17249050817) (lf 3288719399) (lf 3288719399)) (lf 17114341567)) (node (node (lf 148437157003280) (lf 1843297) (lf 148437157003280) (lf 148437157003280)) (node (lf 106113677893785) (lf 1071986469257216176) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953460911) (lf 3293521) (lf 12953460911) (lf 12953460911)) (lf 869299194036617376)) (node (node (lf 1237015) (lf 7248609381) (lf 1237015) (lf 1237015)) (node (lf 15369314469) (lf 1126035161941164210) (lf 15369314469) (lf 15369314469)) (node (lf 1466515) (lf 1376296) (lf 1466515) (lf 1466515)) (lf 1794253)) (node (node (lf 87421711769747) (lf 7047274569) (lf 87421711769747) (lf 87421711769747)) (node (lf 468396903785332744) (lf 17181942010) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 105565532897448) (lf 2064508) (lf 105565532897448) (lf 105565532897448)) (lf 1794259))) (node (node (node (lf 40134926016521) (lf 15101272217) (lf 40134926016521) (lf 40134926016521)) (node (lf 53330676293663) (lf 16980484301) (lf 53330676293663) (lf 53330676293663)) (node (lf 7449600047) (lf 3227913) (lf 7449600047) (lf 7449600047)) (lf 140200686117039)) (node (node (lf 1187857) (lf 1153045214564909264) (lf 1187857) (lf 1187857)) (node (lf 106113677861009) (lf 1007667) (lf 106113677861009) (lf 106113677861009)) (node (lf 1581233) (lf 3342703) (lf 1581233) (lf 1581233)) (lf 9445602264933327044768)) (node (node (lf 100615985504407) (lf 1062977070778040484) (lf 100615985504407) (lf 100615985504407)) (node (lf 56628540153895) (lf 8523849851) (lf 56628540153895) (lf 56628540153895)) (node (lf 294932) (lf 1490998) (lf 294932) (lf 294932)) (lf 15906513101)) (node (node (lf 14698127515) (lf 7047028777) (lf 14698127515) (lf 14698127515)) (node (lf 11745452195) (lf 69827176546366) (lf 11745452195) (lf 11745452195)) (lf 104465551409306) (lf 1769682))) (node (node (node (lf 92919001391241) (lf 16846119067) (lf 92919001391241) (lf 92919001391241)) (node (lf 53330676293657) (lf 17114718443) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819226795) (lf 3260687) (lf 12819226795) (lf 12819226795)) (lf 17114325175)) (node (node (lf 10805715085) (lf 15504023779) (lf 10805715085) (lf 10805715085)) (node (lf 8265006124671624741008) (lf 2023635) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 11879653521) (lf 100065759117336) (lf 11879653521) (lf 11879653521)) (lf 15369609413)) (node (node (lf 18143619768341) (lf 1892455) (lf 18143619768341) (lf 18143619768341)) (node (lf 127005875298467) (lf 2089211) (lf 127005875298467) (lf 127005875298467)) (node (lf 7010591510958326464662) (lf 109964048269376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1712209)) (node (node (lf 87971467575436) (lf 15638241449) (lf 87971467575436) (lf 87971467575436)) (node (lf 1925291) (lf 9445881521099197104318) (lf 1925291) (lf 1925291)) (lf 137450900242586) (lf 6308954134))) (node (node (node (lf 9731940485) (lf 8523620447) (lf 9731940485) (lf 9731940485)) (node (lf 106113677910169) (lf 1144045712696983726) (lf 106113677910169) (lf 106113677910169)) (node (lf 1369121227842846736) (lf 3178801) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 1581121)) (node (node (lf 14027202705) (lf 15504007331) (lf 14027202705) (lf 14027202705)) (node (lf 1351717) (lf 2056371) (lf 1351717) (lf 1351717)) (node (lf 1499315) (lf 105563585773596) (lf 1499315) (lf 1499315)) (lf 48383880929288)) (node (node (lf 396334361072533512) (lf 9076870068535266394310) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 1035927981531652258) (lf 68727732019293) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 106115288719529) (lf 1638472) (lf 106115288719529) (lf 106115288719529)) (lf 14027432081)) (node (node (lf 4228112407) (lf 15906726117) (lf 4228112407) (lf 4228112407)) (node (lf 96768433094796) (lf 141304359002305) (lf 96768433094796) (lf 96768433094796)) (lf 11732696719070564040734) (lf 729161)))) (node (node (node (node (lf 10872832132) (lf 6510288921) (lf 10872832132) (lf 10872832132)) (node (lf 12819112095) (lf 2072813) (lf 12819112095) (lf 12819112095)) (node (lf 4228259887) (lf 141304224555201) (lf 4228259887) (lf 4228259887)) (lf 106115691372719)) (node (node (lf 1302673) (lf 436900847076180000) (lf 1302673) (lf 1302673)) (node (lf 106113677893777) (lf 1153052362329948336) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953460905) (lf 3318163) (lf 12953460905) (lf 12953460905)) (lf 1153027620231119024)) (node (node (lf 2080579607) (lf 59380608049188) (lf 2080579607) (lf 2080579607)) (node (lf 15369281669) (lf 17114783975) (lf 15369281669) (lf 15369281669)) (node (lf 3422855189) (lf 109962437656616) (lf 3422855189) (lf 3422855189)) (lf 1925325)) (node (node (lf 10671595675) (lf 7047274537) (lf 10671595675) (lf 10671595675)) (node (lf 8560081976655523119240) (lf 16980590828) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 101717040758936) (lf 2080894) (lf 101717040758936) (lf 101717040758936)) (lf 1728659))) (node (node (node (lf 40134926082057) (lf 14564270233) (lf 40134926082057) (lf 40134926082057)) (node (lf 35736342732825) (lf 1957999) (lf 35736342732825) (lf 35736342732825)) (node (lf 11879702695) (lf 3293449) (lf 11879702695) (lf 11879702695)) (lf 140200686117023)) (node (node (lf 3288473609) (lf 1153045214564909216) (lf 3288473609) (lf 3288473609)) (node (lf 123705863905425) (lf 999474) (lf 123705863905425) (lf 123705863905425)) (node (lf 1450129) (lf 3252619) (lf 1450129) (lf 1450129)) (lf 1153027619828400288)) (node (node (lf 86871620378770) (lf 1044961022799544484) (lf 86871620378770) (lf 86871620378770)) (node (lf 1324087980348211239) (lf 16980599019) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1499191) (lf 109963377180726) (lf 1499191) (lf 1499191)) (lf 15906480325)) (node (node (lf 981871590655615122) (lf 15638257893) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1433771) (lf 69827176415294) (lf 1433771) (lf 1433771)) (lf 137451705614506) (lf 1720516))) (node (node (node (lf 110512261243017) (lf 1126021967331868826) (lf 110512261243017) (lf 110512261243017)) (node (lf 53330676293649) (lf 17114718439) (lf 53330676293649) (lf 53330676293649)) (node (lf 12819226791) (lf 3293455) (lf 12819226791) (lf 12819226791)) (lf 17114325167)) (node (node (lf 10805715081) (lf 15772459235) (lf 10805715081) (lf 10805715081)) (node (lf 11208532131) (lf 2023603) (lf 11208532131) (lf 11208532131)) (node (lf 12953460881) (lf 105563317338136) (lf 12953460881) (lf 12953460881)) (lf 15369543813)) (node (node (lf 13745439023113) (lf 7382827111) (lf 13745439023113) (lf 13745439023113)) (node (lf 127005875364007) (lf 2056427) (lf 127005875364007) (lf 127005875364007)) (node (lf 9076653869361651925158) (lf 125357211287616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 53331750363153)) (node (node (lf 10537353356) (lf 15638012073) (lf 10537353356) (lf 10537353356)) (node (lf 15906201765) (lf 9445881518900173848766) (lf 15906201765) (lf 15906201765)) (lf 1564735) (lf 720918))) (node (node (node (lf 10537279629) (lf 6510338079) (lf 10537279629) (lf 10537279629)) (node (lf 123705863954585) (lf 17248936169) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953460911) (lf 3277119) (lf 12953460911) (lf 12953460911)) (lf 4362584112)) (node (node (lf 10403111059) (lf 15772442787) (lf 10403111059) (lf 10403111059)) (node (lf 6778331173) (lf 1859795) (lf 6778331173) (lf 6778331173)) (node (lf 12282388643) (lf 1277980) (lf 12282388643) (lf 12282388643)) (lf 57180510822408)) (node (node (lf 972878685320454294) (lf 9076870068535266394278) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1384489) (lf 8389607532) (lf 1384489) (lf 1384489)) (node (lf 106115288719513) (lf 1835104) (lf 106115288719513) (lf 106115288719513)) (lf 15101206729)) (node (node (lf 6375596055) (lf 1941739) (lf 6375596055) (lf 6375596055)) (node (lf 129754184630436) (lf 17249067233) (lf 129754184630436) (lf 129754184630436)) (lf 12953575607) (lf 5973286937)))) (node (node (node (node (lf 13221798021) (lf 5973286937) (lf 13221798021) (lf 13221798021)) (node (lf 10671579287) (lf 1941709) (lf 10671579287) (lf 10671579287)) (node (lf 7449485359) (lf 17248821441) (lf 7449485359) (lf 7449485359)) (lf 106115691372703)) (node (node (lf 1433745) (lf 436899747296051232) (lf 1433745) (lf 1433745)) (node (lf 123705863938193) (lf 1153052362061512880) (lf 123705863938193) (lf 123705863938193)) (node (lf 1450153) (lf 3285391) (lf 1450153) (lf 1450153)) (lf 1153027620231119008)) (node (node (lf 3691192343) (lf 6980149284) (lf 3691192343) (lf 3691192343)) (node (lf 1368103) (lf 17114783927) (lf 1368103) (lf 1368103)) (node (lf 409636) (lf 138549740404776) (lf 409636) (lf 409636)) (lf 1925339)) (node (node (lf 10537361555) (lf 7047258185) (lf 10537361555) (lf 10537361555)) (node (lf 8560118009301034123400) (lf 17181941996) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 105565532782744) (lf 125357748158536) (lf 105565532782744) (lf 105565532782744)) (lf 14698569875))) (node (node (node (lf 1188972293469110281) (lf 123159866572952) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 53328528777241) (lf 201219084509230) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819243183) (lf 3162383) (lf 12819243183) (lf 12819243183)) (lf 12819292335)) (node (node (lf 5435957257) (lf 1153045214564843680) (lf 5435957257) (lf 5435957257)) (node (lf 123708011454617) (lf 2056439) (lf 123708011454617) (lf 123708011454617)) (node (lf 106114751733905) (lf 3187075) (lf 106114751733905) (lf 106114751733905)) (lf 13758963909)) (node (node (lf 100066162565266) (lf 1062975421309026468) (lf 100066162565266) (lf 100066162565266)) (node (lf 127005875314855) (lf 16980599003) (lf 127005875314855) (lf 127005875314855)) (node (lf 34088551858214) (lf 138550679928886) (lf 34088551858214) (lf 34088551858214)) (lf 13758931085)) (node (node (lf 88521223397517) (lf 15638257833) (lf 88521223397517) (lf 88521223397517)) (node (lf 1400995) (lf 9445881521099734106302) (lf 1400995) (lf 1400995)) (lf 137451705614490) (lf 1769668))) (node (node (node (lf 900803498022609028) (lf 68725987057693) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 106113677910173) (lf 17114718383) (lf 106113677910173) (lf 106113677910173)) (node (lf 16040452263) (lf 3309863) (lf 16040452263) (lf 16040452263)) (lf 17114325151)) (node (node (lf 14026940553) (lf 15369789603) (lf 14026940553) (lf 14026940553)) (node (lf 11476983971) (lf 2056419) (lf 11476983971) (lf 11476983971)) (node (lf 1466419) (lf 1245208) (lf 1466419) (lf 1466419)) (lf 1638599)) (node (node (lf 396334361072549908) (lf 60480119693350) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 819750800968704162) (lf 2056411) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 9076653869361651925142) (lf 138551351017536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 184724396580880)) (node (node (lf 10738704524) (lf 9224444023324234498218) (lf 10738704524) (lf 10738704524)) (node (lf 15906201741) (lf 9408965512754617893054) (lf 15906201741) (lf 15906201741)) (lf 35738356211759) (lf 794713))) (node (node (node (lf 10537246853) (lf 140202833862875) (lf 10537246853) (lf 10537246853)) (node (lf 123708011454623) (lf 16040927441) (lf 123708011454623) (lf 123708011454623)) (node (lf 1450159) (lf 3350935) (lf 1450159) (lf 1450159)) (lf 4362584096)) (node (node (lf 945853788618670227) (lf 1876069) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 15369281699) (lf 1859763) (lf 15369281699) (lf 15369281699)) (node (lf 12282388627) (lf 100066832859176) (lf 12282388627) (lf 12282388627)) (lf 468422745127460872)) (node (node (lf 972878684850667656) (lf 9076843046387410583718) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 26940786663461) (lf 8389607516) (lf 26940786663461) (lf 26940786663461)) (node (lf 101717107875993) (lf 1867876) (lf 101717107875993) (lf 101717107875993)) (lf 15101206673)) (node (node (lf 6375858207) (lf 15906726117) (lf 6375858207) (lf 6375858207)) (node (lf 129754184630412) (lf 17249067201) (lf 129754184630412) (lf 129754184630412)) (lf 12953575599) (lf 729113)))))
set_option maxRecDepth 524288 in
private def p2469651 : Prog := (q (q (ReplayFast.packedGroup 6 0x2660d481a7024a0592041c271072102060d681a7030e0482033c1b1022900fe07c82ae8037026400d83550002020406280050286019c0f28083049a00fc0f9834900860b940ba815081030004158832f010206d40e7800500ce0eba04cc01b06aa0a0c15880a7065e02641b6811f01da03fc00f806f039e0212040c1ed057a078c07c824e80370ac4000801b039e001403382b30435006e13480bd003e01d4040824500d6007c13c811f075a040407683150052076c00d40a7814e0b3a055c1ad034a02ac0bf428985aa0a22145c2730551023e0498205042e0b7c1458105011e089c03f803103f205ea030c06100bd0ec613182588047008c14743af80660212041c14301050c8613a80c303620e72140c285050100ce03a803300e101e60b3815680af01e402b42b380420074159418f831e0c840eb4281850209221cac2d7058509ee11a827a865706d40f74311846609b419382490476001e003800485d70c4419542cb8592033c0ac41cd84da07320ccc237033108ee164823a83a3074416a81c885730b2c17541e785920e52041c0670106086c01f80210572079c0e842a985060aa21bac28d054504b6087812d06e90e96063800901c90cbe15c82d705aa0cba1cdc2cb055b04e4156435981760d621c5c26104a9075606181d481130e6c1b1406d82da05cc044806c83a3050c03381d103910cbe14281ec865309a4192c0bd048d07ce192836480f701ec0f9432586ba0c6e0fb80e885670acc04242d1808607d2158c0010561060616881808617078c197424d827601241c5423b84760932181c30b001f06f4017800e85cb0b4c1814291836a0314127425f8156026c014424d81a6097a059c2850499020e0388075010600cc059428985ae0a160d981c884a306cc144825081af04ec16140b5816a035a12dc1e3039107361198283072100ee01b803b01cd06fe11c82d50521060614282e481730304194403984f20e4a000c0ef007205ac032830f000206041d282b9023e073201cc0b900ee00040c080ef017200e41d64199817e0a2412d40f984fe06fa05cc0ef000206040a08021003a07240bf831b047a0c9416a8089021e066405c811901f209da0dfc2890391002e00581be830301ac16b81cf0301072e15381cb05410eb618c80fe8653007c080402380460ca2192c2d5064909ee13d824a86330a1c18c429181e609f41488276865f01ac19743a784da0e9a1d2c1410749081e1438206864f08cc19342b385aa044a158c07700e2007c033800480c301840274035806a00620e8c0f302e503d615981ea8037006c00380f503a10756158824a82ab05f409d8154812b075404a82268437019c03a40e9843607c2026c0c101d100f601e804c810f0054074404d810e013208ac20d03dd044e16b81c88173044c08a80b8870301241c0432d842e010419643ab842e0e62030c0610106017a103c127040d0e9e11982830186092a1cbc139072d0d6609c8146808f011c0fe81f481bf04e406f819c829f08cc11b80da81bf053c06f8146858306c40f7408f811e089209ec13d0592034c0ac42038082080a0bcc2c103d5022e0bc808b033d07660ec81d0861f05041d343038286019c0b742e7827a04fc00242e3825606b2167c01d00ed0b3600681bc855f08dc127428b8126068202bc07b00ad038e00680e283470c0c17c835882a70c3c18b411d85c60b9c16682cf0516072206cc2b903d5012e0be815d02a6068c08e8123009603620a9c12502c2068a06cc13b02a6055c15782c902da03bc06c43a581de0e940e4439f82860e7c0e4432f85ae085218fc1fb03fe0ce20e7c143063d07360e680ff039e07b20e6c1cd03d90c960a0817286470b040f641518272054218fc14100090c6613e81c8862b03cc0e44311863e0c62011c32500450c3e1928322861b0c94186418f865e063a011c3150045063e187802282230c44011410f8276063a05bc111016d00e601c810e875308dc05c411f825a047c01443a781de05b21d2c2d502d90e8e07880b8874304ec1cfc2d501e605b21cec28304a10e6e16582ac82e30a0c061825082d705c415d816a85eb04e40a7418582ea06a2097c187030a00a2090c12f02410bce17a82af05e50e660c8814685bf0b2c16f432d83220522176c2cb05d90c2e196830a872f01040a441bf83aa06fa189c28d0549080e1018312872b033c0aa432784da092a18ec08d033d0c4e047800d00b5096e0d9824e840f00840804059801a081c02c417b804605ec1898327063907a60d981e8826b0a4411c825a824704d4091802887270b2c16e40e181c20332017c1bd005e06e20c8c2ab05bd063e0c7802900ca06440b7418f81da063a1c8c1b104910e2e0338382831f063c0b6431b832a0c6a0c0c0ef02e505fe0bf8180810b05bc0b9808507150e3e15e81ea871b039c05a80e88717044c014438984c2091a0c0c1810051043e0878085005104860908028870f078c0f5438584920af40f4438383ca00fa1b3c34504e60d9a1c0c20d00bd0dfe0f281ea86fb00dc0724225842e089205bc0b701b50dee09581a886f3032c0a743778126067a1bac01d02010dce048819e826709cc09980e9006e0aa21b8c13902910dbe0b081ac8637065c014411b8046046c187832f06350db6053809900510dae13780cf01cd07e602381f903e9) (q (ReplayFast.packedGroup 6 0x5140228123035209a41148140825302a40d44121821e02bc09b82090352048c0a2822c823f043c07ac351000203d419b40fb84c20d6c0fd800e81eb08241af8189004200b407a8129024200a40ef80fa81eb008407a815280cb01940ab40fb81f6047a0abc10300510506083818d0066047a077c02d01dd000e016800281bf019408180de825b00b4094818a82330574036c0cd00d903ee13e8287023208aa06ac13b05a2035204dc13b013501be0528097005200b418780ed020605ac0a1806f0646001c07d4119808a072207bc01d014a01da001c141000501ce035819300e605fc07b816a8127024c08e40cb851a032c0704115803e001206ac08d01aa055a032c02d02420192081c02d02520452015c12d0055037e0c7802880cb01940b740c181be0bd4081819c80eb007c060812701f605a403a40b38166047208ac0ed02d903be04680ee80f7043c0d44013823203e403d8013022704540898028832b06940d4825f02c9064e00e8072831f007403b417383fa06f2077c0d502a5000e077800300d605ca04dc0d50135063613e811e8317041c0a94189851a0e2c070407380e60cf203ac0750679025e04b833c803b007419e401f803e0cf2052c0a506790286050833c8147028c19e406580ca0cf2031c063067901be037833c80d301a419e418385d2088a07cc2e901f105ee178836482a70bbc1b2414985e60d920a2c22106c904de0e88364825b086c1b24129832a0d92090c19706c904560c683648227062c1b2410f83060d92086c18906c9041e14b836481e70a4c1b240e182420d9206ac19306c9033617f836481670be41b2409385f60d92047c1f306c90236163836480f302fc094405d817e02ca015c2d50055009605f802480070504001405b824e0a2a02bc2350219015614180d480030004029c18106c5011610f836480670a1c0e4402f838a070a016c2d306c9004609381db002100ae0798114804308dc1b2400180020d7c01081ff01720d6c01581f5008a014c02a81a1033e06ec082818e805700041af802101720d6c0ff814b06e202ec10e8263005e095412c81bd0372041c070815303ad0086102837701260684082808f067a03a402e81f906ca0d2c0bd82d30056043a000c19b00020ddc04981a1020a05d4102805101d207d40f881f906ca010c10c834b058e00840d382bb00f10086130825504b20c940f382eb019900060ff8149055604e416e834b04f200840a580bb017a0d0c000808d063a068402d8057020a00b408d4001824e0cf4000812d040e044a010c1370082051419e8247071200cc13381bf039200841ad414985b205240a38089008202ec05e8365067a0d0c0938001040e09bc0e440eb8262082c075407780ee0cf2038c071067900860d78020821b09fc14840b5821a084c05a40218042076211ec1e302760e52035c06b0679045e028831e80f3061c126807881d702bc1b740d182fe0dea00dc01b0681013e08b80e4804b034407583a880330064012804e815302a419e4233841602c6134837a813f02c404f4129855e03bc0a0828904ae04a407e421d850608ca084c12b06ca0bfc0a680dd00a20594084421384260a8a01fc0bf007d075607680fc816305fc05882e281cf0a0c1c2407b80f6039a078c23d01e209da0e5c27304f5012e057804a830b08f41d141098306069206dc139030a0de206ac27303a900ee14081ea806f0a9c0e581e10076009c01b807b871a036a02fc0d50051017610e807a801f0424007830d062d00d602e803500bd013e0f2804e817302e4160426f843e0c2a0c7c031031d08be1048386834f048417b410b82ea0bb410c826f045d038e05d826b01c5027e10581a7034a027c09141078216041c0ce410984aa096408480cc822b045413b404d824e021a008c011009902b60ef8230813b02b404e80288503079400241038206046a137c1df02fd006e00d833a819f08240f5408182b604c4040820b0349020610580808157056c06780aa83bb0a3413641c184ea07740e0426d84c6095212bc17f02d9020609780b10101032e065826504ad047e08f82a484d3027c05880288427009c0f0403385ae01ac01940b384f602ca108c21104260b0a0e3c1c70239070e0e182808103056c040417184e605c2111c2230611083e111820e83c3088c0f0422f845e0d72116c22d06b908ae115835c846308c41ae40ad815a0d72058c0b106b9027604e835c813f027c1ae40af815e0d720efc1df06b908a6114835c83bb07741ae422184420d7210fc21f06b908de17e835c84170c1c1ae420984160d720e8c30106b902a6054835c838f0c141ae40b984120d72042c1fb03e1000619e81c7038a00040e8827d01720012019c033010a01c2043c275010d020e07f8082821b043405a41e782160a3a0aac237000902ae0c381548137057c0f3406d85c602ac04d81228007000c077800100d909760c3815884a7085c1704135826a0d82126c2cb06c10916188836083cf079c1b0423b84760d820e6c1cd06c106fe0df836084730e9c1b0413d827a0d82119c32706c1035606a836081a7034c1b0421b85320d82067c0cf06c107ce162836083b709bc1b0418785920d8205bc253016d036e12980da82a309741b04121852a0d8208ac23906c103fe119836081f3094c14d40c586d60d82053c26d06c1) (ReplayFast.packedGroup 6 0x12406180ad0152028c037807501320adc15e80e101d601a4022821480130cdc0098337003a007c0008003002200ec0048263068200340b9401f866e007400880490076002413180c3024e05cc1d283b0803b000c16c83370306005400080178006050200ac0110092018c02d80ad0186049c054807701960a840f0802701f1004e0c0800302910026001800106a5000e00180130242000c0098009011a043409b80148013000c009800901ba059409b809e8013000c0098137001204340468015825a08ca004c0030026005419880a70011005603181370092016c02a80c303be044c014814502f60adc03740138006004c00a80170256082c0e380af003a012c1a7401d81b6004200bc01500060e4c13c80af0256082c1bd80d102ea077c18982b8802b007c0098039066d004e0018013015e082400a4013868604ac03180030416007c02480ad00b6030c15081df002201d40658017009e03e2001c0030636024a001c31b0006046418d800300fe03340098063025600741a7808b068d007618d82170322051c05d810f03aa0652009c011019a007c0b080490262004c01b810704bd004e00880cd003e05840248131035600dc07980128007007c00e831b000600bc066802b005a080c19b402f86d20cb419c402b80c6007c0ad80490186016c01780bf03c1007618d80650007007c18d801d005603340958003005a080c0458332805b0d1c19683308007018c02480c300b602fc150806f03c2041c001837c80570c6c004c0090056059200ec01f06d20ce41a6832d02120d14003801c8057012400ec0110262007c03180ad0186040403a80fd003a02dc00b80e4803f060401d8363003e00f410b8399017601ec04040298246021c014401f807a00ac05e803f003e02c2015c03d03da0af40f1802b050100561058014803f01ac03980a5012e05fc0364019813607ac0308019006900460c08011003e023c05a813b047a00b416180410057015c01980c08023007c021801104120e1c18c80b5002208241c380c10056026401f828101be0722021c01f009a02cc02f401f8086007c0084043869604e4044401181720044021828704fa0044016825b0172061c05a80d6808702d406081870276039c020c1e30502025406980bd030a072201cc35b022e03b2008c181066e01c405c8187016a00e4008828704fa08f40e4401180020d5c0558347030e02d404183690022010402c8043027608f40be83a102b2026406380e300cd00e6000807101720d4401c8187016a03040088041029602ec0338077047a05f403c839f000903be0d1811c81db09ac16640b986960d6405c40eb841e0e1a073c02d0585029e1cb833e80e3029c05a806300e202cc1078387037e0262001c14f000503860aa800281bf07a4001405780ae000a03cc0790005032e0e58002818b039c0014025804a000a061c0c30005015602a800281830a4400140bf84a2000a02ec05d000502f605f80028107020c00140b9843a000a05ac0ff000502ce0e68002814f029c001403f807e000a02dc05b000502c61578002815b05c400140a98642000a051c27b0005026e195800281330a1400140958332000a040c39d0005001e003836680f709c400140778366000a03ac1b5000501c6124800280df092c0014067849e000a031c283000501261398002807b06c4001402f8266000a00fc003030e03fc053802f039a0a0c0db8291048a0b9c09a8049070608440e44011815201c403b803d003e0074097813d000a04fc008405f8006023c07f80a70506038410e802f016a0542028c0670005013611c8002807702e40014007847e000e003831b000500561bd80ad02fd004612e806300bd001e08f8343000e014c001839b0695001e0378209024e057c0088275002a01341c0800703810046037815f041206dc02881db002208ec01d4051829a014407d835e80df01bc19b800106a101be0758053066e01bc040834a80df000c105839701ea02a4085406d805203b40b5400380da000c03a832d0161000e0368003019a01ec04b80a50052041c077812b00a201ba036c075000602c41af806d012a02f41d58009819a04ac0044095812a0cda032c13b00c90256036800302ba0d2c045c10f005a0374066812b019606540a982b5020501b6001808b00da0cc409280cd021e0692036c06d0005022e001833702c20d0a043c107054101be08780cd00dd01fe051807b819a04ac03d406581ee019203ac07506c501be037809880eb024c0014009834a06b40528112800702cc1a8800106c60d4409480b106be000c19b8075042e094c0c88241028d000e19b80090006085c0c881470176021c1ad807f0695021e10b809103420dcc08280dd0116046c01881f7044d000e121812700060b6c156835b0696057c0434003848609e40938191028e02ec00181010286026a03fc15f009900260048336801f01fc08d40098486080409380dd012a03041a581bd001e057c00480c481830b6c156409b803a019204ac201012a0374060834b001e026a001c003022a0402060c201011603040bb83030221021e106801504ea021c1c081ef000f0e340034075814201d40e740a18142037a0a4c00106ad0506196801a82530d0c08fc32906bd0286050806481eb049409440b181ea04dc08f81410292041c0584141826e))) (q (ReplayFast.packedGroup 3 0x1c10480cf03ca0062004c001000e082406280c301960262003c05303ee0044003800904ca002c074825504b207d404280c900fa008a004c00100a20d6a003c1f7001a001c10b809106e606841138031020a003c11240078012001c1a1801104c6018c02481270372074c1ba826c800f00040318051000e0d14061806f057e0282006c00306a1002600182d9030600541a14001866e0004001800d066a004c01d811706a6000c19a8047069200240b380d48027000c0068009002603bc1ab40138006005c19a400d800600440938049001a018c19a800901520d4c0778357065a00840ee82a0801b000c00d80630012) (q (ReplayFast.packedGroup 1 0x26c06c81ef02f20e3c00280990006000413e80070412009402e80f1013a0a7414f82308007000c005400986860004003822f00920022005c1630002) (ReplayFast.packedGroup 0 0x4003803b00120374117820906fe))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469651 : (runProg 5 (evenMask 217) (s2469651,get4 s2469651 0) p2469651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  intro h3 h22 h26 h28 h30 h33 h58 h60 h64 h74 h93 h94 h106 h107 h110 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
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
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u29 := (R u93 Z1447 93)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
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
  have u67 := (R u33 Z3913 33)
  have u86 := (R u33 (R Z4003 u22 22) 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u43 := (R (R u33 Z4087 33) u107 107)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u59 := (R u60 (R u57 (R u43 Z3002 43) 57) 60)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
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
  have good : Claims4 f s2469651 := ⟨⟨⟨⟨⟨(R u65 Z22 65),(R u60 Z2240 60),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z733 71),(R u120 Z2791 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R u86 Z1128 86) u94 94),Z3300,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,(R u93 Z1582 93)⟩,⟨⟨(R u86 Z293 86),Z2418,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z795,(R u120 Z2907 120),Z795,Z795⟩,⟨Z1213,Z3689,Z1213,Z1213⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨⟨(R u26 Z452 26),Z2554,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u86 Z902 86),(R u121 Z2944 121),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z3984,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z1870⟩,⟨⟨(R Z598 u74 74),(R u60 Z2649 60),(R Z598 u74 74),(R Z598 u74 74)⟩,⟨Z973,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z973,Z973⟩,⟨Z1437,(R u33 Z4093 33),Z1437,Z1437⟩,(R Z2059 u103 103)⟩⟩,⟨⟨⟨Z141,(R u106 Z2260 106),Z141,Z141⟩,⟨(R u71 Z745 71),(R u86 Z2798 86),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1148 7),(R Z3313 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z1586⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z2470,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z800,(R u120 Z2911 120),Z800,Z800⟩,⟨(R u86 Z1222 86),Z3824,(R u86 Z1222 86),(R u86 Z1222 86)⟩,(R Z1656 u94 94)⟩,⟨⟨Z522,(R Z2588 u122 122),Z522,Z522⟩,⟨Z924,(R u121 Z3040 121),Z924,Z924⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z4035,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩,⟨⟨Z632,(R u60 Z2662 60),Z632,Z632⟩,⟨Z1022,Z3211,Z1022,Z1022⟩,⟨(R u93 Z1490 93),Z4112,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R (R u106 Z2164 106) u110 110) u122 122)⟩⟩,⟨⟨⟨Z181,(R u101 Z2320 101),Z181,Z181⟩,⟨Z774,(R u120 Z2833 120),Z774,Z774⟩,⟨(R u71 Z1167 71),Z3385,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u93 Z1591 93)⟩,⟨⟨(R u7 Z344 7),(R Z2487 u110 110),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z804,(R u121 Z2936 121),Z804,Z804⟩,⟨(R u120 Z1226 120),Z3940,(R u120 Z1226 120),(R u120 Z1226 120)⟩,(R u106 Z1752 106)⟩,⟨⟨Z546,(R Z2593 u122 122),Z546,Z546⟩,⟨Z954,(R u121 (R u93 Z3138 93) 121),Z954,Z954⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R u33 Z4065 33),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,(R Z1957 u110 110)⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R u120 Z2685 120),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R u86 Z1056 86),Z3260,(R u86 Z1056 86),(R u86 Z1056 86)⟩,(R (R u93 Z1497 93) u94 94),(R (R (R u43 (R (R Z2191 u35 35) u41 41) 43) u59 59) u171 171)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z2382,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z788,Z2843,Z788,Z788⟩,⟨(R u71 Z1175 71),Z3506,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z1604⟩,⟨⟨(R u71 Z368 71),(R u121 Z2525 121),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z859,(R u121 Z2940 121),Z859,Z859⟩,⟨(R u57 (R u26 Z1239 26) 57),Z3948,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,(R (R (R Z1839 u34 34) u35 35) u164 164)⟩,⟨⟨(R (R Z570 u28 28) u140 140),(R (R (R (R Z2618 u35 35) u49 49) u59 59) u179 179),(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,⟨(R Z966 u67 67),Z3158,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1393,Z4078,Z1393,Z1393⟩,(R u120 Z2049 120)⟩,⟨⟨(R u7 Z713 7),Z2753,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u86 Z1121 86),(R u120 Z3292 120),(R u86 Z1121 86),(R u86 Z1121 86)⟩,Z1559,(R u43 Z2230 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2241,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z736 71),(R u120 (R u86 Z2792 86) 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u7 Z1135 7),(R u120 Z3305 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u93 Z1583 93)⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z2435,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z796,(R u120 Z2908 120),Z796,Z796⟩,⟨(R u120 Z1217 120),Z3694,(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R Z1653 u94 94)⟩,⟨⟨Z493,(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),Z493,Z493⟩,⟨(R u86 Z903 86),(R (R u121 Z2945 121) u122 122),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R u33 Z3985 33),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u101 Z1891 101)⟩,⟨⟨Z626,(R u60 Z2655 60),Z626,Z626⟩,⟨(R (R Z994 u28 28) u148 148),(R (R (R Z3207 u94 94) u110 110) u122 122),(R (R Z994 u28 28) u148 148),(R (R Z994 u28 28) u148 148)⟩,⟨(R (R Z1442 u90 90) u124 124),(R u33 Z4099 33),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,(R u121 (R u106 Z2096 106) 121)⟩⟩,⟨⟨⟨Z160,(R u106 Z2262 106),Z160,Z160⟩,⟨Z768,(R u86 Z2799 86),Z768,Z768⟩,⟨(R u7 Z1149 7),Z3353,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z1588⟩,⟨⟨Z334,(R Z2482 u110 110),Z334,Z334⟩,⟨Z801,(R u57 Z2925 57),Z801,Z801⟩,⟨(R u120 (R u86 Z1223 86) 120),Z3825,(R u120 (R u86 Z1223 86) 120),(R u120 (R u86 Z1223 86) 120)⟩,Z1657⟩,⟨⟨Z525,(R Z2589 u122 122),Z525,Z525⟩,⟨Z926,(R u57 Z3106 57),Z926,Z926⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u33 Z4036 33),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩,(R u101 Z1934 101)⟩,⟨⟨(R u93 Z635 93),(R u60 Z2667 60),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u86 Z1050 86),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u86 Z1050 86),(R u86 Z1050 86)⟩,(R (R u93 Z1494 93) u94 94),(R (R (R u106 (R Z2166 u74 74) 106) u110 110) u122 122)⟩⟩,⟨⟨⟨Z184,(R u101 Z2322 101),Z184,Z184⟩,⟨Z777,(R u120 Z2834 120),Z777,Z777⟩,⟨(R u71 Z1169 71),Z3386,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u93 Z1592 93)⟩,⟨⟨(R u71 Z362 71),(R u121 Z2516 121),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z809,(R u121 Z2937 121),Z809,Z809⟩,⟨(R u120 Z1227 120),Z3943,(R u120 Z1227 120),(R u120 Z1227 120)⟩,(R u106 Z1755 106)⟩,⟨⟨Z547,Z2594,Z547,Z547⟩,⟨Z958,(R u121 (R u93 Z3144 93) 121),Z958,Z958⟩,⟨Z1388,Z4067,Z1388,Z1388⟩,Z2011⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R u120 Z2686 120),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u93 (R u86 Z1058 86) 93),Z3261,(R u93 (R u86 Z1058 86) 93),(R u93 (R u86 Z1058 86) 93)⟩,(R (R u93 Z1498 93) u94 94),(R (R (R u43 (R Z2193 u41 41) 43) u59 59) u171 171)⟩⟩,⟨⟨⟨(R u86 Z285 86),(R u43 Z2388 43),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z790,(R Z2858 u103 103),Z790,Z790⟩,⟨(R (R Z1205 u22 22) u56 56),Z3545,(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,Z1606⟩,⟨⟨(R u71 Z370 71),(R u121 Z2529 121),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z864,(R u121 Z2941 121),Z864,Z864⟩,⟨(R u121 (R u93 Z1274 93) 121),Z3965,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R (R (R Z1840 u34 34) u35 35) u164 164)⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z2641,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R Z969 u67 67),Z3166,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1425,(R u33 Z4079 33),Z1425,Z1425⟩,(R u120 Z2053 120)⟩,⟨⟨(R u7 Z722 7),(R u120 Z2780 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u86 Z1123 86) u94 94),Z3294,(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,(R Z1579 u29 29),(R u60 (R u43 Z2231 43) 60)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u60 Z2242 60),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u71 Z739 71),(R u120 (R u86 Z2794 86) 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u7 Z1137 7),Z3306,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z1584⟩,⟨⟨(R u71 Z320 71),(R (R Z2458 u64 64) u176 176),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z798,(R u120 Z2909 120),Z798,Z798⟩,⟨(R u86 Z1219 86),Z3756,(R u86 Z1219 86),(R u86 Z1219 86)⟩,(R Z1654 u94 94)⟩,⟨⟨(R u43 Z500 43),(R (R (R Z2563 u49 49) u58 58) u178 178),(R u43 Z500 43),(R u43 Z500 43)⟩,⟨(R u86 Z909 86),(R u121 Z3036 121),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R u26 Z1296 26),Z3987,(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R u101 Z1892 101)⟩,⟨⟨(R u93 Z628 93),(R u60 Z2656 60),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1019,(R (R (R Z3209 u94 94) u110 110) u122 122),Z1019,Z1019⟩,⟨(R (R Z1444 u90 90) u124 124),(R u33 Z4101 33),(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,(R u121 (R u106 Z2100 106) 121)⟩⟩,⟨⟨⟨Z161,(R u106 Z2264 106),Z161,Z161⟩,⟨Z770,Z2806,Z770,Z770⟩,⟨(R u71 Z1161 71),Z3357,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z1589⟩,⟨⟨(R u7 Z340 7),(R Z2484 u110 110),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z802,(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u185 185),Z802,Z802⟩,⟨(R u120 (R u86 Z1224 86) 120),Z3854,(R u120 (R u86 Z1224 86) 120),(R u120 (R u86 Z1224 86) 120)⟩,(R Z1658 u94 94)⟩,⟨⟨(R (R Z541 u67 67) u107 107),(R Z2591 u122 122),(R (R Z541 u67 67) u107 107),(R (R Z541 u67 67) u107 107)⟩,⟨(R (R Z938 u3 3) u17 17),(R u121 Z3136 121),(R (R Z938 u3 3) u17 17),(R (R Z938 u3 3) u17 17)⟩,⟨Z1341,Z4038,Z1341,Z1341⟩,(R u101 Z1937 101)⟩,⟨⟨(R Z647 u69 69),(R u120 Z2674 120),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u93 (R u86 Z1051 86) 93),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u93 (R u86 Z1051 86) 93),(R u93 (R u86 Z1051 86) 93)⟩,(R (R u93 Z1495 93) u94 94),(R (R (R u106 (R Z2168 u74 74) 106) u110 110) u122 122)⟩⟩,⟨⟨⟨Z187,(R Z2325 u110 110),Z187,Z187⟩,⟨Z778,(R u120 Z2837 120),Z778,Z778⟩,⟨(R u71 Z1172 71),Z3388,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u93 Z1594 93)⟩,⟨⟨(R u71 Z365 71),(R u121 Z2519 121),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u65 Z840 65),(R u121 Z2938 121),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u120 Z1228 120),Z3945,(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u106 Z1758 106)⟩,⟨⟨Z548,(R (R (R (R Z2615 u35 35) u49 49) u59 59) u179 179),Z548,Z548⟩,⟨Z961,(R u121 (R u93 Z3149 93) 121),Z961,Z961⟩,⟨Z1389,Z4073,Z1389,Z1389⟩,Z2029⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R u120 Z2692 120),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R u86 Z1109 86),Z3262,(R u86 Z1109 86),(R u86 Z1109 86)⟩,Z1553,(R (R (R u43 (R (R Z2194 u35 35) u41 41) 43) u59 59) u171 171)⟩⟩,⟨⟨⟨(R u86 Z287 86),(R u43 Z2389 43),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z791,(R u120 Z2890 120),Z791,Z791⟩,⟨(R u86 Z1210 86),Z3610,(R u86 Z1210 86),(R u86 Z1210 86)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨⟨(R u65 Z424 65),(R u121 Z2532 121),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u26 Z879 26),(R u121 Z2942 121),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u121 Z1276 121),(R u33 Z3966 33),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R (R Z1842 u34 34) u35 35) u164 164)⟩,⟨⟨(R Z595 u74 74),Z2642,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z970,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z970,Z970⟩,⟨Z1426,(R u33 Z4089 33),Z1426,Z1426⟩,(R u120 Z2054 120)⟩,⟨⟨(R u7 Z723 7),(R u120 (R u86 Z2783 86) 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u86 Z1124 86) u94 94),(R u120 Z3298 120),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,(R u93 Z1580 93),(R u43 Z2232 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R u60 Z2243 60),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z742 71),(R u120 (R u86 Z2795 86) 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1139 7),(R u120 Z3310 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z1585⟩,⟨⟨(R u71 Z321 71),(R (R Z2461 u64 64) u176 176),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z799,(R u120 Z2910 120),Z799,Z799⟩,⟨(R u120 (R u86 Z1221 86) 120),Z3823,(R u120 (R u86 Z1221 86) 120),(R u120 (R u86 Z1221 86) 120)⟩,(R Z1655 u94 94)⟩,⟨⟨(R u43 Z503 43),(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨Z917,(R u121 Z3038 121),Z917,Z917⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z3997,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,(R u101 Z1901 101)⟩,⟨⟨(R u93 Z631 93),(R u60 Z2661 60),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1021,(R (R (R Z3210 u94 94) u110 110) u122 122),Z1021,Z1021⟩,⟨(R (R Z1446 u90 90) u124 124),Z4108,(R (R Z1446 u90 90) u124 124),(R (R Z1446 u90 90) u124 124)⟩,(R u121 Z2109 121)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),(R (R Z2274 u107 107) u124 124),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z771,(R (R (R Z2830 u39 39) u53 53) u56 56),Z771,Z771⟩,⟨(R u71 Z1163 71),Z3382,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u93 Z1590 93)⟩,⟨⟨(R u7 Z341 7),(R Z2485 u110 110),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z803,(R u121 Z2935 121),Z803,Z803⟩,⟨Z1225,Z3866,Z1225,Z1225⟩,(R u106 Z1749 106)⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z2592 u122 122),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z952,(R u121 Z3137 121),Z952,Z952⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z4048,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,(R u101 Z1938 101)⟩,⟨⟨Z680,(R u120 Z2680 120),Z680,Z680⟩,⟨(R u93 (R u86 Z1054 86) 93),Z3259,(R u93 (R u86 Z1054 86) 93),(R u93 (R u86 Z1054 86) 93)⟩,(R (R u93 Z1496 93) u94 94),(R (R (R u106 (R Z2169 u74 74) 106) u110 110) u122 122)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z2345,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z787,(R u120 Z2841 120),Z787,Z787⟩,⟨(R u71 Z1174 71),Z3505,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u93 Z1595 93)⟩,⟨⟨(R u71 Z367 71),(R u121 Z2523 121),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u65 Z849 65),(R u121 Z2939 121),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1235,(R u33 Z3946 33),Z1235,Z1235⟩,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107)⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R (R (R Z2616 u49 49) u59 59) u179 179),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨(R Z964 u67 67),(R u121 (R u93 Z3150 93) 121),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1390,Z4077,Z1390,Z1390⟩,(R (R (R Z2035 u38 38) u39 39) u56 56)⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z2748,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R u86 Z1112 86),Z3263,(R u86 Z1112 86),(R u86 Z1112 86)⟩,Z1558,(R u60 (R u43 Z2229 43) 60)⟩⟩,⟨⟨⟨(R u86 Z290 86),Z2411,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z794,(R u120 Z2891 120),Z794,Z794⟩,⟨(R u120 (R u86 Z1212 86) 120),Z3613,(R u120 (R u86 Z1212 86) 120),(R u120 (R u86 Z1212 86) 120)⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨⟨(R Z436 u74 74),Z2541,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u86 Z897 86),(R u121 Z2943 121),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u121 Z1277 121),Z3982,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z1843 u35 35) u164 164)⟩,⟨⟨(R Z596 u74 74),Z2644,(R Z596 u74 74),(R Z596 u74 74)⟩,⟨Z971,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z971,Z971⟩,⟨Z1428,(R u33 Z4091 33),Z1428,Z1428⟩,(R u120 Z2057 120)⟩,⟨⟨(R u7 Z725 7),(R u86 Z2786 86),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u86 Z1126 86) u94 94),(R u120 Z3299 120),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,(R u93 Z1581 93),(R u60 (R u43 Z2233 43) 60)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2469651 ok2469651)
